//! Keep a private stream of enum values compact when its only reader is an
//! integer sum. Fold the pure, drop-free variants at their construction sites.
//! Retain other variants in order, including their original drop and panic paths.
mod zero_fill;

use rustc_abi::VariantIdx;
use rustc_data_structures::fx::{FxHashMap, FxIndexSet};
use rustc_hir::def_id::DefId;
use rustc_index::IndexVec;
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::visit::{
    MutVisitor, MutatingUseContext, NonMutatingUseContext, NonUseContext, PlaceContext, Visitor,
};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::sym;

use crate::patch::MirPatch;
use crate::{MirPass, PassCtx, PassPolicy};

pub(super) struct CompactVecReductions;

impl<'tcx> MirPass<'tcx> for CompactVecReductions {
    fn policy(&self, _: &PassCtx<'_>) -> PassPolicy {
        PassPolicy::optional(false)
    }

    fn run_pass(&self, tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
        if tcx.sess.overflow_checks() || body.coroutine.is_some() {
            return;
        }
        let Some(new) = tcx.get_diagnostic_item(sym::vec_new) else { return };
        let Some(helper) = tcx.get_diagnostic_item(sym::vec_push_reduced) else {
            return;
        };
        let mut uses = None;
        let mut matched = None;
        let mut fill = None;
        for (start, data) in body.basic_blocks.iter_enumerated() {
            let TerminatorKind::Call { func, destination, .. } = &data.terminator.kind else {
                continue;
            };
            if func.const_fn_def().map(|(f, _)| f) != Some(new) || data.is_cleanup {
                continue;
            }
            let Some(vec) = destination.as_local() else { continue };
            if !matches!(body.local_kind(vec), LocalKind::Temp) {
                continue;
            }
            let ty::Adt(def, args) = body.local_decls[vec].ty.kind() else { continue };
            if !tcx.is_diagnostic_item(sym::Vec, def.did()) || args.len() != 2 {
                continue;
            }
            let elem = args.type_at(0);
            if !is_adt(args.type_at(1), tcx.lang_items().global_alloc_ty()) {
                continue;
            }
            let uses = uses.get_or_insert_with(|| {
                let mut uses = Uses(IndexVec::from_elem(Vec::new(), &body.local_decls));
                uses.visit_body(body);
                uses
            });
            let cx = Analysis { tcx, body, uses };
            if elem.is_integral()
                && let Some(patch) = cx.bulk_zero(start, vec, elem)
            {
                fill = Some(patch);
                break;
            }
            let ty::Adt(adt, _) = elem.kind() else { continue };
            if !adt.is_enum()
                || adt.variants().len() < 2
                || adt.has_dtor(tcx)
                || adt.async_destructor(tcx).is_some()
                || !elem.is_freeze(tcx, body.typing_env(tcx))
            {
                continue;
            }
            if let Some(plan) = cx.analyze(start, vec, elem) {
                matched = Some(plan);
                break;
            }
        }
        if let Some(plan) = matched {
            plan.apply(tcx, body, helper);
        } else if let Some(fill) = fill {
            fill.apply(body);
        }
    }
}

fn is_adt(ty: Ty<'_>, id: Option<DefId>) -> bool {
    matches!(ty.kind(), ty::Adt(a, _) if Some(a.did()) == id)
}

struct Uses(IndexVec<Local, Vec<(Location, PlaceContext)>>);

impl<'tcx> Visitor<'tcx> for Uses {
    fn visit_local(&mut self, local: Local, ctxt: PlaceContext, loc: Location) {
        if !matches!(ctxt, PlaceContext::NonUse(NonUseContext::VarDebugInfo)) {
            self.0[local].push((loc, ctxt));
        }
    }
}

struct Analysis<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    uses: &'a Uses,
}

struct Plan {
    start: BasicBlock,
    pushes: Vec<(BasicBlock, Option<BasicBlock>)>,
    lengths: Vec<BasicBlock>,
    item: Local,
    term: Local,
    sum: Local,
    exit: BasicBlock,
}

fn local(op: &Operand<'_>) -> Option<Local> {
    op.place()?.as_local()
}

fn literal(op: &Operand<'_>) -> bool {
    matches!(op, Operand::Constant(c) if matches!(c.const_, Const::Val(ConstValue::Scalar(Scalar::Int(_)), _)))
}

fn add(a: Local, b: Operand<'_>) -> Rvalue<'_> {
    Rvalue::BinaryOp(BinOp::Add, Box::new((Operand::Copy(a.into()), b)))
}

fn at_start(block: BasicBlock) -> Location {
    Location { block, statement_index: 0 }
}

impl<'a, 'tcx> Analysis<'a, 'tcx> {
    fn ty(&self, l: Local) -> Ty<'tcx> {
        self.body.local_decls[l].ty
    }

    fn term(&self, bb: BasicBlock) -> &'a TerminatorKind<'tcx> {
        &self.body.basic_blocks[bb].terminator.kind
    }

    fn other_use(&self, local: Local, loc: Location) -> Option<Location> {
        let mut uses =
            self.uses.0[local].iter().filter(|(_, c)| !matches!(c, PlaceContext::NonUse(_)));
        let (a, _) = *uses.next()?;
        let (b, _) = *uses.next()?;
        if uses.next().is_some() {
            return None;
        }
        if a == loc {
            Some(b)
        } else if b == loc {
            Some(a)
        } else {
            None
        }
    }

    fn assignments(&self, bb: BasicBlock) -> Option<Vec<(Local, &'a Rvalue<'tcx>)>> {
        let mut result = Vec::new();
        let data = &self.body.basic_blocks[bb];
        if data.is_cleanup {
            return None;
        }
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                StatementKind::Assign(assign) => {
                    let (p, rv) = &**assign;
                    let dest = p.as_local()?;
                    if self.ty(dest).is_unit() && matches!(rv, Rvalue::Use(Operand::Constant(_), _))
                    {
                        continue;
                    }
                    result.push((dest, rv));
                }
                _ => return None,
            }
        }
        Some(result)
    }

    fn analyze(&self, start: BasicBlock, vec: Local, elem: Ty<'tcx>) -> Option<Plan> {
        let tcx = self.tcx;
        let body = self.body;
        let push = tcx.get_diagnostic_item(sym::vec_push)?;
        let len = tcx.get_diagnostic_item(sym::vec_len)?;
        let mut calls = Vec::new();
        let mut lengths = Vec::new();
        let mut scan = None;
        let dom = body.basic_blocks.dominators();
        // Only a local, never aliased vector. Each borrow must flow directly
        // into one of the known standard operations.
        for &(loc, ctx) in &self.uses.0[vec] {
            if matches!(ctx, PlaceContext::NonUse(_)) || loc == body.terminator_loc(start) {
                continue;
            }
            if ctx.is_drop()
                && matches!(self.term(loc.block), TerminatorKind::Drop { place, .. } if place.as_local()==Some(vec))
            {
                continue;
            }
            let (dst, Rvalue::Ref(_, borrow, place)) =
                body.stmt_at(loc).left()?.kind.as_assign()?
            else {
                return None;
            };
            if place.as_local()? != vec {
                return None;
            }
            let receiver = dst.as_local()?;
            let call = self.other_use(receiver, loc)?;
            let bb = call.block;
            if call != body.terminator_loc(bb)
                || body.basic_blocks[bb].is_cleanup
                || !dom.is_reachable(bb)
                || !dom.dominates(start, bb)
            {
                return None;
            }
            let TerminatorKind::Call { func, args, destination, target: Some(target), .. } =
                self.term(bb)
            else {
                return None;
            };
            let (callee, _) = func.const_fn_def()?;
            if local(&args.first()?.node)? != receiver {
                return None;
            }
            if callee == push && args.len() == 2 && matches!(borrow, BorrowKind::Mut { .. }) {
                let Operand::Move(value) = &args[1].node else { return None };
                let value = value.as_local()?;
                if self.ty(value) != elem {
                    return None;
                }
                let def = self.other_use(value, call)?;
                if def.block != bb {
                    return None;
                }
                let (p, Rvalue::Aggregate(kind, _)) = body.stmt_at(def).left()?.kind.as_assign()?
                else {
                    return None;
                };
                let AggregateKind::Adt(_, variant, _, _, _) = **kind else { return None };
                if p.as_local()? != value {
                    return None;
                }
                calls.push((bb, variant));
            } else if args.len() == 1 && *borrow == BorrowKind::Shared {
                if callee == len
                    && destination.as_local().is_some()
                    && body.basic_blocks.predecessors()[*target].len() == 1
                {
                    lengths.push(bb);
                } else if callee == tcx.lang_items().into_iter_fn()? && scan.is_none() {
                    scan = Some(bb);
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        if calls.is_empty() {
            return None;
        }
        let (item, term, sum, exit, folded) = self.reader(scan?, elem)?;
        if !calls.iter().any(|(_, v)| folded.contains_key(v)) {
            return None;
        }
        // Bound total cloning, including repeated uses of the same arm.
        let mut budget = 256usize;
        for (_, v) in &calls {
            if let Some(&bb) = folded.get(v) {
                budget = budget.checked_sub(body.basic_blocks[bb].statements.len())?;
            }
        }
        let pushes = calls.into_iter().map(|(bb, v)| (bb, folded.get(&v).copied())).collect();
        Some(Plan { start, pushes, lengths, item, term, sum, exit })
    }

    // Match the iterator protocol before inlining. There must be a single back
    // edge, a single normal exit on None and exactly one addition per item.
    fn reader(
        &self,
        scan: BasicBlock,
        elem: Ty<'tcx>,
    ) -> Option<(Local, Local, Local, BasicBlock, FxHashMap<VariantIdx, BasicBlock>)> {
        let tcx = self.tcx;
        let body = self.body;
        let TerminatorKind::Call { destination, target: Some(init), .. } = *self.term(scan) else {
            return None;
        };
        let first = destination.as_local()?;
        let init_ops = self.assignments(init)?;
        let [(iter, Rvalue::Use(source, _))] = init_ops.as_slice() else { return None };
        if local(source)? != first
            || !is_adt(self.ty(*iter), tcx.get_diagnostic_item(sym::SliceIter))
        {
            return None;
        }
        let TerminatorKind::Goto { target: head, .. } = *self.term(init) else { return None };
        let head_ops = self.assignments(head)?;
        let [(borrow, Rvalue::Ref(_, BorrowKind::Mut { .. }, p)), (arg, Rvalue::Use(from, _))] =
            head_ops.as_slice()
        else {
            return None;
        };
        if p.as_local()? != *iter || local(from)? != *borrow {
            return None;
        }
        let TerminatorKind::Call { func, args, destination, target: Some(test), .. } =
            self.term(head)
        else {
            return None;
        };
        let opt = destination.as_local()?;
        if func.const_fn_def()?.0 != tcx.lang_items().next_fn()?
            || args.len() != 1
            || local(&args[0].node)? != *arg
        {
            return None;
        }
        let test = *test;
        let test_ops = self.assignments(test)?;
        let [(disc, Rvalue::Discriminant(input))] = test_ops.as_slice() else { return None };
        let TerminatorKind::SwitchInt { discr, targets } = self.term(test) else { return None };
        if input.as_local()? != opt
            || local(discr)? != *disc
            || !is_adt(self.ty(opt), tcx.lang_items().option_type())
        {
            return None;
        }
        let option = self.ty(opt).ty_adt_def()?;
        let which =
            |id| option.variants().iter_enumerated().find(|(_, v)| v.def_id == id).map(|(i, _)| i);
        let some = which(tcx.lang_items().option_some_variant()?)?;
        let none = which(tcx.lang_items().option_none_variant()?)?;
        let exit = targets.target_for_value(option.discriminant_for_variant(tcx, none).val);
        let dispatch = targets.target_for_value(option.discriminant_for_variant(tcx, some).val);
        let pred = body.basic_blocks.predecessors();
        if pred[exit].len() != 1 || pred[head].len() != 2 {
            return None;
        }
        let latch = *pred[head].iter().find(|&&b| b != init)?;
        let dispatch_ops = self.assignments(dispatch)?;
        let [(item, Rvalue::Use(Operand::Copy(p), _)), (tag, Rvalue::Discriminant(d))] =
            dispatch_ops.as_slice()
        else {
            return None;
        };
        let item = *item;
        if p.local != opt
            || !matches!(&p.projection[..],[ProjectionElem::Downcast(_,v),ProjectionElem::Field(..)] if *v==some)
            || d.local != item
            || d.projection[..] != [ProjectionElem::Deref]
            || !matches!(self.ty(item).kind(),ty::Ref(_,t,_) if t==elem)
        {
            return None;
        }
        let TerminatorKind::SwitchInt { discr, targets } = self.term(dispatch) else { return None };
        if local(discr)? != *tag {
            return None;
        }
        let update = self.assignments(latch)?;
        let [(sum, Rvalue::BinaryOp(BinOp::Add, operands))] = update.as_slice() else {
            return None;
        };
        let sum = *sum;
        let (left, right) = &**operands;
        let term = local(right)?;
        if local(left)? != sum
            || term == sum
            || !self.ty(sum).is_integral()
            || self.ty(term) != self.ty(sum)
            || !matches!(*self.term(latch),TerminatorKind::Goto{target,..} if target==head)
            || !self.valid_sum(sum, scan, latch)
        {
            return None;
        }
        let mut blocks = FxIndexSet::from_iter([init, head, test, dispatch, latch]);
        let mut temps =
            FxIndexSet::from_iter([first, *iter, *borrow, *arg, opt, *disc, item, *tag, term]);
        if blocks.len() != 5 || temps.len() != 9 {
            return None;
        }
        let mut folded = FxHashMap::default();
        let ty::Adt(adt, args) = elem.kind() else { return None };
        for (index, variant) in adt.variants().iter_enumerated() {
            let arm = targets.target_for_value(adt.discriminant_for_variant(tcx, index).val);
            let mut plain = true;
            for field in &variant.fields {
                let t = field.ty(tcx, args).skip_norm_wip();
                if is_adt(t, tcx.lang_items().string()) {
                    plain = false;
                } else if !t.is_integral() {
                    return None;
                }
            }
            self.arm(arm, index, item, latch, term, plain, &mut blocks, &mut temps)?;
            if plain {
                folded.insert(index, arm);
            }
        }
        // The scan's iterator, elements, references and intermediate results
        // must never be observed elsewhere, including on an unwind edge.
        if blocks.contains(&exit) || blocks.contains(&scan) || temps.contains(&sum) {
            return None;
        }
        for &(loc, ctx) in &self.uses.0[sum] {
            if blocks.contains(&loc.block)
                && loc.block != latch
                && !matches!(ctx, PlaceContext::NonUse(_))
            {
                return None;
            }
        }
        for &bb in &blocks {
            if pred[bb].iter().any(|&p| !blocks.contains(&p) && !(bb == init && p == scan)) {
                return None;
            }
            for stmt in &body.basic_blocks[bb].statements {
                if let StatementKind::StorageDead(l) | StatementKind::StorageLive(l) = stmt.kind
                    && (l == sum
                        || (!self.ty(l).is_unit()
                            && !temps.contains(&l)
                            && !(bb == init && matches!(stmt.kind, StatementKind::StorageDead(_)))))
                {
                    return None;
                }
            }
        }
        for l in temps {
            if l == RETURN_PLACE || body.args_iter().any(|arg| l == arg) {
                return None;
            }
            for &(loc, ctx) in &self.uses.0[l] {
                if !matches!(ctx, PlaceContext::NonUse(_))
                    && !blocks.contains(&loc.block)
                    && !(l == first && loc == body.terminator_loc(scan))
                {
                    return None;
                }
            }
        }
        Some((item, term, sum, exit, folded))
    }

    fn valid_sum(&self, sum: Local, scan: BasicBlock, latch: BasicBlock) -> bool {
        let dom = self.body.basic_blocks.dominators();
        let mut init = None;
        for &(loc, ctx) in &self.uses.0[sum] {
            match ctx {
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy)
                    if !self.body.basic_blocks[loc.block].is_cleanup => {}
                PlaceContext::MutatingUse(MutatingUseContext::Store) if loc.block == latch => {}
                PlaceContext::MutatingUse(MutatingUseContext::Store)
                    if init.is_none()
                        && dom.is_reachable(loc.block)
                        && dom.dominates(loc.block, scan) =>
                {
                    let Some((dst, Rvalue::Use(value, _))) =
                        self.body.stmt_at(loc).left().and_then(|s| s.kind.as_assign())
                    else {
                        return false;
                    };
                    if dst.as_local() != Some(sum) || !literal(value) {
                        return false;
                    }
                    init = Some(loc);
                }
                PlaceContext::NonUse(_) => {}
                _ => return false,
            }
        }
        // None now reads the accumulator even for an empty iterator. It must
        // still be live on every path from its initializer into this scan.
        let Some(init) = init else { return false };
        let mut pending = vec![scan];
        let mut seen = FxIndexSet::default();
        while let Some(bb) = pending.pop() {
            if !seen.insert(bb) {
                continue;
            }
            let start = if bb == init.block { init.statement_index + 1 } else { 0 };
            for stmt in &self.body.basic_blocks[bb].statements[start..] {
                if matches!(stmt.kind, StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if l==sum)
                {
                    return false;
                }
            }
            if bb != init.block {
                pending.extend(self.body.basic_blocks.predecessors()[bb].iter().copied());
            }
        }
        true
    }

    fn arm(
        &self,
        arm: BasicBlock,
        variant: VariantIdx,
        item: Local,
        latch: BasicBlock,
        term: Local,
        plain: bool,
        blocks: &mut FxIndexSet<BasicBlock>,
        temps: &mut FxIndexSet<Local>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let mut bb = arm;
        let mut defined = FxIndexSet::default();
        loop {
            if !blocks.insert(bb) {
                return None;
            }
            let ops = self.assignments(bb)?;
            for (dst, rv) in ops {
                let valid = |op: &Operand<'tcx>| {
                    if literal(op) {
                        return true;
                    }
                    let Some(p) = op.place() else { return false };
                    defined.contains(&p.local)
                        && match &p.projection[..] {
                            [] | [ProjectionElem::Deref] => true,
                            [ProjectionElem::Deref, ProjectionElem::Index(i)] => {
                                !plain && defined.contains(i)
                            }
                            _ => false,
                        }
                };
                let allowed = match rv {
                    Rvalue::Ref(_, BorrowKind::Shared, p) => {
                        p.local == item
                            && matches!(&p.projection[..],
                        [ProjectionElem::Deref,ProjectionElem::Downcast(_,v),ProjectionElem::Field(..)] if *v==variant)
                    }
                    Rvalue::Use(a, _) | Rvalue::Cast(CastKind::IntToInt, a, _) => valid(a),
                    Rvalue::UnaryOp(UnOp::PtrMetadata, a) if !plain => valid(a),
                    Rvalue::BinaryOp(
                        BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::BitXor
                        | BinOp::BitOr
                        | BinOp::BitAnd
                        | BinOp::Lt,
                        ops,
                    ) => valid(&ops.0) && valid(&ops.1),
                    _ => false,
                };
                if !allowed || !defined.insert(dst) || (dst != term && !temps.insert(dst)) {
                    return None;
                }
            }
            match self.term(bb) {
                TerminatorKind::Goto { target, .. }
                    if *target == latch && defined.contains(&term) =>
                {
                    return Some(());
                }
                TerminatorKind::Call { func, args, destination, target: Some(next), .. }
                    if !plain =>
                {
                    let f = func.const_fn_def()?.0;
                    if args.len() != 1
                        || !defined.contains(&local(&args[0].node)?)
                        || !(tcx.is_diagnostic_item(sym::string_len, f)
                            || tcx.is_diagnostic_item(sym::string_as_bytes, f))
                    {
                        return None;
                    }
                    let dst = destination.as_local()?;
                    if !defined.insert(dst) || (dst != term && !temps.insert(dst)) {
                        return None;
                    }
                    bb = *next;
                }
                TerminatorKind::Assert { cond, target, msg, .. }
                    if !plain && defined.contains(&local(cond)?) =>
                {
                    let AssertKind::BoundsCheck { len, index } = &**msg else { return None };
                    if !defined.contains(&local(len)?) || !defined.contains(&local(index)?) {
                        return None;
                    }
                    bb = *target;
                }
                _ => return None,
            }
        }
    }
}

struct Rename<'tcx> {
    tcx: TyCtxt<'tcx>,
    map: FxHashMap<Local, Local>,
}

impl<'tcx> MutVisitor<'tcx> for Rename<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }
    fn visit_local(&mut self, local: &mut Local, _: PlaceContext, _: Location) {
        *local = self.map[local];
    }
}

impl Plan {
    fn apply<'tcx>(&self, tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>, helper: DefId) {
        let span = body.span;
        let mut patch = MirPatch::new(body);
        let int = body.local_decls[self.sum].ty;
        let size = tcx.layout_of(body.typing_env(tcx).as_query_input(int)).unwrap().size;
        let partial = patch.new_temp(int, span);
        let skipped = patch.new_temp(tcx.types.usize, span);
        let constant = |n| {
            Operand::const_from_scalar(
                tcx,
                tcx.types.usize,
                Scalar::from_target_usize(n, &tcx),
                span,
            )
        };
        let copy = |l: Local| Operand::Copy(l.into());
        let start = body.terminator_loc(self.start);
        patch.add_assign(start, skipped.into(), Rvalue::Use(constant(0), WithRetag::No));
        patch.add_assign(
            start,
            partial.into(),
            Rvalue::Use(
                Operand::const_from_scalar(tcx, int, Scalar::from_uint(0u8, size), span),
                WithRetag::No,
            ),
        );
        for &(bb, arm) in &self.pushes {
            let at = body.terminator_loc(bb);
            let TerminatorKind::Call { args, .. } = &body.basic_blocks[bb].terminator.kind else {
                unreachable!()
            };
            let count = if let Some(arm) = arm {
                // Use the live enum value, not the temporaries consumed by its constructor.
                let value = args[1].node.place().unwrap();
                let receiver = patch.new_temp(body.local_decls[self.item].ty, span);
                patch.add_assign(
                    at,
                    receiver.into(),
                    Rvalue::Ref(tcx.lifetimes.re_erased, BorrowKind::Shared, value),
                );
                let mut rename = Rename { tcx, map: FxHashMap::default() };
                rename.map.insert(self.item, receiver);
                for stmt in &body.basic_blocks[arm].statements {
                    let Some((dst, rv)) = stmt.kind.as_assign() else { continue };
                    let ty = body.local_decls[dst.local].ty;
                    if ty.is_unit() {
                        continue;
                    }
                    let mut rv = rv.clone();
                    rename.visit_rvalue(&mut rv, at);
                    let fresh = patch.new_temp(ty, span);
                    rename.map.insert(dst.local, fresh);
                    patch.add_assign(at, fresh.into(), rv);
                }
                patch.add_assign(at, partial.into(), add(partial, copy(rename.map[&self.term])));
                let old = patch.new_temp(tcx.types.usize, span);
                patch.add_assign(at, old.into(), Rvalue::Use(copy(skipped), WithRetag::No));
                patch.add_assign(at, skipped.into(), add(skipped, constant(1)));
                old
            } else {
                skipped
            };
            patch.mutate_terminator(body, bb, |term| {
                let TerminatorKind::Call { func, args, .. } = term else { unreachable!() };
                let (_, params) = func.const_fn_def().unwrap();
                *func = Operand::function_handle(tcx, helper, params.as_slice(), args[0].span);
                let mut all = args.to_vec();
                for extra in [
                    copy(count),
                    Operand::const_from_scalar(
                        tcx,
                        tcx.types.bool,
                        Scalar::from_bool(arm.is_none()),
                        span,
                    ),
                ] {
                    let mut arg = args[0].clone();
                    arg.node = extra;
                    all.push(arg);
                }
                *args = all.into();
            });
        }
        for &bb in &self.lengths {
            let TerminatorKind::Call { destination, target: Some(target), .. } =
                body.basic_blocks[bb].terminator.kind
            else {
                unreachable!()
            };
            patch.add_assign(at_start(target), destination, add(destination.local, copy(skipped)));
        }
        // Every completed iteration over the vector consumes the subtotal once.
        patch.add_assign(at_start(self.exit), self.sum.into(), add(self.sum, copy(partial)));
        patch.apply(body);
    }
}
