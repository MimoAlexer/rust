//! Defer an unobserved, fixed number of zero pushes to one bulk initialization.
//! The existing Vec constructor selects the allocator's ordinary zeroed path.
use rustc_ast::expand::allocator::AllocatorKind;
use rustc_data_structures::fx::FxIndexSet;
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::visit::PlaceContext;
use rustc_middle::mir::*;
use rustc_middle::ty::Ty;
use rustc_span::sym;

use super::{Analysis, at_start, is_adt, local};
use crate::patch::MirPatch;

impl<'a, 'tcx> Analysis<'a, 'tcx> {
    fn count(&self, range: Local, at: Location) -> Option<u64> {
        let tcx = self.tcx;
        if !is_adt(self.ty(range), tcx.lang_items().range_struct()) {
            return None;
        }
        let source = self.other_use(range, at)?;
        if source.block != at.block {
            return None;
        }
        let (p, Rvalue::Aggregate(_, fields)) =
            self.body.stmt_at(source).left()?.kind.as_assign()?
        else {
            return None;
        };
        if p.as_local()? != range || fields.len() != 2 {
            return None;
        }
        let mut values = fields.iter();
        let start = values.next()?;
        let limit = values.next()?;
        let ty = start.ty(&self.body.local_decls, tcx);
        if ty != tcx.types.usize && ty != tcx.types.i64 && ty != tcx.types.u64 {
            return None;
        }
        let eval = |op: &Operand<'tcx>| {
            let n = op.constant()?.const_.try_eval_bits(tcx, self.body.typing_env(tcx))?;
            (n <= i64::MAX as u128).then_some(n as u64)
        };
        if eval(start)? != 0 {
            return None;
        }
        let n = if let Some(n) = eval(limit) {
            n
        } else {
            let l = local(limit)?;
            let def = self.other_use(l, source)?;
            if def.block != source.block || def.statement_index >= source.statement_index {
                return None;
            }
            let (dst, Rvalue::BinaryOp(BinOp::Mul, ops)) =
                self.body.stmt_at(def).left()?.kind.as_assign()?
            else {
                return None;
            };
            if dst.as_local()? != l {
                return None;
            }
            eval(&ops.0)?.checked_mul(eval(&ops.1)?)?
        };
        // At these lengths, doubling from the minimum capacity of a fresh
        // integer vector reaches exactly n. Both constructors have the same
        // final capacity, including when it is inspected after the loop.
        (n.is_power_of_two() && (8..=1 << 31).contains(&n)).then_some(n)
    }

    pub(super) fn bulk_zero(
        &self,
        new: BasicBlock,
        vec: Local,
        elem: Ty<'tcx>,
    ) -> Option<MirPatch<'tcx>> {
        let tcx = self.tcx;
        let body = self.body;
        if tcx.data_layout.pointer_size().bits() != 64
            || tcx.allocator_kind(()) != Some(AllocatorKind::Default)
        {
            return None;
        }
        let from_elem = tcx.get_diagnostic_item(sym::vec_from_elem)?;
        let pred = body.basic_blocks.predecessors();
        let dom = body.basic_blocks.dominators();
        if !dom.is_reachable(new) {
            return None;
        }
        let TerminatorKind::Call { target: Some(range), .. } = *self.term(new) else { return None };
        let TerminatorKind::Call { func, args, destination, target: Some(init), .. } =
            self.term(range)
        else {
            return None;
        };
        if func.const_fn_def()?.0 != tcx.lang_items().into_iter_fn()?
            || args.len() != 1
            || pred[range].as_slice() != [new]
        {
            return None;
        }
        let n = self.count(local(&args[0].node)?, body.terminator_loc(range))?;
        let init = *init;
        let first = destination.as_local()?;
        let ops = self.assignments(init)?;
        let [(it, Rvalue::Use(origin, _))] = ops.as_slice() else { return None };
        if local(origin)? != first
            || self.other_use(first, body.terminator_loc(range))?.block != init
            || pred[init].as_slice() != [range]
        {
            return None;
        }
        let TerminatorKind::Goto { target: head, .. } = *self.term(init) else { return None };
        let header = self.assignments(head)?;
        let [(borrow, Rvalue::Ref(_, BorrowKind::Mut { .. }, p)), (arg, Rvalue::Use(reborrow, _))] =
            header.as_slice()
        else {
            return None;
        };
        if p.as_local()? != *it || local(reborrow)? != *borrow {
            return None;
        }
        let TerminatorKind::Call { func, args, destination, target: Some(test), unwind, .. } =
            self.term(head)
        else {
            return None;
        };
        if func.const_fn_def()?.0 != tcx.lang_items().next_fn()?
            || args.len() != 1
            || local(&args[0].node)? != *arg
            || pred[head].len() != 2
        {
            return None;
        }
        // No other access may advance or reset the induction variable.
        for &l in &[*it, *arg, *borrow] {
            if self.uses.0[l]
                .iter()
                .filter(|(_, ctx)| !matches!(ctx, PlaceContext::NonUse(_)))
                .count()
                != 2
            {
                return None;
            }
        }
        let test = *test;
        let discr_ops = self.assignments(test)?;
        let [(tag, Rvalue::Discriminant(input))] = discr_ops.as_slice() else { return None };
        let TerminatorKind::SwitchInt { discr, targets } = self.term(test) else { return None };
        if input.as_local() != destination.as_local()
            || input.as_local().is_none()
            || local(discr)? != *tag
            || !is_adt(self.ty(input.local), tcx.lang_items().option_type())
            || pred[test].as_slice() != [head]
        {
            return None;
        }
        let option = self.ty(input.local).ty_adt_def()?;
        let branch = |id| {
            let (i, _) = option.variants().iter_enumerated().find(|(_, v)| v.def_id == id)?;
            Some(targets.target_for_value(option.discriminant_for_variant(tcx, i).val))
        };
        let exit = branch(tcx.lang_items().option_none_variant()?)?;
        let mut bb = branch(tcx.lang_items().option_some_variant()?)?;
        if pred[exit].as_slice() != [test] {
            return None;
        }
        // Only a linear body is eligible. Every completed iteration must
        // execute exactly one push, with no continue or break edge.
        let mut prev = test;
        let mut seen = FxIndexSet::default();
        while bb != head {
            if seen.len() >= 32
                || !seen.insert(bb)
                || pred[bb].as_slice() != [prev]
                || body.basic_blocks[bb].is_cleanup
            {
                return None;
            }
            prev = bb;
            bb = match *self.term(bb) {
                TerminatorKind::Goto { target, .. }
                | TerminatorKind::Call { target: Some(target), .. }
                | TerminatorKind::Assert { target, .. } => target,
                _ => return None,
            };
        }
        let mut push = None;
        for &(loc, ctx) in &self.uses.0[vec] {
            if loc == body.terminator_loc(new)
                || matches!(ctx, PlaceContext::NonUse(_))
                || (ctx.is_drop() && body.basic_blocks[loc.block].is_cleanup)
                || (dom.is_reachable(loc.block) && dom.dominates(exit, loc.block))
            {
                continue;
            }
            if push.is_some() || !seen.contains(&loc.block) {
                return None;
            }
            let (recv, Rvalue::Ref(_, BorrowKind::Mut { .. }, p)) =
                body.stmt_at(loc).left()?.kind.as_assign()?
            else {
                return None;
            };
            if p.as_local()? != vec {
                return None;
            }
            let receiver = recv.as_local()?;
            let at = self.other_use(receiver, loc)?;
            if at != body.terminator_loc(loc.block) {
                return None;
            }
            let TerminatorKind::Call { func, args, destination, target: Some(target), .. } =
                self.term(at.block)
            else {
                return None;
            };
            if func.const_fn_def()?.0 != tcx.get_diagnostic_item(sym::vec_push)?
                || args.len() != 2
                || local(&args[0].node)? != receiver
                || args[1].node.constant()?.const_.try_eval_bits(tcx, body.typing_env(tcx))? != 0
                || !self.ty(destination.as_local()?).is_unit()
            {
                return None;
            }
            push = Some((at, *destination, *target, args[1].clone()));
        }
        let (at, unit, next, zero) = push?;
        let mut patch = MirPatch::new(body);
        let span = body.basic_blocks[at.block].terminator.source_info.span;
        patch.add_assign(
            at,
            unit,
            Rvalue::Use(Operand::zero_sized_constant(tcx.types.unit, span), WithRetag::No),
        );
        patch.patch_terminator(at.block, TerminatorKind::goto(next));
        // On the normal exit the vector is still empty. Keep the range
        // iterator's cleanup edge and use the standard Vec constructor.
        let mut fill = body.basic_blocks[new].terminator.clone();
        let TerminatorKind::Call { func, args, destination, target, unwind: cleanup, .. } =
            &mut fill.kind
        else {
            return None;
        };
        let mut len = zero.clone();
        len.node = Operand::const_from_scalar(
            tcx,
            tcx.types.usize,
            Scalar::from_target_usize(n, &tcx),
            span,
        );
        *args = Box::new([zero, len]);
        *func = Operand::function_handle(tcx, from_elem, &[elem.into()], span);
        // A constructor can leave its return slot uninitialized on unwind.
        // Keep the original empty vector valid for cleanup until it succeeds.
        let result = patch.new_temp(self.ty(vec), span);
        *destination = result.into();
        *target = Some(exit);
        *cleanup = *unwind;
        patch.add_assign(
            at_start(exit),
            vec.into(),
            Rvalue::Use(Operand::Move(result.into()), WithRetag::No),
        );
        let fill = patch.new_block(BasicBlockData::new(fill, false));
        patch.mutate_terminator(body, test, |branch| {
            branch.successors_mut(|target| {
                if *target == exit {
                    *target = fill
                }
            });
        });
        Some(patch)
    }
}
