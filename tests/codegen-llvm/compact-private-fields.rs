//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal compact
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[compact] compile-flags: -Cllvm-args=-rust-batch-loops
#![crate_type = "lib"]

#[repr(C)]
struct Event(i32, i32);

#[inline(always)]
fn summarize<const BOTH: bool>(mut state: u64) -> (i64, i64) {
    let mut entries = Vec::with_capacity(16384);
    let mut chosen = Vec::new();
    for i in 0..16384_i64 {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        entries.push(Event((state % 1701) as i32, (i % 57) as i32));
        if i % 32 == 0 {
            chosen.push(entries.len() - 1);
        }
    }
    let mut total = 0i64;
    for event in &entries {
        total += event.0 as i64;
    }
    let mut extra = 0i64;
    for &index in &chosen {
        extra += entries[index].1 as i64;
        if BOTH {
            extra += entries[index].0 as i64;
        }
    }
    (total, extra)
}

// The scalar sum has already consumed the first field. The sparse reads
// must retain their bounds check, now with the compact byte stride.
// CHECK-LABEL: @compact(
// compact: getelementptr [4 x i8], ptr
// compact: getelementptr [4 x i8], ptr
// CHECK: panic_bounds_check
#[no_mangle]
pub fn compact(state: u64) -> (i64, i64) {
    summarize::<false>(state)
}

// CHECK-LABEL: @read_both(
// CHECK-NOT: getelementptr [4 x i8], ptr
// CHECK: panic_bounds_check
#[no_mangle]
pub fn read_both(state: u64) -> (i64, i64) {
    summarize::<true>(state)
}
