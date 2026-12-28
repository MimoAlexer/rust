//@ only-x86_64
//@ min-llvm-version: 23
//@ revisions: normal enabled
//@ compile-flags: -O -Ccodegen-units=1 -Ctarget-feature=+avx2 -Zverify-llvm-ir
//@[enabled] compile-flags: -Cllvm-args=-rust-batch-loops
#![crate_type = "lib"]

struct Pair {
    key: u32,
    count: u32,
}

// An unrolled, vectorized initializer creates many uses of the same
// allocation before the hot loop reaches its first masked lookup.
// CHECK-LABEL: @initialized(
// normal-NOT: @llvm.prefetch
// enabled: call void @llvm.prefetch
#[no_mangle]
pub fn initialized(mut state: u64) -> u64 {
    let mut table: Vec<_> = (0..131072).map(|_| Pair { key: 0, count: 1 }).collect();
    std::hint::black_box([&table[1], &table[3], &table[5], &table[7]]);
    let mut total = 0u64;
    for _ in 0..100_000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let at = ((state >> 16) & 131071) as usize;
        let slot = &mut table[at];
        total += slot.count as u64;
        slot.key = state as u32;
        slot.count += 1;
    }
    total
}
