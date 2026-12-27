//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal enabled
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[enabled] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

// CHECK-LABEL: @gather(
// normal-NOT: @llvm.prefetch
// enabled: call void @llvm.prefetch
// CHECK: @{{.*}}panic_bounds_check
#[no_mangle]
pub fn gather(table: &[u32], mut state: u64) -> u64 {
    let mut total = 0;
    for _ in 0..100_000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let index = (state >> 16) % 131071;
        total += table[index as usize] as u64;
    }
    total
}

// A future index that would require another table load is ineligible.
// CHECK-LABEL: @dependent(
// CHECK-NOT: call void @llvm.prefetch
#[no_mangle]
pub fn dependent(table: &[u32], mut state: u64) -> u64 {
    let mut total = 0;
    for _ in 0..100_000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let index = (state >> 16) % 131071;
        state = table[index as usize] as u64;
        total += state;
    }
    total
}
