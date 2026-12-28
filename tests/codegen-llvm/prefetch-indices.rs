//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal enabled
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[enabled] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

// CHECK-LABEL: @fixed(
// normal-NOT: @llvm.prefetch
// enabled: call void @llvm.prefetch
#[no_mangle]
pub fn fixed(mut state: u64) -> u64 {
    let mut table = vec![0u32; 131072];
    table[0] = state as u32;
    let mut total = 0;
    for _ in 0..100_000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let index = (state >> 16) & 131071;
        total += table[index as usize] as u64;
    }
    total
}

// A dynamic index comparison alone cannot establish the allocation's extent.
// CHECK-LABEL: @dynamic(
// CHECK-NOT: call void @llvm.prefetch
// CHECK: @{{.*}}panic_bounds_check
// CHECK-NOT: call void @llvm.prefetch
#[no_mangle]
pub fn dynamic(table: &[u32], mut state: u64) -> u64 {
    let mut total = 0;
    for _ in 0..100_000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let index = (state >> 16) % 131071;
        total += table[index as usize] as u64;
    }
    total
}

// A prediction must never require a speculative read from the table.
// CHECK-LABEL: @dependent(
// CHECK-NOT: call void @llvm.prefetch
#[no_mangle]
pub fn dependent(mut state: u64) -> u64 {
    let mut table = vec![0u32; 131072];
    table[0] = state as u32;
    let mut total = 0;
    for _ in 0..100_000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let index = (state >> 16) & 131071;
        state = table[index as usize] as u64;
        total += state;
    }
    total
}

// Recurrence results may be cached, but each access still depends on the
// current bounds check. No table loads are issued in the priming loop.
// CHECK-LABEL: @indexed_strings(
// normal-NOT: @llvm.prefetch
// enabled: prime:
// enabled-NOT: load
// enabled: udiv i64
// enabled-NOT: load
// enabled: store i64
// enabled-NOT: load
// enabled: br i1
// enabled: load i64, ptr
// enabled: call void @llvm.prefetch
// CHECK: @{{.*}}panic_bounds_check
#[no_mangle]
pub fn indexed_strings(mut state: u64, size: usize, n: usize) -> String {
    let mut values = Vec::new();
    for x in 0..size {
        values.push(x.to_string());
    }
    let mut text = String::new();
    for _ in 0..n.max(1) {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let r = state % 131071;
        text.push_str(&values[(r * r / 131071) as usize]);
        text.push('_');
    }
    text
}
