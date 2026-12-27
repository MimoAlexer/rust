//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal enabled
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[enabled] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

#[inline(always)]
fn walk_inner(values: &[u32], seed: u32, limit: usize, capacity: usize) -> u64 {
    let mut table = vec![0u32; 131072];
    table[..values.len()].copy_from_slice(values);
    let mut queue = Vec::with_capacity(capacity);
    queue.push(seed);
    let mut sum = 0;
    let mut head = 0;
    while head < queue.len() {
        let n = queue[head] as usize;
        head += 1;
        let value = table[n];
        sum += value as u64;
        for i in 0..value as usize {
            let child = table[i];
            if child != 0 && (child as usize) < limit {
                table[i] = 0;
                queue.push(child);
            }
        }
    }
    sum
}

// CHECK-LABEL: @walk(
// normal-NOT: @llvm.prefetch
// enabled: call void @llvm.prefetch
// CHECK: @{{.*}}panic_bounds_check
#[no_mangle]
pub fn walk(values: &[u32], seed: u32, limit: usize) -> u64 {
    walk_inner(values, seed, limit, 65536)
}

// Runtime capacity does not establish a fixed allocation bound.
// CHECK-LABEL: @dynamic(
// CHECK-NOT: call void @llvm.prefetch
#[no_mangle]
pub fn dynamic(values: &[u32], seed: u32, limit: usize) -> u64 {
    walk_inner(values, seed, limit, limit)
}
