//@ only-x86_64
//@ only-64bit
//@ min-llvm-version: 23
//@ compile-flags: -C opt-level=3 -C codegen-units=1 -C panic=abort
#![crate_type = "lib"]

// Both iterations should be visible after unrolling. The second probe
// still depends on the first result and its index must be checked.
// CHECK-LABEL: @scan(
// CHECK-DAG: call {{.*}} %visit(
// CHECK-DAG: call {{.*}} %visit(
// CHECK-DAG: call void {{.*}}panic_bounds_check
#[no_mangle]
pub fn scan(pair: &[u32; 2], data: &[u8], visit: fn(usize) -> usize) -> usize {
    let mut best = 0;
    for &i in pair {
        let p = i as usize;
        if data[p.wrapping_add(best)] == 0 {
            continue;
        }
        if p == 0 {
            continue;
        }
        let length = visit(p);
        if length >= 4 && length > best {
            best = length;
        }
    }
    best
}
