//@ min-llvm-version: 23
//@ only-linux
//@ only-x86_64
//@ needs-unwind
//@ revisions: normal batch
//@ compile-flags: -O -Ccodegen-units=1 -Csymbol-mangling-version=v0 -Zverify-llvm-ir
//@[batch] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

fn walk(data: &[(i32, u32, u32)], n: u32, p: i64) -> i64 {
    let (value, left, right) = data[n as usize];
    let mut total = (value as i64) ^ p;
    if left != 0 {
        total = total.wrapping_add(walk(data, left, p));
    }
    if right != 0 {
        total = total.wrapping_add(walk(data, right, p));
    }
    total
}

// CHECK-LABEL: @forest(
// batch: invoke {{.*}}<4 x i64> {{.*}}4walk.batch(
// normal: invoke {{.*}}4walk(
#[no_mangle]
pub fn forest(data: Vec<(i32, u32, u32)>, roots: &[u32], initial: i64) -> i64 {
    let mut total = initial;
    for p in 0..4 {
        for &r in roots {
            total = total.wrapping_add(walk(&data, r, p));
        }
    }
    total
}

// CHECK-LABEL: @varying(
// CHECK-NOT: invoke {{.*}}4walk.batch(
// CHECK: invoke {{.*}}4walk(
#[no_mangle]
pub fn varying(data: Vec<(i32, u32, u32)>, roots: &[u32]) -> i64 {
    let mut total = 0i64;
    for p in 0..4 {
        for &r in roots {
            total = total.wrapping_add(walk(&data, r.wrapping_add(p as u32), p));
        }
    }
    total
}
