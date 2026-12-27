//@ min-llvm-version: 23
//@ revisions: normal peel never
//@ compile-flags: -O -Ccodegen-units=1 -Csymbol-mangling-version=v0 -Zverify-llvm-ir
//@[peel] compile-flags: -Cllvm-args=-rust-peel-recursion
//@[never] compile-flags: -Cllvm-args=-rust-peel-recursion

#![crate_type = "lib"]

// CHECK-LABEL: define internal {{.*}}@{{.*}}4walk(
// normal-COUNT-2: call {{.*}}4walk(
// peel-COUNT-4: call {{.*}}4walk(
// never-COUNT-2: call {{.*}}4walk(
// CHECK-NOT: call {{.*}}4walk(
#[cfg_attr(never, inline(never))]
fn walk(data: &[u32], n: u32) -> u64 {
    if n == 0 {
        return 1;
    }
    let left = data[n as usize];
    let a = walk(data, left);
    let b = walk(data, n - left);
    a * b + 1
}

// CHECK-LABEL: @root(
#[no_mangle]
pub fn root(data: &[u32], n: u32) -> u64 {
    walk(data, n)
}
