//@ only-x86_64
//@ only-linux
//@ needs-unwind
//@ min-llvm-version: 23
//@ revisions: normal batch
//@ compile-flags: -O -Ccodegen-units=1 -Csymbol-mangling-version=v0 -Zverify-llvm-ir
//@[batch] compile-flags: -Cllvm-args=-rust-batch-loops -Ctarget-feature=-sse4a

#![crate_type = "lib"]

fn walk(data: &[(i32, u32, u32)], node: u32, mask: i64) -> i64 {
    let (value, left, right) = data[node as usize];
    let mut total = i64::from(value) ^ mask;
    if left != 0 {
        total = total.wrapping_add(walk(data, left, mask));
    }
    if right != 0 {
        total = total.wrapping_add(walk(data, right, mask));
    }
    total
}

// CHECK-LABEL: @walk_masks(
// normal-COUNT-4: invoke {{.*}}4walk(
// batch: invoke {{.*}}<4 x i64> {{.*}}4walk.batch(
// batch-NOT: invoke {{.*}}4walk(
#[no_mangle]
pub fn walk_masks(data: Vec<(i32, u32, u32)>, root: u32) -> [i64; 4] {
    [walk(&data, root, 1), walk(&data, root, 3), walk(&data, root, 7), walk(&data, root, 15)]
}

fn choose(data: &[(i32, u32, u32)], node: u32, mask: i64) -> i64 {
    let (value, left, right) = data[node as usize];
    if mask == i64::from(value) {
        return mask;
    }
    let a = if left != 0 { choose(data, left, mask) } else { 0 };
    let b = if right != 0 { choose(data, right, mask) } else { 0 };
    a.wrapping_add(b)
}

// A mask-dependent branch must keep all calls separate.
// CHECK-LABEL: @choose_masks(
// CHECK-COUNT-4: invoke {{.*}}6choose(
#[no_mangle]
pub fn choose_masks(data: Vec<(i32, u32, u32)>, root: u32) -> [i64; 4] {
    [
        choose(&data, root, 1),
        choose(&data, root, 3),
        choose(&data, root, 7),
        choose(&data, root, 15),
    ]
}
