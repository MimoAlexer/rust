//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal fold
//@ compile-flags: -O -Ccodegen-units=1 -Cno-vectorize-loops -Cno-vectorize-slp -Zverify-llvm-ir
//@[fold] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

// CHECK-LABEL: @sum_masks(
// normal: xor i
// fold-NOT: xor i
// fold: and i{{32|64}} {{.*}}, -16
// fold: i64 {{.*}}, 120
// fold-NOT: xor i
#[no_mangle]
pub fn sum_masks(input: &[i32], initial: i64) -> i64 {
    let mut total = initial;
    for mask in 0..16 {
        for &value in input {
            total = total.wrapping_add(i64::from(value) ^ mask);
        }
    }
    total
}

// Early returns observe an intermediate value and must retain the scans.
// CHECK-LABEL: @depend(
// CHECK: xor i
#[no_mangle]
pub fn depend(input: &[i32], initial: i64) -> i64 {
    let mut total = initial;
    for mask in 0..16 {
        for &value in input {
            total = total.wrapping_add(i64::from(value) ^ mask);
            if total == 0 {
                return mask;
            }
        }
    }
    total
}
