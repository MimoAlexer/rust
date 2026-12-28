//@ min-llvm-version: 23
//@ revisions: normal folded
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[folded] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

// CHECK-LABEL: @checked_input(
// normal-NOT: repeated.sum
// folded: repeated.sum = mul i64 {{.*}}, 5
// CHECK: panic_bounds_check
#[no_mangle]
pub fn checked_input(input: &[u32], values: &[i32]) -> i64 {
    let mut total = 0i64;
    for _ in 0..5 {
        for &idx in input {
            total = total.wrapping_add(values[idx as usize] as i64);
        }
    }
    total
}

// CHECK-LABEL: @varying(
// CHECK-NOT: repeated.sum
#[no_mangle]
pub fn varying(input: &[i32]) -> i64 {
    let mut total = 0i64;
    for pass in 0..5 {
        for &v in input {
            total = total.wrapping_add((v ^ pass) as i64);
        }
    }
    total
}

// CHECK-LABEL: @subtotal(
// normal: add i64 {{.*}}, %extra
// folded: [[SCALED:%.*]] = mul i64 {{.*}}, 5
// folded: ret i64 [[SCALED]]
// CHECK: panic_bounds_check
#[no_mangle]
pub fn subtotal(input: &[u32], values: &[i32], extra: i64) -> i64 {
    let mut total = 0i64;
    for _ in 0..5 {
        for &idx in input {
            total = total.wrapping_add(values[idx as usize] as i64);
        }
        total = total.wrapping_add(extra);
    }
    total
}

// CHECK-LABEL: @variable_subtotal(
// CHECK-NOT: mul i64 {{.*}}, 5
#[no_mangle]
pub fn variable_subtotal(input: &[u32], values: &[i32]) -> i64 {
    let mut total = 0i64;
    for pass in 0..5 {
        for &idx in input {
            total = total.wrapping_add(values[idx as usize] as i64);
        }
        total = total.wrapping_add(pass);
    }
    total
}
