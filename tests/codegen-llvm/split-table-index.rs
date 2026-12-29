//@ only-x86_64
//@ only-64bit
//@ min-llvm-version: 23
//@ compile-flags: -C opt-level=3 -C codegen-units=1
#![crate_type = "lib"]

// CHECK-LABEL: @walk(
// CHECK-DAG: [[INDEX:%.*]] = zext i32 {{.*}} to i64
// CHECK-DAG: [[BYTE:%.*]] = zext i8 {{.*}} to i64
// CHECK: [[SUM:%.*]] = add {{.*}}i64
// CHECK: icmp {{(samesign )?}}ult i64 [[SUM]],
// CHECK: [[BASE:%.*]] = getelementptr {{.*}}, ptr %table.0, i64 [[BYTE]]
// CHECK: getelementptr inbounds {{.*}}, ptr [[BASE]], i64 [[INDEX]]
// CHECK: panic_bounds_check
#[no_mangle]
pub fn walk(table: &[u32], input: &[u8], mut current: u32) -> u32 {
    for &byte in input {
        current = table[current as usize + byte as usize];
    }
    current
}

// An independent gather should continue to reuse the bounds-checked index.
// CHECK-LABEL: @zip_gather(
// CHECK: [[SUM:%.*]] = add {{.*}}i64
// CHECK: icmp {{(samesign )?}}ult i64 [[SUM]],
// CHECK: getelementptr inbounds {{.*}}, ptr %table.0, i64 [[SUM]]
#[no_mangle]
pub fn zip_gather(table: &[u32], indices: &[u32], bytes: &[u8]) -> u32 {
    let mut sum = 0u32;
    for (&index, &byte) in indices.iter().zip(bytes) {
        sum = sum.wrapping_add(table[index as usize + byte as usize]);
    }
    sum
}
