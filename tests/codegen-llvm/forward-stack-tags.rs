//@ only-x86_64
//@ min-llvm-version: 23
//@ compile-flags: -C opt-level=3 -C codegen-units=1 -C panic=abort
#![crate_type = "lib"]

use std::hint::black_box;

#[inline(always)]
fn set(slot: &mut u64, k: u8, a: fn(&mut u64), b: fn(&mut u64)) {
    match k {
        0 => {
            black_box(k);
            *slot = 0;
        }
        1 => {
            black_box(k);
            *slot = 1;
        }
        2 => a(slot),
        _ => b(slot),
    }
}

// CHECK-LABEL: @classify(
// CHECK: load i64, ptr %slot
// CHECK: load i64, ptr %slot
// CHECK: [[TAG:%.*]] = phi i64
// CHECK-SAME: [ {{[01]}},
// CHECK-NOT: load i64, ptr %slot
// CHECK: icmp ne i64 [[TAG]], 0
#[no_mangle]
pub fn classify(k: u8, a: fn(&mut u64), b: fn(&mut u64)) -> bool {
    let mut slot = 2;
    set(&mut slot, k, a, b);
    slot != 0
}

// CHECK-LABEL: @recheck(
// CHECK: call void %change(
// CHECK: load i64, ptr %slot
#[no_mangle]
pub fn recheck(k: u8, a: fn(&mut u64), b: fn(&mut u64), change: fn(&mut u64)) -> bool {
    let mut slot = 2;
    set(&mut slot, k, a, b);
    change(&mut slot);
    slot != 0
}
