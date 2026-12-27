//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal forward
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[forward] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

struct Record {
    key: i32,
    extra: i32,
}

#[inline(always)]
fn collect(seed: i32, change: bool) -> i64 {
    let n = 100_003;
    let mut data = Vec::with_capacity(n);
    let mut marks = Vec::new();
    for i in 0..n {
        let key = seed.wrapping_mul(i as i32);
        data.push(Record { key, extra: (i % 251) as i32 });
        if i % 17 == 0 {
            marks.push(data.len() - 1);
        }
    }

    if change {
        data[0].key = seed;
    }
    let mut sum = 0i64;
    for item in &data {
        sum = sum.wrapping_add(item.key as i64);
    }
    for i in marks {
        sum = sum.wrapping_add(data[i].extra as i64);
    }
    sum
}

// CHECK-LABEL: @sum_keys(
// normal-NOT: running = phi
// forward: running = phi i64
// CHECK-DAG: store i32
// CHECK-DAG: panic_bounds_check
#[no_mangle]
pub fn sum_keys(seed: i32) -> i64 {
    collect(seed, false)
}

// An intervening store can change a key after the producer finishes.
// CHECK-LABEL: @modified(
// CHECK-NOT: running = phi
// CHECK: load i32
#[no_mangle]
pub fn modified(seed: i32) -> i64 {
    collect(seed, true)
}
