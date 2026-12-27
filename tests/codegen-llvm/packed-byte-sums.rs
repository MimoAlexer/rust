//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal packed
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[packed] compile-flags: -Cllvm-args=-rust-batch-loops
#![crate_type = "lib"]

// CHECK-LABEL: @weighted(
// normal-NOT: freeze <16 x i8>
// packed: freeze <16 x i8>
// packed: lshr <8 x i16>
// packed: or <8 x i16>
// CHECK: store <16 x i8>
#[no_mangle]
pub fn weighted(a: &[u8; 1026], b: &[u8; 1026], out: &mut [u8; 1024]) {
    for ((x, y), z) in a.windows(3).zip(b.windows(3)).zip(out) {
        let v = x[0] as u16
            + 4 * x[1] as u16
            + 2 * x[2] as u16
            + 2 * y[0] as u16
            + 8 * y[1] as u16
            + 4 * y[2] as u16;
        *z = (v >> 5) as u8;
    }
}

// One row has different weight ratios.
// CHECK-LABEL: @different(
// CHECK-NOT: freeze <16 x i8>
// CHECK: store <16 x i8>
#[no_mangle]
pub fn different(a: &[u8; 1026], b: &[u8; 1026], out: &mut [u8; 1024]) {
    for ((x, y), z) in a.windows(3).zip(b.windows(3)).zip(out) {
        let v = x[0] as u16
            + 4 * x[1] as u16
            + 2 * x[2] as u16
            + 2 * y[0] as u16
            + 8 * y[1] as u16
            + 2 * y[2] as u16;
        *z = (v >> 5) as u8;
    }
}
