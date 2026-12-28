//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal packed avx2
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[packed] compile-flags: -Cllvm-args=-rust-batch-loops
//@[avx2] compile-flags: -Cllvm-args=-rust-batch-loops -Ctarget-feature=+avx2
#![crate_type = "lib"]

// CHECK-LABEL: @weighted(
// normal-NOT: freeze <16 x i8>
// packed: freeze <16 x i8>
// packed: lshr <8 x i16>
// packed: or <8 x i16>
// avx2: freeze <32 x i8>
// CHECK: store <{{16|32}} x i8>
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
// CHECK-NOT: freeze <{{16|32}} x i8>
// CHECK: store <{{16|32}} x i8>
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

// The packed path corrects the upward rounding of pairwise byte averages.
// CHECK-LABEL: @normalized(
// packed: call <16 x i8> @llvm.x86.sse2.pavg.b
// packed: sub <16 x i8>
// avx2: call <32 x i8> @llvm.x86.avx2.pavg.b
// avx2: sub <32 x i8>
// CHECK: store <{{16|32}} x i8>
#[no_mangle]
pub fn normalized(a: &[u8; 1026], b: &[u8; 1026], out: &mut [u8; 1024]) {
    for ((x, y), z) in a.windows(3).zip(b.windows(3)).zip(out) {
        let v = x[0] as u16
            + 2 * x[1] as u16
            + x[2] as u16
            + y[0] as u16
            + 2 * y[1] as u16
            + y[2] as u16;
        *z = (v >> 3) as u8;
    }
}
