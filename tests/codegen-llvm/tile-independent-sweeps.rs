//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal tiled unroll batch
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[batch] compile-flags: -Cllvm-args=-rust-batch-loops -Ctarget-feature=-sse4a
//@[tiled] compile-flags: -Cllvm-args=-rust-tile-sweeps
//@[unroll] compile-flags: -Cllvm-args=-rust-tile-sweeps -Ctarget-cpu=x86-64-v3

#![crate_type = "lib"]

// CHECK-LABEL: @pixels(
// normal-NOT: tile.done
// batch: tile.done
// tiled: tile.done
// unroll: tile.done
#[no_mangle]
pub fn pixels(data: &mut [[f32; 5]]) {
    for _ in 0..27 {
        for p in &mut *data {
            p[3] += p[1];
            p[4] = p[4] * 0.5 - p[0];
            if p[4] < -1.0 {
                p[0] += p[4];
                p[1] = -p[1];
            }
        }
    }
}

// A value carried between records makes the outer and inner loops dependent.
// CHECK-LABEL: @carry(
// CHECK-NOT: tile.done
#[no_mangle]
pub fn carry(data: &mut [[f32; 5]], mut prev: f32) -> f32 {
    for _ in 0..27 {
        for p in &mut *data {
            p[3] += prev;
            prev = p[3];
        }
    }
    prev
}

// CHECK-LABEL: @energy(
// batch: sweep.step
// normal-NOT: sweep.step
#[no_mangle]
pub fn energy(items: &mut [[f32; 5]]) {
    for _ in 0..27 {
        for p in &mut *items {
            p[3] += p[1];
            p[4] = p[4] * 0.5 - p[0];
            p[1] += 0.125;
            if p[4] < -1.0 {
                p[3] += p[4];
                p[1] = -p[1];
            }
        }
    }
}
