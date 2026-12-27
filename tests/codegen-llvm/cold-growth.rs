//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal specialized
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[specialized] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

// Peeling exposes a direct first allocation. Longer inputs still grow.
// CHECK-LABEL: @encode(
// normal-NOT: call {{.*}}@{{.*}}__rust_alloc(
// specialized: call {{.*}}@{{.*}}__rust_alloc(
// specialized: call {{.*}}@{{.*}}__rust_realloc(
// CHECK: ret void
#[no_mangle]
pub fn encode(lengths: &[u32]) -> Vec<String> {
    let mut result = Vec::new();
    for &seed in lengths {
        let n = 1 + (seed % 15) as usize;
        let mut s = String::new();
        let mut r = seed;
        for _ in 0..n {
            r = r.wrapping_mul(1234567).wrapping_add(79);
            s.push((0x40 + ((r >> 22) & 31) as u8) as char);
        }
        result.push(s);
    }
    result
}
