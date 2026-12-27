//@ min-llvm-version: 23
//@ only-x86_64
//@ revisions: normal enabled
//@ compile-flags: -O -Ccodegen-units=1 -Zverify-llvm-ir
//@[enabled] compile-flags: -Cllvm-args=-rust-batch-loops

#![crate_type = "lib"]

struct Bucket<'a> {
    key: &'a [u8],
    hits: u32,
}

// CHECK-LABEL: @frequencies(
// normal-NOT: @llvm.prefetch
// enabled: call void @llvm.prefetch
#[no_mangle]
pub fn frequencies(input: &[&[u8]]) -> (usize, u64) {
    frequencies_impl(input, 1)
}

// A non-unit stride does not guarantee that the probe visits all entries.
// CHECK-LABEL: @alternate(
// CHECK-NOT: call void @llvm.prefetch
#[no_mangle]
pub fn alternate(input: &[&[u8]]) -> (usize, u64) {
    frequencies_impl(input, 2)
}

#[inline(always)]
fn frequencies_impl(input: &[&[u8]], step: usize) -> (usize, u64) {
    let mut table: Vec<_> = (0..2048).map(|_| Bucket { key: &[], hits: 0 }).collect();
    let mut count = 0usize;
    for &slice in input {
        let mut h = 27u64;
        for &b in slice {
            h = h.wrapping_mul(997).wrapping_add(b as u64);
        }
        let mut i = h as usize & 2047;
        loop {
            let item = &mut table[i];
            if item.hits == 0 {
                item.key = slice;
                item.hits = 1;
                count += 1;
                break;
            }
            if item.key == slice {
                item.hits += 1;
                break;
            }
            i = (i + step) & 2047;
        }
    }
    let mut sum = 0u64;
    for b in &table {
        sum = sum.wrapping_mul(29).wrapping_add(u64::from(b.hits)).wrapping_add(b.key.len() as u64);
    }
    (count, sum)
}
