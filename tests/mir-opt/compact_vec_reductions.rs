//@ test-mir-pass: CompactVecReductions
//@ compile-flags: -O -Zmir-enable-passes=+InstSimplify-before-inline,+CompactVecReductions

#![crate_type = "lib"]

enum Entry {
    Value(i32),
    Text(String),
}

// CHECK-LABEL: fn total(
// CHECK: push_reduced::<Entry
// CHECK-SAME: const false
// CHECK: push_reduced::<Entry
// CHECK-SAME: const true
pub fn total(xs: &[i32]) -> (usize, i64) {
    let mut entries = Vec::new();
    for &x in xs {
        if x > 0 {
            entries.push(Entry::Value(x));
        } else {
            entries.push(Entry::Text(String::new()));
        }
    }

    let mut sum = 0i64;
    for entry in &entries {
        sum += match entry {
            Entry::Value(x) => *x as i64,
            Entry::Text(s) => s.len() as i64,
        };
    }
    (entries.len(), sum)
}

// CHECK-LABEL: fn escape(
// CHECK-NOT: push_reduced
// CHECK: return;
pub fn escape(xs: &[i32]) -> i64 {
    let mut entries = Vec::new();
    for &x in xs {
        entries.push(Entry::Value(x));
    }
    std::hint::black_box(&entries);

    let mut sum = 0i64;
    for entry in &entries {
        sum += match entry {
            Entry::Value(x) => *x as i64,
            Entry::Text(s) => s.len() as i64,
        };
    }
    sum
}
