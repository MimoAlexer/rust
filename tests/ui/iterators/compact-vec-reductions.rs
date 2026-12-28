//@ run-pass
//@ needs-unwind
//@ revisions: normal compact
//@ compile-flags: -O -Zvalidate-mir
//@[compact] compile-flags: -Zmir-enable-passes=+CompactVecReductions

use std::cell::Cell;
use std::panic::catch_unwind;

#[repr(i8)]
enum Entry {
    Pair(i16, u8) = -6,
    Mark = 3,
    Text(i16, String) = 9,
}

#[inline(never)]
fn reduce(values: &[i16], passes: u8, name: &str) -> (usize, i64) {
    let mut entries = Vec::new();
    for &value in values {
        if value < 0 {
            entries.push(Entry::Pair(value, 3));
        } else if value == 0 {
            entries.push(Entry::Mark);
        } else {
            entries.push(Entry::Text(value, name.to_owned()));
        }
    }

    let mut total = 11_i64;
    for _ in 0..passes {
        for entry in &entries {
            total += match entry {
                Entry::Pair(a, b) => *a as i64 + *b as i64,
                Entry::Mark => 1,
                Entry::Text(id, text) => *id as i64 + text.len() as i64 + text.as_bytes()[0] as i64,
            };
        }
    }
    (entries.len(), total)
}

// The retained arm must observe the contribution from the preceding marker.
#[inline(never)]
fn observes_total() -> i64 {
    let mut entries = Vec::new();
    for i in 0..3 {
        if i == 1 {
            entries.push(Entry::Text(0, String::new()));
        } else {
            entries.push(Entry::Mark);
        }
    }
    let mut total = 1_i64;
    for entry in &entries {
        total += match entry {
            Entry::Mark => 2,
            Entry::Pair(a, b) => *a as i64 + *b as i64,
            Entry::Text(_, text) => total + text.len() as i64,
        };
    }
    total
}

thread_local! {
    static DROPS: Cell<u32> = const { Cell::new(0) };
}

enum Tracked {
    Number(i32),
    Text(String),
}

impl Drop for Tracked {
    fn drop(&mut self) {
        DROPS.set(DROPS.get() + 1);
    }
}

#[inline(never)]
fn observes_drop() -> (i64, u32) {
    let mut entries = Vec::new();
    for i in 0..4 {
        if i % 2 == 0 {
            entries.push(Tracked::Number(i));
        } else {
            entries.push(Tracked::Text(String::from("a")));
        }
    }
    let mut total = 1_i64;
    for entry in &entries {
        total += match entry {
            Tracked::Number(n) => *n as i64,
            Tracked::Text(text) => text.len() as i64,
        };
    }
    (total, DROPS.get())
}

fn main() {
    assert_eq!(reduce(&[], 3, ""), (0, 11));
    assert_eq!(reduce(&[-8, 0, -8, 0, -8, 0], 3, ""), (6, -25));
    assert_eq!(reduce(&[1, 5], 1, "a"), (2, 213));
    assert_eq!(reduce(&[-8, 1, 0, -8, 5], 2, "a"), (5, 397));
    assert_eq!(reduce(&[0, 1], 0, ""), (2, 11));
    assert!(catch_unwind(|| reduce(&[0, 1], 1, "")).is_err());

    assert_eq!(observes_total(), 8);
    assert_eq!(observes_drop(), (5, 0));
    assert_eq!(DROPS.get(), 4);
}
