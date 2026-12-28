//@ run-pass
//@ revisions: normal compact
//@ compile-flags: -O -Zvalidate-mir
//@[compact] compile-flags: -Zmir-enable-passes=+CompactVecReductions

use std::hint::black_box;

#[inline(never)]
fn build(seed: u64) -> (Vec<u16>, u64) {
    const SIDE: i64 = 32;
    let mut buffer = Vec::new();
    let mut state = seed;
    for _ in 0..SIDE * SIDE {
        state = state.rotate_left(9) ^ 1;
        buffer.push(0);
    }
    (buffer, state)
}

#[inline(never)]
fn reads_length() -> (Vec<u8>, usize) {
    let mut buffer = Vec::new();
    let mut sum = 0;
    for _ in 0..64usize {
        buffer.push(0);
        sum += buffer.len();
    }
    (buffer, sum)
}

#[inline(never)]
fn stops_early(stop: usize) -> Vec<i32> {
    let mut buffer = Vec::new();
    for i in 0..64usize {
        if i == stop {
            break;
        }
        buffer.push(0);
    }
    buffer
}

#[inline(never)]
fn extra_cases() {
    let mut wide = Vec::new();
    for _ in 0..8u64 {
        wide.push(0u128);
    }
    assert_eq!(wide.capacity(), 8);
    assert_eq!(wide, [0; 8]);

    let mut uneven = Vec::new();
    for _ in 0..9usize {
        uneven.push(0u8);
    }
    assert_eq!(uneven.capacity(), 16);
    assert_eq!(uneven, [0; 9]);

    let mut offset = Vec::new();
    for _ in 9..16i64 {
        offset.push(0u8);
    }
    assert_eq!(offset, [0; 7]);

    let mut empty = Vec::new();
    for _ in 0..-8i64 {
        empty.push(0u8);
    }
    assert!(empty.is_empty());
}

fn main() {
    extra_cases();
    let (buffer, state) = build(black_box(22));
    assert_eq!(buffer, [0; 1024]);
    assert_eq!(buffer.capacity(), 1024);
    assert_eq!(state, 22);
    let (buffer, sum) = reads_length();
    assert_eq!(buffer, [0; 64]);
    assert_eq!(sum, 64 * 65 / 2);
    assert_eq!(stops_early(black_box(19)), [0; 19]);
}
