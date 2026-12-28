//@ run-pass
//@ only-x86_64-unknown-linux-gnu
//@ needs-threads
//@ min-llvm-version: 23
//@ compile-flags: -O -Ccodegen-units=1 -Cprefer-dynamic=no -Zverify-llvm-ir
//@ compile-flags: -Cllvm-args=-rust-batch-loops -Cllvm-args=-rust-parallel-rows

const WIDTH: usize = 4096;
const HEIGHT: usize = 1171;

#[inline(never)]
fn filter(src: &[u8], dst: &mut [u8]) {
    for y in 1..HEIGHT - 1 {
        let a = &src[(y - 1) * WIDTH..y * WIDTH];
        let b = &src[y * WIDTH..(y + 1) * WIDTH];
        let c = &src[(y + 1) * WIDTH..(y + 2) * WIDTH];
        let d = &mut dst[y * WIDTH + 1..(y + 1) * WIDTH - 1];
        for (((u, v), w), out) in a.windows(3).zip(b.windows(3)).zip(c.windows(3)).zip(d) {
            let sum = u[0] as u16 + u[1] as u16 + u[2] as u16
                + v[0] as u16 + v[1] as u16 + v[2] as u16
                + w[0] as u16 + w[1] as u16 + w[2] as u16;
            *out = (sum >> 4) as u8;
        }
    }
}

fn main() {
    let len = WIDTH * HEIGHT;
    let input: Vec<u8> = (0..len).map(|i| (i ^ (i >> 7) ^ (i >> 15)) as u8).collect();
    let mut dst = vec![237; len];
    let arg = std::env::args().nth(1);
    let src_len = if arg.as_deref() == Some("short-input") { len - 1 } else { len };
    let dst_len = if arg.as_deref() == Some("short-output") { len - WIDTH - 2 } else { len };
    filter(&input[..std::hint::black_box(src_len)], &mut dst[..std::hint::black_box(dst_len)]);
    for (i, &v) in dst.iter().enumerate() {
        let x = i % WIDTH;
        let y = i / WIDTH;
        let mut expected = 237;
        if x > 0 && x + 1 < WIDTH && y > 0 && y + 1 < HEIGHT {
            let mut s = 0u16;
            for row in y - 1..=y + 1 {
                for col in x - 1..=x + 1 {
                    s += u16::from(input[row * WIDTH + col]);
                }
            }
            expected = (s / 16) as u8;
        }
        assert_eq!(v, expected);
    }
}
