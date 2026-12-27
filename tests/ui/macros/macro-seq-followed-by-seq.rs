//@ check-pass
// Test of allowing two sequences repetitions in a row,
// functionality added as byproduct of RFC amendment #1384
//   https://github.com/rust-lang/rfcs/pull/1384

// Old version of Rust would reject this macro definition, even though
// there are no local ambiguities (the initial `banana` and `orange`
// tokens are enough for the expander to distinguish which case is
// intended).
macro_rules! foo {
    ( $(banana $a:ident)* $(orange $b:tt)* ) => { };
}

// Matching each identifier probes the second sequence for ambiguity.
macro_rules! split {
    ($($left:ident)* $(; $right:ident)*) => {
        ([$(stringify!($left)),*], [$(stringify!($right)),*])
    };
}

fn main() {
    let _: ([&str; 2], [&str; 0]) = split!(a b);
    let _: ([&str; 2], [&str; 1]) = split!(a b; c);

    foo!( banana id1 banana id2
          orange hi  orange (hello world) );
}
