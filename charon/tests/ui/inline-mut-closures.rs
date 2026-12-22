//@ charon-args=--inline-mut-closures
//! The calls that pass a closure which captures a mutable borrow are inlined, with the closure.
fn apply<F: FnMut(u32)>(mut f: F) {
    f(1);
    f(2);
}

fn sum() -> u32 {
    let mut sum = 0;
    apply(|x| sum += x);
    sum
}
