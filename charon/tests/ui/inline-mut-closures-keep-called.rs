//@ charon-args=--inline-mut-closures
//@ charon-args=--keep-called-closures
//! The function that defines the closure only calls it: we keep the closure.
fn sum() -> u32 {
    let mut sum = 0;
    let mut add = |x| sum += x;
    add(1);
    add(2);
    sum
}
