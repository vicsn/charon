//@ known-failure
//@ charon-args=--hide-traits=core::fmt::Display --hide-traits=crate::Random
//! Using an item of a hidden trait through a removed clause is an error.
use std::fmt::Display;

pub trait Random {
    type Seed;
    fn random(seed: Self::Seed) -> Self;
}

pub trait Digest: Display + Random {}

pub fn direct<T: Random>(seed: T::Seed) -> T {
    T::random(seed)
}

pub fn via_supertrait<D: Digest>(d: &D, f: &mut std::fmt::Formatter) -> std::fmt::Result {
    d.fmt(f)
}
