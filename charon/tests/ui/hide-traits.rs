//@ charon-args=--hide-traits=core::fmt::Debug --hide-traits=core::fmt::Display
//@ charon-args=--hide-traits=core::hash::Hash --hide-traits=crate::Random
//! Hidden traits disappear from trait clauses, supertrait bounds and derives, as long as the
//! translated code doesn't use them.
use std::fmt::{Debug, Display};
use std::hash::Hash;

pub trait Random {
    fn random() -> Self;
}

pub trait Digest: Copy + Eq + Debug + Display + Hash + Random {
    const SIZE: usize;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct Sha([u8; 4]);

impl Display for Sha {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        Debug::fmt(self, f)
    }
}

impl Random for Sha {
    fn random() -> Self {
        Sha([4; 4])
    }
}

impl Digest for Sha {
    const SIZE: usize = 4;
}

pub struct Wrapper<D: Digest + Debug>(D);

pub fn same<D: Digest>(a: &Wrapper<D>, b: &D) -> bool
where
    D: Debug,
{
    a.0 == *b && D::SIZE > 0
}

pub fn same_sha(a: &Wrapper<Sha>, b: &Sha) -> bool {
    same(a, b)
}
