//@ charon-args=--remove-adt-clauses
//@ charon-args=--lift-associated-types=*
//! The declaration of a trait method with a default body returns the associated type of its
//! `impl Trait`, not the type that the default body returns: implementations can override the
//! method. The closures of the default body are not part of the trait declaration.
pub trait Family {
    fn peaks(size: u64) -> impl Iterator<Item = (u64, u32)>;
    fn nodes_to_pin(p: u64) -> impl Iterator<Item = u64> {
        Self::peaks(p).filter(move |&(pos, _)| pos < p).map(|(pos, _)| pos)
    }
}

pub struct Overrides;

impl Family for Overrides {
    fn peaks(size: u64) -> impl Iterator<Item = (u64, u32)> {
        core::iter::once((size, 0))
    }
    fn nodes_to_pin(p: u64) -> impl Iterator<Item = u64> {
        core::iter::once(p)
    }
}

pub fn first<F: Family>(p: u64) -> Option<u64> {
    F::nodes_to_pin(p).next()
}
