//@ charon-args=--remove-adt-clauses
//@ charon-args=--lift-associated-types=*
//! Once `--remove-adt-clauses` removed the clauses of an ADT, the parameters that
//! `--lift-associated-types` added for their associated types are unused: we remove them, so that
//! the same type has the same arguments whichever clause supplied the associated types.
use std::marker::PhantomData;

pub trait Family {
    type Peaks: Iterator<Item = u64>;
    fn peaks(size: u64) -> Self::Peaks;
}

pub struct Position<F: Family>(u64, PhantomData<F>);

/// Uses an associated type in a field: its parameter stays.
pub struct Peaks<F: Family>(F::Peaks);

/// Only passes the parameters to `Position`: they are unused too.
pub enum Error<F: Family> {
    Overflow(Position<F>),
    Empty,
}

pub trait Hasher<F: Family> {
    fn digest(&self, pos: Position<F>) -> u64;
}

pub fn digest<F: Family, H: Hasher<F>>(hasher: &H, pos: u64) -> u64 {
    hasher.digest(Position(pos, PhantomData))
}

pub fn peaks<F: Family>(size: u64) -> Peaks<F> {
    Peaks(F::peaks(size))
}
