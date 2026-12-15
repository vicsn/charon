//@ charon-args=--lift-associated-types=*
//! A method with a default body whose return type nests an `impl Trait` that captures a lifetime
//! (e.g. reth's `BlockBody::recover_transactions_ref`) is hidden: its signature, which Charon
//! can't translate, must not make the whole trait fail.
pub trait Body {
    fn items(&self) -> &[u32];
    fn checked_iter(&self) -> Result<impl Iterator<Item = &u32> + '_, ()> {
        Ok(self.items().iter())
    }
}

pub struct Vecs(pub Vec<u32>);

impl Body for Vecs {
    fn items(&self) -> &[u32] {
        &self.0
    }
}

pub fn first<B: Body>(b: &B) -> Option<u32> {
    b.items().first().copied()
}
