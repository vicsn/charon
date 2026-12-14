//@ charon-args=--lift-associated-types=*
//! The `impl Trait` returned by a method with type parameters is an associated type with type
//! parameters, which `--lift-associated-types` can't express. Such a method is hidden, with its
//! associated type, unless it is called.
pub trait Strategy: Clone {
    fn spawn<F, T>(&self, f: F) -> impl Into<T>
    where
        F: FnOnce(Self) -> T;
    fn run(&self, x: u32) -> u32 {
        x
    }
    fn iter(&self) -> impl Iterator<Item = u32> {
        core::iter::once(self.run(0))
    }
}

#[derive(Clone)]
pub struct Seq;

impl Strategy for Seq {
    fn spawn<F, T>(&self, f: F) -> impl Into<T>
    where
        F: FnOnce(Self) -> T,
    {
        f(self.clone())
    }
}

pub fn use_run<S: Strategy>(s: &S) -> u32 {
    s.run(1)
}

pub fn use_seq() -> u32 {
    use_run(&Seq)
}
