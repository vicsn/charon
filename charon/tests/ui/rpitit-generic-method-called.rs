//@ known-failure
//@ charon-args=--lift-associated-types=*
//! Calling a method whose `impl Trait` has type parameters is an error under
//! `--lift-associated-types`.
pub trait Strategy: Clone {
    fn spawn<F, T>(&self, f: F) -> impl Into<T>
    where
        F: FnOnce(Self) -> T;
}

pub fn use_spawn<S: Strategy>(s: &S) -> u32 {
    s.spawn(|_| 1u32).into()
}
