//@ known-failure
//@ charon-args=--lift-associated-types=_
//! See `issue-1068-gat-with-assoc-ty`: here a function uses the GAT.
pub trait Foo {
    type Size: Copy;
}

pub trait Bar {
    type Item<T>: Foo;
}

pub fn used<B: Bar>(_: B::Item<u32>) {}
