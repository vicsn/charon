//@ charon-args=--lift-associated-types=_
//! Nothing refers to the GAT: Charon removes it. A GAT that is used is an error.
pub trait Foo {
    type Size: Copy;
}

pub trait Bar {
    type Item<T>: Foo;
}
