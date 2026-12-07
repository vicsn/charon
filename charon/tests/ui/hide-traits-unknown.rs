//@ known-failure
//@ charon-args=--hide-traits=crate::Missing
//! Hiding a trait that doesn't exist is an error.
pub fn foo() {}
