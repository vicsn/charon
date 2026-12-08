//@ known-failure
// The proof of `u8: Bound<F>` required to mention `W<F>` comes from a where-clause that mentions `W<F>`.
pub trait Bound<F> {}
pub struct W<F>(pub F)
where
    u8: Bound<F>;
pub trait Op {
    type Out;
}
pub trait Tr<F, R>: Bound<F> {}
pub fn f<F>()
where
    W<F>: Op,
    u8: Tr<F, <W<F> as Op>::Out>,
{
}
