// The `Sized` proof needed to mention `W<u8>` must not use the where-clause that mentions `W<u8>`.
pub struct W<T>(pub T);
pub trait Op<F> {
    type Out;
}
pub trait Tr<R> {}
pub fn f<F>()
where
    W<u8>: Op<F>,
    u8: Tr<<W<u8> as Op<F>>::Out>,
{
}
