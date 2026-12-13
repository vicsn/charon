//@ charon-args=--lift-associated-types=*
//! Several clauses can reach the same trait predicate. The trait solver guarantees that it has
//! one set of associated types, so we lift them once.
pub trait X {
    type Assoc;
    fn method(&self) -> Self::Assoc;
}
pub trait A: X {}
pub trait B: X {}

pub fn a<T: A>(x: T) -> T::Assoc {
    x.method()
}
pub fn b<T: B>(x: T) -> T::Assoc {
    x.method()
}
pub fn both<T: A + B + Copy>(x: T) -> (T::Assoc, T::Assoc) {
    (a(x), b(x))
}

pub fn len_and_first<I>(elements: I) -> Option<(usize, I::Item)>
where
    I: IntoIterator,
    I::IntoIter: ExactSizeIterator,
{
    let mut it = elements.into_iter();
    let n = it.len();
    it.next().map(|e| (n, e))
}
