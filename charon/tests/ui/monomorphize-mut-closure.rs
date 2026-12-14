//@ charon-arg=--monomorphize-mut
//! A closure which captures a variable by mutable borrow contains a `&mut`: a generic function
//! called with it is partially monomorphized, like one called with a `&mut T`.
pub struct Secret<T> {
    inner: T,
}

impl<T> Secret<T> {
    pub fn expose<R>(&self, f: impl FnOnce(&T) -> R) -> R {
        f(&self.inner)
    }
}

pub fn commit(acc: &mut u32, x: &u32) {
    *acc = acc.wrapping_add(*x);
}

pub fn run(s: &Secret<u32>, acc: &mut u32) {
    s.expose(|x| commit(acc, x));
}

pub fn run_shared(s: &Secret<u32>, acc: &u32) -> u32 {
    s.expose(|x| x.wrapping_add(*acc))
}
