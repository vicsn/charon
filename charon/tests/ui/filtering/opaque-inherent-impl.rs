//@ charon-args=--opaque crate::{crate::Key}::add
//@ charon-args=--opaque crate::{_}::get
//@ charon-args=--opaque {crate::Key}::mk
//@ charon-args=--exclude crate::{crate::Key}::excluded
//@ charon-args=--opaque crate::{crate::Gen<u8>}
//@ charon-args=--include core::num::{u32}::wrapping_add
//@ charon-args=--include core::slice::{Slice<_>}::len
// The patterns can't contain spaces here, hence no `impl ...` syntax.
pub struct Key {
    pub g: u32,
}

impl Key {
    // Opaque through a pattern that names the inherent impl block by its self type.
    pub fn add(&self, x: u32) -> u32 {
        x + self.g
    }
    // Opaque through a pattern that matches any impl block.
    pub fn get(&self) -> u32 {
        self.g
    }
    // Opaque through a pattern that starts with the impl block. The closure escapes, so its
    // `call_once` gets translated; the pattern covers it too.
    pub fn mk(&self) -> impl FnOnce(u32) -> u32 {
        let g = self.g;
        move |y| g + y
    }
    pub fn excluded(&self) -> u32 {
        self.g
    }
    pub fn transparent(&self) -> u32 {
        self.g
    }
}

pub struct Gen<T>(pub T);

// The pattern gives the type argument: it matches this block only. The block is opaque, so we
// translate its method only because `use_gen` calls it.
impl Gen<u8> {
    pub fn on_u8(&self) -> u8 {
        self.0
    }
}

impl Gen<bool> {
    pub fn on_bool(&self) -> bool {
        self.0
    }
}

impl<T> Gen<T> {
    pub fn on_any(&self) -> &T {
        &self.0
    }
}

// The inherent impls of builtin types can be named too. These two methods are foreign, hence
// opaque without the `--include` options.
pub fn use_builtin(x: u32, s: &[u32]) -> usize {
    x.wrapping_add(1) as usize + s.len()
}

pub fn use_gen(a: &Gen<u8>) -> u8 {
    a.on_u8()
}

pub fn use_mk(k: &Key) -> u32 {
    k.mk()(1)
}
