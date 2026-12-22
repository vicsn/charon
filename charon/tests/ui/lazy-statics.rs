//@ charon-args=--inline-mut-closures
//! The value of a lazy static is what its initializer returns. The cells of a repeated constant
//! are built by its code.
use std::sync::{LazyLock, OnceLock};

fn init() -> u32 {
    42
}

fn lazy() -> &'static u32 {
    static VALUE: LazyLock<u32> = LazyLock::new(init);
    &VALUE
}

fn once(i: usize) -> &'static u32 {
    static VALUES: [OnceLock<u32>; 2] = [const { OnceLock::new() }; 2];
    VALUES[i].get_or_init(init)
}
