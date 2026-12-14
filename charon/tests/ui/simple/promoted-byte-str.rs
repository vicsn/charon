//! A reference to a constant array, e.g. a byte string literal, may outlive the function: we
//! put the array in a global rather than in a local which dies when the function returns.
pub fn label() -> &'static [u8] {
    b"abc"
}

pub fn label_array() -> &'static [u8; 3] {
    b"abc"
}

pub fn pick(b: bool) -> &'static [u8] {
    if b { b"yes" } else { b"no" }
}

pub fn first() -> u8 {
    let a: &[u8; 2] = &[1, 2];
    a[0]
}
