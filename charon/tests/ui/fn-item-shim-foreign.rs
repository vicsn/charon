//! The `FnOnce` shim of a function item only calls the function: we give it its body even when the
//! function comes from another crate, whose items are opaque by default.
pub fn first_len(v: Option<&Vec<u32>>) -> usize {
    v.map_or(0, Vec::len)
}

pub fn lens(v: &[Vec<u32>]) -> Vec<usize> {
    v.iter().map(Vec::len).collect()
}
