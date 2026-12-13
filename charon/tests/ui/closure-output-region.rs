//! Rustc erases the regions of a closure signature that are not higher-ranked. The output of a
//! closure may borrow from its inputs and from its captured state, so their regions outlive the
//! regions of the output.
pub fn second<'a>(x: &'a (u64, u32)) -> &'a u32 {
    let c = |p: &'a (u64, u32)| &p.1;
    c(x)
}

pub fn seconds(xs: &[(u64, u32)]) -> Vec<&u32> {
    xs.iter().map(|(_, e)| e).collect()
}

pub fn captured<'a>(v: &'a Vec<u8>) -> &'a [u8] {
    let c = |n: usize| &v[..n];
    c(1)
}
