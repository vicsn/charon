//@ charon-args=--dissolve-traits=test_crate::Rate
//! The methods of the implementations of `Rate` become functions, and the trait disappears.
trait Rate {
    const COUNT: u32;
    fn count(&self) -> u32;
    fn twice(&self) -> u32 {
        2 * self.count()
    }
}

struct High(u32);

impl Rate for High {
    const COUNT: u32 = 3;
    fn count(&self) -> u32 {
        self.0
    }
}

fn run(high: &High) -> u32 {
    high.twice()
}
