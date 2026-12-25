//@ charon-args=--exclude=crate::Shape::draw
//! `--exclude` hides a method from a trait and from its implementations.
trait Shape {
    fn area(&self) -> u32;
    fn draw(&self);
}

struct Square(u32);

impl Shape for Square {
    fn area(&self) -> u32 {
        self.0
    }
    fn draw(&self) {}
}

fn use_it<T: Shape>(x: &T) -> u32 {
    x.area()
}

fn main() {
    let _ = use_it(&Square(2));
}
