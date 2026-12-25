//@ charon-args=--remove-unused-clauses-of=crate::Trimmed
//! `--remove-unused-clauses-of` only removes the clauses of the items it names.
trait Tr {}

struct Trimmed<T: Tr>(T);

struct Kept<T: Tr>(T);

fn use_them<T: Tr>(x: T, y: T) -> (Trimmed<T>, Kept<T>) {
    (Trimmed(x), Kept(y))
}
