# Charon transformations

Charon has options to make the generated code easier to use. Some are currently not optional but
could be made so on request.

## Control-flow reconstruction

The MIR we get from rustc is a control-flow graph (CFG), where control-flow happens with gotos that
can jump arbitrarily around the code.

Charon by default transforms this CFG into structured control-flow, i.e. with nested
`match`/`if`/`loop` constructs.

To turn this off, pass `--ullbc` to `charon` (ULLBC stands for Unstructured LLBC).

## `--hide-marker-traits`

This option removes mentions of the following built-in traits from the output crate:
- `core::marker::Sized`
- `core::marker::Tuple`
- `core::marker::Send`
- `core::marker::Sync`
- `core::marker::Unpin`

This is a convenience option, meant to reduce noise for Charon consumers that output user-readable
things.

Note that for historical reasons Charon removes mentions of the `Allocator` trait regardless of this
setting. This should eventually be changed, open an issue if you have a need for it.

Note that today this is implemented by calling `IndexMap::remove` to remove the entry in the
`trait_clauses`/`trait_refs` vectors. This abuses the confusion between newtype-indexed vectors and
newtype-indexed maps we have in Charon, which can cause annoying footguns. See
https://github.com/AeneasVerif/charon/issues/490.

## `--hide-traits`

This option takes a pattern, and removes mentions of the matching traits from the output crate the
same way `--hide-marker-traits` does: trait clauses and supertrait bounds on these traits disappear,
and the traits and their impls are not translated. This is meant for traits that the translated
code requires but never actually uses, e.g. `Debug` or `Hash` bounds on a type parameter. The
pattern must use the path where the trait is defined, e.g. `core::fmt::Debug` rather than
`std::fmt::Debug`: the clauses are found either way, but the trait and its impls are hidden by
name.

Using an item of a hidden trait through a removed clause (e.g. calling `x.fmt(f)` on `x: T` with
`T: Display` hidden) is an error, so hiding a trait cannot silently drop a dependency of the
translated code. Uses inside bodies that aren't translated (e.g. opaque functions) are not checked.

Uses through a concrete implementation are translated: the items of a hidden trait and of its
implementations become free items. A provided method or a default const of the trait (e.g.
`Unauthorized {}.abi_encode()`) is an opaque function generic over `Self`, without the
`Self: Trait` clause. An item of an implementation (e.g. `<Foo as Trait>::CONST` or an overriding
method) is named after the implementing type, like an inherent item (`crate::{Foo}::CONST`), and is
translated like any other item. This lets a crate call such methods on concrete types while the
trait itself, e.g. one whose generic associated types a backend cannot translate, stays hidden.

## `--remove-associated-types`

This option takes a pattern, and transforms the associated types of all the traits that match the
pattern. This transforms code like:
```rust
trait Iterator {
  type Item;
  fn next(&mut self) -> Option<Self::Item>;
}
fn use_iterator<I: Iterator>(it: I) { ... }
```
into:
```rust
trait Iterator<Item> {
  fn next(&mut self) -> Option<Item>;
}
fn use_iterator<I: Iterator<Clause0Item>, Clause0Item>(it: I) { ... }
```

This transformation has limitations:
- GATs cannot be transformed this way;
- Some recursive traits cannot be transformed this way, e.g.:
```rust
trait Bar {
    type BarTy;
}
trait Foo {
    type FooTy: Foo + Bar;
}
// becomes:
trait Bar<BarTy> {}
trait Foo {
    type FooTy: Foo + Bar<Self::FooTy_BarTy>;
    // We need to supply an argument to `Bar` but we can't add a type parameter, so we add a
    // new associated type.
    type FooTy_BarTy;
}
```
- We're currently missing assoc type information to transform `dyn Trait` (https://github.com/AeneasVerif/charon/issues/123).
- We currently don't track bound lifetimes in quantified clauses properly (https://github.com/AeneasVerif/charon/issues/534).
- Type aliases don't have the correct clauses in scope (https://github.com/AeneasVerif/charon/issues/531).
- We don't take into account unicity of trait implementations. This means we won't detect type
  equalities due to the same trait predicate appearing twice, or a trait predicate coinciding with
  an existing trait impl. See the `dictionary_passing_style_woes.rs` test file for an example.

## Make implied bounds explicit

WIP: https://github.com/AeneasVerif/charon/issues/585
