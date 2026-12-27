//@ charon-args=--fold-constant-branches
// The code that a constant disables is not translated, even when the condition calls functions that
// are not `const fn`. This is how `tracing` compiles its events out with its feature `max_level_off`.
#![feature(core_intrinsics, const_eval_select)]
#![allow(internal_features)]
use std::cell::Cell;
use std::cmp::Ordering;

#[repr(usize)]
#[derive(Clone, Copy)]
pub enum Level {
    Error = 0,
    Debug = 1,
}
pub struct LevelFilter(Option<Level>);

fn filter_as_usize(x: &Option<Level>) -> usize {
    match x {
        Some(level) => *level as usize,
        None => Level::Debug as usize + 1,
    }
}

impl PartialEq<LevelFilter> for Level {
    fn eq(&self, other: &LevelFilter) -> bool {
        filter_as_usize(&other.0) == *self as usize
    }
}
// Uses the provided method `le`, which passes a function to a generic one.
impl PartialOrd<LevelFilter> for Level {
    fn partial_cmp(&self, other: &LevelFilter) -> Option<Ordering> {
        Some(filter_as_usize(&other.0).cmp(&(*self as usize)))
    }
}

const fn static_max_level() -> LevelFilter {
    if cfg!(debug_assertions) && !cfg!(debug_assertions) {
        LevelFilter(Some(Level::Error))
    } else {
        LevelFilter(None)
    }
}
pub const STATIC_MAX_LEVEL: LevelFilter = static_max_level();

unsafe extern "C" {
    fn log(x: u32);
}

/// Only returns `x`.
pub fn event(x: u32) -> u32 {
    let enabled = Level::Debug <= STATIC_MAX_LEVEL && x > 3;
    if enabled {
        unsafe { log(x) };
    }
    x
}

/// Returns 2.
pub fn known_match() -> u32 {
    match (Level::Debug, 3u8) {
        (Level::Error, _) => 1,
        (Level::Debug, 3) => 2,
        _ => 3,
    }
}

// The rest does not change.

pub fn not_constant(x: bool) -> u32 {
    let mut b = true;
    if x {
        b = false;
    }
    if b { 1 } else { 2 }
}

fn has_effect(x: &mut u32) -> bool {
    *x += 1;
    true
}
pub fn effect(x: &mut u32) -> u32 {
    if has_effect(x) { 1 } else { 2 }
}

fn panics() -> bool {
    panic!()
}
pub fn may_panic() -> u32 {
    if panics() { 1 } else { 2 }
}

fn diverges() -> bool {
    loop {}
}
pub fn may_diverge() -> u32 {
    if diverges() { 1 } else { 2 }
}

pub fn generic<const N: usize>() -> u32 {
    if N == 4 { 1 } else { 2 }
}

// These depend on the target.

pub fn pointer_bits() -> u32 {
    if usize::BITS == 64 { 1 } else { 2 }
}
pub fn pointer_size() -> u32 {
    if size_of::<usize>() == 8 { 1 } else { 2 }
}
pub fn pointer_max() -> u32 {
    if usize::MAX > 0xffff_ffff { 1 } else { 2 }
}
pub fn pointer_overflow() -> u32 {
    const LARGE: usize = 1 << 31;
    if LARGE + LARGE > 0 { 1 } else { 2 }
}

// These change through shared borrows.

pub fn cell() -> u32 {
    let c = Cell::new(false);
    c.set(true);
    if c.into_inner() { 1 } else { 2 }
}
pub struct Flag {
    set: Cell<bool>,
    on: bool,
}
const FLAG: Flag = Flag {
    set: Cell::new(false),
    on: true,
};
pub fn cell_in_constant() -> u32 {
    let f = FLAG;
    f.set.set(f.on);
    if f.set.into_inner() { 1 } else { 2 }
}

// The value is moved: to remove the call would drop it.
pub struct Bomb(u8);
impl Drop for Bomb {
    fn drop(&mut self) {
        panic!()
    }
}
fn forget(x: Bomb) -> bool {
    std::mem::forget(x);
    true
}
pub fn moved() -> u32 {
    let x = Bomb(42);
    if forget(x) { 1 } else { 2 }
}

// The function returns `true` in constants, and `false` elsewhere.
const fn in_constant() -> bool {
    true
}
fn at_runtime() -> bool {
    false
}
const fn is_constant() -> bool {
    std::intrinsics::const_eval_select((), in_constant, at_runtime)
}
const IS_CONSTANT: bool = is_constant();
pub fn eval_select() -> u32 {
    if IS_CONSTANT { 1 } else { 2 }
}
pub const EVAL_SELECT: u32 = if is_constant() { 1 } else { 2 };
pub const fn eval_select_const_fn() -> u32 {
    if is_constant() { 1 } else { 2 }
}
pub fn eval_select_at_runtime() -> u32 {
    if is_constant() { 1 } else { 2 }
}

// These depend on the target too.

fn const_param<const B: bool>() -> bool {
    B
}
pub fn pointer_const_param() -> u32 {
    if const_param::<{ usize::BITS == 64 }>() { 1 } else { 2 }
}
pub trait Known {
    const VALUE: bool;
}
pub struct Is64<const B: bool>;
impl Known for Is64<true> {
    const VALUE: bool = true;
}
impl Known for Is64<false> {
    const VALUE: bool = false;
}
pub trait Alias {
    type Out: Known;
}
impl Alias for u8 {
    type Out = Is64<{ usize::BITS == 64 }>;
}
pub fn pointer_impl() -> u32 {
    if <Is64<{ usize::BITS == 64 }>>::VALUE { 1 } else { 2 }
}
pub fn pointer_alias() -> u32 {
    if <<u8 as Alias>::Out as Known>::VALUE { 1 } else { 2 }
}
#[repr(u8)]
pub enum Discr {
    A = usize::BITS as u8,
    B,
}
pub fn pointer_discriminant() -> u32 {
    let a = Discr::B;
    if a as u8 == 65 { 1 } else { 2 }
}
pub fn pointer_cast() -> u32 {
    if (4294967296u64 as usize) == 0 { 1 } else { 2 }
}
pub fn pointer_signed_cast() -> u32 {
    if (4294967295u32 as isize) < 0 { 1 } else { 2 }
}
