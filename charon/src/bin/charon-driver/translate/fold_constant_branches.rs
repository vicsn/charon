//! Fold the branches whose condition is a constant, so that we do not translate the code that they
//! exclude.
//!
//! A crate often selects code with constants, such as the ones that its Cargo features define. A
//! branch on such a constant may only be decided after calls to functions that are not
//! `const fn`, for instance `Level::DEBUG <= STATIC_MAX_LEVEL` with overloaded comparisons. We interpret the
//! MIR that computes the condition, with an interpreter for the small part of MIR that has no side
//! effect: a condition is only known if its whole computation terminates, does not panic, and reads
//! nothing but constants and other known values.
//!
//! The result must hold on every target, as the consumers of (U)LLBC reason about `usize` without
//! fixing its size. The interpreter thus does not know the size of types nor evaluates constants in types,
//! and gives up on the values of `usize` and `isize` that do not fit in 32 bits. What rustc has already
//! evaluated for the current target in the MIR, such as the constants in patterns, stays as it is.
use std::borrow::Cow;
use std::ops::ControlFlow;
use std::rc::Rc;

use rustc_abi::VariantIdx;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::DefKind;
use rustc_index::IndexVec;
use rustc_middle::mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{
    AggregateKind, BasicBlock, BinOp, Body, BorrowKind, CastKind, Const, ConstValue, Local,
    Location, MirPhase, NonDivergingIntrinsic, Operand, Place, ProjectionElem, RuntimePhase,
    Rvalue, StatementKind, Terminator, TerminatorKind, UnOp,
};
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypeFoldable, TypeVisitableExt, TypeVisitor};
use rustc_span::def_id::DefId;

/// The number of basic blocks that we interpret at most to know one condition.
const MAX_STEPS: usize = 10_000;
/// The number of nested calls, constants and locals that we interpret at most.
const MAX_DEPTH: usize = 50;

/// A value that does not depend on the target.
#[derive(Clone, Debug)]
enum Value<'tcx> {
    /// An integer, boolean or character: its type, and its bits as in `ScalarInt`.
    Scalar(Ty<'tcx>, u128),
    /// A struct, enum, tuple or closure. The variant is 0 when it is not an enum.
    Aggregate(VariantIdx, Rc<[Value<'tcx>]>),
    /// A shared borrow of a value without interior mutability.
    Ref(Rc<Value<'tcx>>),
}

impl<'tcx> Value<'tcx> {
    fn unit() -> Self {
        Value::Aggregate(VariantIdx::ZERO, Rc::new([]))
    }

    fn bool(tcx: TyCtxt<'tcx>, b: bool) -> Self {
        Value::Scalar(tcx.types.bool, b as u128)
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Scalar(ty, bits) if ty.is_bool() => Some(*bits != 0),
            _ => None,
        }
    }
}

/// The number of bits of a scalar type, if it is one.
fn scalar_bits<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<u32> {
    match ty.kind() {
        ty::Bool => Some(8),
        ty::Int(_) | ty::Uint(_) | ty::Char => Some(ty.primitive_size(tcx).bits() as u32),
        _ => None,
    }
}

/// The value of a scalar, or `None` for a `usize` or `isize` that not every target can represent.
fn scalar<'tcx>(ty: Ty<'tcx>, bits: u128, signed: i128) -> Option<Value<'tcx>> {
    let is_portable = match ty.kind() {
        ty::Uint(ty::UintTy::Usize) => u32::try_from(bits).is_ok(),
        ty::Int(ty::IntTy::Isize) => i32::try_from(signed).is_ok(),
        _ => true,
    };
    is_portable.then_some(Value::Scalar(ty, bits))
}

/// The bits of a scalar as a signed number.
fn sign_extend(bits: u128, size: u32) -> i128 {
    let shift = 128 - size;
    ((bits << shift) as i128) >> shift
}

fn truncate(bits: u128, size: u32) -> u128 {
    let shift = 128 - size;
    (bits << shift) >> shift
}

fn scalar_from_bits<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, bits: u128) -> Option<Value<'tcx>> {
    scalar(ty, bits, sign_extend(bits, scalar_bits(tcx, ty)?))
}

/// What to instantiate the generic parameters of a body with: nothing in the body that we translate.
type Args<'tcx> = Option<ty::GenericArgs<'tcx>>;

/// The locals of a body whose value we may know.
trait Locals<'tcx> {
    fn read(&mut self, interp: &mut Interp<'tcx>, local: Local) -> Option<Value<'tcx>>;
}

impl<'tcx> Locals<'tcx> for IndexVec<Local, Option<Value<'tcx>>> {
    fn read(&mut self, _: &mut Interp<'tcx>, local: Local) -> Option<Value<'tcx>> {
        self[local].clone()
    }
}

/// Finds the constants in types, such as the arguments of const generics.
struct HasConst;
impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HasConst {
    type Result = ControlFlow<()>;
    fn visit_const(&mut self, _: ty::Const<'tcx>) -> Self::Result {
        ControlFlow::Break(())
    }
}

struct Interp<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    steps: usize,
    depth: usize,
    /// Whether we interpret the value of a constant. The intrinsic const_eval_select lets a `const fn`
    /// return something else there than at runtime.
    in_const: bool,
}

impl<'tcx> Interp<'tcx> {
    /// Instantiate a piece of the MIR of an item with the arguments of the item.
    fn instantiate<T: TypeFoldable<TyCtxt<'tcx>>>(&self, args: Args<'tcx>, x: T) -> Option<T> {
        let x = ty::EarlyBinder::bind(self.tcx, x);
        let x = match args {
            Some(args) => x.instantiate(self.tcx, args),
            None => x.instantiate_identity(),
        };
        // To normalize would evaluate constants, which may depend on the target, and choose
        // implementations with them.
        let x = x.skip_norm_wip();
        if x.has_aliases() || x.visit_with(&mut HasConst).is_break() {
            return None;
        }
        Some(self.tcx.erase_and_anonymize_regions(x))
    }

    /// The item that a path refers to, unless this depends on generic parameters.
    fn resolve(&self, def_id: DefId, args: ty::GenericArgs<'tcx>) -> Option<Instance<'tcx>> {
        Instance::try_resolve(self.tcx, self.typing_env, def_id, args).ok()?
    }

    fn constant(&mut self, args: Args<'tcx>, c: Const<'tcx>) -> Option<Value<'tcx>> {
        let tcx = self.tcx;
        match self.instantiate(args, c)? {
            Const::Ty(..) => None,
            Const::Val(value, ty) => self.const_value(value, ty),
            Const::Unevaluated(uneval, _) => {
                if let Some(promoted) = uneval.promoted {
                    let body =
                        rustc_const_uneval::promoted_body(tcx, uneval.def, promoted, Clone::clone);
                    return self.run_const(&body, uneval.args);
                }
                self.constant_item(uneval.def, uneval.args)
            }
        }
    }

    fn constant_item(&mut self, def_id: DefId, args: ty::GenericArgs<'tcx>) -> Option<Value<'tcx>> {
        let tcx = self.tcx;
        let instance = self.resolve(def_id, args)?;
        let def_id = instance.def_id();
        if let Some((value, ty)) = tcx.trivial_const(def_id) {
            let ty = self.instantiate(Some(instance.args), ty)?;
            self.const_value(value, ty)
        } else if matches!(
            tcx.def_kind(def_id),
            DefKind::Const | DefKind::AssocConst | DefKind::AnonConst
        ) {
            self.run_const(&self.body(def_id), instance.args)
        } else {
            None
        }
    }

    /// The discriminant of a variant, if the constants that define it do not depend on the target.
    fn discriminant(&mut self, ty: Ty<'tcx>, variant: VariantIdx) -> Option<Value<'tcx>> {
        let ty::Adt(adt, args) = ty.kind() else {
            return None;
        };
        if !adt.is_enum() {
            return None;
        }
        let explicit = match adt.variant(variant).discr {
            ty::VariantDiscr::Explicit(def_id) => Some(def_id),
            ty::VariantDiscr::Relative(0) => None,
            ty::VariantDiscr::Relative(distance) => {
                let previous = VariantIdx::from_u32(variant.as_u32() - distance);
                match adt.variant(previous).discr {
                    ty::VariantDiscr::Explicit(def_id) => Some(def_id),
                    ty::VariantDiscr::Relative(_) => None,
                }
            }
        };
        if let Some(def_id) = explicit {
            self.constant_item(def_id, *args)?;
        }
        let discr = adt.discriminant_for_variant(self.tcx, variant);
        scalar_from_bits(self.tcx, discr.ty, discr.val)
    }

    fn const_value(&self, value: ConstValue, ty: Ty<'tcx>) -> Option<Value<'tcx>> {
        match value {
            ConstValue::Scalar(_) => {
                let bits = value.try_to_scalar_int()?.to_bits_unchecked();
                scalar_from_bits(self.tcx, ty, bits)
            }
            ConstValue::ZeroSized => match ty.kind() {
                // Their value is their type.
                ty::FnDef(..) => Some(Value::unit()),
                ty::Tuple(tys) if tys.is_empty() => Some(Value::unit()),
                _ => None,
            },
            _ => None,
        }
    }

    fn place(&mut self, locals: &mut impl Locals<'tcx>, place: Place<'tcx>) -> Option<Value<'tcx>> {
        let mut value = locals.read(self, place.local)?;
        for elem in place.projection {
            value = match (elem, value) {
                (ProjectionElem::Deref, Value::Ref(value)) => (*value).clone(),
                (ProjectionElem::Field(i, _), Value::Aggregate(_, fields)) => {
                    fields.get(i.as_usize())?.clone()
                }
                (ProjectionElem::Downcast(_, variant), Value::Aggregate(v, fields))
                    if variant == v =>
                {
                    Value::Aggregate(v, fields)
                }
                _ => return None,
            };
        }
        Some(value)
    }

    fn operand(
        &mut self,
        locals: &mut impl Locals<'tcx>,
        args: Args<'tcx>,
        op: &Operand<'tcx>,
    ) -> Option<Value<'tcx>> {
        match op {
            Operand::Copy(place) | Operand::Move(place) => self.place(locals, *place),
            Operand::Constant(c) => self.constant(args, c.const_),
            Operand::RuntimeChecks(_) => None,
        }
    }

    fn rvalue(
        &mut self,
        locals: &mut impl Locals<'tcx>,
        body: &Body<'tcx>,
        args: Args<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> Option<Value<'tcx>> {
        let tcx = self.tcx;
        match rvalue {
            Rvalue::Use(op, _) => self.operand(locals, args, op),
            Rvalue::CopyForDeref(place) => self.place(locals, *place),
            Rvalue::Ref(_, BorrowKind::Shared, place) => {
                let ty = self.instantiate(args, place.ty(&body.local_decls, tcx).ty)?;
                if !ty.is_freeze(tcx, self.typing_env) {
                    return None;
                }
                Some(Value::Ref(Rc::new(self.place(locals, *place)?)))
            }
            Rvalue::Discriminant(place) => {
                let ty = self.instantiate(args, place.ty(&body.local_decls, tcx).ty)?;
                let Value::Aggregate(variant, _) = self.place(locals, *place)? else {
                    return None;
                };
                self.discriminant(ty, variant)
            }
            Rvalue::Aggregate(kind, fields) => {
                let variant = match **kind {
                    AggregateKind::Tuple | AggregateKind::Closure(..) => VariantIdx::ZERO,
                    // This is not a union.
                    AggregateKind::Adt(_, variant, _, _, None) => variant,
                    _ => return None,
                };
                let fields = fields
                    .iter()
                    .map(|op| self.operand(locals, args, op))
                    .collect::<Option<Rc<[_]>>>()?;
                Some(Value::Aggregate(variant, fields))
            }
            Rvalue::Cast(CastKind::IntToInt, op, ty) => {
                let ty = self.instantiate(args, *ty)?;
                let Value::Scalar(from, bits) = self.operand(locals, args, op)? else {
                    return None;
                };
                let is_signed = from.is_signed();
                let bits = if is_signed {
                    sign_extend(bits, scalar_bits(tcx, from)?) as u128
                } else {
                    bits
                };
                // The conversion must also be exact on the targets where the type has 32 bits.
                let is_portable = match ty.kind() {
                    ty::Uint(ty::UintTy::Usize) => u32::try_from(bits).is_ok(),
                    ty::Int(ty::IntTy::Isize) if is_signed => i32::try_from(bits as i128).is_ok(),
                    ty::Int(ty::IntTy::Isize) => i32::try_from(bits).is_ok(),
                    _ => true,
                };
                if !is_portable {
                    return None;
                }
                scalar_from_bits(tcx, ty, truncate(bits, scalar_bits(tcx, ty)?))
            }
            Rvalue::UnaryOp(UnOp::Not, op) => {
                let b = self.operand(locals, args, op)?.as_bool()?;
                Some(Value::bool(tcx, !b))
            }
            Rvalue::BinaryOp(op, ops) => {
                let lhs = self.operand(locals, args, &ops.0)?;
                let rhs = self.operand(locals, args, &ops.1)?;
                self.binary_op(*op, lhs, rhs)
            }
            _ => None,
        }
    }

    fn binary_op(&self, op: BinOp, lhs: Value<'tcx>, rhs: Value<'tcx>) -> Option<Value<'tcx>> {
        let tcx = self.tcx;
        let (Value::Scalar(ty, l), Value::Scalar(_, r)) = (lhs, rhs) else {
            return None;
        };
        let size = scalar_bits(tcx, ty)?;
        let ordering = if ty.is_signed() {
            sign_extend(l, size).cmp(&sign_extend(r, size))
        } else {
            l.cmp(&r)
        };
        let bool = |b| Some(Value::bool(tcx, b));
        match op {
            BinOp::Eq => bool(ordering.is_eq()),
            BinOp::Ne => bool(ordering.is_ne()),
            BinOp::Lt => bool(ordering.is_lt()),
            BinOp::Le => bool(ordering.is_le()),
            BinOp::Gt => bool(ordering.is_gt()),
            BinOp::Ge => bool(ordering.is_ge()),
            // The variants of `Ordering` are in this order.
            BinOp::Cmp => Some(Value::Aggregate(
                VariantIdx::from_usize((ordering as i8 + 1) as usize),
                Rc::new([]),
            )),
            BinOp::BitAnd => scalar_from_bits(tcx, ty, l & r),
            BinOp::BitOr => scalar_from_bits(tcx, ty, l | r),
            BinOp::BitXor => scalar_from_bits(tcx, ty, l ^ r),
            // Only the results that do not overflow, which are the same with every operator.
            BinOp::Add
            | BinOp::AddWithOverflow
            | BinOp::Sub
            | BinOp::SubWithOverflow
            | BinOp::Mul
            | BinOp::MulWithOverflow => {
                let (value, fits) = if ty.is_signed() {
                    let (l, r) = (sign_extend(l, size), sign_extend(r, size));
                    let value = match op {
                        BinOp::Add | BinOp::AddWithOverflow => l.checked_add(r)?,
                        BinOp::Sub | BinOp::SubWithOverflow => l.checked_sub(r)?,
                        _ => l.checked_mul(r)?,
                    };
                    let bits = truncate(value as u128, size);
                    (bits, sign_extend(bits, size) == value)
                } else {
                    let value = match op {
                        BinOp::Add | BinOp::AddWithOverflow => l.checked_add(r)?,
                        BinOp::Sub | BinOp::SubWithOverflow => l.checked_sub(r)?,
                        _ => l.checked_mul(r)?,
                    };
                    (value, truncate(value, size) == value)
                };
                if !fits {
                    return None;
                }
                let value = scalar_from_bits(tcx, ty, value)?;
                Some(if op.is_overflowing() {
                    let fields = Rc::new([value, Value::bool(tcx, false)]);
                    Value::Aggregate(VariantIdx::ZERO, fields)
                } else {
                    value
                })
            }
            _ => None,
        }
    }

    /// The target of a branch on this value.
    fn switch_target(
        value: &Value<'tcx>,
        targets: &rustc_middle::mir::SwitchTargets,
    ) -> Option<BasicBlock> {
        match value {
            Value::Scalar(_, bits) => Some(targets.target_for_value(*bits)),
            _ => None,
        }
    }

    /// Call a function on known arguments.
    fn call(
        &mut self,
        locals: &mut impl Locals<'tcx>,
        args: Args<'tcx>,
        func: &Operand<'tcx>,
        inputs: &[rustc_span::Spanned<Operand<'tcx>>],
    ) -> Option<Value<'tcx>> {
        let (def_id, fn_args) = func.const_fn_def()?;
        let fn_args = self.instantiate(args, fn_args)?;
        let inputs = inputs
            .iter()
            .map(|op| self.operand(locals, args, &op.node))
            .collect::<Option<Vec<_>>>()?;
        self.call_item(def_id, fn_args, inputs)
    }

    fn call_item(
        &mut self,
        def_id: DefId,
        args: ty::GenericArgs<'tcx>,
        inputs: Vec<Value<'tcx>>,
    ) -> Option<Value<'tcx>> {
        let tcx = self.tcx;
        let instance = self.resolve(def_id, args)?;
        match instance.def {
            ty::InstanceKind::Item(def_id) => {
                if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
                    || tcx.is_foreign_item(def_id)
                    || !tcx.is_mir_available(def_id)
                {
                    return None;
                }
                if self.in_const && !tcx.is_const_fn(def_id) {
                    return None;
                }
                let body = self.body(def_id);
                self.run(&body, Some(instance.args), inputs)
            }
            // `f(x)` where `f` is generic and is instantiated with a function.
            ty::InstanceKind::Shim(ty::ShimKind::FnPtr(_, ty)) => {
                let ty::FnDef(def_id, args) = *ty.kind() else {
                    return None;
                };
                let [_, Value::Aggregate(_, inputs)] = &*inputs else {
                    return None;
                };
                self.call_item(def_id, args.no_bound_vars()?, inputs.to_vec())
            }
            _ => None,
        }
    }

    /// The body of a function or constant.
    fn body(&self, def_id: DefId) -> Cow<'tcx, Body<'tcx>> {
        let tcx = self.tcx;
        if let Some(def_id) = def_id.as_local()
            && let Some(body) = rustc_bodysnatcher::read_body(tcx, def_id)
            // Optimized MIR has chosen what const_eval_select runs.
            && body.phase != MirPhase::Runtime(RuntimePhase::Optimized)
        {
            return Cow::Owned(body);
        }
        Cow::Borrowed(
            if self.in_const || !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
                tcx.mir_for_ctfe(def_id)
            } else {
                tcx.optimized_mir(def_id)
            },
        )
    }

    /// Interpret the body of a constant.
    fn run_const(&mut self, body: &Body<'tcx>, args: ty::GenericArgs<'tcx>) -> Option<Value<'tcx>> {
        let in_const = std::mem::replace(&mut self.in_const, true);
        let result = self.run(body, Some(args), vec![]);
        self.in_const = in_const;
        result
    }

    /// Interpret a body, whose generic parameters are instantiated with `args`, on known arguments.
    fn run(
        &mut self,
        body: &Body<'tcx>,
        args: Args<'tcx>,
        inputs: Vec<Value<'tcx>>,
    ) -> Option<Value<'tcx>> {
        if self.depth == MAX_DEPTH || body.arg_count != inputs.len() || body.spread_arg.is_some() {
            return None;
        }
        self.depth += 1;
        let result = self.run_inner(body, args, inputs);
        self.depth -= 1;
        result
    }

    fn run_inner(
        &mut self,
        body: &Body<'tcx>,
        args: Args<'tcx>,
        inputs: Vec<Value<'tcx>>,
    ) -> Option<Value<'tcx>> {
        let mut locals: IndexVec<Local, Option<Value<'tcx>>> =
            IndexVec::from_elem(None, &body.local_decls);
        // The value of a type without fields is never assigned.
        locals[Local::ZERO] = body.return_ty().is_unit().then(Value::unit);
        for (local, input) in body.args_iter().zip(inputs) {
            locals[local] = Some(input);
        }
        let mut current = rustc_middle::mir::START_BLOCK;
        loop {
            self.steps = self.steps.checked_sub(1)?;
            let block = &body.basic_blocks[current];
            for st in &block.statements {
                match &st.kind {
                    StatementKind::Assign(assign) => {
                        let (place, rvalue) = &**assign;
                        // The value may be unknown as long as nothing that we need reads it.
                        let value = self.rvalue(&mut locals, body, args, rvalue);
                        // We do not track the writes to fields or through borrows.
                        locals[place.as_local()?] = value;
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        locals[*local] = None;
                    }
                    StatementKind::Intrinsic(intrinsic)
                        if let NonDivergingIntrinsic::Assume(_) = **intrinsic => {}
                    StatementKind::FakeRead(..)
                    | StatementKind::PlaceMention(..)
                    | StatementKind::AscribeUserType(..)
                    | StatementKind::Coverage(..)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => {}
                    _ => return None,
                }
            }
            current = match &block.terminator().kind {
                TerminatorKind::Goto { target, .. } => *target,
                TerminatorKind::FalseEdge { real_target, .. }
                | TerminatorKind::FalseUnwind { real_target, .. } => *real_target,
                TerminatorKind::Return => return locals[Local::ZERO].take(),
                TerminatorKind::SwitchInt { discr, targets } => {
                    let value = self.operand(&mut locals, args, discr)?;
                    Self::switch_target(&value, targets)?
                }
                TerminatorKind::Assert {
                    cond,
                    expected,
                    target,
                    ..
                } => {
                    let cond = self.operand(&mut locals, args, cond)?.as_bool()?;
                    (cond == *expected).then_some(*target)?
                }
                TerminatorKind::Drop { place, target, .. } => {
                    let ty = place.ty(&body.local_decls, self.tcx).ty;
                    let ty = self.instantiate(args, ty)?;
                    (!ty.needs_drop(self.tcx, self.typing_env)).then_some(*target)?
                }
                TerminatorKind::Call {
                    func,
                    args: inputs,
                    destination,
                    target: Some(target),
                    ..
                } => {
                    // Unlike an assignment, a call may have effects: we must know its result.
                    let value = self.call(&mut locals, args, func, inputs)?;
                    locals[destination.as_local()?] = Some(value);
                    *target
                }
                _ => return None,
            };
        }
    }
}

/// Where the value of a local comes from.
#[derive(Clone, Copy)]
enum Def {
    /// This location sets the whole local, and nothing else modifies it.
    Once(Location),
    Unknown,
}

/// Finds the definitions and counts the uses of the locals.
#[derive(Default)]
struct CollectDefUses {
    defs: FxHashMap<Local, Def>,
    uses: FxHashMap<Local, usize>,
}

impl<'tcx> Visitor<'tcx> for CollectDefUses {
    fn visit_local(&mut self, local: Local, context: PlaceContext, location: Location) {
        match context {
            PlaceContext::NonUse(_)
            | PlaceContext::NonMutatingUse(
                NonMutatingUseContext::FakeBorrow | NonMutatingUseContext::PlaceMention,
            ) => {}
            PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call) => {
                self.defs
                    .entry(local)
                    .and_modify(|def| *def = Def::Unknown)
                    .or_insert(Def::Once(location));
            }
            // Nothing reads the local after this.
            PlaceContext::MutatingUse(MutatingUseContext::Drop) => {
                *self.uses.entry(local).or_default() += 1;
            }
            PlaceContext::MutatingUse(_)
            | PlaceContext::NonMutatingUse(NonMutatingUseContext::RawBorrow) => {
                self.defs.insert(local, Def::Unknown);
                *self.uses.entry(local).or_default() += 1;
            }
            PlaceContext::NonMutatingUse(_) => {
                *self.uses.entry(local).or_default() += 1;
            }
        }
    }
}

/// The locals of the body whose branches we fold. A local that is set at one place always has the
/// same value there if that value is a constant, whatever the control flow, and rustc checks that it
/// is set before it is read.
struct ConstantLocals<'a, 'tcx> {
    body: &'a Body<'tcx>,
    defs: &'a FxHashMap<Local, Def>,
    values: FxHashMap<Local, Option<Value<'tcx>>>,
}

impl<'tcx> Locals<'tcx> for ConstantLocals<'_, 'tcx> {
    fn read(&mut self, interp: &mut Interp<'tcx>, local: Local) -> Option<Value<'tcx>> {
        if let Some(value) = self.values.get(&local) {
            return value.clone();
        }
        // The value of a local that depends on itself is unknown.
        self.values.insert(local, None);
        if local.as_usize() <= self.body.arg_count && local != Local::ZERO {
            return None;
        }
        let Some(Def::Once(location)) = self.defs.get(&local) else {
            return None;
        };
        // A shared borrow may change a value with interior mutability. As for a value with a destructor,
        // to remove a move of it would drop it where it was moved out.
        let ty = interp.instantiate(None, self.body.local_decls[local].ty)?;
        if !ty.is_freeze(interp.tcx, interp.typing_env)
            || ty.needs_drop(interp.tcx, interp.typing_env)
            || interp.depth == MAX_DEPTH
        {
            return None;
        }
        interp.depth += 1;
        let block = &self.body.basic_blocks[location.block];
        let body = self.body;
        let value = match block.statements.get(location.statement_index) {
            Some(st) => match &st.kind {
                StatementKind::Assign(assign) => interp.rvalue(self, body, None, &assign.1),
                _ => None,
            },
            None => match &block.terminator().kind {
                TerminatorKind::Call {
                    func, args: inputs, ..
                } => interp.call(self, None, func, inputs),
                _ => None,
            },
        };
        interp.depth -= 1;
        self.values.insert(local, value.clone());
        value
    }
}

/// The blocks that this terminator may jump to, without the edges that only the borrow checker uses.
fn real_successors(term: &Terminator<'_>) -> Vec<BasicBlock> {
    match &term.kind {
        TerminatorKind::FalseEdge { real_target, .. } => vec![*real_target],
        TerminatorKind::FalseUnwind { real_target, .. } => vec![*real_target],
        _ => term.successors().collect(),
    }
}

fn reachable_blocks(body: &Body<'_>) -> FxHashSet<BasicBlock> {
    let mut reachable = FxHashSet::default();
    let mut todo = vec![rustc_middle::mir::START_BLOCK];
    while let Some(id) = todo.pop() {
        if reachable.insert(id) {
            todo.extend(real_successors(body.basic_blocks[id].terminator()));
        }
    }
    reachable
}

fn collect_def_uses(body: &Body<'_>, reachable: &FxHashSet<BasicBlock>) -> CollectDefUses {
    let mut collect = CollectDefUses::default();
    for &id in reachable {
        for (i, st) in body.basic_blocks[id].statements.iter().enumerate() {
            // Those only matter to the borrow checker.
            if !matches!(
                st.kind,
                StatementKind::FakeRead(..)
                    | StatementKind::PlaceMention(..)
                    | StatementKind::AscribeUserType(..)
            ) {
                collect.visit_statement(
                    st,
                    Location {
                        block: id,
                        statement_index: i,
                    },
                );
            }
        }
        collect.visit_terminator(body.basic_blocks[id].terminator(), body.terminator_loc(id));
    }
    collect
}

/// Replace the branches on constants by jumps, and remove the computation of their conditions. The
/// code that they exclude becomes unreachable, so we do not translate it. This leaves the rest of the
/// body as it is.
pub fn fold_constant_branches<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    def_id: DefId,
    body: &mut Body<'tcx>,
) {
    // Constants run in the compiler, and a `const fn` both there and at runtime.
    let is_fn = matches!(
        tcx.def_kind(def_id),
        DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(..) | DefKind::Closure
    );
    let modes: &[bool] = match (
        is_fn && body.source.promoted.is_none(),
        tcx.is_const_fn(def_id),
    ) {
        (false, _) => &[true],
        (true, false) => &[false],
        (true, true) => &[false, true],
    };
    // The locals that the folded conditions depend on, with the value that they have.
    let mut computed: FxHashSet<Local> = FxHashSet::default();
    let mut has_folded = false;
    loop {
        let reachable = reachable_blocks(body);
        let def_uses = collect_def_uses(body, &reachable);
        let mut computed_now = FxHashSet::default();
        // For each way to run the body, the targets of the branches whose condition is known.
        let mut folded: Option<FxHashMap<BasicBlock, BasicBlock>> = None;
        for &in_const in modes {
            let mut locals = ConstantLocals {
                body,
                defs: &def_uses.defs,
                values: Default::default(),
            };
            let mut targets_of = FxHashMap::default();
            for &id in &reachable {
                if let TerminatorKind::SwitchInt { discr, targets } =
                    &body.basic_blocks[id].terminator().kind
                {
                    let mut interp = Interp {
                        tcx,
                        typing_env,
                        steps: MAX_STEPS,
                        depth: 0,
                        in_const,
                    };
                    if let Some(value) = interp.operand(&mut locals, None, discr)
                        && let Some(target) = Interp::switch_target(&value, targets)
                    {
                        targets_of.insert(id, target);
                    }
                }
            }
            let known = locals.values.iter().filter(|(_, value)| value.is_some());
            let known: FxHashSet<Local> = known.map(|(local, _)| *local).collect();
            folded = Some(match folded {
                None => {
                    computed_now = known;
                    targets_of
                }
                Some(mut folded) => {
                    computed_now.retain(|local| known.contains(local));
                    folded.retain(|id, target| targets_of.get(id) == Some(target));
                    folded
                }
            });
        }
        let folded = folded.unwrap_or_default();
        computed.extend(computed_now);
        if folded.is_empty() {
            break;
        }
        has_folded = true;
        for (id, target) in folded {
            body.basic_blocks_mut()[id].terminator_mut().kind = TerminatorKind::Goto {
                target,
                loop_hint_attrs: Default::default(),
            };
        }
    }
    if !has_folded {
        return;
    }

    // Remove the computations that nothing uses any more. They have no effect, as we have interpreted
    // them.
    loop {
        let reachable = reachable_blocks(body);
        let def_uses = collect_def_uses(body, &reachable);
        let mut has_removed = false;
        for local in &computed {
            if *local != Local::ZERO
                && !def_uses.uses.contains_key(local)
                && let Some(Def::Once(location)) = def_uses.defs.get(local)
            {
                let block = &mut body.basic_blocks_mut()[location.block];
                if let Some(st) = block.statements.get_mut(location.statement_index) {
                    st.make_nop(true);
                } else if let TerminatorKind::Call {
                    target: Some(target),
                    ..
                } = block.terminator().kind
                {
                    block.terminator_mut().kind = TerminatorKind::Goto {
                        target,
                        loop_hint_attrs: Default::default(),
                    };
                }
                has_removed = true;
            }
        }
        if !has_removed {
            break;
        }
    }
    // Nor do we keep the statements about removed locals that only matter to the borrow checker.
    let reachable = reachable_blocks(body);
    let defs = collect_def_uses(body, &reachable).defs;
    for block in body.basic_blocks_mut().iter_mut() {
        for st in &mut block.statements {
            if let StatementKind::FakeRead(..)
            | StatementKind::PlaceMention(..)
            | StatementKind::AscribeUserType(..) = &st.kind
                && let Some(place) = match &st.kind {
                    StatementKind::FakeRead(read) => Some(read.1),
                    StatementKind::PlaceMention(place) => Some(**place),
                    StatementKind::AscribeUserType(ascription, _) => Some(ascription.0),
                    _ => None,
                }
                && computed.contains(&place.local)
                && !defs.contains_key(&place.local)
            {
                st.make_nop(true);
            }
        }
    }
}
