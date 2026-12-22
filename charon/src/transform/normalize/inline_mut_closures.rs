//! Inline the calls that instantiate a type parameter with a type that holds a mutable borrow, in
//! particular a closure which captures one, and the functions given by `--inline`.
//!
//! ```text
//! fn apply<F: FnMut(u32)>(mut f: F) { f(1); f(2) }
//!
//! let mut sum = 0;
//! apply(|x| sum += x);
//! ```
//! Here `apply` is generic over a type that holds a `&mut u32`. Tools such as Aeneas give a
//! function one meaning for all its instances, which then can not say what happens to that borrow.
//! The same holds for other types with a mutable borrow, as in `Option::<&mut T>::unwrap`.
//! After this pass the caller contains the body of `apply`, and the bodies of the closure at its
//! two calls: no generic function is instantiated with the closure any more.
//!
//! The pass resolves the methods of the implementations it knows, so it follows a closure through
//! wrappers like `TakeWhile<I, F>` as long as the bodies of their methods are available
//! (`--include`). With `--keep-called-closures`, it keeps a closure that the function which
//! defines it only calls: this instantiates no other function with the closure. A function given by `--inline` is inlined at each of its calls. If it is a
//! provided method of a trait, its body stands for the method of every implementation: this assumes
//! that the implementations that override it behave like the provided method, for instance those of
//! `Iterator::fold` in the standard library.
//!
//! The functions given by `--inline` are opaque in the output, if something still refers to them.
use std::collections::{HashSet, VecDeque};

use derive_generic_visitor::*;

use crate::errors::Level;
use crate::transform::{
    TransformCtx, control_flow::thread_known_variants::thread_known_variants, ctx::TransformPass,
    normalize::skip_trait_refs_when_known::normalize_method_call,
    simplify_output::inline_selected_functions::inline_call,
};
use crate::ullbc_ast::*;

/// Bound on the depth of nested inlined calls, which only recursive functions reach.
const MAX_DEPTH: usize = 64;

pub struct Transform;

impl Transform {
    /// Whether a value of this type holds a closure which captures a mutable borrow.
    fn holds_mut_closure(ctx: &TransformCtx, ty: &Ty, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        match ty.kind() {
            TyKind::Adt(tref) => {
                if let Some(decl) = ctx.translated.type_decls.get(tref.id)
                    && matches!(decl.src, TypeSource::Closure { .. })
                    && let TypeDeclKind::Struct(fields) = &decl.kind
                {
                    return fields.iter().any(|field| {
                        let ty = field.ty.clone().substitute(&tref.generics);
                        Self::holds_mut_borrow(ctx, &ty, depth + 1)
                            || Self::holds_mut_closure(ctx, &ty, depth + 1)
                    });
                }
                tref.generics
                    .types
                    .iter()
                    .any(|ty| Self::holds_mut_closure(ctx, ty, depth + 1))
            }
            TyKind::Ref(_, ty, _) | TyKind::RawPtr(ty, _) => {
                Self::holds_mut_closure(ctx, ty, depth + 1)
            }
            _ => false,
        }
    }

    fn holds_mut_borrow(ctx: &TransformCtx, ty: &Ty, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        match ty.kind() {
            TyKind::Ref(_, _, RefKind::Mut) => true,
            TyKind::Ref(_, ty, _) => Self::holds_mut_borrow(ctx, ty, depth + 1),
            TyKind::Adt(tref) => {
                // For instance `IterMut<'a, T>`, even if its definition is opaque.
                let has_mut_region = || {
                    ctx.translated.type_decls.get(tref.id).is_some_and(|decl| {
                        decl.generics
                            .regions
                            .iter()
                            .any(|r| matches!(r.mutability, LifetimeMutability::Mutable))
                    })
                };
                tref.generics
                    .types
                    .iter()
                    .any(|ty| Self::holds_mut_borrow(ctx, ty, depth + 1))
                    || has_mut_region()
            }
            // An associated type that instantiating an inlined body made concrete, for instance
            // `<IterMut<'_, u8> as Iterator>::Item`.
            TyKind::TraitType(tref, type_id, generics) => {
                let TraitRefKind::TraitImpl(impl_ref) = &tref.kind else {
                    return false;
                };
                let Some(timpl) = ctx.translated.trait_impls.get(impl_ref.id) else {
                    return false;
                };
                let Some(assoc_ty) = timpl.types.get(*type_id) else {
                    return false;
                };
                if !generics.matches(&assoc_ty.params) {
                    return false;
                }
                let ty = Binder::new(BinderKind::Other, timpl.generics.clone(), assoc_ty.clone())
                    .apply(&impl_ref.generics)
                    .apply(generics)
                    .value;
                Self::holds_mut_borrow(ctx, &ty, depth + 1)
            }
            _ => false,
        }
    }

    fn is_selected(ctx: &TransformCtx, id: FunDeclId) -> bool {
        let name = ctx.translated.item_name(id);
        ctx.options
            .inline
            .iter()
            .any(|pat| pat.matches(&ctx.translated, name))
    }

    /// The provided method that stands for this method of a trait, if `--inline` selects it.
    fn selected_default(ctx: &TransformCtx, fn_ptr: &FnPtr) -> Option<FunDeclRef> {
        let FnPtrKind::Trait(trait_ref, method_id) = fn_ptr.kind.as_ref() else {
            return None;
        };
        let decl_id = trait_ref.trait_decl_ref.id;
        let method = ctx
            .translated
            .trait_decls
            .get(decl_id)?
            .methods
            .get(*method_id)?;
        let default_id = method.skip_binder.default.as_ref()?.id;
        if !Self::is_selected(ctx, default_id) || !fn_ptr.generics.matches(&method.params) {
            return None;
        }
        method
            .clone()
            .substitute_with_tref(trait_ref)
            .apply(&fn_ptr.generics)
            .default
    }

    /// The function that this call runs, if we must inline the call.
    fn callee_to_inline(ctx: &TransformCtx, call: &Call) -> Option<FunDeclRef> {
        let FnOperand::Regular(fn_ptr) = &call.func else {
            return None;
        };
        let callee = if let Some(callee) = Self::selected_default(ctx, fn_ptr) {
            callee
        } else {
            let normalized = normalize_method_call(ctx, fn_ptr);
            let fn_ptr = normalized.as_ref().unwrap_or(fn_ptr);
            let FnPtrKind::Fun(id) = fn_ptr.kind.as_ref() else {
                return None;
            };
            let has_mut_generic = || {
                fn_ptr
                    .generics
                    .types
                    .iter()
                    .any(|ty| Self::holds_mut_borrow(ctx, ty, 0))
                    || call
                        .args
                        .iter()
                        .map(|arg| arg.ty())
                        .chain(fn_ptr.generics.types.iter())
                        .any(|ty| Self::holds_mut_closure(ctx, ty, 0))
            };
            if !Self::is_selected(ctx, *id) && !has_mut_generic() {
                return None;
            }
            FunDeclRef {
                id: *id,
                generics: fn_ptr.generics.clone(),
            }
        };
        let decl = ctx.translated.fun_decls.get(callee.id)?;
        decl.body.as_unstructured().is_some().then_some(callee)
    }

    /// The closure whose `Fn*` method this call runs.
    fn called_closure(ctx: &TransformCtx, call: &Call) -> Option<TypeDeclId> {
        let FnOperand::Regular(fn_ptr) = &call.func else {
            return None;
        };
        let normalized = normalize_method_call(ctx, fn_ptr);
        let fn_ptr = normalized.as_ref().unwrap_or(fn_ptr);
        let FnPtrKind::Fun(id) = fn_ptr.kind.as_ref() else {
            return None;
        };
        match &ctx.translated.fun_decls.get(*id)?.src {
            FunSource::TraitImpl { impl_ref, .. } => {
                let timpl = ctx.translated.trait_impls.get(impl_ref.id)?;
                if !matches!(timpl.src, TraitImplSource::Closure { .. }) {
                    return None;
                }
                let self_ty = timpl.impl_trait.generics.types.iter().next()?;
                Some(self_ty.as_adt()?.id)
            }
            _ => None,
        }
    }

    /// The types that the arguments and the generic arguments of the calls of this body mention,
    /// except the calls that run a closure.
    fn passed_types(ctx: &TransformCtx, body: &ExprBody) -> HashSet<TypeDeclId> {
        let mut passed = HashSet::new();
        for block in &body.body {
            if let TerminatorKind::Call { call, .. } = &block.terminator.kind
                && Self::called_closure(ctx, call).is_none()
            {
                let mut visitor = MentionedTypes(&mut passed);
                let _ = call.func.drive(&mut visitor);
                for arg in &call.args {
                    let _ = arg.ty().drive(&mut visitor);
                }
            }
        }
        passed
    }

    /// Inline the calls of this body. Returns the inlined functions.
    fn inline_calls(ctx: &TransformCtx, body: &mut ExprBody) -> Result<HashSet<FunDeclId>, Span> {
        let mut inlined = HashSet::new();
        let passed = Self::passed_types(ctx, body);
        let mut todo: VecDeque<(BlockId, usize)> = body.body.indices().map(|id| (id, 0)).collect();
        while let Some((block_id, depth)) = todo.pop_front() {
            let Some(block) = body.body.get(block_id) else {
                continue;
            };
            let TerminatorKind::Call { call, .. } = &block.terminator.kind else {
                continue;
            };
            let Some(callee) = Self::callee_to_inline(ctx, call) else {
                continue;
            };
            if ctx.options.keep_called_closures
                && depth == 0
                && Self::called_closure(ctx, call).is_some_and(|id| !passed.contains(&id))
            {
                continue;
            }
            if depth >= MAX_DEPTH {
                return Err(block.terminator.span);
            }
            // A two-phase borrow is activated by the call that uses it. The inlined body starts by
            // moving the arguments instead: make them normal borrows. This is stricter: a program
            // that reads the value between the borrow and the call no longer borrow-checks.
            let arg_locals: HashSet<LocalId> = call
                .args
                .iter()
                .filter_map(|arg| match arg {
                    Operand::Move(place) => place.as_local(),
                    _ => None,
                })
                .collect();
            for block in &mut body.body {
                for st in &mut block.statements {
                    if let StatementKind::Assign(place, Rvalue::Ref { kind, .. }) = &mut st.kind
                        && matches!(kind, BorrowKind::TwoPhaseMut)
                        && place.as_local().is_some_and(|l| arg_locals.contains(&l))
                    {
                        *kind = BorrowKind::Mut;
                    }
                }
            }
            let first_new_block = body.body.next_idx();
            let decl = &ctx.translated.fun_decls[callee.id];
            if inline_call(body, block_id, decl, &callee.generics, true) {
                inlined.insert(callee.id);
                todo.extend(
                    body.body
                        .indices()
                        .filter(|id| *id >= first_new_block)
                        .map(|id| (id, depth + 1)),
                );
            }
        }
        Ok(inlined)
    }
}

/// Collects the functions and the impls that items refer to.
#[derive(Visitor)]
struct UsedItems<'a>(&'a mut HashSet<ItemId>);
impl VisitAst for UsedItems<'_> {
    fn enter_fun_decl_id(&mut self, id: &FunDeclId) {
        self.0.insert((*id).into());
    }
    fn enter_trait_impl_id(&mut self, id: &TraitImplId) {
        self.0.insert((*id).into());
    }
}

/// Collects the types that an item mentions.
#[derive(Visitor)]
struct MentionedTypes<'a>(&'a mut HashSet<TypeDeclId>);
impl VisitAst for MentionedTypes<'_> {
    fn enter_type_decl_id(&mut self, id: &TypeDeclId) {
        self.0.insert(*id);
    }
}

impl TransformPass for Transform {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        options.inline_mut_closures || !options.inline.is_empty()
    }

    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        // Compute the new bodies from the original ones, so that the result does not depend on the
        // order of the functions.
        let mut inlined = HashSet::new();
        let mut new_bodies = Vec::new();
        for (id, decl) in ctx.translated.fun_decls.iter_indexed() {
            let Some(body) = decl.body.as_unstructured() else {
                continue;
            };
            let mut body = body.clone();
            match Self::inline_calls(ctx, &mut body) {
                Ok(funs) if funs.is_empty() => {}
                Ok(funs) => {
                    // The inlined bodies may match on a variant that the caller constructs, or
                    // the other way around.
                    thread_known_variants(ctx, &mut body);
                    inlined.extend(funs);
                    new_bodies.push((id, body));
                }
                Err(span) => {
                    ctx.errors.borrow_mut().span_err(
                        &ctx.translated,
                        span,
                        "cannot inline this call, which leads to a recursive function",
                        Level::ERROR,
                    );
                }
            }
        }
        for (id, body) in new_bodies {
            ctx.translated.fun_decls[id].body = Body::Unstructured(body);
        }

        // Remove the inlined functions that nothing calls any more, with the implementations of the
        // `Fn*` traits for the closures we inlined. We only keep the declaration of the others:
        // their bodies were only needed here.
        let mut removable: HashSet<ItemId> = inlined
            .iter()
            .filter(|id| {
                ctx.translated
                    .fun_decls
                    .get(**id)
                    .is_some_and(|decl| !decl.item_meta.started_from)
            })
            .map(|id| ItemId::from(*id))
            .collect();
        let closure_of = |timpl: &TraitImpl| {
            let self_ty = timpl.impl_trait.generics.types.iter().next()?;
            let tref = self_ty.as_adt()?;
            matches!(timpl.src, TraitImplSource::Closure { .. }).then_some(tref.id)
        };
        let inlined_closures: HashSet<TypeDeclId> = ctx
            .translated
            .trait_impls
            .iter()
            .filter(|timpl| {
                timpl
                    .methods
                    .iter()
                    .any(|m| inlined.contains(&m.skip_binder.id))
            })
            .filter_map(closure_of)
            .collect();
        for timpl in ctx.translated.trait_impls.iter() {
            if closure_of(timpl).is_some_and(|id| inlined_closures.contains(&id)) {
                removable.insert(timpl.def_id.into());
                removable.extend(timpl.methods.iter().map(|m| ItemId::from(m.skip_binder.id)));
            }
        }
        // The closure implementations refer to each other: `call_once` calls `call_mut`. Keep what
        // the rest of the crate uses.
        loop {
            let mut used = HashSet::new();
            for item in ctx.translated.all_items() {
                if removable.contains(&item.id()) {
                    continue;
                }
                let mut visitor = UsedItems(&mut used);
                if let ItemRef::Type(decl) = item {
                    // The source of a closure type mentions the implementations: this is no use.
                    let _ = decl.generics.drive(&mut visitor);
                    let _ = decl.kind.drive(&mut visitor);
                } else {
                    let _ = item.drive(&mut visitor);
                }
            }
            let before = removable.len();
            removable.retain(|id| !used.contains(id));
            if removable.len() == before {
                break;
            }
        }
        for id in inlined_closures {
            // Without the implementations, this is a structure that holds the captured values.
            let has_impls = ctx.translated.trait_impls.iter().any(|timpl| {
                closure_of(timpl) == Some(id) && !removable.contains(&timpl.def_id.into())
            });
            if !has_impls && let Some(decl) = ctx.translated.type_decls.get_mut(id) {
                decl.src = TypeSource::Normal;
            }
        }
        for id in removable {
            ctx.translated.remove_item(id);
        }
        for id in inlined {
            if ctx.translated.fun_decls.get(id).is_none() {
                continue;
            }
            let selected = Self::is_selected(ctx, id);
            if let Some(decl) = ctx.translated.fun_decls.get_mut(id)
                && (selected || !decl.item_meta.is_local)
            {
                decl.body = Body::Opaque;
                decl.item_meta.opacity = ItemOpacity::Opaque;
            }
        }

        // The bodies of these functions were only available for inlining.
        let only_inlined: Vec<_> = ctx
            .translated
            .fun_decls
            .iter()
            .filter(|decl| {
                ctx.options
                    .inline_mut
                    .iter()
                    .any(|pat| pat.matches(&ctx.translated, &decl.item_meta.name))
            })
            .map(|decl| decl.def_id)
            .collect();
        for id in only_inlined {
            let decl = &mut ctx.translated.fun_decls[id];
            decl.body = Body::Opaque;
            decl.item_meta.opacity = ItemOpacity::Opaque;
        }
    }
}
