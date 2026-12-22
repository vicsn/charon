//! Replace the lazily initialized statics by the value that their initializer returns.
//!
//! ```text
//! static TABLE: LazyLock<Table> = LazyLock::new(build);
//! fn table() -> &'static Table { &TABLE }
//! ```
//! becomes
//! ```text
//! static TABLE: Table = build();
//! fn table() -> &'static Table { &TABLE }
//! ```
//! The value of a `LazyLock` is a function pointer until the first access, which tools such as
//! Aeneas do not support, and the state of the lock is not visible from outside: every access
//! returns what `build` returned. The translation then differs from the program in one way: it
//! says that `build` runs each time the static is read. That is the same if `build` is
//! deterministic and has no other effect than its result.
//!
//! The pass does nothing if the crate uses a `LazyLock` with a function pointer otherwise.
use std::collections::HashSet;

use derive_generic_visitor::*;

use crate::name_matcher::NamePattern;
use crate::transform::{
    TransformCtx, ctx::TransformPass, normalize::skip_trait_refs_when_known::normalize_method_call,
};
use crate::ullbc_ast::*;

/// Replaces `LazyLock<T, fn() -> T>` by `T`.
#[derive(Visitor)]
struct ReplaceType {
    lazy: TypeDeclId,
}

impl ReplaceType {
    fn value_type(&self, ty: &Ty) -> Option<Ty> {
        if let TyKind::Adt(tref) = ty.kind()
            && tref.id == self.lazy
            && let mut types = tref.generics.types.iter()
            && let (Some(value), Some(init)) = (types.next(), types.next())
            && matches!(init.kind(), TyKind::FnPtr(_))
        {
            return Some(value.clone());
        }
        None
    }
}

impl VisitAstMut for ReplaceType {
    fn visit_ty(&mut self, ty: &mut Ty) -> ControlFlow<Self::Break> {
        self.visit_inner(ty)?;
        if let Some(value) = self.value_type(ty) {
            *ty = value;
        }
        Continue(())
    }
}

/// Collects the items that an item refers to.
#[derive(Visitor)]
struct UsedItems<'a>(&'a mut HashSet<ItemId>);
impl VisitAst for UsedItems<'_> {
    fn enter_fun_decl_id(&mut self, id: &FunDeclId) {
        self.0.insert((*id).into());
    }
    fn enter_type_decl_id(&mut self, id: &TypeDeclId) {
        self.0.insert((*id).into());
    }
    fn enter_trait_impl_id(&mut self, id: &TraitImplId) {
        self.0.insert((*id).into());
    }
}

/// The calls to the functions of `LazyLock`.
enum LazyCall {
    New,
    Access,
}

fn lazy_call(ctx: &TransformCtx, call: &Call) -> Option<LazyCall> {
    let FnOperand::Regular(fn_ptr) = &call.func else {
        return None;
    };
    let normalized = normalize_method_call(ctx, fn_ptr);
    let FnPtrKind::Fun(id) = *normalized.as_ref().unwrap_or(fn_ptr).kind else {
        return None;
    };
    let name = ctx.translated.item_name(id);
    let matches = |pattern: &str| {
        NamePattern::parse(pattern)
            .unwrap()
            .matches(&ctx.translated, name)
    };
    if matches("std::sync::lazy_lock::_::new") {
        Some(LazyCall::New)
    } else if matches("std::sync::lazy_lock::_::deref") || matches("std::sync::lazy_lock::_::force")
    {
        Some(LazyCall::Access)
    } else {
        None
    }
}

/// If this is the body of `static X: LazyLock<T> = LazyLock::new(f)`: the block that calls
/// `LazyLock::new`, and `f`.
fn initializer(ctx: &TransformCtx, body: &ExprBody) -> Option<(BlockId, FnPtr)> {
    let mut found = None;
    for (id, block) in body.body.iter_enumerated() {
        let TerminatorKind::Call { call, .. } = &block.terminator.kind else {
            continue;
        };
        if !matches!(lazy_call(ctx, call), Some(LazyCall::New)) || found.is_some() {
            return None;
        }
        let [Operand::Move(arg)] = call.args.as_slice() else {
            return None;
        };
        let init = block
            .statements
            .iter()
            .rev()
            .find_map(|st| match &st.kind {
                StatementKind::Assign(
                    dest,
                    Rvalue::UnaryOp(UnOp::Cast(CastKind::FnDefToFnPtr), Operand::Const(f)),
                ) if dest == arg => match f.kind() {
                    ConstantExprKind::FnDef(f) => Some(f.clone()),
                    _ => None,
                },
                _ => None,
            })?;
        found = Some((id, init));
    }
    found
}

pub struct Transform;

impl TransformPass for Transform {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        options.inline_mut_closures || !options.inline.is_empty()
    }

    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        let pattern = NamePattern::parse("std::sync::lazy_lock::LazyLock").unwrap();
        let Some(lazy) = ctx
            .translated
            .type_decls
            .iter()
            .find(|decl| pattern.matches(&ctx.translated, &decl.item_meta.name))
            .map(|decl| decl.def_id)
        else {
            return;
        };
        let replace = ReplaceType { lazy };

        // The statics to lower.
        let mut initializers = Vec::new();
        for global in ctx.translated.global_decls.iter() {
            if replace.value_type(&global.ty).is_none() {
                continue;
            }
            if let Some(id) = global.init_fun_id()
                && let Some(decl) = ctx.translated.fun_decls.get(id)
                && let Some(body) = decl.body.as_unstructured()
                && let Some((block, init)) = initializer(ctx, body)
            {
                initializers.push((id, block, init));
            } else {
                return;
            }
        }
        // Every other use must be an access.
        for (id, decl) in ctx.translated.fun_decls.iter_indexed() {
            let Some(body) = decl.body.as_unstructured() else {
                continue;
            };
            let lowered = initializers.iter().any(|(init, _, _)| *init == id);
            if !lowered
                && body.body.iter().any(|block| {
                    matches!(&block.terminator.kind, TerminatorKind::Call { call, .. }
                        if matches!(lazy_call(ctx, call), Some(LazyCall::New)))
                })
            {
                return;
            }
        }

        // Read the static instead of calling `deref`.
        let mut accesses = Vec::new();
        for (id, decl) in ctx.translated.fun_decls.iter_indexed() {
            let Some(body) = decl.body.as_unstructured() else {
                continue;
            };
            for (block_id, block) in body.body.iter_enumerated() {
                if let TerminatorKind::Call { call, .. } = &block.terminator.kind
                    && matches!(lazy_call(ctx, call), Some(LazyCall::Access))
                    && let [Operand::Move(arg) | Operand::Copy(arg)] = call.args.as_slice()
                    && let TyKind::Ref(_, ty, _) = arg.ty().kind()
                    && replace.value_type(ty).is_some()
                {
                    accesses.push((id, block_id));
                }
            }
        }
        for (id, block_id) in accesses {
            let body = ctx.translated.fun_decls[id]
                .body
                .as_unstructured_mut()
                .unwrap();
            let block = &mut body.body[block_id];
            if let TerminatorKind::Call {
                call, dest, target, ..
            } = &block.terminator.kind
            {
                let st = StatementKind::Assign(
                    dest.clone(),
                    Rvalue::Use(call.args[0].clone(), WithRetag::Yes),
                );
                let target = *target;
                let span = block.terminator.span;
                block.statements.push(Statement::new(span, st));
                block.terminator.kind = TerminatorKind::Goto { target };
            }
        }

        // Call the initializers.
        for (id, block_id, init) in initializers {
            let body = ctx.translated.fun_decls[id]
                .body
                .as_unstructured_mut()
                .unwrap();
            let block = &mut body.body[block_id];
            for st in &mut block.statements {
                if let StatementKind::Assign(
                    _,
                    Rvalue::UnaryOp(UnOp::Cast(CastKind::FnDefToFnPtr), _),
                ) = &st.kind
                {
                    st.kind = StatementKind::Nop;
                }
            }
            if let TerminatorKind::Call { call, .. } = &mut block.terminator.kind {
                call.func = FnOperand::Regular(init);
                call.args.clear();
            }
        }

        let _ = ctx.translated.drive_mut(&mut ReplaceType { lazy });

        // Remove what only served the lock: its functions, and the implementations of `FnOnce` for
        // function pointers.
        let prefix = NamePattern::parse("std::sync::lazy_lock").unwrap();
        let mut unused: HashSet<ItemId> = HashSet::new();
        for item in ctx.translated.all_items() {
            let is_lazy = prefix.matches(&ctx.translated, &item.item_meta().name);
            if is_lazy {
                unused.insert(item.id());
            }
        }
        for timpl in ctx.translated.trait_impls.iter() {
            if let Some(ty) = timpl.impl_trait.generics.types.iter().next()
                && matches!(ty.kind(), TyKind::FnPtr(_))
            {
                unused.insert(timpl.def_id.into());
                for method in timpl.methods.iter() {
                    unused.insert(method.skip_binder.id.into());
                }
            }
        }
        loop {
            let mut used = HashSet::new();
            for item in ctx.translated.all_items() {
                if !unused.contains(&item.id()) {
                    let _ = item.drive(&mut UsedItems(&mut used));
                }
            }
            let before = unused.len();
            unused.retain(|id| !used.contains(id));
            if unused.len() == before {
                break;
            }
        }
        for id in unused {
            ctx.translated.remove_item(id);
        }
    }
}
