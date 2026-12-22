//! `--dissolve-traits`: turn the methods of the impls of some traits into plain functions.
//!
//! ```text
//! trait Shape { type Builder: Build<Shape = Self>; fn area(&self) -> u32; }
//! trait Build { type Shape: Shape<Builder = Self>; fn build(self) -> Self::Shape; }
//! ```
//! These traits refer to each other, and so do their impls: a tool that translates a trait to a
//! structure can not define them. If the program only calls the methods on known types, nothing
//! needs the traits: each call refers to the function of the impl directly.
//!
//! The impls of these traits get a copy of the default methods they use (as with
//! `--duplicate-defaulted-methods`), so that no function is generic over an implementation. Then
//! this pass removes the traits and their impls. It keeps them if a function still uses them.
use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::formatter::IntoFormatter;
use crate::options::TranslateOptions;
use crate::pretty::FmtWithCtx;
use crate::transform::{TransformCtx, ctx::TransformPass};

/// Whether `--dissolve-traits` selects this trait.
pub(crate) fn is_dissolved(ctx: &TransformCtx, id: TraitDeclId) -> bool {
    let name = ctx.translated.item_name(id);
    ctx.options
        .dissolve_traits
        .iter()
        .any(|pat| pat.matches(&ctx.translated, name))
}

/// Collects the traits and the impls that an item refers to, apart from its name.
#[derive(Visitor)]
struct UsedTraits<'a>(&'a mut HashSet<ItemId>);
impl VisitAst for UsedTraits<'_> {
    fn enter_trait_decl_id(&mut self, id: &TraitDeclId) {
        self.0.insert((*id).into());
    }
    fn enter_trait_impl_id(&mut self, id: &TraitImplId) {
        self.0.insert((*id).into());
    }
}

pub struct Transform;

impl TransformPass for Transform {
    fn should_run(&self, options: &TranslateOptions) -> bool {
        !options.dissolve_traits.is_empty()
    }

    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        let decls: HashSet<TraitDeclId> = ctx
            .translated
            .trait_decls
            .iter()
            .map(|decl| decl.def_id)
            .filter(|id| is_dissolved(ctx, *id))
            .collect();
        let impls: HashSet<TraitImplId> = ctx
            .translated
            .trait_impls
            .iter()
            .filter(|timpl| decls.contains(&timpl.impl_trait.id))
            .map(|timpl| timpl.def_id)
            .collect();

        // The default methods of the traits: the impls have copies.
        let defaults: HashSet<FunDeclId> = ctx
            .translated
            .fun_decls
            .iter()
            .filter(|decl| {
                matches!(&decl.src, FunSource::TraitDefault { trait_ref, .. }
                    if decls.contains(&trait_ref.id))
            })
            .map(|decl| decl.def_id)
            .collect();

        let mut used = HashSet::new();
        for decl in ctx.translated.fun_decls.iter() {
            if defaults.contains(&decl.def_id) {
                continue;
            }
            let mut visitor = UsedTraits(&mut used);
            let _ = decl.generics.drive(&mut visitor);
            let _ = decl.signature.drive(&mut visitor);
            let _ = decl.body.drive(&mut visitor);
        }
        for decl in ctx.translated.type_decls.iter() {
            let mut visitor = UsedTraits(&mut used);
            let _ = decl.generics.drive(&mut visitor);
            let _ = decl.kind.drive(&mut visitor);
        }
        for timpl in ctx.translated.trait_impls.iter() {
            if !impls.contains(&timpl.def_id) {
                let mut visitor = UsedTraits(&mut used);
                let _ = timpl.generics.drive(&mut visitor);
                let _ = timpl.impl_trait.drive(&mut visitor);
                let _ = timpl.implied_trait_refs.drive(&mut visitor);
            }
        }
        let item = impls
            .iter()
            .map(|id| ItemId::from(*id))
            .chain(decls.iter().map(|id| ItemId::from(*id)))
            .find(|id| used.contains(id));
        if let Some(id) = item {
            let span = ctx.translated.get_item(id).unwrap().item_meta().span;
            let name = ctx
                .translated
                .item_name(id)
                .with_ctx(&ctx.into_fmt())
                .to_string();
            crate::register_error!(
                ctx,
                span,
                "cannot dissolve this trait or impl, which a function still uses: {name}"
            );
            return;
        }

        // Without the impl, its methods are functions of the implementing type.
        let self_tys: HashMap<TraitImplId, Binder<Ty>> = impls
            .iter()
            .filter_map(|id| {
                let timpl = ctx.translated.trait_impls.get(*id)?;
                let self_ty = timpl.impl_trait.generics.types.iter().next()?.clone();
                let ty = Binder::new(
                    BinderKind::InherentImplBlock,
                    timpl.generics.clone(),
                    self_ty,
                );
                Some((*id, ty))
            })
            .collect();
        for decl in ctx.translated.fun_decls.iter_mut() {
            for elem in &mut decl.item_meta.name.name {
                if let PathElem::Impl(ImplElem::Trait(id)) = elem
                    && let Some(self_ty) = self_tys.get(id)
                {
                    *elem = PathElem::Impl(ImplElem::Ty(Box::new(self_ty.clone())));
                }
            }
            if matches!(&decl.src, FunSource::TraitImpl { impl_ref, .. } if impls.contains(&impl_ref.id))
            {
                decl.src = FunSource::Normal;
            }
        }
        for id in defaults {
            ctx.translated.remove_item(id.into());
        }
        for id in impls {
            ctx.translated.remove_item(id.into());
        }
        for id in decls {
            ctx.translated.remove_item(id.into());
        }
    }
}
