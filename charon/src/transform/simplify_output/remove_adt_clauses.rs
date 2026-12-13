//! `--remove-adt-clauses` strips trait clauses from type declarations when it's possible to do so.
//! Because it's not possible to recover associated type information when we remove clauses,
//! we don't remove clauses if any of them have associated types. For that reason,
//! this flag is best used with `--lift-associated-types`.
//!
//! Every reference to a clause removed in this way is replaced with a `TraitRefKind::BuiltinOrAuto
//! { builtin_data: RemovedAdtClause, .. }`.
//!
//! Lifting associated types adds a type parameter to an ADT for each associated type of its
//! clauses, e.g. `struct Position<F: Family>(u64, PhantomData<F>)` becomes
//! `struct Position<F, F_Ty>`. Once the clauses are removed, the body of the ADT may not use these
//! parameters. We remove the type parameters that the body does not use: otherwise two mentions
//! of the same type can disagree, e.g. `Position<F, Clause0_Ty>` and
//! `Position<F, Clause1_Clause0_Ty>` when the `F: Family` clause is reached both directly and
//! through the clause of another trait.

use std::collections::{HashMap, HashSet};
use std::ops::ControlFlow;

use crate::ast::*;
use crate::ids::{IndexMap, IndexVec};
use crate::transform::{TransformCtx, ctx::TransformPass};
use crate::utils::CycleDetector;

/// Compute whether a trait has associated types, even through supertraits.
fn has_assoc_types(
    translated: &TranslatedCrate,
    cache: &mut IndexMap<TraitDeclId, CycleDetector<bool>>,
    id: TraitDeclId,
) -> bool {
    if cache[id].start_processing() {
        let result = match translated.trait_decls.get(id) {
            Some(tdecl) => {
                !tdecl.types.is_empty()
                    || tdecl
                        .implied_clauses
                        .iter()
                        .any(|p| has_assoc_types(translated, cache, p.trait_.skip_binder.id))
            }
            None => false,
        };
        cache[id].done_processing(result);
    }
    match &cache[id] {
        CycleDetector::Processed(b) => *b,
        CycleDetector::Cyclic | CycleDetector::Processing => false,
        CycleDetector::Unprocessed => unreachable!(),
    }
}

/// ADTs that have at least one trait clause pointing at a trait with associated types
/// (transitively). We leave these ADTs entirely untouched.
fn untouchable_adts(translated: &TranslatedCrate) -> HashSet<TypeDeclId> {
    let mut cache: IndexMap<TraitDeclId, CycleDetector<bool>> = translated
        .trait_decls
        .map_ref_opt(|_| Some(CycleDetector::Unprocessed));
    translated
        .type_decls
        .iter()
        .filter(|d| {
            d.generics
                .trait_clauses
                .iter()
                .any(|c| has_assoc_types(translated, &mut cache, c.trait_.skip_binder.id))
        })
        .map(|d| d.def_id)
        .collect()
}

#[derive(Visitor)]
struct RemoveAdtClausesVisitor<'a> {
    translated: &'a TranslatedCrate,
    untouchable_adts: &'a HashSet<TypeDeclId>,
    binder_stack: BindingStack<GenericParams>,
}

impl VisitorWithBinderStack for RemoveAdtClausesVisitor<'_> {
    fn binder_stack_mut(&mut self) -> &mut BindingStack<GenericParams> {
        &mut self.binder_stack
    }
}

impl VisitAstMut for RemoveAdtClausesVisitor<'_> {
    fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ::std::ops::ControlFlow<Self::Break> {
        VisitWithBinderStack::new(self).visit(x)?;
        ::std::ops::ControlFlow::Continue(())
    }

    fn enter_type_decl(&mut self, decl: &mut TypeDecl) {
        if self.untouchable_adts.contains(&decl.def_id) {
            return;
        }
        decl.generics.trait_clauses.clear();
        decl.generics.trait_type_constraints.clear();
        // The wrapper has already pushed the (uncleared) generic params onto the binder stack.
        // Replace the top with the cleared version so dangling-clause detection works as we
        // descend into the body.
        *self.binder_stack.innermost_mut() = decl.generics.clone();
    }

    fn enter_type_decl_ref(&mut self, tref: &mut TypeDeclRef) {
        if !self.untouchable_adts.contains(&tref.id) {
            tref.generics.trait_refs.clear();
        }
    }

    fn enter_trait_ref(&mut self, tref: &mut TraitRef) {
        let TraitRefKind::Clause(var, _) = &tref.kind else {
            return;
        };
        if self
            .binder_stack
            .get_var::<_, GenericParams>(*var)
            .is_some()
        {
            return;
        }
        let new_kind = build_removed_clause_placeholder(self.translated, &tref.trait_decl_ref);
        tref.with_contents_mut(|contents| contents.kind = new_kind);
    }
}

/// Build a `BuiltinOrAuto { builtin_data: RemovedAdtClause, .. }` kind whose `parent_trait_refs`
/// recursively mirror the trait's implied clauses (each parent itself a `RemovedAdtClause`
/// placeholder).
///
/// Substitution into the parents' `trait_decl_ref`s uses a stub placeholder kind for `Self`
/// rather than the original (dangling) `Clause(var)`: otherwise we'd embed dangling clause refs
/// inside the synthesized parents, and the visitor never re-enters them.
fn build_removed_clause_placeholder(
    translated: &TranslatedCrate,
    trait_decl_ref: &TraitDeclRef,
) -> TraitRefKind {
    let trait_id = trait_decl_ref.id;
    let stub_tref = TraitRef::new(
        TraitRefKind::BuiltinOrAuto {
            builtin_data: BuiltinImplData::RemovedAdtClause,
            vtable: None,
            parent_trait_refs: Default::default(),
            types: Default::default(),
        },
        trait_decl_ref.clone(),
    );
    let parent_trait_refs: IndexVec<TraitClauseId, PolyTraitRef> = translated
        .trait_decls
        .get(trait_id)
        .map(|tdecl| {
            Substituted::new_for_trait_ref(&tdecl.implied_clauses, &stub_tref)
                .iter()
                .map(|s| {
                    let parent: TraitParam = s.substitute();
                    let erased_parent = parent.trait_.clone().erase();
                    let kind = build_removed_clause_placeholder(translated, &erased_parent);
                    PolyTraitRef::new(kind, parent.trait_)
                })
                .collect()
        })
        .unwrap_or_default();
    TraitRefKind::BuiltinOrAuto {
        builtin_data: BuiltinImplData::RemovedAdtClause,
        vtable: None,
        parent_trait_refs,
        types: Default::default(),
    }
}

/// Replaces the type arguments of the given parameters of ADTs with `()`.
#[derive(Visitor)]
struct HideArgsVisitor<'a> {
    params: &'a HashMap<TypeDeclId, HashSet<TypeVarId>>,
}

impl VisitAstMut for HideArgsVisitor<'_> {
    fn enter_type_decl_ref(&mut self, tref: &mut TypeDeclRef) {
        if let Some(params) = self.params.get(&tref.id) {
            for (id, ty) in tref.generics.types.iter_mut_enumerated() {
                if params.contains(&id) {
                    *ty = Ty::mk_unit();
                }
            }
        }
    }
}

/// Removes the type arguments of the given parameters of ADTs.
#[derive(Visitor)]
struct RemoveArgsVisitor<'a> {
    params: &'a HashMap<TypeDeclId, HashSet<TypeVarId>>,
}

impl VisitAstMut for RemoveArgsVisitor<'_> {
    fn enter_type_decl_ref(&mut self, tref: &mut TypeDeclRef) {
        if let Some(params) = self.params.get(&tref.id) {
            tref.generics.types = std::mem::take(&mut tref.generics.types)
                .into_iter_enumerated()
                .filter(|(id, _)| !params.contains(id))
                .map(|(_, ty)| ty)
                .collect();
        }
    }
}

/// Records the type variables bound at the level of the visited item.
#[derive(Default)]
struct UsedTypeVars(HashSet<TypeVarId>);

impl VarsVisitor for UsedTypeVars {
    fn visit_type_var(&mut self, v: TypeDbVar) -> Option<Ty> {
        if let DeBruijnVar::Bound(DeBruijnId::ZERO, id) = v {
            self.0.insert(id);
        }
        None
    }
}

/// Renumbers the type variables bound at the level of the visited item, and replaces the removed
/// ones with an error type.
struct RenumberTypeVars<'a> {
    new_ids: &'a IndexMap<TypeVarId, Option<TypeVarId>>,
}

impl VarsVisitor for RenumberTypeVars<'_> {
    fn visit_type_var(&mut self, v: TypeDbVar) -> Option<Ty> {
        let DeBruijnVar::Bound(DeBruijnId::ZERO, id) = v else {
            return None;
        };
        Some(match self.new_ids.get(id).copied().flatten() {
            Some(new_id) => TyKind::TypeVar(DeBruijnVar::Bound(DeBruijnId::ZERO, new_id)).into_ty(),
            None => TyKind::Error("removed unused type parameter".to_owned()).into_ty(),
        })
    }
}

fn mentions_error_ty<T: AstVisitable>(x: &T) -> bool {
    struct FindError;
    impl Visitor for FindError {
        type Break = ();
    }
    impl VisitAst for FindError {
        fn visit_ty(&mut self, ty: &Ty) -> ControlFlow<()> {
            if let TyKind::Error(_) = ty.kind() {
                ControlFlow::Break(())
            } else {
                self.visit_inner(ty)
            }
        }
    }
    x.drive(&mut FindError).is_break()
}

/// Remove the type parameters that the body of an ADT whose clauses we removed does not use. Rust
/// rejects unused type parameters (they must at least appear in a `PhantomData`), so these are
/// parameters that `--lift-associated-types` added for the associated types of the removed clauses,
/// and parameters that the body only used through these associated types (`T` in
/// `struct S<T: Trait>(T::Assoc)`). A parameter that is only passed to removed parameters of
/// other ADTs is unused too. The removed parameters carry no data, so this identifies no two
/// different types.
fn remove_unused_type_params(ctx: &mut TransformCtx, untouchable: &HashSet<TypeDeclId>) {
    // The ADTs whose type parameters we may remove, with the parameters that we have not found a
    // use of yet. `PhantomData` does not use its parameter, so we skip lang items.
    let mut unused: HashMap<TypeDeclId, HashSet<TypeVarId>> = ctx
        .translated
        .type_decls
        .iter()
        .filter(|d| {
            !untouchable.contains(&d.def_id)
                && matches!(d.src, TypeSource::Normal)
                && d.item_meta.lang_item.is_none()
                && matches!(d.kind, TypeDeclKind::Struct(_) | TypeDeclKind::Enum(_))
                && !d.generics.types.is_empty()
        })
        .map(|d| (d.def_id, d.generics.types.indices().collect()))
        .collect();
    // Compute the greatest fixed point: remove the parameters we find a use of until there are
    // no more.
    loop {
        let mut changed = false;
        let ids: Vec<TypeDeclId> = unused.keys().copied().collect();
        for id in ids {
            let mut kind = ctx.translated.type_decls[id].kind.clone();
            let _ = kind.drive_mut(&mut HideArgsVisitor { params: &unused });
            let mut used = UsedTypeVars::default();
            kind.visit_vars(&mut used);
            let params = unused.get_mut(&id).unwrap();
            let len = params.len();
            params.retain(|param| !used.0.contains(param));
            changed |= params.len() != len;
        }
        if !changed {
            break;
        }
    }
    unused.retain(|_, params| !params.is_empty());
    if unused.is_empty() {
        return;
    }

    for (id, params) in &unused {
        let decl = &mut ctx.translated.type_decls[*id];
        let mut next_id = TypeVarId::ZERO;
        let new_ids: IndexMap<TypeVarId, Option<TypeVarId>> = decl
            .generics
            .types
            .iter()
            .map(|param| {
                (!params.contains(&param.index)).then(|| {
                    let new_id = next_id;
                    next_id += 1;
                    new_id
                })
            })
            .collect();
        decl.generics.types = std::mem::take(&mut decl.generics.types)
            .into_iter()
            .filter(|param| !params.contains(&param.index))
            .enumerate()
            .map(|(i, param)| TypeParam {
                index: TypeVarId::new(i),
                ..param
            })
            .collect();
        decl.visit_vars(&mut RenumberTypeVars { new_ids: &new_ids });
        // Remove the predicates on the removed parameters.
        decl.generics
            .outlives
            .retain(|pred| !mentions_error_ty(pred));
    }
    let _ = ctx
        .translated
        .drive_mut(&mut RemoveArgsVisitor { params: &unused });
}

pub struct Transform;
impl TransformPass for Transform {
    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        if !ctx.options.remove_adt_clauses {
            return;
        }
        let untouchable = untouchable_adts(&ctx.translated);
        ctx.for_each_item_mut(|ctx, mut item| {
            let _ = item.drive_mut(&mut RemoveAdtClausesVisitor {
                translated: &ctx.translated,
                untouchable_adts: &untouchable,
                binder_stack: BindingStack::empty(),
            });
        });
        remove_unused_type_params(ctx, &untouchable);
    }
}
