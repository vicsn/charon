//! Replace the items of dependencies by those of models of them (`--models`).
//!
//! A model of a crate is a crate with the same name, module paths and signatures, written in safe
//! Rust, typically in place of an implementation that uses `unsafe`. Charon translates it on its
//! own, with `--translate-all-methods`. This pass then matches the items of the model with the
//! items of the translated crate by name, replaces each matched item of the modeled crate by the
//! item of the model, and adds the items that these refer to and that the crate lacks, such as the
//! private helpers of the model. The signature of a replaced item must equal the signature of the
//! item it replaces, so that every caller stays well-typed.
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::ops::ControlFlow::{self, Continue};

use crate::ast::*;
use crate::errors::Level;
use crate::formatter::IntoFormatter;
use crate::transform::{TransformCtx, ctx::TransformPass};

pub struct Transform;
impl TransformPass for Transform {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        !options.models.is_empty()
    }

    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        for path in ctx.options.models.clone() {
            match crate::deserialize_llbc(&path) {
                Ok(model) => link(ctx, model),
                Err(err) => error(
                    ctx,
                    None,
                    &format!("cannot read the model {}: {err}", path.display()),
                ),
            }
        }
        // The added items need short names; recompute them all.
        super::compute_short_names::Transform.transform_ctx(ctx);
    }
}

fn error(ctx: &TransformCtx, span: Option<Span>, msg: &str) {
    let span = span.unwrap_or_else(Span::dummy);
    ctx.errors
        .borrow_mut()
        .span_err(&ctx.translated, span, msg, Level::ERROR);
}

fn warning(ctx: &TransformCtx, span: Option<Span>, msg: &str) {
    let span = span.unwrap_or_else(Span::dummy);
    ctx.errors
        .borrow_mut()
        .span_err(&ctx.translated, span, msg, Level::WARNING);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum AssocKind {
    Type,
    Method,
    Const,
}

fn kind_key(id: ItemId) -> u8 {
    match id {
        ItemId::Type(_) => 0,
        ItemId::Fun(_) => 1,
        ItemId::Global(_) => 2,
        ItemId::TraitDecl(_) => 3,
        ItemId::TraitImpl(_) => 4,
    }
}

/// The full names of the items of a crate, as text: the two crates number their items
/// differently, but print the names of corresponding items identically.
fn names(krate: &TranslatedCrate) -> HashMap<ItemId, String> {
    let fmt = krate.into_fmt();
    krate
        .item_names
        .iter()
        .map(|(id, name)| (*id, name.full_name(&fmt).to_string()))
        .collect()
}

/// The item ids that `x` refers to.
fn item_refs<T: AstVisitable>(x: &T) -> Vec<ItemId> {
    let mut refs = Vec::new();
    x.dyn_visit(|id: &TypeDeclId| refs.push(ItemId::Type(*id)));
    x.dyn_visit(|id: &FunDeclId| refs.push(ItemId::Fun(*id)));
    x.dyn_visit(|id: &GlobalDeclId| refs.push(ItemId::Global(*id)));
    x.dyn_visit(|id: &TraitDeclId| refs.push(ItemId::TraitDecl(*id)));
    x.dyn_visit(|id: &TraitImplId| refs.push(ItemId::TraitImpl(*id)));
    refs
}

/// The trait methods that `x` calls, as (trait, method) pairs.
fn method_refs<T: AstVisitable>(x: &T) -> Vec<(TraitDeclId, TraitMethodId)> {
    let mut refs = Vec::new();
    x.dyn_visit(|fn_ptr: &FnPtr| {
        if let FnPtrKind::Trait(trait_ref, method) = fn_ptr.kind.as_ref() {
            refs.push((trait_ref.trait_decl_ref.id, *method));
        }
    });
    refs
}

/// Renumbers the associated items of traits, given the trait each occurrence belongs to.
#[derive(derive_generic_visitor::Visitor)]
struct AssocRemap<'a> {
    remap: &'a mut dyn FnMut(TraitDeclId, AssocKind, usize) -> usize,
}

impl AssocRemap<'_> {
    fn method(&mut self, t: TraitDeclId, id: &mut TraitMethodId) {
        *id = TraitMethodId::new((self.remap)(t, AssocKind::Method, id.index()));
    }
    fn ty(&mut self, t: TraitDeclId, id: &mut AssocTypeId) {
        *id = AssocTypeId::new((self.remap)(t, AssocKind::Type, id.index()));
    }
    fn konst(&mut self, t: TraitDeclId, id: &mut AssocConstId) {
        *id = AssocConstId::new((self.remap)(t, AssocKind::Const, id.index()));
    }
    fn enter(&mut self, x: &mut dyn std::any::Any) {
        if let Some(fn_ptr) = x.downcast_mut::<FnPtr>() {
            if let FnPtrKind::Trait(trait_ref, method) = fn_ptr.kind.as_mut() {
                let t = trait_ref.trait_decl_ref.id;
                self.method(t, method);
            }
        } else if let Some(src) = x.downcast_mut::<FunSource>() {
            match src {
                FunSource::TraitDefault { trait_ref, item_id }
                | FunSource::TraitImpl {
                    trait_ref, item_id, ..
                } => {
                    let t = trait_ref.id;
                    self.method(t, item_id);
                }
                _ => {}
            }
        } else if let Some(src) = x.downcast_mut::<GlobalSource>() {
            match src {
                GlobalSource::TraitDefault { trait_ref, item_id }
                | GlobalSource::TraitImpl {
                    trait_ref, item_id, ..
                } => {
                    let t = trait_ref.id;
                    self.konst(t, item_id);
                }
                _ => {}
            }
        } else if let Some(kind) = x.downcast_mut::<BinderKind>() {
            match kind {
                BinderKind::TraitMethod(t, id) => {
                    let t = *t;
                    self.method(t, id)
                }
                BinderKind::TraitType(t, id) => {
                    let t = *t;
                    self.ty(t, id)
                }
                _ => {}
            }
        } else if let Some(kind) = x.downcast_mut::<TyKind>() {
            if let TyKind::TraitType(trait_ref, id, _) = kind {
                let t = trait_ref.trait_decl_ref.id;
                self.ty(t, id);
            }
        } else if let Some(c) = x.downcast_mut::<TraitTypeConstraint>() {
            let t = c.trait_ref.trait_decl_ref.id;
            self.ty(t, &mut c.type_id);
        } else if let Some(kind) = x.downcast_mut::<TraitRefKind>() {
            if let TraitRefKind::ItemClause {
                trait_ref, type_id, ..
            } = kind
            {
                let t = trait_ref.trait_decl_ref.id;
                self.ty(t, type_id);
            }
        } else if let Some(kind) = x.downcast_mut::<ConstantExprKind>() {
            if let ConstantExprKind::TraitConst(trait_ref, id) = kind {
                let t = trait_ref.trait_decl_ref.id;
                self.konst(t, id);
            }
        } else if let Some(id) = x.downcast_mut::<MaybeAssocItemId>() {
            if let MaybeAssocItemId::Assoc(t, item) = id {
                let t = *t;
                match item {
                    AssocItemId::Type(id) => self.ty(t, id),
                    AssocItemId::Method(id) => self.method(t, id),
                    AssocItemId::Const(id) => self.konst(t, id),
                }
            }
        }
    }
}

impl VisitAstMut for AssocRemap<'_> {
    fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
        self.enter(x);
        x.drive_mut(self)?;
        Continue(())
    }
}

/// Turns the free variables of an item back into variables bound at the top level: the model went
/// through all the passes, including the one that frees them, but the crate has not yet.
#[derive(Default, derive_generic_visitor::Visitor)]
struct BindVarVisitor {
    binder_depth: DeBruijnId,
}

impl VisitorWithBinderDepth for BindVarVisitor {
    fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
        &mut self.binder_depth
    }
}

impl VisitAstMut for BindVarVisitor {
    fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
        VisitWithBinderDepth::new(self).visit(x)
    }

    fn exit_de_bruijn_var<T: AstVisitable + crate::ids::Idx>(&mut self, var: &mut DeBruijnVar<T>) {
        if let DeBruijnVar::Free(varid) = var {
            *var = DeBruijnVar::Bound(self.binder_depth, *varid)
        }
    }
}

fn assoc_names(names: &AssocItemNames, kind: AssocKind) -> Vec<TraitItemName> {
    match kind {
        AssocKind::Type => names.types.iter().copied().collect(),
        AssocKind::Method => names.methods.iter().copied().collect(),
        AssocKind::Const => names.consts.iter().copied().collect(),
    }
}

/// The index of `name` among the associated items of `kind` in `names`, added if missing.
fn assoc_index(names: &mut AssocItemNames, kind: AssocKind, name: TraitItemName) -> usize {
    match kind {
        AssocKind::Type => match names.types.iter().position(|n| *n == name) {
            Some(i) => i,
            None => names.types.push(name).index(),
        },
        AssocKind::Method => match names.methods.iter().position(|n| *n == name) {
            Some(i) => i,
            None => names.methods.push(name).index(),
        },
        AssocKind::Const => match names.consts.iter().position(|n| *n == name) {
            Some(i) => i,
            None => names.consts.push(name).index(),
        },
    }
}

fn reserve(krate: &mut TranslatedCrate, like: ItemId) -> ItemId {
    match like {
        ItemId::Type(_) => ItemId::Type(krate.type_decls.reserve_slot()),
        ItemId::Fun(_) => ItemId::Fun(krate.fun_decls.reserve_slot()),
        ItemId::Global(_) => ItemId::Global(krate.global_decls.reserve_slot()),
        ItemId::TraitDecl(_) => ItemId::TraitDecl(krate.trait_decls.reserve_slot()),
        ItemId::TraitImpl(_) => ItemId::TraitImpl(krate.trait_impls.reserve_slot()),
    }
}

fn method_names(krate: &TranslatedCrate, t: TraitDeclId) -> BTreeSet<TraitItemName> {
    let Some(decl) = krate.trait_decls.get(t) else {
        return BTreeSet::new();
    };
    decl.methods.iter().map(|m| m.name()).collect()
}

struct Linker<'m> {
    model: &'m TranslatedCrate,
    model_names: HashMap<ItemId, String>,
    /// The items of the crate by kind and name; `None` for names that several items share.
    index: HashMap<(u8, String), Option<ItemId>>,
    /// Model ids to crate ids.
    map: HashMap<ItemId, ItemId>,
    /// The model items to copy into the crate, in discovery order.
    imported: Vec<ItemId>,
    imported_set: HashSet<ItemId>,
    queue: VecDeque<ItemId>,
    /// The methods kept of each imported trait declaration (model ids).
    keep: HashMap<TraitDeclId, BTreeSet<TraitItemName>>,
}

impl<'m> Linker<'m> {
    fn is_modeled(&self, id: ItemId) -> bool {
        self.model.item_names.get(&id).is_some_and(|name| {
            matches!(name.name.first(), Some(PathElem::Ident(c, _)) if *c == self.model.crate_name)
        })
    }

    fn lookup(&self, id: ItemId) -> Option<ItemId> {
        let name = self.model_names.get(&id)?;
        self.index
            .get(&(kind_key(id), name.clone()))
            .copied()
            .flatten()
    }

    fn method_name(&self, t: TraitDeclId, m: TraitMethodId) -> TraitItemName {
        self.model.assoc_item_names[t].methods[m]
    }

    fn enqueue(&mut self, krate: &TranslatedCrate, id: ItemId) {
        if self.imported_set.insert(id) {
            self.imported.push(id);
            if let ItemId::TraitDecl(t) = id {
                // Keep the methods that the crate uses.
                let target = *self.map[&id].as_trait_decl().unwrap();
                self.keep.insert(t, method_names(krate, target));
            }
        }
        self.queue.push_back(id);
    }

    /// The crate id of a model item, importing the item if the crate lacks it or if it belongs
    /// to the modeled crate.
    fn resolve(&mut self, krate: &mut TranslatedCrate, id: ItemId) -> ItemId {
        if let Some(target) = self.map.get(&id) {
            return *target;
        }
        let found = self.lookup(id);
        let target = found.unwrap_or_else(|| reserve(krate, id));
        self.map.insert(id, target);
        if found.is_none() || self.is_modeled(id) {
            self.enqueue(krate, id);
        }
        target
    }

    /// The methods of trait `t` (model id) that imported items must provide.
    fn kept_methods(&self, krate: &TranslatedCrate, t: TraitDeclId) -> BTreeSet<TraitItemName> {
        match self.keep.get(&t) {
            Some(keep) => keep.clone(),
            None => method_names(
                krate,
                *self.map[&ItemId::TraitDecl(t)].as_trait_decl().unwrap(),
            ),
        }
    }

    /// The model item, restricted to the methods that are kept.
    fn restricted(&self, krate: &TranslatedCrate, id: ItemId) -> Option<ItemByVal> {
        let item = self.model.get_item(id)?;
        Some(match item {
            ItemRef::TraitDecl(decl) => {
                let mut decl = decl.clone();
                let keep = &self.keep[&decl.def_id];
                decl.methods.retain(|_, m| keep.contains(&m.name()));
                decl.vtable = None;
                ItemByVal::TraitDecl(decl)
            }
            ItemRef::TraitImpl(imp) => {
                let mut imp = imp.clone();
                let t = imp.impl_trait.id;
                let keep = self.kept_methods(krate, t);
                imp.methods
                    .retain(|m, _| keep.contains(&self.method_name(t, m)));
                imp.vtable = VTableDecl::Lazy;
                ItemByVal::TraitImpl(imp)
            }
            ItemRef::Type(d) => ItemByVal::Type(d.clone()),
            ItemRef::Fun(d) => ItemByVal::Fun(d.clone()),
            ItemRef::Global(d) => ItemByVal::Global(d.clone()),
        })
    }

    fn process(&mut self, krate: &mut TranslatedCrate, id: ItemId) {
        if let ItemId::TraitImpl(i) = id
            && let Some(imp) = self.model.trait_impls.get(i)
        {
            self.resolve(krate, ItemId::TraitDecl(imp.impl_trait.id));
        }
        let Some(item) = self.restricted(krate, id) else {
            return;
        };
        let (items, methods) = match &item {
            ItemByVal::Type(d) => (item_refs(d), method_refs(d)),
            ItemByVal::Fun(d) => (item_refs(d), method_refs(d)),
            ItemByVal::Global(d) => (item_refs(d), method_refs(d)),
            ItemByVal::TraitDecl(d) => (item_refs(d), method_refs(d)),
            ItemByVal::TraitImpl(d) => (item_refs(d), method_refs(d)),
        };
        for r in items {
            self.resolve(krate, r);
        }
        for (t, m) in methods {
            let name = self.method_name(t, m);
            if let Some(keep) = self.keep.get_mut(&t)
                && keep.insert(name)
            {
                // The trait and its imported impls must now provide this method too.
                let again: Vec<ItemId> = self
                    .imported
                    .iter()
                    .copied()
                    .filter(|i| match i {
                        ItemId::TraitDecl(d) => *d == t,
                        ItemId::TraitImpl(i) => self.model.trait_impls[*i].impl_trait.id == t,
                        _ => false,
                    })
                    .collect();
                self.queue.extend(again);
            }
        }
    }
}

/// Compare the signature of an item of the crate with that of its model, once renumbered.
fn same_signature(old: ItemRef<'_>, new: ItemRef<'_>) -> Result<(), String> {
    fn generics(old: &GenericParams, new: &GenericParams) -> Result<(), String> {
        let count = |g: &GenericParams| {
            (
                g.regions.len(),
                g.types.len(),
                g.const_generics.len(),
                g.trait_clauses.len(),
            )
        };
        if count(old) != count(new) {
            return Err("its generic parameters differ".into());
        }
        let traits = |g: &GenericParams| {
            g.trait_clauses
                .iter()
                .map(|c| c.trait_.skip_binder.id)
                .collect::<Vec<_>>()
        };
        if traits(old) != traits(new) {
            return Err("its trait bounds differ".into());
        }
        Ok(())
    }
    fn sig(old: &FunSig, new: &FunSig) -> Result<(), String> {
        if old.inputs != new.inputs
            || old.output != new.output
            || old.is_variadic != new.is_variadic
        {
            return Err("its signature differs".into());
        }
        Ok(())
    }
    match (old, new) {
        (ItemRef::Type(o), ItemRef::Type(n)) => generics(&o.generics, &n.generics),
        (ItemRef::Fun(o), ItemRef::Fun(n)) => {
            generics(&o.generics, &n.generics)?;
            sig(&o.signature, &n.signature)
        }
        (ItemRef::Global(o), ItemRef::Global(n)) => {
            generics(&o.generics, &n.generics)?;
            if o.ty != n.ty {
                return Err("its type differs".into());
            }
            Ok(())
        }
        (ItemRef::TraitDecl(o), ItemRef::TraitDecl(n)) => {
            generics(&o.generics, &n.generics)?;
            for (id, m) in n.methods.iter_indexed() {
                if let Some(old_m) = o.methods.get(id) {
                    generics(&old_m.params, &m.params)
                        .and_then(|_| sig(&old_m.skip_binder.signature, &m.skip_binder.signature))
                        .map_err(|e| format!("method `{}`: {e}", m.name()))?;
                }
            }
            Ok(())
        }
        (ItemRef::TraitImpl(o), ItemRef::TraitImpl(n)) => {
            generics(&o.generics, &n.generics)?;
            if o.impl_trait != n.impl_trait {
                return Err("it implements another trait".into());
            }
            Ok(())
        }
        _ => Err("it is another kind of item".into()),
    }
}

fn rekey<I: crate::ids::Idx, T>(
    map: IndexMap<I, T>,
    mut f: impl FnMut(usize) -> usize,
) -> IndexMap<I, T> {
    let mut out = IndexMap::new();
    for (k, v) in map.into_iter_indexed() {
        out.insert(I::from_usize(f(k.index())), v);
    }
    out
}

fn link(ctx: &mut TransformCtx, mut model: TranslatedCrate) {
    // Print every path in full: the short names depend on the other items of each crate. The
    // pass recomputes the short names of the crate at the end.
    ctx.translated.short_names.clear();
    model.short_names.clear();
    let crate_names = names(&ctx.translated);
    let mut index: HashMap<(u8, String), Option<ItemId>> = HashMap::new();
    for (id, name) in &crate_names {
        index
            .entry((kind_key(*id), name.clone()))
            .and_modify(|e| *e = None)
            .or_insert(Some(*id));
    }
    let mut linker = Linker {
        model: &model,
        model_names: names(&model),
        index,
        map: HashMap::new(),
        imported: Vec::new(),
        imported_set: HashSet::new(),
        queue: VecDeque::new(),
        keep: HashMap::new(),
    };

    // The roots: the items of the modeled crate that the crate refers to.
    let mut roots: Vec<ItemId> = model
        .all_ids()
        .filter(|id| {
            linker.is_modeled(*id)
                && model.get_item(*id).is_some()
                && linker
                    .lookup(*id)
                    .is_some_and(|target| ctx.translated.get_item(target).is_some())
        })
        .collect();
    roots.sort();
    for id in roots {
        let target = linker.lookup(id).unwrap();
        linker.map.insert(id, target);
        linker.enqueue(&ctx.translated, id);
    }
    if linker.imported.is_empty() {
        warning(
            ctx,
            None,
            &format!(
                "the crate refers to no item of the model of `{}`",
                model.crate_name
            ),
        );
        return;
    }
    let krate = &mut ctx.translated;
    while let Some(id) = linker.queue.pop_front() {
        linker.process(krate, id);
    }

    let map = linker.map.clone();
    let new_traits: HashSet<TraitDeclId> = linker
        .imported
        .iter()
        .filter_map(|id| id.as_trait_decl().copied())
        .filter(|t| {
            let target = *map[&ItemId::TraitDecl(*t)].as_trait_decl().unwrap();
            krate.trait_decls.get(target).is_none()
        })
        .collect();

    let mut errors: Vec<(Option<Span>, String)> = Vec::new();
    let mut new_items = Vec::new();
    {
        let restricted: Vec<(ItemId, Option<ItemByVal>)> = linker
            .imported
            .iter()
            .map(|&id| (id, linker.restricted(krate, id)))
            .collect();
        // Renumber the associated items of every trait the model refers to, by name.
        let assoc_item_names = &mut krate.assoc_item_names;
        let mut remap = |t: TraitDeclId, kind: AssocKind, index: usize| -> usize {
            let target = *map[&ItemId::TraitDecl(t)].as_trait_decl().unwrap();
            let model_names = &model.assoc_item_names[t];
            let name = assoc_names(model_names, kind)[index];
            let names = assoc_item_names.get_or_insert_with_default(target);
            if new_traits.contains(&t)
                && names.types.is_empty()
                && names.methods.is_empty()
                && names.consts.is_empty()
            {
                // A trait the crate lacks keeps the numbering of the model.
                *names = model_names.clone();
            }
            assoc_index(names, kind, name)
        };
        for (id, item) in restricted {
            let Some(mut item) = item else {
                errors.push((
                    None,
                    format!(
                        "the model has no definition of `{}`",
                        linker.model_names[&id]
                    ),
                ));
                continue;
            };
            if ctx.options.unbind_item_vars {
                let _ = item.as_mut().drive_mut(&mut BindVarVisitor::default());
            }
            // Renumber the associated items while the trait ids are those of the model.
            let mut visitor = AssocRemap { remap: &mut remap };
            match &mut item {
                ItemByVal::TraitDecl(d) => {
                    let _ = d.drive_mut(&mut visitor);
                    let t = d.def_id;
                    d.methods = rekey(std::mem::take(&mut d.methods), |k| {
                        remap(t, AssocKind::Method, k)
                    });
                    d.types = rekey(std::mem::take(&mut d.types), |k| {
                        remap(t, AssocKind::Type, k)
                    });
                    d.consts = rekey(std::mem::take(&mut d.consts), |k| {
                        remap(t, AssocKind::Const, k)
                    });
                }
                ItemByVal::TraitImpl(d) => {
                    let _ = d.drive_mut(&mut visitor);
                    let t = d.impl_trait.id;
                    d.methods = rekey(std::mem::take(&mut d.methods), |k| {
                        remap(t, AssocKind::Method, k)
                    });
                    d.types = rekey(std::mem::take(&mut d.types), |k| {
                        remap(t, AssocKind::Type, k)
                    });
                    d.consts = rekey(std::mem::take(&mut d.consts), |k| {
                        remap(t, AssocKind::Const, k)
                    });
                }
                ItemByVal::Type(d) => {
                    let _ = d.drive_mut(&mut visitor);
                }
                ItemByVal::Fun(d) => {
                    let _ = d.drive_mut(&mut visitor);
                }
                ItemByVal::Global(d) => {
                    let _ = d.drive_mut(&mut visitor);
                }
            }
            new_items.push((id, item));
        }
    }
    let krate = &mut ctx.translated;

    // Renumber the items and files.
    let mut files: HashMap<FileId, FileId> = HashMap::new();
    for (id, file) in model.files.iter_enumerated() {
        let existing = krate
            .files
            .iter_enumerated()
            .find(|(_, f)| f.name == file.name && f.crate_name == file.crate_name)
            .map(|(i, _)| i);
        let target = match existing {
            Some(target) => target,
            None => krate.files.push_with(|id| File { id, ..file.clone() }),
        };
        files.insert(id, target);
    }
    macro_rules! renumber {
        ($x:expr) => {{
            $x.dyn_visit_mut(|i: &mut TypeDeclId| *i = *map[&ItemId::Type(*i)].as_type().unwrap());
            $x.dyn_visit_mut(|i: &mut FunDeclId| *i = *map[&ItemId::Fun(*i)].as_fun().unwrap());
            $x.dyn_visit_mut(|i: &mut GlobalDeclId| {
                *i = *map[&ItemId::Global(*i)].as_global().unwrap()
            });
            $x.dyn_visit_mut(|i: &mut TraitDeclId| {
                *i = *map[&ItemId::TraitDecl(*i)].as_trait_decl().unwrap()
            });
            $x.dyn_visit_mut(|i: &mut TraitImplId| {
                *i = *map[&ItemId::TraitImpl(*i)].as_trait_impl().unwrap()
            });
            $x.dyn_visit_mut(|i: &mut FileId| *i = files[i]);
        }};
    }
    for (id, mut item) in new_items {
        let target = map[&id];
        match &mut item {
            ItemByVal::Type(d) => {
                renumber!(d);
                d.def_id = *target.as_type().unwrap();
            }
            ItemByVal::Fun(d) => {
                renumber!(d);
                d.def_id = *target.as_fun().unwrap();
            }
            ItemByVal::Global(d) => {
                renumber!(d);
                d.def_id = *target.as_global().unwrap();
            }
            ItemByVal::TraitDecl(d) => {
                renumber!(d);
                d.def_id = *target.as_trait_decl().unwrap();
            }
            ItemByVal::TraitImpl(d) => {
                renumber!(d);
                d.def_id = *target.as_trait_impl().unwrap();
            }
        }
        let span = {
            let mut item_mut = item.as_mut();
            let meta = item_mut.item_meta();
            meta.is_local = false;
            meta.started_from = false;
            meta.span
        };
        if let Some(old) = krate.get_item(target) {
            if let Err(e) = same_signature(old, item.as_ref()) {
                errors.push((
                    Some(span),
                    format!(
                        "the model of `{}` does not match the item: {e}",
                        linker.model_names[&id]
                    ),
                ));
            }
            // Keep the methods that the model lacks as the crate has them: a call to one of them
            // stays a call to an item without a body.
            match (old, item.as_mut()) {
                (ItemRef::TraitDecl(o), ItemRefMut::TraitDecl(n)) => {
                    for (k, m) in o.methods.iter_indexed() {
                        if n.methods.get(k).is_none() {
                            n.methods.insert(k, m.clone());
                        }
                    }
                    n.vtable = o.vtable.clone();
                }
                (ItemRef::TraitImpl(o), ItemRefMut::TraitImpl(n)) => {
                    for (k, m) in o.methods.iter_indexed() {
                        if n.methods.get(k).is_none() {
                            n.methods.insert(k, m.clone());
                        }
                    }
                    n.vtable = o.vtable.clone();
                }
                _ => {}
            }
        } else {
            let mut name = model.item_names[&id].clone();
            renumber!(name);
            krate.item_names.insert(target, name);
        }
        krate.remove_item_temporarily(target);
        krate.put_item_back(target, item);
    }
    for (span, msg) in errors {
        error(ctx, span, &msg);
    }
    let traits: HashSet<TraitDeclId> = linker
        .imported
        .iter()
        .filter_map(|id| map[id].as_trait_decl().copied())
        .collect();
    let funs: HashSet<FunDeclId> = linker
        .imported
        .iter()
        .filter_map(|id| map[id].as_fun().copied())
        .collect();
    duplicate_defaults(ctx, &traits, &funs);
}

/// Copy the default methods of the model's traits into the impls that use them, and call the
/// copies. A default method that loops takes the impl as a parameter, which Aeneas cannot
/// resolve when the impl itself refers to the method; the copies call the methods of the impl
/// directly instead.
fn duplicate_defaults(
    ctx: &mut TransformCtx,
    traits: &HashSet<TraitDeclId>,
    funs: &HashSet<FunDeclId>,
) {
    use crate::transform::normalize::skip_trait_refs_when_known::normalize_method_call;
    use crate::transform::simplify_output::duplicate_defaulted_methods::Transform as Duplicate;
    let mut copies = Vec::new();
    let mut defaults: HashSet<FunDeclId> = HashSet::new();
    for (impl_id, imp) in ctx.translated.trait_impls.iter_indexed() {
        if !traits.contains(&imp.impl_trait.id) {
            continue;
        }
        for (method_id, method) in imp.methods.iter_indexed() {
            if !funs.contains(&method.skip_binder.id) {
                continue;
            }
            if let Some((decl, generics)) =
                Duplicate::prepare_defaulted_method_duplicate(ctx, imp, method_id, method, true)
            {
                defaults.insert(method.skip_binder.id);
                copies.push((impl_id, method_id, decl, generics));
            }
        }
    }
    if copies.is_empty() {
        return;
    }
    for (impl_id, method_id, mut decl, generics) in copies {
        let id = ctx.translated.fun_decls.reserve_slot();
        decl.def_id = id;
        ctx.translated
            .set_new_item_slot(ItemId::Fun(id), ItemByVal::Fun(decl));
        let method = generics.map(|generics| FunDeclRef {
            id,
            generics: Box::new(generics),
        });
        if let Some(imp) = ctx.translated.trait_impls.get_mut(impl_id) {
            imp.methods.insert(method_id, method);
        }
    }
    // Calls to a copied default method on a known impl now go to its copy, and calls to the
    // methods of a known impl of the model's traits, as in the copies, go to those methods.
    // Other calls stay as they are: this runs after associated types became parameters, which
    // the rewrite does not account for in general.
    ctx.for_each_item_mut(|ctx, mut item| {
        let ctx: &TransformCtx = ctx;
        item.dyn_visit_mut(|fn_ptr: &mut FnPtr| {
            let ours = match fn_ptr.kind.as_ref() {
                FnPtrKind::Fun(f) => defaults.contains(f),
                FnPtrKind::Trait(trait_ref, _) => {
                    traits.contains(&trait_ref.trait_decl_ref.id)
                        && matches!(trait_ref.kind, TraitRefKind::TraitImpl(_))
                }
            };
            if ours && let Some(new) = normalize_method_call(ctx, fn_ptr) {
                *fn_ptr = new;
            }
        });
    });
}
