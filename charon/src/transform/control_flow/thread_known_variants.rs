//! Follow the matches on values whose variant is known.
//!
//! ```text
//! let c = match o { Some(v) => Continue(v), None => Break(None) };
//! match c { Continue(v) => a(v), Break(_) => b() }
//! ```
//! becomes
//! ```text
//! match o { Some(v) => { let c = Continue(v); a(v) }, None => { let c = Break(None); b() } }
//! ```
//! Inlining the functions behind the `?` operator produces such matches. The compiler merges the
//! branches before the second match, which is irreducible to `if`s and loops without copying code,
//! and which loses which variants hold a borrow.
//!
//! We copy the statements between the construction of the value and the match to each branch that
//! constructs it. This does not change what the function does.
use std::collections::{HashMap, HashSet};

use crate::transform::TransformCtx;
use crate::ullbc_ast::*;

/// Bounds on the number of blocks to follow from the construction of the value to the match, and
/// on the number of matches we follow in a body.
const MAX_CHAIN: usize = 16;
const MAX_STEPS: usize = 10_000;

/// What we know about a value: the variant (for an enum), and what we know about the fields.
#[derive(Clone)]
struct Known {
    variant: Option<VariantId>,
    fields: Vec<Option<Known>>,
}

struct Facts<'a> {
    ctx: &'a TransformCtx,
    values: HashMap<LocalId, Known>,
    /// The locals that hold a discriminant.
    discriminants: HashMap<LocalId, IntegerValue>,
    /// The locals whose address escapes as a raw pointer: anything may write to them.
    unstable: &'a HashSet<LocalId>,
}

impl Facts<'_> {
    fn place(&self, place: &Place) -> Option<Known> {
        if let Some(local) = place.as_local() {
            return self.values.get(&local).cloned();
        }
        let (base, elem) = place.as_projection()?;
        let base = self.place(base)?;
        match elem {
            ProjectionElem::Field(variant, field) if *variant == base.variant => {
                base.fields.get(field.index())?.clone()
            }
            _ => None,
        }
    }

    fn operand(&self, op: &Operand) -> Option<Known> {
        match op {
            Operand::Copy(place) | Operand::Move(place) => self.place(place),
            Operand::Const(_) => None,
        }
    }

    fn forget(&mut self, local: LocalId) {
        self.values.remove(&local);
        self.discriminants.remove(&local);
    }

    fn statement(&mut self, st: &Statement) {
        match &st.kind {
            StatementKind::Assign(dest, rv) => {
                let mut discriminant = None;
                let known = match rv {
                    Rvalue::Aggregate(AggregateKind::Adt(_, variant, None), fields) => {
                        Some(Known {
                            variant: *variant,
                            fields: fields.iter().map(|op| self.operand(op)).collect(),
                        })
                    }
                    Rvalue::Use(op, _) => self.operand(op),
                    Rvalue::Discriminant(place) => {
                        discriminant = self.discriminant(place);
                        None
                    }
                    Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } => {
                        // The borrow may change the value.
                        if let Some(local) = place.local_id() {
                            self.forget(local);
                        }
                        None
                    }
                    _ => None,
                };
                let Some(base) = dest.local_id() else {
                    return;
                };
                self.forget(base);
                if dest.is_local() && !self.unstable.contains(&base) {
                    if let Some(known) = known {
                        self.values.insert(base, known);
                    }
                    if let Some(discriminant) = discriminant {
                        self.discriminants.insert(base, discriminant);
                    }
                }
            }
            StatementKind::SetDiscriminant(place, _) => {
                if let Some(local) = place.local_id() {
                    self.forget(local);
                }
            }
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                self.forget(*local)
            }
            StatementKind::PlaceMention(_)
            | StatementKind::Borrowck(_)
            | StatementKind::Assert { .. }
            | StatementKind::Nop => {}
        }
    }

    fn discriminant(&self, place: &Place) -> Option<IntegerValue> {
        let variant = self.place(place)?.variant?;
        let TyKind::Adt(tref) = place.ty().kind() else {
            return None;
        };
        let decl = self.ctx.translated.type_decls.get(tref.id)?;
        let TypeDeclKind::Enum(variants) = &decl.kind else {
            return None;
        };
        Some(variants.get(variant)?.discriminant)
    }

    /// The branch that this switch takes, if we know it.
    fn branch(&self, data: &SwitchData) -> Option<BranchId> {
        let SwitchScrutinee::Value(Operand::Move(place) | Operand::Copy(place)) = &data.scrutinee
        else {
            return None;
        };
        let discriminant = self.discriminants.get(&place.as_local()?)?;
        for (value, branch) in &data.branches {
            let ConstantExprKind::Integer(value) = value.kind() else {
                return None;
            };
            if value == discriminant {
                return Some(*branch);
            }
        }
        data.fallback
    }
}

/// The targets of the edges that close a cycle, from the first block.
fn loop_headers(body: &ExprBody) -> HashSet<BlockId> {
    let mut headers = HashSet::new();
    let mut on_path = HashSet::new();
    let mut seen = HashSet::new();
    // (block, whether we leave it)
    let mut stack = vec![(START_BLOCK_ID, false)];
    while let Some((id, leave)) = stack.pop() {
        if leave {
            on_path.remove(&id);
            continue;
        }
        if on_path.contains(&id) {
            headers.insert(id);
            continue;
        }
        if !seen.insert(id) {
            continue;
        }
        on_path.insert(id);
        stack.push((id, true));
        for target in body.body[id].targets() {
            stack.push((target, false));
        }
    }
    headers
}

fn raw_borrowed_locals(body: &ExprBody) -> HashSet<LocalId> {
    let mut locals = HashSet::new();
    for block in &body.body {
        for st in &block.statements {
            if let StatementKind::Assign(_, Rvalue::RawPtr { place, .. }) = &st.kind
                && let Some(local) = place.local_id()
            {
                locals.insert(local);
            }
        }
    }
    locals
}

/// What we know at the start of a block: what we know at the end of its only predecessor.
fn add_facts_before(
    body: &ExprBody,
    preds: &HashMap<BlockId, Vec<BlockId>>,
    facts: &mut Facts<'_>,
    id: BlockId,
    depth: usize,
) {
    if id == START_BLOCK_ID || depth >= MAX_CHAIN {
        return;
    }
    let Some([pred]) = preds.get(&id).map(Vec::as_slice) else {
        return;
    };
    add_facts_before(body, preds, facts, *pred, depth + 1);
    let block = &body.body[*pred];
    for st in &block.statements {
        facts.statement(st);
    }
    if let TerminatorKind::Call { dest: place, .. } | TerminatorKind::Drop { place, .. } =
        &block.terminator.kind
        && let Some(local) = place.local_id()
    {
        facts.forget(local);
    }
}

fn predecessors(body: &ExprBody) -> HashMap<BlockId, Vec<BlockId>> {
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    for (id, block) in body.body.iter_enumerated() {
        for target in block.targets() {
            preds.entry(target).or_default().push(id);
        }
    }
    preds
}

/// If this block leads to a match on a value whose variant is known: the statements to run before
/// the branch of the match, and the first block of the branch.
fn follow(
    ctx: &TransformCtx,
    body: &ExprBody,
    headers: &HashSet<BlockId>,
    unstable: &HashSet<LocalId>,
    id: BlockId,
) -> Option<(Vec<Statement>, BlockId)> {
    let block = &body.body[id];
    let TerminatorKind::Goto { mut target } = block.terminator.kind else {
        return None;
    };
    let mut facts = Facts {
        ctx,
        values: HashMap::new(),
        discriminants: HashMap::new(),
        unstable,
    };
    add_facts_before(body, &predecessors(body), &mut facts, id, 0);
    for st in &block.statements {
        facts.statement(st);
    }
    let mut copied = Vec::new();
    for _ in 0..MAX_CHAIN {
        // Copying the header of a loop would add an entry to the loop.
        if headers.contains(&target) {
            return None;
        }
        let next = &body.body[target];
        for st in &next.statements {
            facts.statement(st);
            copied.push(st.clone());
        }
        match &next.terminator.kind {
            TerminatorKind::Goto { target: next } => target = *next,
            TerminatorKind::Switch { data, branches } => {
                return Some((copied, branches[facts.branch(data)?]));
            }
            _ => return None,
        }
    }
    None
}

pub(crate) fn thread_known_variants(ctx: &TransformCtx, body: &mut ExprBody) {
    let headers = loop_headers(body);
    let unstable = raw_borrowed_locals(body);
    let mut steps = 0;
    for id in body.body.indices() {
        while steps < MAX_STEPS
            && let Some((statements, target)) = follow(ctx, body, &headers, &unstable, id)
        {
            steps += 1;
            let block = &mut body.body[id];
            block.statements.extend(statements);
            block.terminator.kind = TerminatorKind::Goto { target };
        }
    }
}
