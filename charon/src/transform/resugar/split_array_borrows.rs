//! Borrow the elements of an array one after the other with `split_at_mut`.
//!
//! ```text
//! let [a, b] = &mut *x;
//! ```
//! compiles to `a = &mut (*x)[0]; b = &mut (*x)[1]`, which borrows two disjoint elements at the same
//! time. Once the indexing operations are function calls, each of them borrows the whole array and
//! the second one invalidates `a`. We rewrite such a sequence to
//! ```text
//! s0 = &mut *x as &mut [T];
//! (h0, s1) = split_at_mut(s0, 1);
//! a = &mut (*h0)[0];
//! b = &mut (*s1)[0];
//! ```
//! The pass does nothing if the crate does not mention `split_at_mut`.
use crate::llbc_ast::*;
use crate::name_matcher::NamePattern;
use crate::transform::ctx::LlbcPass;
use crate::transform::{CowBox, TransformCtx};

pub struct Transform {
    /// The function and its signature.
    split_at_mut: Option<(FunDeclId, FunSig)>,
}

impl Transform {
    pub fn new(ctx: &TransformCtx) -> CowBox<dyn LlbcPass> {
        let pattern = NamePattern::parse("core::slice::_::split_at_mut").unwrap();
        let split_at_mut = ctx
            .translated
            .fun_decls
            .iter()
            .find(|decl| pattern.matches(&ctx.translated, &decl.item_meta.name))
            .map(|decl| (decl.def_id, decl.signature.as_ref().clone()));
        CowBox::Owned(Box::new(Self { split_at_mut }))
    }
}

/// If the statement is `dest = &mut base[i]` for a constant index `i` in an array: `base` and `i`.
fn element_borrow(st: &Statement) -> Option<(&Place, u128)> {
    let StatementKind::Assign(_, Rvalue::Ref { place, kind, .. }) = &st.kind else {
        return None;
    };
    if !matches!(kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut) {
        return None;
    }
    let (
        base,
        ProjectionElem::Index {
            offset,
            from_end: false,
        },
    ) = place.as_projection()?
    else {
        return None;
    };
    if !matches!(base.ty().kind(), TyKind::Array(..)) {
        return None;
    }
    let Operand::Const(c) = offset.as_ref() else {
        return None;
    };
    match c.kind() {
        ConstantExprKind::Integer(IntegerValue::Unsigned(UIntTy::Usize, i)) => Some((base, *i)),
        _ => None,
    }
}

impl Transform {
    /// The positions of the statements which borrow the elements `0, 1, ..` of the array that the
    /// statement at `start` borrows the first element of.
    fn find_sequence(block: &Block, start: usize) -> Vec<usize> {
        let Some((base, 0)) = element_borrow(&block.statements[start]) else {
            return vec![];
        };
        let mut found = vec![start];
        for (pos, st) in block.statements.iter().enumerate().skip(start + 1) {
            match element_borrow(st) {
                Some((other, i)) if other == base && i == found.len() as u128 => found.push(pos),
                _ if matches!(st.kind, StatementKind::StorageLive(_) | StatementKind::Nop) => {}
                _ => break,
            }
        }
        found
    }

    fn rewrite(
        (split_at_mut, sig): &(FunDeclId, FunSig),
        locals: &mut Locals,
        block: &mut Block,
        positions: &[usize],
    ) {
        let first = &block.statements[positions[0]];
        let span = first.span;
        let base = element_borrow(first).unwrap().0.clone();
        let TyKind::Array(elem_ty, _, elem_is_sized) = base.ty().kind().clone() else {
            unreachable!()
        };
        let mut_ref = |ty: Ty| TyKind::Ref(Region::Erased, ty, RefKind::Mut).into_ty();
        let slice_ty = TyKind::Slice(elem_ty.clone(), elem_is_sized.clone()).into_ty();
        let slice_ref_ty = mut_ref(slice_ty.clone());
        let generics = GenericArgs::new(
            [Region::Erased].into(),
            [elem_ty.clone()].into(),
            [].into(),
            elem_is_sized
                .iter()
                .cloned()
                .map(PolyTraitRef::empty)
                .collect(),
        );
        let pair_ty = sig.output.clone().substitute(&generics);
        let usize_const = |i: u128| IntegerValue::Unsigned(UIntTy::Usize, i).to_constant();

        let mut before: Vec<Statement> = vec![];
        let mut fresh = |before: &mut Vec<Statement>, ty: Ty| {
            let place = locals.new_var(None, ty);
            let live = StatementKind::StorageLive(place.as_local().unwrap());
            before.push(Statement::new(span, live));
            place
        };
        let assign = |before: &mut Vec<Statement>, dest: Place, rvalue: Rvalue| {
            before.push(Statement::new(span, StatementKind::Assign(dest, rvalue)));
        };

        // View the array as a slice.
        let array_ref = fresh(&mut before, mut_ref(base.ty().clone()));
        let borrow = Rvalue::Ref {
            place: base,
            kind: BorrowKind::Mut,
            ptr_metadata: Operand::mk_const_unit(),
        };
        assign(&mut before, array_ref.clone(), borrow);
        let mut rest = fresh(&mut before, slice_ref_ty.clone());
        let array_len = match array_ref.ty().kind() {
            TyKind::Ref(_, ty, _) => match ty.kind() {
                TyKind::Array(_, len, _) => len.clone(),
                _ => unreachable!(),
            },
            _ => unreachable!(),
        };
        let cast = CastKind::Unsize(
            slice_ref_ty.clone(),
            UnsizingMetadata::Length(array_len),
            Default::default(),
        );
        assign(
            &mut before,
            rest.clone(),
            Rvalue::UnaryOp(UnOp::Cast(cast), Operand::Move(array_ref)),
        );

        // Split off the elements one by one.
        for (i, &pos) in positions.iter().enumerate() {
            let head = if i + 1 == positions.len() {
                rest.clone()
            } else {
                let pair = fresh(&mut before, pair_ty.clone());
                let fn_ptr = FnPtr::new(FnPtrKind::Fun(*split_at_mut), generics.clone());
                before.push(Statement::new(
                    span,
                    StatementKind::Call {
                        call: Call {
                            func: FnOperand::Regular(fn_ptr),
                            args: vec![Operand::Move(rest.clone()), Operand::Const(usize_const(1))],
                            safety: CallSafety::Inherit,
                        },
                        dest: pair.clone(),
                        on_unwind: Block::new_unreachable(span),
                    },
                ));
                let field = |i| {
                    pair.clone().project(
                        ProjectionElem::Field(None, FieldId::new(i)),
                        slice_ref_ty.clone(),
                    )
                };
                let head = fresh(&mut before, slice_ref_ty.clone());
                assign(
                    &mut before,
                    head.clone(),
                    Rvalue::Use(Operand::Move(field(0)), WithRetag::Yes),
                );
                rest = fresh(&mut before, slice_ref_ty.clone());
                assign(
                    &mut before,
                    rest.clone(),
                    Rvalue::Use(Operand::Move(field(1)), WithRetag::Yes),
                );
                head
            };
            let StatementKind::Assign(_, Rvalue::Ref { place, .. }) =
                &mut block.statements[pos].kind
            else {
                unreachable!()
            };
            *place = head
                .project(ProjectionElem::Deref, slice_ty.clone())
                .project(
                    ProjectionElem::Index {
                        offset: Box::new(Operand::Const(usize_const(0))),
                        from_end: false,
                    },
                    elem_ty.clone(),
                );
        }
        block.statements.splice(positions[0]..positions[0], before);
    }
}

impl LlbcPass for Transform {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        options.index_to_function_calls
    }

    fn transform_function(&self, _ctx: &mut TransformCtx, decl: &mut FunDecl) {
        let Some(split_at_mut) = &self.split_at_mut else {
            return;
        };
        let Some(body) = decl.body.as_structured_mut() else {
            return;
        };
        let locals = &mut body.locals;
        body.body.visit_blocks_bwd(|block: &mut Block| {
            let mut start = 0;
            while start < block.statements.len() {
                let positions = Self::find_sequence(block, start);
                if positions.len() > 1 {
                    let after = block.statements.len() - positions.last().unwrap();
                    Self::rewrite(split_at_mut, locals, block, &positions);
                    start = block.statements.len() - after;
                }
                start += 1;
            }
        });
    }
}
