//! Evaluation.
//!
//! Compiled circuits are evaluated by a single dense forward sweep: one
//! buffer slot per node, children always at smaller indices. The frontend
//! trees also get a direct recursive evaluator, used as the reference in
//! tests (with genuine extension-field arithmetic for `ExtExpr`).

use crate::traits::{Algebra, ExtensionModulus, Field};

use crate::expr::{ColRef, Expr, ExtExpr, RowOffset, Source};
use crate::graph::{ConstraintGraph, ExtensionParams, Node, NodeId};
use crate::lookup::Lookup;

/// Concrete leaf values for a sweep, in the working type `W`: the two-row
/// window of each trace matrix, the public inputs and the selector values.
///
/// `W` is the type the sweep computes in — `F` for the debug/witness paths,
/// `PackedVal` on the quotient domain (prover), `EF` at ζ (verifier). The
/// compiled node constants (base field `F`) embed into `W` via `Algebra<F>`.
#[derive(Clone, Debug)]
pub struct VarValues<'a, W> {
    /// `[current_row, next_row]` of the preprocessed trace.
    pub preprocessed: [&'a [W]; 2],
    /// `[current_row, next_row]` of the main trace.
    pub main: [&'a [W]; 2],
    /// `[current_row, next_row]` of the stage-2 trace (flattened base columns).
    pub stage2: [&'a [W]; 2],
    /// Public inputs, as base-field coordinates embedded into `W`.
    pub publics: &'a [W],
    pub is_first_row: W,
    pub is_last_row: W,
    pub is_transition: W,
}

impl<W: Copy> VarValues<'_, W> {
    fn var(&self, col: &ColRef) -> W {
        let rows = match col.source {
            Source::Preprocessed => &self.preprocessed,
            Source::Main => &self.main,
            Source::Stage2 => &self.stage2,
        };
        let row = match col.offset {
            RowOffset::Current => rows[0],
            RowOffset::Next => rows[1],
        };
        row[col.index as usize]
    }
}

/// A [`ConstraintGraph`] whose topological order and lookup prefix have been
/// checked ([`ConstraintGraph::validated`]). It borrows the graph, so the
/// graph cannot change while it exists, and its sweeps skip the per-node
/// order checks of [`ConstraintGraph::sweep`]: hot loops validate once and
/// sweep many times.
#[derive(Clone, Copy, Debug)]
pub struct ValidatedGraph<'a, F>(&'a ConstraintGraph<F>);

impl<'a, F: Field> ValidatedGraph<'a, F> {
    /// The underlying graph.
    pub const fn graph(&self) -> &'a ConstraintGraph<F> {
        self.0
    }

    /// [`ConstraintGraph::sweep`] without per-node order checks.
    pub fn sweep<W: Algebra<F>>(&self, values: &VarValues<'_, W>, buf: &mut Vec<W>) {
        self.0
            .sweep_range::<false, W>(values, buf, self.0.nodes.len());
    }

    /// [`ConstraintGraph::sweep_lookup_prefix`] without per-node order checks.
    pub fn sweep_lookup_prefix<W: Algebra<F>>(&self, values: &VarValues<'_, W>, buf: &mut Vec<W>) {
        self.0
            .sweep_range::<false, W>(values, buf, self.0.lookup_prefix_len);
    }
}

impl<F: Field> ConstraintGraph<F> {
    /// Checks the invariants the sweep relies on (every child before its
    /// parent, lookup prefix within the graph) once, for repeated sweeps.
    pub fn validated(&self) -> Option<ValidatedGraph<'_, F>> {
        (self.lookup_prefix_len <= self.nodes.len() && check_topological_order(self))
            .then_some(ValidatedGraph(self))
    }

    /// Dense forward sweep over the whole node vector, in working type `W`;
    /// fills `buf` with one value per node. Panics on a malformed graph.
    pub fn sweep<W: Algebra<F>>(&self, values: &VarValues<'_, W>, buf: &mut Vec<W>) {
        self.sweep_range::<true, W>(values, buf, self.nodes.len());
    }

    /// Sweeps only the lookup prefix (partial evaluation for the lookup
    /// witness). Panics on a malformed graph.
    pub fn sweep_lookup_prefix<W: Algebra<F>>(&self, values: &VarValues<'_, W>, buf: &mut Vec<W>) {
        self.sweep_range::<true, W>(values, buf, self.lookup_prefix_len);
    }

    /// `CHECKED = false` is sound only for a graph that passed
    /// [`Self::validated`] and has not changed since (guaranteed by
    /// [`ValidatedGraph`]'s borrow).
    fn sweep_range<const CHECKED: bool, W: Algebra<F>>(
        &self,
        values: &VarValues<'_, W>,
        buf: &mut Vec<W>,
        len: usize,
    ) {
        // The fields are public, so neither bound below is an invariant of
        // the type: on an unvalidated graph a prefix longer
        // than the graph, or a child not strictly before its parent, panics
        // here rather than reading out of bounds or uninitialized memory.
        assert!(len <= self.nodes.len(), "sweep range exceeds the graph");
        buf.clear();
        buf.reserve(len);
        // Raw pointer into the reserved storage; captured by the `child`
        // reader (a `*mut` is `Copy`, so it borrows nothing) and used for the
        // writes, sidestepping the borrow checker in the hot loop.
        let ptr = buf.spare_capacity_mut().as_mut_ptr();
        // SAFETY throughout: `child` reads only indices below the node being
        // processed (checked here, or by `validated` for `CHECKED = false`),
        // all of which have been written and initialized; `i < len <=
        // nodes.len()` (checked above); the storage has room for `len` values
        // (reserved, no realloc); and `W: Copy` means the reads take copies
        // with no drop obligations. This is the constraint-evaluation hot
        // loop (quotient domain, per packet), so eliding the remaining
        // bounds/capacity checks and the shared-subexpression recomputation
        // matters.
        for i in 0..len {
            let child = |id: NodeId| {
                if CHECKED {
                    assert!(
                        id.index() < i,
                        "constraint graph is not topologically ordered"
                    );
                }
                unsafe { (*ptr.add(id.index())).assume_init_read() }
            };
            let node = unsafe { self.nodes.get_unchecked(i) };
            let value = match node {
                Node::Const(c) => (*c).into(),
                Node::Var(col) => values.var(col),
                Node::Public(idx) => values.publics[*idx as usize],
                Node::IsFirstRow => values.is_first_row,
                Node::IsLastRow => values.is_last_row,
                Node::IsTransition => values.is_transition,
                Node::Add(a, b) => child(*a) + child(*b),
                Node::Sub(a, b) => child(*a) - child(*b),
                Node::Mul(a, b) => child(*a) * child(*b),
                Node::Neg(a) => -child(*a),
            };
            unsafe { (*ptr.add(i)).write(value) };
        }
        // SAFETY: the loop initialized exactly `len` values.
        unsafe { buf.set_len(len) };
    }

    /// The constraint values, read off a full sweep buffer.
    pub fn constraint_values<W: Copy>(&self, buf: &[W]) -> Vec<W> {
        self.zeros.iter().map(|z| buf[z.index()]).collect()
    }

    /// Folds the user-constraint roots (`self.zeros`) with interleaved degree-2
    /// alpha-power pairs `[c0, c1]` directly off the sweep buffer, avoiding any
    /// intermediate `constraint_values` allocation.
    #[inline]
    pub fn fold_constraints_d2<W: Algebra<F>>(&self, buf: &[W], alpha_pairs: &[[F; 2]]) -> (W, W) {
        debug_assert!(alpha_pairs.len() >= self.zeros.len());
        let mut a0 = W::ZERO;
        let mut a1 = W::ZERO;
        let mut a2 = W::ZERO;
        let mut a3 = W::ZERO;
        let mut b0 = W::ZERO;
        let mut b1 = W::ZERO;
        let mut b2 = W::ZERO;
        let mut b3 = W::ZERO;

        let (z_chunks, z_rem) = self.zeros.as_chunks::<4>();
        let (p_chunks, p_rem) = alpha_pairs[..self.zeros.len()].as_chunks::<4>();
        for (zc, pc) in z_chunks.iter().zip(p_chunks) {
            let v0 = buf[zc[0].index()];
            let v1 = buf[zc[1].index()];
            let v2 = buf[zc[2].index()];
            let v3 = buf[zc[3].index()];
            a0 += v0 * pc[0][0];
            b0 += v0 * pc[0][1];
            a1 += v1 * pc[1][0];
            b1 += v1 * pc[1][1];
            a2 += v2 * pc[2][0];
            b2 += v2 * pc[2][1];
            a3 += v3 * pc[3][0];
            b3 += v3 * pc[3][1];
        }
        let mut acc0 = (a0 + a1) + (a2 + a3);
        let mut acc1 = (b0 + b1) + (b2 + b3);
        for (z, p) in z_rem.iter().zip(p_rem) {
            let v = buf[z.index()];
            acc0 += v * p[0];
            acc1 += v * p[1];
        }
        (acc0, acc1)
    }

    /// Folds the user-constraint roots (`self.zeros`) with interleaved degree-3
    /// alpha-power triples `[c0, c1, c2]` directly off the sweep buffer,
    /// avoiding any intermediate `constraint_values` allocation.
    #[inline]
    pub fn fold_constraints_d3<W: Algebra<F>>(
        &self,
        buf: &[W],
        alpha_triples: &[[F; 3]],
    ) -> (W, W, W) {
        debug_assert!(alpha_triples.len() >= self.zeros.len());
        let mut a0 = W::ZERO;
        let mut a1 = W::ZERO;
        let mut b0 = W::ZERO;
        let mut b1 = W::ZERO;
        let mut c0 = W::ZERO;
        let mut c1 = W::ZERO;

        let (z_chunks, z_rem) = self.zeros.as_chunks::<2>();
        let (p_chunks, p_rem) = alpha_triples[..self.zeros.len()].as_chunks::<2>();
        for (zc, pc) in z_chunks.iter().zip(p_chunks) {
            let v0 = buf[zc[0].index()];
            let v1 = buf[zc[1].index()];
            a0 += v0 * pc[0][0];
            b0 += v0 * pc[0][1];
            c0 += v0 * pc[0][2];
            a1 += v1 * pc[1][0];
            b1 += v1 * pc[1][1];
            c1 += v1 * pc[1][2];
        }
        let mut acc0 = a0 + a1;
        let mut acc1 = b0 + b1;
        let mut acc2 = c0 + c1;
        for (z, p) in z_rem.iter().zip(p_rem) {
            let v = buf[z.index()];
            acc0 += v * p[0];
            acc1 += v * p[1];
            acc2 += v * p[2];
        }
        (acc0, acc1, acc2)
    }

    /// Folds the user-constraint roots (`self.zeros`) with interleaved degree-5
    /// alpha-power 5-tuples `[c0, c1, c2, c3, c4]` directly off the sweep
    /// buffer (Protocol `v7` / `Goldilocks^5` fast path).
    #[inline]
    pub fn fold_constraints_d5<W: Algebra<F>>(
        &self,
        buf: &[W],
        alpha_quints: &[[F; 5]],
    ) -> [W; 5] {
        debug_assert!(alpha_quints.len() >= self.zeros.len());
        let mut acc = [W::ZERO; 5];
        for (z, p) in self.zeros.iter().zip(&alpha_quints[..self.zeros.len()]) {
            let v = buf[z.index()];
            acc[0] += v * p[0];
            acc[1] += v * p[1];
            acc[2] += v * p[2];
            acc[3] += v * p[3];
            acc[4] += v * p[4];
        }
        acc
    }

    /// Folds the user-constraint roots (`self.zeros`) with decomposed alpha
    /// powers into `acc` (one accumulator per basis coordinate), avoiding any
    /// intermediate `constraint_values` allocation.
    #[inline]
    pub fn fold_constraints<W: Algebra<F>>(
        &self,
        buf: &[W],
        decomposed_alpha_powers: &[Vec<F>],
        acc: &mut [W],
    ) {
        debug_assert_eq!(acc.len(), decomposed_alpha_powers.len());
        for (idx, z) in self.zeros.iter().enumerate() {
            let v = buf[z.index()];
            for (slot, coeffs) in acc.iter_mut().zip(decomposed_alpha_powers) {
                *slot += v * coeffs[idx];
            }
        }
    }

    /// The concrete lookup values, read off a (prefix or full) sweep buffer.
    pub fn lookup_values<W: Copy>(&self, buf: &[W]) -> Vec<Lookup<W>> {
        self.lookups
            .iter()
            .map(|lookup| Lookup {
                multiplicity: buf[lookup.multiplicity.index()],
                args: lookup.args.iter().map(|a| buf[a.index()]).collect(),
            })
            .collect()
    }

    /// Convenience: sweep and return the constraint values.
    pub fn evaluate_constraints<W: Algebra<F>>(&self, values: &VarValues<'_, W>) -> Vec<W> {
        let mut buf = Vec::new();
        self.sweep(values, &mut buf);
        self.constraint_values(&buf)
    }
}

/// Reference evaluation of a frontend base expression (recursive).
pub fn eval_expr<F: Field>(expr: &Expr<F>, values: &VarValues<'_, F>) -> F {
    match expr {
        Expr::Const(c) => *c,
        Expr::Var(col) => values.var(col),
        Expr::Public(i) => values.publics[*i as usize],
        Expr::IsFirstRow => values.is_first_row,
        Expr::IsLastRow => values.is_last_row,
        Expr::IsTransition => values.is_transition,
        Expr::Add(a, b) => eval_expr(a, values) + eval_expr(b, values),
        Expr::Sub(a, b) => eval_expr(a, values) - eval_expr(b, values),
        Expr::Mul(a, b) => eval_expr(a, values) * eval_expr(b, values),
        Expr::Neg(a) => -eval_expr(a, values),
    }
}

/// Reference evaluation of a frontend extension expression, in genuine
/// extension-field arithmetic: coordinates as `Vec<F>` of length D,
/// products reduced modulo `params.modulus` (schoolbook — deliberately
/// independent of the compiled Karatsuba path).
pub fn eval_ext_expr<F: Field>(
    expr: &ExtExpr<F>,
    values: &VarValues<'_, F>,
    params: &ExtensionParams<F>,
) -> Vec<F> {
    let d = params.degree;
    match expr {
        ExtExpr::Coords(coords) => {
            assert_eq!(coords.len(), d, "reference eval: bad Coords length");
            coords.iter().map(|c| eval_expr(c, values)).collect()
        }
        ExtExpr::Base(base) => {
            let mut out = vec![F::ZERO; d];
            out[0] = eval_expr(base, values);
            out
        }
        ExtExpr::Add(a, b) => {
            let a = eval_ext_expr(a, values, params);
            let b = eval_ext_expr(b, values, params);
            a.into_iter().zip(b).map(|(x, y)| x + y).collect()
        }
        ExtExpr::Sub(a, b) => {
            let a = eval_ext_expr(a, values, params);
            let b = eval_ext_expr(b, values, params);
            a.into_iter().zip(b).map(|(x, y)| x - y).collect()
        }
        ExtExpr::Neg(a) => {
            let a = eval_ext_expr(a, values, params);
            a.into_iter().map(|x| -x).collect()
        }
        ExtExpr::Mul(a, b) => {
            let a = eval_ext_expr(a, values, params);
            let b = eval_ext_expr(b, values, params);
            match params.modulus {
                ExtensionModulus::Base => {
                    assert_eq!(d, 1);
                    vec![a[0] * b[0]]
                }
                ExtensionModulus::Binomial { w } => {
                    let mut out = vec![F::ZERO; d];
                    for i in 0..d {
                        for j in 0..d {
                            let term = a[i] * b[j];
                            if i + j < d {
                                out[i + j] += term;
                            } else {
                                out[i + j - d] += w * term;
                            }
                        }
                    }
                    out
                }
                ExtensionModulus::CubicTrinomial => {
                    assert_eq!(d, 3);
                    let t0 = a[0] * b[0];
                    let t1 = a[0] * b[1] + a[1] * b[0];
                    let t2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0];
                    let t3 = a[1] * b[2] + a[2] * b[1];
                    let t4 = a[2] * b[2];
                    vec![t0 + t3, t1 + t3 + t4, t2 + t4]
                }
            }
        }
    }
}

/// Checks the topological invariant: every node's children have strictly
/// smaller indices. Test helper, but useful as a deserialization check too.
pub fn check_topological_order<F: Field>(circuit: &ConstraintGraph<F>) -> bool {
    circuit.nodes.iter().enumerate().all(|(i, node)| {
        let ok = |child: NodeId| child.index() < i;
        match *node {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => ok(a) && ok(b),
            Node::Neg(a) => ok(a),
            _ => true,
        }
    })
}
