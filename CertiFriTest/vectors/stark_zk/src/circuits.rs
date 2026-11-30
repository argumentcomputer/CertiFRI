//! The systems the vectors prove statements about, and their witnesses.

use multi_stark::expr::{Expr, ExtExpr, RowOffset};
use multi_stark::lookup::Lookup;
use multi_stark::p3_field::PrimeCharacteristicRing;
use multi_stark::p3_matrix::dense::RowMajorMatrix;
use multi_stark::system::CircuitInputs;
use multi_stark::types::Val;

pub fn f(v: u64) -> Val {
    Val::from_u64(v)
}

/// The Endpoint 1 outer layout in miniature: exactly one circuit, its height
/// fixed by a preprocessed column (`p = r + 1`), a degree-3 constraint
/// (`q_zk = 4`, eight blinded quotient slices), transitions on the main and
/// the preprocessed trace, and one lookup pulling the claim
/// `[77, target, 1]` on the first row.
///
/// Main columns `a, b, target, a3, mult`:
/// `a + b = target`, `a^3 = a3`, `target' = target`, `p' = p + 1` on
/// transitions; pull `[77, target, p]` with multiplicity `mult`.
pub fn ep1_like(rows: usize) -> Vec<CircuitInputs<Val>> {
    assert!(rows.is_power_of_two());
    let prep = RowMajorMatrix::new((0..rows as u64).map(|r| f(r + 1)).collect(), 1);
    let a = Expr::main(0);
    let b = Expr::main(1);
    let target = Expr::main(2);
    let a3 = Expr::main(3);
    let mult = Expr::main(4);
    let p = Expr::preprocessed(0);
    let p_next = Expr::preprocessed_next(0);
    let target_next = Expr::main_next(2);
    let constraints = vec![
        a.clone() + b - target.clone(),
        a.clone() * a.clone() * a - a3,
        Expr::IsTransition * (target_next - target.clone()),
        Expr::IsTransition * (p_next - p.clone() - Expr::constant(Val::ONE)),
    ];
    let lookups = vec![Lookup::pull(mult, vec![Expr::constant(f(77)), target, p])];
    vec![CircuitInputs {
        main_width: 5,
        preprocessed: Some(prep),
        constraints,
        ext_constraints: vec![],
        lookups,
        lookup_group_size: 1,
    }]
}

/// Witness and claims of [`ep1_like`].
pub fn ep1_like_witness(rows: usize, target: u64, seed: u64) -> (Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let mut values = Vec::with_capacity(rows * 5);
    for r in 0..rows as u64 {
        let a_u = (seed + r * 17) % target;
        let a = f(a_u);
        let b = f(target - a_u);
        let mult = if r == 0 { Val::ONE } else { Val::ZERO };
        values.extend([a, b, f(target), a * a * a, mult]);
    }
    (vec![RowMajorMatrix::new(values, 5)], vec![vec![f(77), f(target), f(1)]])
}

/// The small single-circuit system of multi-stark's own `v6-zk` tests: no
/// preprocessed trace; `a + b = target`, `a^3 = a3`, `target' = target`; pull
/// `[77, target]` with multiplicity `mult`.
pub fn private_sum(rows: usize) -> Vec<CircuitInputs<Val>> {
    assert!(rows.is_power_of_two());
    let a = Expr::main(0);
    let b = Expr::main(1);
    let target = Expr::main(2);
    let a3 = Expr::main(3);
    let mult = Expr::main(4);
    let target_next = Expr::main_next(2);
    let constraints = vec![
        a.clone() + b - target.clone(),
        a.clone() * a.clone() * a - a3,
        Expr::IsTransition * (target_next - target.clone()),
    ];
    let lookups = vec![Lookup::pull(mult, vec![Expr::constant(f(77)), target])];
    vec![CircuitInputs {
        main_width: 5,
        preprocessed: None,
        constraints,
        ext_constraints: vec![],
        lookups,
        lookup_group_size: 1,
    }]
}

/// Witness and claims of [`private_sum`].
pub fn private_sum_witness(rows: usize, target: u64, seed: u64) -> (Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let mut values = Vec::with_capacity(rows * 5);
    for r in 0..rows as u64 {
        let a_u = (seed + r * 17) % target;
        let a = f(a_u);
        let b = f(target - a_u);
        let mult = if r == 0 { Val::ONE } else { Val::ZERO };
        values.extend([a, b, f(target), a * a * a, mult]);
    }
    (vec![RowMajorMatrix::new(values, 5)], vec![vec![f(77), f(target)]])
}

/// The four-circuit system of multi-stark's `v6-zk` tests
/// (`multi_circuit_zk_inputs`): a 256-row preprocessed byte table, an
/// `aux_rows`-row preprocessed table that can be deactivated, a
/// `work_rows`-row circuit with a preprocessed tag, a transition, five
/// lookups (grouped by `lookup_group_size`) and two cubic extension
/// constraints (one reading the lookup trace), and a lookup-free squaring
/// circuit without a preprocessed trace. With more than one active circuit
/// the accumulators are masked.
pub fn multi(lookup_group_size: usize, work_rows: usize, aux_rows: usize) -> Vec<CircuitInputs<Val>> {
    let byte_prep = RowMajorMatrix::new((0..256u64).map(f).collect(), 1);
    let byte_table = CircuitInputs {
        main_width: 1,
        preprocessed: Some(byte_prep),
        constraints: vec![],
        ext_constraints: vec![],
        lookups: vec![Lookup::pull(Expr::main(0), vec![Expr::constant(f(10)), Expr::preprocessed(0)])],
        lookup_group_size: 1,
    };
    let aux_prep = RowMajorMatrix::new((0..aux_rows as u64).map(|r| f(1000 + r)).collect(), 1);
    let aux_table = CircuitInputs {
        main_width: 1,
        preprocessed: Some(aux_prep),
        constraints: vec![Expr::main(0) * (Expr::preprocessed(0) - Expr::preprocessed(0))],
        ext_constraints: vec![],
        lookups: vec![Lookup::pull(Expr::main(0), vec![Expr::constant(f(20)), Expr::preprocessed(0)])],
        lookup_group_size: 1,
    };
    let work_prep = RowMajorMatrix::new((0..work_rows as u64).map(|r| f(r + 1)).collect(), 1);
    let a = Expr::main(0);
    let b = Expr::main(1);
    let c = Expr::main(2);
    let d = Expr::main(3);
    let sum = Expr::main(4);
    let mult = Expr::main(5);
    let tag = Expr::preprocessed(0);
    let tag_next = Expr::preprocessed_next(0);
    let a_next = Expr::main_next(0);
    let lhs = ExtExpr::from(a.clone()) * ExtExpr::Coords(vec![b.clone(), c.clone(), d.clone()]);
    let rhs = ExtExpr::Coords(vec![a.clone() * b.clone(), a.clone() * c.clone(), a.clone() * d.clone()]);
    let s2 = ExtExpr::stage2(0, 3, RowOffset::Current);
    let s2_id = s2.clone() * ExtExpr::from(a.clone()) - ExtExpr::from(a.clone()) * s2;
    let work = CircuitInputs {
        main_width: 6,
        preprocessed: Some(work_prep),
        constraints: vec![
            sum.clone() - (a.clone() + b.clone() + c.clone() + d.clone() + tag.clone()),
            Expr::IsTransition * (a_next.clone() - (a.clone() + Expr::constant(Val::ONE))),
        ],
        ext_constraints: vec![lhs - rhs, s2_id],
        lookups: vec![
            Lookup::pull(mult, vec![Expr::constant(f(30)), tag, tag_next, sum, a_next]),
            Lookup::push(Expr::constant(Val::ONE), vec![Expr::constant(f(10)), a]),
            Lookup::push(Expr::constant(Val::ONE), vec![Expr::constant(f(10)), b]),
            Lookup::push(Expr::constant(Val::ONE), vec![Expr::constant(f(10)), c]),
            Lookup::push(Expr::constant(Val::ONE), vec![Expr::constant(f(10)), d]),
        ],
        lookup_group_size,
    };
    let sq = CircuitInputs {
        main_width: 2,
        preprocessed: None,
        constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
        ext_constraints: vec![],
        lookups: vec![],
        lookup_group_size: 1,
    };
    vec![byte_table, aux_table, work, sq]
}

/// Witness and claims of [`multi`] (as `build_multi_circuit_zk_witness`).
pub fn multi_witness(
    work_rows: usize,
    aux_rows: usize,
    sq_rows: usize,
    aux_active: bool,
    seed: u64,
) -> (Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let mut byte_mults = vec![0u64; 256];
    let mut work_values = Vec::with_capacity(work_rows * 6);
    let mut claims = Vec::new();
    let max_base = 256u64.saturating_sub(work_rows as u64);
    let base_a = if max_base == 0 { 0 } else { seed % max_base };
    for r in 0..work_rows as u64 {
        let a = (base_a + r) & 0xFF;
        let b = (r * 7 + seed * 3 + 5) & 0xFF;
        let c = (r * 13 + seed * 11 + 17) & 0xFF;
        let d = (r * 29 + seed * 19 + 41) & 0xFF;
        let tag = r + 1;
        let tag_next = (r + 1) % work_rows as u64 + 1;
        let a_next = if r + 1 < work_rows as u64 { (base_a + r + 1) & 0xFF } else { base_a & 0xFF };
        let sum = a + b + c + d + tag;
        let mult = u64::from(r % 16 == 0);
        if mult == 1 {
            claims.push(vec![f(30), f(tag), f(tag_next), f(sum), f(a_next)]);
        }
        for x in [a, b, c, d] {
            byte_mults[x as usize] += 1;
        }
        work_values.extend([f(a), f(b), f(c), f(d), f(sum), f(mult)]);
    }
    let byte_trace = RowMajorMatrix::new(byte_mults.into_iter().map(f).collect(), 1);
    let aux_trace = if aux_active {
        let mut aux_mults = vec![Val::ZERO; aux_rows];
        aux_mults[3] = Val::ONE;
        claims.push(vec![f(20), f(1003)]);
        RowMajorMatrix::new(aux_mults, 1)
    } else {
        RowMajorMatrix::new(Vec::new(), 1)
    };
    let work_trace = RowMajorMatrix::new(work_values, 6);
    let sq_trace = RowMajorMatrix::new(
        (0..sq_rows as u64)
            .flat_map(|i| [f(i + 2 + seed), f((i + 2 + seed) * (i + 2 + seed))])
            .collect(),
        2,
    );
    (vec![byte_trace, aux_trace, work_trace, sq_trace], claims)
}
