use super::*;
use crate::config::ProofConfig;
use crate::expr::{CircuitSpec, Expr, ExtExpr};
use crate::graph::compile;
use crate::lookup::{Lookup, logup_constraint_count, stage2_width};
use crate::system::Circuit;
use crate::types::{
    CosetDomain, ExtVal, ExtVal2, ExtVal3, GoldilocksBlake3Config, GoldilocksBlake3V6Config,
};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{BasedVectorSpace, ExtensionField};

#[test]
#[ignore = "requires a CUDA GPU; compares resident and spilled quotient LDEs with the CPU evaluator"]
fn mixed_quotient_matches_cpu() {
    let device = configured_device();
    let gpu = CudaDft::without_auxiliary_devices(device);
    let n = 1usize << 8;
    let ext = crate::system::extension_params::<GoldilocksBlake3Config>();
    for (lookup_count, group_size) in [(0, 1), (1, 1), (3, 2), (5, 5), (9, 8)] {
        let stage2_width = stage2_width(lookup_count, group_size, 2);
        let spec = CircuitSpec {
            main_width: 3,
            preprocessed_width: 2,
            stage2_width,
            num_publics: 8,
            constraints: vec![
                Expr::IsFirstRow * Expr::main(0) + Expr::IsLastRow * Expr::main_next(1),
                Expr::IsTransition * (Expr::preprocessed_next(0) - Expr::main_next(0)),
                -(Expr::main(0) * Expr::main(1))
                    + Expr::public(4)
                    + Expr::constant(Goldilocks::from_u8(17)),
                Expr::preprocessed(1) * Expr::main_next(2),
            ],
            ext_constraints: vec![
                ExtExpr::stage2(0, 2, RowOffset::Next) - ExtExpr::stage2(0, 2, RowOffset::Current),
            ],
            lookups: (0..lookup_count)
                .map(|index| {
                    Lookup::push(
                        Expr::preprocessed(0) - Expr::constant(Goldilocks::from_usize(index)),
                        if index % 3 == 0 {
                            vec![]
                        } else {
                            vec![
                                Expr::main_next(0),
                                Expr::preprocessed_next(1),
                                Expr::main(2),
                            ]
                        },
                    )
                })
                .collect(),
        };
        let graph = compile(&spec, &ext).unwrap();
        let constraint_count =
            graph.zeros.len() + logup_constraint_count(lookup_count, group_size, 2);
        let circuit = Circuit {
            graph,
            main_width: 3,
            preprocessed: None,
            preprocessed_width: 2,
            preprocessed_height: n,
            num_lookups: lookup_count,
            stage_2_width: stage2_width,
            num_publics: 8,
            lookup_group_size: group_size,
            constraint_count,
            max_constraint_degree: 5,
        };
        for n in [16, 256] {
            check_quotient(&gpu, &circuit, n, 2, &[1, 2, 4]);
        }
    }
}

/// A circuit with neither constraints nor lookups compiles to an empty
/// graph. The device evaluators reject it, so both dispatchers must hand
/// it to the portable evaluator instead of the kernels.
fn constraint_free_circuit() -> crate::system::CircuitInputs<Goldilocks> {
    crate::system::CircuitInputs {
        main_width: 1,
        ..Default::default()
    }
}

#[test]
fn constraint_free_graph_has_no_device_evaluation() {
    let ext = crate::system::extension_params::<GoldilocksBlake3Config>();
    let x = Expr::main(0);
    let spec = |constraints| CircuitSpec {
        main_width: 1,
        preprocessed_width: 0,
        stage2_width: stage2_width(0, 1, 2),
        num_publics: 8,
        constraints,
        ext_constraints: vec![],
        lookups: vec![],
    };
    let empty = compile(&spec(vec![]), &ext).unwrap();
    let constrained = compile(&spec(vec![x.clone() * x.clone() - x]), &ext).unwrap();
    assert!(!quotient_graph_supported(&empty));
    assert!(quotient_graph_supported(&constrained));
}

#[test]
#[ignore = "requires a CUDA GPU; proves circuits without constraints or lookups through the device configuration"]
fn constraint_free_circuits_prove_through_the_portable_quotient() {
    use crate::system::{System, SystemWitness};
    let x = Expr::main(0);
    let constrained = || crate::system::CircuitInputs {
        main_width: 1,
        constraints: vec![x.clone() * x.clone() - x.clone()],
        ..Default::default()
    };
    // Alone, the empty graph is the whole batch; mixed, it sends the fused
    // commit to the per-circuit path, where the constrained circuit still
    // evaluates on the device.
    let systems: [Vec<crate::system::CircuitInputs<Goldilocks>>; 3] = [
        vec![constraint_free_circuit()],
        vec![constraint_free_circuit(), constrained()],
        vec![constrained(), constraint_free_circuit(), constrained()],
    ];
    for inputs in systems {
        let config = GoldilocksBlake3Config::with_device(
            COMMITMENT_PARAMETERS,
            FRI_PARAMETERS,
            Some(configured_device()),
        );
        let circuit_count = inputs.len();
        let (system, key) = System::new(config, inputs);
        let witness = SystemWitness::from_stage_1(
            vec![RowMajorMatrix::new_col(vec![Goldilocks::ONE; 4]); circuit_count],
            &system,
        );
        let no_claims = &[];
        let proof = system.prove_multiple_claims(&key, no_claims, witness);
        system
            .verify_multiple_claims(no_claims, &proof)
            .unwrap_or_else(|error| panic!("{circuit_count} circuits: {error:?}"));
    }
}

const COMMITMENT_PARAMETERS: crate::types::CommitmentParameters =
    crate::types::CommitmentParameters {
        log_blowup: 1,
        cap_height: 0,
    };

const FRI_PARAMETERS: crate::types::FriParameters = crate::types::FriParameters {
    log_final_poly_len: 0,
    max_log_arity: 1,
    num_queries: 8,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
};

fn assert_matrix_eq(
    actual: &RowMajorMatrix<Goldilocks>,
    expected: &RowMajorMatrix<Goldilocks>,
    label: &str,
) {
    assert_eq!(actual.dimensions(), expected.dimensions(), "{label}");
    if let Some(index) = actual
        .values
        .iter()
        .zip(&expected.values)
        .position(|(a, e)| a != e)
    {
        panic!(
            "{label}: first mismatch at row={}, column={}: actual={}, expected={}",
            index / actual.width(),
            index % actual.width(),
            actual.values[index],
            expected.values[index]
        );
    }
}

fn check_quotient(
    gpu: &CudaDft,
    circuit: &Circuit<Goldilocks>,
    n: usize,
    log_blowup: usize,
    quotient_degrees: &[usize],
) {
    let device = gpu.device_id;
    let cpu = Radix2DitParallel::<Goldilocks>::default();
    let ext = crate::system::extension_params::<GoldilocksBlake3Config>();
    let trace = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, n.ilog2() as usize).unwrap();
    let lookup_count = circuit.num_lookups;
    let group_size = circuit.lookup_group_size;
    let constraint_count = circuit.constraint_count();
    let matrices: Vec<_> = [
        circuit.preprocessed_width.max(1),
        circuit.main_width.max(1),
        circuit.stage_2_width,
    ]
    .into_iter()
    .enumerate()
    .map(|(source, width)| {
        let trace = RowMajorMatrix::new(
            (0..n)
                .flat_map(|row| {
                    (0..width).map(move |column| {
                        Goldilocks::from_usize(
                            (row * row + row * 17 + column * 23 + source * 41 + 11) % 1009,
                        )
                    })
                })
                .collect(),
            width,
        );
        cpu.coset_lde_batch(trace, log_blowup, Goldilocks::GENERATOR)
            .bit_reverse_rows()
            .to_row_major_matrix()
    })
    .collect();
    let resident: Vec<_> = matrices
        .iter()
        .map(|matrix| CudaLde::from_row_major_matrix(device, matrix))
        .collect();
    for full_field in [false, true] {
        let mut rng = SmallRng::seed_from_u64(0x71756f7469656e74);
        let mut scalar = |small| {
            if full_field {
                rng.random::<Goldilocks>()
            } else {
                Goldilocks::from_u8(small)
            }
        };
        let publics = [23, 31, 5, 47, 59, 61, 67, 71].map(&mut scalar);
        let alpha = ExtVal::from_basis_coefficients_slice(&[scalar(41), scalar(43)]).unwrap();
        let powers: Vec<_> = alpha.powers().take(constraint_count).collect();
        let alpha_flat: Vec<_> = (0..2)
            .flat_map(|coordinate| {
                powers
                    .iter()
                    .rev()
                    .map(move |power| power.as_basis_coefficients_slice()[coordinate])
            })
            .collect();
        let normalization = (Goldilocks::from_usize(n) * trace.subgroup_generator()).inverse();
        let delta = [
            (publics[6] - publics[4]) * normalization,
            (publics[7] - publics[5]) * normalization,
        ];
        for &quotient_degree in quotient_degrees {
            let quotient_size = n * quotient_degree;
            let quotient = TwoAdicMultiplicativeCoset::new(
                Goldilocks::GENERATOR,
                quotient_size.ilog2() as usize,
            )
            .unwrap();
            let selectors = CudaCosetSelectors {
                coset_shift: quotient.shift(),
                coset_generator: quotient.subgroup_generator(),
                trace_last: trace.subgroup_generator().inverse(),
                vanishing_start: quotient.shift().exp_u64(n as u64),
                vanishing_step: Goldilocks::two_adic_generator(quotient_degree.ilog2() as usize),
            };
            let evaluations = |index: usize| {
                matrices[index]
                    .split_rows(quotient_size)
                    .0
                    .as_cow()
                    .bit_reverse_rows()
            };
            let expected_values = crate::prover::quotient_values::<GoldilocksBlake3Config>(
                circuit,
                &publics,
                trace,
                quotient,
                &(circuit.preprocessed_width != 0).then(|| evaluations(0)),
                &evaluations(1),
                &evaluations(2),
                None,
                alpha,
                constraint_count,
            );
            let expected_values = RowMajorMatrix::new(
                expected_values
                    .iter()
                    .flat_map(|value| value.as_basis_coefficients_slice().iter().copied())
                    .collect(),
                2,
            );
            let ext_w = match ext.modulus {
                crate::traits::ExtensionModulus::Binomial { w } => w,
                _ => Goldilocks::ZERO,
            };
            let actual_values = quotient_values_resident(
                &circuit.graph,
                (circuit.preprocessed_width != 0).then_some(&resident[0]),
                &resident[1],
                &resident[2],
                &publics,
                selectors,
                &alpha_flat,
                &delta,
                ext_w,
                ext.degree,
                quotient_size,
                quotient_degree,
                group_size,
            );
            assert_matrix_eq(
                &actual_values,
                &expected_values,
                &format!(
                    "quotient values: lookups={lookup_count}, group={group_size}, degree={quotient_degree}, full_field={full_field}"
                ),
            );
            let coefficients = cpu.coset_idft_batch(expected_values, quotient.shift());
            let width = 2 * quotient_degree;
            let mut sliced =
                RowMajorMatrix::new(Goldilocks::zero_vec((n << log_blowup) * width), width);
            for row in 0..n {
                for chunk in 0..quotient_degree {
                    for coordinate in 0..2 {
                        sliced.values[row * width + 2 * chunk + coordinate] =
                            coefficients.values[(chunk * n + row) * 2 + coordinate];
                    }
                }
            }
            let expected = cpu
                .coset_dft_batch(sliced, Goldilocks::GENERATOR)
                .bit_reverse_rows()
                .to_row_major_matrix();
            for host_mask in 0..8 {
                let source = |index| {
                    if host_mask & (1 << index) == 0 {
                        mmcs::CudaMatrixSource::Resident(&resident[index])
                    } else {
                        mmcs::CudaMatrixSource::Host(&matrices[index])
                    }
                };
                let actual = quotient_lde_mixed(
                    gpu,
                    &circuit.graph,
                    (circuit.preprocessed_width != 0).then(|| source(0)),
                    source(1),
                    source(2),
                    &publics,
                    selectors,
                    &alpha_flat,
                    &delta,
                    ext_w,
                    ext.degree,
                    quotient_size,
                    quotient_degree,
                    group_size,
                    quotient_degree,
                    log_blowup,
                )
                .to_row_major_matrix();
                assert_matrix_eq(
                    &actual,
                    &expected,
                    &format!(
                        "quotient LDE: lookups={lookup_count}, group={group_size}, degree={quotient_degree}, host_mask={host_mask}, full_field={full_field}"
                    ),
                );
            }
        }
    }
}

fn base_to_ext<EF: BasedVectorSpace<Goldilocks>>(x: Goldilocks, ext_degree: usize) -> EF {
    let coords = [x, Goldilocks::ZERO, Goldilocks::ZERO];
    EF::from_basis_coefficients_slice(&coords[..ext_degree]).unwrap()
}

fn load_ext<EF: BasedVectorSpace<Goldilocks>>(slice: &[Goldilocks], ext_degree: usize) -> EF {
    EF::from_basis_coefficients_slice(&slice[..ext_degree]).unwrap()
}

fn accumulate_base_root_ref(
    acc: &mut [Goldilocks],
    c: Goldilocks,
    alpha: &[Goldilocks],
    total_constraints: usize,
    ci: usize,
    ext_degree: usize,
) {
    for (d, slot) in acc.iter_mut().enumerate().take(ext_degree) {
        *slot += c * alpha[d * total_constraints + ci];
    }
}

fn accumulate_ext_constraint_ref<EF: BasedVectorSpace<Goldilocks>>(
    acc: &mut [Goldilocks],
    c: &EF,
    alpha: &[Goldilocks],
    total_constraints: usize,
    ci: usize,
    ext_degree: usize,
) {
    let coords = c.as_basis_coefficients_slice();
    for (d, slot) in acc.iter_mut().enumerate().take(ext_degree) {
        let mut sum = Goldilocks::ZERO;
        for (k, &coord) in coords.iter().enumerate().take(ext_degree) {
            sum += coord * alpha[d * total_constraints + ci + k];
        }
        *slot += sum;
    }
}

/// Exact single-row Rust mirror of `evaluate_quotient_t<Ext>` over an
/// [`EncodedQuotientPlan`], asserting every slot read/write is in-bounds and
/// initialized (no uninitialized read or slot-lifetime overlap).
#[allow(clippy::too_many_arguments)]
fn simulate_quotient_plan_row<EF>(
    plan: &EncodedQuotientPlan,
    group_size: usize,
    ext_degree: usize,
    prep_cur: &[Goldilocks],
    prep_next: &[Goldilocks],
    main_cur: &[Goldilocks],
    main_next: &[Goldilocks],
    stage2_cur: &[Goldilocks],
    stage2_next: &[Goldilocks],
    publics: &[Goldilocks],
    selectors: [Goldilocks; 4],
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
) -> EF
where
    EF: ExtensionField<Goldilocks>,
{
    let mut values: Vec<Option<Goldilocks>> = vec![None; plan.slot_count];
    let groups = if plan.lookups.is_empty() {
        1
    } else {
        plan.lookups.len().div_ceil(group_size)
    };
    let total_constraints = plan.roots.len() + groups * ext_degree;
    let mut acc = vec![Goldilocks::ZERO; ext_degree];
    let mut next_root = 0usize;
    let mut next_lookup = 0usize;
    let mut groups_seen = vec![false; groups];

    for (i, n) in plan.nodes.iter().enumerate() {
        let a = if n.op >= 6 {
            values[n.a as usize].expect("uninitialized slot read for node.a")
        } else {
            Goldilocks::ZERO
        };
        let b = if n.op >= 6 && n.op != 9 {
            values[n.b as usize].expect("uninitialized slot read for node.b")
        } else {
            Goldilocks::ZERO
        };
        let v = match n.op {
            0 => Goldilocks::from_u64(n.value),
            1 => {
                let row = match n.aux {
                    0 => prep_cur,
                    1 => prep_next,
                    2 => main_cur,
                    3 => main_next,
                    4 => stage2_cur,
                    5 => stage2_next,
                    other => panic!("unexpected Var aux {other}"),
                };
                row[n.a as usize]
            }
            2 => publics[n.a as usize],
            3 => selectors[0],
            4 => selectors[1],
            5 => selectors[2],
            6 => a + b,
            7 => a - b,
            8 => a * b,
            9 => -a,
            other => panic!("unexpected node op {other}"),
        };
        if n.out != QUOTIENT_NO_SLOT {
            values[n.out as usize] = Some(v);
        }
        while next_root < plan.roots.len() && plan.roots[next_root].node as usize == i {
            accumulate_base_root_ref(
                &mut acc,
                v,
                alpha,
                total_constraints,
                plan.roots[next_root].constraint as usize,
                ext_degree,
            );
            next_root += 1;
        }
        if next_lookup < plan.lookups.len() && plan.lookups[next_lookup].emit_after as usize == i {
            let beta: EF = load_ext(publics, ext_degree);
            let gamma: EF = load_ext(&publics[ext_degree..], ext_degree);
            let mut reg_p = EF::ZERO;
            let mut reg_r = EF::ZERO;
            while next_lookup < plan.lookups.len()
                && plan.lookups[next_lookup].emit_after as usize == i
            {
                let l = plan.lookups[next_lookup];
                next_lookup += 1;
                let mut f = EF::ZERO;
                for k in (0..l.arg_count as usize).rev() {
                    let slot = plan.args[l.arg_start as usize + k] as usize;
                    let arg = values[slot].expect("uninitialized lookup arg slot");
                    f = f * gamma + base_to_ext::<EF>(arg, ext_degree);
                }
                let msg = f + beta;
                let mult = values[l.multiplicity as usize].expect("uninitialized lookup mult slot");
                let (p, r) = if l.flags & QUOTIENT_LOOKUP_FIRST != 0 {
                    (msg, base_to_ext::<EF>(mult, ext_degree))
                } else {
                    let (prev_p, prev_r) = if l.state_slot == QUOTIENT_NO_SLOT {
                        (reg_p, reg_r)
                    } else {
                        let base = l.state_slot as usize;
                        let p_coords: Vec<Goldilocks> = (0..ext_degree)
                            .map(|d| values[base + d].expect("uninitialized state P slot"))
                            .collect();
                        let r_coords: Vec<Goldilocks> = (0..ext_degree)
                            .map(|d| {
                                values[base + ext_degree + d].expect("uninitialized state R slot")
                            })
                            .collect();
                        (
                            load_ext::<EF>(&p_coords, ext_degree),
                            load_ext::<EF>(&r_coords, ext_degree),
                        )
                    };
                    (
                        prev_p * msg,
                        prev_r * msg + prev_p * base_to_ext::<EF>(mult, ext_degree),
                    )
                };
                if l.flags & QUOTIENT_LOOKUP_LAST != 0 {
                    let g = l.group as usize;
                    assert!(!groups_seen[g], "lookup group {g} emitted twice");
                    groups_seen[g] = true;
                    let source: EF = load_ext(&stage2_cur[ext_degree * g..], ext_degree);
                    let target: EF = if g + 1 < groups {
                        load_ext(&stage2_cur[ext_degree * (g + 1)..], ext_degree)
                    } else {
                        let injection = load_ext::<EF>(delta, ext_degree)
                            * base_to_ext::<EF>(selectors[1], ext_degree);
                        load_ext::<EF>(stage2_next, ext_degree) + injection
                    };
                    let c = p * (target - source) - r;
                    accumulate_ext_constraint_ref(
                        &mut acc,
                        &c,
                        alpha,
                        total_constraints,
                        plan.roots.len() + g * ext_degree,
                        ext_degree,
                    );
                } else if l.state_slot == QUOTIENT_NO_SLOT {
                    reg_p = p;
                    reg_r = r;
                } else {
                    let base = l.state_slot as usize;
                    for (d, &coord) in p.as_basis_coefficients_slice().iter().enumerate() {
                        values[base + d] = Some(coord);
                    }
                    for (d, &coord) in r.as_basis_coefficients_slice().iter().enumerate() {
                        values[base + ext_degree + d] = Some(coord);
                    }
                }
            }
        }
    }
    assert_eq!(next_root, plan.roots.len(), "all zero roots must emit");
    assert_eq!(next_lookup, plan.lookups.len(), "all lookups must emit");
    if plan.lookups.is_empty() {
        let injection =
            load_ext::<EF>(delta, ext_degree) * base_to_ext::<EF>(selectors[1], ext_degree);
        let c = load_ext::<EF>(stage2_next, ext_degree) - load_ext::<EF>(stage2_cur, ext_degree)
            + injection;
        accumulate_ext_constraint_ref(
            &mut acc,
            &c,
            alpha,
            total_constraints,
            plan.roots.len(),
            ext_degree,
        );
    } else {
        assert!(groups_seen.into_iter().all(|seen| seen));
    }
    load_ext::<EF>(&acc, ext_degree) * base_to_ext::<EF>(selectors[3], ext_degree)
}

#[allow(clippy::too_many_arguments)]
fn eval_graph_direct_row<EF>(
    graph: &ConstraintGraph<Goldilocks>,
    group_size: usize,
    ext_degree: usize,
    prep_cur: &[Goldilocks],
    prep_next: &[Goldilocks],
    main_cur: &[Goldilocks],
    main_next: &[Goldilocks],
    stage2_cur: &[Goldilocks],
    stage2_next: &[Goldilocks],
    publics: &[Goldilocks],
    selectors: [Goldilocks; 4],
    alpha: &[Goldilocks],
    delta: &[Goldilocks],
) -> EF
where
    EF: ExtensionField<Goldilocks>,
{
    let mut vals: Vec<Goldilocks> = Vec::with_capacity(graph.nodes.len());
    for node in &graph.nodes {
        let v = match *node {
            Node::Const(c) => c,
            Node::Var(col) => match (col.source, col.offset) {
                (Source::Preprocessed, RowOffset::Current) => prep_cur[col.index as usize],
                (Source::Preprocessed, RowOffset::Next) => prep_next[col.index as usize],
                (Source::Main, RowOffset::Current) => main_cur[col.index as usize],
                (Source::Main, RowOffset::Next) => main_next[col.index as usize],
                (Source::Stage2, RowOffset::Current) => stage2_cur[col.index as usize],
                (Source::Stage2, RowOffset::Next) => stage2_next[col.index as usize],
            },
            Node::Public(i) => publics[i as usize],
            Node::IsFirstRow => selectors[0],
            Node::IsLastRow => selectors[1],
            Node::IsTransition => selectors[2],
            Node::Add(a, b) => vals[a.index()] + vals[b.index()],
            Node::Sub(a, b) => vals[a.index()] - vals[b.index()],
            Node::Mul(a, b) => vals[a.index()] * vals[b.index()],
            Node::Neg(a) => -vals[a.index()],
        };
        vals.push(v);
    }
    let groups = if graph.lookups.is_empty() {
        1
    } else {
        graph.lookups.len().div_ceil(group_size)
    };
    let total_constraints = graph.zeros.len() + groups * ext_degree;
    let mut acc = vec![Goldilocks::ZERO; ext_degree];
    for (ci, root) in graph.zeros.iter().enumerate() {
        accumulate_base_root_ref(
            &mut acc,
            vals[root.index()],
            alpha,
            total_constraints,
            ci,
            ext_degree,
        );
    }
    let beta: EF = load_ext(publics, ext_degree);
    let gamma: EF = load_ext(&publics[ext_degree..], ext_degree);
    let injection = load_ext::<EF>(delta, ext_degree) * base_to_ext::<EF>(selectors[1], ext_degree);
    for g in 0..groups {
        let c = if graph.lookups.is_empty() {
            load_ext::<EF>(stage2_next, ext_degree) - load_ext::<EF>(stage2_cur, ext_degree)
                + injection
        } else {
            let begin = g * group_size;
            let end = (begin + group_size).min(graph.lookups.len());
            let mut messages = Vec::with_capacity(end - begin);
            let mut product = EF::ONE;
            for lookup in &graph.lookups[begin..end] {
                let mut f = EF::ZERO;
                for arg in lookup.args.iter().rev() {
                    f = f * gamma + base_to_ext::<EF>(vals[arg.index()], ext_degree);
                }
                let msg = f + beta;
                product *= msg;
                messages.push(msg);
            }
            let source: EF = load_ext(&stage2_cur[ext_degree * g..], ext_degree);
            let target: EF = if g + 1 < groups {
                load_ext(&stage2_cur[ext_degree * (g + 1)..], ext_degree)
            } else {
                load_ext::<EF>(stage2_next, ext_degree) + injection
            };
            let mut rhs = EF::ZERO;
            for (idx, lookup) in graph.lookups[begin..end].iter().enumerate() {
                let mut others = EF::ONE;
                for (k, &msg) in messages.iter().enumerate() {
                    if k != idx {
                        others *= msg;
                    }
                }
                rhs += others * base_to_ext::<EF>(vals[lookup.multiplicity.index()], ext_degree);
            }
            product * (target - source) - rhs
        };
        accumulate_ext_constraint_ref(
            &mut acc,
            &c,
            alpha,
            total_constraints,
            graph.zeros.len() + g * ext_degree,
            ext_degree,
        );
    }
    load_ext::<EF>(&acc, ext_degree) * base_to_ext::<EF>(selectors[3], ext_degree)
}

#[test]
fn streaming_quotient_plan_reduces_slots_for_zeros_and_lookups() {
    let ext = crate::system::extension_params::<GoldilocksBlake3V6Config>();

    // Empty graph is accepted without panicking (used by memory upper bound).
    let empty = compile(
        &CircuitSpec {
            main_width: 1,
            preprocessed_width: 0,
            stage2_width: stage2_width(0, 1, 3),
            num_publics: 12,
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![],
        },
        &ext,
    )
    .unwrap();
    assert_eq!(encode_quotient_plan(&empty, 1, 3).slot_count, 0);

    // Single-node zero root needs no write to `values[]` yet reserves >= 1 slot.
    let single = compile(
        &CircuitSpec {
            main_width: 1,
            preprocessed_width: 0,
            stage2_width: stage2_width(0, 1, 3),
            num_publics: 12,
            constraints: vec![Expr::main(0)],
            ext_constraints: vec![],
            lookups: vec![],
        },
        &ext,
    )
    .unwrap();
    let single_plan = encode_quotient_plan(&single, 1, 3);
    assert_eq!(single_plan.nodes.len(), 1);
    assert_eq!(single_plan.nodes[0].out, QUOTIENT_NO_SLOT);
    assert_eq!(single_plan.slot_count, 1);

    // 80 independent zero constraints + 32 distinct multi-arg lookups.
    // Without streaming, all 80 zero roots and >100 lookup values were pinned
    // until node `n`, requiring >180 slots; streaming keeps live slots tiny.
    let lookup_count = 32usize;
    let group_size = 8usize;
    let spec = CircuitSpec {
        main_width: 6,
        preprocessed_width: 2,
        stage2_width: stage2_width(lookup_count, group_size, 3),
        num_publics: 12,
        constraints: (0u32..80)
            .map(|i| {
                let c0 = i % 6;
                let c1 = (i + 1) % 6;
                let c2 = (i + 2) % 6;
                let iu = i as usize;
                (Expr::main(c0) + Expr::constant(Goldilocks::from_usize(1_000 + iu)))
                    * (Expr::main(c1) - Expr::constant(Goldilocks::from_usize(2_000 + iu)))
                    + Expr::main(c2) * Expr::constant(Goldilocks::from_usize(3_000 + iu))
            })
            .collect(),
        ext_constraints: vec![],
        lookups: (0u32..32)
            .map(|i| {
                let c0 = i % 6;
                let c1 = (i + 3) % 6;
                let iu = i as usize;
                Lookup::push(
                    Expr::main(c0) + Expr::constant(Goldilocks::from_usize(10_000 + iu)),
                    vec![
                        Expr::main(c0) * Expr::main(c1)
                            + Expr::constant(Goldilocks::from_usize(20_000 + iu)),
                        Expr::main(c1) - Expr::constant(Goldilocks::from_usize(30_000 + iu)),
                        Expr::preprocessed(0)
                            * (Expr::main(c0)
                                + Expr::constant(Goldilocks::from_usize(40_000 + iu))),
                    ],
                )
            })
            .collect(),
    };
    let graph = compile(&spec, &ext).unwrap();
    for ext_degree in [2, 3] {
        for gs in [1, 2, 4, 8] {
            let plan = encode_quotient_plan(&graph, gs, ext_degree);
            assert!(
                plan.slot_count <= 28,
                "expected streaming slot_count <= 28 for ext{ext_degree} group_size={gs}, got {}",
                plan.slot_count
            );
        }
    }
    // Verify wide multi-arg lookups with group_size = 8 actually use open-group
    // state slots (`state_slot != QUOTIENT_NO_SLOT`) when streaming beats atomic.
    let wide_spec = CircuitSpec {
        main_width: 4,
        preprocessed_width: 0,
        stage2_width: stage2_width(8, 8, 3),
        num_publics: 12,
        constraints: vec![],
        ext_constraints: vec![],
        lookups: (0u32..8)
            .map(|i| {
                let iu = i as usize;
                Lookup::push(
                    Expr::main(0) + Expr::constant(Goldilocks::from_usize(iu * 100 + 1)),
                    (0u32..6)
                        .map(|k| {
                            let ku = k as usize;
                            (Expr::main(k % 4)
                                + Expr::constant(Goldilocks::from_usize(iu * 100 + ku + 10)))
                                * (Expr::main((k + 1) % 4)
                                    + Expr::constant(Goldilocks::from_usize(iu * 100 + ku + 50)))
                        })
                        .collect(),
                )
            })
            .collect(),
    };
    let wide_graph = compile(&wide_spec, &ext).unwrap();
    let wide_plan = encode_quotient_plan(&wide_graph, 8, 3);
    assert!(
        wide_plan
            .lookups
            .iter()
            .any(|l| l.state_slot != QUOTIENT_NO_SLOT),
        "expected wide 8-lookup group to stream incrementally with an open-group state slot"
    );
    assert!(
        wide_plan.slot_count <= 24,
        "expected wide 8-lookup group slot_count <= 24, got {}",
        wide_plan.slot_count
    );
}

#[test]
fn streaming_quotient_plan_matches_reference_evaluator() {
    fn check_for_ext<SC, EF>(ext_degree: usize)
    where
        SC: ProofConfig<Challenge = EF>,
        SC::Pcs: crate::traits::Pcs<F = Goldilocks, Challenge = EF>,
        EF: ExtensionField<Goldilocks>,
    {
        let ext = crate::system::extension_params::<SC>();
        let mut rng = SmallRng::seed_from_u64(0x517cc1b727220a95 ^ ext_degree as u64);
        for (lookup_count, group_size) in [
            (0, 1),
            (1, 1),
            (2, 2),
            (3, 2),
            (5, 3),
            (8, 4),
            (9, 8),
            (16, 8),
            (17, 5),
        ] {
            let s2_width = stage2_width(lookup_count, group_size, ext_degree);
            let n_publics = 4 * ext_degree;
            let shared_expr = Expr::main(0) * Expr::main(1) + Expr::preprocessed(0);
            let ext_degree_u32 = u32::try_from(ext_degree).unwrap();
            let spec = CircuitSpec {
                main_width: 5,
                preprocessed_width: 2,
                stage2_width: s2_width,
                num_publics: n_publics,
                constraints: vec![
                    shared_expr.clone(),
                    shared_expr.clone() * Expr::main_next(2) - Expr::IsFirstRow * Expr::main(3),
                    Expr::IsLastRow * Expr::main_next(4) + Expr::IsTransition * Expr::main(1),
                    Expr::public(2 * ext_degree_u32) - Expr::main(0),
                ],
                ext_constraints: vec![
                    ExtExpr::stage2(0, ext_degree_u32, RowOffset::Next)
                        - ExtExpr::stage2(0, ext_degree_u32, RowOffset::Current),
                ],
                lookups: (0..u32::try_from(lookup_count).unwrap())
                    .map(|i| {
                        let iu = i as usize;
                        // Mix early-reused expressions, empty args, and wide fresh expressions
                        // inside the same groups to exercise out-of-order emit_after and
                        // open-group state slots.
                        if i % 4 == 0 {
                            Lookup::push(shared_expr.clone(), vec![])
                        } else if i % 4 == 1 {
                            Lookup::push(Expr::main(0), vec![Expr::preprocessed(0), Expr::main(1)])
                        } else {
                            Lookup::push(
                                Expr::main(i % 5) + Expr::constant(Goldilocks::from_usize(10 + iu)),
                                (0u32..5)
                                    .map(|k| {
                                        let ku = k as usize;
                                        (Expr::main((i + k) % 5)
                                            + Expr::constant(Goldilocks::from_usize(
                                                iu * 13 + ku + 1,
                                            )))
                                            * (Expr::preprocessed(k % 2)
                                                - Expr::constant(Goldilocks::from_usize(
                                                    iu * 17 + ku + 3,
                                                )))
                                    })
                                    .collect(),
                            )
                        }
                    })
                    .collect(),
            };
            let mut graph = compile(&spec, &ext).unwrap();
            // Also verify unsorted and duplicate zero roots on the `lookup_count == 5` case.
            if lookup_count == 5 && graph.zeros.len() >= 2 {
                let dup = graph.zeros[0];
                graph.zeros.reverse();
                graph.zeros.push(dup);
            }
            let plan = encode_quotient_plan(&graph, group_size, ext_degree);
            let groups = if lookup_count == 0 {
                1
            } else {
                lookup_count.div_ceil(group_size)
            };
            let total_constraints = graph.zeros.len() + groups * ext_degree;
            let mut sample = |len: usize| -> Vec<Goldilocks> {
                (0..len).map(|_| rng.random::<Goldilocks>()).collect()
            };
            let prep_cur = sample(2);
            let prep_next = sample(2);
            let main_cur = sample(5);
            let main_next = sample(5);
            let stage2_cur = sample(s2_width);
            let stage2_next = sample(s2_width);
            let publics = sample(n_publics);
            let selectors_vec = sample(4);
            let selectors = [
                selectors_vec[0],
                selectors_vec[1],
                selectors_vec[2],
                selectors_vec[3],
            ];
            let alpha = sample(ext_degree * total_constraints);
            let delta = sample(ext_degree);

            let got = simulate_quotient_plan_row::<EF>(
                &plan,
                group_size,
                ext_degree,
                &prep_cur,
                &prep_next,
                &main_cur,
                &main_next,
                &stage2_cur,
                &stage2_next,
                &publics,
                selectors,
                &alpha,
                &delta,
            );
            let expected = eval_graph_direct_row::<EF>(
                &graph,
                group_size,
                ext_degree,
                &prep_cur,
                &prep_next,
                &main_cur,
                &main_next,
                &stage2_cur,
                &stage2_next,
                &publics,
                selectors,
                &alpha,
                &delta,
            );
            assert_eq!(
                got, expected,
                "streaming plan mismatch for ext{ext_degree} lookups={lookup_count} group={group_size}"
            );
        }
    }

    check_for_ext::<GoldilocksBlake3Config, ExtVal2>(2);
    check_for_ext::<GoldilocksBlake3V6Config, ExtVal3>(3);
}

#[test]
fn rematerialized_blake3_scale_quotient_plan_matches_reference() {
    let ext = crate::system::extension_params::<GoldilocksBlake3V6Config>();
    let wide_cols_u32 = 2_400u32;
    let wide_cols = wide_cols_u32 as usize;
    let lookup_count = 931usize;
    let group_size = 4usize;

    // Synthetic Blake3::compress-scale circuit: 2,400 main columns and 931
    // lookups interned first, followed by hundreds of algebraic constraints
    // referencing those same early main columns across the entire graph.
    let lookups: Vec<Lookup<Expr<Goldilocks>>> = (0..lookup_count)
        .map(|j| {
            let ju = u32::try_from(j).unwrap();
            let c0 = (ju * 5) % wide_cols_u32;
            let c1 = (ju * 5 + 1) % wide_cols_u32;
            let c2 = (ju * 5 + 2) % wide_cols_u32;
            let c3 = (ju * 5 + 3) % wide_cols_u32;
            if j % 37 == 0 {
                // Mixed group with a non-leaf expression (tree_size > 1) and leaf args.
                Lookup::push(
                    Expr::main(c0),
                    vec![
                        Expr::main(c1) * Expr::main(c2)
                            + Expr::constant(Goldilocks::from_usize(j + 11)),
                        Expr::main(c3),
                    ],
                )
            } else if j % 53 == 0 {
                // Empty-argument lookup.
                Lookup::push(Expr::main(c0), vec![])
            } else {
                // Pure-leaf byte-style lookup (tag + 3 columns).
                Lookup::push(
                    Expr::constant(Goldilocks::ONE),
                    vec![
                        Expr::constant(Goldilocks::from_usize(j % 7)),
                        Expr::main(c0),
                        Expr::main(c1),
                        Expr::main(c2),
                    ],
                )
            }
        })
        .collect();
    let constraints: Vec<Expr<Goldilocks>> = (0..600u32)
        .map(|i| {
            let a = (i * 4) % wide_cols_u32;
            let b = (i * 4 + 1) % wide_cols_u32;
            let c = (i * 4 + 2) % wide_cols_u32;
            let d = (i * 4 + 3) % wide_cols_u32;
            if i % 60 == 0 {
                // Pure-leaf zero root to test leaf-root emission.
                Expr::main(a)
            } else {
                (Expr::main(a) + Expr::main(b) * Expr::constant(Goldilocks::from_u64(256)))
                    - (Expr::main(c) + Expr::main(d) * Expr::constant(Goldilocks::from_u64(65536)))
            }
        })
        .collect();

    let s2_width3 = stage2_width(lookup_count, group_size, 3);
    let mut graph = compile(
        &CircuitSpec {
            main_width: wide_cols,
            preprocessed_width: 2,
            stage2_width: s2_width3,
            num_publics: 12,
            constraints,
            ext_constraints: vec![],
            lookups,
        },
        &ext,
    )
    .unwrap();
    // Inject a duplicate root to cover multi-root accumulation under remat.
    if let Some(&first_root) = graph.zeros.first() {
        graph.zeros.push(first_root);
    }

    let baseline = encode_quotient_plan_with_target(&graph, group_size, 3, None);
    assert!(
        baseline.slot_count > 1_000,
        "expected unrematerialized Blake3-scale circuit to exceed 1,000 slots, got {}",
        baseline.slot_count
    );

    let remat = encode_quotient_plan_with_target(
        &graph,
        group_size,
        3,
        Some(DEFAULT_QUOTIENT_REMAT_TARGET),
    );
    assert!(
        remat.slot_count <= DEFAULT_QUOTIENT_REMAT_TARGET,
        "expected rematerialized Blake3-scale circuit to fit in <= {DEFAULT_QUOTIENT_REMAT_TARGET} slots, got {}",
        remat.slot_count
    );
    let cached = encode_quotient_plan_with_target(
        &graph,
        group_size,
        3,
        Some(DEFAULT_QUOTIENT_REMAT_TARGET),
    );
    assert!(
        Arc::ptr_eq(&remat, &cached),
        "expected identical graph+params to hit the quotient plan cache"
    );

    let mut rng = SmallRng::seed_from_u64(0x9e37_79b9_7f4a_7c15);
    let mut sample =
        |len: usize| -> Vec<Goldilocks> { (0..len).map(|_| rng.random::<Goldilocks>()).collect() };
    let prep_cur = sample(2);
    let prep_next = sample(2);
    let main_cur = sample(wide_cols);
    let main_next = sample(wide_cols);
    let stage2_cur = sample(s2_width3);
    let stage2_next = sample(s2_width3);
    let publics = sample(12);
    let sel = sample(4);
    let selectors = [sel[0], sel[1], sel[2], sel[3]];
    let groups = lookup_count.div_ceil(group_size);
    let total_constraints = graph.zeros.len() + groups * 3;
    let alpha = sample(3 * total_constraints);
    let delta = sample(3);

    let expected = eval_graph_direct_row::<ExtVal3>(
        &graph,
        group_size,
        3,
        &prep_cur,
        &prep_next,
        &main_cur,
        &main_next,
        &stage2_cur,
        &stage2_next,
        &publics,
        selectors,
        &alpha,
        &delta,
    );
    for target in [
        None,
        Some(DEFAULT_QUOTIENT_REMAT_TARGET),
        Some(64),
        Some(16),
    ] {
        let plan = encode_quotient_plan_with_target(&graph, group_size, 3, target);
        let got = simulate_quotient_plan_row::<ExtVal3>(
            &plan,
            group_size,
            3,
            &prep_cur,
            &prep_next,
            &main_cur,
            &main_next,
            &stage2_cur,
            &stage2_next,
            &publics,
            selectors,
            &alpha,
            &delta,
        );
        assert_eq!(
            got, expected,
            "rematerialized quotient plan mismatch for target={target:?}"
        );
    }

    // Verify lookup graph rematerialization and exact row-evaluation equivalence.
    let baseline_lookup = encode_lookup_nodes_with_target(&graph, None).unwrap();
    let remat_lookup =
        encode_lookup_nodes_with_target(&graph, Some(DEFAULT_QUOTIENT_REMAT_TARGET)).unwrap();
    assert!(
        remat_lookup.slot_count <= DEFAULT_QUOTIENT_REMAT_TARGET,
        "expected rematerialized lookup plan <= {DEFAULT_QUOTIENT_REMAT_TARGET} slots, got {}",
        remat_lookup.slot_count
    );
    assert!(
        remat_lookup.slot_count <= baseline_lookup.slot_count,
        "rematerialized lookup slots {} should not exceed baseline {}",
        remat_lookup.slot_count,
        baseline_lookup.slot_count
    );

    let eval_lookup_plan = |encoded: &EncodedLookupGraph| -> Vec<(Goldilocks, Vec<Goldilocks>)> {
        let mut values: Vec<Option<Goldilocks>> = vec![None; encoded.slot_count];
        let mut out: Vec<Option<(Goldilocks, Vec<Goldilocks>)>> = vec![None; lookup_count];
        let mut next_lookup = 0usize;
        for (i, n) in encoded.nodes.iter().enumerate() {
            let v = match n.op {
                0 => Goldilocks::from_u64(n.value),
                1 => match n.aux {
                    0 => prep_cur[n.a as usize],
                    1 => prep_next[n.a as usize],
                    2 => main_cur[n.a as usize],
                    3 => main_next[n.a as usize],
                    other => panic!("unexpected lookup Var aux {other}"),
                },
                6 => values[n.a as usize].unwrap() + values[n.b as usize].unwrap(),
                7 => values[n.a as usize].unwrap() - values[n.b as usize].unwrap(),
                8 => values[n.a as usize].unwrap() * values[n.b as usize].unwrap(),
                9 => -values[n.a as usize].unwrap(),
                other => panic!("unexpected lookup op {other}"),
            };
            values[n.out as usize] = Some(v);
            while next_lookup < encoded.lookups.len()
                && encoded.lookups[next_lookup].emit_after as usize == i
            {
                let l = encoded.lookups[next_lookup];
                next_lookup += 1;
                let mult = values[l.multiplicity as usize].unwrap();
                let start = l.arg_start as usize;
                let end = start + l.arg_count as usize;
                let args = encoded.args[start..end]
                    .iter()
                    .map(|&slot| values[slot as usize].unwrap())
                    .collect();
                out[l.output as usize] = Some((mult, args));
            }
        }
        assert_eq!(next_lookup, encoded.lookups.len());
        out.into_iter().map(Option::unwrap).collect()
    };
    assert_eq!(
        eval_lookup_plan(&remat_lookup),
        eval_lookup_plan(&baseline_lookup),
        "rematerialized lookup evaluation must match baseline bit-for-bit"
    );
}

#[test]
fn non_promotable_global_circuit_keeps_unbloated_baseline() {
    let ext = crate::system::extension_params::<GoldilocksBlake3V6Config>();
    let deep_count = 470usize;
    let wide_cols = 300usize;
    let wide_cols_u32 = u32::try_from(wide_cols).unwrap();
    let deep_terms: Vec<Expr<Goldilocks>> = (0..deep_count)
        .map(|k| {
            let x = Expr::main(u32::try_from(k).unwrap() % wide_cols_u32);
            let a = x.clone() + Expr::constant(Goldilocks::from_usize(1_000 + k));
            let b = x.clone() + Expr::constant(Goldilocks::from_usize(2_000 + k));
            let c = x.clone() + Expr::constant(Goldilocks::from_usize(3_000 + k));
            let d = x + Expr::constant(Goldilocks::from_usize(4_000 + k));
            (a * b) + (c * d)
        })
        .collect();
    let mut sum_tree = deep_terms.clone();
    while sum_tree.len() > 1 {
        let mut next = Vec::with_capacity(sum_tree.len().div_ceil(2));
        let mut iter = sum_tree.into_iter();
        while let Some(a) = iter.next() {
            next.push(match iter.next() {
                Some(b) => a + b,
                None => a,
            });
        }
        sum_tree = next;
    }
    let mut constraints = Vec::with_capacity(deep_count + 1);
    constraints.push(sum_tree.pop().unwrap());
    for (k, term) in deep_terms.into_iter().enumerate() {
        constraints.push(term + Expr::main(u32::try_from(k + 1).unwrap() % wide_cols_u32));
    }
    let graph = compile(
        &CircuitSpec {
            main_width: wide_cols,
            preprocessed_width: 0,
            stage2_width: stage2_width(0, 1, 3),
            num_publics: 12,
            constraints,
            ext_constraints: vec![],
            lookups: vec![],
        },
        &ext,
    )
    .unwrap();
    let baseline = encode_quotient_plan_with_target(&graph, 1, 3, None);
    let gated = encode_quotient_plan_with_target(&graph, 1, 3, Some(DEFAULT_QUOTIENT_REMAT_TARGET));
    assert!(
        baseline.slot_count > QUOTIENT_SMEM_SLOT_CEILING,
        "expected > {QUOTIENT_SMEM_SLOT_CEILING} irreducible slots, got {}",
        baseline.slot_count
    );
    assert_eq!(
        gated.slot_count, baseline.slot_count,
        "non-promotable global circuit must not swap to a bloated global remat plan"
    );
    assert_eq!(
        gated.nodes.len(),
        baseline.nodes.len(),
        "non-promotable global circuit must preserve baseline node count"
    );
}

#[test]
#[ignore = "requires a CUDA GPU; compares Ext3 streaming/global quotient values and LDEs with CPU"]
fn mixed_quotient_ext3_matches_cpu() {
    let device = configured_device();
    let gpu = CudaDft::without_auxiliary_devices(device);
    let cpu = Radix2DitParallel::<Goldilocks>::default();
    let ext = crate::system::extension_params::<GoldilocksBlake3V6Config>();
    let n = 64usize;
    let log_blowup = 2usize;

    // 1. Streaming shared-memory circuits across group sizes, empty args, shared early args,
    //    and open-group state slots (`state_slot != QUOTIENT_NO_SLOT`).
    for (lookup_count, group_size) in [(0, 1), (1, 1), (3, 2), (5, 5), (9, 8), (17, 8)] {
        let s2_width = stage2_width(lookup_count, group_size, 3);
        let shared = Expr::main(0) * Expr::main(1) + Expr::preprocessed(0);
        let spec = CircuitSpec {
            main_width: 4,
            preprocessed_width: 2,
            stage2_width: s2_width,
            num_publics: 12,
            constraints: (0u32..24)
                .map(|i| {
                    let iu = i as usize;
                    (Expr::main(i % 4) + Expr::constant(Goldilocks::from_usize(iu + 7)))
                        * (Expr::main_next((i + 1) % 4) - Expr::preprocessed(i % 2))
                        + Expr::IsFirstRow * shared.clone()
                        + Expr::IsLastRow * Expr::main_next(2)
                        + Expr::IsTransition * Expr::public(6)
                })
                .collect(),
            ext_constraints: vec![
                ExtExpr::stage2(0, 3, RowOffset::Next) - ExtExpr::stage2(0, 3, RowOffset::Current),
            ],
            lookups: (0..u32::try_from(lookup_count).unwrap())
                .map(|i| {
                    let iu = i as usize;
                    if i % 4 == 0 {
                        Lookup::push(shared.clone(), vec![])
                    } else {
                        Lookup::push(
                            Expr::preprocessed(0) - Expr::constant(Goldilocks::from_usize(iu + 1)),
                            (0u32..5)
                                .map(|k| {
                                    let ku = k as usize;
                                    (Expr::main((i + k) % 4)
                                        + Expr::constant(Goldilocks::from_usize(iu * 11 + ku + 1)))
                                        * (Expr::main_next((i + k + 1) % 4)
                                            + Expr::preprocessed_next(k % 2))
                                })
                                .collect(),
                        )
                    }
                })
                .collect(),
        };
        let graph = compile(&spec, &ext).unwrap();
        let constraint_count =
            graph.zeros.len() + logup_constraint_count(lookup_count, group_size, 3);
        let circuit = Circuit {
            graph,
            main_width: 4,
            preprocessed: None,
            preprocessed_width: 2,
            preprocessed_height: n,
            num_lookups: lookup_count,
            stage_2_width: s2_width,
            num_publics: 12,
            lookup_group_size: group_size,
            constraint_count,
            max_constraint_degree: 5,
        };
        check_quotient_ext3(&gpu, &cpu, &circuit, n, log_blowup, &[1, 4]);
    }

    // 2. Wide-column circuit (>450 baseline live Var slots) rematerialized into shared memory.
    let wide_cols_u32 = 460u32;
    let wide_cols = wide_cols_u32 as usize;
    let s2_width = stage2_width(2, 2, 3);
    let mut terms: Vec<Expr<Goldilocks>> = (0..wide_cols_u32)
        .map(|c| Expr::main(c) * Expr::main((c + 1) % wide_cols_u32))
        .collect();
    while terms.len() > 1 {
        let mut next = Vec::with_capacity(terms.len().div_ceil(2));
        let mut iter = terms.into_iter();
        while let Some(a) = iter.next() {
            next.push(match iter.next() {
                Some(b) => a + b,
                None => a,
            });
        }
        terms = next;
    }
    let sum_expr = terms.pop().unwrap();
    let global_spec = CircuitSpec {
        main_width: wide_cols,
        preprocessed_width: 0,
        stage2_width: s2_width,
        num_publics: 12,
        constraints: (0..wide_cols_u32)
            .map(|c| {
                Expr::main(c) * Expr::main((c + 13) % wide_cols_u32)
                    - Expr::main((c + 29) % wide_cols_u32)
            })
            .chain(core::iter::once(sum_expr))
            .collect(),
        ext_constraints: vec![],
        lookups: vec![
            Lookup::push(Expr::main(0), vec![Expr::main(1), Expr::main(2)]),
            Lookup::push(
                Expr::main(wide_cols_u32 - 1),
                vec![Expr::main(3), Expr::main(4)],
            ),
        ],
    };
    let global_graph = compile(&global_spec, &ext).unwrap();
    let baseline_wide_plan = encode_quotient_plan_with_target(&global_graph, 2, 3, None);
    assert!(
        baseline_wide_plan.slot_count >= wide_cols,
        "expected >= {wide_cols} baseline live slots before rematerialization, got {}",
        baseline_wide_plan.slot_count
    );
    let remat_wide_plan =
        encode_quotient_plan_with_target(&global_graph, 2, 3, Some(DEFAULT_QUOTIENT_REMAT_TARGET));
    assert!(
        remat_wide_plan.slot_count <= DEFAULT_QUOTIENT_REMAT_TARGET,
        "expected rematerialization to drop wide-column circuit below {DEFAULT_QUOTIENT_REMAT_TARGET} slots, got {}",
        remat_wide_plan.slot_count
    );
    let global_constraints = global_graph.zeros.len() + logup_constraint_count(2, 2, 3);
    let global_circuit = Circuit {
        graph: global_graph,
        main_width: wide_cols,
        preprocessed: None,
        preprocessed_width: 0,
        preprocessed_height: n,
        num_lookups: 2,
        stage_2_width: s2_width,
        num_publics: 12,
        lookup_group_size: 2,
        constraint_count: global_constraints,
        max_constraint_degree: 3,
    };
    check_quotient_ext3(&gpu, &cpu, &global_circuit, n, log_blowup, &[2]);

    // 3. Genuine >450 live non-rematerializable arithmetic temporaries exercising
    //    the global-memory scratch path even with rematerialization enabled.
    let deep_count = 460usize;
    let deep_terms: Vec<Expr<Goldilocks>> = (0..deep_count)
        .map(|k| {
            let x = Expr::main(u32::try_from(k % 4).unwrap());
            let a = x.clone() + Expr::constant(Goldilocks::from_usize(1_000 + k));
            let b = x.clone() + Expr::constant(Goldilocks::from_usize(2_000 + k));
            let c = x.clone() + Expr::constant(Goldilocks::from_usize(3_000 + k));
            let d = x + Expr::constant(Goldilocks::from_usize(4_000 + k));
            // Tree size = 15 (> max remat tree size 7), degree = 2.
            (a * b) + (c * d)
        })
        .collect();
    let mut sum_tree = deep_terms.clone();
    while sum_tree.len() > 1 {
        let mut next = Vec::with_capacity(sum_tree.len().div_ceil(2));
        let mut iter = sum_tree.into_iter();
        while let Some(a) = iter.next() {
            next.push(match iter.next() {
                Some(b) => a + b,
                None => a,
            });
        }
        sum_tree = next;
    }
    let deep_sum = sum_tree.pop().unwrap();
    let mut deep_constraints = Vec::with_capacity(deep_count + 1);
    deep_constraints.push(deep_sum);
    for (k, term) in deep_terms.into_iter().enumerate() {
        deep_constraints.push(term + Expr::main(u32::try_from((k + 1) % 4).unwrap()));
    }
    let non_leaf_global_spec = CircuitSpec {
        main_width: 4,
        preprocessed_width: 0,
        stage2_width: s2_width,
        num_publics: 12,
        constraints: deep_constraints,
        ext_constraints: vec![],
        lookups: vec![
            Lookup::push(Expr::main(0), vec![Expr::main(1)]),
            Lookup::push(Expr::main(2), vec![Expr::main(3)]),
        ],
    };
    let non_leaf_global_graph = compile(&non_leaf_global_spec, &ext).unwrap();
    let non_leaf_plan = encode_quotient_plan(&non_leaf_global_graph, 2, 3);
    assert!(
        non_leaf_plan.slot_count >= deep_count,
        "expected >= {deep_count} live non-remat slots to exercise global scratch, got {}",
        non_leaf_plan.slot_count
    );
    let non_leaf_constraints = non_leaf_global_graph.zeros.len() + logup_constraint_count(2, 2, 3);
    let non_leaf_circuit = Circuit {
        graph: non_leaf_global_graph,
        main_width: 4,
        preprocessed: None,
        preprocessed_width: 0,
        preprocessed_height: n,
        num_lookups: 2,
        stage_2_width: s2_width,
        num_publics: 12,
        lookup_group_size: 2,
        constraint_count: non_leaf_constraints,
        max_constraint_degree: 3,
    };
    check_quotient_ext3(&gpu, &cpu, &non_leaf_circuit, n, log_blowup, &[2]);
}

fn check_quotient_ext3(
    gpu: &CudaDft,
    cpu: &Radix2DitParallel<Goldilocks>,
    circuit: &Circuit<Goldilocks>,
    n: usize,
    log_blowup: usize,
    quotient_degrees: &[usize],
) {
    let device = gpu.device_id;
    let trace = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, n.ilog2() as usize).unwrap();
    let lookup_count = circuit.num_lookups;
    let group_size = circuit.lookup_group_size;
    let constraint_count = circuit.constraint_count();
    let matrices: Vec<_> = [
        circuit.preprocessed_width.max(1),
        circuit.main_width.max(1),
        circuit.stage_2_width,
    ]
    .into_iter()
    .enumerate()
    .map(|(source, width)| {
        let trace = RowMajorMatrix::new(
            (0..n)
                .flat_map(|row| {
                    (0..width).map(move |column| {
                        Goldilocks::from_usize(
                            (row * row + row * 19 + column * 29 + source * 43 + 13) % 1009,
                        )
                    })
                })
                .collect(),
            width,
        );
        cpu.coset_lde_batch(trace, log_blowup, Goldilocks::GENERATOR)
            .bit_reverse_rows()
            .to_row_major_matrix()
    })
    .collect();
    let resident: Vec<_> = matrices
        .iter()
        .map(|matrix| CudaLde::from_row_major_matrix(device, matrix))
        .collect();
    let mut rng = SmallRng::seed_from_u64(0x6578743371756f74);
    let publics: [Goldilocks; 12] = core::array::from_fn(|_| rng.random::<Goldilocks>());
    let alpha = ExtVal3::from_basis_coefficients_slice(&[
        rng.random::<Goldilocks>(),
        rng.random::<Goldilocks>(),
        rng.random::<Goldilocks>(),
    ])
    .unwrap();
    let powers: Vec<_> = alpha.powers().take(constraint_count).collect();
    let alpha_flat: Vec<_> = (0..3)
        .flat_map(|coordinate| {
            powers
                .iter()
                .rev()
                .map(move |power| power.as_basis_coefficients_slice()[coordinate])
        })
        .collect();
    let normalization = (Goldilocks::from_usize(n) * trace.subgroup_generator()).inverse();
    let delta = [
        (publics[9] - publics[6]) * normalization,
        (publics[10] - publics[7]) * normalization,
        (publics[11] - publics[8]) * normalization,
    ];
    for &quotient_degree in quotient_degrees {
        let quotient_size = n * quotient_degree;
        let quotient =
            TwoAdicMultiplicativeCoset::new(Goldilocks::GENERATOR, quotient_size.ilog2() as usize)
                .unwrap();
        let selectors = CudaCosetSelectors {
            coset_shift: quotient.shift(),
            coset_generator: quotient.subgroup_generator(),
            trace_last: trace.subgroup_generator().inverse(),
            vanishing_start: quotient.shift().exp_u64(n as u64),
            vanishing_step: Goldilocks::two_adic_generator(quotient_degree.ilog2() as usize),
        };
        let evaluations = |index: usize| {
            matrices[index]
                .split_rows(quotient_size)
                .0
                .as_cow()
                .bit_reverse_rows()
        };
        let expected_values = crate::prover::quotient_values::<GoldilocksBlake3V6Config>(
            circuit,
            &publics,
            CosetDomain::new(trace),
            CosetDomain::new(quotient),
            &(circuit.preprocessed_width != 0).then(|| evaluations(0)),
            &evaluations(1),
            &evaluations(2),
            None,
            alpha,
            constraint_count,
        );
        let expected_values = RowMajorMatrix::new(
            expected_values
                .iter()
                .flat_map(|value| value.as_basis_coefficients_slice().iter().copied())
                .collect(),
            3,
        );
        let actual_values = quotient_values_resident(
            &circuit.graph,
            (circuit.preprocessed_width != 0).then_some(&resident[0]),
            &resident[1],
            &resident[2],
            &publics,
            selectors,
            &alpha_flat,
            &delta,
            Goldilocks::ZERO,
            3,
            quotient_size,
            quotient_degree,
            group_size,
        );
        assert_matrix_eq(
            &actual_values,
            &expected_values,
            &format!(
                "ext3 quotient values: lookups={lookup_count}, group={group_size}, degree={quotient_degree}"
            ),
        );
        let coefficients = cpu.coset_idft_batch(expected_values, quotient.shift());
        let width = 3 * quotient_degree;
        let mut sliced =
            RowMajorMatrix::new(Goldilocks::zero_vec((n << log_blowup) * width), width);
        for row in 0..n {
            for chunk in 0..quotient_degree {
                for coordinate in 0..3 {
                    sliced.values[row * width + 3 * chunk + coordinate] =
                        coefficients.values[(chunk * n + row) * 3 + coordinate];
                }
            }
        }
        let expected = cpu
            .coset_dft_batch(sliced, Goldilocks::GENERATOR)
            .bit_reverse_rows()
            .to_row_major_matrix();
        for host_mask in [0usize, 1, 2, 4, 7] {
            let source = |index: usize| {
                if host_mask & (1usize << index) == 0 {
                    mmcs::CudaMatrixSource::Resident(&resident[index])
                } else {
                    mmcs::CudaMatrixSource::Host(&matrices[index])
                }
            };
            let actual = quotient_lde_mixed(
                gpu,
                &circuit.graph,
                (circuit.preprocessed_width != 0).then(|| source(0)),
                source(1),
                source(2),
                &publics,
                selectors,
                &alpha_flat,
                &delta,
                Goldilocks::ZERO,
                3,
                quotient_size,
                quotient_degree,
                group_size,
                quotient_degree,
                log_blowup,
            )
            .to_row_major_matrix();
            assert_matrix_eq(
                &actual,
                &expected,
                &format!(
                    "ext3 quotient LDE: lookups={lookup_count}, group={group_size}, degree={quotient_degree}, host_mask={host_mask}"
                ),
            );
        }
    }
}

#[test]
#[ignore = "requires a CUDA GPU; compares deferred batched quotient NTT pipeline against direct quotient_lde_mixed"]
fn deferred_batched_quotient_matches_direct_for_ext2_and_ext3() {
    let device = configured_device();
    let gpu = CudaDft::without_auxiliary_devices(device);
    let cpu = Radix2DitParallel::<Goldilocks>::default();
    let n = 1usize << 8;
    let log_blowup = 2usize;
    let quotient_degree = 2usize;
    let quotient_size = n * quotient_degree;
    let lde_height = n << log_blowup;
    let trace = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, n.ilog2() as usize).unwrap();
    let quotient =
        TwoAdicMultiplicativeCoset::new(Goldilocks::GENERATOR, quotient_size.ilog2() as usize)
            .unwrap();
    let selectors = CudaCosetSelectors {
        coset_shift: quotient.shift(),
        coset_generator: quotient.subgroup_generator(),
        trace_last: trace.subgroup_generator().inverse(),
        vanishing_start: quotient.shift().exp_u64(n as u64),
        vanishing_step: Goldilocks::two_adic_generator(quotient_degree.ilog2() as usize),
    };

    for ext_degree in [2usize, 3] {
        let ext = if ext_degree == 2 {
            crate::system::extension_params::<GoldilocksBlake3Config>()
        } else {
            crate::system::extension_params::<GoldilocksBlake3V6Config>()
        };
        let ext_w = match ext.modulus {
            crate::traits::ExtensionModulus::Binomial { w } => w,
            _ => Goldilocks::ZERO,
        };
        let specs = [(0usize, 1usize, 0usize), (3, 2, 0), (5, 2, 5), (7, 4, 2)];
        let mut expected_mats = Vec::with_capacity(specs.len());
        let mut deferred_ldes = Vec::with_capacity(specs.len());
        let mut rng = SmallRng::seed_from_u64(0x62617463685f7100 ^ ext_degree as u64);

        for (item_idx, &(lookup_count, group_size, host_mask)) in specs.iter().enumerate() {
            let ext_degree_u32 = u32::try_from(ext_degree).unwrap();
            let s2_width = stage2_width(lookup_count, group_size, ext_degree);
            let spec = CircuitSpec {
                main_width: 3,
                preprocessed_width: 2,
                stage2_width: s2_width,
                num_publics: 4 * ext_degree,
                constraints: vec![
                    Expr::IsFirstRow * Expr::main(0) + Expr::IsLastRow * Expr::main_next(1),
                    Expr::IsTransition * (Expr::preprocessed_next(0) - Expr::main_next(0)),
                    -(Expr::main(0) * Expr::main(1))
                        + Expr::public(2 * ext_degree_u32)
                        + Expr::constant(Goldilocks::from_usize(17 + item_idx)),
                ],
                ext_constraints: vec![
                    ExtExpr::stage2(0, ext_degree_u32, RowOffset::Next)
                        - ExtExpr::stage2(0, ext_degree_u32, RowOffset::Current),
                ],
                lookups: (0..lookup_count)
                    .map(|idx| {
                        Lookup::push(
                            Expr::preprocessed(0) - Expr::constant(Goldilocks::from_usize(idx)),
                            vec![Expr::main(0), Expr::main_next(1), Expr::preprocessed(1)],
                        )
                    })
                    .collect(),
            };
            let graph = compile(&spec, &ext).unwrap();
            let constraint_count =
                graph.zeros.len() + logup_constraint_count(lookup_count, group_size, ext_degree);
            let matrices: Vec<_> = [2usize, 3, s2_width]
                .into_iter()
                .enumerate()
                .map(|(src, width)| {
                    let mat = RowMajorMatrix::new(
                        (0..n)
                            .flat_map(|row| {
                                (0..width).map(move |col| {
                                    Goldilocks::from_usize(
                                        (row * 17 + col * 31 + src * 47 + item_idx * 11 + 5) % 1009,
                                    )
                                })
                            })
                            .collect(),
                        width,
                    );
                    cpu.coset_lde_batch(mat, log_blowup, Goldilocks::GENERATOR)
                        .bit_reverse_rows()
                        .to_row_major_matrix()
                })
                .collect();
            let resident: Vec<_> = matrices
                .iter()
                .map(|m| CudaLde::from_row_major_matrix(device, m))
                .collect();
            let publics: Vec<Goldilocks> = (0..4 * ext_degree)
                .map(|_| rng.random::<Goldilocks>())
                .collect();
            let alpha_flat: Vec<Goldilocks> = (0..ext_degree * constraint_count)
                .map(|_| rng.random::<Goldilocks>())
                .collect();
            let normalization = (Goldilocks::from_usize(n) * trace.subgroup_generator()).inverse();
            let delta: Vec<Goldilocks> = (0..ext_degree)
                .map(|c| {
                    (publics[3 * ext_degree + c] - publics[2 * ext_degree + c]) * normalization
                })
                .collect();
            let source = |idx: usize| {
                if host_mask & (1usize << idx) == 0 {
                    mmcs::CudaMatrixSource::Resident(&resident[idx])
                } else {
                    mmcs::CudaMatrixSource::Host(&matrices[idx])
                }
            };
            let direct = quotient_lde_mixed(
                &gpu,
                &graph,
                Some(source(0)),
                source(1),
                source(2),
                &publics,
                selectors,
                &alpha_flat,
                &delta,
                ext_w,
                ext_degree,
                quotient_size,
                quotient_degree,
                group_size,
                quotient_degree,
                log_blowup,
            )
            .to_row_major_matrix();
            expected_mats.push(direct);

            let eval_only = quotient_eval_mixed(
                &gpu,
                &graph,
                Some(source(0)),
                source(1),
                source(2),
                &publics,
                selectors,
                &alpha_flat,
                &delta,
                ext_w,
                ext_degree,
                quotient_size,
                quotient_degree,
                group_size,
                quotient_degree,
                log_blowup,
            );
            deferred_ldes.push(eval_only);
        }

        let lde_refs: Vec<&CudaLde> = deferred_ldes.iter().collect();
        let q_sizes = vec![quotient_size; specs.len()];
        let q_degrees = vec![quotient_degree; specs.len()];
        gpu.quotient_forward_batch(&lde_refs, quotient_size, ext_degree, 512usize << 20);
        quotient_gather_slices_batch(
            &gpu, &lde_refs, &q_sizes, &q_degrees, ext_degree, log_blowup,
        );
        // Exercise multi-sub-batch forward NTT as well as single batch by capping
        // temp bytes at 10 columns worth of scratch.
        gpu.forward_in_place_batch(&lde_refs, lde_height, lde_height * 8 * 10);

        for (idx, (actual, expected)) in deferred_ldes.iter().zip(&expected_mats).enumerate() {
            assert_matrix_eq(
                &actual.to_row_major_matrix(),
                expected,
                &format!("deferred batched quotient mismatch idx={idx} ext_degree={ext_degree}"),
            );
        }
    }
}

#[test]
#[ignore = "requires a CUDA GPU; compares batched resident quotient eval (packed nodes + shared selectors) against direct quotient_lde_mixed"]
fn quotient_eval_batch_resident_matches_direct_for_ext2_and_ext3() {
    let device = configured_device();
    let gpu = CudaDft::without_auxiliary_devices(device);
    let cpu = Radix2DitParallel::<Goldilocks>::default();
    let n = 1usize << 8;
    let log_blowup = 2usize;
    let quotient_degree = 2usize;
    let quotient_size = n * quotient_degree;
    let lde_height = n << log_blowup;
    let trace = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, n.ilog2() as usize).unwrap();
    let quotient =
        TwoAdicMultiplicativeCoset::new(Goldilocks::GENERATOR, quotient_size.ilog2() as usize)
            .unwrap();
    let selectors = CudaCosetSelectors {
        coset_shift: quotient.shift(),
        coset_generator: quotient.subgroup_generator(),
        trace_last: trace.subgroup_generator().inverse(),
        vanishing_start: quotient.shift().exp_u64(n as u64),
        vanishing_step: Goldilocks::two_adic_generator(quotient_degree.ilog2() as usize),
    };
    let p = Goldilocks::ORDER_U64;
    let extreme_words = [
        0u64,
        1,
        p - 1,
        p - 7,
        (1u64 << 32) - 1,
        1u64 << 32,
        p - (1u64 << 32),
        0x7fff_ffff_0000_0001u64,
    ];

    for ext_degree in [2usize, 3] {
        let ext = if ext_degree == 2 {
            crate::system::extension_params::<GoldilocksBlake3Config>()
        } else {
            crate::system::extension_params::<GoldilocksBlake3V6Config>()
        };
        let ext_w = match ext.modulus {
            crate::traits::ExtensionModulus::Binomial { w } => w,
            _ => Goldilocks::ZERO,
        };
        let ext_degree_u32 = u32::try_from(ext_degree).unwrap();
        let mut rng = SmallRng::seed_from_u64(0x715f_ba7c_0000_0000 ^ ext_degree as u64);

        // 5 circuits exercising: (0) no prep & no lookups, (1) grouped lookups + prep,
        // (2) deep prev_v arithmetic chain + repeated constants + extreme Goldilocks values,
        // (3) 7 lookups group 4 + ext constraints, (4) lookup-only zero-root circuit.
        let specs = [
            (0usize, 1usize, false, false),
            (3, 2, true, false),
            (5, 2, true, true),
            (7, 4, true, false),
            (2, 2, true, false),
        ];

        struct PreparedItem {
            graph: ConstraintGraph<Goldilocks>,
            prep: Option<CudaLde>,
            main: CudaLde,
            stage2: CudaLde,
            publics: Vec<Goldilocks>,
            alpha_flat: Vec<Goldilocks>,
            delta: Vec<Goldilocks>,
            group_size: usize,
            expected: RowMajorMatrix<Goldilocks>,
        }

        let mut prepared = Vec::with_capacity(specs.len());
        for (item_idx, &(lookup_count, group_size, has_prep, use_extremes)) in
            specs.iter().enumerate()
        {
            let s2_width = stage2_width(lookup_count, group_size, ext_degree);
            let prep_width = if has_prep { 2 } else { 0 };
            let c17 = Expr::constant(Goldilocks::from_u64(17));
            let c99 = Expr::constant(Goldilocks::from_u64(p - 1));
            let deep_chain = (((Expr::main(0) + c17.clone()) * (Expr::main(1) - c99.clone())
                + Expr::main(2) * c17.clone())
                - c99)
                * (Expr::main_next(0) + Expr::main_next(1) + c17);
            let constraints = if item_idx == 4 {
                Vec::new()
            } else if item_idx == 2 {
                vec![
                    deep_chain,
                    Expr::IsFirstRow * Expr::main(0) + Expr::IsLastRow * Expr::main_next(2),
                    Expr::main(2) - Expr::constant(Goldilocks::from_u64(p - 7)),
                ]
            } else {
                let mut cs = vec![
                    Expr::IsFirstRow * Expr::main(0) + Expr::IsLastRow * Expr::main_next(1),
                    -(Expr::main(0) * Expr::main(1))
                        + Expr::public(2 * ext_degree_u32)
                        + Expr::constant(Goldilocks::from_usize(17 + item_idx)),
                ];
                if has_prep {
                    cs.push(Expr::IsTransition * (Expr::preprocessed_next(0) - Expr::main_next(0)));
                }
                cs
            };
            let ext_constraints = if item_idx == 4 {
                Vec::new()
            } else {
                vec![
                    ExtExpr::stage2(0, ext_degree_u32, RowOffset::Next)
                        - ExtExpr::stage2(0, ext_degree_u32, RowOffset::Current),
                ]
            };
            let lookups = (0..lookup_count)
                .map(|idx| {
                    let mult = if has_prep {
                        Expr::preprocessed(0) - Expr::constant(Goldilocks::from_usize(idx))
                    } else {
                        Expr::main(0) - Expr::constant(Goldilocks::from_usize(idx))
                    };
                    let third = if has_prep {
                        Expr::preprocessed(1)
                    } else {
                        Expr::main(2)
                    };
                    Lookup::push(mult, vec![Expr::main(0), Expr::main_next(1), third])
                })
                .collect();
            let spec = CircuitSpec {
                main_width: 3,
                preprocessed_width: prep_width,
                stage2_width: s2_width,
                num_publics: 4 * ext_degree,
                constraints,
                ext_constraints,
                lookups,
            };
            let graph = compile(&spec, &ext).unwrap();
            let constraint_count =
                graph.zeros.len() + logup_constraint_count(lookup_count, group_size, ext_degree);
            let make_lde = |src: usize, width: usize| {
                let mat = RowMajorMatrix::new(
                    (0..n)
                        .flat_map(|row| {
                            (0..width).map(move |col| {
                                if use_extremes {
                                    Goldilocks::from_u64(
                                        extreme_words
                                            [(row * 7 + col * 3 + src * 5) % extreme_words.len()],
                                    )
                                } else {
                                    Goldilocks::from_usize(
                                        (row * 17 + col * 31 + src * 47 + item_idx * 11 + 5) % 1009,
                                    )
                                }
                            })
                        })
                        .collect(),
                    width,
                );
                let lde_mat = cpu
                    .coset_lde_batch(mat, log_blowup, Goldilocks::GENERATOR)
                    .bit_reverse_rows()
                    .to_row_major_matrix();
                CudaLde::from_row_major_matrix(device, &lde_mat)
            };
            let prep = has_prep.then(|| make_lde(0, prep_width));
            let main = make_lde(1, 3);
            let stage2 = make_lde(2, s2_width);
            let publics: Vec<Goldilocks> = (0..4 * ext_degree)
                .map(|_| rng.random::<Goldilocks>())
                .collect();
            let alpha_flat: Vec<Goldilocks> = (0..ext_degree * constraint_count)
                .map(|_| rng.random::<Goldilocks>())
                .collect();
            let normalization = (Goldilocks::from_usize(n) * trace.subgroup_generator()).inverse();
            let delta: Vec<Goldilocks> = (0..ext_degree)
                .map(|c| {
                    (publics[3 * ext_degree + c] - publics[2 * ext_degree + c]) * normalization
                })
                .collect();
            let expected = quotient_lde_mixed(
                &gpu,
                &graph,
                prep.as_ref().map(mmcs::CudaMatrixSource::Resident),
                mmcs::CudaMatrixSource::Resident(&main),
                mmcs::CudaMatrixSource::Resident(&stage2),
                &publics,
                selectors,
                &alpha_flat,
                &delta,
                ext_w,
                ext_degree,
                quotient_size,
                quotient_degree,
                group_size,
                quotient_degree,
                log_blowup,
            )
            .to_row_major_matrix();
            prepared.push(PreparedItem {
                graph,
                prep,
                main,
                stage2,
                publics,
                alpha_flat,
                delta,
                group_size,
                expected,
            });
        }

        let batch_items: Vec<CudaQuotientEvalItem<'_>> = prepared
            .iter()
            .map(|item| CudaQuotientEvalItem {
                graph: &item.graph,
                preprocessed: item.prep.as_ref(),
                main: &item.main,
                stage2: &item.stage2,
                publics: &item.publics,
                alpha: &item.alpha_flat,
                delta: &item.delta,
                group_size: item.group_size,
                quotient_degree,
            })
            .collect();
        let batched_ldes = quotient_eval_batch_resident(
            &gpu,
            &batch_items,
            selectors,
            ext_w,
            ext_degree,
            quotient_size,
            quotient_degree,
            log_blowup,
        );
        let lde_refs: Vec<&CudaLde> = batched_ldes.iter().collect();
        let q_sizes = vec![quotient_size; prepared.len()];
        let q_degrees = vec![quotient_degree; prepared.len()];
        gpu.quotient_forward_batch(&lde_refs, quotient_size, ext_degree, 1usize << 30);
        quotient_gather_slices_batch(
            &gpu, &lde_refs, &q_sizes, &q_degrees, ext_degree, log_blowup,
        );
        gpu.forward_in_place_batch(&lde_refs, lde_height, 1usize << 30);

        for (idx, (actual, item)) in batched_ldes.iter().zip(&prepared).enumerate() {
            assert_matrix_eq(
                &actual.to_row_major_matrix(),
                &item.expected,
                &format!(
                    "batched resident quotient eval mismatch idx={idx} ext_degree={ext_degree}"
                ),
            );
        }
    }
}

#[test]
#[ignore = "requires a CUDA GPU; verifies register-only, inline-const, prev2, coalesced bit-rev selectors, duplicate-root, and Acc160 carry parity against CPU"]
fn quotient_packed_v2_optimizations_match_cpu_for_ext2_and_ext3() {
    let device = configured_device();
    let cpu = Radix2DitParallel::<Goldilocks>::default();
    let log_blowup = 2usize;
    let quotient_degree = 2usize;
    let p = Goldilocks::ORDER_U64;
    let extreme_words = [
        0u64,
        1,
        p - 1,
        p - 2,
        p - 7,
        (1u64 << 32) - 1,
        1u64 << 32,
        p - (1u64 << 32),
        0x7fff_ffff_0000_0001u64,
    ];

    // Cover both quotient_size = 16 (< 32 fallback) and quotient_size = 128
    // (>= 32 coalesced bit-reversed selector initialization).
    for n in [8usize, 64] {
        let quotient_size = n * quotient_degree;
        let trace = TwoAdicMultiplicativeCoset::new(Goldilocks::ONE, n.ilog2() as usize).unwrap();
        let quotient =
            TwoAdicMultiplicativeCoset::new(Goldilocks::GENERATOR, quotient_size.ilog2() as usize)
                .unwrap();
        let selectors = CudaCosetSelectors {
            coset_shift: quotient.shift(),
            coset_generator: quotient.subgroup_generator(),
            trace_last: trace.subgroup_generator().inverse(),
            vanishing_start: quotient.shift().exp_u64(n as u64),
            vanishing_step: Goldilocks::two_adic_generator(quotient_degree.ilog2() as usize),
        };

        for ext_degree in [2usize, 3] {
            let ext = if ext_degree == 2 {
                crate::system::extension_params::<GoldilocksBlake3Config>()
            } else {
                crate::system::extension_params::<GoldilocksBlake3V6Config>()
            };
            let ext_w = match ext.modulus {
                crate::traits::ExtensionModulus::Binomial { w } => w,
                _ => Goldilocks::ZERO,
            };
            let ext_degree_u32 = u32::try_from(ext_degree).unwrap();

            // Case 0: small register-only (HasMem=false) circuit with heavy inline Const
            // folding (Add/Sub/Mul/Neg + Const-Const fold) and prev1/prev2 trees.
            let c1 = Expr::constant(Goldilocks::from_u64(p - 1));
            let c2 = Expr::constant(Goldilocks::from_u64(0x1234_5678_9abc_def0));
            let c3 = Expr::constant(Goldilocks::from_u64(42));
            let reg_only_spec = CircuitSpec {
                main_width: 3,
                preprocessed_width: 0,
                stage2_width: stage2_width(0, 1, ext_degree),
                num_publics: 4 * ext_degree,
                constraints: vec![
                    (Expr::main(0) + c1.clone()) * (c2.clone() - Expr::main(1)),
                    (Expr::main(0) - Expr::main(1)) * (Expr::main(2) + Expr::main_next(0)),
                    -(Expr::main(2) * c3.clone()) + (c1.clone() + c2) * Expr::main_next(1),
                    Expr::IsFirstRow * (Expr::main(0) - c3)
                        + Expr::IsLastRow * (Expr::main_next(2) + c1)
                        + Expr::IsTransition * (Expr::main_next(0) - Expr::main(1)),
                ],
                ext_constraints: vec![],
                lookups: vec![],
            };

            // Case 1: duplicate root nodes (tests host root_alpha merging) + grouped lookups.
            let dup_a = Expr::main(0) * Expr::main(1) - Expr::constant(Goldilocks::from_u64(19));
            let dup_b = Expr::IsTransition * (Expr::main_next(0) - Expr::preprocessed(0));
            let dup_s2_width = stage2_width(3, 2, ext_degree);
            let dup_spec = CircuitSpec {
                main_width: 3,
                preprocessed_width: 2,
                stage2_width: dup_s2_width,
                num_publics: 4 * ext_degree,
                constraints: vec![dup_a.clone(), dup_b.clone(), dup_a.clone(), dup_b, dup_a],
                ext_constraints: vec![
                    ExtExpr::stage2(0, ext_degree_u32, RowOffset::Next)
                        - ExtExpr::stage2(0, ext_degree_u32, RowOffset::Current),
                ],
                lookups: (0u32..3)
                    .map(|i| {
                        Lookup::push(
                            Expr::preprocessed(i % 2) + Expr::constant(Goldilocks::from_u32(i + 3)),
                            vec![Expr::main(0), Expr::main_next(1), Expr::main(2)],
                        )
                    })
                    .collect(),
            };

            // Case 2: 160-bit Acc160 multi-carry stress + mixed reg/SMEM (slot_count > 16)
            // + multi-group lookups with state slots + extreme Goldilocks witness values.
            let wide_width = 12usize;
            let wide_lookups = 7usize;
            let wide_group = 3usize;
            let wide_s2_width = stage2_width(wide_lookups, wide_group, ext_degree);
            let mut wide_terms = Vec::with_capacity(24);
            for k in 0u32..24 {
                let a = Expr::main(k % 12);
                let b = Expr::main_next((k * 5 + 3) % 12);
                let ck = Expr::constant(Goldilocks::from_u64(
                    extreme_words[(k as usize) % extreme_words.len()],
                ));
                wide_terms.push((a + ck.clone()) * (b - ck));
            }
            let mut wide_constraints = Vec::with_capacity(160);
            for i in 0..160usize {
                let t0 = wide_terms[i % wide_terms.len()].clone();
                let t1 = wide_terms[(i * 7 + 5) % wide_terms.len()].clone();
                let ci = Expr::constant(Goldilocks::from_u64(p - 1 - (i as u64 % 17)));
                wide_constraints.push(t0 * ci + t1);
            }
            let wide_spec = CircuitSpec {
                main_width: wide_width,
                preprocessed_width: 2,
                stage2_width: wide_s2_width,
                num_publics: 4 * ext_degree,
                constraints: wide_constraints,
                ext_constraints: vec![],
                lookups: (0u32..u32::try_from(wide_lookups).unwrap())
                    .map(|i| {
                        let iu = i as usize;
                        Lookup::push(
                            wide_terms[iu % wide_terms.len()].clone(),
                            vec![
                                wide_terms[(iu + 1) % wide_terms.len()].clone(),
                                wide_terms[(iu + 7) % wide_terms.len()].clone(),
                                Expr::preprocessed(i % 2),
                            ],
                        )
                    })
                    .collect(),
            };

            let cases: [(&str, CircuitSpec<Goldilocks>, usize, bool, bool); 3] = [
                ("reg_only_const_fold_prev2", reg_only_spec, 1, false, false),
                ("duplicate_roots_merged_alpha", dup_spec, 2, true, false),
                (
                    "acc160_carry_and_smem_slots",
                    wide_spec,
                    wide_group,
                    false,
                    true,
                ),
            ];

            for (case_idx, (label, spec, group_size, force_dup_zero, use_extremes)) in
                cases.into_iter().enumerate()
            {
                let mut graph = compile(&spec, &ext).unwrap();
                if force_dup_zero && graph.zeros.len() >= 2 {
                    let z0 = graph.zeros[0];
                    let z1 = graph.zeros[1];
                    graph.zeros.push(z0);
                    graph.zeros.push(z1);
                    graph.zeros.push(z0);
                }
                let lookup_count = spec.lookups.len();
                let constraint_count = graph.zeros.len()
                    + logup_constraint_count(lookup_count, group_size, ext_degree);
                let circuit = Circuit {
                    graph,
                    main_width: spec.main_width,
                    preprocessed: None,
                    preprocessed_width: spec.preprocessed_width,
                    preprocessed_height: n,
                    num_lookups: lookup_count,
                    stage_2_width: spec.stage2_width,
                    num_publics: spec.num_publics,
                    lookup_group_size: group_size,
                    constraint_count,
                    max_constraint_degree: 5,
                };

                let make_lde_mat = |src: usize, width: usize| {
                    let mat = RowMajorMatrix::new(
                        (0..n)
                            .flat_map(|row| {
                                (0..width).map(move |col| {
                                    if use_extremes {
                                        Goldilocks::from_u64(
                                            extreme_words[(row * 11
                                                + col * 7
                                                + src * 5
                                                + case_idx)
                                                % extreme_words.len()],
                                        )
                                    } else {
                                        Goldilocks::from_usize(
                                            (row * 19 + col * 29 + src * 43 + case_idx * 13 + 7)
                                                % 1009,
                                        )
                                    }
                                })
                            })
                            .collect(),
                        width,
                    );
                    cpu.coset_lde_batch(mat, log_blowup, Goldilocks::GENERATOR)
                        .bit_reverse_rows()
                        .to_row_major_matrix()
                };
                let prep_mat = (spec.preprocessed_width != 0)
                    .then(|| make_lde_mat(0, spec.preprocessed_width));
                let main_mat = make_lde_mat(1, spec.main_width);
                let s2_mat = make_lde_mat(2, spec.stage2_width);

                let prep_dev = prep_mat
                    .as_ref()
                    .map(|m| CudaLde::from_row_major_matrix(device, m));
                let main_dev = CudaLde::from_row_major_matrix(device, &main_mat);
                let s2_dev = CudaLde::from_row_major_matrix(device, &s2_mat);

                let mut rng = SmallRng::seed_from_u64(
                    0x6f75_7434_0000_0000 ^ ((ext_degree as u64) << 8) ^ case_idx as u64,
                );
                let publics: Vec<Goldilocks> = (0..spec.num_publics)
                    .map(|_| rng.random::<Goldilocks>())
                    .collect();
                let alpha_coords: Vec<Goldilocks> = if use_extremes {
                    // Near-P alpha forces maximal 128-bit products and frequent Acc160 carries.
                    (0..ext_degree)
                        .map(|c| Goldilocks::from_u64(p - 1 - c as u64))
                        .collect()
                } else {
                    (0..ext_degree)
                        .map(|_| rng.random::<Goldilocks>())
                        .collect()
                };
                let normalization =
                    (Goldilocks::from_usize(n) * trace.subgroup_generator()).inverse();
                let delta: Vec<Goldilocks> = (0..ext_degree)
                    .map(|c| {
                        (publics[3 * ext_degree + c] - publics[2 * ext_degree + c]) * normalization
                    })
                    .collect();

                let prep_eval = prep_mat
                    .as_ref()
                    .map(|m| m.split_rows(quotient_size).0.as_cow().bit_reverse_rows());
                let main_eval = main_mat
                    .split_rows(quotient_size)
                    .0
                    .as_cow()
                    .bit_reverse_rows();
                let s2_eval = s2_mat
                    .split_rows(quotient_size)
                    .0
                    .as_cow()
                    .bit_reverse_rows();
                let (alpha_flat, expected_mat) = if ext_degree == 2 {
                    let alpha = ExtVal2::from_basis_coefficients_slice(&alpha_coords).unwrap();
                    let powers: Vec<_> = alpha.powers().take(constraint_count).collect();
                    let flat: Vec<Goldilocks> = (0..2)
                        .flat_map(|coord| {
                            powers
                                .iter()
                                .rev()
                                .map(move |power| power.as_basis_coefficients_slice()[coord])
                        })
                        .collect();
                    let expected = crate::prover::quotient_values::<GoldilocksBlake3Config>(
                        &circuit,
                        &publics,
                        trace,
                        quotient,
                        &prep_eval,
                        &main_eval,
                        &s2_eval,
                        None,
                        alpha,
                        constraint_count,
                    );
                    let mat = RowMajorMatrix::new(
                        expected
                            .iter()
                            .flat_map(|v| v.as_basis_coefficients_slice().iter().copied())
                            .collect(),
                        2,
                    );
                    (flat, mat)
                } else {
                    let alpha = ExtVal3::from_basis_coefficients_slice(&alpha_coords).unwrap();
                    let powers: Vec<_> = alpha.powers().take(constraint_count).collect();
                    let flat: Vec<Goldilocks> = (0..3)
                        .flat_map(|coord| {
                            powers
                                .iter()
                                .rev()
                                .map(move |power| power.as_basis_coefficients_slice()[coord])
                        })
                        .collect();
                    let expected = crate::prover::quotient_values::<GoldilocksBlake3V6Config>(
                        &circuit,
                        &publics,
                        CosetDomain::new(trace),
                        CosetDomain::new(quotient),
                        &prep_eval,
                        &main_eval,
                        &s2_eval,
                        None,
                        alpha,
                        constraint_count,
                    );
                    let mat = RowMajorMatrix::new(
                        expected
                            .iter()
                            .flat_map(|v| v.as_basis_coefficients_slice().iter().copied())
                            .collect(),
                        3,
                    );
                    (flat, mat)
                };

                let actual_mat = quotient_values_resident(
                    &circuit.graph,
                    prep_dev.as_ref(),
                    &main_dev,
                    &s2_dev,
                    &publics,
                    selectors,
                    &alpha_flat,
                    &delta,
                    ext_w,
                    ext_degree,
                    quotient_size,
                    quotient_degree,
                    group_size,
                );
                assert_matrix_eq(
                    &actual_mat,
                    &expected_mat,
                    &format!(
                        "packed v2 quotient mismatch n={n} case={label} ext_degree={ext_degree}"
                    ),
                );
            }
        }
    }
}
