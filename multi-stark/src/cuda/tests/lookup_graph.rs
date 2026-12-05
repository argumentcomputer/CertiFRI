use super::*;
use crate::expr::{CircuitSpec, Expr};
use crate::graph::compile;
use crate::lookup::{Lookup, stage2_width};
use crate::types::GoldilocksBlake3Config;

#[test]
#[ignore = "requires a CUDA GPU; compares graph lookup LDEs over device and host-only traces"]
fn graph_lookup_reads_host_preprocessed_trace() {
    let gpu = CudaDft::without_auxiliary_devices(configured_device());
    let ext = crate::system::extension_params::<GoldilocksBlake3Config>();
    let (lookup_count, group_size, log_blowup) = (5, 2, 1);
    let spec = CircuitSpec {
        main_width: 3,
        preprocessed_width: 2,
        stage2_width: stage2_width(lookup_count, group_size, 2),
        num_publics: 0,
        constraints: vec![],
        ext_constraints: vec![],
        lookups: (0..lookup_count)
            .map(|index| {
                Lookup::push(
                    Expr::preprocessed(0) - Expr::constant(Goldilocks::from_usize(index)),
                    vec![
                        Expr::main_next(0),
                        Expr::preprocessed_next(1),
                        Expr::main(2) * Expr::preprocessed(1),
                    ],
                )
            })
            .collect(),
    };
    let graph = compile(&spec, &ext).unwrap();
    // Several 2^16-row kernel chunks, so tiled next-row reads cross chunk
    // boundaries and wrap around the last row.
    let n = 1 << 18;
    let trace = |width: usize, seed: usize| {
        RowMajorMatrix::new(
            (0..n * width)
                .map(|index| Goldilocks::from_usize((index * index + 17 * index + seed) % 1009))
                .collect(),
            width,
        )
    };
    let prep_trace = trace(2, 41);
    let main_trace = trace(3, 7);
    let prep = gpu.coset_lde_batch_resident(&prep_trace, log_blowup, Goldilocks::GENERATOR);
    let main = gpu.coset_lde_batch_resident(&main_trace, log_blowup, Goldilocks::GENERATOR);
    let beta = [Goldilocks::from_u8(3), Goldilocks::from_u8(5)];
    let gamma = [Goldilocks::from_u8(7), Goldilocks::from_u8(11)];
    let ext_w = match ext.modulus {
        crate::traits::ExtensionModulus::Binomial { w } => w,
        _ => Goldilocks::ZERO,
    };
    let run = |prep_host: Option<&RowMajorMatrix<Goldilocks>>| {
        let (lde, total) = lookup_graph_lde_resident(
            &gpu,
            &graph,
            Some((&prep, prep_host)),
            &main,
            n,
            group_size,
            &beta,
            &gamma,
            ext_w,
            ext.degree,
            log_blowup,
        )
        .expect("graph lookup encoding");
        (lde.to_row_major_matrix().values, total)
    };

    let expected = run(None);
    // SAFETY: no CUDA work is in flight on these LDEs.
    unsafe { prep.release_trace() };
    assert!(!prep.has_device_trace());
    assert!(
        run(Some(&prep_trace)) == expected,
        "host preprocessed trace"
    );
    // SAFETY: as above; `main_trace` outlives every later use of `main`.
    unsafe {
        main.release_trace();
        main.attach_trace(&main_trace);
    }
    assert!(
        run(Some(&prep_trace)) == expected,
        "host preprocessed and main traces"
    );
}

#[test]
#[ignore = "requires a CUDA GPU; compares batched lookup scan + in-place LDE against direct lookup LDE"]
fn batched_lookup_scan_and_in_place_lde_matches_direct() {
    use crate::types::GoldilocksBlake3V6Config;

    let gpu = CudaDft::without_auxiliary_devices(configured_device());
    let n = 1usize << 10;
    let log_blowup = 2usize;
    let trace = |width: usize, seed: usize| {
        RowMajorMatrix::new(
            (0..n * width)
                .map(|index| Goldilocks::from_usize((index * index + 13 * index + seed) % 1009))
                .collect(),
            width,
        )
    };
    let prep_trace = trace(2, 41);
    let main_traces: Vec<_> = (0..4).map(|idx| trace(3, 7 + idx * 19)).collect();
    let prep = gpu.coset_lde_batch_resident(&prep_trace, log_blowup, Goldilocks::GENERATOR);
    let mains: Vec<_> = main_traces
        .iter()
        .map(|m| gpu.coset_lde_batch_resident(m, log_blowup, Goldilocks::GENERATOR))
        .collect();

    for (ext, beta_all, gamma_all) in [
        (
            crate::system::extension_params::<GoldilocksBlake3Config>(),
            [
                Goldilocks::from_u8(3),
                Goldilocks::from_u8(5),
                Goldilocks::ZERO,
            ],
            [
                Goldilocks::from_u8(7),
                Goldilocks::from_u8(11),
                Goldilocks::ZERO,
            ],
        ),
        (
            crate::system::extension_params::<GoldilocksBlake3V6Config>(),
            [
                Goldilocks::from_u8(3),
                Goldilocks::from_u8(5),
                Goldilocks::from_u8(13),
            ],
            [
                Goldilocks::from_u8(7),
                Goldilocks::from_u8(11),
                Goldilocks::from_u8(17),
            ],
        ),
    ] {
        let beta = &beta_all[..ext.degree];
        let gamma = &gamma_all[..ext.degree];
        let ext_w = match ext.modulus {
            crate::traits::ExtensionModulus::Binomial { w } => w,
            _ => Goldilocks::ZERO,
        };
        let configs = [(1usize, 1usize), (3, 2), (5, 2), (7, 4)];
        let graphs: Vec<_> = configs
            .iter()
            .map(|&(lookup_count, group_size)| {
                let spec = CircuitSpec {
                    main_width: 3,
                    preprocessed_width: 2,
                    stage2_width: stage2_width(lookup_count, group_size, ext.degree),
                    num_publics: 0,
                    constraints: vec![],
                    ext_constraints: vec![],
                    lookups: (0..lookup_count)
                        .map(|index| {
                            Lookup::push(
                                Expr::preprocessed(0)
                                    - Expr::constant(Goldilocks::from_usize(index)),
                                vec![
                                    Expr::main_next(0),
                                    Expr::preprocessed_next(1),
                                    Expr::main(2) * Expr::preprocessed(1),
                                ],
                            )
                        })
                        .collect(),
                };
                compile(&spec, &ext).unwrap()
            })
            .collect();

        // 1. Graph lookup scan + batched in-place coset LDE vs direct `lookup_graph_lde_resident`.
        let expected_graph: Vec<_> = graphs
            .iter()
            .zip(&configs)
            .zip(&mains)
            .map(|((graph, &(_, group_size)), main)| {
                let (lde, total) = lookup_graph_lde_resident(
                    &gpu,
                    graph,
                    Some((&prep, None)),
                    main,
                    n,
                    group_size,
                    beta,
                    gamma,
                    ext_w,
                    ext.degree,
                    log_blowup,
                )
                .expect("direct graph lookup");
                (lde.to_row_major_matrix(), total)
            })
            .collect();
        for cap in [512usize << 20, 128usize << 10, 1] {
            let scanned: Vec<_> = graphs
                .iter()
                .zip(&configs)
                .zip(&mains)
                .map(|((graph, &(_, group_size)), main)| {
                    lookup_graph_scan_resident(
                        &gpu,
                        graph,
                        Some((&prep, None)),
                        main,
                        n,
                        group_size,
                        beta,
                        gamma,
                        ext_w,
                        ext.degree,
                        log_blowup,
                    )
                    .expect("scanned graph lookup")
                })
                .collect();
            let refs: Vec<&CudaLde> = scanned.iter().map(|(lde, _)| lde).collect();
            gpu.coset_lde_in_place_batch(&refs, n, log_blowup, Goldilocks::GENERATOR, cap);
            for (idx, ((actual_lde, actual_total), (want_mat, want_total))) in
                scanned.iter().zip(&expected_graph).enumerate()
            {
                assert_eq!(
                    actual_total, want_total,
                    "graph lookup total mismatch idx={idx} ext={} cap={cap}",
                    ext.degree
                );
                assert_eq!(
                    actual_lde.to_row_major_matrix(),
                    *want_mat,
                    "graph lookup LDE mismatch idx={idx} ext={} cap={cap}",
                    ext.degree
                );
            }
        }

        // 2. Direct lookup scan + batched in-place coset LDE vs `lookup_lde_resident`.
        let arg_offsets = [0usize, 2, 3, 5];
        let num_lookups = 3usize;
        let args_width = *arg_offsets.last().unwrap();
        let group_size = 2usize;
        let mults: Vec<_> = (0..3)
            .map(|seed| {
                (0..n * num_lookups)
                    .map(|i| Goldilocks::from_usize((i * 7 + seed + 1) % 97))
                    .collect::<Vec<_>>()
            })
            .collect();
        let args: Vec<_> = (0..3)
            .map(|seed| {
                (0..n * args_width)
                    .map(|i| Goldilocks::from_usize((i * 13 + seed * 5 + 3) % 251))
                    .collect::<Vec<_>>()
            })
            .collect();
        let expected_direct: Vec<_> = mults
            .iter()
            .zip(&args)
            .map(|(m, a)| {
                let (lde, total) = lookup_lde_resident(
                    &gpu,
                    m,
                    a,
                    &arg_offsets,
                    n,
                    num_lookups,
                    group_size,
                    beta,
                    gamma,
                    ext_w,
                    ext.degree,
                    log_blowup,
                );
                (lde.to_row_major_matrix(), total)
            })
            .collect();
        let scanned_direct: Vec<_> = mults
            .iter()
            .zip(&args)
            .map(|(m, a)| {
                lookup_scan_resident(
                    &gpu,
                    m,
                    a,
                    &arg_offsets,
                    n,
                    num_lookups,
                    group_size,
                    beta,
                    gamma,
                    ext_w,
                    ext.degree,
                    log_blowup,
                )
            })
            .collect();
        let direct_refs: Vec<&CudaLde> = scanned_direct.iter().map(|(lde, _)| lde).collect();
        gpu.coset_lde_in_place_batch(
            &direct_refs,
            n,
            log_blowup,
            Goldilocks::GENERATOR,
            512usize << 20,
        );
        for (idx, ((actual_lde, actual_total), (want_mat, want_total))) in
            scanned_direct.iter().zip(&expected_direct).enumerate()
        {
            assert_eq!(
                actual_total, want_total,
                "direct lookup total mismatch {idx}"
            );
            assert_eq!(
                actual_lde.to_row_major_matrix(),
                *want_mat,
                "direct lookup LDE mismatch {idx}"
            );
        }
    }
}
