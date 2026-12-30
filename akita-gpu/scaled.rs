//! Copy to crates/akita-pcs/examples/scaled.rs in a disposable Akita 3bb2915 tree.
//! Run from the workspace root as scaled NV OUTPUT_DIR [commit|open] [RUNS].

use akita_config::{proof_optimized::fp128, CommitmentConfig, RecursiveCommitmentConfig};
use akita_cpu_backend::{CpuBackend, DensePoly, GroupContext};
use akita_params::{BasisMode, ChunkedWitnessCfg, PolynomialGroupLayout, ScheduleLookupKey};
use akita_pcs::AkitaCommitmentScheme;
use akita_prover::SelectedProverOpeningData;
use akita_serialization::AkitaSerialize;
use akita_types::{GroupBatchStatement, OpeningClaims, PolynomialGroupClaims};
use jolt_field::CanonicalEncoding;
use std::{fs, path::Path, time::Instant};

type F = fp128::Field;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SESSION: &[u8] = b"akita/book/quickstart/v1";

fn mix(i: u64) -> u64 {
    let x = i.wrapping_add(0x9e3779b97f4a7c15);
    let x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    let x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

fn coefficient(nv: usize, i: usize) -> F {
    if nv == 14 {
        return F::from_u128_reduced(i as u128 + 1);
    }
    let k = 2 * i as u64;
    F::from_u128_reduced((mix(k) as u128) | ((mix(k + 1) as u128) << 64))
}

fn evaluate(mut layer: Vec<F>, point: &[F]) -> F {
    let mut n = layer.len();
    for &r in point {
        n /= 2;
        for i in 0..n {
            let a = layer[2 * i];
            layer[i] = a + (layer[2 * i + 1] - a) * r;
        }
    }
    layer[0]
}

fn row(nv: usize) -> &'static str {
    match nv {
        14 => "611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1",
        20 => "c49b7d73b23ea4a44c6eebe9b6c5324c6a5d2cb32cc7ccb799353e66de463586",
        24 => "f0db38186c48947c02d076280cba7d12d2a0fa2f925582491342ef2ac6a0eaba",
        26 => "bbcade82135bbb3d043d1470b85d622adba78341ebce27deb4609d5fde0e5d1e",
        28 => "d8dc66b2debdd027f7b6549ef6f576dc501b67bbfa21604ebfd93af7e03450bc",
        _ => unreachable!(),
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn fields(values: &[F]) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    for value in values {
        value.serialize_uncompressed(&mut out)?;
    }
    Ok(out)
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1_000.0
}

fn run<C: CommitmentConfig<Field = F, ExtField = F> + 'static>(
    nv: usize,
    out: &Path,
    open: bool,
    runs: usize,
) -> Result<()> {
    fs::create_dir_all(out)?;
    if fs::read_dir(out)?.next().is_some() {
        return Err("output directory must be empty".into());
    }
    let family = C::schedule_family_name();
    let start = Instant::now();
    let catalog = fs::read(format!("artifacts/schedules/{family}.aks"))?;
    let scheme = AkitaCommitmentScheme::<C>::from_schedule_artifact(
        &catalog,
        ChunkedWitnessCfg::default_non_chunked(),
    )?;
    let key = ScheduleLookupKey::single(PolynomialGroupLayout::new(nv, 1));
    let selected = scheme.schedules().resolve_key(&key)?;
    let setup = scheme.setup_prover(nv, 1)?;
    let backend = CpuBackend::new(setup.expanded.clone())?;
    let profile = selected.profiles().final_group;
    println!(
        "nv={nv} family={family} setup_ms={:.3} blocks={} inner_d={} inner_cols={} outer_cols={}",
        ms(start),
        profile.blocks.live_blocks,
        profile.inner.matrix.ring_dimension(),
        profile.inner.matrix.input_width(),
        profile.outer.matrix.input_width(),
    );
    let start = Instant::now();
    let evaluations: Vec<F> = (0..1usize << nv).map(|i| coefficient(nv, i)).collect();
    let polynomial = DensePoly::from_field_evals(nv, &evaluations)?;
    let point: Vec<F> = (0..nv)
        .map(|j| F::from_u128_reduced(j as u128 + 2))
        .collect();
    let evaluation = evaluate(evaluations, &point);
    let source = backend.import_source(vec![polynomial])?;
    println!("nv={nv} input_mle_import_ms={:.3}", ms(start));
    // Reuse only setup and immutable input. Each run needs a fresh
    // commitment, retained state and transcript before its own verifier.
    for run in 0..runs {
        let out = if runs == 1 {
            out.to_owned()
        } else {
            out.join(run.to_string())
        };
        fs::create_dir_all(&out)?;
        println!("nv={nv} run={run}");
        let start = Instant::now();
        let committed = backend.commit(
            scheme.schedules(),
            &source,
            GroupContext::scheduler_without_precommitted_groups(),
        )?;
        let elapsed = ms(start);
        let group = &committed.committed_group;
        let mut group_bytes = Vec::new();
        group.serialize_uncompressed(&mut group_bytes)?;
        let payload = fields(group.rows().coeffs())?;
        let claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
            point.clone(),
            vec![evaluation],
            group.clone(),
        )?])?;
        let data = SelectedProverOpeningData::from_committed_claims::<C>(
            claims,
            vec![committed.private_handle.clone()],
            scheme.schedules(),
        )?;
        let selection = data.selection();
        if hex(selection.row_digest.as_bytes()) != row(nv) || payload.len() != 256 {
            return Err("unexpected schedule or commitment width".into());
        }
        fs::write(out.join("row.bin"), selection.row_digest.as_bytes())?;
        fs::write(out.join("group.bin"), group_bytes)?;
        fs::write(out.join("payload.bin"), payload)?;
        fs::write(out.join("value.bin"), fields(&[evaluation])?)?;
        println!(
            "nv={nv} commit_ms={elapsed:.3} row={} commitment_digest={}",
            row(nv),
            hex(group.digest().as_bytes()),
        );
        if !open {
            continue;
        }
        let start = Instant::now();
        let proof = scheme.batched_prove(&setup, data, &backend, SESSION, BasisMode::Lagrange)?;
        println!(
            "nv={nv} open_ms={:.3} proof_bytes={}",
            ms(start),
            proof.len()
        );
        let verifier = scheme.verifier(scheme.setup_verifier_for_schedule(
            &setup,
            selected.schedule(),
            &key.opening_layout()?,
        )?)?;
        let verify = |value: F, bytes: &[u8]| -> Result<()> {
            let claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
                point.clone(),
                vec![value],
                group,
            )?])?;
            let statement = GroupBatchStatement::new(selection, claims)?;
            verifier.batched_verify(
                bytes,
                SESSION,
                statement,
                BasisMode::Lagrange,
                akita_verifier::SetupPolicy::Check(None),
            )?;
            Ok(())
        };
        let start = Instant::now();
        verify(evaluation, &proof)?;
        println!("nv={nv} verify_ms={:.3}", ms(start));
        if verify(evaluation + F::from_u128_reduced(1), &proof).is_ok() {
            return Err("verifier accepted a changed claim".into());
        }
        let mut modified = proof.clone();
        modified[0] ^= 1;
        if verify(evaluation, &modified).is_ok() {
            return Err("verifier accepted a changed proof".into());
        }
        fs::write(out.join("proof.bin"), proof)?;
        println!("nv={nv} verified=true rejected_claim=true rejected_proof=true");
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().collect();
    let usage = "expected scaled NV OUTPUT_DIR [commit|open] [RUNS]";
    if !(3..=5).contains(&args.len()) {
        return Err(usage.into());
    }
    let nv: usize = args[1].to_str().ok_or(usage)?.parse()?;
    let open = match args.get(3).map(|v| v.to_str()) {
        None | Some(Some("open")) => true,
        Some(Some("commit")) => false,
        _ => return Err(usage.into()),
    };
    let out = Path::new(&args[2]);
    let runs = match args.get(4) {
        Some(n) => n.to_str().ok_or(usage)?.parse()?,
        None => 1,
    };
    if !(1..=101).contains(&runs) {
        return Err("expected between 1 and 101 runs".into());
    }
    match nv {
        20 => run::<RecursiveCommitmentConfig<fp128::Dense>>(nv, out, open, runs),
        14 | 24 | 26 | 28 => run::<fp128::Dense>(nv, out, open, runs),
        _ => Err("expected nv 14,20,24,26 or 28".into()),
    }
}
