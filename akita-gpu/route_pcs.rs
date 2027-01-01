//! CPU-only public PCS benchmark for Akita 3bb2915, fp128_dense, one polynomial.
//!
//! Build the parent example with --no-default-features --features parallel,transcript-blake2b.
//! The caller supplies a canonical, unambiguous encoding of the claim, verification key,
//! program and shape. The opening authenticates one evaluation of the committed table.
//! Checking the correspondence to the original trace is a separate caller obligation.
//!
//! Wire (unsigned little-endian integers): magic[8], nv:u8, live_words:u64,
//! schedule[32], setup_seed_digest[32], group_len:u32, canonical group,
//! canonical Fp128 value[16], opening_len:u32, unmodified Akita opening.
//! The external context, commitment pin and derived opening point are not repeated.

#[cfg(not(feature = "transcript-blake2b"))]
compile_error!("route_pcs requires --no-default-features --features parallel,transcript-blake2b");

use akita_config::proof_optimized::fp128;
use akita_cpu_backend::{AkitaProverSetup, CommitOutput, CpuBackend, DensePoly, GroupContext};
use akita_params::{
    BasisMode, ChunkedWitnessCfg, OpeningScheduleSelection, PolynomialGroupLayout,
    ScheduleLookupKey, SetupMode,
};
use akita_pcs::AkitaCommitmentScheme;
use akita_prover::SelectedProverOpeningData;
use akita_serialization::{AkitaDeserialize, AkitaSerialize};
use akita_types::{
    derive_public_matrix_prefix, sample_akita_setup_seed, setup_seed_digest, AkitaExpandedSetup,
    AkitaSetupDescriptor, AkitaVerifierSetup, Commitment, CommittedGroup, GroupBatchStatement,
    OpeningClaims, PolynomialGroupClaims, SetupPrefixVerifierRegistry,
};
use akita_verifier::{AkitaVerifier, SetupPolicy};
use jolt_field::CanonicalEncoding;
use std::{io::Read, sync::Arc, time::Instant};

type F = fp128::Field;
type Scheme = AkitaCommitmentScheme<fp128::Dense>;
type Verifier = AkitaVerifier<fp128::Dense>;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const MAGIC: &[u8; 8] = b"IxAkPCS1";
const CATALOG: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../akita/artifacts/schedules/fp128_dense.aks"
));

/// Expected public identity. Authenticate independently or reproduce via `recommit`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Pins {
    pub row: [u8; 32],
    pub setup: [u8; 32],
    pub word_count: usize,
    pub commitment: [u8; 64],
}

pub struct Proof {
    pub wire: Vec<u8>,
    pub pins: Pins,
    pub group_bytes: usize,
    pub proof_bytes: usize,
    pub setup_ms: f64,
    pub import_ms: f64,
    pub commit_ms: f64,
    pub evaluate_ms: f64,
    pub open_ms: f64,
}

fn elapsed(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1_000.0
}

fn validate(nv: usize, count: usize, context: &[u8]) -> Result<()> {
    if !matches!(nv, 14 | 16 | 24 | 26 | 28 | 30 | 32) {
        return Err("no pinned fp128_dense singleton row for this nv".into());
    }
    let size = 1usize
        .checked_shl(nv as u32)
        .ok_or("domain exceeds usize")?;
    if count == 0 || count > size || context.is_empty() {
        return Err("invalid unpadded word count or empty PCS context".into());
    }
    Ok(())
}

fn scheme() -> Result<Scheme> {
    Ok(Scheme::from_schedule_artifact(
        CATALOG,
        ChunkedWitnessCfg::default_non_chunked(),
    )?)
}

fn key(nv: usize) -> ScheduleLookupKey {
    ScheduleLookupKey::single(PolynomialGroupLayout::new(nv, 1))
}

/// Regenerate the statement descriptor using only the selected public
/// schedule and verifier setup. No proof or prover handle is involved.
#[cfg(feature = "trace-pcs")]
pub fn transcript_profile(nv: usize) -> Result<(Vec<u8>, String)> {
    let scheme = scheme()?;
    let request = key(nv);
    let layout = request.opening_layout()?;
    let selected = scheme.schedules().resolve_key(&request)?;
    let schedule = selected.schedule();
    let capacity = akita_params::verifier_setup_matrix_capacity_for_schedule(
        schedule, &layout, SetupMode::Check,
    )?;
    let descriptor = AkitaSetupDescriptor {
        max_num_vars: nv,
        max_num_batched_polys: 1,
        num_field_elements: capacity.num_field_elements,
        setup_seed: sample_akita_setup_seed(),
    };
    let (_, bytes) = akita_config::transcript_instance_descriptor::<F, fp128::Dense>(
        &descriptor, &layout, selected.selection(), schedule, BasisMode::Lagrange, None,
    )?;
    Ok((bytes, format!("{schedule:#?}")))
}

/// Bytes between the live length and the variable coefficient payload in
/// the wide benchmark. Resolve the input-independent part from the catalog
/// alone so a proof cannot select a new commitment profile in Lean.
pub fn wide_profile(nv: usize) -> Result<Vec<u8>> {
    if !matches!(nv, 24 | 26 | 28 | 30 | 32) {
        return Err("unsupported wide schedule".into());
    }
    let scheme = scheme()?;
    let selected = scheme.schedules().resolve_key(&key(nv))?;
    let profile = selected.profiles().final_group;
    let n = profile.outer_compression_plan()?.terminal_coefficients();
    if n != 16 {
        return Err("unexpected terminal commitment width".into());
    }
    let zeros = [0u8; 256];
    let suffix = Commitment::<F>::deserialize_uncompressed_exact(&zeros, &n)?;
    let group = CommittedGroup::new(profile, suffix)?;
    let (_, prefix) = bind(nv, 1, b"public profile", selected.selection(), &group)?;
    if !prefix.ends_with(&zeros) || prefix.len() != 556 {
        return Err("unexpected canonical group encoding".into());
    }
    Ok(prefix[17..300].to_vec())
}

pub(crate) fn digest(domain: &[u8; 16], parts: &[&[u8]]) -> [u8; 64] {
    let mut h = blake2b_simd::Params::new()
        .hash_length(64)
        .personal(domain)
        .to_state();
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_array()
}

fn bind(
    nv: usize,
    count: usize,
    context: &[u8],
    selection: OpeningScheduleSelection,
    group: &CommittedGroup<F>,
) -> Result<(Pins, Vec<u8>)> {
    let row = *selection.row_digest.as_bytes();
    let setup = setup_seed_digest(&sample_akita_setup_seed())?;
    let mut prefix = Vec::new();
    prefix.extend_from_slice(MAGIC);
    prefix.push(nv as u8);
    prefix.extend_from_slice(&(count as u64).to_le_bytes());
    prefix.extend_from_slice(&row);
    prefix.extend_from_slice(&setup);
    prefix.extend_from_slice(&u32::try_from(group.uncompressed_size())?.to_le_bytes());
    group.serialize_uncompressed(&mut prefix)?;
    let commitment = digest(b"IX.Akita.Root.v1", &[context, &prefix]);
    Ok((
        Pins {
            row,
            setup,
            word_count: count,
            commitment,
        },
        prefix,
    ))
}

/// One field draw per coordinate, using canonical rejection instead of modulo reduction.
fn challenges(nv: usize, pins: &Pins) -> Result<(Vec<F>, [u8; 64])> {
    let root = &pins.commitment;
    let mut point = Vec::with_capacity(nv);
    for axis in 0..nv {
        let axis = (axis as u32).to_le_bytes();
        let mut trial = 0u32;
        loop {
            let h = digest(b"IX.Akita.Draw.v1", &[root, &axis, &trial.to_le_bytes()]);
            if let Some(x) = F::from_u128_checked(u128::from_le_bytes(h[..16].try_into()?)) {
                point.push(x);
                break;
            }
            trial = trial
                .checked_add(1)
                .ok_or("Fp128 challenge counter overflow")?;
        }
    }
    Ok((point, digest(b"IX.Akita.Open.v1", &[root])))
}

/// Independent comparison bytes for the public challenge point, session
/// and value. This only exports verifier inputs, never a prover handle.
pub fn request_bytes(nv: usize, context: &[u8], wire: &[u8]) -> Result<Vec<u8>> {
    let public = decode(&scheme()?, nv, context, wire)?;
    let (point, session) = challenges(nv, &public.pins)?;
    let mut out = Vec::with_capacity(16 * (nv + 1) + 64);
    for x in point {
        x.serialize_uncompressed(&mut out)?;
    }
    out.extend_from_slice(&session);
    public.value.serialize_uncompressed(&mut out)?;
    Ok(out)
}

// Same Lagrange order as Akita's quickstart (least-significant axis first).
// Split on the highest remaining axis, then fold small blocks in place.
// An empty subtree represents the implicit zero suffix.
fn evaluate(words: &[u128], point: &[F]) -> F {
    let zero = F::from_u128_reduced(0);
    if words.is_empty() {
        return zero;
    }
    if point.len() > 10 {
        let (r, rest) = point.split_last().expect("nonempty point");
        let (lo, hi) = words.split_at(words.len().min(1usize << rest.len()));
        #[cfg(feature = "parallel")]
        if point.len() > 16 && !hi.is_empty() {
            let (a, b) = rayon::join(|| evaluate(lo, rest), || evaluate(hi, rest));
            return a + (b - a) * *r;
        }
        let a = evaluate(lo, rest);
        return a + (evaluate(hi, rest) - a) * *r;
    }
    let mut block = [zero; 1024];
    for (slot, &word) in block.iter_mut().zip(words) {
        *slot = F::from_u128_reduced(word);
    }
    let mut n = 1usize << point.len();
    for &r in point {
        n /= 2;
        for i in 0..n {
            let a = block[2 * i];
            block[i] = a + (block[2 * i + 1] - a) * r;
        }
    }
    block[0]
}

struct Prepared {
    scheme: Scheme,
    setup: AkitaProverSetup<F>,
    backend: CpuBackend<F, F>,
    committed: CommitOutput<F, F>,
    pins: Pins,
    prefix: Vec<u8>,
    setup_ms: f64,
    import_ms: f64,
    commit_ms: f64,
}

fn prepare(nv: usize, words: &[u128], context: &[u8]) -> Result<Prepared> {
    prepare_iter(nv, words.iter().copied(), context)
}

fn prepare_iter(
    nv: usize,
    words: impl ExactSizeIterator<Item = u128>,
    context: &[u8],
) -> Result<Prepared> {
    let count = words.len();
    validate(nv, count, context)?;
    let start = Instant::now();
    let scheme = scheme()?;
    let selected = scheme.schedules().resolve_key(&key(nv))?;
    let setup = scheme.setup_prover(nv, 1)?;
    if setup.expanded.descriptor().setup_seed != sample_akita_setup_seed() {
        return Err("unexpected Akita public matrix seed".into());
    }
    let backend = CpuBackend::<F, F>::new(setup.expanded.clone())?;
    let setup_ms = elapsed(start);

    let start = Instant::now();
    let mut evals = Vec::new();
    evals.try_reserve_exact(count)?;
    for word in words {
        evals.push(F::from_u128_checked(word).ok_or("noncanonical Fp128 source word")?);
    }
    if evals.len() != count {
        return Err("source iterator length changed".into());
    }
    // Give Akita ownership. The logical table is padded to 2^nv without
    // allocating a full second vector just to hold its zero suffix.
    let polynomial = DensePoly::from_field_prefix(nv, evals)?;
    let source = backend.import_source(vec![polynomial])?;
    let import_ms = elapsed(start);

    let start = Instant::now();
    let committed = backend.commit(
        scheme.schedules(),
        &source,
        GroupContext::scheduler_without_precommitted_groups(),
    )?;
    let commit_ms = elapsed(start);
    if *committed.committed_group.profile() != selected.profiles().final_group {
        return Err("commitment profile differs from the pinned row".into());
    }
    let (pins, prefix) = bind(
        nv,
        count,
        context,
        selected.selection(),
        &committed.committed_group,
    )?;
    Ok(Prepared {
        scheme,
        setup,
        backend,
        committed,
        pins,
        prefix,
        setup_ms,
        import_ms,
        commit_ms,
    })
}

/// Recompute the public pins directly from an independently supplied table.
pub fn recommit(nv: usize, words: &[u128], context: &[u8]) -> Result<Pins> {
    Ok(prepare(nv, words, context)?.pins)
}

/// The linked route scans a column-major table without materializing
/// a redundant second 128-bit copy at the boundary.
pub fn commit_columns(
    nv: usize,
    words: impl ExactSizeIterator<Item = u128>,
    context: &[u8],
) -> Result<Pins> {
    Ok(prepare_iter(nv, words, context)?.pins)
}

/// Commit to one canonical prefix and prove one opening at a post-commitment point.
pub fn prove(nv: usize, words: &[u128], context: &[u8]) -> Result<Proof> {
    let p = prepare(nv, words, context)?;
    let start = Instant::now();
    let (point, session) = challenges(nv, &p.pins)?;
    let value = evaluate(words, &point);
    open_prepared(p, point, session, value, elapsed(start))
}

/// Open at the point derived by the cross-field sumcheck. The prover
/// reconstructs the original commitment first, including schedule and live length.
pub fn open_columns(
    words: impl ExactSizeIterator<Item = u128>,
    context: &[u8],
    root: &[u8; 64],
    point: Vec<F>,
    session: [u8; 64],
    value: F,
) -> Result<Proof> {
    let p = prepare_iter(point.len(), words, context)?;
    if p.pins.commitment != *root {
        return Err("stale AIR commitment or changed source columns".into());
    }
    open_prepared(p, point, session, value, 0.0)
}

fn open_prepared(
    p: Prepared,
    point: Vec<F>,
    session: [u8; 64],
    value: F,
    evaluate_ms: f64,
) -> Result<Proof> {
    let Prepared {
        scheme,
        setup,
        backend,
        committed,
        pins,
        mut prefix,
        setup_ms,
        import_ms,
        commit_ms,
    } = p;
    let group_bytes = committed.committed_group.uncompressed_size();
    let start = Instant::now();
    let claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
        point,
        vec![value],
        committed.committed_group,
    )?])?;
    let opening = SelectedProverOpeningData::from_committed_claims::<fp128::Dense>(
        claims,
        vec![committed.private_handle],
        scheme.schedules(),
    )?;
    if opening.selection().row_digest.as_bytes() != &pins.row {
        return Err("opening used a different schedule row".into());
    }
    let proof = scheme.batched_prove(&setup, opening, &backend, &session, BasisMode::Lagrange)?;
    let open_ms = elapsed(start);
    value.serialize_uncompressed(&mut prefix)?;
    prefix.extend_from_slice(&u32::try_from(proof.len())?.to_le_bytes());
    prefix.extend_from_slice(&proof);
    Ok(Proof {
        wire: prefix,
        pins,
        group_bytes,
        proof_bytes: proof.len(),
        setup_ms,
        import_ms,
        commit_ms,
        evaluate_ms,
        open_ms,
    })
}

struct Public<'a> {
    pins: Pins,
    selection: OpeningScheduleSelection,
    group: CommittedGroup<F>,
    value: F,
    opening: &'a [u8],
}

fn read<const N: usize>(input: &mut &[u8]) -> Result<[u8; N]> {
    let mut bytes = [0u8; N];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn decode<'a>(scheme: &Scheme, nv: usize, context: &[u8], wire: &'a [u8]) -> Result<Public<'a>> {
    let mut input = wire;
    if read::<8>(&mut input)? != *MAGIC || usize::from(read::<1>(&mut input)?[0]) != nv {
        return Err("wrong Akita route version or domain".into());
    }
    let count = usize::try_from(u64::from_le_bytes(read(&mut input)?))?;
    validate(nv, count, context)?;
    let selected = scheme.schedules().resolve_key(&key(nv))?;
    let selection = selected.selection();
    if read::<32>(&mut input)? != *selection.row_digest.as_bytes()
        || read::<32>(&mut input)? != setup_seed_digest(&sample_akita_setup_seed())?
    {
        return Err("wrong Akita schedule or setup".into());
    }
    let len = u32::from_le_bytes(read(&mut input)?) as usize;
    let (encoded, mut rest) = input.split_at_checked(len).ok_or("truncated group")?;
    // Decode only the selected row's fixed-size coefficient suffix. Neither
    // dimensions nor allocation sizes are taken from a self-described group.
    let profile = selected.profiles().final_group;
    let n = profile.outer_compression_plan()?.terminal_coefficients();
    let start = len
        .checked_sub(n.checked_mul(16).ok_or("group size overflow")?)
        .ok_or("truncated commitment")?;
    let payload = Commitment::<F>::deserialize_uncompressed_exact(&encoded[start..], &n)?;
    let group = CommittedGroup::new(profile, payload)?;
    let (pins, canonical) = bind(nv, count, context, selection, &group)?;
    if wire[..wire.len() - rest.len()] != canonical[..] {
        return Err("noncanonical group or unexpected profile".into());
    }
    let value = F::deserialize_uncompressed(&mut rest, &())?;
    let opening_len = u32::from_le_bytes(read(&mut rest)?) as usize;
    if opening_len == 0 || rest.len() != opening_len {
        return Err("invalid Akita opening length".into());
    }
    Ok(Public {
        pins,
        selection,
        group,
        value,
        opening: rest,
    })
}

/// Parse the public identity without authenticating it or checking the opening.
pub fn inspect(nv: usize, context: &[u8], wire: &[u8]) -> Result<Pins> {
    Ok(decode(&scheme()?, nv, context, wire)?.pins)
}

// Reconstruct only this direct row's verifier matrix from the public seed.
// No prover setup, commitment handle, private coefficients or advice are inputs.
fn verifier(scheme: &Scheme, nv: usize) -> Result<Verifier> {
    let key = key(nv);
    let selected = scheme.schedules().resolve_key(&key)?;
    let layout = key.opening_layout()?;
    let schedule = selected.schedule();
    if !akita_config::required_setup_prefix_slot_ids_for_schedule(schedule, &layout)?.is_empty() {
        return Err("recursive setup offloading is outside the direct profile".into());
    }
    let capacity = akita_params::verifier_setup_matrix_capacity_for_schedule(
        schedule,
        &layout,
        SetupMode::Check,
    )?;
    let seed = sample_akita_setup_seed();
    let descriptor = AkitaSetupDescriptor {
        max_num_vars: nv,
        max_num_batched_polys: 1,
        num_field_elements: capacity.num_field_elements,
        setup_seed: seed.clone(),
    };
    let matrix = derive_public_matrix_prefix::<F>(capacity.num_field_elements, &seed);
    let expanded =
        AkitaExpandedSetup::from_trusted_seed_derived_parts_unchecked(descriptor, matrix);
    let setup =
        AkitaVerifierSetup::from_parts(Arc::new(expanded), SetupPrefixVerifierRegistry::new(seed))?;
    Ok(Verifier::for_selection(
        setup,
        scheme.schedules().clone(),
        selected.selection(),
        None,
        SetupMode::Check,
    )?)
}

fn check(verifier: &Verifier, nv: usize, pins: &Pins, public: Public<'_>) -> Result<()> {
    if &public.pins != pins {
        return Err("Akita public pins mismatch".into());
    }
    let (point, session) = challenges(nv, pins)?;
    check_point(verifier, public, point, session)
}

/// Verify an opening at the caller's reconstructed point and transcript.
/// Its value is returned only if this exact statement verifies.
pub fn verify_columns(
    context: &[u8],
    pins: &Pins,
    wire: &[u8],
    point: Vec<F>,
    session: [u8; 64],
) -> Result<F> {
    let nv = point.len();
    let scheme = scheme()?;
    let public = decode(&scheme, nv, context, wire)?;
    if &public.pins != pins {
        return Err("Akita public pins mismatch".into());
    }
    let value = public.value;
    check_point(&verifier(&scheme, nv)?, public, point, session)?;
    Ok(value)
}

fn check_point(
    verifier: &Verifier,
    public: Public<'_>,
    point: Vec<F>,
    session: [u8; 64],
) -> Result<()> {
    let claims = OpeningClaims::from_groups(vec![PolynomialGroupClaims::new(
        point,
        vec![public.value],
        &public.group,
    )?])?;
    let statement = GroupBatchStatement::new(public.selection, claims)?;
    verifier.batched_verify(
        public.opening,
        &session,
        statement,
        BasisMode::Lagrange,
        SetupPolicy::Check(None),
    )?;
    Ok(())
}

/// Verify using the externally expected commitment and the caller's context.
pub fn verify(nv: usize, context: &[u8], pins: &Pins, wire: &[u8]) -> Result<()> {
    let scheme = scheme()?;
    let public = decode(&scheme, nv, context, wire)?;
    if &public.pins != pins {
        return Err("Akita public pins mismatch".into());
    }
    check(&verifier(&scheme, nv)?, nv, pins, public)
}

/// Reuse the same deterministic verifier preparation for the controls.
pub fn negative_checks(nv: usize, context: &[u8], pins: &Pins, wire: &[u8]) -> Result<()> {
    let scheme = scheme()?;
    let valid = decode(&scheme, nv, context, wire)?;
    let verifier = verifier(&scheme, nv)?;
    let check_wire = |ctx: &[u8], expected: &Pins, bytes: &[u8]| -> Result<()> {
        check(&verifier, nv, expected, decode(&scheme, nv, ctx, bytes)?)
    };
    check_wire(context, pins, wire)?;
    let mut changed = wire.to_vec();
    let offset = wire.len() - valid.opening.len() - 4 - 16;
    let mut slot = &mut changed[offset..offset + 16];
    (valid.value + F::from_u128_reduced(1)).serialize_uncompressed(&mut slot)?;
    if check_wire(context, pins, &changed).is_ok() {
        return Err("changed evaluation accepted".into());
    }
    changed.copy_from_slice(wire);
    changed[wire.len() - valid.opening.len()] ^= 1;
    if check_wire(context, pins, &changed).is_ok() {
        return Err("changed opening accepted".into());
    }
    let mut other = context.to_vec();
    other[0] ^= 1;
    let repinned = decode(&scheme, nv, &other, wire)?.pins;
    if repinned == *pins || check_wire(&other, &repinned, wire).is_ok() {
        return Err("changed context accepted".into());
    }
    if check_wire(context, &repinned, wire).is_ok() {
        return Err("wrong commitment pin accepted".into());
    }
    changed.extend_from_slice(&[0]);
    if decode(&scheme, nv, context, &changed).is_ok() {
        return Err("trailing data accepted".into());
    }
    Ok(())
}
