//! The reference STARK configuration: Goldilocks field with a degree-2
//! binomial extension, Blake3 hashing, and a FRI-based PCS.
//!
//! The generic protocol lives in [`crate::config`], [`crate::system`],
//! [`crate::prover`] and [`crate::verifier`]; this module only provides a
//! concrete, batteries-included instantiation.

use crate::config::{BatchRowBudget, ProofConfig, ProtocolVersion, TranscriptMode};
use p3_blake3::Blake3;
use p3_challenger::{
    CanFinalizeDigest, CanObserve, CanSample, CanSampleBits, CanSampleUniformBits, FieldChallenger,
    GrindingChallenger, ResamplingError,
};
use p3_commit::{ExtensionMmcs, Pcs as PcsTrait};
use p3_dft::Radix2DitParallel;
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
    extension::{BinomialExtensionField, CubicTrinomialExtensionField},
};
use p3_fri::FriParameters as InnerFriParameters;
use p3_goldilocks::Goldilocks;
#[cfg(not(feature = "cuda"))]
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_maybe_rayon::prelude::*;
#[cfg(test)]
use p3_symmetric::CompressionFunctionFromHasher;
#[cfg(test)]
use p3_symmetric::SerializingHasher;
use p3_symmetric::{Hash, MerkleCap};

#[cfg(feature = "cuda")]
use crate::cuda::CudaDft;
#[cfg(feature = "cuda")]
use crate::cuda::pcs::CudaPcsDft;
pub use crate::p3_adapter::challenger::DomainChallenger;
pub use crate::p3_adapter::domain::{CosetDomain, DomainMappedPcs};
pub use crate::p3_adapter::domain_blake2b::{
    Blake2b512Compression, Blake2b512V7Challenger, Blake2bDomain, Commitment64, Digest64,
    DomainBlake2b512, GoldilocksBlake2b512V7Config, GoldilocksV7Config, V7_EP1_COMMIT_PARAMS,
    V7_EP1_FRI_PARAMS, V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS,
};
pub use crate::p3_adapter::domain_blake3::{Blake3Domain, DomainBlake3};
pub use crate::p3_adapter::fri_batching::FriBatching;
pub use crate::p3_adapter::v7_zk::{
    GoldilocksBlake2b512V7ZkConfig, GoldilocksV7ZkConfig, V7_ZK_LEAF_SALT_BYTES,
    V7_ZK_RANDOMIZER_WIDTH,
};
use crate::traits::ExtensionModulus;

pub type Val = Goldilocks;
pub type PackedVal = <Val as Field>::Packing;
pub type ExtVal = BinomialExtensionField<Val, 2>;
pub type ExtVal2 = BinomialExtensionField<Val, 2>;
pub type ExtVal3 = CubicTrinomialExtensionField<Val>;
pub type ExtVal5 = BinomialExtensionField<Val, 5>;
pub type PackedExtVal = <ExtVal as ExtensionField<Val>>::ExtensionPacking;
pub type PackedExtVal3 = <ExtVal3 as ExtensionField<Val>>::ExtensionPacking;
pub type PackedExtVal5 = <ExtVal5 as ExtensionField<Val>>::ExtensionPacking;
pub type Challenger = Blake3Challenger;

/// Forwarding challenger wrapper that makes proof-of-work grinding
/// deterministic.
///
/// p3's `SerializingChallenger64::grind` races `find_any` over every
/// candidate witness, so the returned witness is whichever a rayon thread
/// reports first: a thread-race-dependent value that lands in the proof
/// bytes — and, since it is observed before the FRI query indices are
/// sampled, changes everything after it — making proofs nondeterministic
/// run to run. At 0 bits EVERY candidate passes, and the canonical ZERO is
/// returned without a search. At positive bit counts the search returns the
/// SMALLEST passing witness: candidates are checked in parallel one window
/// at a time, and a window's minimum is taken only once the whole window
/// has been checked, so no thread can resolve a candidate ahead of a lower
/// one. Transcript semantics are untouched — the witness is checked on the
/// wrapped challenger exactly as the inner grind would.
#[derive(Clone, Debug)]
pub struct DeterministicPow<C>(pub C);

/// Candidates checked per parallel window of the deterministic grind for a
/// `bits`-bit target: about a sixteenth of the `2^bits` checks such a grind
/// expects, so a low witness costs little extra work, within bounds that
/// keep a window worth splitting across threads and bounded in memory.
fn grind_window(bits: usize) -> u64 {
    (1u64 << bits.min(40)).div_ceil(16).clamp(64, 1 << 16)
}

/// Goldilocks byte-serializing Fiat-Shamir challenger backed directly by
/// streaming BLAKE3 (`Plain` or native `derive_key` domain separation).
///
/// Semantically byte-for-byte identical to
/// `DeterministicPow<SerializingChallenger64<Val, HashChallenger<u8, DomainBlake3, 32>>>`,
/// while hashing the buffered transcript prefix once into a streaming
/// [`blake3::Hasher`] before PoW grinding and cloning that hasher state per
/// candidate witness instead of re-hashing the whole transcript buffer on
/// every attempt.
#[derive(Clone, Debug)]
pub struct Blake3Challenger {
    input_buffer: Vec<u8>,
    output_buffer: Vec<u8>,
    domain: Blake3Domain,
}

impl Blake3Challenger {
    /// Creates a challenger initialized with `initial_state` under `domain`.
    pub fn new(initial_state: Vec<u8>, domain: Blake3Domain) -> Self {
        Self {
            input_buffer: initial_state,
            output_buffer: Vec::new(),
            domain,
        }
    }

    /// Creates a plain BLAKE3 challenger initialized with `initial_state`.
    pub fn from_hasher(initial_state: Vec<u8>, _hasher: Blake3) -> Self {
        Self::new(initial_state, Blake3Domain::Plain)
    }

    #[inline]
    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.output_buffer.clear();
        self.input_buffer.extend_from_slice(bytes);
    }

    #[inline]
    fn flush(&mut self) {
        let output = self.domain.hash_bytes(&self.input_buffer);
        self.input_buffer.clear();
        self.input_buffer.extend_from_slice(&output);
        self.output_buffer.clear();
        self.output_buffer.extend_from_slice(&output);
    }

    #[inline]
    fn sample_byte(&mut self) -> u8 {
        if self.output_buffer.is_empty() {
            self.flush();
        }
        self.output_buffer
            .pop()
            .expect("output buffer should be non-empty")
    }

    #[inline]
    fn sample_u64(&mut self) -> u64 {
        let bytes = core::array::from_fn(|_| self.sample_byte());
        u64::from_le_bytes(bytes)
    }
}

impl CanObserve<Val> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, value: Val) {
        self.observe_bytes(&value.to_unique_u64().to_le_bytes());
    }
}

impl<const N: usize> CanObserve<Hash<Val, u8, N>> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, values: Hash<Val, u8, N>) {
        if N > 0 {
            let bytes: [u8; N] = values.into();
            self.observe_bytes(&bytes);
        }
    }
}

impl<const N: usize> CanObserve<Hash<Val, u64, N>> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, values: Hash<Val, u64, N>) {
        for value in values {
            self.observe_bytes(&value.to_le_bytes());
        }
    }
}

impl<const N: usize> CanObserve<&MerkleCap<Val, [u8; N]>> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, cap: &MerkleCap<Val, [u8; N]>) {
        for digest in cap.roots() {
            if N > 0 {
                self.observe_bytes(digest);
            }
        }
    }
}

impl<const N: usize> CanObserve<MerkleCap<Val, [u8; N]>> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, cap: MerkleCap<Val, [u8; N]>) {
        self.observe(&cap);
    }
}

impl<const N: usize> CanObserve<&MerkleCap<Val, [u64; N]>> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, cap: &MerkleCap<Val, [u64; N]>) {
        for digest in cap.roots() {
            for value in digest {
                self.observe_bytes(&value.to_le_bytes());
            }
        }
    }
}

impl<const N: usize> CanObserve<MerkleCap<Val, [u64; N]>> for Blake3Challenger {
    #[inline]
    fn observe(&mut self, cap: MerkleCap<Val, [u64; N]>) {
        self.observe(&cap);
    }
}

impl<EF: BasedVectorSpace<Val>> CanSample<EF> for Blake3Challenger {
    fn sample(&mut self) -> EF {
        let modulus = Val::ORDER_U64;
        EF::from_basis_coefficients_fn(|_| {
            loop {
                let value = self.sample_u64();
                if value < modulus {
                    return Val::from_u64(value);
                }
            }
        })
    }
}

impl CanSampleBits<usize> for Blake3Challenger {
    fn sample_bits(&mut self, bits: usize) -> usize {
        assert!(bits < (usize::BITS as usize));
        assert!((1u64 << bits) < Val::ORDER_U64);
        let rand_u64 = self.sample_u64();
        usize::try_from(rand_u64 & ((1u64 << bits) - 1)).expect("bits < usize::BITS")
    }
}

impl CanSampleUniformBits<Val> for Blake3Challenger {
    fn sample_uniform_bits<const RESAMPLE: bool>(
        &mut self,
        bits: usize,
    ) -> Result<usize, ResamplingError> {
        Ok(self.sample_bits(bits))
    }
}

impl FieldChallenger<Val> for Blake3Challenger {}

impl CanFinalizeDigest for Blake3Challenger {
    type Digest = [u8; 32];

    fn finalize(mut self) -> Self::Digest {
        self.flush();
        self.output_buffer
            .try_into()
            .expect("BLAKE3 digest is 32 bytes")
    }
}

impl GrindingChallenger for Blake3Challenger {
    type Witness = Val;

    fn grind(&mut self, bits: usize) -> Self::Witness {
        assert!(bits < (usize::BITS as usize));
        assert!((1u64 << bits) < Val::ORDER_U64);
        if bits == 0 {
            return Val::ZERO;
        }
        let order = Val::ORDER_U64;
        #[cfg(feature = "cuda")]
        if bits >= 16
            && let Some(i) =
                crate::cuda::try_blake3_grind(self.domain, &self.input_buffer, bits, order)
        {
            let witness = Val::from_u64(i);
            assert!(
                self.check_witness(bits, witness),
                "CUDA grind witness fails its own check"
            );
            return witness;
        }
        let mask = (1u64 << bits) - 1;
        // Hash the buffered transcript prefix once; every candidate witness
        // only clones this incremental BLAKE3 state and appends its 8 bytes.
        let mut prefix = self.domain.hasher();
        prefix.update(&self.input_buffer);
        let window = grind_window(bits);
        let mut base = 0u64;
        let witness = loop {
            assert!(base < order, "no proof-of-work witness in the field");
            let end = base.saturating_add(window).min(order);
            let found = (base..end)
                .into_par_iter()
                .filter(|&i| {
                    let mut h = prefix.clone();
                    h.update(&i.to_le_bytes());
                    let digest: [u8; 32] = h.finalize().into();
                    let word = u64::from_be_bytes([
                        digest[24], digest[25], digest[26], digest[27], digest[28], digest[29],
                        digest[30], digest[31],
                    ]);
                    (word & mask) == 0
                })
                .min();
            if let Some(i) = found {
                break Val::from_u64(i);
            }
            base = end;
        };
        assert!(
            self.check_witness(bits, witness),
            "grind witness fails its own check"
        );
        witness
    }
}

impl<T, C: CanObserve<T>> CanObserve<T> for DeterministicPow<C> {
    fn observe(&mut self, value: T) {
        self.0.observe(value);
    }
}

impl<T, C: CanSample<T>> CanSample<T> for DeterministicPow<C> {
    fn sample(&mut self) -> T {
        self.0.sample()
    }
}

impl<C: CanSampleBits<usize>> CanSampleBits<usize> for DeterministicPow<C> {
    fn sample_bits(&mut self, bits: usize) -> usize {
        self.0.sample_bits(bits)
    }
}

impl<F: Field, C: FieldChallenger<F>> FieldChallenger<F> for DeterministicPow<C> {}

impl<C: GrindingChallenger> GrindingChallenger for DeterministicPow<C>
where
    C::Witness: PrimeField64,
{
    type Witness = C::Witness;

    fn grind(&mut self, bits: usize) -> Self::Witness {
        if bits == 0 {
            return Self::Witness::ZERO;
        }
        let order = Self::Witness::ORDER_U64;
        let window = grind_window(bits);
        let mut base = 0u64;
        let witness = loop {
            assert!(base < order, "no proof-of-work witness in the field");
            let end = base.saturating_add(window).min(order);
            let found = (base..end)
                .into_par_iter()
                .filter(|&i| {
                    self.0
                        .clone()
                        .check_witness(bits, Self::Witness::from_u64(i))
                })
                .min();
            if let Some(i) = found {
                break Self::Witness::from_u64(i);
            }
            base = end;
        };
        assert!(
            self.0.check_witness(bits, witness),
            "grind witness fails its own check"
        );
        witness
    }
}

#[cfg(test)]
mod grind_tests {
    use super::*;
    use p3_challenger::{GrindingChallenger, HashChallenger, SerializingChallenger64};

    fn challenger(seed: u8) -> Challenger {
        Challenger::from_hasher(vec![seed; 4], Blake3)
    }

    #[test]
    fn grind_returns_the_smallest_witness() {
        for seed in 0..4u8 {
            let bits = 10;
            let witness = challenger(seed).grind(bits);
            // No smaller candidate passes, and the chosen one does, on a
            // fresh challenger in the same state.
            let w = witness.as_canonical_u64();
            for i in 0..w {
                assert!(!challenger(seed).check_witness(bits, Val::from_u64(i)));
            }
            assert!(challenger(seed).check_witness(bits, witness));
            assert_eq!(challenger(seed).grind(bits), witness, "repeatable");
        }
    }

    #[test]
    fn grind_leaves_the_challenger_where_the_verifier_lands() {
        // The prover grinds; the verifier checks the witness. Both must
        // continue from the same state, so their next samples agree.
        let bits = 8;
        let mut prover = challenger(7);
        let witness = prover.grind(bits);
        let mut verifier = challenger(7);
        assert!(verifier.check_witness(bits, witness));
        for _ in 0..4 {
            let p: Val = prover.sample();
            let v: Val = verifier.sample();
            assert_eq!(p, v);
        }
    }

    #[test]
    fn grind_crosses_windows() {
        // At 16 bits the window holds 4096 candidates; seed 0's smallest
        // witness lies well past the first window, so the step is taken.
        let bits = 16;
        let witness = challenger(0).grind(bits);
        assert!(witness.as_canonical_u64() >= grind_window(bits));
        for i in 0..witness.as_canonical_u64() {
            assert!(!challenger(0).check_witness(bits, Val::from_u64(i)));
        }
    }

    #[test]
    fn blake3_challenger_matches_reference_serializing_challenger() {
        // Compare Blake3Challenger byte-for-byte against Plonky3's
        // DeterministicPow<SerializingChallenger64<Val, HashChallenger<u8, DomainBlake3, 32>>>
        // across plain and keyed derive_key domains, short and multi-chunk
        // (6+ KiB, matching lfp = 8 final polynomials) transcript buffers,
        // and both empty and partially drained output buffers before grinding.
        let domains = [
            Blake3Domain::Plain,
            Blake3Domain::TranscriptSingle,
            Blake3Domain::TranscriptBatch,
            Blake3Domain::ZkTranscriptSingle,
        ];
        for domain in domains {
            for &extra_elems in &[0usize, 7, 768] {
                for &presample in &[false, true] {
                    let seed = b"pow-prefix-hasher-parity-seed".to_vec();
                    let mut fast = Blake3Challenger::new(seed.clone(), domain);
                    let mut reference = DeterministicPow(SerializingChallenger64::<
                        Val,
                        HashChallenger<u8, DomainBlake3, 32>,
                    >::from_hasher(
                        seed, DomainBlake3::new(domain)
                    ));
                    for k in 0..extra_elems {
                        let v = Val::from_u64(u64::try_from(k * 97 + 13).unwrap());
                        fast.observe(v);
                        reference.observe(v);
                    }
                    if presample {
                        let a: ExtVal3 = fast.sample();
                        let b: ExtVal3 = reference.sample();
                        assert_eq!(a, b);
                    }
                    for &bits in &[0usize, 1, 9, 13] {
                        let mut f = fast.clone();
                        let mut r = reference.clone();
                        let wf = f.grind(bits);
                        let wr = r.grind(bits);
                        assert_eq!(
                            wf, wr,
                            "witness mismatch for domain={domain:?}, extra={extra_elems}, presample={presample}, bits={bits}"
                        );
                        for _ in 0..8 {
                            let sf: ExtVal3 = f.sample();
                            let sr: ExtVal3 = r.sample();
                            assert_eq!(sf, sr);
                        }
                        assert_eq!(f.sample_bits(17), r.sample_bits(17));
                    }
                }
            }
        }
    }
}
#[cfg(not(feature = "cuda"))]
pub type Mmcs = crate::p3_adapter::spill::SpillableMmcs;
#[cfg(feature = "cuda")]
pub type Mmcs = crate::cuda::mmcs::CudaMmcs;
pub type ExtMmcs = ExtensionMmcs<Val, ExtVal, Mmcs>;
#[cfg(not(feature = "cuda"))]
pub type InnerPcs = crate::p3_adapter::spill::SpillableTwoAdicFriPcs<PcsDft, ExtMmcs>;
#[cfg(feature = "cuda")]
pub type InnerPcs = crate::cuda::pcs::CudaTwoAdicFriPcs<Val, PcsDft, Mmcs, ExtMmcs>;

pub type Pcs =
    crate::p3_adapter::pcs::FriPcs<Val, ExtVal, Challenger, Dft, Mmcs, ExtMmcs, InnerPcs>;

pub type Commitment = <InnerPcs as PcsTrait<ExtVal, Challenger>>::Commitment;
pub type Domain = <InnerPcs as PcsTrait<ExtVal, Challenger>>::Domain;
pub type ProverData = <InnerPcs as PcsTrait<ExtVal, Challenger>>::ProverData;
pub type EvaluationsOnDomain<'a> =
    <InnerPcs as PcsTrait<ExtVal, Challenger>>::EvaluationsOnDomain<'a>;
pub type PcsError = <InnerPcs as PcsTrait<ExtVal, Challenger>>::Error;
pub type PcsProof = <InnerPcs as PcsTrait<ExtVal, Challenger>>::Proof;

#[cfg(feature = "cuda")]
fn cuda_coset_selectors(
    trace_domain: Domain,
    quotient_domain: Domain,
) -> crate::cuda::CudaCosetSelectors {
    let rate_bits = quotient_domain.log_size() - trace_domain.log_size();
    crate::cuda::CudaCosetSelectors {
        coset_shift: quotient_domain.shift(),
        coset_generator: quotient_domain.subgroup_generator(),
        trace_last: trace_domain.subgroup_generator().inverse(),
        vanishing_start: quotient_domain
            .shift()
            .exp_power_of_2(trace_domain.log_size()),
        vanishing_step: Val::two_adic_generator(rate_bits),
    }
}

#[cfg(feature = "cuda")]
fn cuda_ext_params<EF: crate::traits::ExtensionOf<Val>>() -> (usize, Val) {
    let ext_degree = EF::D;
    assert!(
        ext_degree == 2 || ext_degree == 3,
        "CUDA backend supports Goldilocks extension degrees 2 and 3, got {ext_degree}"
    );
    let ext_w = match EF::MODULUS {
        ExtensionModulus::Binomial { w } => w,
        ExtensionModulus::CubicTrinomial => Val::ZERO,
        ExtensionModulus::Base => panic!("CUDA backend requires an extension field"),
    };
    (ext_degree, ext_w)
}

#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
fn cuda_accelerated_quotient_values<EF>(
    circuit: &crate::system::Circuit<Val>,
    lookup_publics: &[Val],
    trace_domain: Domain,
    quotient_domain: Domain,
    preprocessed: Option<(&ProverData, usize)>,
    stage_1: (&ProverData, usize),
    stage_2: (&ProverData, usize),
    alpha: EF,
    constraint_count: usize,
) -> Option<Vec<EF>>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    if !crate::cuda::quotient_graph_supported(&circuit.graph) {
        return None;
    }
    let main = stage_1.0.resident(stage_1.1)?;
    let s2 = stage_2.0.resident(stage_2.1)?;
    let prep = match preprocessed {
        Some((data, index)) => Some(data.resident(index)?),
        None => None,
    };
    let (ext_degree, ext_w) = cuda_ext_params::<EF>();
    let qsize = quotient_domain.size();
    let selectors = cuda_coset_selectors(trace_domain, quotient_domain);
    let mut powers = Vec::with_capacity(constraint_count);
    let mut power = <EF as PrimeCharacteristicRing>::ONE;
    for _ in 0..constraint_count {
        powers.push(power);
        power *= alpha;
    }
    powers.reverse();
    let mut alpha_flat = Vec::with_capacity(ext_degree * constraint_count);
    for coordinate in 0..ext_degree {
        alpha_flat.extend(
            powers
                .iter()
                .map(|x| <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(x)[coordinate]),
        );
    }
    let n = Val::from_usize(trace_domain.size());
    let g = Val::two_adic_generator(trace_domain.size().ilog2() as usize);
    let norm = (n * g).inverse();
    let delta: Vec<Val> = (0..ext_degree)
        .map(|c| (lookup_publics[3 * ext_degree + c] - lookup_publics[2 * ext_degree + c]) * norm)
        .collect();
    let next_step = 1usize << (quotient_domain.size().ilog2() - trace_domain.size().ilog2());
    let flat = crate::cuda::quotient_values_resident(
        &circuit.graph,
        prep,
        main,
        s2,
        lookup_publics,
        selectors,
        &alpha_flat,
        &delta,
        ext_w,
        ext_degree,
        qsize,
        next_step,
        circuit.lookup_group_size,
    );
    Some(
        flat.values
            .chunks_exact(ext_degree)
            .map(|coords| {
                EF::from_basis_coefficients_slice(coords)
                    .expect("CUDA quotient coordinate count mismatch")
            })
            .collect(),
    )
}

#[cfg(feature = "cuda")]
struct CudaQuotientJob<'a> {
    circuit: &'a crate::system::Circuit<Val>,
    lookup_publics: &'a [Val],
    trace_domain: Domain,
    quotient_domain: Domain,
    preprocessed: Option<(&'a ProverData, usize)>,
    stage_1: (&'a ProverData, usize),
    stage_2: (&'a ProverData, usize),
    constraint_count: usize,
}

/// Quotient-domain rows of recomputed LDEs that do not fit on the device,
/// regenerated into host memory and kept while later quotient jobs read them.
#[cfg(feature = "cuda")]
#[derive(Default)]
struct QuotientHostPrefixes {
    prefixes: Vec<(crate::cuda::recompute::RecomputeLde, RowMajorMatrix<Val>)>,
}

/// Where a quotient job reads one of its committed matrices from.
#[cfg(feature = "cuda")]
enum QuotientSourceSlot<'a> {
    Committed(&'a ProverData, usize),
    Device(crate::cuda::CudaLde),
    Host(usize),
}

#[cfg(feature = "cuda")]
impl QuotientHostPrefixes {
    /// Runs `f` on the main, stage-2 and preprocessed sources of `input`
    /// over its first `quotient_size` LDE rows. Stored matrices are read as
    /// committed. A recomputed matrix regenerates those rows on the device
    /// when they fit beside `reserve` free bytes and into host memory
    /// otherwise; host rows are kept for the jobs in `later` that read the
    /// same LDE and dropped once none does.
    fn with_sources<'a, R>(
        &mut self,
        mmcs: &Mmcs,
        input: &CudaQuotientJob<'a>,
        later: &[&CudaQuotientJob<'_>],
        reserve: usize,
        f: impl FnOnce(
            crate::cuda::mmcs::CudaMatrixSource<'_>,
            crate::cuda::mmcs::CudaMatrixSource<'_>,
            Option<crate::cuda::mmcs::CudaMatrixSource<'_>>,
        ) -> R,
    ) -> R {
        use crate::cuda::mmcs::{CudaCommitMmcs, CudaMatrixSource};
        use p3_matrix::Matrix as _;
        let quotient_size = input.quotient_domain.size();
        fn sources_of<'b>(
            mmcs: &Mmcs,
            job: &CudaQuotientJob<'b>,
        ) -> Vec<&'b crate::cuda::recompute::RecomputeLde> {
            use crate::cuda::mmcs::CudaCommitMmcs;
            [Some(job.stage_1), Some(job.stage_2), job.preprocessed]
                .into_iter()
                .flatten()
                .filter_map(|(data, index)| mmcs.recompute_source(data, index))
                .collect()
        }
        let needed = sources_of(mmcs, input);
        let later_sources = later
            .iter()
            .flat_map(|job| sources_of(mmcs, job))
            .collect::<Vec<_>>();
        self.prefixes.retain(|(cached, prefix)| {
            prefix.height() == quotient_size
                && needed
                    .iter()
                    .chain(&later_sources)
                    .any(|source| source.same_lde(cached))
        });
        let mut slot = |(data, index): (&'a ProverData, usize)| -> QuotientSourceSlot<'a> {
            let Some(source) = mmcs.recompute_source(data, index) else {
                return QuotientSourceSlot::Committed(data, index);
            };
            if let Some(position) = self
                .prefixes
                .iter()
                .position(|(cached, _)| cached.same_lde(source))
            {
                return QuotientSourceSlot::Host(position);
            }
            let free = crate::cuda::device_memory_info(mmcs.cuda_device_id()).0;
            if let Some(lde) = source.prefix_resident(quotient_size, free.saturating_sub(reserve)) {
                return QuotientSourceSlot::Device(lde);
            }
            let started = std::time::Instant::now();
            let prefix = source.prefix_host(quotient_size);
            if crate::cuda::memory_diagnostics_enabled() {
                eprintln!(
                    "[multi-stark/cuda] quotient source regenerated to host: rows={quotient_size} width={} {:.3}s",
                    source.width(),
                    started.elapsed().as_secs_f64()
                );
            }
            self.prefixes.push((source.clone(), prefix));
            QuotientSourceSlot::Host(self.prefixes.len() - 1)
        };
        let main = slot(input.stage_1);
        let stage2 = slot(input.stage_2);
        let preprocessed = input.preprocessed.map(&mut slot);
        let prefixes = &self.prefixes;
        let with_slot =
            |slot: &QuotientSourceSlot<'_>, f: &mut dyn FnMut(CudaMatrixSource<'_>)| match slot {
                QuotientSourceSlot::Committed(data, index) => {
                    mmcs.with_matrix_source(data, *index, f);
                }
                QuotientSourceSlot::Device(lde) => f(CudaMatrixSource::Resident(lde)),
                QuotientSourceSlot::Host(position) => {
                    f(CudaMatrixSource::Host(&prefixes[*position].1));
                }
            };
        let mut f = Some(f);
        let mut out = None;
        with_slot(&main, &mut |main| {
            with_slot(&stage2, &mut |stage2| match &preprocessed {
                None => {
                    let f = f.take().expect("quotient sources visited once");
                    out = Some(f(main, stage2, None));
                }
                Some(preprocessed) => with_slot(preprocessed, &mut |preprocessed| {
                    let f = f.take().expect("quotient sources visited once");
                    out = Some(f(main, stage2, Some(preprocessed)));
                }),
            });
        });
        crate::cuda::synchronize_calling_stream(mmcs.cuda_device_id());
        out.expect("quotient sources visited")
    }
}

#[cfg(feature = "cuda")]
fn cuda_spilled_quotient_commit<EF>(
    dft: &CudaDft,
    mmcs: &Mmcs,
    log_blowup: usize,
    inputs: &[CudaQuotientJob<'_>],
    alpha: EF,
) -> Option<(Commitment, ProverData)>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    use crate::cuda::mmcs::CudaCommitMmcs;
    use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};

    let spill_dir = mmcs.spill_dir()?;
    let device_id = mmcs.cuda_device_id();
    let leaf_domain = mmcs.leaf_domain();
    let (ext_degree, ext_w) = cuda_ext_params::<EF>();
    let (keep_budget, reserve) = crate::cuda::resident_keep_budget(device_id);

    let mut height_counts = std::collections::HashMap::<usize, usize>::new();
    for input in inputs {
        let trace_height = input.quotient_domain.size() / input.circuit.quotient_degree();
        let lde_height = trace_height << log_blowup;
        *height_counts.entry(lde_height).or_insert(0) += 1;
    }

    let mut pack: Option<SpillPackWriter> = None;
    let mut resident: Vec<Option<crate::cuda::CudaLde>> = (0..inputs.len()).map(|_| None).collect();
    let mut host_matrices: Vec<Option<RowMajorMatrix<Val>>> =
        (0..inputs.len()).map(|_| None).collect();
    let mut spilled: Vec<Option<SpilledMatrix>> = (0..inputs.len()).map(|_| None).collect();
    let mut prehashed: Vec<Option<Vec<[u8; 32]>>> = (0..inputs.len()).map(|_| None).collect();
    let mut resident_bytes = 0usize;
    let mut tier1_count = 0usize;
    let mut tier2_count = 0usize;
    let mut tier3_count = 0usize;

    for (index, input) in inputs.iter().enumerate() {
        let job_started = std::time::Instant::now();
        let quotient_size = input.quotient_domain.size();
        let quotient_degree = input.circuit.quotient_degree();
        let trace_height = quotient_size / quotient_degree;
        let lde_height = trace_height
            .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
            .expect("quotient LDE height overflow");
        let is_unique = height_counts.get(&lde_height).copied() == Some(1);
        let quotient_buf = quotient_size
            .saturating_mul(ext_degree)
            .saturating_mul(size_of::<Val>());
        let selectors_buf = quotient_size.saturating_mul(4 * size_of::<Val>());
        let quotient_plan = dft.forward_plan(quotient_size, ext_degree);
        let mut staging_cap = 256usize << 20;
        let eval_needed = |cap: usize| {
            quotient_buf
                .saturating_add(selectors_buf.max(quotient_plan.scratch_bytes()))
                .saturating_add(cap.saturating_mul(2))
                .saturating_add(reserve)
        };
        let target = eval_needed(staging_cap);
        mmcs.ensure_device_headroom(input.stage_1.0, target, Some(input.stage_1.1), "quotient");
        mmcs.ensure_device_headroom(input.stage_2.0, target, Some(input.stage_2.1), "quotient");
        if let Some((data, matrix)) = input.preprocessed {
            mmcs.ensure_device_headroom(data, target, Some(matrix), "quotient");
        }
        if crate::cuda::device_memory_info(device_id).0 < target {
            mmcs.ensure_device_headroom(input.stage_1.0, target, None, "quotient");
            mmcs.ensure_device_headroom(input.stage_2.0, target, None, "quotient");
            if let Some((data, _)) = input.preprocessed {
                mmcs.ensure_device_headroom(data, target, None, "quotient");
            }
        }
        let free_now = crate::cuda::device_memory_info(device_id).0;
        if free_now < eval_needed(staging_cap) {
            staging_cap = 32usize << 20;
            if free_now < eval_needed(staging_cap) {
                return None;
            }
        }

        let selectors = cuda_coset_selectors(input.trace_domain, input.quotient_domain);
        let mut powers = Vec::with_capacity(input.constraint_count);
        let mut power = <EF as PrimeCharacteristicRing>::ONE;
        for _ in 0..input.constraint_count {
            powers.push(power);
            power *= alpha;
        }
        powers.reverse();
        let mut alpha_flat = Vec::with_capacity(ext_degree * input.constraint_count);
        for coordinate in 0..ext_degree {
            alpha_flat.extend(powers.iter().map(|value| {
                <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(value)[coordinate]
            }));
        }
        let n = Val::from_usize(trace_height);
        let generator = Val::two_adic_generator(trace_height.ilog2() as usize);
        let normalization = (n * generator).inverse();
        let delta: Vec<Val> = (0..ext_degree)
            .map(|c| {
                (input.lookup_publics[3 * ext_degree + c]
                    - input.lookup_publics[2 * ext_degree + c])
                    * normalization
            })
            .collect();
        let next_step = quotient_size / trace_height;

        let transformed = mmcs.with_matrix_source(input.stage_1.0, input.stage_1.1, |main| {
            mmcs.with_matrix_source(input.stage_2.0, input.stage_2.1, |stage2| {
                let run = |prep: Option<crate::cuda::mmcs::CudaMatrixSource<'_>>| {
                    crate::cuda::quotient_eval_blocks(
                        dft,
                        &input.circuit.graph,
                        prep,
                        main,
                        stage2,
                        input.lookup_publics,
                        selectors,
                        &alpha_flat,
                        &delta,
                        ext_w,
                        ext_degree,
                        quotient_size,
                        next_step,
                        input.circuit.lookup_group_size,
                        staging_cap,
                        true,
                    )
                    .0
                    .expect("forward_transform=true returns transformed CudaLde")
                };
                match input.preprocessed {
                    Some((data, idx)) => mmcs.with_matrix_source(data, idx, |p| run(Some(p))),
                    None => run(None),
                }
            })
        });

        let full_width = quotient_degree * ext_degree;
        let full_lde_bytes = lde_height
            .saturating_mul(full_width)
            .saturating_mul(size_of::<Val>());
        let full_lde_plan = dft.forward_plan(lde_height, full_width);
        let full_lde_needed = full_lde_bytes
            .saturating_add(full_lde_plan.scratch_bytes())
            .saturating_add(reserve);
        let free_after = crate::cuda::device_memory_info(device_id).0;
        let projected_resident = resident_bytes.saturating_add(full_lde_bytes);

        let placed_tier: &str;
        if projected_resident <= keep_budget
            && full_lde_needed.saturating_add(lde_height.saturating_mul(96)) <= free_after
        {
            let lde = crate::cuda::quotient_slice_panel_lde(
                dft,
                &transformed,
                quotient_degree,
                trace_height,
                0,
                quotient_degree,
                log_blowup,
            );
            drop(transformed);
            resident_bytes = projected_resident;
            resident[index] = Some(lde);
            tier1_count += 1;
            placed_tier = "vram";
        } else {
            let free_for_panel = crate::cuda::device_memory_info(device_id).0;
            let mut panel_chunks = 0usize;
            for c in (1..=quotient_degree).rev() {
                let pw = c * ext_degree;
                let pbytes = lde_height
                    .saturating_mul(pw)
                    .saturating_mul(size_of::<Val>());
                let pplan = dft.forward_plan(lde_height, pw);
                if pbytes
                    .saturating_add(pplan.scratch_bytes())
                    .saturating_add(reserve)
                    <= free_for_panel
                {
                    panel_chunks = c;
                    break;
                }
            }
            if panel_chunks == 0 {
                drop(transformed);
                return None;
            }
            let use_host = crate::cuda::host_spill_headroom(device_id, full_lde_bytes);
            if use_host {
                if panel_chunks == quotient_degree {
                    let panel_lde = crate::cuda::quotient_slice_panel_lde(
                        dft,
                        &transformed,
                        quotient_degree,
                        trace_height,
                        0,
                        quotient_degree,
                        log_blowup,
                    );
                    drop(transformed);
                    if is_unique {
                        prehashed[index] = crate::cuda::hash_single_resident_lde_if_admitted(
                            &panel_lde,
                            leaf_domain,
                            None,
                        );
                    }
                    host_matrices[index] = Some(panel_lde.to_row_major_matrix());
                    drop(panel_lde);
                } else {
                    let mut out =
                        RowMajorMatrix::new(Val::zero_vec(lde_height * full_width), full_width);
                    let mut chunk_start = 0usize;
                    while chunk_start < quotient_degree {
                        let cc = (quotient_degree - chunk_start).min(panel_chunks);
                        let panel_lde = crate::cuda::quotient_slice_panel_lde(
                            dft,
                            &transformed,
                            quotient_degree,
                            trace_height,
                            chunk_start,
                            cc,
                            log_blowup,
                        );
                        crate::cuda::scatter_lde_panel(
                            &mut out,
                            &panel_lde,
                            chunk_start * ext_degree,
                        );
                        drop(panel_lde);
                        chunk_start += cc;
                    }
                    drop(transformed);
                    host_matrices[index] = Some(out);
                }
                tier2_count += 1;
                placed_tier = "host";
            } else {
                let writer = pack.get_or_insert_with(|| SpillPackWriter::create(spill_dir));
                if panel_chunks == quotient_degree {
                    let panel_lde = crate::cuda::quotient_slice_panel_lde(
                        dft,
                        &transformed,
                        quotient_degree,
                        trace_height,
                        0,
                        quotient_degree,
                        log_blowup,
                    );
                    drop(transformed);
                    if is_unique {
                        prehashed[index] = crate::cuda::hash_single_resident_lde_if_admitted(
                            &panel_lde,
                            leaf_domain,
                            None,
                        );
                    }
                    spilled[index] = Some(panel_lde.spill_to_pack(writer));
                    drop(panel_lde);
                } else {
                    let mut panels = Vec::new();
                    let mut chunk_start = 0usize;
                    while chunk_start < quotient_degree {
                        let cc = (quotient_degree - chunk_start).min(panel_chunks);
                        let panel_lde = crate::cuda::quotient_slice_panel_lde(
                            dft,
                            &transformed,
                            quotient_degree,
                            trace_height,
                            chunk_start,
                            cc,
                            log_blowup,
                        );
                        panels.push(panel_lde.spill_panel_to_pack(writer));
                        drop(panel_lde);
                        chunk_start += cc;
                    }
                    drop(transformed);
                    spilled[index] = Some(SpilledMatrix::from_panels(lde_height, panels));
                }
                tier3_count += 1;
                placed_tier = "nvme";
            }
        }
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] spilled quotient job {index} complete: {:.3}s (tier={placed_tier})",
                job_started.elapsed().as_secs_f64()
            );
        }
    }

    if let Some(writer) = &mut pack {
        writer.flush();
    }
    let merkle_started = std::time::Instant::now();
    let count = inputs.len();
    let out = mmcs.commit_cuda_mixed_spilled(
        resident,
        host_matrices,
        spilled,
        prehashed,
        (0..count).map(|_| None).collect(),
        Vec::new(),
    );
    if crate::cuda::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] quotient commit: mats={count} tier1_vram={tier1_count} tier2_host={tier2_count} tier3_nvme={tier3_count} merkle={:.3}s",
            merkle_started.elapsed().as_secs_f64()
        );
    }
    Some(out)
}

/// Commits the quotient keeping each circuit's quotient chunks only as their
/// evaluations over the trace coset, regenerating the committed LDE from
/// them whenever it is read, for quotients whose LDEs fit neither on the
/// device nor in host memory. Returns `None` when the device cannot hold one
/// job's evaluation, so the caller falls back to the portable quotient.
#[cfg(feature = "cuda")]
fn cuda_recompute_quotient_commit<'a, EF>(
    dft: &CudaDft,
    mmcs: &Mmcs,
    log_blowup: usize,
    inputs: &[CudaQuotientJob<'a>],
    alpha: EF,
) -> Option<(Commitment, ProverData)>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    use crate::cuda::mmcs::CudaCommitMmcs;
    use crate::cuda::recompute::{CommittedLde, RecomputeLde};
    use p3_matrix::Matrix as _;
    use p3_matrix::bitrev::BitReversibleMatrix as _;

    let started = std::time::Instant::now();
    let device_id = mmcs.cuda_device_id();
    let (ext_degree, ext_w) = cuda_ext_params::<EF>();
    let (_, reserve) = crate::cuda::resident_keep_budget(device_id);
    let any_exceeds_domain = inputs.iter().any(|input| {
        let trace_height = input.quotient_domain.size() / input.circuit.quotient_degree();
        crate::cuda::recompute::lde_exceeds_ntt_domain(trace_height, log_blowup)
    });
    let total_quotient_lde_bytes: usize = inputs
        .iter()
        .map(|input| {
            let quotient_degree = input.circuit.quotient_degree();
            let trace_height = input.quotient_domain.size() / quotient_degree;
            (trace_height << log_blowup)
                .saturating_mul(quotient_degree * ext_degree)
                .saturating_mul(size_of::<Val>())
        })
        .sum();
    let max_lde_height: usize = inputs
        .iter()
        .map(|input| {
            let trace_height = input.quotient_domain.size() / input.circuit.quotient_degree();
            trace_height << log_blowup
        })
        .max()
        .unwrap_or(0);
    let max_panel_scratch: usize = if any_exceeds_domain {
        usize::MAX
    } else {
        inputs
            .iter()
            .map(|input| {
                let quotient_degree = input.circuit.quotient_degree();
                let trace_height = input.quotient_domain.size() / quotient_degree;
                let lde_height = trace_height << log_blowup;
                let plan = dft.forward_plan(lde_height, quotient_degree * ext_degree);
                let quotient_buf = input
                    .quotient_domain
                    .size()
                    .saturating_mul(ext_degree)
                    .saturating_mul(size_of::<Val>());
                plan.scratch_bytes().saturating_add(quotient_buf)
            })
            .max()
            .unwrap_or(0)
    };
    let max_eval_overhead: usize = inputs
        .iter()
        .map(|input| {
            let quotient_size = input.quotient_domain.size();
            let quotient_degree = input.circuit.quotient_degree();
            let trace_height = quotient_size / quotient_degree;
            let quotient_buf = quotient_size
                .saturating_mul(ext_degree)
                .saturating_mul(size_of::<Val>());
            let selectors_buf = quotient_size.saturating_mul(4 * size_of::<Val>());
            let quotient_plan = dft.forward_plan(quotient_size, ext_degree);
            let chunks_bytes = trace_height
                .saturating_mul(quotient_degree * ext_degree)
                .saturating_mul(size_of::<Val>());
            quotient_buf
                .saturating_add(selectors_buf.max(quotient_plan.scratch_bytes()))
                .saturating_add(chunks_bytes)
                .saturating_add(reserve)
                .saturating_add(2usize << 30)
        })
        .max()
        .unwrap_or(0);
    let max_regenerated_block_bytes: usize = inputs
        .iter()
        .map(|input| {
            let sources: Vec<crate::cuda::QuotientBlockSource<'_>> =
                [Some(input.stage_1), Some(input.stage_2), input.preprocessed]
                    .into_iter()
                    .flatten()
                    .filter_map(|(data, matrix)| {
                        mmcs.recompute_source(data, matrix)
                            .map(crate::cuda::QuotientBlockSource::Regenerated)
                    })
                    .collect();
            crate::cuda::quotient_regenerated_block_bytes(&sources)
        })
        .max()
        .unwrap_or(0);
    let resident_tree_bytes = max_lde_height.saturating_mul(96);
    let (free_initial, _) = crate::cuda::device_memory_info(device_id);
    #[cfg(test)]
    let force_recompute_output =
        crate::cuda::recompute::FORCE_HOST_PREFIXES.with(std::cell::Cell::get)
            || crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(std::cell::Cell::get);
    #[cfg(not(test))]
    let force_recompute_output = false;
    // Keep all quotient LDEs resident on GPU when they fit alongside the Merkle
    // tree, panel transform scratch, worst-case regenerated block + evaluation
    // overhead, and FRI headroom, avoiding D2H/H2D round trips and CPU bit-reversal.
    let keep_resident = !force_recompute_output
        && !any_exceeds_domain
        && total_quotient_lde_bytes
            .saturating_add(resident_tree_bytes)
            .saturating_add(max_regenerated_block_bytes)
            .saturating_add(
                max_panel_scratch
                    .saturating_add(reserve)
                    .saturating_add(4usize << 30)
                    .max(max_eval_overhead),
            )
            <= free_initial;
    let mut remaining_resident_bytes = total_quotient_lde_bytes;
    let mut host_prefixes = QuotientHostPrefixes::default();
    // Quotient-domain prefixes of regenerated sources kept on the device
    // while this or a later job reads them, such as a preprocessed table that
    // several circuits share: one transform and one trace upload each,
    // rather than one per coset block and job. A prefix serves any job whose
    // quotient domain is no longer than it.
    let mut device_prefixes: Vec<(RecomputeLde, crate::cuda::CudaLde)> = Vec::new();
    let mut shared_trace_holds: Vec<(RecomputeLde, crate::cuda::recompute::DeviceTraceHold)> =
        Vec::new();
    let mut ldes = Vec::with_capacity(if keep_resident { 0 } else { inputs.len() });
    let mut resident_ldes = Vec::with_capacity(if keep_resident { inputs.len() } else { 0 });
    for (index, input) in inputs.iter().enumerate() {
        let job_started = std::time::Instant::now();
        let quotient_size = input.quotient_domain.size();
        let quotient_degree = input.circuit.quotient_degree();
        let trace_height = quotient_size / quotient_degree;
        let quotient_buf = quotient_size
            .saturating_mul(ext_degree)
            .saturating_mul(size_of::<Val>());
        let selectors_buf = quotient_size.saturating_mul(4 * size_of::<Val>());
        let quotient_plan = dft.forward_plan(quotient_size, ext_degree);
        let chunks_bytes = trace_height
            .saturating_mul(quotient_degree * ext_degree)
            .saturating_mul(size_of::<Val>());
        let eval_needed = |staging_cap: usize| {
            quotient_buf
                .saturating_add(selectors_buf.max(quotient_plan.scratch_bytes()))
                .saturating_add(chunks_bytes)
                .saturating_add(staging_cap.saturating_mul(2))
                .saturating_add(reserve)
        };
        let reads = |job: &CudaQuotientJob<'a>, cached: &RecomputeLde| {
            [Some(job.stage_1), Some(job.stage_2), job.preprocessed]
                .into_iter()
                .flatten()
                .any(|(data, matrix)| {
                    mmcs.recompute_source(data, matrix)
                        .is_some_and(|source| source.same_lde(cached))
                })
        };
        // A prefix this job reads but too short for its quotient domain is
        // dropped rather than held beside the longer one built below.
        device_prefixes.retain(|(cached, prefix)| {
            (prefix.height() >= quotient_size || !reads(input, cached))
                && inputs[index..].iter().any(|job| reads(job, cached))
        });
        shared_trace_holds.retain(|(cached, _)| {
            !device_prefixes
                .iter()
                .any(|(prefixed, prefix)| prefixed.same_lde(cached) && prefix.height() >= quotient_size)
                && inputs[index..].iter().any(|job| reads(job, cached))
        });
        let mut staging_cap = 256usize << 20;
        let target = eval_needed(staging_cap);
        mmcs.ensure_device_headroom(input.stage_1.0, target, Some(input.stage_1.1), "quotient");
        mmcs.ensure_device_headroom(input.stage_2.0, target, Some(input.stage_2.1), "quotient");
        if let Some((data, matrix)) = input.preprocessed {
            mmcs.ensure_device_headroom(data, target, Some(matrix), "quotient");
        }
        let mut free_now = crate::cuda::device_memory_info(device_id).0;
        if free_now < eval_needed(staging_cap) {
            staging_cap = 32usize << 20;
            if free_now < eval_needed(staging_cap) && !shared_trace_holds.is_empty() {
                shared_trace_holds.clear();
                free_now = crate::cuda::device_memory_info(device_id).0;
            }
            if free_now < eval_needed(staging_cap) && !device_prefixes.is_empty() {
                device_prefixes.clear();
                free_now = crate::cuda::device_memory_info(device_id).0;
            }
            if free_now < eval_needed(staging_cap) {
                return None;
            }
        }

        let selectors = cuda_coset_selectors(input.trace_domain, input.quotient_domain);
        let mut powers = Vec::with_capacity(input.constraint_count);
        let mut power = <EF as PrimeCharacteristicRing>::ONE;
        for _ in 0..input.constraint_count {
            powers.push(power);
            power *= alpha;
        }
        powers.reverse();
        let mut alpha_flat = Vec::with_capacity(ext_degree * input.constraint_count);
        for coordinate in 0..ext_degree {
            alpha_flat.extend(powers.iter().map(|value| {
                <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(value)[coordinate]
            }));
        }
        let n = Val::from_usize(trace_height);
        let generator = Val::two_adic_generator(trace_height.ilog2() as usize);
        let normalization = (n * generator).inverse();
        let delta: Vec<Val> = (0..ext_degree)
            .map(|c| {
                (input.lookup_publics[3 * ext_degree + c]
                    - input.lookup_publics[2 * ext_degree + c])
                    * normalization
            })
            .collect();
        let next_step = quotient_size / trace_height;

        let has_prefix = |prefixes: &[(RecomputeLde, crate::cuda::CudaLde)],
                          source: &RecomputeLde| {
            prefixes
                .iter()
                .any(|(cached, prefix)| cached.same_lde(source) && prefix.height() >= quotient_size)
        };
        let block_source = |(data, matrix): (&'a ProverData, usize)| {
            if let Some(source) = mmcs.recompute_source(data, matrix) {
                Some(crate::cuda::QuotientBlockSource::Regenerated(source))
            } else {
                mmcs.resident_matrix(data, matrix)
                    .map(crate::cuda::QuotientBlockSource::Resident)
            }
        };
        let block_sources = (
            block_source(input.stage_1),
            block_source(input.stage_2),
            input.preprocessed.map(block_source),
        );
        let regenerated = match block_sources {
            (Some(main), Some(stage2), None | Some(Some(_))) => {
                let preprocessed = block_sources.2.flatten();
                let unprefixed_block_bytes =
                    |prefixes: &[(RecomputeLde, crate::cuda::CudaLde)]| {
                        let active: Vec<_> = [Some(main), Some(stage2), preprocessed]
                            .into_iter()
                            .flatten()
                            .filter(|s| match s {
                                crate::cuda::QuotientBlockSource::Regenerated(r) => {
                                    !has_prefix(prefixes, r)
                                }
                                crate::cuda::QuotientBlockSource::Resident(_) => true,
                            })
                            .collect();
                        crate::cuda::quotient_regenerated_block_bytes(&active)
                    };
                let mut needed = eval_needed(0)
                    .saturating_add(unprefixed_block_bytes(&device_prefixes))
                    .saturating_add(2usize << 30);
                if crate::cuda::device_memory_info(device_id).0 < needed {
                    if !shared_trace_holds.is_empty() {
                        shared_trace_holds.clear();
                    }
                    if crate::cuda::device_memory_info(device_id).0 < needed
                        && !device_prefixes.is_empty()
                    {
                        device_prefixes.clear();
                        needed = eval_needed(0)
                            .saturating_add(unprefixed_block_bytes(&device_prefixes))
                            .saturating_add(2usize << 30);
                    }
                    if crate::cuda::device_memory_info(device_id).0 < needed {
                        for (data, matrix) in
                            [Some(input.stage_1), Some(input.stage_2), input.preprocessed]
                                .into_iter()
                                .flatten()
                        {
                            mmcs.ensure_device_headroom(data, needed, Some(matrix), "quotient");
                        }
                    }
                    if crate::cuda::device_memory_info(device_id).0 < needed {
                        mmcs.ensure_device_headroom(input.stage_2.0, needed, None, "quotient");
                    }
                }
                #[cfg(test)]
                let forced_prefixes =
                    crate::cuda::recompute::FORCE_HOST_PREFIXES.with(std::cell::Cell::get);
                #[cfg(not(test))]
                let forced_prefixes = false;
                (!forced_prefixes && crate::cuda::device_memory_info(device_id).0 >= needed)
                    .then_some((main, stage2, preprocessed))
            }
            _ => None,
        };
        #[cfg(test)]
        let blocks_only = crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(std::cell::Cell::get);
        #[cfg(not(test))]
        let blocks_only = false;
        if let Some((main, stage2, preprocessed)) = regenerated
            && !blocks_only
        {
            let sources = [Some(main), Some(stage2), preprocessed]
                .into_iter()
                .flatten()
                .collect::<Vec<_>>();
            let resident_reserve = if keep_resident {
                remaining_resident_bytes
                    .saturating_add(resident_tree_bytes)
                    .saturating_add(4usize << 30)
            } else {
                0
            };
            // Only cache quotient-domain prefixes for sources shared with a later job
            // (e.g. a shared preprocessed table), and exclude the source's own block
            // bytes since promotion replaces its regenerated block with the prefix.
            for source in &sources {
                if let crate::cuda::QuotientBlockSource::Regenerated(source) = *source
                    && !has_prefix(&device_prefixes, source)
                    && inputs[index + 1..].iter().any(|job| reads(job, source))
                {
                    let other_sources: Vec<_> = sources
                        .iter()
                        .copied()
                        .filter(|other| match *other {
                            crate::cuda::QuotientBlockSource::Regenerated(r) => {
                                !r.same_lde(source) && !has_prefix(&device_prefixes, r)
                            }
                            crate::cuda::QuotientBlockSource::Resident(_) => true,
                        })
                        .collect();
                    let needed = eval_needed(0)
                        .saturating_add(crate::cuda::quotient_regenerated_block_bytes(
                            &other_sources,
                        ))
                        .saturating_add(resident_reserve);
                    let free = crate::cuda::device_memory_info(device_id).0;
                    if let Some(prefix) =
                        source.prefix_resident(quotient_size, free.saturating_sub(needed))
                    {
                        shared_trace_holds.retain(|(cached, _)| !cached.same_lde(source));
                        device_prefixes.push((source.clone(), prefix));
                    }
                }
            }
        }
        fn prefixed<'b>(
            source: crate::cuda::QuotientBlockSource<'b>,
            prefixes: &'b [(RecomputeLde, crate::cuda::CudaLde)],
            quotient_size: usize,
        ) -> crate::cuda::QuotientBlockSource<'b> {
            match source {
                crate::cuda::QuotientBlockSource::Regenerated(regenerated) => prefixes
                    .iter()
                    .find(|(cached, prefix)| {
                        cached.same_lde(regenerated) && prefix.height() >= quotient_size
                    })
                    .map_or(source, |(_, prefix)| {
                        crate::cuda::QuotientBlockSource::Resident(prefix)
                    }),
                resident @ crate::cuda::QuotientBlockSource::Resident(_) => resident,
            }
        }
        let regenerated = regenerated.map(|(main, stage2, preprocessed)| {
            (
                prefixed(main, &device_prefixes, quotient_size),
                prefixed(stage2, &device_prefixes, quotient_size),
                preprocessed.map(|source| prefixed(source, &device_prefixes, quotient_size)),
            )
        });
        // Each coset block regenerates from the whole trace: keep regenerated
        // traces on the device for the job (and across later jobs for shared
        // sources whose quotient-domain prefix did not fit).
        let holds = regenerated
            .as_ref()
            .map_or_else(Vec::new, |(main, stage2, preprocessed)| {
                let sources = [Some(*main), Some(*stage2), *preprocessed]
                    .into_iter()
                    .flatten()
                    .collect::<Vec<_>>();
                let needed = eval_needed(0)
                    .saturating_add(crate::cuda::quotient_regenerated_block_bytes(&sources));
                let mut job_holds = Vec::new();
                for source in sources {
                    if let crate::cuda::QuotientBlockSource::Regenerated(source) = source {
                        if shared_trace_holds
                            .iter()
                            .any(|(cached, _)| cached.same_lde(source))
                        {
                            continue;
                        }
                        let free = crate::cuda::device_memory_info(device_id).0;
                        if let Some(hold) = source.hold_device_trace(free.saturating_sub(needed)) {
                            if inputs[index + 1..].iter().any(|job| reads(job, source)) {
                                shared_trace_holds.push((source.clone(), hold));
                            } else {
                                job_holds.push(hold);
                            }
                        }
                    }
                }
                job_holds
            });
        let later = inputs[index + 1..].iter().collect::<Vec<_>>();
        let transformed = if let Some((main, stage2, preprocessed)) = regenerated {
            crate::cuda::quotient_eval_regenerated(
                dft,
                &input.circuit.graph,
                preprocessed,
                main,
                stage2,
                input.lookup_publics,
                selectors,
                &alpha_flat,
                &delta,
                ext_w,
                ext_degree,
                quotient_size,
                next_step,
                input.circuit.lookup_group_size,
            )
        } else {
            host_prefixes.with_sources(
                mmcs,
                input,
                &later,
                eval_needed(staging_cap),
                |main, stage2, preprocessed| {
                    crate::cuda::quotient_eval_blocks(
                        dft,
                        &input.circuit.graph,
                        preprocessed,
                        main,
                        stage2,
                        input.lookup_publics,
                        selectors,
                        &alpha_flat,
                        &delta,
                        ext_w,
                        ext_degree,
                        quotient_size,
                        next_step,
                        input.circuit.lookup_group_size,
                        staging_cap,
                        true,
                    )
                    .0
                    .expect("forward_transform=true returns transformed CudaLde")
                },
            )
        };
        // With no added bits, the committed LDE's chunk panel is its first
        // trace-height rows: the chunks over the trace coset `g·H`, in
        // bit-reversed order. Over `H` that trace is the polynomial
        // `c(g·x)`, whose LDE with shift one is the committed LDE.
        let evaluated = job_started.elapsed();
        let held_traces = holds.len();
        drop(holds);
        if keep_resident {
            let lde_height = trace_height << log_blowup;
            let lde_bytes = lde_height
                .saturating_mul(quotient_degree * ext_degree)
                .saturating_mul(size_of::<Val>());
            let slice_plan = dft.forward_plan(lde_height, quotient_degree * ext_degree);
            let slice_needed = lde_bytes
                .saturating_add(slice_plan.scratch_bytes())
                .saturating_add(reserve);
            if crate::cuda::device_memory_info(device_id).0 < slice_needed {
                shared_trace_holds.clear();
                if crate::cuda::device_memory_info(device_id).0 < slice_needed {
                    device_prefixes.clear();
                }
            }
            let lde = crate::cuda::quotient_slice_panel_lde(
                dft,
                &transformed,
                quotient_degree,
                trace_height,
                0,
                quotient_degree,
                log_blowup,
            );
            drop(transformed);
            remaining_resident_bytes = remaining_resident_bytes.saturating_sub(lde_bytes);
            resident_ldes.push(lde);
        } else {
            let chunks = crate::cuda::quotient_slice_panel_lde(
                dft,
                &transformed,
                quotient_degree,
                trace_height,
                0,
                quotient_degree,
                0,
            );
            drop(transformed);
            let trace = chunks
                .to_row_major_matrix()
                .bit_reverse_rows()
                .to_row_major_matrix();
            drop(chunks);
            ldes.push(CommittedLde::Recompute(RecomputeLde::new(
                dft.clone(),
                std::sync::Arc::new(trace),
                Val::ONE,
                log_blowup,
            )));
        }
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] recomputed quotient job {index} complete: {:.3}s (evaluate {:.3}s, held traces {held_traces}, resident={keep_resident})",
                job_started.elapsed().as_secs_f64(),
                evaluated.as_secs_f64()
            );
        }
    }
    drop(shared_trace_holds);
    drop(device_prefixes);
    drop(host_prefixes);
    let merkle_started = std::time::Instant::now();
    let out = if keep_resident {
        mmcs.commit_cuda_spillable(resident_ldes)
    } else {
        mmcs.commit_recompute_storage(ldes)
    };
    if crate::cuda::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] recomputed quotient commit: mats={} resident={keep_resident} merkle={:.3}s total={:.3}s",
            inputs.len(),
            merkle_started.elapsed().as_secs_f64(),
            started.elapsed().as_secs_f64()
        );
    }
    Some(out)
}

#[cfg(feature = "cuda")]
fn cuda_accelerated_quotient_commit<EF>(
    dft: &CudaDft,
    mmcs: &Mmcs,
    log_blowup: usize,
    storage: crate::cuda::LdeStorage,
    inputs: &[CudaQuotientJob<'_>],
    alpha: EF,
) -> Option<(Commitment, ProverData)>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    use crate::cuda::mmcs::CudaCommitMmcs;

    if inputs
        .iter()
        .any(|input| !crate::cuda::quotient_graph_supported(&input.circuit.graph))
    {
        return None;
    }
    let any_spilled_source = inputs.iter().any(|input| {
        mmcs.spilled_matrices(input.stage_1.0)[input.stage_1.1].is_some()
            || mmcs.spilled_matrices(input.stage_2.0)[input.stage_2.1].is_some()
            || input
                .preprocessed
                .is_some_and(|(d, idx)| mmcs.spilled_matrices(d)[idx].is_some())
    });
    if any_spilled_source {
        return cuda_spilled_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
    }
    let (ext_degree, ext_w) = cuda_ext_params::<EF>();
    let (_, total_device_bytes) = crate::cuda::device_memory_info(mmcs.cuda_device_id());
    if mmcs.spill_dir().is_none()
        && match storage {
            crate::cuda::LdeStorage::Stored => false,
            crate::cuda::LdeStorage::Recompute => true,
            crate::cuda::LdeStorage::Auto => {
                // Without a spill directory the quotient LDEs must stay on
                // the device. Regenerate them instead when they could never
                // fit there, or when a source is itself regenerated: its
                // quotient-domain rows are then regenerated one coset block
                // at a time on the device.
                let output_bytes: usize = inputs
                    .iter()
                    .map(|input| {
                        let quotient_degree = input.circuit.quotient_degree();
                        let trace_height = input.quotient_domain.size() / quotient_degree;
                        (trace_height << log_blowup)
                            .saturating_mul(quotient_degree * ext_degree)
                            .saturating_mul(size_of::<Val>())
                    })
                    .sum();
                let (keep_budget, _) = crate::cuda::resident_keep_budget(mmcs.cuda_device_id());
                let sources_recomputed = inputs.iter().any(|input| {
                    [Some(input.stage_1), Some(input.stage_2), input.preprocessed]
                        .into_iter()
                        .flatten()
                        .any(|(data, matrix)| mmcs.recompute_source(data, matrix).is_some())
                });
                let exceeds_domain = inputs.iter().any(|input| {
                    let trace_height =
                        input.quotient_domain.size() / input.circuit.quotient_degree();
                    crate::cuda::recompute::lde_exceeds_ntt_domain(trace_height, log_blowup)
                });
                sources_recomputed
                    || exceeds_domain
                    || (output_bytes > keep_budget && output_bytes > total_device_bytes / 2)
            }
        }
    {
        return cuda_recompute_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
    }
    if mmcs.spill_dir().is_some() {
        let total_output: usize = inputs
            .iter()
            .map(|input| {
                let quotient_degree = input.circuit.quotient_degree();
                let trace_height = input.quotient_domain.size() / quotient_degree;
                let lde_height = u32::try_from(log_blowup)
                    .ok()
                    .and_then(|shift| trace_height.checked_shl(shift))
                    .unwrap_or(usize::MAX);
                lde_height
                    .saturating_mul(quotient_degree * ext_degree)
                    .saturating_mul(size_of::<Val>())
            })
            .sum();
        let (keep_budget, _) = crate::cuda::resident_keep_budget(mmcs.cuda_device_id());
        if total_output > keep_budget {
            return cuda_spilled_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
        }
    }
    let matrix_width = |data: &ProverData, index: usize| {
        let dimensions = mmcs.matrix_dimensions(data);
        dimensions
            .get(index)
            .expect("matrix index out of bounds")
            .width
    };
    let staging_bytes = |input: &CudaQuotientJob<'_>| {
        let mut host_width = 0usize;
        for (data, index) in [Some(input.stage_1), Some(input.stage_2), input.preprocessed]
            .into_iter()
            .flatten()
        {
            if !mmcs.is_matrix_cuda_resident(data, index) {
                host_width = host_width.saturating_add(matrix_width(data, index));
            }
        }
        if host_width == 0 {
            return 0;
        }
        let row_bytes = host_width
            .saturating_mul(2)
            .saturating_mul(size_of::<Val>());
        let per_buffer = input
            .quotient_domain
            .size()
            .saturating_mul(row_bytes)
            .min(512usize << 20);
        2usize.saturating_mul(per_buffer)
    };
    let mut quotient_jobs = inputs
        .iter()
        .enumerate()
        .map(|(index, input)| {
            let quotient_size = input.quotient_domain.size();
            let quotient_degree = input.circuit.quotient_degree();
            let trace_height = quotient_size / quotient_degree;
            let lde_height = trace_height
                .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
                .unwrap_or(usize::MAX);
            let (output_bytes, kernel_workspace) = crate::cuda::quotient_lde_memory_upper_bound(
                &input.circuit.graph,
                input.lookup_publics.len(),
                input.constraint_count,
                quotient_size,
                quotient_degree,
                log_blowup,
                ext_degree,
                input.circuit.lookup_group_size,
            );
            let current_staging = staging_bytes(input);
            let constant_bytes = quotient_degree.saturating_mul(size_of::<Val>());
            let quotient_plan = dft.forward_plan(quotient_size, ext_degree);
            let lde_plan = dft.forward_plan(lde_height, ext_degree * quotient_degree);
            let kernel_workspace = kernel_workspace
                .saturating_add(quotient_plan.scratch_bytes().max(lde_plan.scratch_bytes()));
            (
                index,
                output_bytes,
                kernel_workspace,
                constant_bytes,
                current_staging
                    .saturating_add(kernel_workspace)
                    .saturating_add(output_bytes)
                    .saturating_add(constant_bytes),
                lde_height,
            )
        })
        .collect::<Vec<_>>();
    quotient_jobs.sort_unstable_by_key(|&(index, _, _, _, peak, _)| {
        let input = &inputs[index];
        let ready = [Some(input.stage_1), Some(input.stage_2), input.preprocessed]
            .into_iter()
            .flatten()
            .all(|(data, matrix)| mmcs.is_matrix_source_ready(data, matrix));
        (!ready, core::cmp::Reverse(peak))
    });
    let accumulated_output = quotient_jobs
        .iter()
        .map(|&(_, output, _, _, _, _)| output)
        .sum::<usize>();
    let max_lde_height = quotient_jobs
        .iter()
        .map(|&(_, _, _, _, _, lde_height)| lde_height)
        .max()
        .unwrap_or(0);
    if crate::cuda::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] quotient jobs={} output={}",
            quotient_jobs.len(),
            accumulated_output,
        );
    }

    let build_alpha_delta = |input: &CudaQuotientJob<'_>| -> (Vec<Val>, Vec<Val>) {
        let mut powers = Vec::with_capacity(input.constraint_count);
        let mut power = <EF as PrimeCharacteristicRing>::ONE;
        for _ in 0..input.constraint_count {
            powers.push(power);
            power *= alpha;
        }
        powers.reverse();
        let mut alpha_flat = Vec::with_capacity(ext_degree * input.constraint_count);
        for coordinate in 0..ext_degree {
            alpha_flat.extend(powers.iter().map(|value| {
                <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(value)[coordinate]
            }));
        }
        let trace_size = input.trace_domain.size();
        let n = Val::from_usize(trace_size);
        let generator = Val::two_adic_generator(trace_size.ilog2() as usize);
        let normalization = (n * generator).inverse();
        let delta: Vec<Val> = (0..ext_degree)
            .map(|c| {
                (input.lookup_publics[3 * ext_degree + c]
                    - input.lookup_publics[2 * ext_degree + c])
                    * normalization
            })
            .collect();
        (alpha_flat, delta)
    };

    let defer_ntts = log_blowup >= 1;
    let mut ldes = (0..inputs.len()).map(|_| None).collect::<Vec<_>>();
    let mut remaining_jobs = Vec::with_capacity(quotient_jobs.len());
    if defer_ntts {
        type BatchKey = (usize, usize, u64, u64, u64, u64, u64);
        type JobTuple = (usize, usize, usize, usize, usize, usize);
        let mut resident_groups: std::collections::BTreeMap<
            BatchKey,
            (crate::cuda::CudaCosetSelectors, Vec<JobTuple>),
        > = std::collections::BTreeMap::new();
        for job in quotient_jobs {
            let input = &inputs[job.0];
            let all_resident = mmcs
                .resident_matrix(input.stage_1.0, input.stage_1.1)
                .is_some()
                && mmcs
                    .resident_matrix(input.stage_2.0, input.stage_2.1)
                    .is_some()
                && input
                    .preprocessed
                    .is_none_or(|(data, idx)| mmcs.resident_matrix(data, idx).is_some());
            if all_resident {
                let quotient_size = input.quotient_domain.size();
                let next_step = quotient_size / input.trace_domain.size();
                let selectors = cuda_coset_selectors(input.trace_domain, input.quotient_domain);
                let key = (
                    quotient_size,
                    next_step,
                    selectors.coset_shift.as_canonical_u64(),
                    selectors.coset_generator.as_canonical_u64(),
                    selectors.trace_last.as_canonical_u64(),
                    selectors.vanishing_start.as_canonical_u64(),
                    selectors.vanishing_step.as_canonical_u64(),
                );
                resident_groups
                    .entry(key)
                    .or_insert_with(|| (selectors, Vec::new()))
                    .1
                    .push(job);
            } else {
                remaining_jobs.push(job);
            }
        }
        for ((quotient_size, next_step, ..), (selectors, group_jobs)) in
            resident_groups.into_iter().rev()
        {
            if group_jobs.len() < 2 {
                remaining_jobs.extend(group_jobs);
                continue;
            }
            let mut cursor = 0usize;
            while cursor < group_jobs.len() {
                let free_bytes = crate::cuda::device_memory_info(mmcs.cuda_device_id()).0;
                let mut end = cursor;
                let mut batch_output = 0usize;
                let mut batch_max_workspace = 0usize;
                let mut batch_meta = 0usize;
                while end < group_jobs.len() {
                    let (index, output_bytes, kernel_workspace, constant_bytes, _, _) =
                        group_jobs[end];
                    let input = &inputs[index];
                    let item_meta = input
                        .circuit
                        .graph
                        .nodes
                        .len()
                        .saturating_mul(64)
                        .saturating_add(
                            input
                                .constraint_count
                                .saturating_mul(ext_degree)
                                .saturating_mul(size_of::<Val>()),
                        )
                        .saturating_add(input.lookup_publics.len().saturating_mul(size_of::<Val>()))
                        .saturating_add(constant_bytes);
                    let next_output = batch_output.saturating_add(output_bytes);
                    let next_workspace = batch_max_workspace.max(kernel_workspace);
                    let next_meta = batch_meta.saturating_add(item_meta);
                    let target = next_output
                        .saturating_add(next_workspace)
                        .saturating_add(next_meta)
                        .saturating_add(total_device_bytes / 64);
                    if target > free_bytes {
                        break;
                    }
                    batch_output = next_output;
                    batch_max_workspace = next_workspace;
                    batch_meta = next_meta;
                    end += 1;
                }
                if end - cursor < 2 {
                    remaining_jobs.push(group_jobs[cursor]);
                    cursor += 1;
                    continue;
                }
                let batch_started = std::time::Instant::now();
                let slice = &group_jobs[cursor..end];
                let alpha_deltas: Vec<(Vec<Val>, Vec<Val>)> = slice
                    .iter()
                    .map(|&(index, ..)| build_alpha_delta(&inputs[index]))
                    .collect();
                let batch_items: Vec<crate::cuda::CudaQuotientEvalItem<'_>> = slice
                    .iter()
                    .zip(&alpha_deltas)
                    .map(|(&(index, ..), (alpha_flat, delta))| {
                        let input = &inputs[index];
                        crate::cuda::CudaQuotientEvalItem {
                            graph: &input.circuit.graph,
                            preprocessed: input.preprocessed.map(|(data, idx)| {
                                mmcs.resident_matrix(data, idx)
                                    .expect("resident preprocessed matrix missing")
                            }),
                            main: mmcs
                                .resident_matrix(input.stage_1.0, input.stage_1.1)
                                .expect("resident stage1 matrix missing"),
                            stage2: mmcs
                                .resident_matrix(input.stage_2.0, input.stage_2.1)
                                .expect("resident stage2 matrix missing"),
                            publics: input.lookup_publics,
                            alpha: alpha_flat,
                            delta,
                            group_size: input.circuit.lookup_group_size,
                            quotient_degree: input.circuit.quotient_degree(),
                        }
                    })
                    .collect();
                let batch_ldes = crate::cuda::quotient_eval_batch_resident(
                    dft,
                    &batch_items,
                    selectors,
                    ext_w,
                    ext_degree,
                    quotient_size,
                    next_step,
                    log_blowup,
                );
                for (&(index, ..), lde) in slice.iter().zip(batch_ldes) {
                    ldes[index] = Some(lde);
                }
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] quotient batch count={} quotient_size={} next_step={}: {:.3}s",
                        slice.len(),
                        quotient_size,
                        next_step,
                        batch_started.elapsed().as_secs_f64()
                    );
                }
                cursor = end;
            }
        }
    } else {
        remaining_jobs = quotient_jobs;
    }

    let mut host_prefixes = QuotientHostPrefixes::default();
    for (position, &(index, output_bytes, kernel_workspace, constant_bytes, _, lde_height)) in
        remaining_jobs.iter().enumerate()
    {
        let job_started = std::time::Instant::now();
        let input = &inputs[index];
        let current_staging = || staging_bytes(input);
        let required = || {
            current_staging()
                .saturating_add(kernel_workspace)
                .saturating_add(output_bytes)
                .saturating_add(constant_bytes)
                .saturating_add(total_device_bytes / 64)
        };
        let mut target = required();
        mmcs.ensure_device_headroom(input.stage_1.0, target, Some(input.stage_1.1), "quotient");
        target = required();
        mmcs.ensure_device_headroom(input.stage_2.0, target, Some(input.stage_2.1), "quotient");
        if let Some((data, matrix)) = input.preprocessed {
            target = required();
            mmcs.ensure_device_headroom(data, target, Some(matrix), "quotient");
        }
        target = required();
        let free_bytes = crate::cuda::device_memory_info(mmcs.cuda_device_id()).0;
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] quotient job {index}: lde_height={lde_height} output={output_bytes} workspace={kernel_workspace} staging={} target={} free={free_bytes}",
                current_staging(),
                target
            );
        }
        if free_bytes < target {
            if mmcs.spill_dir().is_some() {
                drop(ldes);
                return cuda_spilled_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
            }
            return None;
        }
        let lde = {
            let quotient_size = input.quotient_domain.size();
            let quotient_degree = input.circuit.quotient_degree();
            let selectors = cuda_coset_selectors(input.trace_domain, input.quotient_domain);
            let (alpha_flat, delta) = build_alpha_delta(input);
            let next_step = quotient_size / input.trace_domain.size();
            let evaluate =
                |main: crate::cuda::mmcs::CudaMatrixSource<'_>,
                 stage2: crate::cuda::mmcs::CudaMatrixSource<'_>,
                 preprocessed: Option<crate::cuda::mmcs::CudaMatrixSource<'_>>| {
                    if defer_ntts {
                        crate::cuda::quotient_eval_mixed(
                            dft,
                            &input.circuit.graph,
                            preprocessed,
                            main,
                            stage2,
                            input.lookup_publics,
                            selectors,
                            &alpha_flat,
                            &delta,
                            ext_w,
                            ext_degree,
                            quotient_size,
                            next_step,
                            input.circuit.lookup_group_size,
                            quotient_degree,
                            log_blowup,
                        )
                    } else {
                        crate::cuda::quotient_lde_mixed(
                            dft,
                            &input.circuit.graph,
                            preprocessed,
                            main,
                            stage2,
                            input.lookup_publics,
                            selectors,
                            &alpha_flat,
                            &delta,
                            ext_w,
                            ext_degree,
                            quotient_size,
                            next_step,
                            input.circuit.lookup_group_size,
                            quotient_degree,
                            log_blowup,
                        )
                    }
                };
            let later = remaining_jobs[position + 1..]
                .iter()
                .map(|&(later, ..)| &inputs[later])
                .collect::<Vec<_>>();
            host_prefixes.with_sources(mmcs, input, &later, target, evaluate)
        };
        ldes[index] = Some(lde);
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] quotient job {index} complete: {:.3}s",
                job_started.elapsed().as_secs_f64()
            );
        }
    }
    let ensure_quotient_headroom = |needed: usize, reason: &'static str| -> usize {
        if let Some(input) = inputs.first() {
            mmcs.ensure_device_headroom(input.stage_1.0, needed, None, reason);
            mmcs.ensure_device_headroom(input.stage_2.0, needed, None, reason);
        }
        if let Some((data, _)) = inputs.iter().find_map(|input| input.preprocessed) {
            mmcs.ensure_device_headroom(data, needed, None, reason);
        }
        crate::cuda::device_memory_info(mmcs.cuda_device_id()).0
    };
    if defer_ntts && !inputs.is_empty() {
        let mut by_quotient_size: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (index, input) in inputs.iter().enumerate() {
            by_quotient_size
                .entry(input.quotient_domain.size())
                .or_default()
                .push(index);
        }
        for (quotient_size, indices) in by_quotient_size.into_iter().rev() {
            let min_plan = dft.forward_plan(quotient_size, ext_degree);
            let min_needed = min_plan
                .scratch_bytes()
                .saturating_add(total_device_bytes / 64);
            let free_bytes = ensure_quotient_headroom(min_needed, "quotient_ntt");
            if free_bytes < min_needed {
                if mmcs.spill_dir().is_some() {
                    drop(ldes);
                    return cuda_spilled_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
                }
                return None;
            }
            let batch_temp_cap = free_bytes
                .saturating_sub(total_device_bytes / 64)
                .min(1usize << 30);
            let group_ldes: Vec<&crate::cuda::CudaLde> = indices
                .iter()
                .map(|&idx| ldes[idx].as_ref().expect("quotient job did not run"))
                .collect();
            dft.quotient_forward_batch(&group_ldes, quotient_size, ext_degree, batch_temp_cap);
        }
        {
            let all_ldes: Vec<&crate::cuda::CudaLde> = ldes
                .iter()
                .map(|lde| lde.as_ref().expect("quotient job did not run"))
                .collect();
            let q_sizes: Vec<usize> = inputs
                .iter()
                .map(|input| input.quotient_domain.size())
                .collect();
            let q_degrees: Vec<usize> = inputs
                .iter()
                .map(|input| input.circuit.quotient_degree())
                .collect();
            crate::cuda::quotient_gather_slices_batch(
                dft, &all_ldes, &q_sizes, &q_degrees, ext_degree, log_blowup,
            );
        }
        let mut by_lde_height: std::collections::BTreeMap<usize, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (index, lde) in ldes.iter().enumerate() {
            let lde_height = lde.as_ref().expect("quotient job did not run").height();
            by_lde_height.entry(lde_height).or_default().push(index);
        }
        for (lde_height, indices) in by_lde_height.into_iter().rev() {
            let max_single_width = indices
                .iter()
                .map(|&idx| {
                    ldes[idx]
                        .as_ref()
                        .expect("quotient job did not run")
                        .width()
                })
                .max()
                .unwrap_or(1);
            let min_plan = dft.forward_plan(lde_height, max_single_width);
            let min_needed = min_plan
                .scratch_bytes()
                .saturating_add(total_device_bytes / 64);
            let free_bytes = ensure_quotient_headroom(min_needed, "quotient_lde_ntt");
            if free_bytes < min_needed {
                if mmcs.spill_dir().is_some() {
                    drop(ldes);
                    return cuda_spilled_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
                }
                return None;
            }
            let batch_temp_cap = free_bytes
                .saturating_sub(total_device_bytes / 64)
                .min(1usize << 30);
            let group_ldes: Vec<&crate::cuda::CudaLde> = indices
                .iter()
                .map(|&idx| ldes[idx].as_ref().expect("quotient job did not run"))
                .collect();
            dft.forward_in_place_batch(&group_ldes, lde_height, batch_temp_cap);
        }
    }
    let tree_headroom = max_lde_height
        .saturating_mul(96)
        .saturating_add(total_device_bytes / 64);
    if ensure_quotient_headroom(tree_headroom, "quotient_tree") < tree_headroom {
        if mmcs.spill_dir().is_some() {
            drop(ldes);
            return cuda_spilled_quotient_commit(dft, mmcs, log_blowup, inputs, alpha);
        }
        return None;
    }
    Some(
        mmcs.commit_cuda_spillable(
            ldes.into_iter()
                .map(|lde| lde.expect("quotient job did not run"))
                .collect(),
        ),
    )
}

#[cfg(feature = "cuda")]
struct CudaLookupJob<'a> {
    circuit: &'a crate::system::Circuit<Val>,
    lookup_values: &'a crate::lookup::LookupValues<Val>,
    preprocessed: Option<(&'a ProverData, usize)>,
    stage_1: (&'a ProverData, usize),
}

#[cfg(feature = "cuda")]
fn cuda_spilled_lookup_commit<EF>(
    dft: &CudaDft,
    mmcs: &Mmcs,
    log_blowup: usize,
    inputs: &[CudaLookupJob<'_>],
    lookup_challenge: EF,
    fingerprint_challenge: EF,
    mut accumulator: EF,
) -> Option<(Commitment, ProverData, Vec<EF>)>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    use crate::cuda::mmcs::CudaCommitMmcs;
    use crate::lookup::{InMemoryChunk, OwnedWindowChunk, TraceRowChunk, stage_2_trace_chunked};
    use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
    use crate::traits::flatten_to_base;
    use p3_matrix::Matrix as _;

    enum CpuRowChunk<'a> {
        InMemory(InMemoryChunk<'a, Val>),
        Spilled(OwnedWindowChunk<Val>),
    }

    impl TraceRowChunk<Val> for CpuRowChunk<'_> {
        #[inline]
        fn row_pair(&self, local_row: usize) -> (&[Val], &[Val]) {
            match self {
                Self::InMemory(chunk) => chunk.row_pair(local_row),
                Self::Spilled(chunk) => chunk.row_pair(local_row),
            }
        }
    }

    enum TraceBacking<'a> {
        Borrowed(&'a RowMajorMatrix<Val>),
        Owned(RowMajorMatrix<Val>),
        Spilled(SpilledMatrix),
    }

    impl TraceBacking<'_> {
        fn load_chunk(&self, start: usize, len: usize) -> CpuRowChunk<'_> {
            match self {
                Self::Borrowed(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                Self::Owned(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                Self::Spilled(spilled) => CpuRowChunk::Spilled(OwnedWindowChunk::new(
                    spilled.read_window_with_wrap(start, len),
                )),
            }
        }
    }

    let started = std::time::Instant::now();
    let spill_dir = mmcs.spill_dir()?;
    let device_id = mmcs.cuda_device_id();
    let leaf_domain = mmcs.leaf_domain();
    let (_, total_device_bytes) = crate::cuda::device_memory_info(device_id);
    let (keep_budget, reserve) = crate::cuda::resident_keep_budget(device_id);

    let mut height_counts = std::collections::HashMap::<usize, usize>::new();
    for input in inputs {
        let lde_height = input.lookup_values.height() << log_blowup;
        *height_counts.entry(lde_height).or_insert(0) += 1;
    }

    let mut pack: Option<SpillPackWriter> = None;
    let mut resident: Vec<Option<crate::cuda::CudaLde>> = Vec::with_capacity(inputs.len());
    let mut host_matrices: Vec<Option<RowMajorMatrix<Val>>> = Vec::with_capacity(inputs.len());
    let mut spilled: Vec<Option<SpilledMatrix>> = Vec::with_capacity(inputs.len());
    let mut prehashed: Vec<Option<Vec<[u8; 32]>>> = Vec::with_capacity(inputs.len());
    let mut intermediates = Vec::with_capacity(inputs.len());
    let mut resident_bytes = 0usize;
    let mut tier1_count = 0usize;
    let mut tier2_count = 0usize;
    let mut tier3_count = 0usize;
    let mut trace_build_s = 0.0f64;
    let mut pending_resident = crate::cuda::PendingResidentLdeBatch::new();

    for input in inputs.iter() {
        let trace_started = std::time::Instant::now();
        let circuit = input.circuit;
        let height = input.lookup_values.height();
        let (stage_2_ext, delta) = if input.lookup_values.is_materialized() {
            input.lookup_values.stage_2_trace(
                circuit.lookup_group_size,
                lookup_challenge,
                &fingerprint_challenge,
            )
        } else if circuit.graph.lookups.is_empty() {
            (
                RowMajorMatrix::new(vec![<EF as PrimeCharacteristicRing>::ZERO; height], 1),
                <EF as PrimeCharacteristicRing>::ZERO,
            )
        } else {
            let (s1_data, s1_idx) = input.stage_1;
            let main_backing = if let Some(sp) = s1_data.spilled_original_trace(s1_idx) {
                TraceBacking::Spilled(sp)
            } else {
                TraceBacking::Owned(mmcs.committed_trace(s1_data, s1_idx, log_blowup))
            };
            let prep_backing = if circuit.graph.lookup_prefix_uses_preprocessed() {
                if let Some(pp) = circuit.preprocessed.as_deref() {
                    Some(TraceBacking::Borrowed(pp))
                } else if let Some((prep_data, prep_idx)) = input.preprocessed {
                    if let Some(sp) = prep_data.spilled_original_trace(prep_idx) {
                        Some(TraceBacking::Spilled(sp))
                    } else {
                        Some(TraceBacking::Owned(
                            mmcs.committed_trace(prep_data, prep_idx, log_blowup),
                        ))
                    }
                } else {
                    panic!(
                        "circuit lookup expressions read preprocessed columns, but no preprocessed trace is available"
                    );
                }
            } else {
                None
            };
            stage_2_trace_chunked(
                circuit,
                height,
                lookup_challenge,
                &fingerprint_challenge,
                |start, len| main_backing.load_chunk(start, len),
                prep_backing
                    .as_ref()
                    .map(|prep| move |start, len| prep.load_chunk(start, len)),
            )
        };
        trace_build_s += trace_started.elapsed().as_secs_f64();

        accumulator += delta;
        intermediates.push(accumulator);

        let stage_2_base = flatten_to_base::<Val, EF>(stage_2_ext);
        let width = stage_2_base.width();
        let lde_height = stage_2_base
            .height()
            .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
            .expect("stage-2 LDE height overflow");
        let is_unique = height_counts.get(&lde_height).copied() == Some(1);
        let lde_bytes = lde_height
            .saturating_mul(width)
            .saturating_mul(size_of::<Val>());
        let trace_bytes = stage_2_base
            .height()
            .saturating_mul(width)
            .saturating_mul(size_of::<Val>());
        let can_use_cuda =
            CudaDft::supports_cuda_coset_lde(stage_2_base.height(), width, log_blowup);
        let projected_resident = resident_bytes.saturating_add(lde_bytes);

        let mut keep_resident = can_use_cuda && projected_resident <= keep_budget;
        let mut free_bytes = 0usize;
        if keep_resident {
            if !pending_resident.is_empty()
                && !pending_resident.can_defer(
                    trace_bytes,
                    lde_bytes,
                    crate::cuda::device_memory_info(device_id).0,
                    reserve,
                )
            {
                pending_resident.flush_into(dft, log_blowup, &mut resident);
            }
            let plan = dft.lde_plan(stage_2_base.height(), width, log_blowup, Val::GENERATOR);
            let needed = lde_bytes
                .saturating_add(trace_bytes)
                .saturating_add(plan.scratch_bytes())
                .saturating_add(plan.constant_bytes())
                .saturating_add(lde_height.saturating_mul(96))
                .saturating_add(reserve);
            mmcs.ensure_device_headroom(input.stage_1.0, needed, None, "lookup");
            free_bytes = crate::cuda::device_memory_info(device_id).0;
            if needed > free_bytes {
                keep_resident = false;
            }
        }

        if keep_resident {
            if pending_resident.can_defer(trace_bytes, lde_bytes, free_bytes, reserve) {
                let slot = resident.len();
                pending_resident.push(slot, Val::GENERATOR, stage_2_base, trace_bytes, lde_bytes);
                resident_bytes = projected_resident;
                resident.push(None);
            } else {
                let lde = dft.coset_lde_batch_resident(&stage_2_base, log_blowup, Val::GENERATOR);
                // SAFETY: `coset_lde_batch_resident` completed synchronously.
                unsafe { lde.release_trace() };
                resident_bytes = projected_resident;
                resident.push(Some(lde));
            }
            host_matrices.push(None);
            spilled.push(None);
            prehashed.push(None);
            tier1_count += 1;
        } else {
            if !pending_resident.is_empty() {
                pending_resident.flush_into(dft, log_blowup, &mut resident);
            }
            if crate::cuda::host_spill_headroom(device_id, lde_bytes) {
                let plan_hint = lde_bytes
                    .min(total_device_bytes / 2)
                    .saturating_add(reserve);
                mmcs.ensure_device_headroom(input.stage_1.0, plan_hint, None, "lookup");
                let leaf_spec = is_unique.then_some((leaf_domain, None));
                let (host_mat, digests) =
                    dft.coset_lde_to_host(&stage_2_base, log_blowup, Val::GENERATOR, leaf_spec);
                resident.push(None);
                host_matrices.push(Some(host_mat));
                spilled.push(None);
                prehashed.push(digests);
                tier2_count += 1;
            } else {
                let plan_hint = lde_bytes
                    .min(total_device_bytes / 2)
                    .saturating_add(reserve);
                mmcs.ensure_device_headroom(input.stage_1.0, plan_hint, None, "lookup");
                let writer = pack.get_or_insert_with(|| SpillPackWriter::create(spill_dir));
                let leaf_spec = is_unique.then_some((leaf_domain, None));
                let (sp, digests) = dft.coset_lde_spilled(
                    &stage_2_base,
                    log_blowup,
                    Val::GENERATOR,
                    writer,
                    leaf_spec,
                );
                resident.push(None);
                host_matrices.push(None);
                spilled.push(Some(sp));
                prehashed.push(digests);
                tier3_count += 1;
            }
        }
    }

    pending_resident.flush_into(dft, log_blowup, &mut resident);

    if let Some(first) = inputs.first() {
        first.stage_1.0.release_original_traces();
        first.stage_1.0.release_all_device_traces();
    }
    if let Some(writer) = &mut pack {
        writer.flush();
    }
    let merkle_started = std::time::Instant::now();
    let count = inputs.len();
    let (commitment, data) = mmcs.commit_cuda_mixed_spilled(
        resident,
        host_matrices,
        spilled,
        prehashed,
        (0..count).map(|_| None).collect(),
        Vec::new(),
    );
    if crate::cuda::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] stage2 commit: mats={count} tier1_vram={tier1_count} tier2_host={tier2_count} tier3_nvme={tier3_count} trace={trace_build_s:.3}s total_lde={:.3}s merkle={:.3}s",
            started.elapsed().as_secs_f64()
                - merkle_started.elapsed().as_secs_f64()
                - trace_build_s,
            merkle_started.elapsed().as_secs_f64(),
        );
    }
    Some((commitment, data, intermediates))
}

#[cfg(any(feature = "cuda", test))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LookupAdmission {
    graph_path: bool,
    temporary_bytes: usize,
    target_bytes: usize,
    free_bytes: usize,
}

/// Runs two-pass lookup headroom admission:
/// - Pass 1 protects `protected_index` and preserves resident generator caches
///   while the current or any remaining job uses the graph path, preventing
///   mid-shard PCIe eviction/re-upload thrashing across circuits sharing one
///   device record.
/// - Pass 2 (only when pass 1 cannot meet `target`) drops protection and allows
///   generator cache release, re-evaluating `admits_graph` and `target_for`
///   until `free_bytes >= target` or no further reclamation can change the
///   budget.
#[cfg(any(feature = "cuda", test))]
fn admit_lookup_job(
    protected_index: usize,
    total_device_bytes: usize,
    remaining_graph_jobs: bool,
    mut admits_graph: impl FnMut() -> bool,
    mut target_for: impl FnMut(bool) -> (usize, usize),
    mut ensure_headroom: impl FnMut(usize, Option<usize>, bool) -> usize,
) -> Option<LookupAdmission> {
    let mut graph_path = admits_graph();
    let (mut temporary_bytes, mut target_bytes) = target_for(graph_path);
    if target_bytes > total_device_bytes {
        return None;
    }
    let allow_pass1_generator_release = crate::witness::lookup_pass1_allow_generator_release(
        graph_path,
        Some(protected_index),
        remaining_graph_jobs,
    );
    let mut free_bytes = ensure_headroom(
        target_bytes,
        Some(protected_index),
        allow_pass1_generator_release,
    );
    while free_bytes < target_bytes {
        let before_graph = graph_path;
        let before_target = target_bytes;
        free_bytes = ensure_headroom(target_bytes, None, true);
        graph_path = admits_graph();
        (temporary_bytes, target_bytes) = target_for(graph_path);
        if free_bytes >= target_bytes {
            break;
        }
        if target_bytes > total_device_bytes
            || (graph_path == before_graph && target_bytes <= before_target)
        {
            break;
        }
    }
    if free_bytes < target_bytes {
        return None;
    }
    Some(LookupAdmission {
        graph_path,
        temporary_bytes,
        target_bytes,
        free_bytes,
    })
}

/// Lookup jobs, by any thread, evaluated by the graph kernel over resident
/// stage-one traces.
#[cfg(all(feature = "cuda", test))]
pub(crate) static LOOKUP_GRAPH_JOBS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
fn cuda_accelerated_lookup_commit<EF>(
    dft: &CudaDft,
    mmcs: &Mmcs,
    log_blowup: usize,
    lde_storage: crate::cuda::recompute::LdeStorage,
    commit_traces: &dyn Fn(
        Vec<crate::cuda::pcs::CommitEvaluation>,
    ) -> Option<(Commitment, ProverData)>,
    inputs: &[CudaLookupJob<'_>],
    lookup_challenge: EF,
    fingerprint_challenge: EF,
    mut accumulator: EF,
) -> Option<(Commitment, ProverData, Vec<EF>)>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    use crate::cuda::mmcs::CudaCommitMmcs;

    let lookup_started = std::time::Instant::now();
    let any_spilled_or_nonresident_streaming = inputs.iter().any(|input| {
        mmcs.spilled_matrices(input.stage_1.0)[input.stage_1.1].is_some()
            || input
                .preprocessed
                .is_some_and(|(d, idx)| mmcs.spilled_matrices(d)[idx].is_some())
            || (!input.lookup_values.is_materialized()
                && (!input.stage_1.0.has_resident_with_trace(input.stage_1.1)
                    || input.preprocessed.is_some_and(|(d, idx)| {
                        d.resident_with_trace_or(idx, input.circuit.preprocessed.as_deref())
                            .is_none()
                    })))
    });
    if any_spilled_or_nonresident_streaming && crate::cuda::memory_diagnostics_enabled() {
        for (index, input) in inputs.iter().enumerate() {
            let (data, position) = input.stage_1;
            let main_spilled = mmcs.spilled_matrices(data)[position].is_some();
            let prep_spilled = input
                .preprocessed
                .is_some_and(|(d, idx)| mmcs.spilled_matrices(d)[idx].is_some());
            let main_trace = data.has_resident_with_trace(position);
            let prep_trace = input.preprocessed.is_none_or(|(d, idx)| {
                d.resident_with_trace_or(idx, input.circuit.preprocessed.as_deref())
                    .is_some()
            });
            if main_spilled || prep_spilled || !main_trace || !prep_trace {
                eprintln!(
                    "[multi-stark/cuda] lookup device path bypassed by job {index}: main_spilled={main_spilled} prep_spilled={prep_spilled} materialized={} main_trace={main_trace} {} prep_trace={prep_trace} prep={}",
                    input.lookup_values.is_materialized(),
                    data.resident_trace_diagnostics(position),
                    input.preprocessed.map_or_else(
                        || "none".into(),
                        |(d, idx)| format!("{idx}:{}", d.resident_trace_diagnostics(idx)),
                    ),
                );
                break;
            }
        }
    }
    // Without a spill directory nothing is spilled, and the spilled commit
    // declines; a shape-only job whose trace left the device then takes the
    // direct path below, which reads its lookup values back from the
    // committed trace, so one such job does not send every circuit of the
    // shard to the host.
    if any_spilled_or_nonresident_streaming && mmcs.spill_dir().is_some() {
        return cuda_spilled_lookup_commit(
            dft,
            mmcs,
            log_blowup,
            inputs,
            lookup_challenge,
            fingerprint_challenge,
            accumulator,
        );
    }
    let (ext_degree, ext_w) = cuda_ext_params::<EF>();
    if mmcs.spill_dir().is_some() {
        let (keep_budget, _) = crate::cuda::resident_keep_budget(mmcs.cuda_device_id());
        let total_output: usize = inputs
            .iter()
            .map(|input| {
                let (height, num_lookups, _, _, _) = input.lookup_values.cuda_parts();
                let group_size = input.circuit.lookup_group_size.max(1);
                let groups = num_lookups.div_ceil(group_size).max(1);
                let extended_height = height
                    .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
                    .unwrap_or(usize::MAX);
                extended_height
                    .saturating_mul(ext_degree)
                    .saturating_mul(groups)
                    .saturating_mul(size_of::<Val>())
            })
            .sum();
        if total_output > keep_budget {
            return cuda_spilled_lookup_commit(
                dft,
                mmcs,
                log_blowup,
                inputs,
                lookup_challenge,
                fingerprint_challenge,
                accumulator,
            );
        }
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum LookupOutputMode {
        ResidentLde,
        DeviceTracesRecompute,
        HostTracesOnly,
    }
    // Keep stage-2 LDEs resident on GPU for small shards where they leave
    // abundant VRAM for quotient + FRI. For large recompute shards, keep the
    // 1× lookup traces device-resident as recomputable LDEs (1/4 the VRAM,
    // zero host copy) so quotient stays resident and FRI holds more stage-1
    // traces; fall back to host traces-only when VRAM is tighter or an LDE
    // exceeds sppark's NTT domain.
    let output_mode = if mmcs.spill_dir().is_some() {
        LookupOutputMode::ResidentLde
    } else {
        match lde_storage {
            crate::cuda::recompute::LdeStorage::Stored => LookupOutputMode::ResidentLde,
            crate::cuda::recompute::LdeStorage::Recompute => {
                #[cfg(test)]
                let force_host_traces_only =
                    crate::cuda::recompute::FORCE_HOST_PREFIXES.with(std::cell::Cell::get)
                        || crate::cuda::recompute::QUOTIENT_BLOCKS_ONLY.with(std::cell::Cell::get);
                #[cfg(not(test))]
                let force_host_traces_only = false;
                #[cfg(test)]
                let force_device_traces_recompute =
                    crate::cuda::recompute::FORCE_DEVICE_TRACES_RECOMPUTE
                        .with(std::cell::Cell::get);
                #[cfg(not(test))]
                let force_device_traces_recompute = false;
                let exceeds_domain = inputs.iter().any(|input| {
                    let (height, ..) = input.lookup_values.cuda_parts();
                    crate::cuda::recompute::lde_exceeds_ntt_domain(height, log_blowup)
                });
                if force_host_traces_only || exceeds_domain {
                    LookupOutputMode::HostTracesOnly
                } else {
                    let mut full_output = 0usize;
                    let mut trace_output = 0usize;
                    let mut max_lde_height = 0usize;
                    let mut max_circuit_s1_s2_bytes = 0usize;
                    let mut max_quotient_regen_block = 0usize;
                    let mut trace_bytes_by_height: std::collections::BTreeMap<usize, usize> =
                        std::collections::BTreeMap::new();
                    for input in inputs {
                        let (height, num_lookups, _, _, _) = input.lookup_values.cuda_parts();
                        let groups = num_lookups
                            .div_ceil(input.circuit.lookup_group_size.max(1))
                            .max(1);
                        let row_bytes = ext_degree
                            .saturating_mul(groups)
                            .saturating_mul(size_of::<Val>());
                        let s2_trace_bytes = height.saturating_mul(row_bytes);
                        let s2_lde_bytes = (height << log_blowup).saturating_mul(row_bytes);
                        full_output = full_output.saturating_add(s2_lde_bytes);
                        trace_output = trace_output.saturating_add(s2_trace_bytes);
                        max_lde_height = max_lde_height.max(height << log_blowup);
                        let entry = trace_bytes_by_height.entry(height).or_default();
                        *entry = entry.saturating_add(s2_trace_bytes);
                        let s1_block = input
                            .stage_1
                            .0
                            .recompute_source(input.stage_1.1)
                            .map_or(0, |s| s.panel_device_bytes(s.width(), 0));
                        let prep_trace_bytes = input.preprocessed.map_or(0, |(data, idx)| {
                            data.recompute_source(idx)
                                .map_or(0, |s| s.trace_bytes())
                        });
                        let quotient_degree = input.circuit.quotient_degree();
                        let quotient_size = height.saturating_mul(quotient_degree);
                        let eval_overhead = quotient_size
                            .saturating_mul(ext_degree.saturating_add(4))
                            .saturating_mul(size_of::<Val>())
                            .saturating_add(
                                height
                                    .saturating_mul(quotient_degree * ext_degree)
                                    .saturating_mul(size_of::<Val>()),
                            )
                            .saturating_add(2usize << 30);
                        max_circuit_s1_s2_bytes =
                            max_circuit_s1_s2_bytes.max(s2_lde_bytes.saturating_add(s1_block));
                        max_quotient_regen_block = max_quotient_regen_block.max(
                            s1_block
                                .saturating_add(s2_trace_bytes)
                                .saturating_add(prep_trace_bytes)
                                .saturating_add(eval_overhead),
                        );
                    }
                    let max_group_trace_bytes = trace_bytes_by_height
                        .into_values()
                        .max()
                        .unwrap_or(0);
                    let tree_bytes = max_lde_height.saturating_mul(96);
                    let (keep_budget, reserve) =
                        crate::cuda::resident_keep_budget(mmcs.cuda_device_id());
                    let free_vram = crate::cuda::device_memory_info(mmcs.cuda_device_id()).0;
                    let device_traces_fit = log_blowup > 0
                        && trace_output
                            .saturating_add(max_group_trace_bytes)
                            .saturating_add(max_lde_height.saturating_mul(128))
                            .saturating_add(reserve)
                            .saturating_add(2usize << 30)
                            <= free_vram
                        && trace_output
                            .saturating_add(max_quotient_regen_block)
                            .saturating_add(reserve)
                            <= free_vram;
                    let resident_fits_comfortably = !force_device_traces_recompute
                        && full_output <= keep_budget
                        && full_output <= free_vram / 3
                        && max_circuit_s1_s2_bytes
                            .saturating_add(tree_bytes)
                            .saturating_add(4usize << 30)
                            <= free_vram
                        && full_output
                            .saturating_add(tree_bytes)
                            .saturating_add(reserve)
                            .saturating_add(free_vram / 4)
                            <= free_vram;
                    if resident_fits_comfortably {
                        LookupOutputMode::ResidentLde
                    } else if device_traces_fit {
                        LookupOutputMode::DeviceTracesRecompute
                    } else {
                        LookupOutputMode::HostTracesOnly
                    }
                }
            }
            crate::cuda::recompute::LdeStorage::Auto => {
                let full_output: usize = inputs
                    .iter()
                    .map(|input| {
                        let (height, num_lookups, _, _, _) = input.lookup_values.cuda_parts();
                        let groups = num_lookups
                            .div_ceil(input.circuit.lookup_group_size.max(1))
                            .max(1);
                        (height << log_blowup)
                            .saturating_mul(ext_degree)
                            .saturating_mul(groups)
                            .saturating_mul(size_of::<Val>())
                    })
                    .sum();
                if full_output > crate::cuda::resident_keep_budget(mmcs.cuda_device_id()).0 {
                    LookupOutputMode::HostTracesOnly
                } else {
                    LookupOutputMode::ResidentLde
                }
            }
        }
    };
    let traces_only = output_mode == LookupOutputMode::HostTracesOnly;
    let device_traces_recompute = output_mode == LookupOutputMode::DeviceTracesRecompute;
    let output_bits = if output_mode == LookupOutputMode::ResidentLde {
        log_blowup
    } else {
        0
    };
    if output_mode != LookupOutputMode::ResidentLde && crate::cuda::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] lookup output mode={output_mode:?}: storage={lde_storage:?}"
        );
    }
    let mut lookup_jobs = inputs
        .iter()
        .enumerate()
        .map(|(index, input)| {
            let (height, num_lookups, _, _, arg_offsets) = input.lookup_values.cuda_parts();
            let group_size = input.circuit.lookup_group_size.max(1);
            let groups = num_lookups.div_ceil(group_size).max(1);
            let extended_height = height
                .checked_shl(u32::try_from(output_bits).expect("LDE blowup exceeds u32"))
                .unwrap_or(usize::MAX);
            let output_bytes = extended_height
                .saturating_mul(ext_degree)
                .saturating_mul(groups)
                .saturating_mul(size_of::<Val>());
            let direct_temporary_bytes = if num_lookups == 0 {
                0
            } else {
                let args_width = *arg_offsets.last().expect("lookup offsets are empty");
                let chunk_rows = height.min(1 << 16);
                let messages = chunk_rows.saturating_mul(num_lookups);
                messages
                    // Multiplicity, adjugate (ext_degree words), norm, and inverse-norm arrays.
                    .saturating_mul((ext_degree + 3) * size_of::<Val>())
                    .saturating_add(
                        chunk_rows
                            .saturating_mul(args_width)
                            .saturating_mul(size_of::<Val>()),
                    )
                    // Extension-field deltas before the exclusive scan.
                    .saturating_add(
                        height
                            .saturating_mul(groups)
                            .saturating_mul(ext_degree * size_of::<Val>()),
                    )
                    .saturating_add(arg_offsets.len().saturating_mul(size_of::<usize>()))
            };
            let main_width = mmcs
                .matrix_dimensions(input.stage_1.0)
                .get(input.stage_1.1)
                .expect("stage-1 matrix index out of bounds")
                .width;
            let preprocessed_width = input.preprocessed.map_or(0, |(data, matrix)| {
                mmcs.matrix_dimensions(data)
                    .get(matrix)
                    .expect("preprocessed matrix index out of bounds")
                    .width
            });
            let graph_memory = (num_lookups != 0)
                .then(|| {
                    crate::cuda::lookup_graph_lde_memory_upper_bound(
                        &input.circuit.graph,
                        height,
                        main_width,
                        preprocessed_width,
                        group_size,
                        output_bits,
                        ext_degree,
                    )
                })
                .flatten();
            let transform_bytes = if num_lookups == 0 || output_bits == 0 {
                0
            } else {
                let plan = dft.lde_plan(height, ext_degree * groups, log_blowup, Val::GENERATOR);
                plan.scratch_bytes().saturating_add(plan.constant_bytes())
            };
            (
                index,
                output_bytes,
                direct_temporary_bytes.saturating_add(transform_bytes),
                graph_memory.map(|(_, temporary)| temporary.saturating_add(transform_bytes)),
                extended_height,
            )
        })
        .collect::<Vec<_>>();
    lookup_jobs.sort_unstable_by_key(|&(index, output, direct, graph, _)| {
        let temporary = if inputs[index]
            .stage_1
            .0
            .has_resident_with_trace(inputs[index].stage_1.1)
        {
            graph.unwrap_or(direct)
        } else {
            direct
        };
        core::cmp::Reverse(output.saturating_add(temporary))
    });
    let accumulated_output = lookup_jobs
        .iter()
        .map(|&(_, output, _, _, _)| output)
        .sum::<usize>();
    let max_lde_height = lookup_jobs
        .iter()
        .map(|&(_, _, _, _, extended_height)| extended_height)
        .max()
        .unwrap_or(0);
    let (_, total_device_bytes) = crate::cuda::device_memory_info(mmcs.cuda_device_id());
    if crate::cuda::memory_diagnostics_enabled() {
        eprintln!(
            "[multi-stark/cuda] lookup jobs={} output={}",
            lookup_jobs.len(),
            accumulated_output,
        );
    }

    let beta = <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&lookup_challenge);
    let gamma = <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&fingerprint_challenge);
    let lookup_pool =
        std::sync::Arc::new(cuda_host_pool("lookup-rows", cuda_lookup_worker_count()));
    let evaluate = |input: &CudaLookupJob<'_>,
                    values: &crate::lookup::LookupValues<Val>,
                    graph_path: bool,
                    cooperative: bool| {
        let (height, num_lookups, multiplicities, args, arg_offsets) = values.cuda_parts();
        let group_size = input.circuit.lookup_group_size.max(1);
        let main = graph_path.then(|| {
            input
                .stage_1
                .0
                .resident_with_trace(input.stage_1.1)
                .expect("lookup graph admission requires a trace-backed resident LDE")
        });
        let result = if let Some(main) = main {
            let preprocessed = input.preprocessed.map(|(data, index)| {
                data.resident_with_trace_or(index, input.circuit.preprocessed.as_deref())
                    .expect(
                        "lookup graph admission requires a trace-backed resident preprocessed LDE",
                    )
            });
            crate::cuda::lookup_graph_scan_resident(
                dft,
                &input.circuit.graph,
                preprocessed,
                main,
                height,
                group_size,
                beta,
                gamma,
                ext_w,
                ext_degree,
                output_bits,
            )
            .map(|(lde, total)| (lde, total, true))
        } else if cooperative {
            let pool = std::sync::Arc::clone(&lookup_pool);
            let (lde, total) = crate::cuda::lookup_lde_resident_partitioned(
                dft,
                multiplicities,
                args,
                arg_offsets,
                height,
                num_lookups,
                group_size,
                beta,
                gamma,
                ext_w,
                ext_degree,
                output_bits,
                move |rows| {
                    pool.install(|| {
                        values.cuda_stage_2_deltas::<EF>(
                            rows,
                            group_size,
                            lookup_challenge,
                            &fingerprint_challenge,
                        )
                    })
                },
            );
            Some((lde, total, false))
        } else {
            let (lde, total) = crate::cuda::lookup_scan_resident(
                dft,
                multiplicities,
                args,
                arg_offsets,
                height,
                num_lookups,
                group_size,
                beta,
                gamma,
                ext_w,
                ext_degree,
                output_bits,
            );
            Some((lde, total, num_lookups != 0))
        };
        #[cfg(test)]
        if main.is_some() && result.is_some() {
            LOOKUP_GRAPH_JOBS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
        // SAFETY: evaluation is synchronous and complete, while the retained
        // matrix remains owned by the prover data. A generator's device cache
        // stays: admission releases it under memory pressure, and later lookups
        // over the same record would otherwise rebuild it.
        if let Some(main) = main
            && input.stage_1.0.recompute_source(input.stage_1.1).is_none()
        {
            unsafe { main.release_trace() };
        }
        result
    };
    const SMALL_PARALLEL_LOOKUP_BYTES: usize = 16usize << 20;
    const PARALLEL_LOOKUP_WORKERS: usize = 4;
    const PARALLEL_LOOKUP_MIN_BATCH: usize = 4;
    const PARALLEL_LOOKUP_MAX_BATCH: usize = 16;

    let mut results = (0..inputs.len()).map(|_| None).collect::<Vec<_>>();
    let mut traces: Vec<Option<(RowMajorMatrix<Val>, Vec<Val>)>> =
        (0..inputs.len()).map(|_| None).collect();
    let to_host = |result: (crate::cuda::CudaLde, Vec<Val>, bool)| {
        let (lde, total, _) = result;
        (lde.to_row_major_matrix(), total)
    };
    let mut job_cursor = 0usize;
    while job_cursor < lookup_jobs.len() {
        // Tail of small graph-path lookup jobs: run up to 4 concurrent
        // per-thread CUDA streams when their combined footprint fits in free
        // VRAM without eviction, eliminating serial launch/sync stalls while
        // preserving deterministic accumulator folding order below.
        let mut batch_end = job_cursor;
        let mut batch_output = 0usize;
        let mut batch_max_temp = 0usize;
        while batch_end < lookup_jobs.len() && batch_end - job_cursor < PARALLEL_LOOKUP_MAX_BATCH {
            let (idx, out_bytes, _, graph_temp_opt, _) = lookup_jobs[batch_end];
            let Some(graph_temp) = graph_temp_opt else {
                break;
            };
            let input = &inputs[idx];
            let (_, num_lookups, _, _, _) = input.lookup_values.cuda_parts();
            let eligible = num_lookups != 0
                && out_bytes.saturating_add(graph_temp) <= SMALL_PARALLEL_LOOKUP_BYTES
                && input.stage_1.0.has_resident_with_trace(input.stage_1.1)
                && input.stage_1.0.regeneration_bytes(input.stage_1.1) == 0
                && input.preprocessed.is_none_or(|(data, matrix)| {
                    data.resident_with_trace_or(matrix, input.circuit.preprocessed.as_deref())
                        .is_some()
                });
            if !eligible {
                break;
            }
            batch_output = batch_output.saturating_add(out_bytes);
            batch_max_temp = batch_max_temp.max(graph_temp);
            batch_end += 1;
        }
        if batch_end - job_cursor >= PARALLEL_LOOKUP_MIN_BATCH {
            let needed = batch_output
                .saturating_add(batch_max_temp.saturating_mul(PARALLEL_LOOKUP_WORKERS))
                .saturating_add(total_device_bytes / 64);
            let free_bytes = crate::cuda::device_memory_info(mmcs.cuda_device_id()).0;
            if free_bytes >= needed {
                let batch_started = std::time::Instant::now();
                let batch_slice = &lookup_jobs[job_cursor..batch_end];
                let outputs = crate::cuda::bounded_parallel_map(
                    batch_slice,
                    PARALLEL_LOOKUP_WORKERS,
                    |&(idx, ..)| {
                        let input = &inputs[idx];
                        (idx, evaluate(input, input.lookup_values, true, false))
                    },
                );
                for (idx, res) in outputs {
                    if traces_only {
                        traces[idx] = Some(to_host(res?));
                    } else {
                        results[idx] = Some(res?);
                    }
                }
                if crate::cuda::memory_diagnostics_enabled() {
                    eprintln!(
                        "[multi-stark/cuda] lookup parallel batch count={} output={batch_output}: {:.3}s",
                        batch_slice.len(),
                        batch_started.elapsed().as_secs_f64()
                    );
                }
                job_cursor = batch_end;
                continue;
            }
        }

        let (index, output_bytes, direct_temporary_bytes, graph_temporary_bytes, _) =
            lookup_jobs[job_cursor];
        job_cursor += 1;
        let job_started = std::time::Instant::now();
        let input = &inputs[index];
        // The graph kernel reads the stage-1 trace through `resident_with_trace`,
        // which also serves spilled LDEs that regenerate from a generator or a
        // retained host trace, and the preprocessed trace through
        // `resident_with_host_trace`. Admit it under the same predicates so the
        // budget matches the kernel that runs.
        let admits_graph = || {
            graph_temporary_bytes.is_some()
                && input.stage_1.0.has_resident_with_trace(input.stage_1.1)
                && input.preprocessed.is_none_or(|(data, matrix)| {
                    data.resident_with_trace_or(matrix, input.circuit.preprocessed.as_deref())
                        .is_some()
                })
        };
        // A graph lookup over a trace no longer on the device regenerates it,
        // which can re-upload generator state that admission released.
        let target_for = |graph_path: bool| {
            let temporary_bytes = if graph_path {
                graph_temporary_bytes
                    .unwrap()
                    .saturating_add(input.stage_1.0.regeneration_bytes(input.stage_1.1))
            } else {
                direct_temporary_bytes
            };
            (
                temporary_bytes,
                output_bytes
                    .saturating_add(temporary_bytes)
                    .saturating_add(total_device_bytes / 64),
            )
        };
        let remaining_graph_jobs =
            lookup_jobs[job_cursor..]
                .iter()
                .any(|&(idx, _, _, graph_temp, _)| {
                    graph_temp.is_some()
                        && inputs[idx]
                            .stage_1
                            .0
                            .has_resident_with_trace(inputs[idx].stage_1.1)
                });
        let Some(LookupAdmission {
            graph_path,
            temporary_bytes,
            target_bytes: target,
            free_bytes,
        }) = admit_lookup_job(
            input.stage_1.1,
            total_device_bytes,
            remaining_graph_jobs,
            admits_graph,
            target_for,
            |target, protected_index, allow_generator_release| {
                mmcs.ensure_device_headroom_with_policy(
                    input.stage_1.0,
                    target,
                    protected_index,
                    allow_generator_release,
                    "lookup",
                )
            },
        )
        else {
            if mmcs.spill_dir().is_some() {
                drop(results);
                return cuda_spilled_lookup_commit(
                    dft,
                    mmcs,
                    log_blowup,
                    inputs,
                    lookup_challenge,
                    fingerprint_challenge,
                    accumulator,
                );
            }
            return None;
        };
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] lookup job {index}: graph={graph_path} output={output_bytes} temporary={temporary_bytes} target={target} free={free_bytes}"
            );
        }
        let (_, num_lookups, _, _, arg_offsets) = input.lookup_values.cuda_parts();
        let cooperative = !graph_path
            && output_bytes >= (8usize << 30)
            && num_lookups >= 64
            && arg_offsets.last().copied().unwrap_or(0) >= 256;
        // The direct paths read lookup values on the host. A shape-only witness
        // gets them from the committed stage-one trace here. Circuits with zero
        // lookups build an all-zero LDE without reading any lookup values, so
        // skip trace rebuild when `num_lookups == 0`.
        let materialized = (!graph_path
            && num_lookups != 0
            && !input.lookup_values.is_materialized())
        .then(|| {
            let _g = tracing::info_span!("cuda/materialize_lookups", index).entered();
            let trace = mmcs.committed_trace(input.stage_1.0, input.stage_1.1, log_blowup);
            // A system built without its fixed matrices reads each one back
            // from the preprocessed commitment when it is needed.
            let fixed = (input.circuit.preprocessed.is_none()
                && input.circuit.graph.lookup_prefix_uses_preprocessed())
            .then_some(input.preprocessed)
            .flatten()
            .map(|(data, matrix)| mmcs.committed_trace(data, matrix, log_blowup));
            crate::system::compute_lookup_values_with_fixed(
                input.circuit,
                &trace,
                input.circuit.preprocessed.as_deref().or(fixed.as_ref()),
            )
        });
        let values = materialized.as_ref().unwrap_or(input.lookup_values);
        let result = evaluate(input, values, graph_path, cooperative)?;
        if traces_only {
            traces[index] = Some(to_host(result));
        } else {
            results[index] = Some(result);
        }
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] lookup job {index} complete: {:.3}s",
                job_started.elapsed().as_secs_f64()
            );
        }
    }
    if traces_only {
        let mut evaluations = Vec::with_capacity(traces.len());
        let mut intermediates = Vec::with_capacity(traces.len());
        for trace in traces {
            let (trace, total) = trace.expect("lookup job did not run");
            accumulator += EF::from_basis_coefficients_slice(&total)?;
            intermediates.push(accumulator);
            let domain = p3_field::coset::TwoAdicMultiplicativeCoset::new(
                Val::ONE,
                p3_util::log2_strict_usize(p3_matrix::Matrix::height(&trace)),
            )
            .expect("lookup trace height is a power of two");
            evaluations.push((domain, trace));
        }
        if let Some(first) = inputs.first() {
            first.stage_1.0.release_original_traces();
            first.stage_1.0.release_all_device_traces();
        }
        let commit_started = std::time::Instant::now();
        let (commitment, data) = commit_traces(evaluations)?;
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] lookup traces-only commit: {:.3}s (jobs {:.3}s)",
                commit_started.elapsed().as_secs_f64(),
                commit_started.duration_since(lookup_started).as_secs_f64(),
            );
        }
        return Some((commitment, data, intermediates));
    }
    if device_traces_recompute {
        if let Some(first) = inputs.first() {
            first.stage_1.0.release_original_traces();
            first.stage_1.0.release_all_device_traces();
        }
        let mut recompute_ldes = Vec::with_capacity(results.len());
        let mut intermediates = Vec::with_capacity(inputs.len());
        for result in results {
            let (mut dev_trace, total, _) = result.expect("lookup job did not run");
            accumulator += EF::from_basis_coefficients_slice(&total)?;
            intermediates.push(accumulator);
            dev_trace.promote_values_to_trace();
            recompute_ldes.push(crate::cuda::recompute::CommittedLde::Recompute(
                crate::cuda::recompute::RecomputeLde::from_device_trace(
                    dft.clone(),
                    dev_trace,
                    Val::GENERATOR,
                    log_blowup,
                ),
            ));
        }
        let commit_started = std::time::Instant::now();
        let (commitment, data) = mmcs.commit_recompute_storage(recompute_ldes);
        if crate::cuda::memory_diagnostics_enabled() {
            eprintln!(
                "[multi-stark/cuda] lookup device-traces recompute commit: {:.3}s (jobs {:.3}s)",
                commit_started.elapsed().as_secs_f64(),
                commit_started.duration_since(lookup_started).as_secs_f64(),
            );
        }
        return Some((commitment, data, intermediates));
    }
    // Phase B: batch in-place coset LDEs across all scanned lookup traces
    // sharing the same 1× height.
    let mut pending_ldes: std::collections::BTreeMap<usize, Vec<usize>> =
        std::collections::BTreeMap::new();
    for (index, result) in results.iter().enumerate() {
        if result.as_ref().expect("lookup job did not run").2 {
            let (height, _, _, _, _) = inputs[index].lookup_values.cuda_parts();
            pending_ldes.entry(height).or_default().push(index);
        }
    }
    for (height, indices) in pending_ldes.into_iter().rev() {
        let max_single_width = indices
            .iter()
            .map(|&idx| {
                results[idx]
                    .as_ref()
                    .expect("lookup job did not run")
                    .0
                    .width()
            })
            .max()
            .unwrap_or(1);
        let min_plan = dft.lde_plan(height, max_single_width, log_blowup, Val::GENERATOR);
        let min_needed = min_plan
            .scratch_bytes()
            .saturating_add(min_plan.constant_bytes())
            .saturating_add(total_device_bytes / 64);
        let free_bytes = if let Some(input) = inputs.first() {
            mmcs.ensure_device_headroom(input.stage_1.0, min_needed, None, "lookup_lde")
        } else {
            crate::cuda::device_memory_info(mmcs.cuda_device_id()).0
        };
        if free_bytes < min_needed {
            if mmcs.spill_dir().is_some() {
                drop(results);
                return cuda_spilled_lookup_commit(
                    dft,
                    mmcs,
                    log_blowup,
                    inputs,
                    lookup_challenge,
                    fingerprint_challenge,
                    accumulator,
                );
            }
            return None;
        }
        let batch_temp_cap = free_bytes
            .saturating_sub(min_plan.constant_bytes())
            .saturating_sub(total_device_bytes / 64)
            .min(1usize << 30);
        let group_ldes: Vec<&crate::cuda::CudaLde> = indices
            .iter()
            .map(|&idx| &results[idx].as_ref().expect("lookup job did not run").0)
            .collect();
        dft.coset_lde_in_place_batch(
            &group_ldes,
            height,
            log_blowup,
            Val::GENERATOR,
            batch_temp_cap,
        );
    }
    let tree_headroom = max_lde_height
        .saturating_mul(96)
        .saturating_add(total_device_bytes / 64);
    if let Some(input) = inputs.first() {
        let free_bytes =
            mmcs.ensure_device_headroom(input.stage_1.0, tree_headroom, None, "lookup_tree");
        if free_bytes < tree_headroom {
            if mmcs.spill_dir().is_some() {
                drop(results);
                return cuda_spilled_lookup_commit(
                    dft,
                    mmcs,
                    log_blowup,
                    inputs,
                    lookup_challenge,
                    fingerprint_challenge,
                    accumulator,
                );
            }
            return None;
        }
    }
    if let Some(first) = inputs.first() {
        first.stage_1.0.release_original_traces();
        first.stage_1.0.release_all_device_traces();
    }
    let mut ldes = Vec::with_capacity(results.len());
    let mut intermediates = Vec::with_capacity(inputs.len());
    for result in results {
        let (lde, total, _) = result.expect("lookup job did not run");
        accumulator += EF::from_basis_coefficients_slice(&total)?;
        intermediates.push(accumulator);
        ldes.push(lde);
    }
    let (commitment, data) = mmcs.commit_cuda_spillable(ldes);
    Some((commitment, data, intermediates))
}

#[cfg(feature = "cuda")]
fn cuda_worker_count(variable: &str, numerator: usize, denominator: usize) -> usize {
    let default_threads = std::thread::available_parallelism()
        .map_or(1, std::num::NonZero::get)
        .saturating_mul(numerator)
        .div_ceil(denominator);
    std::env::var(variable)
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        .filter(|&threads| threads != 0)
        .unwrap_or(default_threads)
}

#[cfg(feature = "cuda")]
pub(crate) fn cuda_lookup_worker_count() -> usize {
    cuda_worker_count("MULTI_STARK_CUDA_LOOKUP_THREADS", 1, 4)
}

#[cfg(feature = "cuda")]
pub(crate) fn cuda_host_pool(name: &'static str, threads: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .thread_name(move |index| format!("cuda-{name}-{index}"))
        .build()
        .expect("failed to build CUDA host worker pool")
}

/// The reference [`ProofConfig`] implementation.
pub struct GoldilocksBlake3Config {
    /// The PCS used to commit polynomials and prove opening proofs.
    pcs: Pcs,
    /// Seed for fresh challengers: a domain-separation tag followed by a
    /// digest of all protocol parameters.
    challenger_seed: Vec<u8>,
    /// Largest log2 degree the PCS can commit to and open.
    max_log_degree: usize,
    /// Largest quotient degree the PCS can serve trace evaluations for
    /// (the FRI blowup factor).
    max_quotient_degree: usize,
    /// Log2 of the blowup the PCS applies when committing.
    log_blowup: usize,
    cap_height: usize,
    fri_parameters: FriParameters,
}

impl GoldilocksBlake3Config {
    /// Public protocol-domain seed used by the reference challenger. Exposed
    /// for constrained transcript replay; this contains no prover secrets.
    pub fn challenger_seed(&self) -> &[u8] {
        &self.challenger_seed
    }

    pub fn cap_height(&self) -> usize {
        self.cap_height
    }

    pub fn fri_parameters(&self) -> FriParameters {
        self.fri_parameters
    }

    /// Enables disk-backed spilling of committed LDE matrices on both CPU and
    /// CUDA provers, writing temporary spill files into `dir`.
    ///
    /// On Unix, spill files are unlinked immediately upon creation so their
    /// disk space is reclaimed automatically on drop, panic, or abnormal
    /// termination. Proofs produced with disk spilling enabled are
    /// byte-identical to proofs produced in memory.
    pub fn with_disk_spill(mut self, dir: impl Into<std::path::PathBuf>) -> Self {
        self.pcs.inner_mut().set_spill_dir(Some(dir.into()));
        self
    }

    /// Disables disk spilling (forces in-memory / VRAM-only LDE storage).
    pub fn without_disk_spill(mut self) -> Self {
        self.pcs.inner_mut().set_spill_dir(None);
        self
    }

    /// Sets where preprocessed LDEs that do not fit on the device are kept
    /// when disk spilling is off, overriding `MULTI_STARK_LDE_STORAGE`.
    /// Proofs are byte-identical under every choice.
    #[cfg(feature = "cuda")]
    pub fn with_lde_storage(mut self, storage: crate::cuda::LdeStorage) -> Self {
        self.pcs.inner_mut().set_lde_storage(Some(storage));
        self
    }

    /// Returns the configured disk-spill directory, if disk spilling is enabled.
    pub fn spill_dir(&self) -> Option<&std::path::Path> {
        self.pcs.spill_dir()
    }

    pub fn new(commitment_parameters: CommitmentParameters, fri_parameters: FriParameters) -> Self {
        Self::with_device(commitment_parameters, fri_parameters, None)
    }

    /// A configuration whose prover lives on the given CUDA device (`None`:
    /// the device `MULTI_STARK_CUDA_DEVICE` names, or 0). Without the
    /// `cuda` feature only device 0 exists. Configurations on distinct
    /// devices prove concurrently in one process.
    ///
    /// Setting `MULTI_STARK_SPILL_DIR` to a non-empty path enables disk-backed
    /// LDE spilling by default on both CPU and CUDA builds; call
    /// [`Self::with_disk_spill`] or [`Self::without_disk_spill`] to override.
    pub fn with_device(
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
        device_id: Option<i32>,
    ) -> Self {
        #[cfg(feature = "cuda")]
        {
            assert_eq!(
                commitment_parameters.cap_height, 0,
                "the CUDA backend currently supports only cap_height = 0"
            );
            assert!(
                (1..=10).contains(&fri_parameters.max_log_arity),
                "the CUDA backend requires 1 <= max_log_arity <= 10 (got {})",
                fri_parameters.max_log_arity
            );
        }
        #[cfg(feature = "cuda")]
        let (mut pcs, _dft) = new_pcs(
            commitment_parameters,
            fri_parameters,
            device_id.unwrap_or_else(crate::cuda::configured_device),
        );
        #[cfg(not(feature = "cuda"))]
        let (mut pcs, _dft) = {
            assert!(
                device_id.is_none_or(|device| device == 0),
                "no CUDA backend to place a prover on device {device_id:?}"
            );
            new_pcs(commitment_parameters, fri_parameters)
        };
        if let Some(dir) = std::env::var_os("MULTI_STARK_SPILL_DIR")
            && !dir.is_empty()
        {
            pcs.set_spill_dir(Some(std::path::PathBuf::from(dir)));
        }
        // Seed the challenger with a protocol tag for domain separation,
        // followed by every protocol parameter. Binding the parameters into
        // the seed means transcripts produced under different parameters
        // never collide (see the transcript contract on
        // [`ProofConfig::initialise_challenger`]).
        let mut challenger_seed = b"multi-stark/v0".to_vec();
        for parameter in [
            commitment_parameters.log_blowup,
            commitment_parameters.cap_height,
            fri_parameters.log_final_poly_len,
            fri_parameters.max_log_arity,
            fri_parameters.num_queries,
            fri_parameters.commit_proof_of_work_bits,
            fri_parameters.query_proof_of_work_bits,
        ] {
            let parameter = u64::try_from(parameter).expect("parameter exceeds u64");
            challenger_seed.extend_from_slice(&parameter.to_le_bytes());
        }
        let max_log_degree = Val::TWO_ADICITY - commitment_parameters.log_blowup;
        let max_quotient_degree = 1 << commitment_parameters.log_blowup;
        Self {
            pcs: Pcs::new(pcs, commitment_parameters, fri_parameters),
            challenger_seed,
            max_log_degree,
            max_quotient_degree,
            log_blowup: commitment_parameters.log_blowup,
            cap_height: commitment_parameters.cap_height,
            fri_parameters,
        }
    }
}

impl ProofConfig for GoldilocksBlake3Config {
    type Pcs = Pcs;
    type Challenge = ExtVal;
    type Challenger = Challenger;

    fn pcs(&self) -> &Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V5
    }

    fn initialise_challenger(&self) -> Challenger {
        Challenger::from_hasher(self.challenger_seed.clone(), Blake3)
    }

    fn initialise_challenger_for_mode(&self, _mode: TranscriptMode) -> Challenger {
        self.initialise_challenger()
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.log_blowup
    }

    fn validate_commitment_cap(
        &self,
        commit: &crate::config::Com<Self>,
        max_log_lde_height: usize,
    ) -> bool {
        crate::p3_adapter::cap::expected_merkle_cap_roots(self.cap_height, max_log_lde_height)
            == Some(commit.num_roots())
    }

    /// The stage-one or preprocessed trace at `index` of `data`, on its trace
    /// domain of size `degree`. Delegates directly to
    /// [`crate::cuda::mmcs::CudaMmcs::committed_trace`] so only matrix `index`
    /// is read (or cloned from retained host traces) without calling
    /// `get_matrices`, which would spill all deferred GPU LDEs back to host
    /// RAM.
    #[cfg(feature = "cuda")]
    fn committed_trace(
        &self,
        data: &crate::config::PcsData<Self>,
        index: usize,
        degree: usize,
    ) -> Option<RowMajorMatrix<Val>> {
        use p3_matrix::Matrix;
        let trace = self.pcs.mmcs.committed_trace(data, index, self.log_blowup);
        assert_eq!(trace.height(), degree);
        Some(trace)
    }

    /// The stage-one or preprocessed trace at `index` of `data`, on its trace
    /// domain of size `degree`. Returns the retained 1× original trace without
    /// running any DFT when available; otherwise interpolates from the `gH`
    /// coset prefix of the committed LDE.
    #[cfg(not(feature = "cuda"))]
    fn committed_trace(
        &self,
        data: &crate::config::PcsData<Self>,
        index: usize,
        degree: usize,
    ) -> Option<RowMajorMatrix<Val>> {
        use crate::traits::{EvaluationDomain as _, Pcs as _};
        use p3_dft::TwoAdicSubgroupDft;
        if let Some(spilled) = data.spilled_original_trace(index) {
            let trace = spilled.read_all();
            assert_eq!(trace.height(), degree);
            return Some(trace);
        }
        if let Some(trace) = data.clone_in_memory_original_trace(index) {
            assert_eq!(trace.height(), degree);
            return Some(trace);
        }
        let coset = self
            .pcs
            .natural_domain_for_degree(degree)
            .create_disjoint_domain(degree);
        let evaluations = self
            .pcs
            .get_evaluations_on_domain(data, index, coset)
            .to_row_major_matrix();
        let dft = Radix2DitParallel::<Val>::default();
        let coefficients = dft.coset_idft_batch(evaluations, coset.first_point());
        Some(dft.dft_batch(coefficients).to_row_major_matrix())
    }
    #[cfg(feature = "cuda")]
    fn commit_main(
        &self,
        evaluations: Vec<(
            crate::config::Domain<Self>,
            crate::witness::TraceSource<Val>,
        )>,
    ) -> (crate::config::Com<Self>, crate::config::PcsData<Self>) {
        if self.spill_dir().is_some() {
            let mut materialized = evaluations
                .into_iter()
                .map(|(domain, trace)| (domain, trace.materialize(), false));
            return self
                .pcs
                .commit_streaming_with_originals(&mut materialized)
                .expect("commit_main requires at least one trace");
        }
        crate::cuda::witness::commit::<ExtVal, Challenger>(&self.pcs, evaluations)
    }

    #[cfg(feature = "cuda")]
    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        self.pcs
            .commit_streaming_with_originals_recomputable(evaluations)
    }

    #[cfg(feature = "cuda")]
    fn commit_preprocessed_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                std::sync::Arc<RowMajorMatrix<Val>>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        self.pcs.commit_shared_with_originals(evaluations)
    }

    #[cfg(feature = "cuda")]
    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        if self.spill_dir().is_some() {
            let mut materialized = evaluations
                .map(|(domain, trace, retain_1x)| (domain, trace.materialize(), retain_1x));
            return self.pcs.commit_streaming_with_originals(&mut materialized);
        }
        let (evals, retain_flags): (Vec<_>, Vec<bool>) = evaluations
            .map(|(domain, trace, retain_1x)| ((domain, trace), retain_1x))
            .unzip();
        if evals.is_empty() {
            None
        } else {
            Some(
                crate::cuda::witness::commit_streaming::<ExtVal, Challenger>(
                    &self.pcs,
                    evals,
                    &retain_flags,
                ),
            )
        }
    }

    #[cfg(feature = "cuda")]
    fn commit_main_header_only(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        if self.spill_dir().is_some() {
            return self.commit_main_streaming(evaluations);
        }
        let (evals, retain_flags): (Vec<_>, Vec<bool>) = evaluations
            .map(|(domain, trace, retain_1x)| ((domain, trace), retain_1x))
            .unzip();
        if evals.is_empty() {
            None
        } else {
            Some(
                crate::cuda::witness::commit_header_only::<ExtVal, Challenger>(
                    &self.pcs,
                    evals,
                    &retain_flags,
                ),
            )
        }
    }

    #[cfg(feature = "cuda")]
    fn extract_stage_1_tree(
        &self,
        data: &crate::config::PcsData<Self>,
    ) -> Option<crate::config::RetainedStage1Tree> {
        if self.spill_dir().is_some() {
            return None;
        }
        let cap_bytes = crate::cuda::configured_stage1_tree_cap_bytes();
        self.pcs
            .mmcs
            .extract_truncated_tree(data, cap_bytes)
            .map(crate::config::RetainedStage1Tree::new)
    }

    #[cfg(feature = "cuda")]
    fn commit_main_with_retained_tree(
        &self,
        evaluations: Vec<crate::config::MainTraceEvaluation<Self>>,
        retained_tree: crate::config::RetainedStage1Tree,
    ) -> crate::config::MainCommitResult<Self> {
        self.commit_main_with_retained(evaluations, Some(retained_tree), None)
    }

    #[cfg(feature = "cuda")]
    fn take_stage_1_device_traces(
        &self,
        data: &mut crate::config::PcsData<Self>,
        keep_all: bool,
        keep_host: bool,
    ) -> Option<crate::config::RetainedStage1Traces> {
        if self.spill_dir().is_some() {
            return None;
        }
        self.pcs
            .mmcs
            .take_stage_1_device_traces(data, self.log_blowup, keep_all, keep_host)
            .map(|(batch, bytes, count)| {
                crate::config::RetainedStage1Traces::new(batch, bytes, count)
            })
    }

    #[cfg(feature = "cuda")]
    fn take_stage_1_host_traces(
        &self,
        data: &mut crate::config::PcsData<Self>,
    ) -> Vec<Option<RowMajorMatrix<Val>>> {
        if self.spill_dir().is_some() {
            return Vec::new();
        }
        self.pcs.mmcs.take_stage_1_host_traces(data)
    }

    #[cfg(feature = "cuda")]
    fn commit_main_with_retained(
        &self,
        evaluations: Vec<crate::config::MainTraceEvaluation<Self>>,
        retained_tree: Option<crate::config::RetainedStage1Tree>,
        retained_traces: Option<crate::config::RetainedStage1Traces>,
    ) -> crate::config::MainCommitResult<Self> {
        if self.spill_dir().is_some() {
            return Err(evaluations);
        }
        let tree = match retained_tree {
            Some(tree) => match tree.downcast::<crate::cuda::TruncatedMerkleTree>() {
                Ok(tree) => Some(tree),
                Err(_) => return Err(evaluations),
            },
            None => None,
        };
        let traces = retained_traces
            .and_then(|traces| traces.downcast::<crate::cuda::RetainedDevice1xBatch>().ok());
        if tree.is_none() && traces.is_none() {
            return Err(evaluations);
        }
        let (evals, retain_flags): (Vec<_>, Vec<bool>) = evaluations
            .into_iter()
            .map(|(domain, trace, retain_1x)| ((domain, trace), retain_1x))
            .unzip();
        match crate::cuda::witness::commit_with_retained::<ExtVal, Challenger>(
            &self.pcs,
            evals,
            &retain_flags,
            tree,
            traces,
        ) {
            Ok(committed) => Ok(committed),
            Err(evals) => Err(evals
                .into_iter()
                .zip(retain_flags)
                .map(|((domain, trace), retain_1x)| (domain, trace, retain_1x))
                .collect()),
        }
    }

    #[cfg(feature = "cuda")]
    fn device_memory_free_bytes(&self) -> Option<usize> {
        Some(crate::cuda::device_memory_info(self.pcs.dft.device_id()).0)
    }

    #[cfg(feature = "cuda")]
    fn accelerated_witness_pins(
        &self,
        traces: &[crate::witness::TraceSource<Val>],
        shifts: &[Val],
        fixed: &[Option<Vec<ExtVal>>],
        point: ExtVal,
    ) -> Option<crate::pinning::ShardPins<ExtVal>> {
        crate::cuda::evaluate_generated_pins_cuda(
            self.pcs.dft.device_id(),
            traces,
            shifts,
            fixed,
            point,
        )
    }

    #[cfg(not(feature = "cuda"))]
    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        self.pcs.commit_streaming_with_originals(evaluations)
    }

    #[cfg(not(feature = "cuda"))]
    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut materialized =
            evaluations.map(|(domain, trace, retain_1x)| (domain, trace.materialize(), retain_1x));
        self.pcs.commit_streaming_with_originals(&mut materialized)
    }

    #[cfg(not(feature = "cuda"))]
    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: ExtVal,
        fingerprint_challenge: ExtVal,
        mut accumulator: ExtVal,
    ) -> Option<crate::config::AcceleratedLookupCommitment<Self>> {
        use crate::lookup::{
            InMemoryChunk, OwnedWindowChunk, TraceRowChunk, stage_2_trace_chunked,
        };
        use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
        use crate::traits::{Pcs as _, flatten_to_base};

        enum CpuRowChunk<'a> {
            InMemory(InMemoryChunk<'a, Val>),
            Spilled(OwnedWindowChunk<Val>),
        }

        impl TraceRowChunk<Val> for CpuRowChunk<'_> {
            #[inline]
            fn row_pair(&self, local_row: usize) -> (&[Val], &[Val]) {
                match self {
                    Self::InMemory(chunk) => chunk.row_pair(local_row),
                    Self::Spilled(chunk) => chunk.row_pair(local_row),
                }
            }
        }

        enum TraceBacking<'a> {
            Borrowed(&'a RowMajorMatrix<Val>),
            Owned(RowMajorMatrix<Val>),
            Spilled(SpilledMatrix),
        }

        impl TraceBacking<'_> {
            fn load_chunk(&self, start: usize, len: usize) -> CpuRowChunk<'_> {
                match self {
                    Self::Borrowed(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Owned(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Spilled(spilled) => CpuRowChunk::Spilled(OwnedWindowChunk::new(
                        spilled.read_window_with_wrap(start, len),
                    )),
                }
            }
        }

        let spill_dir = self.spill_dir();
        let any_unmaterialized = inputs
            .iter()
            .any(|input| !input.lookup_values.is_materialized());
        if spill_dir.is_none() && !any_unmaterialized {
            return None;
        }

        let mut spill_pack = spill_dir.map(SpillPackWriter::create);
        let mut spilled_ldes =
            Vec::with_capacity(if spill_dir.is_some() { inputs.len() } else { 0 });
        let mut prehashed = Vec::with_capacity(if spill_dir.is_some() { inputs.len() } else { 0 });
        let height_counts: std::collections::HashMap<usize, usize> = if spill_dir.is_some() {
            let mut counts = std::collections::HashMap::new();
            for input in inputs {
                let lde_height = input.lookup_values.height() << self.log_blowup;
                *counts.entry(lde_height).or_insert(0) += 1;
            }
            counts
        } else {
            std::collections::HashMap::new()
        };
        let mut in_memory_ldes =
            Vec::with_capacity(if spill_dir.is_none() { inputs.len() } else { 0 });
        let mut intermediates = Vec::with_capacity(inputs.len());

        for input in inputs {
            let circuit = input.circuit;
            let height = input.lookup_values.height();
            let (stage_2_ext, delta) = if input.lookup_values.is_materialized() {
                input.lookup_values.stage_2_trace(
                    circuit.lookup_group_size,
                    lookup_challenge,
                    &fingerprint_challenge,
                )
            } else if circuit.graph.lookups.is_empty() {
                (
                    RowMajorMatrix::new(vec![ExtVal::ZERO; height], 1),
                    ExtVal::ZERO,
                )
            } else {
                let (s1_data, s1_idx) = input.stage_1;
                let main_backing = if let Some(spilled) = s1_data.spilled_original_trace(s1_idx) {
                    TraceBacking::Spilled(spilled)
                } else if let Some(owned) = s1_data.take_in_memory_original_trace(s1_idx) {
                    TraceBacking::Owned(owned)
                } else {
                    TraceBacking::Owned(
                        self.committed_trace(s1_data, s1_idx, height)
                            .expect("GoldilocksBlake3Config always rebuilds committed traces"),
                    )
                };

                let prep_backing = if circuit.graph.lookup_prefix_uses_preprocessed() {
                    if let Some(pp) = circuit.preprocessed.as_deref() {
                        Some(TraceBacking::Borrowed(pp))
                    } else if let Some((prep_data, prep_idx)) = input.preprocessed {
                        if let Some(spilled) = prep_data.spilled_original_trace(prep_idx) {
                            Some(TraceBacking::Spilled(spilled))
                        } else {
                            Some(TraceBacking::Owned(
                                self.committed_trace(prep_data, prep_idx, height).expect(
                                    "GoldilocksBlake3Config always rebuilds committed traces",
                                ),
                            ))
                        }
                    } else {
                        panic!(
                            "circuit lookup expressions read preprocessed columns, but no preprocessed trace is available"
                        );
                    }
                } else {
                    None
                };

                stage_2_trace_chunked(
                    circuit,
                    height,
                    lookup_challenge,
                    &fingerprint_challenge,
                    |start, len| main_backing.load_chunk(start, len),
                    prep_backing
                        .as_ref()
                        .map(|prep| move |start, len| prep.load_chunk(start, len)),
                )
            };

            accumulator += delta;
            intermediates.push(accumulator);

            let stage_2_base = flatten_to_base::<Val, ExtVal>(stage_2_ext);
            let domain = self.pcs.natural_domain_for_degree(stage_2_base.height());
            let lde = self.pcs.compute_lde(domain, stage_2_base);
            if let Some(pack) = &mut spill_pack {
                if height_counts.get(&lde.height()).copied() == Some(1) {
                    let (spilled, digests) =
                        pack.append_matrix_and_hash(&lde, self.pcs.leaf_domain());
                    spilled_ldes.push(spilled);
                    prehashed.push(Some(digests));
                } else {
                    spilled_ldes.push(pack.append_matrix(&lde));
                    prehashed.push(None);
                }
                // Drop `lde` immediately before building the next circuit's stage-2 trace.
            } else {
                in_memory_ldes.push(lde);
            }
        }

        // Release retained/spilled 1× main traces now that stage-2 is complete.
        // Preprocessed 1× traces stay attached to `ProverKey` for reuse across
        // proofs/shards.
        if let Some(first) = inputs.first() {
            first.stage_1.0.release_original_traces();
        }

        let (commitment, data) = if let Some(mut pack) = spill_pack {
            pack.flush();
            self.pcs
                .commit_spilled_ldes_prehashed(spilled_ldes, None, prehashed)
        } else {
            self.pcs.commit_in_memory_ldes(in_memory_ldes)
        };
        Some((commitment, data, intermediates))
    }

    #[cfg(not(feature = "cuda"))]
    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: ExtVal,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        use crate::p3_adapter::pcs::{lde_from_shifted_coefficients, shifted_quotient_slices};
        use crate::p3_adapter::spill::SpillPackWriter;
        use crate::traits::{EvaluationDomain, Pcs as _, flatten_to_base};

        let spill_dir = self.spill_dir()?;
        let mut pack = SpillPackWriter::create(spill_dir);
        let mut spilled_ldes = Vec::with_capacity(inputs.len());
        let mut prehashed = Vec::with_capacity(inputs.len());
        let dft = self.pcs.quotient_dft();
        let log_blowup = self.log_blowup;
        let mut height_counts = std::collections::HashMap::new();
        for input in inputs {
            let lde_height =
                (input.quotient_domain.size() / input.circuit.quotient_degree()) << log_blowup;
            *height_counts.entry(lde_height).or_insert(0) += 1;
        }

        for input in inputs {
            let circuit = input.circuit;
            let quotient_degree = circuit.quotient_degree();
            let preprocessed_evals = input.preprocessed.map(|(data, idx)| {
                self.pcs
                    .get_evaluations_on_domain(data, idx, input.quotient_domain)
            });
            let stage_1_evals = self.pcs.get_evaluations_on_domain(
                input.stage_1.0,
                input.stage_1.1,
                input.quotient_domain,
            );
            let stage_2_evals = self.pcs.get_evaluations_on_domain(
                input.stage_2.0,
                input.stage_2.1,
                input.quotient_domain,
            );
            let q_vals = crate::prover::quotient_values::<Self>(
                circuit,
                &input.lookup_publics,
                input.trace_domain,
                input.quotient_domain,
                &preprocessed_evals,
                &stage_1_evals,
                &stage_2_evals,
                None,
                alpha,
                input.constraint_count,
            );
            // Release this circuit's trace evaluations before running quotient
            // DFTs and LDE expansion.
            drop(preprocessed_evals);
            drop(stage_1_evals);
            drop(stage_2_evals);

            let quotient_flat = flatten_to_base::<Val, ExtVal>(RowMajorMatrix::new_col(q_vals));
            let sliced = shifted_quotient_slices(
                dft,
                quotient_flat,
                EvaluationDomain::first_point(&input.quotient_domain),
                quotient_degree,
            );
            let lde = lde_from_shifted_coefficients(dft, sliced, log_blowup);
            if height_counts.get(&lde.height()).copied() == Some(1) {
                let (spilled, digests) = pack.append_matrix_and_hash(&lde, self.pcs.leaf_domain());
                spilled_ldes.push(spilled);
                prehashed.push(Some(digests));
            } else {
                spilled_ldes.push(pack.append_matrix(&lde));
                prehashed.push(None);
            }
        }

        pack.flush();
        Some(
            self.pcs
                .commit_spilled_ldes_prehashed(spilled_ldes, None, prehashed),
        )
    }

    fn canonicalize_proof(proof: &mut crate::prover::Proof<Self>) {
        canonicalize_goldilocks_fri_proof::<Self, ExtVal, Mmcs, ExtMmcs>(proof);
    }

    #[cfg(feature = "cuda")]
    fn accelerated_quotient_values(
        &self,
        circuit: &crate::system::Circuit<Val>,
        lookup_publics: &[Val],
        trace_domain: crate::config::Domain<Self>,
        quotient_domain: crate::config::Domain<Self>,
        preprocessed: Option<(&crate::config::PcsData<Self>, usize)>,
        stage_1: (&crate::config::PcsData<Self>, usize),
        stage_2: (&crate::config::PcsData<Self>, usize),
        alpha: ExtVal,
        constraint_count: usize,
    ) -> Option<Vec<ExtVal>> {
        cuda_accelerated_quotient_values(
            circuit,
            lookup_publics,
            trace_domain,
            quotient_domain,
            preprocessed,
            stage_1,
            stage_2,
            alpha,
            constraint_count,
        )
    }

    #[cfg(feature = "cuda")]
    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: ExtVal,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let jobs: Vec<CudaQuotientJob<'_>> = inputs
            .iter()
            .map(|input| CudaQuotientJob {
                circuit: input.circuit,
                lookup_publics: &input.lookup_publics,
                trace_domain: input.trace_domain,
                quotient_domain: input.quotient_domain,
                preprocessed: input.preprocessed,
                stage_1: input.stage_1,
                stage_2: input.stage_2,
                constraint_count: input.constraint_count,
            })
            .collect();
        cuda_accelerated_quotient_commit(
            &self.pcs.dft,
            &self.pcs.mmcs,
            self.log_blowup,
            self.pcs.lde_storage(),
            &jobs,
            alpha,
        )
    }

    #[cfg(feature = "cuda")]
    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: ExtVal,
        fingerprint_challenge: ExtVal,
        accumulator: ExtVal,
    ) -> Option<(
        crate::config::Com<Self>,
        crate::config::PcsData<Self>,
        Vec<ExtVal>,
    )> {
        let jobs: Vec<CudaLookupJob<'_>> = inputs
            .iter()
            .map(|input| CudaLookupJob {
                circuit: input.circuit,
                lookup_values: input.lookup_values,
                preprocessed: input.preprocessed,
                stage_1: input.stage_1,
            })
            .collect();
        cuda_accelerated_lookup_commit(
            &self.pcs.dft,
            &self.pcs.mmcs,
            self.log_blowup,
            self.pcs.lde_storage(),
            &|evaluations| {
                self.pcs.commit_streaming_with_originals_recomputable(
                    &mut evaluations
                        .into_iter()
                        .map(|(domain, trace)| (domain, trace, false)),
                )
            },
            &jobs,
            lookup_challenge,
            fingerprint_challenge,
            accumulator,
        )
    }
}

/// Parameters of the polynomial commitment: Reed-Solomon rate and Merkle
/// tree shape.
#[derive(Clone, Copy)]
pub struct CommitmentParameters {
    pub log_blowup: usize,
    /// Height of the Merkle cap (number of top layers included in the commitment).
    /// A cap height of 0 means only the root is committed.
    pub cap_height: usize,
}

/// Parameters controlling the FRI protocol.
///
/// These parameters determine the concrete security level. The FRI soundness
/// error is approximately `ρ^num_queries` (conjectured; `√ρ^num_queries`
/// proven) where `ρ = 2^(-log_blowup)` (set in [`CommitmentParameters`]).
/// See the verifier module docs for the full soundness argument.
#[derive(Clone, Copy)]
pub struct FriParameters {
    /// Log2 of the degree of the final polynomial (0 means a constant).
    pub log_final_poly_len: usize,
    /// Maximum folding arity per FRI round (log2). A value of 1 means binary folding.
    pub max_log_arity: usize,
    /// Number of query repetitions for soundness amplification.
    pub num_queries: usize,
    /// Number of bits for the PoW phase before sampling _each_ batching challenge.
    pub commit_proof_of_work_bits: usize,
    /// Number of bits for the PoW phase before sampling the queries.
    pub query_proof_of_work_bits: usize,
}

#[cfg(test)]
pub(crate) type Blake3CompressionFunction = CompressionFunctionFromHasher<Blake3, 2, 32>;

#[cfg(feature = "cuda")]
impl CudaPcsDft<Val> for CudaDft {
    fn coset_lde_workspace_bytes(
        &self,
        height: usize,
        width: usize,
        added_bits: usize,
        shift: Val,
    ) -> usize {
        if width == 0 {
            return 0;
        }
        // A transform beyond sppark's compiled domain cannot run at all.
        if p3_util::log2_strict_usize(height) + added_bits > crate::cuda::sppark::max_log_domain() {
            return usize::MAX;
        }
        let plan = self.lde_plan(height, width, added_bits, shift);
        plan.scratch_bytes().saturating_add(plan.constant_bytes())
    }

    fn prepare_coset_lde_constants(&self, height: usize, added_bits: usize, shift: Val) {
        self.prepare_coset_lde_constants(height, added_bits, shift);
    }

    fn coset_lde_batch_resident(
        &self,
        matrix: &RowMajorMatrix<Val>,
        added_bits: usize,
        shift: Val,
    ) -> crate::cuda::CudaLde {
        self.coset_lde_batch_resident(matrix, added_bits, shift)
    }

    fn coset_lde_batch_resident_many(
        &self,
        matrices: &[&RowMajorMatrix<Val>],
        added_bits: usize,
        shift: Val,
        release_traces: bool,
        max_batch_temp_bytes: usize,
    ) -> Vec<crate::cuda::CudaLde> {
        self.coset_lde_batch_resident_many(
            matrices,
            added_bits,
            shift,
            release_traces,
            max_batch_temp_bytes,
        )
    }

    fn try_coset_lde_batch_host(
        &self,
        matrix: &RowMajorMatrix<Val>,
        added_bits: usize,
        shift: Val,
    ) -> Option<RowMajorMatrix<Val>> {
        self.try_auxiliary_coset_lde(matrix, added_bits, shift)
    }

    fn coset_lde_spilled(
        &self,
        matrix: &RowMajorMatrix<Val>,
        added_bits: usize,
        shift: Val,
        pack: &mut crate::p3_adapter::spill::SpillPackWriter,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (
        crate::p3_adapter::spill::SpilledMatrix,
        Option<Vec<[u8; 32]>>,
    ) {
        self.coset_lde_spilled(matrix, added_bits, shift, pack, unique_leaf_hash)
    }

    fn coset_lde_to_host(
        &self,
        matrix: &RowMajorMatrix<Val>,
        added_bits: usize,
        shift: Val,
        unique_leaf_hash: Option<(Blake3Domain, Option<&[u8; 32]>)>,
    ) -> (RowMajorMatrix<Val>, Option<Vec<[u8; 32]>>) {
        self.coset_lde_to_host(matrix, added_bits, shift, unique_leaf_hash)
    }

    fn lde_to_host(&self, lde: &crate::cuda::CudaLde) -> RowMajorMatrix<Val> {
        lde.to_row_major_matrix()
    }
}

type Dft = Radix2DitParallel<Val>;
#[cfg(not(feature = "cuda"))]
type PcsDft = Dft;
#[cfg(feature = "cuda")]
type PcsDft = CudaDft;

fn new_mmcs(cap_height: usize, #[cfg(feature = "cuda")] device_id: i32) -> Mmcs {
    #[cfg(not(feature = "cuda"))]
    {
        crate::p3_adapter::spill::SpillableMmcs::new_plain(cap_height)
    }
    #[cfg(feature = "cuda")]
    {
        crate::cuda::mmcs::CudaMmcs::new_plain(cap_height, device_id)
    }
}

fn canonicalize_goldilocks_fri_proof<SC, EF, InputMmcs, FriMmcs>(
    proof: &mut crate::prover::Proof<SC>,
) where
    EF: ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
    InputMmcs: p3_commit::Mmcs<Val>,
    FriMmcs: p3_commit::Mmcs<EF>,
    SC: ProofConfig<Challenge = EF>,
    SC::Pcs: crate::traits::Pcs<
            F = Val,
            Challenge = EF,
            Proof = p3_fri::FriProof<
                EF,
                FriMmcs,
                Val,
                Vec<p3_fri::BatchMultiOpening<Val, InputMmcs>>,
            >,
        >,
{
    fn canonical_base(value: &mut Val) {
        *value = Val::from_u64(value.as_canonical_u64());
    }

    fn canonical_ext<EF: ExtensionField<Val> + crate::traits::ExtensionOf<Val>>(value: &mut EF) {
        let coefficients: &[Val] =
            <EF as crate::traits::ExtensionOf<Val>>::as_basis_coefficients_slice(value);
        *value = <EF as crate::traits::ExtensionOf<Val>>::from_basis_coefficients_fn(|i| {
            Val::from_u64(coefficients[i].as_canonical_u64())
        });
    }

    fn canonical_opened<EF: ExtensionField<Val> + crate::traits::ExtensionOf<Val>>(
        round: &mut p3_commit::OpenedValuesForRound<EF>,
    ) {
        for matrix in round {
            for point in matrix {
                point.iter_mut().for_each(canonical_ext::<EF>);
            }
        }
    }

    proof
        .intermediate_accumulators
        .iter_mut()
        .for_each(canonical_ext::<EF>);
    canonical_opened(&mut proof.quotient_opened_values);
    if let Some(round) = &mut proof.preprocessed_opened_values {
        canonical_opened(round);
    }
    canonical_opened(&mut proof.stage_1_opened_values);
    canonical_opened(&mut proof.stage_2_opened_values);

    let fri = &mut proof.opening_proof;
    fri.commit_pow_witnesses.iter_mut().for_each(canonical_base);
    canonical_base(&mut fri.query_pow_witness);
    fri.final_poly.iter_mut().for_each(canonical_ext::<EF>);
    for opening in &mut fri.input_openings {
        for query in &mut opening.opened_values {
            for row in query {
                row.iter_mut().for_each(canonical_base);
            }
        }
    }
    for step in &mut fri.commit_phase_openings {
        for siblings in &mut step.sibling_values {
            siblings.iter_mut().for_each(canonical_ext::<EF>);
        }
    }
}

/// Extension MMCS for Protocol `v6` over any challenge extension `EF`.
pub type V6ExtMmcs<EF> = ExtensionMmcs<Val, EF, Mmcs>;

/// Inner PCS for Protocol `v6` over any challenge extension `EF` (CPU).
#[cfg(not(feature = "cuda"))]
pub type V6InnerPcs<EF> =
    DomainMappedPcs<crate::p3_adapter::spill::SpillableTwoAdicFriPcs<PcsDft, V6ExtMmcs<EF>>>;
/// Inner PCS for Protocol `v6` over any challenge extension `EF` (CUDA).
#[cfg(feature = "cuda")]
pub type V6InnerPcs<EF> =
    DomainMappedPcs<crate::cuda::pcs::CudaTwoAdicFriPcs<Val, PcsDft, Mmcs, V6ExtMmcs<EF>>>;

/// Protocol `v6` FRI PCS parameterized over any Goldilocks challenge extension
/// `EF` (degree-3 cubic trinomial [`ExtVal3`] or degree-2 binomial [`ExtVal2`]).
pub type V6Pcs<EF> = crate::p3_adapter::pcs::FriPcs<
    Val,
    EF,
    DomainChallenger<EF>,
    Dft,
    Mmcs,
    V6ExtMmcs<EF>,
    V6InnerPcs<EF>,
>;

/// Protocol `v6` Goldilocks/BLAKE3 configuration over the degree-3 cubic
/// trinomial extension $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - X - 1)$
/// (192-bit field, 128-bit conjectured / 100+ bit provable soundness with
/// multilinear tensor FRI batching and domain-separated BLAKE3).
pub type GoldilocksBlake3V6Config = GoldilocksV6Config<ExtVal3>;

/// Protocol `v6` Goldilocks/BLAKE3 configuration over the degree-2 binomial
/// extension $\mathbb{F}_{p^2} = \mathbb{F}_p[X]/(X^2 - 7)$ (same hardened `v6`
/// transcript, VK digest, domain-separated BLAKE3, and tensor FRI batching as
/// [`GoldilocksBlake3V6Config`], useful for apples-to-apples benchmarking).
pub type GoldilocksBlake3V6Fp2Config = GoldilocksV6Config<ExtVal2>;

/// Hardened Protocol `v6` [`ProofConfig`] parameterized by Goldilocks
/// challenge extension `EF`.
///
/// Protocol `v6` cryptographic guarantees:
/// - Zero-overhead BLAKE3 `derive_key` domain separation across Merkle leaves
///   (`"multi-stark/v6/merkle/leaf"`), Merkle internal 2-to-1 compressions
///   (`"multi-stark/v6/merkle/compress"`), single-proof transcripts
///   (`"multi-stark/v6/transcript/single"`), batch-proof transcripts
///   (`"multi-stark/v6/transcript/batch"`), and VK/constraint-graph digests
///   (`"multi-stark/v6/vk"`).
/// - Explicit extension degree, extension modulus, FRI batching mode, and full
///   canonical VK/constraint-graph digest bound into the transcript.
/// - Multilinear tensor FRI batching (`FriBatching::Tensor`, default) or
///   Horner batching (`FriBatching::Horner`).
pub struct GoldilocksV6Config<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    pcs: V6Pcs<EF>,
    challenger_seed: Vec<u8>,
    max_log_degree: usize,
    max_quotient_degree: usize,
    log_blowup: usize,
    cap_height: usize,
    commitment_parameters: CommitmentParameters,
    fri_parameters: FriParameters,
    fri_batching: FriBatching,
    stage_1_pinning: bool,
    batch_row_budget: Option<BatchRowBudget>,
}

/// The largest log height of a low-degree extension under a `v6`
/// configuration without stage-1 pinning: `2^31`, one below the two-adicity
/// of Goldilocks. The one-shard soundness theorems of the unpinned verifier
/// (CertiFRI, `unpinnedMaxLogLdeHeight`) bound the opening error through the
/// Johnson list size, which grows with the evaluation domain; with log blowup
/// `2` and binary folding, and at the ultra-compact `EP1` parameters that bound
/// reaches 128 bits only for domains of at most `2^31` points. With pinning,
/// the row budgets bound a batch instead and the cap is the two-adicity.
pub const V6_UNPINNED_MAX_LOG_LDE_HEIGHT: usize = 31;

/// The largest log trace height of a `v6` configuration: the two-adicity
/// minus `log_blowup` with stage-1 pinning,
/// [`V6_UNPINNED_MAX_LOG_LDE_HEIGHT`] minus `log_blowup` without.
pub const fn v6_max_log_degree(log_blowup: usize, stage_1_pinning: bool) -> usize {
    let lde = if stage_1_pinning {
        Val::TWO_ADICITY
    } else {
        V6_UNPINNED_MAX_LOG_LDE_HEIGHT
    };
    lde.saturating_sub(log_blowup)
}

/// The `v6` challenger seed: the tag `multi-stark/v6`, then as little-endian
/// `u64`s the extension degree, the modulus tag and its parameter, the FRI
/// batching tag and the seven commitment and FRI parameters. With stage-1
/// pinning ([`ProofConfig::stage_1_pinning`]) one more `u64`, `1`, follows.
/// Every transcript continues the seed with the extension degree observed as
/// a `u64` (`2` or `3`, never `1`), so no transcript of one setting is a
/// transcript of the other.
fn build_v6_challenger_seed<EF: crate::traits::ExtensionOf<Val>>(
    commitment_parameters: CommitmentParameters,
    fri_parameters: FriParameters,
    fri_batching: FriBatching,
    stage_1_pinning: bool,
) -> Vec<u8> {
    let modulus = EF::MODULUS;
    let modulus_param = match modulus {
        ExtensionModulus::Binomial { w } => w.as_canonical_u64(),
        ExtensionModulus::Base | ExtensionModulus::CubicTrinomial => 0u64,
    };
    let mut seed = b"multi-stark/v6".to_vec();
    let params = [
        u64::try_from(EF::D).expect("extension degree exceeds u64"),
        u64::from(modulus.tag()),
        modulus_param,
        fri_batching.tag(),
        u64::try_from(commitment_parameters.log_blowup).expect("parameter exceeds u64"),
        u64::try_from(commitment_parameters.cap_height).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.log_final_poly_len).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.max_log_arity).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.num_queries).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.commit_proof_of_work_bits).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.query_proof_of_work_bits).expect("parameter exceeds u64"),
    ];
    for p in params {
        seed.extend_from_slice(&p.to_le_bytes());
    }
    if stage_1_pinning {
        seed.extend_from_slice(&1u64.to_le_bytes());
    }
    seed
}

impl<EF> GoldilocksV6Config<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    /// Creates a Protocol `v6` configuration using multilinear tensor FRI
    /// batching ([`FriBatching::Tensor`]) by default.
    pub fn new(commitment_parameters: CommitmentParameters, fri_parameters: FriParameters) -> Self {
        Self::with_device(
            commitment_parameters,
            fri_parameters,
            FriBatching::Tensor,
            None,
        )
    }

    /// Creates a Protocol `v6` configuration with an explicit [`FriBatching`]
    /// strategy (`Tensor` or `Horner`).
    pub fn new_with_batching(
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
        fri_batching: FriBatching,
    ) -> Self {
        Self::with_device(commitment_parameters, fri_parameters, fri_batching, None)
    }

    /// Creates a Protocol `v6` configuration targeting an optional CUDA device.
    pub fn with_device(
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
        fri_batching: FriBatching,
        device_id: Option<i32>,
    ) -> Self {
        #[cfg(feature = "cuda")]
        {
            assert_eq!(
                commitment_parameters.cap_height, 0,
                "the CUDA backend currently supports only cap_height = 0"
            );
            assert!(
                (1..=10).contains(&fri_parameters.max_log_arity),
                "the CUDA backend requires 1 <= max_log_arity <= 10 (got {})",
                fri_parameters.max_log_arity
            );
        }
        #[cfg(not(feature = "cuda"))]
        let pcs = {
            assert!(
                device_id.is_none_or(|device| device == 0),
                "no CUDA backend to place a prover on device {device_id:?}"
            );
            let val_mmcs =
                crate::p3_adapter::spill::SpillableMmcs::new_v6(commitment_parameters.cap_height);
            let ext_mmcs = ExtensionMmcs::new(val_mmcs.clone());
            let inner_parameters = InnerFriParameters {
                log_blowup: commitment_parameters.log_blowup,
                log_final_poly_len: fri_parameters.log_final_poly_len,
                max_log_arity: fri_parameters.max_log_arity,
                num_queries: fri_parameters.num_queries,
                commit_proof_of_work_bits: fri_parameters.commit_proof_of_work_bits,
                query_proof_of_work_bits: fri_parameters.query_proof_of_work_bits,
                mmcs: ext_mmcs,
            };
            let mut inner = crate::p3_adapter::spill::SpillableTwoAdicFriPcs::new(
                PcsDft::default(),
                val_mmcs,
                inner_parameters,
            )
            .with_batching(fri_batching);
            if let Some(dir) = std::env::var_os("MULTI_STARK_SPILL_DIR")
                && !dir.is_empty()
            {
                inner.set_spill_dir(Some(std::path::PathBuf::from(dir)));
            }
            DomainMappedPcs::new(inner)
        };
        #[cfg(feature = "cuda")]
        let pcs = {
            let dev = device_id.unwrap_or_else(crate::cuda::configured_device);
            let val_mmcs =
                crate::cuda::mmcs::CudaMmcs::new_v6(commitment_parameters.cap_height, dev);
            let ext_mmcs = ExtensionMmcs::new(val_mmcs.clone());
            let inner_parameters = InnerFriParameters {
                log_blowup: commitment_parameters.log_blowup,
                log_final_poly_len: fri_parameters.log_final_poly_len,
                max_log_arity: fri_parameters.max_log_arity,
                num_queries: fri_parameters.num_queries,
                commit_proof_of_work_bits: fri_parameters.commit_proof_of_work_bits,
                query_proof_of_work_bits: fri_parameters.query_proof_of_work_bits,
                mmcs: ext_mmcs,
            };
            let pcs_dft = CudaDft::new(dev);
            let mut inner =
                crate::cuda::pcs::CudaTwoAdicFriPcs::new(pcs_dft, val_mmcs, inner_parameters)
                    .with_batching(fri_batching);
            if let Some(dir) = std::env::var_os("MULTI_STARK_SPILL_DIR")
                && !dir.is_empty()
            {
                inner.set_spill_dir(Some(std::path::PathBuf::from(dir)));
            }
            DomainMappedPcs::new(inner)
        };

        let challenger_seed = build_v6_challenger_seed::<EF>(
            commitment_parameters,
            fri_parameters,
            fri_batching,
            false,
        );
        let max_log_degree = v6_max_log_degree(commitment_parameters.log_blowup, false);
        let max_quotient_degree = 1 << commitment_parameters.log_blowup;
        Self {
            pcs: V6Pcs::new(pcs, commitment_parameters, fri_parameters),
            challenger_seed,
            max_log_degree,
            max_quotient_degree,
            log_blowup: commitment_parameters.log_blowup,
            cap_height: commitment_parameters.cap_height,
            commitment_parameters,
            fri_parameters,
            fri_batching,
            stage_1_pinning: false,
            batch_row_budget: None,
        }
    }

    /// Turns stage-1 pinning of batches on or off
    /// ([`ProofConfig::stage_1_pinning`]) and updates the challenger seed.
    /// Meant for systems proved in batches of several circuits or shards.
    pub fn with_stage_1_pinning(mut self, enabled: bool) -> Self {
        self.stage_1_pinning = enabled;
        self.max_log_degree = v6_max_log_degree(self.log_blowup, enabled);
        self.challenger_seed = build_v6_challenger_seed::<EF>(
            self.commitment_parameters,
            self.fri_parameters,
            self.fri_batching,
            enabled,
        );
        self
    }

    /// Sets the row budgets the batch verifier enforces under stage-1 pinning
    /// ([`ProofConfig::batch_row_budget`]); `None` admits every batch. The
    /// challenger seed, the prover and the proof bytes do not depend on it.
    pub fn with_batch_row_budget(mut self, budget: Option<BatchRowBudget>) -> Self {
        self.batch_row_budget = budget;
        self
    }

    /// Public protocol-domain seed used by the `v6` challenger.
    pub fn challenger_seed(&self) -> &[u8] {
        &self.challenger_seed
    }

    pub fn cap_height(&self) -> usize {
        self.cap_height
    }

    pub fn fri_parameters(&self) -> FriParameters {
        self.fri_parameters
    }

    pub fn fri_batching(&self) -> FriBatching {
        self.fri_batching
    }

    /// Switches the FRI opening batching mode (`Horner` or `Tensor`), updating
    /// both the PCS and the protocol challenger seed.
    pub fn with_fri_batching(self, fri_batching: FriBatching) -> Self {
        let spill = self.spill_dir().map(std::path::Path::to_path_buf);
        #[cfg(feature = "cuda")]
        let device = Some(self.pcs.inner().dft.device_id());
        #[cfg(not(feature = "cuda"))]
        let device = None;
        let cfg = Self::with_device(
            self.commitment_parameters,
            self.fri_parameters,
            fri_batching,
            device,
        )
        .with_stage_1_pinning(self.stage_1_pinning)
        .with_batch_row_budget(self.batch_row_budget);
        match spill {
            Some(dir) => cfg.with_disk_spill(dir),
            None => cfg.without_disk_spill(),
        }
    }

    /// Enables disk-backed spilling of committed LDE matrices on both CPU and
    /// CUDA provers.
    pub fn with_disk_spill(mut self, dir: impl Into<std::path::PathBuf>) -> Self {
        self.pcs
            .inner_mut()
            .inner_mut()
            .set_spill_dir(Some(dir.into()));
        self
    }

    /// Disables disk spilling (forces in-memory / VRAM-only LDE storage).
    pub fn without_disk_spill(mut self) -> Self {
        self.pcs.inner_mut().inner_mut().set_spill_dir(None);
        self
    }

    /// Sets where preprocessed LDEs that do not fit on the device are kept
    /// when disk spilling is off, overriding `MULTI_STARK_LDE_STORAGE`.
    /// Proofs are byte-identical under every choice.
    #[cfg(feature = "cuda")]
    pub fn with_lde_storage(mut self, storage: crate::cuda::LdeStorage) -> Self {
        self.pcs
            .inner_mut()
            .inner_mut()
            .set_lde_storage(Some(storage));
        self
    }

    /// Returns the configured disk-spill directory, if enabled.
    pub fn spill_dir(&self) -> Option<&std::path::Path> {
        self.pcs.spill_dir()
    }
}

impl<EF> ProofConfig for GoldilocksV6Config<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    type Pcs = V6Pcs<EF>;
    type Challenge = EF;
    type Challenger = DomainChallenger<EF>;

    fn pcs(&self) -> &Self::Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V6
    }

    fn stage_1_pinning(&self) -> bool {
        self.stage_1_pinning
    }

    fn batch_row_budget(&self) -> Option<BatchRowBudget> {
        self.batch_row_budget
    }

    fn initialise_challenger(&self) -> Self::Challenger {
        self.initialise_challenger_for_mode(TranscriptMode::Single)
    }

    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger {
        let domain = match mode {
            TranscriptMode::Single => Blake3Domain::TranscriptSingle,
            TranscriptMode::Batch => Blake3Domain::TranscriptBatch,
        };
        DomainChallenger::from_domain(self.challenger_seed.clone(), domain)
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.log_blowup
    }

    fn validate_commitment_cap(
        &self,
        commit: &crate::config::Com<Self>,
        max_log_lde_height: usize,
    ) -> bool {
        crate::p3_adapter::cap::expected_merkle_cap_roots(self.cap_height, max_log_lde_height)
            == Some(commit.num_roots())
    }

    #[cfg(feature = "cuda")]
    fn committed_trace(
        &self,
        data: &crate::config::PcsData<Self>,
        index: usize,
        degree: usize,
    ) -> Option<RowMajorMatrix<Val>> {
        use p3_matrix::Matrix;
        let trace = self
            .pcs
            .inner()
            .mmcs
            .committed_trace(data, index, self.log_blowup);
        assert_eq!(trace.height(), degree);
        Some(trace)
    }

    #[cfg(not(feature = "cuda"))]
    fn committed_trace(
        &self,
        data: &crate::config::PcsData<Self>,
        index: usize,
        degree: usize,
    ) -> Option<RowMajorMatrix<Val>> {
        use crate::traits::{EvaluationDomain as _, Pcs as _};
        use p3_dft::TwoAdicSubgroupDft;
        if let Some(spilled) = data.spilled_original_trace(index) {
            let trace = spilled.read_all();
            assert_eq!(trace.height(), degree);
            return Some(trace);
        }
        if let Some(trace) = data.clone_in_memory_original_trace(index) {
            assert_eq!(trace.height(), degree);
            return Some(trace);
        }
        let coset = self
            .pcs
            .natural_domain_for_degree(degree)
            .create_disjoint_domain(degree);
        let evaluations = self
            .pcs
            .get_evaluations_on_domain(data, index, coset)
            .to_row_major_matrix();
        let dft = Radix2DitParallel::<Val>::default();
        let coefficients = dft.coset_idft_batch(evaluations, coset.first_point());
        Some(dft.dft_batch(coefficients).to_row_major_matrix())
    }

    #[cfg(not(feature = "cuda"))]
    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut inner_evals =
            evaluations.map(|(domain, mat, retain_1x)| (domain.into_inner(), mat, retain_1x));
        self.pcs.commit_streaming_with_originals(&mut inner_evals)
    }

    #[cfg(not(feature = "cuda"))]
    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut inner_evals = evaluations.map(|(domain, trace, retain_1x)| {
            (domain.into_inner(), trace.materialize(), retain_1x)
        });
        self.pcs.commit_streaming_with_originals(&mut inner_evals)
    }

    #[cfg(not(feature = "cuda"))]
    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: EF,
        fingerprint_challenge: EF,
        mut accumulator: EF,
    ) -> Option<crate::config::AcceleratedLookupCommitment<Self>> {
        use crate::lookup::{
            InMemoryChunk, OwnedWindowChunk, TraceRowChunk, stage_2_trace_chunked,
        };
        use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
        use crate::traits::{Pcs as _, flatten_to_base};

        enum CpuRowChunk<'a> {
            InMemory(InMemoryChunk<'a, Val>),
            Spilled(OwnedWindowChunk<Val>),
        }

        impl TraceRowChunk<Val> for CpuRowChunk<'_> {
            #[inline]
            fn row_pair(&self, local_row: usize) -> (&[Val], &[Val]) {
                match self {
                    Self::InMemory(chunk) => chunk.row_pair(local_row),
                    Self::Spilled(chunk) => chunk.row_pair(local_row),
                }
            }
        }

        enum TraceBacking<'a> {
            Borrowed(&'a RowMajorMatrix<Val>),
            Owned(RowMajorMatrix<Val>),
            Spilled(SpilledMatrix),
        }

        impl TraceBacking<'_> {
            fn load_chunk(&self, start: usize, len: usize) -> CpuRowChunk<'_> {
                match self {
                    Self::Borrowed(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Owned(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Spilled(spilled) => CpuRowChunk::Spilled(OwnedWindowChunk::new(
                        spilled.read_window_with_wrap(start, len),
                    )),
                }
            }
        }

        let spill_dir = self.spill_dir();
        let any_unmaterialized = inputs
            .iter()
            .any(|input| !input.lookup_values.is_materialized());
        if spill_dir.is_none() && !any_unmaterialized {
            return None;
        }

        let mut spill_pack = spill_dir.map(SpillPackWriter::create);
        let mut spilled_ldes =
            Vec::with_capacity(if spill_dir.is_some() { inputs.len() } else { 0 });
        let mut prehashed = Vec::with_capacity(if spill_dir.is_some() { inputs.len() } else { 0 });
        let height_counts: std::collections::HashMap<usize, usize> = if spill_dir.is_some() {
            let mut counts = std::collections::HashMap::new();
            for input in inputs {
                let lde_height = input.lookup_values.height() << self.log_blowup;
                *counts.entry(lde_height).or_insert(0) += 1;
            }
            counts
        } else {
            std::collections::HashMap::new()
        };
        let mut in_memory_ldes =
            Vec::with_capacity(if spill_dir.is_none() { inputs.len() } else { 0 });
        let mut intermediates = Vec::with_capacity(inputs.len());
        let leaf_domain = self.pcs.leaf_domain();

        for input in inputs {
            let circuit = input.circuit;
            let height = input.lookup_values.height();
            let (stage_2_ext, delta) = if input.lookup_values.is_materialized() {
                input.lookup_values.stage_2_trace(
                    circuit.lookup_group_size,
                    lookup_challenge,
                    &fingerprint_challenge,
                )
            } else if circuit.graph.lookups.is_empty() {
                (
                    RowMajorMatrix::new(vec![<EF as PrimeCharacteristicRing>::ZERO; height], 1),
                    <EF as PrimeCharacteristicRing>::ZERO,
                )
            } else {
                let (s1_data, s1_idx) = input.stage_1;
                let main_backing = if let Some(spilled) = s1_data.spilled_original_trace(s1_idx) {
                    TraceBacking::Spilled(spilled)
                } else if let Some(owned) = s1_data.take_in_memory_original_trace(s1_idx) {
                    TraceBacking::Owned(owned)
                } else {
                    let trace_domain = self.pcs.natural_domain_for_degree(height);
                    TraceBacking::Owned(
                        self.pcs
                            .get_evaluations_on_domain(s1_data, s1_idx, trace_domain)
                            .to_row_major_matrix(),
                    )
                };

                let prep_backing = if circuit.graph.lookup_prefix_uses_preprocessed() {
                    if let Some(pp) = circuit.preprocessed.as_deref() {
                        Some(TraceBacking::Borrowed(pp))
                    } else if let Some((prep_data, prep_idx)) = input.preprocessed {
                        if let Some(spilled) = prep_data.spilled_original_trace(prep_idx) {
                            Some(TraceBacking::Spilled(spilled))
                        } else {
                            let trace_domain = self.pcs.natural_domain_for_degree(height);
                            Some(TraceBacking::Owned(
                                self.pcs
                                    .get_evaluations_on_domain(prep_data, prep_idx, trace_domain)
                                    .to_row_major_matrix(),
                            ))
                        }
                    } else {
                        panic!(
                            "circuit lookup expressions read preprocessed columns, but no preprocessed trace is available"
                        );
                    }
                } else {
                    None
                };

                stage_2_trace_chunked(
                    circuit,
                    height,
                    lookup_challenge,
                    &fingerprint_challenge,
                    |start, len| main_backing.load_chunk(start, len),
                    prep_backing
                        .as_ref()
                        .map(|prep| move |start, len| prep.load_chunk(start, len)),
                )
            };

            accumulator += delta;
            intermediates.push(accumulator);

            let stage_2_base = flatten_to_base::<Val, EF>(stage_2_ext);
            let domain = self.pcs.natural_domain_for_degree(stage_2_base.height());
            let lde = self.pcs.compute_lde(domain.into_inner(), stage_2_base);
            if let Some(pack) = &mut spill_pack {
                if height_counts.get(&lde.height()).copied() == Some(1) {
                    let (spilled, digests) = pack.append_matrix_and_hash(&lde, leaf_domain);
                    spilled_ldes.push(spilled);
                    prehashed.push(Some(digests));
                } else {
                    spilled_ldes.push(pack.append_matrix(&lde));
                    prehashed.push(None);
                }
            } else {
                in_memory_ldes.push(lde);
            }
        }

        if let Some(first) = inputs.first() {
            first.stage_1.0.release_original_traces();
        }

        let (commitment, data) = if let Some(mut pack) = spill_pack {
            pack.flush();
            self.pcs
                .commit_spilled_ldes_prehashed(spilled_ldes, None, prehashed)
        } else {
            self.pcs.commit_in_memory_ldes(in_memory_ldes)
        };
        Some((commitment, data, intermediates))
    }

    #[cfg(not(feature = "cuda"))]
    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: EF,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        use crate::p3_adapter::pcs::{lde_from_shifted_coefficients, shifted_quotient_slices};
        use crate::p3_adapter::spill::SpillPackWriter;
        use crate::traits::{EvaluationDomain, Pcs as _, flatten_to_base};

        let spill_dir = self.spill_dir()?;
        let mut pack = SpillPackWriter::create(spill_dir);
        let mut spilled_ldes = Vec::with_capacity(inputs.len());
        let mut prehashed = Vec::with_capacity(inputs.len());
        let dft = self.pcs.quotient_dft();
        let log_blowup = self.log_blowup;
        let leaf_domain = self.pcs.leaf_domain();
        let mut height_counts = std::collections::HashMap::new();
        for input in inputs {
            let lde_height =
                (input.quotient_domain.size() / input.circuit.quotient_degree()) << log_blowup;
            *height_counts.entry(lde_height).or_insert(0) += 1;
        }

        for input in inputs {
            let circuit = input.circuit;
            let quotient_degree = circuit.quotient_degree();
            let preprocessed_evals = input.preprocessed.map(|(data, idx)| {
                self.pcs
                    .get_evaluations_on_domain(data, idx, input.quotient_domain)
            });
            let stage_1_evals = self.pcs.get_evaluations_on_domain(
                input.stage_1.0,
                input.stage_1.1,
                input.quotient_domain,
            );
            let stage_2_evals = self.pcs.get_evaluations_on_domain(
                input.stage_2.0,
                input.stage_2.1,
                input.quotient_domain,
            );
            let q_vals = crate::prover::quotient_values::<Self>(
                circuit,
                &input.lookup_publics,
                input.trace_domain,
                input.quotient_domain,
                &preprocessed_evals,
                &stage_1_evals,
                &stage_2_evals,
                None,
                alpha,
                input.constraint_count,
            );
            drop(preprocessed_evals);
            drop(stage_1_evals);
            drop(stage_2_evals);

            let quotient_flat = flatten_to_base::<Val, EF>(RowMajorMatrix::new_col(q_vals));
            let sliced = shifted_quotient_slices(
                dft,
                quotient_flat,
                EvaluationDomain::first_point(&input.quotient_domain),
                quotient_degree,
            );
            let lde = lde_from_shifted_coefficients(dft, sliced, log_blowup);
            if height_counts.get(&lde.height()).copied() == Some(1) {
                let (spilled, digests) = pack.append_matrix_and_hash(&lde, leaf_domain);
                spilled_ldes.push(spilled);
                prehashed.push(Some(digests));
            } else {
                spilled_ldes.push(pack.append_matrix(&lde));
                prehashed.push(None);
            }
        }

        pack.flush();
        Some(
            self.pcs
                .commit_spilled_ldes_prehashed(spilled_ldes, None, prehashed),
        )
    }

    #[cfg(feature = "cuda")]
    fn commit_main(
        &self,
        evaluations: Vec<(
            crate::config::Domain<Self>,
            crate::witness::TraceSource<Val>,
        )>,
    ) -> (crate::config::Com<Self>, crate::config::PcsData<Self>) {
        if self.spill_dir().is_some() {
            let mut inner_evals = evaluations
                .into_iter()
                .map(|(domain, source)| (domain.into_inner(), source.materialize(), false));
            return self
                .pcs
                .inner()
                .commit_streaming_with_originals(&mut inner_evals)
                .expect("commit_main requires at least one trace");
        }
        let inner_evals = evaluations
            .into_iter()
            .map(|(domain, source)| (domain.into_inner(), source))
            .collect();
        crate::cuda::witness::commit::<EF, DomainChallenger<EF>>(self.pcs.inner(), inner_evals)
    }

    #[cfg(feature = "cuda")]
    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut inner_evals =
            evaluations.map(|(domain, mat, retain_1x)| (domain.into_inner(), mat, retain_1x));
        self.pcs
            .inner()
            .commit_streaming_with_originals_recomputable(&mut inner_evals)
    }

    #[cfg(feature = "cuda")]
    fn commit_preprocessed_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                std::sync::Arc<RowMajorMatrix<Val>>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut inner_evals =
            evaluations.map(|(domain, mat, retain_1x)| (domain.into_inner(), mat, retain_1x));
        self.pcs
            .inner()
            .commit_shared_with_originals(&mut inner_evals)
    }

    #[cfg(feature = "cuda")]
    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        if self.spill_dir().is_some() {
            let mut inner_evals = evaluations.map(|(domain, trace, retain_1x)| {
                (domain.into_inner(), trace.materialize(), retain_1x)
            });
            return self
                .pcs
                .inner()
                .commit_streaming_with_originals(&mut inner_evals);
        }
        let (inner_evals, retain_flags): (Vec<_>, Vec<bool>) = evaluations
            .map(|(domain, trace, retain_1x)| ((domain.into_inner(), trace), retain_1x))
            .unzip();
        if inner_evals.is_empty() {
            None
        } else {
            Some(crate::cuda::witness::commit_streaming::<
                EF,
                DomainChallenger<EF>,
            >(self.pcs.inner(), inner_evals, &retain_flags))
        }
    }

    #[cfg(feature = "cuda")]
    fn commit_main_header_only(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        if self.spill_dir().is_some() {
            return self.commit_main_streaming(evaluations);
        }
        let (inner_evals, retain_flags): (Vec<_>, Vec<bool>) = evaluations
            .map(|(domain, trace, retain_1x)| ((domain.into_inner(), trace), retain_1x))
            .unzip();
        if inner_evals.is_empty() {
            None
        } else {
            Some(crate::cuda::witness::commit_header_only::<
                EF,
                DomainChallenger<EF>,
            >(self.pcs.inner(), inner_evals, &retain_flags))
        }
    }

    #[cfg(feature = "cuda")]
    fn extract_stage_1_tree(
        &self,
        data: &crate::config::PcsData<Self>,
    ) -> Option<crate::config::RetainedStage1Tree> {
        if self.spill_dir().is_some() {
            return None;
        }
        let cap_bytes = crate::cuda::configured_stage1_tree_cap_bytes();
        self.pcs
            .inner()
            .mmcs
            .extract_truncated_tree(data, cap_bytes)
            .map(crate::config::RetainedStage1Tree::new)
    }

    #[cfg(feature = "cuda")]
    fn commit_main_with_retained_tree(
        &self,
        evaluations: Vec<crate::config::MainTraceEvaluation<Self>>,
        retained_tree: crate::config::RetainedStage1Tree,
    ) -> crate::config::MainCommitResult<Self> {
        self.commit_main_with_retained(evaluations, Some(retained_tree), None)
    }

    #[cfg(feature = "cuda")]
    fn take_stage_1_device_traces(
        &self,
        data: &mut crate::config::PcsData<Self>,
        keep_all: bool,
        keep_host: bool,
    ) -> Option<crate::config::RetainedStage1Traces> {
        if self.spill_dir().is_some() {
            return None;
        }
        self.pcs
            .inner()
            .mmcs
            .take_stage_1_device_traces(data, self.log_blowup, keep_all, keep_host)
            .map(|(batch, bytes, count)| {
                crate::config::RetainedStage1Traces::new(batch, bytes, count)
            })
    }

    #[cfg(feature = "cuda")]
    fn take_stage_1_host_traces(
        &self,
        data: &mut crate::config::PcsData<Self>,
    ) -> Vec<Option<RowMajorMatrix<Val>>> {
        if self.spill_dir().is_some() {
            return Vec::new();
        }
        self.pcs.inner().mmcs.take_stage_1_host_traces(data)
    }

    #[cfg(feature = "cuda")]
    fn commit_main_with_retained(
        &self,
        evaluations: Vec<crate::config::MainTraceEvaluation<Self>>,
        retained_tree: Option<crate::config::RetainedStage1Tree>,
        retained_traces: Option<crate::config::RetainedStage1Traces>,
    ) -> crate::config::MainCommitResult<Self> {
        if self.spill_dir().is_some() {
            return Err(evaluations);
        }
        let tree = match retained_tree {
            Some(tree) => match tree.downcast::<crate::cuda::TruncatedMerkleTree>() {
                Ok(tree) => Some(tree),
                Err(_) => return Err(evaluations),
            },
            None => None,
        };
        let traces = retained_traces
            .and_then(|traces| traces.downcast::<crate::cuda::RetainedDevice1xBatch>().ok());
        if tree.is_none() && traces.is_none() {
            return Err(evaluations);
        }
        let mut orig_domains = Vec::with_capacity(evaluations.len());
        let mut inner_evals = Vec::with_capacity(evaluations.len());
        let mut retain_flags = Vec::with_capacity(evaluations.len());
        for (domain, trace, retain_1x) in evaluations {
            orig_domains.push(domain);
            inner_evals.push((domain.into_inner(), trace));
            retain_flags.push(retain_1x);
        }
        match crate::cuda::witness::commit_with_retained::<EF, DomainChallenger<EF>>(
            self.pcs.inner(),
            inner_evals,
            &retain_flags,
            tree,
            traces,
        ) {
            Ok(committed) => Ok(committed),
            Err(inner_evals) => Err(orig_domains
                .into_iter()
                .zip(inner_evals)
                .zip(retain_flags)
                .map(|((domain, (_, trace)), retain_1x)| (domain, trace, retain_1x))
                .collect()),
        }
    }

    #[cfg(feature = "cuda")]
    fn device_memory_free_bytes(&self) -> Option<usize> {
        Some(crate::cuda::device_memory_info(self.pcs.inner().dft.device_id()).0)
    }

    #[cfg(feature = "cuda")]
    fn accelerated_witness_pins(
        &self,
        traces: &[crate::witness::TraceSource<Val>],
        shifts: &[Val],
        fixed: &[Option<Vec<EF>>],
        point: EF,
    ) -> Option<crate::pinning::ShardPins<EF>> {
        crate::cuda::evaluate_generated_pins_cuda(
            self.pcs.inner().dft.device_id(),
            traces,
            shifts,
            fixed,
            point,
        )
    }

    #[cfg(feature = "cuda")]
    fn accelerated_quotient_values(
        &self,
        circuit: &crate::system::Circuit<Val>,
        lookup_publics: &[Val],
        trace_domain: crate::config::Domain<Self>,
        quotient_domain: crate::config::Domain<Self>,
        preprocessed: Option<(&crate::config::PcsData<Self>, usize)>,
        stage_1: (&crate::config::PcsData<Self>, usize),
        stage_2: (&crate::config::PcsData<Self>, usize),
        alpha: EF,
        constraint_count: usize,
    ) -> Option<Vec<EF>> {
        cuda_accelerated_quotient_values(
            circuit,
            lookup_publics,
            trace_domain.into_inner(),
            quotient_domain.into_inner(),
            preprocessed,
            stage_1,
            stage_2,
            alpha,
            constraint_count,
        )
    }

    #[cfg(feature = "cuda")]
    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: EF,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let jobs: Vec<CudaQuotientJob<'_>> = inputs
            .iter()
            .map(|input| CudaQuotientJob {
                circuit: input.circuit,
                lookup_publics: &input.lookup_publics,
                trace_domain: input.trace_domain.into_inner(),
                quotient_domain: input.quotient_domain.into_inner(),
                preprocessed: input.preprocessed,
                stage_1: input.stage_1,
                stage_2: input.stage_2,
                constraint_count: input.constraint_count,
            })
            .collect();
        let inner = self.pcs.inner();
        cuda_accelerated_quotient_commit(
            &inner.dft,
            &inner.mmcs,
            self.log_blowup,
            inner.lde_storage(),
            &jobs,
            alpha,
        )
    }

    #[cfg(feature = "cuda")]
    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: EF,
        fingerprint_challenge: EF,
        accumulator: EF,
    ) -> Option<crate::config::AcceleratedLookupCommitment<Self>> {
        let jobs: Vec<CudaLookupJob<'_>> = inputs
            .iter()
            .map(|input| CudaLookupJob {
                circuit: input.circuit,
                lookup_values: input.lookup_values,
                preprocessed: input.preprocessed,
                stage_1: input.stage_1,
            })
            .collect();
        let inner = self.pcs.inner();
        cuda_accelerated_lookup_commit(
            &inner.dft,
            &inner.mmcs,
            self.log_blowup,
            inner.lde_storage(),
            &|evaluations| {
                inner.commit_streaming_with_originals_recomputable(
                    &mut evaluations
                        .into_iter()
                        .map(|(domain, trace)| (domain, trace, false)),
                )
            },
            &jobs,
            lookup_challenge,
            fingerprint_challenge,
            accumulator,
        )
    }

    fn open_with_known(
        &self,
        rounds: crate::traits::OpeningRounds<'_, crate::config::PcsData<Self>, EF>,
        known: &crate::traits::KnownOpenings<EF>,
        challenger: &mut Self::Challenger,
    ) -> (
        crate::traits::OpenedValues<EF>,
        crate::config::PcsProof<Self>,
    ) {
        self.pcs.inner().open_with_known(&rounds, known, challenger)
    }

    fn canonicalize_proof(proof: &mut crate::prover::Proof<Self>) {
        canonicalize_goldilocks_fri_proof::<Self, EF, Mmcs, V6ExtMmcs<EF>>(proof);
    }
}

/// Base hiding MMCS for Protocol `v6-zk` (CPU spillable or CUDA hiding MMCS).
#[cfg(not(feature = "cuda"))]
pub type ZkMmcs = crate::p3_adapter::spill_zk::HidingSpillableMmcs;
#[cfg(feature = "cuda")]
pub type ZkMmcs = crate::cuda::hiding_mmcs::HidingCudaMmcs;

/// Extension hiding MMCS for Protocol `v6-zk` over any challenge extension `EF`.
pub type V6ZkExtMmcs<EF> = ExtensionMmcs<Val, EF, ZkMmcs>;

/// Inner hiding PCS for Protocol `v6-zk` over any challenge extension `EF` (CPU).
#[cfg(not(feature = "cuda"))]
pub type V6ZkInnerPcs<EF> = DomainMappedPcs<
    crate::p3_adapter::spill_zk::HidingSpillableTwoAdicFriPcs<PcsDft, V6ZkExtMmcs<EF>>,
>;
/// Inner hiding PCS for Protocol `v6-zk` over any challenge extension `EF` (CUDA).
#[cfg(feature = "cuda")]
pub type V6ZkInnerPcs<EF> = DomainMappedPcs<
    crate::cuda::hiding_pcs::HidingCudaTwoAdicFriPcs<Val, PcsDft, ZkMmcs, V6ZkExtMmcs<EF>>,
>;

/// Protocol `v6-zk` hiding FRI PCS parameterized over any Goldilocks challenge
/// extension `EF`.
pub type V6ZkPcs<EF> = crate::p3_adapter::pcs::FriPcs<
    Val,
    EF,
    DomainChallenger<EF>,
    Dft,
    ZkMmcs,
    V6ZkExtMmcs<EF>,
    V6ZkInnerPcs<EF>,
>;

/// The largest log height of the first evaluation domain of a `v6-zk` proof:
/// `2^31`, one below the two-adicity of Goldilocks. The soundness theorems of
/// the hiding verifier (CertiFRI, `ZkKey.toSystem`) bound the opening error
/// through the Johnson list size, which grows with the evaluation domain; at
/// the ultra-compact `EP1` parameters that bound reaches 128 bits only for
/// domains of at most `2^31` points.
pub const V6_ZK_MAX_LOG_LDE_HEIGHT: usize = 31;

/// The largest log trace height of a `v6-zk` configuration. A hiding trace of
/// `2^k` rows is committed as columns of degree below `2^(k + 1)` on a domain
/// of `2^(k + 1 + log_blowup)` points, so the cap is
/// [`V6_ZK_MAX_LOG_LDE_HEIGHT`] `- 1 - log_blowup`; `None` when `log_blowup`
/// leaves no room.
pub const fn v6_zk_max_log_degree(log_blowup: usize) -> Option<usize> {
    V6_ZK_MAX_LOG_LDE_HEIGHT.checked_sub(1 + log_blowup)
}

/// Protocol `v6-zk` zero-knowledge Goldilocks/BLAKE3 configuration over the
/// degree-3 cubic trinomial extension $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - X - 1)$
/// (128-bit statistical/ROM post-quantum transparent ZK, `W_R = 4` base
/// randomizer columns, 2× odd-coset hiding PCS, zero-storage BLAKE3-CTR leaf
/// salts, multilinear tensor FRI batching).
pub type GoldilocksBlake3V6ZkConfig = GoldilocksV6ZkConfig<ExtVal3>;

/// Protocol `v6-zk` zero-knowledge Goldilocks/BLAKE3 configuration over the
/// degree-2 binomial extension $\mathbb{F}_{p^2} = \mathbb{F}_p[X]/(X^2 - 7)$.
pub type GoldilocksBlake3V6ZkFp2Config = GoldilocksV6ZkConfig<ExtVal2>;

/// Zero-knowledge Protocol `v6-zk` [`ProofConfig`] parameterized by Goldilocks
/// challenge extension `EF`.
pub struct GoldilocksV6ZkConfig<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    pcs: V6ZkPcs<EF>,
    challenger_seed: Vec<u8>,
    min_log_degree: usize,
    max_log_degree: usize,
    max_quotient_degree: usize,
    log_blowup: usize,
    cap_height: usize,
    randomizer_width: usize,
    commitment_parameters: CommitmentParameters,
    fri_parameters: FriParameters,
    fri_batching: FriBatching,
}

fn build_v6_zk_challenger_seed<EF: crate::traits::ExtensionOf<Val>>(
    commitment_parameters: CommitmentParameters,
    fri_parameters: FriParameters,
    fri_batching: FriBatching,
    randomizer_width: usize,
    min_log_degree: usize,
) -> Vec<u8> {
    let modulus = EF::MODULUS;
    let modulus_param = match modulus {
        ExtensionModulus::Binomial { w } => w.as_canonical_u64(),
        ExtensionModulus::Base | ExtensionModulus::CubicTrinomial => 0u64,
    };
    let mut seed = b"multi-stark/v6-zk".to_vec();
    let params = [
        u64::try_from(EF::D).expect("extension degree exceeds u64"),
        u64::from(modulus.tag()),
        modulus_param,
        fri_batching.tag(),
        u64::try_from(crate::p3_adapter::zk::ZK_LEAF_SALT_BYTES).expect("parameter exceeds u64"),
        u64::try_from(randomizer_width).expect("parameter exceeds u64"),
        u64::try_from(min_log_degree).expect("parameter exceeds u64"),
        u64::try_from(commitment_parameters.log_blowup).expect("parameter exceeds u64"),
        u64::try_from(commitment_parameters.cap_height).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.log_final_poly_len).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.max_log_arity).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.num_queries).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.commit_proof_of_work_bits).expect("parameter exceeds u64"),
        u64::try_from(fri_parameters.query_proof_of_work_bits).expect("parameter exceeds u64"),
    ];
    for p in params {
        seed.extend_from_slice(&p.to_le_bytes());
    }
    seed
}

impl<EF> GoldilocksV6ZkConfig<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    /// Creates a Protocol `v6-zk` configuration using multilinear tensor FRI
    /// batching ([`FriBatching::Tensor`]) and `W_R = 4` base randomizer
    /// columns by default.
    pub fn new(commitment_parameters: CommitmentParameters, fri_parameters: FriParameters) -> Self {
        Self::with_options(
            commitment_parameters,
            fri_parameters,
            FriBatching::Tensor,
            crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
            None,
        )
    }

    /// Creates a Protocol `v6-zk` configuration with an explicit [`FriBatching`]
    /// strategy (`Tensor` or `Horner`).
    pub fn new_with_batching(
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
        fri_batching: FriBatching,
    ) -> Self {
        Self::with_options(
            commitment_parameters,
            fri_parameters,
            fri_batching,
            crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
            None,
        )
    }

    /// Creates a Protocol `v6-zk` configuration targeting an optional CUDA device.
    pub fn with_device(
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
        fri_batching: FriBatching,
        device_id: Option<i32>,
    ) -> Self {
        Self::with_options(
            commitment_parameters,
            fri_parameters,
            fri_batching,
            crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
            device_id,
        )
    }

    /// Creates a Protocol `v6-zk` configuration with full explicit parameters,
    /// validating all ZK security floors fail-closed.
    pub fn with_options(
        commitment_parameters: CommitmentParameters,
        fri_parameters: FriParameters,
        fri_batching: FriBatching,
        randomizer_width: usize,
        device_id: Option<i32>,
    ) -> Self {
        assert!(
            commitment_parameters.log_blowup >= 1,
            "v6-zk requires log_blowup >= 1 (got {})",
            commitment_parameters.log_blowup
        );
        assert!(
            fri_parameters.num_queries >= 1,
            "v6-zk requires num_queries >= 1"
        );
        assert!(
            randomizer_width >= crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
            "v6-zk requires randomizer width W_R >= {} (got {randomizer_width})",
            crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH
        );
        let min_log_degree = crate::p3_adapter::zk::min_zk_log_degree(
            fri_parameters.num_queries,
            EF::D,
            fri_parameters.max_log_arity,
        );
        let max_log_degree = v6_zk_max_log_degree(commitment_parameters.log_blowup)
            .expect("log_blowup exceeds field two-adicity");
        assert!(
            min_log_degree <= max_log_degree,
            "v6-zk min_log_degree ({min_log_degree}) exceeds max_log_degree ({max_log_degree})"
        );
        #[cfg(feature = "cuda")]
        {
            assert_eq!(
                commitment_parameters.cap_height, 0,
                "the CUDA backend currently supports only cap_height = 0"
            );
            assert!(
                (1..=10).contains(&fri_parameters.max_log_arity),
                "the CUDA backend requires 1 <= max_log_arity <= 10 (got {})",
                fri_parameters.max_log_arity
            );
        }
        #[cfg(not(feature = "cuda"))]
        let pcs = {
            assert!(
                device_id.is_none_or(|device| device == 0),
                "no CUDA backend to place a prover on device {device_id:?}"
            );
            let val_mmcs = crate::p3_adapter::spill_zk::HidingSpillableMmcs::new_v6_zk(
                commitment_parameters.cap_height,
            );
            let ext_mmcs = ExtensionMmcs::new(val_mmcs.clone());
            let inner_parameters = InnerFriParameters {
                log_blowup: commitment_parameters.log_blowup,
                log_final_poly_len: fri_parameters.log_final_poly_len,
                max_log_arity: fri_parameters.max_log_arity,
                num_queries: fri_parameters.num_queries,
                commit_proof_of_work_bits: fri_parameters.commit_proof_of_work_bits,
                query_proof_of_work_bits: fri_parameters.query_proof_of_work_bits,
                mmcs: ext_mmcs,
            };
            let mut inner = crate::p3_adapter::spill_zk::HidingSpillableTwoAdicFriPcs::new(
                PcsDft::default(),
                val_mmcs,
                inner_parameters,
            )
            .with_batching(fri_batching);
            if let Some(dir) = std::env::var_os("MULTI_STARK_SPILL_DIR")
                && !dir.is_empty()
            {
                inner.set_spill_dir(Some(std::path::PathBuf::from(dir)));
            }
            DomainMappedPcs::new(inner)
        };
        #[cfg(feature = "cuda")]
        let pcs = {
            let dev = device_id.unwrap_or_else(crate::cuda::configured_device);
            let val_mmcs = crate::cuda::hiding_mmcs::HidingCudaMmcs::new_v6_zk(
                commitment_parameters.cap_height,
                dev,
            );
            let ext_mmcs = ExtensionMmcs::new(val_mmcs.clone());
            let inner_parameters = InnerFriParameters {
                log_blowup: commitment_parameters.log_blowup,
                log_final_poly_len: fri_parameters.log_final_poly_len,
                max_log_arity: fri_parameters.max_log_arity,
                num_queries: fri_parameters.num_queries,
                commit_proof_of_work_bits: fri_parameters.commit_proof_of_work_bits,
                query_proof_of_work_bits: fri_parameters.query_proof_of_work_bits,
                mmcs: ext_mmcs,
            };
            let pcs_dft = CudaDft::new(dev);
            let mut inner = crate::cuda::hiding_pcs::HidingCudaTwoAdicFriPcs::new(
                pcs_dft,
                val_mmcs,
                inner_parameters,
            )
            .with_batching(fri_batching);
            if let Some(dir) = std::env::var_os("MULTI_STARK_SPILL_DIR")
                && !dir.is_empty()
            {
                inner.set_spill_dir(Some(std::path::PathBuf::from(dir)));
            }
            DomainMappedPcs::new(inner)
        };

        let challenger_seed = build_v6_zk_challenger_seed::<EF>(
            commitment_parameters,
            fri_parameters,
            fri_batching,
            randomizer_width,
            min_log_degree,
        );
        let max_quotient_degree = 1usize << commitment_parameters.log_blowup;
        Self {
            pcs: V6ZkPcs::new(pcs, commitment_parameters, fri_parameters),
            challenger_seed,
            min_log_degree,
            max_log_degree,
            max_quotient_degree,
            log_blowup: commitment_parameters.log_blowup,
            cap_height: commitment_parameters.cap_height,
            randomizer_width,
            commitment_parameters,
            fri_parameters,
            fri_batching,
        }
    }

    /// Public protocol-domain seed used by the `v6-zk` challenger.
    pub fn challenger_seed(&self) -> &[u8] {
        &self.challenger_seed
    }

    pub fn cap_height(&self) -> usize {
        self.cap_height
    }

    pub fn fri_parameters(&self) -> FriParameters {
        self.fri_parameters
    }

    pub fn fri_batching(&self) -> FriBatching {
        self.fri_batching
    }

    pub fn randomizer_width(&self) -> usize {
        self.randomizer_width
    }

    /// Switches the FRI opening batching mode (`Horner` or `Tensor`), updating
    /// both the PCS and the protocol challenger seed.
    pub fn with_fri_batching(self, fri_batching: FriBatching) -> Self {
        let spill = self.spill_dir().map(std::path::Path::to_path_buf);
        #[cfg(feature = "cuda")]
        let device = Some(self.pcs.inner().dft.device_id());
        #[cfg(feature = "cuda")]
        let lde_storage = self.pcs.inner().lde_storage;
        #[cfg(not(feature = "cuda"))]
        let device = None;
        let cfg = Self::with_options(
            self.commitment_parameters,
            self.fri_parameters,
            fri_batching,
            self.randomizer_width,
            device,
        );
        #[cfg(feature = "cuda")]
        let cfg = match lde_storage {
            Some(storage) => cfg.with_lde_storage(storage),
            None => cfg,
        };
        match spill {
            Some(dir) => cfg.with_disk_spill(dir),
            None => cfg.without_disk_spill(),
        }
    }

    /// Overrides the randomizer width `W_R` (must be `>= 4`).
    pub fn with_randomizer_width(self, randomizer_width: usize) -> Self {
        let spill = self.spill_dir().map(std::path::Path::to_path_buf);
        #[cfg(feature = "cuda")]
        let device = Some(self.pcs.inner().dft.device_id());
        #[cfg(feature = "cuda")]
        let lde_storage = self.pcs.inner().lde_storage;
        #[cfg(not(feature = "cuda"))]
        let device = None;
        let cfg = Self::with_options(
            self.commitment_parameters,
            self.fri_parameters,
            self.fri_batching,
            randomizer_width,
            device,
        );
        #[cfg(feature = "cuda")]
        let cfg = match lde_storage {
            Some(storage) => cfg.with_lde_storage(storage),
            None => cfg,
        };
        match spill {
            Some(dir) => cfg.with_disk_spill(dir),
            None => cfg.without_disk_spill(),
        }
    }

    /// Enables disk-backed spilling of committed LDE matrices on both CPU and
    /// CUDA provers.
    pub fn with_disk_spill(mut self, dir: impl Into<std::path::PathBuf>) -> Self {
        self.pcs
            .inner_mut()
            .inner_mut()
            .set_spill_dir(Some(dir.into()));
        self
    }

    /// Disables disk spilling (forces in-memory / VRAM-only LDE storage).
    pub fn without_disk_spill(mut self) -> Self {
        self.pcs.inner_mut().inner_mut().set_spill_dir(None);
        self
    }

    /// Sets where committed LDEs that do not fit on the device are kept when
    /// disk spilling is off, overriding `MULTI_STARK_LDE_STORAGE`.
    #[cfg(feature = "cuda")]
    pub fn with_lde_storage(mut self, storage: crate::cuda::LdeStorage) -> Self {
        self.pcs
            .inner_mut()
            .inner_mut()
            .set_lde_storage(Some(storage));
        self
    }

    /// Returns the configured disk-spill directory, if enabled.
    pub fn spill_dir(&self) -> Option<&std::path::Path> {
        self.pcs.spill_dir()
    }
}

impl<EF> ProofConfig for GoldilocksV6ZkConfig<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + crate::traits::ExtensionOf<Val>,
{
    type Pcs = V6ZkPcs<EF>;
    type Challenge = EF;
    type Challenger = DomainChallenger<EF>;

    fn pcs(&self) -> &Self::Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V6Zk
    }

    fn min_log_degree(&self) -> usize {
        self.min_log_degree
    }

    fn zk_randomizer_width(&self) -> usize {
        self.randomizer_width
    }

    fn sample_zk_base_randomness(&self, count: usize) -> Vec<Val> {
        crate::p3_adapter::zk::csprng_field_vec(count)
    }

    fn initialise_challenger(&self) -> Self::Challenger {
        self.initialise_challenger_for_mode(TranscriptMode::Single)
    }

    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger {
        let domain = match mode {
            TranscriptMode::Single => Blake3Domain::ZkTranscriptSingle,
            TranscriptMode::Batch => Blake3Domain::ZkTranscriptBatch,
        };
        DomainChallenger::from_domain(self.challenger_seed.clone(), domain)
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_log_quotient_domain(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.log_blowup
    }

    fn validate_commitment_cap(
        &self,
        commit: &crate::config::Com<Self>,
        max_log_lde_height: usize,
    ) -> bool {
        crate::p3_adapter::cap::expected_merkle_cap_roots(self.cap_height, max_log_lde_height)
            == Some(commit.num_roots())
    }

    fn committed_trace(
        &self,
        data: &crate::config::PcsData<Self>,
        index: usize,
        degree: usize,
    ) -> Option<RowMajorMatrix<Val>> {
        use crate::traits::Pcs as _;
        use p3_matrix::Matrix as _;
        if let Some(spilled) = data.spilled_original_trace(index) {
            let trace = spilled.read_all();
            assert_eq!(trace.height(), degree);
            return Some(trace);
        }
        if let Some(trace) = data.clone_in_memory_original_trace(index) {
            assert_eq!(trace.height(), degree);
            return Some(trace);
        }
        #[cfg(feature = "cuda")]
        if let Some(source) = data.recompute_source(index)
            && !source.is_shifted_coeffs()
        {
            let trace = source.trace();
            if trace.height() == degree {
                return Some((**trace).clone());
            }
            if trace.height() == 2 * degree {
                let width = trace.width();
                let mut even = Vec::with_capacity(degree * width);
                for row in 0..degree {
                    let start = (2 * row) * width;
                    even.extend_from_slice(&trace.values[start..start + width]);
                }
                return Some(RowMajorMatrix::new(even, width));
            }
        }
        let trace_domain = self.pcs.natural_domain_for_degree(degree);
        let trace = self
            .pcs
            .get_evaluations_on_domain(data, index, trace_domain)
            .to_row_major_matrix();
        assert_eq!(trace.height(), degree);
        Some(trace)
    }

    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut inner_evals =
            evaluations.map(|(domain, mat, retain_1x)| (domain.into_inner(), mat, retain_1x));
        self.pcs.commit_preprocessed_streaming(&mut inner_evals)
    }

    #[cfg(feature = "cuda")]
    fn commit_preprocessed_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                std::sync::Arc<RowMajorMatrix<Val>>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let items: Vec<_> = evaluations
            .map(|(domain, mat, retain_1x)| (domain.into_inner(), mat, retain_1x))
            .collect();
        self.pcs.inner().commit_preprocessed_shared(&items)
    }

    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                crate::config::Domain<Self>,
                crate::witness::TraceSource<Val>,
                bool,
            ),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let mut inner_evals = evaluations.map(|(domain, trace, retain_1x)| {
            (domain.into_inner(), trace.materialize(), retain_1x)
        });
        self.pcs.commit_streaming_with_originals(&mut inner_evals)
    }

    fn commit_quotient_zk(
        &self,
        quotients: Vec<(crate::config::Domain<Self>, RowMajorMatrix<Val>, usize)>,
    ) -> (crate::config::Com<Self>, crate::config::PcsData<Self>) {
        use crate::p3_adapter::zk::{csprng_field_vec, shifted_quotient_slices_zk};
        use crate::traits::EvaluationDomain;
        use p3_matrix::Matrix as _;

        let dft = Dft::default();
        #[cfg(feature = "cuda")]
        if let Some(spill_dir) = self.spill_dir() {
            use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
            use crate::p3_adapter::zk::random_seed;
            let inner = self.pcs.inner();
            let cuda_dft = &inner.dft;
            let mmcs = &inner.mmcs;
            let salt_seed = random_seed();
            let leaf_domain = mmcs.leaf_domain();
            let mut height_counts = std::collections::HashMap::<usize, usize>::new();
            let mut max_ext_height = 0usize;
            for (quotient_domain, _, quotient_degree) in &quotients {
                let ext_height = quotient_domain.size() / *quotient_degree;
                max_ext_height = max_ext_height.max(ext_height);
                *height_counts
                    .entry(ext_height << self.log_blowup)
                    .or_insert(0) += 1;
            }
            assert!(
                max_ext_height > 0,
                "commit_quotient_zk requires at least one quotient matrix"
            );
            *height_counts
                .entry(max_ext_height << self.log_blowup)
                .or_insert(0) += 1;
            let mut pack = SpillPackWriter::create(spill_dir);
            let mut spilled: Vec<Option<SpilledMatrix>> = Vec::with_capacity(quotients.len() + 1);
            let mut prehashed: Vec<Option<Vec<[u8; 32]>>> = Vec::with_capacity(quotients.len() + 1);
            for (quotient_domain, evaluations, quotient_degree) in quotients {
                let sliced = shifted_quotient_slices_zk(
                    &dft,
                    evaluations,
                    EvaluationDomain::first_point(&quotient_domain),
                    quotient_degree,
                );
                let lde_height = sliced.height() << self.log_blowup;
                let leaf_spec = (height_counts.get(&lde_height).copied() == Some(1))
                    .then_some((leaf_domain, Some(&salt_seed)));
                let (sp, digests) = cuda_dft.shifted_coeffs_to_lde_spilled(
                    &sliced,
                    self.log_blowup,
                    &mut pack,
                    leaf_spec,
                );
                spilled.push(Some(sp));
                prehashed.push(digests);
            }
            let r_shifted = RowMajorMatrix::new(
                csprng_field_vec(max_ext_height * self.randomizer_width),
                self.randomizer_width,
            );
            let r_lde_height = max_ext_height << self.log_blowup;
            let r_leaf_spec = (height_counts.get(&r_lde_height).copied() == Some(1))
                .then_some((leaf_domain, Some(&salt_seed)));
            let (r_sp, r_digests) = cuda_dft.shifted_coeffs_to_lde_spilled(
                &r_shifted,
                self.log_blowup,
                &mut pack,
                r_leaf_spec,
            );
            spilled.push(Some(r_sp));
            prehashed.push(r_digests);
            pack.flush();
            let count = spilled.len();
            return mmcs.commit_cuda_mixed_spilled_with_seed(
                (0..count).map(|_| None).collect(),
                (0..count).map(|_| None).collect(),
                spilled,
                prehashed,
                Vec::new(),
                Vec::new(),
                salt_seed,
            );
        }

        #[cfg(feature = "cuda")]
        {
            let mut shifted_mats: Vec<RowMajorMatrix<Val>> =
                Vec::with_capacity(quotients.len() + 1);
            let mut max_ext_height = 0usize;
            for (quotient_domain, evaluations, quotient_degree) in quotients {
                let sliced = shifted_quotient_slices_zk(
                    &dft,
                    evaluations,
                    EvaluationDomain::first_point(&quotient_domain),
                    quotient_degree,
                );
                max_ext_height = max_ext_height.max(sliced.height());
                shifted_mats.push(sliced);
            }
            assert!(
                max_ext_height > 0,
                "commit_quotient_zk requires at least one quotient matrix"
            );
            // Sample `W_R` uniform base-field shifted coefficient polynomials of
            // degree `< 2 * N_max_active` and commit via CUDA / recompute tier.
            let r_shifted = RowMajorMatrix::new(
                csprng_field_vec(max_ext_height * self.randomizer_width),
                self.randomizer_width,
            );
            shifted_mats.push(r_shifted);
            self.pcs.inner().commit_shifted_coeffs_zk(shifted_mats, &[])
        }

        #[cfg(not(feature = "cuda"))]
        {
            use crate::p3_adapter::pcs::lde_from_shifted_coefficients;
            let mut ldes: Vec<RowMajorMatrix<Val>> = Vec::with_capacity(quotients.len() + 1);
            let mut max_ext_height = 0usize;
            for (quotient_domain, evaluations, quotient_degree) in quotients {
                let sliced = shifted_quotient_slices_zk(
                    &dft,
                    evaluations,
                    EvaluationDomain::first_point(&quotient_domain),
                    quotient_degree,
                );
                max_ext_height = max_ext_height.max(sliced.height());
                ldes.push(lde_from_shifted_coefficients(&dft, sliced, self.log_blowup));
            }
            assert!(
                max_ext_height > 0,
                "commit_quotient_zk requires at least one quotient matrix"
            );
            // Sample `W_R` uniform base-field shifted coefficient polynomials of
            // degree `< 2 * N_max_active` and extend in one forward DFT.
            let r_shifted = RowMajorMatrix::new(
                csprng_field_vec(max_ext_height * self.randomizer_width),
                self.randomizer_width,
            );
            ldes.push(lde_from_shifted_coefficients(
                &dft,
                r_shifted,
                self.log_blowup,
            ));
            <V6ZkInnerPcs<EF> as PcsTrait<EF, DomainChallenger<EF>>>::commit_ldes(&self.pcs, ldes)
        }
    }

    #[cfg(not(feature = "cuda"))]
    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: EF,
        fingerprint_challenge: EF,
        mut accumulator: EF,
    ) -> Option<crate::config::AcceleratedLookupCommitment<Self>> {
        use crate::lookup::{
            InMemoryChunk, OwnedWindowChunk, TraceRowChunk, apply_first_row_delta_shift,
            stage_2_trace_chunked,
        };
        use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
        use crate::p3_adapter::zk::{csprng_field_vec, random_seed};
        use crate::traits::{Pcs as _, flatten_to_base};

        enum CpuRowChunk<'a> {
            InMemory(InMemoryChunk<'a, Val>),
            Spilled(OwnedWindowChunk<Val>),
        }

        impl TraceRowChunk<Val> for CpuRowChunk<'_> {
            #[inline]
            fn row_pair(&self, local_row: usize) -> (&[Val], &[Val]) {
                match self {
                    Self::InMemory(chunk) => chunk.row_pair(local_row),
                    Self::Spilled(chunk) => chunk.row_pair(local_row),
                }
            }
        }

        enum TraceBacking<'a> {
            Borrowed(&'a RowMajorMatrix<Val>),
            Owned(RowMajorMatrix<Val>),
            Spilled(SpilledMatrix),
        }

        impl TraceBacking<'_> {
            fn load_chunk(&self, start: usize, len: usize) -> CpuRowChunk<'_> {
                match self {
                    Self::Borrowed(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Owned(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Spilled(spilled) => CpuRowChunk::Spilled(OwnedWindowChunk::new(
                        spilled.read_window_with_wrap(start, len),
                    )),
                }
            }
        }

        let spill_dir = self.spill_dir();
        let any_unmaterialized = inputs
            .iter()
            .any(|input| !input.lookup_values.is_materialized());
        if spill_dir.is_none() && !any_unmaterialized {
            return None;
        }

        let num_active = inputs.len();
        let use_acc_mask = num_active > 1;
        let ext_d = EF::D;
        let mu_base = if use_acc_mask {
            csprng_field_vec((num_active - 1) * ext_d)
        } else {
            Vec::new()
        };
        let min_height = inputs
            .iter()
            .map(|input| input.lookup_values.height())
            .min()
            .unwrap_or(0);

        let salt_seed = random_seed();
        let mut spill_pack = spill_dir.map(SpillPackWriter::create);
        let total_mats = num_active + usize::from(use_acc_mask);
        let mut spilled_ldes = Vec::with_capacity(if spill_dir.is_some() { total_mats } else { 0 });
        let mut prehashed = Vec::with_capacity(if spill_dir.is_some() { total_mats } else { 0 });
        let height_counts: std::collections::HashMap<usize, usize> = if spill_dir.is_some() {
            let mut counts = std::collections::HashMap::new();
            for input in inputs {
                let lde_height = input.lookup_values.height() << (self.log_blowup + 1);
                *counts.entry(lde_height).or_insert(0) += 1;
            }
            if use_acc_mask {
                let mask_lde_height = min_height << (self.log_blowup + 1);
                *counts.entry(mask_lde_height).or_insert(0) += 1;
            }
            counts
        } else {
            std::collections::HashMap::new()
        };
        let mut in_memory_ldes =
            Vec::with_capacity(if spill_dir.is_none() { total_mats } else { 0 });
        let mut intermediates = Vec::with_capacity(num_active);
        let leaf_domain = self.pcs.leaf_domain();

        for (pos, input) in inputs.iter().enumerate() {
            let circuit = input.circuit;
            let height = input.lookup_values.height();
            let (mut stage_2_ext, delta) = if input.lookup_values.is_materialized() {
                input.lookup_values.stage_2_trace(
                    circuit.lookup_group_size,
                    lookup_challenge,
                    &fingerprint_challenge,
                )
            } else if circuit.graph.lookups.is_empty() {
                (
                    RowMajorMatrix::new(vec![<EF as PrimeCharacteristicRing>::ZERO; height], 1),
                    <EF as PrimeCharacteristicRing>::ZERO,
                )
            } else {
                let (s1_data, s1_idx) = input.stage_1;
                let main_backing = if let Some(spilled) = s1_data.spilled_original_trace(s1_idx) {
                    TraceBacking::Spilled(spilled)
                } else if let Some(owned) = s1_data.take_in_memory_original_trace(s1_idx) {
                    TraceBacking::Owned(owned)
                } else {
                    let trace_domain = self.pcs.natural_domain_for_degree(height);
                    TraceBacking::Owned(
                        self.pcs
                            .get_evaluations_on_domain(s1_data, s1_idx, trace_domain)
                            .to_row_major_matrix(),
                    )
                };

                let prep_backing = if circuit.graph.lookup_prefix_uses_preprocessed() {
                    if let Some(pp) = circuit.preprocessed.as_deref() {
                        Some(TraceBacking::Borrowed(pp))
                    } else if let Some((prep_data, prep_idx)) = input.preprocessed {
                        if let Some(spilled) = prep_data.spilled_original_trace(prep_idx) {
                            Some(TraceBacking::Spilled(spilled))
                        } else {
                            let trace_domain = self.pcs.natural_domain_for_degree(height);
                            Some(TraceBacking::Owned(
                                self.pcs
                                    .get_evaluations_on_domain(prep_data, prep_idx, trace_domain)
                                    .to_row_major_matrix(),
                            ))
                        }
                    } else {
                        panic!(
                            "circuit lookup expressions read preprocessed columns, but no preprocessed trace is available"
                        );
                    }
                } else {
                    None
                };

                stage_2_trace_chunked(
                    circuit,
                    height,
                    lookup_challenge,
                    &fingerprint_challenge,
                    |start, len| main_backing.load_chunk(start, len),
                    prep_backing
                        .as_ref()
                        .map(|prep| move |start, len| prep.load_chunk(start, len)),
                )
            };

            accumulator += delta;
            if use_acc_mask {
                apply_first_row_delta_shift(&mut stage_2_ext, delta);
                if pos + 1 < num_active {
                    let mu =
                        EF::from_basis_coefficients_slice(&mu_base[pos * ext_d..(pos + 1) * ext_d])
                            .expect("mask basis slice");
                    intermediates.push(accumulator + mu);
                } else {
                    intermediates.push(accumulator);
                }
            } else {
                intermediates.push(accumulator);
            }

            let stage_2_base = flatten_to_base::<Val, EF>(stage_2_ext);
            let domain = self.pcs.natural_domain_for_degree(stage_2_base.height());
            let lde = self
                .pcs
                .compute_blinded_lde(domain.into_inner(), &stage_2_base);
            if let Some(pack) = &mut spill_pack {
                if height_counts.get(&lde.height()).copied() == Some(1) {
                    let (spilled, digests) =
                        pack.append_matrix_and_hash_salted(&lde, leaf_domain, &salt_seed);
                    spilled_ldes.push(spilled);
                    prehashed.push(Some(digests));
                } else {
                    spilled_ldes.push(pack.append_matrix(&lde));
                    prehashed.push(None);
                }
            } else {
                in_memory_ldes.push(lde);
            }
        }

        if use_acc_mask {
            let mask_cols = (num_active - 1) * ext_d;
            let mut mask_values = Vec::with_capacity(min_height * mask_cols);
            mask_values.extend_from_slice(&mu_base);
            if min_height > 1 {
                mask_values.extend(csprng_field_vec((min_height - 1) * mask_cols));
            }
            let mask_mat = RowMajorMatrix::new(mask_values, mask_cols);
            let min_domain = self.pcs.natural_domain_for_degree(min_height);
            let mask_lde = self
                .pcs
                .compute_blinded_lde(min_domain.into_inner(), &mask_mat);
            if let Some(pack) = &mut spill_pack {
                if height_counts.get(&mask_lde.height()).copied() == Some(1) {
                    let (spilled, digests) =
                        pack.append_matrix_and_hash_salted(&mask_lde, leaf_domain, &salt_seed);
                    spilled_ldes.push(spilled);
                    prehashed.push(Some(digests));
                } else {
                    spilled_ldes.push(pack.append_matrix(&mask_lde));
                    prehashed.push(None);
                }
            } else {
                in_memory_ldes.push(mask_lde);
            }
        }

        if let Some(first) = inputs.first() {
            first.stage_1.0.release_original_traces();
        }

        let (commitment, data) = if let Some(mut pack) = spill_pack {
            pack.flush();
            self.pcs
                .commit_spilled_ldes_prehashed(spilled_ldes, None, prehashed, salt_seed)
        } else {
            self.pcs.commit_in_memory_ldes(in_memory_ldes)
        };
        Some((commitment, data, intermediates))
    }

    #[cfg(not(feature = "cuda"))]
    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: EF,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        use crate::p3_adapter::pcs::lde_from_shifted_coefficients;
        use crate::p3_adapter::spill::SpillPackWriter;
        use crate::p3_adapter::zk::{csprng_field_vec, random_seed, shifted_quotient_slices_zk};
        use crate::traits::{EvaluationDomain, Pcs as _, flatten_to_base};

        let spill_dir = self.spill_dir()?;
        let salt_seed = random_seed();
        let mut pack = SpillPackWriter::create(spill_dir);
        let mut spilled_ldes = Vec::with_capacity(inputs.len() + 1);
        let mut prehashed = Vec::with_capacity(inputs.len() + 1);
        let dft = self.pcs.quotient_dft();
        let log_blowup = self.log_blowup;
        let leaf_domain = self.pcs.leaf_domain();
        let mut height_counts = std::collections::HashMap::new();
        let mut max_ext_height = 0usize;
        for input in inputs {
            let q_zk = input.circuit.quotient_degree_for(true);
            let ext_height = input.quotient_domain.size() / q_zk;
            max_ext_height = max_ext_height.max(ext_height);
            let lde_height = ext_height << log_blowup;
            *height_counts.entry(lde_height).or_insert(0) += 1;
        }
        // Account for the randomizer matrix `R(X)` at height `max_ext_height << log_blowup`.
        let r_lde_height = max_ext_height << log_blowup;
        *height_counts.entry(r_lde_height).or_insert(0) += 1;

        for input in inputs {
            let circuit = input.circuit;
            let q_zk = circuit.quotient_degree_for(true);
            let preprocessed_evals = input.preprocessed.map(|(data, idx)| {
                self.pcs
                    .get_evaluations_on_domain(data, idx, input.quotient_domain)
            });
            let stage_1_evals = self.pcs.get_evaluations_on_domain(
                input.stage_1.0,
                input.stage_1.1,
                input.quotient_domain,
            );
            let stage_2_evals = self.pcs.get_evaluations_on_domain(
                input.stage_2.0,
                input.stage_2.1,
                input.quotient_domain,
            );
            let mask_evals_owned = input.zk_boundary_mask.map(|mask| {
                (
                    self.pcs.get_evaluations_on_domain(
                        mask.data,
                        mask.matrix_index,
                        input.quotient_domain,
                    ),
                    mask.active_pos,
                    mask.num_active,
                )
            });
            let mask_ref = mask_evals_owned
                .as_ref()
                .map(|(evals, active_pos, num_active)| (evals, *active_pos, *num_active));
            let q_vals = crate::prover::quotient_values::<Self>(
                circuit,
                &input.lookup_publics,
                input.trace_domain,
                input.quotient_domain,
                &preprocessed_evals,
                &stage_1_evals,
                &stage_2_evals,
                mask_ref,
                alpha,
                input.constraint_count,
            );
            drop(mask_evals_owned);
            drop(preprocessed_evals);
            drop(stage_1_evals);
            drop(stage_2_evals);

            let quotient_flat = flatten_to_base::<Val, EF>(RowMajorMatrix::new_col(q_vals));
            let sliced = shifted_quotient_slices_zk(
                dft,
                quotient_flat,
                EvaluationDomain::first_point(&input.quotient_domain),
                q_zk,
            );
            let lde = lde_from_shifted_coefficients(dft, sliced, log_blowup);
            if height_counts.get(&lde.height()).copied() == Some(1) {
                let (spilled, digests) =
                    pack.append_matrix_and_hash_salted(&lde, leaf_domain, &salt_seed);
                spilled_ldes.push(spilled);
                prehashed.push(Some(digests));
            } else {
                spilled_ldes.push(pack.append_matrix(&lde));
                prehashed.push(None);
            }
        }

        let r_shifted = RowMajorMatrix::new(
            csprng_field_vec(max_ext_height * self.randomizer_width),
            self.randomizer_width,
        );
        let r_lde = lde_from_shifted_coefficients(dft, r_shifted, log_blowup);
        if height_counts.get(&r_lde.height()).copied() == Some(1) {
            let (spilled, digests) =
                pack.append_matrix_and_hash_salted(&r_lde, leaf_domain, &salt_seed);
            spilled_ldes.push(spilled);
            prehashed.push(Some(digests));
        } else {
            spilled_ldes.push(pack.append_matrix(&r_lde));
            prehashed.push(None);
        }

        pack.flush();
        Some(
            self.pcs
                .commit_spilled_ldes_prehashed(spilled_ldes, None, prehashed, salt_seed),
        )
    }

    #[cfg(feature = "cuda")]
    fn accelerated_lookup_commit(
        &self,
        inputs: &[crate::config::LookupCommitInput<'_, Self>],
        lookup_challenge: EF,
        fingerprint_challenge: EF,
        mut accumulator: EF,
    ) -> Option<crate::config::AcceleratedLookupCommitment<Self>> {
        use crate::lookup::{
            InMemoryChunk, OwnedWindowChunk, TraceRowChunk, apply_first_row_delta_shift,
            stage_2_trace_chunked,
        };
        use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
        use crate::p3_adapter::zk::{csprng_field_vec, interleave_random_rows, random_seed};
        use crate::traits::flatten_to_base;
        use p3_matrix::Matrix as _;

        enum CpuRowChunk<'a> {
            InMemory(InMemoryChunk<'a, Val>),
            Spilled(OwnedWindowChunk<Val>),
        }

        impl TraceRowChunk<Val> for CpuRowChunk<'_> {
            #[inline]
            fn row_pair(&self, local_row: usize) -> (&[Val], &[Val]) {
                match self {
                    Self::InMemory(chunk) => chunk.row_pair(local_row),
                    Self::Spilled(chunk) => chunk.row_pair(local_row),
                }
            }
        }

        enum TraceBacking<'a> {
            Borrowed(&'a RowMajorMatrix<Val>),
            Owned(RowMajorMatrix<Val>),
            Spilled(SpilledMatrix),
        }

        impl TraceBacking<'_> {
            fn load_chunk(&self, start: usize, len: usize) -> CpuRowChunk<'_> {
                match self {
                    Self::Borrowed(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Owned(mat) => CpuRowChunk::InMemory(InMemoryChunk::new(mat, start)),
                    Self::Spilled(spilled) => CpuRowChunk::Spilled(OwnedWindowChunk::new(
                        spilled.read_window_with_wrap(start, len),
                    )),
                }
            }
        }

        let spill_dir = self.spill_dir();
        let any_unmaterialized = inputs
            .iter()
            .any(|input| !input.lookup_values.is_materialized());
        if spill_dir.is_none() && !any_unmaterialized {
            return None;
        }

        let inner = self.pcs.inner();
        let cuda_dft = &inner.dft;
        let mmcs = &inner.mmcs;
        let device_id = mmcs.device_id();
        let leaf_domain = mmcs.leaf_domain();
        let (_, total_device_bytes) = crate::cuda::device_memory_info(device_id);
        let (keep_budget, reserve) = crate::cuda::resident_keep_budget(device_id);

        let num_active = inputs.len();
        let use_acc_mask = num_active > 1;
        let ext_d = EF::D;
        let mu_base = if use_acc_mask {
            csprng_field_vec((num_active - 1) * ext_d)
        } else {
            Vec::new()
        };
        let min_height = inputs
            .iter()
            .map(|input| input.lookup_values.height())
            .min()
            .unwrap_or(0);

        let salt_seed = random_seed();
        let total_mats = num_active + usize::from(use_acc_mask);
        let mut height_counts = std::collections::HashMap::<usize, usize>::new();
        for input in inputs {
            let lde_height = input.lookup_values.height() << (self.log_blowup + 1);
            *height_counts.entry(lde_height).or_insert(0) += 1;
        }
        if use_acc_mask {
            let mask_lde_height = min_height << (self.log_blowup + 1);
            *height_counts.entry(mask_lde_height).or_insert(0) += 1;
        }

        let mut pack: Option<SpillPackWriter> = None;
        let mut resident: Vec<Option<crate::cuda::CudaLde>> = Vec::with_capacity(total_mats);
        let mut host_matrices: Vec<Option<RowMajorMatrix<Val>>> = Vec::with_capacity(total_mats);
        let mut spilled: Vec<Option<SpilledMatrix>> = Vec::with_capacity(total_mats);
        let mut prehashed: Vec<Option<Vec<[u8; 32]>>> = Vec::with_capacity(total_mats);
        let mut prepared_blinded: Vec<(
            p3_field::coset::TwoAdicMultiplicativeCoset<Val>,
            RowMajorMatrix<Val>,
        )> = Vec::new();
        let use_prepared_commit =
            spill_dir.is_none() && inner.lde_storage() != crate::cuda::LdeStorage::Stored;
        let mut intermediates = Vec::with_capacity(num_active);
        let mut resident_bytes = 0usize;
        let log_blowup = self.log_blowup;
        let stage_1_ref = inputs.first().map(|i| i.stage_1.0);
        let mut pending_resident = crate::cuda::PendingResidentLdeBatch::new();

        let mut push_blinded_mat = |mat: &RowMajorMatrix<Val>| {
            let blinded = interleave_random_rows(mat);
            if use_prepared_commit {
                let domain = p3_field::coset::TwoAdicMultiplicativeCoset::new(
                    Val::ONE,
                    p3_util::log2_strict_usize(blinded.height()),
                )
                .unwrap();
                prepared_blinded.push((domain, blinded));
                return;
            }
            let h = blinded.height();
            let w = blinded.width();
            let lde_height = h
                .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
                .expect("v6-zk stage-2 LDE height overflow");
            let is_unique = height_counts.get(&lde_height).copied() == Some(1);
            let lde_bytes = lde_height
                .saturating_mul(w)
                .saturating_mul(size_of::<Val>());
            let trace_bytes = h.saturating_mul(w).saturating_mul(size_of::<Val>());
            let can_use_cuda = CudaDft::supports_cuda_coset_lde(h, w, log_blowup);
            let projected_resident = resident_bytes.saturating_add(lde_bytes);

            let mut keep_resident = can_use_cuda && projected_resident <= keep_budget;
            let mut free_bytes = 0usize;
            if keep_resident {
                if !pending_resident.is_empty()
                    && !pending_resident.can_defer(
                        trace_bytes,
                        lde_bytes,
                        crate::cuda::device_memory_info(device_id).0,
                        reserve,
                    )
                {
                    pending_resident.flush_into(cuda_dft, log_blowup, &mut resident);
                }
                let plan = cuda_dft.lde_plan(h, w, log_blowup, Val::GENERATOR);
                let needed = lde_bytes
                    .saturating_add(trace_bytes)
                    .saturating_add(plan.scratch_bytes())
                    .saturating_add(plan.constant_bytes())
                    .saturating_add(lde_height.saturating_mul(96))
                    .saturating_add(reserve);
                if let Some(s1) = stage_1_ref {
                    mmcs.ensure_device_headroom_batch(&[s1], needed, "lookup");
                }
                free_bytes = crate::cuda::device_memory_info(device_id).0;
                if needed > free_bytes {
                    keep_resident = false;
                }
            }

            if keep_resident {
                if pending_resident.can_defer(trace_bytes, lde_bytes, free_bytes, reserve) {
                    let slot = resident.len();
                    pending_resident.push(slot, Val::GENERATOR, blinded, trace_bytes, lde_bytes);
                    resident_bytes = projected_resident;
                    resident.push(None);
                } else {
                    let lde =
                        cuda_dft.coset_lde_batch_resident(&blinded, log_blowup, Val::GENERATOR);
                    // SAFETY: `coset_lde_batch_resident` completed synchronously.
                    unsafe { lde.release_trace() };
                    resident_bytes = projected_resident;
                    resident.push(Some(lde));
                }
                host_matrices.push(None);
                spilled.push(None);
                prehashed.push(None);
            } else {
                if !pending_resident.is_empty() {
                    pending_resident.flush_into(cuda_dft, log_blowup, &mut resident);
                }
                if crate::cuda::host_spill_headroom(device_id, lde_bytes) {
                    if let Some(s1) = stage_1_ref {
                        let hint = lde_bytes
                            .min(total_device_bytes / 2)
                            .saturating_add(reserve);
                        mmcs.ensure_device_headroom_batch(&[s1], hint, "lookup");
                    }
                    let leaf_spec = is_unique.then_some((leaf_domain, Some(&salt_seed)));
                    let (host_mat, digests) =
                        cuda_dft.coset_lde_to_host(&blinded, log_blowup, Val::GENERATOR, leaf_spec);
                    resident.push(None);
                    host_matrices.push(Some(host_mat));
                    spilled.push(None);
                    prehashed.push(digests);
                } else if let Some(dir) = spill_dir {
                    if let Some(s1) = stage_1_ref {
                        let hint = lde_bytes
                            .min(total_device_bytes / 2)
                            .saturating_add(reserve);
                        mmcs.ensure_device_headroom_batch(&[s1], hint, "lookup");
                    }
                    let writer = pack.get_or_insert_with(|| SpillPackWriter::create(dir));
                    let leaf_spec = is_unique.then_some((leaf_domain, Some(&salt_seed)));
                    let (sp, digests) = cuda_dft.coset_lde_spilled(
                        &blinded,
                        log_blowup,
                        Val::GENERATOR,
                        writer,
                        leaf_spec,
                    );
                    resident.push(None);
                    host_matrices.push(None);
                    spilled.push(Some(sp));
                    prehashed.push(digests);
                } else {
                    use p3_dft::TwoAdicSubgroupDft as _;
                    use p3_matrix::bitrev::BitReversibleMatrix as _;
                    let cpu = Dft::default();
                    let mut lde = cpu
                        .coset_lde_batch(blinded, log_blowup, Val::GENERATOR)
                        .bit_reverse_rows()
                        .to_row_major_matrix();
                    lde.values.par_iter_mut().for_each(|v| {
                        *v = Val::from_u64(v.as_canonical_u64());
                    });
                    resident.push(None);
                    host_matrices.push(Some(lde));
                    spilled.push(None);
                    prehashed.push(None);
                }
            }
        };

        for (pos, input) in inputs.iter().enumerate() {
            let circuit = input.circuit;
            let height = input.lookup_values.height();
            let (mut stage_2_ext, delta) = if input.lookup_values.is_materialized() {
                input.lookup_values.stage_2_trace(
                    circuit.lookup_group_size,
                    lookup_challenge,
                    &fingerprint_challenge,
                )
            } else if circuit.graph.lookups.is_empty() {
                (
                    RowMajorMatrix::new(vec![<EF as PrimeCharacteristicRing>::ZERO; height], 1),
                    <EF as PrimeCharacteristicRing>::ZERO,
                )
            } else {
                let (s1_data, s1_idx) = input.stage_1;
                let main_backing = if let Some(sp) = s1_data.spilled_original_trace(s1_idx) {
                    TraceBacking::Spilled(sp)
                } else if let Some(owned) = s1_data.clone_in_memory_original_trace(s1_idx) {
                    TraceBacking::Owned(owned)
                } else {
                    TraceBacking::Owned(
                        self.committed_trace(s1_data, s1_idx, height)
                            .expect("GoldilocksV6ZkConfig always rebuilds committed traces"),
                    )
                };
                let prep_backing = if circuit.graph.lookup_prefix_uses_preprocessed() {
                    if let Some(pp) = circuit.preprocessed.as_deref() {
                        Some(TraceBacking::Borrowed(pp))
                    } else if let Some((prep_data, prep_idx)) = input.preprocessed {
                        if let Some(sp) = prep_data.spilled_original_trace(prep_idx) {
                            Some(TraceBacking::Spilled(sp))
                        } else if let Some(owned) =
                            prep_data.clone_in_memory_original_trace(prep_idx)
                        {
                            Some(TraceBacking::Owned(owned))
                        } else if let Some(source) = prep_data.recompute_source(prep_idx)
                            && !source.is_shifted_coeffs()
                            && source.trace_height() == height
                        {
                            Some(TraceBacking::Borrowed(source.trace().as_ref()))
                        } else {
                            Some(TraceBacking::Owned(
                                self.committed_trace(prep_data, prep_idx, height).expect(
                                    "GoldilocksV6ZkConfig always rebuilds committed traces",
                                ),
                            ))
                        }
                    } else {
                        panic!(
                            "circuit lookup expressions read preprocessed columns, but no preprocessed trace is available"
                        );
                    }
                } else {
                    None
                };

                stage_2_trace_chunked(
                    circuit,
                    height,
                    lookup_challenge,
                    &fingerprint_challenge,
                    |start, len| main_backing.load_chunk(start, len),
                    prep_backing
                        .as_ref()
                        .map(|prep| move |start, len| prep.load_chunk(start, len)),
                )
            };

            accumulator += delta;
            if use_acc_mask {
                apply_first_row_delta_shift(&mut stage_2_ext, delta);
                if pos + 1 < num_active {
                    let mu =
                        EF::from_basis_coefficients_slice(&mu_base[pos * ext_d..(pos + 1) * ext_d])
                            .expect("mask basis slice");
                    intermediates.push(accumulator + mu);
                } else {
                    intermediates.push(accumulator);
                }
            } else {
                intermediates.push(accumulator);
            }

            let stage_2_base = flatten_to_base::<Val, EF>(stage_2_ext);
            push_blinded_mat(&stage_2_base);
        }

        if use_acc_mask {
            let mask_cols = (num_active - 1) * ext_d;
            let mut mask_values = Vec::with_capacity(min_height * mask_cols);
            mask_values.extend_from_slice(&mu_base);
            if min_height > 1 {
                mask_values.extend(csprng_field_vec((min_height - 1) * mask_cols));
            }
            let mask_mat = RowMajorMatrix::new(mask_values, mask_cols);
            push_blinded_mat(&mask_mat);
        }
        if use_prepared_commit {
            if let Some(first) = inputs.first() {
                first.stage_1.0.release_original_traces();
            }
            let (commitment, data) =
                inner.commit_prepared_blinded_with_seed(prepared_blinded, salt_seed);
            return Some((commitment, data, intermediates));
        }
        pending_resident.flush_into(cuda_dft, log_blowup, &mut resident);

        if let Some(first) = inputs.first() {
            first.stage_1.0.release_original_traces();
        }
        if let Some(writer) = &mut pack {
            writer.flush();
        }
        let (commitment, data) = mmcs.commit_cuda_mixed_spilled_with_seed(
            resident,
            host_matrices,
            spilled,
            prehashed,
            Vec::new(),
            Vec::new(),
            salt_seed,
        );
        Some((commitment, data, intermediates))
    }

    #[cfg(feature = "cuda")]
    fn accelerated_quotient_commit(
        &self,
        inputs: &[crate::config::QuotientCommitInput<'_, Self>],
        alpha: EF,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        use crate::p3_adapter::pcs::lde_from_shifted_coefficients;
        use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
        use crate::p3_adapter::zk::{
            csprng_field_vec, random_seed, shifted_quotient_slices_zk,
            shifted_quotient_slices_zk_from_storage,
        };
        use crate::traits::{EvaluationDomain, Pcs as _, flatten_to_base};
        use p3_matrix::Matrix as _;

        let spill_dir = self.spill_dir();
        let can_gpu_eval_any = inputs
            .iter()
            .any(|input| crate::cuda::quotient_graph_supported(&input.circuit.graph));
        if spill_dir.is_none() && !can_gpu_eval_any {
            return None;
        }

        let inner = self.pcs.inner();
        let cuda_dft = &inner.dft;
        let mmcs = &inner.mmcs;
        let device_id = mmcs.device_id();
        let leaf_domain = mmcs.leaf_domain();
        let cpu_dft = self.pcs.quotient_dft();
        let log_blowup = self.log_blowup;
        let (ext_degree, ext_w) = cuda_ext_params::<EF>();
        let (_, total_device_bytes) = crate::cuda::device_memory_info(device_id);
        let (keep_budget, reserve) = crate::cuda::resident_keep_budget(device_id);

        let salt_seed = random_seed();
        let mut height_counts = std::collections::HashMap::<usize, usize>::new();
        let mut max_ext_height = 0usize;
        for input in inputs {
            let q_zk = input.circuit.quotient_degree_for(true);
            let ext_height = input.quotient_domain.size() / q_zk;
            max_ext_height = max_ext_height.max(ext_height);
            *height_counts.entry(ext_height << log_blowup).or_insert(0) += 1;
        }
        *height_counts
            .entry(max_ext_height << log_blowup)
            .or_insert(0) += 1;

        let total_mats = inputs.len() + 1;
        let use_shifted_commit =
            spill_dir.is_none() && inner.lde_storage() != crate::cuda::LdeStorage::Stored;
        let mut pack: Option<SpillPackWriter> = None;
        let mut resident: Vec<Option<crate::cuda::CudaLde>> = Vec::with_capacity(total_mats);
        let mut host_matrices: Vec<Option<RowMajorMatrix<Val>>> = Vec::with_capacity(total_mats);
        let mut spilled: Vec<Option<SpilledMatrix>> = Vec::with_capacity(total_mats);
        let mut prehashed: Vec<Option<Vec<[u8; 32]>>> = Vec::with_capacity(total_mats);
        let mut shifted_mats: Vec<RowMajorMatrix<Val>> = Vec::new();
        let mut resident_bytes = 0usize;

        let evict_inputs_for =
            |target: usize, input: &crate::config::QuotientCommitInput<'_, Self>| {
                let mut datas = vec![input.stage_1.0, input.stage_2.0];
                if let Some((prep_data, _)) = input.preprocessed {
                    datas.push(prep_data);
                }
                mmcs.ensure_device_headroom_batch(&datas, target, "quotient_zk");
            };

        let mut push_shifted_coeffs =
            |sliced: RowMajorMatrix<Val>, evict_datas: &[&crate::config::PcsData<Self>]| {
                if use_shifted_commit {
                    shifted_mats.push(sliced);
                    return;
                }
                let h = sliced.height();
                let w = sliced.width();
                let lde_height = h
                    .checked_shl(u32::try_from(log_blowup).expect("LDE blowup exceeds u32"))
                    .expect("v6-zk quotient LDE height overflow");
                let is_unique = height_counts.get(&lde_height).copied() == Some(1);
                let lde_bytes = lde_height
                    .saturating_mul(w)
                    .saturating_mul(size_of::<Val>());
                let can_use_cuda = lde_height.is_power_of_two()
                    && w > 0
                    && (lde_height.trailing_zeros() as usize)
                        <= crate::cuda::sppark::max_log_domain();
                let projected_resident = resident_bytes.saturating_add(lde_bytes);

                let mut keep_resident = can_use_cuda && projected_resident <= keep_budget;
                if keep_resident {
                    let plan = cuda_dft.forward_plan(lde_height, w);
                    let needed = lde_bytes
                        .saturating_add(plan.scratch_bytes())
                        .saturating_add(lde_height.saturating_mul(96))
                        .saturating_add(reserve);
                    mmcs.ensure_device_headroom_batch(evict_datas, needed, "quotient_zk_lde");
                    if needed > crate::cuda::device_memory_info(device_id).0 {
                        keep_resident = false;
                    }
                }

                if keep_resident {
                    let lde = cuda_dft.shifted_coeffs_to_lde_resident(&sliced, log_blowup);
                    resident_bytes = projected_resident;
                    resident.push(Some(lde));
                    host_matrices.push(None);
                    spilled.push(None);
                    prehashed.push(None);
                } else if crate::cuda::host_spill_headroom(device_id, lde_bytes) {
                    let hint = lde_bytes
                        .min(total_device_bytes / 2)
                        .saturating_add(reserve);
                    mmcs.ensure_device_headroom_batch(evict_datas, hint, "quotient_zk_lde");
                    let leaf_spec = is_unique.then_some((leaf_domain, Some(&salt_seed)));
                    let (host_mat, digests) =
                        cuda_dft.shifted_coeffs_to_lde_to_host(&sliced, log_blowup, leaf_spec);
                    resident.push(None);
                    host_matrices.push(Some(host_mat));
                    spilled.push(None);
                    prehashed.push(digests);
                } else if let Some(dir) = spill_dir {
                    let hint = lde_bytes
                        .min(total_device_bytes / 2)
                        .saturating_add(reserve);
                    mmcs.ensure_device_headroom_batch(evict_datas, hint, "quotient_zk_lde");
                    let writer = pack.get_or_insert_with(|| SpillPackWriter::create(dir));
                    let leaf_spec = is_unique.then_some((leaf_domain, Some(&salt_seed)));
                    let (sp, digests) = cuda_dft
                        .shifted_coeffs_to_lde_spilled(&sliced, log_blowup, writer, leaf_spec);
                    resident.push(None);
                    host_matrices.push(None);
                    spilled.push(Some(sp));
                    prehashed.push(digests);
                } else {
                    let lde = lde_from_shifted_coefficients(cpu_dft, sliced, log_blowup);
                    resident.push(None);
                    host_matrices.push(Some(lde));
                    spilled.push(None);
                    prehashed.push(None);
                }
            };

        // Recover the blinded accumulator-mask trace `M_blinded` on `H_{2 * min_height}`
        // once across all active circuits (zero-copy when `mask` is recomputable).
        let mask_blinded: Option<std::borrow::Cow<'_, RowMajorMatrix<Val>>> = inputs
            .iter()
            .find_map(|input| input.zk_boundary_mask)
            .map(|mask| {
                if let Some(src) = mask.data.recompute_source(mask.matrix_index)
                    && !src.is_shifted_coeffs()
                    && src.shift() == Val::GENERATOR
                {
                    std::borrow::Cow::Borrowed(src.trace().as_ref())
                } else {
                    use p3_dft::TwoAdicSubgroupDft as _;
                    use p3_matrix::bitrev::BitReversibleMatrix as _;
                    let dims = mmcs.matrix_dimensions(mask.data)[mask.matrix_index];
                    let poly_height = dims.height >> log_blowup;
                    let prefix_bitrev: RowMajorMatrix<Val> = if let Some(sp) =
                        mmcs.spilled_matrices(mask.data)[mask.matrix_index]
                    {
                        sp.read_rows(0, poly_height)
                    } else if let Some(lde) = mmcs.resident_matrix(mask.data, mask.matrix_index) {
                        let full = lde.to_row_major_matrix();
                        full.split_rows(poly_height).0.to_row_major_matrix()
                    } else {
                        let host = mmcs.get_matrix(mask.data, mask.matrix_index);
                        host.split_rows(poly_height).0.to_row_major_matrix()
                    };
                    let prefix_natural = prefix_bitrev
                        .as_view()
                        .bit_reverse_rows()
                        .to_row_major_matrix();
                    let coeffs = cpu_dft.coset_idft_batch(prefix_natural, Val::GENERATOR);
                    let blinded = cpu_dft
                        .coset_dft_batch(coeffs, Val::ONE)
                        .to_row_major_matrix();
                    std::borrow::Cow::Owned(blinded)
                }
            });

        for input in inputs {
            let circuit = input.circuit;
            let q_zk = circuit.quotient_degree_for(true);
            let quotient_size = input.quotient_domain.size();
            let trace_height = input.trace_domain.size();
            let block_rows = 2 * trace_height;
            let next_step = quotient_size / trace_height;
            let log_block_rows = p3_util::log2_strict_usize(block_rows);

            let mut gpu_sliced: Option<RowMajorMatrix<Val>> = None;
            let mut gpu_q_flat: Option<RowMajorMatrix<Val>> = None;

            if crate::cuda::quotient_graph_supported(&circuit.graph) {
                let quotient_buf = quotient_size
                    .saturating_mul(ext_degree)
                    .saturating_mul(size_of::<Val>());
                let selectors_buf = quotient_size.saturating_mul(4 * size_of::<Val>());
                let can_gpu_forward = p3_util::log2_strict_usize(quotient_size)
                    <= crate::cuda::recompute::max_ntt_log();
                let forward_scratch = if can_gpu_forward {
                    cuda_dft
                        .forward_plan(quotient_size, ext_degree)
                        .scratch_bytes()
                } else {
                    0
                };

                // Build per-circuit effective boundary-mask trace `D_eff` on
                // `H_{2 * min_height}` when `zk_boundary_mask` is active.
                let d_eff_lde = input.zk_boundary_mask.and_then(|mask| {
                    let mb = mask_blinded.as_deref()?;
                    let m = mb.height();
                    if block_rows < m || !block_rows.is_multiple_of(m) || quotient_size < m {
                        return None;
                    }
                    let mask_width = mb.width();
                    let inv_n = Val::from_usize(trace_height).inverse();
                    let d_tilde: Vec<Val> = (0..ext_degree)
                        .map(|k| {
                            input.lookup_publics[3 * ext_degree + k]
                                - input.lookup_publics[2 * ext_degree + k]
                        })
                        .collect();
                    let mut d_eff_values = vec![Val::ZERO; m * ext_degree];
                    d_eff_values
                        .par_chunks_mut(ext_degree)
                        .enumerate()
                        .for_each(|(r, dst)| {
                            let row = &mb.values[r * mask_width..(r + 1) * mask_width];
                            for (k, (&dt, out)) in d_tilde.iter().zip(dst.iter_mut()).enumerate() {
                                let mut v = dt;
                                if mask.active_pos + 1 < mask.num_active {
                                    v -= row[mask.active_pos * ext_degree + k];
                                }
                                if mask.active_pos > 0 {
                                    v += row[(mask.active_pos - 1) * ext_degree + k];
                                }
                                *out = v * inv_n;
                            }
                        });
                    let log_blowup_d =
                        p3_util::log2_strict_usize(quotient_size) - p3_util::log2_strict_usize(m);
                    let lde = crate::cuda::recompute::RecomputeLde::new(
                        cuda_dft.clone(),
                        std::sync::Arc::new(RowMajorMatrix::new(d_eff_values, ext_degree)),
                        Val::GENERATOR,
                        log_blowup_d,
                    );
                    let added_bits_d = log_block_rows - p3_util::log2_strict_usize(m);
                    (added_bits_d <= lde.max_added_bits()).then_some(lde)
                });

                fn resolve_block_source<'a>(
                    mmcs: &ZkMmcs,
                    (data, idx): (
                        &'a crate::cuda::hiding_mmcs::HidingCudaMmcsData<RowMajorMatrix<Val>>,
                        usize,
                    ),
                    quotient_size: usize,
                    block_rows: usize,
                    log_block_rows: usize,
                ) -> Option<crate::cuda::QuotientBlockSource<'a>> {
                    if let Some(src) = mmcs.recompute_source(data, idx) {
                        let compatible = !src.is_shifted_coeffs()
                            && src.shift() == Val::GENERATOR
                            && src.height() >= quotient_size
                            && block_rows >= src.trace_height()
                            && block_rows.is_multiple_of(src.trace_height())
                            && (log_block_rows - p3_util::log2_strict_usize(src.trace_height()))
                                <= src.max_added_bits();
                        compatible.then_some(crate::cuda::QuotientBlockSource::Regenerated(src))
                    } else if let Some(lde) = mmcs.resident_matrix(data, idx)
                        && lde.height() >= quotient_size
                    {
                        Some(crate::cuda::QuotientBlockSource::Resident(lde))
                    } else {
                        None
                    }
                }

                let mask_ready = input.zk_boundary_mask.is_none() || d_eff_lde.is_some();
                let pre_check_bytes = if mask_ready {
                    let s_main = resolve_block_source(
                        mmcs,
                        input.stage_1,
                        quotient_size,
                        block_rows,
                        log_block_rows,
                    );
                    let s_s2 = resolve_block_source(
                        mmcs,
                        input.stage_2,
                        quotient_size,
                        block_rows,
                        log_block_rows,
                    );
                    let s_prep = input.preprocessed.map(|p| {
                        resolve_block_source(mmcs, p, quotient_size, block_rows, log_block_rows)
                    });
                    match (s_main, s_s2, s_prep) {
                        (Some(m), Some(s2), None | Some(Some(_))) => {
                            let all_srcs: Vec<_> = [
                                Some(m),
                                Some(s2),
                                s_prep.flatten(),
                                d_eff_lde
                                    .as_ref()
                                    .map(crate::cuda::QuotientBlockSource::Regenerated),
                            ]
                            .into_iter()
                            .flatten()
                            .collect();
                            Some(crate::cuda::quotient_regenerated_block_bytes_for(
                                &all_srcs, block_rows,
                            ))
                        }
                        _ => None,
                    }
                } else {
                    None
                };

                if let Some(block_bytes) = pre_check_bytes {
                    let needed_with_fwd = quotient_buf
                        .saturating_add(selectors_buf.max(forward_scratch))
                        .saturating_add(block_bytes)
                        .saturating_add(reserve);
                    let needed_no_fwd = quotient_buf
                        .saturating_add(selectors_buf)
                        .saturating_add(block_bytes)
                        .saturating_add(reserve);
                    evict_inputs_for(needed_with_fwd, input);
                    let free_now = crate::cuda::device_memory_info(device_id).0;
                    // Re-resolve after eviction so any evicted resident source
                    // reflects its updated storage state.
                    let s_main = resolve_block_source(
                        mmcs,
                        input.stage_1,
                        quotient_size,
                        block_rows,
                        log_block_rows,
                    );
                    let s_s2 = resolve_block_source(
                        mmcs,
                        input.stage_2,
                        quotient_size,
                        block_rows,
                        log_block_rows,
                    );
                    let s_prep = input.preprocessed.map(|p| {
                        resolve_block_source(mmcs, p, quotient_size, block_rows, log_block_rows)
                    });
                    if let (Some(main), Some(stage2), None | Some(Some(_))) = (s_main, s_s2, s_prep)
                    {
                        let prep = s_prep.flatten();
                        let delta_rows = d_eff_lde
                            .as_ref()
                            .map(crate::cuda::QuotientBlockSource::Regenerated);
                        let all_srcs: Vec<_> = [Some(main), Some(stage2), prep, delta_rows]
                            .into_iter()
                            .flatten()
                            .collect();
                        let refreshed_block_bytes =
                            crate::cuda::quotient_regenerated_block_bytes_for(
                                &all_srcs, block_rows,
                            );
                        let req_fwd = quotient_buf
                            .saturating_add(selectors_buf.max(forward_scratch))
                            .saturating_add(refreshed_block_bytes)
                            .saturating_add(reserve);
                        let req_no_fwd = quotient_buf
                            .saturating_add(selectors_buf)
                            .saturating_add(refreshed_block_bytes)
                            .saturating_add(reserve);
                        let use_gpu_forward = can_gpu_forward && free_now >= req_fwd;
                        if use_gpu_forward || free_now >= req_no_fwd.min(needed_no_fwd) {
                            let eval_req = if use_gpu_forward { req_fwd } else { req_no_fwd };
                            // Hold regenerated traces on device across the `q_zk`
                            // blocks when VRAM headroom permits.
                            let holds: Vec<_> = all_srcs
                                .iter()
                                .filter_map(|source| match source {
                                    crate::cuda::QuotientBlockSource::Regenerated(src) => {
                                        let free = crate::cuda::device_memory_info(device_id).0;
                                        src.hold_device_trace(free.saturating_sub(eval_req))
                                    }
                                    crate::cuda::QuotientBlockSource::Resident(_) => None,
                                })
                                .collect();
                            let selectors = cuda_coset_selectors(
                                input.trace_domain.into_inner(),
                                input.quotient_domain.into_inner(),
                            );
                            let mut powers = Vec::with_capacity(input.constraint_count);
                            let mut power = <EF as PrimeCharacteristicRing>::ONE;
                            for _ in 0..input.constraint_count {
                                powers.push(power);
                                power *= alpha;
                            }
                            powers.reverse();
                            let mut alpha_flat =
                                Vec::with_capacity(ext_degree * input.constraint_count);
                            for coordinate in 0..ext_degree {
                                alpha_flat.extend(powers.iter().map(|value| {
                                    <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(
                                        value,
                                    )[coordinate]
                                }));
                            }
                            let logup_use_first = delta_rows.is_some();
                            let delta: Vec<Val> = if logup_use_first {
                                vec![Val::ZERO; ext_degree]
                            } else {
                                let n = Val::from_usize(trace_height);
                                let generator =
                                    Val::two_adic_generator(trace_height.ilog2() as usize);
                                let normalization = (n * generator).inverse();
                                (0..ext_degree)
                                    .map(|c| {
                                        (input.lookup_publics[3 * ext_degree + c]
                                            - input.lookup_publics[2 * ext_degree + c])
                                            * normalization
                                    })
                                    .collect()
                            };
                            let job_started = std::time::Instant::now();
                            let (transformed, host_evals) =
                                crate::cuda::quotient_eval_regenerated_zk(
                                    cuda_dft,
                                    &circuit.graph,
                                    prep,
                                    main,
                                    stage2,
                                    delta_rows,
                                    &input.lookup_publics,
                                    selectors,
                                    &alpha_flat,
                                    &delta,
                                    ext_w,
                                    ext_degree,
                                    quotient_size,
                                    next_step,
                                    block_rows,
                                    logup_use_first,
                                    circuit.lookup_group_size,
                                    use_gpu_forward,
                                );
                            drop(holds);
                            if let Some(transformed) = transformed {
                                let storage = transformed.to_row_major_matrix();
                                drop(transformed);
                                gpu_sliced =
                                    Some(shifted_quotient_slices_zk_from_storage(&storage, q_zk));
                                drop(storage);
                            } else {
                                gpu_q_flat = host_evals;
                            }
                            if crate::cuda::memory_diagnostics_enabled() {
                                eprintln!(
                                    "[multi-stark/cuda] v6-zk regenerated quotient job complete: rows={quotient_size} mask={logup_use_first} gpu_fwd={use_gpu_forward} {:.3}s",
                                    job_started.elapsed().as_secs_f64()
                                );
                            }
                        }
                    }
                }

                if gpu_sliced.is_none() && gpu_q_flat.is_none() && input.zk_boundary_mask.is_none()
                {
                    let mut staging_cap = 256usize << 20;
                    let eval_needed = |cap: usize| {
                        quotient_buf
                            .saturating_add(selectors_buf)
                            .saturating_add(cap.saturating_mul(2))
                            .saturating_add(reserve)
                    };
                    evict_inputs_for(eval_needed(staging_cap), input);
                    let free_now = crate::cuda::device_memory_info(device_id).0;
                    let admitted = if free_now >= eval_needed(staging_cap) {
                        true
                    } else {
                        staging_cap = 32usize << 20;
                        free_now >= eval_needed(staging_cap)
                    };
                    if admitted {
                        let selectors = cuda_coset_selectors(
                            input.trace_domain.into_inner(),
                            input.quotient_domain.into_inner(),
                        );
                        let mut powers = Vec::with_capacity(input.constraint_count);
                        let mut power = <EF as PrimeCharacteristicRing>::ONE;
                        for _ in 0..input.constraint_count {
                            powers.push(power);
                            power *= alpha;
                        }
                        powers.reverse();
                        let mut alpha_flat =
                            Vec::with_capacity(ext_degree * input.constraint_count);
                        for coordinate in 0..ext_degree {
                            alpha_flat.extend(powers.iter().map(|value| {
                                <EF as BasedVectorSpace<Val>>::as_basis_coefficients_slice(value)
                                    [coordinate]
                            }));
                        }
                        let n = Val::from_usize(trace_height);
                        let generator = Val::two_adic_generator(trace_height.ilog2() as usize);
                        let normalization = (n * generator).inverse();
                        let delta: Vec<Val> = (0..ext_degree)
                            .map(|c| {
                                (input.lookup_publics[3 * ext_degree + c]
                                    - input.lookup_publics[2 * ext_degree + c])
                                    * normalization
                            })
                            .collect();
                        let prefix_budget = || {
                            crate::cuda::device_memory_info(device_id)
                                .0
                                .saturating_sub(eval_needed(staging_cap))
                        };
                        gpu_q_flat = mmcs.with_matrix_source_rows(
                            input.stage_1.0,
                            input.stage_1.1,
                            quotient_size,
                            prefix_budget(),
                            |main| {
                                mmcs.with_matrix_source_rows(
                                    input.stage_2.0,
                                    input.stage_2.1,
                                    quotient_size,
                                    prefix_budget(),
                                    |stage2| {
                                        let run = |prep: Option<
                                            crate::cuda::mmcs::CudaMatrixSource<'_>,
                                        >| {
                                            crate::cuda::quotient_eval_blocks(
                                                cuda_dft,
                                                &circuit.graph,
                                                prep,
                                                main,
                                                stage2,
                                                &input.lookup_publics,
                                                selectors,
                                                &alpha_flat,
                                                &delta,
                                                ext_w,
                                                ext_degree,
                                                quotient_size,
                                                next_step,
                                                circuit.lookup_group_size,
                                                staging_cap,
                                                false,
                                            )
                                            .1
                                        };
                                        match input.preprocessed {
                                            Some((data, idx)) => mmcs.with_matrix_source_rows(
                                                data,
                                                idx,
                                                quotient_size,
                                                prefix_budget(),
                                                |p| run(Some(p)),
                                            ),
                                            None => run(None),
                                        }
                                    },
                                )
                            },
                        );
                    }
                }
            }

            let sliced = if let Some(sliced) = gpu_sliced {
                sliced
            } else {
                let quotient_flat = gpu_q_flat.unwrap_or_else(|| {
                    let preprocessed_evals = input.preprocessed.map(|(data, idx)| {
                        self.pcs
                            .get_evaluations_on_domain(data, idx, input.quotient_domain)
                    });
                    let stage_1_evals = self.pcs.get_evaluations_on_domain(
                        input.stage_1.0,
                        input.stage_1.1,
                        input.quotient_domain,
                    );
                    let stage_2_evals = self.pcs.get_evaluations_on_domain(
                        input.stage_2.0,
                        input.stage_2.1,
                        input.quotient_domain,
                    );
                    let mask_evals_owned = input.zk_boundary_mask.map(|mask| {
                        (
                            self.pcs.get_evaluations_on_domain(
                                mask.data,
                                mask.matrix_index,
                                input.quotient_domain,
                            ),
                            mask.active_pos,
                            mask.num_active,
                        )
                    });
                    let mask_ref = mask_evals_owned
                        .as_ref()
                        .map(|(evals, active_pos, num_active)| (evals, *active_pos, *num_active));
                    let q_vals = crate::prover::quotient_values::<Self>(
                        circuit,
                        &input.lookup_publics,
                        input.trace_domain,
                        input.quotient_domain,
                        &preprocessed_evals,
                        &stage_1_evals,
                        &stage_2_evals,
                        mask_ref,
                        alpha,
                        input.constraint_count,
                    );
                    drop(mask_evals_owned);
                    drop(preprocessed_evals);
                    drop(stage_1_evals);
                    drop(stage_2_evals);
                    flatten_to_base::<Val, EF>(RowMajorMatrix::new_col(q_vals))
                });

                shifted_quotient_slices_zk(
                    cpu_dft,
                    quotient_flat,
                    EvaluationDomain::first_point(&input.quotient_domain),
                    q_zk,
                )
            };
            let mut evict_datas = vec![input.stage_1.0, input.stage_2.0];
            if let Some((prep_data, _)) = input.preprocessed {
                evict_datas.push(prep_data);
            }
            push_shifted_coeffs(sliced, &evict_datas);
        }

        let r_shifted = RowMajorMatrix::new(
            csprng_field_vec(max_ext_height * self.randomizer_width),
            self.randomizer_width,
        );
        let mut r_evict = Vec::new();
        if let Some(first) = inputs.first() {
            r_evict.push(first.stage_1.0);
            r_evict.push(first.stage_2.0);
        }
        if let Some(prep_data) = inputs
            .iter()
            .find_map(|input| input.preprocessed.map(|(data, _)| data))
        {
            r_evict.push(prep_data);
        }
        push_shifted_coeffs(r_shifted, &r_evict);
        if use_shifted_commit {
            return Some(inner.commit_shifted_coeffs_zk(shifted_mats, &r_evict));
        }

        if let Some(writer) = &mut pack {
            writer.flush();
        }
        Some(mmcs.commit_cuda_mixed_spilled_with_seed(
            resident,
            host_matrices,
            spilled,
            prehashed,
            Vec::new(),
            Vec::new(),
            salt_seed,
        ))
    }

    fn canonicalize_proof(proof: &mut crate::prover::Proof<Self>) {
        canonicalize_goldilocks_fri_proof::<Self, EF, ZkMmcs, V6ZkExtMmcs<EF>>(proof);
    }
}

fn new_pcs(
    commitment_parameters: CommitmentParameters,
    fri_parameters: FriParameters,
    #[cfg(feature = "cuda")] device_id: i32,
) -> (InnerPcs, Dft) {
    #[cfg(feature = "cuda")]
    let val_mmcs = new_mmcs(commitment_parameters.cap_height, device_id);
    #[cfg(not(feature = "cuda"))]
    let val_mmcs = new_mmcs(commitment_parameters.cap_height);
    let mmcs = ExtensionMmcs::new(val_mmcs.clone());
    let inner_parameters = InnerFriParameters {
        log_blowup: commitment_parameters.log_blowup,
        log_final_poly_len: fri_parameters.log_final_poly_len,
        max_log_arity: fri_parameters.max_log_arity,
        num_queries: fri_parameters.num_queries,
        commit_proof_of_work_bits: fri_parameters.commit_proof_of_work_bits,
        query_proof_of_work_bits: fri_parameters.query_proof_of_work_bits,
        mmcs,
    };
    let dft = Dft::default();
    #[cfg(feature = "cuda")]
    let pcs_dft = CudaDft::new(device_id);
    #[cfg(not(feature = "cuda"))]
    let pcs_dft = PcsDft::default();
    let pcs = InnerPcs::new(pcs_dft, val_mmcs, inner_parameters);
    (pcs, dft)
}

#[cfg(test)]
mod pcs_ref_gen {
    use super::*;
    use p3_commit::Mmcs as _;
    use p3_field::{
        BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, batch_multiplicative_inverse,
    };
    use p3_matrix::dense::RowMajorMatrix;
    use p3_symmetric::{CryptographicHasher, PseudoCompressionFunction};

    #[cfg(feature = "cuda")]
    fn test_fri_parameters(max_log_arity: usize) -> FriParameters {
        FriParameters {
            log_final_poly_len: 0,
            max_log_arity,
            num_queries: 1,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        }
    }

    #[cfg(feature = "cuda")]
    #[test]
    #[should_panic(expected = "cap_height = 0")]
    fn cuda_rejects_nonzero_merkle_caps() {
        let _ = GoldilocksBlake3Config::new(
            CommitmentParameters {
                log_blowup: 1,
                cap_height: 1,
            },
            test_fri_parameters(1),
        );
    }

    #[cfg(feature = "cuda")]
    #[test]
    #[should_panic(expected = "1 <= max_log_arity <= 10")]
    fn cuda_rejects_zero_fri_arity() {
        let _ = GoldilocksBlake3Config::new(
            CommitmentParameters {
                log_blowup: 1,
                cap_height: 0,
            },
            test_fri_parameters(0),
        );
    }

    #[cfg(feature = "cuda")]
    #[test]
    #[should_panic(expected = "1 <= max_log_arity <= 10")]
    fn cuda_rejects_excessive_fri_arity() {
        let _ = GoldilocksBlake3V6Config::new(
            CommitmentParameters {
                log_blowup: 1,
                cap_height: 0,
            },
            test_fri_parameters(11),
        );
    }

    #[cfg(feature = "cuda")]
    #[test]
    fn cuda_accepts_multi_bit_fri_folds() {
        let comm = CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        };
        for max_log_arity in 1..=4 {
            let fri = test_fri_parameters(max_log_arity);
            let _ = GoldilocksBlake3Config::new(comm, fri);
            let _ = GoldilocksBlake3V6Config::new(comm, fri);
            let _ = GoldilocksBlake3V6ZkConfig::new(comm, fri);
        }
    }

    fn limbs(d: [u8; 32]) -> [u64; 4] {
        core::array::from_fn(|i| u64::from_le_bytes(d[i * 8..i * 8 + 8].try_into().unwrap()))
    }
    fn dig(xs: [u64; 4]) -> [u8; 32] {
        let mut o = [0u8; 32];
        for i in 0..4 {
            o[i * 8..i * 8 + 8].copy_from_slice(&xs[i].to_le_bytes());
        }
        o
    }

    /// Pins canonical Goldilocks base/extension arithmetic and Montgomery
    /// batch inversion at values chosen around the Solinas modulus. These are
    /// compact host-side oracles for the first CUDA field kernels.
    #[test]
    fn goldilocks_arithmetic_contract() {
        let canonical = |value: Val| value.as_canonical_u64();
        for (a, b, sum, difference, product) in [
            (
                1_311_768_467_463_790_320,
                1_147_797_409_030_816_545,
                2_459_565_876_494_606_865,
                163_971_058_432_973_775,
                14_965_091_924_900_821_934,
            ),
            (
                18_446_744_069_414_584_319,
                4_294_967_296,
                4_294_967_294,
                18_446_744_065_119_617_023,
                18_446_744_060_824_649_729,
            ),
            (
                4_294_967_295,
                4_294_967_297,
                8_589_934_592,
                18_446_744_069_414_584_319,
                4_294_967_294,
            ),
        ] {
            let a = Val::from_u64(a);
            let b = Val::from_u64(b);
            assert_eq!(canonical(a + b), sum);
            assert_eq!(canonical(a - b), difference);
            assert_eq!(canonical(a * b), product);
        }

        let values = [2, 3, 4_294_967_296, 1_311_768_467_463_790_320].map(Val::from_u64);
        let inverses = batch_multiplicative_inverse(&values);
        assert_eq!(
            inverses.into_iter().map(canonical).collect::<Vec<_>>(),
            vec![
                9_223_372_034_707_292_161,
                12_297_829_379_609_722_881,
                18_446_744_065_119_617_026,
                14_736_413_637_906_284_881,
            ]
        );

        let left = ExtVal::from_basis_coefficients_fn(|i| [Val::from_u8(3), Val::from_u8(5)][i]);
        let right = ExtVal::from_basis_coefficients_fn(|i| [Val::from_u8(11), Val::from_u8(13)][i]);
        let product = left * right;
        assert_eq!(
            product
                .as_basis_coefficients_slice()
                .iter()
                .copied()
                .map(canonical)
                .collect::<Vec<_>>(),
            vec![488, 94]
        );
    }

    /// Pins the Blake3 and Merkle values shared with `Ix/MultiStark/Tests.lean`
    /// (`pcs_hash_test`, `pcs_merkle_test`). A future GPU implementation must
    /// match these byte-for-byte, including field serialization and tree
    /// layout.
    #[test]
    fn blake3_and_merkle_contract() {
        let f = Val::from_u32;
        let fh = SerializingHasher::new(Blake3);
        for (n, expected) in [
            (
                3u32,
                [
                    4163513704854067712,
                    9384471110237386207,
                    13671380075168847140,
                    1533933974187331481,
                ],
            ),
            (
                17,
                [
                    8431665677194841246,
                    4495111673672851816,
                    7709594803249897978,
                    12683511314940902790,
                ],
            ),
            (
                22,
                [
                    14017803411919507972,
                    9236340131056405306,
                    11356520758956579629,
                    2008168271701183309,
                ],
            ),
            (
                20,
                [
                    8822819174011220231,
                    9835070768970864367,
                    9646176123001837413,
                    1210344881395534089,
                ],
            ),
        ] {
            let row: Vec<Val> = (1..=n).map(f).collect();
            assert_eq!(limbs(fh.hash_iter(row)), expected, "leaf width {n}");
        }
        let comp = Blake3CompressionFunction::new(Blake3);
        assert_eq!(
            limbs(comp.compress([dig([1, 2, 3, 4]), dig([5, 6, 7, 8])])),
            [
                16432952784711837466,
                12565756115161032165,
                6915939387221618258,
                11123773279136987111,
            ],
        );

        // Merkle tree: matrices of heights 8/4/2 and widths 2/3/1, opened at index 5.
        let mut m0 = vec![f(0); 16];
        m0[10] = f(11);
        m0[11] = f(12); // row 5 = [11, 12]
        let mut m1 = vec![f(0); 12];
        m1[6] = f(107);
        m1[7] = f(108);
        m1[8] = f(109); // row 2 = [107, 108, 109]
        let mut m2 = vec![f(0); 2];
        m2[1] = f(202); // row 1 = [202]
        let mmcs = new_mmcs(
            0,
            #[cfg(feature = "cuda")]
            0,
        );
        let (commit, pd) = mmcs.commit(vec![
            RowMajorMatrix::new(m0.clone(), 2),
            RowMajorMatrix::new(m1.clone(), 3),
            RowMajorMatrix::new(m2.clone(), 1),
        ]);
        let bo = mmcs.open_batch(5, &pd);
        assert_eq!(
            bo.opened_values,
            vec![
                vec![f(11), f(12)],
                vec![f(107), f(108), f(109)],
                vec![f(202)]
            ]
        );
        assert_eq!(
            bo.opening_proof
                .iter()
                .copied()
                .map(limbs)
                .collect::<Vec<_>>(),
            vec![
                [
                    824163284354560741,
                    10184227291309369989,
                    7314170388788081421,
                    2210258918235055872,
                ],
                [
                    16321412416894375658,
                    13817763133082311448,
                    4555362725758189505,
                    13946835461337436585,
                ],
                [
                    11035117895010660519,
                    10627114985553641692,
                    18209541265052796223,
                    11062544859664569990,
                ],
            ]
        );
        assert_eq!(
            commit.roots(),
            &[[
                45, 230, 248, 40, 61, 21, 136, 65, 180, 102, 50, 238, 76, 222, 102, 39, 123, 114,
                106, 220, 182, 223, 92, 68, 228, 55, 152, 7, 80, 209, 237, 16,
            ]]
        );

        let mmcs = new_mmcs(
            2,
            #[cfg(feature = "cuda")]
            0,
        );
        let (commit, pd) = mmcs.commit(vec![
            RowMajorMatrix::new(m0, 2),
            RowMajorMatrix::new(m1, 3),
            RowMajorMatrix::new(m2, 1),
        ]);
        let bo = mmcs.open_batch(5, &pd);
        assert_eq!(
            commit
                .roots()
                .iter()
                .copied()
                .map(limbs)
                .collect::<Vec<_>>(),
            vec![
                [
                    16321412416894375658,
                    13817763133082311448,
                    4555362725758189505,
                    13946835461337436585,
                ],
                [
                    16321412416894375658,
                    13817763133082311448,
                    4555362725758189505,
                    13946835461337436585,
                ],
                [
                    2755952710066137292,
                    16563663342057344133,
                    5946896676730904047,
                    10390238708790769607,
                ],
                [
                    16321412416894375658,
                    13817763133082311448,
                    4555362725758189505,
                    13946835461337436585,
                ],
            ]
        );
        assert_eq!(
            bo.opening_proof
                .iter()
                .copied()
                .map(limbs)
                .collect::<Vec<_>>(),
            vec![[
                824163284354560741,
                10184227291309369989,
                7314170388788081421,
                2210258918235055872,
            ]]
        );
    }

    /// Pins the Blake3-challenger reference values used by `sample_bits_test`
    /// and `pcs_challenger4_test` in Ix.
    #[test]
    fn blake3_challenger_contract() {
        use p3_challenger::{CanObserve, CanSampleBits, FieldChallenger};
        use p3_field::{BasedVectorSpace, PrimeField64};
        let g = Val::from_u64;
        fn el(e: ExtVal) -> (u64, u64) {
            let s: &[Val] = e.as_basis_coefficients_slice();
            (s[0].as_canonical_u64(), s[1].as_canonical_u64())
        }
        // sample_bits_test: observe 0x0102030405060708, sample_bits(20).
        let mut ch = Challenger::from_hasher(vec![], Blake3);
        ch.observe(g(0x0102030405060708));
        assert_eq!(CanSampleBits::<usize>::sample_bits(&mut ch, 20), 1019203);
        // pcs_challenger4_test: the α_pcs/α_fri/β/index continuation.
        let mut ch = Challenger::from_hasher(vec![], Blake3);
        ch.observe(g(0x0102030405060708));
        ch.observe(g(0x1122334455667788));
        let apcs: ExtVal = ch.sample_algebra_element();
        let afri: ExtVal = ch.sample_algebra_element();
        assert_eq!(el(apcs), (17795849114622667264, 4116843485681689527));
        assert_eq!(el(afri), (11768399386651893439, 10948618071942561750));
        ch.observe(g(0x00000000deadbeef));
        let beta: ExtVal = ch.sample_algebra_element();
        assert_eq!(el(beta), (12096272534537655203, 11431251745744402868));
        ch.observe(g(0x0a0b0c0d01020304));
        ch.observe(g(0x0000000000000002));
        assert_eq!(CanSampleBits::<usize>::sample_bits(&mut ch, 20), 458922);
    }

    #[test]
    fn lookup_admission_avoids_double_count_and_mid_shard_thrash() {
        use std::cell::RefCell;

        const GIB: usize = 1usize << 30;
        const TOTAL: usize = 96 * GIB;
        const STATE: usize = 24 * GIB;
        const OUTPUT: usize = GIB;
        const GRAPH_TEMP: usize = GIB;
        const RESERVE: usize = TOTAL / 64;

        struct MockDevice {
            free: usize,
            has_1x: [bool; 2],
            lde_resident: [bool; 2],
            lde_bytes: [usize; 2],
            state_resident: bool,
            generator_releases: usize,
            lde_evictions: usize,
            pass1_allow_generator_release: Option<bool>,
        }

        let run_mock = |dev: &RefCell<MockDevice>,
                        target: usize,
                        protected: Option<usize>,
                        allow_gen_release: bool|
         -> usize {
            let mut d = dev.borrow_mut();
            if d.pass1_allow_generator_release.is_none() {
                d.pass1_allow_generator_release = Some(allow_gen_release);
            }
            if d.free >= target {
                return d.free;
            }
            // Tier 1: release unprotected 1x traces.
            for idx in 0..2 {
                if d.free >= target {
                    return d.free;
                }
                if protected == Some(idx) || !d.has_1x[idx] {
                    continue;
                }
                d.has_1x[idx] = false;
                d.free += 200 << 20;
            }
            if d.free >= target {
                return d.free;
            }
            // Tier 2: release shared generator cache only if allowed.
            if allow_gen_release && d.state_resident {
                d.state_resident = false;
                d.generator_releases += 1;
                d.free += STATE;
                if d.free >= target {
                    return d.free;
                }
            }
            // Tier 3: evict unprotected LDEs; release generator only if allowed.
            for idx in 0..2 {
                if d.free >= target {
                    return d.free;
                }
                if protected == Some(idx) || !d.lde_resident[idx] {
                    continue;
                }
                d.lde_resident[idx] = false;
                d.lde_evictions += 1;
                d.free += d.lde_bytes[idx];
                if allow_gen_release && d.state_resident {
                    d.state_resident = false;
                    d.generator_releases += 1;
                    d.free += STATE;
                }
            }
            d.free
        };

        // Case 1: Heavy leaf shard regime (22 GiB free, 24 GiB resident generator,
        // 1x traces already released, compiled writer workspace = 0). Must admit
        // immediately without double-counting STATE or releasing the generator.
        let dev = RefCell::new(MockDevice {
            free: 22 * GIB,
            has_1x: [false, false],
            lde_resident: [true, true],
            lde_bytes: [2 * GIB, 2 * GIB],
            state_resident: true,
            generator_releases: 0,
            lde_evictions: 0,
            pass1_allow_generator_release: None,
        });
        let admitted = admit_lookup_job(
            0,
            TOTAL,
            true,
            || true,
            |graph| {
                let d = dev.borrow();
                let regen = crate::witness::generator_regeneration_bytes(
                    d.has_1x[0],
                    d.state_resident,
                    STATE,
                    0,
                );
                let temp = if graph { GRAPH_TEMP + regen } else { 0 };
                (temp, OUTPUT + temp + RESERVE)
            },
            |target, protected, allow| run_mock(&dev, target, protected, allow),
        )
        .expect("heavy leaf job should admit without double-count");
        assert!(admitted.graph_path);
        assert_eq!(admitted.temporary_bytes, GRAPH_TEMP);
        let d = dev.borrow();
        assert_eq!(d.pass1_allow_generator_release, Some(false));
        assert_eq!(d.generator_releases, 0);
        assert_eq!(d.lde_evictions, 0);
        assert!(d.state_resident);
        drop(d);

        // Case 2: Genuine pass-1 pressure where spilling another circuit's LDE
        // restores headroom. Must keep the shared generator resident (both Tier 2
        // and Tier 3 must respect `allow_generator_release == false`).
        let dev = RefCell::new(MockDevice {
            free: 2 * GIB,
            has_1x: [false, false],
            lde_resident: [true, true],
            lde_bytes: [2 * GIB, 2 * GIB],
            state_resident: true,
            generator_releases: 0,
            lde_evictions: 0,
            pass1_allow_generator_release: None,
        });
        let admitted = admit_lookup_job(
            0,
            TOTAL,
            true,
            || true,
            |graph| {
                let d = dev.borrow();
                let regen = crate::witness::generator_regeneration_bytes(
                    d.has_1x[0],
                    d.state_resident,
                    STATE,
                    0,
                );
                let temp = if graph { GRAPH_TEMP + regen } else { 0 };
                (temp, OUTPUT + temp + RESERVE)
            },
            |target, protected, allow| run_mock(&dev, target, protected, allow),
        )
        .expect("spilling another LDE should admit without generator release");
        assert!(admitted.graph_path);
        let d = dev.borrow();
        assert_eq!(d.pass1_allow_generator_release, Some(false));
        assert_eq!(d.generator_releases, 0);
        assert_eq!(d.lde_evictions, 1);
        assert!(d.lde_resident[0]);
        assert!(!d.lde_resident[1]);
        assert!(d.state_resident);
        drop(d);

        // Case 3: Non-graph job (e.g. 0-lookup circuit) must STILL preserve shared
        // generators when later graph jobs remain, and allow release once none remain.
        for remaining_graph in [true, false] {
            let dev = RefCell::new(MockDevice {
                free: GIB,
                has_1x: [false, false],
                lde_resident: [true, true],
                lde_bytes: [2 * GIB, 2 * GIB],
                state_resident: true,
                generator_releases: 0,
                lde_evictions: 0,
                pass1_allow_generator_release: None,
            });
            let admitted = admit_lookup_job(
                0,
                TOTAL,
                remaining_graph,
                || false,
                |_| (0, OUTPUT + RESERVE),
                |target, protected, allow| run_mock(&dev, target, protected, allow),
            )
            .expect("direct lookup job should admit");
            assert!(!admitted.graph_path);
            let d = dev.borrow();
            assert_eq!(d.pass1_allow_generator_release, Some(!remaining_graph));
            if remaining_graph {
                assert_eq!(d.generator_releases, 0);
                assert!(d.state_resident);
                assert_eq!(d.lde_evictions, 1);
            } else {
                assert_eq!(d.generator_releases, 1);
                assert!(!d.state_resident);
                assert_eq!(d.lde_evictions, 0);
            }
        }
    }

    #[test]
    fn lookup_admission_pass2_recomputes_target_across_trace_and_generator_release() {
        use std::cell::RefCell;

        const MIB: usize = 1usize << 20;
        const GIB: usize = 1usize << 30;
        const TOTAL: usize = 96 * GIB;
        const STATE: usize = 3 * GIB;
        const WORKSPACE: usize = 2 * MIB;
        const BASE_TARGET: usize = 1600 * MIB;

        // Tests the 2-step pass-2 cascade:
        // 1. Pass 1 cannot reach BASE_TARGET (1600 MiB) from 1401 MiB.
        // 2. Pass 2 iter 1 frees protected circuit 0's 200 MiB 1x trace ->
        //    1601 MiB >= 1600 MiB, stopping before Tier 2; target increases to
        //    1602 MiB (WORKSPACE) because circuit 0 now regenerates.
        // 3. Pass 2 iter 2 frees STATE (3 GiB) -> 4673 MiB >= 1602 MiB; target
        //    increases to 1602 MiB + 3 GiB = 4674 MiB because state is no longer
        //    resident!
        // 4. Pass 2 iter 3 evicts circuit 0's LDE: admits if that crosses 4674 MiB,
        //    or returns None (never an under-budgeted admission!) if it does not.
        for (lde0_bytes, expect_admitted) in [(32 * MIB, true), (MIB / 2, false)] {
            struct CascadeDevice {
                free: usize,
                has_1x_0: bool,
                state_resident: bool,
                lde0_resident: bool,
                lde0_bytes: usize,
                releases: usize,
            }

            let dev = RefCell::new(CascadeDevice {
                free: 1401 * MIB,
                has_1x_0: true,
                state_resident: true,
                lde0_resident: true,
                lde0_bytes,
                releases: 0,
            });

            let result = admit_lookup_job(
                0,
                TOTAL,
                false,
                || true,
                |graph| {
                    assert!(graph);
                    let d = dev.borrow();
                    let regen = crate::witness::generator_regeneration_bytes(
                        d.has_1x_0,
                        d.state_resident,
                        STATE,
                        WORKSPACE,
                    );
                    (regen, BASE_TARGET + regen)
                },
                |target, protected, allow_gen_release| {
                    let mut d = dev.borrow_mut();
                    if d.free >= target {
                        return d.free;
                    }
                    if protected != Some(0) && d.has_1x_0 {
                        d.has_1x_0 = false;
                        d.free += 200 * MIB;
                        if d.free >= target {
                            return d.free;
                        }
                    }
                    if allow_gen_release && d.state_resident {
                        d.state_resident = false;
                        d.releases += 1;
                        d.free += STATE;
                        if d.free >= target {
                            return d.free;
                        }
                    }
                    if protected != Some(0) && d.lde0_resident {
                        d.lde0_resident = false;
                        d.free += d.lde0_bytes;
                    }
                    d.free
                },
            );

            let d = dev.borrow();
            assert!(!d.has_1x_0);
            assert!(!d.state_resident);
            assert_eq!(d.releases, 1);
            assert!(!d.lde0_resident);
            let final_target = BASE_TARGET + STATE + WORKSPACE;
            if expect_admitted {
                let adm = result.expect("should admit once post-release target fits");
                assert_eq!(adm.target_bytes, final_target);
                assert!(adm.free_bytes >= adm.target_bytes);
            } else {
                assert!(
                    result.is_none(),
                    "must reject under-budgeted admission after generator release"
                );
                assert!(d.free < final_target);
            }
        }
    }
}
