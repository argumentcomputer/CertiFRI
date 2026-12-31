//! Proof-system configuration, parameter limits and backend acceleration hooks.
//! Associated types use the interfaces in [`crate::traits`].

use crate::traits::{ExtensionOf, Field, Pcs, Transcript};

/// The base (trace) field of a configuration's PCS.
pub type Val<SC> = <<SC as ProofConfig>::Pcs as Pcs>::F;

/// Row budgets of a batch under stage-1 pinning
/// ([`ProofConfig::batch_row_budget`]), sums over the pairs (shard, active
/// circuit) of the batch preamble's headers.
///
/// The soundness bound of the pinned batch verifier charges the round of the
/// pinning point `z₀` for the trace heights of the pairs, and the lookup
/// rounds for the lookup messages the traces send. A verifier that rejects
/// batches above these budgets can take the budgets, not the largest
/// supported trace height times the number of shards and circuits, as the
/// sizes those rounds are bounded by (CertiFRI's `Admissible.rowBudgetOk`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchRowBudget {
    /// Bound on `Σ 2^log_degree` over the pairs.
    pub rows: u128,
    /// Bound on `Σ 2^log_degree · num_lookups(circuit)` over the pairs.
    pub lookup_rows: u128,
}

/// The evaluation domain type of a configuration's PCS.
pub type Domain<SC> = <<SC as ProofConfig>::Pcs as Pcs>::Domain;

/// The commitment type of a configuration's PCS.
pub type Com<SC> = <<SC as ProofConfig>::Pcs as Pcs>::Commitment;

/// The opening proof type of a configuration's PCS.
pub type PcsProof<SC> = <<SC as ProofConfig>::Pcs as Pcs>::Proof;

/// The error type of a configuration's PCS.
pub type PcsError<SC> = <<SC as ProofConfig>::Pcs as Pcs>::Error;

/// The prover data type of a configuration's PCS.
pub type PcsData<SC> = <<SC as ProofConfig>::Pcs as Pcs>::ProverData;

/// Result produced by an accelerated lookup-trace constructor.
pub type AcceleratedLookupTraces<SC> = (
    Vec<p3_matrix::dense::RowMajorMatrix<<SC as ProofConfig>::Challenge>>,
    Vec<<SC as ProofConfig>::Challenge>,
);

/// Result produced by an accelerated lookup commitment.
pub type AcceleratedLookupCommitment<SC> =
    (Com<SC>, PcsData<SC>, Vec<<SC as ProofConfig>::Challenge>);

/// One streaming stage-1 trace evaluation item: `(domain, trace_source, retain_1x_for_lookups)`.
pub type MainTraceEvaluation<SC> = (Domain<SC>, crate::witness::TraceSource<Val<SC>>, bool);

/// Result of attempting to commit stage-1 traces while reusing a retained
/// Merkle tree: either the commitment and prover data, or the untouched
/// evaluations returned for fallback commitment.
pub type MainCommitResult<SC> = Result<(Com<SC>, PcsData<SC>), Vec<MainTraceEvaluation<SC>>>;

/// Opaque backend-owned compact representation of a shard's stage-1 Merkle
/// tree (e.g. truncated upper layers in host RAM) retained across a batch
/// barrier under [`crate::batch::Retention::Regenerate`] so round two can
/// rebuild stage-1 LDEs without re-hashing the Merkle tree.
pub struct RetainedStage1Tree {
    #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
    inner: Box<dyn core::any::Any + Send>,
    host_bytes: usize,
}

impl RetainedStage1Tree {
    #[cfg(feature = "cuda")]
    pub(crate) fn new<T: 'static + Send>(value: T) -> Self {
        Self::new_with_bytes(value, 0)
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn new_with_bytes<T: 'static + Send>(value: T, host_bytes: usize) -> Self {
        Self {
            inner: Box::new(value),
            host_bytes,
        }
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn downcast<T: 'static>(self) -> Result<T, Self> {
        let Self { inner, host_bytes } = self;
        match inner.downcast::<T>() {
            Ok(boxed) => Ok(*boxed),
            Err(raw) => Err(Self {
                inner: raw,
                host_bytes,
            }),
        }
    }

    /// Host memory retained by this compact stage-1 Merkle tree, in bytes
    /// (`0` when the backend does not report a byte footprint).
    #[must_use]
    pub const fn host_bytes(&self) -> usize {
        self.host_bytes
    }
}

/// Opaque backend-owned 1× device traces retained across a multi-shard batch
/// barrier so round two can rebuild stage-1 LDEs directly on the accelerator
/// without re-uploading host traces or re-running trace generators.
///
/// Dropping this handle immediately frees all device memory it holds.
pub struct RetainedStage1Traces {
    #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
    inner: Box<dyn core::any::Any + Send>,
    device_bytes: usize,
    count: usize,
}

impl RetainedStage1Traces {
    #[cfg(feature = "cuda")]
    pub(crate) fn new<T: 'static + Send>(value: T, device_bytes: usize, count: usize) -> Self {
        Self {
            inner: Box::new(value),
            device_bytes,
            count,
        }
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn downcast<T: 'static>(self) -> Result<T, Self> {
        let Self {
            inner,
            device_bytes,
            count,
        } = self;
        match inner.downcast::<T>() {
            Ok(boxed) => Ok(*boxed),
            Err(raw) => Err(Self {
                inner: raw,
                device_bytes,
                count,
            }),
        }
    }

    /// Device memory held by these retained 1× traces, in bytes.
    #[must_use]
    pub const fn device_bytes(&self) -> usize {
        self.device_bytes
    }

    /// Number of active matrices carrying a retained 1× device trace.
    #[must_use]
    pub const fn count(&self) -> usize {
        self.count
    }
}

/// Reference to the committed cross-circuit LogUp accumulator boundary mask
/// matrix `U` (matrix `#num_active` inside `stage_2_trace`) for multi-circuit
/// `v6-zk` proofs (`num_active > 1`).
pub struct ZkBoundaryMask<'a, SC: ProofConfig> {
    pub data: &'a PcsData<SC>,
    pub matrix_index: usize,
    pub active_pos: usize,
    pub num_active: usize,
}

impl<SC: ProofConfig> Clone for ZkBoundaryMask<'_, SC> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<SC: ProofConfig> Copy for ZkBoundaryMask<'_, SC> {}

/// One circuit's inputs to an optional fused quotient commitment backend.
/// Keeping this protocol-level description free of CUDA types lets the
/// generic CPU prover remain entirely independent of accelerator support.
pub struct QuotientCommitInput<'a, SC: ProofConfig> {
    pub circuit: &'a crate::system::Circuit<Val<SC>>,
    pub lookup_publics: Vec<Val<SC>>,
    pub trace_domain: Domain<SC>,
    pub quotient_domain: Domain<SC>,
    pub preprocessed: Option<(&'a PcsData<SC>, usize)>,
    pub stage_1: (&'a PcsData<SC>, usize),
    pub stage_2: (&'a PcsData<SC>, usize),
    pub constraint_count: usize,
    pub zk_boundary_mask: Option<ZkBoundaryMask<'a, SC>>,
}

/// One circuit's inputs to an optional fused lookup construction and
/// commitment backend. The committed stage-1 data lets an accelerator reuse
/// the witness already uploaded for the main-trace commitment.
pub struct LookupCommitInput<'a, SC: ProofConfig> {
    pub circuit: &'a crate::system::Circuit<Val<SC>>,
    pub lookup_values: &'a crate::lookup::LookupValues<Val<SC>>,
    pub preprocessed: Option<(&'a PcsData<SC>, usize)>,
    pub stage_1: (&'a PcsData<SC>, usize),
}

/// The borrowed evaluations view of a configuration's PCS.
pub type EvaluationsOnDomain<'a, SC> = <<SC as ProofConfig>::Pcs as Pcs>::Evaluations<'a>;

/// Packed (SIMD) representation of the base field.
pub type PackedVal<SC> = <Val<SC> as Field>::Packing;

/// Packed (SIMD) representation of the challenge field.
pub type PackedChallenge<SC> = <<SC as ProofConfig>::Challenge as ExtensionOf<Val<SC>>>::ExtPacking;

/// Protocol wire & cryptographic specification version.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ProtocolVersion {
    /// Legacy `v5` protocol: unkeyed BLAKE3, Horner FRI batching, shape-only
    /// transcript binding.
    V5,
    /// Hardened `v6` protocol: BLAKE3 `derive_key` domain separation across
    /// Merkle leaves / compressions / single-vs-batch transcripts / VK digest,
    /// canonical VK & constraint-graph digest plus extension degree/modulus
    /// bound in the transcript, and configurable multilinear tensor FRI batching.
    V6,
    /// Zero-knowledge `v6-zk` protocol: 2× interleaved odd-coset hiding PCS
    /// with zero-storage BLAKE3-CTR leaf salting (`multi-stark/v6-zk/*`),
    /// `W_R >= 4` base-field randomizer polynomial merged into quotient
    /// commitment, telescoping half-stride quotient blinding, minimum trace
    /// height floor, and boundary-mask blinding of `intermediate_accumulators`
    /// when multiple circuits are active.
    V6Zk,
    /// Post-quantum `v7` protocol (128-bit QROM-Q1): Goldilocks quintic
    /// extension `Fp^5 = Fp[X]/(X^5 - 3)` (`320` bits), RFC 7693 `BLAKE2b-512`
    /// (`512`-bit state, 64-byte `[u64; 8]` digests, 16-byte `personal` domain
    /// separation), fixed-state chained-absorb / counter-mode-squeeze
    /// Fiat-Shamir transcript, multilinear tensor FRI batching, and Stage-1
    /// out-of-domain pinning (`z_0`).
    V7,
    /// Zero-knowledge post-quantum `v7-zk` protocol: Protocol `v7` with
    /// 2× interleaved odd-coset hiding PCS, 256-bit `BLAKE2b-512` leaf salting,
    /// and `W_R >= 8` base-field randomizer polynomial.
    V7Zk,
}

/// Transcript mode separating standalone single-proof transcripts from
/// multi-shard batch transcripts.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum TranscriptMode {
    /// Standalone single proof (`prove` / `verify`).
    Single,
    /// Multi-shard batch proof (`batch_challenger` / `prove_batch_shard` / `verify_batch`).
    Batch,
}

pub trait ProofConfig {
    /// The PCS used to commit to trace polynomials.
    type Pcs: Pcs<F: Field, Challenge = Self::Challenge, Challenger = Self::Challenger>;

    /// The field from which random challenges are drawn. Its size bounds the
    /// Schwartz-Zippel terms of the soundness error, so it must be large
    /// enough for the target security level (see the soundness argument in
    /// the verifier module docs).
    type Challenge: ExtensionOf<Val<Self>>;

    /// The Fiat-Shamir challenger.
    type Challenger: Transcript<F = Val<Self>, Challenge = Self::Challenge, Commitment = Com<Self>>;

    /// Returns a reference to the PCS.
    fn pcs(&self) -> &Self::Pcs;

    /// Protocol specification version governing transcript & hash domain
    /// separation. Required: under [`ProtocolVersion::V5`] the transcript does
    /// not bind the constraint graphs (`vk_digest`), so a configuration must
    /// choose it explicitly.
    fn protocol_version(&self) -> ProtocolVersion;

    /// Returns `true` when zero-knowledge mode (`ProtocolVersion::V6Zk` or
    /// `ProtocolVersion::V7Zk`) is enabled. Non-ZK configurations return `false`
    /// with zero runtime overhead.
    fn is_zk(&self) -> bool {
        matches!(
            self.protocol_version(),
            ProtocolVersion::V6Zk | ProtocolVersion::V7Zk
        )
    }

    /// Minimum admissible `log2(trace_height)` for active circuits (`0` in
    /// non-ZK modes; enforces `N >= next_pow2(2Q + 2D)` in `v6-zk`).
    fn min_log_degree(&self) -> usize {
        0
    }

    /// Base-field column width `W_R` of the randomizer polynomial `R(X)`
    /// merged into `quotient_chunks` (`0` in non-ZK modes; `>= 4` in `v6-zk`).
    fn zk_randomizer_width(&self) -> usize {
        0
    }

    /// Samples `count` uniformly random base-field elements from a CSPRNG for
    /// `v6-zk` blinding (e.g. cross-circuit accumulator boundary masking).
    fn sample_zk_base_randomness(&self, _count: usize) -> Vec<Val<Self>> {
        unimplemented!("ProofConfig does not support v6-zk CSPRNG sampling")
    }

    /// Commits ZK blinded quotient polynomials (`2 * q_zk` telescoping slices
    /// per active circuit) together with the `W_R`-column randomizer `R(X)` in
    /// one hiding MMCS round.
    fn commit_quotient_zk(
        &self,
        _quotients: Vec<(
            Domain<Self>,
            p3_matrix::dense::RowMajorMatrix<Val<Self>>,
            usize,
        )>,
    ) -> (Com<Self>, PcsData<Self>)
    where
        Self: Sized,
    {
        unimplemented!("ProofConfig does not support v6-zk quotient commitment")
    }

    /// Returns a fresh challenger.
    ///
    /// # Transcript contract
    /// Implementations must seed the challenger with a domain-separation tag
    /// and a digest of all protocol parameters (PCS configuration, security
    /// parameters), so that transcripts produced under different parameters
    /// never collide. The circuit shape is bound separately via
    /// `System::observe_shape`.
    fn initialise_challenger(&self) -> Self::Challenger;

    /// Returns a fresh challenger domain-separated for `mode` (single proof
    /// vs batch proof). Legacy `v5` configurations return
    /// [`Self::initialise_challenger`] (no separation); `v6` configurations use
    /// distinct BLAKE3 `derive_key` contexts for `Single` and `Batch`.
    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger;

    /// Largest log2 length of a committed polynomial.
    fn max_log_degree(&self) -> usize;

    /// Omit next-row openings of main/fixed matrices when no graph node reads
    /// them. Configurations enabling this must bind it in their transcript tag.
    fn omit_unused_next_row_openings(&self) -> bool {
        false
    }

    /// Permit empty opening lists for inactive fixed matrices. The PCS must
    /// authenticate matrix boundaries without opening their values. Bind this
    /// choice in the transcript; row-batched Merkle commitments cannot use it.
    fn omit_inactive_preprocessed_openings(&self) -> bool {
        false
    }

    /// Pin the stage-1 columns of a batch before its lookup challenges (see
    /// [`crate::batch`], "Stage-1 pinning"). A batch transcript then draws a
    /// shared out-of-domain point `z₀` after the preamble, absorbs the
    /// claimed values of every active circuit's fixed and main columns at
    /// `z₀`, and only then draws `β` and `γ`; every shard's opening proof
    /// also opens those columns at `z₀`. Configurations enabling this must
    /// bind it in their challenger seed, so that a proof made under one
    /// setting never verifies under the other. Single proofs are unaffected.
    fn stage_1_pinning(&self) -> bool {
        false
    }

    /// Row budgets the batch verifier enforces on the preamble's headers under
    /// stage-1 pinning, before any challenge is drawn. `None` admits every
    /// batch. A verifier-side limit only: the prover, the transcript and the
    /// proof bytes do not depend on it.
    fn batch_row_budget(&self) -> Option<BatchRowBudget> {
        None
    }

    /// Largest log2 domain for computing the unsliced quotient.
    fn max_log_quotient_domain(&self) -> usize {
        self.max_log_degree()
    }

    /// The largest quotient degree — as a multiple of the trace degree —
    /// that the PCS can serve trace evaluations for.
    ///
    /// The prover evaluates the constraints on a domain `quotient_degree`
    /// times larger than the trace domain, obtained from the PCS via
    /// `get_evaluations_on_domain`. For a FRI-based PCS this only works up
    /// to the blowup factor: the committed low-degree extension has
    /// `2^log_blowup · N` evaluations, and asking for a larger domain
    /// produces invalid proofs. Since the quotient degree is
    /// `next_power_of_two(max_constraint_degree - 1)`, this bounds the
    /// constraint degree: `2^log_blowup + 1` (degree 3 at `log_blowup = 1`).
    ///
    /// [`System::new`](crate::system::System::new) rejects circuits whose
    /// constraint degree requires a larger quotient degree.
    fn max_quotient_degree(&self) -> usize;

    /// Log2 of the blowup the PCS applies when committing: a degree-`N`
    /// trace is stored as a low-degree extension with `2^log_blowup · N`
    /// evaluations.
    ///
    /// This must be the blowup `Pcs::commit` ACTUALLY applies, not a bound:
    /// the prover uses it to rebuild committed LDEs directly from
    /// polynomial coefficients (see `lde_from_coefficients` in the prover
    /// module), and a mismatch produces commitments to the wrong
    /// evaluations.
    fn log_blowup(&self) -> usize;

    /// Validate that `commit` has the exact expected structure (e.g. exact
    /// Merkle cap root count) for a commitment whose tallest committed LDE has
    /// height `2^max_log_lde_height`.
    ///
    /// Called by the verifier before observing any commitment into the
    /// Fiat-Shamir transcript so variable-length caps cannot collide with
    /// subsequent transcript fields or enable free challenge grinding.
    /// Required: only a configuration whose commitments have a fixed size may
    /// return `true` unconditionally.
    fn validate_commitment_cap(&self, commit: &Com<Self>, max_log_lde_height: usize) -> bool;

    /// The stage-one trace at `index` of `data`, rebuilt on its trace domain
    /// of size `degree` from the committed low-degree extension. Host prover
    /// paths use it to derive the lookup values a shape-only witness
    /// ([`crate::lookup::LookupValues::shape_only`]) omits. `None` means the
    /// configuration cannot rebuild traces, so it cannot prove shape-only
    /// witnesses on the host.
    fn committed_trace(
        &self,
        _data: &PcsData<Self>,
        _index: usize,
        _degree: usize,
    ) -> Option<p3_matrix::dense::RowMajorMatrix<Val<Self>>>
    where
        Self: Sized,
    {
        None
    }
    /// Commit deterministic main-trace sources.
    fn commit_main(
        &self,
        evaluations: Vec<(Domain<Self>, crate::witness::TraceSource<Val<Self>>)>,
    ) -> (Com<Self>, PcsData<Self>)
    where
        Self: Sized,
    {
        self.pcs().commit(
            evaluations
                .into_iter()
                .map(|(domain, trace)| (domain, trace.materialize()))
                .collect(),
        )
    }

    /// Commit preprocessed evaluation matrices from a streaming iterator.
    ///
    /// Each item is `(domain, matrix, retain_1x_for_lookups)`, where
    /// `retain_1x_for_lookups` is `true` when the system does not retain
    /// `circuit.preprocessed` in RAM and the circuit's lookup expressions read
    /// preprocessed columns.
    ///
    /// Backends that spill LDEs to disk can process one matrix at a time so
    /// all preprocessed matrices never coexist in RAM simultaneously. Returns
    /// `None` if the iterator yields no matrices.
    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                Domain<Self>,
                p3_matrix::dense::RowMajorMatrix<Val<Self>>,
                bool,
            ),
        >,
    ) -> Option<(Com<Self>, PcsData<Self>)>
    where
        Self: Sized,
    {
        let evals: Vec<_> = evaluations
            .map(|(domain, matrix, _retain_1x)| (domain, matrix))
            .collect();
        if evals.is_empty() {
            None
        } else {
            Some(self.pcs().commit(evals))
        }
    }

    /// [`Self::commit_preprocessed`] over matrices that may be shared, for
    /// instance with the circuits that keep them or between identical
    /// circuits. Backends that can commit without owning each matrix keep
    /// the shared copies instead of taking their own.
    fn commit_preprocessed_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                Domain<Self>,
                std::sync::Arc<p3_matrix::dense::RowMajorMatrix<Val<Self>>>,
                bool,
            ),
        >,
    ) -> Option<(Com<Self>, PcsData<Self>)>
    where
        Self: Sized,
    {
        self.commit_preprocessed(&mut evaluations.map(|(domain, matrix, retain_1x)| {
            (domain, std::sync::Arc::unwrap_or_clone(matrix), retain_1x)
        }))
    }

    /// Commitment-only variant of [`Self::commit_preprocessed_shared`] for
    /// verifier-only / verifying-key setup (`keep_prover_key = false`).
    ///
    /// Backends that can stream coset evaluations (e.g. CPU Protocol `v7`
    /// `GoldilocksV7Config`) override this to compute the exact bit-for-bit
    /// identical Merkle cap without materializing full blowup LDEs or cloning
    /// shared `Arc` matrices.
    fn commit_preprocessed_root_only_shared(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (
                Domain<Self>,
                std::sync::Arc<p3_matrix::dense::RowMajorMatrix<Val<Self>>>,
                bool,
            ),
        >,
    ) -> Option<Com<Self>>
    where
        Self: Sized,
    {
        self.commit_preprocessed_shared(evaluations)
            .map(|(commit, _data)| commit)
    }

    /// Commit deterministic main-trace sources from a streaming iterator.
    ///
    /// Each item is `(domain, trace_source, retain_1x_for_lookups)`, where
    /// `retain_1x_for_lookups` is `true` when the circuit's lookup witness is
    /// unmaterialized (`shape_only`) and the circuit has at least one lookup.
    ///
    /// Returns `None` if the iterator yields no active traces.
    fn commit_main_streaming(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (Domain<Self>, crate::witness::TraceSource<Val<Self>>, bool),
        >,
    ) -> Option<(Com<Self>, PcsData<Self>)>
    where
        Self: Sized,
    {
        let evals: Vec<_> = evaluations
            .map(|(domain, trace, _retain_1x)| (domain, trace))
            .collect();
        if evals.is_empty() {
            None
        } else {
            Some(self.commit_main(evals))
        }
    }

    /// Header-only variant of [`Self::commit_main_streaming`] called during
    /// Round-1 batch preamble construction when the resulting [`PcsData`] will
    /// be dropped immediately after extracting the commitment (and optional
    /// compact Merkle tree / 1× traces), allowing GPU backends to commit with a
    /// higher transient VRAM budget without reserving headroom for Stage-2/Q/FRI.
    fn commit_main_streaming_header_only(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (Domain<Self>, crate::witness::TraceSource<Val<Self>>, bool),
        >,
    ) -> Option<(Com<Self>, PcsData<Self>)>
    where
        Self: Sized,
    {
        self.commit_main_streaming(evaluations)
    }

    /// Extracts a compact representation of `data`'s stage-1 Merkle tree to
    /// retain across a multi-shard batch barrier under
    /// [`crate::batch::Retention::Regenerate`]. Returns `None` by default.
    fn extract_stage_1_tree(&self, _data: &PcsData<Self>) -> Option<RetainedStage1Tree>
    where
        Self: Sized,
    {
        None
    }

    /// Commits stage-1 traces in round two while reusing `retained_tree` from
    /// round one to skip full Merkle hashing after a fast consistency check.
    ///
    /// Implementations that do not support tree reuse (or whose pre-checks
    /// disagree with `retained_tree`) return `Err(evaluations)` so the prover
    /// falls back cleanly to [`Self::commit_main_streaming`].
    fn commit_main_with_retained_tree(
        &self,
        evaluations: Vec<MainTraceEvaluation<Self>>,
        _retained_tree: RetainedStage1Tree,
    ) -> MainCommitResult<Self>
    where
        Self: Sized,
    {
        Err(evaluations)
    }

    /// Detaches retained 1× device traces from a Round-1 stage-1 commitment
    /// before its 4× LDEs and Merkle tree are dropped. Returns `None` by
    /// default on non-CUDA backends or when no eligible 1× traces are resident.
    fn take_stage_1_device_traces(
        &self,
        _data: &mut PcsData<Self>,
        _keep_all: bool,
        _keep_host: bool,
    ) -> Option<RetainedStage1Traces>
    where
        Self: Sized,
    {
        None
    }

    /// Moves any retained host-side 1× matrices out of `data` (in active matrix
    /// order) so callers can reuse them in Round 2 without re-populating them.
    fn take_stage_1_host_traces(
        &self,
        _data: &mut PcsData<Self>,
    ) -> Vec<Option<p3_matrix::dense::RowMajorMatrix<Val<Self>>>>
    where
        Self: Sized,
    {
        Vec::new()
    }

    /// Commits stage-1 traces in Round 2 while reusing a compact Merkle tree
    /// and/or 1× device traces retained from Round 1.
    fn commit_main_with_retained(
        &self,
        evaluations: Vec<MainTraceEvaluation<Self>>,
        retained_tree: Option<RetainedStage1Tree>,
        _retained_traces: Option<RetainedStage1Traces>,
    ) -> MainCommitResult<Self>
    where
        Self: Sized,
    {
        if let Some(tree) = retained_tree {
            self.commit_main_with_retained_tree(evaluations, tree)
        } else {
            Err(evaluations)
        }
    }

    /// Current free accelerator memory in bytes, if backed by a GPU.
    fn device_memory_free_bytes(&self) -> Option<usize>
    where
        Self: Sized,
    {
        None
    }

    /// Whether [`Self::canonicalize_proof`] performs a non-trivial mutation
    /// before serialization. Configurations with a no-op `canonicalize_proof`
    /// may override this to `false` so [`crate::batch::BatchProof::to_bytes`]
    /// avoids deep-cloning the entire batch proof before encoding.
    const NEEDS_CANONICALIZATION: bool = true;

    /// Normalize any backend-dependent field representatives before proof
    /// serialization. Most fields have canonical in-memory representations;
    /// configurations whose field permits lazy reduction can override this.
    fn canonicalize_proof(_proof: &mut crate::prover::Proof<Self>)
    where
        Self: Sized,
    {
    }

    /// Optional device-resident quotient evaluator. Implementations return
    /// `None` to use the portable host evaluator. Keeping this hook on the
    /// configuration preserves a CUDA-free PCS and prover for every other
    /// field/backend.
    #[allow(clippy::too_many_arguments)]
    fn accelerated_quotient_values(
        &self,
        _circuit: &crate::system::Circuit<Val<Self>>,
        _lookup_publics: &[Val<Self>],
        _trace_domain: Domain<Self>,
        _quotient_domain: Domain<Self>,
        _preprocessed: Option<(&PcsData<Self>, usize)>,
        _stage_1: (&PcsData<Self>, usize),
        _stage_2: (&PcsData<Self>, usize),
        _alpha: Self::Challenge,
        _constraint_count: usize,
    ) -> Option<Vec<Self::Challenge>>
    where
        Self: Sized,
    {
        None
    }

    /// Optional fused quotient evaluation, coefficient slicing, LDE and PCS
    /// commitment. Implementations returning `None` use the portable path.
    /// The result must commit to exactly the matrices produced by
    /// `shifted_quotient_slices` followed by
    /// `lde_from_shifted_coefficients`.
    fn accelerated_quotient_commit(
        &self,
        _inputs: &[QuotientCommitInput<'_, Self>],
        _alpha: Self::Challenge,
    ) -> Option<(Com<Self>, PcsData<Self>)>
    where
        Self: Sized,
    {
        None
    }

    /// Optional accelerator for the logUp message inversion and accumulator
    /// scan. The returned matrices retain the protocol's extension-valued
    /// row-major layout; the generic prover remains the reference fallback.
    fn accelerated_lookup_traces(
        &self,
        _circuits: &[crate::lookup::LookupValues<Val<Self>>],
        _group_sizes: &[usize],
        _lookup_challenge: Self::Challenge,
        _fingerprint_challenge: Self::Challenge,
        _accumulator: Self::Challenge,
    ) -> Option<AcceleratedLookupTraces<Self>>
    where
        Self: Sized,
    {
        None
    }

    /// The opening of [`Pcs::open`], when the caller already holds some of
    /// the opened values (`known`, see [`crate::traits::KnownOpenings`]).
    /// The opened values and the proof are those of [`Pcs::open`] provided
    /// every known row is the evaluation it stands for; a backend may use
    /// the known rows instead of evaluating them. The default evaluates
    /// everything.
    fn open_with_known(
        &self,
        rounds: crate::traits::OpeningRounds<'_, PcsData<Self>, Self::Challenge>,
        known: &crate::traits::KnownOpenings<Self::Challenge>,
        challenger: &mut Self::Challenger,
    ) -> (crate::traits::OpenedValues<Self::Challenge>, PcsProof<Self>)
    where
        Self: Sized,
    {
        let _ = known;
        self.pcs().open(rounds, challenger)
    }

    /// Optional device-resident barycentric evaluation of committed stage-1
    /// LDEs at the pinning point `point`, avoiding full host LDE downloads
    /// under [`Self::stage_1_pinning`]. Implementations return `None` to fall
    /// back to portable host evaluation.
    fn accelerated_stage_1_pins(
        &self,
        _stage_1_data: &PcsData<Self>,
        _log_degrees: &[usize],
        _fixed: &[Option<Vec<Self::Challenge>>],
        _point: Self::Challenge,
    ) -> Option<crate::pinning::ShardPins<Self::Challenge>>
    where
        Self: Sized,
    {
        None
    }

    /// Optional device-resident barycentric evaluation of generated stage-1
    /// witness traces at the pinning point `point`. Implementations return
    /// `None` to fall back to portable host evaluation.
    fn accelerated_witness_pins(
        &self,
        _traces: &[crate::witness::TraceSource<Val<Self>>],
        _shifts: &[Val<Self>],
        _fixed: &[Option<Vec<Self::Challenge>>],
        _point: Self::Challenge,
    ) -> Option<crate::pinning::ShardPins<Self::Challenge>>
    where
        Self: Sized,
    {
        None
    }

    /// Optional fused lookup construction, LDE and commitment. This avoids
    /// forcing accelerator-native trace storage through host matrices merely
    /// to satisfy the portable `Pcs::commit` interface.
    fn accelerated_lookup_commit(
        &self,
        _inputs: &[LookupCommitInput<'_, Self>],
        _lookup_challenge: Self::Challenge,
        _fingerprint_challenge: Self::Challenge,
        _accumulator: Self::Challenge,
    ) -> Option<AcceleratedLookupCommitment<Self>>
    where
        Self: Sized,
    {
        None
    }
}

// Compatibility name for existing configurations.
pub use ProofConfig as StarkGenericConfig;
