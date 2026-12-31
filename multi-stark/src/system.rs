//! Multi-circuit STARK system.
//!
//! Circuits are compiled constraint data ([`crate::graph::ConstraintGraph`]) rather
//! than AIRs, so there is no `A` type parameter. `System::new` derives each
//! circuit's stage-2 and public-input layout from its lookups and the
//! challenge field's extension degree, and compiles the user constraints
//! plus the lookup-expression prefix. The logUp constraints are NOT
//! compiled: prover and verifier evaluate them directly
//! ([`crate::lookup::logup_constraint_values`]), folding their values after
//! the user roots.

use crate::traits::{ExtensionModulus, ExtensionOf, Field};
use p3_matrix::{Matrix, dense::RowMajorMatrix};
use p3_maybe_rayon::prelude::*;

use crate::config::{Com, PcsData, ProofConfig, ProtocolVersion, Val};
use crate::lookup::LookupValues;

use crate::eval::VarValues;
use crate::expr::{CircuitSpec, Expr, ExtExpr, RowOffset, Source};
use crate::graph::{ConstraintGraph, ExtensionParams, Node, compile};
use crate::lookup::{Lookup, logup_constraint_count, logup_max_degree, num_publics, stage2_width};
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::traits::{Pcs, Transcript};

/// User-facing definition of one circuit: main-trace width, optional
/// preprocessed trace, base and extension constraints, and lookups. The
/// stage-2 width and public-input count are derived (from the lookups and
/// the challenge field's extension degree), not supplied here.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(bound = "")]
pub struct CircuitInputs<F: Field> {
    pub main_width: usize,
    pub preprocessed: Option<RowMajorMatrix<F>>,
    pub constraints: Vec<Expr<F>>,
    pub ext_constraints: Vec<ExtExpr<F>>,
    /// Lookup multiplicities and arguments are evaluated on the trace rows
    /// when the lookup witness is built, so they may read only the
    /// preprocessed and main traces: stage-2 columns and public values (the
    /// lookup challenges and accumulators, which do not exist yet) are
    /// rejected at compile time.
    ///
    /// The built-in row selectors (`IsFirstRow`, `IsLastRow`,
    /// `IsTransition`) are rejected too, anywhere in a multiplicity or an
    /// argument ([`CompileError::SelectorInLookup`]). They are not 0/1
    /// indicators: on a trace of `n` rows with generator `g`, the
    /// constraints see `IsFirstRow = n` on the first row, `IsLastRow = n·g`
    /// on the last row and `IsTransition = g^r − g⁻¹` on row `r`, so their
    /// values depend on the trace height. That is harmless when a selector
    /// gates an ordinary constraint, where only the rows on which it is zero
    /// matter, but a lookup would take those values as multiplicities or
    /// message entries. Read a 0/1 column instead: a column of the
    /// preprocessed trace, or a main-trace column `s` pinned to the
    /// first-row indicator by the constraints `IsFirstRow * (s − 1) = 0` and
    /// `IsTransition * s_next = 0`.
    ///
    /// [`CompileError::SelectorInLookup`]: crate::graph::CompileError::SelectorInLookup
    pub lookups: Vec<Lookup<Expr<F>>>,
    /// How many logUp messages share one chained-accumulator step (and one
    /// committed accumulator column): stage-2 width becomes `⌈L/k⌉·D` at
    /// the cost of raising the logUp constraint degree to roughly
    /// `k·deg(args) + 1`. Circuit-local because the degree budget depends
    /// on each circuit's message degrees; `1` (the default) is the
    /// ungrouped chained argument. Bounded by
    /// [`crate::lookup::MAX_LOOKUP_GROUP`].
    pub lookup_group_size: usize,
}

impl<F: Field> Default for CircuitInputs<F> {
    fn default() -> Self {
        Self {
            main_width: 0,
            preprocessed: None,
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        }
    }
}

impl<F: Field> CircuitInputs<F> {
    /// Compile constraints for inspection without committing preprocessing.
    /// Lookup constraints remain implicit and are evaluated by the protocol.
    pub fn compile_graph(
        &self,
        params: &ExtensionParams<F>,
    ) -> Result<ConstraintGraph<F>, crate::graph::CompileError> {
        assert!((1..=crate::lookup::MAX_LOOKUP_GROUP).contains(&self.lookup_group_size));
        compile(
            &CircuitSpec {
                main_width: self.main_width,
                preprocessed_width: self.preprocessed.as_ref().map_or(0, |m| m.width()),
                stage2_width: stage2_width(
                    self.lookups.len(),
                    self.lookup_group_size,
                    params.degree,
                ),
                num_publics: num_publics(params.degree),
                constraints: self.constraints.clone(),
                ext_constraints: self.ext_constraints.clone(),
                lookups: self.lookups.clone(),
            },
            params,
        )
    }
}

mod opt_arc_matrix_serde {
    use super::Field;
    use p3_matrix::dense::RowMajorMatrix;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::sync::Arc;

    pub(super) fn serialize<S, F>(
        value: &Option<Arc<RowMajorMatrix<F>>>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        F: Field,
    {
        value.as_deref().serialize(serializer)
    }

    pub(super) fn deserialize<'de, D, F>(
        deserializer: D,
    ) -> Result<Option<Arc<RowMajorMatrix<F>>>, D::Error>
    where
        D: Deserializer<'de>,
        F: Field,
    {
        Option::<RowMajorMatrix<F>>::deserialize(deserializer).map(|opt| opt.map(Arc::new))
    }
}

/// Whether two matrices have the same dimensions and values. Sharing is
/// keyed by content digest; this confirms a digest match before two tables
/// are treated as one.
fn same_matrix_values<F: Field>(a: &RowMajorMatrix<F>, b: &RowMajorMatrix<F>) -> bool {
    a.width == b.width && a.values == b.values
}

/// Deduplicates identical large preprocessed matrices into a single `Arc` so
/// multi-shard tiled systems sharing one fixed table pay `1×` host RAM instead
/// of `S×`.
pub(crate) fn share_preprocessed_matrix<F: Field>(
    seen: &mut Vec<(std::sync::Arc<RowMajorMatrix<F>>, [u8; 32])>,
    mat: RowMajorMatrix<F>,
) -> std::sync::Arc<RowMajorMatrix<F>> {
    const MIN_SHARE_ELEMS: usize = 1 << 14;
    if mat.values.len() >= MIN_SHARE_ELEMS {
        let digest = matrix_content_digest(&mat);
        for (prev, prev_digest) in seen.iter() {
            if *prev_digest == digest && same_matrix_values(prev, &mat) {
                return std::sync::Arc::clone(prev);
            }
        }
        let arc = std::sync::Arc::new(mat);
        seen.push((std::sync::Arc::clone(&arc), digest));
        arc
    } else {
        std::sync::Arc::new(mat)
    }
}

/// [`share_preprocessed_matrix`] for a matrix already shared: the same
/// allocation is recognized without hashing it again.
fn share_preprocessed_arc<F: Field>(
    seen: &mut Vec<(std::sync::Arc<RowMajorMatrix<F>>, [u8; 32])>,
    mat: std::sync::Arc<RowMajorMatrix<F>>,
) -> std::sync::Arc<RowMajorMatrix<F>> {
    const MIN_SHARE_ELEMS: usize = 1 << 14;
    if let Some((prev, _)) = seen
        .iter()
        .find(|(prev, _)| std::sync::Arc::ptr_eq(prev, &mat))
    {
        return std::sync::Arc::clone(prev);
    }
    if mat.values.len() < MIN_SHARE_ELEMS {
        return mat;
    }
    let digest = matrix_content_digest(&mat);
    for (prev, prev_digest) in seen.iter() {
        if *prev_digest == digest
            && (std::sync::Arc::ptr_eq(prev, &mat) || same_matrix_values(prev, &mat))
        {
            return std::sync::Arc::clone(prev);
        }
    }
    seen.push((std::sync::Arc::clone(&mat), digest));
    mat
}

/// A circuit's inputs whose fixed table may be shared with other circuits
/// or with the caller, passed to [`System::new_shared`] without a copy.
pub struct SharedCircuitInputs<F: Field> {
    /// The circuit; its `preprocessed` must be `None` when `preprocessed`
    /// below is set.
    pub inputs: CircuitInputs<F>,
    pub preprocessed: Option<std::sync::Arc<RowMajorMatrix<F>>>,
}

impl<F: Field> From<CircuitInputs<F>> for SharedCircuitInputs<F> {
    fn from(inputs: CircuitInputs<F>) -> Self {
        Self {
            inputs,
            preprocessed: None,
        }
    }
}

/// Feeds `Hash` input to a BLAKE3 hasher. Field elements hash as a few bytes
/// each, so input is buffered and passed to BLAKE3 in large slices, where it
/// runs at full SIMD width; the digest does not depend on the buffering.
struct DigestWriter {
    hasher: blake3::Hasher,
    buffer: Vec<u8>,
}

impl DigestWriter {
    const BUFFER_BYTES: usize = 1 << 16;

    fn new() -> Self {
        Self {
            hasher: blake3::Hasher::new(),
            buffer: Vec::with_capacity(Self::BUFFER_BYTES),
        }
    }

    fn finalize(mut self) -> [u8; 32] {
        self.hasher.update(&self.buffer);
        *self.hasher.finalize().as_bytes()
    }
}

/// Writes the bytes `Goldilocks`'s `Hash` would, one canonical `u64` per
/// element in native byte order, without a call per element.
fn write_goldilocks_canonical(writer: &mut DigestWriter, values: &[p3_goldilocks::Goldilocks]) {
    use p3_field::PrimeField64;
    let mut words = [0u64; 2048];
    for block in values.chunks(words.len()) {
        for (word, value) in words.iter_mut().zip(block) {
            *word = value.as_canonical_u64();
        }
        let words = &words[..block.len()];
        // SAFETY: `u64` has no padding, so its words are plain bytes.
        let bytes =
            unsafe { core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), size_of_val(words)) };
        core::hash::Hasher::write(writer, bytes);
    }
}

impl core::hash::Hasher for DigestWriter {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        if self.buffer.len() + bytes.len() > Self::BUFFER_BYTES {
            self.hasher.update(&self.buffer);
            self.buffer.clear();
        }
        if bytes.len() >= Self::BUFFER_BYTES {
            self.hasher.update(bytes);
        } else {
            self.buffer.extend_from_slice(bytes);
        }
    }
}

/// A BLAKE3 digest of a matrix's dimensions and values, hashed in parallel
/// chunks: equal digests identify equal matrices.
pub(crate) fn matrix_content_digest<F: Field>(matrix: &RowMajorMatrix<F>) -> [u8; 32] {
    const CHUNK_ELEMS: usize = 1 << 16;
    let chunk_digests: Vec<[u8; 32]> = matrix
        .values
        .par_chunks(CHUNK_ELEMS)
        .map(|chunk| {
            let mut writer = DigestWriter::new();
            if core::any::TypeId::of::<F>() == core::any::TypeId::of::<p3_goldilocks::Goldilocks>()
            {
                // SAFETY: `F` is `Goldilocks`, checked above.
                let chunk: &[p3_goldilocks::Goldilocks] =
                    unsafe { core::slice::from_raw_parts(chunk.as_ptr().cast(), chunk.len()) };
                write_goldilocks_canonical(&mut writer, chunk);
            } else {
                core::hash::Hash::hash_slice(chunk, &mut writer);
            }
            writer.finalize()
        })
        .collect();
    let mut hasher = blake3::Hasher::new();
    hasher.update(&(matrix.height() as u64).to_le_bytes());
    hasher.update(&(matrix.width() as u64).to_le_bytes());
    for digest in &chunk_digests {
        hasher.update(digest);
    }
    *hasher.finalize().as_bytes()
}

/// A compiled circuit within the system, with the metadata the prover and
/// verifier need. The preprocessed trace is retained for witness-time
/// lookup evaluation (it is also committed at setup).
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(bound = "")]
pub struct Circuit<F: Field> {
    pub graph: ConstraintGraph<F>,
    pub main_width: usize,
    #[serde(with = "opt_arc_matrix_serde")]
    pub preprocessed: Option<std::sync::Arc<RowMajorMatrix<F>>>,
    pub preprocessed_width: usize,
    pub preprocessed_height: usize,
    pub num_lookups: usize,
    /// Stage-2 trace width in flattened base columns: `(1 + num_lookups)·D`.
    pub stage_2_width: usize,
    /// Public-input width in base coordinates: `4·D`.
    pub num_publics: usize,
    /// Lookup group size (see [`CircuitInputs::lookup_group_size`]).
    pub lookup_group_size: usize,
    /// Total constraint count folded with α: the graph's user-constraint
    /// roots plus the directly-evaluated logUp values, `⌈L/k⌉·D`.
    pub constraint_count: usize,
    /// Maximum degree multiple over user constraints AND the logUp
    /// constraints (the latter computed analytically, not compiled).
    pub max_constraint_degree: usize,
}

impl<F: Field> Circuit<F> {
    /// Number of constraint values folded with α (user roots + logUp).
    pub fn constraint_count(&self) -> usize {
        self.constraint_count
    }

    pub fn max_constraint_degree(&self) -> usize {
        self.max_constraint_degree
    }

    /// Degree of the quotient polynomial as a multiple of the trace degree.
    /// Division by the vanishing polynomial reduces the composition
    /// polynomial's degree by 1; the result is padded to a power of two so
    /// the quotient can be split into equally-sized chunks.
    pub fn quotient_degree(&self) -> usize {
        (self.max_constraint_degree().max(2) - 1).next_power_of_two()
    }

    /// Quotient degree multiple for non-ZK (`is_zk == false`) or `v6-zk`
    /// (`is_zk == true`).
    ///
    /// In `v6-zk`, 2× odd-coset witness blinding yields trace polynomials of
    /// degree `< 2N` so `deg(Q) <= (2d - 1)N - d + 1 < 2N · q_zk` where
    /// `q_zk = max(d, 1).next_power_of_two()` (matching Plonky3's
    /// `get_log_num_quotient_chunks(..., is_zk = 1)`).
    pub fn quotient_degree_for(&self, is_zk: bool) -> usize {
        if is_zk {
            self.max_constraint_degree().max(1).next_power_of_two()
        } else {
            self.quotient_degree()
        }
    }

    /// Returns `true` if any compiled node reads a column from `source` at `offset`.
    pub fn uses_row(&self, source: Source, offset: RowOffset) -> bool {
        self.graph.uses_row(source, offset)
    }

    /// Checks the structural invariants that evaluation and verification
    /// index by, which `compile` establishes but the public fields (and a
    /// deserialized circuit) do not guarantee: topological node
    /// order, column, public, root and lookup indices in range, metadata
    /// consistent with the graph for extension degree `d`, and lookup
    /// expressions that read only fixed and main columns (as `compile`
    /// requires).
    pub fn check_well_formed(&self, d: usize) -> Result<(), &'static str> {
        let graph = &self.graph;
        let len = graph.nodes.len();
        if graph.degrees.len() != len {
            return Err("node degree table does not match the graph");
        }
        let prefix = graph.lookup_prefix_len;
        if prefix > len {
            return Err("lookup prefix exceeds the graph");
        }
        let width = |source: Source| match source {
            Source::Preprocessed => self.preprocessed_width,
            Source::Main => self.main_width,
            Source::Stage2 => self.stage_2_width,
        };
        for (i, node) in graph.nodes.iter().enumerate() {
            let ok = match *node {
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                    a.index() < i && b.index() < i
                }
                Node::Neg(a) => a.index() < i,
                Node::Var(col) => (col.index as usize) < width(col.source),
                Node::Public(index) => (index as usize) < self.num_publics,
                Node::Const(_) | Node::IsFirstRow | Node::IsLastRow | Node::IsTransition => true,
            };
            if !ok {
                return Err("node out of topological order or reading out of range");
            }
        }
        if graph.zeros.iter().any(|z| z.index() >= len) {
            return Err("constraint root out of range");
        }
        let mut reached = vec![false; prefix];
        for lookup in &graph.lookups {
            for id in std::iter::once(lookup.multiplicity).chain(lookup.args.iter().copied()) {
                if id.index() >= prefix {
                    return Err("lookup expression outside the lookup prefix");
                }
                reached[id.index()] = true;
            }
        }
        // Children precede parents, so one backward pass marks everything
        // the lookup expressions read.
        for i in (0..prefix).rev() {
            if !reached[i] {
                continue;
            }
            match graph.nodes[i] {
                Node::Public(_) | Node::IsFirstRow | Node::IsLastRow | Node::IsTransition => {
                    return Err("lookup expression reads a public value or a row selector");
                }
                Node::Var(col) if col.source == Source::Stage2 => {
                    return Err("lookup expression reads a stage-2 column");
                }
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                    reached[a.index()] = true;
                    reached[b.index()] = true;
                }
                Node::Neg(a) => reached[a.index()] = true,
                Node::Var(_) | Node::Const(_) => {}
            }
        }
        let group = self.lookup_group_size;
        if graph.lookups.len() != self.num_lookups
            || !(1..=crate::lookup::MAX_LOOKUP_GROUP).contains(&group)
            || self.stage_2_width != stage2_width(self.num_lookups, group, d)
            || self.num_publics != num_publics(d)
            || self.constraint_count
                != graph.zeros.len() + logup_constraint_count(self.num_lookups, group, d)
        {
            return Err("circuit metadata inconsistent with its graph");
        }
        // Keep `quotient_degree_for(is_zk)` (`next_power_of_two()` and its 2×
        // ZK slice count) free of overflow even on 32-bit targets.
        if self.max_constraint_degree > (u32::MAX as usize) >> 2 {
            return Err("constraint degree out of range");
        }
        if self.preprocessed_height != 0 && !self.preprocessed_height.is_power_of_two() {
            return Err("preprocessed height is not a power of two");
        }
        Ok(())
    }
}

/// A multi-circuit STARK system over compiled constraint circuits. Contains
/// all circuits together with their shared preprocessed commitment, canonical
/// verifying-key / constraint-graph digest, and the protocol configuration.
pub struct System<SC: ProofConfig> {
    pub config: SC,
    pub circuits: Vec<Circuit<Val<SC>>>,
    /// Commitment to all preprocessed traces (if any circuit has one).
    pub preprocessed_commit: Option<Com<SC>>,
    /// Maps each circuit index to its position within the preprocessed
    /// commitment; `None` if that circuit has no preprocessed trace.
    pub preprocessed_indices: Vec<Option<usize>>,
    /// Canonical BLAKE3 `derive_key("multi-stark/v6/vk")` digest committing to
    /// the extension degree/modulus and every circuit's full constraint DAG,
    /// lookup definitions, and metadata (independent of whether preprocessed
    /// trace matrices are retained in RAM). Under `V7` / `V7Zk`, this holds
    /// the first 32 bytes of [`Self::vk_digest_64`].
    pub vk_digest: [u8; 32],
    /// Canonical 64-byte `BLAKE2b-512` verifying-key digest under Protocol `v7`
    /// / `v7-zk` (`[0; 64]` under `V5` / `V6` / `V6Zk`).
    pub vk_digest_64: [u8; 64],
}

/// Prover-side data retained between system setup and proving.
pub struct ProverKey<SC: ProofConfig> {
    /// PCS prover data for the preprocessed traces.
    pub preprocessed_data: Option<PcsData<SC>>,
}

impl<SC: ProofConfig> System<SC> {
    pub fn opens_next_row(&self, circuit: usize, source: Source) -> bool {
        !self.config.omit_unused_next_row_openings()
            || self.circuits[circuit].uses_row(source, RowOffset::Next)
    }

    /// [`Circuit::check_well_formed`] for every circuit, and fixed-table
    /// slots that number the circuits with a fixed table in order. The
    /// verifier runs this before using the system.
    pub fn check_well_formed(&self) -> Result<(), &'static str> {
        let d = extension_params::<SC>().degree;
        if self.preprocessed_indices.len() != self.circuits.len() {
            return Err("preprocessed index table does not match the circuits");
        }
        let mut next_slot = 0usize;
        for (circuit, slot) in self.circuits.iter().zip(&self.preprocessed_indices) {
            circuit.check_well_formed(d)?;
            match *slot {
                Some(slot)
                    if slot == next_slot
                        && circuit.preprocessed_height > 0
                        && circuit.preprocessed_width > 0 =>
                {
                    next_slot += 1;
                }
                None if circuit.preprocessed_height == 0 && circuit.preprocessed_width == 0 => {}
                _ => return Err("preprocessed slots are not the circuits' fixed tables in order"),
            }
        }
        Ok(())
    }

    /// Builds the system from per-circuit inputs.
    ///
    /// When the `MULTI_STARK_PREPROC_CACHE_DIR` environment variable is set to
    /// a non-empty directory path and `SC` is a supported Goldilocks
    /// configuration, compiled circuits and preprocessed commitments are loaded
    /// from or persisted to that cache automatically.
    ///
    /// # Panics
    /// Panics if a circuit fails to compile, or if its constraint degree
    /// exceeds what the PCS can serve (`max_quotient_degree`).
    pub fn new(
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val<SC>>>>,
    ) -> (Self, ProverKey<SC>)
    where
        SC: 'static,
        PcsData<SC>: 'static,
    {
        Self::new_with_optional_env_cache(config, inputs, true)
    }

    /// Commit preprocessing without retaining its evaluation matrices in the
    /// system.
    ///
    /// When disk spilling is enabled on the configuration, preprocessed traces
    /// are streamed one circuit at a time through commitment without holding
    /// all preprocessed matrices in memory simultaneously. Works with both
    /// lazy lookup evaluation ([`SystemWitness::from_stage_1_lazy`],
    /// [`crate::witness::PreparedWitness::from_stage_1_lazy`],
    /// [`Self::prove_stage_1_streaming`]) and `prove_committed`.
    ///
    /// When the `MULTI_STARK_PREPROC_CACHE_DIR` environment variable is set to
    /// a non-empty directory path and `SC` is a supported Goldilocks
    /// configuration, compiled circuits and preprocessed commitments are loaded
    /// from or persisted to that cache automatically.
    pub fn new_without_preprocessed(
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val<SC>>>>,
    ) -> (Self, ProverKey<SC>)
    where
        SC: 'static,
        PcsData<SC>: 'static,
    {
        Self::new_with_optional_env_cache(config, inputs, false)
    }

    /// [`Self::new`] over circuits whose fixed tables may be shared: a table
    /// passed as one `Arc` to several circuits is committed, retained and
    /// deduplicated without copying or hashing it again. The prover-key cache
    /// of `MULTI_STARK_PREPROC_CACHE_DIR` is not consulted.
    ///
    /// # Panics
    /// As [`Self::new`], and if a circuit sets both its own and a shared
    /// preprocessed matrix.
    pub fn new_shared(
        config: SC,
        inputs: impl IntoIterator<Item = SharedCircuitInputs<Val<SC>>>,
    ) -> (Self, ProverKey<SC>) {
        Self::new_inner_shared(config, inputs, true)
    }

    /// Verifier-only / VK-only variant of [`Self::new_shared`] that computes
    /// the exact preprocessed Merkle commitment without constructing or
    /// retaining a [`ProverKey`] or full blowup LDEs.
    pub fn new_vk_only_shared(
        config: SC,
        inputs: impl IntoIterator<Item = SharedCircuitInputs<Val<SC>>>,
    ) -> Self {
        let _timer = crate::prover::PhaseTimer::start("system_setup_vk_only");
        let (is_zk, max_quotient_degree, min_zk_height) = validate_config_for_setup(&config);
        let pcs = config.pcs();
        let params = extension_params::<SC>();

        let mut circuits = vec![];
        let mut preprocessed_indices = vec![];
        let mut next_preprocessed_index = 0usize;
        let mut shared_prep = vec![];

        let mut prep_iter = inputs.into_iter().enumerate().filter_map(|(i, input)| {
            let SharedCircuitInputs {
                inputs: input,
                preprocessed: shared,
            } = input;
            let (circuit, preprocessed) = match shared {
                Some(shared) => {
                    assert!(
                        input.preprocessed.is_none(),
                        "circuit {i}: both an owned and a shared preprocessed matrix"
                    );
                    let circuit = compile_circuit_spec(
                        i,
                        input,
                        (shared.width(), shared.height()),
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    );
                    (
                        circuit,
                        Some(share_preprocessed_arc(&mut shared_prep, shared)),
                    )
                }
                None => {
                    let (circuit, preprocessed) = compile_circuit_input(
                        i,
                        input,
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    );
                    let preprocessed = preprocessed
                        .map(|matrix| share_preprocessed_matrix(&mut shared_prep, matrix));
                    (circuit, preprocessed)
                }
            };

            let item = if let Some(preprocessed) = preprocessed {
                preprocessed_indices.push(Some(next_preprocessed_index));
                next_preprocessed_index += 1;
                let domain = pcs.natural_domain_for_degree(preprocessed.height());
                Some((domain, preprocessed, false))
            } else {
                preprocessed_indices.push(None);
                None
            };
            circuits.push(circuit);
            item
        });

        let preprocessed_commit = {
            let _timer = crate::prover::PhaseTimer::start("system_preprocessed_commit_vk_only");
            config.commit_preprocessed_root_only_shared(&mut prep_iter)
        };
        for _ in prep_iter {}
        drop(shared_prep);

        let (vk_digest, vk_digest_64) = compute_vk_digests_for_version::<Val<SC>, SC::Challenge>(
            &circuits,
            config.protocol_version(),
        );
        Self {
            config,
            circuits,
            preprocessed_commit,
            preprocessed_indices,
            vk_digest,
            vk_digest_64,
        }
    }

    fn new_with_optional_env_cache(
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val<SC>>>>,
        retain_preprocessed: bool,
    ) -> (Self, ProverKey<SC>)
    where
        SC: 'static,
        PcsData<SC>: 'static,
    {
        if let Some(cache) = crate::cache::ProverKeyCache::from_env() {
            match crate::cache::try_build_any_config(&cache, config, inputs, retain_preprocessed) {
                Ok(pair) => return pair,
                Err((config, inputs)) => {
                    return Self::new_inner(config, inputs, retain_preprocessed);
                }
            }
        }
        Self::new_inner(config, inputs, retain_preprocessed)
    }

    fn new_inner(
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val<SC>>>>,
        retain_preprocessed: bool,
    ) -> (Self, ProverKey<SC>) {
        Self::new_inner_shared(
            config,
            inputs
                .into_iter()
                .map(|input| SharedCircuitInputs::from(input.into())),
            retain_preprocessed,
        )
    }

    fn new_inner_shared(
        config: SC,
        inputs: impl IntoIterator<Item = SharedCircuitInputs<Val<SC>>>,
        retain_preprocessed: bool,
    ) -> (Self, ProverKey<SC>) {
        let _timer = crate::prover::PhaseTimer::start("system_setup");
        let (is_zk, max_quotient_degree, min_zk_height) = validate_config_for_setup(&config);
        let pcs = config.pcs();
        let params = extension_params::<SC>();

        let mut circuits = vec![];
        let mut preprocessed_indices = vec![];
        let mut next_preprocessed_index = 0usize;
        let mut shared_prep = vec![];

        let mut prep_iter = inputs.into_iter().enumerate().filter_map(|(i, input)| {
            let SharedCircuitInputs {
                inputs: input,
                preprocessed: shared,
            } = input;
            let (mut circuit, preprocessed) = match shared {
                Some(shared) => {
                    assert!(
                        input.preprocessed.is_none(),
                        "circuit {i}: both an owned and a shared preprocessed matrix"
                    );
                    let circuit = compile_circuit_spec(
                        i,
                        input,
                        (shared.width(), shared.height()),
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    );
                    (
                        circuit,
                        Some(share_preprocessed_arc(&mut shared_prep, shared)),
                    )
                }
                None => {
                    let (circuit, preprocessed) = compile_circuit_input(
                        i,
                        input,
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    );
                    let preprocessed = preprocessed
                        .map(|matrix| share_preprocessed_matrix(&mut shared_prep, matrix));
                    (circuit, preprocessed)
                }
            };

            let item = if let Some(preprocessed) = preprocessed {
                preprocessed_indices.push(Some(next_preprocessed_index));
                next_preprocessed_index += 1;
                let domain = pcs.natural_domain_for_degree(preprocessed.height());
                let retain_1x =
                    !retain_preprocessed && circuit.graph.lookup_prefix_uses_preprocessed();
                // Each matrix was deduplicated as it was pulled, so identical
                // fixed tables share one copy among the circuits, the
                // commitment and its retained traces.
                if retain_preprocessed {
                    circuit.preprocessed = Some(std::sync::Arc::clone(&preprocessed));
                }
                Some((domain, preprocessed, retain_1x))
            } else {
                preprocessed_indices.push(None);
                None
            };
            circuits.push(circuit);
            item
        });

        let committed = {
            let _timer = crate::prover::PhaseTimer::start("system_preprocessed_commit");
            config.commit_preprocessed_shared(&mut prep_iter)
        };
        let (preprocessed_commit, preprocessed_data) = match committed {
            Some((commit, data)) => (Some(commit), Some(data)),
            None => (None, None),
        };
        // Ensure all inputs are drained even if a custom backend stopped early.
        for _ in prep_iter {}
        drop(shared_prep);

        let (vk_digest, vk_digest_64) = compute_vk_digests_for_version::<Val<SC>, SC::Challenge>(
            &circuits,
            config.protocol_version(),
        );
        let system = Self {
            config,
            circuits,
            preprocessed_commit,
            preprocessed_indices,
            vk_digest,
            vk_digest_64,
        };
        (system, ProverKey { preprocessed_data })
    }

    pub(crate) fn finish_compiled(
        config: SC,
        mut circuits: Vec<Circuit<Val<SC>>>,
        preprocessed_mats: Vec<Option<RowMajorMatrix<Val<SC>>>>,
        retain_preprocessed: bool,
    ) -> (Self, ProverKey<SC>) {
        let pcs = config.pcs();
        let mut preprocessed_indices = Vec::with_capacity(circuits.len());
        let mut next_preprocessed_index = 0usize;
        let mut shared_prep = vec![];

        let mut prep_iter =
            circuits
                .iter_mut()
                .zip(preprocessed_mats)
                .filter_map(|(circuit, preprocessed)| {
                    if let Some(preprocessed) = preprocessed {
                        preprocessed_indices.push(Some(next_preprocessed_index));
                        next_preprocessed_index += 1;
                        let domain = pcs.natural_domain_for_degree(preprocessed.height());
                        let retain_1x =
                            !retain_preprocessed && circuit.graph.lookup_prefix_uses_preprocessed();
                        let preprocessed =
                            share_preprocessed_matrix(&mut shared_prep, preprocessed);
                        if retain_preprocessed {
                            circuit.preprocessed = Some(std::sync::Arc::clone(&preprocessed));
                        }
                        Some((domain, preprocessed, retain_1x))
                    } else {
                        preprocessed_indices.push(None);
                        None
                    }
                });

        let committed = {
            let _timer = crate::prover::PhaseTimer::start("system_preprocessed_commit");
            config.commit_preprocessed_shared(&mut prep_iter)
        };
        let (preprocessed_commit, preprocessed_data) = match committed {
            Some((commit, data)) => (Some(commit), Some(data)),
            None => (None, None),
        };
        for _ in prep_iter {}
        drop(shared_prep);

        let (vk_digest, vk_digest_64) = compute_vk_digests_for_version::<Val<SC>, SC::Challenge>(
            &circuits,
            config.protocol_version(),
        );
        let system = Self {
            config,
            circuits,
            preprocessed_commit,
            preprocessed_indices,
            vk_digest,
            vk_digest_64,
        };
        (system, ProverKey { preprocessed_data })
    }

    /// Binds the system shape (and, under protocol `v6` / `v6-zk` / `v7` /
    /// `v7-zk`, the extension degree/modulus and canonical VK /
    /// constraint-graph digest) into the Fiat-Shamir transcript.
    pub fn observe_shape(&self, challenger: &mut SC::Challenger) {
        match self.config.protocol_version() {
            ProtocolVersion::V5 => {}
            ProtocolVersion::V6 | ProtocolVersion::V6Zk => {
                challenger.observe_field(Val::<SC>::from_usize(
                    <SC::Challenge as ExtensionOf<Val<SC>>>::D,
                ));
                let modulus = <SC::Challenge as ExtensionOf<Val<SC>>>::MODULUS;
                challenger.observe_field(Val::<SC>::from_u8(modulus.tag()));
                if let ExtensionModulus::Binomial { w } = modulus {
                    challenger.observe_field(w);
                }
                challenger.observe_digest(self.vk_digest);
            }
            ProtocolVersion::V7 | ProtocolVersion::V7Zk => {
                challenger.observe_field(Val::<SC>::from_usize(
                    <SC::Challenge as ExtensionOf<Val<SC>>>::D,
                ));
                let modulus = <SC::Challenge as ExtensionOf<Val<SC>>>::MODULUS;
                challenger.observe_field(Val::<SC>::from_u8(modulus.tag()));
                if let ExtensionModulus::Binomial { w } = modulus {
                    challenger.observe_field(w);
                }
                challenger.observe_digest64(self.vk_digest_64);
            }
        }
        let mut observe = |x: usize| challenger.observe_field(Val::<SC>::from_usize(x));
        observe(self.circuits.len());
        for circuit in &self.circuits {
            observe(circuit.constraint_count());
            observe(circuit.max_constraint_degree());
            observe(circuit.preprocessed_height);
            observe(circuit.preprocessed_width);
            observe(circuit.main_width);
            observe(circuit.stage_2_width);
            // The group size changes the constraint STRUCTURE (count and
            // degree alone don't determine it), so bind it like the widths.
            observe(circuit.lookup_group_size);
        }
    }
}

impl<SC: crate::cache::CacheableProofConfig> System<SC> {
    /// Builds the system from per-circuit inputs using an explicit on-disk
    /// [`crate::cache::ProverKeyCache`] rooted at `cache_dir`, retaining
    /// preprocessed evaluation matrices on the returned [`System`].
    pub fn new_cached(
        cache_dir: impl AsRef<std::path::Path>,
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val<SC>>>>,
    ) -> (Self, ProverKey<SC>) {
        crate::cache::ProverKeyCache::new(cache_dir.as_ref()).new_system(config, inputs)
    }

    /// Builds the system without retaining preprocessed evaluation matrices on
    /// [`System`], loading or persisting the compiled circuits, preprocessed
    /// commitment, Merkle digest layers, and LDE artifacts in `cache_dir`.
    pub fn new_without_preprocessed_cached(
        cache_dir: impl AsRef<std::path::Path>,
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val<SC>>>>,
    ) -> (Self, ProverKey<SC>) {
        crate::cache::ProverKeyCache::new(cache_dir.as_ref())
            .new_system_without_preprocessed(config, inputs)
    }
}

pub(crate) const fn vk_domain_for(version: ProtocolVersion) -> Blake3Domain {
    match version {
        ProtocolVersion::V6Zk => Blake3Domain::ZkVerifyingKey,
        ProtocolVersion::V5 | ProtocolVersion::V6 | ProtocolVersion::V7 | ProtocolVersion::V7Zk => {
            Blake3Domain::VerifyingKey
        }
    }
}

pub(crate) fn compute_vk_digests_for_version<F: Field, EF: ExtensionOf<F>>(
    circuits: &[Circuit<F>],
    version: ProtocolVersion,
) -> ([u8; 32], [u8; 64]) {
    match version {
        ProtocolVersion::V7 => {
            let d64 = compute_vk_digest_v7::<F, EF>(
                circuits,
                crate::p3_adapter::domain_blake2b::Blake2bDomain::V7VerifyingKey,
            );
            let mut d32 = [0u8; 32];
            d32.copy_from_slice(&d64[..32]);
            (d32, d64)
        }
        ProtocolVersion::V7Zk => {
            let d64 = compute_vk_digest_v7::<F, EF>(
                circuits,
                crate::p3_adapter::domain_blake2b::Blake2bDomain::V7ZkVerifyingKey,
            );
            let mut d32 = [0u8; 32];
            d32.copy_from_slice(&d64[..32]);
            (d32, d64)
        }
        ProtocolVersion::V5 | ProtocolVersion::V6 | ProtocolVersion::V6Zk => (
            compute_vk_digest_with_domain::<F, EF>(circuits, vk_domain_for(version)),
            [0u8; 64],
        ),
    }
}

pub(crate) fn validate_config_for_setup<SC: ProofConfig>(config: &SC) -> (bool, usize, usize) {
    let is_zk = config.is_zk();
    if is_zk {
        assert!(
            config.zk_randomizer_width() >= crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
            "v6-zk requires randomizer width W_R >= {} (got {})",
            crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
            config.zk_randomizer_width()
        );
        assert!(
            config.log_blowup() >= 1,
            "v6-zk requires log_blowup >= 1 (got {})",
            config.log_blowup()
        );
    }
    let min_zk_height = if is_zk {
        1usize << config.min_log_degree()
    } else {
        0
    };
    let max_quotient_degree = config.max_quotient_degree();
    (is_zk, max_quotient_degree, min_zk_height)
}

pub(crate) fn compile_circuit_input<F: Field>(
    i: usize,
    input: CircuitInputs<F>,
    params: &ExtensionParams<F>,
    is_zk: bool,
    max_quotient_degree: usize,
    min_zk_height: usize,
) -> (Circuit<F>, Option<RowMajorMatrix<F>>) {
    let mut input = input;
    let preprocessed = input.preprocessed.take();
    let dims = preprocessed
        .as_ref()
        .map_or((0, 0), |m| (m.width(), m.height()));
    let circuit = compile_circuit_spec(
        i,
        input,
        dims,
        params,
        is_zk,
        max_quotient_degree,
        min_zk_height,
    );
    (circuit, preprocessed)
}

/// Compiles circuit `i`, whose preprocessed matrix, held elsewhere, has
/// dimensions `(preprocessed_width, preprocessed_height)`.
fn compile_circuit_spec<F: Field>(
    i: usize,
    input: CircuitInputs<F>,
    (preprocessed_width, preprocessed_height): (usize, usize),
    params: &ExtensionParams<F>,
    is_zk: bool,
    max_quotient_degree: usize,
    min_zk_height: usize,
) -> Circuit<F> {
    let d = params.degree;
    let num_lookups = input.lookups.len();
    let group_size = input.lookup_group_size.max(1);
    assert!(
        group_size <= crate::lookup::MAX_LOOKUP_GROUP,
        "circuit {i}: lookup_group_size {group_size} exceeds MAX_LOOKUP_GROUP",
    );
    let s2_width = stage2_width(num_lookups, group_size, d);
    let n_publics = num_publics(d);

    // The logUp constraints are NOT compiled into the graph: the
    // prover and verifier evaluate them directly (see
    // `lookup::logup_constraint_values`), folded after the user
    // roots in the canonical protocol order. The graph carries only
    // the user constraints and the lookup-expression prefix.
    let spec = CircuitSpec {
        main_width: input.main_width,
        preprocessed_width,
        stage2_width: s2_width,
        num_publics: n_publics,
        constraints: input.constraints,
        ext_constraints: input.ext_constraints,
        lookups: input.lookups,
    };
    let graph = compile(&spec, params)
        .unwrap_or_else(|e| panic!("circuit {i}: constraint compilation failed: {e:?}"));

    let constraint_count = graph.zeros.len() + logup_constraint_count(num_lookups, group_size, d);
    let max_constraint_degree = (graph
        .max_constraint_degree
        .max(logup_max_degree(&graph, group_size))) as usize;
    let circuit = Circuit {
        graph,
        main_width: input.main_width,
        preprocessed: None,
        preprocessed_width,
        preprocessed_height,
        num_lookups,
        stage_2_width: s2_width,
        num_publics: n_publics,
        lookup_group_size: group_size,
        constraint_count,
        max_constraint_degree,
    };
    // The prover obtains trace evaluations on the quotient domain
    // from the PCS, which can only serve domains up to
    // `max_quotient_degree` times the committed trace domain (the
    // blowup factor for FRI). Beyond that, proving would silently
    // produce invalid proofs, so reject the circuit upfront.
    let required_quotient_degree = circuit.quotient_degree_for(is_zk);
    assert!(
        required_quotient_degree <= max_quotient_degree,
        "circuit {i}: constraint degree {} needs quotient degree {}, but the PCS only \
         supports {}; increase log_blowup or lower the constraint degree",
        circuit.max_constraint_degree(),
        required_quotient_degree,
        max_quotient_degree,
    );
    if let Err(k) = circuit.graph.quotient_fits(
        required_quotient_degree,
        group_size,
        crate::graph::MAX_TRACE_LOG,
    ) {
        panic!(
            "circuit {i}: on a trace of 2^{k} rows a constraint has degree at least \
             (quotient degree + 1)·2^{k}, so its quotient does not fit in {required_quotient_degree} \
             chunks; count each transition-selector factor as degree one and raise the \
             constraint degree"
        );
    }
    if is_zk && circuit.preprocessed_height > 0 {
        assert!(
            circuit.preprocessed_height >= min_zk_height,
            "circuit {i}: preprocessed trace height {} is below v6-zk minimum height {}",
            circuit.preprocessed_height,
            min_zk_height,
        );
    }
    circuit
}

/// Computes the canonical protocol-`v6` verifying-key / constraint-graph digest
/// under `BLAKE3_derive_key("multi-stark/v6/vk")`.
///
/// Commits to the extension degree, extension modulus, and every circuit's
/// metadata, compiled DAG nodes (including canonical field constants), zero
/// constraint roots, and lookup expressions. Intentionally excludes the
/// in-memory `circuit.preprocessed` matrix so `System::new` and
/// `System::new_without_preprocessed` produce identical digests (the
/// preprocessed traces themselves are bound via `preprocessed_commit`).
pub fn compute_vk_digest<F: Field, EF: ExtensionOf<F>>(circuits: &[Circuit<F>]) -> [u8; 32] {
    compute_vk_digest_with_domain::<F, EF>(circuits, Blake3Domain::VerifyingKey)
}

/// Computes the canonical 64-byte `BLAKE2b-512` verifying-key / constraint-graph
/// digest under the requested `BLAKE2b-512` domain (`V7VerifyingKey` for `v7`,
/// `V7ZkVerifyingKey` for `v7-zk`).
pub fn compute_vk_digest_v7<F: Field, EF: ExtensionOf<F>>(
    circuits: &[Circuit<F>],
    domain: crate::p3_adapter::domain_blake2b::Blake2bDomain,
) -> [u8; 64] {
    let mut state = domain.state();
    feed_vk_digest_bytes::<F, EF>(circuits, |bytes| {
        state.update(bytes);
    });
    let h = state.finalize();
    let mut out = [0u8; 64];
    out.copy_from_slice(h.as_bytes());
    out
}

/// Computes the canonical verifying-key / constraint-graph digest under the
/// requested BLAKE3 `derive_key` domain (`VerifyingKey` for `v6`,
/// `ZkVerifyingKey` for `v6-zk`).
pub fn compute_vk_digest_with_domain<F: Field, EF: ExtensionOf<F>>(
    circuits: &[Circuit<F>],
    domain: Blake3Domain,
) -> [u8; 32] {
    let mut hasher = domain.hasher();
    feed_vk_digest_bytes::<F, EF>(circuits, |bytes| {
        hasher.update(bytes);
    });
    hasher.finalize().into()
}

fn feed_vk_digest_bytes<F: Field, EF: ExtensionOf<F>>(
    circuits: &[Circuit<F>],
    mut update: impl FnMut(&[u8]),
) {
    let bincode_cfg = bincode::config::standard()
        .with_little_endian()
        .with_fixed_int_encoding();

    let hash_u32 = |u: &mut dyn FnMut(&[u8]), x: u32| {
        u(&x.to_le_bytes());
    };
    let hash_u64 = |u: &mut dyn FnMut(&[u8]), x: u64| {
        u(&x.to_le_bytes());
    };
    let hash_usize = |u: &mut dyn FnMut(&[u8]), x: usize| {
        hash_u64(u, u64::try_from(x).expect("usize exceeds u64"));
    };
    let hash_field = |u: &mut dyn FnMut(&[u8]), x: F| {
        let bytes =
            bincode::serde::encode_to_vec(x, bincode_cfg).expect("field serialization cannot fail");
        u(&bytes);
    };

    hash_usize(&mut update, EF::D);
    update(&[EF::MODULUS.tag()]);
    if let ExtensionModulus::Binomial { w } = EF::MODULUS {
        hash_field(&mut update, w);
    }

    hash_usize(&mut update, circuits.len());
    for circuit in circuits {
        hash_usize(&mut update, circuit.main_width);
        hash_usize(&mut update, circuit.preprocessed_width);
        hash_usize(&mut update, circuit.preprocessed_height);
        hash_usize(&mut update, circuit.num_lookups);
        hash_usize(&mut update, circuit.stage_2_width);
        hash_usize(&mut update, circuit.num_publics);
        hash_usize(&mut update, circuit.lookup_group_size);
        hash_usize(&mut update, circuit.constraint_count);
        hash_usize(&mut update, circuit.max_constraint_degree);
        hash_usize(&mut update, circuit.graph.lookup_prefix_len);
        hash_u32(&mut update, circuit.graph.max_constraint_degree);

        hash_usize(&mut update, circuit.graph.nodes.len());
        for node in &circuit.graph.nodes {
            match *node {
                Node::Const(c) => {
                    update(&[0u8]);
                    hash_field(&mut update, c);
                }
                Node::Var(col) => {
                    let src_tag = match col.source {
                        Source::Preprocessed => 0u8,
                        Source::Main => 1u8,
                        Source::Stage2 => 2u8,
                    };
                    let off_tag = match col.offset {
                        RowOffset::Current => 0u8,
                        RowOffset::Next => 1u8,
                    };
                    update(&[1u8, src_tag, off_tag]);
                    hash_u32(&mut update, col.index);
                }
                Node::Public(idx) => {
                    update(&[2u8]);
                    hash_u32(&mut update, idx);
                }
                Node::IsFirstRow => {
                    update(&[3u8]);
                }
                Node::IsLastRow => {
                    update(&[4u8]);
                }
                Node::IsTransition => {
                    update(&[5u8]);
                }
                Node::Add(a, b) => {
                    update(&[6u8]);
                    hash_u32(&mut update, a.0);
                    hash_u32(&mut update, b.0);
                }
                Node::Sub(a, b) => {
                    update(&[7u8]);
                    hash_u32(&mut update, a.0);
                    hash_u32(&mut update, b.0);
                }
                Node::Mul(a, b) => {
                    update(&[8u8]);
                    hash_u32(&mut update, a.0);
                    hash_u32(&mut update, b.0);
                }
                Node::Neg(a) => {
                    update(&[9u8]);
                    hash_u32(&mut update, a.0);
                }
            }
        }

        hash_usize(&mut update, circuit.graph.zeros.len());
        for z in &circuit.graph.zeros {
            hash_u32(&mut update, z.0);
        }

        hash_usize(&mut update, circuit.graph.lookups.len());
        for lookup in &circuit.graph.lookups {
            hash_u32(&mut update, lookup.multiplicity.0);
            hash_usize(&mut update, lookup.args.len());
            for arg in &lookup.args {
                hash_u32(&mut update, arg.0);
            }
        }
    }
}

/// Witness data for the system: stage-1 traces and the concrete lookup
/// values derived from them.
#[derive(Clone)]
pub struct SystemWitness<F: Field> {
    /// Stage 1 (main) execution traces, one per circuit.
    pub traces: Vec<RowMajorMatrix<F>>,
    /// Lookup values per circuit, stored flat.
    pub lookups: Vec<LookupValues<F>>,
}

impl<F: Field> SystemWitness<F> {
    /// Builds the witness from the stage-1 traces, computing each circuit's
    /// lookup values by sweeping the compiled lookup prefix over its rows.
    ///
    /// # Panics
    /// Panics if the number of traces differs from the number of circuits, or
    /// if a circuit with a preprocessed trace receives a non-empty main trace
    /// of a different height (both traces are opened on the same domain, so
    /// their heights must match; the rows would otherwise be silently
    /// truncated). An empty main trace deactivates the circuit for this
    /// witness, preprocessed or not.
    pub fn from_stage_1<SC>(traces: Vec<RowMajorMatrix<F>>, system: &System<SC>) -> Self
    where
        SC: ProofConfig,
        SC::Pcs: Pcs<F = F>,
    {
        assert_eq!(
            traces.len(),
            system.circuits.len(),
            "expected one trace per circuit"
        );
        let started = std::time::Instant::now();
        let lookups = traces
            .iter()
            .zip(&system.circuits)
            .enumerate()
            .map(|(i, (trace, circuit))| {
                if let Some(preprocessed) = &circuit.preprocessed
                    && trace.height() != 0
                {
                    assert_eq!(
                        trace.height(),
                        preprocessed.height(),
                        "circuit {i}: main trace height must equal preprocessed trace height"
                    );
                }
                compute_lookup_values(circuit, trace)
            })
            .collect();
        tracing::info!(
            circuits = traces.len(),
            seconds = started.elapsed().as_secs_f64(),
            "Lookup expressions materialized"
        );
        Self { traces, lookups }
    }

    /// Builds a lazy witness from the stage-1 traces without materializing
    /// [`LookupValues`] upfront.
    ///
    /// Lookup expressions are evaluated on demand in bounded row chunks during
    /// stage-2 trace construction instead of holding concrete lookup arguments
    /// and multiplicities in RAM alongside the traces and LDEs. Produces proofs
    /// byte-identical to [`Self::from_stage_1`].
    ///
    /// # Panics
    /// Panics under the same shape checks as [`Self::from_stage_1`]: trace
    /// count must match circuit count, and any active circuit with a
    /// preprocessed trace must match its preprocessed height.
    pub fn from_stage_1_lazy<SC>(traces: Vec<RowMajorMatrix<F>>, system: &System<SC>) -> Self
    where
        SC: ProofConfig,
        SC::Pcs: Pcs<F = F>,
    {
        assert_eq!(
            traces.len(),
            system.circuits.len(),
            "expected one trace per circuit"
        );
        let lookups = traces
            .iter()
            .zip(&system.circuits)
            .enumerate()
            .map(|(i, (trace, circuit))| {
                let height = trace.height();
                if circuit.preprocessed_height != 0 && height != 0 {
                    assert_eq!(
                        height, circuit.preprocessed_height,
                        "circuit {i}: main trace height must equal preprocessed trace height"
                    );
                }
                let slot_widths: Vec<usize> = circuit
                    .graph
                    .lookups
                    .iter()
                    .map(|lookup| lookup.args.len())
                    .collect();
                LookupValues::shape_only(height, &slot_widths)
            })
            .collect();
        Self { traces, lookups }
    }
}

/// Computes a circuit's concrete lookup values by sweeping the compiled
/// lookup prefix over each row (with wrap-around for the next-row window).
/// Rows are independent, so they are swept in parallel.
pub(crate) fn compute_lookup_values<F: Field>(
    circuit: &Circuit<F>,
    trace: &RowMajorMatrix<F>,
) -> LookupValues<F> {
    compute_lookup_values_with_fixed(circuit, trace, circuit.preprocessed.as_deref())
}

pub(crate) fn compute_lookup_values_with_fixed<F: Field>(
    circuit: &Circuit<F>,
    trace: &RowMajorMatrix<F>,
    preprocessed: Option<&RowMajorMatrix<F>>,
) -> LookupValues<F> {
    compute_lookup_values_range(&circuit.graph, trace, preprocessed, 0..trace.height())
}

/// Evaluate lookup messages for a row range. Next-row reads use the full
/// trace height, including wraparound at its last row.
///
/// Compiled lookups never contain row selectors
/// ([`crate::graph::CompileError::SelectorInLookup`]). In a graph that was
/// not produced by the compiler, a selector in the lookup prefix evaluates
/// here as a 0/1 indicator of the full trace, which is NOT the value the
/// constraints give it.
pub fn compute_lookup_values_range<F: Field>(
    graph: &ConstraintGraph<F>,
    trace: &RowMajorMatrix<F>,
    preprocessed: Option<&RowMajorMatrix<F>>,
    rows: std::ops::Range<usize>,
) -> LookupValues<F> {
    let height = trace.height();
    assert!(rows.start <= rows.end && rows.end <= height);
    let slot_widths: Vec<usize> = graph
        .lookups
        .iter()
        .map(|lookup| lookup.args.len())
        .collect();
    // No rows, or no lookups: nothing to sweep, but preserve num_lookups.
    if height == 0 || slot_widths.is_empty() {
        return LookupValues::builder(rows.len(), &slot_widths).finish();
    }

    let empty: [F; 0] = [];
    let validated = graph
        .validated()
        .expect("constraint graph is not topologically ordered");
    let mut builder = LookupValues::builder(rows.len(), &slot_widths);
    builder
        .par_rows_mut()
        .enumerate()
        .with_min_len(1 << 12)
        .for_each_init(
            || (Vec::new(), Vec::new()),
            |(buf, args), (offset, mut writer)| {
                // The next-row window refers to the full trace, even when
                // only a range of lookup rows is materialized.
                let r = rows.start + offset;
                let r_next = (r + 1) % height;
                let main_cur = trace.row_slice(r).unwrap();
                let main_next = trace.row_slice(r_next).unwrap();
                let preprocessed_rows = preprocessed
                    .map(|pp| (pp.row_slice(r).unwrap(), pp.row_slice(r_next).unwrap()));
                let (pp_cur, pp_next): (&[F], &[F]) = match &preprocessed_rows {
                    Some((cur, next)) => (cur, next),
                    None => (&empty, &empty),
                };
                let view = VarValues {
                    preprocessed: [pp_cur, pp_next],
                    main: [&main_cur, &main_next],
                    stage2: [&empty, &empty],
                    publics: &empty,
                    // Never read for a compiled circuit: the compiler
                    // rejects selectors in lookup expressions.
                    is_first_row: if r == 0 { F::ONE } else { F::ZERO },
                    is_last_row: if r == height - 1 { F::ONE } else { F::ZERO },
                    is_transition: if r == height - 1 { F::ZERO } else { F::ONE },
                };
                validated.sweep_lookup_prefix(&view, buf);
                for (slot, lookup) in graph.lookups.iter().enumerate() {
                    let multiplicity = buf[lookup.multiplicity.index()];
                    args.clear();
                    args.extend(lookup.args.iter().map(|a| buf[a.index()]));
                    writer.push(slot, multiplicity, args);
                }
            },
        );
    builder.finish()
}

/// The extension parameters of the challenge field, read off [`ExtensionOf`].
pub fn extension_params<SC: ProofConfig>() -> ExtensionParams<Val<SC>> {
    ExtensionParams::for_extension::<SC::Challenge>()
}

#[cfg(test)]
mod tests {
    mod lookup_values;

    use super::*;
    use crate::graph::CompileError;
    use crate::p3_adapter::LookupAir;
    use crate::types::{CommitmentParameters, FriParameters, GoldilocksBlake3Config, Val};
    use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};

    /// A trivial AIR with a preprocessed trace of 4 rows and no constraints.
    struct Preprocessed;

    impl<F: Field> BaseAir<F> for Preprocessed {
        fn width(&self) -> usize {
            1
        }

        fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
            Some(RowMajorMatrix::new(vec![F::ZERO; 4], 1))
        }
    }

    impl<AB: AirBuilder> Air<AB> for Preprocessed
    where
        AB::F: Field,
    {
        fn eval(&self, _builder: &mut AB) {}
    }

    /// A degree-5 constraint: `x^5 == y`.
    struct HighDegreeAir;

    impl<F> BaseAir<F> for HighDegreeAir {
        fn width(&self) -> usize {
            2
        }
    }

    impl<AB> Air<AB> for HighDegreeAir
    where
        AB: AirBuilder,
        AB::Var: Copy,
    {
        fn eval(&self, builder: &mut AB) {
            let main = builder.main();
            let local = main.current_slice();
            let x = local[0];
            builder.assert_eq(x * x * x * x * x, local[1]);
        }
    }

    /// The prover can only evaluate constraints on a domain `2^log_blowup`
    /// times the trace domain, so the constraint degree is bounded by
    /// `2^log_blowup + 1` (degree 3 at `log_blowup = 1`). Exceeding it used
    /// to silently produce invalid proofs; it must be rejected at setup.
    #[test]
    #[should_panic(expected = "needs quotient degree 4, but the PCS only supports 2")]
    fn excessive_constraint_degree_rejected() {
        let commitment_parameters = CommitmentParameters {
            log_blowup: 1,
            cap_height: 0,
        };
        let fri_parameters = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 64,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        let config = GoldilocksBlake3Config::new(commitment_parameters, fri_parameters);
        System::new(config, [LookupAir::new(HighDegreeAir, vec![])]);
    }

    /// The same degree-5 circuit is fine at `log_blowup = 2` (quotient
    /// degree 4 = blowup factor 4), end to end.
    #[test]
    fn high_degree_constraint_with_larger_blowup() {
        let commitment_parameters = CommitmentParameters {
            log_blowup: 2,
            cap_height: 0,
        };
        let fri_parameters = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 40,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        let config = GoldilocksBlake3Config::new(commitment_parameters, fri_parameters);
        let (system, key) = System::new(config, [LookupAir::new(HighDegreeAir, vec![])]);
        let f = Val::from_u32;
        let trace = RowMajorMatrix::new(vec![f(2), f(32), f(1), f(1), f(3), f(243), f(0), f(0)], 2);
        let witness = SystemWitness::from_stage_1(vec![trace], &system);
        let no_claims: &[&[Val]] = &[];
        let proof = system.prove_multiple_claims(&key, no_claims, witness);
        system.verify_multiple_claims(no_claims, &proof).unwrap();
    }

    /// Public values are the coordinates of the lookup challenges and
    /// accumulators, which do not exist when the lookup witness is built. A
    /// lookup reading one used to compile and then panic (index out of
    /// bounds) in `SystemWitness::from_stage_1`; it must be rejected at
    /// compile time. Base constraints may still read public values.
    #[test]
    fn public_in_lookup_rejected() {
        let params = extension_params::<GoldilocksBlake3Config>();
        let public = || Expr::<Val>::public(0);
        for lookup in [
            Lookup::push(public(), vec![Expr::main(0)]),
            Lookup::push(Expr::main(0), vec![Expr::main(0) * public()]),
        ] {
            let inputs = CircuitInputs {
                main_width: 1,
                lookups: vec![lookup],
                ..Default::default()
            };
            assert_eq!(
                inputs.compile_graph(&params).unwrap_err(),
                CompileError::PublicInLookup
            );
        }
        let inputs = CircuitInputs {
            main_width: 1,
            constraints: vec![Expr::main(0) * public()],
            ..Default::default()
        };
        assert!(inputs.compile_graph(&params).is_ok());
    }

    /// The built-in row selectors are not 0/1 indicators on the trace rows:
    /// the constraints see Plonky3's unnormalised selectors, while the lookup
    /// witness evaluates a selector as an indicator. A lookup reading one
    /// used to compile and then yield a proof that the verifier rejects; it
    /// must be rejected at compile time, at any depth of a multiplicity or
    /// of an argument. Base and extension constraints may still use them.
    #[test]
    fn selector_in_lookup_rejected() {
        use crate::expr::RowOffset;
        use crate::graph::{Node, RowSelector};

        let params = extension_params::<GoldilocksBlake3Config>();
        let d = u32::try_from(params.degree).unwrap();
        let x = || Expr::<Val>::main(0);
        let y = || Expr::<Val>::main(1);
        let two = || Expr::constant(Val::from_u32(2));
        for (expr, selector, node) in [
            (Expr::IsFirstRow, RowSelector::IsFirstRow, Node::IsFirstRow),
            (Expr::IsLastRow, RowSelector::IsLastRow, Node::IsLastRow),
            (
                Expr::IsTransition,
                RowSelector::IsTransition,
                Node::IsTransition,
            ),
        ] {
            let sel = || expr.clone();
            for lookup in [
                // The multiplicity: bare, negated, inside an expression.
                Lookup::push(sel(), vec![x()]),
                Lookup::pull(sel(), vec![x()]),
                Lookup::push(x() * (y() - two() * sel()), vec![x()]),
                // An argument: bare, inside an expression.
                Lookup::push(x(), vec![y(), sel()]),
                Lookup::push(x(), vec![y() + x() * -(sel() - two())]),
            ] {
                let inputs = CircuitInputs {
                    main_width: 2,
                    lookups: vec![lookup],
                    ..Default::default()
                };
                assert_eq!(
                    inputs.compile_graph(&params).unwrap_err(),
                    CompileError::SelectorInLookup { selector }
                );
            }
            // Next to a selector-free lookup, a base constraint and an
            // extension constraint keep the selector.
            let stage2 = |offset| ExtExpr::stage2(0, d, offset);
            let inputs = CircuitInputs {
                main_width: 2,
                constraints: vec![sel() * (x() - y())],
                ext_constraints: vec![
                    sel() * (stage2(RowOffset::Next) - stage2(RowOffset::Current)),
                ],
                lookups: vec![Lookup::push(x(), vec![y()])],
                ..Default::default()
            };
            let graph = inputs.compile_graph(&params).unwrap();
            assert!(graph.nodes[graph.lookup_prefix_len..].contains(&node));
            assert!(!graph.nodes[..graph.lookup_prefix_len].contains(&node));
        }
    }

    /// What `CircuitInputs::lookups` documents in place of a selector: a 0/1
    /// column of the preprocessed trace, or a main column `s` pinned to the
    /// first-row indicator by `IsFirstRow * (s − 1) = 0` and
    /// `IsTransition * s_next = 0`. Each gates a pull that happens once, on
    /// the first row, whatever the trace height; a main column marking
    /// another row violates the pinning constraints.
    #[test]
    fn indicator_columns_replace_selectors_in_lookups() {
        let config = || {
            GoldilocksBlake3Config::new(
                CommitmentParameters {
                    log_blowup: 1,
                    cap_height: 0,
                },
                FriParameters {
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    num_queries: 64,
                    commit_proof_of_work_bits: 0,
                    query_proof_of_work_bits: 0,
                },
            )
        };
        let f = Val::from_usize;
        let one = Expr::constant(f(1));
        for n in [4usize, 32] {
            // Main columns `[x, s]`, with `s` the pinned indicator.
            let pinned = CircuitInputs {
                main_width: 2,
                constraints: vec![
                    Expr::IsFirstRow * (Expr::main(1) - one.clone()),
                    Expr::IsTransition * Expr::main_next(1),
                ],
                lookups: vec![Lookup::pull(Expr::main(1), vec![Expr::main(0)])],
                ..Default::default()
            };
            // Main column `[x]`, with the indicator in the preprocessed trace.
            let fixed = CircuitInputs {
                main_width: 1,
                preprocessed: Some(RowMajorMatrix::new_col(
                    (0..n).map(|r| f(usize::from(r == 0))).collect(),
                )),
                lookups: vec![Lookup::pull(Expr::preprocessed(0), vec![Expr::main(0)])],
                ..Default::default()
            };
            let (system, key) = System::new(config(), [pinned, fixed]);
            let pinned_trace = |marked: usize| {
                RowMajorMatrix::new(
                    (0..n)
                        .flat_map(|r| [f(100 + r), f(usize::from(r == marked))])
                        .collect(),
                    2,
                )
            };
            let fixed_trace = RowMajorMatrix::new_col((0..n).map(|r| f(200 + r)).collect());
            let run = |marked: usize| {
                let witness = SystemWitness::from_stage_1(
                    vec![pinned_trace(marked), fixed_trace.clone()],
                    &system,
                );
                // One claim per pull: the row the indicator marks.
                let claims = [[f(100 + marked)], [f(200)]];
                let claims: Vec<&[Val]> = claims.iter().map(|c| c.as_slice()).collect();
                let proof = system.prove_multiple_claims(&key, &claims, witness);
                system.verify_multiple_claims(&claims, &proof)
            };
            run(0).unwrap();
            assert!(run(1).is_err(), "height {n}");
        }
    }

    #[test]
    #[should_panic(expected = "preprocessed trace height")]
    fn mismatched_preprocessed_height_panics() {
        let commitment_parameters = CommitmentParameters {
            log_blowup: 1,
            cap_height: 0,
        };
        let fri_parameters = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 64,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
        };
        let config = GoldilocksBlake3Config::new(commitment_parameters, fri_parameters);
        let (system, _key) = System::new(config, [LookupAir::new(Preprocessed, vec![])]);
        // The main trace has 8 rows but the preprocessed trace has 4. This
        // must panic instead of silently truncating the lookup rows.
        let trace =
            RowMajorMatrix::new(vec![<Val as p3_field::PrimeCharacteristicRing>::ZERO; 8], 1);
        SystemWitness::from_stage_1(vec![trace], &system);
    }

    /// A zero with two transition-selector factors. The selector is the
    /// polynomial `X − g⁻¹`, so `IsTransition² · x · y` has degree `2n` on
    /// a trace of `n` rows, while its degree multiple is `2`: one quotient
    /// chunk of degree below `n` cannot hold its quotient. Either the system
    /// rejects the circuit at setup, or honest proofs of a satisfying trace
    /// (`x` marks row 0, `y` marks row 1, so `x · y` vanishes on every row)
    /// verify.
    #[test]
    fn transition_squared_is_rejected_or_proves() {
        let config = || {
            GoldilocksBlake3Config::new(
                CommitmentParameters {
                    log_blowup: 1,
                    cap_height: 0,
                },
                FriParameters {
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    num_queries: 64,
                    commit_proof_of_work_bits: 0,
                    query_proof_of_work_bits: 0,
                },
            )
        };
        let f = Val::from_usize;
        let inputs = || CircuitInputs {
            main_width: 2,
            constraints: vec![
                Expr::IsTransition * Expr::IsTransition * Expr::main(0) * Expr::main(1),
            ],
            ..Default::default()
        };
        let setup = std::panic::catch_unwind(|| System::new(config(), [inputs()]));
        let Ok((system, key)) = setup else {
            return;
        };
        for n in [4usize, 8] {
            let trace = RowMajorMatrix::new(
                (0..n)
                    .flat_map(|r| [f(usize::from(r == 0)), f(usize::from(r == 1))])
                    .collect(),
                2,
            );
            let witness = SystemWitness::from_stage_1(vec![trace], &system);
            let claims: Vec<&[Val]> = vec![];
            let proof = system.prove_multiple_claims(&key, &claims, witness);
            assert!(
                system.verify_multiple_claims(&claims, &proof).is_ok(),
                "honest proof rejected at height {n}"
            );
        }
    }
}

#[cfg(test)]
mod shared_inputs {
    use super::*;
    use crate::types::{CommitmentParameters, FriParameters, GoldilocksBlake3Config};
    use p3_goldilocks::Goldilocks;

    fn config() -> GoldilocksBlake3Config {
        GoldilocksBlake3Config::new(
            CommitmentParameters {
                log_blowup: 1,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 32,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
        )
    }

    fn circuit(k: u64) -> CircuitInputs<Goldilocks> {
        CircuitInputs {
            main_width: 1,
            constraints: vec![
                Expr::main(0) - Expr::preprocessed(0) * Expr::Const(Goldilocks::new(k)),
            ],
            ..Default::default()
        }
    }

    /// Circuits given one shared fixed table through [`System::new_shared`]
    /// hold that allocation and prove the same bytes as circuits given
    /// copies through [`System::new`].
    #[test]
    fn new_shared_matches_owned_copies() {
        let rows = 1usize << 13;
        let table = std::sync::Arc::new(RowMajorMatrix::new(
            (0..rows * 2)
                .map(|i| Goldilocks::new(i as u64 * 7 + 1))
                .collect(),
            2,
        ));
        let circuits = 3u64;
        let (owned, owned_key) = System::new(
            config(),
            (1..=circuits).map(|k| CircuitInputs {
                preprocessed: Some(RowMajorMatrix::clone(&table)),
                ..circuit(k)
            }),
        );
        let (shared, shared_key) = System::new_shared(
            config(),
            (1..=circuits).map(|k| SharedCircuitInputs {
                inputs: circuit(k),
                preprocessed: Some(std::sync::Arc::clone(&table)),
            }),
        );
        assert_eq!(owned.vk_digest, shared.vk_digest);
        for circuit in &shared.circuits {
            assert!(std::sync::Arc::ptr_eq(
                circuit.preprocessed.as_ref().unwrap(),
                &table
            ));
        }
        let traces = || {
            (1..=circuits)
                .map(|k| {
                    RowMajorMatrix::new(
                        table
                            .rows()
                            .map(|mut row| row.next().unwrap() * Goldilocks::new(k))
                            .collect(),
                        1,
                    )
                })
                .collect::<Vec<_>>()
        };
        let no_claims: &[&[Val<GoldilocksBlake3Config>]] = &[];
        let prove = |system: &System<GoldilocksBlake3Config>, key| {
            let witness = SystemWitness::from_stage_1(traces(), system);
            let proof = system.prove_multiple_claims(key, no_claims, witness);
            system.verify_multiple_claims(no_claims, &proof).unwrap();
            proof.to_bytes().unwrap()
        };
        assert_eq!(prove(&owned, &owned_key), prove(&shared, &shared_key));
    }

    /// Tables are shared only when their values match, even if an entry's
    /// recorded digest equals that of a different table.
    #[test]
    fn shared_fixed_tables_require_equal_values() {
        let rows = 1usize << 13;
        let table = |offset: u64| {
            RowMajorMatrix::new(
                (0..rows as u64 * 2)
                    .map(|i| Goldilocks::new(i + offset))
                    .collect::<Vec<_>>(),
                2,
            )
        };
        let mut seen = Vec::new();
        let first = share_preprocessed_matrix(&mut seen, table(0));
        assert!(std::sync::Arc::ptr_eq(
            &first,
            &share_preprocessed_matrix(&mut seen, table(0))
        ));
        assert!(std::sync::Arc::ptr_eq(
            &first,
            &share_preprocessed_arc(&mut seen, std::sync::Arc::new(table(0)))
        ));

        let other = table(1);
        seen[0].1 = matrix_content_digest(&other);
        let separate = share_preprocessed_matrix(&mut seen, other);
        assert!(!std::sync::Arc::ptr_eq(&first, &separate));
        assert_eq!(*separate, table(1));
        seen.truncate(1);
        let separate = share_preprocessed_arc(&mut seen, std::sync::Arc::new(table(1)));
        assert!(!std::sync::Arc::ptr_eq(&first, &separate));
        assert!(std::sync::Arc::ptr_eq(
            &first,
            &share_preprocessed_arc(&mut seen, std::sync::Arc::clone(&first))
        ));
    }

    #[test]
    #[ignore = "timing; run explicitly"]
    fn shared_fixed_table_clone_and_digest_timing() {
        let rows = 1usize << 24;
        let width = 83;
        let values: Vec<Goldilocks> = (0..rows * width)
            .into_par_iter()
            .map(|i| Goldilocks::new(i as u64 * 0x9e37_79b9))
            .collect();
        let matrix = std::sync::Arc::new(RowMajorMatrix::new(values, width));
        let started = std::time::Instant::now();
        let copy = RowMajorMatrix::clone(&matrix);
        let cloned = started.elapsed();
        let started = std::time::Instant::now();
        let digest = matrix_content_digest(&copy);
        eprintln!(
            "2^24x83 table: clone {:.3}s, digest {:.3}s ({:x?})",
            cloned.as_secs_f64(),
            started.elapsed().as_secs_f64(),
            &digest[..4]
        );
    }
}
