//! Disk-backed, BLAKE3-verified cache for compiled [`System`] definitions and
//! preprocessed [`ProverKey`] commitments (Merkle trees, low-degree extensions,
//! and retained `1×` preprocessed traces).
//!
//! # Layout and durability
//!
//! Each entry is keyed by a deterministic 256-bit BLAKE3 digest (`<hex>`) of
//! the cache format version, protocol/PCS/FRI configuration parameters,
//! canonical verifying-key digest (`vk_digest`), and preprocessed trace
//! contents (or caller-supplied key in lazy mode), and stored under `cache_dir`
//! as:
//! - `<hex>.meta` — versioned header, BLAKE3 payload MAC, compiled circuits,
//!   preprocessed commitment roots, matrix layouts, and file digests; published
//!   **last** via atomic temp-file rename so readers never observe partial
//!   writes.
//! - `<hex>.merkle` — contiguous raw `[u8; 32]` Merkle digest layers read and
//!   verified in one sequential pass (present iff any circuit has a
//!   preprocessed trace).
//! - `<hex>.lde` — contiguous canonical little-endian `u64` rows of each
//!   bit-reversed preprocessed LDE matrix; on warm loads exceeding the
//!   in-memory threshold (or whenever disk spilling is enabled) this file is
//!   opened read-only and wrapped directly in [`SpilledMatrix`] handles with
//!   zero LDE bytes copied into RAM.
//! - `<hex>.orig` — contiguous canonical little-endian `u64` rows of retained
//!   `1×` preprocessed traces needed for zero-FFT lookup evaluation (or
//!   caller-keyed retained loads).
//!
//! All data formats are canonical and backend-independent: an entry written by
//! the CPU backend can be warm-loaded by the CUDA backend and vice versa, with
//! bit-exact `vk_digest`, `preprocessed_commit`, and proof parity.

use std::any::{Any, TypeId};
use std::ffi::OsStr;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;
#[cfg(feature = "cuda")]
use std::sync::atomic::AtomicBool;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "cuda")]
use std::sync::{Mutex, OnceLock};

use bincode::config::{Configuration, Fixint, LittleEndian, standard};
use bincode::serde::{decode_from_slice, encode_to_vec};
#[cfg(feature = "cuda")]
use p3_commit::Mmcs as _;
#[cfg(not(feature = "cuda"))]
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{ExtensionField, Field, PrimeField64, TwoAdicField};
#[cfg(feature = "cuda")]
use p3_matrix::Dimensions;
#[cfg(not(feature = "cuda"))]
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::{Matrix, dense::RowMajorMatrix};
use p3_maybe_rayon::prelude::*;
use p3_symmetric::MerkleCap;
use serde::{Deserialize, Serialize};

use crate::config::{PcsData, ProofConfig, ProtocolVersion, Val as ConfigVal};
#[cfg(feature = "cuda")]
use crate::cuda::hiding_mmcs::MAX_DEVICE_LEAF_ROW_BYTES_ZK;
#[cfg(feature = "cuda")]
use crate::cuda::mmcs::{
    CudaCommitMmcs, CudaMatrixSource, CudaMmcsData, HybridMerkleTree, MAX_DEVICE_LEAF_ROW_BYTES,
};
#[cfg(feature = "cuda")]
use crate::cuda::{
    CudaDft, CudaLde, CudaMixedMerkleTree, PendingResidentLdeBatch, device_memory_info,
    host_spill_headroom, minimum_free_bytes, resident_keep_budget,
};
#[cfg(feature = "cuda")]
use crate::p3_adapter::blake3_simd;
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::p3_adapter::fri_batching::FriBatching;
#[cfg(not(feature = "cuda"))]
use crate::p3_adapter::spill::SpillableCacheSnapshot;
#[cfg(feature = "cuda")]
use crate::p3_adapter::spill::build_merkle_digests_from_height_hashes;
use crate::p3_adapter::spill::{
    MerkleDigests, STREAM_BLOCK_BYTES, SpillFile, SpillPackWriter, SpilledMatrix,
};
#[cfg(not(feature = "cuda"))]
use crate::p3_adapter::spill_zk::HidingSpillableCacheSnapshot;
#[cfg(feature = "cuda")]
use crate::p3_adapter::zk::preprocessed_salt_seed;
use crate::system::{
    Circuit, CircuitInputs, ProverKey, System, compile_circuit_input,
    compute_vk_digest_with_domain, extension_params, validate_config_for_setup, vk_domain_for,
};
use crate::traits::{ExtensionModulus, ExtensionOf, Pcs};
use crate::types::{
    FriParameters, GoldilocksBlake3Config, GoldilocksBlake3V6Config, GoldilocksBlake3V6Fp2Config,
    GoldilocksBlake3V6ZkConfig, GoldilocksBlake3V6ZkFp2Config, GoldilocksV6Config,
    GoldilocksV6ZkConfig, Val,
};

/// Environment variable that opts [`System::new`] and
/// [`System::new_without_preprocessed`] into automatic disk caching when set
/// to a non-empty directory path.
pub const PREPROC_CACHE_DIR_ENV: &str = "MULTI_STARK_PREPROC_CACHE_DIR";

/// Optional environment variable configuring [`CacheMode`] for
/// [`ProverKeyCache::from_env`] (`"full"` or `"compact"` / `"no-lde"` /
/// `"compact-no-lde"`). Defaults to [`CacheMode::Full`].
pub const PREPROC_CACHE_MODE_ENV: &str = "MULTI_STARK_PREPROC_CACHE_MODE";

/// Current on-disk cache format version. Any incompatible change to the cache
/// manifest or artifact encoding must increment this version.
pub const CACHE_FORMAT_VERSION: u32 = 2;

const CACHE_MAGIC: [u8; 8] = *b"MSTKPKC\0";
const META_HEADER_LEN: usize = 8 + 4 + 32;
const META_HEADER_LEN_U64: u64 = 8 + 4 + 32;
const MAX_META_BYTES: u64 = 512 << 20;
const MAX_MERKLE_LAYERS: usize = 64;
const SAMPLE_WINDOW_BYTES: u64 = 64 << 10;
const MATRIX_HASH_CHUNK_ELEMS: usize = 1 << 18;
const WRITE_CHUNK_ELEMS: usize = 1 << 20;
const VERIFY_READ_BUF_BYTES: usize = 4 << 20;
const DEFAULT_FULL_VERIFY_THRESHOLD_BYTES: u64 = 64 << 20;
const DEFAULT_IN_MEMORY_LOAD_THRESHOLD_BYTES: u64 = 64 << 20;

const KEY_DOMAIN: &str = "multi-stark/prover-cache/key/v1";
const CONFIG_FP_DOMAIN: &str = "multi-stark/prover-cache/config/v1";
const META_MAC_DOMAIN: &str = "multi-stark/prover-cache/meta/v1";
const MERKLE_HASH_DOMAIN: &str = "multi-stark/prover-cache/merkle/v1";
const LDE_HASH_DOMAIN: &str = "multi-stark/prover-cache/lde/v1";
const LDE_SAMPLE_DOMAIN: &str = "multi-stark/prover-cache/lde-sample/v1";
const ORIG_HASH_DOMAIN: &str = "multi-stark/prover-cache/orig/v1";
const ORIG_SAMPLE_DOMAIN: &str = "multi-stark/prover-cache/orig-sample/v1";
const PREP_MATRIX_DOMAIN: &str = "multi-stark/prover-cache/prep-matrix/v1";

static TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Integrity verification policy for large LDE / original-trace cache files on
/// warm loads.
///
/// Metadata (`.meta`) and Merkle digest trees (`.merkle`, including exact
/// `MerkleCap` checks) are **always** 100% BLAKE3-verified on every load
/// regardless of mode.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CacheVerifyMode {
    /// Verifies 100% of every byte in `.lde` and `.orig` whenever the file size
    /// is at most `full_verify_threshold_bytes` (default `64 MiB`), and
    /// verifies exact file length plus head/tail/per-matrix boundary BLAKE3
    /// digests for larger NVMe-backed files so multi-gigabyte loads stay
    /// instant.
    Auto,
    /// Verifies 100% of every byte in `.lde` and `.orig` via streaming BLAKE3
    /// regardless of file size.
    Full,
    /// Always uses exact file length plus head/tail/per-matrix boundary BLAKE3
    /// verification for `.lde` and `.orig` (still verifying 100% of `.meta`
    /// and `.merkle`).
    SampledLargeFiles,
}

/// Result status returned by cache-backed [`System`] / [`ProverKey`] setup.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CacheOutcome {
    /// Loaded a verified cache entry from disk without recomputing LDEs or
    /// Merkle trees.
    Hit,
    /// No cache entry existed for this key; computed fresh artifacts and
    /// persisted them atomically.
    Miss,
    /// An existing cache entry failed validation or integrity checks; recomputed
    /// fresh artifacts and atomically replaced the corrupted entry.
    RebuiltAfterCorruption,
}

/// Persistence policy for preprocessed LDE matrices in [`ProverKeyCache`].
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum CacheMode {
    /// Persist full bit-reversed LDE matrices (`.lde`), `1×` original traces
    /// (`.orig`), Merkle digest trees (`.merkle`), and metadata (`.meta`).
    /// Warm loads perform zero NTTs and zero Merkle hashing.
    #[default]
    Full,
    /// Skip persisting the expanded `.lde` file (4×–32× larger than `.orig`)
    /// and persist only `1×` original traces (`.orig`), Merkle digest trees
    /// (`.merkle`), and metadata (`.meta`).
    ///
    /// On warm loads, LDEs are recomputed on the fly from the cached `1×`
    /// `.orig` traces while skipping circuit compilation, preprocessed witness
    /// generation, and the entire Merkle commit tree.
    CompactNoLde,
}

impl CacheMode {
    /// Parses a mode string (`"full"`, `"compact"`, `"no-lde"`,
    /// `"compact-no-lde"`, case-insensitive).
    pub fn from_env_str(value: &str) -> Option<Self> {
        match value.trim().to_ascii_lowercase().as_str() {
            "full" => Some(Self::Full),
            "compact" | "no-lde" | "no_lde" | "compact-no-lde" | "compact_no_lde" => {
                Some(Self::CompactNoLde)
            }
            _ => None,
        }
    }

    /// Reads [`PREPROC_CACHE_MODE_ENV`], defaulting to [`Self::Full`].
    pub fn from_env() -> Self {
        std::env::var(PREPROC_CACHE_MODE_ENV)
            .ok()
            .and_then(|v| Self::from_env_str(&v))
            .unwrap_or_default()
    }
}

/// Content-addressed disk cache for compiled [`System`]s and preprocessed
/// [`ProverKey`]s.
#[derive(Clone, Debug)]
pub struct ProverKeyCache {
    cache_dir: PathBuf,
    mode: CacheMode,
    verify_mode: CacheVerifyMode,
    full_verify_threshold_bytes: u64,
    in_memory_load_threshold_bytes: u64,
}

impl ProverKeyCache {
    /// Creates a cache rooted at `cache_dir`. The directory is created lazily
    /// on the first cold write.
    pub fn new(cache_dir: impl Into<PathBuf>) -> Self {
        Self {
            cache_dir: cache_dir.into(),
            mode: CacheMode::Full,
            verify_mode: CacheVerifyMode::Auto,
            full_verify_threshold_bytes: DEFAULT_FULL_VERIFY_THRESHOLD_BYTES,
            in_memory_load_threshold_bytes: DEFAULT_IN_MEMORY_LOAD_THRESHOLD_BYTES,
        }
    }

    /// Creates a cache from [`PREPROC_CACHE_DIR_ENV`] if the environment
    /// variable is set to a non-empty path, honoring [`PREPROC_CACHE_MODE_ENV`].
    pub fn from_env() -> Option<Self> {
        let val = std::env::var_os(PREPROC_CACHE_DIR_ENV);
        Self::from_env_value(val.as_deref()).map(|c| c.with_mode(CacheMode::from_env()))
    }

    fn from_env_value(val: Option<&OsStr>) -> Option<Self> {
        val.filter(|v| !v.is_empty()).map(Self::new)
    }

    /// Configures whether `.lde` matrices are persisted ([`CacheMode::Full`])
    /// or recomputed on load from persisted `1×` `.orig` traces
    /// ([`CacheMode::CompactNoLde`]).
    pub const fn with_mode(mut self, mode: CacheMode) -> Self {
        self.mode = mode;
        self
    }

    /// Returns the configured [`CacheMode`].
    pub const fn mode(&self) -> CacheMode {
        self.mode
    }

    /// Configures how `.lde` and `.orig` files are integrity-checked on load.
    pub const fn with_verify_mode(mut self, mode: CacheVerifyMode) -> Self {
        self.verify_mode = mode;
        self
    }

    /// Configures the byte-size threshold below which [`CacheVerifyMode::Auto`]
    /// performs a full streaming BLAKE3 pass over `.lde` and `.orig`.
    pub const fn with_full_verify_threshold_bytes(mut self, bytes: u64) -> Self {
        self.full_verify_threshold_bytes = bytes;
        self
    }

    /// Configures the maximum total LDE byte size that warm loads read into
    /// RAM when disk spilling is disabled on the [`ProofConfig`]. Entries
    /// larger than this threshold (or whenever `spill_dir` is set) remain
    /// zero-copy disk-backed via read-only [`SpilledMatrix`] handles.
    pub const fn with_in_memory_load_threshold_bytes(mut self, bytes: u64) -> Self {
        self.in_memory_load_threshold_bytes = bytes;
        self
    }

    /// Returns the root directory of this cache.
    pub fn cache_dir(&self) -> &Path {
        &self.cache_dir
    }

    /// Path of the `.meta` manifest file for `key`.
    pub fn entry_meta_path(&self, key: &[u8; 32]) -> PathBuf {
        self.cache_dir.join(format!("{}.meta", hex_encode(key)))
    }

    /// Path of the `.merkle` digest-layers file for `key`.
    pub fn entry_merkle_path(&self, key: &[u8; 32]) -> PathBuf {
        self.cache_dir.join(format!("{}.merkle", hex_encode(key)))
    }

    /// Path of the `.lde` packed LDE matrices file for `key`.
    pub fn entry_lde_path(&self, key: &[u8; 32]) -> PathBuf {
        self.cache_dir.join(format!("{}.lde", hex_encode(key)))
    }

    /// Path of the `.orig` retained `1×` preprocessed traces file for `key`.
    pub fn entry_orig_path(&self, key: &[u8; 32]) -> PathBuf {
        self.cache_dir.join(format!("{}.orig", hex_encode(key)))
    }

    /// Builds a [`System`] and [`ProverKey`] retaining preprocessed matrices on
    /// [`System`], loading from or saving to this cache.
    pub fn new_system<SC: CacheableProofConfig>(
        &self,
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val>>>,
    ) -> (System<SC>, ProverKey<SC>) {
        let (system, key, _) = self.new_system_with_outcome(config, inputs, true);
        (system, key)
    }

    /// Builds a [`System`] and [`ProverKey`] without retaining preprocessed
    /// matrices on [`System`], loading from or saving to this cache.
    pub fn new_system_without_preprocessed<SC: CacheableProofConfig>(
        &self,
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val>>>,
    ) -> (System<SC>, ProverKey<SC>) {
        let (system, key, _) = self.new_system_with_outcome(config, inputs, false);
        (system, key)
    }

    /// Builds a [`System`] and [`ProverKey`] using content-addressed caching
    /// and returns whether the call was a cache hit, cold miss, or rebuild
    /// after detecting a corrupted entry.
    pub fn new_system_with_outcome<SC: CacheableProofConfig>(
        &self,
        config: SC,
        inputs: impl IntoIterator<Item: Into<CircuitInputs<Val>>>,
        retain_preprocessed: bool,
    ) -> (System<SC>, ProverKey<SC>, CacheOutcome) {
        let (is_zk, max_quotient_degree, min_zk_height) = validate_config_for_setup(&config);
        let params = extension_params::<SC>();
        let raw_inputs: Vec<CircuitInputs<Val>> = inputs.into_iter().map(Into::into).collect();

        // Compile all circuits in parallel on multi-circuit systems to speed up
        // both cache-key calculation and cold misses.
        let compiled: Vec<(Circuit<Val>, Option<RowMajorMatrix<Val>>)> = if raw_inputs.len() > 1 {
            raw_inputs
                .into_par_iter()
                .enumerate()
                .map(|(i, input)| {
                    compile_circuit_input(
                        i,
                        input,
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    )
                })
                .collect()
        } else {
            raw_inputs
                .into_iter()
                .enumerate()
                .map(|(i, input)| {
                    compile_circuit_input(
                        i,
                        input,
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    )
                })
                .collect()
        };

        let mut circuits = Vec::with_capacity(compiled.len());
        let mut preprocessed_mats = Vec::with_capacity(compiled.len());
        for (circuit, preprocessed) in compiled {
            circuits.push(circuit);
            preprocessed_mats.push(preprocessed);
        }

        let vk_digest = compute_vk_digest_with_domain::<Val, SC::Challenge>(
            &circuits,
            vk_domain_for(config.protocol_version()),
        );
        let config_fp = config.cache_config_fingerprint();
        let cache_key = compute_content_cache_key(
            &config_fp,
            &vk_digest,
            &circuits,
            &preprocessed_mats,
            retain_preprocessed,
        );

        let required_orig: Vec<Option<usize>> = circuits
            .iter()
            .zip(&preprocessed_mats)
            .filter_map(|(c, mat)| {
                mat.as_ref().map(|m| {
                    (!retain_preprocessed && c.graph.lookup_prefix_uses_preprocessed())
                        .then_some(m.height())
                })
            })
            .collect();

        let meta_existed = self.entry_meta_path(&cache_key).exists();
        match self.try_load_entry(
            &config,
            &cache_key,
            &config_fp,
            Some(&vk_digest),
            &required_orig,
            false,
        ) {
            Ok(Some((mut loaded_circuits, preprocessed_indices, commit, data, _loaded_orig))) => {
                if retain_preprocessed {
                    let mut shared_prep = Vec::new();
                    for (circuit, mat) in loaded_circuits.iter_mut().zip(preprocessed_mats) {
                        circuit.preprocessed = mat.map(|m| {
                            crate::system::share_preprocessed_matrix(&mut shared_prep, m)
                        });
                    }
                }
                let system = System {
                    config,
                    circuits: loaded_circuits,
                    preprocessed_commit: commit,
                    preprocessed_indices,
                    vk_digest,
                    vk_digest_64: [0u8; 64],
                };
                return (
                    system,
                    ProverKey {
                        preprocessed_data: data,
                    },
                    CacheOutcome::Hit,
                );
            }
            Ok(None) => {}
            Err(err) => {
                tracing::warn!(
                    cache_dir = %self.cache_dir.display(),
                    key = %hex_encode(&cache_key),
                    error = %err,
                    "prover-key cache entry invalid or corrupted; rebuilding"
                );
            }
        }

        let prewritten_orig = if self.mode == CacheMode::CompactNoLde {
            match self.write_prewritten_orig(&cache_key, &preprocessed_mats) {
                Ok(pre) => pre,
                Err(err) => {
                    tracing::warn!(
                        cache_dir = %self.cache_dir.display(),
                        key = %hex_encode(&cache_key),
                        error = %err,
                        "failed to pre-write 1x preprocessed traces for compact cache"
                    );
                    None
                }
            }
        } else {
            None
        };

        let (system, key) =
            System::finish_compiled(config, circuits, preprocessed_mats, retain_preprocessed);
        let expected_orig_heights: Vec<Option<usize>> = system
            .circuits
            .iter()
            .zip(&system.preprocessed_indices)
            .filter_map(|(c, idx)| {
                idx.map(|_| {
                    (self.mode == CacheMode::CompactNoLde
                        || (!retain_preprocessed && c.graph.lookup_prefix_uses_preprocessed()))
                    .then_some(c.preprocessed_height)
                })
            })
            .collect();

        if let Err(err) = self.save_entry(
            &system,
            &key,
            &cache_key,
            &config_fp,
            &expected_orig_heights,
            prewritten_orig,
        ) {
            tracing::warn!(
                cache_dir = %self.cache_dir.display(),
                key = %hex_encode(&cache_key),
                error = %err,
                "failed to persist prover-key cache entry"
            );
        }

        let outcome = if meta_existed {
            CacheOutcome::RebuiltAfterCorruption
        } else {
            CacheOutcome::Miss
        };
        (system, key, outcome)
    }

    /// Lazy caller-keyed cache lookup/build retaining preprocessed matrices on
    /// [`System`]. On a warm hit, `build_inputs` is **not** invoked.
    ///
    /// The caller is responsible for ensuring `caller_key` changes whenever the
    /// circuit definitions or preprocessed trace contents returned by
    /// `build_inputs` change; protocol/PCS/FRI configuration parameters are
    /// mixed into the cache key automatically.
    pub fn get_or_build<SC, I>(
        &self,
        config: SC,
        caller_key: &[u8],
        build_inputs: impl FnOnce() -> I,
    ) -> (System<SC>, ProverKey<SC>, CacheOutcome)
    where
        SC: CacheableProofConfig,
        I: IntoIterator<Item: Into<CircuitInputs<Val>>>,
    {
        self.get_or_build_inner(config, caller_key, true, build_inputs)
    }

    /// Lazy caller-keyed cache lookup/build without retaining preprocessed
    /// matrices on [`System`]. On a warm hit, `build_inputs` is **not**
    /// invoked, skipping both `1×` preprocessed matrix generation and `LDE +`
    /// Merkle setup.
    ///
    /// The caller is responsible for ensuring `caller_key` changes whenever the
    /// circuit definitions or preprocessed trace contents returned by
    /// `build_inputs` change; protocol/PCS/FRI configuration parameters are
    /// mixed into the cache key automatically.
    pub fn get_or_build_without_preprocessed<SC, I>(
        &self,
        config: SC,
        caller_key: &[u8],
        build_inputs: impl FnOnce() -> I,
    ) -> (System<SC>, ProverKey<SC>, CacheOutcome)
    where
        SC: CacheableProofConfig,
        I: IntoIterator<Item: Into<CircuitInputs<Val>>>,
    {
        self.get_or_build_inner(config, caller_key, false, build_inputs)
    }

    fn get_or_build_inner<SC, I>(
        &self,
        config: SC,
        caller_key: &[u8],
        retain_preprocessed: bool,
        build_inputs: impl FnOnce() -> I,
    ) -> (System<SC>, ProverKey<SC>, CacheOutcome)
    where
        SC: CacheableProofConfig,
        I: IntoIterator<Item: Into<CircuitInputs<Val>>>,
    {
        let (is_zk, max_quotient_degree, min_zk_height) = validate_config_for_setup(&config);
        let config_fp = config.cache_config_fingerprint();
        let cache_key = compute_caller_cache_key(&config_fp, caller_key, retain_preprocessed);
        let meta_existed = self.entry_meta_path(&cache_key).exists();

        match self.try_load_entry(
            &config,
            &cache_key,
            &config_fp,
            None,
            &[],
            retain_preprocessed,
        ) {
            Ok(Some((mut circuits, preprocessed_indices, commit, data, loaded_orig))) => {
                if retain_preprocessed {
                    let mut shared_prep = Vec::new();
                    let mut orig_iter = loaded_orig.into_iter();
                    for (circuit, slot) in circuits.iter_mut().zip(&preprocessed_indices) {
                        if slot.is_some() {
                            circuit.preprocessed = orig_iter.next().flatten().map(|m| {
                                crate::system::share_preprocessed_matrix(&mut shared_prep, m)
                            });
                        }
                    }
                }
                let vk_digest = compute_vk_digest_with_domain::<Val, SC::Challenge>(
                    &circuits,
                    vk_domain_for(config.protocol_version()),
                );
                let system = System {
                    config,
                    circuits,
                    preprocessed_commit: commit,
                    preprocessed_indices,
                    vk_digest,
                    vk_digest_64: [0u8; 64],
                };
                return (
                    system,
                    ProverKey {
                        preprocessed_data: data,
                    },
                    CacheOutcome::Hit,
                );
            }
            Ok(None) => {}
            Err(err) => {
                tracing::warn!(
                    cache_dir = %self.cache_dir.display(),
                    key = %hex_encode(&cache_key),
                    error = %err,
                    "caller-keyed prover-key cache entry invalid or corrupted; rebuilding"
                );
            }
        }

        let params = extension_params::<SC>();
        let raw_inputs: Vec<CircuitInputs<Val>> =
            build_inputs().into_iter().map(Into::into).collect();
        let compiled: Vec<(Circuit<Val>, Option<RowMajorMatrix<Val>>)> = if raw_inputs.len() > 1 {
            raw_inputs
                .into_par_iter()
                .enumerate()
                .map(|(i, input)| {
                    compile_circuit_input(
                        i,
                        input,
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    )
                })
                .collect()
        } else {
            raw_inputs
                .into_iter()
                .enumerate()
                .map(|(i, input)| {
                    compile_circuit_input(
                        i,
                        input,
                        &params,
                        is_zk,
                        max_quotient_degree,
                        min_zk_height,
                    )
                })
                .collect()
        };

        let mut circuits = Vec::with_capacity(compiled.len());
        let mut preprocessed_mats = Vec::with_capacity(compiled.len());
        for (circuit, preprocessed) in compiled {
            circuits.push(circuit);
            preprocessed_mats.push(preprocessed);
        }

        let prewritten_orig = if self.mode == CacheMode::CompactNoLde {
            match self.write_prewritten_orig(&cache_key, &preprocessed_mats) {
                Ok(pre) => pre,
                Err(err) => {
                    tracing::warn!(
                        cache_dir = %self.cache_dir.display(),
                        key = %hex_encode(&cache_key),
                        error = %err,
                        "failed to pre-write 1x preprocessed traces for compact cache"
                    );
                    None
                }
            }
        } else {
            None
        };

        let (system, key) =
            System::finish_compiled(config, circuits, preprocessed_mats, retain_preprocessed);
        let expected_orig_heights: Vec<Option<usize>> = system
            .circuits
            .iter()
            .zip(&system.preprocessed_indices)
            .filter_map(|(c, idx)| {
                idx.map(|_| {
                    (self.mode == CacheMode::CompactNoLde
                        || retain_preprocessed
                        || c.graph.lookup_prefix_uses_preprocessed())
                    .then_some(c.preprocessed_height)
                })
            })
            .collect();

        if let Err(err) = self.save_entry(
            &system,
            &key,
            &cache_key,
            &config_fp,
            &expected_orig_heights,
            prewritten_orig,
        ) {
            tracing::warn!(
                cache_dir = %self.cache_dir.display(),
                key = %hex_encode(&cache_key),
                error = %err,
                "failed to persist caller-keyed prover-key cache entry"
            );
        }

        let outcome = if meta_existed {
            CacheOutcome::RebuiltAfterCorruption
        } else {
            CacheOutcome::Miss
        };
        (system, key, outcome)
    }

    fn should_verify_full(&self, file_len: u64) -> bool {
        match self.verify_mode {
            CacheVerifyMode::Full => true,
            CacheVerifyMode::SampledLargeFiles => false,
            CacheVerifyMode::Auto => file_len <= self.full_verify_threshold_bytes,
        }
    }

    #[allow(clippy::type_complexity)]
    fn try_load_entry<SC: CacheableProofConfig>(
        &self,
        config: &SC,
        expected_key: &[u8; 32],
        expected_config_fp: &[u8; 32],
        expected_vk_digest: Option<&[u8; 32]>,
        required_orig_heights: &[Option<usize>],
        materialize_orig_matrices: bool,
    ) -> io::Result<
        Option<(
            Vec<Circuit<Val>>,
            Vec<Option<usize>>,
            Option<MerkleCap<Val, [u8; 32]>>,
            Option<PcsData<SC>>,
            Vec<Option<RowMajorMatrix<Val>>>,
        )>,
    > {
        let meta_path = self.entry_meta_path(expected_key);
        let meta_file = match File::open(&meta_path) {
            Ok(file) => file,
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(err),
        };

        let meta_len = meta_file.metadata()?.len();
        if !(META_HEADER_LEN_U64..=MAX_META_BYTES).contains(&meta_len) {
            return Err(invalid_data("cache metadata length out of bounds"));
        }
        let meta_len_usize = u64_to_usize(meta_len, "cache metadata length")?;
        let mut meta_bytes = Vec::with_capacity(meta_len_usize);
        BufReader::new(meta_file).read_to_end(&mut meta_bytes)?;
        if meta_bytes.len() < META_HEADER_LEN {
            return Err(invalid_data("cache metadata truncated"));
        }
        if meta_bytes[..8] != CACHE_MAGIC {
            return Err(invalid_data("cache metadata magic mismatch"));
        }
        let version = u32::from_le_bytes(meta_bytes[8..12].try_into().unwrap());
        if version != CACHE_FORMAT_VERSION {
            return Err(invalid_data("cache format version mismatch"));
        }
        let stored_mac: [u8; 32] = meta_bytes[12..44].try_into().unwrap();
        let payload_bytes = &meta_bytes[44..];
        let computed_mac = blake3::derive_key(META_MAC_DOMAIN, payload_bytes);
        if stored_mac != computed_mac {
            return Err(invalid_data("cache metadata BLAKE3 MAC mismatch"));
        }

        let (payload, decoded_len): (CacheMetaPayload, usize) =
            decode_from_slice(payload_bytes, bincode_config())
                .map_err(|err| invalid_data(format!("cache metadata decode failed: {err}")))?;
        if decoded_len != payload_bytes.len() {
            return Err(invalid_data("trailing bytes in cache metadata payload"));
        }
        if &payload.cache_key != expected_key {
            return Err(invalid_data("cache metadata key mismatch"));
        }
        if &payload.config_fingerprint != expected_config_fp {
            return Err(invalid_data("cache metadata config fingerprint mismatch"));
        }
        if payload.protocol_version != config.protocol_version() {
            return Err(invalid_data("cache metadata protocol version mismatch"));
        }
        if let Some(expected_vk) = expected_vk_digest
            && &payload.vk_digest != expected_vk
        {
            return Err(invalid_data("cache metadata vk_digest mismatch"));
        }

        let d = extension_params::<SC>().degree;
        if payload.preprocessed_indices.len() != payload.circuits.len() {
            return Err(invalid_data("preprocessed_indices length mismatch"));
        }
        let mut expected_prep_dims = Vec::new();
        let mut expected_slot = 0usize;
        let is_zk = config.is_zk();
        let max_quotient_degree = config.max_quotient_degree();
        let min_zk_height = if is_zk {
            1usize << config.min_log_degree()
        } else {
            0
        };
        for (circuit, &slot) in payload.circuits.iter().zip(&payload.preprocessed_indices) {
            if circuit.preprocessed.is_some() {
                return Err(invalid_data(
                    "cache metadata unexpectedly carried raw matrix",
                ));
            }
            circuit
                .check_well_formed(d)
                .map_err(|msg| invalid_data(format!("cached circuit malformed: {msg}")))?;
            if circuit.quotient_degree_for(is_zk) > max_quotient_degree {
                return Err(invalid_data(
                    "cached circuit exceeds PCS max_quotient_degree",
                ));
            }
            match slot {
                Some(idx)
                    if idx == expected_slot
                        && circuit.preprocessed_height > 0
                        && circuit.preprocessed_width > 0 =>
                {
                    if is_zk && circuit.preprocessed_height < min_zk_height {
                        return Err(invalid_data("cached circuit below v6-zk min height"));
                    }
                    expected_slot += 1;
                    expected_prep_dims.push((
                        circuit.preprocessed_height,
                        circuit.preprocessed_width,
                        circuit.graph.lookup_prefix_uses_preprocessed(),
                    ));
                }
                None if circuit.preprocessed_height == 0 && circuit.preprocessed_width == 0 => {}
                _ => return Err(invalid_data("cached preprocessed_indices inconsistent")),
            }
        }

        let recomputed_vk = compute_vk_digest_with_domain::<Val, SC::Challenge>(
            &payload.circuits,
            vk_domain_for(config.protocol_version()),
        );
        if recomputed_vk != payload.vk_digest {
            return Err(invalid_data(
                "cached circuits vk_digest verification failed",
            ));
        }

        let Some(prep_meta) = payload.preprocessed else {
            if !expected_prep_dims.is_empty() {
                return Err(invalid_data("cache missing preprocessed artifacts"));
            }
            return Ok(Some((
                payload.circuits,
                payload.preprocessed_indices,
                None,
                None,
                Vec::new(),
            )));
        };

        if expected_prep_dims.is_empty() {
            return Err(invalid_data("cache has unexpected preprocessed artifacts"));
        }
        if prep_meta.salt_seed.is_some() != is_zk {
            return Err(invalid_data(
                "cache salt_seed presence disagrees with config",
            ));
        }
        if prep_meta.lde_matrices.len() != expected_prep_dims.len()
            || prep_meta.orig_matrices.len() != expected_prep_dims.len()
        {
            return Err(invalid_data("cached matrix count mismatch"));
        }

        let lde_shift = config.log_blowup() + usize::from(is_zk);
        let mut max_lde_height = 0usize;
        let mut total_lde_bytes = 0u64;
        if !prep_meta.has_lde && prep_meta.lde_file_len != 0 {
            return Err(invalid_data(
                "compact cache metadata declared nonzero .lde file length",
            ));
        }
        for (slot, (&(orig_h, orig_w, uses_prep_lookup), lde_entry)) in expected_prep_dims
            .iter()
            .zip(&prep_meta.lde_matrices)
            .enumerate()
        {
            let lde_shift_u32 = u32::try_from(lde_shift)
                .map_err(|err| invalid_data(format!("blowup shift overflow: {err}")))?;
            let expected_lde_h = orig_h
                .checked_shl(lde_shift_u32)
                .ok_or_else(|| invalid_data("LDE height overflow"))?;
            let entry_h = u64_to_usize(lde_entry.height, "LDE height")?;
            let entry_w = u64_to_usize(lde_entry.width, "LDE width")?;
            if entry_h != expected_lde_h || entry_w != orig_w {
                return Err(invalid_data("cached LDE matrix dimensions mismatch"));
            }
            if prep_meta.has_lde {
                validate_matrix_bounds(lde_entry, prep_meta.lde_file_len)?;
            }
            let mat_bytes = lde_entry
                .height
                .checked_mul(lde_entry.width)
                .and_then(|elems| elems.checked_mul(8))
                .ok_or_else(|| invalid_data("LDE byte size overflow"))?;
            total_lde_bytes = total_lde_bytes
                .checked_add(mat_bytes)
                .ok_or_else(|| invalid_data("total LDE byte size overflow"))?;
            max_lde_height = max_lde_height.max(entry_h);

            let orig_needed = !prep_meta.has_lde
                || materialize_orig_matrices
                || required_orig_heights.get(slot).copied().flatten().is_some()
                || (!materialize_orig_matrices
                    && required_orig_heights.is_empty()
                    && uses_prep_lookup);
            match &prep_meta.orig_matrices[slot] {
                Some(orig_entry) => {
                    let oh = u64_to_usize(orig_entry.height, "orig height")?;
                    let ow = u64_to_usize(orig_entry.width, "orig width")?;
                    if oh != orig_h || ow != orig_w {
                        return Err(invalid_data("cached orig matrix dimensions mismatch"));
                    }
                    validate_matrix_bounds(orig_entry, prep_meta.orig_file_len)?;
                }
                None if orig_needed => {
                    return Err(invalid_data("cache missing required 1x original trace"));
                }
                None => {}
            }
        }

        // Load and 100% BLAKE3-verify Merkle digest layers.
        let merkle_path = self.entry_merkle_path(expected_key);
        let digests = load_and_verify_merkle(&merkle_path, &prep_meta)?;
        let commit = MerkleCap::new(prep_meta.commit_roots.clone());
        if digests.cap(config.cache_cap_height()).roots() != commit.roots() {
            return Err(invalid_data("cached Merkle cap does not match digest tree"));
        }
        let max_log_lde_height = p3_util::log2_strict_usize(max_lde_height);
        if !config.validate_commitment_cap(&commit, max_log_lde_height) {
            return Err(invalid_data("cached commitment cap invalid for config"));
        }

        // Open and verify `.lde` when present (Full mode); CompactNoLde entries
        // omit `.lde` on disk and recompute LDEs from verified 1× `.orig`.
        let lde_file = if prep_meta.has_lde {
            let lde_path = self.entry_lde_path(expected_key);
            let lde_file_raw = File::open(&lde_path)?;
            let actual_lde_len = lde_file_raw.metadata()?.len();
            if actual_lde_len != prep_meta.lde_file_len {
                return Err(invalid_data("cached .lde file length mismatch"));
            }
            let lde_sample = compute_sample_blake3(
                &lde_file_raw,
                prep_meta.lde_file_len,
                &prep_meta.lde_matrices,
                LDE_SAMPLE_DOMAIN,
            )?;
            if lde_sample != prep_meta.lde_sample_blake3 {
                return Err(invalid_data("cached .lde sample BLAKE3 mismatch"));
            }
            if self.should_verify_full(prep_meta.lde_file_len) {
                let full_hash = compute_file_full_blake3(&lde_file_raw, LDE_HASH_DOMAIN)?;
                if full_hash != prep_meta.lde_file_blake3 {
                    return Err(invalid_data("cached .lde full BLAKE3 mismatch"));
                }
            }
            Some(SpillFile::from_readonly_file(lde_file_raw))
        } else {
            None
        };

        // Open and verify `.orig` if present (mandatory for CompactNoLde).
        let any_orig = prep_meta.orig_matrices.iter().any(Option::is_some);
        if !prep_meta.has_lde && !any_orig {
            return Err(invalid_data("compact cache entry missing .orig artifacts"));
        }
        let orig_file = if any_orig {
            let orig_path = self.entry_orig_path(expected_key);
            let orig_file_raw = File::open(&orig_path)?;
            let actual_orig_len = orig_file_raw.metadata()?.len();
            if actual_orig_len != prep_meta.orig_file_len {
                return Err(invalid_data("cached .orig file length mismatch"));
            }
            let present_origs: Vec<CachedMatrixEntry> =
                prep_meta.orig_matrices.iter().flatten().cloned().collect();
            let orig_sample = compute_sample_blake3(
                &orig_file_raw,
                prep_meta.orig_file_len,
                &present_origs,
                ORIG_SAMPLE_DOMAIN,
            )?;
            if orig_sample != prep_meta.orig_sample_blake3 {
                return Err(invalid_data("cached .orig sample BLAKE3 mismatch"));
            }
            if self.should_verify_full(prep_meta.orig_file_len) {
                let full_hash = compute_file_full_blake3(&orig_file_raw, ORIG_HASH_DOMAIN)?;
                if full_hash != prep_meta.orig_file_blake3 {
                    return Err(invalid_data("cached .orig full BLAKE3 mismatch"));
                }
            }
            Some(SpillFile::from_readonly_file(orig_file_raw))
        } else {
            None
        };

        let materialized_origs = if materialize_orig_matrices {
            let mut out = Vec::with_capacity(prep_meta.orig_matrices.len());
            for entry in &prep_meta.orig_matrices {
                if let (Some(entry), Some(file)) = (entry, &orig_file) {
                    let sp = entry_to_spilled_matrix(Arc::clone(file), entry)?;
                    out.push(Some(sp.read_all()));
                } else {
                    out.push(None);
                }
            }
            out
        } else {
            Vec::new()
        };

        let load_in_memory = config.cache_spill_dir().is_none()
            && total_lde_bytes <= self.in_memory_load_threshold_bytes;

        let loaded = Box::new(LoadedPreprocessedArtifacts {
            digests,
            salt_seed: prep_meta.salt_seed,
            lde_file,
            lde_matrices: prep_meta.lde_matrices,
            orig_file,
            orig_matrices: prep_meta.orig_matrices,
            load_in_memory,
            spill_fallback_dir: self.cache_dir.clone(),
        });
        let pcs_data = config.load_preprocessed_data(loaded)?;

        Ok(Some((
            payload.circuits,
            payload.preprocessed_indices,
            Some(commit),
            Some(pcs_data),
            materialized_origs,
        )))
    }

    fn write_prewritten_orig(
        &self,
        cache_key: &[u8; 32],
        preprocessed_mats: &[Option<RowMajorMatrix<Val>>],
    ) -> io::Result<Option<PrewrittenOrig>> {
        if !preprocessed_mats.iter().any(Option::is_some) {
            return Ok(None);
        }
        fs::create_dir_all(&self.cache_dir)?;
        let pid = std::process::id();
        let seq = TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
        let hex = hex_encode(cache_key);
        let temp_path = self.cache_dir.join(format!("{hex}.orig.tmp.{pid}.{seq}"));
        let guard = TempFileGuard::new(vec![temp_path.clone()]);

        let mut writer = StreamingHashWriter::create(&temp_path, ORIG_HASH_DOMAIN)?;
        let mut scratch = Vec::new();
        let mut entries = Vec::new();
        for mat in preprocessed_mats.iter().flatten() {
            entries.push(Some(write_host_matrix(&mut writer, mat, &mut scratch)?));
        }
        let (file_len, file_blake3) = writer.finish()?;
        let present: Vec<CachedMatrixEntry> = entries.iter().flatten().cloned().collect();
        let sample_blake3 = {
            let f = File::open(&temp_path)?;
            compute_sample_blake3(&f, file_len, &present, ORIG_SAMPLE_DOMAIN)?
        };
        Ok(Some(PrewrittenOrig {
            temp_path,
            entries,
            file_len,
            file_blake3,
            sample_blake3,
            guard,
        }))
    }

    fn save_entry<SC: CacheableProofConfig>(
        &self,
        system: &System<SC>,
        key: &ProverKey<SC>,
        cache_key: &[u8; 32],
        config_fp: &[u8; 32],
        expected_orig_heights: &[Option<usize>],
        mut prewritten_orig: Option<PrewrittenOrig>,
    ) -> io::Result<()> {
        fs::create_dir_all(&self.cache_dir)?;

        let pid = std::process::id();
        let seq = TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
        let hex = hex_encode(cache_key);
        let orig_temp_path = prewritten_orig.as_ref().map_or_else(
            || self.cache_dir.join(format!("{hex}.orig.tmp.{pid}.{seq}")),
            |pre| pre.temp_path.clone(),
        );
        let temp_paths = TempEntryPaths {
            meta: self.cache_dir.join(format!("{hex}.meta.tmp.{pid}.{seq}")),
            merkle: self.cache_dir.join(format!("{hex}.merkle.tmp.{pid}.{seq}")),
            lde: self.cache_dir.join(format!("{hex}.lde.tmp.{pid}.{seq}")),
            orig: orig_temp_path,
        };
        let mut guard = TempFileGuard::new(vec![
            temp_paths.meta.clone(),
            temp_paths.merkle.clone(),
            temp_paths.lde.clone(),
            temp_paths.orig.clone(),
        ]);
        if let Some(pre) = &mut prewritten_orig {
            // Cleanup of `pre.temp_path` is now owned by `guard`.
            pre.guard.disarm();
        }

        let save_lde = self.mode == CacheMode::Full;
        let save_orig = prewritten_orig.is_none();

        let preprocessed_meta = match (&system.preprocessed_commit, &key.preprocessed_data) {
            (Some(commit), Some(data)) => {
                let saved = system.config.persist_preprocessed_data(
                    data,
                    commit,
                    expected_orig_heights,
                    &temp_paths,
                    save_lde,
                    save_orig,
                )?;
                let (orig_matrices, orig_file_len, orig_file_blake3, orig_sample_blake3) =
                    if let Some(pre) = prewritten_orig {
                        (
                            pre.entries,
                            pre.file_len,
                            pre.file_blake3,
                            pre.sample_blake3,
                        )
                    } else {
                        (
                            saved.orig_matrices,
                            saved.orig_file_len,
                            saved.orig_file_blake3,
                            saved.orig_sample_blake3,
                        )
                    };
                Some((
                    CachedPreprocessedMeta {
                        has_lde: save_lde,
                        commit_roots: commit.roots().to_vec(),
                        salt_seed: saved.salt_seed,
                        lde_matrices: saved.lde_matrices,
                        orig_matrices,
                        lde_file_len: saved.lde_file_len,
                        lde_file_blake3: saved.lde_file_blake3,
                        lde_sample_blake3: saved.lde_sample_blake3,
                        orig_file_len,
                        orig_file_blake3,
                        orig_sample_blake3,
                        merkle_file_len: saved.merkle_file_len,
                        merkle_file_blake3: saved.merkle_file_blake3,
                        merkle_num_layers: saved.merkle_num_layers,
                        merkle_arity_schedule: saved.merkle_arity_schedule,
                        merkle_layer_lens: saved.merkle_layer_lens,
                    },
                    orig_file_len > 0,
                ))
            }
            (None, None) => None,
            _ => return Err(invalid_data("inconsistent preprocessed commit/data state")),
        };

        let circuits_meta: Vec<Circuit<Val>> = system
            .circuits
            .iter()
            .map(clone_circuit_without_preprocessed)
            .collect();

        let (has_prep, has_orig, prep_meta_opt) = match preprocessed_meta {
            Some((meta, any_orig)) => (true, any_orig, Some(meta)),
            None => (false, false, None),
        };

        let payload = CacheMetaPayload {
            cache_key: *cache_key,
            config_fingerprint: *config_fp,
            protocol_version: system.config.protocol_version(),
            vk_digest: system.vk_digest,
            preprocessed_indices: system.preprocessed_indices.clone(),
            circuits: circuits_meta,
            preprocessed: prep_meta_opt,
        };
        let payload_bytes = encode_to_vec(&payload, bincode_config())
            .map_err(|err| invalid_data(format!("cache metadata encode failed: {err}")))?;
        let mac = blake3::derive_key(META_MAC_DOMAIN, &payload_bytes);

        {
            let file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&temp_paths.meta)?;
            let mut writer = BufWriter::new(file);
            writer.write_all(&CACHE_MAGIC)?;
            writer.write_all(&CACHE_FORMAT_VERSION.to_le_bytes())?;
            writer.write_all(&mac)?;
            writer.write_all(&payload_bytes)?;
            writer.flush()?;
        }

        // Atomic publish order: data artifacts first, `.meta` commit point LAST.
        if has_prep {
            if save_lde {
                fs::rename(&temp_paths.lde, self.entry_lde_path(cache_key))?;
            }
            if has_orig {
                fs::rename(&temp_paths.orig, self.entry_orig_path(cache_key))?;
            }
            fs::rename(&temp_paths.merkle, self.entry_merkle_path(cache_key))?;
        }
        fs::rename(&temp_paths.meta, self.entry_meta_path(cache_key))?;
        if has_prep && !save_lde {
            let _ = fs::remove_file(self.entry_lde_path(cache_key));
        }
        guard.disarm();
        Ok(())
    }
}

struct PrewrittenOrig {
    temp_path: PathBuf,
    entries: Vec<Option<CachedMatrixEntry>>,
    file_len: u64,
    file_blake3: [u8; 32],
    sample_blake3: [u8; 32],
    guard: TempFileGuard,
}

/// Internal temp-file paths allocated for an atomic cache write.
#[doc(hidden)]
pub struct TempEntryPaths {
    meta: PathBuf,
    merkle: PathBuf,
    lde: PathBuf,
    orig: PathBuf,
}

/// Internal description of freshly persisted preprocessed artifacts.
#[doc(hidden)]
pub struct SavedPreprocessedArtifacts {
    lde_matrices: Vec<CachedMatrixEntry>,
    orig_matrices: Vec<Option<CachedMatrixEntry>>,
    lde_file_len: u64,
    lde_file_blake3: [u8; 32],
    lde_sample_blake3: [u8; 32],
    orig_file_len: u64,
    orig_file_blake3: [u8; 32],
    orig_sample_blake3: [u8; 32],
    merkle_file_len: u64,
    merkle_file_blake3: [u8; 32],
    merkle_num_layers: u64,
    merkle_arity_schedule: Vec<u64>,
    merkle_layer_lens: Vec<u64>,
    salt_seed: Option<[u8; 32]>,
}

/// Internal bundle of verified on-disk preprocessed artifacts ready for backend
/// reconstruction.
#[doc(hidden)]
pub struct LoadedPreprocessedArtifacts {
    digests: MerkleDigests,
    salt_seed: Option<[u8; 32]>,
    lde_file: Option<Arc<SpillFile>>,
    lde_matrices: Vec<CachedMatrixEntry>,
    orig_file: Option<Arc<SpillFile>>,
    orig_matrices: Vec<Option<CachedMatrixEntry>>,
    load_in_memory: bool,
    spill_fallback_dir: PathBuf,
}

/// Trait implemented by Goldilocks [`ProofConfig`] types supported by
/// [`ProverKeyCache`].
pub trait CacheableProofConfig:
    ProofConfig<Pcs: Pcs<F = Val, Commitment = MerkleCap<Val, [u8; 32]>>> + Sized + 'static
{
    /// Deterministic 256-bit fingerprint of all protocol, PCS, FRI, and domain
    /// parameters affecting compiled circuits or preprocessed commitments.
    fn cache_config_fingerprint(&self) -> [u8; 32];

    /// Merkle cap height configured on this backend.
    fn cache_cap_height(&self) -> usize;

    /// Disk spill directory configured on this backend, if any.
    fn cache_spill_dir(&self) -> Option<&Path>;

    #[doc(hidden)]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts>;

    #[doc(hidden)]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>>;
}

#[derive(Clone, Serialize, Deserialize)]
struct CachedMatrixEntry {
    offset: u64,
    height: u64,
    width: u64,
}

#[derive(Serialize, Deserialize)]
struct CachedPreprocessedMeta {
    has_lde: bool,
    commit_roots: Vec<[u8; 32]>,
    salt_seed: Option<[u8; 32]>,
    lde_matrices: Vec<CachedMatrixEntry>,
    orig_matrices: Vec<Option<CachedMatrixEntry>>,
    lde_file_len: u64,
    lde_file_blake3: [u8; 32],
    lde_sample_blake3: [u8; 32],
    orig_file_len: u64,
    orig_file_blake3: [u8; 32],
    orig_sample_blake3: [u8; 32],
    merkle_file_len: u64,
    merkle_file_blake3: [u8; 32],
    merkle_num_layers: u64,
    merkle_arity_schedule: Vec<u64>,
    merkle_layer_lens: Vec<u64>,
}

#[derive(Serialize, Deserialize)]
struct CacheMetaPayload {
    cache_key: [u8; 32],
    config_fingerprint: [u8; 32],
    protocol_version: ProtocolVersion,
    vk_digest: [u8; 32],
    preprocessed_indices: Vec<Option<usize>>,
    circuits: Vec<Circuit<Val>>,
    preprocessed: Option<CachedPreprocessedMeta>,
}

struct TempFileGuard {
    paths: Vec<PathBuf>,
    armed: bool,
}

impl TempFileGuard {
    const fn new(paths: Vec<PathBuf>) -> Self {
        Self { paths, armed: true }
    }

    const fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if self.armed {
            for path in &self.paths {
                let _ = fs::remove_file(path);
            }
        }
    }
}

struct StreamingHashWriter {
    writer: BufWriter<File>,
    hasher: blake3::Hasher,
    bytes_written: u64,
}

impl StreamingHashWriter {
    fn create(path: &Path, domain: &str) -> io::Result<Self> {
        let file = OpenOptions::new().create_new(true).write(true).open(path)?;
        Ok(Self {
            writer: BufWriter::with_capacity(4 << 20, file),
            hasher: blake3::Hasher::new_derive_key(domain),
            bytes_written: 0,
        })
    }

    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        if bytes.is_empty() {
            return Ok(());
        }
        self.hasher.update(bytes);
        self.writer.write_all(bytes)?;
        self.bytes_written = self
            .bytes_written
            .checked_add(usize_to_u64(bytes.len(), "write length")?)
            .ok_or_else(|| invalid_data("cache file size overflow"))?;
        Ok(())
    }

    fn finish(mut self) -> io::Result<(u64, [u8; 32])> {
        self.writer.flush()?;
        Ok((self.bytes_written, *self.hasher.finalize().as_bytes()))
    }
}

const fn bincode_config() -> Configuration<LittleEndian, Fixint> {
    standard().with_little_endian().with_fixed_int_encoding()
}

fn invalid_data(msg: impl Into<Box<dyn std::error::Error + Send + Sync>>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg)
}

fn usize_to_u64(v: usize, label: &str) -> io::Result<u64> {
    u64::try_from(v).map_err(|err| invalid_data(format!("{label} exceeds u64: {err}")))
}

fn u64_to_usize(v: u64, label: &str) -> io::Result<usize> {
    usize::try_from(v).map_err(|err| invalid_data(format!("{label} exceeds usize: {err}")))
}

fn hex_encode(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

fn clone_circuit_without_preprocessed(c: &Circuit<Val>) -> Circuit<Val> {
    Circuit {
        graph: c.graph.clone(),
        main_width: c.main_width,
        preprocessed: None,
        preprocessed_width: c.preprocessed_width,
        preprocessed_height: c.preprocessed_height,
        num_lookups: c.num_lookups,
        stage_2_width: c.stage_2_width,
        num_publics: c.num_publics,
        lookup_group_size: c.lookup_group_size,
        constraint_count: c.constraint_count,
        max_constraint_degree: c.max_constraint_degree,
    }
}

fn hash_u64(hasher: &mut blake3::Hasher, value: usize) {
    let v = u64::try_from(value).expect("usize exceeds u64");
    hasher.update(&v.to_le_bytes());
}

fn hash_domain_tag(hasher: &mut blake3::Hasher, domain: Blake3Domain) {
    let tag: u8 = match domain {
        Blake3Domain::Plain => 0,
        Blake3Domain::MerkleLeaf => 1,
        Blake3Domain::MerkleCompress => 2,
        Blake3Domain::TranscriptSingle => 3,
        Blake3Domain::TranscriptBatch => 4,
        Blake3Domain::VerifyingKey => 5,
        Blake3Domain::ZkMerkleLeaf => 6,
        Blake3Domain::ZkMerkleCompress => 7,
        Blake3Domain::ZkTranscriptSingle => 8,
        Blake3Domain::ZkTranscriptBatch => 9,
        Blake3Domain::ZkVerifyingKey => 10,
    };
    hasher.update(&[tag]);
}

#[allow(clippy::too_many_arguments)]
fn compute_goldilocks_config_fingerprint<SC: ProofConfig>(
    config: &SC,
    challenger_seed: &[u8],
    cap_height: usize,
    fri_parameters: FriParameters,
    fri_batching: Option<FriBatching>,
    leaf_domain: Blake3Domain,
    compress_domain: Blake3Domain,
) -> [u8; 32]
where
    SC::Challenge: ExtensionOf<Val>,
{
    let mut h = blake3::Hasher::new_derive_key(CONFIG_FP_DOMAIN);
    let version_tag: u8 = match config.protocol_version() {
        ProtocolVersion::V5 => 5,
        ProtocolVersion::V6 => 6,
        ProtocolVersion::V6Zk => 7,
        ProtocolVersion::V7 => 8,
        ProtocolVersion::V7Zk => 9,
    };
    h.update(&[version_tag]);
    hash_u64(&mut h, <SC::Challenge as ExtensionOf<Val>>::D);
    let modulus = <SC::Challenge as ExtensionOf<Val>>::MODULUS;
    h.update(&[modulus.tag()]);
    if let ExtensionModulus::Binomial { w } = modulus {
        h.update(&w.as_canonical_u64().to_le_bytes());
    }
    hash_u64(&mut h, challenger_seed.len());
    h.update(challenger_seed);
    hash_u64(&mut h, config.log_blowup());
    hash_u64(&mut h, cap_height);
    hash_u64(&mut h, config.max_log_degree());
    hash_u64(&mut h, config.max_log_quotient_domain());
    hash_u64(&mut h, config.max_quotient_degree());
    hash_u64(&mut h, config.min_log_degree());
    hash_u64(&mut h, config.zk_randomizer_width());
    h.update(&[
        u8::from(config.omit_unused_next_row_openings()),
        u8::from(config.omit_inactive_preprocessed_openings()),
    ]);
    hash_u64(&mut h, fri_parameters.log_final_poly_len);
    hash_u64(&mut h, fri_parameters.max_log_arity);
    hash_u64(&mut h, fri_parameters.num_queries);
    hash_u64(&mut h, fri_parameters.commit_proof_of_work_bits);
    hash_u64(&mut h, fri_parameters.query_proof_of_work_bits);
    let batching_tag: u8 = match fri_batching {
        None => 0,
        Some(FriBatching::Horner) => 1,
        Some(FriBatching::Tensor) => 2,
    };
    h.update(&[batching_tag]);
    hash_domain_tag(&mut h, leaf_domain);
    hash_domain_tag(&mut h, compress_domain);
    *h.finalize().as_bytes()
}

fn hash_preprocessed_matrix(mat: &RowMajorMatrix<Val>) -> [u8; 32] {
    let chunk_digests: Vec<[u8; 32]> = mat
        .values
        .par_chunks(MATRIX_HASH_CHUNK_ELEMS)
        .map(|chunk| {
            let mut h = blake3::Hasher::new();
            let mut buf = [0u8; 8 * 512];
            for sub in chunk.chunks(512) {
                let bytes = &mut buf[..sub.len() * 8];
                let (slots, _) = bytes.as_chunks_mut::<8>();
                for (dst, elem) in slots.iter_mut().zip(sub) {
                    *dst = elem.as_canonical_u64().to_le_bytes();
                }
                h.update(bytes);
            }
            *h.finalize().as_bytes()
        })
        .collect();
    let mut h = blake3::Hasher::new_derive_key(PREP_MATRIX_DOMAIN);
    hash_u64(&mut h, mat.height());
    hash_u64(&mut h, mat.width());
    hash_u64(&mut h, chunk_digests.len());
    h.update(chunk_digests.as_flattened());
    *h.finalize().as_bytes()
}

fn compute_content_cache_key(
    config_fp: &[u8; 32],
    vk_digest: &[u8; 32],
    circuits: &[Circuit<Val>],
    preprocessed_mats: &[Option<RowMajorMatrix<Val>>],
    retain_preprocessed: bool,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(KEY_DOMAIN);
    h.update(&CACHE_FORMAT_VERSION.to_le_bytes());
    h.update(config_fp);
    h.update(&[0u8]); // Content-addressed mode.
    h.update(vk_digest);
    hash_u64(&mut h, circuits.len());
    for (circuit, mat_opt) in circuits.iter().zip(preprocessed_mats) {
        if let Some(mat) = mat_opt {
            let retain_1x = !retain_preprocessed && circuit.graph.lookup_prefix_uses_preprocessed();
            h.update(&[1u8, u8::from(retain_1x)]);
            hash_u64(&mut h, mat.height());
            hash_u64(&mut h, mat.width());
            h.update(&hash_preprocessed_matrix(mat));
        } else {
            h.update(&[0u8]);
        }
    }
    *h.finalize().as_bytes()
}

fn compute_caller_cache_key(
    config_fp: &[u8; 32],
    caller_key: &[u8],
    retain_preprocessed: bool,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(KEY_DOMAIN);
    h.update(&CACHE_FORMAT_VERSION.to_le_bytes());
    h.update(config_fp);
    h.update(&[1u8, u8::from(retain_preprocessed)]); // Caller-keyed mode.
    hash_u64(&mut h, caller_key.len());
    h.update(caller_key);
    *h.finalize().as_bytes()
}

fn pack_field_slice_le(elems: &[Val], scratch: &mut Vec<u8>) -> usize {
    let byte_len = elems.len() * size_of::<u64>();
    if scratch.len() < byte_len {
        scratch.resize(byte_len, 0);
    }
    let dst = &mut scratch[..byte_len];
    if elems.len() >= 4096 {
        dst.par_chunks_exact_mut(8)
            .zip(elems.par_iter())
            .for_each(|(out, elem)| {
                out.copy_from_slice(&elem.as_canonical_u64().to_le_bytes());
            });
    } else {
        let (out_chunks, _) = dst.as_chunks_mut::<8>();
        for (out, elem) in out_chunks.iter_mut().zip(elems) {
            *out = elem.as_canonical_u64().to_le_bytes();
        }
    }
    byte_len
}

fn write_host_matrix(
    writer: &mut StreamingHashWriter,
    mat: &RowMajorMatrix<Val>,
    scratch: &mut Vec<u8>,
) -> io::Result<CachedMatrixEntry> {
    let offset = writer.bytes_written;
    let height = usize_to_u64(mat.height(), "height")?;
    let width = usize_to_u64(mat.width(), "width")?;
    for chunk in mat.values.chunks(WRITE_CHUNK_ELEMS) {
        let byte_len = pack_field_slice_le(chunk, scratch);
        writer.write_all(&scratch[..byte_len])?;
    }
    Ok(CachedMatrixEntry {
        offset,
        height,
        width,
    })
}

fn write_spilled_matrix(
    writer: &mut StreamingHashWriter,
    spilled: &SpilledMatrix,
    scratch: &mut Vec<u8>,
) -> io::Result<CachedMatrixEntry> {
    let offset = writer.bytes_written;
    let height = spilled.height();
    let width = spilled.width();
    let row_bytes = spilled.row_bytes();
    if row_bytes > 0 && height > 0 {
        let chunk_rows = (STREAM_BLOCK_BYTES / row_bytes).clamp(1, height);
        for start in (0..height).step_by(chunk_rows) {
            let n_rows = (height - start).min(chunk_rows);
            let byte_len = n_rows
                .checked_mul(row_bytes)
                .ok_or_else(|| invalid_data("spilled chunk byte length overflow"))?;
            scratch.resize(byte_len, 0);
            spilled.read_raw_rows_into(start, n_rows, &mut scratch[..byte_len]);
            writer.write_all(&scratch[..byte_len])?;
        }
    }
    Ok(CachedMatrixEntry {
        offset,
        height: usize_to_u64(height, "height")?,
        width: usize_to_u64(width, "width")?,
    })
}

#[cfg(feature = "cuda")]
fn write_cuda_lde(
    writer: &mut StreamingHashWriter,
    lde: &CudaLde,
    scratch: &mut Vec<u8>,
) -> io::Result<CachedMatrixEntry> {
    let offset = writer.bytes_written;
    let height = lde.height();
    let width = lde.width();
    let row_bytes = width
        .checked_mul(size_of::<u64>())
        .ok_or_else(|| invalid_data("LDE row byte length overflow"))?;
    if row_bytes > 0 && height > 0 {
        let chunk_rows = (STREAM_BLOCK_BYTES / row_bytes).clamp(1, height);
        let mut words = Vec::<u64>::new();
        for start in (0..height).step_by(chunk_rows) {
            let n_rows = (height - start).min(chunk_rows);
            let elems = n_rows
                .checked_mul(width)
                .ok_or_else(|| invalid_data("LDE chunk element count overflow"))?;
            words.resize(elems, 0);
            lde.copy_rows_to_host(start, n_rows, &mut words);
            let byte_len = elems
                .checked_mul(size_of::<u64>())
                .ok_or_else(|| invalid_data("LDE chunk byte length overflow"))?;
            if scratch.len() < byte_len {
                scratch.resize(byte_len, 0);
            }
            let dst = &mut scratch[..byte_len];
            if words.len() >= 4096 {
                dst.par_chunks_exact_mut(8)
                    .zip(words.par_iter())
                    .for_each(|(out, &w)| {
                        out.copy_from_slice(&Val::new(w).as_canonical_u64().to_le_bytes());
                    });
            } else {
                let (out_chunks, _) = dst.as_chunks_mut::<8>();
                for (out, &w) in out_chunks.iter_mut().zip(&words) {
                    *out = Val::new(w).as_canonical_u64().to_le_bytes();
                }
            }
            writer.write_all(&scratch[..byte_len])?;
        }
    }
    Ok(CachedMatrixEntry {
        offset,
        height: usize_to_u64(height, "height")?,
        width: usize_to_u64(width, "width")?,
    })
}

#[allow(clippy::type_complexity)]
fn write_merkle_digests(
    path: &Path,
    digests: &MerkleDigests,
) -> io::Result<(u64, [u8; 32], u64, Vec<u64>, Vec<u64>)> {
    let mut writer = StreamingHashWriter::create(path, MERKLE_HASH_DOMAIN)?;
    let mut layer_lens = Vec::with_capacity(digests.digest_layers.len());
    for layer in &digests.digest_layers {
        layer_lens.push(usize_to_u64(layer.len(), "Merkle layer length")?);
        writer.write_all(layer.as_flattened())?;
    }
    let (file_len, file_hash) = writer.finish()?;
    let arity_schedule: Vec<u64> = digests
        .arity_schedule
        .iter()
        .map(|&a| usize_to_u64(a, "Merkle arity"))
        .collect::<io::Result<_>>()?;
    let num_layers = usize_to_u64(digests.digest_layers.len(), "Merkle layer count")?;
    Ok((file_len, file_hash, num_layers, arity_schedule, layer_lens))
}

fn load_and_verify_merkle(path: &Path, meta: &CachedPreprocessedMeta) -> io::Result<MerkleDigests> {
    let num_layers = u64_to_usize(meta.merkle_num_layers, "Merkle layer count")?;
    if num_layers == 0
        || num_layers > MAX_MERKLE_LAYERS
        || meta.merkle_layer_lens.len() != num_layers
        || meta.merkle_arity_schedule.len() + 1 != num_layers
    {
        return Err(invalid_data("invalid cached Merkle tree shape"));
    }

    let mut expected_bytes = 0u64;
    let mut layer_lens = Vec::with_capacity(num_layers);
    for &len_u64 in &meta.merkle_layer_lens {
        if len_u64 == 0 {
            return Err(invalid_data("empty Merkle digest layer"));
        }
        let layer_bytes = len_u64
            .checked_mul(32)
            .ok_or_else(|| invalid_data("Merkle layer byte length overflow"))?;
        expected_bytes = expected_bytes
            .checked_add(layer_bytes)
            .ok_or_else(|| invalid_data("Merkle total byte length overflow"))?;
        layer_lens.push(u64_to_usize(len_u64, "Merkle layer length")?);
    }
    if expected_bytes != meta.merkle_file_len {
        return Err(invalid_data("Merkle metadata byte length inconsistent"));
    }

    let mut arity_schedule = Vec::with_capacity(meta.merkle_arity_schedule.len());
    for &arity_u64 in &meta.merkle_arity_schedule {
        if !(2..=1024).contains(&arity_u64) {
            return Err(invalid_data("invalid cached Merkle arity"));
        }
        arity_schedule.push(u64_to_usize(arity_u64, "Merkle arity")?);
    }

    let file = File::open(path)?;
    if file.metadata()?.len() != expected_bytes {
        return Err(invalid_data("cached .merkle file length mismatch"));
    }
    let mut reader = BufReader::with_capacity(4 << 20, file);
    let mut hasher = blake3::Hasher::new_derive_key(MERKLE_HASH_DOMAIN);
    let mut digest_layers = Vec::with_capacity(num_layers);
    for layer_len in layer_lens {
        let mut layer = vec![[0u8; 32]; layer_len];
        reader.read_exact(layer.as_flattened_mut())?;
        hasher.update(layer.as_flattened());
        digest_layers.push(layer);
    }
    if hasher.finalize().as_bytes() != &meta.merkle_file_blake3 {
        return Err(invalid_data("cached .merkle BLAKE3 hash mismatch"));
    }
    Ok(MerkleDigests {
        digest_layers,
        arity_schedule,
    })
}

fn validate_matrix_bounds(entry: &CachedMatrixEntry, file_len: u64) -> io::Result<()> {
    let elems = entry
        .height
        .checked_mul(entry.width)
        .ok_or_else(|| invalid_data("matrix element count overflow"))?;
    let bytes = elems
        .checked_mul(8)
        .ok_or_else(|| invalid_data("matrix byte length overflow"))?;
    let end = entry
        .offset
        .checked_add(bytes)
        .ok_or_else(|| invalid_data("matrix end offset overflow"))?;
    if end > file_len {
        return Err(invalid_data("cached matrix exceeds artifact file bounds"));
    }
    Ok(())
}

fn read_exact_at_file(file: &File, offset: u64, buf: &mut [u8]) -> io::Result<()> {
    if buf.is_empty() {
        return Ok(());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        file.read_exact_at(buf, offset)
    }
    #[cfg(not(unix))]
    {
        use io::{Seek, SeekFrom};
        let mut handle = file;
        handle.seek(SeekFrom::Start(offset))?;
        handle.read_exact(buf)
    }
}

fn compute_sample_blake3(
    file: &File,
    file_len: u64,
    entries: &[CachedMatrixEntry],
    domain: &str,
) -> io::Result<[u8; 32]> {
    let mut h = blake3::Hasher::new_derive_key(domain);
    h.update(&file_len.to_le_bytes());
    let mut buf = Vec::new();
    let window_u64 = file_len.min(SAMPLE_WINDOW_BYTES);
    let window = u64_to_usize(window_u64, "sample window")?;
    if window > 0 {
        buf.resize(window, 0);
        read_exact_at_file(file, 0, &mut buf)?;
        h.update(&buf);

        let tail_offset = file_len.saturating_sub(window_u64);
        read_exact_at_file(file, tail_offset, &mut buf)?;
        h.update(&buf);
    }
    for entry in entries {
        h.update(&entry.offset.to_le_bytes());
        h.update(&entry.height.to_le_bytes());
        h.update(&entry.width.to_le_bytes());
        let row_bytes = entry
            .width
            .checked_mul(8)
            .ok_or_else(|| invalid_data("sample row_bytes overflow"))?;
        let sample_row_bytes =
            u64_to_usize(row_bytes.min(SAMPLE_WINDOW_BYTES), "sample row bytes")?;
        if entry.height > 0 && sample_row_bytes > 0 {
            buf.resize(sample_row_bytes, 0);
            read_exact_at_file(file, entry.offset, &mut buf)?;
            h.update(&buf);
            if entry.height > 1 {
                let last_row_off = entry
                    .offset
                    .checked_add(
                        (entry.height - 1)
                            .checked_mul(row_bytes)
                            .ok_or_else(|| invalid_data("sample last row offset overflow"))?,
                    )
                    .ok_or_else(|| invalid_data("sample last row offset overflow"))?;
                read_exact_at_file(file, last_row_off, &mut buf)?;
                h.update(&buf);
            }
        }
    }
    Ok(*h.finalize().as_bytes())
}

fn compute_file_full_blake3(file: &File, domain: &str) -> io::Result<[u8; 32]> {
    let file_len = file.metadata()?.len();
    let mut h = blake3::Hasher::new_derive_key(domain);
    let mut buf = vec![0u8; VERIFY_READ_BUF_BYTES];
    let buf_len_u64 = usize_to_u64(buf.len(), "verify buffer length")?;
    let mut offset = 0u64;
    while offset < file_len {
        let remaining = file_len - offset;
        let to_read_u64 = remaining.min(buf_len_u64);
        let to_read = u64_to_usize(to_read_u64, "verify chunk length")?;
        read_exact_at_file(file, offset, &mut buf[..to_read])?;
        h.update(&buf[..to_read]);
        offset += to_read_u64;
    }
    Ok(*h.finalize().as_bytes())
}

fn entry_to_spilled_matrix(
    file: Arc<SpillFile>,
    entry: &CachedMatrixEntry,
) -> io::Result<SpilledMatrix> {
    let height = u64_to_usize(entry.height, "matrix height")?;
    let width = u64_to_usize(entry.width, "matrix width")?;
    Ok(SpilledMatrix::single(file, entry.offset, height, width))
}

#[cfg(not(feature = "cuda"))]
fn collect_missing_orig_heights<T>(
    retained: &[Option<T>],
    count: usize,
    expected_orig_heights: &[Option<usize>],
) -> Vec<(usize, usize)> {
    let mut missing = Vec::new();
    for idx in 0..count {
        if retained.get(idx).and_then(Option::as_ref).is_none()
            && let Some(Some(height)) = expected_orig_heights.get(idx)
        {
            missing.push((idx, *height));
        }
    }
    missing
}

#[cfg(not(feature = "cuda"))]
fn materialize_fallback_origs<SC: CacheableProofConfig>(
    config: &SC,
    data: &PcsData<SC>,
    count: usize,
    missing: &[(usize, usize)],
) -> io::Result<Vec<Option<RowMajorMatrix<Val>>>> {
    let mut fallbacks = vec![None; count];
    for &(idx, height) in missing {
        let mat = config
            .committed_trace(data, idx, height)
            .ok_or_else(|| invalid_data("backend could not materialize 1x trace"))?;
        fallbacks[idx] = Some(mat);
    }
    Ok(fallbacks)
}

#[cfg(not(feature = "cuda"))]
fn persist_cpu_spillable<SC: CacheableProofConfig>(
    config: &SC,
    data: &crate::p3_adapter::spill::SpillableMmcsData<RowMajorMatrix<Val>>,
    expected_orig_heights: &[Option<usize>],
    paths: &TempEntryPaths,
    save_lde: bool,
    save_orig: bool,
) -> io::Result<SavedPreprocessedArtifacts>
where
    SC::Pcs: Pcs<ProverData = crate::p3_adapter::spill::SpillableMmcsData<RowMajorMatrix<Val>>>,
{
    let fallback_origs = if save_orig {
        let (count, missing_origs) = data.with_cache_snapshot(|snapshot| match snapshot {
            SpillableCacheSnapshot::InMemory {
                leaves,
                retained_traces,
                ..
            } => (
                leaves.len(),
                collect_missing_orig_heights(retained_traces, leaves.len(), expected_orig_heights),
            ),
            SpillableCacheSnapshot::Spilled {
                matrices,
                original_traces,
                ..
            } => (
                matrices.len(),
                collect_missing_orig_heights(
                    original_traces,
                    matrices.len(),
                    expected_orig_heights,
                ),
            ),
        });
        // Materialize any missing 1x traces outside `with_cache_snapshot` so
        // `committed_trace` never re-locks `SpillableMmcsData` on the same thread.
        materialize_fallback_origs(config, data, count, &missing_origs)?
    } else {
        Vec::new()
    };

    data.with_cache_snapshot(|snapshot| {
        let mut scratch = Vec::new();
        let mut lde_writer = if save_lde {
            Some(StreamingHashWriter::create(&paths.lde, LDE_HASH_DOMAIN)?)
        } else {
            None
        };
        let (lde_matrices, digests, orig_entries, orig_len, orig_hash, orig_sample) = match snapshot
        {
            SpillableCacheSnapshot::InMemory {
                leaves,
                digests,
                retained_traces,
            } => {
                let mut lde_entries = Vec::with_capacity(leaves.len());
                for mat in leaves {
                    if let Some(writer) = &mut lde_writer {
                        lde_entries.push(write_host_matrix(writer, mat, &mut scratch)?);
                    } else {
                        lde_entries.push(CachedMatrixEntry {
                            offset: 0,
                            height: usize_to_u64(mat.height(), "height")?,
                            width: usize_to_u64(mat.width(), "width")?,
                        });
                    }
                }
                let (orig_entries, orig_len, orig_hash, orig_sample) = if save_orig {
                    write_orig_from_host(
                        leaves.len(),
                        retained_traces,
                        &fallback_origs,
                        &paths.orig,
                        &mut scratch,
                    )?
                } else {
                    (vec![None; leaves.len()], 0, [0u8; 32], [0u8; 32])
                };
                (
                    lde_entries,
                    digests,
                    orig_entries,
                    orig_len,
                    orig_hash,
                    orig_sample,
                )
            }
            SpillableCacheSnapshot::Spilled {
                matrices,
                digests,
                original_traces,
            } => {
                let mut lde_entries = Vec::with_capacity(matrices.len());
                for sp in matrices {
                    if let Some(writer) = &mut lde_writer {
                        lde_entries.push(write_spilled_matrix(writer, sp, &mut scratch)?);
                    } else {
                        lde_entries.push(CachedMatrixEntry {
                            offset: 0,
                            height: usize_to_u64(sp.height(), "height")?,
                            width: usize_to_u64(sp.width(), "width")?,
                        });
                    }
                }
                let (orig_entries, orig_len, orig_hash, orig_sample) = if save_orig {
                    write_orig_from_spilled(
                        matrices.len(),
                        original_traces,
                        &fallback_origs,
                        &paths.orig,
                        &mut scratch,
                    )?
                } else {
                    (vec![None; matrices.len()], 0, [0u8; 32], [0u8; 32])
                };
                (
                    lde_entries,
                    digests,
                    orig_entries,
                    orig_len,
                    orig_hash,
                    orig_sample,
                )
            }
        };

        let (lde_file_len, lde_file_blake3, lde_sample_blake3) = if let Some(writer) = lde_writer {
            let (len, hash) = writer.finish()?;
            let f = File::open(&paths.lde)?;
            let sample = compute_sample_blake3(&f, len, &lde_matrices, LDE_SAMPLE_DOMAIN)?;
            (len, hash, sample)
        } else {
            (0, [0u8; 32], [0u8; 32])
        };
        let (
            merkle_file_len,
            merkle_file_blake3,
            merkle_num_layers,
            merkle_arity_schedule,
            merkle_layer_lens,
        ) = write_merkle_digests(&paths.merkle, digests)?;

        Ok(SavedPreprocessedArtifacts {
            lde_matrices,
            orig_matrices: orig_entries,
            lde_file_len,
            lde_file_blake3,
            lde_sample_blake3,
            orig_file_len: orig_len,
            orig_file_blake3: orig_hash,
            orig_sample_blake3: orig_sample,
            merkle_file_len,
            merkle_file_blake3,
            merkle_num_layers,
            merkle_arity_schedule,
            merkle_layer_lens,
            salt_seed: None,
        })
    })
}

#[cfg(not(feature = "cuda"))]
fn persist_cpu_hiding<SC: CacheableProofConfig>(
    config: &SC,
    data: &crate::p3_adapter::spill_zk::HidingSpillableMmcsData<RowMajorMatrix<Val>>,
    expected_orig_heights: &[Option<usize>],
    paths: &TempEntryPaths,
    save_lde: bool,
    save_orig: bool,
) -> io::Result<SavedPreprocessedArtifacts>
where
    SC::Pcs:
        Pcs<ProverData = crate::p3_adapter::spill_zk::HidingSpillableMmcsData<RowMajorMatrix<Val>>>,
{
    let fallback_origs = if save_orig {
        let (count, missing_origs) = data.with_cache_snapshot(|snapshot| match snapshot {
            HidingSpillableCacheSnapshot::InMemory {
                leaves,
                retained_traces,
                ..
            } => (
                leaves.len(),
                collect_missing_orig_heights(retained_traces, leaves.len(), expected_orig_heights),
            ),
            HidingSpillableCacheSnapshot::Spilled {
                matrices,
                original_traces,
                ..
            } => (
                matrices.len(),
                collect_missing_orig_heights(
                    original_traces,
                    matrices.len(),
                    expected_orig_heights,
                ),
            ),
        });
        // Materialize any missing 1x traces outside `with_cache_snapshot` so
        // `committed_trace` never re-locks `HidingSpillableMmcsData` on the same thread.
        materialize_fallback_origs(config, data, count, &missing_origs)?
    } else {
        Vec::new()
    };

    data.with_cache_snapshot(|snapshot| {
        let mut scratch = Vec::new();
        let mut lde_writer = if save_lde {
            Some(StreamingHashWriter::create(&paths.lde, LDE_HASH_DOMAIN)?)
        } else {
            None
        };
        let (lde_matrices, digests, salt_seed, orig_entries, orig_len, orig_hash, orig_sample) =
            match snapshot {
                HidingSpillableCacheSnapshot::InMemory {
                    leaves,
                    digests,
                    salt_seed,
                    retained_traces,
                } => {
                    let mut lde_entries = Vec::with_capacity(leaves.len());
                    for mat in leaves {
                        if let Some(writer) = &mut lde_writer {
                            lde_entries.push(write_host_matrix(writer, mat, &mut scratch)?);
                        } else {
                            lde_entries.push(CachedMatrixEntry {
                                offset: 0,
                                height: usize_to_u64(mat.height(), "height")?,
                                width: usize_to_u64(mat.width(), "width")?,
                            });
                        }
                    }
                    let (orig_entries, orig_len, orig_hash, orig_sample) = if save_orig {
                        write_orig_from_host(
                            leaves.len(),
                            retained_traces,
                            &fallback_origs,
                            &paths.orig,
                            &mut scratch,
                        )?
                    } else {
                        (vec![None; leaves.len()], 0, [0u8; 32], [0u8; 32])
                    };
                    (
                        lde_entries,
                        digests,
                        salt_seed,
                        orig_entries,
                        orig_len,
                        orig_hash,
                        orig_sample,
                    )
                }
                HidingSpillableCacheSnapshot::Spilled {
                    matrices,
                    digests,
                    salt_seed,
                    original_traces,
                } => {
                    let mut lde_entries = Vec::with_capacity(matrices.len());
                    for sp in matrices {
                        if let Some(writer) = &mut lde_writer {
                            lde_entries.push(write_spilled_matrix(writer, sp, &mut scratch)?);
                        } else {
                            lde_entries.push(CachedMatrixEntry {
                                offset: 0,
                                height: usize_to_u64(sp.height(), "height")?,
                                width: usize_to_u64(sp.width(), "width")?,
                            });
                        }
                    }
                    let (orig_entries, orig_len, orig_hash, orig_sample) = if save_orig {
                        write_orig_from_spilled(
                            matrices.len(),
                            original_traces,
                            &fallback_origs,
                            &paths.orig,
                            &mut scratch,
                        )?
                    } else {
                        (vec![None; matrices.len()], 0, [0u8; 32], [0u8; 32])
                    };
                    (
                        lde_entries,
                        digests,
                        salt_seed,
                        orig_entries,
                        orig_len,
                        orig_hash,
                        orig_sample,
                    )
                }
            };

        let (lde_file_len, lde_file_blake3, lde_sample_blake3) = if let Some(writer) = lde_writer {
            let (len, hash) = writer.finish()?;
            let f = File::open(&paths.lde)?;
            let sample = compute_sample_blake3(&f, len, &lde_matrices, LDE_SAMPLE_DOMAIN)?;
            (len, hash, sample)
        } else {
            (0, [0u8; 32], [0u8; 32])
        };
        let (
            merkle_file_len,
            merkle_file_blake3,
            merkle_num_layers,
            merkle_arity_schedule,
            merkle_layer_lens,
        ) = write_merkle_digests(&paths.merkle, digests)?;

        Ok(SavedPreprocessedArtifacts {
            lde_matrices,
            orig_matrices: orig_entries,
            lde_file_len,
            lde_file_blake3,
            lde_sample_blake3,
            orig_file_len: orig_len,
            orig_file_blake3: orig_hash,
            orig_sample_blake3: orig_sample,
            merkle_file_len,
            merkle_file_blake3,
            merkle_num_layers,
            merkle_arity_schedule,
            merkle_layer_lens,
            salt_seed: Some(salt_seed),
        })
    })
}

#[cfg(not(feature = "cuda"))]
#[allow(clippy::type_complexity)]
fn write_orig_from_host(
    count: usize,
    retained_traces: &[Option<RowMajorMatrix<Val>>],
    fallback_origs: &[Option<RowMajorMatrix<Val>>],
    orig_path: &Path,
    scratch: &mut Vec<u8>,
) -> io::Result<(Vec<Option<CachedMatrixEntry>>, u64, [u8; 32], [u8; 32])> {
    let any_needed =
        retained_traces.iter().any(Option::is_some) || fallback_origs.iter().any(Option::is_some);
    if !any_needed {
        return Ok((vec![None; count], 0, [0u8; 32], [0u8; 32]));
    }
    let mut writer = StreamingHashWriter::create(orig_path, ORIG_HASH_DOMAIN)?;
    let mut entries = Vec::with_capacity(count);
    for idx in 0..count {
        if let Some(mat) = retained_traces
            .get(idx)
            .and_then(Option::as_ref)
            .or_else(|| fallback_origs.get(idx).and_then(Option::as_ref))
        {
            entries.push(Some(write_host_matrix(&mut writer, mat, scratch)?));
        } else {
            entries.push(None);
        }
    }
    let (file_len, file_hash) = writer.finish()?;
    let present: Vec<CachedMatrixEntry> = entries.iter().flatten().cloned().collect();
    let sample = {
        let f = File::open(orig_path)?;
        compute_sample_blake3(&f, file_len, &present, ORIG_SAMPLE_DOMAIN)?
    };
    Ok((entries, file_len, file_hash, sample))
}

#[cfg(not(feature = "cuda"))]
#[allow(clippy::type_complexity)]
fn write_orig_from_spilled(
    count: usize,
    original_traces: &[Option<SpilledMatrix>],
    fallback_origs: &[Option<RowMajorMatrix<Val>>],
    orig_path: &Path,
    scratch: &mut Vec<u8>,
) -> io::Result<(Vec<Option<CachedMatrixEntry>>, u64, [u8; 32], [u8; 32])> {
    let any_needed =
        original_traces.iter().any(Option::is_some) || fallback_origs.iter().any(Option::is_some);
    if !any_needed {
        return Ok((vec![None; count], 0, [0u8; 32], [0u8; 32]));
    }
    let mut writer = StreamingHashWriter::create(orig_path, ORIG_HASH_DOMAIN)?;
    let mut entries = Vec::with_capacity(count);
    for idx in 0..count {
        if let Some(Some(sp)) = original_traces.get(idx) {
            entries.push(Some(write_spilled_matrix(&mut writer, sp, scratch)?));
        } else if let Some(Some(mat)) = fallback_origs.get(idx) {
            entries.push(Some(write_host_matrix(&mut writer, mat, scratch)?));
        } else {
            entries.push(None);
        }
    }
    let (file_len, file_hash) = writer.finish()?;
    let present: Vec<CachedMatrixEntry> = entries.iter().flatten().cloned().collect();
    let sample = {
        let f = File::open(orig_path)?;
        compute_sample_blake3(&f, file_len, &present, ORIG_SAMPLE_DOMAIN)?
    };
    Ok((entries, file_len, file_hash, sample))
}

#[cfg(not(feature = "cuda"))]
fn compute_cpu_bitrev_lde(evals: RowMajorMatrix<Val>, added_bits: usize) -> RowMajorMatrix<Val> {
    Radix2DitParallel::<Val>::default()
        .coset_lde_batch(evals, added_bits, Val::GENERATOR)
        .bit_reverse_rows()
        .to_row_major_matrix()
}

#[cfg(not(feature = "cuda"))]
#[allow(clippy::boxed_local)]
fn load_cpu_spillable(
    log_blowup: usize,
    spill_dir: Option<&Path>,
    loaded: Box<LoadedPreprocessedArtifacts>,
) -> io::Result<crate::p3_adapter::spill::SpillableMmcsData<RowMajorMatrix<Val>>> {
    let loaded = *loaded;
    let mut spilled_origs = Vec::with_capacity(loaded.orig_matrices.len());
    for entry in &loaded.orig_matrices {
        if let (Some(entry), Some(file)) = (entry, &loaded.orig_file) {
            spilled_origs.push(Some(entry_to_spilled_matrix(Arc::clone(file), entry)?));
        } else {
            spilled_origs.push(None);
        }
    }

    if let Some(lde_file) = loaded.lde_file {
        let mut spilled_ldes = Vec::with_capacity(loaded.lde_matrices.len());
        for entry in &loaded.lde_matrices {
            spilled_ldes.push(entry_to_spilled_matrix(Arc::clone(&lde_file), entry)?);
        }
        if loaded.load_in_memory {
            let leaves = spilled_ldes.iter().map(SpilledMatrix::read_all).collect();
            let retained = spilled_origs
                .iter()
                .map(|opt| opt.as_ref().map(SpilledMatrix::read_all))
                .collect();
            Ok(
                crate::p3_adapter::spill::SpillableMmcsData::from_cached_in_memory(
                    leaves,
                    loaded.digests,
                    retained,
                ),
            )
        } else {
            Ok(
                crate::p3_adapter::spill::SpillableMmcsData::from_cached_spilled(
                    spilled_ldes,
                    loaded.digests,
                    spilled_origs,
                ),
            )
        }
    } else if loaded.load_in_memory {
        let mut leaves = Vec::with_capacity(spilled_origs.len());
        let mut retained = Vec::with_capacity(spilled_origs.len());
        for opt in &spilled_origs {
            let sp = opt.as_ref().ok_or_else(|| {
                invalid_data("compact cache missing 1x original trace for CPU LDE recomputation")
            })?;
            let orig = sp.read_all();
            leaves.push(compute_cpu_bitrev_lde(orig.clone(), log_blowup));
            retained.push(Some(orig));
        }
        Ok(
            crate::p3_adapter::spill::SpillableMmcsData::from_cached_in_memory(
                leaves,
                loaded.digests,
                retained,
            ),
        )
    } else {
        let dir = spill_dir.unwrap_or(&loaded.spill_fallback_dir);
        let mut writer = SpillPackWriter::create(dir);
        let mut spilled_ldes = Vec::with_capacity(spilled_origs.len());
        for opt in &spilled_origs {
            let sp = opt.as_ref().ok_or_else(|| {
                invalid_data("compact cache missing 1x original trace for CPU LDE recomputation")
            })?;
            let lde = compute_cpu_bitrev_lde(sp.read_all(), log_blowup);
            spilled_ldes.push(writer.append_matrix(&lde));
        }
        writer.flush();
        Ok(
            crate::p3_adapter::spill::SpillableMmcsData::from_cached_spilled(
                spilled_ldes,
                loaded.digests,
                spilled_origs,
            ),
        )
    }
}

#[cfg(not(feature = "cuda"))]
#[allow(clippy::boxed_local)]
fn load_cpu_hiding(
    log_blowup: usize,
    spill_dir: Option<&Path>,
    loaded: Box<LoadedPreprocessedArtifacts>,
) -> io::Result<crate::p3_adapter::spill_zk::HidingSpillableMmcsData<RowMajorMatrix<Val>>> {
    let loaded = *loaded;
    let salt_seed = loaded
        .salt_seed
        .ok_or_else(|| invalid_data("missing salt_seed for v6-zk cache entry"))?;
    let mut spilled_origs = Vec::with_capacity(loaded.orig_matrices.len());
    for entry in &loaded.orig_matrices {
        if let (Some(entry), Some(file)) = (entry, &loaded.orig_file) {
            spilled_origs.push(Some(entry_to_spilled_matrix(Arc::clone(file), entry)?));
        } else {
            spilled_origs.push(None);
        }
    }

    if let Some(lde_file) = loaded.lde_file {
        let mut spilled_ldes = Vec::with_capacity(loaded.lde_matrices.len());
        for entry in &loaded.lde_matrices {
            spilled_ldes.push(entry_to_spilled_matrix(Arc::clone(&lde_file), entry)?);
        }
        if loaded.load_in_memory {
            let leaves = spilled_ldes.iter().map(SpilledMatrix::read_all).collect();
            let retained = spilled_origs
                .iter()
                .map(|opt| opt.as_ref().map(SpilledMatrix::read_all))
                .collect();
            Ok(
                crate::p3_adapter::spill_zk::HidingSpillableMmcsData::from_cached_in_memory(
                    leaves,
                    loaded.digests,
                    salt_seed,
                    retained,
                ),
            )
        } else {
            Ok(
                crate::p3_adapter::spill_zk::HidingSpillableMmcsData::from_cached_spilled(
                    spilled_ldes,
                    loaded.digests,
                    salt_seed,
                    spilled_origs,
                ),
            )
        }
    } else if loaded.load_in_memory {
        let added_bits = log_blowup + 1;
        let mut leaves = Vec::with_capacity(spilled_origs.len());
        let mut retained = Vec::with_capacity(spilled_origs.len());
        for opt in &spilled_origs {
            let sp = opt.as_ref().ok_or_else(|| {
                invalid_data("compact cache missing 1x original trace for v6-zk LDE recomputation")
            })?;
            let orig = sp.read_all();
            leaves.push(compute_cpu_bitrev_lde(orig.clone(), added_bits));
            retained.push(Some(orig));
        }
        Ok(
            crate::p3_adapter::spill_zk::HidingSpillableMmcsData::from_cached_in_memory(
                leaves,
                loaded.digests,
                salt_seed,
                retained,
            ),
        )
    } else {
        let added_bits = log_blowup + 1;
        let dir = spill_dir.unwrap_or(&loaded.spill_fallback_dir);
        let mut writer = SpillPackWriter::create(dir);
        let mut spilled_ldes = Vec::with_capacity(spilled_origs.len());
        for opt in &spilled_origs {
            let sp = opt.as_ref().ok_or_else(|| {
                invalid_data("compact cache missing 1x original trace for v6-zk LDE recomputation")
            })?;
            let lde = compute_cpu_bitrev_lde(sp.read_all(), added_bits);
            spilled_ldes.push(writer.append_matrix(&lde));
        }
        writer.flush();
        Ok(
            crate::p3_adapter::spill_zk::HidingSpillableMmcsData::from_cached_spilled(
                spilled_ldes,
                loaded.digests,
                salt_seed,
                spilled_origs,
            ),
        )
    }
}

#[cfg(feature = "cuda")]
fn pack_host_rows_le(mat: &RowMajorMatrix<Val>, start: usize, n_rows: usize) -> Vec<u8> {
    let width = mat.width();
    let slice = &mat.values[start * width..(start + n_rows) * width];
    let mut raw = vec![0u8; slice.len() * size_of::<u64>()];
    let (chunks, _) = raw.as_chunks_mut::<8>();
    for (dst, elem) in chunks.iter_mut().zip(slice) {
        *dst = elem.as_canonical_u64().to_le_bytes();
    }
    raw
}

#[cfg(feature = "cuda")]
fn pack_cuda_lde_rows_le(lde: &CudaLde, start: usize, n_rows: usize) -> Vec<u8> {
    let elems = n_rows * lde.width();
    let mut words = vec![0u64; elems];
    lde.copy_rows_to_host(start, n_rows, &mut words);
    let mut raw = vec![0u8; elems * size_of::<u64>()];
    let (chunks, _) = raw.as_chunks_mut::<8>();
    for (dst, &w) in chunks.iter_mut().zip(&words) {
        *dst = Val::new(w).as_canonical_u64().to_le_bytes();
    }
    raw
}

#[cfg(feature = "cuda")]
fn build_cuda_digests_without_lde(
    mmcs: &crate::cuda::mmcs::CudaMmcs,
    data: &CudaMmcsData<RowMajorMatrix<Val>>,
    lde_matrices: &[CachedMatrixEntry],
) -> io::Result<MerkleDigests> {
    let mut heights = Vec::with_capacity(lde_matrices.len());
    let mut widths = Vec::with_capacity(lde_matrices.len());
    for entry in lde_matrices {
        heights.push(u64_to_usize(entry.height, "LDE height")?);
        widths.push(u64_to_usize(entry.width, "LDE width")?);
    }
    let device_id = CudaCommitMmcs::cuda_device_id(mmcs);
    let leaf_domain = mmcs.leaf_domain();
    let compress_domain = mmcs.compress_domain();
    let domain_v6 = mmcs.is_domain_v6();

    let digests = build_merkle_digests_from_height_hashes(
        &heights,
        |h, group| {
            let total_row_bytes: usize = group
                .iter()
                .map(|&idx| widths[idx] * size_of::<Val>())
                .sum();
            let can_gpu_hash = total_row_bytes <= MAX_DEVICE_LEAF_ROW_BYTES
                && h.saturating_mul(32).saturating_add(minimum_free_bytes())
                    <= device_memory_info(device_id).0;
            if can_gpu_hash {
                match data {
                    CudaMmcsData::Cuda { resident, .. } => {
                        let res_refs: Vec<Option<&CudaLde>> =
                            group.iter().map(|&idx| Some(&resident[idx])).collect();
                        let host_refs: Vec<Option<&RowMajorMatrix<Val>>> = vec![None; group.len()];
                        return CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
                            device_id, &res_refs, &host_refs, domain_v6,
                        );
                    }
                    CudaMmcsData::Hybrid {
                        resident,
                        resident_active,
                        ..
                    } => {
                        let all_resident = group.iter().all(|&idx| {
                            resident_active[idx].load(Ordering::Acquire) && resident[idx].is_some()
                        });
                        if all_resident {
                            let res_refs: Vec<Option<&CudaLde>> =
                                group.iter().map(|&idx| resident[idx].as_ref()).collect();
                            let host_refs: Vec<Option<&RowMajorMatrix<Val>>> =
                                vec![None; group.len()];
                            return CudaMixedMerkleTree::hash_hybrid_height_group_with_domain(
                                device_id, &res_refs, &host_refs, domain_v6,
                            );
                        }
                    }
                    CudaMmcsData::Cpu(_) => {}
                }
            }

            let block_rows = (STREAM_BLOCK_BYTES / total_row_bytes.max(size_of::<u64>()))
                .clamp(1, 1 << 14)
                .min(h.max(1));
            // SAFETY: `hash_raw_multi_rows_uninit` initializes every element of `dst`.
            unsafe {
                blake3_simd::alloc_and_fill_digests(h, h, |dst| {
                    for start in (0..h).step_by(block_rows) {
                        let n_rows = (h - start).min(block_rows);
                        let blocks: Vec<(Vec<u8>, usize)> = group
                            .iter()
                            .map(|&idx| {
                                let row_bytes = widths[idx] * size_of::<Val>();
                                let raw = match data {
                                    CudaMmcsData::Hybrid {
                                        resident,
                                        resident_active,
                                        committed_matrices,
                                        spilled_matrices,
                                        ..
                                    } => {
                                        if let Some(sp) = spilled_matrices[idx].get() {
                                            sp.read_raw_rows(start, n_rows)
                                        } else if resident_active[idx].load(Ordering::Acquire)
                                            && let Some(lde) = resident[idx].as_ref()
                                        {
                                            pack_cuda_lde_rows_le(lde, start, n_rows)
                                        } else if let Some(mat) = committed_matrices[idx].get() {
                                            pack_host_rows_le(mat, start, n_rows)
                                        } else {
                                            let mats = mmcs.get_matrices(data);
                                            pack_host_rows_le(mats[idx], start, n_rows)
                                        }
                                    }
                                    CudaMmcsData::Cuda {
                                        resident,
                                        committed_matrices,
                                        ..
                                    } => {
                                        if let Some(mats) = committed_matrices.get() {
                                            pack_host_rows_le(&mats[idx], start, n_rows)
                                        } else {
                                            pack_cuda_lde_rows_le(&resident[idx], start, n_rows)
                                        }
                                    }
                                    CudaMmcsData::Cpu(_) => {
                                        let mats = mmcs.get_matrices(data);
                                        pack_host_rows_le(mats[idx], start, n_rows)
                                    }
                                };
                                (raw, row_bytes)
                            })
                            .collect();
                        blake3_simd::hash_raw_multi_rows_uninit(
                            &blocks,
                            &mut dst[start..start + n_rows],
                            leaf_domain,
                        );
                    }
                })
            }
        },
        compress_domain,
    );
    Ok(digests)
}

#[cfg(feature = "cuda")]
fn build_cuda_hiding_digests_without_lde(
    mmcs: &crate::cuda::hiding_mmcs::HidingCudaMmcs,
    data: &crate::cuda::hiding_mmcs::HidingCudaMmcsData<RowMajorMatrix<Val>>,
    dims: &[Dimensions],
    salt_seed: [u8; 32],
) -> MerkleDigests {
    let heights: Vec<usize> = dims.iter().map(|d| d.height).collect();
    let device_id = mmcs.device_id();
    let min_free = minimum_free_bytes();
    let resident_arc = mmcs.resident_arc(data);

    build_merkle_digests_from_height_hashes(
        &heights,
        |h, group| {
            let total_row_bytes: usize = group
                .iter()
                .map(|&idx| dims[idx].width * size_of::<Val>())
                .sum();
            if let Some(ref arc) = resident_arc
                && total_row_bytes <= MAX_DEVICE_LEAF_ROW_BYTES_ZK
                && h.saturating_mul(32)
                    .saturating_add(64 << 20)
                    .saturating_add(min_free)
                    <= device_memory_info(device_id).0
            {
                let res_refs: Vec<Option<&CudaLde>> =
                    group.iter().map(|&idx| Some(&arc[idx])).collect();
                let host_refs: Vec<Option<&RowMajorMatrix<Val>>> = vec![None; group.len()];
                return CudaMixedMerkleTree::hash_hybrid_height_group_v6zk(
                    device_id, &res_refs, &host_refs, &salt_seed,
                );
            }

            let block_rows =
                (STREAM_BLOCK_BYTES / total_row_bytes.max(size_of::<u64>())).clamp(1, h.max(1));
            // SAFETY: every row `0..h` is initialized by `hash_raw_multi_rows_salted_uninit`.
            unsafe {
                blake3_simd::alloc_and_fill_digests(h, h, |dst| {
                    for start in (0..h).step_by(block_rows) {
                        let n_rows = (h - start).min(block_rows);
                        let blocks: Vec<(Vec<u8>, usize)> = group
                            .iter()
                            .map(|&idx| {
                                let row_bytes = dims[idx].width * size_of::<Val>();
                                let raw =
                                    mmcs.with_matrix_source(data, idx, |source| match source {
                                        CudaMatrixSource::Spilled(sp) => {
                                            sp.read_raw_rows(start, n_rows)
                                        }
                                        CudaMatrixSource::Host(mat) => {
                                            pack_host_rows_le(mat, start, n_rows)
                                        }
                                        CudaMatrixSource::Resident(lde) => {
                                            pack_cuda_lde_rows_le(lde, start, n_rows)
                                        }
                                    });
                                (raw, row_bytes)
                            })
                            .collect();
                        blake3_simd::hash_raw_multi_rows_salted_uninit(
                            &blocks,
                            h,
                            start,
                            &salt_seed,
                            &mut dst[start..start + n_rows],
                            Blake3Domain::ZkMerkleLeaf,
                        );
                    }
                })
            }
        },
        Blake3Domain::ZkMerkleCompress,
    )
}

#[cfg(feature = "cuda")]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn recompute_cuda_ldes_from_orig(
    dft: &CudaDft,
    device_id: i32,
    added_bits: usize,
    config_spill_dir: Option<&Path>,
    fallback_spill_dir: &Path,
    orig_file: &Arc<SpillFile>,
    orig_matrices: &[Option<CachedMatrixEntry>],
    lde_matrices: &[CachedMatrixEntry],
) -> io::Result<(
    Vec<Option<CudaLde>>,
    Vec<OnceLock<Arc<RowMajorMatrix<Val>>>>,
    Vec<OnceLock<SpilledMatrix>>,
    Vec<Dimensions>,
)> {
    let count = lde_matrices.len();
    let (keep_budget, reserve) = resident_keep_budget(device_id);
    let spill_dir = config_spill_dir.unwrap_or(fallback_spill_dir);
    let shift = Val::GENERATOR;
    let added_bits_u32 = u32::try_from(added_bits)
        .map_err(|err| invalid_data(format!("blowup shift overflow: {err}")))?;

    let mut lde_pack: Option<SpillPackWriter> = None;
    let mut resident: Vec<Option<CudaLde>> = Vec::with_capacity(count);
    let mut committed_matrices: Vec<OnceLock<Arc<RowMajorMatrix<Val>>>> =
        Vec::with_capacity(count);
    let mut spilled_matrices: Vec<OnceLock<SpilledMatrix>> = Vec::with_capacity(count);
    let mut dimensions: Vec<Dimensions> = Vec::with_capacity(count);
    let mut resident_bytes = 0usize;
    let mut pending_resident = PendingResidentLdeBatch::new();
    let mut seen_orig: std::collections::HashMap<(u64, u64, u64), usize> =
        std::collections::HashMap::new();

    for (idx, (orig_entry_opt, lde_entry)) in orig_matrices.iter().zip(lde_matrices).enumerate() {
        let orig_entry = orig_entry_opt.as_ref().ok_or_else(|| {
            invalid_data("compact cache missing 1x original trace for CUDA LDE recomputation")
        })?;
        let orig_key = (orig_entry.offset, orig_entry.height, orig_entry.width);
        if let Some(&first) = seen_orig.get(&orig_key) {
            if resident[first].is_none()
                && committed_matrices[first].get().is_none()
                && spilled_matrices[first].get().is_none()
                && !pending_resident.is_empty()
            {
                pending_resident.flush_into(dft, added_bits, &mut resident);
            }
            dimensions.push(dimensions[first]);
            let host_cell = OnceLock::new();
            let spilled_cell = OnceLock::new();
            if let Some(lde) = resident[first].as_ref() {
                resident.push(Some(lde.clone()));
            } else if let Some(sp) = spilled_matrices[first].get() {
                let _ = spilled_cell.set(sp.clone());
                resident.push(None);
            } else if let Some(hm) = committed_matrices[first].get() {
                let _ = host_cell.set(Arc::clone(hm));
                resident.push(None);
            } else {
                resident.push(None);
            }
            committed_matrices.push(host_cell);
            spilled_matrices.push(spilled_cell);
            continue;
        }
        seen_orig.insert(orig_key, idx);
        let sp_orig = entry_to_spilled_matrix(Arc::clone(orig_file), orig_entry)?;
        let evals = sp_orig.read_all();
        let height = evals.height();
        let width = evals.width();
        let lde_height = u64_to_usize(lde_entry.height, "LDE height")?;
        let lde_width = u64_to_usize(lde_entry.width, "LDE width")?;
        let expected_h = height
            .checked_shl(added_bits_u32)
            .ok_or_else(|| invalid_data("LDE height overflow"))?;
        if lde_width != width || lde_height != expected_h {
            return Err(invalid_data(
                "compact cache LDE dimensions disagree with 1x original trace",
            ));
        }
        dimensions.push(Dimensions {
            width: lde_width,
            height: lde_height,
        });

        let lde_bytes = lde_height
            .saturating_mul(width)
            .saturating_mul(size_of::<Val>());
        let trace_bytes = height
            .saturating_mul(width)
            .saturating_mul(size_of::<Val>());
        let can_use_cuda = CudaDft::supports_cuda_coset_lde(height, width, added_bits);
        let projected_resident = resident_bytes.saturating_add(lde_bytes);

        let mut keep_resident = can_use_cuda && projected_resident <= keep_budget;
        let mut free_bytes = 0usize;
        if keep_resident {
            free_bytes = device_memory_info(device_id).0;
            if !pending_resident.is_empty()
                && !pending_resident.can_defer(trace_bytes, lde_bytes, free_bytes, reserve)
            {
                pending_resident.flush_into(dft, added_bits, &mut resident);
                free_bytes = device_memory_info(device_id).0;
            }
            let plan = dft.lde_plan(height, width, added_bits, shift);
            let needed = lde_bytes
                .saturating_add(trace_bytes)
                .saturating_add(plan.scratch_bytes())
                .saturating_add(plan.constant_bytes())
                .saturating_add(reserve);
            if needed > free_bytes {
                keep_resident = false;
            }
        }

        let host_cell = OnceLock::new();
        let spilled_cell = OnceLock::new();
        if keep_resident {
            if pending_resident.can_defer(trace_bytes, lde_bytes, free_bytes, reserve) {
                pending_resident.push(idx, shift, evals, trace_bytes, lde_bytes);
                resident_bytes = projected_resident;
                resident.push(None);
            } else {
                let lde = dft.coset_lde_batch_resident(&evals, added_bits, shift);
                // SAFETY: `coset_lde_batch_resident` completed synchronously.
                unsafe { lde.release_trace() };
                resident_bytes = projected_resident;
                resident.push(Some(lde));
            }
        } else {
            if !pending_resident.is_empty() {
                pending_resident.flush_into(dft, added_bits, &mut resident);
            }
            if config_spill_dir.is_none() && host_spill_headroom(device_id, lde_bytes) {
                let (host_mat, _) = dft.coset_lde_to_host(&evals, added_bits, shift, None);
                let _ = host_cell.set(Arc::new(host_mat));
                resident.push(None);
            } else {
                let writer = lde_pack.get_or_insert_with(|| SpillPackWriter::create(spill_dir));
                let (sp, _) = dft.coset_lde_spilled(&evals, added_bits, shift, writer, None);
                let _ = spilled_cell.set(sp);
                resident.push(None);
            }
        }
        committed_matrices.push(host_cell);
        spilled_matrices.push(spilled_cell);
    }

    pending_resident.flush_into(dft, added_bits, &mut resident);
    if let Some(writer) = &mut lde_pack {
        writer.flush();
    }
    Ok((resident, committed_matrices, spilled_matrices, dimensions))
}

#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
fn persist_cuda_mmcs<SC: CacheableProofConfig>(
    config: &SC,
    mmcs: &crate::cuda::mmcs::CudaMmcs,
    data: &CudaMmcsData<RowMajorMatrix<Val>>,
    commit: &MerkleCap<Val, [u8; 32]>,
    expected_orig_heights: &[Option<usize>],
    paths: &TempEntryPaths,
    save_lde: bool,
    save_orig: bool,
) -> io::Result<SavedPreprocessedArtifacts>
where
    SC::Pcs: Pcs<ProverData = CudaMmcsData<RowMajorMatrix<Val>>>,
{
    let mut scratch = Vec::new();
    let mut lde_writer = if save_lde {
        Some(StreamingHashWriter::create(&paths.lde, LDE_HASH_DOMAIN)?)
    } else {
        None
    };
    let mut lde_matrices = Vec::new();
    let mut borrowed_digests: Option<&MerkleDigests> = None;

    match data {
        CudaMmcsData::Hybrid {
            resident,
            resident_active,
            committed_matrices,
            spilled_matrices,
            dimensions,
            tree,
            ..
        } => {
            let count = resident.len();
            lde_matrices.reserve(count);
            let mut written_handles: std::collections::HashMap<
                *const std::ffi::c_void,
                CachedMatrixEntry,
            > = std::collections::HashMap::new();
            for i in 0..count {
                if let Some(writer) = &mut lde_writer {
                    if let Some(sp) = spilled_matrices[i].get() {
                        lde_matrices.push(write_spilled_matrix(writer, sp, &mut scratch)?);
                    } else if resident_active[i].load(Ordering::Acquire)
                        && let Some(lde) = resident[i].as_ref()
                    {
                        if let Some(prev) = written_handles.get(&lde.raw_handle()) {
                            lde_matrices.push(prev.clone());
                        } else {
                            let entry = write_cuda_lde(writer, lde, &mut scratch)?;
                            written_handles.insert(lde.raw_handle(), entry.clone());
                            lde_matrices.push(entry);
                        }
                    } else if let Some(mat) = committed_matrices[i].get() {
                        lde_matrices.push(write_host_matrix(writer, mat, &mut scratch)?);
                    } else {
                        let mats = mmcs.get_matrices(data);
                        lde_matrices.push(write_host_matrix(writer, mats[i], &mut scratch)?);
                    }
                } else {
                    lde_matrices.push(CachedMatrixEntry {
                        offset: 0,
                        height: usize_to_u64(dimensions[i].height, "height")?,
                        width: usize_to_u64(dimensions[i].width, "width")?,
                    });
                }
            }
            if let HybridMerkleTree::Host(digests) = tree {
                borrowed_digests = Some(digests);
            }
        }
        CudaMmcsData::Cuda {
            resident,
            committed_matrices,
            ..
        } => {
            if let Some(writer) = &mut lde_writer {
                if let Some(host_mats) = committed_matrices.get() {
                    for mat in host_mats {
                        lde_matrices.push(write_host_matrix(writer, mat, &mut scratch)?);
                    }
                } else {
                    let mut written_handles: std::collections::HashMap<
                        *const std::ffi::c_void,
                        CachedMatrixEntry,
                    > = std::collections::HashMap::new();
                    for lde in resident.iter() {
                        if let Some(prev) = written_handles.get(&lde.raw_handle()) {
                            lde_matrices.push(prev.clone());
                        } else {
                            let entry = write_cuda_lde(writer, lde, &mut scratch)?;
                            written_handles.insert(lde.raw_handle(), entry.clone());
                            lde_matrices.push(entry);
                        }
                    }
                }
            } else {
                for lde in resident.iter() {
                    lde_matrices.push(CachedMatrixEntry {
                        offset: 0,
                        height: usize_to_u64(lde.height(), "height")?,
                        width: usize_to_u64(lde.width(), "width")?,
                    });
                }
            }
        }
        CudaMmcsData::Cpu(_) => {
            for mat in mmcs.get_matrices(data) {
                if let Some(writer) = &mut lde_writer {
                    lde_matrices.push(write_host_matrix(writer, mat, &mut scratch)?);
                } else {
                    lde_matrices.push(CachedMatrixEntry {
                        offset: 0,
                        height: usize_to_u64(mat.height(), "height")?,
                        width: usize_to_u64(mat.width(), "width")?,
                    });
                }
            }
        }
    }

    let (lde_file_len, lde_file_blake3, lde_sample_blake3) = if let Some(writer) = lde_writer {
        let (len, hash) = writer.finish()?;
        let f = File::open(&paths.lde)?;
        let sample = compute_sample_blake3(&f, len, &lde_matrices, LDE_SAMPLE_DOMAIN)?;
        (len, hash, sample)
    } else {
        (0, [0u8; 32], [0u8; 32])
    };

    let count = lde_matrices.len();
    let (orig_matrices, orig_file_len, orig_file_blake3, orig_sample_blake3) = if save_orig {
        persist_cuda_origs(
            config,
            data,
            count,
            expected_orig_heights,
            &paths.orig,
            &mut scratch,
        )?
    } else {
        (vec![None; count], 0, [0u8; 32], [0u8; 32])
    };

    let owned_digests;
    let digests_ref = if let Some(digests) = borrowed_digests {
        digests
    } else {
        owned_digests = build_cuda_digests_without_lde(mmcs, data, &lde_matrices)?;
        if owned_digests.cap(mmcs.cap_height()).roots() != commit.roots() {
            return Err(invalid_data(
                "rebuilt host Merkle digests did not match CUDA commitment",
            ));
        }
        &owned_digests
    };

    let (
        merkle_file_len,
        merkle_file_blake3,
        merkle_num_layers,
        merkle_arity_schedule,
        merkle_layer_lens,
    ) = write_merkle_digests(&paths.merkle, digests_ref)?;

    Ok(SavedPreprocessedArtifacts {
        lde_matrices,
        orig_matrices,
        lde_file_len,
        lde_file_blake3,
        lde_sample_blake3,
        orig_file_len,
        orig_file_blake3,
        orig_sample_blake3,
        merkle_file_len,
        merkle_file_blake3,
        merkle_num_layers,
        merkle_arity_schedule,
        merkle_layer_lens,
        salt_seed: None,
    })
}

#[cfg(feature = "cuda")]
#[allow(clippy::type_complexity)]
fn persist_cuda_origs<SC: CacheableProofConfig>(
    config: &SC,
    data: &CudaMmcsData<RowMajorMatrix<Val>>,
    count: usize,
    expected_orig_heights: &[Option<usize>],
    orig_path: &Path,
    scratch: &mut Vec<u8>,
) -> io::Result<(Vec<Option<CachedMatrixEntry>>, u64, [u8; 32], [u8; 32])>
where
    SC::Pcs: Pcs<ProverData = CudaMmcsData<RowMajorMatrix<Val>>>,
{
    let any_needed = expected_orig_heights.iter().any(Option::is_some)
        || (0..count).any(|i| data.spilled_original_trace(i).is_some())
        || match data {
            CudaMmcsData::Hybrid {
                retained_traces, ..
            } => retained_traces.iter().any(Option::is_some),
            CudaMmcsData::Cuda {
                retained_traces, ..
            } => retained_traces.get().is_some_and(|v| !v.is_empty()),
            CudaMmcsData::Cpu(_) => false,
        };
    if !any_needed {
        return Ok((vec![None; count], 0, [0u8; 32], [0u8; 32]));
    }

    let mut writer = StreamingHashWriter::create(orig_path, ORIG_HASH_DOMAIN)?;
    let mut entries = Vec::with_capacity(count);
    for idx in 0..count {
        if let Some(sp) = data.spilled_original_trace(idx) {
            entries.push(Some(write_spilled_matrix(&mut writer, &sp, scratch)?));
        } else if let CudaMmcsData::Hybrid {
            retained_traces, ..
        } = data
            && let Some(Some(mat)) = retained_traces.get(idx)
        {
            entries.push(Some(write_host_matrix(&mut writer, mat, scratch)?));
        } else if let CudaMmcsData::Cuda {
            retained_traces, ..
        } = data
            && let Some(mat) = retained_traces.get().and_then(|v| v.get(idx))
        {
            entries.push(Some(write_host_matrix(&mut writer, mat, scratch)?));
        } else if let Some(Some(height)) = expected_orig_heights.get(idx) {
            let mat = config
                .committed_trace(data, idx, *height)
                .ok_or_else(|| invalid_data("backend could not materialize 1x trace"))?;
            entries.push(Some(write_host_matrix(&mut writer, &mat, scratch)?));
        } else {
            entries.push(None);
        }
    }
    let (file_len, file_hash) = writer.finish()?;
    let present: Vec<CachedMatrixEntry> = entries.iter().flatten().cloned().collect();
    let sample = {
        let f = File::open(orig_path)?;
        compute_sample_blake3(&f, file_len, &present, ORIG_SAMPLE_DOMAIN)?
    };
    Ok((entries, file_len, file_hash, sample))
}

#[cfg(feature = "cuda")]
#[allow(clippy::boxed_local)]
fn load_cuda_mmcs(
    dft: &CudaDft,
    mmcs: &crate::cuda::mmcs::CudaMmcs,
    log_blowup: usize,
    spill_dir: Option<&Path>,
    loaded: Box<LoadedPreprocessedArtifacts>,
) -> io::Result<CudaMmcsData<RowMajorMatrix<Val>>> {
    let loaded = *loaded;
    let count = loaded.lde_matrices.len();

    let mut retained_traces = Vec::with_capacity(count);
    let mut spilled_traces = Vec::with_capacity(count);
    for entry in &loaded.orig_matrices {
        if let (Some(entry), Some(file)) = (entry, &loaded.orig_file) {
            let sp = entry_to_spilled_matrix(Arc::clone(file), entry)?;
            if loaded.load_in_memory {
                retained_traces.push(Some(sp.read_all()));
                spilled_traces.push(None);
            } else {
                retained_traces.push(None);
                spilled_traces.push(Some(sp));
            }
        } else {
            retained_traces.push(None);
            spilled_traces.push(None);
        }
    }

    let (resident, committed_matrices, spilled_matrices, dimensions) =
        if let Some(lde_file) = loaded.lde_file {
            let mut dimensions = Vec::with_capacity(count);
            let mut committed_matrices = Vec::with_capacity(count);
            let mut spilled_matrices = Vec::with_capacity(count);
            for entry in &loaded.lde_matrices {
                let sp = entry_to_spilled_matrix(Arc::clone(&lde_file), entry)?;
                dimensions.push(Dimensions {
                    width: sp.width(),
                    height: sp.height(),
                });
                let host_cell = OnceLock::new();
                let spilled_cell = OnceLock::new();
                if loaded.load_in_memory {
                    let _ = host_cell.set(Arc::new(sp.read_all()));
                } else {
                    let _ = spilled_cell.set(sp);
                }
                committed_matrices.push(host_cell);
                spilled_matrices.push(spilled_cell);
            }
            (
                (0..count).map(|_| None).collect(),
                committed_matrices,
                spilled_matrices,
                dimensions,
            )
        } else {
            let orig_file = loaded
                .orig_file
                .as_ref()
                .ok_or_else(|| invalid_data("compact cache missing .orig file"))?;
            let device_id = CudaCommitMmcs::cuda_device_id(mmcs);
            recompute_cuda_ldes_from_orig(
                dft,
                device_id,
                log_blowup,
                spill_dir,
                &loaded.spill_fallback_dir,
                orig_file,
                &loaded.orig_matrices,
                &loaded.lde_matrices,
            )?
        };

    let resident_active: Vec<AtomicBool> = resident
        .iter()
        .map(|opt| AtomicBool::new(opt.is_some()))
        .collect();

    Ok(CudaMmcsData::Hybrid {
        resident,
        resident_active,
        materialize: Box::new(CudaLde::to_row_major_matrix),
        materialize_spilled: Box::new(SpilledMatrix::read_all),
        committed_matrices,
        spilled_matrices,
        recompute: crate::cuda::recompute::RecomputeTier::default(),
        deferred_matrices: (0..count).map(|_| None).collect(),
        dimensions,
        retained_traces,
        spilled_traces: Mutex::new(spilled_traces),
        tree: HybridMerkleTree::Host(loaded.digests),
    })
}

#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
fn persist_cuda_hiding<SC: CacheableProofConfig>(
    config: &SC,
    mmcs: &crate::cuda::hiding_mmcs::HidingCudaMmcs,
    data: &crate::cuda::hiding_mmcs::HidingCudaMmcsData<RowMajorMatrix<Val>>,
    commit: &MerkleCap<Val, [u8; 32]>,
    expected_orig_heights: &[Option<usize>],
    paths: &TempEntryPaths,
    save_lde: bool,
    save_orig: bool,
) -> io::Result<SavedPreprocessedArtifacts>
where
    SC::Pcs: Pcs<ProverData = crate::cuda::hiding_mmcs::HidingCudaMmcsData<RowMajorMatrix<Val>>>,
{
    let dims = mmcs.matrix_dimensions(data);
    let count = dims.len();
    let mut scratch = Vec::new();
    let (lde_matrices, lde_file_len, lde_file_blake3, lde_sample_blake3) = if save_lde {
        let mut lde_writer = StreamingHashWriter::create(&paths.lde, LDE_HASH_DOMAIN)?;
        let mut lde_matrices = Vec::with_capacity(count);
        for idx in 0..count {
            let entry = mmcs.with_matrix_source(data, idx, |source| match source {
                CudaMatrixSource::Spilled(sp) => {
                    write_spilled_matrix(&mut lde_writer, sp, &mut scratch)
                }
                CudaMatrixSource::Host(mat) => {
                    write_host_matrix(&mut lde_writer, mat, &mut scratch)
                }
                CudaMatrixSource::Resident(lde) => {
                    write_cuda_lde(&mut lde_writer, lde, &mut scratch)
                }
            })?;
            lde_matrices.push(entry);
        }
        let (len, hash) = lde_writer.finish()?;
        let sample = {
            let f = File::open(&paths.lde)?;
            compute_sample_blake3(&f, len, &lde_matrices, LDE_SAMPLE_DOMAIN)?
        };
        (lde_matrices, len, hash, sample)
    } else {
        let mut lde_matrices = Vec::with_capacity(count);
        for d in &dims {
            lde_matrices.push(CachedMatrixEntry {
                offset: 0,
                height: usize_to_u64(d.height, "height")?,
                width: usize_to_u64(d.width, "width")?,
            });
        }
        (lde_matrices, 0, [0u8; 32], [0u8; 32])
    };

    let (orig_matrices, orig_file_len, orig_file_blake3, orig_sample_blake3) = if save_orig {
        let any_orig = expected_orig_heights.iter().any(Option::is_some)
            || (0..count).any(|i| {
                data.spilled_original_trace(i).is_some()
                    || data.clone_in_memory_original_trace(i).is_some()
            });
        if any_orig {
            let mut orig_writer = StreamingHashWriter::create(&paths.orig, ORIG_HASH_DOMAIN)?;
            let mut entries = Vec::with_capacity(count);
            for idx in 0..count {
                if let Some(sp) = data.spilled_original_trace(idx) {
                    entries.push(Some(write_spilled_matrix(
                        &mut orig_writer,
                        &sp,
                        &mut scratch,
                    )?));
                } else if let Some(mat) = data.clone_in_memory_original_trace(idx) {
                    entries.push(Some(write_host_matrix(
                        &mut orig_writer,
                        &mat,
                        &mut scratch,
                    )?));
                } else if let Some(Some(height)) = expected_orig_heights.get(idx) {
                    let mat = config
                        .committed_trace(data, idx, *height)
                        .ok_or_else(|| invalid_data("backend could not materialize 1x trace"))?;
                    entries.push(Some(write_host_matrix(
                        &mut orig_writer,
                        &mat,
                        &mut scratch,
                    )?));
                } else {
                    entries.push(None);
                }
            }
            let (file_len, file_hash) = orig_writer.finish()?;
            let present: Vec<CachedMatrixEntry> = entries.iter().flatten().cloned().collect();
            let sample = {
                let f = File::open(&paths.orig)?;
                compute_sample_blake3(&f, file_len, &present, ORIG_SAMPLE_DOMAIN)?
            };
            (entries, file_len, file_hash, sample)
        } else {
            (vec![None; count], 0, [0u8; 32], [0u8; 32])
        }
    } else {
        (vec![None; count], 0, [0u8; 32], [0u8; 32])
    };

    let salt_seed = preprocessed_salt_seed();
    let owned_digests;
    let digests_ref = if let Some(digests) = data.host_digests() {
        digests
    } else {
        owned_digests = build_cuda_hiding_digests_without_lde(mmcs, data, &dims, salt_seed);
        if owned_digests.cap(mmcs.cap_height()).roots() != commit.roots() {
            return Err(invalid_data(
                "rebuilt v6-zk Merkle digests did not match CUDA commitment",
            ));
        }
        &owned_digests
    };
    let (
        merkle_file_len,
        merkle_file_blake3,
        merkle_num_layers,
        merkle_arity_schedule,
        merkle_layer_lens,
    ) = write_merkle_digests(&paths.merkle, digests_ref)?;

    Ok(SavedPreprocessedArtifacts {
        lde_matrices,
        orig_matrices,
        lde_file_len,
        lde_file_blake3,
        lde_sample_blake3,
        orig_file_len,
        orig_file_blake3,
        orig_sample_blake3,
        merkle_file_len,
        merkle_file_blake3,
        merkle_num_layers,
        merkle_arity_schedule,
        merkle_layer_lens,
        salt_seed: Some(salt_seed),
    })
}

#[cfg(feature = "cuda")]
#[allow(clippy::boxed_local)]
fn load_cuda_hiding(
    dft: &CudaDft,
    mmcs: &crate::cuda::hiding_mmcs::HidingCudaMmcs,
    log_blowup: usize,
    spill_dir: Option<&Path>,
    loaded: Box<LoadedPreprocessedArtifacts>,
) -> io::Result<crate::cuda::hiding_mmcs::HidingCudaMmcsData<RowMajorMatrix<Val>>> {
    let loaded = *loaded;
    let salt_seed = loaded
        .salt_seed
        .ok_or_else(|| invalid_data("missing salt_seed for v6-zk cache entry"))?;
    let count = loaded.lde_matrices.len();

    let mut retained_traces = Vec::with_capacity(count);
    let mut spilled_traces = Vec::with_capacity(count);
    for entry in &loaded.orig_matrices {
        if let (Some(entry), Some(file)) = (entry, &loaded.orig_file) {
            let sp = entry_to_spilled_matrix(Arc::clone(file), entry)?;
            if loaded.load_in_memory {
                retained_traces.push(Some(sp.read_all()));
                spilled_traces.push(None);
            } else {
                retained_traces.push(None);
                spilled_traces.push(Some(sp));
            }
        } else {
            retained_traces.push(None);
            spilled_traces.push(None);
        }
    }

    let (resident, committed_matrices, spilled_matrices, dimensions) =
        if let Some(lde_file) = loaded.lde_file {
            let mut dimensions = Vec::with_capacity(count);
            let mut committed_matrices = Vec::with_capacity(count);
            let mut spilled_matrices = Vec::with_capacity(count);
            for entry in &loaded.lde_matrices {
                let sp = entry_to_spilled_matrix(Arc::clone(&lde_file), entry)?;
                dimensions.push(Dimensions {
                    width: sp.width(),
                    height: sp.height(),
                });
                let host_cell = OnceLock::new();
                let spilled_cell = OnceLock::new();
                if loaded.load_in_memory {
                    let _ = host_cell.set(Arc::new(sp.read_all()));
                } else {
                    let _ = spilled_cell.set(sp);
                }
                committed_matrices.push(host_cell);
                spilled_matrices.push(spilled_cell);
            }
            (
                (0..count).map(|_| None).collect(),
                committed_matrices,
                spilled_matrices,
                dimensions,
            )
        } else {
            let orig_file = loaded
                .orig_file
                .as_ref()
                .ok_or_else(|| invalid_data("compact cache missing .orig file"))?;
            recompute_cuda_ldes_from_orig(
                dft,
                mmcs.device_id(),
                log_blowup + 1,
                spill_dir,
                &loaded.spill_fallback_dir,
                orig_file,
                &loaded.orig_matrices,
                &loaded.lde_matrices,
            )?
        };

    Ok(
        crate::cuda::hiding_mmcs::HidingCudaMmcsData::from_cached_hybrid(
            resident,
            committed_matrices,
            spilled_matrices,
            dimensions,
            retained_traces,
            spilled_traces,
            loaded.digests,
            salt_seed,
        ),
    )
}

impl CacheableProofConfig for GoldilocksBlake3Config {
    fn cache_config_fingerprint(&self) -> [u8; 32] {
        compute_goldilocks_config_fingerprint(
            self,
            self.challenger_seed(),
            self.cap_height(),
            self.fri_parameters(),
            None,
            Blake3Domain::Plain,
            Blake3Domain::Plain,
        )
    }

    fn cache_cap_height(&self) -> usize {
        self.cap_height()
    }

    fn cache_spill_dir(&self) -> Option<&Path> {
        self.spill_dir()
    }

    #[cfg(not(feature = "cuda"))]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        _commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts> {
        persist_cpu_spillable(
            self,
            data,
            expected_orig_heights,
            paths,
            save_lde,
            save_orig,
        )
    }

    #[cfg(not(feature = "cuda"))]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>> {
        load_cpu_spillable(self.log_blowup(), self.cache_spill_dir(), loaded)
    }

    #[cfg(feature = "cuda")]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts> {
        persist_cuda_mmcs(
            self,
            &self.pcs().mmcs,
            data,
            commit,
            expected_orig_heights,
            paths,
            save_lde,
            save_orig,
        )
    }

    #[cfg(feature = "cuda")]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>> {
        load_cuda_mmcs(
            &self.pcs().dft,
            &self.pcs().mmcs,
            self.log_blowup(),
            self.cache_spill_dir(),
            loaded,
        )
    }
}

impl<EF> CacheableProofConfig for GoldilocksV6Config<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + ExtensionOf<Val>,
{
    fn cache_config_fingerprint(&self) -> [u8; 32] {
        compute_goldilocks_config_fingerprint(
            self,
            self.challenger_seed(),
            self.cap_height(),
            self.fri_parameters(),
            Some(self.fri_batching()),
            Blake3Domain::MerkleLeaf,
            Blake3Domain::MerkleCompress,
        )
    }

    fn cache_cap_height(&self) -> usize {
        self.cap_height()
    }

    fn cache_spill_dir(&self) -> Option<&Path> {
        self.spill_dir()
    }

    #[cfg(not(feature = "cuda"))]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        _commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts> {
        persist_cpu_spillable(
            self,
            data,
            expected_orig_heights,
            paths,
            save_lde,
            save_orig,
        )
    }

    #[cfg(not(feature = "cuda"))]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>> {
        load_cpu_spillable(self.log_blowup(), self.cache_spill_dir(), loaded)
    }

    #[cfg(feature = "cuda")]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts> {
        persist_cuda_mmcs(
            self,
            &self.pcs().inner().mmcs,
            data,
            commit,
            expected_orig_heights,
            paths,
            save_lde,
            save_orig,
        )
    }

    #[cfg(feature = "cuda")]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>> {
        load_cuda_mmcs(
            &self.pcs().inner().dft,
            &self.pcs().inner().mmcs,
            self.log_blowup(),
            self.cache_spill_dir(),
            loaded,
        )
    }
}

impl<EF> CacheableProofConfig for GoldilocksV6ZkConfig<EF>
where
    EF: TwoAdicField + ExtensionField<Val> + ExtensionOf<Val>,
{
    fn cache_config_fingerprint(&self) -> [u8; 32] {
        compute_goldilocks_config_fingerprint(
            self,
            self.challenger_seed(),
            self.cap_height(),
            self.fri_parameters(),
            Some(self.fri_batching()),
            Blake3Domain::ZkMerkleLeaf,
            Blake3Domain::ZkMerkleCompress,
        )
    }

    fn cache_cap_height(&self) -> usize {
        self.cap_height()
    }

    fn cache_spill_dir(&self) -> Option<&Path> {
        self.spill_dir()
    }

    #[cfg(not(feature = "cuda"))]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        _commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts> {
        persist_cpu_hiding(
            self,
            data,
            expected_orig_heights,
            paths,
            save_lde,
            save_orig,
        )
    }

    #[cfg(not(feature = "cuda"))]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>> {
        load_cpu_hiding(self.log_blowup(), self.cache_spill_dir(), loaded)
    }

    #[cfg(feature = "cuda")]
    fn persist_preprocessed_data(
        &self,
        data: &PcsData<Self>,
        commit: &MerkleCap<Val, [u8; 32]>,
        expected_orig_heights: &[Option<usize>],
        paths: &TempEntryPaths,
        save_lde: bool,
        save_orig: bool,
    ) -> io::Result<SavedPreprocessedArtifacts> {
        persist_cuda_hiding(
            self,
            &self.pcs().inner().mmcs,
            data,
            commit,
            expected_orig_heights,
            paths,
            save_lde,
            save_orig,
        )
    }

    #[cfg(feature = "cuda")]
    fn load_preprocessed_data(
        &self,
        loaded: Box<LoadedPreprocessedArtifacts>,
    ) -> io::Result<PcsData<Self>> {
        load_cuda_hiding(
            &self.pcs().inner().dft,
            &self.pcs().inner().mmcs,
            self.log_blowup(),
            self.cache_spill_dir(),
            loaded,
        )
    }
}

fn is_cacheable_type_id(tid: TypeId) -> bool {
    tid == TypeId::of::<GoldilocksBlake3Config>()
        || tid == TypeId::of::<GoldilocksBlake3V6Config>()
        || tid == TypeId::of::<GoldilocksBlake3V6Fp2Config>()
        || tid == TypeId::of::<GoldilocksBlake3V6ZkConfig>()
        || tid == TypeId::of::<GoldilocksBlake3V6ZkFp2Config>()
}

/// Safe type-directed dispatch used by [`System::new`] and
/// [`System::new_without_preprocessed`] when [`PREPROC_CACHE_DIR_ENV`] is set.
#[allow(clippy::type_complexity)]
pub(crate) fn try_build_any_config<SC, I>(
    cache: &ProverKeyCache,
    config: SC,
    inputs: I,
    retain_preprocessed: bool,
) -> Result<(System<SC>, ProverKey<SC>), (SC, I)>
where
    SC: ProofConfig + 'static,
    PcsData<SC>: 'static,
    I: IntoIterator<Item: Into<CircuitInputs<ConfigVal<SC>>>>,
{
    let tid = TypeId::of::<SC>();
    if !is_cacheable_type_id(tid) {
        return Err((config, inputs));
    }

    let collected: Vec<CircuitInputs<ConfigVal<SC>>> = inputs.into_iter().map(Into::into).collect();
    let any_config: Box<dyn Any> = Box::new(config);
    let any_inputs: Box<dyn Any> = Box::new(collected);

    macro_rules! dispatch {
        ($ty:ty) => {
            if tid == TypeId::of::<$ty>() {
                let cfg = *any_config
                    .downcast::<$ty>()
                    .expect("TypeId matched concrete config");
                let ins = *any_inputs
                    .downcast::<Vec<CircuitInputs<Val>>>()
                    .expect("Goldilocks config has Goldilocks inputs");
                let (sys, key, _outcome) =
                    cache.new_system_with_outcome(cfg, ins, retain_preprocessed);
                let out_any: Box<dyn Any> = Box::new((sys, key));
                return Ok(*out_any
                    .downcast::<(System<SC>, ProverKey<SC>)>()
                    .expect("TypeId matched concrete (System, ProverKey)"));
            }
        };
    }

    dispatch!(GoldilocksBlake3Config);
    dispatch!(GoldilocksBlake3V6Config);
    dispatch!(GoldilocksBlake3V6Fp2Config);
    dispatch!(GoldilocksBlake3V6ZkConfig);
    dispatch!(GoldilocksBlake3V6ZkFp2Config);

    unreachable!("is_cacheable_type_id covered every dispatched config")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::Expr;
    use crate::lookup::Lookup;
    use crate::system::SystemWitness;
    use crate::types::CommitmentParameters;
    use p3_field::PrimeCharacteristicRing;

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(label: &str) -> Self {
            let pid = std::process::id();
            let seq = TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("multi-stark-cache-{label}-{pid}-{seq}"));
            let _ = fs::remove_dir_all(&path);
            fs::create_dir_all(&path).expect("create temp cache dir");
            Self { path }
        }

        fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    fn v6_config(log_blowup: usize, num_queries: usize) -> GoldilocksBlake3V6Config {
        GoldilocksBlake3V6Config::new(
            CommitmentParameters {
                log_blowup,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
        )
    }

    fn v5_config(log_blowup: usize, num_queries: usize) -> GoldilocksBlake3Config {
        GoldilocksBlake3Config::new(
            CommitmentParameters {
                log_blowup,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
        )
    }

    fn v6_zk_config(log_blowup: usize, num_queries: usize) -> GoldilocksBlake3V6ZkConfig {
        GoldilocksBlake3V6ZkConfig::new(
            CommitmentParameters {
                log_blowup,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
        )
    }

    /// Three-circuit fixture exercising:
    /// 0. Preprocessed indicator column read inside a lookup expression
    ///    (`retain_1x == true`, populates `.orig`).
    /// 1. Preprocessed constant table used only in polynomial constraints
    ///    (`retain_1x == false`).
    /// 2. Pure main-trace circuit with no preprocessed trace (`None` slot).
    #[allow(clippy::type_complexity)]
    fn fixture_circuits_and_traces(
        n: usize,
        offset: usize,
    ) -> (
        Vec<CircuitInputs<Val>>,
        Vec<RowMajorMatrix<Val>>,
        Vec<Vec<Val>>,
    ) {
        let f = Val::from_usize;

        // Circuit 0: main [x], preprocessed [sel_first_row]; pulls x on row 0.
        let prep0 = RowMajorMatrix::new_col((0..n).map(|r| f(usize::from(r == 0))).collect());
        let c0 = CircuitInputs {
            main_width: 1,
            preprocessed: Some(prep0),
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![Lookup::pull(Expr::preprocessed(0), vec![Expr::main(0)])],
            lookup_group_size: 1,
        };
        let t0 = RowMajorMatrix::new_col((0..n).map(|r| f(100 + offset + r)).collect());

        // Circuit 1: main [a, b], preprocessed [c]; enforces a * c == b.
        let prep1 = RowMajorMatrix::new_col((0..n).map(|r| f(3 + offset + r)).collect());
        let c1 = CircuitInputs {
            main_width: 2,
            preprocessed: Some(prep1),
            constraints: vec![Expr::main(0) * Expr::preprocessed(0) - Expr::main(1)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };
        let t1 = RowMajorMatrix::new(
            (0..n)
                .flat_map(|r| {
                    let a = f(r + 1);
                    let c = f(3 + offset + r);
                    [a, a * c]
                })
                .collect(),
            2,
        );

        // Circuit 2: no preprocessed columns; enforces x^2 == y.
        let c2 = CircuitInputs {
            main_width: 2,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };
        let t2 = RowMajorMatrix::new(
            (0..n)
                .flat_map(|r| {
                    let x = f(r + 2);
                    [x, x * x]
                })
                .collect(),
            2,
        );

        let claims = vec![vec![f(100 + offset)]];
        (vec![c0, c1, c2], vec![t0, t1, t2], claims)
    }

    fn find_single_meta_key(dir: &Path) -> [u8; 32] {
        let mut found = Vec::new();
        for entry in fs::read_dir(dir).expect("read cache dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(OsStr::to_str) == Some("meta") {
                let stem = path
                    .file_stem()
                    .and_then(OsStr::to_str)
                    .expect("meta file stem");
                assert_eq!(stem.len(), 64);
                let mut key = [0u8; 32];
                for (i, slot) in key.iter_mut().enumerate() {
                    *slot = u8::from_str_radix(&stem[2 * i..2 * i + 2], 16).expect("hex byte");
                }
                found.push(key);
            }
        }
        assert_eq!(found.len(), 1, "expected exactly 1 .meta entry in cache");
        found[0]
    }

    fn flip_byte_in_file(path: &Path, offset: u64) {
        let mut bytes = fs::read(path).expect("read artifact to corrupt");
        let idx = usize::try_from(offset).expect("offset fits usize");
        assert!(idx < bytes.len(), "corruption offset out of range");
        bytes[idx] ^= 0x01;
        fs::write(path, bytes).expect("write corrupted artifact");
    }

    #[test]
    fn v6_roundtrip_bit_exact_in_memory_and_spilled() {
        let cache_dir = TempDir::new("v6-rt");
        let spill_dir = TempDir::new("v6-spill");
        let (inputs, traces, claims_owned) = fixture_circuits_and_traces(16, 0);
        let claims: Vec<&[Val]> = claims_owned.iter().map(Vec::as_slice).collect();

        // Uncached reference.
        let (ref_sys, ref_key) = System::new_without_preprocessed(v6_config(2, 24), inputs.clone());
        let ref_witness = SystemWitness::from_stage_1_lazy(traces.clone(), &ref_sys);
        let ref_proof = ref_sys.prove_multiple_claims(&ref_key, &claims, ref_witness);
        ref_sys.verify_multiple_claims(&claims, &ref_proof).unwrap();
        let ref_bytes = ref_proof.to_bytes().unwrap();

        // Cold cache write.
        let cache = ProverKeyCache::new(cache_dir.path());
        let (cold_sys, cold_key, cold_outcome) =
            cache.new_system_with_outcome(v6_config(2, 24), inputs.clone(), false);
        assert_eq!(cold_outcome, CacheOutcome::Miss);
        assert_eq!(cold_sys.vk_digest, ref_sys.vk_digest);
        assert_eq!(
            cold_sys.preprocessed_commit.as_ref().unwrap().roots(),
            ref_sys.preprocessed_commit.as_ref().unwrap().roots()
        );
        assert_eq!(cold_sys.preprocessed_indices, ref_sys.preprocessed_indices);
        let cold_witness = SystemWitness::from_stage_1_lazy(traces.clone(), &cold_sys);
        let cold_proof = cold_sys.prove_multiple_claims(&cold_key, &claims, cold_witness);
        cold_sys
            .verify_multiple_claims(&claims, &cold_proof)
            .unwrap();
        assert_eq!(cold_proof.to_bytes().unwrap(), ref_bytes);

        // Warm cache load (in-memory threshold hit).
        let (warm_mem_sys, warm_mem_key, warm_mem_outcome) =
            cache.new_system_with_outcome(v6_config(2, 24), inputs.clone(), false);
        assert_eq!(warm_mem_outcome, CacheOutcome::Hit);
        assert_eq!(warm_mem_sys.vk_digest, ref_sys.vk_digest);
        assert_eq!(
            warm_mem_sys.preprocessed_commit.as_ref().unwrap().roots(),
            ref_sys.preprocessed_commit.as_ref().unwrap().roots()
        );
        let warm_mem_witness = SystemWitness::from_stage_1_lazy(traces.clone(), &warm_mem_sys);
        let warm_mem_proof =
            warm_mem_sys.prove_multiple_claims(&warm_mem_key, &claims, warm_mem_witness);
        warm_mem_sys
            .verify_multiple_claims(&claims, &warm_mem_proof)
            .unwrap();
        assert_eq!(warm_mem_proof.to_bytes().unwrap(), ref_bytes);

        // Warm cache load forced onto zero-copy read-only spilled NVMe handles
        // (even with spill_dir enabled on config AND threshold set to 0).
        let spilled_cache =
            ProverKeyCache::new(cache_dir.path()).with_in_memory_load_threshold_bytes(0);
        let (warm_sp_sys, warm_sp_key, warm_sp_outcome) = spilled_cache.new_system_with_outcome(
            v6_config(2, 24).with_disk_spill(spill_dir.path()),
            inputs,
            false,
        );
        assert_eq!(warm_sp_outcome, CacheOutcome::Hit);
        assert_eq!(warm_sp_sys.vk_digest, ref_sys.vk_digest);
        assert_eq!(
            warm_sp_sys.preprocessed_commit.as_ref().unwrap().roots(),
            ref_sys.preprocessed_commit.as_ref().unwrap().roots()
        );
        let warm_sp_witness = SystemWitness::from_stage_1_lazy(traces, &warm_sp_sys);
        let warm_sp_proof =
            warm_sp_sys.prove_multiple_claims(&warm_sp_key, &claims, warm_sp_witness);
        warm_sp_sys
            .verify_multiple_claims(&claims, &warm_sp_proof)
            .unwrap();
        assert_eq!(warm_sp_proof.to_bytes().unwrap(), ref_bytes);
    }

    #[test]
    fn v5_and_v6_zk_roundtrip_and_retained_preprocessed() {
        let cache_dir = TempDir::new("v5-zk-rt");
        let cache = ProverKeyCache::new(cache_dir.path());

        // Protocol V5 with retained preprocessed matrices (`System::new_cached` path).
        let (inputs_v5, traces_v5, claims_v5_owned) = fixture_circuits_and_traces(16, 7);
        let claims_v5: Vec<&[Val]> = claims_v5_owned.iter().map(Vec::as_slice).collect();
        let (v5_cold, v5_cold_key, out1) =
            cache.new_system_with_outcome(v5_config(2, 20), inputs_v5.clone(), true);
        assert_eq!(out1, CacheOutcome::Miss);
        let (v5_warm, v5_warm_key, out2) =
            cache.new_system_with_outcome(v5_config(2, 20), inputs_v5, true);
        assert_eq!(out2, CacheOutcome::Hit);
        assert_eq!(v5_warm.vk_digest, v5_cold.vk_digest);
        assert_eq!(
            v5_warm.preprocessed_commit.as_ref().unwrap().roots(),
            v5_cold.preprocessed_commit.as_ref().unwrap().roots()
        );
        assert!(v5_warm.circuits[0].preprocessed.is_some());
        assert!(v5_warm.circuits[1].preprocessed.is_some());
        assert!(v5_warm.circuits[2].preprocessed.is_none());
        let p_cold = v5_cold.prove_multiple_claims(
            &v5_cold_key,
            &claims_v5,
            SystemWitness::from_stage_1(traces_v5.clone(), &v5_cold),
        );
        let p_warm = v5_warm.prove_multiple_claims(
            &v5_warm_key,
            &claims_v5,
            SystemWitness::from_stage_1(traces_v5, &v5_warm),
        );
        v5_warm.verify_multiple_claims(&claims_v5, &p_warm).unwrap();
        assert_eq!(p_cold.to_bytes().unwrap(), p_warm.to_bytes().unwrap());

        // Protocol V6-ZK (`GoldilocksBlake3V6ZkConfig`, `new_without_preprocessed`).
        let zk_cfg_probe = v6_zk_config(2, 16);
        let zk_n = (1usize << zk_cfg_probe.min_log_degree()).max(16);
        let (inputs_zk, traces_zk, claims_zk_owned) = fixture_circuits_and_traces(zk_n, 11);
        let claims_zk: Vec<&[Val]> = claims_zk_owned.iter().map(Vec::as_slice).collect();

        let (zk_cold, zk_cold_key, zk_out1) =
            cache.new_system_with_outcome(v6_zk_config(2, 16), inputs_zk.clone(), false);
        assert_eq!(zk_out1, CacheOutcome::Miss);
        let (zk_warm, zk_warm_key, zk_out2) =
            cache.new_system_with_outcome(v6_zk_config(2, 16), inputs_zk, false);
        assert_eq!(zk_out2, CacheOutcome::Hit);
        assert_eq!(zk_warm.vk_digest, zk_cold.vk_digest);
        assert_eq!(
            zk_warm.preprocessed_commit.as_ref().unwrap().roots(),
            zk_cold.preprocessed_commit.as_ref().unwrap().roots()
        );
        let zk_p_cold = zk_cold.prove_multiple_claims(
            &zk_cold_key,
            &claims_zk,
            SystemWitness::from_stage_1_lazy(traces_zk.clone(), &zk_cold),
        );
        zk_cold
            .verify_multiple_claims(&claims_zk, &zk_p_cold)
            .unwrap();
        let zk_p_warm = zk_warm.prove_multiple_claims(
            &zk_warm_key,
            &claims_zk,
            SystemWitness::from_stage_1_lazy(traces_zk, &zk_warm),
        );
        zk_warm
            .verify_multiple_claims(&claims_zk, &zk_p_warm)
            .unwrap();
    }

    #[test]
    fn corrupted_cache_files_detected_and_rebuilt_cleanly() {
        let cache_dir = TempDir::new("corrupt");
        let cache = ProverKeyCache::new(cache_dir.path()).with_verify_mode(CacheVerifyMode::Full);
        let (inputs, traces, claims_owned) = fixture_circuits_and_traces(16, 3);
        let claims: Vec<&[Val]> = claims_owned.iter().map(Vec::as_slice).collect();

        let (orig_sys, orig_key, out) =
            cache.new_system_with_outcome(v6_config(2, 20), inputs.clone(), false);
        assert_eq!(out, CacheOutcome::Miss);
        let orig_proof = orig_sys
            .prove_multiple_claims(
                &orig_key,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &orig_sys),
            )
            .to_bytes()
            .unwrap();
        let key = find_single_meta_key(cache_dir.path());

        let assert_rebuilds_and_repairs = |label: &str| {
            let (rebuilt_sys, rebuilt_key, rebuilt_out) =
                cache.new_system_with_outcome(v6_config(2, 20), inputs.clone(), false);
            assert_eq!(
                rebuilt_out,
                CacheOutcome::RebuiltAfterCorruption,
                "{label}: expected rebuild after corruption"
            );
            assert_eq!(rebuilt_sys.vk_digest, orig_sys.vk_digest);
            assert_eq!(
                rebuilt_sys.preprocessed_commit.as_ref().unwrap().roots(),
                orig_sys.preprocessed_commit.as_ref().unwrap().roots()
            );
            let proof = rebuilt_sys.prove_multiple_claims(
                &rebuilt_key,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &rebuilt_sys),
            );
            rebuilt_sys.verify_multiple_claims(&claims, &proof).unwrap();
            assert_eq!(proof.to_bytes().unwrap(), orig_proof);

            // Subsequent load must hit cleanly after repair.
            let (_warm_sys, _warm_key, warm_out) =
                cache.new_system_with_outcome(v6_config(2, 20), inputs.clone(), false);
            assert_eq!(
                warm_out,
                CacheOutcome::Hit,
                "{label}: expected hit after repair"
            );
        };

        // 1. Corrupt `.meta` payload byte.
        flip_byte_in_file(&cache.entry_meta_path(&key), META_HEADER_LEN_U64);
        assert_rebuilds_and_repairs("meta payload bitflip");

        // 2. Corrupt `.meta` format version header.
        flip_byte_in_file(&cache.entry_meta_path(&key), 8);
        assert_rebuilds_and_repairs("meta version bitflip");

        // 3. Corrupt `.merkle` digest byte.
        flip_byte_in_file(&cache.entry_merkle_path(&key), 0);
        assert_rebuilds_and_repairs("merkle bitflip");

        // 4. Truncate `.merkle`.
        fs::write(cache.entry_merkle_path(&key), [0u8; 17]).unwrap();
        assert_rebuilds_and_repairs("merkle truncated");

        // 5. Corrupt `.lde` interior byte.
        let lde_len = fs::metadata(cache.entry_lde_path(&key)).unwrap().len();
        flip_byte_in_file(&cache.entry_lde_path(&key), lde_len / 2);
        assert_rebuilds_and_repairs("lde middle bitflip");

        // 6. Corrupt `.orig` byte.
        flip_byte_in_file(&cache.entry_orig_path(&key), 0);
        assert_rebuilds_and_repairs("orig bitflip");
    }

    #[test]
    fn key_mismatch_invalidates_without_collision() {
        let cache_dir = TempDir::new("keys");
        let cache = ProverKeyCache::new(cache_dir.path());
        let (base_inputs, _, _) = fixture_circuits_and_traces(16, 0);

        let (sys_base, _, out0) =
            cache.new_system_with_outcome(v6_config(2, 20), base_inputs.clone(), false);
        assert_eq!(out0, CacheOutcome::Miss);

        // Mutate one preprocessed element -> distinct key & different commitment.
        let mut modified_prep = base_inputs.clone();
        modified_prep[1].preprocessed.as_mut().unwrap().values[0] += Val::ONE;
        let (sys_prep, _, out_prep) =
            cache.new_system_with_outcome(v6_config(2, 20), modified_prep, false);
        assert_eq!(out_prep, CacheOutcome::Miss);
        assert_ne!(
            sys_prep.preprocessed_commit.as_ref().unwrap().roots(),
            sys_base.preprocessed_commit.as_ref().unwrap().roots()
        );

        // Mutate one constraint -> distinct key & different vk_digest.
        let mut modified_constraint = base_inputs.clone();
        modified_constraint[2]
            .constraints
            .push(Expr::main(0) - Expr::main(0));
        let (sys_con, _, out_con) =
            cache.new_system_with_outcome(v6_config(2, 20), modified_constraint, false);
        assert_eq!(out_con, CacheOutcome::Miss);
        assert_ne!(sys_con.vk_digest, sys_base.vk_digest);

        // Change log_blowup -> distinct key.
        let (_sys_lb, _, out_lb) =
            cache.new_system_with_outcome(v6_config(3, 20), base_inputs.clone(), false);
        assert_eq!(out_lb, CacheOutcome::Miss);

        // Change num_queries -> distinct key.
        let (_sys_q, _, out_q) =
            cache.new_system_with_outcome(v6_config(2, 28), base_inputs.clone(), false);
        assert_eq!(out_q, CacheOutcome::Miss);

        // Change cap_height -> distinct key (CPU supports cap_height > 0).
        #[cfg(not(feature = "cuda"))]
        {
            let cap1_cfg = GoldilocksBlake3V6Config::new(
                CommitmentParameters {
                    log_blowup: 2,
                    cap_height: 1,
                },
                FriParameters {
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    num_queries: 20,
                    commit_proof_of_work_bits: 0,
                    query_proof_of_work_bits: 0,
                },
            );
            let (_sys_cap, _, out_cap) =
                cache.new_system_with_outcome(cap1_cfg, base_inputs.clone(), false);
            assert_eq!(out_cap, CacheOutcome::Miss);
        }

        // Original key must STILL be a warm hit with identical commitment.
        let (sys_base_hit, _, out_hit) =
            cache.new_system_with_outcome(v6_config(2, 20), base_inputs, false);
        assert_eq!(out_hit, CacheOutcome::Hit);
        assert_eq!(sys_base_hit.vk_digest, sys_base.vk_digest);
        assert_eq!(
            sys_base_hit.preprocessed_commit.as_ref().unwrap().roots(),
            sys_base.preprocessed_commit.as_ref().unwrap().roots()
        );
    }

    #[test]
    fn caller_keyed_lazy_builder_skips_input_generation_on_warm_hit() {
        let cache_dir = TempDir::new("lazy");
        let cache = ProverKeyCache::new(cache_dir.path());
        let (inputs, traces, claims_owned) = fixture_circuits_and_traces(16, 5);
        let claims: Vec<&[Val]> = claims_owned.iter().map(Vec::as_slice).collect();

        // Without retaining preprocessed matrices.
        let mut build_calls = 0usize;
        let (sys1, key1, out1) =
            cache.get_or_build_without_preprocessed(v6_config(2, 20), b"fixture-lazy-v1", || {
                build_calls += 1;
                inputs.clone()
            });
        assert_eq!(out1, CacheOutcome::Miss);
        assert_eq!(build_calls, 1);

        let (sys2, key2, out2) =
            cache.get_or_build_without_preprocessed(v6_config(2, 20), b"fixture-lazy-v1", || {
                build_calls += 1;
                inputs.clone()
            });
        assert_eq!(out2, CacheOutcome::Hit);
        assert_eq!(build_calls, 1, "warm hit must not invoke build_inputs");
        assert_eq!(sys1.vk_digest, sys2.vk_digest);
        let p1 = sys1
            .prove_multiple_claims(
                &key1,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &sys1),
            )
            .to_bytes()
            .unwrap();
        let p2 = sys2.prove_multiple_claims(
            &key2,
            &claims,
            SystemWitness::from_stage_1_lazy(traces.clone(), &sys2),
        );
        sys2.verify_multiple_claims(&claims, &p2).unwrap();
        assert_eq!(p1, p2.to_bytes().unwrap());

        // Retaining preprocessed matrices restores `circuit.preprocessed` without
        // invoking `build_inputs`.
        let mut retained_calls = 0usize;
        let (ret1, _, ret_out1) = cache.get_or_build(v6_config(2, 20), b"fixture-lazy-v1", || {
            retained_calls += 1;
            inputs.clone()
        });
        assert_eq!(ret_out1, CacheOutcome::Miss);
        assert_eq!(retained_calls, 1);

        let (ret2, ret2_key, ret_out2) =
            cache.get_or_build(v6_config(2, 20), b"fixture-lazy-v1", || {
                retained_calls += 1;
                inputs.clone()
            });
        assert_eq!(ret_out2, CacheOutcome::Hit);
        assert_eq!(retained_calls, 1);
        assert_eq!(
            ret1.circuits[0].preprocessed.as_ref().unwrap().values,
            ret2.circuits[0].preprocessed.as_ref().unwrap().values
        );
        assert_eq!(
            ret1.circuits[1].preprocessed.as_ref().unwrap().values,
            ret2.circuits[1].preprocessed.as_ref().unwrap().values
        );
        assert!(ret2.circuits[2].preprocessed.is_none());
        let p_ret = ret2.prove_multiple_claims(
            &ret2_key,
            &claims,
            SystemWitness::from_stage_1(traces, &ret2),
        );
        ret2.verify_multiple_claims(&claims, &p_ret).unwrap();
    }

    /// Stage-1 pinning changes the challenger seed, hence the configuration
    /// fingerprint, so a pinned and an unpinned configuration never share a
    /// cache entry. The row budget is a check of the verifier only and leaves
    /// the fingerprint unchanged; a loaded `System` always carries the
    /// caller's configuration.
    #[test]
    fn pinning_is_part_of_the_config_fingerprint() {
        let plain = v6_config(2, 20);
        let pinned = v6_config(2, 20).with_stage_1_pinning(true);
        assert_ne!(
            plain.cache_config_fingerprint(),
            pinned.cache_config_fingerprint()
        );
        let budgeted = v6_config(2, 20)
            .with_stage_1_pinning(true)
            .with_batch_row_budget(Some(crate::config::BatchRowBudget {
                rows: 1 << 20,
                lookup_rows: 1 << 24,
            }));
        assert_eq!(
            pinned.cache_config_fingerprint(),
            budgeted.cache_config_fingerprint()
        );

        let cache_dir = TempDir::new("pinning-identity");
        let cache = ProverKeyCache::new(cache_dir.path());
        let (inputs, _, _) = fixture_circuits_and_traces(16, 9);
        let (plain_sys, _) = cache.new_system(v6_config(2, 20), inputs.clone());
        assert!(!plain_sys.config.stage_1_pinning());
        let (pinned_sys, _, outcome) = cache.new_system_with_outcome(
            v6_config(2, 20).with_stage_1_pinning(true),
            inputs,
            true,
        );
        assert!(pinned_sys.config.stage_1_pinning());
        assert!(matches!(outcome, CacheOutcome::Miss));
    }

    #[test]
    fn env_helper_and_any_config_dispatch_roundtrip() {
        let cache_dir = TempDir::new("env-dispatch");
        assert!(ProverKeyCache::from_env_value(None).is_none());
        assert!(ProverKeyCache::from_env_value(Some(OsStr::new(""))).is_none());
        let cache = ProverKeyCache::from_env_value(Some(cache_dir.path().as_os_str()))
            .expect("non-empty path builds cache");
        assert_eq!(cache.cache_dir(), cache_dir.path());

        let (inputs, traces, claims_owned) = fixture_circuits_and_traces(16, 9);
        let claims: Vec<&[Val]> = claims_owned.iter().map(Vec::as_slice).collect();

        // Dispatch through the exact type-erased path used by
        // `System::new_without_preprocessed` when `MULTI_STARK_PREPROC_CACHE_DIR` is set.
        let (sys1, key1) = try_build_any_config(&cache, v6_config(2, 20), inputs.clone(), false)
            .ok()
            .expect("GoldilocksBlake3V6Config must be cacheable");
        let (sys2, key2) = try_build_any_config(&cache, v6_config(2, 20), inputs, false)
            .ok()
            .expect("second call must load from cache");
        assert_eq!(sys1.vk_digest, sys2.vk_digest);
        let p1 = sys1
            .prove_multiple_claims(
                &key1,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &sys1),
            )
            .to_bytes()
            .unwrap();
        let p2 = sys2.prove_multiple_claims(
            &key2,
            &claims,
            SystemWitness::from_stage_1_lazy(traces, &sys2),
        );
        sys2.verify_multiple_claims(&claims, &p2).unwrap();
        assert_eq!(p1, p2.to_bytes().unwrap());
    }

    #[test]
    fn no_preprocessed_circuits_cache_cleanly() {
        let cache_dir = TempDir::new("no-prep");
        let cache = ProverKeyCache::new(cache_dir.path());
        let f = Val::from_usize;
        let c = CircuitInputs {
            main_width: 2,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };
        let trace = RowMajorMatrix::new(
            (0..8usize)
                .flat_map(|r| {
                    let x = f(r + 1);
                    [x, x * x]
                })
                .collect(),
            2,
        );
        let (s1, k1, o1) = cache.new_system_with_outcome(v6_config(2, 20), [c.clone()], false);
        assert_eq!(o1, CacheOutcome::Miss);
        assert!(s1.preprocessed_commit.is_none());
        assert!(k1.preprocessed_data.is_none());

        let (s2, k2, o2) = cache.new_system_with_outcome(v6_config(2, 20), [c], false);
        assert_eq!(o2, CacheOutcome::Hit);
        assert_eq!(s1.vk_digest, s2.vk_digest);
        assert!(s2.preprocessed_commit.is_none());
        assert!(k2.preprocessed_data.is_none());

        let no_claims: &[&[Val]] = &[];
        let proof = s2.prove_multiple_claims(
            &k2,
            no_claims,
            SystemWitness::from_stage_1(vec![trace], &s2),
        );
        s2.verify_multiple_claims(no_claims, &proof).unwrap();
    }

    #[test]
    fn compact_no_lde_mode_env_parsing_and_all_configs_roundtrip() {
        assert_eq!(CacheMode::from_env_str("full"), Some(CacheMode::Full));
        assert_eq!(CacheMode::from_env_str("FULL"), Some(CacheMode::Full));
        assert_eq!(
            CacheMode::from_env_str("compact"),
            Some(CacheMode::CompactNoLde)
        );
        assert_eq!(
            CacheMode::from_env_str("compact-no-lde"),
            Some(CacheMode::CompactNoLde)
        );
        assert_eq!(
            CacheMode::from_env_str("no_lde"),
            Some(CacheMode::CompactNoLde)
        );
        assert_eq!(CacheMode::from_env_str("unknown"), None);

        // 1. v5, v6, and v6-zk content-addressed CompactNoLde roundtrip (both
        //    in-memory load threshold and forced spilled LDE recomputation).
        let (inputs, traces, claims_owned) = fixture_circuits_and_traces(32, 7);
        let claims: Vec<&[Val]> = claims_owned.iter().map(Vec::as_slice).collect();

        // v5
        {
            let cache_dir = TempDir::new("compact-v5");
            let cache = ProverKeyCache::new(cache_dir.path()).with_mode(CacheMode::CompactNoLde);
            assert_eq!(cache.mode(), CacheMode::CompactNoLde);

            let (s1, k1, o1) =
                cache.new_system_with_outcome(v5_config(2, 20), inputs.clone(), false);
            assert_eq!(o1, CacheOutcome::Miss);
            let key = find_single_meta_key(cache_dir.path());
            assert!(cache.entry_meta_path(&key).exists());
            assert!(cache.entry_merkle_path(&key).exists());
            assert!(cache.entry_orig_path(&key).exists());
            assert!(
                !cache.entry_lde_path(&key).exists(),
                "CompactNoLde must not persist a .lde file"
            );

            let (s2, k2, o2) =
                cache.new_system_with_outcome(v5_config(2, 20), inputs.clone(), false);
            assert_eq!(o2, CacheOutcome::Hit);
            assert_eq!(s1.vk_digest, s2.vk_digest);
            assert_eq!(
                s1.preprocessed_commit.as_ref().unwrap().roots(),
                s2.preprocessed_commit.as_ref().unwrap().roots()
            );
            let p1 = s1
                .prove_multiple_claims(
                    &k1,
                    &claims,
                    SystemWitness::from_stage_1_lazy(traces.clone(), &s1),
                )
                .to_bytes()
                .unwrap();
            let p2 = s2.prove_multiple_claims(
                &k2,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &s2),
            );
            s2.verify_multiple_claims(&claims, &p2).unwrap();
            assert_eq!(p1, p2.to_bytes().unwrap());
        }

        // v6 (caller-keyed + forced spilled recomputation threshold = 0)
        {
            let cache_dir = TempDir::new("compact-v6");
            let cache = ProverKeyCache::new(cache_dir.path())
                .with_mode(CacheMode::CompactNoLde)
                .with_in_memory_load_threshold_bytes(0);
            let mut calls = 0usize;
            let (s1, k1, o1) =
                cache.get_or_build_without_preprocessed(v6_config(2, 20), b"compact-v6-k1", || {
                    calls += 1;
                    inputs.clone()
                });
            assert_eq!(o1, CacheOutcome::Miss);
            assert_eq!(calls, 1);
            let key = find_single_meta_key(cache_dir.path());
            assert!(!cache.entry_lde_path(&key).exists());
            assert!(cache.entry_orig_path(&key).exists());

            let (s2, k2, o2) =
                cache.get_or_build_without_preprocessed(v6_config(2, 20), b"compact-v6-k1", || {
                    calls += 1;
                    inputs.clone()
                });
            assert_eq!(o2, CacheOutcome::Hit);
            assert_eq!(calls, 1, "CompactNoLde warm hit must skip build_inputs");
            assert_eq!(s1.vk_digest, s2.vk_digest);
            let p1 = s1
                .prove_multiple_claims(
                    &k1,
                    &claims,
                    SystemWitness::from_stage_1_lazy(traces.clone(), &s1),
                )
                .to_bytes()
                .unwrap();
            let p2 = s2.prove_multiple_claims(
                &k2,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &s2),
            );
            s2.verify_multiple_claims(&claims, &p2).unwrap();
            assert_eq!(p1, p2.to_bytes().unwrap());

            // A default Full-mode reader can also warm-load a CompactNoLde entry.
            let full_reader = ProverKeyCache::new(cache_dir.path());
            let (s3, k3, o3) = full_reader.get_or_build_without_preprocessed(
                v6_config(2, 20),
                b"compact-v6-k1",
                || {
                    calls += 1;
                    inputs.clone()
                },
            );
            assert_eq!(o3, CacheOutcome::Hit);
            assert_eq!(calls, 1);
            let p3 = s3.prove_multiple_claims(
                &k3,
                &claims,
                SystemWitness::from_stage_1_lazy(traces.clone(), &s3),
            );
            s3.verify_multiple_claims(&claims, &p3).unwrap();
            assert_eq!(p1, p3.to_bytes().unwrap());
        }

        // v6-zk (hiding PCS, 2x public preprocessed LDE recomputation)
        {
            let cache_dir = TempDir::new("compact-v6zk");
            let cache = ProverKeyCache::new(cache_dir.path()).with_mode(CacheMode::CompactNoLde);
            let (zk_inputs, zk_traces, zk_claims_owned) = fixture_circuits_and_traces(128, 11);
            let zk_claims: Vec<&[Val]> = zk_claims_owned.iter().map(Vec::as_slice).collect();
            let (s1, _k1, o1) =
                cache.new_system_with_outcome(v6_zk_config(3, 8), zk_inputs.clone(), false);
            assert_eq!(o1, CacheOutcome::Miss);
            let key = find_single_meta_key(cache_dir.path());
            assert!(!cache.entry_lde_path(&key).exists());
            assert!(cache.entry_orig_path(&key).exists());

            let (s2, k2, o2) = cache.new_system_with_outcome(v6_zk_config(3, 8), zk_inputs, false);
            assert_eq!(o2, CacheOutcome::Hit);
            assert_eq!(s1.vk_digest, s2.vk_digest);
            assert_eq!(
                s1.preprocessed_commit.as_ref().unwrap().roots(),
                s2.preprocessed_commit.as_ref().unwrap().roots()
            );
            let p2 = s2.prove_multiple_claims(
                &k2,
                &zk_claims,
                SystemWitness::from_stage_1_lazy(zk_traces, &s2),
            );
            s2.verify_multiple_claims(&zk_claims, &p2).unwrap();
        }
    }
}
