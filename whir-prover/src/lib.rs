//! `whir-prover`: standalone Protocol `v7` / `v7-zk` WHIR & Option D2 (`WHIR-in-WHIR`)
//! prover & verifier over `GoldilocksExt5 = Fp[X]/(X^5 - 3)` and RFC 7693 `BLAKE2b-512`.
//!
//! Includes:
//! - Exact `BLAKE2b-512` 16-byte `personal` domain tags (`ix/whir/*` & `ix/v7/*`) matching
//!   `Cryptix/CertiFRI/P3/V7Transcript.lean` and `Cryptix.CertiWHIR`.
//! - Two-cursor wire framing (`[0xF9, 0x04, 0x00, 0x06]` transparent and
//!   `[0xF9, 0x05, 0x00, 0x06]` hiding `v7-whir-128-zk`) plus `141 B` `WhirEnvelopeHeaderV2`
//!   (strict `< 512,000 B`, rejecting `v1` stubs fail-closed).
//! - Pruned binary `BLAKE2b-512` Merkle trees (`cap_height = 0`) with column-panel +
//!   sub-coset streamed Round-0 LDE & `CutTree` (`cut = 4`) keeping peak RAM/VRAM bounded
//!   even on `400–640 GiB` LDEs while producing 100% bit-identical proofs.
//! - ZOOK (`ePrint 2026/391`) zero-knowledge mode with caller-supplied deterministic
//!   `zk_seed: Option<&[u8; 32]>` (closes `audit-w3-helium` P2-1!) or OS CSPRNG entropy,
//!   `64 B` keyed `BLAKE2b-512` leaf salts, strict Fiat-Shamir ordering, and unconditional
//!   MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`).
//! - Generic `AirSpec` trait, `4`-ary GKR Rational LogUp (`L_gkr = m + 2`, `16` leaves/macro-row),
//!   degree-5 banked outer AIR, and degree-2 shift-batching sumcheck (`hop4_air`), shared
//!   `Blake2b512Chip` + algebraic `ByteXorLut(2^16)` + `Carry4Lut(81)` + `Ext5ArithChip` (`gadgets`),
//!   real fixed-VK `Hop 3` `BatchVerifierV7` AIR (`hop3_v7_aggr_air`), and real `Hop 4`
//!   `verifyTransparentMulti` AIR (`hop4_whir_ver_air`).
//! - Optional NVIDIA CUDA backend (`--features cuda`, zero `nvcc` dependency by default).

#[cfg(feature = "cuda")]
pub mod cuda;
pub mod akita_trace;
pub mod field_ext5;
pub mod gadgets;
pub mod hop3_v7_aggr_air;
pub mod hop4_air;
pub mod hop4_whir_ver_air;
pub mod merkle;
pub mod micro_vm;
pub mod sumcheck;
pub mod transcript;
pub mod v7_wire;
pub mod vm_core_air_eval;
pub mod vm_stdlib;
pub mod whir;
pub mod whir_ver_air;
pub mod wire;
pub mod zook;

/// Execution backend for `whir-prover` proving routines.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub enum WhirBackend {
    /// Multi-threaded CPU prover (`rayon` + `p3-dft`).
    #[default]
    Cpu,
    /// NVIDIA CUDA GPU prover (`--features cuda`).
    #[cfg(feature = "cuda")]
    Cuda,
}

impl WhirBackend {
    /// Returns [`WhirBackend::Cuda`] when compiled with `--features cuda` and an
    /// NVIDIA GPU is available at runtime; otherwise returns [`WhirBackend::Cpu`].
    pub fn best_available() -> Self {
        #[cfg(feature = "cuda")]
        {
            if cuda_available() {
                return Self::Cuda;
            }
        }
        Self::Cpu
    }

    /// Returns `true` if this backend executes on CUDA GPU.
    #[inline]
    pub const fn is_cuda(self) -> bool {
        match self {
            Self::Cpu => false,
            #[cfg(feature = "cuda")]
            Self::Cuda => true,
        }
    }

    /// Short human-readable backend label (`"cpu"` or `"cuda"`).
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            #[cfg(feature = "cuda")]
            Self::Cuda => "cuda",
        }
    }
}

#[cfg(feature = "cuda")]
pub use cuda::{
    CudaCommittedBaseOracle, CudaCommittedZkOracle, CudaContext, CudaError, configured_device,
    cuda_available, device_count, device_memory_info,
};
pub use field_ext5::{Digest64, Ext5, Val};
pub use akita_trace::{
    AkitaExecution, AkitaTapes, AkitaTrace, akita_tapes, build_akita_trace, measure_akita_execution,
};
pub use gadgets::{AirSpec, CoreChipAir, DOM_V7_VK_AUTH, SignedBusTuple};
pub use hop3_v7_aggr_air::{
    CompiledHop3Program, Hop3RomSpec, Hop3V7AggrAir, build_prog_verify_batch_v7,
    compute_hop3_vk_digest64, estimate_hop3_min_tier, prove_hop3_transparent, v7_claim_digest64,
    verify_hop3_transparent,
};
pub use hop4_air::{
    AirTransparentVerifyResult, AirZkMaskLayout, ExternalAirOpening, ExternalAirProof,
    Hop4ProofStats, build_air_init_seed, check_air_targets, prove_air_external_cpu, verify_air_external,
    pack_hop4_envelope, parse_air_transparent_section, prove_air_transparent, prove_air_zk,
    prove_air_zk_seeded, unpack_hop4_envelope, validate_air_zk_layout, validate_hop4_zk_params,
    verify_air_transparent, verify_air_zk,
};
pub use hop4_whir_ver_air::{
    CompiledHop4Program, CompiledHop4WhirVer, HOP4A_VK_DIGEST_DOMAIN, Hop4InnerSpec,
    Hop4WhirVerAir, build_hop4_whir_ver, build_prog_verify_whir, compute_hop4a_vk_digest64,
    encode_hop4_whir_ver_witness_tapes, encode_hop4_witness_tapes, hop3_params_for_tier,
    hop4_params_for_preset, hop4a_m24_params_for_preset, prove_hop4_bound_transparent,
    prove_hop4_bound_zk_seeded, prove_hop4_bridged_zk_seeded, verify_hop4_bound_envelope,
    verify_hop4_bound_envelope_bridged,
};
pub use whir_ver_air::{
    CompiledWhirVerDag, DagEntry, DagGate, PHASE_LUT_SIZE, PhaseEntry, PhaseProgramBuilder,
    WhirVerAir, WhirVerCoprocEvent, WhirVerFsmStep, WhirVerFsmTrace, compile_whir_ver_dag,
    compile_whir_ver_trace_to_air, estimate_whir_ver_macro_rows, run_whir_ver_fsm,
    whir_ver_boundary_tuples,
};
pub use micro_vm::{
    MicroInstr, MicroVmTrace, ProgramBuilder, compile_micro_vm_trace_to_air,
    compute_prog_rom_digest64, estimate_micro_vm_macro_rows, run_micro_vm,
};
pub use v7_wire::{
    DecodedV7System, V7BatchChallenger, V7FriParams, V7KeyCircuit, V7Lookup, V7Node,
    V7PinnedBatchProof, check_v7_fixed_active_ok, compute_v7_vk_auth_digest_64,
    decode_v7_key_bytes, decode_v7_pinned_batch_proof, encode_v7_key_bytes, v7_vk_auth_preimage,
    verify_v7_batch_ref,
};
pub use transcript::WhirDomain;
#[cfg(feature = "cuda")]
pub use whir::prove_whir_cuda;
pub use whir::{
    CommittedBaseOracle, PanelStreamConfig, WhirParams, WhirProofStats, commit_base_oracle,
    commit_base_oracle_paneled, prove_whir, prove_whir_multi, prove_whir_precommitted,
    prove_whir_with_backend, verify_whir, verify_whir_multi,
};
pub use wire::{
    EXT_DEGREE_FP5, HEADER_TRANSPARENT, HEADER_ZK, Hop3Tier, IX_VERSION,
    WHIR_ENVELOPE_HEADER_LEN, WHIR_ENVELOPE_VERSION_V2, WHIR_MAX_ENVELOPE_BYTES,
    WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES, WhirEnvelopeHeaderV2, WhirEnvelopePreset, WireError,
};
#[cfg(feature = "cuda")]
pub use zook::{prove_whir_zk_cuda, prove_whir_zk_cuda_seeded};
pub use zook::{
    CommittedZkOracle, ExtraMaskOpening, commit_zk_oracle, commit_zk_oracle_paneled_seeded,
    commit_zk_oracle_seeded, eval_msb_sparse_weight, msb_blind_column, msb_blind_column_seeded,
    msb_blind_column_with_rand, prove_whir_zk, prove_whir_zk_multi, prove_whir_zk_precommitted,
    prove_whir_zk_seeded, prove_whir_zk_with_backend, prove_whir_zk_with_backend_seeded,
    verify_whir_zk, verify_whir_zk_multi, verify_whir_zk_with_weight,
};
