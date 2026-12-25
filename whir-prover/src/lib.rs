//! `whir-prover`: standalone Protocol `v7` / `v7-zk` WHIR prover & verifier over
//! `GoldilocksExt5 = Fp[X]/(X^5 - 3)` and RFC 7693 `BLAKE2b-512`.
//!
//! Includes:
//! - Exact `BLAKE2b-512` 16-byte `personal` domain tags (`ix/whir/*`) matching
//!   `Cryptix/CertiFRI/P3/V7Transcript.lean` and `Cryptix.CertiWHIR`.
//! - Two-cursor wire framing (`[0xF9, 0x04, 0x00, 0x06]` transparent and
//!   `[0xF9, 0x05, 0x00, 0x06]` hiding `v7-whir-128-zk`).
//! - Pruned binary `BLAKE2b-512` Merkle trees (`cap_height = 0`) with a
//!   `leanVM`-style `CutTree` prover memory optimization producing byte-identical
//!   proofs.
//! - Odd-characteristic multilinear folding `(1 - α) * a + α * b`, `k = 3`
//!   (8-ary leaf packing), `domain_shrink = 1`, `fln = 8`, `ood_samples = 2`,
//!   and parallel `rayon` `qpow = 28` grinding.
//! - ZOOK (`ePrint 2026/391`) zero-knowledge mode with `64 B` keyed
//!   `BLAKE2b-512` leaf salts, strict Fiat-Shamir ordering (`maskTarget` absorbed
//!   before `zookRho` and `batchGamma`), and unconditional MSB witness blinding
//!   (`P_ext(X) = P_col(X) + X^N P_rnd(X)`).
//! - 1-tree `pre`-free Hop-4 sumcheck-for-AIR + genuine GKR Rational LogUp (`hop4_air`).
//! - Optional NVIDIA CUDA backend (`--features cuda`, zero `nvcc` dependency by default)
//!   accelerating coset NTT, salted `BLAKE2b-512` Merkle commitment, `Fp^5` sumcheck/folding,
//!   and `WHIR_POW` grinding with 100% bit-identical proof output.

#[cfg(feature = "cuda")]
pub mod cuda;
pub mod field_ext5;
pub mod hop4_air;
pub mod merkle;
pub mod sumcheck;
pub mod transcript;
pub mod whir;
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
#[cfg(feature = "cuda")]
pub use hop4_air::{prove_hop4_transparent_cuda, prove_hop4_zk_cuda};
pub use hop4_air::{
    Hop4Instance, Hop4ProofStats, Hop4Witness, prove_hop4_transparent,
    prove_hop4_transparent_with_backend, prove_hop4_zk, prove_hop4_zk_with_backend,
    verify_hop4_transparent, verify_hop4_zk,
};
pub use transcript::WhirDomain;
#[cfg(feature = "cuda")]
pub use whir::prove_whir_cuda;
pub use whir::{
    CommittedBaseOracle, WhirParams, WhirProofStats, commit_base_oracle, prove_whir,
    prove_whir_multi, prove_whir_precommitted, prove_whir_with_backend, verify_whir,
    verify_whir_multi,
};
pub use wire::{HEADER_TRANSPARENT, HEADER_ZK, IX_VERSION, WireError};
#[cfg(feature = "cuda")]
pub use zook::prove_whir_zk_cuda;
pub use zook::{
    CommittedZkOracle, ExtraMaskOpening, commit_zk_oracle, eval_msb_sparse_weight,
    msb_blind_column, msb_blind_column_with_rand, prove_whir_zk, prove_whir_zk_multi,
    prove_whir_zk_precommitted, prove_whir_zk_with_backend, verify_whir_zk, verify_whir_zk_multi,
    verify_whir_zk_with_weight,
};
