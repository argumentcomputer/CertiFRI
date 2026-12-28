//! `zkml-whir`: Track C ("Verified Sable") zkML proving & verification library over
//! `Cryptix`'s 128-bit PQ QROM `Goldilocks^5 + BLAKE2b-512` `CertiWHIR` ZK stack.
//!
//! Zero algebraic hashes (`Poseidon2`, `Tip5`, `Monolith` explicitly forbidden).
//!
//! Modules:
//! - [`b2m16`]: Exact `B2M16` (`Cryptix.B2M16`) streaming Merkle root, `TensorBlobV1` (`0xE9 14`)
//!   canonical codec, and exact single-limb Goldilocks `INT8` / `FP8 E4M3FN` encoders.
//! - [`weight_commit`]: Offline non-depleting `CertiWHIR` RS Weight MLE commitments
//!   (`W + Z_H · R` → `64 B` root `C_W`), supporting BOTH open-weight direct MLE opening
//!   and private-weight blinded `ZOOK` evaluation opening + `B2M16 ↔ CertiWHIR` offline
//!   binding certificate.
//! - [`thaler_sumcheck`]: Degree-2 Thaler matmul sumcheck (`MK + KN + 2K` `Fp^5` ops,
//!   zero intermediate AIR witness commitment) + batched `Q, K, V` multi-matmul folding `X`
//!   once, directly opening weights against offline `C_W` in both open-weight and
//!   private-weight `ZOOK` modes.
//! - [`jagged_pcs`]: Jagged PCS (`ePrint 2025/917`) adapter over `CertiWHIR`, packing
//!   heterogeneous unequal-height ML tensors & `254–512`-row LUTs into one power-of-2
//!   `CertiWHIR` oracle with zero inter-table padding waste and $O(T \log N)$ 4-state
//!   branching-program verifier reduction.

pub mod b2m16;
pub mod jagged_pcs;
pub mod thaler_sumcheck;
pub mod weight_commit;

pub use b2m16::{
    B2M16_CHUNK_SIZE, DecodedTensorBlob2D, FP8_E4M3FN_MAX_K, FP8_E4M3FN_MAX_SCALED,
    TENSOR_BLOB_V1_HEADER, TensorBlobError, WeightDType, b2m16_root, decode_fp8_e4m3fn_scaled,
    decode_tensor_blob_v1_2d, decode_weights_to_goldilocks, encode_tensor_blob_v1_2d,
    fp8_e4m3fn_to_val, int8_to_val, pad_matrix_row_major, signed_i64_to_val,
};
pub use jagged_pcs::{
    HEADER_JAGGED_PCS, JaggedCommitment, JaggedEvalClaim, JaggedEvalProof, JaggedLayout,
    JaggedProofStats, jagged_piece_eval, prove_jagged_eval, verify_jagged_eval,
};
pub use thaler_sumcheck::{
    BatchedMatmulProof, BatchedMatmulStats, HEADER_THALER_BATCHED, HEADER_THALER_OPEN,
    HEADER_THALER_PRIVATE, OpenMatmulProof, PrivateMatmulProof, ThalerMatmulStats,
    compute_matmul_goldilocks, prove_batched_qkv_matmul, prove_thaler_matmul_open,
    prove_thaler_matmul_private, verify_batched_qkv_matmul, verify_batched_qkv_matmul_claims,
    verify_thaler_matmul_open, verify_thaler_matmul_open_claims, verify_thaler_matmul_private,
    verify_thaler_matmul_private_claims,
};
pub use weight_commit::{
    HEADER_OPEN_WEIGHT, HEADER_PRIVATE_WEIGHT, HEADER_WEIGHT_BINDING, MultiWeightCommitment,
    PrivateWeightMaskOracle, SecurityPreset, WeightBindingCert, WeightCommitment,
    WeightOpeningStats, ml_whir_params, verify_open_weight_mle, verify_open_weight_multi_mle,
    verify_private_weight_zook, verify_weight_binding_against_blob, verify_weight_binding_cert,
};
