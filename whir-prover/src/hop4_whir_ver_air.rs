//! `Hop 4`: Unforgeable Zero-ROM `WhirVerAir` `verifyTransparentMulti` AIR
//! (`F9 05` ZK / `F9 04` transparent, `< 500 KiB` = `< 512,000 B`)
//! (`whir-d2-interface-spec.md` §4–§5 & §8, Path I `#1274` / `#1276` / `#1277`).
//!
//! Verifies **100% of BOTH:**
//! 1. **Direct `Hop 3 -> Hop 4` (`via_m24_bridge = false`):** verifies a transparent `F9 04`
//!    `CoreChipAir` v2 `Hop 3` proof (`S = 1` at `m_3 = 24, b0 = 8, fln = 9, R = 5, qpow = 32`
//!    -> `Hop 4` `m_4 = 22` ZK `< 500 KiB`).
//! 2. **Bridged `Hop 3 -> Hop 4a (m = 24 trans) -> Hop 4b (m = 22 ZK)` (`via_m24_bridge = true`,
//!    `flags` bit 3 = `1`):** verifies a transparent `F9 04` `WhirVerAir` `Hop 4a` proof (`S <= 8`)
//!    with the **exact same `WhirVerAir` circuit** via `innerDagDigest64`!
//!
//! Zero skipped rounds, zero skipped queries, zero host challenge injection, zero `d_pub`
//! statement bypass, strict outer sumcheck degree `<= 5`, and `< 1,044,480` macro-rows at `m_4 = 22`!

use std::collections::BTreeMap;

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_util::reverse_bits_len;

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_GENERATOR, Val, digest64_to_bytes, ext5_from_le_bytes,
    two_adic_root, val_from_le_bytes,
};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, CoreExpr, DOM_WHIR_ABSORB, DOM_WHIR_LEAF,
    DOM_WHIR_OOD, DOM_WHIR_POW, DOM_WHIR_SQUEEZE, DOM_WHIR_SUMCHECK, DOM_WHIR_TX_INIT, INV_2_U64,
    LOGUP_LEAVES_PER_MACRO, SignedBusTuple, TAG_PUB_IO, XOR_LUT_MACRO_ROWS,
    digest64_to_pub_io_tuples, eval_core_air_constraints_gen, eval_core_logup_leaves_folded_gen,
    micro_vm_boundary_tuples,
};
use crate::hop3_v7_aggr_air::{
    HOP3_PUB_IO_DOMAIN, HOP3_VK_DIGEST_DOMAIN, Hop3RomSpec, compute_hop3_vk_digest64,
};
use crate::hop4_air::{
    Hop4ProofStats, gkr_layer_schedule, prove_air_transparent, prove_air_zk_seeded,
    unpack_hop4_envelope, verify_air_transparent, verify_air_zk,
};
use crate::merkle::verify_pruned_opening_traced;
use crate::micro_vm::{SPLIT_MODE_BIT, SPLIT_MODE_BYTE, SPLIT_MODE_U32};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::whir::WhirParams;
use crate::whir_ver_air::{
    CompiledWhirVerDag, DagSym, OP_CH_B2_CALL, OP_CH_B2_READ_OUT, OP_CH_DAG_POP, OP_CH_DAG_PUSH,
    OP_CH_E_ROTATE, OP_CH_GET_E0, OP_CH_MOV_A1, OP_CH_MOV_IDX, OP_CH_MOV_J, OP_CH_MRK_MARK_NODE,
    OP_CH_MRK_MERGE_INT, OP_CH_MRK_MERGE_SIB0, OP_CH_MRK_MERGE_SIB1, OP_CH_PACK_U32_PAIR,
    OP_CH_PACK_VAL_PAIR, OP_CH_PUB_IO, OP_CH_SET_E0, OP_CH_SPLIT_U64, OP_CH_STORE_A0, OP_CH_WIT_A0,
    OP_FSM_HALT_ACCEPT, OP_FSM_RET_A0, OP_M_FOLD_PAIR, OP_M_HORNER, OP_M_LIN_MEM, OP_M_LOAD_A0,
    OP_M_LOAD_E, OP_M_LOAD_Y, OP_M_MUL_MEM, OP_M_PW_TERM, OP_M_REG_LIN, OP_M_STORE_E,
    OP_M_STORE_IMM, OP_M_Y_SQ, OP_MRK_ASSERT_E0, OP_MRK_INV, OP_MRK_LEAF_R0_EVEN,
    OP_MRK_LEAF_R0_ODD, PhaseEntry,
    PhaseProgramBuilder, REG_A0, REG_A1, REG_IDX, REG_J, WhirVerAir, compile_whir_ver_dag,
    compile_whir_ver_trace_to_air, estimate_whir_ver_macro_rows,
    eval_whir_ver_air_constraints_gen, eval_whir_ver_logup_leaves_folded_gen, run_whir_ver_fsm,
    whir_ver_boundary_tuples,
};
use crate::wire::{
    HEADER_TRANSPARENT, HEADER_ZK, Hop3Tier, ProofReader, WHIR_ENVELOPE_HEADER_LEN,
    WHIR_MAX_ENVELOPE_BYTES, WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES, WhirEnvelopeHeaderV2,
    WhirEnvelopePreset, WireError,
};

/// Domain-separation prefix for `Hop 4` `pub_io_bytes` (`16 B`).
pub const HOP4_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop4/v2\0";

/// Domain-separation prefix for `Hop 4a` `m = 24` transparent VK digest (`19 B`, `#1275`/`#1277`).
pub const HOP4A_VK_DIGEST_DOMAIN: &[u8; 19] = b"ix/whir/hop4avk/v2\0";

/// Pinned production `Hop 4` direct `Shard1` (`m_3=24, b0=8`) `WhirVerAir` metadata & `innerDagDigest64` (`§8.7`).
pub const HOP4_DIRECT_SHARD1_PHASE_LUT_LEN: usize = 2_000;
pub const HOP4_DIRECT_SHARD1_DAG_LEN: usize = 3_488;
pub const HOP4_DIRECT_SHARD1_MEM_SIZE: usize = 7_564;
pub const HOP4_DIRECT_SHARD1_DAG_DIGEST64_HEX: &str = "c7bf0ec4ab3c69c2dace04eb745c1421ccb3ee80334cefd3c0f115e22c54d302c2ee159e69ee90e8fa8c53c5713ed66a049bab01de4fa670ff001b6fbe369456";

/// Pinned production `Hop 4` direct `Shards5` (`m_3=26, b0=5`) `WhirVerAir` metadata & `innerDagDigest64` (`§8.7`).
pub const HOP4_DIRECT_SHARDS5_PHASE_LUT_LEN: usize = 2_000;
pub const HOP4_DIRECT_SHARDS5_DAG_LEN: usize = 3_520;
pub const HOP4_DIRECT_SHARDS5_MEM_SIZE: usize = 9_100;
pub const HOP4_DIRECT_SHARDS5_DAG_DIGEST64_HEX: &str = "1c23d4f1ddd4d24d9a81dd13f5d31f09170348f880720cdc482252953ace9dddb177a96c03454e10d7a2ae750b3bf42fece63f77a0aa53fb648f88fb7ff01ea6";

/// Pinned production `Hop 4` direct `Shards8` (`m_3=27, b0=5`) `WhirVerAir` metadata & `innerDagDigest64` (`§8.7`).
pub const HOP4_DIRECT_SHARDS8_PHASE_LUT_LEN: usize = 2_000;
pub const HOP4_DIRECT_SHARDS8_DAG_LEN: usize = 3_536;
pub const HOP4_DIRECT_SHARDS8_MEM_SIZE: usize = 9_100;
pub const HOP4_DIRECT_SHARDS8_DAG_DIGEST64_HEX: &str = "19d30106482f53304dfeead60953676300dd042a5d6ab0eb0638ac8447e109fa3d2c9cc5b6c84826225571f858e34bc4fb89b61b1731b5c379e86933a8b74161";

/// Pinned production `Hop 4b` bridged (`Shards8` -> `Hop 4a m=24 v7-J`) `WhirVerAir` metadata & `innerDagDigest64` (`§8.7`).
pub const HOP4B_BRIDGED_SHARDS8_V7J_PHASE_LUT_LEN: usize = 2_006;
pub const HOP4B_BRIDGED_SHARDS8_V7J_DAG_LEN: usize = 8_696;
pub const HOP4B_BRIDGED_SHARDS8_V7J_MEM_SIZE: usize = 7_564;
pub const HOP4B_BRIDGED_SHARDS8_V7J_DAG_DIGEST64_HEX: &str = "e69fe7c6aeb46a43d2934ada36b5668a238002794881f9b3de2375339d8b54891fa099cc2de7f82ad73f744da01ec2b5aba3f91813b9deb35d1812eaaf7f37b2";

/// Computes canonical `hop4aVkDigest64 = WHIR_TX_INIT(b"ix/whir/hop4avk/v2\0" ||
/// hop4a_params.encode_seed_header(F9 04, 0) || innerVkDigest64 || hop3VkDigest64)`.
pub fn compute_hop4a_vk_digest64(
    hop4a_params: &WhirParams,
    inner_vk_digest_64: &Digest64,
    hop3_vk_digest_64: &Digest64,
) -> Digest64 {
    let seed_hdr = hop4a_params.encode_seed_header(HEADER_TRANSPARENT, 0);
    let mut msg = Vec::with_capacity(HOP4A_VK_DIGEST_DOMAIN.len() + seed_hdr.len() + 128);
    msg.extend_from_slice(HOP4A_VK_DIGEST_DOMAIN);
    msg.extend_from_slice(&seed_hdr);
    msg.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
    msg.extend_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
    WhirDomain::TxInit.hash_digest64(&msg)
}

/// Specifies which inner transparent `F9 04` proof this `WhirVerAir` instance verifies.
#[derive(Clone, Debug)]
pub enum Hop4InnerSpec {
    /// Direct `Hop 3` (`CoreChipAir` v2 Micro-VM) -> `Hop 4` (`WhirVerAir`, `via_m24_bridge = false`).
    CoreChipHop3(Hop3RomSpec),
    /// Bridged `Hop 4a` (`WhirVerAir` `m = 24` transparent) -> `Hop 4b` (`WhirVerAir` `m = 22` ZK,
    /// `via_m24_bridge = true`, `flags` bit 3 = `1`).
    WhirVerHop4a {
        /// Inner `Hop 3` parameters bound into `hop3VkDigest64`.
        hop3_params: WhirParams,
        /// Pinned `innerDagDigest64` of `Hop 4a`'s `WhirVerAir`.
        hop4a_dag_digest_64: Digest64,
        /// `s_DagAuth` entry count of `Hop 4a` (multiple of 8).
        hop4a_dag_len: usize,
        /// `MEM_SIZE` of `Hop 4a`.
        hop4a_mem_size: usize,
        /// `PhaseProgLut` table of `Hop 4a` (`<= 1024` entries).
        hop4a_phase_table: Vec<PhaseEntry>,
    },
}

impl Hop4InnerSpec {
    #[inline]
    pub fn is_bridged(&self) -> bool {
        matches!(self, Self::WhirVerHop4a { .. })
    }
}

/// Compiled zero-ROM `WhirVerAir` verifier artifact (`WhirVerDag` + `PhaseProgLut`).
#[derive(Clone, Debug)]
pub struct CompiledHop4WhirVer {
    pub dag: CompiledWhirVerDag,
    pub phase_table: Vec<PhaseEntry>,
    pub mem_size: usize,
    pub labels: BTreeMap<String, u16>,
    pub n_startup_consts: usize,
}

/// Backwards-compatible alias for [`CompiledHop4WhirVer`].
pub type CompiledHop4Program = CompiledHop4WhirVer;

impl CompiledHop4WhirVer {
    pub fn nearest_label(&self, st: u16) -> Option<(String, u16)> {
        self.labels
            .iter()
            .filter(|&(_, &lst)| lst <= st)
            .max_by_key(|&(_, &lst)| lst)
            .map(|(k, &lst)| (k.clone(), st - lst))
    }
}

/* ============================================================================
 * 1. Fixed `WhirVerDag` I/O Register Layout (`dag_reg::*`)
 * ============================================================================ */

mod dag_reg {
    // P0-2: shifted `>= 8` (starting at `16`) as defense-in-depth; `FLAT120` = `80 + 40` (P0-1).
    pub(super) const PUB_INNER_VK: u16 = 16; // 16 scalar u32 limbs
    pub(super) const PUB_CLAIM_DIG: u16 = 32; // 16 scalar u32 limbs
    pub(super) const PUB_HOP3_VK: u16 = 48; // 16 scalar u32 limbs (bridged only)
    pub(super) const ALPHA_LU: u16 = 64;
    pub(super) const BETA_BUS: u16 = 65;
    pub(super) const FLAT120: u16 = 66; // 80 w_cur + 40 w_shift
    pub(super) const Z_HI: u16 = 186; // m_hi <= 30
    pub(super) const R_SLOT: u16 = 218; // 4
    pub(super) const TAU_HI: u16 = 222; // m_hi <= 30
    pub(super) const R_HI_LU: u16 = 254; // m_hi <= 30
    pub(super) const ZETA: u16 = 286;
    pub(super) const LAM_NUM: u16 = 287;
    pub(super) const LAM_DEN: u16 = 288;
    pub(super) const Z_0: u16 = 289;
    pub(super) const Z_1: u16 = 290;
    pub(super) const MU_A: u16 = 291;
    pub(super) const MU_B: u16 = 292;
    pub(super) const MU_C: u16 = 293;
    pub(super) const MU_D: u16 = 294;
    pub(super) const GAMMA_SH: u16 = 295;
    pub(super) const Z_WHIR: u16 = 296; // m_inner <= 30
    pub(super) const TARGETS: u16 = 328; // 20
    pub(super) const BATCH_GAMMA: u16 = 348;

    // Phased algebraic outputs:
    pub(super) const OUT_PUB_RAT: u16 = 352;
    pub(super) const OUT_AIR_RHS: u16 = 353;
    pub(super) const OUT_SHIFT_CLAIM: u16 = 354;
    pub(super) const OUT_SHIFT_RHS: u16 = 355;
    pub(super) const OUT_WHIR_INIT_CLAIM: u16 = 356;

    // Contiguous static constant block (`360 .. 360 + N_CONST`, popped once at startup!):
    pub(super) const CONST_BASE: u16 = 360;
    pub(super) const FIRST_ALLOC_REG: u16 = 1024;
}

/* ============================================================================
 * 2. Fixed `WhirVerFsm` RAM Layout (`h4m::*`)
 * ============================================================================ */

mod h4m {
    pub(super) const CONST_ZERO: u64 = 0; // zero-initialized by s_Mem
    // Popped once from `dag_reg::CONST_BASE`:
    pub(super) const INIT_CONST_BASE: u64 = 1;
    pub(super) const CONST_ONE: u64 = 1;
    pub(super) const CONST_INV2: u64 = 2;
    pub(super) const CONST_GEN7: u64 = 3;
    pub(super) const CONST_2_32: u64 = 4;
    pub(super) const TWID_2X: u64 = 5; // 15 entries: `2 * twiddle` for k<=4 (`8+4+2+1`)
    pub(super) const GKR_L_TBL: u64 = 20; // 16 entries
    pub(super) const GKR_STEP_TBL: u64 = 36; // 16 entries
    pub(super) const R_Q: u64 = 52; // 8 entries
    pub(super) const R_LL: u64 = 60; // 8 entries
    pub(super) const R_TWO_LL: u64 = 68; // 8 entries (`2^ll`)
    pub(super) const R_REM_BITS: u64 = 76; // 8 entries (`32 - ll`)
    pub(super) const R_FS: u64 = 84; // 8 entries (`(r+1)*k`)
    pub(super) const OM_BITS_29: u64 = 92; // 29 entries (`omega_{29+k}^{2^{28-b}}`)
    pub(super) const VK_PREFIX_BYTES: u64 = 121; // up to 160 bytes (max 151 B for R=6!)
    pub(super) const AIR_SEED_U32: u64 = 281; // up to 42 u32 words
    pub(super) const WHIR_SEED_U32: u64 = 323; // up to 38 u32 words
    pub(super) const INIT_CONST_END: u64 = 361;

    // Runtime-constructed basis vectors & return addresses:
    pub(super) const CONST_EXT_X: u64 = 368; // [0, 1, 0, 0, 0]
    pub(super) const CONST_EXT_X2: u64 = 369; // [0, 0, 1, 0, 0]
    pub(super) const RA_L0: u64 = 370;
    pub(super) const RA_L1: u64 = 371;
    pub(super) const RA_L2: u64 = 372;

    // Arguments & return values:
    pub(super) const ARG0: u64 = 373;
    pub(super) const ARG1: u64 = 374;
    pub(super) const ARG2: u64 = 375;
    pub(super) const RET0: u64 = 376;
    pub(super) const TMP_ST: u64 = 377; // scratch for bug-proof `store_indexed_e`!

    // BLAKE2b streaming & challenger state:
    pub(super) const B2_NEXT_H: u64 = 378;
    pub(super) const B2_DOM: u64 = 379;
    pub(super) const B2_IS_FIRST: u64 = 380;
    pub(super) const B2_H_PREV: u64 = 381;
    pub(super) const B2_T_LO: u64 = 382;
    pub(super) const B2_W_CNT: u64 = 383;
    pub(super) const B2_BYTE_ACC: u64 = 384;
    pub(super) const B2_BYTE_SHIFT: u64 = 385;
    pub(super) const B2_PAIR_ID: u64 = 386;
    pub(super) const B2_H_CUR: u64 = 387;

    pub(super) const CH_ROUND_ID: u64 = 388;
    pub(super) const CH_SQZ_CTR: u64 = 389;
    pub(super) const CH_OUT_POS: u64 = 390;
    pub(super) const CH_PEND_CNT: u64 = 391;

    // Packed `[lo32, hi32, 0, 0, 0]` 8-word digests (`8` cells each!):
    pub(super) const CH_STATE_W: u64 = 392;
    pub(super) const CH_PEND0_W: u64 = 400;
    pub(super) const CH_PEND1_W: u64 = 408;
    pub(super) const CH_OUT_W: u64 = 416;
    pub(super) const TMP_DIG_W: u64 = 424;
    pub(super) const HOP_ROOT0_W: u64 = 432;
    pub(super) const CUR_ROOT_W: u64 = 440;
    pub(super) const NEXT_ROOT_W: u64 = 448;

    // 32-word (`u32`) scratch block buffer:
    pub(super) const B2_U32_BUF: u64 = 456; // 32 cells (`456..488`)

    // Public input 16-`u32` scalar arrays (`16` cells each):
    pub(super) const PUB_INNER_VK: u64 = 488;
    pub(super) const PUB_CLAIM_DIG: u64 = 504;
    pub(super) const PUB_HOP3_VK: u64 = 520;
    pub(super) const PUB_HOP4A_VK: u64 = 536;

    // Working registers & counters:
    pub(super) const V_NUM: u64 = 552;
    pub(super) const V_DEN: u64 = 553;
    pub(super) const CLAIM: u64 = 554;
    pub(super) const LAM: u64 = 555;
    pub(super) const PUB_RAT: u64 = 556;
    pub(super) const BATCH_GAMMA: u64 = 557;
    pub(super) const COMB_RAND: u64 = 558;
    pub(super) const CR_POW: u64 = 559;
    pub(super) const GLUED_CNT: u64 = 560;
    pub(super) const ALL_ALPHAS_LEN: u64 = 561;

    pub(super) const T0: u64 = 562;
    pub(super) const T1: u64 = 563;
    pub(super) const T2: u64 = 564;
    pub(super) const T3: u64 = 565;
    pub(super) const T4: u64 = 566;
    pub(super) const T5: u64 = 567;
    pub(super) const T6: u64 = 568;
    pub(super) const T7: u64 = 569;
    pub(super) const I0: u64 = 570;
    pub(super) const I1: u64 = 571;
    pub(super) const I2: u64 = 572;
    pub(super) const CH_OUT_HALF: u64 = 573;
    pub(super) const SUB_I0: u64 = 574;
    pub(super) const SUB_I1: u64 = 575;
    pub(super) const SUB_I2: u64 = 576;
    pub(super) const SUB_T0: u64 = 577;
    pub(super) const SUB_T1: u64 = 578;
    pub(super) const SUB_T2: u64 = 579;
    pub(super) const SC_COEFFS: u64 = 580; // 6 Ext5 coeffs `[c0..c5]`
    pub(super) const GKR_CUR: u64 = 586;
    pub(super) const GKR_CUR_L: u64 = 587;
    pub(super) const GKR_CUR_STEP: u64 = 588;
    pub(super) const R_CUR: u64 = 589;
    pub(super) const R_CUR_Q: u64 = 590;
    pub(super) const R_CUR_LL: u64 = 591;
    pub(super) const R_CUR_TWO_LL: u64 = 592;
    pub(super) const R_CUR_REM_BITS: u64 = 593;
    pub(super) const R_CUR_FS: u64 = 594;
    pub(super) const N_UNIQUE: u64 = 595;
    pub(super) const X_CUR: u64 = 596;
    pub(super) const TW_ACC: u64 = 597;
    pub(super) const PW_ACC: u64 = 598;
    pub(super) const B2_BLK_W: u64 = 600; // 16 `[lo, hi, 0,0,0]` words (`600..616`)

    // GKR, AIR, WHIR arrays:
    pub(super) const GKR_R_CUR: u64 = 616; // 32
    pub(super) const GKR_U_L: u64 = 648; // 32
    pub(super) const GKR_CH: u64 = 680; // 8
    pub(super) const FLAT120: u64 = 688; // 120 (`688..808`: 80 w_cur + 40 w_shift)
    pub(super) const Z_WHIR: u64 = 808; // 32
    pub(super) const TARGETS: u64 = 840; // 20
    pub(super) const ALL_ALPHAS: u64 = 860; // 32
    pub(super) const ROUND_ALPHAS: u64 = 892; // 8
    pub(super) const OOD_PTS: u64 = 900; // 4
    pub(super) const OOD_VALS: u64 = 904; // 4
    pub(super) const COSET_BUF: u64 = 908; // 16 (supports k <= 4!)
    pub(super) const LEAF_VALS: u64 = 924; // 80 (supports k <= 4: 5 * 16 = 80!)

    // Precomputed byte-bitrev tables for 4-step `coset_base_point` (`800` cells: `1004..1804`):
    pub(super) const BITREV_T0: u64 = 1004;
    pub(super) const BITREV_T1: u64 = 1260;
    pub(super) const BITREV_T2: u64 = 1516;
    pub(super) const BITREV_T3: u64 = 1772;

    // Glued claims (`<= 384`):
    pub(super) const MAX_GLUED: u64 = 384;
    pub(super) const GLUED_COEFF: u64 = 1804;
    pub(super) const GLUED_Y: u64 = GLUED_COEFF + MAX_GLUED;
    pub(super) const GLUED_START: u64 = GLUED_Y + MAX_GLUED;

    // WHIR round buffers (`< 256` matches `SPLIT_MODE_BYTE` range check in
    // `whir_u_loop` & `whir_map_loop`, eliminating `T0 in [160, 255]` aliasing
    // into `LEAF_FV` / `LEAF_Y` / `NODES` — P0-2 fix `#1476`!; `<= 512` residual):
    pub(super) const MAX_QUERIES: u64 = 256;
    pub(super) const MAX_RESIDUAL: u64 = 512;
    pub(super) const RESIDUAL: u64 = GLUED_START + MAX_GLUED;
    pub(super) const QUERIES: u64 = RESIDUAL + MAX_RESIDUAL;
    pub(super) const ROUND_YS: u64 = QUERIES + MAX_QUERIES;
    pub(super) const ROUND_FVS: u64 = ROUND_YS + MAX_QUERIES;
    pub(super) const LEAF_TAG: u64 = ROUND_FVS + MAX_QUERIES; // `[r+1, leaf_idx, 0, 0, 0]`!
    pub(super) const LEAF_FV: u64 = LEAF_TAG + MAX_QUERIES;
    pub(super) const LEAF_Y: u64 = LEAF_FV + MAX_QUERIES;

    // Pruned Merkle DAG nodes (`NODES` placed at end of RAM!):
    pub(super) const NODES: u64 = LEAF_Y + MAX_QUERIES; // 5004
}

/* ============================================================================
 * 3. `WhirVerDag` Builder (`pub_rat` + `inner_air` + `shift_init/rhs` + `whir_init`)
 * ============================================================================ */

fn sym_bus_fp(tag: u64, vals: &[DagSym], beta: DagSym) -> DagSym {
    let mut fp = DagSym::c_u64(tag);
    let mut bp = beta;
    for &v in vals {
        fp += bp * v;
        bp *= beta;
    }
    fp
}

fn sym_eq_eval(a: &[DagSym], b: &[DagSym]) -> DagSym {
    assert_eq!(a.len(), b.len());
    let mut acc = DagSym::c_one();
    let one = DagSym::c_one();
    for (&ai, &bi) in a.iter().zip(b.iter()) {
        let term = (one - ai) * (one - bi) + ai * bi;
        acc *= term;
    }
    acc
}

fn sym_eq_succ(x: &[DagSym], z: &[DagSym]) -> DagSym {
    assert_eq!(x.len(), z.len());
    let one = DagSym::c_one();
    let mut acc = DagSym::c_zero();
    let mut eq_hi = DagSym::c_one();
    let n = x.len();
    let mut suf = vec![one; n + 1];
    for k in (0..n).rev() {
        let ek = (one - x[k]) * (one - z[k]) + x[k] * z[k];
        eq_hi *= ek;
        suf[k] = eq_hi;
    }
    let mut pref = one;
    for k in 0..n {
        let term = pref * (one - x[k]) * z[k] * suf[k + 1];
        acc += term;
        pref *= x[k] * (one - z[k]);
    }
    acc
}

fn build_startup_const_vec(
    inner_params: &WhirParams,
    inner_spec: &Hop4InnerSpec,
) -> (Vec<Val>, usize, usize, usize) {
    let k = inner_params.folding_factor;
    let num_rounds = inner_params.num_rounds();
    let gkr_sched = gkr_layer_schedule(inner_params.log_n + 2);
    assert!(gkr_sched.len() <= 16);
    assert!(num_rounds <= 8);

    let mut consts = vec![Val::ZERO; (h4m::INIT_CONST_END - h4m::INIT_CONST_BASE) as usize];
    let mut set = |addr: u64, v: Val| {
        consts[(addr - h4m::INIT_CONST_BASE) as usize] = v;
    };
    set(h4m::CONST_ONE, Val::ONE);
    set(h4m::CONST_INV2, Val::from_u64(INV_2_U64));
    set(h4m::CONST_GEN7, Val::from_u64(GOLDILOCKS_GENERATOR));
    set(h4m::CONST_2_32, Val::from_u64(1u64 << 32));

    let mut tw_pos = 0u64;
    for s in 0..k {
        let log_cur = k - s;
        let half = 1usize << (log_cur - 1);
        let omega_cur = two_adic_root(log_cur);
        for i in 0..half {
            let exp = if log_cur - 1 == 0 {
                0
            } else {
                reverse_bits_len(i, log_cur - 1) as u64
            };
            let tw = omega_cur.exp_u64(exp);
            set(h4m::TWID_2X + tw_pos, tw + tw);
            tw_pos += 1;
        }
    }

    for (i, &(l, step)) in gkr_sched.iter().enumerate() {
        set(h4m::GKR_L_TBL + i as u64, Val::from_u64(l as u64));
        set(h4m::GKR_STEP_TBL + i as u64, Val::from_u64(step as u64));
    }
    for r in 0..num_rounds {
        let ll = inner_params.log_leaves_at_round(r);
        assert!((1..=29).contains(&ll), "log_leaves must be in 1..=29, got {ll}");
        set(h4m::R_Q + r as u64, Val::from_u64(inner_params.queries[r] as u64));
        set(h4m::R_LL + r as u64, Val::from_u64(ll as u64));
        set(h4m::R_TWO_LL + r as u64, Val::from_u64(1u64 << ll));
        set(h4m::R_REM_BITS + r as u64, Val::from_u64((32 - ll) as u64));
        set(h4m::R_FS + r as u64, Val::from_u64(((r + 1) * k) as u64));
    }

    let om_base = two_adic_root(29 + k);
    for b in 0..29usize {
        let exp = 1u64 << (28 - b);
        set(h4m::OM_BITS_29 + b as u64, om_base.exp_u64(exp));
    }

    let seed_hdr = inner_params.encode_seed_header(HEADER_TRANSPARENT, 0);
    assert_eq!(seed_hdr.len() % 4, 0);
    let mut vk_prefix = Vec::new();
    if inner_spec.is_bridged() {
        vk_prefix.extend_from_slice(HOP4A_VK_DIGEST_DOMAIN);
    } else {
        vk_prefix.extend_from_slice(HOP3_VK_DIGEST_DOMAIN);
    }
    vk_prefix.extend_from_slice(&seed_hdr);
    assert!(vk_prefix.len() <= 160, "vk_prefix overflow: {}", vk_prefix.len());
    for (i, &b) in vk_prefix.iter().enumerate() {
        set(h4m::VK_PREFIX_BYTES + i as u64, Val::from_u64(b as u64));
    }

    let mut air_prefix = Vec::with_capacity(seed_hdr.len() + 16);
    air_prefix.extend_from_slice(&seed_hdr);
    if inner_spec.is_bridged() {
        air_prefix.extend_from_slice(HOP4_PUB_IO_DOMAIN);
    } else {
        air_prefix.extend_from_slice(HOP3_PUB_IO_DOMAIN);
    }
    assert_eq!(air_prefix.len() % 4, 0);
    let air_u32_len = air_prefix.len() / 4;
    assert!(air_u32_len <= 42);
    for i in 0..air_u32_len {
        let w = u32::from_le_bytes(air_prefix[4 * i..4 * i + 4].try_into().unwrap());
        set(h4m::AIR_SEED_U32 + i as u64, Val::from_u64(w as u64));
    }

    let whir_u32_len = seed_hdr.len() / 4;
    assert!(whir_u32_len <= 38);
    for i in 0..whir_u32_len {
        let w = u32::from_le_bytes(seed_hdr[4 * i..4 * i + 4].try_into().unwrap());
        set(h4m::WHIR_SEED_U32 + i as u64, Val::from_u64(w as u64));
    }

    (consts, vk_prefix.len(), air_u32_len, whir_u32_len)
}

/// Compiles the complete pinned [`CompiledWhirVerDag`] for `Hop 4` / `Hop 4a` / `Hop 4b`.
fn build_hop4_dag(
    inner_params: &WhirParams,
    inner_spec: &Hop4InnerSpec,
    startup_consts: &[Val],
) -> CompiledWhirVerDag {
    let m_in = inner_params.log_n;
    let m_hi = m_in - 2;
    let is_bridged = inner_spec.is_bridged();

    compile_whir_ver_dag(dag_reg::FIRST_ALLOC_REG, || {
        let alpha_lu = DagSym::input(dag_reg::ALPHA_LU);
        let beta_bus = DagSym::input(dag_reg::BETA_BUS);

        // 1. `OUT_PUB_RAT`: exact signed rational sum over ALL inner boundary + PUB_IO tuples!
        let mut pub_rat = DagSym::c_zero();
        let pub_groups: &[(u64, u16)] = if is_bridged {
            &[
                (0, dag_reg::PUB_INNER_VK),
                (4, dag_reg::PUB_CLAIM_DIG),
                (8, dag_reg::PUB_HOP3_VK),
            ]
        } else {
            &[(0, dag_reg::PUB_INNER_VK), (4, dag_reg::PUB_CLAIM_DIG)]
        };
        for &(slot_base, reg_base) in pub_groups {
            for k in 0..4u16 {
                let vals = [
                    DagSym::c_u64(slot_base + k as u64),
                    DagSym::input(reg_base + 4 * k),
                    DagSym::input(reg_base + 4 * k + 1),
                    DagSym::input(reg_base + 4 * k + 2),
                    DagSym::input(reg_base + 4 * k + 3),
                ];
                let den = alpha_lu - sym_bus_fp(TAG_PUB_IO, &vals, beta_bus);
                pub_rat += den.inv();
            }
        }
        let inner_boundary = match inner_spec {
            Hop4InnerSpec::CoreChipHop3(rom) => {
                micro_vm_boundary_tuples(&rom.prog_rom_digest_64, rom.rom_len, rom.mem_size)
            }
            Hop4InnerSpec::WhirVerHop4a {
                hop4a_dag_digest_64,
                hop4a_dag_len,
                hop4a_mem_size,
                ..
            } => whir_ver_boundary_tuples(hop4a_dag_digest_64, *hop4a_dag_len, *hop4a_mem_size),
        };
        for (mult, tup) in &inner_boundary {
            let tag = tup[0].as_canonical_u64();
            let vals: Vec<DagSym> = tup[1..]
                .iter()
                .map(|v| DagSym::c_u64(v.as_canonical_u64()))
                .collect();
            let den = alpha_lu - sym_bus_fp(tag, &vals, beta_bus);
            let m_sym = if *mult >= 0 {
                DagSym::c_u64(*mult as u64)
            } else {
                -DagSym::c_u64(mult.unsigned_abs())
            };
            pub_rat += m_sym * den.inv();
        }

        // 2. `OUT_AIR_RHS`: exact `eq(tau_hi, z_hi)*air_v + eq(r_hi_lu, z_hi)*(lam_n*lu_n + lam_d*lu_d)`!
        let w_cur: [[DagSym; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|b| {
            core::array::from_fn(|c| DagSym::input(dag_reg::FLAT120 + (b * AIR_NUM_COLS + c) as u16))
        });
        let w_shift: [DagSym; AIR_SHIFT_EVALS] = core::array::from_fn(|k| {
            DagSym::input(dag_reg::FLAT120 + (AIR_BANKS * AIR_NUM_COLS + k) as u16)
        });
        let z_hi: Vec<DagSym> = (0..m_hi)
            .map(|i| DagSym::input(dag_reg::Z_HI + i as u16))
            .collect();
        let r_slot: [DagSym; 4] = core::array::from_fn(|i| DagSym::input(dag_reg::R_SLOT + i as u16));
        let tau_hi: Vec<DagSym> = (0..m_hi)
            .map(|i| DagSym::input(dag_reg::TAU_HI + i as u16))
            .collect();
        let r_hi_lu: Vec<DagSym> = (0..m_hi)
            .map(|i| DagSym::input(dag_reg::R_HI_LU + i as u16))
            .collect();
        let zeta = DagSym::input(dag_reg::ZETA);
        let lam_num = DagSym::input(dag_reg::LAM_NUM);
        let lam_den = DagSym::input(dag_reg::LAM_DEN);

        let (air_v, (lu_n, lu_d)) = match inner_spec {
            Hop4InnerSpec::CoreChipHop3(_) => (
                eval_core_air_constraints_gen(&z_hi, &w_cur, &w_shift, zeta),
                eval_core_logup_leaves_folded_gen(
                    &z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus,
                ),
            ),
            Hop4InnerSpec::WhirVerHop4a {
                hop4a_phase_table, ..
            } => (
                eval_whir_ver_air_constraints_gen(&z_hi, &w_cur, &w_shift, zeta),
                eval_whir_ver_logup_leaves_folded_gen(
                    &z_hi,
                    &r_slot,
                    &w_cur,
                    &w_shift,
                    alpha_lu,
                    beta_bus,
                    hop4a_phase_table,
                ),
            ),
        };
        let eq_tau_z = sym_eq_eval(&tau_hi, &z_hi);
        let eq_rlu_z = sym_eq_eval(&r_hi_lu, &z_hi);
        let air_rhs = eq_tau_z * air_v + eq_rlu_z * (lam_num * lu_n + lam_den * lu_d);

        // 3. `OUT_SHIFT_CLAIM` & `OUT_SHIFT_RHS`:
        let z_0 = DagSym::input(dag_reg::Z_0);
        let z_1 = DagSym::input(dag_reg::Z_1);
        let mu_a = DagSym::input(dag_reg::MU_A);
        let mu_b = DagSym::input(dag_reg::MU_B);
        let mu_c = DagSym::input(dag_reg::MU_C);
        let mu_d = DagSym::input(dag_reg::MU_D);
        let gamma_sh = DagSym::input(dag_reg::GAMMA_SH);
        let one = DagSym::c_one();
        let om_z0 = one - z_0;
        let om_z1 = one - z_1;
        let eq_b = [om_z0 * om_z1, z_0 * om_z1, om_z0 * z_1, z_0 * z_1];

        let mut gp = one;
        let mut gamma_pows = [one; AIR_NUM_COLS];
        let mut shift_claim = DagSym::c_zero();
        for c in 0..AIR_NUM_COLS {
            gamma_pows[c] = gp;
            let mut cur_c = eq_b[0] * w_cur[0][c]
                + eq_b[1] * w_cur[1][c]
                + eq_b[2] * w_cur[2][c]
                + eq_b[3] * w_cur[3][c];
            if c < 8 {
                cur_c += mu_a * w_shift[c] + mu_b * w_shift[16 + c];
            } else if c < 16 {
                cur_c += mu_c * w_shift[c] + mu_d * w_shift[16 + c];
            } else if c == 16 {
                cur_c += mu_a * w_shift[32]
                    + mu_b * w_shift[33]
                    + mu_c * w_shift[34]
                    + mu_d * w_shift[35];
            } else if c == 17 {
                cur_c += mu_a * w_shift[36]
                    + mu_b * w_shift[37]
                    + mu_c * w_shift[38]
                    + mu_d * w_shift[39];
            }
            shift_claim += gp * cur_c;
            gp *= gamma_sh;
        }

        let z_whir: Vec<DagSym> = (0..m_in)
            .map(|i| DagSym::input(dag_reg::Z_WHIR + i as u16))
            .collect();
        let targets: [DagSym; AIR_NUM_COLS] =
            core::array::from_fn(|c| DagSym::input(dag_reg::TARGETS + c as u16));

        let x0 = z_whir[0];
        let x1 = z_whir[1];
        let xhi = &z_whir[2..];
        let base_w = sym_eq_eval(&[z_0, z_1], &[x0, x1]) * sym_eq_eval(&z_hi, xhi);
        let bank2 = (one - x0) * x1;
        let bank3 = x0 * x1;
        let eq_succ_2 = sym_eq_succ(&xhi[2..], &z_hi[2..]);
        let pa = sym_eq_eval(&z_hi[0..2], &xhi[0..2]) * eq_succ_2;
        let e0 = sym_eq_eval(&z_hi[0..1], &xhi[0..1]);
        let two = DagSym::c_u64(2);
        let pc = e0 * (z_hi[1] + xhi[1] - two * z_hi[1] * xhi[1]) * eq_succ_2;

        let lane_eq = |p0: DagSym, p1: DagSym| {
            let om0 = one - p0;
            let om1 = one - p1;
            [om0 * om1, p0 * om1, om0 * p1, p0 * p1]
        };
        let zl = lane_eq(z_hi[0], z_hi[1]);
        let xl = lane_eq(xhi[0], xhi[1]);
        let mut rot_p1 = DagSym::c_zero();
        let mut rot_m1 = DagSym::c_zero();
        for l in 0..4usize {
            rot_p1 += zl[l] * xl[(l + 1) & 3];
            rot_m1 += zl[l] * xl[(l + 3) & 3];
        }
        let even_fac = (one - z_hi[2]) * xhi[2] * sym_eq_succ(&xhi[3..], &z_hi[3..]);
        let odd_fac = z_hi[2] * (one - xhi[2]) * sym_eq_eval(&z_hi[3..], &xhi[3..]);
        let pb = even_fac * rot_p1 + odd_fac * rot_m1;
        let pd = even_fac * rot_m1 + odd_fac * rot_p1;

        let w_a = base_w + mu_a * bank2 * pa + mu_b * bank3 * pb;
        let w_b = base_w + mu_c * bank2 * pc + mu_d * bank3 * pd;
        let w_s = base_w + bank3 * (mu_a * pa + mu_b * pb + mu_c * pc + mu_d * pd);
        let w_c = base_w;

        let mut sum_a = DagSym::c_zero();
        let mut sum_b = DagSym::c_zero();
        let mut sum_s = DagSym::c_zero();
        let mut sum_c = DagSym::c_zero();
        for c in 0..8usize {
            sum_a += gamma_pows[c] * targets[c];
        }
        for c in 8..16usize {
            sum_b += gamma_pows[c] * targets[c];
        }
        for c in 16..18usize {
            sum_s += gamma_pows[c] * targets[c];
        }
        for c in 18..AIR_NUM_COLS {
            sum_c += gamma_pows[c] * targets[c];
        }
        let shift_rhs = w_a * sum_a + w_b * sum_b + w_s * sum_s + w_c * sum_c;

        // 4. `OUT_WHIR_INIT_CLAIM`:
        let batch_gamma = DagSym::input(dag_reg::BATCH_GAMMA);
        let mut bg_p = one;
        let mut whir_init_claim = DagSym::c_zero();
        for &tc in &targets {
            whir_init_claim += bg_p * tc;
            bg_p *= batch_gamma;
        }

        let mut outs = Vec::with_capacity(5 + startup_consts.len());
        outs.push((dag_reg::OUT_PUB_RAT, pub_rat));
        outs.push((dag_reg::OUT_AIR_RHS, air_rhs));
        outs.push((dag_reg::OUT_SHIFT_CLAIM, shift_claim));
        outs.push((dag_reg::OUT_SHIFT_RHS, shift_rhs));
        outs.push((dag_reg::OUT_WHIR_INIT_CLAIM, whir_init_claim));
        for (i, &cv) in startup_consts.iter().enumerate() {
            outs.push((dag_reg::CONST_BASE + i as u16, DagSym::c_u64(cv.as_canonical_u64())));
        }
        outs
    })
}

/* ============================================================================
 * 4. Bug-Proof 1-Cycle `PhaseProgramBuilder` Helpers & Compact `PhaseProgLut(<= 2048)`
 * ============================================================================ */

/// 1-cycle subroutine call: `MEM[ra_cell] = [ret_lbl, 0..0]; goto sub_label` (`E` & `a0` preserved!).
fn emit_call(pb: &mut PhaseProgramBuilder, ra_cell: u64, sub_label: &str, call_id: usize) {
    let ret_lbl = format!("_r{call_id}");
    pb.emit_goto_p2_label(OP_M_STORE_IMM, ra_cell, 0, &ret_lbl, sub_label);
    pb.label(&ret_lbl);
}

/// 2-cycle subroutine return (`E` preserved!).
fn emit_ret(pb: &mut PhaseProgramBuilder, ra_cell: u64) {
    pb.emit(OP_M_LOAD_A0, ra_cell, 0, 0);
    pb.emit(OP_FSM_RET_A0, 0, 0, 0);
}

/// 1-cycle direct load `E' = MEM[addr]` (`a0` preserved!).
fn load_e_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_LOAD_E, addr, 0, 0);
}

/// 1-cycle direct load `Y' = MEM[addr]` (`a0` preserved!).
fn load_y_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_LOAD_Y, addr, 0, 0);
}

/// 1-cycle direct store `MEM[addr] = E` (`a0` preserved!).
fn store_e_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_STORE_E, addr, 0, 0);
}

/// 1-cycle direct scalar load `a0' = MEM[addr][0]` (`E` preserved!).
fn load_a0_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_LOAD_A0, addr, 0, 0);
}

/// 1-cycle direct scalar store `MEM[addr] = [a0, 0..0]` (`E` & `a0` preserved!).
fn store_a0_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_CH_STORE_A0, addr, 0, 0);
}

/// 1-cycle direct immediate store `MEM[addr] = [imm, 0..0]` (`E` & `a0` preserved!).
fn store_imm_abs(pb: &mut PhaseProgramBuilder, addr: u64, imm: u64) {
    pb.emit(OP_M_STORE_IMM, addr, 0, imm);
}

/// 2-cycle in-place memory increment `a0' = MEM[addr][0] + 1; MEM[addr] = [a0', 0..0]` (`E` preserved!).
fn inc_mem_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_LOAD_A0, addr, 0, 0);
    pb.emit(OP_CH_STORE_A0, addr, 0, 1);
}

/// 1-cycle direct `E' = E * MEM[addr]` (`a0` preserved!).
fn mul_mem_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_MUL_MEM, addr, 0, 0);
}

/// 1-cycle direct `E' = E + MEM[addr]` (`a0` preserved!).
fn add_mem_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit(OP_M_LIN_MEM, addr, 0, 1);
}

/// 1-cycle direct `E' = E - MEM[addr]` (`a0` preserved!).
fn sub_mem_abs(pb: &mut PhaseProgramBuilder, addr: u64) {
    pb.emit_vals(OP_M_LIN_MEM, Val::from_u64(addr), Val::ZERO, -Val::ONE);
}

/// 3-cycle `MEM[base + MEM[idx_addr]] = MEM[val_addr]` (leaves `a0 = MEM[idx_addr]`).
fn store_indexed_from(pb: &mut PhaseProgramBuilder, base: u64, idx_addr: u64, val_addr: u64) {
    load_a0_abs(pb, idx_addr);
    load_e_abs(pb, val_addr);
    pb.emit(OP_M_STORE_E, base, 1, 0);
}

/// 2-cycle `MEM[base + MEM[idx_addr]] = E` (leaves `a0 = MEM[idx_addr]`).
fn store_indexed_e(pb: &mut PhaseProgramBuilder, base: u64, idx_addr: u64) {
    load_a0_abs(pb, idx_addr);
    pb.emit(OP_M_STORE_E, base, 1, 0);
}

/// Compact 4–6-cycle `OP_CH_B2_CALL(h = MEM[h_addr], t_lo, f0, is_first, prev)`!
fn emit_b2_call(
    pb: &mut PhaseProgramBuilder,
    h_addr: u64,
    tlo: Result<u64, u64>,
    prev: Result<u64, u64>,
    f0: u64,
    is_first: u64,
    goto_lbl: Option<&str>,
) {
    match tlo {
        Ok(imm) => pb.set_a0(imm),
        Err(addr) => load_a0_abs(pb, addr),
    }
    pb.emit(OP_CH_MOV_A1, 0, 0, 0); // a1 = t_lo
    match prev {
        Ok(imm) => {
            pb.set_a0(imm);
            pb.emit(OP_CH_SET_E0, 0, 0, 0);
        }
        Err(addr) => load_e_abs(pb, addr),
    }
    load_a0_abs(pb, h_addr); // a0 = h_cur (`E` PRESERVED!)
    if let Some(lbl) = goto_lbl {
        pb.emit_goto(OP_CH_B2_CALL, 0, f0, is_first, lbl);
    } else {
        pb.emit(OP_CH_B2_CALL, 0, f0, is_first);
    }
}

/// Builds the complete zero-ROM [`CompiledHop4WhirVer`] (`WhirVerDag` + `PhaseProgLut <= 1024`)
/// verifying a transparent `F9 04` inner proof (`Hop 3` `CoreChipAir` v2 OR `Hop 4a` `WhirVerAir`).
pub fn build_hop4_whir_ver(
    inner_params: &WhirParams,
    inner_spec: &Hop4InnerSpec,
) -> CompiledHop4WhirVer {
    inner_params.validate().expect("valid inner WhirParams");
    assert_eq!(inner_params.num_cols, AIR_NUM_COLS);
    assert_eq!(
        inner_params.folding_factor, 3,
        "WhirVerAir Hop 4 expects folding_factor k == 3"
    );
    assert!(
        inner_params.ood_samples <= 2,
        "WhirVerAir Hop 4 expects ood_samples <= 2"
    );
    assert!(
        inner_params.final_log_len <= 9,
        "WhirVerAir expects fln <= 9 (<= 512 residual)"
    );
    assert!(
        inner_params.queries.iter().all(|&q| (q as u64) < h4m::MAX_QUERIES),
        "WhirVerAir expects every round query count < MAX_QUERIES ({})",
        h4m::MAX_QUERIES
    );
    let total_glued_slots: u64 = 1u64
        + inner_params.ood_samples as u64
        + inner_params
            .queries
            .iter()
            .take(inner_params.queries.len().saturating_sub(1))
            .map(|&q| q as u64 + inner_params.ood_samples as u64)
            .sum::<u64>();
    assert!(
        total_glued_slots <= h4m::MAX_GLUED,
        "WhirVerAir glued claim slots ({total_glued_slots}) exceed MAX_GLUED ({})",
        h4m::MAX_GLUED
    );

    let m_in = inner_params.log_n;
    let m_hi = m_in - 2;
    let k = inner_params.folding_factor;
    let lane_len = 1usize << k;
    let num_rounds = inner_params.num_rounds();
    let fln = inner_params.final_log_len;
    let res_len = (1usize << fln) as u64;
    let ood_n = inner_params.ood_samples as u64;
    let gkr_sched = gkr_layer_schedule(m_in + 2);
    let is_bridged = inner_spec.is_bridged();

    let (startup_consts, vk_prefix_len, air_u32_len, whir_u32_len) =
        build_startup_const_vec(inner_params, inner_spec);
    let dag = build_hop4_dag(inner_params, inner_spec, &startup_consts);
    let dag_blks = dag.entries.len() / 8;
    let b2_start_h = (26 * dag_blks) as u64;
    let max_merkle_nodes = if m_in <= 24 { 2560usize } else { 4096usize };
    let mem_size = h4m::NODES as usize + max_merkle_nodes;
    assert!(mem_size <= 65536);

    let mut pb = PhaseProgramBuilder::new();
    let mut cid = 0usize;
    let mut next_cid = || {
        cid += 1;
        cid
    };

    // ========================================================================
    // Phase 0: Startup — Pop Pinned Constants, Construct `X`/`X^2` & Byte-Bitrev Tables
    // ========================================================================
    store_imm_abs(&mut pb, h4m::B2_NEXT_H, b2_start_h);

    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.label("init_c_loop");
    pb.emit(OP_CH_DAG_POP, dag_reg::CONST_BASE as u64, 0, 0);
    pb.emit(OP_M_STORE_E, h4m::INIT_CONST_BASE, 1, 0);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.br_eq_a0_else(startup_consts.len() as u64, "init_c_done", "init_c_loop");
    pb.label("init_c_done");

    // `CONST_EXT_X2 = [0,0,1,0,0]`, `CONST_EXT_X = [0,1,0,0,0]`:
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.set_a0(1);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_e_abs(&mut pb, h4m::CONST_EXT_X2);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_e_abs(&mut pb, h4m::CONST_EXT_X);

    // Build `T0..T3` byte-bitrev tables:
    load_e_abs(&mut pb, h4m::CONST_GEN7);
    store_e_abs(&mut pb, h4m::BITREV_T0);
    store_imm_abs(&mut pb, h4m::ARG0, h4m::BITREV_T0);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::OM_BITS_29);
    store_imm_abs(&mut pb, h4m::ARG2, 8);
    emit_call(&mut pb, h4m::RA_L0, "sub_build_bitrev_tbl", next_cid());

    for &(t_base, om_off, nbits) in &[
        (h4m::BITREV_T1, 8u64, 8u64),
        (h4m::BITREV_T2, 16u64, 8u64),
        (h4m::BITREV_T3, 24u64, 5u64),
    ] {
        load_e_abs(&mut pb, h4m::CONST_ONE);
        store_e_abs(&mut pb, t_base);
        store_imm_abs(&mut pb, h4m::ARG0, t_base);
        store_imm_abs(&mut pb, h4m::ARG1, h4m::OM_BITS_29 + om_off);
        store_imm_abs(&mut pb, h4m::ARG2, nbits);
        emit_call(&mut pb, h4m::RA_L0, "sub_build_bitrev_tbl", next_cid());
    }

    // ========================================================================
    // Phase 1: `PUB_IO` + `hop3VkDigest64` / `hop4aVkDigest64` Binding
    // ========================================================================
    let pub_specs: &[(u64, u64)] = if is_bridged {
        &[
            (0, h4m::PUB_INNER_VK),
            (4, h4m::PUB_CLAIM_DIG),
            (8, h4m::PUB_HOP3_VK),
            (12, h4m::PUB_HOP4A_VK),
        ]
    } else {
        &[
            (0, h4m::PUB_INNER_VK),
            (4, h4m::PUB_CLAIM_DIG),
            (8, h4m::PUB_HOP3_VK),
        ]
    };
    for &(io_base, dst_u32) in pub_specs {
        store_imm_abs(&mut pb, h4m::ARG0, io_base);
        store_imm_abs(&mut pb, h4m::ARG1, dst_u32);
        emit_call(&mut pb, h4m::RA_L0, "sub_read_pub_digest16", next_cid());
    }

    let push_cnt = if is_bridged { 48u64 } else { 32u64 };
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.label("push_pub_dag_loop");
    pb.emit(OP_M_LOAD_E, h4m::PUB_INNER_VK, 1, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::PUB_INNER_VK as u64, 0, 1);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.br_eq_a0_else(push_cnt, "push_pub_dag_done", "push_pub_dag_loop");
    pb.label("push_pub_dag_done");

    // Recompute `hop3VkDigest64` (direct) or `hop4aVkDigest64` (bridged) & assert match with `PUB_IO`!
    store_imm_abs(&mut pb, h4m::B2_DOM, DOM_WHIR_TX_INIT as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_stream_init", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::VK_PREFIX_BYTES);
    store_imm_abs(&mut pb, h4m::ARG1, vk_prefix_len as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_byte_slice", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::PUB_INNER_VK);
    store_imm_abs(&mut pb, h4m::ARG1, 16);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_u32_as_bytes", next_cid());
    if is_bridged {
        store_imm_abs(&mut pb, h4m::ARG0, h4m::PUB_HOP3_VK);
        store_imm_abs(&mut pb, h4m::ARG1, 16);
        emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_u32_as_bytes", next_cid());
    }
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_stream_fin", next_cid());
    load_a0_abs(&mut pb, h4m::RET0);
    store_a0_abs(&mut pb, h4m::ARG0);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::TMP_DIG_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_unpack_w8", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::TMP_DIG_W);
    store_imm_abs(
        &mut pb,
        h4m::ARG1,
        if is_bridged {
            h4m::PUB_HOP4A_VK
        } else {
            h4m::PUB_HOP3_VK
        },
    );
    emit_call(&mut pb, h4m::RA_L0, "sub_assert_w8_eq_u32_16", next_cid());

    // ========================================================================
    // Phase 2: Full Inner `air_section` Verification (`4`-ary GKR + Outer AIR + Shift)
    // ========================================================================
    store_imm_abs(&mut pb, h4m::B2_DOM, DOM_WHIR_TX_INIT as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_stream_init", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::AIR_SEED_U32);
    store_imm_abs(&mut pb, h4m::ARG1, air_u32_len as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_u32_slice", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::PUB_INNER_VK);
    store_imm_abs(&mut pb, h4m::ARG1, if is_bridged { 48 } else { 32 });
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_u32_slice", next_cid());
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_stream_fin", next_cid());

    load_a0_abs(&mut pb, h4m::RET0);
    store_a0_abs(&mut pb, h4m::ARG0);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_init_from_h", next_cid());

    store_imm_abs(&mut pb, h4m::ARG0, h4m::HOP_ROOT0_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_read_digest_w8", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::HOP_ROOT0_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_w8", next_cid());

    // Squeeze `alpha_lu`, `beta_bus` -> push to DAG -> pop `OUT_PUB_RAT`!
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::ALPHA_LU as u64, 0, 1);

    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::BETA_BUS as u64, 0, 1);

    pb.emit(OP_CH_DAG_POP, dag_reg::OUT_PUB_RAT as u64, 0, 0);
    store_e_abs(&mut pb, h4m::PUB_RAT);

    // 2b. `4`-ary GKR Rational LogUp:
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::V_DEN);
    pb.emit(OP_MRK_INV, h4m::V_DEN, 0, 0); // enforces `v_den_0 != 0`!
    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_SUMCHECK as u64);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::V_DEN);
    store_imm_abs(&mut pb, h4m::ARG2, 1);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());
    load_e_abs(&mut pb, h4m::PUB_RAT);
    mul_mem_abs(&mut pb, h4m::V_DEN);
    store_e_abs(&mut pb, h4m::V_NUM);

    store_imm_abs(&mut pb, h4m::GKR_CUR, 0);
    pb.label("gkr_layer_loop");
    load_a0_abs(&mut pb, h4m::GKR_CUR);
    pb.br_eq_a0(gkr_sched.len() as u64, "gkr_layer_done");
    pb.emit(OP_M_LOAD_E, h4m::GKR_L_TBL, 1, 0);
    store_e_abs(&mut pb, h4m::GKR_CUR_L);
    pb.emit(OP_M_LOAD_E, h4m::GKR_STEP_TBL, 1, 0);
    store_e_abs(&mut pb, h4m::GKR_CUR_STEP);

    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::LAM);
    mul_mem_abs(&mut pb, h4m::V_DEN);
    add_mem_abs(&mut pb, h4m::V_NUM);
    store_e_abs(&mut pb, h4m::CLAIM);

    load_a0_abs(&mut pb, h4m::GKR_CUR_STEP);
    pb.br_eq_a0(2, "gkr_deg5");
    store_imm_abs(&mut pb, h4m::I1, 3);
    store_imm_abs(&mut pb, h4m::I2, 4);
    pb.jmp("gkr_sc_start");
    pb.label("gkr_deg5");
    store_imm_abs(&mut pb, h4m::I1, 5);
    store_imm_abs(&mut pb, h4m::I2, 8);

    pb.label("gkr_sc_start");
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("gkr_sc_loop");
    load_e_abs(&mut pb, h4m::GKR_CUR_L);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "gkr_sc_done");
    load_a0_abs(&mut pb, h4m::I1);
    store_a0_abs(&mut pb, h4m::ARG0);
    emit_call(&mut pb, h4m::RA_L0, "sub_whir_sumcheck_round", next_cid());
    store_indexed_from(&mut pb, h4m::GKR_U_L, h4m::I0, h4m::RET0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("gkr_sc_loop");
    pb.label("gkr_sc_done");

    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("gkr_rdch_loop");
    load_e_abs(&mut pb, h4m::I2);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "gkr_rdch_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    store_indexed_from(&mut pb, h4m::GKR_CH, h4m::I0, h4m::RET0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("gkr_rdch_loop");
    pb.label("gkr_rdch_done");

    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_SUMCHECK as u64);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::GKR_CH);
    load_a0_abs(&mut pb, h4m::I2);
    store_a0_abs(&mut pb, h4m::ARG2);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());

    store_imm_abs(&mut pb, h4m::ARG0, h4m::GKR_R_CUR);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::GKR_U_L);
    load_a0_abs(&mut pb, h4m::GKR_CUR_L);
    store_a0_abs(&mut pb, h4m::ARG2);
    emit_call(&mut pb, h4m::RA_L0, "sub_eq_eval", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::T0);

    load_a0_abs(&mut pb, h4m::GKR_CUR_STEP);
    pb.br_eq_a0(1, "gkr_step1");
    {
        let n0 = h4m::GKR_CH;
        let d0 = h4m::GKR_CH + 4;
        load_e_abs(&mut pb, n0);
        mul_mem_abs(&mut pb, d0 + 1);
        store_e_abs(&mut pb, h4m::T1);
        load_e_abs(&mut pb, n0 + 1);
        mul_mem_abs(&mut pb, d0);
        add_mem_abs(&mut pb, h4m::T1);
        store_e_abs(&mut pb, h4m::T1);
        load_e_abs(&mut pb, d0);
        mul_mem_abs(&mut pb, d0 + 1);
        store_e_abs(&mut pb, h4m::T2);
        load_e_abs(&mut pb, n0 + 2);
        mul_mem_abs(&mut pb, d0 + 3);
        store_e_abs(&mut pb, h4m::T3);
        load_e_abs(&mut pb, n0 + 3);
        mul_mem_abs(&mut pb, d0 + 2);
        add_mem_abs(&mut pb, h4m::T3);
        store_e_abs(&mut pb, h4m::T3);
        load_e_abs(&mut pb, d0 + 2);
        mul_mem_abs(&mut pb, d0 + 3);
        store_e_abs(&mut pb, h4m::T4);
        load_e_abs(&mut pb, h4m::T1);
        mul_mem_abs(&mut pb, h4m::T4);
        store_e_abs(&mut pb, h4m::T5);
        load_e_abs(&mut pb, h4m::T3);
        mul_mem_abs(&mut pb, h4m::T2);
        add_mem_abs(&mut pb, h4m::T5);
        store_e_abs(&mut pb, h4m::T5);
        load_e_abs(&mut pb, h4m::T2);
        mul_mem_abs(&mut pb, h4m::T4);
        mul_mem_abs(&mut pb, h4m::LAM);
        add_mem_abs(&mut pb, h4m::T5);
        mul_mem_abs(&mut pb, h4m::T0);
        sub_mem_abs(&mut pb, h4m::CLAIM);
        pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);

        emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
        load_e_abs(&mut pb, h4m::RET0);
        store_e_abs(&mut pb, h4m::T1);
        emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
        load_e_abs(&mut pb, h4m::RET0);
        store_e_abs(&mut pb, h4m::T2);

        pb.set_a0(0);
        for &(base, dst) in &[(n0, h4m::V_NUM), (d0, h4m::V_DEN)] {
            load_y_abs(&mut pb, h4m::T1);
            load_e_abs(&mut pb, base);
            pb.emit(OP_M_FOLD_PAIR, base + 1, 0, 0);
            store_e_abs(&mut pb, h4m::T3);
            load_e_abs(&mut pb, base + 2);
            pb.emit(OP_M_FOLD_PAIR, base + 3, 0, 0);
            store_e_abs(&mut pb, h4m::T4);
            load_y_abs(&mut pb, h4m::T2);
            load_e_abs(&mut pb, h4m::T3);
            pb.emit(OP_M_FOLD_PAIR, h4m::T4, 0, 0);
            store_e_abs(&mut pb, dst);
        }
        pb.label("gkr_cp_start");
        store_imm_abs(&mut pb, h4m::I0, 0);
        pb.label("gkr_cp_loop");
        load_e_abs(&mut pb, h4m::GKR_CUR_L);
        sub_mem_abs(&mut pb, h4m::I0);
        pb.emit(OP_CH_GET_E0, 0, 0, 0);
        pb.br_eq_a0(0, "gkr_cp_done");
        load_a0_abs(&mut pb, h4m::I0);
        pb.emit(OP_M_LOAD_E, h4m::GKR_U_L, 1, 0);
        pb.emit(OP_CH_MOV_A1, 0, 0, 0);
        load_a0_abs(&mut pb, h4m::GKR_CUR_STEP);
        pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
        pb.emit(OP_M_STORE_E, h4m::GKR_R_CUR, 1, 0);
        inc_mem_abs(&mut pb, h4m::I0);
        pb.jmp("gkr_cp_loop");
        pb.label("gkr_cp_done");
        load_e_abs(&mut pb, h4m::T1);
        store_e_abs(&mut pb, h4m::GKR_R_CUR);
        load_a0_abs(&mut pb, h4m::GKR_CUR_STEP);
        pb.br_eq_a0(1, "gkr_layer_next");
        load_e_abs(&mut pb, h4m::T2);
        store_e_abs(&mut pb, h4m::GKR_R_CUR + 1);
        pb.jmp("gkr_layer_next");
    }

    pb.label("gkr_step1");
    {
        let n0 = h4m::GKR_CH;
        let d0 = h4m::GKR_CH + 2;
        load_e_abs(&mut pb, n0);
        mul_mem_abs(&mut pb, d0 + 1);
        store_e_abs(&mut pb, h4m::T1);
        load_e_abs(&mut pb, n0 + 1);
        mul_mem_abs(&mut pb, d0);
        add_mem_abs(&mut pb, h4m::T1);
        store_e_abs(&mut pb, h4m::T1);
        load_e_abs(&mut pb, d0);
        mul_mem_abs(&mut pb, d0 + 1);
        mul_mem_abs(&mut pb, h4m::LAM);
        add_mem_abs(&mut pb, h4m::T1);
        mul_mem_abs(&mut pb, h4m::T0);
        sub_mem_abs(&mut pb, h4m::CLAIM);
        pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);

        emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
        load_e_abs(&mut pb, h4m::RET0);
        store_e_abs(&mut pb, h4m::T1);
        pb.set_a0(0);
        load_y_abs(&mut pb, h4m::T1);
        load_e_abs(&mut pb, n0);
        pb.emit(OP_M_FOLD_PAIR, n0 + 1, 0, 0);
        store_e_abs(&mut pb, h4m::V_NUM);
        load_e_abs(&mut pb, d0);
        pb.emit(OP_M_FOLD_PAIR, d0 + 1, 0, 0);
        store_e_abs(&mut pb, h4m::V_DEN);
        pb.jmp("gkr_cp_start");
    }

    pb.label("gkr_layer_next");
    inc_mem_abs(&mut pb, h4m::GKR_CUR);
    pb.jmp("gkr_layer_loop");
    pb.label("gkr_layer_done");

    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.label("push_rslot_loop");
    pb.emit(OP_M_LOAD_E, h4m::GKR_R_CUR, 1, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::R_SLOT as u64, 0, 1);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.br_eq_a0_else(4, "push_rslot_done", "push_rslot_loop");
    pb.label("push_rslot_done");

    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.label("push_rhilu_loop");
    pb.emit(OP_M_LOAD_E, h4m::GKR_R_CUR + 4, 1, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::R_HI_LU as u64, 0, 1);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.br_eq_a0_else(m_hi as u64, "push_rhilu_done", "push_rhilu_loop");
    pb.label("push_rhilu_done");

    // 2c. Outer AIR degree-5 sumcheck (`m_hi` rounds):
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("air_tau_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(m_hi as u64, "air_tau_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::RET0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::TAU_HI as u64, 0, 1);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("air_tau_loop");
    pb.label("air_tau_done");

    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::ZETA as u64, 0, 1);

    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::LAM_NUM as u64, 0, 1);
    mul_mem_abs(&mut pb, h4m::V_NUM);
    store_e_abs(&mut pb, h4m::CLAIM);

    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::LAM_DEN as u64, 0, 1);
    mul_mem_abs(&mut pb, h4m::V_DEN);
    add_mem_abs(&mut pb, h4m::CLAIM);
    store_e_abs(&mut pb, h4m::CLAIM);

    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("air_sc_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(m_hi as u64, "air_sc_done");
    store_imm_abs(&mut pb, h4m::ARG0, 5);
    emit_call(&mut pb, h4m::RA_L0, "sub_whir_sumcheck_round", next_cid());
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::RET0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::Z_HI as u64, 0, 1);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("air_sc_loop");
    pb.label("air_sc_done");

    let n120 = (AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS) as u64;
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("air_rd120_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(n120, "air_rd120_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::RET0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::FLAT120 as u64, 0, 1);
    pb.emit(OP_M_STORE_E, h4m::FLAT120, 1, 0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("air_rd120_loop");
    pb.label("air_rd120_done");

    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_SUMCHECK as u64);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::FLAT120);
    store_imm_abs(&mut pb, h4m::ARG2, n120);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());

    // Exact in-circuit inner AIR + LogUp check via `WhirVerDag` (`OUT_AIR_RHS`)!
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_POP, dag_reg::OUT_AIR_RHS as u64, 0, 0);
    sub_mem_abs(&mut pb, h4m::CLAIM);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);

    // 2d. Shift-batching degree-2 sumcheck (`m_in` rounds):
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("sh_ch7_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(7, "sh_ch7_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::RET0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::Z_0 as u64, 0, 1);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("sh_ch7_loop");
    pb.label("sh_ch7_done");

    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_POP, dag_reg::OUT_SHIFT_CLAIM as u64, 0, 0);
    store_e_abs(&mut pb, h4m::CLAIM);

    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("sh_sc_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(m_in as u64, "sh_sc_done");
    store_imm_abs(&mut pb, h4m::ARG0, 2);
    emit_call(&mut pb, h4m::RA_L0, "sub_whir_sumcheck_round", next_cid());
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::RET0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::Z_WHIR as u64, 0, 1);
    pb.emit(OP_M_STORE_E, h4m::Z_WHIR, 1, 0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("sh_sc_loop");
    pb.label("sh_sc_done");

    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("sh_tgt_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(AIR_NUM_COLS as u64, "sh_tgt_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::RET0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::TARGETS as u64, 0, 1);
    pb.emit(OP_M_STORE_E, h4m::TARGETS, 1, 0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("sh_tgt_loop");
    pb.label("sh_tgt_done");

    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_SUMCHECK as u64);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::TARGETS);
    store_imm_abs(&mut pb, h4m::ARG2, AIR_NUM_COLS as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());

    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_POP, dag_reg::OUT_SHIFT_RHS as u64, 0, 0);
    sub_mem_abs(&mut pb, h4m::CLAIM);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);

    // ========================================================================
    // Phase 3: Full Inner `whir_body` (`verifyTransparentMulti`) Verification
    // ========================================================================
    store_imm_abs(&mut pb, h4m::B2_DOM, DOM_WHIR_TX_INIT as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_stream_init", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::WHIR_SEED_U32);
    store_imm_abs(&mut pb, h4m::ARG1, whir_u32_len as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_u32_slice", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::Z_WHIR);
    store_imm_abs(&mut pb, h4m::ARG1, m_in as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_ext5_as_u32", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::TARGETS);
    store_imm_abs(&mut pb, h4m::ARG1, AIR_NUM_COLS as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_push_ext5_as_u32", next_cid());
    emit_call(&mut pb, h4m::RA_L0, "sub_b2_stream_fin", next_cid());

    load_a0_abs(&mut pb, h4m::RET0);
    store_a0_abs(&mut pb, h4m::ARG0);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_init_from_h", next_cid());

    store_imm_abs(&mut pb, h4m::ARG0, h4m::HOP_ROOT0_W);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::CUR_ROOT_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_copy_w8", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::CUR_ROOT_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_w8", next_cid());

    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::BATCH_GAMMA);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_DAG_PUSH, dag_reg::BATCH_GAMMA as u64, 0, 1);
    pb.emit(OP_CH_DAG_POP, dag_reg::OUT_WHIR_INIT_CLAIM as u64, 0, 0);
    store_e_abs(&mut pb, h4m::CLAIM);

    store_imm_abs(&mut pb, h4m::GLUED_CNT, 0);
    store_imm_abs(&mut pb, h4m::ALL_ALPHAS_LEN, 0);
    emit_call(&mut pb, h4m::RA_L0, "sub_sample_and_read_ood", next_cid());
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::COMB_RAND);
    store_e_abs(&mut pb, h4m::CR_POW);
    store_imm_abs(&mut pb, h4m::ARG0, 0);
    emit_call(&mut pb, h4m::RA_L0, "sub_glue_ood_claims", next_cid());

    // 3b. EVERY WHIR Round `r = 0..num_rounds` (ZERO SKIPPING!):
    store_imm_abs(&mut pb, h4m::R_CUR, 0);
    pb.label("whir_r_loop");
    load_a0_abs(&mut pb, h4m::R_CUR);
    pb.br_eq_a0(num_rounds as u64, "whir_r_done");
    pb.emit(OP_M_LOAD_E, h4m::R_Q, 1, 0);
    store_e_abs(&mut pb, h4m::R_CUR_Q);
    pb.emit(OP_M_LOAD_E, h4m::R_LL, 1, 0);
    store_e_abs(&mut pb, h4m::R_CUR_LL);
    pb.emit(OP_M_LOAD_E, h4m::R_TWO_LL, 1, 0);
    store_e_abs(&mut pb, h4m::R_CUR_TWO_LL);
    pb.emit(OP_M_LOAD_E, h4m::R_REM_BITS, 1, 0);
    store_e_abs(&mut pb, h4m::R_CUR_REM_BITS);
    pb.emit(OP_M_LOAD_E, h4m::R_FS, 1, 0);
    store_e_abs(&mut pb, h4m::R_CUR_FS);

    // `k` degree-2 sumcheck rounds:
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_r_sc");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(k as u64, "whir_r_sc_done");
    store_imm_abs(&mut pb, h4m::ARG0, 2);
    emit_call(&mut pb, h4m::RA_L0, "sub_whir_sumcheck_round", next_cid());
    store_indexed_from(&mut pb, h4m::ROUND_ALPHAS, h4m::I0, h4m::RET0);
    store_indexed_from(&mut pb, h4m::ALL_ALPHAS, h4m::ALL_ALPHAS_LEN, h4m::RET0);
    pb.emit(OP_CH_STORE_A0, h4m::ALL_ALPHAS_LEN, 0, 1);
    inc_mem_abs(&mut pb, h4m::I0);
    pb.jmp("whir_r_sc");
    pb.label("whir_r_sc_done");

    // Next root + OOD (non-final) OR `residual` (final):
    load_a0_abs(&mut pb, h4m::R_CUR);
    pb.br_eq_a0((num_rounds - 1) as u64, "whir_r_read_res");
    store_imm_abs(&mut pb, h4m::ARG0, h4m::NEXT_ROOT_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_read_digest_w8", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::NEXT_ROOT_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_w8", next_cid());
    emit_call(&mut pb, h4m::RA_L0, "sub_sample_and_read_ood", next_cid());
    pb.jmp("whir_r_after_commit");

    pb.label("whir_r_read_res");
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_res_rd");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(res_len, "whir_res_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    store_indexed_from(&mut pb, h4m::RESIDUAL, h4m::I0, h4m::RET0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("whir_res_rd");
    pb.label("whir_res_done");
    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_SUMCHECK as u64);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::RESIDUAL);
    store_imm_abs(&mut pb, h4m::ARG2, res_len);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());

    pb.label("whir_r_after_commit");
    if inner_params.query_pow_bits > 0 {
        let pbits = inner_params.query_pow_bits;
        emit_call(&mut pb, h4m::RA_L0, "sub_ch_flush", next_cid());
        pb.emit(OP_CH_WIT_A0, 0, 0, 0);
        pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_U32 as u64, 0, 0); // a0=lo, a1=hi
        store_a0_abs(&mut pb, h4m::T0);
        pb.copy_reg_to_a0(REG_A1);
        pb.emit(OP_CH_SET_E0, 0, 0, 0);
        mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
        add_mem_abs(&mut pb, h4m::T0);
        store_e_abs(&mut pb, h4m::B2_BLK_W);
        store_imm_abs(&mut pb, h4m::ARG0, h4m::CH_STATE_W);
        store_imm_abs(&mut pb, h4m::ARG1, h4m::B2_BLK_W + 1);
        emit_call(&mut pb, h4m::RA_L0, "sub_copy_w8", next_cid());
        emit_call(&mut pb, h4m::RA_L2, "zero_b2_from_9", next_cid());
        store_imm_abs(&mut pb, h4m::ARG0, 72);
        store_imm_abs(&mut pb, h4m::ARG1, DOM_WHIR_POW as u64);
        emit_call(&mut pb, h4m::RA_L0, "sub_b2_compress_blk_w16_first_final", next_cid());
        pb.set_a0(0);
        pb.emit(OP_CH_MOV_J, 0, 0, 0);
        load_a0_abs(&mut pb, h4m::RET0);
        pb.emit(OP_CH_B2_READ_OUT, 0, 0, 0); // E = [w0_lo, w0_hi, ...]
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // a0 = w0_lo
        pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // a0 = w0_hi
        store_a0_abs(&mut pb, h4m::T2);
        let lo_bits = pbits.min(32) as u64;
        store_imm_abs(&mut pb, h4m::I0, lo_bits);
        if pbits > 32 {
            store_imm_abs(&mut pb, h4m::T1, 1); // 1 = still need hi limb
        }
        pb.label("pow_lo_loop");
        load_a0_abs(&mut pb, h4m::I0);
        pb.br_eq_a0(0, "pow_lo_done");
        pb.emit_vals(OP_CH_STORE_A0, Val::from_u64(h4m::I0), Val::ZERO, -Val::ONE);
        pb.copy_reg_to_a0(REG_IDX);
        pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BIT as u64, 0, 0);
        pb.br_eq_a0_else(0, "pow_lo_ok", "fail");
        pb.label("pow_lo_ok");
        pb.copy_reg_to_a0(REG_A1);
        pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
        pb.jmp("pow_lo_loop");
        pb.label("pow_lo_done");
        if pbits > 32 {
            load_a0_abs(&mut pb, h4m::T1);
            pb.br_eq_a0(0, "pow_hi_done");
            store_imm_abs(&mut pb, h4m::T1, 0);
            store_imm_abs(&mut pb, h4m::I0, (pbits - 32) as u64);
            load_a0_abs(&mut pb, h4m::T2);
            pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
            pb.jmp("pow_lo_loop");
            pb.label("pow_hi_done");
        }
        load_a0_abs(&mut pb, h4m::RET0);
        store_a0_abs(&mut pb, h4m::ARG0);
        store_imm_abs(&mut pb, h4m::ARG1, h4m::TMP_DIG_W);
        emit_call(&mut pb, h4m::RA_L0, "sub_b2_unpack_w8", next_cid());
        store_imm_abs(&mut pb, h4m::ARG0, h4m::TMP_DIG_W);
        emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_w8", next_cid());
    }

    // Sample all `R_CUR_Q` query indices via exact `(32 - ll)`-bit top-split theorem!
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_q_loop");
    load_e_abs(&mut pb, h4m::R_CUR_Q);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "whir_q_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_u64_pair", next_cid());
    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::T1); // rem
    pb.emit(OP_CH_MOV_A1, 0, 0, 0); // a1 = running rem
    load_a0_abs(&mut pb, h4m::R_CUR_REM_BITS);
    store_a0_abs(&mut pb, h4m::I1);
    pb.label("q_rem_loop");
    pb.br_eq_a0(0, "q_rem_chk0");
    pb.emit_vals(OP_CH_STORE_A0, Val::from_u64(h4m::I1), Val::ZERO, -Val::ONE);
    pb.copy_reg_to_a0(REG_A1);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BIT as u64, 0, 0); // a1' = rem >> 1
    load_a0_abs(&mut pb, h4m::I1);
    pb.jmp("q_rem_loop");
    pb.label("q_rem_chk0");
    pb.copy_reg_to_a0(REG_A1);
    pb.br_eq_a0_else(0, "q_rem_ok", "fail");
    pb.label("q_rem_ok");
    load_e_abs(&mut pb, h4m::T1);
    mul_mem_abs(&mut pb, h4m::R_CUR_TWO_LL);
    store_e_abs(&mut pb, h4m::T2);
    load_a0_abs(&mut pb, h4m::RET0); // lo32
    pb.emit(OP_CH_SET_E0, 0, 0, 0);
    sub_mem_abs(&mut pb, h4m::T2); // [q, 0..0]
    store_indexed_e(&mut pb, h4m::QUERIES, h4m::I0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("whir_q_loop");
    pb.label("whir_q_done");

    // Read `n_unique` (`1 <= n_unique < 256`):
    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    pb.br_eq_a0(0, "fail");
    store_a0_abs(&mut pb, h4m::N_UNIQUE);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BYTE as u64, 0, 0);
    pb.copy_reg_to_a0(REG_A1);
    pb.br_eq_a0_else(0, "nu_ok", "fail");
    pb.label("nu_ok");

    // Process each unique leaf `u = 0..N_UNIQUE`:
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_u_loop");
    load_e_abs(&mut pb, h4m::N_UNIQUE);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "whir_u_done");

    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::T0); // leaf_idx
    pb.emit(OP_CH_SET_E0, 0, 0, 0);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    add_mem_abs(&mut pb, h4m::R_CUR);
    add_mem_abs(&mut pb, h4m::CONST_ONE);
    store_indexed_e(&mut pb, h4m::LEAF_TAG, h4m::I0);

    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.set_a0(0);
    pb.label("coset_z_loop");
    pb.emit(OP_M_STORE_E, h4m::COSET_BUF, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(lane_len as u64, "coset_z_done", "coset_z_loop");
    pb.label("coset_z_done");

    load_a0_abs(&mut pb, h4m::R_CUR);
    pb.br_eq_a0_else(0, "leaf_r0_start", "leaf_r1_start");

    // --- Fast 1-pass `r == 0` leaf (`20` cols × `8` vals = `10` BLAKE2b blocks) ---
    pb.label("leaf_r0_start");
    load_y_abs(&mut pb, h4m::CONST_ONE); // Y = gamma^col
    store_imm_abs(&mut pb, h4m::T6, DOM_WHIR_LEAF as u64);
    store_imm_abs(&mut pb, h4m::I1, 0);
    store_imm_abs(&mut pb, h4m::T7, 0);

    pb.label("r0_blk_loop");
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(10, "leaf_hashed");
    load_a0_abs(&mut pb, h4m::T7);
    pb.emit(OP_CH_STORE_A0, h4m::T7, 0, 128);
    load_a0_abs(&mut pb, h4m::B2_NEXT_H);
    store_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_CH_STORE_A0, h4m::B2_NEXT_H, 0, 26);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0);
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);

    store_imm_abs(&mut pb, h4m::I2, 0);
    pb.label("r0_col_loop");
    load_a0_abs(&mut pb, h4m::I2);
    pb.br_eq_a0(2, "r0_col_done");
    load_e_abs(&mut pb, h4m::B2_PAIR_ID);
    pb.set_a0(0);
    for _ in 0..4usize {
        pb.emit(OP_MRK_LEAF_R0_EVEN, h4m::COSET_BUF, 1, 0);
        pb.emit(OP_MRK_LEAF_R0_ODD, h4m::COSET_BUF, 1, 0);
    }
    store_e_abs(&mut pb, h4m::B2_PAIR_ID);
    // `Y' = BATCH_GAMMA * Y` via `OP_M_HORNER(CONST_ZERO, j=0)`!
    load_e_abs(&mut pb, h4m::BATCH_GAMMA);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_M_HORNER, h4m::CONST_ZERO, 0, 0);
    store_e_abs(&mut pb, h4m::T5);
    load_y_abs(&mut pb, h4m::T5);
    inc_mem_abs(&mut pb, h4m::I2);
    pb.jmp("r0_col_loop");
    pb.label("r0_col_done");

    // Compress block (`I1 == 0` first, `I1 == 9` final, else middle):
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(0, "r0_b_first");
    pb.br_eq_a0(9, "r0_b_last");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::T7), Err(h4m::T6), 0, 0, Some("r0_b_next"));
    pb.label("r0_b_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::T7), Err(h4m::T6), 0, 1, Some("r0_b_next"));
    pb.label("r0_b_last");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::T7), Err(h4m::T6), 1, 0, None);
    pb.label("r0_b_next");
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::T6);
    inc_mem_abs(&mut pb, h4m::I1);
    pb.jmp("r0_blk_loop");

    // --- `r > 0` leaf (`40` `Val`s = `3` BLAKE2b blocks -> `COSET_BUF[0..8]`) ---
    pb.label("leaf_r1_start");
    let r1_nvals = (5 * lane_len) as u64; // 40
    let r1_blks = r1_nvals.div_ceil(16); // 3
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.set_a0(0);
    pb.label("r1_zero_loop");
    pb.emit(OP_M_STORE_E, h4m::LEAF_VALS, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(r1_nvals, "r1_zero_done", "r1_zero_loop");
    pb.label("r1_zero_done");

    load_y_abs(&mut pb, h4m::CONST_ONE);
    store_imm_abs(&mut pb, h4m::T6, DOM_WHIR_LEAF as u64);
    store_imm_abs(&mut pb, h4m::I1, 0);
    store_imm_abs(&mut pb, h4m::T7, 0);
    pb.label("r1_blk_loop");
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(r1_blks, "r1_unpack");
    load_a0_abs(&mut pb, h4m::B2_NEXT_H);
    store_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_CH_STORE_A0, h4m::B2_NEXT_H, 0, 26);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0);
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);

    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(r1_blks - 1, "r1_blk_last");
    // Full 16-Val block:
    load_e_abs(&mut pb, h4m::B2_PAIR_ID);
    load_a0_abs(&mut pb, h4m::T7);
    for _ in 0..8usize {
        pb.emit(OP_MRK_LEAF_R0_EVEN, h4m::LEAF_VALS, 1, 0);
        pb.emit(OP_MRK_LEAF_R0_ODD, h4m::LEAF_VALS, 1, 0);
    }
    store_a0_abs(&mut pb, h4m::T7);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0); // 8 * T7 = t_lo
    store_a0_abs(&mut pb, h4m::T5);
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(0, "r1_b_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::T5), Err(h4m::T6), 0, 0, Some("r1_b_next"));
    pb.label("r1_b_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::T5), Err(h4m::T6), 0, 1, Some("r1_b_next"));

    pb.label("r1_blk_last");
    let last_vals = r1_nvals - (r1_blks - 1) * 16; // 8
    load_e_abs(&mut pb, h4m::B2_PAIR_ID);
    load_a0_abs(&mut pb, h4m::T7);
    for _ in 0..(last_vals / 2) {
        pb.emit(OP_MRK_LEAF_R0_EVEN, h4m::LEAF_VALS, 1, 0);
        pb.emit(OP_MRK_LEAF_R0_ODD, h4m::LEAF_VALS, 1, 0);
    }
    let pad_pairs = (16 - last_vals) / 2;
    if pad_pairs > 0 {
        pb.emit(OP_CH_GET_E0, 0, 0, 0);
        pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
        pb.set_a0(0);
        pb.emit(OP_CH_MOV_A1, 0, 0, 0);
        pb.emit(OP_CH_SET_E0, 0, 0, 0);
        pb.copy_reg_to_a0(REG_IDX);
        for _ in 0..pad_pairs {
            pb.emit(OP_CH_PACK_VAL_PAIR, 0, 0, 0);
        }
    }
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Ok(8 * r1_nvals), Err(h4m::T6), 1, 0, None);

    pb.label("r1_b_next");
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::T6);
    inc_mem_abs(&mut pb, h4m::I1);
    pb.jmp("r1_blk_loop");

    pb.label("r1_unpack");
    store_imm_abs(&mut pb, h4m::I1, 0);
    store_imm_abs(&mut pb, h4m::I2, 0);
    pb.label("r1_upk_loop");
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(lane_len as u64, "leaf_hashed");
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    load_a0_abs(&mut pb, h4m::I2);
    for c_k in 0..5u64 {
        pb.emit(OP_M_LOAD_A0, h4m::LEAF_VALS + c_k, 1, 0);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        if c_k < 4 {
            load_a0_abs(&mut pb, h4m::I2);
        }
    }
    store_indexed_e(&mut pb, h4m::COSET_BUF, h4m::I1);
    pb.emit(OP_CH_STORE_A0, h4m::I1, 0, 1);
    load_a0_abs(&mut pb, h4m::I2);
    pb.emit(OP_CH_STORE_A0, h4m::I2, 0, 5);
    pb.jmp("r1_upk_loop");

    // Store active level-0 leaf `[1, h_leaf (T6), 0, leaf_idx (T0), 0]` into `NODES[I0]`!
    pb.label("leaf_hashed");
    load_a0_abs(&mut pb, h4m::T6);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::T0);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.set_a0(1);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.copy_reg_to_a0(REG_A1);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.copy_reg_to_a0(REG_IDX);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // E = [1, h_leaf, 0, leaf_idx, 0]!
    store_indexed_e(&mut pb, h4m::NODES, h4m::I0);

    // 4-step byte-table `x_base = T0[b0] * T1[b1] * T2[b2] * T3[b3]`!
    load_a0_abs(&mut pb, h4m::T0);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BYTE as u64, 0, 0);
    pb.emit(OP_M_LOAD_E, h4m::BITREV_T0, 1, 0);
    pb.copy_reg_to_a0(REG_A1);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BYTE as u64, 0, 0);
    pb.emit(OP_M_MUL_MEM, h4m::BITREV_T1, 1, 0);
    pb.copy_reg_to_a0(REG_A1);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BYTE as u64, 0, 0);
    pb.emit(OP_M_MUL_MEM, h4m::BITREV_T2, 1, 0);
    pb.copy_reg_to_a0(REG_A1);
    pb.emit(OP_M_MUL_MEM, h4m::BITREV_T3, 1, 0);
    store_e_abs(&mut pb, h4m::X_CUR);

    // Exact `k`-round odd-char `fold_coset_ext5` (generic in `k`):
    store_imm_abs(&mut pb, h4m::I1, 0);
    store_imm_abs(&mut pb, h4m::I2, (lane_len / 2) as u64);
    store_imm_abs(&mut pb, h4m::ARG2, h4m::TWID_2X);
    pb.label("fc_s_loop");
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(k as u64, "fc_done");
    pb.emit(OP_M_LOAD_Y, h4m::ROUND_ALPHAS, 1, 0);
    store_imm_abs(&mut pb, h4m::ARG0, h4m::COSET_BUF);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::COSET_BUF);
    load_a0_abs(&mut pb, h4m::I2);
    store_a0_abs(&mut pb, h4m::T6);
    pb.label("fc_i_loop");
    load_a0_abs(&mut pb, h4m::T6);
    pb.br_eq_a0(0, "fc_s_next");
    pb.emit_vals(OP_CH_STORE_A0, Val::from_u64(h4m::T6), Val::ZERO, -Val::ONE);
    emit_call(&mut pb, h4m::RA_L0, "sub_fold_butterfly", next_cid());
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_STORE_A0, h4m::ARG0, 0, 2);
    inc_mem_abs(&mut pb, h4m::ARG1);
    inc_mem_abs(&mut pb, h4m::ARG2);
    pb.jmp("fc_i_loop");
    pb.label("fc_s_next");
    load_e_abs(&mut pb, h4m::X_CUR);
    mul_mem_abs(&mut pb, h4m::X_CUR);
    store_e_abs(&mut pb, h4m::X_CUR);
    load_a0_abs(&mut pb, h4m::I2);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BIT as u64, 0, 0);
    pb.copy_reg_to_a0(REG_A1);
    store_a0_abs(&mut pb, h4m::I2);
    inc_mem_abs(&mut pb, h4m::I1);
    pb.jmp("fc_s_loop");
    pb.label("fc_done");

    store_indexed_from(&mut pb, h4m::LEAF_FV, h4m::I0, h4m::COSET_BUF);
    store_indexed_from(&mut pb, h4m::LEAF_Y, h4m::I0, h4m::X_CUR);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("whir_u_loop");
    pb.label("whir_u_done");

    // 6.5-STEP SINGLE-ROOT PRUNED MERKLE DAG VERIFIER!
    emit_call(&mut pb, h4m::RA_L0, "sub_verify_merkle_dag", next_cid());

    // Map EVERY sampled query `qi = 0..R_CUR_Q` to its authenticated leaf slot `slot_id`:
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_map_loop");
    load_e_abs(&mut pb, h4m::R_CUR_Q);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "whir_map_done");
    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::T0);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BYTE as u64, 0, 0);
    pb.copy_reg_to_a0(REG_A1);
    pb.br_eq_a0_else(0, "map_s_ok", "fail");
    pb.label("map_s_ok");
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_E, h4m::QUERIES, 1, 0);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    add_mem_abs(&mut pb, h4m::R_CUR);
    add_mem_abs(&mut pb, h4m::CONST_ONE);
    store_e_abs(&mut pb, h4m::T1);
    load_a0_abs(&mut pb, h4m::T0);
    pb.emit(OP_M_LOAD_E, h4m::LEAF_TAG, 1, 0);
    sub_mem_abs(&mut pb, h4m::T1);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    pb.emit(OP_M_LOAD_E, h4m::LEAF_FV, 1, 0);
    store_indexed_e(&mut pb, h4m::ROUND_FVS, h4m::I0);
    load_a0_abs(&mut pb, h4m::T0);
    pb.emit(OP_M_LOAD_E, h4m::LEAF_Y, 1, 0);
    store_indexed_e(&mut pb, h4m::ROUND_YS, h4m::I0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("whir_map_loop");
    pb.label("whir_map_done");

    // Glue OOD + query claims (non-final) OR verify `horner(RESIDUAL, y) == fv` (final)!
    load_a0_abs(&mut pb, h4m::R_CUR);
    pb.br_eq_a0((num_rounds - 1) as u64, "whir_r_final_horner");
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::COMB_RAND);
    store_e_abs(&mut pb, h4m::CR_POW);
    load_a0_abs(&mut pb, h4m::R_CUR_FS);
    store_a0_abs(&mut pb, h4m::ARG0);
    emit_call(&mut pb, h4m::RA_L0, "sub_glue_ood_claims", next_cid());

    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_gl_loop");
    load_e_abs(&mut pb, h4m::R_CUR_Q);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "whir_gl_done");
    store_indexed_from(&mut pb, h4m::GLUED_COEFF, h4m::GLUED_CNT, h4m::CR_POW);
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_E, h4m::ROUND_YS, 1, 0);
    store_indexed_e(&mut pb, h4m::GLUED_Y, h4m::GLUED_CNT);
    store_indexed_from(&mut pb, h4m::GLUED_START, h4m::GLUED_CNT, h4m::R_CUR_FS);
    pb.emit(OP_CH_STORE_A0, h4m::GLUED_CNT, 0, 1);
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_E, h4m::ROUND_FVS, 1, 0);
    mul_mem_abs(&mut pb, h4m::CR_POW);
    add_mem_abs(&mut pb, h4m::CLAIM);
    store_e_abs(&mut pb, h4m::CLAIM);
    load_e_abs(&mut pb, h4m::CR_POW);
    mul_mem_abs(&mut pb, h4m::COMB_RAND);
    store_e_abs(&mut pb, h4m::CR_POW);
    inc_mem_abs(&mut pb, h4m::I0);
    pb.jmp("whir_gl_loop");
    pb.label("whir_gl_done");
    store_imm_abs(&mut pb, h4m::ARG0, h4m::NEXT_ROOT_W);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::CUR_ROOT_W);
    emit_call(&mut pb, h4m::RA_L0, "sub_copy_w8", next_cid());
    pb.jmp("whir_r_next");

    pb.label("whir_r_final_horner");
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_fh_loop");
    load_e_abs(&mut pb, h4m::R_CUR_Q);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "whir_r_next");
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_Y, h4m::ROUND_YS, 1, 0);
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.set_a0(res_len - 1);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_M_HORNER, h4m::RESIDUAL, 0, 0);
    store_e_abs(&mut pb, h4m::T0);
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_E, h4m::ROUND_FVS, 1, 0);
    sub_mem_abs(&mut pb, h4m::T0);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("whir_fh_loop");

    pb.label("whir_r_next");
    inc_mem_abs(&mut pb, h4m::R_CUR);
    pb.jmp("whir_r_loop");
    pb.label("whir_r_done");

    // 3c. Tail `fln` degree-2 sumcheck rounds:
    let tail_start = (num_rounds * k) as u64;
    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_tail_sc_loop");
    load_a0_abs(&mut pb, h4m::I0);
    pb.br_eq_a0(fln as u64, "whir_tail_sc_done");
    store_imm_abs(&mut pb, h4m::ARG0, 2);
    emit_call(&mut pb, h4m::RA_L0, "sub_whir_sumcheck_round", next_cid());
    store_indexed_from(&mut pb, h4m::ALL_ALPHAS, h4m::ALL_ALPHAS_LEN, h4m::RET0);
    pb.emit(OP_CH_STORE_A0, h4m::ALL_ALPHAS_LEN, 0, 1);
    inc_mem_abs(&mut pb, h4m::I0);
    pb.jmp("whir_tail_sc_loop");
    pb.label("whir_tail_sc_done");

    // 3d. Terminal claim check: `total_w * mle_eval(RESIDUAL, ALL_ALPHAS[tail_start..]) == CLAIM`!
    store_imm_abs(&mut pb, h4m::ARG0, h4m::Z_WHIR);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::ALL_ALPHAS);
    store_imm_abs(&mut pb, h4m::ARG2, m_in as u64);
    emit_call(&mut pb, h4m::RA_L0, "sub_eq_eval", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::TW_ACC);

    store_imm_abs(&mut pb, h4m::I0, 0);
    pb.label("whir_tw_loop");
    load_e_abs(&mut pb, h4m::GLUED_CNT);
    sub_mem_abs(&mut pb, h4m::I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "whir_tw_done");
    load_e_abs(&mut pb, h4m::CONST_ONE);
    store_e_abs(&mut pb, h4m::PW_ACC);
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_Y, h4m::GLUED_Y, 1, 0);
    pb.emit(OP_M_LOAD_A0, h4m::GLUED_START, 1, 0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.label("pw_var_loop");
    pb.emit(OP_M_PW_TERM, h4m::ALL_ALPHAS, 0, 0);
    mul_mem_abs(&mut pb, h4m::PW_ACC);
    store_e_abs(&mut pb, h4m::PW_ACC);
    pb.emit(OP_M_Y_SQ, 0, 0, 0);
    pb.emit(OP_M_REG_LIN, REG_J, 1, 0);
    pb.br_eq_a0_else(m_in as u64, "pw_var_done", "pw_var_loop");
    pb.label("pw_var_done");
    load_a0_abs(&mut pb, h4m::I0);
    pb.emit(OP_M_LOAD_E, h4m::GLUED_COEFF, 1, 0);
    mul_mem_abs(&mut pb, h4m::PW_ACC);
    add_mem_abs(&mut pb, h4m::TW_ACC);
    store_e_abs(&mut pb, h4m::TW_ACC);
    pb.emit(OP_CH_STORE_A0, h4m::I0, 0, 1);
    pb.jmp("whir_tw_loop");
    pb.label("whir_tw_done");

    store_imm_abs(&mut pb, h4m::I1, 0);
    store_imm_abs(&mut pb, h4m::I2, (1usize << (fln - 1)) as u64);
    pb.label("mle_outer");
    load_a0_abs(&mut pb, h4m::I1);
    pb.br_eq_a0(fln as u64, "mle_done");
    pb.emit(OP_M_LOAD_Y, h4m::ALL_ALPHAS + tail_start, 1, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.label("mle_inner");
    load_a0_abs(&mut pb, h4m::I2);
    pb.emit_vals(OP_M_REG_LIN, Val::from_u64(REG_IDX), -Val::ONE, Val::ZERO);
    pb.br_eq_a0(0, "mle_next_s");
    pb.copy_reg_to_a0(REG_IDX);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_M_LOAD_E, h4m::RESIDUAL, 1, 0);
    pb.add_a0(1);
    pb.emit(OP_M_FOLD_PAIR, h4m::RESIDUAL, 0, 0);
    pb.copy_reg_to_a0(REG_IDX);
    pb.emit(OP_M_STORE_E, h4m::RESIDUAL, 1, 0);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.jmp("mle_inner");
    pb.label("mle_next_s");
    load_a0_abs(&mut pb, h4m::I2);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BIT as u64, 0, 0);
    pb.copy_reg_to_a0(REG_A1);
    store_a0_abs(&mut pb, h4m::I2);
    inc_mem_abs(&mut pb, h4m::I1);
    pb.jmp("mle_outer");
    pb.label("mle_done");

    load_e_abs(&mut pb, h4m::TW_ACC);
    mul_mem_abs(&mut pb, h4m::RESIDUAL);
    sub_mem_abs(&mut pb, h4m::CLAIM);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    pb.set_a0(1);
    pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);

    pb.label("fail");
    pb.set_a0(0);
    pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);

    // ========================================================================
    // 5. Compact Shared Subroutines
    // ========================================================================

    // --- `sub_build_bitrev_tbl`: `ARG0=t_base`, `ARG1=om_base`, `ARG2=nbits` ---
    pb.label("sub_build_bitrev_tbl");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    store_imm_abs(&mut pb, h4m::SUB_I1, 1);
    pb.label("sbb_outer");
    load_e_abs(&mut pb, h4m::ARG2);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "sbb_done");
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_Y, 0, 1, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.label("sbb_inner");
    load_a0_abs(&mut pb, h4m::SUB_I1);
    pb.emit_vals(OP_M_REG_LIN, Val::from_u64(REG_IDX), -Val::ONE, Val::ZERO);
    pb.br_eq_a0(0, "sbb_next_b");
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_M_HORNER, h4m::CONST_ZERO, 0, 0); // E = T[i] * w_bit
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I1);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_M_STORE_E, 0, 1, 0);
    pb.copy_reg_to_a0(REG_IDX);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.jmp("sbb_inner");
    pb.label("sbb_next_b");
    load_a0_abs(&mut pb, h4m::SUB_I1);
    pb.emit(OP_M_REG_LIN, REG_A0, 1, 0);
    store_a0_abs(&mut pb, h4m::SUB_I1);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sbb_outer");
    pb.label("sbb_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_read_pub_digest16`: `ARG0=io_base`, `ARG1=dst_u32` ---
    pb.label("sub_read_pub_digest16");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("srp_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(4, "srp_done");
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_CH_PUB_IO, 0, 0, 0);
    store_e_abs(&mut pb, h4m::SUB_T0);
    store_imm_abs(&mut pb, h4m::SUB_I1, 0);
    pb.label("srp_u_loop");
    load_a0_abs(&mut pb, h4m::SUB_I1);
    pb.br_eq_a0(4, "srp_next");
    load_e_abs(&mut pb, h4m::SUB_T0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_e_abs(&mut pb, h4m::SUB_T0);
    pb.emit(OP_CH_SET_E0, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_M_STORE_E, 0, 1, 0);
    pb.emit(OP_CH_STORE_A0, h4m::ARG1, 0, 1);
    inc_mem_abs(&mut pb, h4m::SUB_I1);
    pb.jmp("srp_u_loop");
    pb.label("srp_next");
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("srp_loop");
    pb.label("srp_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_read_ext5`: reads 5 witness scalar Vals into `RET0` ---
    pb.label("sub_read_ext5");
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    for _ in 0..5usize {
        pb.emit(OP_CH_WIT_A0, 0, 0, 0);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    }
    store_e_abs(&mut pb, h4m::RET0);
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_read_digest_w8`: reads 16 witness u32s into 8 `[lo, hi, 0,0,0]` cells at `ARG0` ---
    pb.label("sub_read_digest_w8");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("srd_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(8, "srd_done");
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_STORE_E, 0, 1, 0);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("srd_loop");
    pb.label("srd_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_copy_w8`: copies 8 cells from `ARG0` to `ARG1` ---
    pb.label("sub_copy_w8");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("scw_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(8, "scw_done");
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_M_STORE_E, 0, 1, 0);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("scw_loop");
    pb.label("scw_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_unpack_w8` (`RA_L0`) & `sub_b2_unpack_w8_raw` (`RA_L2`, `SUB_T1=h_src, SUB_T2=dst_w8`) ---
    pb.label("sub_b2_unpack_w8");
    load_a0_abs(&mut pb, h4m::ARG0);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    load_a0_abs(&mut pb, h4m::ARG1);
    store_a0_abs(&mut pb, h4m::SUB_T2);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_unpack_w8_raw", next_cid());
    emit_ret(&mut pb, h4m::RA_L0);

    pb.label("sub_b2_unpack_w8_raw");
    store_imm_abs(&mut pb, h4m::SUB_I2, 0);
    pb.label("sbu_loop");
    load_a0_abs(&mut pb, h4m::SUB_I2);
    pb.br_eq_a0(4, "sbu_done");
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_T1);
    pb.emit(OP_CH_B2_READ_OUT, 0, 0, 0); // E = [lo_l, hi_l, lo4, hi4, 0]
    store_e_abs(&mut pb, h4m::TMP_ST);
    pb.set_a0(0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.set_a0(0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // E = [lo4, hi4, 0, 0, 0]!
    load_a0_abs(&mut pb, h4m::SUB_T2);
    pb.emit(OP_M_REG_LIN, REG_J, 1, 4);
    pb.emit(OP_M_STORE_E, 0, 1, 0); // MEM[dst + 4 + j] = [lo4, hi4, 0, 0, 0]!
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X2); // E = [0, 0, lo4, hi4, 0]
    store_e_abs(&mut pb, h4m::SUB_T0);
    load_e_abs(&mut pb, h4m::TMP_ST);
    sub_mem_abs(&mut pb, h4m::SUB_T0); // E = [lo_l, hi_l, 0, 0, 0]!
    pb.sub_a0(4);
    pb.emit(OP_M_STORE_E, 0, 1, 0); // MEM[dst + j] = [lo_l, hi_l, 0, 0, 0]!
    inc_mem_abs(&mut pb, h4m::SUB_I2);
    pb.jmp("sbu_loop");
    pb.label("sbu_done");
    emit_ret(&mut pb, h4m::RA_L2);

    // --- `sub_assert_w8_eq_u32_16`: asserts 8 `[lo,hi,0,0,0]` at `ARG0` == 16 scalars at `ARG1` ---
    pb.label("sub_assert_w8_eq_u32_16");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sawe_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(8, "sawe_done");
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_M_REG_LIN, REG_IDX, 2, 1);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    store_e_abs(&mut pb, h4m::SUB_T0);
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_M_REG_LIN, REG_IDX, 2, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    add_mem_abs(&mut pb, h4m::SUB_T0);
    store_e_abs(&mut pb, h4m::SUB_T0);
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    sub_mem_abs(&mut pb, h4m::SUB_T0);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sawe_loop");
    pb.label("sawe_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_pack_u32_32` (`RA_L2`): converts `B2_U32_BUF[0..32]` -> `B2_BLK_W[0..16]` and
    //     falls straight into `sub_b2_pack_w16_blk`! ---
    pb.label("sub_b2_pack_u32_32");
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.label("sbuf_mk_loop");
    pb.copy_reg_to_a0(REG_IDX);
    pb.br_eq_a0(16, "sub_b2_pack_w16_blk");
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 1);
    pb.emit(OP_M_LOAD_E, h4m::B2_U32_BUF, 1, 0);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    pb.sub_a0(1);
    pb.emit(OP_M_LIN_MEM, h4m::B2_U32_BUF, 1, 1);
    pb.copy_reg_to_a0(REG_IDX);
    pb.emit(OP_M_STORE_E, h4m::B2_BLK_W, 1, 0);
    pb.add_a0(1);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.jmp("sbuf_mk_loop");

    // --- `sub_b2_pack_w16_blk` (`RA_L2`): unrolled 4-step/pair packer (`a0` = running `pair_id`!) ---
    pb.label("sub_b2_pack_w16_blk");
    load_a0_abs(&mut pb, h4m::B2_NEXT_H);
    store_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_CH_STORE_A0, h4m::B2_NEXT_H, 0, 26);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0); // a0 = 8 * B2_H_CUR!
    for p in 0..8u64 {
        load_e_abs(&mut pb, h4m::B2_BLK_W + 2 * p + 1);
        mul_mem_abs(&mut pb, h4m::CONST_EXT_X2);
        add_mem_abs(&mut pb, h4m::B2_BLK_W + 2 * p);
        pb.emit(OP_CH_PACK_U32_PAIR, 0, 0, 0); // a0' = a0 + 1!
    }
    emit_ret(&mut pb, h4m::RA_L2);

    // --- `sub_b2_compress_blk_w16_first_final`: `ARG0=t_lo`, `ARG1=dom` -> `RET0=h_out` ---
    pb.label("sub_b2_compress_blk_w16_first_final");
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_w16_blk", next_cid());
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::ARG0), Err(h4m::ARG1), 1, 1, None);
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::RET0);
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_stream_init` (`B2_DOM` pre-set) ---
    pb.label("sub_b2_stream_init");
    store_imm_abs(&mut pb, h4m::B2_IS_FIRST, 1);
    store_imm_abs(&mut pb, h4m::B2_T_LO, 0);
    store_imm_abs(&mut pb, h4m::B2_W_CNT, 0);
    store_imm_abs(&mut pb, h4m::B2_BYTE_ACC, 0);
    store_imm_abs(&mut pb, h4m::B2_BYTE_SHIFT, 1);
    load_e_abs(&mut pb, h4m::B2_DOM);
    store_e_abs(&mut pb, h4m::B2_H_PREV);
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_u32_flush_blk` (`RA_L2` saved in `TMP_ST`): packs `B2_U32_BUF[0..32]` & compresses `f0 = 0` ---
    pb.label("sub_b2_u32_flush_blk");
    load_e_abs(&mut pb, h4m::RA_L2);
    store_e_abs(&mut pb, h4m::TMP_ST);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_u32_32", next_cid());
    load_a0_abs(&mut pb, h4m::B2_T_LO);
    pb.emit(OP_CH_STORE_A0, h4m::B2_T_LO, 0, 128);
    load_a0_abs(&mut pb, h4m::B2_IS_FIRST);
    pb.br_eq_a0(1, "sbuf_c_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::B2_T_LO), Err(h4m::B2_H_PREV), 0, 0, Some("sbuf_c_done"));
    pb.label("sbuf_c_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::B2_T_LO), Err(h4m::B2_H_PREV), 0, 1, None);
    pb.label("sbuf_c_done");
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::B2_H_PREV);
    store_imm_abs(&mut pb, h4m::B2_IS_FIRST, 0);
    store_imm_abs(&mut pb, h4m::B2_W_CNT, 0);
    emit_ret(&mut pb, h4m::TMP_ST);

    // --- `sub_b2_push_u32_one` (`RA_L1`, pushes `SUB_T0`) ---
    pb.label("sub_b2_push_u32_one");
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.br_eq_a0_else(32, "sbpu_fl", "sbpu_nofl");
    pb.label("sbpu_fl");
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_u32_flush_blk", next_cid());
    pb.label("sbpu_nofl");
    store_indexed_from(&mut pb, h4m::B2_U32_BUF, h4m::B2_W_CNT, h4m::SUB_T0);
    pb.emit(OP_CH_STORE_A0, h4m::B2_W_CNT, 0, 1);
    emit_ret(&mut pb, h4m::RA_L1);

    // --- `sub_b2_push_byte_one` (`RA_L1`, pushes `SUB_T1`) ---
    pb.label("sub_b2_push_byte_one");
    load_e_abs(&mut pb, h4m::SUB_T1);
    mul_mem_abs(&mut pb, h4m::B2_BYTE_SHIFT);
    add_mem_abs(&mut pb, h4m::B2_BYTE_ACC);
    store_e_abs(&mut pb, h4m::B2_BYTE_ACC);
    load_a0_abs(&mut pb, h4m::B2_BYTE_SHIFT);
    pb.br_eq_a0(16_777_216, "sbpb_word_full");
    pb.emit(OP_M_REG_LIN, REG_A0, 255, 0);
    store_a0_abs(&mut pb, h4m::B2_BYTE_SHIFT);
    emit_ret(&mut pb, h4m::RA_L1);
    pb.label("sbpb_word_full");
    load_e_abs(&mut pb, h4m::B2_BYTE_ACC);
    store_e_abs(&mut pb, h4m::SUB_T0);
    store_imm_abs(&mut pb, h4m::B2_BYTE_ACC, 0);
    store_imm_abs(&mut pb, h4m::B2_BYTE_SHIFT, 1);
    pb.jmp("sub_b2_push_u32_one");

    // --- `sub_b2_push_byte_slice`: `ARG0=base`, `ARG1=len` ---
    pb.label("sub_b2_push_byte_slice");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sbpbs_loop");
    load_e_abs(&mut pb, h4m::ARG1);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "sbpbs_done");
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    store_e_abs(&mut pb, h4m::SUB_T1);
    emit_call(&mut pb, h4m::RA_L1, "sub_b2_push_byte_one", next_cid());
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sbpbs_loop");
    pb.label("sbpbs_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_push_u32_as_bytes`: `ARG0=base`, `ARG1=n_u32` ---
    pb.label("sub_b2_push_u32_as_bytes");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sbpub_loop");
    load_e_abs(&mut pb, h4m::ARG1);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "sbpub_done");
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_A0, 0, 1, 0);
    store_a0_abs(&mut pb, h4m::SUB_T2);
    store_imm_abs(&mut pb, h4m::SUB_I1, 0);
    pb.label("sbpub_b_loop");
    load_a0_abs(&mut pb, h4m::SUB_I1);
    pb.br_eq_a0(4, "sbpub_next");
    load_a0_abs(&mut pb, h4m::SUB_T2);
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_BYTE as u64, 0, 0);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    pb.copy_reg_to_a0(REG_A1);
    store_a0_abs(&mut pb, h4m::SUB_T2);
    emit_call(&mut pb, h4m::RA_L1, "sub_b2_push_byte_one", next_cid());
    inc_mem_abs(&mut pb, h4m::SUB_I1);
    pb.jmp("sbpub_b_loop");
    pb.label("sbpub_next");
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sbpub_loop");
    pb.label("sbpub_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_push_u32_slice`: `ARG0=base`, `ARG1=n_u32` ---
    pb.label("sub_b2_push_u32_slice");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sbpus_loop");
    load_e_abs(&mut pb, h4m::ARG1);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "sbpus_done");
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    store_e_abs(&mut pb, h4m::SUB_T0);
    emit_call(&mut pb, h4m::RA_L1, "sub_b2_push_u32_one", next_cid());
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sbpus_loop");
    pb.label("sbpus_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_push_ext5_as_u32`: `ARG0=base`, `ARG1=n_ext5` ---
    pb.label("sub_b2_push_ext5_as_u32");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sbpeu_loop");
    load_e_abs(&mut pb, h4m::ARG1);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "sbpeu_done");
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    store_e_abs(&mut pb, h4m::SUB_T2);
    store_imm_abs(&mut pb, h4m::SUB_I1, 0);
    pb.label("sbpeu_l_loop");
    load_a0_abs(&mut pb, h4m::SUB_I1);
    pb.br_eq_a0(5, "sbpeu_next");
    load_e_abs(&mut pb, h4m::SUB_T2);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_e_abs(&mut pb, h4m::SUB_T2); // `a0` PRESERVED!
    pb.emit(OP_CH_SPLIT_U64, SPLIT_MODE_U32 as u64, 0, 0);
    store_a0_abs(&mut pb, h4m::SUB_T0);
    pb.copy_reg_to_a0(REG_A1);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    emit_call(&mut pb, h4m::RA_L1, "sub_b2_push_u32_one", next_cid());
    load_e_abs(&mut pb, h4m::SUB_T1);
    store_e_abs(&mut pb, h4m::SUB_T0);
    emit_call(&mut pb, h4m::RA_L1, "sub_b2_push_u32_one", next_cid());
    inc_mem_abs(&mut pb, h4m::SUB_I1);
    pb.jmp("sbpeu_l_loop");
    pb.label("sbpeu_next");
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sbpeu_loop");
    pb.label("sbpeu_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_b2_stream_fin`: flushes partial word/bytes & finalizes -> `RET0 = h_out` ---
    pb.label("sub_b2_stream_fin");
    store_imm_abs(&mut pb, h4m::SUB_T1, 0);
    load_a0_abs(&mut pb, h4m::B2_BYTE_SHIFT);
    pb.br_eq_a0(1, "sbsf_no_rem_b");
    pb.br_eq_a0(256, "sbsf_eb1");
    pb.br_eq_a0(65536, "sbsf_eb2");
    store_imm_abs(&mut pb, h4m::SUB_T1, 3);
    pb.jmp("sbsf_push_rem_w");
    pb.label("sbsf_eb1");
    store_imm_abs(&mut pb, h4m::SUB_T1, 1);
    pb.jmp("sbsf_push_rem_w");
    pb.label("sbsf_eb2");
    store_imm_abs(&mut pb, h4m::SUB_T1, 2);
    pb.label("sbsf_push_rem_w");
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.br_eq_a0_else(32, "sbsf_fl", "sbsf_nofl");
    pb.label("sbsf_fl");
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_u32_flush_blk", next_cid());
    pb.label("sbsf_nofl");
    store_indexed_from(&mut pb, h4m::B2_U32_BUF, h4m::B2_W_CNT, h4m::B2_BYTE_ACC);
    pb.emit(OP_CH_STORE_A0, h4m::SUB_I0, 0, 1);
    pb.jmp("sbsf_pad_loop");

    pb.label("sbsf_no_rem_b");
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    store_a0_abs(&mut pb, h4m::SUB_I0);

    pb.label("sbsf_pad_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(32, "sbsf_pad_done");
    store_indexed_from(&mut pb, h4m::B2_U32_BUF, h4m::SUB_I0, h4m::CONST_ZERO);
    pb.emit(OP_CH_STORE_A0, h4m::SUB_I0, 0, 1);
    pb.jmp("sbsf_pad_loop");
    pb.label("sbsf_pad_done");

    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_u32_32", next_cid());

    // Final `t_lo = B2_T_LO + 4 * B2_W_CNT + SUB_T1` -> `SUB_T2`:
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.emit(OP_M_REG_LIN, REG_A0, 3, 0);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::B2_T_LO);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_T1);
    pb.emit(OP_M_REG_LIN, REG_IDX, 1, 0);
    store_a0_abs(&mut pb, h4m::SUB_T2);
    load_a0_abs(&mut pb, h4m::B2_IS_FIRST);
    pb.br_eq_a0(1, "sbsf_c_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::SUB_T2), Err(h4m::B2_H_PREV), 1, 0, Some("sbsf_c_done"));
    pb.label("sbsf_c_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::SUB_T2), Err(h4m::B2_H_PREV), 1, 1, None);
    pb.label("sbsf_c_done");
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::RET0);
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_ch_init_from_h`: `ARG0 = h_seed` (`state_0 = H(ABSORB, 0_u64 || 0^64 || seed)`) ---
    pb.label("sub_ch_init_from_h");
    load_a0_abs(&mut pb, h4m::ARG0);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    store_imm_abs(&mut pb, h4m::SUB_T2, h4m::TMP_DIG_W);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_unpack_w8_raw", next_cid());
    // Block 0: `[0×9, seed[0..7]]`, `t_lo = 128, f0 = 0, is_first = 1, DOM_WHIR_ABSORB`:
    emit_call(&mut pb, h4m::RA_L2, "zero_b2_0_to_8", next_cid());
    pb.set_a0(0);
    pb.label("sci_cp0");
    pb.emit(OP_M_LOAD_E, h4m::TMP_DIG_W, 1, 0);
    pb.emit(OP_M_STORE_E, h4m::B2_BLK_W + 9, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(7, "sci_b0", "sci_cp0");
    pb.label("sci_b0");
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_w16_blk", next_cid());
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Ok(128), Ok(DOM_WHIR_ABSORB as u64), 0, 1, None);
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::B2_H_PREV);
    // Block 1: `[seed[7], 0×15]`, `t_lo = 136, f0 = 1, is_first = 0`:
    load_e_abs(&mut pb, h4m::TMP_DIG_W + 7);
    store_e_abs(&mut pb, h4m::B2_BLK_W);
    emit_call(&mut pb, h4m::RA_L2, "zero_b2_from_1", next_cid());
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_w16_blk", next_cid());
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Ok(136), Err(h4m::B2_H_PREV), 1, 0, None);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    store_imm_abs(&mut pb, h4m::SUB_T2, h4m::CH_STATE_W);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_unpack_w8_raw", next_cid());
    store_imm_abs(&mut pb, h4m::CH_ROUND_ID, 0);
    store_imm_abs(&mut pb, h4m::CH_SQZ_CTR, 0);
    store_imm_abs(&mut pb, h4m::CH_OUT_POS, 4);
    store_imm_abs(&mut pb, h4m::CH_OUT_HALF, 1);
    store_imm_abs(&mut pb, h4m::CH_PEND_CNT, 0);
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_ch_observe_w8`: queues 8-word digest at `ARG0` into `CH_PEND0_W` or `CH_PEND1_W` ---
    pb.label("sub_ch_observe_w8");
    store_imm_abs(&mut pb, h4m::CH_OUT_POS, 4);
    store_imm_abs(&mut pb, h4m::CH_OUT_HALF, 1);
    load_a0_abs(&mut pb, h4m::CH_PEND_CNT);
    pb.br_eq_a0(0, "sco_p0");
    pb.br_eq_a0(1, "sco_p1");
    pb.jmp("fail");
    pb.label("sco_p0");
    store_imm_abs(&mut pb, h4m::CH_PEND_CNT, 1);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::CH_PEND0_W);
    pb.jmp("sub_copy_w8"); // tail-call shares `RA_L0`!
    pb.label("sco_p1");
    store_imm_abs(&mut pb, h4m::CH_PEND_CNT, 2);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::CH_PEND1_W);
    pb.jmp("sub_copy_w8");

    // --- `sub_ch_observe_tagged_ext5_slice`: `ARG0=dom`, `ARG1=base`, `ARG2=count` ---
    pb.label("sub_ch_observe_tagged_ext5_slice");
    load_a0_abs(&mut pb, h4m::ARG2);
    pb.emit(OP_M_REG_LIN, REG_A0, 4, 0); // 5 * count
    store_a0_abs(&mut pb, h4m::SUB_I2);
    store_imm_abs(&mut pb, h4m::B2_IS_FIRST, 1);
    store_imm_abs(&mut pb, h4m::B2_T_LO, 0);
    load_e_abs(&mut pb, h4m::ARG0);
    store_e_abs(&mut pb, h4m::B2_H_PREV);
    load_a0_abs(&mut pb, h4m::B2_NEXT_H);
    store_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_CH_STORE_A0, h4m::B2_NEXT_H, 0, 26);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0);
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    store_imm_abs(&mut pb, h4m::B2_W_CNT, 0);
    store_imm_abs(&mut pb, h4m::SUB_T1, 0);
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sote_e_loop");
    load_e_abs(&mut pb, h4m::ARG2);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "sote_fin");
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0); // E = [c0, c1, c2, c3, c4]
    load_a0_abs(&mut pb, h4m::SUB_T1); // `E` PRESERVED!
    pb.br_eq_a0(1, "sote_par1");

    // Parity 0 (`E = [c0..c4]`): flush-if-16 + (c0,c1), flush-if-16 + (c2,c3), flush-if-16 + save c4!
    for p_k in 0..2usize {
        let lbl_nf = format!("sp0_nf{p_k}");
        if p_k == 0 {
            load_a0_abs(&mut pb, h4m::B2_W_CNT);
        }
        pb.br_eq_a0_else(16, &format!("sp0_fl{p_k}"), &lbl_nf);
        pb.label(&format!("sp0_fl{p_k}"));
        emit_call(&mut pb, h4m::RA_L2, "sub_sote_flush_blk", next_cid());
        pb.label(&lbl_nf);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // a0 = c_{2k}, E[0] = c_{2k+1}!
        pb.emit(OP_CH_MOV_A1, 0, 0, 0);
        load_a0_abs(&mut pb, h4m::B2_PAIR_ID);
        pb.emit(OP_CH_PACK_VAL_PAIR, 0, 0, 0);
        store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // discard c_{2k+1}
        load_a0_abs(&mut pb, h4m::B2_W_CNT);
        pb.emit(OP_CH_STORE_A0, h4m::B2_W_CNT, 0, 2);
    }
    pb.br_eq_a0_else(16, "sp0_fl2", "sp0_nf2");
    pb.label("sp0_fl2");
    emit_call(&mut pb, h4m::RA_L2, "sub_sote_flush_blk", next_cid());
    pb.label("sp0_nf2");
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // a0 = c4
    store_a0_abs(&mut pb, h4m::B2_BYTE_ACC);
    store_imm_abs(&mut pb, h4m::SUB_T1, 1);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sote_e_loop");

    // Parity 1 (`E = [c0..c4]`, `B2_BYTE_ACC = prev_c4`, `B2_W_CNT <= 14`): (prev,c0), (c1,c2), (c3,c4)!
    pb.label("sote_par1");
    load_a0_abs(&mut pb, h4m::B2_BYTE_ACC);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    pb.emit(OP_CH_PACK_VAL_PAIR, 0, 0, 0); // packs (prev_c4, c0)!
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // discard c0 -> E = [c1, c2, c3, c4, ...]
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.emit(OP_CH_STORE_A0, h4m::B2_W_CNT, 0, 2);
    for p_k in 0..2usize {
        let lbl_nf = format!("sp1_nf{p_k}");
        pb.br_eq_a0_else(16, &format!("sp1_fl{p_k}"), &lbl_nf);
        pb.label(&format!("sp1_fl{p_k}"));
        emit_call(&mut pb, h4m::RA_L2, "sub_sote_flush_blk", next_cid());
        pb.label(&lbl_nf);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        pb.emit(OP_CH_MOV_A1, 0, 0, 0);
        load_a0_abs(&mut pb, h4m::B2_PAIR_ID);
        pb.emit(OP_CH_PACK_VAL_PAIR, 0, 0, 0);
        store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
        if p_k == 0 {
            pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        }
        load_a0_abs(&mut pb, h4m::B2_W_CNT);
        pb.emit(OP_CH_STORE_A0, h4m::B2_W_CNT, 0, 2);
    }
    store_imm_abs(&mut pb, h4m::SUB_T1, 0);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sote_e_loop");

    pb.label("sote_fin");
    load_a0_abs(&mut pb, h4m::SUB_T1);
    pb.br_eq_a0(0, "sote_pad_loop");
    load_a0_abs(&mut pb, h4m::B2_BYTE_ACC);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    load_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    pb.emit(OP_CH_PACK_VAL_PAIR, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.emit(OP_CH_STORE_A0, h4m::B2_W_CNT, 0, 2);
    pb.label("sote_pad_loop");
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.br_eq_a0(16, "sote_compress_fin");
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    load_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    pb.emit(OP_CH_PACK_VAL_PAIR, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    load_a0_abs(&mut pb, h4m::B2_W_CNT);
    pb.emit(OP_CH_STORE_A0, h4m::B2_W_CNT, 0, 2);
    pb.jmp("sote_pad_loop");
    pb.label("sote_compress_fin");
    load_a0_abs(&mut pb, h4m::SUB_I2);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0);
    store_a0_abs(&mut pb, h4m::SUB_T2);
    load_a0_abs(&mut pb, h4m::B2_IS_FIRST);
    pb.br_eq_a0(1, "sote_cf_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::SUB_T2), Err(h4m::B2_H_PREV), 1, 0, Some("sote_cf_done"));
    pb.label("sote_cf_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::SUB_T2), Err(h4m::B2_H_PREV), 1, 1, None);
    pb.label("sote_cf_done");
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    store_imm_abs(&mut pb, h4m::SUB_T2, h4m::TMP_DIG_W);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_unpack_w8_raw", next_cid());
    store_imm_abs(&mut pb, h4m::ARG0, h4m::TMP_DIG_W);
    pb.jmp("sub_ch_observe_w8");

    // --- `sub_ch_flush` (`RA_L0`) & `sub_ch_flush_raw` (`RA_L1`) ---
    pb.label("sub_ch_flush");
    emit_call(&mut pb, h4m::RA_L1, "sub_ch_flush_raw", next_cid());
    emit_ret(&mut pb, h4m::RA_L0);

    pb.label("sub_ch_flush_raw");
    load_a0_abs(&mut pb, h4m::CH_PEND_CNT);
    pb.br_eq_a0(0, "scf_ret");
    inc_mem_abs(&mut pb, h4m::CH_ROUND_ID);
    load_e_abs(&mut pb, h4m::CH_ROUND_ID);
    store_e_abs(&mut pb, h4m::B2_BLK_W);
    pb.set_a0(0);
    pb.label("scf_cp_st");
    pb.emit(OP_M_LOAD_E, h4m::CH_STATE_W, 1, 0);
    pb.emit(OP_M_STORE_E, h4m::B2_BLK_W + 1, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(8, "scf_cp_p0_s", "scf_cp_st");
    pb.label("scf_cp_p0_s");
    pb.set_a0(0);
    pb.label("scf_cp_p0");
    pb.emit(OP_M_LOAD_E, h4m::CH_PEND0_W, 1, 0);
    pb.emit(OP_M_STORE_E, h4m::B2_BLK_W + 9, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(7, "scf_b0_go", "scf_cp_p0");
    pb.label("scf_b0_go");
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_w16_blk", next_cid());
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Ok(128), Ok(DOM_WHIR_ABSORB as u64), 0, 1, None);
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::B2_H_PREV);

    load_e_abs(&mut pb, h4m::CH_PEND0_W + 7);
    store_e_abs(&mut pb, h4m::B2_BLK_W);
    emit_call(&mut pb, h4m::RA_L2, "zero_b2_from_9", next_cid());
    load_a0_abs(&mut pb, h4m::CH_PEND_CNT);
    pb.br_eq_a0(2, "scf_pend2");
    emit_call(&mut pb, h4m::RA_L2, "zero_b2_1_to_8", next_cid());
    store_imm_abs(&mut pb, h4m::SUB_T1, 136);
    pb.jmp("scf_b1_go");
    pb.label("scf_pend2");
    pb.set_a0(0);
    pb.label("scf_cp_p1");
    pb.emit(OP_M_LOAD_E, h4m::CH_PEND1_W, 1, 0);
    pb.emit(OP_M_STORE_E, h4m::B2_BLK_W + 1, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(8, "scf_t200", "scf_cp_p1");
    pb.label("scf_t200");
    store_imm_abs(&mut pb, h4m::SUB_T1, 200);
    pb.label("scf_b1_go");
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_w16_blk", next_cid());
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::SUB_T1), Err(h4m::B2_H_PREV), 1, 0, None);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    store_imm_abs(&mut pb, h4m::SUB_T2, h4m::CH_STATE_W);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_unpack_w8_raw", next_cid());
    store_imm_abs(&mut pb, h4m::CH_PEND_CNT, 0);
    store_imm_abs(&mut pb, h4m::CH_SQZ_CTR, 0);
    store_imm_abs(&mut pb, h4m::CH_OUT_POS, 4);
    store_imm_abs(&mut pb, h4m::CH_OUT_HALF, 1);
    pb.label("scf_ret");
    emit_ret(&mut pb, h4m::RA_L1);

    // --- `sub_ch_refill_raw` (`RA_L1`): refills `CH_OUT_W[0..4]` DIRECTLY from 4 `B2_READ_OUT` lanes! ---
    pb.label("sub_ch_refill_raw");
    load_e_abs(&mut pb, h4m::CH_ROUND_ID);
    store_e_abs(&mut pb, h4m::B2_BLK_W);
    pb.set_a0(0);
    pb.label("scr_cp_st");
    pb.emit(OP_M_LOAD_E, h4m::CH_STATE_W, 1, 0);
    pb.emit(OP_M_STORE_E, h4m::B2_BLK_W + 1, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(8, "scr_ctr", "scr_cp_st");
    pb.label("scr_ctr");
    load_e_abs(&mut pb, h4m::CH_SQZ_CTR);
    store_e_abs(&mut pb, h4m::B2_BLK_W + 9);
    emit_call(&mut pb, h4m::RA_L2, "zero_b2_from_10", next_cid());
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_pack_w16_blk", next_cid());
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Ok(80), Ok(DOM_WHIR_SQUEEZE as u64), 1, 1, None);
    pb.set_a0(0);
    pb.label("scr_out_loop");
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_CH_B2_READ_OUT, 0, 0, 0);
    pb.copy_reg_to_a0(REG_J);
    pb.emit(OP_M_STORE_E, h4m::CH_OUT_W, 1, 0);
    pb.add_a0(1);
    pb.br_eq_a0_else(4, "scr_out_done", "scr_out_loop");
    pb.label("scr_out_done");
    inc_mem_abs(&mut pb, h4m::CH_SQZ_CTR);
    store_imm_abs(&mut pb, h4m::CH_OUT_POS, 0);
    store_imm_abs(&mut pb, h4m::CH_OUT_HALF, 0);
    emit_ret(&mut pb, h4m::RA_L1);

    // --- `sub_ch_sample_u64_pair` (`RA_L0`): returns next `u64` with `E[0]=lo, E[1]=hi` in `RET0` ---
    pb.label("sub_ch_sample_u64_pair");
    load_a0_abs(&mut pb, h4m::CH_PEND_CNT);
    pb.br_eq_a0(0, "scsu_chk_pos");
    emit_call(&mut pb, h4m::RA_L1, "sub_ch_flush_raw", next_cid());
    pb.label("scsu_chk_pos");
    load_a0_abs(&mut pb, h4m::CH_OUT_POS);
    pb.br_eq_a0_else(4, "scsu_chk_half", "scsu_pop");
    pb.label("scsu_chk_half");
    load_a0_abs(&mut pb, h4m::CH_OUT_HALF);
    pb.br_eq_a0_else(1, "scsu_refill", "scsu_flip");
    pb.label("scsu_flip");
    store_imm_abs(&mut pb, h4m::CH_OUT_HALF, 1);
    store_imm_abs(&mut pb, h4m::CH_OUT_POS, 0);
    pb.jmp("scsu_pop");
    pb.label("scsu_refill");
    emit_call(&mut pb, h4m::RA_L1, "sub_ch_refill_raw", next_cid());
    pb.label("scsu_pop");
    load_a0_abs(&mut pb, h4m::CH_OUT_POS);
    pb.emit(OP_M_LOAD_E, h4m::CH_OUT_W, 1, 0);
    pb.emit(OP_CH_STORE_A0, h4m::CH_OUT_POS, 0, 1);
    load_a0_abs(&mut pb, h4m::CH_OUT_HALF);
    pb.br_eq_a0(0, "scsu_done");
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.label("scsu_done");
    store_e_abs(&mut pb, h4m::RET0);
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_ch_sample_ext5` (`RA_L0`): samples 5 canonical Goldilocks `Val`s -> `RET0` ---
    pb.label("sub_ch_sample_ext5");
    load_a0_abs(&mut pb, h4m::CH_PEND_CNT);
    pb.br_eq_a0(0, "scse_start");
    emit_call(&mut pb, h4m::RA_L1, "sub_ch_flush_raw", next_cid());
    pb.label("scse_start");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    store_e_abs(&mut pb, h4m::RET0);
    pb.label("scse_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(5, "scse_done");
    pb.label("scse_draw");
    load_a0_abs(&mut pb, h4m::CH_OUT_POS);
    pb.br_eq_a0_else(4, "scse_chk_half", "scse_pop");
    pb.label("scse_chk_half");
    load_a0_abs(&mut pb, h4m::CH_OUT_HALF);
    pb.br_eq_a0_else(1, "scse_refill", "scse_flip");
    pb.label("scse_flip");
    store_imm_abs(&mut pb, h4m::CH_OUT_HALF, 1);
    store_imm_abs(&mut pb, h4m::CH_OUT_POS, 0);
    pb.jmp("scse_pop");
    pb.label("scse_refill");
    emit_call(&mut pb, h4m::RA_L1, "sub_ch_refill_raw", next_cid());
    pb.label("scse_pop");
    load_a0_abs(&mut pb, h4m::CH_OUT_POS);
    pb.emit(OP_M_LOAD_E, h4m::CH_OUT_W, 1, 0);
    pb.emit(OP_CH_STORE_A0, h4m::CH_OUT_POS, 0, 1);
    load_a0_abs(&mut pb, h4m::CH_OUT_HALF);
    pb.br_eq_a0(0, "scse_ext_lo");
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.label("scse_ext_lo");
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // a0 = lo
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0); // a0 = hi
    store_a0_abs(&mut pb, h4m::SUB_T0);
    pb.br_eq_a0(0xFFFF_FFFF, "scse_chk_lo");
    pb.jmp("scse_accept");
    pb.label("scse_chk_lo");
    pb.copy_reg_to_a0(REG_A1);
    pb.br_eq_a0_else(0, "scse_accept", "scse_draw");
    pb.label("scse_accept");
    load_a0_abs(&mut pb, h4m::SUB_T0);
    pb.emit(OP_M_REG_LIN, REG_A0, (1u64 << 32) - 1, 0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    load_e_abs(&mut pb, h4m::RET0); // `a0` PRESERVED!
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_e_abs(&mut pb, h4m::RET0);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("scse_loop");
    pb.label("scse_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_whir_sumcheck_round` (`RA_L0` saved in `T7`, `ARG0 = deg ∈ {2,3,5}`) ---
    pb.label("sub_whir_sumcheck_round");
    load_e_abs(&mut pb, h4m::RA_L0);
    store_e_abs(&mut pb, h4m::T7);
    load_a0_abs(&mut pb, h4m::ARG0);
    store_a0_abs(&mut pb, h4m::T6);
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    load_e_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::B2_U32_BUF);
    store_e_abs(&mut pb, h4m::SC_COEFFS);
    load_e_abs(&mut pb, h4m::CLAIM);
    sub_mem_abs(&mut pb, h4m::SC_COEFFS);
    sub_mem_abs(&mut pb, h4m::SC_COEFFS);
    store_e_abs(&mut pb, h4m::SC_COEFFS + 1);
    store_imm_abs(&mut pb, h4m::T5, 1);
    pb.label("swsc_rd_loop");
    load_e_abs(&mut pb, h4m::T6);
    sub_mem_abs(&mut pb, h4m::T5);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "swsc_rd_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    store_indexed_from(&mut pb, h4m::B2_U32_BUF, h4m::T5, h4m::RET0);
    pb.emit(OP_M_STORE_E, h4m::SC_COEFFS + 1, 1, 0);
    load_e_abs(&mut pb, h4m::SC_COEFFS + 1);
    sub_mem_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::SC_COEFFS + 1);
    pb.emit(OP_CH_STORE_A0, h4m::T5, 0, 1);
    pb.jmp("swsc_rd_loop");
    pb.label("swsc_rd_done");
    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_SUMCHECK as u64);
    store_imm_abs(&mut pb, h4m::ARG1, h4m::B2_U32_BUF);
    load_a0_abs(&mut pb, h4m::T6);
    store_a0_abs(&mut pb, h4m::ARG2);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    load_y_abs(&mut pb, h4m::RET0);
    load_a0_abs(&mut pb, h4m::T6);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_e_abs(&mut pb, h4m::CONST_ZERO);
    pb.emit(OP_M_HORNER, h4m::SC_COEFFS, 0, 0);
    store_e_abs(&mut pb, h4m::CLAIM);
    emit_ret(&mut pb, h4m::T7);

    // --- `sub_eq_eval`: `ARG0=base_a`, `ARG1=base_b`, `ARG2=len` -> `RET0` ---
    pb.label("sub_eq_eval");
    load_e_abs(&mut pb, h4m::CONST_ONE);
    store_e_abs(&mut pb, h4m::RET0);
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("seq_loop");
    load_e_abs(&mut pb, h4m::ARG2);
    sub_mem_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_CH_GET_E0, 0, 0, 0);
    pb.br_eq_a0(0, "seq_done");
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    store_e_abs(&mut pb, h4m::SUB_T0);
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_CH_MOV_A1, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_REG_LIN, REG_A1, 1, 0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    store_e_abs(&mut pb, h4m::SUB_T1);
    mul_mem_abs(&mut pb, h4m::SUB_T0);
    store_e_abs(&mut pb, h4m::SUB_T2);
    add_mem_abs(&mut pb, h4m::SUB_T2);
    add_mem_abs(&mut pb, h4m::CONST_ONE);
    sub_mem_abs(&mut pb, h4m::SUB_T0);
    sub_mem_abs(&mut pb, h4m::SUB_T1);
    mul_mem_abs(&mut pb, h4m::RET0);
    store_e_abs(&mut pb, h4m::RET0);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("seq_loop");
    pb.label("seq_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_sample_and_read_ood` (`RA_L0` saved in `T7`) ---
    pb.label("sub_sample_and_read_ood");
    load_e_abs(&mut pb, h4m::RA_L0);
    store_e_abs(&mut pb, h4m::T7);
    store_imm_abs(&mut pb, h4m::T6, 0);
    pb.label("sood_p_loop");
    load_a0_abs(&mut pb, h4m::T6);
    pb.br_eq_a0(ood_n, "sood_p_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_sample_ext5", next_cid());
    store_indexed_from(&mut pb, h4m::OOD_PTS, h4m::T6, h4m::RET0);
    pb.emit(OP_CH_STORE_A0, h4m::T6, 0, 1);
    pb.jmp("sood_p_loop");
    pb.label("sood_p_done");
    store_imm_abs(&mut pb, h4m::T6, 0);
    pb.label("sood_v_loop");
    load_a0_abs(&mut pb, h4m::T6);
    pb.br_eq_a0(ood_n, "sood_v_done");
    emit_call(&mut pb, h4m::RA_L0, "sub_read_ext5", next_cid());
    store_indexed_from(&mut pb, h4m::OOD_VALS, h4m::T6, h4m::RET0);
    store_imm_abs(&mut pb, h4m::ARG0, DOM_WHIR_OOD as u64);
    pb.add_a0(h4m::OOD_VALS);
    store_a0_abs(&mut pb, h4m::ARG1);
    store_imm_abs(&mut pb, h4m::ARG2, 1);
    emit_call(&mut pb, h4m::RA_L0, "sub_ch_observe_tagged_ext5_slice", next_cid());
    inc_mem_abs(&mut pb, h4m::T6);
    pb.jmp("sood_v_loop");
    pb.label("sood_v_done");
    emit_ret(&mut pb, h4m::T7);

    // --- `sub_glue_ood_claims` (`ARG0 = fold_start`) ---
    pb.label("sub_glue_ood_claims");
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("sgo_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(ood_n, "sgo_done");
    store_indexed_from(&mut pb, h4m::GLUED_COEFF, h4m::GLUED_CNT, h4m::CR_POW);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_LOAD_E, h4m::OOD_PTS, 1, 0);
    store_indexed_e(&mut pb, h4m::GLUED_Y, h4m::GLUED_CNT);
    store_indexed_from(&mut pb, h4m::GLUED_START, h4m::GLUED_CNT, h4m::ARG0);
    pb.emit(OP_CH_STORE_A0, h4m::GLUED_CNT, 0, 1);
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.emit(OP_M_LOAD_E, h4m::OOD_VALS, 1, 0);
    mul_mem_abs(&mut pb, h4m::CR_POW);
    add_mem_abs(&mut pb, h4m::CLAIM);
    store_e_abs(&mut pb, h4m::CLAIM);
    load_e_abs(&mut pb, h4m::CR_POW);
    mul_mem_abs(&mut pb, h4m::COMB_RAND);
    store_e_abs(&mut pb, h4m::CR_POW);
    inc_mem_abs(&mut pb, h4m::SUB_I0);
    pb.jmp("sgo_loop");
    pb.label("sgo_done");
    emit_ret(&mut pb, h4m::RA_L0);

    // --- `sub_verify_merkle_dag`: 6.5-STEP SINGLE-ROOT PRUNED MERKLE DAG VERIFIER! ---
    pb.label("sub_verify_merkle_dag");
    load_e_abs(&mut pb, h4m::RA_L0);
    store_e_abs(&mut pb, h4m::T7);
    load_a0_abs(&mut pb, h4m::N_UNIQUE);
    pb.emit(OP_CH_MOV_IDX, 0, 0, 0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    load_y_abs(&mut pb, h4m::B2_NEXT_H);

    pb.label("mdag_loop");
    pb.emit(OP_CH_WIT_A0, 0, 0, 0);
    pb.br_eq_a0(1, "mdag_k1");
    pb.br_eq_a0(2, "mdag_k2");
    pb.br_eq_a0(0, "mdag_k0");
    pb.br_eq_a0_else(3, "mdag_root", "fail");

    pb.label("mdag_k1");
    pb.emit(OP_CH_MRK_MARK_NODE, h4m::NODES, 0, 0);
    pb.emit(OP_CH_MRK_MERGE_SIB0, 4, 0, 0);
    pb.emit(OP_CH_MRK_MERGE_SIB1, 4, 0, 0);
    pb.emit_goto(OP_M_STORE_E, h4m::NODES, 1, 0, "mdag_loop");

    pb.label("mdag_k2");
    pb.emit(OP_CH_MRK_MARK_NODE, h4m::NODES, 0, 0);
    pb.emit(OP_CH_MRK_MERGE_SIB0, 0, 0, 0);
    pb.emit(OP_CH_MRK_MERGE_SIB1, 0, 1, 0);
    pb.emit_goto(OP_M_STORE_E, h4m::NODES, 1, 0, "mdag_loop");

    pb.label("mdag_k0");
    pb.emit(OP_CH_MRK_MARK_NODE, h4m::NODES, 0, 0);
    store_e_abs(&mut pb, h4m::T0);
    pb.emit(OP_CH_MRK_MARK_NODE, h4m::NODES, 0, 0);
    store_e_abs(&mut pb, h4m::T1);
    sub_mem_abs(&mut pb, h4m::T0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.br_eq_a0_else(0, "mdag_k0_lvl_ok", "fail");
    pb.label("mdag_k0_lvl_ok");
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.br_eq_a0_else(1, "mdag_k0_idx_ok", "fail");
    pb.label("mdag_k0_idx_ok");
    load_e_abs(&mut pb, h4m::T0);
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::T2); // h_l (`E` preserved!)
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    store_a0_abs(&mut pb, h4m::T3); // lvl+1 (`E` preserved!)
    pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
    pb.emit_vals(
        OP_M_REG_LIN,
        Val::from_u64(REG_A0),
        Val::from_u64(INV_2_U64) - Val::ONE,
        Val::ZERO,
    );
    store_a0_abs(&mut pb, h4m::T4); // par_idx = idx_l * INV_2
    load_a0_abs(&mut pb, h4m::T1);
    store_a0_abs(&mut pb, h4m::T5); // h_r
    load_e_abs(&mut pb, h4m::T4);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    add_mem_abs(&mut pb, h4m::T3);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    add_mem_abs(&mut pb, h4m::T5);
    mul_mem_abs(&mut pb, h4m::CONST_EXT_X);
    add_mem_abs(&mut pb, h4m::T2); // [h_l, h_r, lvl+1, par_idx, 0]
    pb.emit(OP_CH_MRK_MERGE_INT, 0, 0, 0);
    pb.emit_goto(OP_M_STORE_E, h4m::NODES, 1, 0, "mdag_loop");

    pb.label("mdag_root");
    pb.copy_reg_to_a0(REG_J);
    pb.br_eq_a0_else(1, "mdag_act_ok", "fail");
    pb.label("mdag_act_ok");
    load_e_abs(&mut pb, h4m::CONST_ONE);
    pb.set_a0(0);
    pb.emit(OP_CH_MOV_J, 0, 0, 0);
    pb.emit(OP_M_HORNER, h4m::CONST_ZERO, 0, 0);
    store_e_abs(&mut pb, h4m::B2_NEXT_H);
    pb.emit(OP_CH_MRK_MARK_NODE, h4m::NODES, 0, 0);
    pb.br_eq_a0_else(0, "mdag_idx0_ok", "fail");
    pb.label("mdag_idx0_ok");
    store_e_abs(&mut pb, h4m::T0);
    pb.copy_reg_to_a0(REG_A1);
    pb.emit(OP_CH_SET_E0, 0, 0, 0);
    sub_mem_abs(&mut pb, h4m::R_CUR_LL);
    sub_mem_abs(&mut pb, h4m::CONST_ONE);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    load_a0_abs(&mut pb, h4m::T0);
    store_a0_abs(&mut pb, h4m::SUB_T1);
    store_imm_abs(&mut pb, h4m::SUB_T2, h4m::TMP_DIG_W);
    emit_call(&mut pb, h4m::RA_L2, "sub_b2_unpack_w8_raw", next_cid());
    store_imm_abs(&mut pb, h4m::SUB_I0, 0);
    pb.label("mdag_eq_loop");
    load_a0_abs(&mut pb, h4m::SUB_I0);
    pb.br_eq_a0(8, "mdag_eq_done");
    pb.emit(OP_M_LOAD_E, h4m::TMP_DIG_W, 1, 0);
    pb.emit_vals(OP_M_LIN_MEM, Val::from_u64(h4m::CUR_ROOT_W), Val::ONE, -Val::ONE);
    pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
    pb.emit(OP_CH_STORE_A0, h4m::SUB_I0, 0, 1);
    pb.jmp("mdag_eq_loop");
    pb.label("mdag_eq_done");
    emit_ret(&mut pb, h4m::T7);

    // --- Tail-shared unrolled `B2_BLK_W` zeroers (`RA_L2`, 1 step/word!) ---
    pb.label("zero_b2_from_1");
    for k_z in 1..16u64 {
        if k_z == 9 {
            pb.label("zero_b2_from_9");
        } else if k_z == 10 {
            pb.label("zero_b2_from_10");
        }
        store_imm_abs(&mut pb, h4m::B2_BLK_W + k_z, 0);
    }
    emit_ret(&mut pb, h4m::RA_L2);

    pb.label("zero_b2_0_to_8");
    store_imm_abs(&mut pb, h4m::B2_BLK_W, 0);
    pb.label("zero_b2_1_to_8");
    for k_z in 1..9u64 {
        store_imm_abs(&mut pb, h4m::B2_BLK_W + k_z, 0);
    }
    emit_ret(&mut pb, h4m::RA_L2);

    // --- `sub_sote_flush_blk` (`RA_L2`): compresses full 16-Val `sote` block while preserving `E`! ---
    pb.label("sub_sote_flush_blk");
    store_e_abs(&mut pb, h4m::SUB_T0);
    load_a0_abs(&mut pb, h4m::B2_T_LO);
    pb.emit(OP_CH_STORE_A0, h4m::B2_T_LO, 0, 128);
    load_a0_abs(&mut pb, h4m::B2_IS_FIRST);
    pb.br_eq_a0(1, "sote_fl_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::B2_T_LO), Err(h4m::B2_H_PREV), 0, 0, Some("sote_fl_next"));
    pb.label("sote_fl_first");
    emit_b2_call(&mut pb, h4m::B2_H_CUR, Err(h4m::B2_T_LO), Err(h4m::B2_H_PREV), 0, 1, None);
    pb.label("sote_fl_next");
    load_e_abs(&mut pb, h4m::B2_H_CUR);
    store_e_abs(&mut pb, h4m::B2_H_PREV);
    store_imm_abs(&mut pb, h4m::B2_IS_FIRST, 0);
    store_imm_abs(&mut pb, h4m::B2_W_CNT, 0);
    load_a0_abs(&mut pb, h4m::B2_NEXT_H);
    store_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_CH_STORE_A0, h4m::B2_NEXT_H, 0, 26);
    load_a0_abs(&mut pb, h4m::B2_H_CUR);
    pb.emit(OP_M_REG_LIN, REG_A0, 7, 0);
    store_a0_abs(&mut pb, h4m::B2_PAIR_ID);
    load_e_abs(&mut pb, h4m::SUB_T0);
    emit_ret(&mut pb, h4m::RA_L2);

    // --- `sub_fold_butterfly` (`RA_L0`): `Y = alpha`, `ARG0 = v0`, `ARG1 = out`, `ARG2 = tw_addr` ---
    pb.label("sub_fold_butterfly");
    load_a0_abs(&mut pb, h4m::ARG2);
    load_e_abs(&mut pb, h4m::X_CUR);
    pb.emit(OP_M_MUL_MEM, 0, 1, 0);
    store_e_abs(&mut pb, h4m::T2);
    pb.emit(OP_MRK_INV, h4m::T2, 0, 0);
    store_e_abs(&mut pb, h4m::T3);
    load_a0_abs(&mut pb, h4m::ARG0);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    pb.emit(OP_M_LIN_MEM, 1, 1, 1);
    mul_mem_abs(&mut pb, h4m::CONST_INV2);
    store_e_abs(&mut pb, h4m::T4);
    pb.emit(OP_M_LOAD_E, 0, 1, 0);
    pb.emit_vals(OP_M_LIN_MEM, Val::ONE, Val::ONE, -Val::ONE);
    mul_mem_abs(&mut pb, h4m::T3);
    store_e_abs(&mut pb, h4m::T5);
    pb.set_a0(0);
    load_e_abs(&mut pb, h4m::T4);
    pb.emit(OP_M_FOLD_PAIR, h4m::T5, 0, 0);
    load_a0_abs(&mut pb, h4m::ARG1);
    pb.emit(OP_M_STORE_E, 0, 1, 0);
    emit_ret(&mut pb, h4m::RA_L0);

    let labels = pb.labels_snapshot();
    let phase_table = pb.finish();
    CompiledHop4WhirVer {
        dag,
        phase_table,
        mem_size,
        labels,
        n_startup_consts: startup_consts.len(),
    }
}

/// Backwards-compatible builder wrapper for direct `Hop 3 (CoreChipAir v2) -> Hop 4 (WhirVerAir)`.
pub fn build_prog_verify_whir(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
) -> CompiledHop4WhirVer {
    build_hop4_whir_ver(hop3_params, &Hop4InnerSpec::CoreChipHop3(hop3_rom.clone()))
}

/* ============================================================================
 * 5. Witness Tape Encoder (`(wit_scalars, wit_sibs)`) for `WhirVerFsm`
 * ============================================================================ */

fn push_digest16_scalars(out: &mut Vec<Val>, d: &Digest64) {
    for &w in d {
        out.push(Val::from_u64(w & 0xFFFF_FFFF));
        out.push(Val::from_u64(w >> 32));
    }
}

fn push_ext5_scalars(out: &mut Vec<Val>, x: Ext5) {
    let coeffs = p3_field::BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x);
    out.extend_from_slice(coeffs);
}

fn push_sib_chunks(out: &mut Vec<[u32; 8]>, d: &Digest64) {
    let mut lo = [0u32; 8];
    let mut hi = [0u32; 8];
    for k in 0..4usize {
        lo[2 * k] = d[k] as u32;
        lo[2 * k + 1] = (d[k] >> 32) as u32;
        hi[2 * k] = d[4 + k] as u32;
        hi[2 * k + 1] = (d[4 + k] >> 32) as u32;
    }
    out.push(lo);
    out.push(hi);
}

/// Parses an inner transparent `F9 04` proof (`Hop 3` OR `Hop 4a`) and produces the exact
/// `(wit_scalars, wit_sibs)` tapes consumed by [`build_hop4_whir_ver`]!
pub fn encode_hop4_whir_ver_witness_tapes(
    inner_params: &WhirParams,
    inner_spec: &Hop4InnerSpec,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    inner_proof: &[u8],
) -> Result<(Vec<Val>, Vec<[u32; 8]>), WireError> {
    inner_params.validate()?;
    let (air_section, whir_body) = unpack_hop4_envelope(inner_proof, HEADER_TRANSPARENT)?;
    let mut wit_s: Vec<Val> = Vec::new();
    let mut wit_sibs: Vec<[u32; 8]> = Vec::new();

    // --- 1. Replay `air_section` ---
    let m_in = inner_params.log_n;
    let m_hi = m_in - 2;
    let inner_pub_io = match inner_spec {
        Hop4InnerSpec::CoreChipHop3(_) => {
            let mut b = Vec::with_capacity(144);
            b.extend_from_slice(HOP3_PUB_IO_DOMAIN);
            b.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
            b.extend_from_slice(&digest64_to_bytes(claim_digest_64));
            b
        }
        Hop4InnerSpec::WhirVerHop4a { hop3_params, .. } => {
            let hop3_vk = compute_hop3_vk_digest64(hop3_params, inner_vk_digest_64);
            Hop4WhirVerAir::encode_pub_io_bytes(inner_vk_digest_64, claim_digest_64, &hop3_vk)
        }
    };
    let air_init_seed = crate::hop4_air::build_air_init_seed(
        HEADER_TRANSPARENT,
        inner_params,
        0,
        &inner_pub_io,
    );
    let mut ch = WhirChallenger::new(&air_init_seed);
    let mut reader = ProofReader::new(&air_section, HEADER_TRANSPARENT)?;

    let root0 = reader.read_digest64()?;
    push_digest16_scalars(&mut wit_s, &root0);
    ch.observe_digest64(&root0);

    let _alpha_lu = ch.sample_ext5();
    let _beta_bus = ch.sample_ext5();

    let v_den_0 = reader.read_ext5()?;
    if v_den_0 == Ext5::ZERO {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    push_ext5_scalars(&mut wit_s, v_den_0);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den_0);
    let gkr_sched = gkr_layer_schedule(m_in + 2);
    for &(l, step) in &gkr_sched {
        let _lam = ch.sample_ext5();
        let deg = if step == 2 { 5usize } else { 3usize };
        let arity = 1usize << step;
        for _ in 0..l {
            let coeffs = reader.read_ext5_vec(deg)?;
            for &c in &coeffs {
                push_ext5_scalars(&mut wit_s, c);
            }
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &coeffs);
            let _a = ch.sample_ext5();
        }
        let children = reader.read_ext5_vec(2 * arity)?;
        for &c in &children {
            push_ext5_scalars(&mut wit_s, c);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &children);
        for _ in 0..step {
            let _b = ch.sample_ext5();
        }
    }

    let _tau_hi = ch.sample_ext5_vec(m_hi);
    let _zeta = ch.sample_ext5();
    let _lam_num = ch.sample_ext5();
    let _lam_den = ch.sample_ext5();
    for _ in 0..m_hi {
        let coeffs = reader.read_ext5_vec(5)?;
        for &c in &coeffs {
            push_ext5_scalars(&mut wit_s, c);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &coeffs);
        let _a = ch.sample_ext5();
    }
    let flat120 = reader.read_ext5_vec(AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS)?;
    for &v in &flat120 {
        push_ext5_scalars(&mut wit_s, v);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat120);

    for _ in 0..7 {
        let _ = ch.sample_ext5();
    }
    let mut z_whir = Vec::with_capacity(m_in);
    for _ in 0..m_in {
        let coeffs = reader.read_ext5_vec(2)?;
        for &c in &coeffs {
            push_ext5_scalars(&mut wit_s, c);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &coeffs);
        z_whir.push(ch.sample_ext5());
    }
    let targets = reader.read_ext5_vec(AIR_NUM_COLS)?;
    for &t in &targets {
        push_ext5_scalars(&mut wit_s, t);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &targets);
    reader.finish()?;

    // --- 2. Replay `whir_body` ---
    let whir_seed = build_whir_multi_init_seed(
        HEADER_TRANSPARENT,
        &inner_params.init_seed_scalars(0),
        &inner_params.queries,
        &z_whir,
        &targets,
    );
    let mut wch = WhirChallenger::new(&whir_seed);
    let mut wr = ProofReader::new(&whir_body, HEADER_TRANSPARENT)?;
    let whir_root0 = wr.read_digest64()?;
    if whir_root0 != root0 {
        return Err(WireError::MerkleMismatch);
    }
    wch.observe_digest64(&whir_root0);
    let _batch_gamma = wch.sample_ext5();
    let _ood0_pts = wch.sample_ext5_vec(inner_params.ood_samples);
    let ood0_vals = wr.read_ext5_vec(inner_params.ood_samples)?;
    for &yv in &ood0_vals {
        push_ext5_scalars(&mut wit_s, yv);
        wch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let _comb_rand = wch.sample_ext5();

    let k = inner_params.folding_factor;
    let lane_len = 1usize << k;
    let num_rounds = inner_params.num_rounds();
    let mut cur_root = whir_root0;

    for r in 0..num_rounds {
        let log_leaves = inner_params.log_leaves_at_round(r);
        let is_final = r + 1 == num_rounds;

        for _ in 0..k {
            let c0 = wr.read_ext5()?;
            let c2 = wr.read_ext5()?;
            push_ext5_scalars(&mut wit_s, c0);
            push_ext5_scalars(&mut wit_s, c2);
            crate::sumcheck::observe_sumcheck_quad(&mut wch, c0, c2);
            let _a = wch.sample_ext5();
        }

        let next_root = if !is_final {
            let nr = wr.read_digest64()?;
            push_digest16_scalars(&mut wit_s, &nr);
            wch.observe_digest64(&nr);
            let _opts = wch.sample_ext5_vec(inner_params.ood_samples);
            let ovals = wr.read_ext5_vec(inner_params.ood_samples)?;
            for &yv in &ovals {
                push_ext5_scalars(&mut wit_s, yv);
                wch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some(nr)
        } else {
            let res_len = 1usize << inner_params.final_log_len;
            let res = wr.read_ext5_vec(res_len)?;
            for &v in &res {
                push_ext5_scalars(&mut wit_s, v);
            }
            wch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &res);
            None
        };

        if inner_params.query_pow_bits > 0 {
            let nonce = wr.read_val()?;
            wit_s.push(nonce);
            wch.check_pow(inner_params.query_pow_bits, nonce)?;
        }

        let mut queries = Vec::with_capacity(inner_params.queries[r]);
        let mask = (1u64 << log_leaves) - 1;
        for _ in 0..inner_params.queries[r] {
            let w = wch.sample_u64();
            let lo32 = w & 0xFFFF_FFFF;
            let rem = lo32 >> log_leaves;
            wit_s.push(Val::from_u64(rem));
            queries.push((lo32 & mask) as usize);
        }

        let payload_len = if r == 0 {
            AIR_NUM_COLS * lane_len * 8
        } else {
            lane_len * 40
        };
        let trace = verify_pruned_opening_traced(
            &mut wr,
            &cur_root,
            log_leaves,
            &queries,
            payload_len,
            false,
        )?;

        let n_unique = trace.unique_leaves.len();
        wit_s.push(Val::from_u64(n_unique as u64));
        let mut slot_of_pos: BTreeMap<(usize, usize), usize> = BTreeMap::new();
        for (u, (pos, payload, _dig)) in trace.unique_leaves.iter().enumerate() {
            slot_of_pos.insert((0, *pos), u);
            wit_s.push(Val::from_u64(*pos as u64));
            if r == 0 {
                for chunk in payload.as_chunks::<8>().0 {
                    let v = val_from_le_bytes(chunk)?;
                    wit_s.push(v);
                }
            } else {
                for chunk in payload.as_chunks::<40>().0 {
                    let e = ext5_from_le_bytes(chunk)?;
                    push_ext5_scalars(&mut wit_s, e);
                }
            }
        }

        for (next_node_slot, m) in (n_unique..).zip(trace.merges.iter()) {
            if m.left_computed && m.right_computed {
                let sa = slot_of_pos[&(m.level, m.left_idx)];
                let sb = slot_of_pos[&(m.level, m.right_idx)];
                wit_s.push(Val::ZERO);
                wit_s.push(Val::from_u64(sa as u64));
                wit_s.push(Val::from_u64(sb as u64));
            } else if m.left_computed {
                let sa = slot_of_pos[&(m.level, m.left_idx)];
                wit_s.push(Val::ONE);
                wit_s.push(Val::from_u64(sa as u64));
                push_sib_chunks(&mut wit_sibs, &m.right_digest);
            } else {
                let sa = slot_of_pos[&(m.level, m.right_idx)];
                wit_s.push(Val::from_u64(2));
                wit_s.push(Val::from_u64(sa as u64));
                push_sib_chunks(&mut wit_sibs, &m.left_digest);
            }
            slot_of_pos.insert((m.level + 1, m.parent_idx), next_node_slot);
        }
        wit_s.push(Val::from_u64(3));
        let root_slot = slot_of_pos[&(log_leaves, 0)];
        wit_s.push(Val::from_u64(root_slot as u64));

        for &q_idx in &queries {
            let slot_id = slot_of_pos[&(0, q_idx)];
            wit_s.push(Val::from_u64(slot_id as u64));
        }

        if let Some(nr) = next_root {
            let _shift_rand = wch.sample_ext5();
            cur_root = nr;
        }
    }

    for _ in 0..inner_params.final_log_len {
        let c0 = wr.read_ext5()?;
        let c2 = wr.read_ext5()?;
        push_ext5_scalars(&mut wit_s, c0);
        push_ext5_scalars(&mut wit_s, c2);
        crate::sumcheck::observe_sumcheck_quad(&mut wch, c0, c2);
        let _a = wch.sample_ext5();
    }
    wr.finish()?;

    Ok((wit_s, wit_sibs))
}

/// Backwards-compatible wrapper encoding witness tapes for direct `Hop 3 -> Hop 4`.
pub fn encode_hop4_witness_tapes(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
) -> Result<(Vec<Val>, Vec<[u32; 8]>), WireError> {
    encode_hop4_whir_ver_witness_tapes(
        hop3_params,
        &Hop4InnerSpec::CoreChipHop3(hop3_rom.clone()),
        inner_vk_digest_64,
        claim_digest_64,
        hop3_proof,
    )
}

/* ============================================================================
 * 6. `Hop4WhirVerAir` (`AirSpec` backed by `WhirVerAir`) & Bound Envelopes
 * ============================================================================ */

/// Unforgeable zero-ROM `Hop 4` / `Hop 4a` / `Hop 4b` `verifyTransparentMulti` AIR (`WhirVerAir`).
#[derive(Clone, Debug)]
pub struct Hop4WhirVerAir {
    pub inner_params: WhirParams,
    pub inner_spec: Hop4InnerSpec,
    pub compiled: CompiledHop4WhirVer,
    pub inner_vk_digest_64: Digest64,
    pub claim_digest_64: Digest64,
    pub hop3_vk_digest_64: Digest64,
    pub hop4a_vk_digest_64: Option<Digest64>,
    pub air: WhirVerAir,
}

impl Hop4WhirVerAir {
    /// Direct `Hop 3 (CoreChipAir v2)` -> `Hop 4 (WhirVerAir)` (`via_m24_bridge = false`).
    pub fn new(
        hop3_params: WhirParams,
        hop3_rom: Hop3RomSpec,
        inner_vk_digest_64: Digest64,
        claim_digest_64: Digest64,
    ) -> Self {
        Self::new_with_spec(
            hop3_params,
            Hop4InnerSpec::CoreChipHop3(hop3_rom),
            inner_vk_digest_64,
            claim_digest_64,
        )
    }

    /// General constructor supporting BOTH direct (`CoreChipHop3`) and bridged (`WhirVerHop4a`).
    pub fn new_with_spec(
        inner_params: WhirParams,
        inner_spec: Hop4InnerSpec,
        inner_vk_digest_64: Digest64,
        claim_digest_64: Digest64,
    ) -> Self {
        let (hop3_vk_digest_64, hop4a_vk_digest_64) = match &inner_spec {
            Hop4InnerSpec::CoreChipHop3(_) => (
                compute_hop3_vk_digest64(&inner_params, &inner_vk_digest_64),
                None,
            ),
            Hop4InnerSpec::WhirVerHop4a { hop3_params, .. } => {
                let h3vk = compute_hop3_vk_digest64(hop3_params, &inner_vk_digest_64);
                let h4avk = compute_hop4a_vk_digest64(&inner_params, &inner_vk_digest_64, &h3vk);
                (h3vk, Some(h4avk))
            }
        };
        let compiled = build_hop4_whir_ver(&inner_params, &inner_spec);
        let pub_io = Self::encode_pub_io_bytes_opt(
            &inner_vk_digest_64,
            &claim_digest_64,
            &hop3_vk_digest_64,
            hop4a_vk_digest_64.as_ref(),
        );
        let mut pub_tuples = Vec::with_capacity(28);
        pub_tuples.extend(digest64_to_pub_io_tuples(0, &inner_vk_digest_64));
        pub_tuples.extend(digest64_to_pub_io_tuples(4, &claim_digest_64));
        pub_tuples.extend(digest64_to_pub_io_tuples(8, &hop3_vk_digest_64));
        if let Some(h4avk) = &hop4a_vk_digest_64 {
            pub_tuples.extend(digest64_to_pub_io_tuples(12, h4avk));
        }
        pub_tuples.extend(whir_ver_boundary_tuples(
            &compiled.dag.digest_64,
            compiled.dag.entries.len(),
            compiled.mem_size,
        ));
        let air = WhirVerAir::new(pub_io, pub_tuples, compiled.phase_table.clone());
        Self {
            inner_params,
            inner_spec,
            compiled,
            inner_vk_digest_64,
            claim_digest_64,
            hop3_vk_digest_64,
            hop4a_vk_digest_64,
            air,
        }
    }

    /// Canonical `208 B` direct `Hop 4` public input bytes
    /// (`b"ix/whir/hop4/v2\0" || innerVkDigest64 || claimDigest64 || hop3VkDigest64`).
    pub fn encode_pub_io_bytes(
        inner_vk_digest_64: &Digest64,
        claim_digest_64: &Digest64,
        hop3_vk_digest_64: &Digest64,
    ) -> Vec<u8> {
        Self::encode_pub_io_bytes_opt(inner_vk_digest_64, claim_digest_64, hop3_vk_digest_64, None)
    }

    /// Canonical `208 B` (direct) or `272 B` (bridged `Hop 4b`) public input bytes.
    pub fn encode_pub_io_bytes_opt(
        inner_vk_digest_64: &Digest64,
        claim_digest_64: &Digest64,
        hop3_vk_digest_64: &Digest64,
        hop4a_vk_digest_64: Option<&Digest64>,
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(if hop4a_vk_digest_64.is_some() { 272 } else { 208 });
        out.extend_from_slice(HOP4_PUB_IO_DOMAIN);
        out.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_bytes(claim_digest_64));
        out.extend_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
        if let Some(h4avk) = hop4a_vk_digest_64 {
            out.extend_from_slice(&digest64_to_bytes(h4avk));
        }
        out
    }

    /// Builds the `pub_io` map for [`run_whir_ver_fsm`].
    pub fn pub_io_map(&self) -> BTreeMap<u64, [u32; 4]> {
        let mut map = BTreeMap::new();
        let mut insert_dig = |base: u64, dig: &Digest64| {
            for k in 0..4u64 {
                let w0 = dig[2 * k as usize];
                let w1 = dig[2 * k as usize + 1];
                map.insert(
                    base + k,
                    [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32],
                );
            }
        };
        insert_dig(0, &self.inner_vk_digest_64);
        insert_dig(4, &self.claim_digest_64);
        insert_dig(8, &self.hop3_vk_digest_64);
        if let Some(h4avk) = &self.hop4a_vk_digest_64 {
            insert_dig(12, h4avk);
        }
        map
    }

    /// Executes 100% of `WhirVerFsm` over `inner_proof` and returns the trace.
    pub fn execute_fsm(
        &self,
        inner_proof: &[u8],
        max_steps: usize,
    ) -> Result<crate::whir_ver_air::WhirVerFsmTrace, WireError> {
        let (wit_s, wit_sibs) = encode_hop4_whir_ver_witness_tapes(
            &self.inner_params,
            &self.inner_spec,
            &self.inner_vk_digest_64,
            &self.claim_digest_64,
            inner_proof,
        )?;
        let pub_io = self.pub_io_map();
        let trace = run_whir_ver_fsm(
            &self.compiled.phase_table,
            &self.compiled.dag,
            &pub_io,
            &wit_s,
            &wit_sibs,
            self.compiled.mem_size,
            max_steps,
        )
        .map_err(|_msg| {
            #[cfg(test)]
            {
                let mut extra = String::new();
                if let Some(rest) = _msg.split("st=").nth(1)
                    && let Some(num_str) = rest.split([',', ')', ' ']).next()
                    && let Ok(st_v) = num_str.parse::<u16>()
                {
                    extra.push_str(&format!(" label={:?}", self.compiled.nearest_label(st_v)));
                }
                eprintln!("[WhirVerFsm ERR] {_msg}{extra}");
            }
            WireError::Hop4ConstraintMismatch
        })?;
        if trace.wit_scalars_consumed != wit_s.len() || trace.wit_sibs_consumed != wit_sibs.len() {
            return Err(WireError::Hop4ConstraintMismatch);
        }
        Ok(trace)
    }

    /// Executes **100% of `WhirVerAir`** over `inner_proof` and compiles `C = 20` columns of
    /// length `2^hop4_log_n`. Rejects any invalid/tampered/skipped `inner_proof` fail-closed!
    pub fn build_witness_trace(
        &self,
        inner_proof: &[u8],
        hop4_log_n: usize,
    ) -> Result<Vec<Vec<Val>>, WireError> {
        let max_steps = (1usize << (hop4_log_n - 2)).min((1usize << 24) - 2);
        let trace = self.execute_fsm(inner_proof, max_steps)?;
        let needed = estimate_whir_ver_macro_rows(&self.compiled.dag, &trace);
        let avail = (1usize << (hop4_log_n - 2)) - XOR_LUT_MACRO_ROWS;
        if needed > avail {
            return Err(WireError::InvalidParams(
                "Hop 4 WhirVerAir trace exceeds 2^hop4_log_n compute macro-row capacity",
            ));
        }
        Ok(compile_whir_ver_trace_to_air(
            &self.compiled.dag,
            &trace,
            hop4_log_n,
        ))
    }
}

impl AirSpec for Hop4WhirVerAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        self.air.pub_io_bytes()
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        self.air.pub_io_bus_tuples()
    }

    fn eval_air_constraints(
        &self,
        z_hi: &[Ext5],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        self.air.eval_air_constraints(z_hi, w_cur, w_shift, zeta)
    }

    fn eval_logup_leaves_folded(
        &self,
        z_hi: &[Ext5],
        r_slot: &[Ext5; 4],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> (Ext5, Ext5) {
        self.air
            .eval_logup_leaves_folded(z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus)
    }

    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m_hi: usize,
        w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Val; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
        self.air
            .eval_macro_row_16_leaves_base(g, m_hi, w_cur, w_shift, alpha_lu, beta_bus)
    }
}

/* ============================================================================
 * 7. Bound `WhirEnvelopeHeaderV2` (`141 B`, `< 512,000 B`) Presets, Prover & Verifier
 * ============================================================================ */

/// Resolves canonical Path I `#1274`/`#1276` production `Hop 3` `WhirParams` for a `Hop3Tier`.
pub fn hop3_params_for_tier(tier: Hop3Tier) -> WhirParams {
    match tier {
        Hop3Tier::Shard1 => WhirParams::hop3_v7_j_1sh_b8(32),
        Hop3Tier::Shards5 => WhirParams::hop3_v7_j_5sh(28),
        Hop3Tier::Shards8 => WhirParams::hop3_v7_j_8sh(28),
    }
}

/// Resolves canonical production `Hop 4` `m = 22` `WhirParams` for `(is_zk, preset)`.
pub fn hop4_params_for_preset(is_zk: bool, preset: WhirEnvelopePreset) -> WhirParams {
    match (is_zk, preset) {
        (true, WhirEnvelopePreset::V7J) => WhirParams::hop4_v7_j_zk(32),
        (true, WhirEnvelopePreset::Cdhz25) => WhirParams::hop4_cdhz25_zk(34),
        (false, WhirEnvelopePreset::V7J) => WhirParams::hop4_v7_j_transparent(28),
        (false, WhirEnvelopePreset::Cdhz25) => WhirParams::hop4_cdhz25_transparent(28),
    }
}

/// Resolves canonical Path I `#1276` `Hop 4a` `m = 24` transparent bridge `WhirParams`.
pub fn hop4a_m24_params_for_preset(preset: WhirEnvelopePreset) -> WhirParams {
    match preset {
        WhirEnvelopePreset::V7J => WhirParams::hop4_v7_j_m24_transparent(32),
        WhirEnvelopePreset::Cdhz25 => WhirParams::hop4_cdhz25_m24_transparent(32),
    }
}

/// Proves a bound `Hop 4` transparent `F9 04` envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4Proof`,
/// strictly `< 512,000 B`) verifying `hop3_proof`.
#[allow(clippy::too_many_arguments)]
pub fn prove_hop4_bound_transparent(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
    hop4_params: &WhirParams,
    preset: WhirEnvelopePreset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
    backend: WhirBackend,
    panel_cols: Option<usize>,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats), WireError> {
    hop4_params.validate()?;
    let air = Hop4WhirVerAir::new(
        hop3_params.clone(),
        hop3_rom.clone(),
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let cols = air.build_witness_trace(hop3_proof, hop4_params.log_n)?;
    let (inner_proof, root0, mut stats) =
        prove_air_transparent(&air, hop4_params, &cols, backend, panel_cols);
    let hdr = WhirEnvelopeHeaderV2::new(
        false,
        preset,
        hop4_params.log_n as u16,
        hop4_params.query_pow_bits as u8,
        hop4_params.num_cols as u8,
        true,
        hop3_tier,
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let mut envelope = Vec::with_capacity(WHIR_ENVELOPE_HEADER_LEN + inner_proof.len());
    envelope.extend_from_slice(&hdr.encode(false)?);
    envelope.extend_from_slice(&inner_proof);
    if envelope.len() >= WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES {
        return Err(WireError::EnvelopeOversized {
            size: envelope.len(),
            cap: WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES,
        });
    }
    stats.total_bytes = envelope.len();
    Ok((envelope, root0, stats))
}

/// Proves a bound direct `Hop 4` hiding `F9 05` ZK envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4Proof`,
/// strictly `< 560,000 B` under Option A `#1295`) verifying `hop3_proof`, with optional deterministic `zk_seed` (P2-1!).
#[allow(clippy::too_many_arguments)]
pub fn prove_hop4_bound_zk_seeded(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
    hop4_params: &WhirParams,
    preset: WhirEnvelopePreset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
    backend: WhirBackend,
    panel_cols: Option<usize>,
    zk_seed: Option<&[u8; 32]>,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats), WireError> {
    let air = Hop4WhirVerAir::new(
        hop3_params.clone(),
        hop3_rom.clone(),
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let cols = air.build_witness_trace(hop3_proof, hop4_params.log_n)?;
    let (inner_proof, root0, mut stats) =
        prove_air_zk_seeded(&air, hop4_params, &cols, backend, panel_cols, zk_seed);
    let hdr = WhirEnvelopeHeaderV2::new(
        true,
        preset,
        hop4_params.log_n as u16,
        hop4_params.query_pow_bits as u8,
        hop4_params.num_cols as u8,
        true,
        hop3_tier,
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let mut envelope = Vec::with_capacity(WHIR_ENVELOPE_HEADER_LEN + inner_proof.len());
    envelope.extend_from_slice(&hdr.encode(false)?);
    envelope.extend_from_slice(&inner_proof);
    if envelope.len() >= WHIR_MAX_ENVELOPE_BYTES {
        return Err(WireError::EnvelopeOversized {
            size: envelope.len(),
            cap: WHIR_MAX_ENVELOPE_BYTES,
        });
    }
    stats.total_bytes = envelope.len();
    Ok((envelope, root0, stats))
}

/// Proves a Path I + Option A bridged **`Hop 3` -> `Hop 4a` (transparent) -> `Hop 4b` (`F9 05` ZK, `flags` bit 3
/// `via_m24_bridge = true`)** `< 560,000 B` bound envelope for multi-shard `S <= 8` proofs!
#[allow(clippy::too_many_arguments)]
pub fn prove_hop4_bridged_zk_seeded(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
    hop4a_params: &WhirParams,
    hop4b_params: &WhirParams,
    preset: WhirEnvelopePreset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
    backend: WhirBackend,
    panel_cols: Option<usize>,
    zk_seed: Option<&[u8; 32]>,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats, Vec<u8>), WireError> {
    hop4a_params.validate()?;
    hop4b_params.validate()?;
    let air_4a = Hop4WhirVerAir::new(
        hop3_params.clone(),
        hop3_rom.clone(),
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let cols_4a = air_4a.build_witness_trace(hop3_proof, hop4a_params.log_n)?;
    let (hop4a_proof, _root_4a, _stats_4a) =
        prove_air_transparent(&air_4a, hop4a_params, &cols_4a, backend, panel_cols);
    drop(cols_4a);
    #[cfg(test)]
    verify_air_transparent(&air_4a, hop4a_params, &hop4a_proof)
        .expect("Hop 4a proof must verify before Hop 4b");

    let inner_4b_spec = Hop4InnerSpec::WhirVerHop4a {
        hop3_params: hop3_params.clone(),
        hop4a_dag_digest_64: air_4a.compiled.dag.digest_64,
        hop4a_dag_len: air_4a.compiled.dag.entries.len(),
        hop4a_mem_size: air_4a.compiled.mem_size,
        hop4a_phase_table: air_4a.compiled.phase_table.clone(),
    };
    let air_4b = Hop4WhirVerAir::new_with_spec(
        hop4a_params.clone(),
        inner_4b_spec,
        *inner_vk_digest_64,
        *claim_digest_64,
    );
    let cols_4b = air_4b.build_witness_trace(&hop4a_proof, hop4b_params.log_n)?;
    let (hop4b_proof, root_4b, mut stats_4b) =
        prove_air_zk_seeded(&air_4b, hop4b_params, &cols_4b, backend, panel_cols, zk_seed);

    let hdr = WhirEnvelopeHeaderV2::new(
        true,
        preset,
        hop4b_params.log_n as u16,
        hop4b_params.query_pow_bits as u8,
        hop4b_params.num_cols as u8,
        true,
        hop3_tier,
        *inner_vk_digest_64,
        *claim_digest_64,
    )
    .with_m24_bridge(true);
    let mut envelope = Vec::with_capacity(WHIR_ENVELOPE_HEADER_LEN + hop4b_proof.len());
    envelope.extend_from_slice(&hdr.encode(false)?);
    envelope.extend_from_slice(&hop4b_proof);
    if envelope.len() >= WHIR_MAX_ENVELOPE_BYTES {
        return Err(WireError::EnvelopeOversized {
            size: envelope.len(),
            cap: WHIR_MAX_ENVELOPE_BYTES,
        });
    }
    stats_4b.total_bytes = envelope.len();
    Ok((envelope, root_4b, stats_4b, hop4a_proof))
}

/// Verifies a bound `Hop 4` `WhirEnvelopeHeaderV2` envelope (BOTH direct `via_m24_bridge = false`
/// AND bridged `Hop 4a -> Hop 4b` `via_m24_bridge = true`!), strictly enforcing `< 560,000 B` (ZK) /
/// `< 512,000 B` (Transparent), `envelopeVersion == 2`, exact `(innerVkDigest64, claimDigest64,
/// hop3VkDigest64[, hop4aVkDigest64], innerDagDigest64)` binding, and full `WhirVerAir` + `4`-ary GKR + WHIR.
#[allow(clippy::too_many_arguments)]
pub fn verify_hop4_bound_envelope_bridged(
    envelope: &[u8],
    expected_inner_vk: &Digest64,
    expected_claim_digest: &Digest64,
    custom_hop3_params: Option<&WhirParams>,
    custom_hop3_rom: Option<&Hop3RomSpec>,
    custom_hop4a_params: Option<&WhirParams>,
    custom_hop4_params: Option<&WhirParams>,
    enforce_prod_geometry: bool,
) -> Result<(WhirEnvelopeHeaderV2, Digest64, f64), WireError> {
    let hdr = WhirEnvelopeHeaderV2::decode(envelope, enforce_prod_geometry, true)?;
    let inner_proof = &envelope[WHIR_ENVELOPE_HEADER_LEN..];
    if &hdr.inner_vk_digest_64 != expected_inner_vk
        || &hdr.claim_digest_64 != expected_claim_digest
    {
        return Err(WireError::InvalidEnvelope(
            "envelope innerVkDigest64 / claimDigest64 mismatch",
        ));
    }
    let hop3_params = custom_hop3_params
        .cloned()
        .unwrap_or_else(|| hop3_params_for_tier(hdr.hop3_tier));
    let hop3_rom = custom_hop3_rom
        .cloned()
        .unwrap_or_else(Hop3RomSpec::production_cdhz25);
    let hop4_params = custom_hop4_params.cloned().unwrap_or_else(|| {
        if !hdr.is_zk() && hdr.log_n == 24 {
            hop4a_m24_params_for_preset(hdr.preset)
        } else {
            hop4_params_for_preset(hdr.is_zk(), hdr.preset)
        }
    });
    if hop4_params.log_n != hdr.log_n as usize
        || hop4_params.num_cols != hdr.num_cols as usize
        || hop4_params.query_pow_bits != hdr.query_pow_bits as usize
    {
        return Err(WireError::InvalidEnvelope(
            "envelope header geometry disagrees with Hop 4 WhirParams",
        ));
    }

    let air = if hdr.via_m24_bridge {
        let hop4a_params = custom_hop4a_params
            .cloned()
            .unwrap_or_else(|| hop4a_m24_params_for_preset(hdr.preset));
        let compiled_4a = build_hop4_whir_ver(&hop3_params, &Hop4InnerSpec::CoreChipHop3(hop3_rom));
        let inner_spec = Hop4InnerSpec::WhirVerHop4a {
            hop3_params,
            hop4a_dag_digest_64: compiled_4a.dag.digest_64,
            hop4a_dag_len: compiled_4a.dag.entries.len(),
            hop4a_mem_size: compiled_4a.mem_size,
            hop4a_phase_table: compiled_4a.phase_table,
        };
        Hop4WhirVerAir::new_with_spec(
            hop4a_params,
            inner_spec,
            hdr.inner_vk_digest_64,
            hdr.claim_digest_64,
        )
    } else {
        Hop4WhirVerAir::new(
            hop3_params,
            hop3_rom,
            hdr.inner_vk_digest_64,
            hdr.claim_digest_64,
        )
    };

    let expected_hdr4 = if hdr.is_zk() {
        HEADER_ZK
    } else {
        HEADER_TRANSPARENT
    };
    if inner_proof.len() < 4 || inner_proof[..4] != expected_hdr4 {
        return Err(WireError::InvalidEnvelope(
            "inner hop4Proof header disagrees with envelope objectTag",
        ));
    }
    let (root0, verify_ms) = if hdr.is_zk() {
        verify_air_zk(&air, &hop4_params, inner_proof)?
    } else {
        verify_air_transparent(&air, &hop4_params, inner_proof)?
    };
    Ok((hdr, root0, verify_ms))
}

/// Verifies a bound `Hop 4` envelope (direct or bridged with canonical `Hop 4a` params).
#[allow(clippy::too_many_arguments)]
pub fn verify_hop4_bound_envelope(
    envelope: &[u8],
    expected_inner_vk: &Digest64,
    expected_claim_digest: &Digest64,
    custom_hop3_params: Option<&WhirParams>,
    custom_hop3_rom: Option<&Hop3RomSpec>,
    custom_hop4_params: Option<&WhirParams>,
    enforce_prod_geometry: bool,
) -> Result<(WhirEnvelopeHeaderV2, Digest64, f64), WireError> {
    verify_hop4_bound_envelope_bridged(
        envelope,
        expected_inner_vk,
        expected_claim_digest,
        custom_hop3_params,
        custom_hop3_rom,
        None,
        custom_hop4_params,
        enforce_prod_geometry,
    )
}

/* ============================================================================
 * 8. Unit Tests: Fast Smoke, Bridged `Hop 4a -> Hop 4b` E2E, & Live `m=22` Capacity
 * ============================================================================ */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gadgets::{CoreChipAir, verify_air_trace_locally};
    use crate::hop3_v7_aggr_air::Hop3V7AggrAir;
    use crate::micro_vm::{
        ProgramBuilder, compile_micro_vm_trace_to_air, compute_prog_rom_digest64, run_micro_vm,
    };
    use crate::whir_ver_air::WhirVerCoprocEvent;

    fn build_tiny_hop3_proof(
        h3_params: &WhirParams,
        tag: &[u8],
    ) -> (Vec<u8>, Hop3RomSpec, Digest64, Digest64) {
        let mut pb3 = ProgramBuilder::new();
        pb3.emit_prologue();
        pb3.emit_read_pub_digest64(0, 128);
        pb3.emit_read_pub_digest64(4, 144);
        pb3.movi(1);
        pb3.halt_accept();
        let prog3 = pb3.finish();
        let prog3_dig = compute_prog_rom_digest64(&prog3);
        let mem_size = 160usize;
        let fake_vk = WhirDomain::TxInit.hash_digest64(&[tag, b"-vk"].concat());
        let fake_claim = WhirDomain::TxInit.hash_digest64(&[tag, b"-claim"].concat());
        let mut pub_io3 = BTreeMap::new();
        for (base, d) in [(0u64, &fake_vk), (4u64, &fake_claim)] {
            for k in 0..4u64 {
                let w0 = d[2 * k as usize];
                let w1 = d[2 * k as usize + 1];
                pub_io3.insert(
                    base + k,
                    [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32],
                );
            }
        }
        let trace3 = run_micro_vm(&prog3, &pub_io3, &[], &[], mem_size, 4096).unwrap();
        let cols3 = compile_micro_vm_trace_to_air(&prog3, &trace3, h3_params.log_n);
        let mut h3_tuples = digest64_to_pub_io_tuples(0, &fake_vk);
        h3_tuples.extend(digest64_to_pub_io_tuples(4, &fake_claim));
        h3_tuples.extend(micro_vm_boundary_tuples(&prog3_dig, prog3.len(), mem_size));
        let h3_air = CoreChipAir::new(
            Hop3V7AggrAir::encode_pub_io_bytes(&fake_vk, &fake_claim),
            h3_tuples,
        );
        let (h3_proof, _, _) =
            prove_air_transparent(&h3_air, h3_params, &cols3, WhirBackend::Cpu, None);
        verify_air_transparent(&h3_air, h3_params, &h3_proof).unwrap();
        let h3_rom = Hop3RomSpec {
            prog_rom_digest_64: prog3_dig,
            rom_len: prog3.len(),
            mem_size,
            enforce_cdhz25_floor: false,
        };
        (h3_proof, h3_rom, fake_vk, fake_claim)
    }

    #[test]
    fn hop4_whir_ver_fast_smoke() {
        let h3_params = WhirParams {
            log_n: 17,
            num_cols: 20,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 5,
            ood_samples: 2,
            query_pow_bits: 4,
            queries: vec![2, 2, 2, 2],
        };
        let (h3_proof, h3_rom, fake_vk, fake_claim) = build_tiny_hop3_proof(&h3_params, b"wv-smoke");
        let h4_air = Hop4WhirVerAir::new(h3_params.clone(), h3_rom.clone(), fake_vk, fake_claim);
        let (wit_s, wit_sibs) = encode_hop4_witness_tapes(
            &h3_params,
            &h3_rom,
            &fake_vk,
            &fake_claim,
            &h3_proof,
        )
        .unwrap();
        let pub_io4 = h4_air.pub_io_map();
        let tr4 = match run_whir_ver_fsm(
            &h4_air.compiled.phase_table,
            &h4_air.compiled.dag,
            &pub_io4,
            &wit_s,
            &wit_sibs,
            h4_air.compiled.mem_size,
            1 << 20,
        ) {
            Ok(tr) => tr,
            Err(msg) => {
                let mut extra = String::new();
                if let Some(rest) = msg.split("st=").nth(1)
                    && let Some(num_str) = rest.split([',', ')', ' ']).next()
                    && let Ok(st_v) = num_str.parse::<u16>()
                {
                    extra.push_str(&format!(" label={:?}", h4_air.compiled.nearest_label(st_v)));
                }
                panic!("WhirVerFsm smoke failed: {msg}{extra}");
            }
        };
        assert_eq!(tr4.wit_scalars_consumed, wit_s.len());
        assert_eq!(tr4.wit_sibs_consumed, wit_sibs.len());
        let macro_rows = estimate_whir_ver_macro_rows(&h4_air.compiled.dag, &tr4);
        let mut h4_log_n = 17usize;
        while (1usize << (h4_log_n - 2)) - XOR_LUT_MACRO_ROWS < macro_rows {
            h4_log_n += 1;
        }
        eprintln!(
            "[WhirVerAir smoke m3=17] phase_lut={}, dag_entries={}, mem={}, steps={}, coproc={}, macro_rows={}, log_n={}",
            h4_air.compiled.phase_table.len(),
            h4_air.compiled.dag.entries.len(),
            h4_air.compiled.mem_size,
            tr4.steps.len(),
            tr4.coproc_events.len(),
            macro_rows,
            h4_log_n
        );
        assert!(h4_log_n <= 23, "WhirVerAir smoke overflowed log_n=23: {macro_rows}");

        let cols4 = compile_whir_ver_trace_to_air(&h4_air.compiled.dag, &tr4, h4_log_n);
        let zeta = crate::field_ext5::ext5_from_coeffs([
            Val::new(11),
            Val::new(22),
            Val::new(33),
            Val::new(44),
            Val::new(55),
        ]);
        let alpha = crate::field_ext5::ext5_from_coeffs([
            Val::new(71),
            Val::new(82),
            Val::new(93),
            Val::new(104),
            Val::new(115),
        ]);
        let beta = crate::field_ext5::ext5_from_coeffs([
            Val::new(17),
            Val::new(29),
            Val::new(43),
            Val::new(59),
            Val::new(73),
        ]);
        if let Err(err) = verify_air_trace_locally(&h4_air, &cols4, h4_log_n, zeta, alpha, beta) {
            if let Some(g_str) = err.split("g=").nth(1)
                && let Ok(g_bad) = g_str.trim().parse::<usize>()
            {
                let base = g_bad << 2;
                let w3: Vec<u64> = (0..20).map(|c| cols4[c][base + 3].as_canonical_u64()).collect();
                let w1: Vec<u64> = (0..20).map(|c| cols4[c][base + 1].as_canonical_u64()).collect();
                let w2: Vec<u64> = (0..20).map(|c| cols4[c][base + 2].as_canonical_u64()).collect();
                let w0: Vec<u64> = (0..20).map(|c| cols4[c][base].as_canonical_u64()).collect();
                eprintln!("[DIAG g={g_bad}] w3={w3:?}\n  w1={w1:?}\n  w2={w2:?}\n  w0={w0:?}\n  lbl={:?}",
                    h4_air.compiled.nearest_label(w1[1] as u16));
            }
            panic!("WhirVerAir trace MUST pass 100% local AIR + LogUp verification!: {err}");
        }
    }

    #[test]
    fn hop4_whir_ver_bridged_hop4a_hop4b_e2e() {
        let h3_params = WhirParams {
            log_n: 17,
            num_cols: 20,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 5,
            ood_samples: 2,
            query_pow_bits: 0,
            queries: vec![2, 2, 2, 2],
        };
        let (h3_proof, h3_rom, fake_vk, fake_claim) =
            build_tiny_hop3_proof(&h3_params, b"wv-bridge");

        let h4a_params = WhirParams {
            log_n: 21,
            num_cols: 20,
            initial_log_inv_rate: 2,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 6,
            ood_samples: 2,
            query_pow_bits: 0,
            queries: vec![2, 2, 2, 2, 2],
        };
        let h4b_params = WhirParams {
            log_n: 22,
            num_cols: 20,
            initial_log_inv_rate: 2,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 7,
            ood_samples: 2,
            query_pow_bits: 0,
            queries: vec![2, 2, 2, 2, 2],
        };
        let seed = [0x99u8; 32];
        let (env_4b, root_4b, stats_4b, _hop4a_proof) = prove_hop4_bridged_zk_seeded(
            &h3_params,
            &h3_rom,
            &h4a_params,
            &h4b_params,
            WhirEnvelopePreset::V7J,
            Hop3Tier::Shards8,
            &fake_vk,
            &fake_claim,
            &h3_proof,
            WhirBackend::Cpu,
            Some(4),
            Some(&seed),
        )
        .expect("bridged Hop 3 -> Hop 4a -> Hop 4b prove must succeed");
        let (hdr, vr, _) = verify_hop4_bound_envelope_bridged(
            &env_4b,
            &fake_vk,
            &fake_claim,
            Some(&h3_params),
            Some(&h3_rom),
            Some(&h4a_params),
            Some(&h4b_params),
            false,
        )
        .expect("bridged Hop 4b envelope verify must succeed");
        assert!(hdr.is_zk());
        assert!(hdr.via_m24_bridge);
        assert_eq!(vr, root_4b);
        eprintln!(
            "[WhirVerAir BRIDGED E2E] Hop3={} B -> Hop4b_ZK={} B (via_m24_bridge=true, PASS!)",
            h3_proof.len(),
            stats_4b.total_bytes
        );
    }

    #[test]
    fn hop4_whir_ver_production_m22_capacity_check() {
        for (name, qs) in [
            ("v7-J [65,49,41,35,32]", vec![65usize, 49, 41, 35, 32]),
            ("CDHZ25 [66,50,42,36,33]", vec![66usize, 50, 42, 36, 33]),
        ] {
            let h3_params = WhirParams {
                log_n: 18,
                num_cols: 20,
                initial_log_inv_rate: 3,
                folding_factor: 3,
                domain_shrink: 1,
                final_log_len: 3,
                ood_samples: 2,
                query_pow_bits: 4,
                queries: qs.clone(),
            };
            let (h3_proof, h3_rom, fake_vk, fake_claim) =
                build_tiny_hop3_proof(&h3_params, name.as_bytes());
            let h4_air =
                Hop4WhirVerAir::new(h3_params.clone(), h3_rom.clone(), fake_vk, fake_claim);
            let tr4 = h4_air
                .execute_fsm(&h3_proof, 1 << 22)
                .expect("production-query WhirVerFsm must succeed");
            let macro_rows = estimate_whir_ver_macro_rows(&h4_air.compiled.dag, &tr4);
            let b2_runtime = tr4
                .coproc_events
                .iter()
                .filter(|e| {
                    matches!(
                        e,
                        WhirVerCoprocEvent::B2CompressInit { .. }
                            | WhirVerCoprocEvent::B2MerkleNode { .. }
                    )
                })
                .count();
            let b2_merkle = tr4
                .coproc_events
                .iter()
                .filter(|e| matches!(e, WhirVerCoprocEvent::B2MerkleNode { .. }))
                .count();
            let dag_blks = h4_air.compiled.dag.entries.len() / 8;
            let mut by_lbl: BTreeMap<String, usize> = BTreeMap::new();
            for st in &tr4.steps {
                let lbl = h4_air
                    .compiled
                    .nearest_label(st.st)
                    .map(|(l, _)| l)
                    .unwrap_or_else(|| "<init>".to_string());
                *by_lbl.entry(lbl).or_default() += 1;
            }
            let mut ranked: Vec<(usize, String)> =
                by_lbl.into_iter().map(|(l, c)| (c, l)).collect();
            ranked.sort_by_key(|a| std::cmp::Reverse(a.0));
            let q_sum: usize = qs.iter().sum();
            let extra_merkle_nodes = q_sum * 11;
            let extra_sc_b2 = 78 * 5 + 6 * 5 + 6 * 4 + 157;
            let extra_b2_rows = (extra_merkle_nodes + extra_sc_b2) * 108;
            let extra_coproc_rows = extra_merkle_nodes * 5 + extra_sc_b2;
            let extra_fsm_rows = extra_merkle_nodes * 7 + qs[4] * 504 + 7200 + 2500 + 4500;
            let proj_m24_b8 = macro_rows + extra_b2_rows + extra_coproc_rows + extra_fsm_rows;
            eprintln!(
                "[WhirVerAir PROD-Q {name}] phase_lut={} | dag_blks={} | b2_rt={} (mrk={}) | steps={} | coproc={} | mem={} | m18_rows={} | PROJ_m24_b8_fln9={} (m_4=23 cap=2,093,056)",
                h4_air.compiled.phase_table.len(),
                dag_blks,
                b2_runtime,
                b2_merkle,
                tr4.steps.len(),
                tr4.coproc_events.len(),
                h4_air.compiled.mem_size,
                macro_rows,
                proj_m24_b8
            );
            assert!(
                proj_m24_b8 < (1usize << 21) - XOR_LUT_MACRO_ROWS,
                "WhirVerAir production projection exceeded m_4=23 capacity (2,093,056): {proj_m24_b8}"
            );
            for (c, l) in ranked.iter().take(12) {
                eprintln!("  hot {l:30}: {c:8} steps");
            }
        }
        // Also measure `Hop 4b` DAG size verifying `Hop 4a` (`WhirVerAir` `m = 24` transparent)!
        let h3_rom_prod = Hop3RomSpec::production_cdhz25();
        let h3_p8 = hop3_params_for_tier(Hop3Tier::Shards8);
        let h4a_c = build_prog_verify_whir(&h3_p8, &h3_rom_prod);
        let h4a_p = hop4a_m24_params_for_preset(WhirEnvelopePreset::V7J);
        let h4b_c = build_hop4_whir_ver(
            &h4a_p,
            &Hop4InnerSpec::WhirVerHop4a {
                hop3_params: h3_p8,
                hop4a_dag_digest_64: h4a_c.dag.digest_64,
                hop4a_dag_len: h4a_c.dag.entries.len(),
                hop4a_mem_size: h4a_c.mem_size,
                hop4a_phase_table: h4a_c.phase_table.clone(),
            },
        );
        eprintln!(
            "[WhirVerAir Hop4b DAG(WhirVerAir m24)] phase_lut={} | gates={} | consts={} | dag_entries={} | dag_blks={} | dag_macro_rows={}",
            h4b_c.phase_table.len(),
            h4b_c.dag.gates.len(),
            h4b_c.dag.const_regs.len(),
            h4b_c.dag.entries.len(),
            h4b_c.dag.entries.len() / 8,
            (h4b_c.dag.entries.len() / 8) * 109 + h4b_c.dag.entries.len() + h4b_c.dag.gates.len() / 3
        );
    }
}
