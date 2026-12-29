//! `Hop 3`: Unforgeable `CoreChipAir` v2 Micro-VM Protocol `v7` Batch Verifier
//! (`PROG_VERIFY_BATCH_V7`, `S <= 8` shards, `whir-d2-interface-spec.md` §3 & §7).
//!
//! Executes **100% of real `multi-stark` Protocol `v7` (`GoldilocksV7Config`, layout-8
//! verifying key + bincode `PinnedBatchProof`) verification inside the
//! `progRomDigest64`-authenticated `MicroVM`** with **ZERO skipped rounds, ZERO skipped
//! queries, ZERO host challenge injection, and ZERO `d_pub` statement bypass**:
//! 1. Reads `(innerVkDigest64, claimDigest64)` via `OP_READ_PUB_IO(0..7)`.
//! 2. Reads & structurally validates the Protocol `v7` layout-8 `System` (params + optional
//!    strict `CDHZ25` 128-bit PQ floor + every circuit's constraint DAG, degrees, lookup
//!    prefix, `quotient_degree <= 2^log_blowup`), streams exact `v7VkDigestPreimage` into
//!    `BLAKE2b-512(DOM_V7_VK)`, and asserts equality with `innerVkDigest64`.
//! 3. Reads `BatchPreamble` (`1 <= S <= 8` headers + `messages`), streams flattened header
//!    claims into `BLAKE2b-512(DOM_V7_VK)`, and asserts equality with `claimDigest64`.
//! 4. Executes exact `V7BatchChallenger` (`ix/v7/fs/{abs,sqz}/bt\0`, 89-byte `challenger_seed`),
//!    samples `z0`, absorbs `pinned`, samples `(beta, gamma)`, forks per shard, and evaluates
//!    `messagesAccumulator` + per-shard `claimsAccumulator`.
//! 5. For EVERY shard `s = 0..S`: verifies `zetaOk` & `pinningPointOk`, **100% of
//!    `constraintsOk`** (evaluating every `V7Node`, `zeros`, exact `Ext5[Y]/(Y^5 - 3)`
//!    `logupConstraintValues` via `sub_quint_mul`, and `quotientValue`), and **100% of
//!    `verifyClaimsFromTensorMultiArity`** (multi-arity `Tensor` schedule, commit PoW & betas,
//!    query PoW, ALL `v7InputMmcs` multi-height pruned Merkle DAGs with shorter-matrix
//!    injection & `active_count == 1`, EVERY query's `reducedOpeningsTensorMulti` +
//!    `foldChainMulti` + `horner(final_poly)`, and ALL `v7FriMmcs` commit-round pruned Merkle
//!    DAGs).
//! 6. Asserts cross-shard LogUp balance `total_logup == 0` and executes `HALT_ACCEPT(r0 = 1)`!

use std::collections::BTreeMap;

use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_GENERATOR, Val, bytes_to_digest64, digest64_to_bytes,
    ext5_from_base, two_adic_root,
};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, DOM_V7_ABS_BATCH, DOM_V7_MERKLE_COMPRESS,
    DOM_V7_MERKLE_LEAF, DOM_V7_SQZ_BATCH, DOM_V7_VK, INV_2_U64, LOGUP_LEAVES_PER_MACRO,
    SignedBusTuple, digest64_to_pub_io_tuples, eval_core_16_logup_leaves_base,
    eval_core_air_constraints, eval_core_logup_leaves_folded, micro_vm_boundary_tuples,
};
use crate::hop4_air::{Hop4ProofStats, prove_air_transparent, verify_air_transparent};
use crate::micro_vm::{
    MicroInstr, ProgramBuilder, SPLIT_MODE_BIT, SPLIT_MODE_U32, compile_micro_vm_trace_to_air,
    compute_prog_rom_digest64, ram, run_micro_vm,
};
use crate::transcript::WhirDomain;
use crate::v7_wire::{
    DecodedV7System, V7BatchChallenger, V7Node, V7PinnedBatchProof, decode_v7_key_bytes,
    decode_v7_pinned_batch_proof, hash_v7_domain as v7_hash_domain, tensor_num_challenges,
    tensor_weights, trace_v7_pruned_mmcs, v7_coset_point, v7_fold_schedule, verify_v7_batch_ref,
};
use crate::whir::WhirParams;
use crate::wire::{HEADER_TRANSPARENT, WireError};
use crate::vm_stdlib::{emit_stdlib_init, emit_stdlib_subroutines_for_hop3, std_ram};

/// Maximum shard count supported by `Hop 3` (`S <= 8`, `whir-d2-interface-spec.md` §3.2).
pub const HOP3_MAX_SHARDS: usize = 8;

/// Domain-separation prefix for `Hop 3` `pub_io_bytes` (`16 B`).
pub const HOP3_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop3/v2\0";
/// Domain-separation prefix for `hop3VkDigest64` (`18 B`, `whir-d2-interface-spec.md` §4.1).
pub const HOP3_VK_DIGEST_DOMAIN: &[u8; 18] = b"ix/whir/hop3vk/v2\0";

/// Pinned `aggregation-v7-vk64` hex digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_VK64_HEX: &str = "c9aca6259c10e98f0bdc9384710bf63ee4b69bbd76301785dbcb74f51d9a5754b9a82f811d63caf6fe2d428a0cbc291b04fc44fa0fe90b11a4b5b413ac6af14c";
/// Pinned `aggregation-v7-a-vk64` (`ix-aggr-v7-a-w2`) hex digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_A_VK64_HEX: &str = "59d5ea6b6985ffc03af6d6af8bc8919dc3ce41a5b0a4f28f55d63832cf01efd9f35fbb6a49b5b569ff9c4c5bea00417868651da5f3697da09a3f1b6ac9f79080";
/// Pinned `aggregation-v7-c-vk64` (`ix-aggr-v7-c-w2`) hex digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_C_VK64_HEX: &str = "bb5ea18beda5e2dee4c7f4a5486d6829dceb367b4d69f0f66adc2903cdfe1c5bc240cc11442f4a83b6d2c0d438e0b5f5da945c48a306ec2d02c31b769d7e1cbe";

/// Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) ROM length (`§8.7`).
pub const HOP3_CDHZ25_PROG_ROM_LEN: usize = 23_672;
/// Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) RAM size (`§8.7`).
pub const HOP3_CDHZ25_MEM_SIZE: usize = 51_432;
/// Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) `progRomDigest64` (`§8.7`).
pub const HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX: &str = "672221b77ef6b27f178c1a807307cd256c06340367a2da7d0670a60858ad0a70d191af11b56dd6cd92f2daaa28b6f0477a637386f7b6cd495ddfb6a2a150412f";

/// Parses a 128-char lowercase hex string into a canonical `Digest64`.
pub fn digest64_from_hex(hex: &str) -> Digest64 {
    assert_eq!(hex.len(), 128, "Digest64 hex must be 128 chars");
    let raw = hex.as_bytes();
    let mut bytes = [0u8; 64];
    let nibble = |b: u8| -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex byte {b}"),
        }
    };
    for i in 0..64usize {
        bytes[i] = (nibble(raw[2 * i]) << 4) | nibble(raw[2 * i + 1]);
    }
    bytes_to_digest64(&bytes)
}

/// Computes `BLAKE2b-512` under an exact Protocol `v7` domain ID (`DOM_V7_*`).
#[inline]
pub fn hash_v7_domain(dom_id: usize, data: &[u8]) -> Digest64 {
    v7_hash_domain(dom_id, data)
}

/// Computes `v7ClaimDigest64 = V7_VK.hash(flattened_claims_bytes)` matching `Ix.Cert.V7`.
#[inline]
pub fn v7_claim_digest64(claims_bytes: &[u8]) -> Digest64 {
    v7_hash_domain(DOM_V7_VK, claims_bytes)
}

/// Computes canonical `hop3VkDigest64` (`whir-d2-interface-spec.md` §4.1):
/// `WHIR_TX_INIT.hashBytes(b"ix/whir/hop3vk/v2\0" || hop3_params.encode_seed_header() || innerVkDigest64)`.
pub fn compute_hop3_vk_digest64(
    hop3_params: &WhirParams,
    inner_vk_digest_64: &Digest64,
) -> Digest64 {
    let seed_hdr = hop3_params.encode_seed_header(HEADER_TRANSPARENT, 0);
    let mut buf = Vec::with_capacity(HOP3_VK_DIGEST_DOMAIN.len() + seed_hdr.len() + 64);
    buf.extend_from_slice(HOP3_VK_DIGEST_DOMAIN);
    buf.extend_from_slice(&seed_hdr);
    buf.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
    WhirDomain::TxInit.hash_digest64(&buf)
}

/// Immutable ROM commitment pinned by `Hop 4` into `Hop 3`'s `pub_rat` (`whir-d2-interface-spec.md` §7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hop3RomSpec {
    pub prog_rom_digest_64: Digest64,
    pub rom_len: usize,
    pub mem_size: usize,
    pub enforce_cdhz25_floor: bool,
}

impl Hop3RomSpec {
    /// Canonical production `CDHZ25` 128-bit PQ `PROG_VERIFY_BATCH_V7` ROM spec.
    pub fn production_cdhz25() -> Self {
        build_prog_verify_batch_v7(true).rom_spec()
    }

    /// Builds the `Hop3RomSpec` for `enforce_cdhz25_floor` (`true` = production, `false` = small CPU E2E).
    pub fn for_mode(enforce_cdhz25_floor: bool) -> Self {
        build_prog_verify_batch_v7(enforce_cdhz25_floor).rom_spec()
    }
}

/// Compiled `PROG_VERIFY_BATCH_V7` Micro-VM program artifact.
#[derive(Clone, Debug)]
pub struct CompiledHop3Program {
    pub prog: Vec<MicroInstr>,
    pub prog_rom_digest_64: Digest64,
    pub mem_size: usize,
    pub enforce_cdhz25_floor: bool,
    pub labels: BTreeMap<String, usize>,
}

impl CompiledHop3Program {
    pub fn nearest_label(&self, pc: usize) -> Option<(String, usize)> {
        self.labels
            .iter()
            .filter(|&(_, &lpc)| lpc <= pc)
            .max_by_key(|&(_, &lpc)| lpc)
            .map(|(k, &lpc)| (k.clone(), pc - lpc))
    }
    pub fn rom_spec(&self) -> Hop3RomSpec {
        Hop3RomSpec {
            prog_rom_digest_64: self.prog_rom_digest_64,
            rom_len: self.prog.len(),
            mem_size: self.mem_size,
            enforce_cdhz25_floor: self.enforce_cdhz25_floor,
        }
    }
}

/* ============================================================================
 * Deterministic Parameterized RAM Layout (`Hop3RamLayout`)
 * ============================================================================ */

#[derive(Clone, Copy, Debug)]
struct Hop3RamLayout {
    // Caps:
    max_circ: u64,
    max_nodes: u64,
    max_consts: u64,
    max_zeros: u64,
    max_lookups: u64,
    max_lkp_args: u64,
    max_claims: u64,
    max_claim_vals: u64,
    max_msgs: u64,
    max_msg_vals: u64,
    max_pinned: u64,
    max_mats: u64,
    max_claimed: u64,
    max_width: u64,
    max_open: u64,
    max_final_poly: u64,
    max_queries: u64,
    max_fri_rounds: u64,
    max_leaf_vals: u64,
    max_dag_nodes: u64,

    // Fixed scalars & constants:
    pub_inner_vk: u64,  // 16
    pub_claim_dig: u64, // 16
    prep_commit: u64,   // 16
    s2_commit: u64,     // 16
    q_commit: u64,      // 16
    sib_limbs: u64,     // 16
    bat_com: u64,       // 4 * 16 = 64
    seed_bytes: u64,    // 89
    const_x: u64,       // 1
    const_inv7: u64,    // 1
    const_neg_inv2: u64, // 1
    two_adic_roots: u64,     // 33
    inv_two_adic_roots: u64, // 33
    inv_pow2: u64,           // 33
    pow2_u64: u64,           // 33

    // Params & global state scalars:
    p_lb: u64,
    p_lfp: u64,
    p_mla: u64,
    p_nq: u64,
    p_cpow: u64,
    p_qpow: u64,
    p_log_fin_h: u64,
    p_fin_poly_len: u64,
    n_circ: u64,
    has_prep: u64,
    n_shards: u64,
    n_msgs: u64,
    total_claim_vals: u64,
    fork_state_h: u64,
    fork_round_id: u64,
    z0: u64,
    beta: u64,
    gamma: u64,
    alpha: u64,
    zeta: u64,
    zeta_pow_n: u64,
    total_logup: u64,
    beta_c: u64,  // 5
    gamma_c: u64, // 5
    publics: u64, // 20
    lkp_delta: u64,  // 5
    lkp_wrap: u64,   // 5
    lkp_diff: u64,   // 5
    lkp_all: u64,    // 5
    lkp_gc: u64,     // 5
    lkp_others: u64, // 5
    lkp_tmp: u64,    // 5
    lkp_msgs: u64,   // 8 * 5 = 40
    fri_row: u64,    // 16 (max arity 2^4 = 16)
    h_hist: u64,     // 33
    dist_h: u64,     // 33
    bat_has_h: u64,  // 33
    h_to_r: u64,     // 33
    bat_mat_start: u64, // 4
    bat_mat_cnt: u64,   // 4
    bat_top_lh: u64,    // 4

    // Working registers `T0..T19` (20 cells, isolated from `std_ram::S0..S15`!):
    t: [u64; 20],

    // Circuit tables:
    circ_meta: u64, // max_circ * 16: [main_w, prep_w, prep_h, max_deg, lkp_gsize, node_off, node_len, lkp_pref, zero_off, zero_len, lkp_off, lkp_len, prep_idx, user_max, prep_log_h, qd]
    node_meta: u64, // max_nodes (packed [tag, a0_or_src_or_cidx, a1_or_next, col, deg])
    const_pool: u64, // max_consts
    zeros: u64,     // max_zeros
    lkp_meta: u64,  // max_lookups (packed [mult_node, arg_off, arg_len, 0, 0])
    lkp_args: u64,  // max_lkp_args

    // Preamble tables:
    hdr_active: u64,    // 8 * max_circ
    hdr_s1_com: u64,    // 8 * 16 = 128
    hdr_n_act: u64,     // 8
    hdr_log_deg: u64,   // 8 * max_circ
    hdr_shard_acc: u64, // 8
    claims_off: u64,    // 8
    claims_cnt: u64,    // 8
    claim_argoff: u64,  // max_claims
    claim_arglen: u64,  // max_claims
    claim_vals: u64,    // max_claim_vals
    msg_argoff: u64,    // max_msgs
    msg_arglen: u64,    // max_msgs
    msg_mult: u64,      // max_msgs
    msg_vals: u64,      // max_msg_vals
    pinned_off: u64,    // 8 * max_circ
    pinned_vals: u64,   // max_pinned

    // Per-shard tables:
    shard_act_ci: u64,  // max_circ
    ci_act_pos: u64,    // max_circ
    shard_interm: u64,  // max_circ
    act_s1_mat: u64,    // max_circ
    act_s2_mat: u64,    // max_circ
    act_q_mat: u64,     // max_circ
    act_prep_mat: u64,  // max_circ
    mat_k: u64,         // max_mats
    mat_lh: u64,        // max_mats
    mat_w: u64,         // max_mats
    mat_npts: u64,      // max_mats
    mat_pt_off: u64,    // max_mats
    mat_cl_off: u64,    // max_mats
    mat_oidx_start: u64, // max_mats
    mat_pts: u64,       // max_mats * 3
    cl_dot: u64,        // max_mats * 3
    claimed_vals: u64,  // max_claimed

    // FRI & query tables:
    fri_arities: u64, // max_fri_rounds
    fri_cum: u64,     // max_fri_rounds + 1
    fri_betas: u64,   // max_fri_rounds
    fri_commits: u64, // max_fri_rounds * 16
    col_w: u64,       // max_width
    open_w: u64,      // max_open
    final_poly: u64,  // max_final_poly
    q_indices: u64,   // max_queries
    q_ros: u64,       // max_queries * (max_fri_rounds + 1)
    fri_leaf_h: u64,  // max_fri_rounds * max_queries
    leaf_vals: u64,   // max_leaf_vals

    // Pruned Merkle DAG tables (`node_eval` aliases `node_h` in disjoint `constraintsOk` phase!):
    node_h: u64,       // max_dag_nodes (also `node_eval` during `constraintsOk`, >= max_nodes!)
    node_lvl: u64,     // max_dag_nodes
    node_idx: u64,     // max_dag_nodes
    node_used: u64,    // max_dag_nodes
    parent_slot: u64,  // max_dag_nodes
    node_contrib: u64, // max_dag_nodes

    mem_size: usize,
}

impl Hop3RamLayout {
    fn new(enforce_cdhz25_floor: bool) -> Self {
        let (
            max_circ,
            max_nodes,
            max_consts,
            max_zeros,
            max_lookups,
            max_lkp_args,
            max_claims,
            max_claim_vals,
            max_msgs,
            max_msg_vals,
            max_pinned,
            max_mats,
            max_claimed,
            max_width,
            max_open,
            max_final_poly,
            max_queries,
            max_fri_rounds,
            max_leaf_vals,
            max_dag_nodes,
        ) = if enforce_cdhz25_floor {
            (
                32u64, 4096, 512, 1024, 512, 2048, 128, 512, 64, 256, 2048, 96, 4096, 512, 256,
                256, 200, 12, 1024, 4096,
            )
        } else {
            (
                8u64, 256, 64, 128, 64, 256, 32, 128, 32, 128, 256, 32, 512, 128, 64, 64, 32, 8,
                256, 512,
            )
        };
        assert!(max_dag_nodes >= max_nodes);

        let mut c = std_ram::APP_BASE;
        let mut alloc = |n: u64| -> u64 {
            let base = c;
            c += n;
            base
        };

        let pub_inner_vk = alloc(16);
        let pub_claim_dig = alloc(16);
        let prep_commit = alloc(16);
        let s2_commit = alloc(16);
        let q_commit = alloc(16);
        let sib_limbs = alloc(16);
        let bat_com = alloc(64);
        let seed_bytes = alloc(89);
        let const_x = alloc(1);
        let const_inv7 = alloc(1);
        let const_neg_inv2 = alloc(1);
        let two_adic_roots = alloc(33);
        let inv_two_adic_roots = alloc(33);
        let inv_pow2 = alloc(33);
        let pow2_u64 = alloc(33);

        let p_lb = alloc(1);
        let p_lfp = alloc(1);
        let p_mla = alloc(1);
        let p_nq = alloc(1);
        let p_cpow = alloc(1);
        let p_qpow = alloc(1);
        let p_log_fin_h = alloc(1);
        let p_fin_poly_len = alloc(1);
        let n_circ = alloc(1);
        let has_prep = alloc(1);
        let n_shards = alloc(1);
        let n_msgs = alloc(1);
        let total_claim_vals = alloc(1);
        let fork_state_h = alloc(1);
        let fork_round_id = alloc(1);
        let z0 = alloc(1);
        let beta = alloc(1);
        let gamma = alloc(1);
        let alpha = alloc(1);
        let zeta = alloc(1);
        let zeta_pow_n = alloc(1);
        let total_logup = alloc(1);
        let beta_c = alloc(5);
        let gamma_c = alloc(5);
        let publics = alloc(20);
        let lkp_delta = alloc(5);
        let lkp_wrap = alloc(5);
        let lkp_diff = alloc(5);
        let lkp_all = alloc(5);
        let lkp_gc = alloc(5);
        let lkp_others = alloc(5);
        let lkp_tmp = alloc(5);
        let lkp_msgs = alloc(40);
        let fri_row = alloc(16);
        let h_hist = alloc(33);
        let dist_h = alloc(33);
        let bat_has_h = alloc(33);
        let h_to_r = alloc(33);
        let bat_mat_start = alloc(4);
        let bat_mat_cnt = alloc(4);
        let bat_top_lh = alloc(4);

        let mut t = [0u64; 20];
        for slot in &mut t {
            *slot = alloc(1);
        }

        let circ_meta = alloc(max_circ * 16);
        let node_meta = alloc(max_nodes);
        let const_pool = alloc(max_consts);
        let zeros = alloc(max_zeros);
        let lkp_meta = alloc(max_lookups);
        let lkp_args = alloc(max_lkp_args);

        let hdr_active = alloc(HOP3_MAX_SHARDS as u64 * max_circ);
        let hdr_s1_com = alloc(HOP3_MAX_SHARDS as u64 * 16);
        let hdr_n_act = alloc(HOP3_MAX_SHARDS as u64);
        let hdr_log_deg = alloc(HOP3_MAX_SHARDS as u64 * max_circ);
        let hdr_shard_acc = alloc(HOP3_MAX_SHARDS as u64);
        let claims_off = alloc(HOP3_MAX_SHARDS as u64);
        let claims_cnt = alloc(HOP3_MAX_SHARDS as u64);
        let claim_argoff = alloc(max_claims);
        let claim_arglen = alloc(max_claims);
        let claim_vals = alloc(max_claim_vals);
        let msg_argoff = alloc(max_msgs);
        let msg_arglen = alloc(max_msgs);
        let msg_mult = alloc(max_msgs);
        let msg_vals = alloc(max_msg_vals);
        let pinned_off = alloc(HOP3_MAX_SHARDS as u64 * max_circ);
        let pinned_vals = alloc(max_pinned);

        let shard_act_ci = alloc(max_circ);
        let ci_act_pos = alloc(max_circ);
        let shard_interm = alloc(max_circ);
        let act_s1_mat = alloc(max_circ);
        let act_s2_mat = alloc(max_circ);
        let act_q_mat = alloc(max_circ);
        let act_prep_mat = alloc(max_circ);
        let mat_k = alloc(max_mats);
        let mat_lh = alloc(max_mats);
        let mat_w = alloc(max_mats);
        let mat_npts = alloc(max_mats);
        let mat_pt_off = alloc(max_mats);
        let mat_cl_off = alloc(max_mats);
        let mat_oidx_start = alloc(max_mats);
        let mat_pts = alloc(max_mats * 3);
        let cl_dot = alloc(max_mats * 3);
        let claimed_vals = alloc(max_claimed);

        let fri_arities = alloc(max_fri_rounds);
        let fri_cum = alloc(max_fri_rounds + 1);
        let fri_betas = alloc(max_fri_rounds);
        let fri_commits = alloc(max_fri_rounds * 16);
        let col_w = alloc(max_width);
        let open_w = alloc(max_open);
        let final_poly = alloc(max_final_poly);
        let q_indices = alloc(max_queries);
        let q_ros = alloc(max_queries * (max_fri_rounds + 1));
        let fri_leaf_h = alloc(max_fri_rounds * max_queries);
        let leaf_vals = alloc(max_leaf_vals);

        let node_h = alloc(max_dag_nodes);
        let node_lvl = alloc(max_dag_nodes);
        let node_idx = alloc(max_dag_nodes);
        let node_used = alloc(max_dag_nodes);
        let parent_slot = alloc(max_dag_nodes);
        let node_contrib = alloc(max_dag_nodes);

        let mem_size = c as usize;
        assert!(mem_size <= 65536, "Hop 3 RAM exceeded 65536: {mem_size}");

        Self {
            max_circ,
            max_nodes,
            max_consts,
            max_zeros,
            max_lookups,
            max_lkp_args,
            max_claims,
            max_claim_vals,
            max_msgs,
            max_msg_vals,
            max_pinned,
            max_mats,
            max_claimed,
            max_width,
            max_open,
            max_final_poly,
            max_queries,
            max_fri_rounds,
            max_leaf_vals,
            max_dag_nodes,
            pub_inner_vk,
            pub_claim_dig,
            prep_commit,
            s2_commit,
            q_commit,
            sib_limbs,
            bat_com,
            seed_bytes,
            const_x,
            const_inv7,
            const_neg_inv2,
            two_adic_roots,
            inv_two_adic_roots,
            inv_pow2,
            pow2_u64,
            p_lb,
            p_lfp,
            p_mla,
            p_nq,
            p_cpow,
            p_qpow,
            p_log_fin_h,
            p_fin_poly_len,
            n_circ,
            has_prep,
            n_shards,
            n_msgs,
            total_claim_vals,
            fork_state_h,
            fork_round_id,
            z0,
            beta,
            gamma,
            alpha,
            zeta,
            zeta_pow_n,
            total_logup,
            beta_c,
            gamma_c,
            publics,
            lkp_delta,
            lkp_wrap,
            lkp_diff,
            lkp_all,
            lkp_gc,
            lkp_others,
            lkp_tmp,
            lkp_msgs,
            fri_row,
            h_hist,
            dist_h,
            bat_has_h,
            h_to_r,
            bat_mat_start,
            bat_mat_cnt,
            bat_top_lh,
            t,
            circ_meta,
            node_meta,
            const_pool,
            zeros,
            lkp_meta,
            lkp_args,
            hdr_active,
            hdr_s1_com,
            hdr_n_act,
            hdr_log_deg,
            hdr_shard_acc,
            claims_off,
            claims_cnt,
            claim_argoff,
            claim_arglen,
            claim_vals,
            msg_argoff,
            msg_arglen,
            msg_mult,
            msg_vals,
            pinned_off,
            pinned_vals,
            shard_act_ci,
            ci_act_pos,
            shard_interm,
            act_s1_mat,
            act_s2_mat,
            act_q_mat,
            act_prep_mat,
            mat_k,
            mat_lh,
            mat_w,
            mat_npts,
            mat_pt_off,
            mat_cl_off,
            mat_oidx_start,
            mat_pts,
            cl_dot,
            claimed_vals,
            fri_arities,
            fri_cum,
            fri_betas,
            fri_commits,
            col_w,
            open_w,
            final_poly,
            q_indices,
            q_ros,
            fri_leaf_h,
            leaf_vals,
            node_h,
            node_lvl,
            node_idx,
            node_used,
            parent_slot,
            node_contrib,
            mem_size,
        }
    }
}

// Circuit metadata field offsets (`16` slots per circuit at `circ_meta + 16 * ci`):
const CM_MAIN_W: u64 = 0;
const CM_PREP_W: u64 = 1;
const CM_PREP_H: u64 = 2;
const CM_MAX_DEG: u64 = 3;
const CM_LKP_GSIZE: u64 = 4;
const CM_NODE_OFF: u64 = 5;
const CM_NODE_LEN: u64 = 6;
const CM_LKP_PREF: u64 = 7;
const CM_ZERO_OFF: u64 = 8;
const CM_ZERO_LEN: u64 = 9;
const CM_LKP_OFF: u64 = 10;
const CM_LKP_LEN: u64 = 11;
const CM_PREP_IDX: u64 = 12;
const CM_USER_MAX: u64 = 13;
const CM_PREP_LOG_H: u64 = 14;
const CM_QD: u64 = 15;

/* ============================================================================
 * Compact Assembly Helpers for `PROG_VERIFY_BATCH_V7`
 * ============================================================================ */

/// Loads `MEM[base + MEM[idx_addr]]` into `(E, r0 = E[0])`.
fn emit_load_idx(pb: &mut ProgramBuilder, base: u64, idx_addr: u64) {
    pb.load_abs(idx_addr);
    pb.addi(base);
    pb.mov_from_r0(1);
    pb.load_mem(0);
}

/// Stores `MEM[val_addr]` (`Ext5`) into `MEM[base + MEM[idx_addr]]`.
fn emit_store_idx_from(pb: &mut ProgramBuilder, base: u64, idx_addr: u64, val_addr: u64) {
    pb.load_abs(idx_addr);
    pb.addi(base);
    pb.mov_from_r0(2); // r2 = addr
    pb.load_abs(val_addr);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
}

/// Stores scalar `MEM[val_addr]` into `MEM[base + MEM[idx_addr]]`.
fn emit_store_r0_idx_from(pb: &mut ProgramBuilder, base: u64, idx_addr: u64, val_addr: u64) {
    pb.load_abs(idx_addr);
    pb.addi(base);
    pb.mov_from_r0(2); // r2 = addr
    pb.load_abs(val_addr);
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
}

/// Asserts `0 <= MEM[a_addr] < limit_val` (with `limit_val < 2^32`).
fn emit_assert_lt_imm(pb: &mut ProgramBuilder, a_addr: u64, limit: u64) {
    pb.load_abs(a_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(limit);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
}

/// Asserts `0 <= MEM[a_addr] < MEM[b_addr] < 2^32`.
fn emit_assert_lt_addr(pb: &mut ProgramBuilder, a_addr: u64, b_addr: u64) {
    pb.load_abs(a_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(b_addr);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
}

/// Asserts `0 <= MEM[a_addr] <= limit` (`< limit + 1`).
fn emit_assert_le_imm(pb: &mut ProgramBuilder, a_addr: u64, limit: u64) {
    emit_assert_lt_imm(pb, a_addr, limit + 1);
}

/// Asserts `0 <= MEM[a_addr] <= MEM[b_addr]`.
fn emit_assert_le_addr(pb: &mut ProgramBuilder, a_addr: u64, b_addr: u64) {
    pb.load_abs(a_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(b_addr);
    pb.addi(1);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
}

/// Asserts `E != [0, 0, 0, 0, 0]` using a unique label suffix (zero witness!).
fn emit_assert_ext5_nonzero(pb: &mut ProgramBuilder, tag: &str, fail_label: &str) {
    let ok_lbl = format!("nz_ok_{tag}");
    for limb in 0..5u8 {
        pb.ext5_get_limb(limb);
        pb.bne_imm(0, &ok_lbl);
    }
    pb.jmp(fail_label);
    pb.label(&ok_lbl);
}

/// Loads `circ_meta[MEM[ci_addr]][field]` into `(E, r0)`.
fn emit_load_cm(pb: &mut ProgramBuilder, lay: &Hop3RamLayout, ci_addr: u64, field: u64) {
    pb.load_abs(ci_addr);
    pb.scale_r0(16, lay.circ_meta + field);
    pb.mov_from_r0(1);
    pb.load_mem(0);
}

/// Stores scalar `MEM[val_addr]` into `circ_meta[MEM[ci_addr]][field]`.
fn emit_store_cm(pb: &mut ProgramBuilder, lay: &Hop3RamLayout, ci_addr: u64, field: u64, val_addr: u64) {
    pb.load_abs(ci_addr);
    pb.scale_r0(16, lay.circ_meta + field);
    pb.mov_from_r0(2);
    pb.load_abs(val_addr);
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
}

/// Helper: pushes scalar `MEM[addr]` to `sub_b2_push_val`.
fn emit_b2_push_val_addr(pb: &mut ProgramBuilder, addr: u64) {
    pb.load_abs(addr);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
}

/// Helper: pushes immediate `u64` to `sub_b2_push_val`.
fn emit_b2_push_val_imm(pb: &mut ProgramBuilder, v: u64) {
    pb.movi(v);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
}

/// Helper: pushes immediate `u8` via `sub_b2_push_byte`.
fn emit_b2_push_byte_imm(pb: &mut ProgramBuilder, b: u8) {
    pb.movi(b as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
}

/// Helper: observes `MEM[addr]` (`Val`) into `V7BatchChallenger`.
fn emit_v7ch_obs_val_addr(pb: &mut ProgramBuilder, addr: u64) {
    pb.load_abs(addr);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
}

/// Helper: observes immediate `Val` into `V7BatchChallenger`.
fn emit_v7ch_obs_val_imm(pb: &mut ProgramBuilder, v: u64) {
    pb.movi(v);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
}

/// Helper: observes `MEM[addr]` (`Ext5`) into `V7BatchChallenger`.
fn emit_v7ch_obs_ext5_addr(pb: &mut ProgramBuilder, addr: u64) {
    pb.load_abs(addr);
    pb.store_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_ext5");
}

/* ============================================================================
 * `Hop 3` Subroutines
 * ============================================================================ */

fn emit_h3_subroutines(pb: &mut ProgramBuilder, lay: &Hop3RamLayout, fail_label: &str) {
    // 1. `sub_h3_read_digest16`: reads 16 `u32` limbs from `wit_s` into `MEM[ARG0 .. +16]`.
    pb.label("sub_h3_read_digest16");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(ram::STD_S6);
    pb.movi(16);
    pb.store_r0_abs(ram::STD_S7);
    pb.label("h3_rd16_loop");
    pb.load_abs(ram::STD_S7);
    pb.beq_imm(0, "h3_rd16_done");
    pb.subi(1);
    pb.store_r0_abs(ram::STD_S7);
    pb.read_wit_scalar();
    pb.split_u64(SPLIT_MODE_U32);
    pb.mov_from_r0(3); // r3 = lo32 (preserved across bne_imm!)
    pb.mov_to_r0(1);
    pb.bne_imm(0, fail_label); // hi32 == 0!
    pb.load_abs(ram::STD_S6);
    pb.mov_from_r0(1);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(0);
    pb.load_abs(ram::STD_S6);
    pb.addi(1);
    pb.store_r0_abs(ram::STD_S6);
    pb.jmp("h3_rd16_loop");
    pb.label("h3_rd16_done");
    pb.emit_pop_ra_and_ret();

    // 2. `sub_h3_u32_lt_bool`: inputs `ARG0 = a (< 2^32)`, `ARG1 = b (< 2^32)`.
    // Returns `RET0 = 1` if `a < b`, else `0` (exact Goldilocks wrap test: `a - b` has `hi32 != 0` iff `a < b`!).
    pb.label("sub_h3_u32_lt_bool");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG1);
    pb.mov_from_r0(2); // r2 = b
    pb.load_abs(ram::ARG0); // r0 = a
    pb.sub_r(2); // r0 = a - b mod p (`< 2^32` iff `a >= b`, `>= p - 2^32` so `hi32 >= 0xFFFF_FFFE` iff `a < b`!)
    pb.split_u64(SPLIT_MODE_U32); // r1 = hi32
    pb.mov_to_r0(1);
    pb.beq_imm(0, "h3_lt_false");
    pb.movi(1);
    pb.store_r0_abs(ram::RET0);
    pb.jmp("h3_lt_done");
    pb.label("h3_lt_false");
    pb.movi(0);
    pb.store_r0_abs(ram::RET0);
    pb.label("h3_lt_done");
    pb.emit_pop_ra_and_ret();

    // 3. `sub_h3_log2_pow2`: input `ARG0 = x > 0` (`< 2^32`). Asserts `x` is a power of 2, returns `log2(x)` in `RET0`.
    pb.label("sub_h3_log2_pow2");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.beq_imm(0, fail_label);
    pb.store_r0_abs(std_ram::S0);
    pb.movi(0);
    pb.store_r0_abs(ram::RET0);
    pb.label("h3_l2p_loop");
    pb.load_abs(std_ram::S0);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = x >> 1
    pb.bne_imm(0, "h3_l2p_hit1");
    pb.mov_to_r0(1);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(ram::RET0);
    pb.addi(1);
    pb.store_r0_abs(ram::RET0);
    pb.jmp("h3_l2p_loop");
    pb.label("h3_l2p_hit1");
    pb.mov_to_r0(1);
    pb.bne_imm(0, fail_label); // remaining bits MUST be 0!
    pb.emit_pop_ra_and_ret();

    // 4. `sub_h3_domain_point`: computes `TWO_ADIC_ROOTS[ARG0] ^ bitrev(ARG1, ARG0)` into `RET0`,
    // and `INV_TWO_ADIC_ROOTS[ARG0] ^ bitrev(ARG1, ARG0)` into `RET1`!
    pb.label("sub_h3_domain_point");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(ram::STD_S5); // bits (saved across sub_val_pow!)
    pb.store_r0_abs(ram::STD_S6); // rem = bits
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(ram::STD_S7); // idx
    pb.movi(0);
    pb.store_r0_abs(ram::STD_S4); // rev = 0
    pb.label("h3_dp_rev");
    pb.load_abs(ram::STD_S6);
    pb.beq_imm(0, "h3_dp_pow");
    pb.subi(1);
    pb.store_r0_abs(ram::STD_S6);
    pb.load_abs(ram::STD_S7);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = idx >> 1
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.store_r0_abs(ram::STD_S7);
    pb.load_abs(ram::STD_S4);
    pb.scale_r0(2, 0);
    pb.add_r(2);
    pb.store_r0_abs(ram::STD_S4);
    pb.jmp("h3_dp_rev");
    pb.label("h3_dp_pow");
    // `RET1_tmp = INV_TWO_ADIC_ROOTS[bits]^rev` first:
    emit_load_idx(pb, lay.inv_two_adic_roots, ram::STD_S5);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(ram::STD_S4);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_val_pow");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::STD_S6); // inv_pt
    // `RET0 = TWO_ADIC_ROOTS[bits]^rev`:
    emit_load_idx(pb, lay.two_adic_roots, ram::STD_S5);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(ram::STD_S4);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_val_pow");
    pb.load_abs(ram::STD_S6);
    pb.store_r0_abs(ram::RET1);
    pb.emit_pop_ra_and_ret();

    // 5. `sub_h3_shr`: computes `MEM[ARG0] >> MEM[ARG1]` (exact bit-shift right) into `RET0`.
    pb.label("sub_h3_shr");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S1);
    pb.label("h3_shr_loop");
    pb.load_abs(std_ram::S1);
    pb.beq_imm(0, "h3_shr_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S1);
    pb.load_abs(std_ram::S0);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_to_r0(1);
    pb.store_r0_abs(std_ram::S0);
    pb.jmp("h3_shr_loop");
    pb.label("h3_shr_done");
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(ram::RET0);
    pb.emit_pop_ra_and_ret();

    // 6. `sub_h3_fp_vals`: computes `fp_msg(GAMMA, vals[ARG0 .. ARG0+ARG1])` in `Ext5` -> `RET0`.
    pb.label("sub_h3_fp_vals");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S0); // base
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S1); // rem (iterate from len-1 down to 0)
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(ram::RET0);
    pb.label("h3_fp_loop");
    pb.load_abs(std_ram::S1);
    pb.beq_imm(0, "h3_fp_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S1);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S0);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(0); // r0 = vals[base + rem]
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S2);
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(lay.gamma);
    pb.ext5_add_abs(std_ram::S2);
    pb.store_abs(ram::RET0);
    pb.jmp("h3_fp_loop");
    pb.label("h3_fp_done");
    pb.emit_pop_ra_and_ret();

    // 7. `sub_h3_b2_merkle_step`: executes ONE single-root unforgeable `v7` pruned Merkle DAG merge!
    // Inputs: `ARG0 = next_slot`, `ARG1 = active_cnt`, `ARG2 = top`.
    // Reads `kind` (0/1/2) & child slots / sibling limbs from `wit_s`, validates `NODE_USED == 0`,
    // `NODE_LVL < top`, parity & parent index, marks `NODE_USED = 1` & `PARENT_SLOT = next_slot`,
    // computes `DOM_V7_MERKLE_COMPRESS` -> stores `NODE_H/LVL/IDX/USED` at `next_slot`.
    // Outputs: `RET0 = par_lvl`, `RET1 = par_idx`, and updates `MEM[ARG1]` (new `active_cnt`)!
    // Uses `lay.t[15..19]` as internal scratch (callers avoid `t[15..19]` across this call).
    pb.label("sub_h3_b2_merkle_step");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(lay.t[15]); // par_slot
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(lay.t[16]); // active_cnt_addr? Pass value in ARG1, return updated in t[16] -> write back!
    pb.load_abs(ram::ARG2);
    pb.store_r0_abs(lay.t[17]); // top

    pb.read_wit_scalar();
    pb.beq_imm(0, "h3_ms_k0");
    pb.beq_imm(1, "h3_ms_k1");
    pb.beq_imm(2, "h3_ms_k2");
    pb.jmp(fail_label);

    // kind == 0: both children computed (`sa`, `sb`)
    pb.label("h3_ms_k0");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[18]); // sa
    emit_assert_lt_addr(pb, lay.t[18], lay.t[15]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[19]); // sb
    emit_assert_lt_addr(pb, lay.t[19], lay.t[15]);
    // Both unused:
    emit_load_idx(pb, lay.node_used, lay.t[18]);
    pb.bne_imm(0, fail_label);
    emit_load_idx(pb, lay.node_used, lay.t[19]);
    pb.bne_imm(0, fail_label);
    pb.movi(1);
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[18], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[19], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.parent_slot, lay.t[18], lay.t[15]);
    emit_store_r0_idx_from(pb, lay.parent_slot, lay.t[19], lay.t[15]);
    // Same level `< top`:
    emit_load_idx(pb, lay.node_lvl, lay.t[18]);
    pb.store_r0_abs(std_ram::S1); // lvl
    emit_assert_lt_addr(pb, std_ram::S1, lay.t[17]);
    emit_load_idx(pb, lay.node_lvl, lay.t[19]);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S1);
    pb.bne(2, fail_label);
    // `idx_a` even & `idx_b == idx_a + 1`:
    emit_load_idx(pb, lay.node_idx, lay.t[18]);
    pb.store_r0_abs(std_ram::S2); // idx_a
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = par_idx
    pb.bne_imm(0, fail_label);
    pb.mov_to_r0(1);
    pb.store_r0_abs(ram::RET1); // par_idx
    emit_load_idx(pb, lay.node_idx, lay.t[19]);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S2);
    pb.addi(1);
    pb.bne(2, fail_label);
    // Compress `NODE_H[sa]` & `NODE_H[sb]` under `DOM_V7_MERKLE_COMPRESS` (`is_v7 = true`):
    emit_load_idx(pb, lay.node_h, lay.t[18]);
    pb.store_r0_abs(std_ram::S3);
    emit_load_idx(pb, lay.node_h, lay.t[19]);
    pb.store_r0_abs(std_ram::S4);
    pb.emit_b2_merkle_node_clean(std_ram::S3, std_ram::S4, std_ram::S5, true);
    // Decrement `active_cnt` by 1:
    pb.load_abs(lay.t[16]);
    pb.subi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("h3_ms_finish");

    // kind == 1: left computed `sa`, right witness `SIB_LIMBS`
    pb.label("h3_ms_k1");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[18]);
    emit_assert_lt_addr(pb, lay.t[18], lay.t[15]);
    pb.movi(lay.sib_limbs);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");
    emit_load_idx(pb, lay.node_used, lay.t[18]);
    pb.bne_imm(0, fail_label);
    pb.movi(1);
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[18], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.parent_slot, lay.t[18], lay.t[15]);
    emit_load_idx(pb, lay.node_lvl, lay.t[18]);
    pb.store_r0_abs(std_ram::S1);
    emit_assert_lt_addr(pb, std_ram::S1, lay.t[17]);
    emit_load_idx(pb, lay.node_idx, lay.t[18]);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.bne_imm(0, fail_label); // left child MUST be even!
    pb.mov_to_r0(1);
    pb.store_r0_abs(ram::RET1);
    emit_load_idx(pb, lay.node_h, lay.t[18]);
    pb.store_r0_abs(std_ram::S3);
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(std_ram::S5);
    pb.scale_r0(8, 0);
    pb.store_r0_abs(std_ram::S6);
    pb.emit_b2_feed_state_clean(std_ram::S6, 0, std_ram::S3);
    for p in 0..4u64 {
        pb.emit_feed_u32_pair_from_addrs(
            std_ram::S6,
            4 + p,
            lay.sib_limbs + 4 * p,
            lay.sib_limbs + 4 * p + 1,
            lay.sib_limbs + 4 * p + 2,
            lay.sib_limbs + 4 * p + 3,
        );
    }
    pb.emit_b2_compress_init_clean(
        std_ram::S5,
        Ok(128),
        true,
        true,
        Ok(DOM_V7_MERKLE_COMPRESS as u64),
    );
    pb.jmp("h3_ms_finish");

    // kind == 2: left witness `SIB_LIMBS`, right computed `sa`
    pb.label("h3_ms_k2");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[18]);
    emit_assert_lt_addr(pb, lay.t[18], lay.t[15]);
    pb.movi(lay.sib_limbs);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");
    emit_load_idx(pb, lay.node_used, lay.t[18]);
    pb.bne_imm(0, fail_label);
    pb.movi(1);
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[18], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.parent_slot, lay.t[18], lay.t[15]);
    emit_load_idx(pb, lay.node_lvl, lay.t[18]);
    pb.store_r0_abs(std_ram::S1);
    emit_assert_lt_addr(pb, std_ram::S1, lay.t[17]);
    emit_load_idx(pb, lay.node_idx, lay.t[18]);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.bne_imm(1, fail_label); // right child MUST be odd!
    pb.mov_to_r0(1);
    pb.store_r0_abs(ram::RET1);
    emit_load_idx(pb, lay.node_h, lay.t[18]);
    pb.store_r0_abs(std_ram::S3);
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(std_ram::S5);
    pb.scale_r0(8, 0);
    pb.store_r0_abs(std_ram::S6);
    for p in 0..4u64 {
        pb.emit_feed_u32_pair_from_addrs(
            std_ram::S6,
            p,
            lay.sib_limbs + 4 * p,
            lay.sib_limbs + 4 * p + 1,
            lay.sib_limbs + 4 * p + 2,
            lay.sib_limbs + 4 * p + 3,
        );
    }
    pb.emit_b2_feed_state_clean(std_ram::S6, 4, std_ram::S3);
    pb.emit_b2_compress_init_clean(
        std_ram::S5,
        Ok(128),
        true,
        true,
        Ok(DOM_V7_MERKLE_COMPRESS as u64),
    );

    // Finalize node metadata at `par_slot = lay.t[15]`:
    pb.label("h3_ms_finish");
    pb.load_abs(std_ram::S1);
    pb.addi(1);
    pb.store_r0_abs(ram::RET0); // par_lvl = lvl + 1
    emit_store_r0_idx_from(pb, lay.node_h, lay.t[15], std_ram::S5);
    emit_store_r0_idx_from(pb, lay.node_lvl, lay.t[15], ram::RET0);
    emit_store_r0_idx_from(pb, lay.node_idx, lay.t[15], ram::RET1);
    pb.movi(0);
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[15], std_ram::S0);
    pb.load_abs(lay.t[16]);
    pb.store_r0_abs(ram::ARG1); // return updated `active_cnt` in `ARG1`!
    pb.emit_pop_ra_and_ret();
}

/* ============================================================================
 * Phase 1: Decode, Validate & Authenticate Protocol `v7` `System` VK
 * ============================================================================ */

fn emit_phase1_system_vk(
    pb: &mut ProgramBuilder,
    lay: &Hop3RamLayout,
    enforce_cdhz25_floor: bool,
    fail_label: &str,
) {
    // Read `lb, lfp, mla, nq, cpow, qpow, n_circ`:
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.p_lb);
    emit_assert_lt_imm(pb, lay.p_lb, 33);
    pb.load_abs(lay.p_lb);
    pb.beq_imm(0, fail_label);

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.p_lfp);
    emit_assert_lt_imm(pb, lay.p_lfp, 17);
    // `log_fin_h = lfp + lb <= 32`, `fin_poly_len = 2^lfp <= max_final_poly`:
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.p_lfp);
    pb.add_r(2);
    pb.store_r0_abs(lay.p_log_fin_h);
    emit_assert_le_imm(pb, lay.p_log_fin_h, 32);
    emit_load_idx(pb, lay.pow2_u64, lay.p_lfp);
    pb.store_r0_abs(lay.p_fin_poly_len);
    emit_assert_le_imm(pb, lay.p_fin_poly_len, lay.max_final_poly);

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.p_mla);
    pb.beq_imm(0, fail_label);
    emit_assert_le_imm(pb, lay.p_mla, 4); // max_log_arity <= 4 (`arity <= 16`)!

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.p_nq);
    pb.beq_imm(0, fail_label);
    emit_assert_le_imm(pb, lay.p_nq, lay.max_queries);

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.p_cpow);
    emit_assert_le_imm(pb, lay.p_cpow, 32);

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.p_qpow);
    emit_assert_le_imm(pb, lay.p_qpow, 32);

    if enforce_cdhz25_floor {
        // Strict `PureVerifierV7.meetsCdhz25FloorFri`:
        // `cpow == 0 && qpow == 28 && lfp == 8 && ((lb==3 && mla in {3,4} && nq>=187) || (lb==4 && mla in {3,4} && nq>=142) || (lb==4 && mla==3 && nq==136))`
        pb.load_abs(lay.p_cpow);
        pb.bne_imm(0, fail_label);
        pb.load_abs(lay.p_qpow);
        pb.bne_imm(28, fail_label);
        pb.load_abs(lay.p_lfp);
        pb.bne_imm(8, fail_label);
        pb.load_abs(lay.p_lb);
        pb.beq_imm(3, "cdhz_lb3");
        pb.beq_imm(4, "cdhz_lb4");
        pb.jmp(fail_label);
        pb.label("cdhz_lb3");
        pb.load_abs(lay.p_mla);
        pb.beq_imm(3, "cdhz_lb3_nq");
        pb.beq_imm(4, "cdhz_lb3_nq");
        pb.jmp(fail_label);
        pb.label("cdhz_lb3_nq");
        pb.movi(187);
        pb.store_r0_abs(ram::ARG0);
        pb.load_abs(lay.p_nq);
        pb.addi(1);
        pb.store_r0_abs(ram::ARG1);
        pb.jal("sub_assert_u32_lt");
        pb.jmp("cdhz_ok");
        pb.label("cdhz_lb4");
        pb.load_abs(lay.p_mla);
        pb.beq_imm(3, "cdhz_lb4_m3");
        pb.beq_imm(4, "cdhz_lb4_m4");
        pb.jmp(fail_label);
        pb.label("cdhz_lb4_m3");
        pb.load_abs(lay.p_nq);
        pb.beq_imm(136, "cdhz_ok");
        pb.label("cdhz_lb4_m4");
        pb.movi(142);
        pb.store_r0_abs(ram::ARG0);
        pb.load_abs(lay.p_nq);
        pb.addi(1);
        pb.store_r0_abs(ram::ARG1);
        pb.jal("sub_assert_u32_lt");
        pb.label("cdhz_ok");
    }

    // `n_circ` (`1 <= n_circ <= max_circ`):
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.n_circ);
    pb.beq_imm(0, fail_label);
    emit_assert_le_imm(pb, lay.n_circ, lay.max_circ);

    // Cursor accumulators: `t[0]=ci`, `t[1]=node_cur`, `t[2]=const_cur`, `t[3]=zero_cur`, `t[4]=lkp_cur`, `t[5]=lkp_arg_cur`, `t[6]=ranked_prep`:
    for &tk in lay.t.iter().take(7) {
        pb.movi(0);
        pb.store_r0_abs(tk);
    }

    pb.label("p1_circ_loop");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p1_circ_done");

    // Read `main_w, prep_w, prep_h, max_deg, lkp_gsize, node_len, lkp_pref`:
    pb.read_wit_scalar();
    pb.beq_imm(0, fail_label);
    pb.store_r0_abs(lay.t[7]);
    emit_assert_le_imm(pb, lay.t[7], lay.max_width);
    emit_store_cm(pb, lay, lay.t[0], CM_MAIN_W, lay.t[7]);

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[8]); // prep_w
    emit_assert_le_imm(pb, lay.t[8], lay.max_width);
    emit_store_cm(pb, lay, lay.t[0], CM_PREP_W, lay.t[8]);

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[9]); // prep_h
    emit_store_cm(pb, lay, lay.t[0], CM_PREP_H, lay.t[9]);
    // Validate `prep_h == 0 <=> prep_w == 0`, else power of 2 + assign `prep_idx` & `prep_log_h`:
    pb.load_abs(lay.t[9]);
    pb.bne_imm(0, "p1_has_prep_c");
    pb.load_abs(lay.t[8]);
    pb.bne_imm(0, fail_label);
    pb.movi(0xFFFF);
    pb.store_r0_abs(lay.t[10]);
    emit_store_cm(pb, lay, lay.t[0], CM_PREP_IDX, lay.t[10]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[10]);
    emit_store_cm(pb, lay, lay.t[0], CM_PREP_LOG_H, lay.t[10]);
    pb.jmp("p1_prep_c_ok");
    pb.label("p1_has_prep_c");
    pb.load_abs(lay.t[8]);
    pb.beq_imm(0, fail_label);
    pb.load_abs(lay.t[9]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_log2_pow2");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[10]);
    emit_store_cm(pb, lay, lay.t[0], CM_PREP_LOG_H, lay.t[10]);
    emit_store_cm(pb, lay, lay.t[0], CM_PREP_IDX, lay.t[6]);
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[6]);
    pb.label("p1_prep_c_ok");

    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[10]); // max_deg
    emit_assert_lt_imm(pb, lay.t[10], 1024);
    emit_store_cm(pb, lay, lay.t[0], CM_MAX_DEG, lay.t[10]);
    // Compute `qd = max_deg <= 2 ? 1 : (max_deg - 1).next_power_of_two()`, assert `qd <= 2^lb`:
    pb.movi(1);
    pb.store_r0_abs(lay.t[11]); // qd = 1
    pb.load_abs(lay.t[10]);
    pb.beq_imm(0, "p1_qd_done");
    pb.beq_imm(1, "p1_qd_done");
    pb.beq_imm(2, "p1_qd_done");
    pb.subi(1);
    pb.store_r0_abs(lay.t[12]); // target = max_deg - 1
    pb.label("p1_qd_loop");
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_qd_done");
    pb.load_abs(lay.t[11]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p1_qd_loop");
    pb.label("p1_qd_done");
    emit_store_cm(pb, lay, lay.t[0], CM_QD, lay.t[11]);
    emit_load_idx(pb, lay.pow2_u64, lay.p_lb);
    pb.store_r0_abs(lay.t[12]);
    emit_assert_le_addr(pb, lay.t[11], lay.t[12]);
    // Also `qd * 5 <= max_width`:
    pb.load_abs(lay.t[11]);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[12]);
    emit_assert_le_imm(pb, lay.t[12], lay.max_width);

    // `lkp_gsize` (`1..=8`):
    pb.read_wit_scalar();
    pb.beq_imm(0, fail_label);
    pb.store_r0_abs(lay.t[10]);
    emit_assert_le_imm(pb, lay.t[10], 8);
    emit_store_cm(pb, lay, lay.t[0], CM_LKP_GSIZE, lay.t[10]);

    // `node_len`, `lkp_pref <= node_len`, `node_cur + node_len <= max_nodes`:
    emit_store_cm(pb, lay, lay.t[0], CM_NODE_OFF, lay.t[1]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[10]); // node_len
    emit_store_cm(pb, lay, lay.t[0], CM_NODE_LEN, lay.t[10]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    emit_assert_le_imm(pb, lay.t[11], lay.max_nodes);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[11]); // lkp_pref
    emit_assert_le_addr(pb, lay.t[11], lay.t[10]);
    emit_store_cm(pb, lay, lay.t[0], CM_LKP_PREF, lay.t[11]);

    // Read `node_len` nodes, checking topological bounds & computing degree `deg` (`t[12]=i`):
    // NOTE: we check `col < stage2_width` AFTER reading `lkp_len` (since `stage2_width` depends on `lkp_len`!).
    // Actually we validate `stage2_width` cleanly in a tiny pass right after reading `lkp_len`!
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]); // i = 0..node_len
    pb.label("p1_nd_loop");
    emit_load_cm(pb, lay, lay.t[0], CM_NODE_LEN);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.beq(2, "p1_nd_done");

    // Check `in_pref = (i < lkp_pref)` -> `t[13]`:
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG0);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_PREF);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[13]); // in_pref

    // Read `tag` -> `t[14]`, default `a0=0, a1=0, col=0, deg=0` in `t[15..19]`:
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]);
    for &tk in lay.t.iter().skip(15) {
        pb.movi(0);
        pb.store_r0_abs(tk);
    }
    pb.load_abs(lay.t[14]);
    pb.beq_imm(0, "p1_nd_const");
    pb.beq_imm(1, "p1_nd_var");
    pb.beq_imm(2, "p1_nd_pub");
    pb.beq_imm(3, "p1_nd_fl");
    pb.beq_imm(4, "p1_nd_fl");
    pb.beq_imm(5, "p1_nd_trans");
    pb.beq_imm(6, "p1_nd_addsub");
    pb.beq_imm(7, "p1_nd_addsub");
    pb.beq_imm(8, "p1_nd_mul");
    pb.beq_imm(9, "p1_nd_neg");
    pb.jmp(fail_label);

    // tag 0: Const(v) -> store `v` into `const_pool[t[2]++]`, `a0 = idx`, `deg = 0`
    pb.label("p1_nd_const");
    emit_assert_lt_imm(pb, lay.t[2], lay.max_consts);
    pb.read_wit_scalar();
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.const_pool, lay.t[2], std_ram::S0);
    pb.load_abs(lay.t[2]);
    pb.store_r0_abs(lay.t[15]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[2]);
    pb.jmp("p1_nd_pack");

    // tag 1: Var { source (0..2), next (0..1), col }, `deg = 1`
    pb.label("p1_nd_var");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[15]); // source
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[16]); // next
    pb.beq_imm(0, "p1_nv_nxt_ok");
    pb.beq_imm(1, "p1_nv_nxt_ok");
    pb.jmp(fail_label);
    pb.label("p1_nv_nxt_ok");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[17]); // col
    pb.movi(1);
    pb.store_r0_abs(lay.t[18]); // deg = 1
    pb.load_abs(lay.t[15]);
    pb.beq_imm(0, "p1_nv_s0");
    pb.beq_imm(1, "p1_nv_s1");
    pb.beq_imm(2, "p1_nv_s2");
    pb.jmp(fail_label);
    pb.label("p1_nv_s0");
    emit_load_cm(pb, lay, lay.t[0], CM_PREP_W);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[17], std_ram::S0);
    pb.jmp("p1_nd_pack");
    pb.label("p1_nv_s1");
    emit_load_cm(pb, lay, lay.t[0], CM_MAIN_W);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[17], std_ram::S0);
    pb.jmp("p1_nd_pack");
    pb.label("p1_nv_s2");
    pb.load_abs(lay.t[13]);
    pb.bne_imm(0, fail_label); // Stage2 forbidden in lookup_prefix!
    pb.jmp("p1_nd_pack");

    // tag 2: Public(idx < 20), forbidden in lookup_prefix, `deg = 0`
    pb.label("p1_nd_pub");
    pb.load_abs(lay.t[13]);
    pb.bne_imm(0, fail_label);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[15]);
    emit_assert_lt_imm(pb, lay.t[15], 20);
    pb.jmp("p1_nd_pack");

    // tag 3, 4: IsFirstRow / IsLastRow, forbidden in lookup_prefix, `deg = 1`
    pb.label("p1_nd_fl");
    pb.load_abs(lay.t[13]);
    pb.bne_imm(0, fail_label);
    pb.movi(1);
    pb.store_r0_abs(lay.t[18]);
    pb.jmp("p1_nd_pack");

    // tag 5: IsTransition, forbidden in lookup_prefix, `deg = 0`
    pb.label("p1_nd_trans");
    pb.load_abs(lay.t[13]);
    pb.bne_imm(0, fail_label);
    pb.jmp("p1_nd_pack");

    // tag 6, 7: Add / Sub(a, b < i), `deg = max(deg[a], deg[b])`
    pb.label("p1_nd_addsub");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[15]);
    emit_assert_lt_addr(pb, lay.t[15], lay.t[12]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[16]);
    emit_assert_lt_addr(pb, lay.t[16], lay.t[12]);
    // deg_a -> S0, deg_b -> S1:
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(std_ram::S1);
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S1);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_nas_a");
    pb.load_abs(std_ram::S1);
    pb.store_r0_abs(lay.t[18]);
    pb.jmp("p1_nd_pack");
    pb.label("p1_nas_a");
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(lay.t[18]);
    pb.jmp("p1_nd_pack");

    // tag 8: Mul(a, b < i), `deg = deg[a] + deg[b]`
    pb.label("p1_nd_mul");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[15]);
    emit_assert_lt_addr(pb, lay.t[15], lay.t[12]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[16]);
    emit_assert_lt_addr(pb, lay.t[16], lay.t[12]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S0);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[18]);
    // P1-1: prevent mod-`p` degree wraparound (`p + 2 == 2 mod p` in <=98 nodes)!
    emit_assert_lt_imm(pb, lay.t[18], 1024);
    pb.jmp("p1_nd_pack");

    // tag 9: Neg(a < i), `deg = deg[a]`
    pb.label("p1_nd_neg");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[15]);
    emit_assert_lt_addr(pb, lay.t[15], lay.t[12]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(lay.t[18]);

    // Pack `[tag=t14, a0=t15, a1=t16, col=t17, deg=t18]` into `node_meta[t1 + t12]`:
    pb.label("p1_nd_pack");
    pb.load_abs(lay.t[18]);
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S0);
    for &src in &[lay.t[17], lay.t[16], lay.t[15], lay.t[14]] {
        pb.load_abs(src);
        pb.mov_from_r0(2);
        pb.load_abs(std_ram::S0);
        pb.mov_to_r0(2);
        pb.ext5_mul_x_add_r0();
        pb.store_abs(std_ram::S0);
    }
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S1);
    emit_store_idx_from(pb, lay.node_meta, std_ram::S1, std_ram::S0);

    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p1_nd_loop");
    pb.label("p1_nd_done");

    // Read `zeros` and compute `user_max` (`t[13]`):
    emit_store_cm(pb, lay, lay.t[0], CM_ZERO_OFF, lay.t[3]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[10]); // zero_len
    emit_store_cm(pb, lay, lay.t[0], CM_ZERO_LEN, lay.t[10]);
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_zeros);
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]); // z_i
    pb.store_r0_abs(lay.t[13]); // user_max = 0
    pb.label("p1_z_loop");
    pb.load_abs(lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.beq(2, "p1_z_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // z
    emit_load_cm(pb, lay, lay.t[0], CM_NODE_LEN);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[14], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.zeros, lay.t[3], lay.t[14]);
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    // `user_max = max(user_max, deg[z])`:
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(lay.t[15]);
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_z_keep");
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(lay.t[13]);
    pb.label("p1_z_keep");
    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p1_z_loop");
    pb.label("p1_z_done");
    emit_store_cm(pb, lay, lay.t[0], CM_USER_MAX, lay.t[13]);

    // Read `lookups`:
    emit_store_cm(pb, lay, lay.t[0], CM_LKP_OFF, lay.t[4]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[10]); // lkp_len
    emit_store_cm(pb, lay, lay.t[0], CM_LKP_LEN, lay.t[10]);
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_lookups);
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]);
    pb.label("p1_lk_loop");
    pb.load_abs(lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.beq(2, "p1_lk_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // mult_node < lkp_pref
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_PREF);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[14], std_ram::S0);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[15]); // arg_len
    pb.load_abs(lay.t[5]);
    pb.store_r0_abs(lay.t[16]); // arg_off
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_lkp_args);
    // Pack `[mult_node, arg_off, arg_len, 0, 0]` into `lkp_meta[t4++]`:
    pb.load_abs(lay.t[15]);
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S0);
    for &src in &[lay.t[16], lay.t[14]] {
        pb.load_abs(src);
        pb.mov_from_r0(2);
        pb.load_abs(std_ram::S0);
        pb.mov_to_r0(2);
        pb.ext5_mul_x_add_r0();
        pb.store_abs(std_ram::S0);
    }
    emit_store_idx_from(pb, lay.lkp_meta, lay.t[4], std_ram::S0);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    // Read `arg_len` args:
    pb.movi(0);
    pb.store_r0_abs(lay.t[17]);
    pb.label("p1_lka_loop");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.beq(2, "p1_lka_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[18]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_PREF);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[18], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.lkp_args, lay.t[5], lay.t[18]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[17]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p1_lka_loop");
    pb.label("p1_lka_done");
    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p1_lk_loop");
    pb.label("p1_lk_done");

    // Compute `s2_w = max(1, ceil(lkp_len / gsize)) * 5` (`t[14]`) and verify all Stage2 node cols `< s2_w`:
    pb.movi(1);
    pb.store_r0_abs(lay.t[11]); // groups = 1
    pb.load_abs(lay.t[10]); // lkp_len
    pb.beq_imm(0, "p1_s2w_ready");
    // Divide `lkp_len - 1` by `gsize` (`<= 8`) via repeated subtraction -> `groups = q + 1`:
    pb.subi(1);
    pb.store_r0_abs(std_ram::S0);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_GSIZE);
    pb.store_r0_abs(std_ram::S1);
    pb.label("p1_div_loop");
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S1);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p1_s2w_ready");
    pb.load_abs(std_ram::S1);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S0);
    pb.sub_r(2);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p1_div_loop");
    pb.label("p1_s2w_ready");
    pb.load_abs(lay.t[11]);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[14]); // s2_w
    emit_assert_le_imm(pb, lay.t[14], lay.max_width);
    // Scan circuit's nodes verifying `source==2 => col < s2_w`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]);
    pb.label("p1_s2c_loop");
    emit_load_cm(pb, lay, lay.t[0], CM_NODE_LEN);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.beq(2, "p1_s2c_done");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(0);
    pb.bne_imm(1, "p1_s2c_next");
    pb.ext5_get_limb(1);
    pb.bne_imm(2, "p1_s2c_next");
    pb.ext5_get_limb(3);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, std_ram::S0, lay.t[14]);
    pb.label("p1_s2c_next");
    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p1_s2c_loop");
    pb.label("p1_s2c_done");

    // Compute `lkp_max` across lookup chunks of size `gsize` (`t[15]` = `lkp_max`, starts at 1),
    // assert `max(user_max, lkp_max) == max_constraint_degree`!
    pb.movi(1);
    pb.store_r0_abs(lay.t[15]); // lkp_max = 1
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]); // start = 0
    pb.label("p1_lkm_chunk");
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_LEN);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_lkm_done");
    // `end = min(start + gsize, lkp_len)` -> `t[16]`:
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_GSIZE);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[16]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p1_lkm_end_ok");
    pb.load_abs(std_ram::S0);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p1_lkm_end_ok");
    // Pass 1 over `j = start..end`: compute `md[j - start]` (stored in `fri_row[0..8]`!) and `total` (`t[17]`):
    pb.movi(0);
    pb.store_r0_abs(lay.t[17]); // total = 0
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(lay.t[18]); // j = start
    pb.label("p1_lkm_p1");
    pb.load_abs(lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.beq(2, "p1_lkm_p1_done");
    // Load `lkp_meta[lkp_off + j]`:
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_OFF);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.add_r(2);
    pb.addi(lay.lkp_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // r2 = arg_len (preserved across store_r0_abs)
    pb.ext5_get_limb(1);
    pb.store_r0_abs(std_ram::S2); // arg_off
    pb.mov_to_r0(2);
    pb.store_r0_abs(std_ram::S3); // arg_len
    pb.movi(0);
    pb.store_r0_abs(lay.t[19]); // md = 0
    pb.label("p1_lkm_arg");
    pb.load_abs(std_ram::S3);
    pb.beq_imm(0, "p1_lkm_arg_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S3);
    emit_load_idx(pb, lay.lkp_args, std_ram::S2); // a_node
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[1]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(std_ram::S4);
    pb.load_abs(lay.t[19]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S4);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_lkm_arg_nxt");
    pb.load_abs(std_ram::S4);
    pb.store_r0_abs(lay.t[19]);
    pb.label("p1_lkm_arg_nxt");
    pb.load_abs(std_ram::S2);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S2);
    pb.jmp("p1_lkm_arg");
    pb.label("p1_lkm_arg_done");
    // Store `md` into `fri_row[j - start]`, `total += md`:
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.sub_r(2);
    pb.store_r0_abs(std_ram::S2);
    emit_store_r0_idx_from(pb, lay.fri_row, std_ram::S2, lay.t[19]);
    pb.load_abs(lay.t[19]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[17]);
    // P1-1: guard `total += md` against mod-`p` wraparound!
    emit_assert_lt_imm(pb, lay.t[17], 1024);
    pb.load_abs(lay.t[18]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[18]);
    pb.jmp("p1_lkm_p1");
    pb.label("p1_lkm_p1_done");

    // `lkp_max = max(lkp_max, total + 1)`:
    pb.load_abs(lay.t[17]);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S2);
    // P1-1: guard `total + 1 < 1024`!
    emit_assert_lt_imm(pb, std_ram::S2, 1024);
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S2);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_lkm_p2_init");
    pb.load_abs(std_ram::S2);
    pb.store_r0_abs(lay.t[15]);
    pb.label("p1_lkm_p2_init");
    // Pass 2: for `j = start..end`, `cand = deg[mult] + (total - md[j - start])`:
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(lay.t[18]);
    pb.label("p1_lkm_p2");
    pb.load_abs(lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.beq(2, "p1_lkm_p2_done");
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_OFF);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.add_r(2);
    pb.addi(lay.lkp_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(0); // mult_node
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[1]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(4);
    pb.store_r0_abs(std_ram::S2); // deg[mult]
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.sub_r(2);
    pb.store_r0_abs(std_ram::S3);
    emit_load_idx(pb, lay.fri_row, std_ram::S3); // md
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.sub_r(2); // total - md
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S2);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S4); // cand
    // P1-1: guard `deg[mult] + (total - md) < 1024`!
    emit_assert_lt_imm(pb, std_ram::S4, 1024);
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(std_ram::S4);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_lkm_p2_nxt");
    pb.load_abs(std_ram::S4);
    pb.store_r0_abs(lay.t[15]);
    pb.label("p1_lkm_p2_nxt");
    pb.load_abs(lay.t[18]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[18]);
    pb.jmp("p1_lkm_p2");
    pb.label("p1_lkm_p2_done");
    pb.load_abs(lay.t[16]);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p1_lkm_chunk");
    pb.label("p1_lkm_done");

    // Assert `max(user_max = t[13], lkp_max = t[15]) == max_deg`!
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p1_md_u");
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(std_ram::S0);
    pb.jmp("p1_md_chk");
    pb.label("p1_md_u");
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(std_ram::S0);
    pb.label("p1_md_chk");
    emit_load_cm(pb, lay, lay.t[0], CM_MAX_DEG);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S0);
    pb.bne(2, fail_label);

    // Advance `node_cur += node_len`, `ci += 1`:
    emit_load_cm(pb, lay, lay.t[0], CM_NODE_LEN);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[1]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[1]);
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p1_circ_loop");
    pb.label("p1_circ_done");

    // Read `has_prep` (`0` or `1`, must equal `(ranked_prep > 0)`!) & optional `PREP_COMMIT`:
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.has_prep);
    pb.beq_imm(0, "p1_no_prep");
    pb.beq_imm(1, "p1_yes_prep");
    pb.jmp(fail_label);
    pb.label("p1_no_prep");
    pb.load_abs(lay.t[6]);
    pb.bne_imm(0, fail_label);
    pb.jmp("p1_vk_hash");
    pb.label("p1_yes_prep");
    pb.load_abs(lay.t[6]);
    pb.beq_imm(0, fail_label);
    pb.movi(lay.prep_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");

    // Stream EXACT `v7VkDigestPreimage` into `BLAKE2b-512(DOM_V7_VK)` -> assert `== PUB_INNER_VK`!
    pb.label("p1_vk_hash");
    pb.movi(DOM_V7_VK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    emit_b2_push_val_imm(pb, 5);
    emit_b2_push_byte_imm(pb, 1);
    emit_b2_push_val_imm(pb, 3);
    emit_b2_push_val_addr(pb, lay.n_circ);

    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // ci
    pb.label("p1_vh_circ");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p1_vh_done");

    // Compute `s2_w` -> `t[1]` and `constraint_count = zero_len + s2_w` -> `t[2]`:
    pb.movi(1);
    pb.store_r0_abs(lay.t[1]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_LEN);
    pb.beq_imm(0, "p1_vh_s2ok");
    pb.subi(1);
    pb.store_r0_abs(lay.t[3]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_GSIZE);
    pb.store_r0_abs(lay.t[4]);
    pb.label("p1_vh_div");
    pb.load_abs(lay.t[3]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[4]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p1_vh_s2ok");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[3]);
    pb.load_abs(lay.t[1]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[1]);
    pb.jmp("p1_vh_div");
    pb.label("p1_vh_s2ok");
    pb.load_abs(lay.t[1]);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[1]); // s2_w
    emit_load_cm(pb, lay, lay.t[0], CM_ZERO_LEN);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[1]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[2]); // constraint_count

    for &f in &[CM_MAIN_W, CM_PREP_W, CM_PREP_H, CM_LKP_LEN] {
        emit_load_cm(pb, lay, lay.t[0], f);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_val");
    }
    emit_b2_push_val_addr(pb, lay.t[1]); // s2_w
    emit_b2_push_val_imm(pb, 20);        // num_publics
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_GSIZE);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    emit_b2_push_val_addr(pb, lay.t[2]); // constraint_count
    emit_load_cm(pb, lay, lay.t[0], CM_MAX_DEG);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_PREF);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    emit_load_cm(pb, lay, lay.t[0], CM_USER_MAX);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    emit_load_cm(pb, lay, lay.t[0], CM_NODE_LEN);
    pb.store_r0_abs(lay.t[3]); // node_len
    emit_b2_push_val_addr(pb, lay.t[3]);
    emit_load_cm(pb, lay, lay.t[0], CM_NODE_OFF);
    pb.store_r0_abs(lay.t[4]); // node_off

    // Stream all nodes of circuit `ci`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[5]);
    pb.label("p1_vh_nd");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.beq(2, "p1_vh_nd_done");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(lay.t[6]); // packed node
    pb.ext5_get_limb(0);
    pb.store_r0_abs(lay.t[7]); // tag
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.load_abs(lay.t[7]);
    pb.beq_imm(0, "p1_vhn_0");
    pb.beq_imm(1, "p1_vhn_1");
    pb.beq_imm(2, "p1_vhn_2");
    pb.beq_imm(3, "p1_vhn_nxt");
    pb.beq_imm(4, "p1_vhn_nxt");
    pb.beq_imm(5, "p1_vhn_nxt");
    pb.beq_imm(9, "p1_vhn_9");
    // 6, 7, 8: u32(a), u32(b)
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(2);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.jmp("p1_vhn_nxt");
    pb.label("p1_vhn_0");
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[8]);
    emit_load_idx(pb, lay.const_pool, lay.t[8]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    pb.jmp("p1_vhn_nxt");
    pb.label("p1_vhn_1");
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(2);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(3);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.jmp("p1_vhn_nxt");
    pb.label("p1_vhn_2");
    pb.label("p1_vhn_9");
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.label("p1_vhn_nxt");
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.jmp("p1_vh_nd");
    pb.label("p1_vh_nd_done");

    // Stream `zeros`:
    emit_load_cm(pb, lay, lay.t[0], CM_ZERO_LEN);
    pb.store_r0_abs(lay.t[3]);
    emit_b2_push_val_addr(pb, lay.t[3]);
    emit_load_cm(pb, lay, lay.t[0], CM_ZERO_OFF);
    pb.store_r0_abs(lay.t[4]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[5]);
    pb.label("p1_vh_z");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.beq(2, "p1_vh_z_done");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.addi(lay.zeros);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.jmp("p1_vh_z");
    pb.label("p1_vh_z_done");

    // Stream `lookups`:
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_LEN);
    pb.store_r0_abs(lay.t[3]);
    emit_b2_push_val_addr(pb, lay.t[3]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_OFF);
    pb.store_r0_abs(lay.t[4]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[5]);
    pb.label("p1_vh_lk");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.beq(2, "p1_vh_lk_done");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.addi(lay.lkp_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(lay.t[6]);
    pb.ext5_get_limb(0);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le"); // mult
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(2);
    pb.store_r0_abs(lay.t[7]); // arg_len
    emit_b2_push_val_addr(pb, lay.t[7]);
    pb.load_abs(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[8]); // arg_off
    pb.movi(0);
    pb.store_r0_abs(lay.t[9]);
    pb.label("p1_vh_lka");
    pb.load_abs(lay.t[7]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
    pb.beq(2, "p1_vh_lka_done");
    pb.load_abs(lay.t[8]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
    pb.add_r(2);
    pb.addi(lay.lkp_args);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.load_abs(lay.t[9]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[9]);
    pb.jmp("p1_vh_lka");
    pb.label("p1_vh_lka_done");
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.jmp("p1_vh_lk");
    pb.label("p1_vh_lk_done");

    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p1_vh_circ");
    pb.label("p1_vh_done");

    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[0]);
    pb.emit_assert_b2_eq_limbs(lay.t[0], lay.pub_inner_vk, fail_label);
}

/* ============================================================================
 * Phase 2 & 3: BatchPreamble, Claim Digest Auth, V7BatchChallenger, Pinning, LogUp
 * ============================================================================ */

fn emit_phase2_and_3_preamble_and_challenger(
    pb: &mut ProgramBuilder,
    lay: &Hop3RamLayout,
    fail_label: &str,
) {
    // --- Phase 2: Read `BatchPreamble` & hash flattened claims -> assert `== PUB_CLAIM_DIG`! ---
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.n_shards);
    pb.beq_imm(0, fail_label);
    emit_assert_le_imm(pb, lay.n_shards, HOP3_MAX_SHARDS as u64);

    // `t[0]=s`, `t[1]=claim_cur`, `t[2]=claim_val_cur`
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]);
    pb.store_r0_abs(lay.t[1]);
    pb.store_r0_abs(lay.t[2]);
    pb.label("p2_sh_loop");
    pb.load_abs(lay.n_shards);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p2_sh_done");

    // `t[3] = s * max_circ` (base for `hdr_active` / `hdr_log_deg`), `t[4] = n_act = 0`:
    pb.load_abs(lay.t[0]);
    pb.scale_r0(lay.max_circ as u8, 0);
    pb.store_r0_abs(lay.t[3]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[4]); // n_act
    pb.store_r0_abs(lay.t[5]); // ci
    pb.label("p2_act_loop");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.beq(2, "p2_act_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[6]);
    pb.beq_imm(0, "p2_act_ok");
    pb.beq_imm(1, "p2_act_inc");
    pb.jmp(fail_label);
    pb.label("p2_act_inc");
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.label("p2_act_ok");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[7]);
    emit_store_r0_idx_from(pb, lay.hdr_active, lay.t[7], lay.t[6]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.jmp("p2_act_loop");
    pb.label("p2_act_done");
    pb.load_abs(lay.t[4]);
    pb.beq_imm(0, fail_label); // every shard MUST have >= 1 active circuit!
    emit_store_r0_idx_from(pb, lay.hdr_n_act, lay.t[0], lay.t[4]);

    // Read `stage1_commit` (`16` limbs at `hdr_s1_com + 16 * s`):
    pb.load_abs(lay.t[0]);
    pb.scale_r0(16, lay.hdr_s1_com);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");

    // Read `log_degrees[0..n_act]`, checking `k + lb <= 32` & `prep_h > 0 => k == prep_log_h`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[5]); // ci
    pb.store_r0_abs(lay.t[6]); // pos
    pb.label("p2_ld_loop");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.beq(2, "p2_ld_done");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[7]);
    emit_load_idx(pb, lay.hdr_active, lay.t[7]);
    pb.beq_imm(0, "p2_ld_nxt");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[8]); // k
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_assert_le_imm(pb, lay.t[9], 32);
    emit_load_cm(pb, lay, lay.t[5], CM_PREP_H);
    pb.beq_imm(0, "p2_ld_store");
    emit_load_cm(pb, lay, lay.t[5], CM_PREP_LOG_H);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.bne(2, fail_label);
    pb.label("p2_ld_store");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[7]);
    emit_store_r0_idx_from(pb, lay.hdr_log_deg, lay.t[7], lay.t[8]);
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[6]);
    pb.label("p2_ld_nxt");
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.jmp("p2_ld_loop");
    pb.label("p2_ld_done");

    // Read shard's `claims`:
    emit_store_r0_idx_from(pb, lay.claims_off, lay.t[0], lay.t[1]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[5]); // n_claims
    emit_store_r0_idx_from(pb, lay.claims_cnt, lay.t[0], lay.t[5]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claims);
    pb.movi(0);
    pb.store_r0_abs(lay.t[6]);
    pb.label("p2_cl_loop");
    pb.load_abs(lay.t[5]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.beq(2, "p2_cl_done");
    emit_store_r0_idx_from(pb, lay.claim_argoff, lay.t[1], lay.t[2]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[7]); // cl_len
    emit_store_r0_idx_from(pb, lay.claim_arglen, lay.t[1], lay.t[7]);
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claim_vals);
    pb.movi(0);
    pb.store_r0_abs(lay.t[8]);
    pb.label("p2_clv_loop");
    pb.load_abs(lay.t[7]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.beq(2, "p2_clv_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[9]);
    emit_store_r0_idx_from(pb, lay.claim_vals, lay.t[2], lay.t[9]);
    pb.load_abs(lay.t[2]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[2]);
    pb.load_abs(lay.t[8]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[8]);
    pb.jmp("p2_clv_loop");
    pb.label("p2_clv_done");
    pb.load_abs(lay.t[1]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[1]);
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[6]);
    pb.jmp("p2_cl_loop");
    pb.label("p2_cl_done");

    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p2_sh_loop");
    pb.label("p2_sh_done");
    pb.load_abs(lay.t[2]);
    pb.store_r0_abs(lay.total_claim_vals);

    // Read `messages`:
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.n_msgs);
    emit_assert_le_imm(pb, lay.n_msgs, lay.max_msgs);
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // m
    pb.store_r0_abs(lay.t[1]); // msg_val_cur
    pb.label("p2_msg_loop");
    pb.load_abs(lay.n_msgs);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p2_msg_done");
    emit_store_r0_idx_from(pb, lay.msg_argoff, lay.t[0], lay.t[1]);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[2]); // len
    emit_store_r0_idx_from(pb, lay.msg_arglen, lay.t[0], lay.t[2]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[2]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_msg_vals);
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]);
    pb.label("p2_mv_loop");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p2_mv_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[4]);
    emit_store_r0_idx_from(pb, lay.msg_vals, lay.t[1], lay.t[4]);
    pb.load_abs(lay.t[1]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[1]);
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p2_mv_loop");
    pb.label("p2_mv_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[4]); // multiplicity
    emit_store_r0_idx_from(pb, lay.msg_mult, lay.t[0], lay.t[4]);
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p2_msg_loop");
    pb.label("p2_msg_done");

    // Hash `CLAIM_VALS[0..total_claim_vals]` under `DOM_V7_VK` -> assert `== PUB_CLAIM_DIG`!
    pb.movi(DOM_V7_VK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(lay.claim_vals);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(lay.total_claim_vals);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_b2_hash_val_slice");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[0]);
    pb.emit_assert_b2_eq_limbs(lay.t[0], lay.pub_claim_dig, fail_label);

    // --- Phase 3: Build 89B `challenger_seed` & run exact `V7BatchChallenger` shared prefix! ---
    // Prefix 33 fixed bytes: `b"multi-stark/v7" (14) || 1 (1) || 5u64 (8) || 1 (1) || 3u64 (8) || 1 (1)`
    let mut seed_prefix = Vec::with_capacity(33);
    seed_prefix.extend_from_slice(b"multi-stark/v7");
    seed_prefix.push(1u8);
    seed_prefix.extend_from_slice(&5u64.to_le_bytes());
    seed_prefix.push(1u8);
    seed_prefix.extend_from_slice(&3u64.to_le_bytes());
    seed_prefix.push(1u8); // stage_1_pinning = true
    for (i, &b) in seed_prefix.iter().enumerate() {
        pb.movi(b as u64);
        pb.store_r0_abs(lay.seed_bytes + i as u64);
    }
    // Zero bytes `33..89`, then write `lb, cap=0, lfp, mla, nq, cpow, qpow` (all `< 256` -> single low byte at `33 + 8*k`!):
    for i in 33..89u64 {
        pb.movi(0);
        pb.store_r0_abs(lay.seed_bytes + i);
    }
    for (k, &p_addr) in [lay.p_lb, lay.p_lfp, lay.p_mla, lay.p_nq, lay.p_cpow, lay.p_qpow]
        .iter()
        .enumerate()
    {
        // Note slot 1 (`cap_height = 0`) is already 0, so map indices 0 -> 0, 1..5 -> 2..6!
        let slot = if k == 0 { 0 } else { k + 1 };
        pb.load_abs(p_addr);
        pb.store_r0_abs(lay.seed_bytes + 33 + 8 * slot as u64);
    }
    pb.movi(DOM_V7_ABS_BATCH as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(DOM_V7_SQZ_BATCH as u64);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.seed_bytes);
    pb.store_r0_abs(ram::ARG2);
    pb.movi(89);
    pb.store_r0_abs(ram::ARG3);
    pb.jal("sub_ch_init_from_bytes");

    // `v7BatchInit`: observe `[5, 1, 3, PUB_INNER_VK, n_circ]` + circuit shapes + optional `PREP_COMMIT`:
    emit_v7ch_obs_val_imm(pb, 5);
    emit_v7ch_obs_val_imm(pb, 1);
    emit_v7ch_obs_val_imm(pb, 3);
    pb.movi(lay.pub_inner_vk);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_digest_limbs");
    emit_v7ch_obs_val_addr(pb, lay.n_circ);

    pb.movi(0);
    pb.store_r0_abs(lay.t[0]);
    pb.label("p3_cs_loop");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p3_cs_done");
    // Compute `s2_w` -> `t[1]`, `cc = zero_len + s2_w` -> `t[2]`:
    pb.movi(1);
    pb.store_r0_abs(lay.t[1]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_LEN);
    pb.beq_imm(0, "p3_cs_s2ok");
    pb.subi(1);
    pb.store_r0_abs(lay.t[3]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_GSIZE);
    pb.store_r0_abs(lay.t[4]);
    pb.label("p3_cs_div");
    pb.load_abs(lay.t[3]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[4]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p3_cs_s2ok");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[3]);
    pb.load_abs(lay.t[1]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[1]);
    pb.jmp("p3_cs_div");
    pb.label("p3_cs_s2ok");
    pb.load_abs(lay.t[1]);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[1]);
    emit_load_cm(pb, lay, lay.t[0], CM_ZERO_LEN);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[1]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[2]);
    emit_v7ch_obs_val_addr(pb, lay.t[2]);
    for &f in &[CM_MAX_DEG, CM_PREP_H, CM_PREP_W, CM_MAIN_W] {
        emit_load_cm(pb, lay, lay.t[0], f);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_v7ch_observe_val");
    }
    emit_v7ch_obs_val_addr(pb, lay.t[1]);
    emit_load_cm(pb, lay, lay.t[0], CM_LKP_GSIZE);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p3_cs_loop");
    pb.label("p3_cs_done");

    pb.load_abs(lay.has_prep);
    pb.beq_imm(0, "p3_obs_hdrs");
    pb.movi(lay.prep_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_digest_limbs");

    // Observe `S`, all headers, and all messages:
    pb.label("p3_obs_hdrs");
    emit_v7ch_obs_val_addr(pb, lay.n_shards);
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // s
    pb.label("p3_oh_loop");
    pb.load_abs(lay.n_shards);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p3_oh_done");
    pb.load_abs(lay.t[0]);
    pb.scale_r0(lay.max_circ as u8, 0);
    pb.store_r0_abs(lay.t[1]); // base
    pb.movi(0);
    pb.store_r0_abs(lay.t[2]); // ci
    pb.label("p3_oha_loop");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[2]);
    pb.beq(2, "p3_oha_done");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[2]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[3]);
    emit_load_idx(pb, lay.hdr_active, lay.t[3]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[2]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[2]);
    pb.jmp("p3_oha_loop");
    pb.label("p3_oha_done");

    pb.load_abs(lay.t[0]);
    pb.scale_r0(16, lay.hdr_s1_com);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_digest_limbs");

    emit_load_idx(pb, lay.hdr_n_act, lay.t[0]);
    pb.store_r0_abs(lay.t[2]); // n_act
    emit_v7ch_obs_val_addr(pb, lay.t[2]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]); // pos
    pb.label("p3_ohld_loop");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p3_ohld_done");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.hdr_log_deg, lay.t[4]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p3_ohld_loop");
    pb.label("p3_ohld_done");

    emit_load_idx(pb, lay.claims_cnt, lay.t[0]);
    pb.store_r0_abs(lay.t[2]); // n_cl
    emit_v7ch_obs_val_addr(pb, lay.t[2]);
    emit_load_idx(pb, lay.claims_off, lay.t[0]);
    pb.store_r0_abs(lay.t[3]); // cl_off
    pb.movi(0);
    pb.store_r0_abs(lay.t[4]); // i
    pb.label("p3_ohcl_loop");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.beq(2, "p3_ohcl_done");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[5]); // cl_idx
    emit_load_idx(pb, lay.claim_arglen, lay.t[5]);
    pb.store_r0_abs(lay.t[6]); // len
    emit_v7ch_obs_val_addr(pb, lay.t[6]);
    emit_load_idx(pb, lay.claim_argoff, lay.t[5]);
    pb.store_r0_abs(lay.t[7]); // voff
    pb.movi(0);
    pb.store_r0_abs(lay.t[8]);
    pb.label("p3_ohclv_loop");
    pb.load_abs(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.beq(2, "p3_ohclv_done");
    pb.load_abs(lay.t[7]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_load_idx(pb, lay.claim_vals, lay.t[9]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[8]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[8]);
    pb.jmp("p3_ohclv_loop");
    pb.label("p3_ohclv_done");
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.jmp("p3_ohcl_loop");
    pb.label("p3_ohcl_done");

    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p3_oh_loop");
    pb.label("p3_oh_done");

    // Observe `messages`:
    emit_v7ch_obs_val_addr(pb, lay.n_msgs);
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]);
    pb.label("p3_om_loop");
    pb.load_abs(lay.n_msgs);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p3_om_done");
    emit_load_idx(pb, lay.msg_arglen, lay.t[0]);
    pb.store_r0_abs(lay.t[1]);
    emit_v7ch_obs_val_addr(pb, lay.t[1]);
    emit_load_idx(pb, lay.msg_argoff, lay.t[0]);
    pb.store_r0_abs(lay.t[2]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]);
    pb.label("p3_omv_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p3_omv_done");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.msg_vals, lay.t[4]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p3_omv_loop");
    pb.label("p3_omv_done");
    emit_load_idx(pb, lay.msg_mult, lay.t[0]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p3_om_loop");
    pb.label("p3_om_done");

    // Sample `Z0`, read & observe `pinned[s][pos][col]`:
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.z0);

    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // s
    pb.store_r0_abs(lay.t[1]); // pin_cur
    pb.label("p3_pin_sh");
    pb.load_abs(lay.n_shards);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p3_pin_done");
    pb.load_abs(lay.t[0]);
    pb.scale_r0(lay.max_circ as u8, 0);
    pb.store_r0_abs(lay.t[2]); // base
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]); // ci
    pb.store_r0_abs(lay.t[4]); // pos
    pb.label("p3_pin_ci");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p3_pin_ci_done");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[5]);
    emit_load_idx(pb, lay.hdr_active, lay.t[5]);
    pb.beq_imm(0, "p3_pin_nxt");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[5]);
    emit_store_r0_idx_from(pb, lay.pinned_off, lay.t[5], lay.t[1]);
    // `pw = prep_w + main_w` (note `prep_w == 0` when `prep_idx == 0xFFFF`!):
    emit_load_cm(pb, lay, lay.t[3], CM_PREP_W);
    pb.store_r0_abs(lay.t[6]);
    emit_load_cm(pb, lay, lay.t[3], CM_MAIN_W);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[6]); // pw
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_pinned);
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p3_pin_col");
    pb.load_abs(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p3_pin_col_done");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[8]);
    emit_store_idx_from(pb, lay.pinned_vals, lay.t[1], lay.t[8]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[8]);
    pb.load_abs(lay.t[1]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[1]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p3_pin_col");
    pb.label("p3_pin_col_done");
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.label("p3_pin_nxt");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p3_pin_ci");
    pb.label("p3_pin_ci_done");
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p3_pin_sh");
    pb.label("p3_pin_done");

    // Sample `BETA`, observe `BETA`, sample `GAMMA`, save FORK point (`FORK_STATE_H`, `FORK_ROUND_ID`)!
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.beta);
    emit_v7ch_obs_ext5_addr(pb, lay.beta);
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.gamma);
    pb.load_abs(ram::CH_STATE_H);
    pb.store_r0_abs(lay.fork_state_h);
    pb.load_abs(ram::CH_ROUND_ID);
    pb.store_r0_abs(lay.fork_round_id);

    // Extract `BETA_C[0..5]` and `GAMMA_C[0..5]`:
    for j in 0..5u8 {
        pb.load_abs(lay.beta);
        pb.ext5_get_limb(j);
        pb.store_r0_abs(lay.beta_c + j as u64);
        pb.load_abs(lay.gamma);
        pb.ext5_get_limb(j);
        pb.store_r0_abs(lay.gamma_c + j as u64);
    }

    // Compute `TOTAL_LOGUP = messagesAccumulator(BETA, GAMMA, messages)`:
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(lay.total_logup);
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]);
    pb.label("p3_macc_loop");
    pb.load_abs(lay.n_msgs);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p3_macc_done");
    emit_load_idx(pb, lay.msg_argoff, lay.t[0]);
    pb.addi(lay.msg_vals);
    pb.store_r0_abs(ram::ARG0);
    emit_load_idx(pb, lay.msg_arglen, lay.t[0]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_fp_vals");
    pb.load_abs(ram::RET0);
    pb.ext5_add_abs(lay.beta);
    pb.jal("sub_ext5_inv");
    emit_load_idx(pb, lay.msg_mult, lay.t[0]);
    pb.mov_from_r0(2);
    pb.load_abs(ram::RET0);
    pb.mov_to_r0(2);
    pb.ext5_mul_r0();
    pb.ext5_add_abs(lay.total_logup);
    pb.store_abs(lay.total_logup);
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p3_macc_loop");
    pb.label("p3_macc_done");

    // Compute `HDR_SHARD_ACC[s] = claimsAccumulator(BETA, GAMMA, headers[s].claims)`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // s
    pb.label("p3_sacc_sh");
    pb.load_abs(lay.n_shards);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p3_sacc_done");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[1]); // acc = 0
    emit_load_idx(pb, lay.claims_off, lay.t[0]);
    pb.store_r0_abs(lay.t[2]);
    emit_load_idx(pb, lay.claims_cnt, lay.t[0]);
    pb.store_r0_abs(lay.t[3]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[4]);
    pb.label("p3_sacc_cl");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.beq(2, "p3_sacc_cl_done");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[5]);
    emit_load_idx(pb, lay.claim_argoff, lay.t[5]);
    pb.addi(lay.claim_vals);
    pb.store_r0_abs(ram::ARG0);
    emit_load_idx(pb, lay.claim_arglen, lay.t[5]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_fp_vals");
    pb.load_abs(ram::RET0);
    pb.ext5_add_abs(lay.beta);
    pb.jal("sub_ext5_inv");
    pb.load_abs(ram::RET0);
    pb.ext5_add_abs(lay.t[1]);
    pb.store_abs(lay.t[1]);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.jmp("p3_sacc_cl");
    pb.label("p3_sacc_cl_done");
    emit_store_idx_from(pb, lay.hdr_shard_acc, lay.t[0], lay.t[1]);
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p3_sacc_sh");
    pb.label("p3_sacc_done");
}

/* ============================================================================
 * Phase 4: Per-Shard Verification (`constraintsOk` + Tensor Multi-Arity FRI + MMCS)
 * ============================================================================ */

fn emit_phase4_shard_loop(pb: &mut ProgramBuilder, lay: &Hop3RamLayout, fail_label: &str) {
    // Keep `shard_idx` in `lay.t[0]`, `n_act` in `lay.t[1]`, `sh_base = s * max_circ` in `lay.t[2]`!
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]);
    pb.label("p4_sh_loop");
    pb.load_abs(lay.n_shards);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p4_sh_done");

    // Restore forked `V7BatchChallenger`, observe `GAMMA`, observe `shard_idx`:
    pb.load_abs(lay.fork_state_h);
    pb.store_r0_abs(ram::CH_STATE_H);
    pb.load_abs(lay.fork_round_id);
    pb.store_r0_abs(ram::CH_ROUND_ID);
    pb.movi(0);
    pb.store_r0_abs(ram::CH_DIRTY);
    pb.store_r0_abs(ram::CH_SQZ_CTR);
    pb.movi(8);
    pb.store_r0_abs(ram::CH_OUT_POS);
    emit_v7ch_obs_ext5_addr(pb, lay.gamma);
    emit_v7ch_obs_val_addr(pb, lay.t[0]);

    // Build `SHARD_ACT_CI[0..n_act]` & `CI_ACT_POS[0..n_circ]`:
    pb.load_abs(lay.t[0]);
    pb.scale_r0(lay.max_circ as u8, 0);
    pb.store_r0_abs(lay.t[2]); // sh_base
    pb.movi(0);
    pb.store_r0_abs(lay.t[1]); // pos = 0 -> becomes n_act
    pb.store_r0_abs(lay.t[3]); // ci = 0
    pb.label("p4_act_map");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p4_act_map_done");
    pb.movi(0xFFFF);
    pb.store_r0_abs(lay.t[4]);
    emit_store_r0_idx_from(pb, lay.ci_act_pos, lay.t[3], lay.t[4]);
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.hdr_active, lay.t[4]);
    pb.beq_imm(0, "p4_act_map_nxt");
    emit_store_r0_idx_from(pb, lay.shard_act_ci, lay.t[1], lay.t[3]);
    emit_store_r0_idx_from(pb, lay.ci_act_pos, lay.t[3], lay.t[1]);
    pb.load_abs(lay.t[1]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[1]);
    pb.label("p4_act_map_nxt");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p4_act_map");
    pb.label("p4_act_map_done");

    // Read & observe `stage2_commit`, `intermediate_accumulators[0..n_act]`, sample `ALPHA`,
    // read & observe `quotient_commit`, sample `ZETA`:
    pb.movi(lay.s2_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");
    pb.movi(lay.s2_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_digest_limbs");

    pb.movi(0);
    pb.store_r0_abs(lay.t[3]);
    pb.label("p4_ia_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p4_ia_done");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[4]);
    emit_store_idx_from(pb, lay.shard_interm, lay.t[3], lay.t[4]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[4]);
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p4_ia_loop");
    pb.label("p4_ia_done");

    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.alpha);

    pb.movi(lay.q_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");
    pb.movi(lay.q_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_digest_limbs");

    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.zeta);

    // Check `zetaOk` & `pinningPointOk`:
    pb.load_abs(lay.zeta);
    emit_assert_ext5_nonzero(pb, "zeta", fail_label);
    pb.load_abs(lay.z0);
    emit_assert_ext5_nonzero(pb, "z0", fail_label);
    pb.load_abs(lay.z0);
    pb.ext5_mul_abs(lay.const_inv7);
    pb.store_abs(lay.t[5]); // unshifted_z0
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]); // pos
    pb.label("p4_ptok_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p4_ptok_done");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.hdr_log_deg, lay.t[4]);
    pb.store_r0_abs(lay.t[6]); // k
    // `zeta^(2^k) != 1`:
    pb.load_abs(lay.zeta);
    pb.store_abs(ram::ARG0);
    pb.load_abs(lay.t[6]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_ext5_pow2");
    pb.load_abs(ram::RET0);
    pb.ext5_sub_abs(ram::CONST_ONE);
    emit_assert_ext5_nonzero(pb, "zpk", fail_label);
    // `z0^(2^k) != 1`:
    pb.load_abs(lay.z0);
    pb.store_abs(ram::ARG0);
    pb.load_abs(lay.t[6]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_ext5_pow2");
    pb.load_abs(ram::RET0);
    pb.ext5_sub_abs(ram::CONST_ONE);
    emit_assert_ext5_nonzero(pb, "z0pk", fail_label);
    // `unshifted_z0^(2^(k + lb)) != 1`:
    pb.load_abs(lay.t[5]);
    pb.store_abs(ram::ARG0);
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.add_r(2);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_ext5_pow2");
    pb.load_abs(ram::RET0);
    pb.ext5_sub_abs(ram::CONST_ONE);
    emit_assert_ext5_nonzero(pb, "uz0", fail_label);
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p4_ptok_loop");
    pb.label("p4_ptok_done");

    // --- Assemble `batch_mats` (`0=stage1`, `1=stage2`, `2=quotient`, `3=prep?`) & observe ALL `CLAIMED_VALS`! ---
    // `t[3]=m_cur`, `t[4]=pt_cur`, `t[5]=cl_cur`, `t[6]=n_batches`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]);
    pb.store_r0_abs(lay.t[4]);
    pb.store_r0_abs(lay.t[5]);

    // Copy commitment digests into `BAT_COM[0..3]`:
    // Batch 0 = `hdr_s1_com[s]`, Batch 1 = `s2_commit`, Batch 2 = `q_commit`, Batch 3 = `prep_commit`:
    for b_idx in 0..3u64 {
        pb.movi(0);
        pb.store_r0_abs(lay.t[7]);
        let l_loop = format!("p4_bcpy_{b_idx}");
        let l_done = format!("p4_bcpy_d_{b_idx}");
        pb.label(&l_loop);
        pb.load_abs(lay.t[7]);
        pb.beq_imm(16, &l_done);
        if b_idx == 0 {
            pb.load_abs(lay.t[0]);
            pb.scale_r0(16, lay.hdr_s1_com);
            pb.mov_from_r0(2);
            pb.load_abs(lay.t[7]);
            pb.add_r(2);
            pb.mov_from_r0(1);
            pb.load_mem(0);
        } else if b_idx == 1 {
            emit_load_idx(pb, lay.s2_commit, lay.t[7]);
        } else {
            emit_load_idx(pb, lay.q_commit, lay.t[7]);
        }
        pb.store_r0_abs(lay.t[8]);
        emit_store_r0_idx_from(pb, lay.bat_com + 16 * b_idx, lay.t[7], lay.t[8]);
        pb.load_abs(lay.t[7]);
        pb.addi(1);
        pb.store_r0_abs(lay.t[7]);
        pb.jmp(&l_loop);
        pb.label(&l_done);
    }

    // Helper closure logic emitted inline for batches 0, 1, 2, 3:
    // --- Batch 0: `stage1` (`n_act` matrices, 3 pts `[zeta, zeta*g_k, z0]`, 2 rows wit_e + 1 row pinned[pfw..]) ---
    pb.load_abs(lay.t[3]);
    pb.store_r0_abs(lay.bat_mat_start);
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // pos
    pb.label("p4_b0_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_b0_done");
    emit_assert_lt_imm(pb, lay.t[3], lay.max_mats);
    emit_store_r0_idx_from(pb, lay.act_s1_mat, lay.t[7], lay.t[3]);
    emit_load_idx(pb, lay.shard_act_ci, lay.t[7]);
    pb.store_r0_abs(lay.t[8]); // ci
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_load_idx(pb, lay.hdr_log_deg, lay.t[9]);
    pb.store_r0_abs(lay.t[10]); // k
    emit_store_r0_idx_from(pb, lay.mat_k, lay.t[3], lay.t[10]);
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]); // lh = k + lb
    emit_store_r0_idx_from(pb, lay.mat_lh, lay.t[3], lay.t[11]);
    emit_load_cm(pb, lay, lay.t[8], CM_MAIN_W);
    pb.store_r0_abs(lay.t[12]); // w = main_w
    emit_store_r0_idx_from(pb, lay.mat_w, lay.t[3], lay.t[12]);
    pb.movi(3);
    pb.store_r0_abs(lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_npts, lay.t[3], lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_pt_off, lay.t[3], lay.t[4]);
    emit_store_r0_idx_from(pb, lay.mat_cl_off, lay.t[3], lay.t[5]);
    // Store 3 points `[zeta, zeta*g_k, z0]` into `mat_pts`:
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.zeta);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.two_adic_roots, lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.zeta);
    pb.mov_to_r0(2);
    pb.ext5_mul_r0();
    pb.store_abs(lay.t[14]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.t[14]);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.z0);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    // Read `2 * w` `Ext5`s from `wit_e`, then copy `w` from `pinned_vals[pinned_off + prep_w..]`, observing all `3 * w`:
    pb.load_abs(lay.t[12]);
    pb.scale_r0(3, 0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claimed);
    pb.load_abs(lay.t[12]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[13]); // 2 * w
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b0_rd");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b0_pin");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b0_rd");
    pb.label("p4_b0_pin");
    emit_load_idx(pb, lay.pinned_off, lay.t[9]); // pinned_off[s, pos]
    pb.store_r0_abs(lay.t[13]);
    emit_load_cm(pb, lay, lay.t[8], CM_PREP_W);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[13]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[13]); // src = pinned_off + pfw
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b0_pcpy");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b0_nxt");
    emit_load_idx(pb, lay.pinned_vals, lay.t[13]);
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[13]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[13]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b0_pcpy");
    pb.label("p4_b0_nxt");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_b0_loop");
    pb.label("p4_b0_done");
    pb.load_abs(lay.t[1]);
    pb.store_r0_abs(lay.bat_mat_cnt);

    // --- Batch 1: `stage2` (`n_act` matrices, 2 pts `[zeta, zeta*g_k]`, `2 * s2_w` wit_e) ---
    pb.load_abs(lay.t[3]);
    pb.store_r0_abs(lay.bat_mat_start + 1);
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_b1_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_b1_done");
    emit_assert_lt_imm(pb, lay.t[3], lay.max_mats);
    emit_store_r0_idx_from(pb, lay.act_s2_mat, lay.t[7], lay.t[3]);
    emit_load_idx(pb, lay.shard_act_ci, lay.t[7]);
    pb.store_r0_abs(lay.t[8]);
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_load_idx(pb, lay.hdr_log_deg, lay.t[9]);
    pb.store_r0_abs(lay.t[10]);
    emit_store_r0_idx_from(pb, lay.mat_k, lay.t[3], lay.t[10]);
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    emit_store_r0_idx_from(pb, lay.mat_lh, lay.t[3], lay.t[11]);
    // Compute `s2_w` -> `t[12]`:
    pb.movi(1);
    pb.store_r0_abs(lay.t[12]);
    emit_load_cm(pb, lay, lay.t[8], CM_LKP_LEN);
    pb.beq_imm(0, "p4_b1_s2ok");
    pb.subi(1);
    pb.store_r0_abs(lay.t[13]);
    emit_load_cm(pb, lay, lay.t[8], CM_LKP_GSIZE);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b1_div");
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[14]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p4_b1_s2ok");
    pb.load_abs(lay.t[14]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[13]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[13]);
    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p4_b1_div");
    pb.label("p4_b1_s2ok");
    pb.load_abs(lay.t[12]);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[12]);
    emit_store_r0_idx_from(pb, lay.mat_w, lay.t[3], lay.t[12]);
    pb.movi(2);
    pb.store_r0_abs(lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_npts, lay.t[3], lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_pt_off, lay.t[3], lay.t[4]);
    emit_store_r0_idx_from(pb, lay.mat_cl_off, lay.t[3], lay.t[5]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.zeta);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.two_adic_roots, lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.zeta);
    pb.mov_to_r0(2);
    pb.ext5_mul_r0();
    pb.store_abs(lay.t[14]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.t[14]);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.load_abs(lay.t[12]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claimed);
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b1_rd");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b1_nxt");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b1_rd");
    pb.label("p4_b1_nxt");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_b1_loop");
    pb.label("p4_b1_done");
    pb.load_abs(lay.t[1]);
    pb.store_r0_abs(lay.bat_mat_cnt + 1);

    // --- Batch 2: `quotient` (`n_act` matrices, 1 pt `[zeta]`, `qd * 5` wit_e) ---
    pb.load_abs(lay.t[3]);
    pb.store_r0_abs(lay.bat_mat_start + 2);
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_b2_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_b2_done");
    emit_assert_lt_imm(pb, lay.t[3], lay.max_mats);
    emit_store_r0_idx_from(pb, lay.act_q_mat, lay.t[7], lay.t[3]);
    emit_load_idx(pb, lay.shard_act_ci, lay.t[7]);
    pb.store_r0_abs(lay.t[8]);
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_load_idx(pb, lay.hdr_log_deg, lay.t[9]);
    pb.store_r0_abs(lay.t[10]);
    emit_store_r0_idx_from(pb, lay.mat_k, lay.t[3], lay.t[10]);
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    emit_store_r0_idx_from(pb, lay.mat_lh, lay.t[3], lay.t[11]);
    emit_load_cm(pb, lay, lay.t[8], CM_QD);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[12]); // w = qd * 5
    emit_store_r0_idx_from(pb, lay.mat_w, lay.t[3], lay.t[12]);
    pb.movi(1);
    pb.store_r0_abs(lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_npts, lay.t[3], lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_pt_off, lay.t[3], lay.t[4]);
    emit_store_r0_idx_from(pb, lay.mat_cl_off, lay.t[3], lay.t[5]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.zeta);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claimed);
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b2_rd");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b2_nxt");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b2_rd");
    pb.label("p4_b2_nxt");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_b2_loop");
    pb.label("p4_b2_done");
    pb.load_abs(lay.t[1]);
    pb.store_r0_abs(lay.bat_mat_cnt + 2);

    // --- Batch 3 (optional): `preprocessed` ---
    pb.movi(3);
    pb.store_r0_abs(lay.t[6]); // n_batches = 3
    pb.load_abs(lay.has_prep);
    pb.beq_imm(0, "p4_mats_done");
    pb.movi(4);
    pb.store_r0_abs(lay.t[6]); // n_batches = 4
    // Copy `prep_commit` -> `bat_com[3]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_bcpy3");
    pb.load_abs(lay.t[7]);
    pb.beq_imm(16, "p4_bcpy3_d");
    emit_load_idx(pb, lay.prep_commit, lay.t[7]);
    pb.store_r0_abs(lay.t[8]);
    emit_store_r0_idx_from(pb, lay.bat_com + 48, lay.t[7], lay.t[8]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_bcpy3");
    pb.label("p4_bcpy3_d");

    pb.load_abs(lay.t[3]);
    pb.store_r0_abs(lay.bat_mat_start + 3);
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // ci = 0..n_circ
    pb.store_r0_abs(lay.t[16]); // b3_cnt = 0
    pb.label("p4_b3_loop");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_b3_done");
    emit_load_cm(pb, lay, lay.t[7], CM_PREP_IDX);
    pb.beq_imm(0xFFFF, "p4_b3_nxt");
    emit_assert_lt_imm(pb, lay.t[3], lay.max_mats);
    emit_load_cm(pb, lay, lay.t[7], CM_PREP_LOG_H);
    pb.store_r0_abs(lay.t[10]); // k = prep_log_h
    emit_store_r0_idx_from(pb, lay.mat_k, lay.t[3], lay.t[10]);
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    emit_store_r0_idx_from(pb, lay.mat_lh, lay.t[3], lay.t[11]);
    emit_load_cm(pb, lay, lay.t[7], CM_PREP_W);
    pb.store_r0_abs(lay.t[12]); // w = prep_w
    emit_store_r0_idx_from(pb, lay.mat_w, lay.t[3], lay.t[12]);
    emit_store_r0_idx_from(pb, lay.mat_pt_off, lay.t[3], lay.t[4]);
    emit_store_r0_idx_from(pb, lay.mat_cl_off, lay.t[3], lay.t[5]);

    emit_load_idx(pb, lay.ci_act_pos, lay.t[7]);
    pb.store_r0_abs(lay.t[8]); // act_pos or 0xFFFF
    pb.beq_imm(0xFFFF, "p4_b3_inact");
    // Active preprocessed matrix: 3 pts `[zeta, zeta*g_k, z0]`, 2 rows wit_e + 1 row pinned[..prep_w]
    emit_store_r0_idx_from(pb, lay.act_prep_mat, lay.t[8], lay.t[3]);
    pb.movi(3);
    pb.store_r0_abs(lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_npts, lay.t[3], lay.t[13]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.zeta);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.two_adic_roots, lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.zeta);
    pb.mov_to_r0(2);
    pb.ext5_mul_r0();
    pb.store_abs(lay.t[14]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.t[14]);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.z0);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.load_abs(lay.t[12]);
    pb.scale_r0(3, 0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claimed);
    pb.load_abs(lay.t[12]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[13]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b3_ard");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b3_apin");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b3_ard");
    pb.label("p4_b3_apin");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_load_idx(pb, lay.pinned_off, lay.t[9]);
    pb.store_r0_abs(lay.t[13]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b3_acpy");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b3_adv");
    emit_load_idx(pb, lay.pinned_vals, lay.t[13]);
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[13]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[13]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b3_acpy");

    pb.label("p4_b3_inact");
    // Inactive preprocessed matrix: 1 pt `[zeta]`, `w` wit_e
    pb.movi(1);
    pb.store_r0_abs(lay.t[13]);
    emit_store_r0_idx_from(pb, lay.mat_npts, lay.t[3], lay.t[13]);
    emit_store_idx_from(pb, lay.mat_pts, lay.t[4], lay.zeta);
    pb.load_abs(lay.t[4]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[4]);
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_claimed);
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_b3_ird");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_b3_adv");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[15]);
    emit_store_idx_from(pb, lay.claimed_vals, lay.t[5], lay.t[15]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[15]);
    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_b3_ird");

    pb.label("p4_b3_adv");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.load_abs(lay.t[16]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p4_b3_nxt");
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_b3_loop");
    pb.label("p4_b3_done");
    pb.load_abs(lay.t[16]);
    pb.store_r0_abs(lay.bat_mat_cnt + 3);

    pb.label("p4_mats_done");
    // Save `total_mats = t[3]` in `lay.t[3]` and `n_batches = t[6]` in `lay.t[4]`!
    pb.load_abs(lay.t[6]);
    pb.store_r0_abs(lay.t[4]);

    // ========================================================================
    // 4a. Verify 100% of `constraintsOk` for EVERY active circuit `pos = 0..n_act`!
    // (`lay.t[0]=s, t[1]=n_act, t[2]=sh_base, t[3]=total_mats, t[4]=n_batches` preserved!)
    // ========================================================================
    emit_phase4_constraints_ok(pb, lay, fail_label);

    // ========================================================================
    // 4b. Verify 100% of `verifyClaimsFromTensorMultiArity` + `v7InputMmcs` + `v7FriMmcs`!
    // ========================================================================
    emit_phase4_fri_and_mmcs(pb, lay, fail_label);

    // `TOTAL_LOGUP += SHARD_INTERM[n_act - 1]`:
    pb.load_abs(lay.t[1]);
    pb.subi(1);
    pb.store_r0_abs(lay.t[5]);
    emit_load_idx(pb, lay.shard_interm, lay.t[5]);
    pb.ext5_add_abs(lay.total_logup);
    pb.store_abs(lay.total_logup);

    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p4_sh_loop");
    pb.label("p4_sh_done");
}

fn emit_phase4_constraints_ok(pb: &mut ProgramBuilder, lay: &Hop3RamLayout, fail_label: &str) {
    // Preserves `t[0..5]`; uses `t[5..20]` and `lay.node_h` as `NODE_EVAL[0..node_len]`!
    pb.movi(0);
    pb.store_r0_abs(lay.t[5]); // pos = 0..n_act
    pb.label("p4_cok_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.beq(2, "p4_cok_done");

    emit_load_idx(pb, lay.shard_act_ci, lay.t[5]);
    pb.store_r0_abs(lay.t[6]); // ci
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[7]);
    emit_load_idx(pb, lay.hdr_log_deg, lay.t[7]);
    pb.store_r0_abs(lay.t[7]); // k

    // Compute `zeta_pow_n = zeta^(2^k)`, `van = zeta_pow_n - 1`, `inv_van = van^{-1}` (`t[8]`),
    // `is_first` (`t[9]`), `is_last` (`t[10]`), `is_trans` (`t[11]`):
    pb.load_abs(lay.zeta);
    pb.store_abs(ram::ARG0);
    pb.load_abs(lay.t[7]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_ext5_pow2");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.zeta_pow_n);
    pb.ext5_sub_abs(ram::CONST_ONE);
    pb.store_abs(lay.t[12]); // van
    pb.jal("sub_ext5_inv");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.t[8]); // inv_van

    pb.load_abs(lay.zeta);
    pb.ext5_sub_abs(ram::CONST_ONE);
    pb.jal("sub_ext5_inv");
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(lay.t[12]);
    pb.store_abs(lay.t[9]); // is_first = van * (zeta - 1)^{-1}

    emit_load_idx(pb, lay.inv_two_adic_roots, lay.t[7]);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[13]); // last = g_k^{-1}
    pb.load_abs(lay.zeta);
    pb.ext5_sub_abs(lay.t[13]);
    pb.store_abs(lay.t[11]); // is_trans = zeta - last
    pb.jal("sub_ext5_inv");
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(lay.t[12]);
    pb.store_abs(lay.t[10]); // is_last = van * (zeta - last)^{-1}

    // Populate `PUBLICS[0..20]` from `[BETA, GAMMA, acc_in, acc_out]`:
    for j in 0..5u64 {
        pb.load_abs(lay.beta_c + j);
        pb.store_abs(lay.publics + j);
        pb.load_abs(lay.gamma_c + j);
        pb.store_abs(lay.publics + 5 + j);
    }
    pb.load_abs(lay.t[5]);
    pb.bne_imm(0, "p4_cok_ain_prev");
    emit_load_idx(pb, lay.hdr_shard_acc, lay.t[0]);
    pb.store_abs(lay.t[12]); // acc_in = shard_acc
    pb.jmp("p4_cok_ain_ok");
    pb.label("p4_cok_ain_prev");
    pb.subi(1);
    pb.store_r0_abs(lay.t[13]);
    emit_load_idx(pb, lay.shard_interm, lay.t[13]);
    pb.store_abs(lay.t[12]);
    pb.label("p4_cok_ain_ok");
    emit_load_idx(pb, lay.shard_interm, lay.t[5]);
    pb.store_abs(lay.t[13]); // acc_out
    for j in 0..5u8 {
        pb.load_abs(lay.t[12]);
        pb.ext5_get_limb(j);
        pb.store_r0_abs(lay.publics + 10 + j as u64);
        pb.load_abs(lay.t[13]);
        pb.ext5_get_limb(j);
        pb.store_r0_abs(lay.publics + 15 + j as u64);
    }

    // Sweep `NODE_META[node_off .. +node_len]` into `NODE_EVAL = lay.node_h[0..node_len]`:
    emit_load_cm(pb, lay, lay.t[6], CM_NODE_OFF);
    pb.store_r0_abs(lay.t[12]); // node_off
    emit_load_cm(pb, lay, lay.t[6], CM_NODE_LEN);
    pb.store_r0_abs(lay.t[13]); // node_len
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]); // i = 0..node_len
    pb.label("p4_cok_nd");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_cok_nd_done");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.addi(lay.node_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(lay.t[15]); // packed node
    pb.ext5_get_limb(0);
    pb.beq_imm(0, "p4_cn_0");
    pb.beq_imm(1, "p4_cn_1");
    pb.beq_imm(2, "p4_cn_2");
    pb.beq_imm(3, "p4_cn_3");
    pb.beq_imm(4, "p4_cn_4");
    pb.beq_imm(5, "p4_cn_5");
    pb.beq_imm(6, "p4_cn_6");
    pb.beq_imm(7, "p4_cn_7");
    pb.beq_imm(8, "p4_cn_8");
    // tag 9: Neg(a)
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[16]);
    emit_load_idx(pb, lay.node_h, lay.t[16]);
    pb.store_abs(lay.t[17]);
    pb.load_abs(ram::CONST_ZERO);
    pb.ext5_sub_abs(lay.t[17]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_0"); // Const
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[16]);
    emit_load_idx(pb, lay.const_pool, lay.t[16]);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_1"); // Var { source, next, col }
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.beq_imm(0, "p4_cn1_s0");
    pb.beq_imm(1, "p4_cn1_s1");
    // source == 2:
    emit_load_idx(pb, lay.act_s2_mat, lay.t[5]);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_cn1_rd");
    pb.label("p4_cn1_s0");
    emit_load_idx(pb, lay.act_prep_mat, lay.t[5]);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_cn1_rd");
    pb.label("p4_cn1_s1");
    emit_load_idx(pb, lay.act_s1_mat, lay.t[5]);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p4_cn1_rd");
    // `addr = MAT_CL_OFF[mat] + next * MAT_W[mat] + col`:
    emit_load_idx(pb, lay.mat_w, lay.t[16]);
    pb.mov_from_r0(2); // r2 = w
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(2); // r0 = next
    pb.mul_r(2); // r0 = next * w
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.mat_cl_off, lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[17]);
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(3); // col
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.claimed_vals, lay.t[17]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_2"); // Public
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[16]);
    emit_load_idx(pb, lay.publics, lay.t[16]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_3");
    pb.load_abs(lay.t[9]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");
    pb.label("p4_cn_4");
    pb.load_abs(lay.t[10]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");
    pb.label("p4_cn_5");
    pb.load_abs(lay.t[11]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_6"); // Add
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(2);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_h, lay.t[17]);
    pb.store_abs(lay.t[18]);
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_h, lay.t[17]);
    pb.ext5_add_abs(lay.t[18]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_7"); // Sub
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(2);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_h, lay.t[17]);
    pb.store_abs(lay.t[18]);
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_h, lay.t[17]);
    pb.ext5_sub_abs(lay.t[18]);
    pb.store_abs(lay.t[16]);
    pb.jmp("p4_cn_store");

    pb.label("p4_cn_8"); // Mul
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(2);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_h, lay.t[17]);
    pb.store_abs(lay.t[18]);
    pb.load_abs(lay.t[15]);
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_h, lay.t[17]);
    pb.ext5_mul_abs(lay.t[18]);
    pb.store_abs(lay.t[16]);

    pb.label("p4_cn_store");
    emit_store_idx_from(pb, lay.node_h, lay.t[14], lay.t[16]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_cok_nd");
    pb.label("p4_cok_nd_done");

    // Fold `ZEROS` into `comp` (`t[9]`, since `is_first` & `is_trans` are no longer needed!):
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[9]); // comp = 0
    emit_load_cm(pb, lay, lay.t[6], CM_ZERO_OFF);
    pb.store_r0_abs(lay.t[12]);
    emit_load_cm(pb, lay, lay.t[6], CM_ZERO_LEN);
    pb.store_r0_abs(lay.t[13]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]);
    pb.label("p4_cok_z");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_cok_z_done");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[15]);
    emit_load_idx(pb, lay.zeros, lay.t[15]);
    pb.store_r0_abs(lay.t[15]);
    emit_load_idx(pb, lay.node_h, lay.t[15]);
    pb.store_abs(lay.t[16]);
    pb.load_abs(lay.t[9]);
    pb.ext5_mul_abs(lay.alpha);
    pb.ext5_add_abs(lay.t[16]);
    pb.store_abs(lay.t[9]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_cok_z");
    pb.label("p4_cok_z_done");

    // Exact `logupConstraintValues` in `Ext5[Y]/(Y^5 - 3)`:
    // `inv_last_row = INV_POW2[k] * INV_TWO_ADIC_ROOTS[k]` -> `t[11]`:
    emit_load_idx(pb, lay.inv_pow2, lay.t[7]);
    pb.store_r0_abs(lay.t[11]);
    emit_load_idx(pb, lay.inv_two_adic_roots, lay.t[7]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.mul_r(2);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[11]); // inv_last_row

    // `s2_mat = ACT_S2_MAT[pos]` -> `s2_cl0 = MAT_CL_OFF[s2_mat]` (`t[12]`), `s2_w = MAT_W[s2_mat]` (`t[13]`):
    emit_load_idx(pb, lay.act_s2_mat, lay.t[5]);
    pb.store_r0_abs(lay.t[14]);
    emit_load_idx(pb, lay.mat_cl_off, lay.t[14]);
    pb.store_r0_abs(lay.t[12]); // s2_cl0
    emit_load_idx(pb, lay.mat_w, lay.t[14]);
    pb.store_r0_abs(lay.t[13]); // s2_w (= groups * 5)

    // `lkp_delta[j] = (publics[15+j] - publics[10+j]) * inv_last_row`,
    // `lkp_wrap[j] = claimed_vals[s2_cl0 + s2_w + j] + is_last * lkp_delta[j]`:
    for j in 0..5u64 {
        pb.load_abs(lay.publics + 15 + j);
        pb.ext5_sub_abs(lay.publics + 10 + j);
        pb.ext5_mul_abs(lay.t[11]);
        pb.store_abs(lay.lkp_delta + j);
        pb.ext5_mul_abs(lay.t[10]); // is_last * delta
        pb.store_abs(lay.t[14]);
        pb.load_abs(lay.t[12]);
        pb.mov_from_r0(2);
        pb.load_abs(lay.t[13]);
        pb.add_r(2);
        pb.addi(j);
        pb.store_r0_abs(lay.t[15]);
        emit_load_idx(pb, lay.claimed_vals, lay.t[15]);
        pb.ext5_add_abs(lay.t[14]);
        pb.store_abs(lay.lkp_wrap + j);
    }

    // Iterate groups `g_off = 0, 5, 10, ..., s2_w - 5` (`t[11] = g_off`, `t[14] = lkp_start`):
    pb.movi(0);
    pb.store_r0_abs(lay.t[11]); // g_off = 5 * g
    pb.store_r0_abs(lay.t[14]); // lkp_start = g * gsize
    pb.label("p4_lkg_loop");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.beq(2, "p4_lkg_done");

    // Compute `lkp_diff[0..5] = (g_off + 5 < s2_w ? s2_row0[g_off+5..+10] : lkp_wrap) - s2_row0[g_off..+5]`:
    pb.load_abs(lay.t[11]);
    pb.addi(5);
    pb.store_r0_abs(lay.t[15]); // g_off + 5
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.beq(2, "p4_lkg_use_wrap");
    for j in 0..5u64 {
        pb.load_abs(lay.t[12]);
        pb.mov_from_r0(2);
        pb.load_abs(lay.t[15]);
        pb.add_r(2);
        pb.addi(j);
        pb.store_r0_abs(lay.t[16]);
        emit_load_idx(pb, lay.claimed_vals, lay.t[16]);
        pb.store_abs(lay.lkp_diff + j);
    }
    pb.jmp("p4_lkg_sub_cur");
    pb.label("p4_lkg_use_wrap");
    for j in 0..5u64 {
        pb.load_abs(lay.lkp_wrap + j);
        pb.store_abs(lay.lkp_diff + j);
    }
    pb.label("p4_lkg_sub_cur");
    for j in 0..5u64 {
        pb.load_abs(lay.t[12]);
        pb.mov_from_r0(2);
        pb.load_abs(lay.t[11]);
        pb.add_r(2);
        pb.addi(j);
        pb.store_r0_abs(lay.t[16]);
        emit_load_idx(pb, lay.claimed_vals, lay.t[16]);
        pb.store_abs(lay.t[17]);
        pb.load_abs(lay.lkp_diff + j);
        pb.ext5_sub_abs(lay.t[17]);
        pb.store_abs(lay.lkp_diff + j);
    }

    // Determine `chunk_len` (`0..=gsize`) in `lay.t[15]`:
    emit_load_cm(pb, lay, lay.t[6], CM_LKP_LEN);
    pb.store_r0_abs(lay.t[16]); // lkp_len
    pb.load_abs(lay.t[14]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[16]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p4_lkg_has_ch");
    pb.movi(0);
    pb.store_r0_abs(lay.t[15]);
    pb.jmp("p4_lkg_build_msgs");
    pb.label("p4_lkg_has_ch");
    // `rem = lkp_len - lkp_start`, `chunk_len = min(rem, gsize)`:
    pb.load_abs(lay.t[14]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[15]); // rem
    emit_load_cm(pb, lay, lay.t[6], CM_LKP_GSIZE);
    pb.store_r0_abs(lay.t[16]); // gsize
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[16]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, "p4_lkg_build_msgs");
    pb.load_abs(lay.t[16]);
    pb.store_r0_abs(lay.t[15]);

    // Build `LKP_MSGS[c * 5 .. +5]` for `c = 0..chunk_len` (`t[16] = c`):
    pb.label("p4_lkg_build_msgs");
    pb.movi(0);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p4_lkm_bloop");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.beq(2, "p4_lkm_bdone");
    // Zero `lkp_tmp[0..5]`:
    pb.movi(0);
    pb.ext5_from_r0();
    for j in 0..5u64 {
        pb.store_abs(lay.lkp_tmp + j);
    }
    // Load `lkp_meta[lkp_off + lkp_start + c]`:
    emit_load_cm(pb, lay, lay.t[6], CM_LKP_OFF);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.add_r(2);
    pb.addi(lay.lkp_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // r2 = rem_args (preserved across store_r0_abs)
    pb.ext5_get_limb(1);
    pb.store_r0_abs(lay.t[17]); // arg_off
    pb.mov_to_r0(2);
    pb.store_r0_abs(lay.t[18]); // rem_args (reverse order!)
    pb.label("p4_lkm_argl");
    pb.load_abs(lay.t[18]);
    pb.beq_imm(0, "p4_lkm_argd");
    pb.subi(1);
    pb.store_r0_abs(lay.t[18]);
    // `lkp_tmp = quint_mul(lkp_tmp, gamma_c)` via `lkp_others` as temp dst, then copy back:
    pb.movi(lay.lkp_tmp);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(lay.gamma_c);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.lkp_others);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");
    for j in 0..5u64 {
        pb.load_abs(lay.lkp_others + j);
        pb.store_abs(lay.lkp_tmp + j);
    }
    // `lkp_tmp[0] += NODE_EVAL[lkp_args[arg_off + rem_args]]`:
    pb.load_abs(lay.t[17]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[19]);
    emit_load_idx(pb, lay.lkp_args, lay.t[19]);
    pb.store_r0_abs(lay.t[19]);
    emit_load_idx(pb, lay.node_h, lay.t[19]);
    pb.ext5_add_abs(lay.lkp_tmp);
    pb.store_abs(lay.lkp_tmp);
    pb.jmp("p4_lkm_argl");
    pb.label("p4_lkm_argd");
    // Store `lkp_tmp[j] + beta_c[j]` into `lkp_msgs[5 * c + j]`:
    pb.load_abs(lay.t[16]);
    pb.scale_r0(5, 0);
    pb.store_r0_abs(lay.t[17]); // 5 * c
    for j in 0..5u64 {
        pb.load_abs(lay.lkp_tmp + j);
        pb.ext5_add_abs(lay.beta_c + j);
        pb.store_abs(lay.t[18]);
        pb.load_abs(lay.t[17]);
        pb.addi(j);
        pb.store_r0_abs(lay.t[19]);
        emit_store_idx_from(pb, lay.lkp_msgs, lay.t[19], lay.t[18]);
    }
    pb.load_abs(lay.t[16]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_lkm_bloop");
    pb.label("p4_lkm_bdone");

    // `lkp_all = [1, 0, 0, 0, 0]`, multiply by `lkp_msgs[c]` for `c = 0..chunk_len`:
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(lay.lkp_all);
    pb.movi(0);
    pb.ext5_from_r0();
    for j in 1..5u64 {
        pb.store_abs(lay.lkp_all + j);
    }
    pb.movi(0);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p4_lka_mloop");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.beq(2, "p4_lka_mdone");
    pb.movi(lay.lkp_all);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[16]);
    pb.scale_r0(5, lay.lkp_msgs);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.lkp_tmp);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");
    for j in 0..5u64 {
        pb.load_abs(lay.lkp_tmp + j);
        pb.store_abs(lay.lkp_all + j);
    }
    pb.load_abs(lay.t[16]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_lka_mloop");
    pb.label("p4_lka_mdone");

    // `lkp_gc = quint_mul(lkp_all, lkp_diff)`:
    pb.movi(lay.lkp_all);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(lay.lkp_diff);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.lkp_gc);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");

    // For `j_idx = 0..chunk_len`: `others = Π_{i != j_idx} msgs[i]`, `lkp_gc -= others * mult`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[16]); // j_idx
    pb.label("p4_lko_jloop");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.beq(2, "p4_lko_jdone");
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(lay.lkp_others);
    pb.movi(0);
    pb.ext5_from_r0();
    for j in 1..5u64 {
        pb.store_abs(lay.lkp_others + j);
    }
    pb.movi(0);
    pb.store_r0_abs(lay.t[17]); // i_idx
    pb.label("p4_lko_iloop");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.beq(2, "p4_lko_idone");
    pb.load_abs(lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.beq(2, "p4_lko_inxt");
    pb.movi(lay.lkp_others);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[17]);
    pb.scale_r0(5, lay.lkp_msgs);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.lkp_tmp);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");
    for j in 0..5u64 {
        pb.load_abs(lay.lkp_tmp + j);
        pb.store_abs(lay.lkp_others + j);
    }
    pb.label("p4_lko_inxt");
    pb.load_abs(lay.t[17]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p4_lko_iloop");
    pb.label("p4_lko_idone");
    // Load `mult = NODE_EVAL[lkp_meta[lkp_off + lkp_start + j_idx].mult]` -> `t[18]`:
    emit_load_cm(pb, lay, lay.t[6], CM_LKP_OFF);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.add_r(2);
    pb.addi(lay.lkp_meta);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_get_limb(0);
    pb.store_r0_abs(lay.t[18]);
    emit_load_idx(pb, lay.node_h, lay.t[18]);
    pb.store_abs(lay.t[18]); // mult
    for c in 0..5u64 {
        pb.load_abs(lay.lkp_others + c);
        pb.ext5_mul_abs(lay.t[18]);
        pb.store_abs(lay.t[19]);
        pb.load_abs(lay.lkp_gc + c);
        pb.ext5_sub_abs(lay.t[19]);
        pb.store_abs(lay.lkp_gc + c);
    }
    pb.load_abs(lay.t[16]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_lko_jloop");
    pb.label("p4_lko_jdone");

    // Fold `lkp_gc[0..5]` into `comp` (`lay.t[9]`):
    for c in 0..5u64 {
        pb.load_abs(lay.t[9]);
        pb.ext5_mul_abs(lay.alpha);
        pb.ext5_add_abs(lay.lkp_gc + c);
        pb.store_abs(lay.t[9]);
    }

    // Advance `g_off += 5`, `lkp_start += gsize`:
    pb.load_abs(lay.t[11]);
    pb.addi(5);
    pb.store_r0_abs(lay.t[11]);
    emit_load_cm(pb, lay, lay.t[6], CM_LKP_GSIZE);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_lkg_loop");
    pb.label("p4_lkg_done");

    // Compute `quotientValue` from `ACT_Q_MAT[pos]` (`t[10]` = quot, `t[11]` = zpn_pow):
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[10]); // quot = 0
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(lay.t[11]); // zpn_pow = 1
    emit_load_idx(pb, lay.act_q_mat, lay.t[5]);
    pb.store_r0_abs(lay.t[12]);
    emit_load_idx(pb, lay.mat_cl_off, lay.t[12]);
    pb.store_r0_abs(lay.t[12]); // q_cl_off
    emit_load_cm(pb, lay, lay.t[6], CM_QD);
    pb.store_r0_abs(lay.t[13]); // qd
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]); // chunk_i = 0..qd
    pb.label("p4_qv_loop");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_qv_done");
    // `fromExtBasis(qrow[5*chunk_i .. +5])` via Horner in `CONST_X`:
    pb.load_abs(lay.t[14]);
    pb.scale_r0(5, 0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[15]); // base = q_cl_off + 5*chunk_i
    pb.addi(4);
    pb.store_r0_abs(lay.t[16]);
    emit_load_idx(pb, lay.claimed_vals, lay.t[16]);
    pb.store_abs(lay.t[17]); // acc = c4
    for j in (0..4u64).rev() {
        pb.load_abs(lay.t[15]);
        pb.addi(j);
        pb.store_r0_abs(lay.t[16]);
        emit_load_idx(pb, lay.claimed_vals, lay.t[16]);
        pb.store_abs(lay.t[18]);
        pb.load_abs(lay.t[17]);
        pb.ext5_mul_abs(lay.const_x);
        pb.ext5_add_abs(lay.t[18]);
        pb.store_abs(lay.t[17]);
    }
    pb.load_abs(lay.t[17]);
    pb.ext5_mul_abs(lay.t[11]);
    pb.ext5_add_abs(lay.t[10]);
    pb.store_abs(lay.t[10]);
    pb.load_abs(lay.t[11]);
    pb.ext5_mul_abs(lay.zeta_pow_n);
    pb.store_abs(lay.t[11]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_qv_loop");
    pb.label("p4_qv_done");

    // Assert `comp * inv_van == quot` (`t[9] * t[8] == t[10]`)!
    pb.load_abs(lay.t[9]);
    pb.ext5_mul_abs(lay.t[8]);
    pb.emit_assert_ext5_eq_abs(lay.t[10], fail_label);

    pb.load_abs(lay.t[5]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[5]);
    pb.jmp("p4_cok_loop");
    pb.label("p4_cok_done");
}

fn emit_phase4_fri_and_mmcs(pb: &mut ProgramBuilder, lay: &Hop3RamLayout, fail_label: &str) {
    // Preserves `t[0]=s, t[1]=n_act, t[2]=sh_base, t[3]=total_mats, t[4]=n_batches`!
    // Save `log_max_h` in `t[5]`, `rounds` in `t[6]`, `max_w` in `t[7]`, `max_open` in `t[8]`:
    // Zero `H_HIST[0..=32]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[9]);
    pb.label("p4_hz_loop");
    pb.load_abs(lay.t[9]);
    pb.beq_imm(33, "p4_hz_done");
    pb.movi(0);
    pb.store_r0_abs(lay.t[10]);
    emit_store_r0_idx_from(pb, lay.h_hist, lay.t[9], lay.t[10]);
    pb.load_abs(lay.t[9]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[9]);
    pb.jmp("p4_hz_loop");
    pb.label("p4_hz_done");

    // Scan `m = 0..total_mats`: `max_w = max(max_w, mat_w[m])`, `h_hist[mat_lh[m]] += mat_npts[m]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // max_w = 0
    pb.store_r0_abs(lay.t[9]); // m = 0
    pb.label("p4_mscan");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
    pb.beq(2, "p4_mscan_done");
    emit_load_idx(pb, lay.mat_w, lay.t[9]);
    pb.store_r0_abs(lay.t[10]);
    pb.load_abs(lay.t[7]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_ms_wkeep");
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_ms_wkeep");
    emit_load_idx(pb, lay.mat_lh, lay.t[9]);
    pb.store_r0_abs(lay.t[10]); // lh
    emit_load_idx(pb, lay.mat_npts, lay.t[9]);
    pb.store_r0_abs(lay.t[11]); // npts
    emit_load_idx(pb, lay.h_hist, lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    emit_store_r0_idx_from(pb, lay.h_hist, lay.t[10], lay.t[11]);
    pb.load_abs(lay.t[9]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[9]);
    pb.jmp("p4_mscan");
    pb.label("p4_mscan_done");

    // Scan `h = 32` down to `0` -> build `DIST_H[0..dist_cnt]` (descending) and `max_open` (`t[8]`):
    pb.movi(0);
    pb.store_r0_abs(lay.t[8]); // max_open = 0
    pb.store_r0_abs(lay.t[9]); // dist_cnt = 0
    pb.movi(33);
    pb.store_r0_abs(lay.t[10]); // h_plus_1
    pb.label("p4_dh_loop");
    pb.load_abs(lay.t[10]);
    pb.beq_imm(0, "p4_dh_done");
    pb.subi(1);
    pb.store_r0_abs(lay.t[10]); // h
    emit_load_idx(pb, lay.h_hist, lay.t[10]);
    pb.beq_imm(0, "p4_dh_loop");
    pb.store_r0_abs(lay.t[11]); // cnt
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_dh_keep");
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(lay.t[8]);
    pb.label("p4_dh_keep");
    emit_store_r0_idx_from(pb, lay.dist_h, lay.t[9], lay.t[10]);
    pb.load_abs(lay.t[9]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[9]);
    pb.jmp("p4_dh_loop");
    pb.label("p4_dh_done");

    pb.load_abs(lay.t[9]);
    pb.beq_imm(0, fail_label);
    emit_assert_le_imm(pb, lay.t[7], lay.max_width);
    emit_assert_le_imm(pb, lay.t[8], lay.max_open);
    // `log_max_h = DIST_H[0]` -> `t[5]`, assert `log_max_h >= log_fin_h`:
    pb.load_abs(lay.dist_h);
    pb.store_r0_abs(lay.t[5]);
    emit_assert_le_addr(pb, lay.p_log_fin_h, lay.t[5]);

    // Compute exact `v7_fold_schedule(DIST_H[0..dist_cnt], log_fin_h, mla)` -> `FRI_ARITIES[0..rounds]`, `FRI_CUM[0..=rounds]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[6]); // rounds = 0
    pb.store_r0_abs(lay.fri_cum); // cum[0] = 0
    pb.load_abs(lay.t[5]);
    pb.store_r0_abs(lay.t[10]); // cur_h = log_max_h
    pb.movi(1);
    pb.store_r0_abs(lay.t[11]); // pend_idx = 1
    pb.label("p4_fs_loop");
    // While `log_fin_h < cur_h`:
    pb.load_abs(lay.p_log_fin_h);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_fs_done");
    emit_assert_lt_imm(pb, lay.t[6], lay.max_fri_rounds);
    // `a = min(mla, cur_h - log_fin_h, pend_idx < dist_cnt ? cur_h - dist_h[pend_idx] : cur_h - log_fin_h)`:
    pb.load_abs(lay.p_log_fin_h);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[12]); // a = to_target
    pb.load_abs(lay.p_mla);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_fs_chk_pend");
    pb.load_abs(lay.p_mla);
    pb.store_r0_abs(lay.t[12]);
    pb.label("p4_fs_chk_pend");
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[9]); // dist_cnt
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_fs_step");
    emit_load_idx(pb, lay.dist_h, lay.t[11]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[13]); // to_next
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_fs_step");
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(lay.t[12]);
    pb.label("p4_fs_step");
    emit_store_r0_idx_from(pb, lay.fri_arities, lay.t[6], lay.t[12]);
    // `cur_h -= a`, `cum[rounds + 1] = cum[rounds] + a`:
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[10]);
    emit_load_idx(pb, lay.fri_cum, lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[13]);
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[6]);
    emit_store_r0_idx_from(pb, lay.fri_cum, lay.t[6], lay.t[13]);
    // If `pend_idx < dist_cnt && dist_h[pend_idx] == cur_h`, `pend_idx += 1`:
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[9]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_fs_loop");
    emit_load_idx(pb, lay.dist_h, lay.t[11]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.bne(2, "p4_fs_loop");
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_fs_loop");
    pb.label("p4_fs_done");

    // Build `H_TO_R[log_max_h - cum[r]] = r` and `MAT_OIDX_START[m]` for `r = 0..=rounds`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[9]); // r = 0..=rounds
    pb.label("p4_hor_loop");
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
    pb.beq(2, "p4_hor_done");
    emit_load_idx(pb, lay.fri_cum, lay.t[9]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[10]); // h_r = log_max_h - cum[r]
    emit_store_r0_idx_from(pb, lay.h_to_r, lay.t[10], lay.t[9]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[11]); // o_idx = 0
    pb.store_r0_abs(lay.t[12]); // m = 0..total_mats
    pb.label("p4_oidx_loop");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.beq(2, "p4_oidx_done");
    emit_load_idx(pb, lay.mat_lh, lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.bne(2, "p4_oidx_nxt");
    emit_store_r0_idx_from(pb, lay.mat_oidx_start, lay.t[12], lay.t[11]);
    emit_load_idx(pb, lay.mat_npts, lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    pb.label("p4_oidx_nxt");
    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p4_oidx_loop");
    pb.label("p4_oidx_done");
    pb.load_abs(lay.t[9]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[9]);
    pb.jmp("p4_hor_loop");
    pb.label("p4_hor_done");

    // Expand `COL_W[0..max_w]` and `OPEN_W[0..max_open]` via exact tensor doubling (`tensor_weights`):
    for &(tag, len_addr, dst_base) in &[("col", lay.t[7], lay.col_w), ("open", lay.t[8], lay.open_w)]
    {
        let l_k = format!("p4_twk_{tag}");
        let l_kdone = format!("p4_twkd_{tag}");
        let l_dbl = format!("p4_twd_{tag}");
        let l_ddone = format!("p4_twdd_{tag}");
        // Compute `k = tensor_num_challenges(len)` -> `t[9]`:
        pb.movi(0);
        pb.store_r0_abs(lay.t[9]);
        pb.movi(1);
        pb.store_r0_abs(lay.t[10]); // p = 1
        pb.label(&l_k);
        pb.load_abs(lay.t[10]);
        pb.store_r0_abs(ram::ARG0);
        pb.load_abs(len_addr);
        pb.store_r0_abs(ram::ARG1);
        pb.jal("sub_h3_u32_lt_bool");
        pb.load_abs(ram::RET0);
        pb.beq_imm(0, &l_kdone);
        pb.load_abs(lay.t[10]);
        pb.scale_r0(2, 0);
        pb.store_r0_abs(lay.t[10]);
        pb.load_abs(lay.t[9]);
        pb.addi(1);
        pb.store_r0_abs(lay.t[9]);
        pb.jmp(&l_k);
        pb.label(&l_kdone);
        // `dst[0] = 1`, `cur_len = 1` (`t[10]`):
        pb.load_abs(ram::CONST_ONE);
        pb.store_abs(dst_base);
        pb.movi(1);
        pb.store_r0_abs(lay.t[10]);
        pb.label(&l_dbl);
        pb.load_abs(lay.t[9]);
        pb.beq_imm(0, &l_ddone);
        pb.subi(1);
        pb.store_r0_abs(lay.t[9]);
        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(lay.t[11]); // r_ch
        pb.load_abs(lay.t[10]);
        pb.store_r0_abs(lay.t[12]); // prev_len
        pb.movi(0);
        pb.store_r0_abs(lay.t[13]); // i = 0..prev_len
        let l_in = format!("p4_twi_{tag}");
        let l_ind = format!("p4_twid_{tag}");
        pb.label(&l_in);
        pb.load_abs(lay.t[12]);
        pb.mov_from_r0(2);
        pb.load_abs(lay.t[13]);
        pb.beq(2, &l_ind);
        // Stop if `cur_len == len`:
        pb.load_abs(len_addr);
        pb.mov_from_r0(2);
        pb.load_abs(lay.t[10]);
        pb.beq(2, &l_ind);
        emit_load_idx(pb, dst_base, lay.t[13]);
        pb.ext5_mul_abs(lay.t[11]);
        pb.store_abs(lay.t[14]);
        emit_store_idx_from(pb, dst_base, lay.t[10], lay.t[14]);
        pb.load_abs(lay.t[10]);
        pb.addi(1);
        pb.store_r0_abs(lay.t[10]);
        pb.load_abs(lay.t[13]);
        pb.addi(1);
        pb.store_r0_abs(lay.t[13]);
        pb.jmp(&l_in);
        pb.label(&l_ind);
        pb.jmp(&l_dbl);
        pb.label(&l_ddone);
    }

    // Precompute `CL_DOT[pt_off + p] = Σ_{ci=0}^{w-1} COL_W[ci] * CLAIMED_VALS[cl_off + p*w + ci]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // m = 0..total_mats
    pb.label("p4_cld_m");
    pb.load_abs(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_cld_done");
    emit_load_idx(pb, lay.mat_w, lay.t[7]);
    pb.store_r0_abs(lay.t[8]); // w
    emit_load_idx(pb, lay.mat_npts, lay.t[7]);
    pb.store_r0_abs(lay.t[9]); // npts
    emit_load_idx(pb, lay.mat_pt_off, lay.t[7]);
    pb.store_r0_abs(lay.t[10]); // pt_off
    emit_load_idx(pb, lay.mat_cl_off, lay.t[7]);
    pb.store_r0_abs(lay.t[11]); // cl_off
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]); // p
    pb.label("p4_cld_p");
    pb.load_abs(lay.t[9]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[12]);
    pb.beq(2, "p4_cld_mnxt");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[13]); // acc = 0
    pb.movi(0);
    pb.store_r0_abs(lay.t[14]); // ci = 0..w
    pb.label("p4_cld_c");
    pb.load_abs(lay.t[8]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.beq(2, "p4_cld_cdone");
    emit_load_idx(pb, lay.claimed_vals, lay.t[11]);
    pb.store_abs(lay.t[15]);
    emit_load_idx(pb, lay.col_w, lay.t[14]);
    pb.ext5_mul_abs(lay.t[15]);
    pb.ext5_add_abs(lay.t[13]);
    pb.store_abs(lay.t[13]);
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.load_abs(lay.t[14]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[14]);
    pb.jmp("p4_cld_c");
    pb.label("p4_cld_cdone");
    emit_store_idx_from(pb, lay.cl_dot, lay.t[10], lay.t[13]);
    pb.load_abs(lay.t[10]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[10]);
    pb.load_abs(lay.t[12]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[12]);
    pb.jmp("p4_cld_p");
    pb.label("p4_cld_mnxt");
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_cld_m");
    pb.label("p4_cld_done");

    // --- Commit phase (`r = 0..rounds`): read `FRI_COMMITS[r]`, observe, PoW, sample `FRI_BETAS[r]` ---
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // r = 0..rounds
    pb.label("p4_cp_loop");
    pb.load_abs(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_cp_done");
    pb.load_abs(lay.t[7]);
    pb.scale_r0(16, lay.fri_commits);
    pb.store_r0_abs(lay.t[8]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_read_digest16");
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_digest_limbs");
    pb.read_wit_scalar(); // commit_pow_witness
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.p_cpow);
    pb.bne_imm(0, "p4_cp_pow_nz");
    // `commit_pow_bits == 0`: enforce `witness == 0`, neither observe nor squeeze (Plonky3)!
    pb.load_abs(ram::ARG0);
    pb.bne_imm(0, fail_label);
    pb.jmp("p4_cp_pow_ok");
    pb.label("p4_cp_pow_nz");
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.p_cpow);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_ch_sample_bits");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, fail_label);
    pb.label("p4_cp_pow_ok");
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(lay.t[8]);
    emit_store_idx_from(pb, lay.fri_betas, lay.t[7], lay.t[8]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_cp_loop");
    pb.label("p4_cp_done");

    // Read & observe `FINAL_POLY[0..fin_poly_len]`, observe `FRI_ARITIES[0..rounds]`, check `query_pow`, sample `Q_INDICES[0..nq]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_fp_loop");
    pb.load_abs(lay.p_fin_poly_len);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_fp_done");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[8]);
    emit_store_idx_from(pb, lay.final_poly, lay.t[7], lay.t[8]);
    emit_v7ch_obs_ext5_addr(pb, lay.t[8]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_fp_loop");
    pb.label("p4_fp_done");

    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_oa_loop");
    pb.load_abs(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_oa_done");
    emit_load_idx(pb, lay.fri_arities, lay.t[7]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_oa_loop");
    pb.label("p4_oa_done");

    pb.read_wit_scalar(); // query_pow_witness
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.p_qpow);
    pb.bne_imm(0, "p4_qp_nz");
    // `query_pow_bits == 0`: enforce `witness == 0`, neither observe nor squeeze (Plonky3)!
    pb.load_abs(ram::ARG0);
    pb.bne_imm(0, fail_label);
    pb.jmp("p4_qp_ok");
    pb.label("p4_qp_nz");
    pb.jal("sub_v7ch_observe_val");
    pb.load_abs(lay.p_qpow);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_ch_sample_bits");
    pb.load_abs(ram::RET0);
    pb.bne_imm(0, fail_label);
    pb.label("p4_qp_ok");

    pb.movi(0);
    pb.store_r0_abs(lay.t[7]);
    pb.label("p4_qi_loop");
    pb.load_abs(lay.p_nq);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_qi_done");
    pb.load_abs(lay.t[5]); // log_max_h
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_ch_sample_bits");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[8]);
    emit_store_r0_idx_from(pb, lay.q_indices, lay.t[7], lay.t[8]);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_qi_loop");
    pb.label("p4_qi_done");

    // --- Zero `Q_ROS[0 .. nq * (rounds + 1)]` (challenger is now 100% flushed!) ---
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.load_abs(lay.p_nq);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[7]); // total_ros
    pb.movi(0);
    pb.store_r0_abs(lay.t[8]);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[9]); // zero Ext5
    pb.label("p4_zros");
    pb.load_abs(lay.t[7]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.beq(2, "p4_zros_done");
    emit_store_idx_from(pb, lay.q_ros, lay.t[8], lay.t[9]);
    pb.load_abs(lay.t[8]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[8]);
    pb.jmp("p4_zros");
    pb.label("p4_zros_done");

    // ========================================================================
    // `v7InputMmcs` for each commitment batch `b = 0..n_batches` (`t[7] = b`)!
    // ========================================================================
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // b = 0..n_batches
    pb.label("p4_imm_bat");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_imm_done");

    // Zero `BAT_HAS_H[0..=32]`, compute `b_start` (`t[8]`), `b_end` (`t[9]`), `b_top` (`t[10]`):
    pb.movi(0);
    pb.store_r0_abs(lay.t[11]);
    pb.label("p4_bhh_z");
    pb.load_abs(lay.t[11]);
    pb.beq_imm(33, "p4_bhh_zd");
    pb.movi(0);
    pb.store_r0_abs(lay.t[12]);
    emit_store_r0_idx_from(pb, lay.bat_has_h, lay.t[11], lay.t[12]);
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_bhh_z");
    pb.label("p4_bhh_zd");

    emit_load_idx(pb, lay.bat_mat_start, lay.t[7]);
    pb.store_r0_abs(lay.t[8]); // b_start
    emit_load_idx(pb, lay.bat_mat_cnt, lay.t[7]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]); // b_end
    pb.movi(0);
    pb.store_r0_abs(lay.t[10]); // b_top = 0
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(lay.t[11]); // m = b_start..b_end
    pb.label("p4_btop_loop");
    pb.load_abs(lay.t[9]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.beq(2, "p4_btop_done");
    emit_load_idx(pb, lay.mat_lh, lay.t[11]);
    pb.store_r0_abs(lay.t[12]);
    pb.movi(1);
    pb.store_r0_abs(lay.t[13]);
    emit_store_r0_idx_from(pb, lay.bat_has_h, lay.t[12], lay.t[13]);
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_u32_lt_bool");
    pb.load_abs(ram::RET0);
    pb.beq_imm(0, "p4_btop_nxt");
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(lay.t[10]);
    pb.label("p4_btop_nxt");
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_btop_loop");
    pb.label("p4_btop_done");
    emit_store_r0_idx_from(pb, lay.bat_top_lh, lay.t[7], lay.t[10]);

    // Read `n_unique` (`t[11]`, `1 <= n_unique <= max_dag_nodes`), `active_cnt = n_unique` (`t[12]`):
    pb.read_wit_scalar();
    pb.beq_imm(0, fail_label);
    pb.store_r0_abs(lay.t[11]); // n_unique
    emit_assert_le_imm(pb, lay.t[11], lay.max_dag_nodes);
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(lay.t[12]); // active_cnt

    // Read each unique tallest leaf `u = 0..n_unique` (`t[13] = u`):
    // Hashes all matrices in batch `b` at height `b_top` under `DOM_V7_MERKLE_LEAF` AND computes `NODE_CONTRIB[u]`!
    pb.movi(0);
    pb.store_r0_abs(lay.t[13]);
    pb.label("p4_imml_loop");
    pb.load_abs(lay.t[11]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[13]);
    pb.beq(2, "p4_imml_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // idx_u
    // Assert `idx_u < 2^b_top`:
    emit_load_idx(pb, lay.pow2_u64, lay.t[10]);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[14], std_ram::S0);

    // Inline helper pattern (height `h = b_top`, index `idx = t[14]`, slot `u = t[13]`):
    emit_v7_batch_height_hash_and_contrib(pb, lay, "lf", lay.t[10], lay.t[14], lay.t[13]);
    // `RAM[RET0]` has leaf hash handle; store `NODE_H/LVL/IDX/USED`:
    emit_store_r0_idx_from(pb, lay.node_h, lay.t[13], ram::RET0);
    pb.movi(0);
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_lvl, lay.t[13], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_idx, lay.t[13], lay.t[14]);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[13], std_ram::S0);

    pb.load_abs(lay.t[13]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[13]);
    pb.jmp("p4_imml_loop");
    pb.label("p4_imml_done");

    // Read `n_merges` (`t[14]`), assert `n_unique + n_merges <= max_dag_nodes`, `next_slot = n_unique` (`t[13]`):
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // n_merges
    pb.load_abs(lay.t[11]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_dag_nodes);
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(lay.t[13]); // next_slot = n_unique
    pb.label("p4_immm_loop");
    pb.load_abs(lay.t[14]);
    pb.beq_imm(0, "p4_immm_done");
    pb.subi(1);
    pb.store_r0_abs(lay.t[14]);

    // Call `sub_h3_b2_merkle_step(ARG0 = next_slot, ARG1 = active_cnt, ARG2 = b_top)`:
    pb.load_abs(lay.t[13]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_h3_b2_merkle_step");
    // Save updated `active_cnt`, `par_lvl = RET0`, `par_idx = RET1`:
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(lay.t[12]);
    // `par_h = b_top - par_lvl` -> `t[15]`, `par_idx` -> `t[16]`:
    pb.load_abs(ram::RET0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[15]); // par_h
    pb.load_abs(ram::RET1);
    pb.store_r0_abs(lay.t[16]); // par_idx

    // Default `NODE_CONTRIB[next_slot] = 0`; if `BAT_HAS_H[par_h] == 1`, inject shorter matrices!
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S0);
    emit_store_idx_from(pb, lay.node_contrib, lay.t[13], std_ram::S0);
    emit_load_idx(pb, lay.bat_has_h, lay.t[15]);
    pb.beq_imm(0, "p4_immm_nxt");
    emit_v7_batch_height_hash_and_contrib(pb, lay, "inj", lay.t[15], lay.t[16], lay.t[13]);
    // Compress `NODE_H[next_slot]` with `inj_h = RET0` under `DOM_V7_MERKLE_COMPRESS`!
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(std_ram::S1); // inj_h
    emit_load_idx(pb, lay.node_h, lay.t[13]);
    pb.store_r0_abs(std_ram::S0); // cur par_h
    pb.emit_b2_merkle_node_clean(std_ram::S0, std_ram::S1, std_ram::S2, true);
    emit_store_r0_idx_from(pb, lay.node_h, lay.t[13], std_ram::S2);

    pb.label("p4_immm_nxt");
    pb.load_abs(lay.t[13]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[13]);
    pb.jmp("p4_immm_loop");
    pb.label("p4_immm_done");

    // Enforce single-root DAG invariant: `active_cnt == 1`, `root_slot < next_slot`, `NODE_USED == 0`,
    // `NODE_LVL == b_top`, `NODE_IDX == 0`, `B2_OUT(NODE_H[root_slot]) == BAT_COM[b]`!
    pb.load_abs(lay.t[12]);
    pb.bne_imm(1, fail_label);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // root_slot
    emit_assert_lt_addr(pb, lay.t[14], lay.t[13]);
    emit_load_idx(pb, lay.node_used, lay.t[14]);
    pb.bne_imm(0, fail_label);
    emit_load_idx(pb, lay.node_lvl, lay.t[14]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.bne(2, fail_label);
    emit_load_idx(pb, lay.node_idx, lay.t[14]);
    pb.bne_imm(0, fail_label);
    emit_load_idx(pb, lay.node_h, lay.t[14]);
    pb.store_r0_abs(lay.t[15]); // root_h
    // Compare `B2_OUT(root_h)` against `BAT_COM[b * 16 .. +16]`:
    pb.load_abs(lay.t[7]);
    pb.scale_r0(16, lay.bat_com);
    pb.store_r0_abs(lay.t[16]); // exp_base
    // Copy `exp_base[0..16]` -> `sib_limbs[0..16]` so we can use `emit_assert_b2_eq_limbs`!
    pb.movi(0);
    pb.store_r0_abs(lay.t[17]);
    pb.label("p4_imrcpy");
    pb.load_abs(lay.t[17]);
    pb.beq_imm(16, "p4_imrcpy_d");
    pb.load_abs(lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_r0_abs(lay.t[18]);
    emit_store_r0_idx_from(pb, lay.sib_limbs, lay.t[17], lay.t[18]);
    pb.load_abs(lay.t[17]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p4_imrcpy");
    pb.label("p4_imrcpy_d");
    pb.emit_assert_b2_eq_limbs(lay.t[15], lay.sib_limbs, fail_label);

    // Bind every query `q = 0..nq` to its unique leaf slot `u` & walk `PARENT_SLOT` up to `b_top`,
    // accumulating `NODE_CONTRIB[slot]` into `Q_ROS[q * (rounds + 1) + H_TO_R[h]]`!
    pb.load_abs(lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[14]); // shift = log_max_h - b_top
    pb.movi(0);
    pb.store_r0_abs(lay.t[15]); // q = 0..nq
    pb.label("p4_immq_loop");
    pb.load_abs(lay.p_nq);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.beq(2, "p4_immq_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[16]); // cur_slot = u
    emit_assert_lt_addr(pb, lay.t[16], lay.t[11]); // u < n_unique
    // Assert `NODE_IDX[u] == (Q_INDICES[q] >> shift)`:
    emit_load_idx(pb, lay.q_indices, lay.t[15]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[14]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[17]);
    emit_load_idx(pb, lay.node_idx, lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.bne(2, fail_label);

    // Walk `h` from `b_top` down to `1` (`lvl = 0 .. b_top - 1`, `h = b_top - lvl`):
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(lay.t[17]); // cur_h = b_top
    pb.label("p4_immw_loop");
    pb.load_abs(lay.t[17]);
    pb.beq_imm(0, "p4_immw_done");
    emit_load_idx(pb, lay.bat_has_h, lay.t[17]);
    pb.beq_imm(0, "p4_immw_up");
    // `r = H_TO_R[cur_h]`, `ros_idx = q * (rounds + 1) + r`:
    emit_load_idx(pb, lay.h_to_r, lay.t[17]);
    pb.store_r0_abs(lay.t[18]); // r
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[18]); // ros_idx
    emit_load_idx(pb, lay.node_contrib, lay.t[16]);
    pb.store_abs(lay.t[19]);
    emit_load_idx(pb, lay.q_ros, lay.t[18]);
    pb.ext5_add_abs(lay.t[19]);
    pb.store_abs(lay.t[19]);
    emit_store_idx_from(pb, lay.q_ros, lay.t[18], lay.t[19]);
    pb.label("p4_immw_up");
    emit_load_idx(pb, lay.parent_slot, lay.t[16]);
    pb.store_r0_abs(lay.t[16]);
    pb.load_abs(lay.t[17]);
    pb.subi(1);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p4_immw_loop");
    pb.label("p4_immw_done");

    pb.load_abs(lay.t[15]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[15]);
    pb.jmp("p4_immq_loop");
    pb.label("p4_immq_done");

    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_imm_bat");
    pb.label("p4_imm_done");

    // ========================================================================
    // Query Folding Loop (`t = 0..nq`, `r = 0..rounds`):
    // Assembles `FRI_ROW`, hashes into `FRI_LEAF_H[r, t]`, folds, checks `horner(FINAL_POLY)`!
    // ========================================================================
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // q = 0..nq
    pb.label("p4_qf_loop");
    pb.load_abs(lay.p_nq);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_qf_done");

    emit_load_idx(pb, lay.q_indices, lay.t[7]);
    pb.store_r0_abs(lay.t[8]); // idx = q_indices[q]
    // `ros_base = q * (rounds + 1)` -> `t[9]`:
    pb.load_abs(lay.t[6]);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[9]);

    // If `lfp == 0`, assert `Q_ROS[ros_base + rounds] == 0`:
    pb.load_abs(lay.p_lfp);
    pb.bne_imm(0, "p4_qf_start");
    pb.load_abs(lay.t[9]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[10]);
    emit_load_idx(pb, lay.q_ros, lay.t[10]);
    pb.emit_assert_ext5_zero(fail_label);

    pb.label("p4_qf_start");
    emit_load_idx(pb, lay.q_ros, lay.t[9]);
    pb.store_abs(lay.t[10]); // folded = Q_ROS[ros_base + 0]

    pb.movi(0);
    pb.store_r0_abs(lay.t[11]); // r = 0..rounds
    pb.label("p4_qfr_loop");
    pb.load_abs(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.beq(2, "p4_qfr_done");

    emit_load_idx(pb, lay.fri_arities, lay.t[11]);
    pb.store_r0_abs(lay.t[12]); // a
    emit_load_idx(pb, lay.pow2_u64, lay.t[12]);
    pb.store_r0_abs(lay.t[13]); // arity = 2^a
    emit_load_idx(pb, lay.fri_cum, lay.t[11]);
    pb.store_r0_abs(lay.t[14]); // cum_r

    // `shifted = idx >> cum_r` -> split low `a` bits into `idx_in_group` (`t[15]`) and `group_idx` (`t[16]`):
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[14]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[16]); // group_idx = shifted >> a (after loop)
    pb.movi(0);
    pb.store_r0_abs(lay.t[15]); // idx_in_group = 0
    pb.movi(1);
    pb.store_r0_abs(lay.t[17]); // p2 = 1
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(lay.t[18]); // rem = a
    pb.label("p4_qfg_split");
    pb.load_abs(lay.t[18]);
    pb.beq_imm(0, "p4_qfg_sdone");
    pb.subi(1);
    pb.store_r0_abs(lay.t[18]);
    pb.load_abs(lay.t[16]);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_from_r0(2); // bit
    pb.mov_to_r0(1);
    pb.store_r0_abs(lay.t[16]);
    pb.load_abs(lay.t[17]);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[15]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[15]);
    pb.load_abs(lay.t[17]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p4_qfg_split");
    pb.label("p4_qfg_sdone");

    // Populate `FRI_ROW[0..arity]` (`folded` at `idx_in_group`, `wit_e` at all other slots)
    // AND flatten into `LEAF_VALS[0..arity*5]`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[17]); // slot = 0..arity
    pb.store_r0_abs(lay.t[18]); // lv_pos = 0
    pb.label("p4_qfrow_loop");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.beq(2, "p4_qfrow_done");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.beq(2, "p4_qfrow_self");
    pb.read_wit_ext5();
    pb.store_abs(lay.t[19]);
    pb.jmp("p4_qfrow_st");
    pb.label("p4_qfrow_self");
    pb.load_abs(lay.t[10]);
    pb.store_abs(lay.t[19]);
    pb.label("p4_qfrow_st");
    emit_store_idx_from(pb, lay.fri_row, lay.t[17], lay.t[19]);
    for limb in 0..5u8 {
        pb.load_abs(lay.t[19]);
        pb.ext5_get_limb(limb);
        pb.store_r0_abs(std_ram::S0);
        emit_store_r0_idx_from(pb, lay.leaf_vals, lay.t[18], std_ram::S0);
        pb.load_abs(lay.t[18]);
        pb.addi(1);
        pb.store_r0_abs(lay.t[18]);
    }
    pb.load_abs(lay.t[17]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p4_qfrow_loop");
    pb.label("p4_qfrow_done");

    // Hash `LEAF_VALS[0..arity*5]` under `DOM_V7_MERKLE_LEAF` -> store in `FRI_LEAF_H[r * max_queries + q]`!
    pb.movi(DOM_V7_MERKLE_LEAF as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(lay.leaf_vals);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(lay.t[18]);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_b2_hash_val_slice");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[19]); // leaf_h
    pb.set_reg(2, lay.max_queries);
    pb.load_abs(lay.t[11]); // r
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]); // q
    pb.add_r(2);
    pb.store_r0_abs(lay.t[18]);
    emit_store_r0_idx_from(pb, lay.fri_leaf_h, lay.t[18], lay.t[19]);

    // Multi-arity FRI fold (`s_step = 0..a`, `t[15]` = beta_cur, `t[13]` = half):
    emit_load_idx(pb, lay.fri_betas, lay.t[11]);
    pb.store_abs(lay.t[15]); // beta_cur = betas[r]
    pb.movi(0);
    pb.store_r0_abs(lay.t[17]); // s_step = 0..a
    pb.label("p4_qfold_s");
    pb.load_abs(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.beq(2, "p4_qfold_sdone");
    // `half = arity >> 1` (since `t[13]` starts at `arity`, divide by 2 each step via `SPLIT_U64(BIT)`!):
    pb.load_abs(lay.t[13]);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_to_r0(1);
    pb.store_r0_abs(lay.t[13]); // half
    pb.movi(0);
    pb.store_r0_abs(lay.t[18]); // u = 0..half
    pb.label("p4_qfold_u");
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.beq(2, "p4_qfold_udone");
    // `bits = log_max_h - (cum_r + s_step)`, `pt_idx = 2 * (group_idx * half + u)`:
    pb.load_abs(lay.t[14]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[17]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.sub_r(2);
    pb.store_r0_abs(ram::ARG0); // bits
    pb.load_abs(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[18]);
    pb.add_r(2);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(ram::ARG1); // 2 * (group_idx * half + u)
    pb.jal("sub_h3_domain_point");
    // `x_f = RET0`, `inv_neg2x = CONST_NEG_INV2 * RET1`!
    pb.load_abs(ram::RET0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[19]); // x_f
    pb.load_abs(lay.const_neg_inv2);
    pb.mov_from_r0(2);
    pb.load_abs(ram::RET1);
    pb.mul_r(2);
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S0); // inv_neg2x
    // `e0 = FRI_ROW[2*u]`, `e1 = FRI_ROW[2*u + 1]`:
    pb.load_abs(lay.t[18]);
    pb.scale_r0(2, lay.fri_row);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S1); // e0
    pb.load_abs(lay.t[18]);
    pb.scale_r0(2, lay.fri_row + 1);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_sub_abs(std_ram::S1); // e1 - e0
    pb.store_abs(std_ram::S2);
    pb.load_abs(lay.t[15]); // beta_cur
    pb.ext5_sub_abs(lay.t[19]); // beta_cur - x_f
    pb.ext5_mul_abs(std_ram::S2);
    pb.ext5_mul_abs(std_ram::S0); // * inv_neg2x
    pb.ext5_add_abs(std_ram::S1); // + e0
    pb.store_abs(std_ram::S2);
    emit_store_idx_from(pb, lay.fri_row, lay.t[18], std_ram::S2);
    pb.load_abs(lay.t[18]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[18]);
    pb.jmp("p4_qfold_u");
    pb.label("p4_qfold_udone");
    pb.load_abs(lay.t[15]);
    pb.ext5_mul_abs(lay.t[15]);
    pb.store_abs(lay.t[15]); // beta_cur = beta_cur^2
    pb.load_abs(lay.t[17]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[17]);
    pb.jmp("p4_qfold_s");
    pb.label("p4_qfold_sdone");

    // `folded = FRI_ROW[0] + beta_cur * Q_ROS[ros_base + r + 1]`:
    pb.load_abs(lay.t[9]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.add_r(2);
    pb.addi(1);
    pb.store_r0_abs(lay.t[18]);
    emit_load_idx(pb, lay.q_ros, lay.t[18]);
    pb.ext5_mul_abs(lay.t[15]);
    pb.ext5_add_abs(lay.fri_row);
    pb.store_abs(lay.t[10]);

    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_qfr_loop");
    pb.label("p4_qfr_done");

    // Evaluate `horner(FINAL_POLY, fin_x)` where `fin_x = v7_domain_point(log_max_h, cum[rounds], idx >> cum[rounds])`
    // and assert `folded == horner`!
    emit_load_idx(pb, lay.fri_cum, lay.t[6]);
    pb.store_r0_abs(lay.t[11]); // cum_fin
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(lay.t[11]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.sub_r(2);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_domain_point");
    pb.load_abs(ram::RET0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[11]); // fin_x

    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[12]); // horner = 0
    pb.load_abs(lay.p_fin_poly_len);
    pb.store_r0_abs(lay.t[13]);
    pb.label("p4_qhor_loop");
    pb.load_abs(lay.t[13]);
    pb.beq_imm(0, "p4_qhor_done");
    pb.subi(1);
    pb.store_r0_abs(lay.t[13]);
    emit_load_idx(pb, lay.final_poly, lay.t[13]);
    pb.store_abs(lay.t[14]);
    pb.load_abs(lay.t[12]);
    pb.ext5_mul_abs(lay.t[11]);
    pb.ext5_add_abs(lay.t[14]);
    pb.store_abs(lay.t[12]);
    pb.jmp("p4_qhor_loop");
    pb.label("p4_qhor_done");
    pb.load_abs(lay.t[10]);
    pb.emit_assert_ext5_eq_abs(lay.t[12], fail_label);

    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_qf_loop");
    pb.label("p4_qf_done");

    // ========================================================================
    // `v7FriMmcs` for each commit round `r = 0..rounds` (`t[7] = r`)!
    // ========================================================================
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // r = 0..rounds
    pb.label("p4_fmm_loop");
    pb.load_abs(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "p4_fmm_done");

    // `shift_r = fri_cum[r + 1]` (`t[8]`), `top_r = log_max_h - shift_r` (`t[9]`):
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[8]);
    emit_load_idx(pb, lay.fri_cum, lay.t[8]);
    pb.store_r0_abs(lay.t[8]); // shift_r
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.sub_r(2);
    pb.store_r0_abs(lay.t[9]); // top_r

    // Read `n_unique` (`t[10]`), initialize `NODE_H[u] = 0, NODE_LVL = 0, NODE_USED = 0, NODE_IDX = wit_s`:
    pb.read_wit_scalar();
    pb.beq_imm(0, fail_label);
    pb.store_r0_abs(lay.t[10]); // n_unique
    emit_assert_le_imm(pb, lay.t[10], lay.max_dag_nodes);
    pb.movi(0);
    pb.store_r0_abs(lay.t[11]); // u = 0..n_unique
    pb.label("p4_fmml_init");
    pb.load_abs(lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.beq(2, "p4_fmml_id");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[12]); // idx_u
    emit_load_idx(pb, lay.pow2_u64, lay.t[9]);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[12], std_ram::S0);
    pb.movi(0);
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_h, lay.t[11], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_lvl, lay.t[11], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_used, lay.t[11], std_ram::S0);
    emit_store_r0_idx_from(pb, lay.node_idx, lay.t[11], lay.t[12]);
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_fmml_init");
    pb.label("p4_fmml_id");

    // Bind every query `q = 0..nq` -> `u`: assert `u < n_unique`, `NODE_IDX[u] == q_idx >> shift_r`,
    // and populate/match `NODE_H[u] == FRI_LEAF_H[r * max_queries + q]`!
    pb.movi(0);
    pb.store_r0_abs(lay.t[11]); // q = 0..nq
    pb.label("p4_fmmq_loop");
    pb.load_abs(lay.p_nq);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.beq(2, "p4_fmmq_done");
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[12]); // u
    emit_assert_lt_addr(pb, lay.t[12], lay.t[10]);
    emit_load_idx(pb, lay.q_indices, lay.t[11]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(lay.t[13]);
    emit_load_idx(pb, lay.node_idx, lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[13]);
    pb.bne(2, fail_label);

    pb.set_reg(2, lay.max_queries);
    pb.load_abs(lay.t[7]);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[13]);
    emit_load_idx(pb, lay.fri_leaf_h, lay.t[13]);
    pb.store_r0_abs(lay.t[14]); // q_leaf_h (!= 0)
    emit_load_idx(pb, lay.node_h, lay.t[12]);
    pb.beq_imm(0, "p4_fmmq_set");
    // Two queries hit the same FRI commit leaf: assert their 64-byte BLAKE2b digests match!
    pb.store_r0_abs(lay.t[15]);
    pb.emit_read_b2_digest64(lay.t[15], lay.sib_limbs);
    pb.emit_assert_b2_eq_limbs(lay.t[14], lay.sib_limbs, fail_label);
    pb.jmp("p4_fmmq_nxt");
    pb.label("p4_fmmq_set");
    emit_store_r0_idx_from(pb, lay.node_h, lay.t[12], lay.t[14]);
    pb.label("p4_fmmq_nxt");
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_fmmq_loop");
    pb.label("p4_fmmq_done");

    // Verify EVERY unique leaf `u = 0..n_unique` has `NODE_H[u] != 0`:
    pb.movi(0);
    pb.store_r0_abs(lay.t[11]);
    pb.label("p4_fmm_chk");
    pb.load_abs(lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[11]);
    pb.beq(2, "p4_fmm_chkd");
    emit_load_idx(pb, lay.node_h, lay.t[11]);
    pb.beq_imm(0, fail_label);
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_fmm_chk");
    pb.label("p4_fmm_chkd");

    // Run `n_merges` single-root DAG merges (`t[11] = next_slot`, `t[12] = active_cnt`, `t[13] = n_merges`):
    pb.load_abs(lay.t[10]);
    pb.store_r0_abs(lay.t[11]); // next_slot = n_unique
    pb.store_r0_abs(lay.t[12]); // active_cnt = n_unique
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[13]); // n_merges
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_dag_nodes);
    pb.label("p4_fmmm_loop");
    pb.load_abs(lay.t[13]);
    pb.beq_imm(0, "p4_fmmm_done");
    pb.subi(1);
    pb.store_r0_abs(lay.t[13]);
    pb.load_abs(lay.t[11]);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[12]);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(lay.t[9]);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_h3_b2_merkle_step");
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(lay.t[12]);
    pb.load_abs(lay.t[11]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[11]);
    pb.jmp("p4_fmmm_loop");
    pb.label("p4_fmmm_done");

    // Assert `active_cnt == 1`, `root_slot < next_slot`, `USED == 0`, `LVL == top_r`, `IDX == 0`, `== FRI_COMMITS[r]`:
    pb.load_abs(lay.t[12]);
    pb.bne_imm(1, fail_label);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[13]); // root_slot
    emit_assert_lt_addr(pb, lay.t[13], lay.t[11]);
    emit_load_idx(pb, lay.node_used, lay.t[13]);
    pb.bne_imm(0, fail_label);
    emit_load_idx(pb, lay.node_lvl, lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
    pb.bne(2, fail_label);
    emit_load_idx(pb, lay.node_idx, lay.t[13]);
    pb.bne_imm(0, fail_label);
    emit_load_idx(pb, lay.node_h, lay.t[13]);
    pb.store_r0_abs(lay.t[14]);
    pb.load_abs(lay.t[7]);
    pb.scale_r0(16, lay.fri_commits);
    pb.store_r0_abs(lay.t[15]);
    pb.movi(0);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p4_fmrcpy");
    pb.load_abs(lay.t[16]);
    pb.beq_imm(16, "p4_fmrcpy_d");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_r0_abs(lay.t[17]);
    emit_store_r0_idx_from(pb, lay.sib_limbs, lay.t[16], lay.t[17]);
    pb.load_abs(lay.t[16]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_fmrcpy");
    pb.label("p4_fmrcpy_d");
    pb.emit_assert_b2_eq_limbs(lay.t[14], lay.sib_limbs, fail_label);

    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("p4_fmm_loop");
    pb.label("p4_fmm_done");
}

/// Inline helper: for commitment batch `b` (`t[8]=b_start, t[9]=b_end`), reads all matrices at height
/// `MEM[h_addr]` at node index `MEM[idx_addr]`, appends all `Val`s to `LEAF_VALS`, hashes the
/// concatenated slice under `DOM_V7_MERKLE_LEAF` into `ram::RET0`, and stores the exact `Ext5`
/// reduced-opening contribution into `NODE_CONTRIB[MEM[slot_addr]]`!
/// Uses ONLY `std_ram::S*` + `lay.t[17..20]` (preserves `lay.t[0..17]`)!
fn emit_v7_batch_height_hash_and_contrib(
    pb: &mut ProgramBuilder,
    lay: &Hop3RamLayout,
    tag: &str,
    h_addr: u64,
    idx_addr: u64,
    slot_addr: u64,
) {
    // 1. Compute `x_coset = 7 * v7_domain_point(h, idx)` into `lay.t[17]`:
    pb.load_abs(h_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(idx_addr);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_h3_domain_point");
    pb.load_abs(ram::RET0);
    pb.scale_r0(GOLDILOCKS_GENERATOR as u8, 0);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[17]); // x_coset

    // 2. `leaf_pos = 0` (`t[18]`), `contrib = 0` (`t[19]`):
    pb.movi(0);
    pb.store_r0_abs(lay.t[18]);
    pb.ext5_from_r0();
    pb.store_abs(lay.t[19]);

    // 3. Loop `m = b_start .. b_end` (`ram::STD_S0` = m):
    pb.load_abs(lay.t[8]);
    pb.store_r0_abs(ram::STD_S0);
    let l_m = format!("p4_bhc_m_{tag}");
    let l_md = format!("p4_bhc_md_{tag}");
    let l_mn = format!("p4_bhc_mn_{tag}");
    let l_c = format!("p4_bhc_c_{tag}");
    let l_cd = format!("p4_bhc_cd_{tag}");
    let l_p = format!("p4_bhc_p_{tag}");
    let l_pd = format!("p4_bhc_pd_{tag}");
    pb.label(&l_m);
    pb.load_abs(lay.t[9]);
    pb.mov_from_r0(2);
    pb.load_abs(ram::STD_S0);
    pb.beq(2, &l_md);
    emit_load_idx(pb, lay.mat_lh, ram::STD_S0);
    pb.mov_from_r0(2);
    pb.load_abs(h_addr);
    pb.bne(2, &l_mn);

    // Read `w = MAT_W[m]` `Val`s from `wit_s`, append to `LEAF_VALS`, accumulate `op_dot = Σ COL_W[ci] * v` (`ram::STD_S3`):
    emit_load_idx(pb, lay.mat_w, ram::STD_S0);
    pb.store_r0_abs(ram::STD_S1); // w
    pb.load_abs(lay.t[18]);
    pb.mov_from_r0(2);
    pb.load_abs(ram::STD_S1);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_leaf_vals);
    pb.movi(0);
    pb.store_r0_abs(ram::STD_S2); // ci = 0..w
    pb.ext5_from_r0();
    pb.store_abs(ram::STD_S3); // op_dot = 0
    pb.label(&l_c);
    pb.load_abs(ram::STD_S1);
    pb.mov_from_r0(2);
    pb.load_abs(ram::STD_S2);
    pb.beq(2, &l_cd);
    pb.read_wit_scalar();
    pb.store_r0_abs(std_ram::S0);
    emit_store_r0_idx_from(pb, lay.leaf_vals, lay.t[18], std_ram::S0);
    pb.load_abs(lay.t[18]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[18]);
    // `op_dot += COL_W[ci] * v`:
    emit_load_idx(pb, lay.col_w, ram::STD_S2);
    pb.store_abs(std_ram::S1);
    pb.load_abs(std_ram::S0);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S1);
    pb.mov_to_r0(2);
    pb.ext5_mul_r0();
    pb.ext5_add_abs(ram::STD_S3);
    pb.store_abs(ram::STD_S3);
    pb.load_abs(ram::STD_S2);
    pb.addi(1);
    pb.store_r0_abs(ram::STD_S2);
    pb.jmp(&l_c);
    pb.label(&l_cd);

    // Loop `p = 0..MAT_NPTS[m]` (`ram::STD_S1 = npts`, `ram::STD_S2 = p`, `ram::STD_S4 = pt_off`, `ram::STD_S5 = oidx_start`):
    emit_load_idx(pb, lay.mat_npts, ram::STD_S0);
    pb.store_r0_abs(ram::STD_S1);
    emit_load_idx(pb, lay.mat_pt_off, ram::STD_S0);
    pb.store_r0_abs(ram::STD_S4);
    emit_load_idx(pb, lay.mat_oidx_start, ram::STD_S0);
    pb.store_r0_abs(ram::STD_S5);
    pb.movi(0);
    pb.store_r0_abs(ram::STD_S2);
    pb.label(&l_p);
    pb.load_abs(ram::STD_S1);
    pb.mov_from_r0(2);
    pb.load_abs(ram::STD_S2);
    pb.beq(2, &l_pd);
    // `den = MAT_PTS[pt_off + p] - x_coset`, invert via `sub_ext5_inv` -> `RET0`:
    pb.load_abs(ram::STD_S4);
    pb.mov_from_r0(2);
    pb.load_abs(ram::STD_S2);
    pb.add_r(2);
    pb.store_r0_abs(ram::STD_S6); // pt_idx
    emit_load_idx(pb, lay.mat_pts, ram::STD_S6);
    pb.ext5_sub_abs(lay.t[17]);
    pb.jal("sub_ext5_inv");
    // `term = OPEN_W[oidx_start + p] * (CL_DOT[pt_idx] - op_dot) * RET0`:
    pb.load_abs(ram::RET0);
    pb.store_abs(std_ram::S1); // inv_den
    emit_load_idx(pb, lay.cl_dot, ram::STD_S6);
    pb.ext5_sub_abs(ram::STD_S3);
    pb.ext5_mul_abs(std_ram::S1);
    pb.store_abs(std_ram::S1);
    pb.load_abs(ram::STD_S5);
    pb.mov_from_r0(2);
    pb.load_abs(ram::STD_S2);
    pb.add_r(2);
    pb.store_r0_abs(ram::STD_S7);
    emit_load_idx(pb, lay.open_w, ram::STD_S7);
    pb.ext5_mul_abs(std_ram::S1);
    pb.ext5_add_abs(lay.t[19]);
    pb.store_abs(lay.t[19]);
    pb.load_abs(ram::STD_S2);
    pb.addi(1);
    pb.store_r0_abs(ram::STD_S2);
    pb.jmp(&l_p);
    pb.label(&l_pd);

    pb.label(&l_mn);
    pb.load_abs(ram::STD_S0);
    pb.addi(1);
    pb.store_r0_abs(ram::STD_S0);
    pb.jmp(&l_m);
    pb.label(&l_md);

    // Store `NODE_CONTRIB[slot] = t[19]` and hash `LEAF_VALS[0..t[18]]` under `DOM_V7_MERKLE_LEAF` -> `RET0`!
    emit_store_idx_from(pb, lay.node_contrib, slot_addr, lay.t[19]);
    pb.movi(DOM_V7_MERKLE_LEAF as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(lay.leaf_vals);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(lay.t[18]);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_b2_hash_val_slice");
}

/* ============================================================================
 * Top-Level `build_prog_verify_batch_v7` Compiler
 * ============================================================================ */

/// Compiles the complete, unforgeable `PROG_VERIFY_BATCH_V7` Micro-VM program.
/// - `enforce_cdhz25_floor = true`: production `CDHZ25` 128-bit PQ floor & full buffers (`m=24`/`m=27`).
/// - `enforce_cdhz25_floor = false`: small-parameter CPU E2E mode (100% identical verification logic).
pub fn build_prog_verify_batch_v7(enforce_cdhz25_floor: bool) -> CompiledHop3Program {
    let lay = Hop3RamLayout::new(enforce_cdhz25_floor);
    let mut pb = ProgramBuilder::new();
    emit_stdlib_init(&mut pb);

    // Initialize fixed algebraic constants & 33-entry power/root tables (`TWO_ADIC_ROOTS[0..=32]`):
    pb.movi(1);
    pb.ext5_from_r0();
    pb.movi(0);
    pb.ext5_mul_x_add_r0(); // E = [0, 1, 0, 0, 0] = X
    pb.store_abs(lay.const_x);
    pb.movi_val(Val::new(GOLDILOCKS_GENERATOR).inverse());
    pb.store_r0_abs(lay.const_inv7);
    pb.movi_val(-Val::new(INV_2_U64));
    pb.store_r0_abs(lay.const_neg_inv2);

    // `TWO_ADIC_ROOTS[32] = omega_32`, `INV_TWO_ADIC_ROOTS[32] = omega_32^{-1}` -> square down to `0`!
    pb.movi_val(two_adic_root(32));
    pb.store_r0_abs(lay.t[0]);
    pb.movi_val(two_adic_root(32).inverse());
    pb.store_r0_abs(lay.t[1]);
    pb.movi(33);
    pb.store_r0_abs(lay.t[2]);
    pb.label("init_roots");
    pb.load_abs(lay.t[2]);
    pb.beq_imm(0, "init_roots_d");
    pb.subi(1);
    pb.store_r0_abs(lay.t[2]);
    emit_store_r0_idx_from(&mut pb, lay.two_adic_roots, lay.t[2], lay.t[0]);
    emit_store_r0_idx_from(&mut pb, lay.inv_two_adic_roots, lay.t[2], lay.t[1]);
    pb.load_abs(lay.t[0]);
    pb.mov_from_r0(2);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[0]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[1]);
    pb.jmp("init_roots");
    pb.label("init_roots_d");

    // `POW2_U64[k] = 2^k`, `INV_POW2[k] = (2^k)^{-1}` for `k = 0..=32`:
    pb.movi(1);
    pb.store_r0_abs(lay.t[0]); // pow2 = 1
    pb.store_r0_abs(lay.t[1]); // inv_pow2 = 1
    pb.movi(0);
    pb.store_r0_abs(lay.t[2]);
    pb.label("init_pow2");
    pb.load_abs(lay.t[2]);
    pb.beq_imm(33, "init_pow2_d");
    emit_store_r0_idx_from(&mut pb, lay.pow2_u64, lay.t[2], lay.t[0]);
    emit_store_r0_idx_from(&mut pb, lay.inv_pow2, lay.t[2], lay.t[1]);
    pb.load_abs(lay.t[0]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[0]);
    pb.set_reg(2, INV_2_U64);
    pb.load_abs(lay.t[1]);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[1]);
    pb.load_abs(lay.t[2]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[2]);
    pb.jmp("init_pow2");
    pb.label("init_pow2_d");

    // 1. Read public statement `(innerVkDigest64, claimDigest64)` via `OP_READ_PUB_IO(0..7)`:
    pb.emit_read_pub_digest64(0, lay.pub_inner_vk);
    pb.emit_read_pub_digest64(4, lay.pub_claim_dig);

    // 2. Decode, validate & authenticate `System` VK against `PUB_INNER_VK`:
    emit_phase1_system_vk(&mut pb, &lay, enforce_cdhz25_floor, "fail");

    // 3. Decode `BatchPreamble`, authenticate `PUB_CLAIM_DIG`, run `V7BatchChallenger`, pinning, LogUp:
    emit_phase2_and_3_preamble_and_challenger(&mut pb, &lay, "fail");

    // 4. Verify EVERY shard (`constraintsOk` + Tensor Multi-Arity FRI + `v7InputMmcs` + `v7FriMmcs`):
    emit_phase4_shard_loop(&mut pb, &lay, "fail");

    // 5. Cross-shard LogUp balance closure (`TOTAL_LOGUP == 0`) -> `HALT_ACCEPT(r0 = 1)`!
    pb.load_abs(lay.total_logup);
    pb.emit_assert_ext5_zero("fail");
    pb.movi(1);
    pb.halt_accept();

    // Subroutines & rejection trap:
    emit_h3_subroutines(&mut pb, &lay, "fail");
    emit_stdlib_subroutines_for_hop3(&mut pb, "fail");
    pb.emit_fail_trap("fail");

    let labels = pb.labels_snapshot();
    let prog = pb.finish();
    let prog_rom_digest_64 = compute_prog_rom_digest64(&prog);
    CompiledHop3Program {
        prog,
        prog_rom_digest_64,
        mem_size: lay.mem_size,
        enforce_cdhz25_floor,
        labels,
    }
}

/* ============================================================================
 * Witness Tape Encoder (`encode_hop3_witness_tapes`)
 * ============================================================================ */

fn push_digest16_scalars(out: &mut Vec<Val>, dig: &Digest64) {
    for &w in dig {
        out.push(Val::from_u64(w & 0xFFFF_FFFF));
        out.push(Val::from_u64(w >> 32));
    }
}

/// Validates `(sys, pb)` via `verify_v7_batch_ref` and encodes the exact `(wit_s, wit_e)`
/// witness tapes consumed 1-to-1 by [`build_prog_verify_batch_v7`].
pub fn encode_hop3_witness_tapes(
    sys: &DecodedV7System,
    pb_proof: &V7PinnedBatchProof,
    enforce_cdhz25_floor: bool,
) -> Result<(Vec<Val>, Vec<Ext5>), WireError> {
    if enforce_cdhz25_floor && !sys.params.meets_cdhz25_floor() {
        return Err(WireError::InvalidParams("v7 system violates CDHZ25 floor"));
    }
    verify_v7_batch_ref(sys, pb_proof)?;

    let mut wit_s: Vec<Val> = Vec::new();
    let mut wit_e: Vec<Ext5> = Vec::new();
    let p = &sys.params;

    // Phase 1: System VK
    wit_s.push(Val::from_u64(p.log_blowup as u64));
    wit_s.push(Val::from_u64(p.log_final_poly_len as u64));
    wit_s.push(Val::from_u64(p.max_log_arity as u64));
    wit_s.push(Val::from_u64(p.num_queries as u64));
    wit_s.push(Val::from_u64(p.commit_pow_bits as u64));
    wit_s.push(Val::from_u64(p.query_pow_bits as u64));
    wit_s.push(Val::from_u64(sys.circuits.len() as u64));
    for c in &sys.circuits {
        wit_s.push(Val::from_u64(c.main_width as u64));
        wit_s.push(Val::from_u64(c.preprocessed_width as u64));
        wit_s.push(Val::from_u64(c.preprocessed_height as u64));
        wit_s.push(Val::from_u64(c.max_constraint_degree as u64));
        wit_s.push(Val::from_u64(c.lookup_group_size as u64));
        wit_s.push(Val::from_u64(c.nodes.len() as u64));
        wit_s.push(Val::from_u64(c.lookup_prefix_len as u64));
        for &nd in &c.nodes {
            match nd {
                V7Node::Const(v) => {
                    wit_s.push(Val::ZERO);
                    wit_s.push(v);
                }
                V7Node::Var { source, next, col } => {
                    wit_s.push(Val::ONE);
                    wit_s.push(Val::from_u64(source as u64));
                    wit_s.push(Val::from_u64(u64::from(next)));
                    wit_s.push(Val::from_u64(col as u64));
                }
                V7Node::Public(i) => {
                    wit_s.push(Val::from_u64(2));
                    wit_s.push(Val::from_u64(i as u64));
                }
                V7Node::IsFirstRow => wit_s.push(Val::from_u64(3)),
                V7Node::IsLastRow => wit_s.push(Val::from_u64(4)),
                V7Node::IsTransition => wit_s.push(Val::from_u64(5)),
                V7Node::Add(a, b) => {
                    wit_s.push(Val::from_u64(6));
                    wit_s.push(Val::from_u64(a as u64));
                    wit_s.push(Val::from_u64(b as u64));
                }
                V7Node::Sub(a, b) => {
                    wit_s.push(Val::from_u64(7));
                    wit_s.push(Val::from_u64(a as u64));
                    wit_s.push(Val::from_u64(b as u64));
                }
                V7Node::Mul(a, b) => {
                    wit_s.push(Val::from_u64(8));
                    wit_s.push(Val::from_u64(a as u64));
                    wit_s.push(Val::from_u64(b as u64));
                }
                V7Node::Neg(a) => {
                    wit_s.push(Val::from_u64(9));
                    wit_s.push(Val::from_u64(a as u64));
                }
            }
        }
        wit_s.push(Val::from_u64(c.zeros.len() as u64));
        for &z in &c.zeros {
            wit_s.push(Val::from_u64(z as u64));
        }
        wit_s.push(Val::from_u64(c.lookups.len() as u64));
        for lk in &c.lookups {
            wit_s.push(Val::from_u64(lk.multiplicity as u64));
            wit_s.push(Val::from_u64(lk.args.len() as u64));
            for &a in &lk.args {
                wit_s.push(Val::from_u64(a as u64));
            }
        }
    }
    match &sys.preprocessed_commit {
        None => wit_s.push(Val::ZERO),
        Some(d) => {
            wit_s.push(Val::ONE);
            push_digest16_scalars(&mut wit_s, d);
        }
    }

    // Phase 2: BatchPreamble
    wit_s.push(Val::from_u64(pb_proof.headers.len() as u64));
    for h in &pb_proof.headers {
        for &a in &h.active {
            wit_s.push(if a { Val::ONE } else { Val::ZERO });
        }
        push_digest16_scalars(&mut wit_s, &h.stage1_commit);
        for &ld in &h.log_degrees {
            wit_s.push(Val::from_u64(ld as u64));
        }
        wit_s.push(Val::from_u64(h.claims.len() as u64));
        for cl in &h.claims {
            wit_s.push(Val::from_u64(cl.len() as u64));
            for &v in cl {
                wit_s.push(v);
            }
        }
    }
    wit_s.push(Val::from_u64(pb_proof.messages.len() as u64));
    for m in &pb_proof.messages {
        wit_s.push(Val::from_u64(m.args.len() as u64));
        for &v in &m.args {
            wit_s.push(v);
        }
        wit_s.push(m.multiplicity);
    }

    // Replay `V7BatchChallenger` in lockstep to produce exact inverses & Merkle traces:
    let seed = sys.params.challenger_seed();
    let mut ch = V7BatchChallenger::new(&seed);
    ch.observe_usize(5);
    ch.observe_usize(1);
    ch.observe_usize(3);
    ch.observe_digest64(&sys.vk_digest_64);
    ch.observe_usize(sys.circuits.len());
    for c in &sys.circuits {
        ch.observe_usize(c.constraint_count());
        ch.observe_usize(c.max_constraint_degree);
        ch.observe_usize(c.preprocessed_height);
        ch.observe_usize(c.preprocessed_width);
        ch.observe_usize(c.main_width);
        ch.observe_usize(c.stage2_width());
        ch.observe_usize(c.lookup_group_size);
    }
    if let Some(ref pc) = sys.preprocessed_commit {
        ch.observe_digest64(pc);
    }
    ch.observe_usize(pb_proof.headers.len());
    for h in &pb_proof.headers {
        for &a in &h.active {
            ch.observe_val(if a { Val::ONE } else { Val::ZERO });
        }
        ch.observe_digest64(&h.stage1_commit);
        ch.observe_usize(h.log_degrees.len());
        for &ld in &h.log_degrees {
            ch.observe_usize(ld as usize);
        }
        ch.observe_usize(h.claims.len());
        for cl in &h.claims {
            ch.observe_usize(cl.len());
            for &v in cl {
                ch.observe_val(v);
            }
        }
    }
    ch.observe_usize(pb_proof.messages.len());
    for m in &pb_proof.messages {
        ch.observe_usize(m.args.len());
        for &v in &m.args {
            ch.observe_val(v);
        }
        ch.observe_val(m.multiplicity);
    }

    let z0 = ch.sample_ext5();
    for shard_pins in &pb_proof.pinned {
        for row in shard_pins {
            for &v in row {
                wit_e.push(v);
                ch.observe_ext5(v);
            }
        }
    }
    let beta = ch.sample_ext5();
    ch.observe_ext5(beta);
    let gamma = ch.sample_ext5();
    ch.observe_ext5(gamma);

    let fp_msg = |args: &[Val]| -> Ext5 {
        let mut acc = Ext5::ZERO;
        for &a in args.iter().rev() {
            acc = acc * gamma + ext5_from_base(a);
        }
        acc
    };
    for m in &pb_proof.messages {
        wit_e.push((beta + fp_msg(&m.args)).inverse());
    }
    for h in &pb_proof.headers {
        for cl in &h.claims {
            wit_e.push((beta + fp_msg(cl)).inverse());
        }
    }

    // Phase 4: Per shard
    let lb = sys.params.log_blowup;
    for (shard_idx, ((_header, proof), pins)) in pb_proof
        .headers
        .iter()
        .zip(&pb_proof.proofs)
        .zip(&pb_proof.pinned)
        .enumerate()
    {
        let act: Vec<usize> = proof
            .active
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| b.then_some(i))
            .collect();
        let mut sch = ch.clone();
        sch.observe_usize(shard_idx);
        push_digest16_scalars(&mut wit_s, &proof.stage2_commit);
        sch.observe_digest64(&proof.stage2_commit);
        for &ia in &proof.intermediate_accumulators {
            wit_e.push(ia);
            sch.observe_ext5(ia);
        }
        let _alpha = sch.sample_ext5();
        push_digest16_scalars(&mut wit_s, &proof.quotient_commit);
        sch.observe_digest64(&proof.quotient_commit);
        let zeta = sch.sample_ext5();

        // Build `batch_mats` and emit opened rows (`wit_e`):
        type MatOpening = (usize, Vec<Ext5>, Vec<Vec<Ext5>>);
        let mut commits: Vec<Digest64> = Vec::new();
        let mut batch_mats: Vec<Vec<MatOpening>> = Vec::new();
        commits.push(proof.stage1_commit);
        let mut m0 = Vec::new();
        for (pos, &ci) in act.iter().enumerate() {
            let k = proof.log_degrees[pos] as usize;
            let nxt = zeta * ext5_from_base(two_adic_root(k));
            let pfw = sys.pinned_fixed_width(ci);
            for row in &proof.stage1_opened[pos] {
                for &v in row {
                    wit_e.push(v);
                }
            }
            let mut rows = proof.stage1_opened[pos].clone();
            rows.push(pins[pos][pfw..].to_vec());
            m0.push((k, vec![zeta, nxt, z0], rows));
        }
        batch_mats.push(m0);

        commits.push(proof.stage2_commit);
        let mut m1 = Vec::new();
        for (pos, _) in act.iter().enumerate() {
            let k = proof.log_degrees[pos] as usize;
            let nxt = zeta * ext5_from_base(two_adic_root(k));
            for row in &proof.stage2_opened[pos] {
                for &v in row {
                    wit_e.push(v);
                }
            }
            m1.push((k, vec![zeta, nxt], proof.stage2_opened[pos].clone()));
        }
        batch_mats.push(m1);

        commits.push(proof.quotient_commit);
        let mut m2 = Vec::new();
        for (pos, _) in act.iter().enumerate() {
            let k = proof.log_degrees[pos] as usize;
            for row in &proof.quotient_opened[pos] {
                for &v in row {
                    wit_e.push(v);
                }
            }
            m2.push((k, vec![zeta], proof.quotient_opened[pos].clone()));
        }
        batch_mats.push(m2);

        if let Some(pc) = sys.preprocessed_commit {
            commits.push(pc);
            let mut m3 = Vec::new();
            for ci in 0..sys.circuits.len() {
                if let Some(slot) = sys.preprocessed_indices[ci] {
                    for row in &proof.preprocessed_opened[slot] {
                        for &v in row {
                            wit_e.push(v);
                        }
                    }
                    let mut rows = proof.preprocessed_opened[slot].clone();
                    if let Some(pos) = act.iter().position(|&c| c == ci) {
                        let k = proof.log_degrees[pos] as usize;
                        let nxt = zeta * ext5_from_base(two_adic_root(k));
                        let pfw = sys.pinned_fixed_width(ci);
                        rows.push(pins[pos][..pfw].to_vec());
                        m3.push((k, vec![zeta, nxt, z0], rows));
                    } else {
                        let k = sys.circuits[ci].preprocessed_height.trailing_zeros() as usize;
                        m3.push((k, vec![zeta], rows));
                    }
                }
            }
            batch_mats.push(m3);
        }

        for mats in &batch_mats {
            for (_, _, rows) in mats {
                for row in rows {
                    for &v in row {
                        sch.observe_ext5(v);
                    }
                }
            }
        }

        // `constraintsOk` inverses (`3` per active circuit):
        for &ld in proof.log_degrees.iter().take(act.len()) {
            let k = ld as usize;
            let van = zeta.exp_power_of_2(k) - Ext5::ONE;
            let last = ext5_from_base(two_adic_root(k).inverse());
            wit_e.push(van.inverse());
            wit_e.push((zeta - Ext5::ONE).inverse());
            wit_e.push((zeta - last).inverse());
        }

        // Tensor FRI schedule & challenger:
        let mut max_w = 0usize;
        let mut hist: BTreeMap<usize, usize> = BTreeMap::new();
        let mut distinct_h: Vec<usize> = Vec::new();
        for mats in &batch_mats {
            for (k, pts, rows) in mats {
                let lh = k + lb;
                if !distinct_h.contains(&lh) {
                    distinct_h.push(lh);
                }
                max_w = max_w.max(rows[0].len());
                *hist.entry(lh).or_insert(0) += pts.len();
            }
        }
        distinct_h.sort_by(|a, b| b.cmp(a));
        let log_max_h = distinct_h[0];
        let max_open = hist.values().copied().max().unwrap_or(0);
        let arities = v7_fold_schedule(&distinct_h, p.log_final_height(), p.max_log_arity);
        let rounds = arities.len();
        let fp = &proof.opening_proof;

        let k_col = tensor_num_challenges(max_w);
        let k_open = tensor_num_challenges(max_open);
        let col_ch: Vec<Ext5> = (0..k_col).map(|_| sch.sample_ext5()).collect();
        let open_ch: Vec<Ext5> = (0..k_open).map(|_| sch.sample_ext5()).collect();
        let col_w = tensor_weights(&col_ch, max_w);
        let open_w = tensor_weights(&open_ch, max_open);

        let mut betas = Vec::with_capacity(rounds);
        for r in 0..rounds {
            push_digest16_scalars(&mut wit_s, &fp.commit_phase_commits[r]);
            sch.observe_digest64(&fp.commit_phase_commits[r]);
            wit_s.push(fp.commit_pow_witnesses[r]);
            if !sch.check_witness(p.commit_pow_bits, fp.commit_pow_witnesses[r]) {
                return Err(WireError::InvalidPow);
            }
            betas.push(sch.sample_ext5());
        }
        for &c in &fp.final_poly {
            wit_e.push(c);
            sch.observe_ext5(c);
        }
        for &a in &arities {
            sch.observe_usize(a);
        }
        wit_s.push(fp.query_pow_witness);
        if !sch.check_witness(p.query_pow_bits, fp.query_pow_witness) {
            return Err(WireError::InvalidPow);
        }
        let q_indices: Vec<usize> = (0..p.num_queries).map(|_| sch.sample_bits(log_max_h)).collect();

        // `v7InputMmcs` for each commitment batch `b`:
        for (b, (com, mats)) in commits.iter().zip(&batch_mats).enumerate() {
            let dims: Vec<(usize, usize)> =
                mats.iter().map(|(k, _, rows)| (rows[0].len(), k + lb)).collect();
            let b_top = dims.iter().map(|&(_, lh)| lh).max().unwrap_or(0);
            let b_indices: Vec<usize> = q_indices.iter().map(|&idx| idx >> (log_max_h - b_top)).collect();
            let tr = trace_v7_pruned_mmcs(
                com,
                &dims,
                &b_indices,
                &fp.input_openings[b].opened_values,
                &fp.input_openings[b].sibling_hashes,
            )?;

            wit_s.push(Val::from_u64(tr.unique_leaves.len() as u64));
            for (idx_u, tallest_vals, _) in &tr.unique_leaves {
                wit_s.push(Val::from_u64(*idx_u as u64));
                wit_s.extend_from_slice(tallest_vals);
                let x = ext5_from_base(v7_coset_point(b_top, 0, *idx_u));
                for (k, pts, _) in mats {
                    if k + lb == b_top {
                        for &z in pts {
                            wit_e.push((z - x).inverse());
                        }
                    }
                }
            }
            wit_s.push(Val::from_u64(tr.merges.len() as u64));
            for m in &tr.merges {
                wit_s.push(Val::from_u64(m.kind as u64));
                match m.kind {
                    0 => {
                        wit_s.push(Val::from_u64(m.left_slot as u64));
                        wit_s.push(Val::from_u64(m.right_slot as u64));
                    }
                    1 | 2 => {
                        wit_s.push(Val::from_u64(m.left_slot as u64));
                        push_digest16_scalars(&mut wit_s, &m.sibling_digest);
                    }
                    _ => unreachable!(),
                }
                let par_h = b_top - (m.level + 1);
                if !m.inject_vals.is_empty() {
                    wit_s.extend_from_slice(&m.inject_vals);
                    let x = ext5_from_base(v7_coset_point(par_h, 0, m.parent_idx));
                    for (k, pts, _) in mats {
                        if k + lb == par_h {
                            for &z in pts {
                                wit_e.push((z - x).inverse());
                            }
                        }
                    }
                }
            }
            wit_s.push(Val::from_u64(tr.root_slot as u64));
            for &slot in &tr.query_to_leaf_slot {
                wit_s.push(Val::from_u64(slot as u64));
            }
        }

        // Recompute `fri_rows` while emitting `sibling_values` (`wit_e`) for the query loop:
        let mut cum = vec![0usize; rounds + 1];
        for r in 0..rounds {
            cum[r + 1] = cum[r] + arities[r];
        }
        let mut fri_rows: Vec<Vec<Vec<Ext5>>> = vec![Vec::with_capacity(p.num_queries); rounds];
        for (t, &idx) in q_indices.iter().enumerate() {
            let mut ros = vec![Ext5::ZERO; rounds + 1];
            for r in 0..=rounds {
                let j = cum[r];
                let x = ext5_from_base(v7_coset_point(log_max_h, j, idx >> j));
                let mut o_idx = 0usize;
                for (b, mats) in batch_mats.iter().enumerate() {
                    for (m, (k, pts, rows)) in mats.iter().enumerate() {
                        if k + lb + j != log_max_h {
                            continue;
                        }
                        let opened = &fp.input_openings[b].opened_values[t][m];
                        for (&z, claimed) in pts.iter().zip(rows.iter()) {
                            let mut c_acc = Ext5::ZERO;
                            for (ci, (&cl_v, &op_v)) in claimed.iter().zip(opened.iter()).enumerate() {
                                c_acc += col_w[ci] * (cl_v - ext5_from_base(op_v));
                            }
                            ros[r] += open_w[o_idx] * c_acc * (z - x).inverse();
                            o_idx += 1;
                        }
                    }
                }
            }
            let mut folded = ros[0];
            for r in 0..rounds {
                let a = arities[r];
                let arity = 1usize << a;
                let step_op = &fp.commit_phase_openings[r];
                for &sv in &step_op.sibling_values[t] {
                    wit_e.push(sv);
                }
                let group_idx = idx >> (cum[r] + a);
                let idx_in_group = (idx >> cum[r]) & (arity - 1);
                let mut row = Vec::with_capacity(arity);
                for slot in 0..arity {
                    if slot == idx_in_group {
                        row.push(folded);
                    } else if slot < idx_in_group {
                        row.push(step_op.sibling_values[t][slot]);
                    } else {
                        row.push(step_op.sibling_values[t][slot - 1]);
                    }
                }
                fri_rows[r].push(row.clone());
                let mut cur = row;
                let mut beta_cur = betas[r];
                for s_step in 0..a {
                    let half = 1usize << (a - 1 - s_step);
                    let mut next = Vec::with_capacity(half);
                    for u in 0..half {
                        let x_f = crate::v7_wire::v7_domain_point(
                            log_max_h,
                            cum[r] + s_step,
                            2 * (group_idx * half + u),
                        );
                        let inv_neg2x = ext5_from_base((-(x_f + x_f)).inverse());
                        let e0 = cur[2 * u];
                        let e1 = cur[2 * u + 1];
                        next.push(e0 + (beta_cur - ext5_from_base(x_f)) * (e1 - e0) * inv_neg2x);
                    }
                    cur = next;
                    beta_cur = beta_cur.square();
                }
                folded = cur[0] + beta_cur * ros[r + 1];
            }
        }

        // `v7FriMmcs` for each commit round `r`:
        for r in 0..rounds {
            let arity = 1usize << arities[r];
            let r_indices: Vec<usize> = q_indices.iter().map(|&idx| idx >> cum[r + 1]).collect();
            let r_opened: Vec<Vec<Vec<Val>>> = fri_rows[r]
                .iter()
                .map(|row| {
                    let mut flat = Vec::with_capacity(arity * 5);
                    for &e in row {
                        flat.extend_from_slice(BasedVectorSpace::<Val>::as_basis_coefficients_slice(&e));
                    }
                    vec![flat]
                })
                .collect();
            let tr = trace_v7_pruned_mmcs(
                &fp.commit_phase_commits[r],
                &[(arity * 5, log_max_h - cum[r + 1])],
                &r_indices,
                &r_opened,
                &fp.commit_phase_openings[r].sibling_hashes,
            )?;
            wit_s.push(Val::from_u64(tr.unique_leaves.len() as u64));
            for (idx_u, _, _) in &tr.unique_leaves {
                wit_s.push(Val::from_u64(*idx_u as u64));
            }
            for &slot in &tr.query_to_leaf_slot {
                wit_s.push(Val::from_u64(slot as u64));
            }
            wit_s.push(Val::from_u64(tr.merges.len() as u64));
            for m in &tr.merges {
                wit_s.push(Val::from_u64(m.kind as u64));
                match m.kind {
                    0 => {
                        wit_s.push(Val::from_u64(m.left_slot as u64));
                        wit_s.push(Val::from_u64(m.right_slot as u64));
                    }
                    1 | 2 => {
                        wit_s.push(Val::from_u64(m.left_slot as u64));
                        push_digest16_scalars(&mut wit_s, &m.sibling_digest);
                    }
                    _ => unreachable!(),
                }
            }
            wit_s.push(Val::from_u64(tr.root_slot as u64));
        }
    }

    Ok((wit_s, wit_e))
}

/* ============================================================================
 * `Hop3V7AggrAir` (`AirSpec`) + Prover & Verifier
 * ============================================================================ */

/// Unforgeable `Hop 3` Protocol `v7` Batch Verifier AIR (`CoreChipAir` v2 Micro-VM).
#[derive(Clone, Debug)]
pub struct Hop3V7AggrAir {
    pub compiled: CompiledHop3Program,
    pub inner_vk_digest_64: Digest64,
    pub claim_digest_64: Digest64,
}

impl Hop3V7AggrAir {
    /// Constructs a `Hop 3` AIR spec for `(inner_vk_digest_64, claim_digest_64)` under
    /// `enforce_cdhz25_floor` (`true` = production `CDHZ25`, `false` = small CPU E2E).
    pub fn new(
        inner_vk_digest_64: Digest64,
        claim_digest_64: Digest64,
        enforce_cdhz25_floor: bool,
    ) -> Self {
        let compiled = build_prog_verify_batch_v7(enforce_cdhz25_floor);
        Self {
            compiled,
            inner_vk_digest_64,
            claim_digest_64,
        }
    }

    /// Returns the immutable [`Hop3RomSpec`] pinned by `Hop 4`.
    pub fn rom_spec(&self) -> Hop3RomSpec {
        self.compiled.rom_spec()
    }

    /// Canonical `144 B` `Hop 3` public input bytes
    /// (`b"ix/whir/hop3/v2\0" || innerVkDigest64 || claimDigest64`).
    pub fn encode_pub_io_bytes(inner_vk_digest_64: &Digest64, claim_digest_64: &Digest64) -> Vec<u8> {
        let mut out = Vec::with_capacity(144);
        out.extend_from_slice(HOP3_PUB_IO_DOMAIN);
        out.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_bytes(claim_digest_64));
        out
    }

    /// Executes **100% of `PROG_VERIFY_BATCH_V7`** in the authenticated `MicroVM` over raw
    /// layout-8 `vk_bytes` + bincode `proof_bytes` and compiles the complete trace into `C = 20`
    /// columns of length `2^log_n`. Rejects any invalid/tampered proof fail-closed!
    pub fn build_witness_trace_from_bytes(
        &self,
        vk_bytes: &[u8],
        proof_bytes: &[u8],
        log_n: usize,
    ) -> Result<Vec<Vec<Val>>, WireError> {
        let sys = decode_v7_key_bytes(vk_bytes, self.compiled.enforce_cdhz25_floor)?;
        let pb_proof = decode_v7_pinned_batch_proof(proof_bytes)?;
        self.build_witness_trace(&sys, &pb_proof, log_n)
    }

    /// Executes **100% of `PROG_VERIFY_BATCH_V7`** in the authenticated `MicroVM` over a decoded
    /// `DecodedV7System` + `V7PinnedBatchProof` and compiles the trace into `C = 20` columns.
    pub fn build_witness_trace(
        &self,
        sys: &DecodedV7System,
        pb_proof: &V7PinnedBatchProof,
        log_n: usize,
    ) -> Result<Vec<Vec<Val>>, WireError> {
        if sys.vk_digest_64 != self.inner_vk_digest_64 {
            return Err(WireError::InvalidEnvelope("Hop 3 innerVkDigest64 mismatch"));
        }
        if pb_proof.claim_digest_64() != self.claim_digest_64 {
            return Err(WireError::InvalidEnvelope("Hop 3 claimDigest64 mismatch"));
        }
        let (wit_s, wit_e) =
            encode_hop3_witness_tapes(sys, pb_proof, self.compiled.enforce_cdhz25_floor)?;
        let mut pub_io = BTreeMap::new();
        for (base, dig) in [(0u64, &self.inner_vk_digest_64), (4u64, &self.claim_digest_64)] {
            for k in 0..4usize {
                pub_io.insert(
                    base + k as u64,
                    [
                        dig[2 * k] as u32,
                        (dig[2 * k] >> 32) as u32,
                        dig[2 * k + 1] as u32,
                        (dig[2 * k + 1] >> 32) as u32,
                    ],
                );
            }
        }
        let max_steps = (1usize << (log_n - 2)).min((1 << 24) - 1);
        let trace = run_micro_vm(
            &self.compiled.prog,
            &pub_io,
            &wit_s,
            &wit_e,
            self.compiled.mem_size,
            max_steps,
        )
        .map_err(|_| WireError::Hop4ConstraintMismatch)?;
        if trace.wit_scalars_consumed != wit_s.len() || trace.wit_ext5s_consumed != wit_e.len() {
            return Err(WireError::Hop4ConstraintMismatch);
        }
        let needed = crate::micro_vm::estimate_micro_vm_macro_rows(&self.compiled.prog, &trace);
        let avail = (1usize << (log_n - 2)) - crate::gadgets::XOR_LUT_MACRO_ROWS;
        if needed > avail {
            return Err(WireError::InvalidParams(
                "Hop 3 trace exceeds 2^log_n compute macro-row capacity",
            ));
        }
        Ok(compile_micro_vm_trace_to_air(
            &self.compiled.prog,
            &trace,
            log_n,
        ))
    }
}

impl AirSpec for Hop3V7AggrAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        Self::encode_pub_io_bytes(&self.inner_vk_digest_64, &self.claim_digest_64)
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        let mut out = Vec::with_capacity(19);
        out.extend(digest64_to_pub_io_tuples(0, &self.inner_vk_digest_64));
        out.extend(digest64_to_pub_io_tuples(4, &self.claim_digest_64));
        out.extend(micro_vm_boundary_tuples(
            &self.compiled.prog_rom_digest_64,
            self.compiled.prog.len(),
            self.compiled.mem_size,
        ));
        out
    }

    fn eval_air_constraints(
        &self,
        z_hi: &[Ext5],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        eval_core_air_constraints(z_hi, w_cur, w_shift, zeta)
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
        eval_core_logup_leaves_folded(z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus)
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
        eval_core_16_logup_leaves_base(g, m_hi, w_cur, w_shift, alpha_lu, beta_bus)
    }
}

/// Proves a real Protocol `v7` `(DecodedV7System, V7PinnedBatchProof)` through unforgeable
/// `Hop 3` (`PROG_VERIFY_BATCH_V7`, transparent `F9 04`).
pub fn prove_hop3_transparent(
    sys: &DecodedV7System,
    pb_proof: &V7PinnedBatchProof,
    hop3_params: &WhirParams,
    enforce_cdhz25_floor: bool,
    backend: WhirBackend,
    panel_cols: Option<usize>,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats, Hop3RomSpec), WireError> {
    let air = Hop3V7AggrAir::new(
        sys.vk_digest_64,
        pb_proof.claim_digest_64(),
        enforce_cdhz25_floor,
    );
    let cols = air.build_witness_trace(sys, pb_proof, hop3_params.log_n)?;
    let (proof, root0, stats) =
        prove_air_transparent(&air, hop3_params, &cols, backend, panel_cols);
    Ok((proof, root0, stats, air.rom_spec()))
}

/// Verifies a `Hop 3` transparent `F9 04` proof bound to `(inner_vk_digest_64, claim_digest_64)`
/// and `enforce_cdhz25_floor` (`progRomDigest64`).
pub fn verify_hop3_transparent(
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_params: &WhirParams,
    enforce_cdhz25_floor: bool,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let air = Hop3V7AggrAir::new(*inner_vk_digest_64, *claim_digest_64, enforce_cdhz25_floor);
    verify_air_transparent(&air, hop3_params, proof)
}
