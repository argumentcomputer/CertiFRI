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
//! 3. Reads `BatchPreamble` (`1 <= S <= 8` headers + `messages`), streams framed header
//!    claims (`u64le(n_claims) || concat_i (u64le(len_i) || vals_i)`) into
//!    `BLAKE2b-512(DOM_V7_CLAIM)`, and asserts equality with `claimDigest64`.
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
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, DOM_V7_ABS_BATCH, DOM_V7_CLAIM,
    DOM_V7_MERKLE_COMPRESS, DOM_V7_MERKLE_LEAF, DOM_V7_SQZ_BATCH, DOM_V7_VK, DOM_V7_VK_AUTH,
    INV_2_U64, LOGUP_LEAVES_PER_MACRO, SignedBusTuple, digest64_to_pub_io_tuples,
    eval_core_16_logup_leaves_base, eval_core_air_constraints, eval_core_logup_leaves_folded,
    micro_vm_boundary_tuples,
};
use crate::hop4_air::{Hop4ProofStats, prove_air_transparent, verify_air_transparent};
use crate::micro_vm::{
    MicroInstr, ProgramBuilder, SPLIT_MODE_BIT, SPLIT_MODE_BYTE, SPLIT_MODE_U32,
    compile_micro_vm_trace_to_air,
    compute_prog_rom_digest64, ram, run_micro_vm,
};
use crate::transcript::WhirDomain;
use crate::v7_wire::{
    DecodedV7System, V7BatchChallenger, V7KeyCircuit, V7Node, V7PinnedBatchProof,
    check_v7_fixed_active_ok, decode_v7_key_bytes, decode_v7_pinned_batch_proof,
    hash_v7_domain as v7_hash_domain, tensor_num_challenges, tensor_weights, trace_v7_pruned_mmcs,
    v7_coset_point, v7_fold_schedule, verify_v7_batch_ref,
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

/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7` authenticated VK digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_VK64_HEX: &str = "2c7f02f75e2826c3146373c47b39da7326ba06089075e4c447774f96aa2cce9c3fe0ea35790c7d15ade36f04f342054986a61d0aa37ea17f12a350efc3394502";
/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7-a` authenticated VK digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_A_VK64_HEX: &str = "00a0545cb6ce712d067efbc96e26111c7a811b6ec973f192a2c926ea2031a3b9ed7d8136abbed9c396783beeb373f1336c46570f74f178435885b2f9565ceabd";
/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `hop25-tiling2-v7-a` (`FixedHopV7Full` narrow-tiling shrinker for `aggregation-v7-a`) authenticated VK digest from `ix-0.6/tools/formal-aiur.keys`.
pub const HOP25_TILING2_V7_A_VK64_HEX: &str = "e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6";
/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7-c` authenticated VK digest from `ix-0.6/tools/formal-aiur.keys`.
pub const AGGREGATION_V7_C_VK64_HEX_OPT: Option<&str> = Some("40d039f0d30b9ce5eda586e7551edcc78ceb4748cf708857602c2e86d5d34d8891c517162525b0cb9db9a401e0ce8ec0626e98bbef5424d31353de1a90abb88e");
/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `hop25-tiling2-v7-c` (`FixedHopV7Full` narrow-tiling shrinker for `aggregation-v7-c`) authenticated VK digest from `ix-0.6/tools/formal-aiur.keys`.
pub const HOP25_TILING2_V7_C_VK64_HEX_OPT: Option<&str> = Some("2bee9f707b099b568fb936e500ff9258aadd61bafcb44ea124923308387bc34d3d58da8b9d87d952ae2a5bc50ed6ac9ec70fc564d139fdf41dcfd7d5b7dbe65f");

/// Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) ROM length (`§8.7`).
pub const HOP3_CDHZ25_PROG_ROM_LEN: usize = 24_872;
/// Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) RAM size (`§8.7`).
pub const HOP3_CDHZ25_MEM_SIZE: usize = 36_662;
/// Pinned production `Hop 3` (`CoreChipAir` v2 `PROG_VERIFY_BATCH_V7`, `cdhz25 = true`) `progRomDigest64` (`§8.7`).
pub const HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX: &str = "59312cc7af9e93b101a95ccb15d33fb20e8f8ebff35b295bb081bee0a11eb3e65cfdcd68bba47d875c37b6940ed7b4e654186ec0e44f4595aaeee7b8c85bdb9b";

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

/// Computes `v7ClaimDigest64 = DOM_V7_CLAIM.hash(canonical_bincode_claims_bytes)` matching
/// `Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64` and `Ix.Cert.V7` (`"ix/v7/claim/dig\0"` over
/// `u64le(n_rows) || concat_i (u64le(row_i.len) || concat_j u64le(v_{i,j}))`).
#[inline]
pub fn v7_claim_digest64(claims_bytes: &[u8]) -> Digest64 {
    v7_hash_domain(DOM_V7_CLAIM, claims_bytes)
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
    max_dag_nodes: u64,

    // Fixed scalars & constants:
    pub_inner_vk: u64,  // 16 (`inner_vk_auth_64` under `DOM_V7_VK_AUTH`)
    v7_vk_dig: u64,     // 16 (`v7_vk_digest_64` under `DOM_V7_VK`, used in `v7BatchInit`)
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
    dp_t: [u64; 4],          // 4 * 256 = 1024 (`omega_h^{bitrev(idx,h)}` byte LUT)
    dp_it: [u64; 4],         // 4 * 256 = 1024 (`omega_h^{-bitrev(idx,h)}` byte LUT)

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
    total_claims: u64, // exact same RAM offset (2684) as former `total_claim_vals`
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
    lkp_pref: u64,   // 9 * 5 = 45 (O(g) prefix products for p4_lko)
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
    dot_acc: u64,     // max_width + 1 (running `Ext5` dot-product accumulator for `p4_bhc_c`)

    // Pruned Merkle DAG table (`[used, parent_slot, idx, h, lvl]` packed into 1 cell per slot!
    // Also aliases `NODE_EVAL[0..node_len]` during the disjoint `constraintsOk` phase!):
    node_h: u64,       // max_dag_nodes (>= max_nodes!)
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
            max_dag_nodes,
        ) = if enforce_cdhz25_floor {
            (
                32u64, 4096, 512, 1024, 512, 2048, 128, 512, 64, 256, 2048, 96, 4096, 512, 256,
                256, 200, 12, 4096,
            )
        } else {
            (
                8u64, 256, 64, 128, 64, 256, 32, 128, 32, 128, 256, 32, 512, 128, 64, 64, 32, 8,
                512,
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
        let v7_vk_dig = alloc(16);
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
        let dp_t = [alloc(256), alloc(256), alloc(256), alloc(256)];
        let dp_it = [alloc(256), alloc(256), alloc(256), alloc(256)];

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
        let total_claims = alloc(1);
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
        let lkp_pref = alloc(45);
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
        let leaf_vals = alloc(16);
        let dot_acc = alloc(max_width + 1);

        let node_h = alloc(max_dag_nodes);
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
            max_dag_nodes,
            pub_inner_vk,
            v7_vk_dig,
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
            dp_t,
            dp_it,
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
            total_claims,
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
            lkp_pref,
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
            dot_acc,
            node_h,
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

/// Reads 16 canonical `u32` witness limbs (`8` `u64` words = 1 `Digest64`) emitted in
/// `(hi0, lo1, hi1, lo0)` pair order directly from `wit_s` into `OP_B2_FEED_U32_PAIR`.
/// Precondition: `E[0]` ALREADY holds the starting `pair_id` (`pair_base + pair_offset`)!
/// Postcondition: `E[0]` holds `starting_pair_id + 3`.
/// `OP_B2_FEED_U32_PAIR` (`d_pack` mode 4) cryptographically enforces `< 2^32` on all 4 limbs
/// per pair via `ByteXorLut`, avoiding `sub_h3_read_digest16` RAM traffic (`41` instrs total!).
fn emit_read_and_feed_u32_digest_from_e0(pb: &mut ProgramBuilder) {
    for p in 0..4u64 {
        if p > 0 {
            pb.ext5_get_limb(0);
            pb.addi(1);
            pb.ext5_from_r0(); // E[0] = next pair_id
        }
        pb.read_wit_scalar();
        pb.mov_from_r0(1); // r1 = hi0 (E[0] preserved!)
        pb.read_wit_scalar();
        pb.mov_from_r0(2); // r2 = lo1
        pb.read_wit_scalar();
        pb.mov_from_r0(3); // r3 = hi1
        pb.read_wit_scalar(); // r0 = lo0
        pb.b2_feed_u32_pair();
    }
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
    // Leaf subroutine (`r3 = RA` preserved; 16 instrs!).
    pb.label("sub_h3_u32_lt_bool");
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG1);
    pb.mov_from_r0(2); // r2 = b
    pb.load_mem(ram::ARG0); // r0 = a
    pb.sub_r(2); // r0 = a - b mod p (`hi32 != 0` iff `a < b`!)
    pb.split_u64(SPLIT_MODE_U32); // r1 = hi32
    pb.movi(0);
    pb.beq(1, "h3_lt_false");
    pb.set_reg(1, 0);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0);
    pb.ret();
    pb.label("h3_lt_false");
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0);
    pb.ret();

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

    // 4. `sub_h3_domain_point` & `sub_h3_domain_point_fwd`:
    // Computes `RET0 = TWO_ADIC_ROOTS[bits] ^ bitrev(idx, bits)` (and in `sub_h3_domain_point`,
    // `RET1 = INV_TWO_ADIC_ROOTS[bits] ^ bitrev(idx, bits)`) using `4×256` precomputed byte LUTs
    // (`dp_t`, `dp_it`, leveraging the exact identity `ω_h^{bitrev(idx,h)} = ∏_m ω_{m+1}^{bit_m(idx)}`).
    // Strictly enforces `bits <= 32` and `idx < 2^bits` fail-closed!
    // Leaf subroutine (`r3 = RA` saved in `std_ram::S15`; zero call-stack traffic!).
    let emit_dp_body = |pb: &mut ProgramBuilder, with_inv: bool, tag: &str| {
        let l_ok = format!("h3_dp_ok_{tag}");
        pb.set_reg(1, 0);
        pb.mov_to_r0(3);
        pb.ext5_from_r0();
        pb.store_mem(std_ram::S15); // save RA
        // Validate `bits <= 32`:
        pb.load_mem(ram::ARG0);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // fallthrough guarantees r1 == 0!
        pb.load_mem(ram::ARG0);
        pb.mov_from_r0(2);
        pb.movi(32);
        pb.sub_r(2);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        // Validate `idx < 2^32`, and if `bits < 32` validate `idx < POW2_U64[bits]`:
        pb.load_mem(ram::ARG1);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.load_mem(ram::ARG0);
        pb.mov_from_r0(2);
        pb.movi(32);
        pb.beq(2, &l_ok);
        pb.mov_to_r0(2);
        pb.mov_from_r0(1); // r1 = bits
        pb.load_mem(lay.pow2_u64);
        pb.subi(1);
        pb.mov_from_r0(3); // r3 = 2^bits - 1
        pb.set_reg(1, 0);
        pb.load_mem(ram::ARG1);
        pb.mov_from_r0(2); // r2 = idx
        pb.mov_to_r0(3);
        pb.sub_r(2);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.label(&l_ok);
        // `r1 == 0`: Split `idx` into 4 bytes packed in `E = [b3, b2, b1, b0, 0]`, assert `q3 == 0`!
        pb.load_mem(ram::ARG1);
        pb.split_u64(SPLIT_MODE_BYTE); // r0 = b0, r1 = q0
        pb.ext5_from_r0(); // E = [b0]
        pb.mov_to_r0(1);
        pb.split_u64(SPLIT_MODE_BYTE); // r0 = b1, r1 = q1
        pb.ext5_mul_x_add_r0(); // E = [b1, b0]
        pb.mov_to_r0(1);
        pb.split_u64(SPLIT_MODE_BYTE); // r0 = b2, r1 = q2
        pb.ext5_mul_x_add_r0(); // E = [b2, b1, b0]
        pb.mov_to_r0(1);
        pb.split_u64(SPLIT_MODE_BYTE); // r0 = b3, r1 = q3
        pb.ext5_mul_x_add_r0(); // E = [b3, b2, b1, b0, 0]
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.store_mem(std_ram::S14); // S14 = [b3, b2, b1, b0, 0]!
        // `RET0 = dp_t[0][b0] * dp_t[1][b1] * dp_t[2][b2] * dp_t[3][b3]`:
        // (`E` STILL `[b3, b2, b1, b0, 0]` for `b0`!)
        pb.ext5_get_limb(3);
        pb.mov_from_r0(1);
        pb.load_mem(lay.dp_t[0]);
        pb.mov_from_r0(2); // r2 = acc
        for &(limb, tbl) in &[(2u8, lay.dp_t[1]), (1u8, lay.dp_t[2]), (0u8, lay.dp_t[3])] {
            pb.set_reg(1, 0);
            pb.load_mem(std_ram::S14);
            pb.ext5_get_limb(limb);
            pb.mov_from_r0(1);
            pb.load_mem(tbl);
            pb.mul_r(2);
            pb.mov_from_r0(2);
        }
        pb.set_reg(1, 0);
        pb.mov_to_r0(2);
        pb.ext5_from_r0();
        pb.store_mem(ram::RET0);
        if with_inv {
            // `RET1 = dp_it[0][b0] * dp_it[1][b1] * dp_it[2][b2] * dp_it[3][b3]`:
            pb.load_mem(std_ram::S14); // r1 == 0!
            pb.ext5_get_limb(3);
            pb.mov_from_r0(1);
            pb.load_mem(lay.dp_it[0]);
            pb.mov_from_r0(2);
            for &(limb, tbl) in &[(2u8, lay.dp_it[1]), (1u8, lay.dp_it[2]), (0u8, lay.dp_it[3])] {
                pb.set_reg(1, 0);
                pb.load_mem(std_ram::S14);
                pb.ext5_get_limb(limb);
                pb.mov_from_r0(1);
                pb.load_mem(tbl);
                pb.mul_r(2);
                pb.mov_from_r0(2);
            }
            pb.set_reg(1, 0);
            pb.mov_to_r0(2);
            pb.ext5_from_r0();
            pb.store_mem(ram::RET1);
        }
        pb.load_mem(std_ram::S15); // r1 == 0!
        pb.mov_from_r0(3); // r3 = RA
        pb.ret();
    };
    pb.label("sub_h3_domain_point");
    emit_dp_body(pb, true, "both");

    pb.label("sub_h3_domain_point_fwd");
    emit_dp_body(pb, false, "fwd");

    // 5. `sub_h3_shr`: computes `MEM[ARG0] >> MEM[ARG1]` (exact bit-shift right) into `RET0`.
    // Leaf subroutine (`r3 = RA` preserved!): skips 8 bits at a time via `SPLIT_U64(BYTE)` then `0..7` bits!
    pb.label("sub_h3_shr");
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG1);
    pb.mov_from_r0(2); // r2 = shift
    pb.load_mem(ram::ARG0); // E = [val, 0, 0, 0, 0]
    pb.label("h3_shr_bytes");
    pb.mov_to_r0(2);
    pb.subi(8);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "h3_shr_loop");
    pb.mov_to_r0(2);
    pb.subi(8);
    pb.mov_from_r0(2);
    pb.ext5_get_limb(0);
    pb.split_u64(SPLIT_MODE_BYTE);
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.jmp("h3_shr_bytes");
    pb.label("h3_shr_loop");
    pb.set_reg(1, 0);
    pb.mov_to_r0(2);
    pb.beq(1, "h3_shr_done");
    pb.subi(1);
    pb.mov_from_r0(2);
    pb.ext5_get_limb(0);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.jmp("h3_shr_loop");
    pb.label("h3_shr_done");
    pb.store_mem(ram::RET0); // r1 == 0, E == [val, 0, 0, 0, 0]!
    pb.ret();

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

    // 7. Direct `OP_B2_FEED_VAL_PAIR` helper for consecutive `Ext5` cells (ZERO `BLK_W` staging!).
    // Emits `n_pairs` `OP_B2_FEED_VAL_PAIR` calls starting at Val index `val_start` (`r3 = pair_id`, `r1_zero`).
    #[derive(Clone, Copy)]
    enum Ext5Src {
        ConstBase(u64),
        PtrCell(u64),
    }
    let emit_feed_ext5_vals_block =
        |pb: &mut ProgramBuilder, src: Ext5Src, val_start: u64, n_pairs: u64, r1_is_zero_init: bool| {
            let mut cur_cell: Option<u64> = None;
            let mut r1_zero = r1_is_zero_init;
            let load_cell = |pb: &mut ProgramBuilder, c: u64, r1_z: &mut bool| {
                if !*r1_z {
                    pb.set_reg(1, 0);
                }
                match src {
                    Ext5Src::ConstBase(base) => {
                        pb.load_mem(base + c);
                        *r1_z = true;
                    }
                    Ext5Src::PtrCell(ptr_addr) => {
                        pb.load_mem(ptr_addr);
                        pb.mov_from_r0(1);
                        pb.load_mem(c);
                        *r1_z = false;
                    }
                }
            };
            for p in 0..n_pairs {
                let v0 = val_start + 2 * p;
                let v1 = v0 + 1;
                let c0 = v0 / 5;
                let l0 = (v0 % 5) as u8;
                let c1 = v1 / 5;
                let l1 = (v1 % 5) as u8;
                if c0 == c1 {
                    if cur_cell != Some(c0) {
                        load_cell(pb, c0, &mut r1_zero);
                        cur_cell = Some(c0);
                    }
                    pb.ext5_get_limb(l0);
                    pb.mov_from_r0(1);
                    pb.ext5_get_limb(l1);
                    pb.mov_from_r0(2);
                    pb.mov_to_r0(3);
                    pb.b2_feed_val_pair();
                    r1_zero = false;
                } else {
                    debug_assert_eq!(l0, 4);
                    debug_assert_eq!(l1, 0);
                    debug_assert_eq!(c1, c0 + 1);
                    if cur_cell != Some(c0) {
                        load_cell(pb, c0, &mut r1_zero);
                    }
                    pb.ext5_get_limb(4);
                    pb.mov_from_r0(2); // r2 = w0 (preserved across load_cell!)
                    load_cell(pb, c1, &mut r1_zero);
                    cur_cell = Some(c1);
                    pb.mov_to_r0(2);
                    pb.mov_from_r0(1); // r1 = w0
                    pb.ext5_get_limb(0);
                    pb.mov_from_r0(2); // r2 = w1
                    pb.mov_to_r0(3);
                    pb.b2_feed_val_pair();
                    r1_zero = false;
                }
                if p + 1 < n_pairs {
                    pb.addi(1);
                    pb.mov_from_r0(3);
                }
            }
        };

    // 8b. `sub_h3_hash_fri_row16`: hashes `lay.fri_row[0..16]` (80 Vals = 5 full 128-B blocks)
    // under `DOM_V7_MERKLE_LEAF` directly via `OP_B2_FEED_VAL_PAIR` -> `RET0 = h_leaf`.
    pb.label("sub_h3_hash_fri_row16");
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S15); // save RA
    for b in 0..5u64 {
        if b > 0 {
            pb.set_reg(1, 0);
        }
        pb.emit_alloc_b2_h();
        pb.ext5_from_r0();
        let h_slot = if b % 2 == 0 { std_ram::S0 } else { std_ram::S1 };
        let h_prev = if b % 2 == 0 { std_ram::S1 } else { std_ram::S0 };
        pb.store_mem(h_slot);
        pb.scale_r0(8, 0);
        pb.mov_from_r0(3); // r3 = pair_base
        emit_feed_ext5_vals_block(pb, Ext5Src::ConstBase(lay.fri_row), 16 * b, 8, true);
        pb.emit_b2_compress_init_clean(
            h_slot,
            Ok(128 * (b + 1)),
            b == 4,
            b == 0,
            if b == 0 {
                Ok(DOM_V7_MERKLE_LEAF as u64)
            } else {
                Err(h_prev)
            },
        );
    }
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S0); // block 4 (`4 % 2 == 0`) stored in `S0`!
    pb.store_mem(ram::RET0);
    pb.load_mem(std_ram::S15);
    pb.mov_from_r0(3);
    pb.ret();

    // 8c. `sub_h3_hash_fri_row8`: hashes `lay.fri_row[0..8]` (40 Vals = 2 full + 1 partial 64-B block)
    // under `DOM_V7_MERKLE_LEAF` directly via `OP_B2_FEED_VAL_PAIR` -> `RET0 = h_leaf`.
    pb.label("sub_h3_hash_fri_row8");
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S15);
    for b in 0..3u64 {
        if b > 0 {
            pb.set_reg(1, 0);
        }
        pb.emit_alloc_b2_h();
        pb.ext5_from_r0();
        let h_slot = if b % 2 == 0 { std_ram::S0 } else { std_ram::S1 };
        let h_prev = if b % 2 == 0 { std_ram::S1 } else { std_ram::S0 };
        pb.store_mem(h_slot);
        pb.scale_r0(8, 0);
        pb.mov_from_r0(3);
        if b < 2 {
            emit_feed_ext5_vals_block(pb, Ext5Src::ConstBase(lay.fri_row), 16 * b, 8, true);
        } else {
            emit_feed_ext5_vals_block(pb, Ext5Src::ConstBase(lay.fri_row), 32, 4, true);
            // Pairs 4..8 are zero-padded:
            pb.addi(1);
            pb.mov_from_r0(3);
            pb.set_reg(1, 0);
            pb.set_reg(2, 0);
            for z in 0..4u64 {
                pb.mov_to_r0(3);
                pb.b2_feed_val_pair();
                if z < 3 {
                    pb.addi(1);
                    pb.mov_from_r0(3);
                }
            }
        }
        pb.emit_b2_compress_init_clean(
            h_slot,
            Ok(if b < 2 { 128 * (b + 1) } else { 320 }),
            b == 2,
            b == 0,
            if b == 0 {
                Ok(DOM_V7_MERKLE_LEAF as u64)
            } else {
                Err(h_prev)
            },
        );
    }
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S0); // block 2 (`2 % 2 == 0`) stored in `S0`!
    pb.store_mem(ram::RET0);
    pb.load_mem(std_ram::S15);
    pb.mov_from_r0(3);
    pb.ret();

    // 8d. `sub_h3_v7ch_obs_ext5_slice`: observes `ARG1` contiguous `Ext5`s starting at `MEM[ARG0]`
    // into `V7BatchChallenger`, streaming aligned 16-`Ext5` (5-block = 640-B) chunks directly via
    // `OP_B2_FEED_VAL_PAIR` (zero `SPLIT_U64`, zero `BLK_W` staging!). Uses `CH_TMP0/CH_TMP1`.
    pb.label("sub_h3_v7ch_obs_ext5_slice");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.store_mem(ram::CH_TMP0); // cur_ptr
    pb.load_mem(ram::ARG1);
    pb.store_mem(ram::CH_TMP1); // rem

    // Phase A: push elements one-by-one until `rem == 0` OR (`CH_DIRTY != 0 && BLK_BYTE_IN_WORD == 0 && BLK_WORD_IDX in {0, 16}`):
    pb.label("h3_voes_align");
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_TMP1);
    pb.beq(1, "h3_voes_done");
    pb.load_mem(ram::CH_DIRTY);
    pb.beq(1, "h3_voes_a1");
    pb.load_mem(ram::BLK_BYTE_IN_WORD);
    pb.bne(1, "h3_voes_a1");
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.beq(1, "h3_voes_chk_bulk"); // widx == 0!
    pb.mov_from_r0(2);
    pb.movi(16);
    pb.beq(2, "h3_voes_chk_bulk"); // widx == 16!
    pb.label("h3_voes_a1");
    pb.load_mem(ram::CH_TMP1);
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_TMP1);
    pb.load_mem(ram::CH_TMP0);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_TMP0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.set_reg(1, 0);
    pb.store_mem(ram::ARG0);
    pb.jal("sub_v7ch_observe_ext5");
    pb.jmp("h3_voes_align");

    // Phase B: if `rem >= 17`, flush full `BLK_W` (if `widx == 16`) once, then stream 16-`Ext5` (5-block) chunks directly!
    pb.label("h3_voes_chk_bulk");
    pb.load_mem(ram::CH_TMP1);
    pb.subi(17);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "h3_voes_tail"); // rem < 17 -> finish via normal observe!
    // `r1 == 0`, `rem >= 17`: flush if `BLK_WORD_IDX == 16` (`f0 = 0` guaranteed because `rem >= 17`!):
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.beq(1, "h3_voes_bulk");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S0);
    pb.jal("sub_b2_flush_block");

    pb.label("h3_voes_bulk");
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_TMP1);
    pb.subi(17);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "h3_voes_tail"); // r1 == 0 on fallthrough!
    // Feed 5 full 128-B blocks directly from `MEM[CH_TMP0 .. +16]` (`is_first = false`, `f0 = 0`):
    for b in 0..5u64 {
        if b > 0 {
            pb.set_reg(1, 0);
        }
        pb.load_mem(ram::BLK_TOTAL_BYTES);
        pb.addi(128);
        pb.ext5_from_r0();
        pb.store_mem(ram::BLK_TOTAL_BYTES);
        pb.emit_alloc_b2_h();
        pb.ext5_from_r0();
        pb.store_mem(ram::BLK_LAST_H);
        pb.scale_r0(8, 0);
        pb.mov_from_r0(3);
        emit_feed_ext5_vals_block(pb, Ext5Src::PtrCell(ram::CH_TMP0), 16 * b, 8, true);
        pb.emit_b2_compress_init_clean(
            ram::BLK_LAST_H,
            Err(ram::BLK_TOTAL_BYTES),
            false,
            false,
            Err(ram::BLK_DOM_OR_HPREV),
        );
        pb.set_reg(1, 0);
        pb.load_mem(ram::BLK_LAST_H);
        pb.store_mem(ram::BLK_DOM_OR_HPREV);
    }
    pb.load_mem(ram::CH_TMP0);
    pb.addi(16);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_TMP0);
    pb.load_mem(ram::CH_TMP1);
    pb.subi(16);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_TMP1);
    pb.jmp("h3_voes_bulk");

    // Phase C: remaining `1..=16` `Ext5`s via standard `sub_v7ch_observe_ext5`:
    pb.label("h3_voes_tail");
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_TMP1);
    pb.beq(1, "h3_voes_done");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_TMP1);
    pb.load_mem(ram::CH_TMP0);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_TMP0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.set_reg(1, 0);
    pb.store_mem(ram::ARG0);
    pb.jal("sub_v7ch_observe_ext5");
    pb.jmp("h3_voes_tail");

    pb.label("h3_voes_done");
    pb.emit_pop_ra_and_ret();

    // 8e. `sub_h3_bhc_buf`: 8+4+1 unrolled register buffer helper for `sub_h3_bhc`!
    // Inputs: `r2 = buf_len`, `ram::STD_S4 = ci`, `std_ram::S6 = end_buf` (`buf_len <= end_buf <= 16`).
    // Leaf subroutine (`RA` in `std_ram::S9`). Returns with `r1 == 0`, `r2 = end_buf`, updated `STD_S4`.
    pb.label("sub_h3_bhc_buf");
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S9); // save RA
    pb.load_mem(ram::STD_S4);
    pb.mov_from_r0(3); // r3 = ci
    let emit_bhc_buf_chunk = |pb: &mut ProgramBuilder, n: u64| {
        for j in 0..n {
            pb.mov_to_r0(3);
            pb.mov_from_r0(1); // r1 = ci
            pb.load_mem(lay.col_w + j);
            pb.read_wit_scalar(); // r0 = v_j
            pb.ext5_mul_r0();
            pb.ext5_add_mem(lay.dot_acc + j);
            pb.store_mem(lay.dot_acc + j + 1);
            pb.ext5_from_r0(); // E = [v_j]
            pb.mov_to_r0(2);
            pb.mov_from_r0(1); // r1 = buf_len
            pb.store_mem(lay.leaf_vals + j);
        }
        pb.mov_to_r0(2);
        pb.addi(n);
        pb.mov_from_r0(2);
        pb.mov_to_r0(3);
        pb.addi(n);
        pb.mov_from_r0(3);
    };
    // At most TWO 8-Val chunks (`end_buf - buf_len <= 16`), ONE 4-Val chunk, and `0..3` 1-Val tail!
    pb.label("bhc_buf_8loop");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S6);
    pb.sub_r(2); // r0 = rem_k (0..=16)
    pb.beq(1, "bhc_buf_done");
    pb.subi(8);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "bhc_buf_chk4"); // rem_k < 8
    emit_bhc_buf_chunk(pb, 8);
    pb.jmp("bhc_buf_8loop");

    pb.label("bhc_buf_chk4");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S6);
    pb.sub_r(2); // r0 = rem_k (0..=7)
    pb.beq(1, "bhc_buf_done");
    pb.mov_from_r0(1);
    pb.movi(1);
    pb.beq(1, "bhc_buf_1loop");
    pb.movi(2);
    pb.beq(1, "bhc_buf_1loop");
    pb.movi(3);
    pb.beq(1, "bhc_buf_1loop");
    emit_bhc_buf_chunk(pb, 4);

    pb.label("bhc_buf_1loop");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S6);
    pb.beq(2, "bhc_buf_done");
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = ci
    pb.load_mem(lay.col_w);
    pb.read_wit_scalar();
    pb.ext5_mul_r0();
    pb.ext5_add_mem(lay.dot_acc);
    pb.store_mem(lay.dot_acc + 1);
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = buf_len
    pb.store_mem(lay.leaf_vals);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.mov_to_r0(3);
    pb.addi(1);
    pb.mov_from_r0(3);
    pb.jmp("bhc_buf_1loop");

    pb.label("bhc_buf_done");
    // `r1 == 0`, `r2 = end_buf`, `r3 = ci`:
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S4);
    pb.load_mem(std_ram::S9);
    pb.mov_from_r0(3); // restore RA (`r1 == 0`, `r2 == end_buf`!)
    pb.ret();

    // 9. `sub_h3_bhc`: fused 16-Val streaming `DOM_V7_MERKLE_LEAF` hasher + `NODE_CONTRIB` evaluator!
    // Inputs: `ARG0 = h`, `ARG1 = idx`, `ARG2 = slot`, `lay.t[8] = b_start`, `lay.t[9] = b_end`.
    // Preserves `lay.t[0..17]`; returns `RET0 = h_leaf`, writes `NODE_CONTRIB[slot]`.
    pb.label("sub_h3_bhc");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S10); // h
    pb.load_mem(ram::ARG2);
    pb.store_mem(std_ram::S11); // slot
    // 1. Compute `x_coset = 7 * v7_domain_point(h, idx)` -> `lay.t[17]` (`ARG0=h, ARG1=idx` already set!):
    pb.jal("sub_h3_domain_point_fwd");
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.scale_r0(GOLDILOCKS_GENERATOR as u8, 0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[17]); // x_coset
    // 2. Init `contrib = 0` (`t[19]`) and lazy-flush BLAKE2b state (`B2_S0..B2_S3`):
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[19]); // contrib = 0
    pb.store_mem(ram::B2_S2); // t_lo = 0
    pb.store_mem(ram::B2_S3); // buf_len = 0
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S1); // is_first = 1
    pb.movi(DOM_V7_MERKLE_LEAF as u64);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S0); // dom_or_hprev = DOM_V7_MERKLE_LEAF

    // 3. Tight register matrix scan (`r1 = m`, `r2 = b_end`, `r3 = h` -> 8 instrs per skipped matrix!):
    pb.load_mem(lay.t[9]);
    pb.mov_from_r0(2); // r2 = b_end
    pb.load_mem(std_ram::S10);
    pb.mov_from_r0(3); // r3 = h
    pb.load_mem(lay.t[8]);
    pb.mov_from_r0(1); // r1 = m = b_start
    pb.label("p4_bhc_m");
    pb.mov_to_r0(1);
    pb.beq(2, "p4_bhc_md");
    pb.load_mem(lay.mat_lh); // r0 = mat_lh[m]
    pb.beq(3, "p4_bhc_match");
    pb.mov_to_r0(1);
    pb.addi(1);
    pb.mov_from_r0(1);
    pb.jmp("p4_bhc_m");

    pb.label("p4_bhc_match");
    // Matched matrix `m` (`r1 == m`!): save `m`, load `w = MAT_W[m] >= 1`, init `ci = 0`, `DOT_ACC[0] = 0`:
    pb.load_mem(lay.mat_w);
    pb.mov_from_r0(2); // r2 = w
    pb.mov_to_r0(1); // r0 = m
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(ram::STD_S0); // STD_S0 = m
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S1); // rem = w >= 1
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S4); // ci = 0
    pb.store_mem(lay.dot_acc); // DOT_ACC[0] = 0

    // Step 1 (head align): handle existing `buf_len = B2_S3` (`0..=16`):
    pb.load_mem(ram::B2_S3); // r0 = buf_len (`r1 == 0`!)
    pb.beq(1, "p4_bhc_aligned"); // buf_len == 0 -> straight to fused loop!
    pb.mov_from_r0(2); // r2 = buf_len (1..=16)
    pb.movi(16);
    pb.beq(2, "p4_bhc_flush_buf"); // buf_len == 16 & rem >= 1 -> flush f0=0!
    // `1 <= buf_len <= 15`: `space = 16 - buf_len` (`1..=15`):
    pb.sub_r(2); // r0 = space = 16 - buf_len
    pb.mov_from_r0(3); // r3 = space
    pb.load_mem(ram::STD_S1); // r0 = rem
    pb.mov_from_r0(1); // tmp r1 = rem
    pb.mov_to_r0(3); // r0 = space
    pb.sub_r(1); // space - rem (`hi32 == 0` iff `rem <= space`!)
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "p4_bhc_head_fill"); // rem > space -> fill to 16 & flush!
    // `rem <= space` (`r1 == 0`, `r2 = buf_len`): buffer ALL `rem` Vals & finish matrix `m`!
    pb.load_mem(ram::STD_S1);
    pb.add_r(2); // r0 = buf_len + rem (<= 16)
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S6);
    pb.jal("sub_h3_bhc_buf"); // returns `r1 == 0, r2 = buf_len + rem`
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S3);
    pb.jmp("p4_bhc_cd");

    pb.label("p4_bhc_head_fill");
    // `rem > space` (`r2 = buf_len`, `r3 = space`): fill `leaf_vals[buf_len..16]`, `rem -= space`, then flush!
    pb.set_reg(1, 0);
    pb.load_mem(ram::STD_S1);
    pb.sub_r(3);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S1); // rem -= space (>= 1!)
    pb.movi(16);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S6);
    pb.jal("sub_h3_bhc_buf"); // fills `leaf_vals[buf_len..16]`, updates `STD_S4`, returns `r1 == 0`!

    pb.label("p4_bhc_flush_buf");
    // Flush full `lay.leaf_vals[0..16]` (`r1 == 0`, `f0 = 0`, `rem >= 1` guaranteed!):
    pb.load_mem(ram::B2_S2);
    pb.addi(128);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S2);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S3); // buf_len = 0
    pb.emit_alloc_b2_h();
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S5);
    pb.scale_r0(8, 0);
    pb.mov_from_r0(3);
    for p in 0..8u64 {
        if p > 0 {
            pb.set_reg(1, 0);
        }
        pb.load_mem(lay.leaf_vals + 2 * p + 1);
        pb.mov_from_r0(2);
        pb.load_mem(lay.leaf_vals + 2 * p);
        pb.mov_from_r0(1);
        pb.mov_to_r0(3);
        pb.b2_feed_val_pair();
        if p < 7 {
            pb.addi(1);
            pb.mov_from_r0(3);
        }
    }
    pb.set_reg(1, 0);
    pb.load_mem(ram::B2_S1);
    pb.beq(1, "p4_bhc_flb_c");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(ram::B2_S2), false, true, Err(ram::B2_S0));
    pb.jmp("p4_bhc_flb_u");
    pb.label("p4_bhc_flb_c");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(ram::B2_S2), false, false, Err(ram::B2_S0));
    pb.label("p4_bhc_flb_u");
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S1);
    pb.load_mem(std_ram::S5);
    pb.store_mem(ram::B2_S0);

    // Step 2 (`buf_len == 0`, `rem = STD_S1 >= 1`, `r1 == 0`): precompute `n_fused = (rem - 1) >> 4` ONCE!
    pb.label("p4_bhc_aligned");
    pb.load_mem(ram::STD_S1);
    pb.subi(1); // r0 = rem - 1
    for _ in 0..4 {
        pb.split_u64(SPLIT_MODE_BIT);
        pb.mov_to_r0(1);
    }
    pb.mov_from_r0(2); // r2 = n_fused (preserved across set_reg!)
    pb.set_reg(1, 0); // r0 = 0, r1 = 0
    pb.beq(2, "p4_bhc_tail"); // n_fused == 0 -> rem in 1..=16!
    pb.mov_to_r0(2); // r0 = n_fused >= 1
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8); // S8 = n_fused >= 1
    pb.scale_r0(16, 0);
    pb.mov_from_r0(2); // r2 = 16 * n_fused
    pb.load_mem(ram::STD_S1);
    pb.sub_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S1); // STD_S1 = tail (1..=16)

    // Helper: emits ONE fused 16-Val block (`r1 == 0` on entry, `f0 = 0`, updates `B2_S2`, `STD_S4`, `B2_S0`).
    let emit_bhc_fused_block = |pb: &mut ProgramBuilder, is_first: bool| {
        pb.load_mem(ram::B2_S2);
        pb.addi(128);
        pb.ext5_from_r0();
        pb.store_mem(ram::B2_S2);
        pb.emit_alloc_b2_h(); // r0 = h_cur, r1 == 0!
        pb.ext5_from_r0();
        pb.store_mem(std_ram::S5);
        pb.scale_r0(8, 0);
        pb.mov_from_r0(3); // r3 = pair_id
        for p in 0..8u64 {
            if p > 0 {
                pb.set_reg(1, 0);
            }
            pb.load_mem(ram::STD_S4);
            pb.mov_from_r0(1); // r1 = ci
            pb.load_mem(lay.col_w + 2 * p);
            pb.read_wit_scalar();
            pb.mov_from_r0(2); // r2 = v0
            pb.ext5_mul_r0();
            pb.ext5_add_mem(lay.dot_acc + 2 * p);
            pb.store_mem(lay.dot_acc + 2 * p + 1);
            pb.load_mem(lay.col_w + 2 * p + 1);
            pb.read_wit_scalar(); // r0 = v1
            pb.ext5_mul_r0();
            pb.ext5_add_mem(lay.dot_acc + 2 * p + 1);
            pb.store_mem(lay.dot_acc + 2 * p + 2);
            pb.ext5_from_r0(); // E[0] = v1
            pb.mov_to_r0(2);
            pb.mov_from_r0(1); // r1 = v0
            pb.ext5_get_limb(0);
            pb.mov_from_r0(2); // r2 = v1
            pb.mov_to_r0(3); // r0 = pair_id
            pb.b2_feed_val_pair();
            if p < 7 {
                pb.addi(1);
                pb.mov_from_r0(3);
            }
        }
        pb.set_reg(1, 0);
        pb.load_mem(ram::STD_S4);
        pb.addi(16);
        pb.ext5_from_r0();
        pb.store_mem(ram::STD_S4);
        pb.emit_b2_compress_init_clean(
            std_ram::S5,
            Err(ram::B2_S2),
            false,
            is_first,
            Err(ram::B2_S0),
        );
        // `r0` is ALREADY `h_cur` after `b2_compress_init`!
        pb.ext5_from_r0();
        pb.set_reg(1, 0);
        pb.store_mem(ram::B2_S0);
    };

    // Check `is_first` ONCE before entering the branchless `is_first = false` fused loop!
    pb.load_mem(ram::B2_S1);
    pb.beq(1, "p4_bhc_floop");
    pb.load_mem(std_ram::S8);
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8);
    emit_bhc_fused_block(pb, true);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S1);

    pb.label("p4_bhc_floop");
    // Invariant: `r1 == 0`, `B2_S1 == 0`, `S8 = remaining fused blocks`:
    pb.load_mem(std_ram::S8);
    pb.beq(1, "p4_bhc_tail");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8);
    emit_bhc_fused_block(pb, false);
    pb.jmp("p4_bhc_floop");

    // Step 3 (`r1 == 0`, `buf_len == 0`, `STD_S1 = tail in 1..=16`): buffer `tail` Vals into `leaf_vals[0..tail]`!
    pb.label("p4_bhc_tail");
    pb.load_mem(ram::STD_S1);
    pb.store_mem(std_ram::S6);
    pb.set_reg(2, 0); // buf_len = 0
    pb.jal("sub_h3_bhc_buf"); // returns `r1 == 0, r2 = tail`
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S3);

    pb.label("p4_bhc_cd");
    // `r1 == 0`: load `op_dot = DOT_ACC[ci]` -> `ram::STD_S3`:
    pb.load_mem(ram::STD_S4);
    pb.mov_from_r0(1);
    pb.load_mem(lay.dot_acc);
    pb.set_reg(1, 0);
    pb.store_mem(ram::STD_S3);

    // Tight register loop `p = 0..MAT_NPTS[m]` (`r2 = oidx`, `r3 = pt_idx`, `STD_S6 = pt_off + npts`, `r1 == 0`!):
    pb.load_mem(ram::STD_S0);
    pb.mov_from_r0(1);
    pb.load_mem(lay.mat_npts);
    pb.mov_from_r0(2); // r2 = npts
    pb.load_mem(lay.mat_pt_off);
    pb.mov_from_r0(3); // r3 = pt_off
    pb.add_r(2); // r0 = pt_off + npts = end_pt!
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(ram::STD_S6); // STD_S6 = end_pt
    pb.load_mem(ram::STD_S0);
    pb.mov_from_r0(1);
    pb.load_mem(lay.mat_oidx_start);
    pb.mov_from_r0(2); // r2 = oidx
    pb.set_reg(1, 0);
    pb.label("p4_bhc_p");
    // Invariant at entry: `r1 == 0`, `r2 = oidx`, `r3 = pt_idx`, `STD_S6 = end_pt`!
    pb.load_mem(ram::STD_S6);
    pb.beq(3, "p4_bhc_pd");
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = pt_idx
    pb.load_mem(lay.mat_pts);
    pb.set_reg(1, 0);
    pb.ext5_sub_mem(lay.t[17]); // den = MAT_PTS[pt_idx] - x_coset
    // Inline `ext5_inv` (`r1 == 0` -> zero-check preserves `r2 = oidx` AND `r3 = pt_idx`!):
    pb.store_mem(std_ram::S0);
    pb.read_wit_ext5();
    pb.store_mem(ram::RET0);
    pb.ext5_mul_mem(std_ram::S0);
    pb.ext5_sub_mem(ram::CONST_ONE);
    for limb in 0..5u8 {
        pb.ext5_get_limb(limb);
        pb.bne(1, fail_label); // r1 == 0!
    }
    // `term = OPEN_W[oidx] * (CL_DOT[pt_idx] - op_dot) * RET0`:
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = pt_idx
    pb.load_mem(lay.cl_dot);
    pb.set_reg(1, 0);
    pb.ext5_sub_mem(ram::STD_S3);
    pb.ext5_mul_mem(ram::RET0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = oidx (`E` preserved!)
    pb.ext5_mul_mem(lay.open_w); // direct `E *= OPEN_W[oidx]` (zero S1!)
    pb.set_reg(1, 0);
    pb.ext5_add_mem(lay.t[19]);
    pb.store_mem(lay.t[19]);
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.mov_from_r0(2); // oidx++
    pb.mov_to_r0(3);
    pb.addi(1);
    pb.mov_from_r0(3); // pt_idx++ (`r1` is STILL `0`!)
    pb.jmp("p4_bhc_p");
    pb.label("p4_bhc_pd");

    // Advance `m` and restore register invariant (`r1 = m + 1`, `r2 = b_end`, `r3 = h`):
    pb.load_mem(lay.t[9]);
    pb.mov_from_r0(2); // r2 = b_end
    pb.load_mem(std_ram::S10);
    pb.mov_from_r0(3); // r3 = h
    pb.load_mem(ram::STD_S0);
    pb.addi(1);
    pb.mov_from_r0(1); // r1 = m + 1
    pb.jmp("p4_bhc_m");

    pb.label("p4_bhc_md");
    // 4. Store `NODE_CONTRIB[slot] = lay.t[19]` and finalize `lay.leaf_vals[0..buf_len]` (`f0 = 1`):
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S11);
    pb.mov_from_r0(2); // r2 = slot
    pb.load_mem(lay.t[19]);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_contrib);
    // 4×-unrolled zero-pad `lay.leaf_vals[buf_len..16]`:
    pb.set_reg(1, 0);
    pb.set_reg(3, 16);
    pb.load_mem(ram::B2_S3);
    pb.mov_from_r0(2); // r2 = idx = buf_len
    pb.movi(0);
    pb.ext5_from_r0(); // E = 0 preserved across entire zero-pad!
    pb.label("p4_bhc_zpad4");
    pb.movi(13);
    pb.beq(2, "p4_bhc_zpad");
    pb.movi(14);
    pb.beq(2, "p4_bhc_zpad");
    pb.movi(15);
    pb.beq(2, "p4_bhc_zpad");
    pb.movi(16);
    pb.beq(2, "p4_bhc_zpd");
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.leaf_vals);
    pb.store_mem(lay.leaf_vals + 1);
    pb.store_mem(lay.leaf_vals + 2);
    pb.store_mem(lay.leaf_vals + 3);
    pb.addi(4);
    pb.mov_from_r0(2);
    pb.jmp("p4_bhc_zpad4");
    pb.label("p4_bhc_zpad");
    pb.mov_to_r0(2);
    pb.beq(3, "p4_bhc_zpd");
    pb.mov_from_r0(1);
    pb.store_mem(lay.leaf_vals);
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.jmp("p4_bhc_zpad");
    pb.label("p4_bhc_zpd");
    pb.set_reg(1, 0);
    pb.load_mem(ram::B2_S3);
    pb.scale_r0(8, 0);
    pb.mov_from_r0(2);
    pb.load_mem(ram::B2_S2);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S2); // t_lo += 8 * buf_len
    pb.emit_alloc_b2_h();
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S5);
    pb.scale_r0(8, 0);
    pb.mov_from_r0(3);
    for p in 0..8u64 {
        if p > 0 {
            pb.set_reg(1, 0);
        }
        pb.load_mem(lay.leaf_vals + 2 * p + 1);
        pb.mov_from_r0(2);
        pb.load_mem(lay.leaf_vals + 2 * p);
        pb.mov_from_r0(1);
        pb.mov_to_r0(3);
        pb.b2_feed_val_pair();
        if p < 7 {
            pb.addi(1);
            pb.mov_from_r0(3);
        }
    }
    pb.set_reg(1, 0);
    pb.load_mem(ram::B2_S1);
    pb.beq(1, "p4_bhc_fl_c");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(ram::B2_S2), true, true, Err(ram::B2_S0));
    pb.jmp("p4_bhc_fl_d");
    pb.label("p4_bhc_fl_c");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(ram::B2_S2), true, false, Err(ram::B2_S0));
    pb.label("p4_bhc_fl_d");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S5);
    pb.store_mem(ram::RET0);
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
    // Enforce `lfp <= prep_log_h` and `prep_log_h + lb <= 32` (`MultiArity.shapeOkMultiArity` + `h_hist[0..=32]` safety):
    emit_assert_le_imm(pb, lay.t[10], 32);
    emit_assert_le_addr(pb, lay.p_lfp, lay.t[10]);
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[11]);
    emit_assert_le_imm(pb, lay.t[11], 32);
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
    // Keep `node_len` in `std_ram::S8` and `lkp_pref` in `std_ram::S9` for tight `r1 = 0` header!
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[10]);
    pb.store_mem(std_ram::S8); // node_len
    pb.load_mem(lay.t[11]);
    pb.store_mem(std_ram::S9); // lkp_pref
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[12]); // i = 0..node_len
    pb.label("p1_nd_loop");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S8);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[12]);
    pb.beq(2, "p1_nd_done");

    // Inline `in_pref = (i < lkp_pref)` (`r1 == 0`, `r0 = i`):
    pb.mov_from_r0(2); // r2 = i
    pb.load_mem(std_ram::S9); // r0 = lkp_pref
    pb.sub_r(2); // lkp_pref - i (`> 0` and `< 2^32` iff `i < lkp_pref`; `0` or wrap iff `i >= lkp_pref`)
    pb.beq(1, "p1_nd_not_pref");
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "p1_nd_not_pref");
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]); // in_pref = 1 (`r1 == 0`!)
    pb.jmp("p1_nd_tag");
    pb.label("p1_nd_not_pref");
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]); // in_pref = 0

    // Read `tag` -> `t[14]`, zero `t[15..19]` in 6 instrs, dispatch `tag` (`r1 == 0`):
    pb.label("p1_nd_tag");
    pb.movi(0);
    pb.ext5_from_r0();
    for &tk in lay.t.iter().skip(15) {
        pb.store_mem(tk);
    }
    pb.read_wit_scalar();
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.beq(1, "p1_nd_const"); // tag == 0!
    pb.mov_from_r0(2);
    pb.movi(1);
    pb.beq(2, "p1_nd_var");
    pb.movi(2);
    pb.beq(2, "p1_nd_pub");
    pb.movi(3);
    pb.beq(2, "p1_nd_fl");
    pb.movi(4);
    pb.beq(2, "p1_nd_fl");
    pb.movi(5);
    pb.beq(2, "p1_nd_trans");
    pb.movi(6);
    pb.beq(2, "p1_nd_addsub");
    pb.movi(7);
    pb.beq(2, "p1_nd_addsub");
    pb.movi(8);
    pb.beq(2, "p1_nd_mul");
    pb.movi(9);
    pb.beq(2, "p1_nd_neg");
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

    // Pack `[tag=t14, a0=t15, a1=t16, col=t17, deg=t18]` into `node_meta[t1 + t12]` (`r1 = 0`!):
    pb.label("p1_nd_pack");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[18]);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S0);
    for &src in &[lay.t[17], lay.t[16], lay.t[15], lay.t[14]] {
        pb.load_mem(src);
        pb.mov_from_r0(2);
        pb.load_mem(std_ram::S0);
        pb.mov_to_r0(2);
        pb.ext5_mul_x_add_r0();
        pb.store_mem(std_ram::S0);
    }
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(2); // r2 = i
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[12]); // i++
    pb.load_mem(lay.t[1]);
    pb.add_r(2);
    pb.mov_from_r0(2); // r2 = node_cur + old_i
    pb.load_mem(std_ram::S0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_meta);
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

    // Stream all nodes of circuit `ci` (`r1 = 0` throughout!):
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.label("p1_vh_nd");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[3]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[5]);
    pb.beq(2, "p1_vh_nd_done");
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[4]);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(lay.node_meta); // E = packed node
    pb.set_reg(1, 0);
    pb.store_mem(lay.t[6]); // packed node
    pb.ext5_get_limb(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[7]); // tag
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[7]);
    pb.beq(1, "p1_vhn_0");
    pb.mov_from_r0(2);
    pb.movi(1);
    pb.beq(2, "p1_vhn_1");
    pb.movi(2);
    pb.beq(2, "p1_vhn_2");
    pb.movi(3);
    pb.beq(2, "p1_vhn_nxt");
    pb.movi(4);
    pb.beq(2, "p1_vhn_nxt");
    pb.movi(5);
    pb.beq(2, "p1_vhn_nxt");
    pb.movi(9);
    pb.beq(2, "p1_vhn_9");
    // 6, 7, 8: u32(a), u32(b)
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.jmp("p1_vhn_nxt");
    pb.label("p1_vhn_0");
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.mov_from_r0(1);
    pb.load_mem(lay.const_pool);
    pb.set_reg(1, 0);
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_val");
    pb.jmp("p1_vhn_nxt");
    pb.label("p1_vhn_1");
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(3);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.jmp("p1_vhn_nxt");
    pb.label("p1_vhn_2");
    pb.label("p1_vhn_9");
    pb.load_mem(lay.t[6]);
    pb.ext5_get_limb(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.jal("sub_b2_push_u32_le");
    pb.label("p1_vhn_nxt");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[5]);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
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
    // Save `v7_vk_digest_64` into `lay.v7_vk_dig` (consumed by `v7BatchInit` in Phase 3 so inner
    // Protocol `v7` proofs stay 100% unchanged), then authenticate ALL Phase-1 VK witness fields
    // (`v7_vk_digest_64`, `stage_1_pinning`, `cap_height`, FRI params, `n_circ`, per-circuit
    // `(prep_h, prep_idx, num_publics=20)`, `has_prep`, and optional `prep_commit`) under dedicated
    // `DOM_V7_VK_AUTH` (`"ix/v7/vk/auth\0\0\0"`) and assert equality with `PUB_INNER_VK`!
    pb.emit_read_b2_digest64(lay.t[0], lay.v7_vk_dig);

    pb.movi(DOM_V7_VK_AUTH as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    pb.movi(lay.v7_vk_dig);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_digest_limbs");
    emit_b2_push_byte_imm(pb, 1); // stage_1_pinning = true
    emit_b2_push_val_imm(pb, 0);  // cap_height = 0
    for &p_addr in &[
        lay.p_lb,
        lay.p_lfp,
        lay.p_mla,
        lay.p_nq,
        lay.p_cpow,
        lay.p_qpow,
        lay.n_circ,
    ] {
        emit_b2_push_val_addr(pb, p_addr);
    }
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // ci = 0..n_circ
    pb.label("p1_va_circ");
    pb.load_abs(lay.n_circ);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p1_va_circ_done");
    emit_load_cm(pb, lay, lay.t[0], CM_PREP_H);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    emit_load_cm(pb, lay, lay.t[0], CM_PREP_IDX);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    emit_b2_push_val_imm(pb, 20); // V7_NUM_PUBLICS
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p1_va_circ");
    pb.label("p1_va_circ_done");

    pb.load_abs(lay.has_prep);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_byte");
    pb.load_abs(lay.has_prep);
    pb.beq_imm(0, "p1_va_fin");
    pb.movi(lay.prep_commit);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_digest_limbs");
    pb.label("p1_va_fin");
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
    pb.beq_imm(0, "p2_act_zero");
    pb.beq_imm(1, "p2_act_inc");
    pb.jmp(fail_label);
    pb.label("p2_act_zero");
    // Enforce `Admissible.fixedActiveOk`: inactive circuit MUST NOT carry a preprocessed trace!
    emit_load_cm(pb, lay, lay.t[5], CM_PREP_H);
    pb.bne_imm(0, fail_label);
    pb.jmp("p2_act_ok");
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
    // P0/P1 soundness guards (`CertiFRI.Stark.Verifier.shapeOk` & `MultiArity.shapeOkMultiArity`):
    // 1. `k <= 32` (prevents mod-p wraparound in `k + lb` and `k + 1`!)
    emit_assert_le_imm(pb, lay.t[8], 32);
    // 2. `lfp <= k` (prevents sub-`log_fin_h` matrices leaving `H_TO_R`/`MAT_OIDX_START` unwritten/stale!)
    emit_assert_le_addr(pb, lay.p_lfp, lay.t[8]);
    // 3. `k + lb <= 32` (`k <= sys.maxLogDegree`)
    pb.load_abs(lay.p_lb);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]);
    emit_assert_le_imm(pb, lay.t[9], 32);
    // 4. `k + lb + log2(qd) <= 32` (`k + Nat.log2 c.quotientDegree <= sys.maxLogDegree`)
    emit_load_cm(pb, lay, lay.t[5], CM_QD);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_h3_log2_pow2");
    pb.load_abs(ram::RET0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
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
    pb.load_abs(lay.t[1]);
    pb.store_r0_abs(lay.total_claims);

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

    // Hash framed claims under `DOM_V7_CLAIM` (`"ix/v7/claim/dig\0"`):
    // `u64le(total_claims) || concat_i (u64le(claim_arglen[i]) || concat_j u64le(claim_vals[off_i + j]))`
    // -> assert `== PUB_CLAIM_DIG`!
    pb.movi(DOM_V7_CLAIM as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    emit_b2_push_val_addr(pb, lay.total_claims);
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // i = 0..total_claims
    pb.label("p2_ch_loop");
    pb.load_abs(lay.total_claims);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[0]);
    pb.beq(2, "p2_ch_done");
    emit_load_idx(pb, lay.claim_arglen, lay.t[0]);
    pb.store_r0_abs(lay.t[1]); // cl_len
    emit_b2_push_val_addr(pb, lay.t[1]);
    emit_load_idx(pb, lay.claim_argoff, lay.t[0]);
    pb.store_r0_abs(lay.t[2]); // cl_off
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]); // j = 0..cl_len
    pb.label("p2_chv_loop");
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.beq(2, "p2_chv_done");
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[4]);
    emit_load_idx(pb, lay.claim_vals, lay.t[4]);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("p2_chv_loop");
    pb.label("p2_chv_done");
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("p2_ch_loop");
    pb.label("p2_ch_done");
    pb.jal("sub_b2_finalize");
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

    // `v7BatchInit`: observe `[5, 1, 3, V7_VK_DIG, n_circ]` + circuit shapes + optional `PREP_COMMIT`:
    emit_v7ch_obs_val_imm(pb, 5);
    emit_v7ch_obs_val_imm(pb, 1);
    emit_v7ch_obs_val_imm(pb, 3);
    pb.movi(lay.v7_vk_dig);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[6]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[7]);
    pb.beq(2, "p3_pin_col_done");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[7]);
    pb.load_mem(lay.t[1]);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[1]);
    pb.read_wit_ext5();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.pinned_vals);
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
    // Observe ALL `PINNED_VALS[0..pin_cur]` contiguously via direct `OP_B2_FEED_VAL_PAIR`!
    pb.set_reg(1, 0);
    pb.movi(lay.pinned_vals);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.t[1]);
    pb.store_mem(ram::ARG1);
    pb.jal("sub_h3_v7ch_obs_ext5_slice");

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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b0_pin");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2); // r2 = cl_cur
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.read_wit_ext5();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals); // claimed_vals[old cl_cur] = E!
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b0_nxt");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(3); // r3 = src
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2); // r2 = cl_cur
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.load_mem(lay.pinned_vals); // E = pinned_vals[old src]
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b1_nxt");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.read_wit_ext5();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b2_nxt");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.read_wit_ext5();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b3_apin");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.read_wit_ext5();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b3_adv");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(3);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.load_mem(lay.pinned_vals);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_b3_adv");
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[5]);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[5]);
    pb.read_wit_ext5();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.claimed_vals);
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
    // Observe ALL `CLAIMED_VALS[0..cl_cur]` contiguously via direct `OP_B2_FEED_VAL_PAIR`!
    pb.set_reg(1, 0);
    pb.movi(lay.claimed_vals);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.t[5]);
    pb.store_mem(ram::ARG1);
    pb.jal("sub_h3_v7ch_obs_ext5_slice");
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
    // `lkp_tmp = quint_mul(lkp_tmp, gamma_c)` in-place (`sub_quint_mul` buffers inputs!):
    pb.set_reg(1, 0);
    pb.movi(lay.lkp_tmp);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.store_mem(ram::ARG2);
    pb.movi(lay.gamma_c);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG1);
    pb.jal("sub_quint_mul");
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

    // Forward prefix products `lkp_pref[0] = 1`, `lkp_pref[i + 1] = lkp_pref[i] * lkp_msgs[i]`
    // so `lkp_pref[chunk_len] == Π lkp_msgs` and `p4_lko` runs in `O(g)` instead of `O(g^2)`!
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(lay.lkp_pref);
    pb.movi(0);
    pb.ext5_from_r0();
    for j in 1..5u64 {
        pb.store_abs(lay.lkp_pref + j);
    }
    pb.movi(0);
    pb.store_r0_abs(lay.t[16]);
    pb.label("p4_lka_mloop");
    pb.load_abs(lay.t[15]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[16]);
    pb.beq(2, "p4_lka_mdone");
    pb.load_abs(lay.t[16]);
    pb.scale_r0(5, lay.lkp_pref);
    pb.store_r0_abs(ram::ARG0); // lkp_pref[i]
    pb.addi(5);
    pb.store_r0_abs(ram::ARG2); // lkp_pref[i + 1]
    pb.load_abs(lay.t[16]);
    pb.scale_r0(5, lay.lkp_msgs);
    pb.store_r0_abs(ram::ARG1); // lkp_msgs[i]
    pb.jal("sub_quint_mul");
    pb.load_abs(lay.t[16]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[16]);
    pb.jmp("p4_lka_mloop");
    pb.label("p4_lka_mdone");

    // `lkp_gc = quint_mul(lkp_pref[chunk_len], lkp_diff)`:
    pb.load_abs(lay.t[15]);
    pb.scale_r0(5, lay.lkp_pref);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(lay.lkp_diff);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.lkp_gc);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");

    // Backward suffix pass (`j_idx = chunk_len - 1` down to `0`, `lkp_all` holds `suff = Π_{i > j_idx} msgs[i]`):
    // `lkp_others = quint_mul(lkp_pref[j_idx], suff)`, `lkp_gc -= lkp_others * mult`, `suff *= msgs[j_idx]`:
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(lay.lkp_all);
    pb.movi(0);
    pb.ext5_from_r0();
    for j in 1..5u64 {
        pb.store_abs(lay.lkp_all + j);
    }
    pb.load_abs(lay.t[15]);
    pb.store_r0_abs(lay.t[16]); // rem = chunk_len -> decremented to j_idx
    pb.label("p4_lko_jloop");
    pb.load_abs(lay.t[16]);
    pb.beq_imm(0, "p4_lko_jdone");
    pb.subi(1);
    pb.store_r0_abs(lay.t[16]); // j_idx
    pb.scale_r0(5, lay.lkp_pref);
    pb.store_r0_abs(ram::ARG0); // lkp_pref[j_idx]
    pb.movi(lay.lkp_all);
    pb.store_r0_abs(ram::ARG1); // suff
    pb.movi(lay.lkp_others);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");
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
    // `suff = quint_mul(suff, lkp_msgs[j_idx])` (in-place safe: `sub_quint_mul` buffers inputs):
    pb.movi(lay.lkp_all);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(lay.t[16]);
    pb.scale_r0(5, lay.lkp_msgs);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(lay.lkp_all);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_quint_mul");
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
    // `log_max_h = DIST_H[0]` -> `t[5]`, assert `DIST_H[0] >= log_fin_h` & `DIST_H[dist_cnt - 1] >= log_fin_h`:
    pb.load_abs(lay.dist_h);
    pb.store_r0_abs(lay.t[5]);
    emit_assert_le_addr(pb, lay.p_log_fin_h, lay.t[5]);
    pb.load_abs(lay.t[9]);
    pb.subi(1);
    pb.store_r0_abs(lay.t[10]);
    emit_load_idx(pb, lay.dist_h, lay.t[10]);
    pb.store_r0_abs(lay.t[10]);
    emit_assert_le_addr(pb, lay.p_log_fin_h, lay.t[10]);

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
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]); // acc = 0
    pb.store_mem(lay.t[14]); // ci = 0..w
    pb.label("p4_cld_c");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[8]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[14]);
    pb.beq(2, "p4_cld_cdone");
    pb.mov_from_r0(3); // r3 = ci
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);
    pb.load_mem(lay.t[11]);
    pb.mov_from_r0(2); // r2 = cl_off
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[11]);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = old cl_off
    pb.load_mem(lay.claimed_vals);
    pb.set_reg(1, 0);
    pb.store_mem(lay.t[15]);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = old ci
    pb.load_mem(lay.col_w);
    pb.set_reg(1, 0);
    pb.ext5_mul_mem(lay.t[15]);
    pb.ext5_add_mem(lay.t[13]);
    pb.store_mem(lay.t[13]);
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
    pb.set_reg(1, 0);
    pb.load_mem(lay.p_fin_poly_len);
    pb.mov_from_r0(2); // r2 = fin_poly_len
    pb.label("p4_fp_loop");
    pb.mov_to_r0(1);
    pb.beq(2, "p4_fp_done");
    pb.read_wit_ext5();
    pb.store_mem(lay.final_poly);
    pb.mov_to_r0(1);
    pb.addi(1);
    pb.mov_from_r0(1);
    pb.jmp("p4_fp_loop");
    pb.label("p4_fp_done");
    pb.set_reg(1, 0);
    pb.movi(lay.final_poly);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.p_fin_poly_len);
    pb.store_mem(ram::ARG1);
    pb.jal("sub_h3_v7ch_obs_ext5_slice");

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

    // Call shared fused `sub_h3_bhc(ARG0 = b_top, ARG1 = idx_u, ARG2 = u)` -> `RET0 = leaf_h`:
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[10]);
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.t[14]);
    pb.store_mem(ram::ARG1);
    pb.load_mem(lay.t[13]);
    pb.store_mem(ram::ARG2);
    pb.jal("sub_h3_bhc");
    // Store packed `[used=0, parent=0, idx=idx_u, h=leaf_h, lvl=0]` into `lay.node_h[u]`:
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[14]);
    pb.mov_from_r0(2); // r2 = idx_u
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(3); // r3 = u
    pb.load_mem(ram::RET0); // E = [leaf_h]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [idx_u, leaf_h]
    pb.movi(0);
    pb.ext5_mul_x_add_r0(); // [0, idx_u, leaf_h]
    pb.ext5_mul_x_add_r0(); // [0, 0, idx_u, leaf_h, 0]
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = u
    pb.store_mem(lay.node_h);

    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]);
    pb.jmp("p4_imml_loop");
    pb.label("p4_imml_done");

    // Read `n_merges` (`t[14]`), assert `n_unique + n_merges <= max_dag_nodes`;
    // Inlined Input-MMCS DAG loop (`t[13] = next_slot`, `t[12] = active_cnt`, `t[10] = b_top`):
    // ZERO `jal`/`ret`, ZERO `S15`, ZERO `ARG`/`RET` copying, ZERO `S3` in `k1`!
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // n_merges
    pb.load_abs(lay.t[11]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[14]);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S0);
    emit_assert_le_imm(pb, std_ram::S0, lay.max_dag_nodes);
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[11]);
    pb.store_mem(lay.t[13]); // next_slot = n_unique
    pb.label("p4_immm_loop");
    // Invariant: `r1 == 0`, `t[13] = next_slot`, `t[12] = active_cnt`, `t[10] = b_top`!
    pb.load_mem(lay.t[14]);
    pb.beq(1, "p4_immm_done");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[14]);

    pb.read_wit_scalar();
    pb.beq(1, "p4_im_k0");
    pb.mov_from_r0(2);
    pb.movi(1);
    pb.beq(2, "p4_im_k1");
    pb.movi(2);
    pb.beq(2, "p4_im_k2");
    pb.jmp(fail_label);

    // kind == 0: both children computed (`sa`, `sb`)
    pb.label("p4_im_k0");
    pb.read_wit_scalar();
    pb.mov_from_r0(3); // r3 = sa
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // r1 == 0!
    pb.load_mem(lay.t[13]); // par_slot
    pb.subi(1);
    pb.sub_r(3);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // r1 == 0!
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = sa
    pb.set_reg(2, 0);
    pb.load_mem(lay.node_h);
    pb.bne(2, fail_label);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0);
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // r2 = idx_a
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(1); // tmp r1 = par_slot
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.mov_to_r0(1);
    pb.ext5_mul_x_add_r0();
    pb.movi(1);
    pb.ext5_mul_x_add_r0(); // [1, par_slot, idx_a, 0, 0]
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = sa
    pb.store_mem(lay.node_h);
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S0);
    pb.ext5_get_limb(4);
    pb.mov_from_r0(2); // r2 = lvl_a
    pb.ext5_get_limb(3);
    pb.mov_from_r0(3); // r3 = h_a
    pb.ext5_get_limb(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2); // idx_a
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S3); // h_a
    pb.load_mem(lay.t[10]); // b_top
    pb.subi(1);
    pb.sub_r(2);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // r1 == 0!
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1); // par_lvl
    pb.set_reg(2, 0);
    pb.load_mem(std_ram::S2);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = par_idx
    pb.bne(2, fail_label);
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(lay.t[16]); // par_idx

    pb.read_wit_scalar();
    pb.mov_from_r0(3); // r3 = sb
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label);
    pb.load_mem(lay.t[13]);
    pb.subi(1);
    pb.sub_r(3);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = sb
    pb.set_reg(2, 0);
    pb.load_mem(lay.node_h);
    pb.bne(2, fail_label);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0);
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // idx_b
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.mov_to_r0(1);
    pb.ext5_mul_x_add_r0();
    pb.movi(1);
    pb.ext5_mul_x_add_r0();
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_h);
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S0);
    pb.ext5_get_limb(4);
    pb.addi(1);
    pb.mov_from_r0(3); // r3 = lvl_b + 1
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // r2 = idx_b
    pb.ext5_get_limb(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4); // h_b
    pb.load_mem(std_ram::S1);
    pb.bne(3, fail_label);
    pb.load_mem(std_ram::S2);
    pb.addi(1);
    pb.bne(2, fail_label);

    pb.emit_b2_merkle_node_clean(std_ram::S3, std_ram::S4, std_ram::S5, true);
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]);
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[12]); // active_cnt--
    pb.load_mem(std_ram::S5); // r0 = h_node for `p4_im_finish`!
    pb.jmp("p4_im_finish");

    for &(lbl, expected_bit, state_first) in &[("p4_im_k1", 0u64, true), ("p4_im_k2", 1u64, false)] {
        pb.label(lbl);
        pb.read_wit_scalar();
        pb.mov_from_r0(3); // r3 = sa
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.load_mem(lay.t[13]); // par_slot
        pb.subi(1);
        pb.sub_r(3);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.mov_to_r0(3);
        pb.mov_from_r0(1); // r1 = sa
        pb.set_reg(2, 0);
        pb.load_mem(lay.node_h);
        pb.bne(2, fail_label);
        pb.set_reg(1, 0);
        pb.store_mem(std_ram::S0);
        pb.ext5_get_limb(2);
        pb.mov_from_r0(2); // idx_a
        pb.load_mem(lay.t[13]);
        pb.mov_from_r0(1);
        pb.mov_to_r0(2);
        pb.ext5_from_r0();
        pb.mov_to_r0(1);
        pb.ext5_mul_x_add_r0();
        pb.movi(1);
        pb.ext5_mul_x_add_r0();
        pb.mov_to_r0(3);
        pb.mov_from_r0(1);
        pb.store_mem(lay.node_h);
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S0);
        pb.ext5_get_limb(4);
        pb.mov_from_r0(2); // r2 = lvl_a
        pb.ext5_get_limb(3);
        pb.mov_from_r0(3); // r3 = h_a
        pb.load_mem(lay.t[10]); // b_top
        pb.subi(1);
        pb.sub_r(2);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.mov_to_r0(2);
        pb.addi(1);
        pb.ext5_from_r0();
        pb.store_mem(std_ram::S1); // par_lvl
        if !state_first {
            pb.mov_to_r0(3);
            pb.ext5_from_r0();
            pb.store_mem(std_ram::S3); // h_a (only k2 needs S3!)
        }
        pb.load_mem(std_ram::S0);
        pb.ext5_get_limb(2); // idx_a (`r3 = h_a` preserved for k1!)
        pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = par_idx
        pb.mov_from_r0(2);
        pb.movi(expected_bit);
        pb.bne(2, fail_label);
        pb.mov_to_r0(1);
        pb.ext5_from_r0();
        pb.set_reg(1, 0);
        pb.store_mem(lay.t[16]); // par_idx
        if state_first {
            // `r3` is STILL `h_a`, `r1 == 0`! Allocate `h_node` into `r2` & feed state directly (zero S3!):
            pb.load_mem(ram::B2_NEXT_H);
            pb.mov_from_r0(2); // r2 = h_node
            pb.addi(26);
            pb.ext5_from_r0();
            pb.store_mem(ram::B2_NEXT_H);
            pb.mov_to_r0(2);
            pb.ext5_from_r0();
            pb.store_mem(std_ram::S5);
            pb.mov_to_r0(3);
            pb.mov_from_r0(1); // r1 = h_a
            pb.mov_to_r0(2);
            pb.scale_r0(8, 0); // r0 = pair_base
            pb.b2_feed_state(); // `r0` STILL = `pair_base`!
            pb.addi(4);
            pb.ext5_from_r0(); // E[0] = pair_base + 4
            emit_read_and_feed_u32_digest_from_e0(pb);
        } else {
            pb.load_mem(ram::B2_NEXT_H);
            pb.mov_from_r0(3); // r3 = h_node
            pb.addi(26);
            pb.ext5_from_r0();
            pb.store_mem(ram::B2_NEXT_H);
            pb.mov_to_r0(3);
            pb.ext5_from_r0();
            pb.store_mem(std_ram::S5);
            pb.scale_r0(8, 0);
            pb.ext5_from_r0(); // E[0] = pair_base
            emit_read_and_feed_u32_digest_from_e0(pb);
            pb.ext5_get_limb(0);
            pb.addi(1);
            pb.mov_from_r0(3); // r3 = pair_base + 4
            pb.set_reg(1, 0);
            pb.load_mem(std_ram::S3);
            pb.mov_from_r0(1); // r1 = h_a
            pb.mov_to_r0(3); // r0 = pair_base + 4
            pb.b2_feed_state();
        }
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S5); // E[0] = h_node
        pb.set_reg(1, 128);
        pb.set_reg(2, 1);
        pb.set_reg(3, DOM_V7_MERKLE_COMPRESS as u64);
        pb.ext5_get_limb(0);
        pb.b2_compress_init(true); // leaves `r0 = h_node`!
        if state_first {
            pb.jmp("p4_im_finish");
        }
    }

    // Entry: `r0 = h_node`! Store `[0, 0, par_idx, h_node, par_lvl]` at `lay.node_h[next_slot]`,
    // check `BAT_HAS_H[b_top - par_lvl]` directly (zero `S5` reload, zero `ARG`/`RET` copy!):
    pb.label("p4_im_finish");
    pb.mov_from_r0(2); // r2 = h_node
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[16]);
    pb.mov_from_r0(3); // r3 = par_idx
    pb.load_mem(std_ram::S1); // E = [par_lvl]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [h_node, par_lvl]
    pb.mov_to_r0(3);
    pb.ext5_mul_x_add_r0(); // [par_idx, h_node, par_lvl]
    pb.movi(0);
    pb.ext5_mul_x_add_r0();
    pb.ext5_mul_x_add_r0(); // [0, 0, par_idx, h_node, par_lvl]
    pb.store_mem(std_ram::S0);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2); // r2 = next_slot
    pb.load_mem(std_ram::S0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = next_slot
    pb.store_mem(lay.node_h);
    // Compute `par_h = b_top - par_lvl` and check `BAT_HAS_H[par_h]`:
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S1);
    pb.mov_from_r0(2); // r2 = par_lvl
    pb.load_mem(lay.t[10]); // r0 = b_top
    pb.sub_r(2); // r0 = par_h
    pb.mov_from_r0(3); // r3 = par_h
    pb.mov_from_r0(1); // r1 = par_h
    pb.set_reg(2, 0);
    pb.load_mem(lay.bat_has_h);
    pb.beq(2, "p4_immm_nxt");

    // Rare injection path (`BAT_HAS_H[par_h] == 1`): call `sub_h3_bhc(par_h, par_idx, next_slot)`!
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0); // ARG0 = par_h
    pb.load_mem(lay.t[16]);
    pb.store_mem(ram::ARG1); // ARG1 = par_idx
    pb.load_mem(lay.t[13]);
    pb.store_mem(ram::ARG2); // ARG2 = next_slot
    pb.jal("sub_h3_bhc");
    // Compress `old_h` (limb 3 of `node_h[next_slot]`) with `inj_h = RET0` under `DOM_V7_MERKLE_COMPRESS`!
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.store_mem(std_ram::S1); // inj_h
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(1);
    pb.load_mem(lay.node_h); // E = [0, 0, par_idx, old_h, par_lvl]
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S3); // save packed cell (for par_lvl)
    pb.ext5_get_limb(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S0); // old_h
    pb.emit_b2_merkle_node_clean(std_ram::S0, std_ram::S1, std_ram::S2, true);
    // Write updated `[0, 0, par_idx, new_h, par_lvl]` back into `lay.node_h[next_slot]`:
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S2);
    pb.mov_from_r0(2); // r2 = new_h
    pb.load_mem(lay.t[16]);
    pb.mov_from_r0(3); // r3 = par_idx
    pb.load_mem(std_ram::S3);
    pb.ext5_get_limb(4);
    pb.ext5_from_r0(); // [par_lvl]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [new_h, par_lvl]
    pb.mov_to_r0(3);
    pb.ext5_mul_x_add_r0(); // [par_idx, new_h, par_lvl]
    pb.movi(0);
    pb.ext5_mul_x_add_r0();
    pb.ext5_mul_x_add_r0(); // [0, 0, par_idx, new_h, par_lvl]
    pb.store_mem(std_ram::S0);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2);
    pb.load_mem(std_ram::S0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_h);

    pb.label("p4_immm_nxt");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]);
    pb.jmp("p4_immm_loop");
    pb.label("p4_immm_done");

    // Enforce single-root DAG invariant: `active_cnt == 1`, `root_slot < next_slot`,
    // packed `node_h[root_slot]` has `used == 0, lvl == b_top, idx == 0`, `B2_OUT(h) == BAT_COM[b]`!
    pb.load_abs(lay.t[12]);
    pb.bne_imm(1, fail_label);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[14]); // root_slot
    emit_assert_lt_addr(pb, lay.t[14], lay.t[13]);
    emit_load_idx(pb, lay.node_h, lay.t[14]);
    pb.store_abs(std_ram::S0);
    pb.ext5_get_limb(0);
    pb.bne_imm(0, fail_label); // used == 0
    pb.load_abs(std_ram::S0);
    pb.ext5_get_limb(2);
    pb.bne_imm(0, fail_label); // idx == 0
    pb.load_abs(std_ram::S0);
    pb.ext5_get_limb(4);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[10]);
    pb.bne(2, fail_label); // lvl == b_top
    pb.load_abs(std_ram::S0);
    pb.ext5_get_limb(3);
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
    // Assert `NODE_IDX[u]` (limb 2 of `node_h[u]`) `== (Q_INDICES[q] >> shift)`:
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[15]);
    pb.mov_from_r0(1);
    pb.load_mem(lay.q_indices);
    pb.set_reg(1, 0);
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.t[14]);
    pb.store_mem(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.mov_from_r0(2); // r2 = expected idx
    pb.load_mem(lay.t[16]);
    pb.mov_from_r0(1);
    pb.load_mem(lay.node_h);
    pb.ext5_get_limb(2); // r0 = NODE_IDX[u]
    pb.bne(2, fail_label);

    // Tight register walk `h` from `b_top` down to `1` (`r2 = cur_slot`, `r3 = cur_h` -> 15 instrs/level!):
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[16]);
    pb.mov_from_r0(2); // r2 = cur_slot
    pb.load_mem(lay.t[10]);
    pb.mov_from_r0(3); // r3 = cur_h = b_top
    pb.label("p4_immw_loop");
    pb.movi(0);
    pb.beq(3, "p4_immw_done");
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = cur_h
    pb.load_mem(lay.bat_has_h); // r0 = bat_has_h[cur_h]
    pb.mov_from_r0(1);
    pb.movi(0);
    pb.bne(1, "p4_immw_add");
    pb.label("p4_immw_up");
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = cur_slot
    pb.load_mem(lay.node_h);
    pb.ext5_get_limb(1); // r0 = parent_slot!
    pb.mov_from_r0(2); // r2 = parent_slot
    pb.mov_to_r0(3);
    pb.subi(1);
    pb.mov_from_r0(3); // r3 = cur_h - 1
    pb.jmp("p4_immw_loop");

    pb.label("p4_immw_add");
    // Save `(cur_slot, cur_h)` across accumulation: `r = H_TO_R[cur_h]`, `ros_idx = q * (rounds + 1) + r`:
    pb.set_reg(1, 0);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[16]); // cur_slot
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[17]); // cur_h
    pb.mov_from_r0(1); // r1 = cur_h
    pb.load_mem(lay.h_to_r);
    pb.mov_from_r0(3); // r3 = r
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[6]);
    pb.addi(1);
    pb.mov_from_r0(2); // r2 = rounds + 1
    pb.load_mem(lay.t[15]); // r0 = q
    pb.mul_r(2);
    pb.add_r(3); // r0 = ros_idx
    pb.mov_from_r0(3); // r3 = ros_idx
    pb.load_mem(lay.t[16]);
    pb.mov_from_r0(1); // r1 = cur_slot
    pb.load_mem(lay.node_contrib); // E = NODE_CONTRIB[cur_slot]
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = ros_idx (E preserved!)
    pb.ext5_add_mem(lay.q_ros);
    pb.store_mem(lay.q_ros);
    // Restore `r2 = cur_slot`, `r3 = cur_h` and step up:
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[16]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[17]);
    pb.mov_from_r0(3);
    pb.jmp("p4_immw_up");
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

    // `shifted = idx >> cum_r` -> split low `a` bits (`a in 1..=4`) in registers into `idx_in_group` (`t[15]`) and `group_idx` (`t[16]`):
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[8]);
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.t[14]);
    pb.store_mem(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]); // r0 = a (1..=4)
    pb.mov_from_r0(3); // r3 = a
    pb.movi(1);
    pb.beq(3, "p4_qfg_a1");
    pb.movi(2);
    pb.beq(3, "p4_qfg_a2");
    pb.movi(3);
    pb.beq(3, "p4_qfg_a3");
    // `a == 4` (unrolled 4-bit split, zero RAM!):
    pb.load_mem(ram::RET0);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = b0, r1 = q0
    pb.mov_from_r0(2); // r2 = b0
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = b1, r1 = q1
    pb.scale_r0(2, 0);
    pb.add_r(2);
    pb.mov_from_r0(2); // r2 = b0 + 2*b1
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = b2, r1 = q2
    pb.scale_r0(4, 0);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = b3, r1 = group_idx
    pb.scale_r0(8, 0);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.jmp("p4_qfg_sdone");

    pb.label("p4_qfg_a3");
    pb.load_mem(ram::RET0);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.scale_r0(2, 0);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.scale_r0(4, 0);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.jmp("p4_qfg_sdone");

    pb.label("p4_qfg_a2");
    pb.load_mem(ram::RET0);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.scale_r0(2, 0);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.jmp("p4_qfg_sdone");

    pb.label("p4_qfg_a1");
    pb.load_mem(ram::RET0);
    pb.split_u64(SPLIT_MODE_BIT);
    pb.mov_from_r0(2);

    pb.label("p4_qfg_sdone");
    // `r1 = group_idx`, `r2 = idx_in_group`:
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(lay.t[16]); // group_idx
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[15]); // idx_in_group

    // Populate `FRI_ROW[0..arity]` (`folded` at `idx_in_group`, `wit_e` at all other slots)
    // and hash directly via `sub_h3_hash_fri_row16`/`8` (`r1 = slot`, `r2 = arity`, `r3 = idx_in_group`!).
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2); // r2 = arity
    pb.load_mem(lay.t[15]);
    pb.mov_from_r0(3); // r3 = idx_in_group
    pb.label("p4_qfrow_loop");
    pb.mov_to_r0(1);
    pb.beq(2, "p4_qfrow_done");
    pb.beq(3, "p4_qfrow_self");
    pb.read_wit_ext5();
    pb.store_mem(lay.fri_row);
    pb.mov_to_r0(1);
    pb.addi(1);
    pb.mov_from_r0(1);
    pb.jmp("p4_qfrow_loop");
    pb.label("p4_qfrow_self");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[10]); // E = folded
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = idx_in_group
    pb.store_mem(lay.fri_row);
    pb.mov_to_r0(1);
    pb.addi(1);
    pb.mov_from_r0(1);
    pb.jmp("p4_qfrow_loop");
    pb.label("p4_qfrow_done");

    // Hash `FRI_ROW[0..arity]` under `DOM_V7_MERKLE_LEAF` -> store in `FRI_LEAF_H[r * max_queries + q]`!
    // Direct `OP_B2_FEED_VAL_PAIR` fast paths for `arity == 16` & `arity == 8` (99%+ of rounds)!
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.mov_from_r0(2); // r2 = arity
    pb.movi(16);
    pb.beq(2, "p4_qfh_16");
    pb.movi(8);
    pb.beq(2, "p4_qfh_8");
    pb.movi(DOM_V7_MERKLE_LEAF as u64);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0);
    pb.movi(lay.fri_row);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG1);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG2);
    pb.jal("sub_b2_hash_ext5_slice");
    pb.jmp("p4_qfh_done");
    pb.label("p4_qfh_16");
    pb.jal("sub_h3_hash_fri_row16");
    pb.jmp("p4_qfh_done");
    pb.label("p4_qfh_8");
    pb.jal("sub_h3_hash_fri_row8");
    pb.label("p4_qfh_done");
    pb.set_reg(1, 0);
    pb.set_reg(2, lay.max_queries);
    pb.load_mem(lay.t[11]); // r
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[7]); // q
    pb.add_r(2);
    pb.mov_from_r0(2); // r2 = r * max_queries + q
    pb.load_mem(ram::RET0); // E = [leaf_h]
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.fri_leaf_h);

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
    // Factored domain point: `2 * (group_idx * half + u) = (2 * group_idx * half) | (2 * u)` (disjoint bits
    // because `half = 2^k` and `2*u < 2*half <= 16 < 256`!), so call `sub_h3_domain_point` ONCE per `s_step`
    // and multiply by `dp_t[0][2*u]` / `dp_it[0][2*u]` inside `p4_qfold_u` (3.75× fewer calls!).
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[13]);
    pb.split_u64(SPLIT_MODE_BIT); // r1 = half
    pb.mov_to_r0(1);
    pb.mov_from_r0(2); // r2 = half (`set_reg` preserves `r2`!)
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(lay.t[13]); // half
    pb.load_mem(lay.t[16]); // r0 = group_idx
    pb.mul_r(2);
    pb.scale_r0(2, 0);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG1); // base_idx = 2 * group_idx * half
    pb.load_mem(lay.t[14]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[17]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[5]);
    pb.sub_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG0); // bits = log_max_h - (cum_r + s_step)
    pb.jal("sub_h3_domain_point");
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.store_mem(std_ram::S3); // base_xf
    pb.load_mem(lay.const_neg_inv2);
    pb.mov_from_r0(2);
    pb.load_mem(ram::RET1);
    pb.mul_r(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S0); // base_inv_neg2x = CONST_NEG_INV2 * RET1
    // Fully unrolled `u = 0..half` (`half in {1, 2, 4, 8}`, `r1 == 0` throughout!):
    // `u == 0` takes 12 instrs (`dp_t[0][0] == dp_it[0][0] == 1`), `u = 1..7` take 21 instrs!
    for u in 0..8u64 {
        if u == 0 {
            pb.load_mem(std_ram::S0);
            pb.mov_from_r0(3); // r3 = base_inv_neg2x
            pb.load_mem(lay.fri_row + 1);
            pb.ext5_sub_mem(lay.fri_row); // e1 - e0
            pb.store_mem(std_ram::S2);
            pb.load_mem(lay.t[15]); // beta_cur
            pb.ext5_sub_mem(std_ram::S3); // beta_cur - base_xf (`S3 = [base_xf, 0,0,0,0]`)
            pb.ext5_mul_mem(std_ram::S2);
            pb.mov_to_r0(3);
            pb.ext5_mul_r0();
            pb.ext5_add_mem(lay.fri_row);
            pb.store_mem(lay.fri_row);
        } else {
            pb.load_mem(lay.dp_t[0] + 2 * u);
            pb.mov_from_r0(2);
            pb.load_mem(std_ram::S3);
            pb.mul_r(2);
            pb.ext5_from_r0();
            pb.store_mem(lay.t[19]); // [x_f, 0, 0, 0, 0]
            pb.load_mem(lay.dp_it[0] + 2 * u);
            pb.mov_from_r0(2);
            pb.load_mem(std_ram::S0);
            pb.mul_r(2);
            pb.mov_from_r0(3); // r3 = inv_neg2x
            pb.load_mem(lay.fri_row + 2 * u + 1);
            pb.ext5_sub_mem(lay.fri_row + 2 * u); // e1 - e0
            pb.store_mem(std_ram::S2);
            pb.load_mem(lay.t[15]); // beta_cur
            pb.ext5_sub_mem(lay.t[19]); // beta_cur - x_f
            pb.ext5_mul_mem(std_ram::S2);
            pb.mov_to_r0(3);
            pb.ext5_mul_r0();
            pb.ext5_add_mem(lay.fri_row + 2 * u);
            pb.store_mem(lay.fri_row + u);
        }
        if matches!(u, 0 | 1 | 3) {
            pb.load_mem(lay.t[13]);
            pb.mov_from_r0(2);
            pb.movi(u + 1);
            pb.beq(2, "p4_qfold_udone");
        }
    }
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
    pb.jal("sub_h3_domain_point_fwd");
    // Evaluate `horner(FINAL_POLY, fin_x)` keeping `E = horner`, `r1 = ptr`, `r2 = fin_x` (`Val`!), `r3 = final_poly`!
    // 4× unrolled for `fin_poly_len = 2^lfp >= 4` (`3.5` instrs/coeff vs `27` previously!), 1× fallback for `1`/`2`.
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.store_mem(lay.t[11]); // fin_x
    pb.load_mem(lay.p_fin_poly_len);
    pb.mov_from_r0(2); // r2 = fin_poly_len
    pb.movi(1);
    pb.beq(2, "p4_qhor_init1");
    pb.movi(2);
    pb.beq(2, "p4_qhor_init1");
    // 4× unrolled path (`fin_poly_len = 2^lfp >= 4`):
    pb.mov_to_r0(2);
    pb.addi(lay.final_poly);
    pb.mov_from_r0(3); // r3 = ptr = final_poly + fin_poly_len
    pb.load_mem(lay.t[11]);
    pb.mov_from_r0(2); // r2 = fin_x
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = ptr
    pb.set_reg(3, lay.final_poly); // r3 = lay.final_poly
    pb.movi(0);
    pb.ext5_from_r0(); // E = 0
    pb.label("p4_qhor_loop");
    pb.mov_to_r0(1);
    pb.beq(3, "p4_qhor_done");
    pb.subi(4);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2); // r0 = fin_x (preserved across `ext5_mul_r0` & `ext5_add_mem`!)
    pb.ext5_mul_r0();
    pb.ext5_add_mem(3);
    pb.ext5_mul_r0();
    pb.ext5_add_mem(2);
    pb.ext5_mul_r0();
    pb.ext5_add_mem(1);
    pb.ext5_mul_r0();
    pb.ext5_add_mem(0);
    pb.jmp("p4_qhor_loop");

    // 1× fallback path (`fin_poly_len in {1, 2}`):
    pb.label("p4_qhor_init1");
    pb.mov_to_r0(2);
    pb.addi(lay.final_poly);
    pb.mov_from_r0(3);
    pb.load_mem(lay.t[11]);
    pb.mov_from_r0(2); // r2 = fin_x
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = ptr
    pb.set_reg(3, lay.final_poly);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.label("p4_qhor_1");
    pb.mov_to_r0(1);
    pb.beq(3, "p4_qhor_done");
    pb.subi(1);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2);
    pb.ext5_mul_r0();
    pb.ext5_add_mem(0);
    pb.jmp("p4_qhor_1");

    pb.label("p4_qhor_done");
    pb.emit_assert_ext5_eq_abs(lay.t[10], fail_label);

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

    // Read `n_unique` (`t[10]`), initialize packed `node_h[u] = [0, 0, idx_u, 0, 0]`:
    pb.read_wit_scalar();
    pb.beq_imm(0, fail_label);
    pb.store_r0_abs(lay.t[10]); // n_unique
    emit_assert_le_imm(pb, lay.t[10], lay.max_dag_nodes);
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[11]); // u = 0..n_unique
    pb.label("p4_fmml_init");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[10]);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[11]);
    pb.beq(2, "p4_fmml_id");
    pb.read_wit_scalar();
    pb.ext5_from_r0();
    pb.store_mem(lay.t[12]); // idx_u
    pb.load_mem(lay.t[9]);
    pb.mov_from_r0(1);
    pb.load_mem(lay.pow2_u64);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0);
    emit_assert_lt_addr(pb, lay.t[12], std_ram::S0);
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[11]);
    pb.mov_from_r0(2); // r2 = u
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[11]);
    pb.load_mem(lay.t[12]); // E = [idx_u]
    pb.movi(0);
    pb.ext5_mul_x_add_r0(); // [0, idx_u]
    pb.ext5_mul_x_add_r0(); // [0, 0, idx_u, 0, 0]
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = old u
    pb.store_mem(lay.node_h);
    pb.jmp("p4_fmml_init");
    pb.label("p4_fmml_id");

    // Bind every query `q = 0..nq` -> `u`: assert `u < n_unique`, `node_h[u].idx == q_idx >> shift_r`,
    // and populate/match `node_h[u].h == FRI_LEAF_H[r * max_queries + q]`!
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[11]); // q = 0..nq
    pb.label("p4_fmmq_loop");
    pb.set_reg(1, 0);
    pb.load_mem(lay.p_nq);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[11]);
    pb.beq(2, "p4_fmmq_done");
    pb.read_wit_scalar();
    pb.ext5_from_r0();
    pb.store_mem(lay.t[12]); // u
    emit_assert_lt_addr(pb, lay.t[12], lay.t[10]);
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[11]);
    pb.mov_from_r0(1);
    pb.load_mem(lay.q_indices);
    pb.set_reg(1, 0);
    pb.store_mem(ram::ARG0);
    pb.load_mem(lay.t[8]);
    pb.store_mem(ram::ARG1);
    pb.jal("sub_h3_shr");
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.mov_from_r0(2); // r2 = expected idx
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(1);
    pb.load_mem(lay.node_h); // E = [0, 0, idx_u, old_h, 0]
    pb.ext5_get_limb(2);
    pb.bne(2, fail_label);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0); // save packed cell `[0, 0, idx_u, old_h, 0]`

    pb.set_reg(2, lay.max_queries);
    pb.load_mem(lay.t[7]);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_mem(lay.t[11]);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(lay.fri_leaf_h);
    pb.set_reg(1, 0);
    pb.store_mem(lay.t[14]); // q_leaf_h (!= 0)
    pb.load_mem(std_ram::S0);
    pb.ext5_get_limb(3); // r0 = old_h
    pb.beq(1, "p4_fmmq_set"); // r1 == 0!
    // Two queries hit the same FRI commit leaf: assert their 64-byte BLAKE2b digests match!
    pb.ext5_from_r0();
    pb.store_mem(lay.t[15]);
    pb.emit_read_b2_digest64(lay.t[15], lay.sib_limbs);
    pb.emit_assert_b2_eq_limbs(lay.t[14], lay.sib_limbs, fail_label);
    pb.jmp("p4_fmmq_nxt");
    pb.label("p4_fmmq_set");
    // Store `[0, 0, idx_u, q_leaf_h, 0]` into `lay.node_h[u]`:
    pb.load_mem(std_ram::S0);
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // r2 = idx_u
    pb.load_mem(lay.t[12]);
    pb.mov_from_r0(3); // r3 = u
    pb.load_mem(lay.t[14]); // E = [q_leaf_h]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [idx_u, q_leaf_h]
    pb.movi(0);
    pb.ext5_mul_x_add_r0();
    pb.ext5_mul_x_add_r0(); // [0, 0, idx_u, q_leaf_h, 0]
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = u
    pb.store_mem(lay.node_h);
    pb.label("p4_fmmq_nxt");
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[11]);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[11]);
    pb.jmp("p4_fmmq_loop");
    pb.label("p4_fmmq_done");

    // Verify EVERY unique leaf `u = 0..n_unique` has `node_h[u].h != 0`:
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[10]);
    pb.mov_from_r0(2); // r2 = n_unique
    pb.set_reg(3, 0); // r3 = 0
    pb.label("p4_fmm_chk");
    pb.mov_to_r0(1);
    pb.beq(2, "p4_fmm_chkd");
    pb.load_mem(lay.node_h);
    pb.ext5_get_limb(3);
    pb.beq(3, fail_label); // h != 0!
    pb.mov_to_r0(1);
    pb.addi(1);
    pb.mov_from_r0(1);
    pb.jmp("p4_fmm_chk");
    pb.label("p4_fmm_chkd");

    // Run `n_merges` single-root DAG merges (`t[11] = next_slot`, `t[12] = active_cnt`, `t[13] = n_merges`, `t[9] = top_r`):
    // Inlined dedicated FRI-MMCS DAG loop: ZERO `jal`/`ret`, ZERO `ARG`/`RET` copy, and consumed children
    // are marked `[1, 0, 0, 0, 0]` in 3 instrs (FRI-MMCS never walks `parent_slot` or re-reads consumed `idx`!).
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
    pb.set_reg(1, 0);
    pb.label("p4_fmmm_loop");
    // Invariant: `r1 == 0`!
    pb.load_mem(lay.t[13]);
    pb.beq(1, "p4_fmmm_done");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[13]);

    pb.read_wit_scalar();
    pb.beq(1, "p4_fm_k0");
    pb.mov_from_r0(2);
    pb.movi(1);
    pb.beq(2, "p4_fm_k1");
    pb.movi(2);
    pb.beq(2, "p4_fm_k2");
    pb.jmp(fail_label);

    // kind == 0: both children computed (`sa`, `sb`)
    pb.label("p4_fm_k0");
    pb.read_wit_scalar();
    pb.mov_from_r0(3); // r3 = sa
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // r1 == 0!
    pb.load_mem(lay.t[11]); // next_slot
    pb.subi(1);
    pb.sub_r(3);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // r1 == 0!
    pb.mov_to_r0(3);
    pb.mov_from_r0(1); // r1 = sa
    pb.set_reg(2, 0);
    pb.load_mem(lay.node_h);
    pb.bne(2, fail_label);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0); // [0, 0, idx_a, h_a, lvl_a]
    pb.movi(1);
    pb.ext5_from_r0();
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_h); // mark sa used in 4 instrs!
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S0);
    pb.ext5_get_limb(4);
    pb.mov_from_r0(2); // r2 = lvl_a
    pb.ext5_get_limb(3);
    pb.mov_from_r0(3); // r3 = h_a
    pb.ext5_get_limb(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2); // S2 = idx_a
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S3); // S3 = h_a
    pb.load_mem(lay.t[9]); // top_r
    pb.subi(1);
    pb.sub_r(2);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // r1 == 0!
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1); // S1 = par_lvl
    pb.set_reg(2, 0);
    pb.load_mem(std_ram::S2);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = par_idx
    pb.bne(2, fail_label);
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S6); // S6 = par_idx

    pb.read_wit_scalar();
    pb.mov_from_r0(3); // r3 = sb
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label);
    pb.load_mem(lay.t[11]);
    pb.subi(1);
    pb.sub_r(3);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.set_reg(2, 0);
    pb.load_mem(lay.node_h);
    pb.bne(2, fail_label);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_h);
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S0);
    pb.ext5_get_limb(4);
    pb.addi(1);
    pb.mov_from_r0(3); // r3 = lvl_b + 1
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2); // r2 = idx_b
    pb.ext5_get_limb(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4); // S4 = h_b
    pb.load_mem(std_ram::S1);
    pb.bne(3, fail_label);
    pb.load_mem(std_ram::S2);
    pb.addi(1);
    pb.bne(2, fail_label);

    pb.emit_b2_merkle_node_clean(std_ram::S3, std_ram::S4, std_ram::S5, true);
    pb.set_reg(1, 0);
    pb.load_mem(lay.t[12]);
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[12]); // active_cnt--
    pb.load_mem(std_ram::S5); // r0 = h_node for `p4_fm_finish`!
    pb.jmp("p4_fm_finish");

    for &(lbl, expected_bit, state_first) in &[("p4_fm_k1", 0u64, true), ("p4_fm_k2", 1u64, false)] {
        pb.label(lbl);
        pb.read_wit_scalar();
        pb.mov_from_r0(3); // r3 = sa
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.load_mem(lay.t[11]); // next_slot
        pb.subi(1);
        pb.sub_r(3);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.mov_to_r0(3);
        pb.mov_from_r0(1); // r1 = sa
        pb.set_reg(2, 0);
        pb.load_mem(lay.node_h);
        pb.bne(2, fail_label);
        pb.set_reg(1, 0);
        pb.store_mem(std_ram::S0); // [0, 0, idx_a, h_a, lvl_a]
        pb.movi(1);
        pb.ext5_from_r0();
        pb.mov_to_r0(3);
        pb.mov_from_r0(1);
        pb.store_mem(lay.node_h); // mark sa used in 4 instrs!
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S0);
        pb.ext5_get_limb(4);
        pb.mov_from_r0(2); // r2 = lvl_a
        pb.ext5_get_limb(3);
        pb.mov_from_r0(3); // r3 = h_a
        pb.load_mem(lay.t[9]); // top_r
        pb.subi(1);
        pb.sub_r(2);
        pb.split_u64(SPLIT_MODE_U32);
        pb.movi(0);
        pb.bne(1, fail_label); // r1 == 0!
        pb.mov_to_r0(2);
        pb.addi(1);
        pb.ext5_from_r0();
        pb.store_mem(std_ram::S1); // S1 = par_lvl
        if !state_first {
            pb.mov_to_r0(3);
            pb.ext5_from_r0();
            pb.store_mem(std_ram::S3); // S3 = h_a (only k2 needs S3!)
        }
        pb.load_mem(std_ram::S0);
        pb.ext5_get_limb(2); // idx_a (`r3 = h_a` preserved for k1!)
        pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = par_idx
        pb.mov_from_r0(2);
        pb.movi(expected_bit);
        pb.bne(2, fail_label);
        pb.mov_to_r0(1);
        pb.ext5_from_r0();
        pb.set_reg(1, 0);
        pb.store_mem(std_ram::S6); // S6 = par_idx
        if state_first {
            // `r3` is STILL `h_a`, `r1 == 0`! Allocate `h_node` into `r2` & feed state directly (zero S3!):
            pb.load_mem(ram::B2_NEXT_H);
            pb.mov_from_r0(2); // r2 = h_node
            pb.addi(26);
            pb.ext5_from_r0();
            pb.store_mem(ram::B2_NEXT_H);
            pb.mov_to_r0(2);
            pb.ext5_from_r0();
            pb.store_mem(std_ram::S5);
            pb.mov_to_r0(3);
            pb.mov_from_r0(1); // r1 = h_a
            pb.mov_to_r0(2);
            pb.scale_r0(8, 0); // r0 = pair_base
            pb.b2_feed_state(); // `r0` STILL = `pair_base`!
            pb.addi(4);
            pb.ext5_from_r0();
            emit_read_and_feed_u32_digest_from_e0(pb);
        } else {
            pb.load_mem(ram::B2_NEXT_H);
            pb.mov_from_r0(3); // r3 = h_node
            pb.addi(26);
            pb.ext5_from_r0();
            pb.store_mem(ram::B2_NEXT_H);
            pb.mov_to_r0(3);
            pb.ext5_from_r0();
            pb.store_mem(std_ram::S5);
            pb.scale_r0(8, 0);
            pb.ext5_from_r0();
            emit_read_and_feed_u32_digest_from_e0(pb);
            pb.ext5_get_limb(0);
            pb.addi(1);
            pb.mov_from_r0(3);
            pb.set_reg(1, 0);
            pb.load_mem(std_ram::S3);
            pb.mov_from_r0(1);
            pb.mov_to_r0(3);
            pb.b2_feed_state();
        }
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S5);
        pb.set_reg(1, 128);
        pb.set_reg(2, 1);
        pb.set_reg(3, DOM_V7_MERKLE_COMPRESS as u64);
        pb.ext5_get_limb(0);
        pb.b2_compress_init(true); // leaves `r0 = h_node`!
        if state_first {
            pb.jmp("p4_fm_finish");
        }
    }

    pb.label("p4_fm_finish");
    // Entry: `r0 = h_node`! Store `[0, 0, par_idx, h_node, par_lvl]` at `lay.node_h[next_slot++]`, leave `r1 == 0`!
    pb.mov_from_r0(2); // r2 = h_node
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S6);
    pb.mov_from_r0(3); // r3 = par_idx
    pb.load_mem(std_ram::S1); // E = [par_lvl]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0();
    pb.mov_to_r0(3);
    pb.ext5_mul_x_add_r0();
    pb.movi(0);
    pb.ext5_mul_x_add_r0();
    pb.ext5_mul_x_add_r0();
    pb.store_mem(std_ram::S0);
    pb.load_mem(lay.t[11]);
    pb.mov_from_r0(2); // r2 = old next_slot
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(lay.t[11]); // next_slot++
    pb.load_mem(std_ram::S0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(lay.node_h);
    pb.set_reg(1, 0);
    pb.jmp("p4_fmmm_loop");
    pb.label("p4_fmmm_done");

    // Assert `active_cnt == 1`, `root_slot < next_slot`, packed `node_h[root_slot]` has `used==0, lvl==top_r, idx==0`, `== FRI_COMMITS[r]`:
    pb.load_abs(lay.t[12]);
    pb.bne_imm(1, fail_label);
    pb.read_wit_scalar();
    pb.store_r0_abs(lay.t[13]); // root_slot
    emit_assert_lt_addr(pb, lay.t[13], lay.t[11]);
    emit_load_idx(pb, lay.node_h, lay.t[13]);
    pb.store_abs(std_ram::S0);
    pb.ext5_get_limb(0);
    pb.bne_imm(0, fail_label); // used == 0
    pb.load_abs(std_ram::S0);
    pb.ext5_get_limb(2);
    pb.bne_imm(0, fail_label); // idx == 0
    pb.load_abs(std_ram::S0);
    pb.ext5_get_limb(4);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[9]);
    pb.bne(2, fail_label); // lvl == top_r
    pb.load_abs(std_ram::S0);
    pb.ext5_get_limb(3);
    pb.store_r0_abs(lay.t[14]); // root_h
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

    // Precompute `4×256` domain-point byte LUTs `dp_t[k][b]` and `dp_it[k][b]` (`k=0..4, b=0..256`)
    // directly from `TWO_ADIC_ROOTS[1..=32]` & `INV_TWO_ADIC_ROOTS[1..=32]` (~25k startup steps once):
    // `dp_t[k][b] = ∏_{j=0..7} TWO_ADIC_ROOTS[8*k + j + 1]^{bit_j(b)}`.
    pb.movi(0);
    pb.store_r0_abs(lay.t[0]); // k = 0..4
    pb.movi(lay.dp_t[0]);
    pb.store_r0_abs(lay.t[1]); // dp_t_base
    pb.movi(lay.dp_it[0]);
    pb.store_r0_abs(lay.t[2]); // dp_it_base
    pb.label("init_dp_k");
    pb.load_abs(lay.t[0]);
    pb.beq_imm(4, "init_dp_kd");
    // `dp_t[k][0] = 1`, `dp_it[k][0] = 1`:
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(1);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(0);
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(1);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(0);
    pb.movi(0);
    pb.store_r0_abs(lay.t[3]); // j = 0..8
    pb.movi(1);
    pb.store_r0_abs(lay.t[4]); // step = 1 << j
    pb.label("init_dp_j");
    pb.load_abs(lay.t[3]);
    pb.beq_imm(8, "init_dp_jd");
    // `r_idx = 8 * k + j + 1`:
    pb.load_abs(lay.t[0]);
    pb.scale_r0(8, 1);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[3]);
    pb.add_r(2);
    pb.store_r0_abs(lay.t[9]); // r_idx
    emit_load_idx(&mut pb, lay.two_adic_roots, lay.t[9]);
    pb.store_r0_abs(lay.t[5]); // root
    emit_load_idx(&mut pb, lay.inv_two_adic_roots, lay.t[9]);
    pb.store_r0_abs(lay.t[6]); // inv_root
    pb.movi(0);
    pb.store_r0_abs(lay.t[7]); // m = 0..step
    pb.label("init_dp_m");
    pb.load_abs(lay.t[4]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.beq(2, "init_dp_md");
    // `dp_t[k][m + step] = dp_t[k][m] * root`:
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[5]);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[8]);
    pb.load_abs(lay.t[1]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
    // `dp_it[k][m + step] = dp_it[k][m] * inv_root`:
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[6]);
    pb.mul_r(2);
    pb.store_r0_abs(lay.t[8]);
    pb.load_abs(lay.t[2]);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[7]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[4]);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.load_abs(lay.t[8]);
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
    pb.load_abs(lay.t[7]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[7]);
    pb.jmp("init_dp_m");
    pb.label("init_dp_md");
    pb.load_abs(lay.t[4]);
    pb.scale_r0(2, 0);
    pb.store_r0_abs(lay.t[4]);
    pb.load_abs(lay.t[3]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[3]);
    pb.jmp("init_dp_j");
    pb.label("init_dp_jd");
    pb.load_abs(lay.t[1]);
    pb.addi(256);
    pb.store_r0_abs(lay.t[1]);
    pb.load_abs(lay.t[2]);
    pb.addi(256);
    pb.store_r0_abs(lay.t[2]);
    pb.load_abs(lay.t[0]);
    pb.addi(1);
    pb.store_r0_abs(lay.t[0]);
    pb.jmp("init_dp_k");
    pb.label("init_dp_kd");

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

/// Emits 16 `u32` limbs in `(hi0, lo1, hi1, lo0)` pair order matching `emit_read_and_feed_u32_digest_from_e0`!
fn push_digest16_u32pair_order(out: &mut Vec<Val>, dig: &Digest64) {
    for p in 0..4usize {
        let w0 = dig[2 * p];
        let w1 = dig[2 * p + 1];
        out.push(Val::from_u64(w0 >> 32));        // hi0 -> r1
        out.push(Val::from_u64(w1 & 0xFFFF_FFFF)); // lo1 -> r2
        out.push(Val::from_u64(w1 >> 32));        // hi1 -> r3
        out.push(Val::from_u64(w0 & 0xFFFF_FFFF)); // lo0 -> r0
    }
}

/// Check the key-dependent storage used by the first phase of the installed
/// ROM. These tables contain every circuit, including inactive circuits.
/// A larger trace tier changes the row budget but leaves this layout intact.
/// The proof-dependent limits and execution are checked separately.
pub fn check_hop3_key_capacity(
    sys: &DecodedV7System,
    enforce_cdhz25_floor: bool,
) -> Result<(), WireError> {
    let lay = Hop3RamLayout::new(enforce_cdhz25_floor);
    check_key_tables(&sys.circuits, &lay)
}

fn check_key_tables(circuits: &[V7KeyCircuit], lay: &Hop3RamLayout) -> Result<(), WireError> {
    if circuits.is_empty() || circuits.len() > lay.max_circ as usize {
        return Err(WireError::InvalidParams(
            "Hop 3 circuit count outside ROM capacity for every tier",
        ));
    }
    let mut nodes = lay.max_nodes as usize;
    let mut constants = lay.max_consts as usize;
    let mut zeros = lay.max_zeros as usize;
    let mut lookups = lay.max_lookups as usize;
    let mut arguments = lay.max_lkp_args as usize;
    let width = lay.max_width as usize;
    let charge = |left: &mut usize, n: usize, error: &'static str| {
        *left = left.checked_sub(n).ok_or(WireError::InvalidParams(error))?;
        Ok::<(), WireError>(())
    };
    for c in circuits {
        if c.main_width == 0
            || c.main_width > width
            || c.preprocessed_width > width
            || c.lookup_groups() > width / 5
            || c.max_constraint_degree > width
            || c.quotient_degree() > width / 5
        {
            return Err(WireError::InvalidParams(
                "Hop 3 circuit width outside ROM capacity",
            ));
        }
        charge(
            &mut nodes,
            c.nodes.len(),
            "Hop 3 ROM node capacity exceeded",
        )?;
        charge(
            &mut constants,
            c.nodes
                .iter()
                .filter(|n| matches!(n, V7Node::Const(_)))
                .count(),
            "Hop 3 ROM constant capacity exceeded",
        )?;
        charge(
            &mut zeros,
            c.zeros.len(),
            "Hop 3 ROM zero capacity exceeded",
        )?;
        charge(
            &mut lookups,
            c.lookups.len(),
            "Hop 3 ROM lookup capacity exceeded",
        )?;
        for lookup in &c.lookups {
            charge(
                &mut arguments,
                lookup.args.len(),
                "Hop 3 ROM lookup argument capacity exceeded",
            )?;
        }
    }
    Ok(())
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
    check_hop3_key_capacity(sys, enforce_cdhz25_floor)?;
    if !check_v7_fixed_active_ok(sys, pb_proof) {
        return Err(WireError::InvalidEnvelope(
            "Hop 3 violates Admissible.fixedActiveOk (inactive preprocessed circuit)",
        ));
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
                        push_digest16_u32pair_order(&mut wit_s, &m.sibling_digest);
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
                        push_digest16_u32pair_order(&mut wit_s, &m.sibling_digest);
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
        if sys.vk_auth_digest_64() != self.inner_vk_digest_64 {
            return Err(WireError::InvalidEnvelope(
                "Hop 3 innerVkDigest64 (DOM_V7_VK_AUTH) mismatch",
            ));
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

/// Executes `PROG_VERIFY_BATCH_V7` in the `MicroVM` over `(sys, pb_proof)` and returns
/// `(steps, needed_macro_rows, min_tier)` where `min_tier` is the smallest [`crate::wire::Hop3Tier`]
/// (`Shard1 m=24` -> `Shards5 m=26` -> `Shards8 m=27`) whose compute macro-row capacity
/// accommodates the verified trace.
pub fn estimate_hop3_min_tier(
    sys: &DecodedV7System,
    pb_proof: &V7PinnedBatchProof,
    enforce_cdhz25_floor: bool,
) -> Result<(usize, usize, crate::wire::Hop3Tier), WireError> {
    let compiled = build_prog_verify_batch_v7(enforce_cdhz25_floor);
    let (wit_s, wit_e) = encode_hop3_witness_tapes(sys, pb_proof, enforce_cdhz25_floor)?;
    let vk_dig = sys.vk_auth_digest_64();
    let cl_dig = pb_proof.claim_digest_64();
    let mut pub_io = BTreeMap::new();
    for (base, dig) in [(0u64, &vk_dig), (4u64, &cl_dig)] {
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
    let trace = run_micro_vm(
        &compiled.prog,
        &pub_io,
        &wit_s,
        &wit_e,
        compiled.mem_size,
        (1 << 24) - 1,
    )
    .map_err(|_| WireError::Hop4ConstraintMismatch)?;
    if trace.wit_scalars_consumed != wit_s.len() || trace.wit_ext5s_consumed != wit_e.len() {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    let steps = trace.steps.len();
    let needed = crate::micro_vm::estimate_micro_vm_macro_rows(&compiled.prog, &trace);
    let xor_rows = crate::gadgets::XOR_LUT_MACRO_ROWS;
    let tier = if needed <= (1usize << (24 - 2)) - xor_rows {
        crate::wire::Hop3Tier::Shard1
    } else if needed <= (1usize << (26 - 2)) - xor_rows {
        crate::wire::Hop3Tier::Shards5
    } else if needed <= (1usize << (27 - 2)) - xor_rows {
        crate::wire::Hop3Tier::Shards8
    } else {
        return Err(WireError::InvalidParams(
            "Hop 3 trace exceeds Shards8 (m=27) compute macro-row capacity",
        ));
    };
    Ok((steps, needed, tier))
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
        sys.vk_auth_digest_64(),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hop3_key_capacity_follows_rom_tables_across_circuits() {
        use crate::v7_wire::V7Lookup;
        let small = V7KeyCircuit {
            main_width: 1,
            preprocessed_width: 0,
            preprocessed_height: 0,
            max_constraint_degree: 2,
            lookup_group_size: 8,
            lookup_prefix_len: 1,
            nodes: vec![V7Node::Const(Val::ONE)],
            zeros: vec![],
            lookups: vec![],
        };
        let prod = Hop3RamLayout::new(true);
        let test = Hop3RamLayout::new(false);
        let accepts = |cs: &[V7KeyCircuit]| check_key_tables(cs, &prod).is_ok();
        assert!(!accepts(&[]));
        assert!(accepts(&vec![small.clone(); 32]));
        assert!(!accepts(&vec![small.clone(); 33]));
        for count in [62, 68, 70] {
            assert!(!accepts(&vec![small.clone(); count]));
        }
        assert!(check_key_tables(&vec![small.clone(); 8], &test).is_ok());
        assert!(check_key_tables(&vec![small.clone(); 9], &test).is_err());

        // Hit each cumulative boundary exactly, then cross it in circuit two.
        let mut full = small.clone();
        full.main_width = 512;
        full.preprocessed_width = 512;
        full.nodes = vec![V7Node::Const(Val::ONE); 256];
        full.nodes.resize(2048, V7Node::IsFirstRow);
        full.zeros = vec![0; 512];
        full.lookups = vec![
            V7Lookup {
                multiplicity: 0,
                args: vec![0; 4]
            };
            256
        ];
        let pair = |c| accepts(&[full.clone(), c]);
        assert!(pair(full.clone()));
        let mut bad = full.clone();
        bad.nodes.push(V7Node::IsFirstRow);
        assert!(!pair(bad));
        let mut bad = full.clone();
        bad.nodes[256] = V7Node::Const(Val::ONE);
        assert!(!pair(bad));
        let mut bad = full.clone();
        bad.zeros.push(0);
        assert!(!pair(bad));
        let mut bad = full.clone();
        bad.lookups.push(V7Lookup {
            multiplicity: 0,
            args: vec![],
        });
        assert!(!pair(bad));
        let mut bad = full.clone();
        bad.lookups[0].args.push(0);
        assert!(!pair(bad));
        for width in [513, 1264] {
            let mut bad = full.clone();
            bad.main_width = width;
            assert!(!pair(bad));
        }
        let mut bad = full.clone();
        bad.preprocessed_width = 513;
        assert!(!pair(bad));
        let mut bad = full.clone();
        bad.lookup_group_size = 1;
        assert!(!pair(bad));
        for degree in [66, usize::MAX] {
            let mut bad = full.clone();
            bad.max_constraint_degree = degree;
            assert!(!pair(bad));
        }
    }

    /// Compares the `4×256` byte-LUT `sub_h3_domain_point` & `sub_h3_domain_point_fwd` inside
    /// `PROG_VERIFY_BATCH_V7` against naive `two_adic_root(h)^{bitrev(idx, h)}` across all
    /// `h ∈ 0..=32` and random/edge `idx < 2^h`, AND verifies fail-closed rejection of `h = 33`
    /// and `idx = 2^h`!
    #[test]
    fn domain_point_byte_lut_matches_naive_and_rejects_oob() {
        let lay = Hop3RamLayout::new(false);
        let build_harness = |with_inv: bool| -> Vec<MicroInstr> {
            let mut pb = ProgramBuilder::new();
            emit_stdlib_init(&mut pb);
            // Initialize `TWO_ADIC_ROOTS`, `INV_TWO_ADIC_ROOTS`, `POW2_U64`, `dp_t`, `dp_it`
            // via the exact same startup logic as `build_prog_verify_batch_v7`:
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
            pb.movi(1);
            pb.store_r0_abs(lay.t[0]);
            pb.movi(0);
            pb.store_r0_abs(lay.t[2]);
            pb.label("init_p2");
            pb.load_abs(lay.t[2]);
            pb.beq_imm(33, "init_p2_d");
            emit_store_r0_idx_from(&mut pb, lay.pow2_u64, lay.t[2], lay.t[0]);
            pb.load_abs(lay.t[0]);
            pb.scale_r0(2, 0);
            pb.store_r0_abs(lay.t[0]);
            pb.load_abs(lay.t[2]);
            pb.addi(1);
            pb.store_r0_abs(lay.t[2]);
            pb.jmp("init_p2");
            pb.label("init_p2_d");
            for (k, (&tbl_f, &tbl_i)) in lay.dp_t.iter().zip(&lay.dp_it).enumerate() {
                pb.movi(1);
                pb.store_r0_abs(tbl_f);
                pb.store_r0_abs(tbl_i);
                for bit in 0..8usize {
                    let span = 1u64 << bit;
                    let root_idx = (8 * k + bit + 1) as u64;
                    pb.load_abs(lay.two_adic_roots + root_idx);
                    pb.store_r0_abs(lay.t[0]);
                    pb.load_abs(lay.inv_two_adic_roots + root_idx);
                    pb.store_r0_abs(lay.t[1]);
                    pb.movi(0);
                    pb.store_r0_abs(lay.t[2]);
                    let l_loop = format!("init_dp_k{k}_b{bit}");
                    let l_done = format!("init_dp_k{k}_b{bit}_d");
                    pb.label(&l_loop);
                    pb.load_abs(lay.t[2]);
                    pb.beq_imm(span, &l_done);
                    emit_load_idx(&mut pb, tbl_f, lay.t[2]);
                    pb.mov_from_r0(2);
                    pb.load_abs(lay.t[0]);
                    pb.mul_r(2);
                    pb.store_r0_abs(lay.t[3]);
                    pb.load_abs(lay.t[2]);
                    pb.addi(span);
                    pb.store_r0_abs(lay.t[4]);
                    emit_store_r0_idx_from(&mut pb, tbl_f, lay.t[4], lay.t[3]);
                    emit_load_idx(&mut pb, tbl_i, lay.t[2]);
                    pb.mov_from_r0(2);
                    pb.load_abs(lay.t[1]);
                    pb.mul_r(2);
                    pb.store_r0_abs(lay.t[3]);
                    emit_store_r0_idx_from(&mut pb, tbl_i, lay.t[4], lay.t[3]);
                    pb.load_abs(lay.t[2]);
                    pb.addi(1);
                    pb.store_r0_abs(lay.t[2]);
                    pb.jmp(&l_loop);
                    pb.label(&l_done);
                }
            }
            // Read `(bits, idx, exp_fwd[, exp_inv])` from witness and check:
            pb.read_wit_scalar();
            pb.store_r0_abs(ram::ARG0);
            pb.read_wit_scalar();
            pb.store_r0_abs(ram::ARG1);
            if with_inv {
                pb.jal("sub_h3_domain_point");
            } else {
                pb.jal("sub_h3_domain_point_fwd");
            }
            pb.load_abs(ram::RET0);
            pb.mov_from_r0(2);
            pb.read_wit_scalar();
            pb.bne(2, "fail");
            if with_inv {
                pb.load_abs(ram::RET1);
                pb.mov_from_r0(2);
                pb.read_wit_scalar();
                pb.bne(2, "fail");
            }
            pb.movi(1);
            pb.halt_accept();
            emit_h3_subroutines(&mut pb, &lay, "fail");
            emit_stdlib_subroutines_for_hop3(&mut pb, "fail");
            pb.emit_fail_trap("fail");
            pb.finish()
        };

        let prog_both = build_harness(true);
        let prog_fwd = build_harness(false);
        let pub_io = BTreeMap::new();
        let naive_dp = |h: usize, idx: u64| -> (Val, Val) {
            let rev = if h == 0 {
                0u64
            } else {
                (idx as u32).reverse_bits() as u64 >> (32 - h)
            };
            let g = two_adic_root(h);
            let fwd = g.exp_u64(rev);
            (fwd, fwd.inverse())
        };

        // Deterministic PRNG covering ALL h in 0..=32 + edge values (0, 1, 2^h - 1) + random samples:
        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for h in 0..=32usize {
            let max_idx = if h == 32 { u32::MAX as u64 } else { (1u64 << h) - 1 };
            let mut cases = vec![0u64, max_idx];
            if max_idx >= 1 {
                cases.push(1);
            }
            for _ in 0..4 {
                cases.push(next_u64() & max_idx);
            }
            for idx in cases {
                let (exp_fwd, exp_inv) = naive_dp(h, idx);
                run_micro_vm(
                    &prog_both,
                    &pub_io,
                    &[Val::from_u64(h as u64), Val::from_u64(idx), exp_fwd, exp_inv],
                    &[],
                    lay.mem_size,
                    200_000,
                )
                .unwrap_or_else(|e| panic!("sub_h3_domain_point(h={h}, idx={idx}) failed: {e}"));
                run_micro_vm(
                    &prog_fwd,
                    &pub_io,
                    &[Val::from_u64(h as u64), Val::from_u64(idx), exp_fwd],
                    &[],
                    lay.mem_size,
                    200_000,
                )
                .unwrap_or_else(|e| panic!("sub_h3_domain_point_fwd(h={h}, idx={idx}) failed: {e}"));
            }
        }

        // Fail-closed OOB checks: `h = 33`, `idx = 2^h` (for h = 0, 1, 17, 31), and `idx = 2^32` (for h = 32):
        let oob_cases = [
            (33u64, 0u64),
            (0u64, 1u64),
            (1u64, 2u64),
            (17u64, 1u64 << 17),
            (31u64, 1u64 << 31),
            (32u64, 1u64 << 32),
        ];
        for (h, idx) in oob_cases {
            assert!(
                run_micro_vm(
                    &prog_both,
                    &pub_io,
                    &[Val::from_u64(h), Val::from_u64(idx), Val::ONE, Val::ONE],
                    &[],
                    lay.mem_size,
                    200_000,
                )
                .is_err(),
                "sub_h3_domain_point MUST reject OOB (h={h}, idx={idx})"
            );
            assert!(
                run_micro_vm(
                    &prog_fwd,
                    &pub_io,
                    &[Val::from_u64(h), Val::from_u64(idx), Val::ONE],
                    &[],
                    lay.mem_size,
                    200_000,
                )
                .is_err(),
                "sub_h3_domain_point_fwd MUST reject OOB (h={h}, idx={idx})"
            );
        }
    }
}
