//! `Hop 4`: Unforgeable `CoreChipAir` v2 Micro-VM `verifyBoundHop3Transparent` AIR
//! (`PROG_VERIFY_WHIR`, `F9 05` ZK / `F9 04` transparent, `< 500 KiB` = `< 512,000 B`)
//! (`whir-d2-interface-spec.md` §4–§5 & §7).
//!
//! Executes **100% of `Hop 3` verification inside the `progRomDigest64`-authenticated
//! `MicroVM`** with **ZERO skipped rounds, ZERO skipped queries, ZERO host challenge
//! injection, and ZERO `d_pub` statement bypass**:
//! 1. Reads `(innerVkDigest64, claimDigest64, hop3VkDigest64)` via `OP_READ_PUB_IO(0..11)`.
//! 2. Recomputes `hop3VkDigest64 = WHIR_TX_INIT(b"ix/whir/hop3vk/v2\0" || seed_hdr || innerVk)`
//!    in `Blake2b512Chip` and asserts all 16 `u32` limbs match `PUB_IO(8..11)`.
//! 3. Executes 100% of `Hop 3`'s transparent `air_section`:
//!    - `air_init_seed`, `root0`, `(alpha_lu, beta_bus)`, signed `hop3_pub_rat` (all 19 boundary
//!      tuples pinned to `Hop 3`'s `progRomDigest64`!),
//!    - ALL `4`-ary GKR Rational LogUp layers (`eq * gate_4ary == claim`),
//!    - ALL `m_3 - 2` degree-5 outer AIR sumcheck rounds + **exact in-circuit `CoreChipAir` v2
//!      evaluation (`vm_core_air_eval`)** asserting `eq_tau * air_v + eq_rlu * (lam_n*lu_n + lam_d*lu_d) == claim`,
//!    - ALL `m_3` degree-2 shift-batching sumcheck rounds (`w_a*sum_a + w_b*sum_b + w_c*sum_c == claim_sh`).
//! 4. Executes 100% of `verifyTransparentMulti` on `Hop 3`'s WHIR body:
//!    - `whir_init_seed`, `root0 == hop3_root0`, `batch_gamma`, `ood0`, `comb_rand`,
//!    - EVERY round `r = 0..num_rounds`: `k`-round sumcheck, `next_root`+OOD or `residual`,
//!      `WHIR_POW` grinding check (`SPLIT_U64(BIT)`), `queries[r]` index sampling,
//!      **unforgeable single-root pruned Merkle DAG** (`WHIR_LEAF` + `WHIR_NODE`, `active_count == 1`),
//!      round-0 `γ`-combination, `k`-round odd-char coset fold, `shift_rand` gluing / Horner check,
//!    - Tail `fln`-round sumcheck, `total_w * mle_eval(residual, tail_alphas) == claim` -> `HALT_ACCEPT(r0 = 1)`!

use std::collections::BTreeMap;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_util::reverse_bits_len;

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_GENERATOR, Val, digest64_to_bytes, ext5_from_base,
    ext5_from_le_bytes, two_adic_root, val_from_le_bytes,
};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, DOM_WHIR_ABSORB, DOM_WHIR_LEAF,
    DOM_WHIR_NODE, DOM_WHIR_OOD, DOM_WHIR_POW, DOM_WHIR_SQUEEZE, DOM_WHIR_SUMCHECK,
    DOM_WHIR_TX_INIT, INV_2_U64, LOGUP_LEAVES_PER_MACRO, SignedBusTuple, TAG_PUB_IO, bus_fp,
    digest64_to_pub_io_tuples, eval_core_16_logup_leaves_base, eval_core_air_constraints,
    eval_core_logup_leaves_folded, micro_vm_boundary_tuples,
};
use crate::hop3_v7_aggr_air::{
    HOP3_PUB_IO_DOMAIN, HOP3_VK_DIGEST_DOMAIN, Hop3RomSpec, compute_hop3_vk_digest64,
};
use crate::hop4_air::{
    Hop4ProofStats, gkr_layer_schedule, prove_air_transparent, prove_air_zk_seeded,
    unpack_hop4_envelope, verify_air_transparent, verify_air_zk,
};
use crate::merkle::verify_pruned_opening_traced;
use crate::micro_vm::{
    MicroInstr, ProgramBuilder, SPLIT_MODE_BIT, compile_micro_vm_trace_to_air,
    compute_prog_rom_digest64, ram, run_micro_vm,
};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::vm_core_air_eval::{CoreAirEvalLayout, emit_core_air_and_logup_eval};
use crate::vm_stdlib::{emit_stdlib_init, emit_stdlib_subroutines_for_hop4};
use crate::whir::{WhirParams, coset_base_point};
use crate::wire::{
    HEADER_TRANSPARENT, HEADER_ZK, Hop3Tier, ProofReader, WHIR_ENVELOPE_HEADER_LEN,
    WHIR_MAX_ENVELOPE_BYTES, WhirEnvelopeHeaderV2, WhirEnvelopePreset, WireError,
};

/// Domain-separation prefix for `Hop 4` `pub_io_bytes` (`16 B`).
pub const HOP4_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop4/v2\0";

/// Compiled `PROG_VERIFY_WHIR` artifact for a fixed `(hop3_params, hop3_rom_spec)` pair.
#[derive(Clone, Debug)]
pub struct CompiledHop4Program {
    pub prog: Vec<MicroInstr>,
    pub prog_rom_digest_64: Digest64,
    pub mem_size: usize,
    pub labels: BTreeMap<String, usize>,
}

impl CompiledHop4Program {
    pub fn nearest_label(&self, pc: usize) -> Option<(String, usize)> {
        self.labels
            .iter()
            .filter(|&(_, &lpc)| lpc <= pc)
            .max_by_key(|&(_, &lpc)| lpc)
            .map(|(k, &lpc)| (k.clone(), pc - lpc))
    }
}

/* ============================================================================
 * Fixed Application RAM Map for `PROG_VERIFY_WHIR` (`>= std_ram::APP_BASE = 224`)
 * ============================================================================ */

mod h4_ram {
    use crate::vm_stdlib::std_ram;

    pub(super) const BASE: u64 = std_ram::APP_BASE; // 224
    pub(super) const PUB_INNER_VK: u64 = BASE; // 16 scalar u32 limbs
    pub(super) const PUB_CLAIM_DIG: u64 = PUB_INNER_VK + 16; // 16 scalar u32 limbs
    pub(super) const PUB_HOP3_VK: u64 = PUB_CLAIM_DIG + 16; // 16 scalar u32 limbs
    pub(super) const HOP3_ROOT0_LIMBS: u64 = PUB_HOP3_VK + 16; // 16 scalar u32 limbs
    pub(super) const CUR_ROOT_LIMBS: u64 = HOP3_ROOT0_LIMBS + 16; // 16 scalar u32 limbs
    pub(super) const NEXT_ROOT_LIMBS: u64 = CUR_ROOT_LIMBS + 16; // 16 scalar u32 limbs
    pub(super) const SIB_LIMBS: u64 = NEXT_ROOT_LIMBS + 16; // 16 scalar u32 limbs

    // GKR & AIR sumcheck state:
    pub(super) const GKR_R_CUR: u64 = SIB_LIMBS + 16; // 32 Ext5
    pub(super) const GKR_U_L: u64 = GKR_R_CUR + 32; // 32 Ext5
    pub(super) const GKR_CH_N: u64 = GKR_U_L + 32; // 4 Ext5
    pub(super) const GKR_CH_D: u64 = GKR_CH_N + 4; // 4 Ext5
    pub(super) const TAU_HI: u64 = GKR_CH_D + 4; // 32 Ext5
    pub(super) const R_HI_LU: u64 = TAU_HI + 32; // 32 Ext5
    pub(super) const Z_WHIR: u64 = R_HI_LU + 32; // 32 Ext5
    pub(super) const TARGETS: u64 = Z_WHIR + 32; // 20 Ext5
    pub(super) const GAMMA_POWS: u64 = TARGETS + 20; // 20 Ext5
    pub(super) const ALL_ALPHAS: u64 = GAMMA_POWS + 20; // 32 Ext5
    pub(super) const ROUND_ALPHAS: u64 = ALL_ALPHAS + 32; // 8 Ext5
    pub(super) const OOD_PTS: u64 = ROUND_ALPHAS + 8; // 8 Ext5
    pub(super) const OOD_VALS: u64 = OOD_PTS + 8; // 8 Ext5

    // Scalar/Ext5 working registers for `Hop 4`:
    pub(super) const V_NUM: u64 = OOD_VALS + 8;
    pub(super) const V_DEN: u64 = V_NUM + 1;
    pub(super) const CLAIM: u64 = V_DEN + 1;
    pub(super) const LAM: u64 = CLAIM + 1;
    pub(super) const LAM_NUM: u64 = LAM + 1;
    pub(super) const LAM_DEN: u64 = LAM_NUM + 1;
    pub(super) const PUB_RAT: u64 = LAM_DEN + 1;
    pub(super) const Z_0: u64 = PUB_RAT + 1;
    pub(super) const Z_1: u64 = Z_0 + 1;
    pub(super) const MU_A: u64 = Z_1 + 1;
    pub(super) const MU_B: u64 = MU_A + 1;
    pub(super) const MU_C: u64 = MU_B + 1;
    pub(super) const MU_D: u64 = MU_C + 1;
    pub(super) const GAMMA_SH: u64 = MU_D + 1;
    pub(super) const BATCH_GAMMA: u64 = GAMMA_SH + 1;
    pub(super) const COMB_RAND: u64 = BATCH_GAMMA + 1;
    pub(super) const CR_POW: u64 = COMB_RAND + 1;
    pub(super) const GLUED_CNT: u64 = CR_POW + 1;
    pub(super) const ALL_ALPHAS_LEN: u64 = GLUED_CNT + 1;
    pub(super) const H4_T0: u64 = ALL_ALPHAS_LEN + 1;
    pub(super) const H4_T1: u64 = H4_T0 + 1;
    pub(super) const H4_T2: u64 = H4_T1 + 1;
    pub(super) const H4_T3: u64 = H4_T2 + 1;
    pub(super) const H4_T4: u64 = H4_T3 + 1;
    pub(super) const H4_T5: u64 = H4_T4 + 1;
    pub(super) const H4_T6: u64 = H4_T5 + 1;
    pub(super) const H4_T7: u64 = H4_T6 + 1;
    pub(super) const H4_I0: u64 = H4_T7 + 1;
    pub(super) const H4_I1: u64 = H4_I0 + 1;
    pub(super) const H4_I2: u64 = H4_I1 + 1;
    pub(super) const H4_I3: u64 = H4_I2 + 1;
    // Dedicated subroutine-private scratch (never collides with caller `H4_I0..I3` / `H4_T0..T7`!):
    pub(super) const SUB_I0: u64 = H4_I3 + 1;
    pub(super) const SUB_I1: u64 = SUB_I0 + 1;
    pub(super) const SUB_I2: u64 = SUB_I1 + 1;
    pub(super) const SUB_T0: u64 = SUB_I2 + 1;
    pub(super) const SUB_T1: u64 = SUB_T0 + 1;
    // Compact rolled-loop schedule tables for GKR layers & WHIR rounds (saves ~16K ROM instrs!):
    pub(super) const GKR_CUR: u64 = SUB_T1 + 1;
    pub(super) const GKR_CUR_L: u64 = GKR_CUR + 1;
    pub(super) const GKR_CUR_STEP: u64 = GKR_CUR_L + 1;
    pub(super) const GKR_L_TBL: u64 = GKR_CUR_STEP + 1; // 16 entries
    pub(super) const GKR_STEP_TBL: u64 = GKR_L_TBL + 16; // 16 entries
    pub(super) const R_CUR: u64 = GKR_STEP_TBL + 16;
    pub(super) const R_CUR_Q: u64 = R_CUR + 1;
    pub(super) const R_CUR_LL: u64 = R_CUR_Q + 1;
    pub(super) const R_CUR_OM: u64 = R_CUR_LL + 1;
    pub(super) const R_CUR_FS: u64 = R_CUR_OM + 1;
    pub(super) const R_CUR_LEAF_LEN: u64 = R_CUR_FS + 1;
    pub(super) const R_Q: u64 = R_CUR_LEAF_LEN + 1; // 8 entries
    pub(super) const R_LOG_LEAVES: u64 = R_Q + 8; // 8 entries
    pub(super) const R_OMEGA_D: u64 = R_LOG_LEAVES + 8; // 8 entries
    pub(super) const R_FOLD_START: u64 = R_OMEGA_D + 8; // 8 entries

    // Glued claims (`<= 384`, covers `Hop 3 m=27` `q_sum <= 350`):
    pub(super) const MAX_GLUED: u64 = 384;
    pub(super) const GLUED_COEFF: u64 = R_FOLD_START + 8;
    pub(super) const GLUED_Y: u64 = GLUED_COEFF + MAX_GLUED;
    pub(super) const GLUED_START: u64 = GLUED_Y + MAX_GLUED;

    // WHIR round buffers (`q_r <= 160`, `2^fln <= 512`, `leaf_vals <= 160`):
    pub(super) const MAX_QUERIES: u64 = 160;
    pub(super) const MAX_RESIDUAL: u64 = 512;
    pub(super) const RESIDUAL: u64 = GLUED_START + MAX_GLUED;
    pub(super) const QUERIES: u64 = RESIDUAL + MAX_RESIDUAL;
    pub(super) const LEAF_VALS: u64 = QUERIES + MAX_QUERIES; // 160 scalar Vals
    pub(super) const COSET_BUF: u64 = LEAF_VALS + 160; // 16 Ext5
    pub(super) const ROUND_YS: u64 = COSET_BUF + 16; // 160 Ext5
    pub(super) const ROUND_FVS: u64 = ROUND_YS + MAX_QUERIES; // 160 Ext5

    // Single-root Pruned Merkle DAG table (`<= 1,536` nodes covers `Hop 3 m=27`!):
    pub(super) const MAX_MERKLE_NODES: u64 = 1536;
    pub(super) const NODE_H: u64 = ROUND_FVS + MAX_QUERIES;
    pub(super) const NODE_LVL: u64 = NODE_H + MAX_MERKLE_NODES;
    pub(super) const NODE_IDX: u64 = NODE_LVL + MAX_MERKLE_NODES;
    pub(super) const NODE_USED: u64 = NODE_IDX + MAX_MERKLE_NODES;
    pub(super) const LEAF_FV_BY_SLOT: u64 = NODE_USED + MAX_MERKLE_NODES; // first MAX_QUERIES slots
    pub(super) const LEAF_Y_BY_SLOT: u64 = LEAF_FV_BY_SLOT + MAX_QUERIES;

    // `CoreChipAir` v2 symbolic evaluation workspace (placed cleanly after Merkle tables):
    pub(super) const CORE_EVAL_BASE: u64 = LEAF_Y_BY_SLOT + MAX_QUERIES + 16;
}

/// Helper: emits `r0 = MEM[base + MEM[idx_addr]]` (and `E = MEM[base + MEM[idx_addr]]`).
fn emit_load_indexed(pb: &mut ProgramBuilder, base: u64, idx_addr: u64) {
    pb.load_abs(idx_addr);
    pb.addi(base);
    pb.mov_from_r0(1);
    pb.load_mem(0);
}

/// Helper: stores `MEM[val_addr]` into `MEM[base + MEM[idx_addr]]`.
fn emit_store_indexed_from(pb: &mut ProgramBuilder, base: u64, idx_addr: u64, val_addr: u64) {
    pb.load_abs(idx_addr);
    pb.addi(base);
    pb.mov_from_r0(2);
    pb.load_abs(val_addr);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
}

/// Helper: emits `sub_b2_push_byte` for a static slice of bytes (aligned/unaligned safe!).
fn emit_b2_push_const_bytes(pb: &mut ProgramBuilder, bytes: &[u8]) {
    let mut i = 0usize;
    while i + 8 <= bytes.len() {
        let lo = u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()) as u64;
        let hi = u32::from_le_bytes(bytes[i + 4..i + 8].try_into().unwrap()) as u64;
        pb.movi(hi);
        pb.ext5_from_r0();
        pb.movi(lo);
        pb.ext5_mul_x_add_r0();
        pb.store_abs(ram::ARG0);
        pb.jal("sub_b2_push_u32_word");
        i += 8;
    }
    for &b in &bytes[i..] {
        pb.movi(b as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_byte");
    }
}

/// Helper: emits `PUB_RAT += mult / (alpha_lu - (tag + Σ beta^{i+1} * args[i]))` where `args` are
/// either static constants (`Ok(val)`) or RAM scalar addresses (`Err(addr)`).
fn emit_acc_pub_rat_term(
    pb: &mut ProgramBuilder,
    eval_layout: &CoreAirEvalLayout,
    mult: i64,
    tag: u64,
    args: &[Result<u64, u64>],
) {
    let alpha_addr = eval_layout.eval_base + eval_layout.off_alpha_lu;
    let beta_addr = eval_layout.eval_base + eval_layout.off_beta_bus;
    // `fp = tag`, `bp = beta_bus`:
    pb.movi(tag);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::H4_T0); // fp
    pb.load_abs(beta_addr);
    pb.store_abs(h4_ram::H4_T1); // bp
    for (i, arg) in args.iter().enumerate() {
        match *arg {
            Ok(0) => {} // `bp * 0 == 0`
            Ok(v) => {
                pb.load_abs(h4_ram::H4_T1);
                pb.movi(v);
                pb.ext5_mul_r0();
                pb.ext5_add_abs(h4_ram::H4_T0);
                pb.store_abs(h4_ram::H4_T0);
            }
            Err(addr) => {
                pb.load_abs(addr);
                pb.mov_from_r0(2);
                pb.load_abs(h4_ram::H4_T1);
                pb.mov_to_r0(2);
                pb.ext5_mul_r0();
                pb.ext5_add_abs(h4_ram::H4_T0);
                pb.store_abs(h4_ram::H4_T0);
            }
        }
        if i + 1 < args.len() {
            pb.load_abs(h4_ram::H4_T1);
            pb.ext5_mul_abs(beta_addr);
            pb.store_abs(h4_ram::H4_T1);
        }
    }
    // `den = alpha_lu - fp`, invert via `sub_ext5_inv` -> `RET0`:
    pb.load_abs(alpha_addr);
    pb.ext5_sub_abs(h4_ram::H4_T0);
    pb.jal("sub_ext5_inv");
    // `PUB_RAT += mult * RET0`:
    pb.load_abs(ram::RET0);
    if mult == 1 {
        pb.ext5_add_abs(h4_ram::PUB_RAT);
    } else if mult == -1 {
        pb.store_abs(h4_ram::H4_T0);
        pb.load_abs(h4_ram::PUB_RAT);
        pb.ext5_sub_abs(h4_ram::H4_T0);
    } else {
        let mv = if mult >= 0 {
            Val::from_u64(mult as u64)
        } else {
            -Val::from_u64(mult.unsigned_abs())
        };
        pb.movi_val(mv);
        pb.ext5_mul_r0();
        pb.ext5_add_abs(h4_ram::PUB_RAT);
    }
    pb.store_abs(h4_ram::PUB_RAT);
}

/// Reads 16 witness `u32` sibling limbs directly into 4 `OP_B2_FEED_U32_PAIR` calls starting at
/// `MEM[pair_base_addr] + base_off` (`d_pack` enforces `< 2^32` on every limb — zero `SPLIT_U64`,
/// 62 instructions total for all 64 sibling bytes!).
fn emit_feed_wit_digest16_pairs(pb: &mut ProgramBuilder, pair_base_addr: u64, base_off: u64) {
    for p in 0..4u64 {
        if p == 0 {
            pb.load_abs(pair_base_addr);
            if base_off > 0 {
                pb.addi(base_off);
            }
        } else {
            pb.ext5_get_limb(0); // previous `pair_id` is still in `E[0]`!
            pb.addi(1);
        }
        pb.mov_from_r0(3); // r3 = pair_id
        pb.read_wit_scalar(); // r0 = lo0
        pb.ext5_from_r0(); // E = [lo0]
        pb.mov_to_r0(3); // r0 = pair_id
        pb.ext5_mul_x_add_r0(); // E = [pair_id, lo0]
        pb.read_wit_scalar(); // r0 = hi0
        pb.mov_from_r0(1); // r1 = hi0
        pb.read_wit_scalar(); // r0 = lo1
        pb.mov_from_r0(2); // r2 = lo1
        pb.read_wit_scalar(); // r0 = hi1
        pb.mov_from_r0(3); // r3 = hi1
        pb.ext5_get_limb(1); // r0 = lo0 (E[0]=pair_id, r1=hi0, r2=lo1, r3=hi1!)
        pb.b2_feed_u32_pair();
    }
}

/// Emits helper subroutine `sub_read_digest16`: reads 16 `u32` limbs from witness scalar tape
/// (range-checked `< 2^32` via `SPLIT_U64(U32)`) into `MEM[ARG0 .. ARG0 + 16]`.
fn emit_h4_subroutines(pb: &mut ProgramBuilder, fail_label: &str) {
    // `sub_read_digest16`: `ARG0 = dst_base` (uses private `SUB_I0, SUB_I1`, never clobbers `H4_I*`).
    pb.label("sub_read_digest16");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.movi(16);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.label("h4_rd16_loop");
    pb.load_abs(h4_ram::SUB_I1);
    pb.beq_imm(0, "h4_rd16_done");
    pb.subi(1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.read_wit_scalar();
    pb.split_u64(crate::micro_vm::SPLIT_MODE_U32); // assert hi32 == 0!
    pb.mov_from_r0(2); // r2 = lo32
    pb.set_reg(3, 0);
    pb.mov_to_r0(1);
    pb.bne(3, fail_label);
    pb.load_abs(h4_ram::SUB_I0);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(0);
    pb.load_abs(h4_ram::SUB_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.jmp("h4_rd16_loop");
    pb.label("h4_rd16_done");
    pb.emit_pop_ra_and_ret();

    // `sub_copy_digest16`: copies 16 cells from `ARG0` to `ARG1`.
    pb.label("sub_copy_digest16");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.movi(16);
    pb.store_r0_abs(h4_ram::SUB_I2);
    pb.label("h4_cp16_loop");
    pb.load_abs(h4_ram::SUB_I2);
    pb.beq_imm(0, "h4_cp16_done");
    pb.subi(1);
    pb.store_r0_abs(h4_ram::SUB_I2);
    pb.load_abs(h4_ram::SUB_I0);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(h4_ram::SUB_T0);
    pb.load_abs(h4_ram::SUB_I1);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::SUB_T0);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
    pb.load_abs(h4_ram::SUB_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.load_abs(h4_ram::SUB_I1);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.jmp("h4_cp16_loop");
    pb.label("h4_cp16_done");
    pb.emit_pop_ra_and_ret();

    // `sub_assert_digest16_eq`: asserts 16 limbs at `ARG0` == 16 limbs at `ARG1`.
    pb.label("sub_assert_digest16_eq");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.movi(16);
    pb.store_r0_abs(h4_ram::SUB_I2);
    pb.label("h4_eq16_loop");
    pb.load_abs(h4_ram::SUB_I2);
    pb.beq_imm(0, "h4_eq16_done");
    pb.subi(1);
    pb.store_r0_abs(h4_ram::SUB_I2);
    pb.load_abs(h4_ram::SUB_I0);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::SUB_I1);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.bne(2, fail_label);
    pb.load_abs(h4_ram::SUB_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.load_abs(h4_ram::SUB_I1);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.jmp("h4_eq16_loop");
    pb.label("h4_eq16_done");
    pb.emit_pop_ra_and_ret();

    // `sub_bitrev`: reverses low `ARG1` bits of `ARG0` -> `RET0` (uses private `SUB_I0, SUB_I1`!).
    pb.label("sub_bitrev");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(h4_ram::SUB_I0); // x
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(h4_ram::SUB_I1); // rem
    pb.movi(0);
    pb.store_r0_abs(ram::RET0); // acc
    pb.label("h4_brev_loop");
    pb.load_abs(h4_ram::SUB_I1);
    pb.beq_imm(0, "h4_brev_done");
    pb.subi(1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.load_abs(h4_ram::SUB_I0);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = x >> 1
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.store_r0_abs(h4_ram::SUB_I0);
    pb.load_abs(ram::RET0);
    pb.scale_r0(2, 0);
    pb.add_r(2);
    pb.store_r0_abs(ram::RET0);
    pb.jmp("h4_brev_loop");
    pb.label("h4_brev_done");
    pb.emit_pop_ra_and_ret();

    // `sub_horner`: evaluates `horner(MEM[ARG0 .. ARG0 + ARG1], MEM[ARG2])` -> `RET0`.
    pb.label("sub_horner");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(h4_ram::SUB_I0); // base
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(h4_ram::SUB_I1); // idx = len (counts down)
    pb.load_abs(ram::ARG2);
    pb.store_abs(h4_ram::SUB_T0); // x
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(ram::RET0); // acc = 0
    pb.label("h4_horn_loop");
    pb.load_abs(h4_ram::SUB_I1);
    pb.beq_imm(0, "h4_horn_done");
    pb.subi(1);
    pb.store_r0_abs(h4_ram::SUB_I1);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::SUB_I0);
    pb.add_r(2);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(h4_ram::SUB_T1); // coeff
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(h4_ram::SUB_T0);
    pb.ext5_add_abs(h4_ram::SUB_T1);
    pb.store_abs(ram::RET0);
    pb.jmp("h4_horn_loop");
    pb.label("h4_horn_done");
    pb.emit_pop_ra_and_ret();

    // `sub_verify_pruned_merkle_dag`: verifies `n_merges` bottom-up merges on `NODE_STORE`
    // starting from `n_unique` level-0 leaves (`NODE_H/LVL/IDX/USED[0..n_unique)`), enforcing
    // single-root forest closure (`active_count == 1`, `NODE_USED[root] == 0`,
    // `NODE_LVL[root] == log_leaves`, `NODE_IDX[root] == 0`, `B2_OUT(NODE_H[root]) == CUR_ROOT_LIMBS`)!
    // Inputs: `ARG0 = n_unique`, `ARG1 = log_leaves`.
    pb.label("sub_verify_pruned_merkle_dag");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(h4_ram::H4_I0); // cur_nodes = n_unique
    pb.store_r0_abs(h4_ram::H4_I1); // active_count = n_unique
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(h4_ram::H4_I2); // log_leaves

    // Read `n_merges` from witness scalar tape:
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_I3); // rem_merges
    pb.label("h4_mdag_loop");
    pb.load_abs(h4_ram::H4_I3);
    pb.beq_imm(0, "h4_mdag_root");
    pb.subi(1);
    pb.store_r0_abs(h4_ram::H4_I3);

    // Ensure `cur_nodes < MAX_MERKLE_NODES`:
    pb.load_abs(h4_ram::H4_I0);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::MAX_MERKLE_NODES);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");

    // Read `kind` (`0` = both computed, `1` = left computed + right sib, `2` = left sib + right computed):
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_T0);
    pb.beq_imm(0, "h4_mdag_k0");
    pb.beq_imm(1, "h4_mdag_k1");
    pb.beq_imm(2, "h4_mdag_k2");
    pb.jmp(fail_label);

    // --- `kind == 0`: both children computed `sa, sb < cur_nodes` ---
    pb.label("h4_mdag_k0");
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_T1); // sa
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::H4_I0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_T2); // sb
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::H4_I0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");

    // Assert `NODE_USED[sa] == 0` and mark `1`; same for `sb`:
    emit_load_indexed(pb, h4_ram::NODE_USED, h4_ram::H4_T1);
    pb.bne_imm(0, fail_label);
    emit_store_indexed_from(pb, h4_ram::NODE_USED, h4_ram::H4_T1, ram::CONST_ONE);
    emit_load_indexed(pb, h4_ram::NODE_USED, h4_ram::H4_T2);
    pb.bne_imm(0, fail_label);
    emit_store_indexed_from(pb, h4_ram::NODE_USED, h4_ram::H4_T2, ram::CONST_ONE);

    // Assert `NODE_LVL[sa] == NODE_LVL[sb]`, save `lvl + 1` in `H4_T3`:
    emit_load_indexed(pb, h4_ram::NODE_LVL, h4_ram::H4_T1);
    pb.store_r0_abs(h4_ram::H4_T3);
    emit_load_indexed(pb, h4_ram::NODE_LVL, h4_ram::H4_T2);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_T3);
    pb.bne(2, fail_label);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_T3);

    // Assert `idx_l` even (`bit == 0`), `par_idx = idx_l >> 1`, and `idx_r == idx_l + 1`:
    emit_load_indexed(pb, h4_ram::NODE_IDX, h4_ram::H4_T1);
    pb.store_r0_abs(h4_ram::H4_T4); // idx_l
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = par_idx
    pb.bne_imm(0, fail_label);
    pb.mov_to_r0(1);
    pb.store_r0_abs(h4_ram::H4_T5); // par_idx
    emit_load_indexed(pb, h4_ram::NODE_IDX, h4_ram::H4_T2);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_T4);
    pb.addi(1);
    pb.bne(2, fail_label);

    // Compute `h_par = B2_MERKLE_NODE(NODE_H[sa], NODE_H[sb], is_v7=false)`:
    emit_load_indexed(pb, h4_ram::NODE_H, h4_ram::H4_T1);
    pb.store_r0_abs(h4_ram::H4_T6);
    emit_load_indexed(pb, h4_ram::NODE_H, h4_ram::H4_T2);
    pb.store_r0_abs(h4_ram::H4_T7);
    pb.emit_b2_merkle_node_clean(h4_ram::H4_T6, h4_ram::H4_T7, h4_ram::H4_T4, false);
    // `active_count -= 1`:
    pb.load_abs(h4_ram::H4_I1);
    pb.subi(1);
    pb.store_r0_abs(h4_ram::H4_I1);
    pb.jmp("h4_mdag_push_parent");

    // --- `kind == 1`: left computed `sa`, right witness sibling ---
    pb.label("h4_mdag_k1");
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_T1);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::H4_I0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
    emit_load_indexed(pb, h4_ram::NODE_USED, h4_ram::H4_T1);
    pb.bne_imm(0, fail_label);
    emit_store_indexed_from(pb, h4_ram::NODE_USED, h4_ram::H4_T1, ram::CONST_ONE);
    emit_load_indexed(pb, h4_ram::NODE_LVL, h4_ram::H4_T1);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_T3);
    emit_load_indexed(pb, h4_ram::NODE_IDX, h4_ram::H4_T1);
    pb.split_u64(SPLIT_MODE_BIT); // must be even (`r0 == 0`)
    pb.bne_imm(0, fail_label);
    pb.mov_to_r0(1);
    pb.store_r0_abs(h4_ram::H4_T5); // par_idx
    // Direct 1-block `DOM_WHIR_NODE(NODE_H[sa], sib_64B)` via `OP_B2_FEED_STATE` + 4× `OP_B2_FEED_U32_PAIR`!
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(h4_ram::H4_T4); // h_par
    pb.scale_r0(8, 0);
    pb.store_r0_abs(h4_ram::H4_T6); // pair_base = 8 * h_par
    emit_load_indexed(pb, h4_ram::NODE_H, h4_ram::H4_T1);
    pb.store_r0_abs(h4_ram::H4_T7); // h_left
    pb.emit_b2_feed_state_clean(h4_ram::H4_T6, 0, h4_ram::H4_T7);
    emit_feed_wit_digest16_pairs(pb, h4_ram::H4_T6, 4);
    pb.emit_b2_compress_init_clean(
        h4_ram::H4_T4,
        Ok(128),
        true,
        true,
        Ok(DOM_WHIR_NODE as u64),
    );
    pb.jmp("h4_mdag_push_parent");

    // --- `kind == 2`: left witness sibling, right computed `sa` ---
    pb.label("h4_mdag_k2");
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_T1);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::H4_I0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
    emit_load_indexed(pb, h4_ram::NODE_USED, h4_ram::H4_T1);
    pb.bne_imm(0, fail_label);
    emit_store_indexed_from(pb, h4_ram::NODE_USED, h4_ram::H4_T1, ram::CONST_ONE);
    emit_load_indexed(pb, h4_ram::NODE_LVL, h4_ram::H4_T1);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_T3);
    emit_load_indexed(pb, h4_ram::NODE_IDX, h4_ram::H4_T1);
    pb.split_u64(SPLIT_MODE_BIT); // must be odd (`r0 == 1`)
    pb.bne_imm(1, fail_label);
    pb.mov_to_r0(1);
    pb.store_r0_abs(h4_ram::H4_T5); // par_idx
    // Direct 1-block `DOM_WHIR_NODE(sib_64B, NODE_H[sa])` via 4× `OP_B2_FEED_U32_PAIR` + `OP_B2_FEED_STATE`!
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(h4_ram::H4_T4); // h_par
    pb.scale_r0(8, 0);
    pb.store_r0_abs(h4_ram::H4_T6); // pair_base = 8 * h_par
    emit_feed_wit_digest16_pairs(pb, h4_ram::H4_T6, 0);
    emit_load_indexed(pb, h4_ram::NODE_H, h4_ram::H4_T1);
    pb.store_r0_abs(h4_ram::H4_T7); // h_right
    pb.emit_b2_feed_state_clean(h4_ram::H4_T6, 4, h4_ram::H4_T7);
    pb.emit_b2_compress_init_clean(
        h4_ram::H4_T4,
        Ok(128),
        true,
        true,
        Ok(DOM_WHIR_NODE as u64),
    );

    // Push parent `(H4_T4 = h_par, H4_T3 = lvl, H4_T5 = par_idx, used = 0)` at `cur_nodes`:
    pb.label("h4_mdag_push_parent");
    emit_store_indexed_from(pb, h4_ram::NODE_H, h4_ram::H4_I0, h4_ram::H4_T4);
    emit_store_indexed_from(pb, h4_ram::NODE_LVL, h4_ram::H4_I0, h4_ram::H4_T3);
    emit_store_indexed_from(pb, h4_ram::NODE_IDX, h4_ram::H4_I0, h4_ram::H4_T5);
    emit_store_indexed_from(pb, h4_ram::NODE_USED, h4_ram::H4_I0, ram::CONST_ZERO);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("h4_mdag_loop");

    // --- Single-root closure check! ---
    pb.label("h4_mdag_root");
    // 1. `active_count == 1`!
    pb.load_abs(h4_ram::H4_I1);
    pb.bne_imm(1, fail_label);
    // 2. Read `root_slot < cur_nodes`:
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_T1);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::H4_I0);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
    // 3. `NODE_USED[root] == 0`, `NODE_LVL[root] == log_leaves`, `NODE_IDX[root] == 0`:
    emit_load_indexed(pb, h4_ram::NODE_USED, h4_ram::H4_T1);
    pb.bne_imm(0, fail_label);
    emit_load_indexed(pb, h4_ram::NODE_LVL, h4_ram::H4_T1);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I2);
    pb.bne(2, fail_label);
    emit_load_indexed(pb, h4_ram::NODE_IDX, h4_ram::H4_T1);
    pb.bne_imm(0, fail_label);
    // 4. `B2_OUT(NODE_H[root]) == CUR_ROOT_LIMBS`!
    emit_load_indexed(pb, h4_ram::NODE_H, h4_ram::H4_T1);
    pb.store_r0_abs(h4_ram::H4_T2);
    pb.emit_assert_b2_eq_limbs(h4_ram::H4_T2, h4_ram::CUR_ROOT_LIMBS, fail_label);
    pb.emit_pop_ra_and_ret();
}

/// Builds the complete authenticated `PROG_VERIFY_WHIR` bytecode program for verifying a
/// transparent `F9 04` `Hop 3` proof with geometry `hop3_params` and `Hop 3` ROM spec `hop3_rom`.
pub fn build_prog_verify_whir(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
) -> CompiledHop4Program {
    hop3_params.validate().expect("valid Hop 3 WhirParams");
    assert_eq!(hop3_params.num_cols, AIR_NUM_COLS);
    assert!(hop3_params.folding_factor <= 3, "Hop 4 MicroVM expects k <= 3");
    assert!(
        hop3_params.final_log_len <= 9,
        "Hop 4 MicroVM expects fln <= 9 (<= 512 residual elems)"
    );
    let m_3 = hop3_params.log_n;
    let m_hi = m_3 - 2;
    let k = hop3_params.folding_factor;
    let num_rounds = hop3_params.num_rounds();
    let eval_layout = CoreAirEvalLayout::new(h4_ram::CORE_EVAL_BASE, m_hi);

    let mut pb = ProgramBuilder::new();
    emit_stdlib_init(&mut pb);

    // ========================================================================
    // 1. Read Statement Public Inputs `TAG_PUB_IO(0..11)` & Verify `hop3VkDigest64`
    // ========================================================================
    pb.emit_read_pub_digest64(0, h4_ram::PUB_INNER_VK);
    pb.emit_read_pub_digest64(4, h4_ram::PUB_CLAIM_DIG);
    pb.emit_read_pub_digest64(8, h4_ram::PUB_HOP3_VK);

    // Recompute `hop3VkDigest64 = WHIR_TX_INIT(b"ix/whir/hop3vk/v2\0" || seed_hdr || innerVk)`:
    let seed_hdr = hop3_params.encode_seed_header(HEADER_TRANSPARENT, 0);
    let mut h3vk_prefix = Vec::with_capacity(HOP3_VK_DIGEST_DOMAIN.len() + seed_hdr.len());
    h3vk_prefix.extend_from_slice(HOP3_VK_DIGEST_DOMAIN);
    h3vk_prefix.extend_from_slice(&seed_hdr);

    pb.movi(DOM_WHIR_TX_INIT as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    emit_b2_push_const_bytes(&mut pb, &h3vk_prefix);
    pb.movi(h4_ram::PUB_INNER_VK);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_digest_limbs");
    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(h4_ram::H4_T0);
    pb.emit_assert_b2_eq_limbs(h4_ram::H4_T0, h4_ram::PUB_HOP3_VK, "fail");

    // ========================================================================
    // 2. Verify `Hop 3`'s `air_section` (100% of `parse_air_transparent_section`!)
    // ========================================================================
    // 2a. Compute `air_init_seed = WHIR_TX_INIT(seed_hdr || HOP3_PUB_IO_DOMAIN || innerVk || claimDig)`:
    let mut air_seed_prefix = Vec::with_capacity(seed_hdr.len() + HOP3_PUB_IO_DOMAIN.len());
    air_seed_prefix.extend_from_slice(&seed_hdr);
    air_seed_prefix.extend_from_slice(HOP3_PUB_IO_DOMAIN);
    pb.movi(DOM_WHIR_TX_INIT as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    emit_b2_push_const_bytes(&mut pb, &air_seed_prefix);
    pb.movi(h4_ram::PUB_INNER_VK);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_digest_limbs");
    pb.movi(h4_ram::PUB_CLAIM_DIG);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_digest_limbs");
    pb.jal("sub_b2_finalize");

    // Initialize `WhirChallenger` from `air_init_seed`:
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::ARG2);
    pb.movi(DOM_WHIR_ABSORB as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(DOM_WHIR_SQUEEZE as u64);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_ch_init_from_h");

    // Read `hop3_root0` (`16` `u32` limbs) from witness scalar tape & observe!
    pb.movi(h4_ram::HOP3_ROOT0_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_read_digest16");
    pb.movi(h4_ram::HOP3_ROOT0_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_wch_observe_digest_limbs");

    // Squeeze `(alpha_lu, beta_bus)` directly into `eval_layout`:
    let alpha_addr = eval_layout.eval_base + eval_layout.off_alpha_lu;
    let beta_addr = eval_layout.eval_base + eval_layout.off_beta_bus;
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(alpha_addr);
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(beta_addr);

    // Compute exact signed `hop3_pub_rat` over all 19 `Hop 3` boundary tuples:
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::PUB_RAT);
    // 0..3: `innerVkDigest64`, 4..7: `claimDigest64`:
    for k_slot in 0..4u64 {
        let base = h4_ram::PUB_INNER_VK + 4 * k_slot;
        emit_acc_pub_rat_term(
            &mut pb,
            &eval_layout,
            1,
            TAG_PUB_IO,
            &[Ok(k_slot), Err(base), Err(base + 1), Err(base + 2), Err(base + 3)],
        );
    }
    for k_slot in 0..4u64 {
        let base = h4_ram::PUB_CLAIM_DIG + 4 * k_slot;
        emit_acc_pub_rat_term(
            &mut pb,
            &eval_layout,
            1,
            TAG_PUB_IO,
            &[Ok(4 + k_slot), Err(base), Err(base + 1), Err(base + 2), Err(base + 3)],
        );
    }
    // `ROM_IO_BASE..+4`: pinned `hop3_rom.prog_rom_digest_64` + `+4`: `blk_last` + CPU/ROM/MEM boundaries!
    let hop3_boundary = micro_vm_boundary_tuples(
        &hop3_rom.prog_rom_digest_64,
        hop3_rom.rom_len,
        hop3_rom.mem_size,
    );
    for (mult, tup) in &hop3_boundary {
        let tag = tup[0].as_canonical_u64();
        let args: Vec<Result<u64, u64>> = tup[1..].iter().map(|v| Ok(v.as_canonical_u64())).collect();
        emit_acc_pub_rat_term(&mut pb, &eval_layout, *mult, tag, &args);
    }

    // 2b. Verify ALL `4`-ary GKR Rational LogUp layers (`gkr_layer_schedule(m_3 + 2)`), rolled
    // into a compact VM loop over `(GKR_L_TBL, GKR_STEP_TBL)` to save ~3.6K ROM instructions!
    let gkr_sched = gkr_layer_schedule(m_3 + 2);
    assert!(gkr_sched.len() <= 16);
    for (idx, &(l, step)) in gkr_sched.iter().enumerate() {
        pb.movi(l as u64);
        pb.store_r0_abs(h4_ram::GKR_L_TBL + idx as u64);
        pb.movi(step as u64);
        pb.store_r0_abs(h4_ram::GKR_STEP_TBL + idx as u64);
    }
    pb.read_wit_ext5(); // v_den_0
    pb.store_abs(h4_ram::V_DEN);
    pb.store_abs(ram::ARG1);
    pb.movi(DOM_WHIR_SUMCHECK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_wch_observe_tagged_ext5");
    pb.load_abs(h4_ram::PUB_RAT);
    pb.ext5_mul_abs(h4_ram::V_DEN);
    pb.store_abs(h4_ram::V_NUM);

    pb.movi(0);
    pb.store_r0_abs(h4_ram::GKR_CUR);
    pb.label("gkr_layer_loop");
    pb.load_abs(h4_ram::GKR_CUR);
    pb.beq_imm(gkr_sched.len() as u64, "gkr_layer_done");
    emit_load_indexed(&mut pb, h4_ram::GKR_L_TBL, h4_ram::GKR_CUR);
    pb.store_r0_abs(h4_ram::GKR_CUR_L);
    emit_load_indexed(&mut pb, h4_ram::GKR_STEP_TBL, h4_ram::GKR_CUR);
    pb.store_r0_abs(h4_ram::GKR_CUR_STEP);

    // Squeeze `lam`, `claim = v_num + lam * v_den`:
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::LAM);
    pb.ext5_mul_abs(h4_ram::V_DEN);
    pb.ext5_add_abs(h4_ram::V_NUM);
    pb.store_abs(h4_ram::CLAIM);

    // `deg = (step == 2) ? 5 : 3` -> `H4_I1`, `n_ch = (step == 2) ? 8 : 4` -> `H4_I2`:
    pb.load_abs(h4_ram::GKR_CUR_STEP);
    pb.beq_imm(2, "gkr_deg5");
    pb.movi(3);
    pb.store_r0_abs(h4_ram::H4_I1);
    pb.movi(4);
    pb.store_r0_abs(h4_ram::H4_I2);
    pb.jmp("gkr_sc_start");
    pb.label("gkr_deg5");
    pb.movi(5);
    pb.store_r0_abs(h4_ram::H4_I1);
    pb.movi(8);
    pb.store_r0_abs(h4_ram::H4_I2);

    // Run `l` degree-`deg` sumcheck rounds -> `GKR_U_L[0..l]`:
    pb.label("gkr_sc_start");
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("gkr_sc_loop");
    pb.load_abs(h4_ram::GKR_CUR_L);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "gkr_sc_done");
    pb.load_abs(h4_ram::H4_I1);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::CLAIM);
    pb.store_abs(ram::ARG1);
    pb.jal("sub_whir_sumcheck_round");
    emit_store_indexed_from(&mut pb, h4_ram::GKR_U_L, h4_ram::H4_I0, ram::RET0);
    pb.load_abs(ram::RET1);
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("gkr_sc_loop");
    pb.label("gkr_sc_done");

    // Read `n_ch` (`8` or `4`) child `Ext5`s into `GKR_CH_N[0..n_ch]` and observe!
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("gkr_rdch_loop");
    pb.load_abs(h4_ram::H4_I2);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "gkr_rdch_done");
    pb.addi(h4_ram::GKR_CH_N);
    pb.mov_from_r0(1);
    pb.read_wit_ext5();
    pb.store_mem(0);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("gkr_rdch_loop");
    pb.label("gkr_rdch_done");
    pb.movi(DOM_WHIR_SUMCHECK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::GKR_CH_N);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(h4_ram::H4_I2);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_wch_observe_tagged_ext5_slice");

    // Compute `eq_v = (l == 0 ? 1 : eq_eval(GKR_R_CUR[0..l], GKR_U_L[0..l]))` -> `H4_T0`:
    pb.load_abs(h4_ram::GKR_CUR_L);
    pb.bne_imm(0, "gkr_eq_nz");
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(h4_ram::H4_T0);
    pb.jmp("gkr_eq_ready");
    pb.label("gkr_eq_nz");
    pb.movi(h4_ram::GKR_R_CUR);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::GKR_U_L);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(h4_ram::GKR_CUR_L);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::H4_T0);
    pb.label("gkr_eq_ready");

    pb.load_abs(h4_ram::GKR_CUR_STEP);
    pb.beq_imm(1, "gkr_step1");
    // `step == 2` (`4`-ary gate):
    {
        let n0 = h4_ram::GKR_CH_N;
        let n1 = n0 + 1;
        let n2 = n0 + 2;
        let n3 = n0 + 3;
        let d0 = h4_ram::GKR_CH_D;
        let d1 = d0 + 1;
        let d2 = d0 + 2;
        let d3 = d0 + 3;
        pb.load_abs(n0);
        pb.ext5_mul_abs(d1);
        pb.store_abs(h4_ram::H4_T1);
        pb.load_abs(n1);
        pb.ext5_mul_abs(d0);
        pb.ext5_add_abs(h4_ram::H4_T1);
        pb.store_abs(h4_ram::H4_T1); // n01
        pb.load_abs(d0);
        pb.ext5_mul_abs(d1);
        pb.store_abs(h4_ram::H4_T2); // d01
        pb.load_abs(n2);
        pb.ext5_mul_abs(d3);
        pb.store_abs(h4_ram::H4_T3);
        pb.load_abs(n3);
        pb.ext5_mul_abs(d2);
        pb.ext5_add_abs(h4_ram::H4_T3);
        pb.store_abs(h4_ram::H4_T3); // n23
        pb.load_abs(d2);
        pb.ext5_mul_abs(d3);
        pb.store_abs(h4_ram::H4_T4); // d23
        pb.load_abs(h4_ram::H4_T1);
        pb.ext5_mul_abs(h4_ram::H4_T4);
        pb.store_abs(h4_ram::H4_T5);
        pb.load_abs(h4_ram::H4_T3);
        pb.ext5_mul_abs(h4_ram::H4_T2);
        pb.ext5_add_abs(h4_ram::H4_T5);
        pb.store_abs(h4_ram::H4_T5); // gn
        pb.load_abs(h4_ram::H4_T2);
        pb.ext5_mul_abs(h4_ram::H4_T4);
        pb.ext5_mul_abs(h4_ram::LAM);
        pb.ext5_add_abs(h4_ram::H4_T5);
        pb.ext5_mul_abs(h4_ram::H4_T0);
        pb.emit_assert_ext5_eq_abs(h4_ram::CLAIM, "fail");

        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(h4_ram::H4_T1); // b0
        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(h4_ram::H4_T2); // b1

        for &(base, dst) in &[(n0, h4_ram::V_NUM), (d0, h4_ram::V_DEN)] {
            pb.load_abs(base + 1);
            pb.ext5_sub_abs(base);
            pb.ext5_mul_abs(h4_ram::H4_T1);
            pb.ext5_add_abs(base);
            pb.store_abs(h4_ram::H4_T3);
            pb.load_abs(base + 3);
            pb.ext5_sub_abs(base + 2);
            pb.ext5_mul_abs(h4_ram::H4_T1);
            pb.ext5_add_abs(base + 2);
            pb.ext5_sub_abs(h4_ram::H4_T3);
            pb.ext5_mul_abs(h4_ram::H4_T2);
            pb.ext5_add_abs(h4_ram::H4_T3);
            pb.store_abs(dst);
        }
        // Copy `GKR_U_L[0..l]` -> `GKR_R_CUR[2..l+2]`:
        pb.movi(0);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.label("gkr_cp2_loop");
        pb.load_abs(h4_ram::GKR_CUR_L);
        pb.mov_from_r0(2);
        pb.load_abs(h4_ram::H4_I0);
        pb.beq(2, "gkr_cp2_done");
        emit_load_indexed(&mut pb, h4_ram::GKR_U_L, h4_ram::H4_I0);
        pb.store_abs(h4_ram::H4_T3);
        emit_store_indexed_from(&mut pb, h4_ram::GKR_R_CUR + 2, h4_ram::H4_I0, h4_ram::H4_T3);
        pb.load_abs(h4_ram::H4_I0);
        pb.addi(1);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.jmp("gkr_cp2_loop");
        pb.label("gkr_cp2_done");
        pb.load_abs(h4_ram::H4_T1);
        pb.store_abs(h4_ram::GKR_R_CUR);
        pb.load_abs(h4_ram::H4_T2);
        pb.store_abs(h4_ram::GKR_R_CUR + 1);
        pb.jmp("gkr_layer_next");
    }

    // `step == 1` (`2`-ary gate):
    pb.label("gkr_step1");
    {
        let n0 = h4_ram::GKR_CH_N;
        let n1 = n0 + 1;
        let d0 = n0 + 2;
        let d1 = n0 + 3;
        pb.load_abs(n0);
        pb.ext5_mul_abs(d1);
        pb.store_abs(h4_ram::H4_T1);
        pb.load_abs(n1);
        pb.ext5_mul_abs(d0);
        pb.ext5_add_abs(h4_ram::H4_T1);
        pb.store_abs(h4_ram::H4_T1); // gn
        pb.load_abs(d0);
        pb.ext5_mul_abs(d1);
        pb.ext5_mul_abs(h4_ram::LAM);
        pb.ext5_add_abs(h4_ram::H4_T1);
        pb.ext5_mul_abs(h4_ram::H4_T0);
        pb.emit_assert_ext5_eq_abs(h4_ram::CLAIM, "fail");

        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(h4_ram::H4_T1); // b0
        for &(base, dst) in &[(n0, h4_ram::V_NUM), (d0, h4_ram::V_DEN)] {
            pb.load_abs(base + 1);
            pb.ext5_sub_abs(base);
            pb.ext5_mul_abs(h4_ram::H4_T1);
            pb.ext5_add_abs(base);
            pb.store_abs(dst);
        }
        pb.movi(0);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.label("gkr_cp1_loop");
        pb.load_abs(h4_ram::GKR_CUR_L);
        pb.mov_from_r0(2);
        pb.load_abs(h4_ram::H4_I0);
        pb.beq(2, "gkr_cp1_done");
        emit_load_indexed(&mut pb, h4_ram::GKR_U_L, h4_ram::H4_I0);
        pb.store_abs(h4_ram::H4_T3);
        emit_store_indexed_from(&mut pb, h4_ram::GKR_R_CUR + 1, h4_ram::H4_I0, h4_ram::H4_T3);
        pb.load_abs(h4_ram::H4_I0);
        pb.addi(1);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.jmp("gkr_cp1_loop");
        pb.label("gkr_cp1_done");
        pb.load_abs(h4_ram::H4_T1);
        pb.store_abs(h4_ram::GKR_R_CUR);
    }

    pb.label("gkr_layer_next");
    pb.load_abs(h4_ram::GKR_CUR);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::GKR_CUR);
    pb.jmp("gkr_layer_loop");
    pb.label("gkr_layer_done");

    // Copy `r_slot = GKR_R_CUR[0..4]` into `eval_layout.off_r_slot` and `r_hi_lu = GKR_R_CUR[4..4+m_hi]` into `R_HI_LU`:
    for j in 0..4u64 {
        pb.load_abs(h4_ram::GKR_R_CUR + j);
        pb.store_abs(eval_layout.eval_base + eval_layout.off_r_slot + j);
    }
    for j in 0..m_hi as u64 {
        pb.load_abs(h4_ram::GKR_R_CUR + 4 + j);
        pb.store_abs(h4_ram::R_HI_LU + j);
    }

    // 2c. Degree-5 `(m_3 - 2)`-round outer AIR + LogUp-leaf sumcheck:
    for j in 0..m_hi as u64 {
        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(h4_ram::TAU_HI + j);
    }
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(eval_layout.eval_base + eval_layout.off_zeta);
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::LAM_NUM);
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::LAM_DEN);

    // `claim = lam_num * v_num + lam_den * v_den`:
    pb.load_abs(h4_ram::LAM_NUM);
    pb.ext5_mul_abs(h4_ram::V_NUM);
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(h4_ram::LAM_DEN);
    pb.ext5_mul_abs(h4_ram::V_DEN);
    pb.ext5_add_abs(h4_ram::CLAIM);
    pb.store_abs(h4_ram::CLAIM);

    // Run `m_hi` degree-5 sumcheck rounds -> `z_hi` at `eval_layout.eval_base + off_z_hi`:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("air_sc_loop");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm(m_hi as u64, "air_sc_done");
    pb.movi(5);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::CLAIM);
    pb.store_abs(ram::ARG1);
    pb.jal("sub_whir_sumcheck_round");
    emit_store_indexed_from(
        &mut pb,
        eval_layout.eval_base + eval_layout.off_z_hi,
        h4_ram::H4_I0,
        ram::RET0,
    );
    pb.load_abs(ram::RET1);
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("air_sc_loop");
    pb.label("air_sc_done");

    // Read `112` `Ext5` evaluations (`w_cur[80]` + `w_shift[32]`) directly into `eval_layout.eval_base + 0..112`
    // and observe `Sumcheck`-tagged slice!
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("air_rd112_loop");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm((AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS) as u64, "air_rd112_done");
    pb.addi(eval_layout.eval_base);
    pb.mov_from_r0(1);
    pb.read_wit_ext5();
    pb.store_mem(0);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("air_rd112_loop");
    pb.label("air_rd112_done");

    pb.movi(DOM_WHIR_SUMCHECK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(eval_layout.eval_base);
    pb.store_r0_abs(ram::ARG1);
    pb.movi((AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS) as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_wch_observe_tagged_ext5_slice");

    // **EXACT IN-CIRCUIT `CoreChipAir` v2 CONSTRAINT + LOGUP-LEAF EVALUATION (ZERO SHORTCUTS!)**:
    let core_eval_cells = emit_core_air_and_logup_eval(&mut pb, &eval_layout);

    // Check `eq(tau_hi, z_hi) * out_air + eq(r_hi_lu, z_hi) * (lam_num * out_lu_n + lam_den * out_lu_d) == CLAIM`:
    let z_hi_addr = eval_layout.eval_base + eval_layout.off_z_hi;
    pb.movi(h4_ram::TAU_HI);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(z_hi_addr);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(m_hi as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_out_air);
    pb.store_abs(h4_ram::H4_T0);

    pb.movi(h4_ram::R_HI_LU);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(z_hi_addr);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(m_hi as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::H4_T1); // eq_rlu_z

    pb.load_abs(h4_ram::LAM_NUM);
    pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_out_lu_n);
    pb.store_abs(h4_ram::H4_T2);
    pb.load_abs(h4_ram::LAM_DEN);
    pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_out_lu_d);
    pb.ext5_add_abs(h4_ram::H4_T2);
    pb.ext5_mul_abs(h4_ram::H4_T1);
    pb.ext5_add_abs(h4_ram::H4_T0);
    pb.emit_assert_ext5_eq_abs(h4_ram::CLAIM, "fail");

    // 2d. Degree-2 `m_3`-round shift-batching sumcheck:
    for &dst in &[
        h4_ram::Z_0,
        h4_ram::Z_1,
        h4_ram::MU_A,
        h4_ram::MU_B,
        h4_ram::MU_C,
        h4_ram::MU_D,
        h4_ram::GAMMA_SH,
    ] {
        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(dst);
    }

    // `eq_b[0..4]` in `H4_T0..T3`:
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(h4_ram::Z_0);
    pb.store_abs(h4_ram::H4_T4); // 1 - z_0
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(h4_ram::Z_1);
    pb.store_abs(h4_ram::H4_T5); // 1 - z_1
    pb.load_abs(h4_ram::H4_T4);
    pb.ext5_mul_abs(h4_ram::H4_T5);
    pb.store_abs(h4_ram::H4_T0); // eq_b[0]
    pb.load_abs(h4_ram::Z_0);
    pb.ext5_mul_abs(h4_ram::H4_T5);
    pb.store_abs(h4_ram::H4_T1); // eq_b[1]
    pb.load_abs(h4_ram::H4_T4);
    pb.ext5_mul_abs(h4_ram::Z_1);
    pb.store_abs(h4_ram::H4_T2); // eq_b[2]
    pb.load_abs(h4_ram::Z_0);
    pb.ext5_mul_abs(h4_ram::Z_1);
    pb.store_abs(h4_ram::H4_T3); // eq_b[3]

    // `GAMMA_POWS[0..20]` and `claim_sh` into `CLAIM`:
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(h4_ram::GAMMA_POWS);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::CLAIM);
    for c in 0..AIR_NUM_COLS as u64 {
        if c > 0 {
            pb.load_abs(h4_ram::GAMMA_POWS + c - 1);
            pb.ext5_mul_abs(h4_ram::GAMMA_SH);
            pb.store_abs(h4_ram::GAMMA_POWS + c);
        }
        // `cur_c = Σ_b eq_b[b] * w_cur[b][c]` -> `H4_T6`:
        pb.load_abs(h4_ram::H4_T0);
        pb.ext5_mul_abs(eval_layout.eval_base + c);
        pb.store_abs(h4_ram::H4_T6);
        for b in 1..4u64 {
            pb.load_abs(h4_ram::H4_T0 + b);
            pb.ext5_mul_abs(eval_layout.eval_base + b * 20 + c);
            pb.ext5_add_abs(h4_ram::H4_T6);
            pb.store_abs(h4_ram::H4_T6);
        }
        if c < 8 {
            pb.load_abs(h4_ram::MU_A);
            pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_w_shift + c);
            pb.ext5_add_abs(h4_ram::H4_T6);
            pb.store_abs(h4_ram::H4_T6);
            pb.load_abs(h4_ram::MU_B);
            pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_w_shift + 16 + c);
            pb.ext5_add_abs(h4_ram::H4_T6);
            pb.store_abs(h4_ram::H4_T6);
        } else if c < 16 {
            pb.load_abs(h4_ram::MU_C);
            pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_w_shift + c);
            pb.ext5_add_abs(h4_ram::H4_T6);
            pb.store_abs(h4_ram::H4_T6);
            pb.load_abs(h4_ram::MU_D);
            pb.ext5_mul_abs(eval_layout.eval_base + eval_layout.off_w_shift + 16 + c);
            pb.ext5_add_abs(h4_ram::H4_T6);
            pb.store_abs(h4_ram::H4_T6);
        }
        pb.load_abs(h4_ram::H4_T6);
        pb.ext5_mul_abs(h4_ram::GAMMA_POWS + c);
        pb.ext5_add_abs(h4_ram::CLAIM);
        pb.store_abs(h4_ram::CLAIM);
    }

    // Run `m_3` degree-2 sumcheck rounds -> `Z_WHIR[0..m_3]`:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("sh_sc_loop");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm(m_3 as u64, "sh_sc_done");
    pb.movi(2);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::CLAIM);
    pb.store_abs(ram::ARG1);
    pb.jal("sub_whir_sumcheck_round");
    emit_store_indexed_from(&mut pb, h4_ram::Z_WHIR, h4_ram::H4_I0, ram::RET0);
    pb.load_abs(ram::RET1);
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("sh_sc_loop");
    pb.label("sh_sc_done");

    // Read `TARGETS[0..20]` & observe `Sumcheck`-tagged slice:
    for c in 0..AIR_NUM_COLS as u64 {
        pb.read_wit_ext5();
        pb.store_abs(h4_ram::TARGETS + c);
    }
    pb.movi(DOM_WHIR_SUMCHECK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::TARGETS);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(AIR_NUM_COLS as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_wch_observe_tagged_ext5_slice");

    // Verify `eval_shift_batch_weights(Z_WHIR, Z_0, Z_1, z_hi, MU_A..D)` against `CLAIM`!
    // `base = eq([Z_0, Z_1], Z_WHIR[0..2]) * eq(z_hi, Z_WHIR[2..])`:
    pb.movi(h4_ram::Z_0);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::Z_WHIR);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(2);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::H4_T0);
    pb.movi(z_hi_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::Z_WHIR + 2);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(m_hi as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(h4_ram::H4_T0);
    pb.store_abs(h4_ram::H4_T0); // base = w_c

    // `bank2 = (1 - x0) * x1`, `bank3 = x0 * x1`:
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(h4_ram::Z_WHIR);
    pb.ext5_mul_abs(h4_ram::Z_WHIR + 1);
    pb.store_abs(h4_ram::H4_T1); // bank2
    pb.load_abs(h4_ram::Z_WHIR);
    pb.ext5_mul_abs(h4_ram::Z_WHIR + 1);
    pb.store_abs(h4_ram::H4_T2); // bank3

    // `eq_succ_2 = eq_succ(xhi[2..], z_hi[2..])`:
    pb.movi(h4_ram::Z_WHIR + 4);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(z_hi_addr + 2);
    pb.store_r0_abs(ram::ARG1);
    pb.movi((m_hi - 2) as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_succ");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::H4_T3); // eq_succ_2

    // `pa = eq(z_hi[0..2], xhi[0..2]) * eq_succ_2`:
    pb.movi(z_hi_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::Z_WHIR + 2);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(2);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(h4_ram::H4_T3);
    pb.store_abs(h4_ram::H4_T4); // pa

    // `pc = eq(z0, y0) * (z1*(1-y1) + (1-z1)*y1) * eq_succ_2`:
    pb.movi(z_hi_addr);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::Z_WHIR + 2);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(1);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::H4_T5); // e0
    pb.load_abs(z_hi_addr + 1);
    pb.ext5_add_abs(h4_ram::Z_WHIR + 3);
    pb.store_abs(h4_ram::H4_T6); // z1 + y1
    pb.load_abs(z_hi_addr + 1);
    pb.ext5_mul_abs(h4_ram::Z_WHIR + 3);
    pb.store_abs(h4_ram::H4_T7);
    pb.ext5_add_abs(h4_ram::H4_T7); // 2*z1*y1
    pb.store_abs(h4_ram::H4_T7);
    pb.load_abs(h4_ram::H4_T6);
    pb.ext5_sub_abs(h4_ram::H4_T7); // z1 + y1 - 2*z1*y1
    pb.ext5_mul_abs(h4_ram::H4_T5);
    pb.ext5_mul_abs(h4_ram::H4_T3);
    pb.store_abs(h4_ram::H4_T5); // pc

    // Compute `rot_p1` (in `GKR_CH_N[0]`) and `rot_m1` (in `GKR_CH_N[1]`) over `(z_hi[0..2], xhi[0..2])`:
    // Store `eq_lane2(z_hi, 0..4)` in `OOD_PTS[0..4]` and `eq_lane2(xhi, 0..4)` in `OOD_VALS[0..4]`:
    for &(pt_base, dst_base) in &[(z_hi_addr, h4_ram::OOD_PTS), (h4_ram::Z_WHIR + 2, h4_ram::OOD_VALS)] {
        pb.load_abs(ram::CONST_ONE);
        pb.ext5_sub_abs(pt_base);
        pb.store_abs(h4_ram::H4_T6); // 1 - p0
        pb.load_abs(ram::CONST_ONE);
        pb.ext5_sub_abs(pt_base + 1);
        pb.store_abs(h4_ram::H4_T7); // 1 - p1
        pb.load_abs(h4_ram::H4_T6);
        pb.ext5_mul_abs(h4_ram::H4_T7);
        pb.store_abs(dst_base);
        pb.load_abs(pt_base);
        pb.ext5_mul_abs(h4_ram::H4_T7);
        pb.store_abs(dst_base + 1);
        pb.load_abs(h4_ram::H4_T6);
        pb.ext5_mul_abs(pt_base + 1);
        pb.store_abs(dst_base + 2);
        pb.load_abs(pt_base);
        pb.ext5_mul_abs(pt_base + 1);
        pb.store_abs(dst_base + 3);
    }
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::GKR_CH_N);
    pb.store_abs(h4_ram::GKR_CH_N + 1);
    for l in 0..4u64 {
        pb.load_abs(h4_ram::OOD_PTS + l);
        pb.ext5_mul_abs(h4_ram::OOD_VALS + ((l + 1) & 3));
        pb.ext5_add_abs(h4_ram::GKR_CH_N);
        pb.store_abs(h4_ram::GKR_CH_N); // rot_p1
        pb.load_abs(h4_ram::OOD_PTS + l);
        pb.ext5_mul_abs(h4_ram::OOD_VALS + ((l + 3) & 3));
        pb.ext5_add_abs(h4_ram::GKR_CH_N + 1);
        pb.store_abs(h4_ram::GKR_CH_N + 1); // rot_m1
    }

    // `even_fac = (1 - z_h0) * y_h0 * eq_succ(xhi[3..], z_hi[3..])` -> `GKR_CH_D[0]`,
    // `odd_fac  = z_h0 * (1 - y_h0) * eq(z_hi[3..], xhi[3..])` -> `GKR_CH_D[1]`:
    pb.movi(h4_ram::Z_WHIR + 5);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(z_hi_addr + 3);
    pb.store_r0_abs(ram::ARG1);
    pb.movi((m_hi - 3) as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_succ");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::GKR_CH_D);
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(z_hi_addr + 2);
    pb.ext5_mul_abs(h4_ram::Z_WHIR + 4);
    pb.ext5_mul_abs(h4_ram::GKR_CH_D);
    pb.store_abs(h4_ram::GKR_CH_D); // even_fac

    pb.movi(z_hi_addr + 3);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::Z_WHIR + 5);
    pb.store_r0_abs(ram::ARG1);
    pb.movi((m_hi - 3) as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::GKR_CH_D + 1);
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(h4_ram::Z_WHIR + 4);
    pb.ext5_mul_abs(z_hi_addr + 2);
    pb.ext5_mul_abs(h4_ram::GKR_CH_D + 1);
    pb.store_abs(h4_ram::GKR_CH_D + 1); // odd_fac

    // `pb = even_fac * rot_p1 + odd_fac * rot_m1` -> `H4_T6`,
    // `pd = even_fac * rot_m1 + odd_fac * rot_p1` -> `H4_T7`:
    pb.load_abs(h4_ram::GKR_CH_D);
    pb.ext5_mul_abs(h4_ram::GKR_CH_N);
    pb.store_abs(h4_ram::H4_T6);
    pb.load_abs(h4_ram::GKR_CH_D + 1);
    pb.ext5_mul_abs(h4_ram::GKR_CH_N + 1);
    pb.ext5_add_abs(h4_ram::H4_T6);
    pb.store_abs(h4_ram::H4_T6); // pb

    pb.load_abs(h4_ram::GKR_CH_D);
    pb.ext5_mul_abs(h4_ram::GKR_CH_N + 1);
    pb.store_abs(h4_ram::H4_T7);
    pb.load_abs(h4_ram::GKR_CH_D + 1);
    pb.ext5_mul_abs(h4_ram::GKR_CH_N);
    pb.ext5_add_abs(h4_ram::H4_T7);
    pb.store_abs(h4_ram::H4_T7); // pd

    // `w_a = base + MU_A*bank2*pa + MU_B*bank3*pb` -> `GKR_CH_N[0]`
    // `w_b = base + MU_C*bank2*pc + MU_D*bank3*pd` -> `GKR_CH_N[1]`
    // `w_c = base` -> `GKR_CH_N[2]`
    pb.load_abs(h4_ram::MU_A);
    pb.ext5_mul_abs(h4_ram::H4_T1);
    pb.ext5_mul_abs(h4_ram::H4_T4);
    pb.ext5_add_abs(h4_ram::H4_T0);
    pb.store_abs(h4_ram::GKR_CH_N);
    pb.load_abs(h4_ram::MU_B);
    pb.ext5_mul_abs(h4_ram::H4_T2);
    pb.ext5_mul_abs(h4_ram::H4_T6);
    pb.ext5_add_abs(h4_ram::GKR_CH_N);
    pb.store_abs(h4_ram::GKR_CH_N); // w_a

    pb.load_abs(h4_ram::MU_C);
    pb.ext5_mul_abs(h4_ram::H4_T1);
    pb.ext5_mul_abs(h4_ram::H4_T5);
    pb.ext5_add_abs(h4_ram::H4_T0);
    pb.store_abs(h4_ram::GKR_CH_N + 1);
    pb.load_abs(h4_ram::MU_D);
    pb.ext5_mul_abs(h4_ram::H4_T2);
    pb.ext5_mul_abs(h4_ram::H4_T7);
    pb.ext5_add_abs(h4_ram::GKR_CH_N + 1);
    pb.store_abs(h4_ram::GKR_CH_N + 1); // w_b

    pb.load_abs(h4_ram::H4_T0);
    pb.store_abs(h4_ram::GKR_CH_N + 2); // w_c

    // Check `w_a * sum_a + w_b * sum_b + w_c * sum_c == CLAIM`:
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::H4_T0); // sum_a
    pb.store_abs(h4_ram::H4_T1); // sum_b
    pb.store_abs(h4_ram::H4_T2); // sum_c
    for c in 0..AIR_NUM_COLS as u64 {
        let dst = if c < 8 {
            h4_ram::H4_T0
        } else if c < 16 {
            h4_ram::H4_T1
        } else {
            h4_ram::H4_T2
        };
        pb.load_abs(h4_ram::GAMMA_POWS + c);
        pb.ext5_mul_abs(h4_ram::TARGETS + c);
        pb.ext5_add_abs(dst);
        pb.store_abs(dst);
    }
    pb.load_abs(h4_ram::GKR_CH_N);
    pb.ext5_mul_abs(h4_ram::H4_T0);
    pb.store_abs(h4_ram::H4_T3);
    pb.load_abs(h4_ram::GKR_CH_N + 1);
    pb.ext5_mul_abs(h4_ram::H4_T1);
    pb.ext5_add_abs(h4_ram::H4_T3);
    pb.store_abs(h4_ram::H4_T3);
    pb.load_abs(h4_ram::GKR_CH_N + 2);
    pb.ext5_mul_abs(h4_ram::H4_T2);
    pb.ext5_add_abs(h4_ram::H4_T3);
    pb.emit_assert_ext5_eq_abs(h4_ram::CLAIM, "fail");

    // ========================================================================
    // 3. Verify 100% of `verifyTransparentMulti` on `Hop 3`'s WHIR Body!
    // ========================================================================
    // 3a. Recompute `whir_init_seed = WHIR_TX_INIT(seed_hdr || Z_WHIR[0..m_3] || TARGETS[0..20])`:
    pb.movi(DOM_WHIR_TX_INIT as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    emit_b2_push_const_bytes(&mut pb, &seed_hdr);
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_seed_z_loop");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm(m_3 as u64, "whir_seed_z_done");
    emit_load_indexed(&mut pb, h4_ram::Z_WHIR, h4_ram::H4_I0);
    pb.store_abs(ram::ARG0);
    pb.jal("sub_b2_push_ext5");
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_seed_z_loop");
    pb.label("whir_seed_z_done");
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_seed_t_loop");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm(AIR_NUM_COLS as u64, "whir_seed_t_done");
    emit_load_indexed(&mut pb, h4_ram::TARGETS, h4_ram::H4_I0);
    pb.store_abs(ram::ARG0);
    pb.jal("sub_b2_push_ext5");
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_seed_t_loop");
    pb.label("whir_seed_t_done");
    pb.jal("sub_b2_finalize");

    // Re-init `WhirChallenger` from `whir_init_seed`:
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::ARG2);
    pb.movi(DOM_WHIR_ABSORB as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(DOM_WHIR_SQUEEZE as u64);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_ch_init_from_h");

    // Copy `HOP3_ROOT0_LIMBS` -> `CUR_ROOT_LIMBS` (enforces `whir_root0 == hop3_root0`!), observe!
    pb.movi(h4_ram::HOP3_ROOT0_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::CUR_ROOT_LIMBS);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_copy_digest16");
    pb.movi(h4_ram::CUR_ROOT_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_wch_observe_digest_limbs");

    // Squeeze `batch_gamma`, compute `claim = Σ γ^c * targets[c]`:
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::BATCH_GAMMA);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(h4_ram::H4_T0); // gp
    for c in 0..AIR_NUM_COLS as u64 {
        pb.load_abs(h4_ram::H4_T0);
        pb.ext5_mul_abs(h4_ram::TARGETS + c);
        pb.ext5_add_abs(h4_ram::CLAIM);
        pb.store_abs(h4_ram::CLAIM);
        if c + 1 < AIR_NUM_COLS as u64 {
            pb.load_abs(h4_ram::H4_T0);
            pb.ext5_mul_abs(h4_ram::BATCH_GAMMA);
            pb.store_abs(h4_ram::H4_T0);
        }
    }

    // Round-0 OOD points & values:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::GLUED_CNT);
    pb.store_r0_abs(h4_ram::ALL_ALPHAS_LEN);
    let ood_n = hop3_params.ood_samples as u64;
    for i in 0..ood_n {
        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(h4_ram::OOD_PTS + i);
    }
    for i in 0..ood_n {
        pb.read_wit_ext5();
        pb.store_abs(h4_ram::OOD_VALS + i);
        pb.store_abs(ram::ARG1);
        pb.movi(DOM_WHIR_OOD as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_tagged_ext5");
    }
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::COMB_RAND);
    pb.store_abs(h4_ram::CR_POW);
    for i in 0..ood_n {
        emit_store_indexed_from(&mut pb, h4_ram::GLUED_COEFF, h4_ram::GLUED_CNT, h4_ram::CR_POW);
        emit_store_indexed_from(&mut pb, h4_ram::GLUED_Y, h4_ram::GLUED_CNT, h4_ram::OOD_PTS + i);
        emit_store_indexed_from(&mut pb, h4_ram::GLUED_START, h4_ram::GLUED_CNT, ram::CONST_ZERO);
        pb.load_abs(h4_ram::GLUED_CNT);
        pb.addi(1);
        pb.store_r0_abs(h4_ram::GLUED_CNT);
        pb.load_abs(h4_ram::CR_POW);
        pb.ext5_mul_abs(h4_ram::OOD_VALS + i);
        pb.ext5_add_abs(h4_ram::CLAIM);
        pb.store_abs(h4_ram::CLAIM);
        pb.load_abs(h4_ram::CR_POW);
        pb.ext5_mul_abs(h4_ram::COMB_RAND);
        pb.store_abs(h4_ram::CR_POW);
    }

    // 3b. EVERY WHIR Round `r = 0..num_rounds` (ZERO SKIPPING!), rolled into ONE compact VM loop
    // reading per-round schedule `(R_Q, R_LOG_LEAVES, R_OMEGA_D, R_FOLD_START)` (~12.6K ROM instrs saved!)
    assert!(num_rounds <= 8);
    let lane_len = 1usize << k;
    let res_len = (1usize << hop3_params.final_log_len) as u64;
    for r in 0..num_rounds {
        pb.movi(hop3_params.queries[r] as u64);
        pb.store_r0_abs(h4_ram::R_Q + r as u64);
        pb.movi(hop3_params.log_leaves_at_round(r) as u64);
        pb.store_r0_abs(h4_ram::R_LOG_LEAVES + r as u64);
        pb.movi(two_adic_root(hop3_params.log_domain_at_round(r)).as_canonical_u64());
        pb.store_r0_abs(h4_ram::R_OMEGA_D + r as u64);
        pb.movi(((r + 1) * k) as u64);
        pb.store_r0_abs(h4_ram::R_FOLD_START + r as u64);
    }

    pb.movi(0);
    pb.store_r0_abs(h4_ram::R_CUR);
    pb.label("whir_r_loop");
    pb.load_abs(h4_ram::R_CUR);
    pb.beq_imm(num_rounds as u64, "whir_r_done");
    emit_load_indexed(&mut pb, h4_ram::R_Q, h4_ram::R_CUR);
    pb.store_r0_abs(h4_ram::R_CUR_Q);
    emit_load_indexed(&mut pb, h4_ram::R_LOG_LEAVES, h4_ram::R_CUR);
    pb.store_r0_abs(h4_ram::R_CUR_LL);
    emit_load_indexed(&mut pb, h4_ram::R_OMEGA_D, h4_ram::R_CUR);
    pb.store_r0_abs(h4_ram::R_CUR_OM);
    emit_load_indexed(&mut pb, h4_ram::R_FOLD_START, h4_ram::R_CUR);
    pb.store_r0_abs(h4_ram::R_CUR_FS);

    // `k` degree-2 sumcheck rounds -> `ROUND_ALPHAS[0..k]` & appended to `ALL_ALPHAS`:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_r_sc");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm(k as u64, "whir_r_sc_done");
    pb.movi(2);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::CLAIM);
    pb.store_abs(ram::ARG1);
    pb.jal("sub_whir_sumcheck_round");
    emit_store_indexed_from(&mut pb, h4_ram::ROUND_ALPHAS, h4_ram::H4_I0, ram::RET0);
    emit_store_indexed_from(&mut pb, h4_ram::ALL_ALPHAS, h4_ram::ALL_ALPHAS_LEN, ram::RET0);
    pb.load_abs(h4_ram::ALL_ALPHAS_LEN);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::ALL_ALPHAS_LEN);
    pb.load_abs(ram::RET1);
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_r_sc");
    pb.label("whir_r_sc_done");

    // Next root + OOD (non-final) OR `residual` (final):
    pb.load_abs(h4_ram::R_CUR);
    pb.beq_imm((num_rounds - 1) as u64, "whir_r_read_res");
    pb.movi(h4_ram::NEXT_ROOT_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_read_digest16");
    pb.movi(h4_ram::NEXT_ROOT_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_wch_observe_digest_limbs");
    for i in 0..ood_n {
        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(h4_ram::OOD_PTS + i);
    }
    for i in 0..ood_n {
        pb.read_wit_ext5();
        pb.store_abs(h4_ram::OOD_VALS + i);
        pb.store_abs(ram::ARG1);
        pb.movi(DOM_WHIR_OOD as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_tagged_ext5");
    }
    pb.jmp("whir_r_after_commit");

    pb.label("whir_r_read_res");
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_res_rd");
    pb.load_abs(h4_ram::H4_I0);
    pb.beq_imm(res_len, "whir_res_done");
    pb.addi(h4_ram::RESIDUAL);
    pb.mov_from_r0(1);
    pb.read_wit_ext5();
    pb.store_mem(0);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_res_rd");
    pb.label("whir_res_done");
    pb.movi(DOM_WHIR_SUMCHECK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::RESIDUAL);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(res_len);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_wch_observe_tagged_ext5_slice");

    pb.label("whir_r_after_commit");
    // Exact `WHIR_POW` verification (`query_pow_bits > 0`):
    if hop3_params.query_pow_bits > 0 {
        let pbits = hop3_params.query_pow_bits;
        pb.jal("sub_wch_flush");
        pb.read_wit_scalar(); // nonce
        pb.store_r0_abs(h4_ram::H4_T0);
        pb.movi(DOM_WHIR_POW as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_init");
        pb.load_abs(h4_ram::H4_T0);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_val");
        pb.load_abs(ram::CH_STATE_H);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_digest_h");
        pb.jal("sub_b2_finalize");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(h4_ram::H4_T1); // h_pow
        pb.load_abs(h4_ram::H4_T1);
        pb.b2_read_out_lane(0); // r0 = w0_lo, r1 = w0_hi
        pb.mov_from_r0(2);
        pb.mov_to_r0(1);
        pb.store_r0_abs(h4_ram::H4_T3); // w0_hi
        pb.mov_to_r0(2);
        pb.store_r0_abs(h4_ram::H4_T2); // w0_lo
        let lo_bits = pbits.min(32);
        pb.movi(lo_bits as u64);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.label("whir_pow_lo");
        pb.load_abs(h4_ram::H4_I0);
        pb.beq_imm(0, "whir_pow_lo_done");
        pb.subi(1);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.load_abs(h4_ram::H4_T2);
        pb.split_u64(SPLIT_MODE_BIT);
        pb.bne_imm(0, "fail");
        pb.mov_to_r0(1);
        pb.store_r0_abs(h4_ram::H4_T2);
        pb.jmp("whir_pow_lo");
        pb.label("whir_pow_lo_done");
        if pbits > 32 {
            let hi_bits = pbits - 32;
            pb.movi(hi_bits as u64);
            pb.store_r0_abs(h4_ram::H4_I0);
            pb.label("whir_pow_hi");
            pb.load_abs(h4_ram::H4_I0);
            pb.beq_imm(0, "whir_pow_hi_done");
            pb.subi(1);
            pb.store_r0_abs(h4_ram::H4_I0);
            pb.load_abs(h4_ram::H4_T3);
            pb.split_u64(SPLIT_MODE_BIT);
            pb.bne_imm(0, "fail");
            pb.mov_to_r0(1);
            pb.store_r0_abs(h4_ram::H4_T3);
            pb.jmp("whir_pow_hi");
            pb.label("whir_pow_hi_done");
        }
        pb.load_abs(h4_ram::H4_T1);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_digest_h");
    }

    // Sample all `R_CUR_Q` query indices IN-CIRCUIT from `WhirChallenger`:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_q_loop");
    pb.load_abs(h4_ram::R_CUR_Q);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "whir_q_done");
    pb.load_abs(h4_ram::R_CUR_LL);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_ch_sample_bits");
    emit_store_indexed_from(&mut pb, h4_ram::QUERIES, h4_ram::H4_I0, ram::RET0);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_q_loop");
    pb.label("whir_q_done");

    // Set `R_CUR_LEAF_LEN = (R_CUR == 0) ? 20 * lane_len : 5 * lane_len`:
    pb.load_abs(h4_ram::R_CUR);
    pb.beq_imm(0, "whir_ll_r0");
    pb.movi((lane_len * 5) as u64);
    pb.store_r0_abs(h4_ram::R_CUR_LEAF_LEN);
    pb.jmp("whir_ll_ready");
    pb.label("whir_ll_r0");
    pb.movi((AIR_NUM_COLS * lane_len) as u64);
    pb.store_r0_abs(h4_ram::R_CUR_LEAF_LEN);
    pb.label("whir_ll_ready");

    // Read `n_unique` unique leaves (`1 <= n_unique <= MAX_QUERIES`):
    pb.read_wit_scalar();
    pb.store_r0_abs(h4_ram::H4_I3); // n_unique
    pb.beq_imm(0, "fail");
    pb.load_abs(h4_ram::H4_I3);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::MAX_QUERIES + 1);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");

    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0); // u = 0..n_unique
    pb.label("whir_u_loop");
    pb.load_abs(h4_ram::H4_I3);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "whir_u_done");

    pb.read_wit_scalar(); // leaf_idx
    pb.store_r0_abs(h4_ram::H4_T0);
    emit_store_indexed_from(&mut pb, h4_ram::NODE_LVL, h4_ram::H4_I0, ram::CONST_ZERO);
    emit_store_indexed_from(&mut pb, h4_ram::NODE_IDX, h4_ram::H4_I0, h4_ram::H4_T0);
    emit_store_indexed_from(&mut pb, h4_ram::NODE_USED, h4_ram::H4_I0, ram::CONST_ZERO);

    // Read `R_CUR_LEAF_LEN` scalar `Val`s into `LEAF_VALS`:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I1);
    pb.label("whir_lv_loop");
    pb.load_abs(h4_ram::R_CUR_LEAF_LEN);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I1);
    pb.beq(2, "whir_lv_done");
    pb.addi(h4_ram::LEAF_VALS);
    pb.mov_from_r0(1);
    pb.read_wit_scalar();
    pb.ext5_from_r0();
    pb.store_mem(0);
    pb.load_abs(h4_ram::H4_I1);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I1);
    pb.jmp("whir_lv_loop");
    pb.label("whir_lv_done");

    // Hash `LEAF_VALS` under `DOM_WHIR_LEAF` via `OP_B2_FEED_VAL_PAIR`!
    pb.movi(DOM_WHIR_LEAF as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::LEAF_VALS);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(h4_ram::R_CUR_LEAF_LEN);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_b2_hash_val_slice");
    emit_store_indexed_from(&mut pb, h4_ram::NODE_H, h4_ram::H4_I0, ram::RET0);

    // Decode `LEAF_VALS` into `COSET_BUF[0..lane_len]`:
    pb.load_abs(h4_ram::R_CUR);
    pb.bne_imm(0, "whir_dec_ext");
    // `r == 0`: `γ`-combine 20 base columns into `COSET_BUF[0..lane_len]`:
    for u in 0..lane_len as u64 {
        pb.movi(0);
        pb.ext5_from_r0();
        pb.store_abs(h4_ram::COSET_BUF + u);
    }
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(h4_ram::H4_T1); // gamma_pow
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I1); // c = 0..20
    pb.label("whir_r0c_loop");
    pb.load_abs(h4_ram::H4_I1);
    pb.beq_imm(AIR_NUM_COLS as u64, "whir_dec_done");
    pb.scale_r0(lane_len as u8, 0);
    pb.store_r0_abs(h4_ram::H4_I2); // c * lane_len
    for u in 0..lane_len as u64 {
        pb.load_abs(h4_ram::H4_I2);
        pb.addi(h4_ram::LEAF_VALS + u);
        pb.mov_from_r0(1);
        pb.load_mem(0); // r0 = v
        pb.mov_from_r0(2);
        pb.load_abs(h4_ram::H4_T1); // E = gamma_pow
        pb.mov_to_r0(2);
        pb.ext5_mul_r0(); // gamma_pow * v
        pb.ext5_add_abs(h4_ram::COSET_BUF + u);
        pb.store_abs(h4_ram::COSET_BUF + u);
    }
    pb.load_abs(h4_ram::H4_T1);
    pb.ext5_mul_abs(h4_ram::BATCH_GAMMA);
    pb.store_abs(h4_ram::H4_T1);
    pb.load_abs(h4_ram::H4_I1);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I1);
    pb.jmp("whir_r0c_loop");

    // `r > 0`: unpack `lane_len` `Ext5` elements from `LEAF_VALS[0..5*lane_len]`:
    pb.label("whir_dec_ext");
    for u in 0..lane_len as u64 {
        let b = h4_ram::LEAF_VALS + 5 * u;
        pb.load_abs(b + 4);
        pb.ext5_from_r0();
        pb.store_abs(h4_ram::COSET_BUF + u);
        for limb in (0..4u64).rev() {
            pb.load_abs(b + limb);
            pb.mov_from_r0(2);
            pb.load_abs(h4_ram::COSET_BUF + u);
            pb.mov_to_r0(2);
            pb.ext5_mul_x_add_r0();
            pb.store_abs(h4_ram::COSET_BUF + u);
        }
    }
    pb.label("whir_dec_done");

    // Compute `x_base = 7 * omega_d^{bitrev(leaf_idx, log_leaves)}` -> `H4_T2` (scalar `Val`):
    pb.load_abs(h4_ram::H4_T0); // leaf_idx
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::R_CUR_LL);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_bitrev");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::ARG1); // exp
    pb.load_abs(h4_ram::R_CUR_OM);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_val_pow");
    pb.load_abs(ram::RET0);
    pb.scale_r0(GOLDILOCKS_GENERATOR as u8, 0);
    pb.store_r0_abs(h4_ram::H4_T2); // x_cur = x_base

    // Exact `k`-round odd-char `fold_coset_ext5`:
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
            let twiddle = omega_cur.exp_u64(exp).as_canonical_u64();
            pb.set_reg(2, twiddle);
            pb.load_abs(h4_ram::H4_T2);
            pb.mul_r(2);
            pb.scale_r0(2, 0); // r0 = 2 * x_pair
            pb.mov_from_r0(2);
            pb.read_wit_scalar();
            pb.store_r0_abs(h4_ram::H4_T3); // inv_2x
            pb.mul_r(2);
            pb.bne_imm(1, "fail");

            let v0 = h4_ram::COSET_BUF + (2 * i) as u64;
            let v1 = v0 + 1;
            pb.load_abs(v0);
            pb.ext5_add_abs(v1);
            pb.movi(INV_2_U64);
            pb.ext5_mul_r0();
            pb.store_abs(h4_ram::H4_T4); // f0
            pb.load_abs(v0);
            pb.ext5_sub_abs(v1);
            pb.store_abs(h4_ram::H4_T5); // v0 - v1
            pb.load_abs(h4_ram::H4_T3);
            pb.mov_from_r0(2);
            pb.load_abs(h4_ram::H4_T5);
            pb.mov_to_r0(2);
            pb.ext5_mul_r0(); // f1
            pb.ext5_sub_abs(h4_ram::H4_T4); // f1 - f0
            pb.ext5_mul_abs(h4_ram::ROUND_ALPHAS + s as u64);
            pb.ext5_add_abs(h4_ram::H4_T4);
            pb.store_abs(h4_ram::COSET_BUF + i as u64);
        }
        pb.load_abs(h4_ram::H4_T2);
        pb.mov_from_r0(2);
        pb.mul_r(2);
        pb.store_r0_abs(h4_ram::H4_T2);
    }
    emit_store_indexed_from(&mut pb, h4_ram::LEAF_FV_BY_SLOT, h4_ram::H4_I0, h4_ram::COSET_BUF);
    pb.load_abs(h4_ram::H4_T2);
    pb.ext5_from_r0();
    pb.store_abs(h4_ram::H4_T4);
    emit_store_indexed_from(&mut pb, h4_ram::LEAF_Y_BY_SLOT, h4_ram::H4_I0, h4_ram::H4_T4);

    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_u_loop");
    pb.label("whir_u_done");

    // Verify ALL `n_unique` leaves merge into the SINGLE root `CUR_ROOT_LIMBS`!
    pb.load_abs(h4_ram::H4_I3);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::R_CUR_LL);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(h4_ram::H4_I3);
    pb.store_r0_abs(h4_ram::OOD_PTS + 7);
    pb.jal("sub_verify_pruned_merkle_dag");

    // Map EVERY sampled query `qi = 0..R_CUR_Q` to its authenticated leaf slot `slot_id < n_unique`:
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_map_loop");
    pb.load_abs(h4_ram::R_CUR_Q);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "whir_map_done");
    pb.read_wit_scalar(); // slot_id
    pb.store_r0_abs(h4_ram::H4_T0);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(h4_ram::OOD_PTS + 7); // n_unique
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_assert_u32_lt");
    emit_load_indexed(&mut pb, h4_ram::NODE_IDX, h4_ram::H4_T0);
    pb.store_r0_abs(h4_ram::H4_T1);
    emit_load_indexed(&mut pb, h4_ram::QUERIES, h4_ram::H4_I0);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_T1);
    pb.bne(2, "fail");
    emit_load_indexed(&mut pb, h4_ram::LEAF_FV_BY_SLOT, h4_ram::H4_T0);
    pb.store_abs(h4_ram::H4_T2);
    emit_store_indexed_from(&mut pb, h4_ram::ROUND_FVS, h4_ram::H4_I0, h4_ram::H4_T2);
    emit_load_indexed(&mut pb, h4_ram::LEAF_Y_BY_SLOT, h4_ram::H4_T0);
    pb.store_abs(h4_ram::H4_T2);
    emit_store_indexed_from(&mut pb, h4_ram::ROUND_YS, h4_ram::H4_I0, h4_ram::H4_T2);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_map_loop");
    pb.label("whir_map_done");

    // Glue OOD + query claims (non-final) OR verify `horner(residual, y) == fv` (final)!
    pb.load_abs(h4_ram::R_CUR);
    pb.beq_imm((num_rounds - 1) as u64, "whir_r_final_horner");
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::COMB_RAND);
    pb.store_abs(h4_ram::CR_POW);
    for i in 0..ood_n {
        emit_store_indexed_from(&mut pb, h4_ram::GLUED_COEFF, h4_ram::GLUED_CNT, h4_ram::CR_POW);
        emit_store_indexed_from(&mut pb, h4_ram::GLUED_Y, h4_ram::GLUED_CNT, h4_ram::OOD_PTS + i);
        emit_store_indexed_from(&mut pb, h4_ram::GLUED_START, h4_ram::GLUED_CNT, h4_ram::R_CUR_FS);
        pb.load_abs(h4_ram::GLUED_CNT);
        pb.addi(1);
        pb.store_r0_abs(h4_ram::GLUED_CNT);
        pb.load_abs(h4_ram::CR_POW);
        pb.ext5_mul_abs(h4_ram::OOD_VALS + i);
        pb.ext5_add_abs(h4_ram::CLAIM);
        pb.store_abs(h4_ram::CLAIM);
        pb.load_abs(h4_ram::CR_POW);
        pb.ext5_mul_abs(h4_ram::COMB_RAND);
        pb.store_abs(h4_ram::CR_POW);
    }
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_gl_loop");
    pb.load_abs(h4_ram::R_CUR_Q);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "whir_gl_done");
    emit_store_indexed_from(&mut pb, h4_ram::GLUED_COEFF, h4_ram::GLUED_CNT, h4_ram::CR_POW);
    emit_load_indexed(&mut pb, h4_ram::ROUND_YS, h4_ram::H4_I0);
    pb.store_abs(h4_ram::H4_T0);
    emit_store_indexed_from(&mut pb, h4_ram::GLUED_Y, h4_ram::GLUED_CNT, h4_ram::H4_T0);
    emit_store_indexed_from(&mut pb, h4_ram::GLUED_START, h4_ram::GLUED_CNT, h4_ram::R_CUR_FS);
    pb.load_abs(h4_ram::GLUED_CNT);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::GLUED_CNT);
    emit_load_indexed(&mut pb, h4_ram::ROUND_FVS, h4_ram::H4_I0);
    pb.ext5_mul_abs(h4_ram::CR_POW);
    pb.ext5_add_abs(h4_ram::CLAIM);
    pb.store_abs(h4_ram::CLAIM);
    pb.load_abs(h4_ram::CR_POW);
    pb.ext5_mul_abs(h4_ram::COMB_RAND);
    pb.store_abs(h4_ram::CR_POW);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_gl_loop");
    pb.label("whir_gl_done");
    pb.movi(h4_ram::NEXT_ROOT_LIMBS);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::CUR_ROOT_LIMBS);
    pb.store_r0_abs(ram::ARG1);
    pb.jal("sub_copy_digest16");
    pb.jmp("whir_r_next");

    pb.label("whir_r_final_horner");
    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_fh_loop");
    pb.load_abs(h4_ram::R_CUR_Q);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "whir_r_next");
    pb.movi(h4_ram::RESIDUAL);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(res_len);
    pb.store_r0_abs(ram::ARG1);
    emit_load_indexed(&mut pb, h4_ram::ROUND_YS, h4_ram::H4_I0);
    pb.store_abs(ram::ARG2);
    pb.jal("sub_horner");
    emit_load_indexed(&mut pb, h4_ram::ROUND_FVS, h4_ram::H4_I0);
    pb.emit_assert_ext5_eq_abs(ram::RET0, "fail");
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_fh_loop");

    pb.label("whir_r_next");
    pb.load_abs(h4_ram::R_CUR);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::R_CUR);
    pb.jmp("whir_r_loop");
    pb.label("whir_r_done");

    // 3c. Tail `final_log_len` sumcheck rounds -> appended to `ALL_ALPHAS`:
    let fln = hop3_params.final_log_len;
    let tail_start = (num_rounds * k) as u64;
    for _ in 0..fln {
        pb.movi(2);
        pb.store_r0_abs(ram::ARG0);
        pb.load_abs(h4_ram::CLAIM);
        pb.store_abs(ram::ARG1);
        pb.jal("sub_whir_sumcheck_round");
        emit_store_indexed_from(&mut pb, h4_ram::ALL_ALPHAS, h4_ram::ALL_ALPHAS_LEN, ram::RET0);
        pb.load_abs(h4_ram::ALL_ALPHAS_LEN);
        pb.addi(1);
        pb.store_r0_abs(h4_ram::ALL_ALPHAS_LEN);
        pb.load_abs(ram::RET1);
        pb.store_abs(h4_ram::CLAIM);
    }

    // 3d. Terminal claim check: `total_w * mle_eval(RESIDUAL, tail_alphas) == CLAIM`!
    pb.movi(h4_ram::Z_WHIR);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(h4_ram::ALL_ALPHAS);
    pb.store_r0_abs(ram::ARG1);
    pb.movi(m_3 as u64);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_eq_eval");
    pb.load_abs(ram::RET0);
    pb.store_abs(h4_ram::H4_T0); // total_w

    pb.movi(0);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.label("whir_tw_loop");
    pb.load_abs(h4_ram::GLUED_CNT);
    pb.mov_from_r0(2);
    pb.load_abs(h4_ram::H4_I0);
    pb.beq(2, "whir_tw_done");
    emit_load_indexed(&mut pb, h4_ram::GLUED_Y, h4_ram::H4_I0);
    pb.store_abs(ram::ARG0);
    emit_load_indexed(&mut pb, h4_ram::GLUED_START, h4_ram::H4_I0);
    pb.store_r0_abs(h4_ram::H4_T1); // fold_start
    pb.addi(h4_ram::ALL_ALPHAS);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(h4_ram::H4_T1);
    pb.mov_from_r0(2);
    pb.movi(m_3 as u64);
    pb.sub_r(2);
    pb.store_r0_abs(ram::ARG2); // m_3 - fold_start
    pb.jal("sub_pow_weight_eval");
    emit_load_indexed(&mut pb, h4_ram::GLUED_COEFF, h4_ram::H4_I0);
    pb.ext5_mul_abs(ram::RET0);
    pb.ext5_add_abs(h4_ram::H4_T0);
    pb.store_abs(h4_ram::H4_T0);
    pb.load_abs(h4_ram::H4_I0);
    pb.addi(1);
    pb.store_r0_abs(h4_ram::H4_I0);
    pb.jmp("whir_tw_loop");
    pb.label("whir_tw_done");

    // In-place LSB multilinear fold of `RESIDUAL[0..2^fln]` over `ALL_ALPHAS[tail_start .. tail_start + fln]`:
    for s in 0..fln {
        let half = (1usize << (fln - 1 - s)) as u64;
        let lbl_fl = format!("whir_mle_l_{s}");
        let lbl_fd = format!("whir_mle_d_{s}");
        pb.movi(0);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.label(&lbl_fl);
        pb.load_abs(h4_ram::H4_I0);
        pb.beq_imm(half, &lbl_fd);
        pb.scale_r0(2, h4_ram::RESIDUAL);
        pb.store_r0_abs(h4_ram::H4_T3);
        pb.mov_from_r0(1);
        pb.load_mem(0);
        pb.store_abs(h4_ram::H4_T1); // v0
        pb.load_abs(h4_ram::H4_T3);
        pb.mov_from_r0(1);
        pb.load_mem(1); // v1
        pb.ext5_sub_abs(h4_ram::H4_T1);
        pb.ext5_mul_abs(h4_ram::ALL_ALPHAS + tail_start + s as u64);
        pb.ext5_add_abs(h4_ram::H4_T1);
        pb.store_abs(h4_ram::H4_T2);
        emit_store_indexed_from(&mut pb, h4_ram::RESIDUAL, h4_ram::H4_I0, h4_ram::H4_T2);
        pb.load_abs(h4_ram::H4_I0);
        pb.addi(1);
        pb.store_r0_abs(h4_ram::H4_I0);
        pb.jmp(&lbl_fl);
        pb.label(&lbl_fd);
    }

    // Final equality: `total_w * RESIDUAL[0] == CLAIM` -> `r0 = 1; HALT_ACCEPT`!
    pb.load_abs(h4_ram::H4_T0);
    pb.ext5_mul_abs(h4_ram::RESIDUAL);
    pb.emit_assert_ext5_eq_abs(h4_ram::CLAIM, "fail");
    pb.movi(1);
    pb.halt_accept();

    emit_h4_subroutines(&mut pb, "fail");
    emit_stdlib_subroutines_for_hop4(&mut pb, "fail");
    pb.emit_fail_trap("fail");

    let labels = pb.labels_snapshot();
    let prog = pb.finish();
    let prog_rom_digest_64 = compute_prog_rom_digest64(&prog);
    let mem_size = (h4_ram::CORE_EVAL_BASE + core_eval_cells + 32) as usize;
    assert!(mem_size <= 65536, "Hop 4 MicroVM RAM overflow: {mem_size}");
    CompiledHop4Program {
        prog,
        prog_rom_digest_64,
        mem_size,
        labels,
    }
}

/* ============================================================================
 * Witness Tape Encoder for `PROG_VERIFY_WHIR`
 * ============================================================================ */

fn push_digest16_scalars(out: &mut Vec<Val>, d: &Digest64) {
    for &w in d {
        out.push(Val::from_u64(w & 0xFFFF_FFFF));
        out.push(Val::from_u64(w >> 32));
    }
}

/// Parses `hop3_proof` (`F9 04`) and emits the exact `(wit_scalars, wit_ext5s)` witness tapes
/// consumed by `PROG_VERIFY_WHIR` (including every inverse witness and pruned Merkle merge step).
pub fn encode_hop4_witness_tapes(
    hop3_params: &WhirParams,
    hop3_rom: &Hop3RomSpec,
    inner_vk_digest_64: &Digest64,
    claim_digest_64: &Digest64,
    hop3_proof: &[u8],
) -> Result<(Vec<Val>, Vec<Ext5>), WireError> {
    hop3_params.validate()?;
    let (air_section, whir_body) = unpack_hop4_envelope(hop3_proof, HEADER_TRANSPARENT)?;
    let mut wit_s: Vec<Val> = Vec::new();
    let mut wit_e: Vec<Ext5> = Vec::new();

    // --- 1. Replay `air_section` to feed witness tapes in exact VM read order ---
    let m_3 = hop3_params.log_n;
    let m_hi = m_3 - 2;
    let mut hop3_pub_io = Vec::with_capacity(144);
    hop3_pub_io.extend_from_slice(HOP3_PUB_IO_DOMAIN);
    hop3_pub_io.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
    hop3_pub_io.extend_from_slice(&digest64_to_bytes(claim_digest_64));

    let air_init_seed = crate::hop4_air::build_air_init_seed(
        HEADER_TRANSPARENT,
        hop3_params,
        0,
        &hop3_pub_io,
    );
    let mut ch = WhirChallenger::new(&air_init_seed);
    let mut reader = ProofReader::new(&air_section, HEADER_TRANSPARENT)?;

    let root0 = reader.read_digest64()?;
    push_digest16_scalars(&mut wit_s, &root0);
    ch.observe_digest64(&root0);

    let alpha_lu = ch.sample_ext5();
    let beta_bus = ch.sample_ext5();

    // Inverse witnesses for all 19 `hop3_pub_rat` denominators:
    let mut all_tuples: Vec<SignedBusTuple> = Vec::new();
    all_tuples.extend(digest64_to_pub_io_tuples(0, inner_vk_digest_64));
    all_tuples.extend(digest64_to_pub_io_tuples(4, claim_digest_64));
    all_tuples.extend(micro_vm_boundary_tuples(
        &hop3_rom.prog_rom_digest_64,
        hop3_rom.rom_len,
        hop3_rom.mem_size,
    ));
    for (_mult, tup) in &all_tuples {
        let tag = tup[0].as_canonical_u64();
        let vals: Vec<Ext5> = tup[1..].iter().map(|&v| ext5_from_base(v)).collect();
        let den = alpha_lu - bus_fp(tag, &vals, beta_bus);
        if den == Ext5::ZERO {
            return Err(WireError::Hop4ConstraintMismatch);
        }
        wit_e.push(den.inverse());
    }

    // GKR layers:
    let v_den_0 = reader.read_ext5()?;
    wit_e.push(v_den_0);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den_0);
    let gkr_sched = gkr_layer_schedule(m_3 + 2);
    for &(l, step) in &gkr_sched {
        let _lam = ch.sample_ext5();
        let deg = if step == 2 { 5usize } else { 3usize };
        let arity = 1usize << step;
        for _ in 0..l {
            let coeffs = reader.read_ext5_vec(deg)?;
            wit_e.extend_from_slice(&coeffs);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &coeffs);
            let _alpha = ch.sample_ext5();
        }
        let children = reader.read_ext5_vec(2 * arity)?;
        wit_e.extend_from_slice(&children);
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &children);
        for _ in 0..step {
            let _b = ch.sample_ext5();
        }
    }

    // Outer AIR sumcheck:
    let _tau_hi = ch.sample_ext5_vec(m_hi);
    let _zeta = ch.sample_ext5();
    let _lam_num = ch.sample_ext5();
    let _lam_den = ch.sample_ext5();
    for _ in 0..m_hi {
        let coeffs = reader.read_ext5_vec(5)?;
        wit_e.extend_from_slice(&coeffs);
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &coeffs);
        let _a = ch.sample_ext5();
    }
    let flat112 = reader.read_ext5_vec(AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS)?;
    wit_e.extend_from_slice(&flat112);
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat112);

    // Shift-batching sumcheck:
    for _ in 0..7 {
        let _ = ch.sample_ext5();
    }
    let mut z_whir = Vec::with_capacity(m_3);
    for _ in 0..m_3 {
        let coeffs = reader.read_ext5_vec(2)?;
        wit_e.extend_from_slice(&coeffs);
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &coeffs);
        z_whir.push(ch.sample_ext5());
    }
    let targets = reader.read_ext5_vec(AIR_NUM_COLS)?;
    wit_e.extend_from_slice(&targets);
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &targets);
    reader.finish()?;

    // --- 2. Replay `whir_body` (`verify_whir_multi`) to feed witness tapes in exact VM read order ---
    let whir_seed = build_whir_multi_init_seed(
        HEADER_TRANSPARENT,
        &hop3_params.init_seed_scalars(0),
        &hop3_params.queries,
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
    let _ood0_pts = wch.sample_ext5_vec(hop3_params.ood_samples);
    let ood0_vals = wr.read_ext5_vec(hop3_params.ood_samples)?;
    for &yv in &ood0_vals {
        wit_e.push(yv);
        wch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let _comb_rand = wch.sample_ext5();

    let k = hop3_params.folding_factor;
    let lane_len = 1usize << k;
    let num_rounds = hop3_params.num_rounds();
    let mut cur_root = whir_root0;

    for r in 0..num_rounds {
        let log_leaves = hop3_params.log_leaves_at_round(r);
        let log_domain = hop3_params.log_domain_at_round(r);
        let is_final = r + 1 == num_rounds;

        for _ in 0..k {
            let c0 = wr.read_ext5()?;
            let c2 = wr.read_ext5()?;
            wit_e.push(c0);
            wit_e.push(c2);
            crate::sumcheck::observe_sumcheck_quad(&mut wch, c0, c2);
            let _a = wch.sample_ext5();
        }

        let next_root = if !is_final {
            let nr = wr.read_digest64()?;
            push_digest16_scalars(&mut wit_s, &nr);
            wch.observe_digest64(&nr);
            let _opts = wch.sample_ext5_vec(hop3_params.ood_samples);
            let ovals = wr.read_ext5_vec(hop3_params.ood_samples)?;
            for &yv in &ovals {
                wit_e.push(yv);
                wch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some(nr)
        } else {
            let res_len = 1usize << hop3_params.final_log_len;
            let res = wr.read_ext5_vec(res_len)?;
            wit_e.extend_from_slice(&res);
            wch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &res);
            None
        };

        if hop3_params.query_pow_bits > 0 {
            let nonce = wr.read_val()?;
            wit_s.push(nonce);
            wch.check_pow(hop3_params.query_pow_bits, nonce)?;
        }

        let queries = wch.sample_indices(log_leaves, hop3_params.queries[r]);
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

        // Unique leaves:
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
                    let coeffs = p3_field::BasedVectorSpace::<Val>::as_basis_coefficients_slice(&e);
                    wit_s.extend_from_slice(coeffs);
                }
            }
            // Push `inv_2x` witnesses for every coset fold step:
            let mut x_cur = coset_base_point(*pos, log_leaves, log_domain);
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
                    let x_pair = x_cur * omega_cur.exp_u64(exp);
                    let inv_2x = (x_pair + x_pair).inverse();
                    wit_s.push(inv_2x);
                }
                x_cur = x_cur.square();
            }
        }

        // Pruned Merkle DAG merges:
        wit_s.push(Val::from_u64(trace.merges.len() as u64));
        for (next_node_slot, m) in (n_unique..).zip(trace.merges.iter()) {
            if m.left_computed && m.right_computed {
                let sa = slot_of_pos[&(m.level, m.left_idx)];
                let sb = slot_of_pos[&(m.level, m.right_idx)];
                wit_s.push(Val::ZERO); // kind = 0
                wit_s.push(Val::from_u64(sa as u64));
                wit_s.push(Val::from_u64(sb as u64));
            } else if m.left_computed {
                let sa = slot_of_pos[&(m.level, m.left_idx)];
                wit_s.push(Val::ONE); // kind = 1
                wit_s.push(Val::from_u64(sa as u64));
                push_digest16_scalars(&mut wit_s, &m.right_digest);
            } else {
                let sa = slot_of_pos[&(m.level, m.right_idx)];
                wit_s.push(Val::from_u64(2)); // kind = 2
                wit_s.push(Val::from_u64(sa as u64));
                push_digest16_scalars(&mut wit_s, &m.left_digest);
            }
            slot_of_pos.insert((m.level + 1, m.parent_idx), next_node_slot);
        }
        let root_slot = slot_of_pos[&(log_leaves, 0)];
        wit_s.push(Val::from_u64(root_slot as u64));

        // Query -> unique leaf slot mapping:
        for &q_idx in &queries {
            let slot_id = slot_of_pos[&(0, q_idx)];
            wit_s.push(Val::from_u64(slot_id as u64));
        }

        if let Some(nr) = next_root {
            let _shift_rand = wch.sample_ext5();
            cur_root = nr;
        }
    }

    // Tail sumcheck:
    for _ in 0..hop3_params.final_log_len {
        let c0 = wr.read_ext5()?;
        let c2 = wr.read_ext5()?;
        wit_e.push(c0);
        wit_e.push(c2);
        crate::sumcheck::observe_sumcheck_quad(&mut wch, c0, c2);
        let _a = wch.sample_ext5();
    }
    wr.finish()?;

    Ok((wit_s, wit_e))
}

/* ============================================================================
 * `Hop4WhirVerAir` (`AirSpec` Implementation & Bound Envelope Prover/Verifier)
 * ============================================================================ */

/// Unforgeable `Hop 4` `verifyTransparentMulti` AIR specification (`CoreChipAir` v2 Micro-VM).
#[derive(Clone, Debug)]
pub struct Hop4WhirVerAir {
    pub hop3_params: WhirParams,
    pub hop3_rom: Hop3RomSpec,
    pub compiled: CompiledHop4Program,
    pub inner_vk_digest_64: Digest64,
    pub claim_digest_64: Digest64,
    pub hop3_vk_digest_64: Digest64,
}

impl Hop4WhirVerAir {
    /// Constructs a `Hop 4` AIR spec for the given `(hop3_params, hop3_rom)` and statement digests.
    pub fn new(
        hop3_params: WhirParams,
        hop3_rom: Hop3RomSpec,
        inner_vk_digest_64: Digest64,
        claim_digest_64: Digest64,
    ) -> Self {
        let hop3_vk_digest_64 = compute_hop3_vk_digest64(&hop3_params, &inner_vk_digest_64);
        let compiled = build_prog_verify_whir(&hop3_params, &hop3_rom);
        Self {
            hop3_params,
            hop3_rom,
            compiled,
            inner_vk_digest_64,
            claim_digest_64,
            hop3_vk_digest_64,
        }
    }

    /// Canonical `208 B` `Hop 4` public input bytes
    /// (`b"ix/whir/hop4/v2\0" || innerVkDigest64 || claimDigest64 || hop3VkDigest64`).
    pub fn encode_pub_io_bytes(
        inner_vk_digest_64: &Digest64,
        claim_digest_64: &Digest64,
        hop3_vk_digest_64: &Digest64,
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(208);
        out.extend_from_slice(HOP4_PUB_IO_DOMAIN);
        out.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
        out.extend_from_slice(&digest64_to_bytes(claim_digest_64));
        out.extend_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
        out
    }

    /// Executes **100% of `PROG_VERIFY_WHIR`** in the authenticated `MicroVM` over `hop3_proof`
    /// and compiles the complete trace into `C = 20` columns of length `2^hop4_log_n`.
    /// Rejects any invalid/tampered/skipped `hop3_proof` fail-closed!
    pub fn build_witness_trace(
        &self,
        hop3_proof: &[u8],
        hop4_log_n: usize,
    ) -> Result<Vec<Vec<Val>>, WireError> {
        let (wit_s, wit_e) = encode_hop4_witness_tapes(
            &self.hop3_params,
            &self.hop3_rom,
            &self.inner_vk_digest_64,
            &self.claim_digest_64,
            hop3_proof,
        )?;
        let mut pub_io_map = BTreeMap::new();
        for (base, dig) in [
            (0u64, &self.inner_vk_digest_64),
            (4u64, &self.claim_digest_64),
            (8u64, &self.hop3_vk_digest_64),
        ] {
            for k in 0..4u64 {
                let w0 = dig[2 * k as usize];
                let w1 = dig[2 * k as usize + 1];
                pub_io_map.insert(
                    base + k,
                    [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32],
                );
            }
        }
        let max_steps = (1usize << (hop4_log_n - 2)).min((1usize << 24) - 2);
        let trace = run_micro_vm(
            &self.compiled.prog,
            &pub_io_map,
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
        let avail = (1usize << (hop4_log_n - 2)) - crate::gadgets::XOR_LUT_MACRO_ROWS;
        if needed > avail {
            return Err(WireError::InvalidParams(
                "Hop 4 trace exceeds 2^hop4_log_n compute macro-row capacity",
            ));
        }
        Ok(compile_micro_vm_trace_to_air(
            &self.compiled.prog,
            &trace,
            hop4_log_n,
        ))
    }
}

impl AirSpec for Hop4WhirVerAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        Self::encode_pub_io_bytes(
            &self.inner_vk_digest_64,
            &self.claim_digest_64,
            &self.hop3_vk_digest_64,
        )
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        let mut out = Vec::with_capacity(23);
        out.extend(digest64_to_pub_io_tuples(0, &self.inner_vk_digest_64));
        out.extend(digest64_to_pub_io_tuples(4, &self.claim_digest_64));
        out.extend(digest64_to_pub_io_tuples(8, &self.hop3_vk_digest_64));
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

/* ============================================================================
 * Bound `WhirEnvelopeHeaderV2` (`141 B`, `< 512,000 B`) Prover & Verifier
 * ============================================================================ */

/// Resolves the canonical production `Hop 3` `WhirParams` for a `Hop3Tier`.
pub fn hop3_params_for_tier(tier: Hop3Tier) -> WhirParams {
    match tier {
        Hop3Tier::Shard1 => WhirParams::hop3_v7_j_1sh(28),
        Hop3Tier::Shards5 => WhirParams::hop3_v7_j_5sh(28),
        Hop3Tier::Shards8 => WhirParams::hop3_v7_j_8sh(28),
    }
}

/// Resolves the canonical production `Hop 4` `WhirParams` for `(is_zk, preset)`.
pub fn hop4_params_for_preset(is_zk: bool, preset: WhirEnvelopePreset) -> WhirParams {
    match (is_zk, preset) {
        (true, WhirEnvelopePreset::V7J) => WhirParams::hop4_v7_j_zk(32),
        (true, WhirEnvelopePreset::Cdhz25) => WhirParams::hop4_cdhz25_zk(34),
        (false, WhirEnvelopePreset::V7J) => WhirParams::hop4_v7_j_transparent(28),
        (false, WhirEnvelopePreset::Cdhz25) => WhirParams::hop4_cdhz25_transparent(28),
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
    if envelope.len() >= WHIR_MAX_ENVELOPE_BYTES {
        return Err(WireError::EnvelopeOversized {
            size: envelope.len(),
            cap: WHIR_MAX_ENVELOPE_BYTES,
        });
    }
    stats.total_bytes = envelope.len();
    Ok((envelope, root0, stats))
}

/// Proves a bound `Hop 4` hiding `F9 05` ZK envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4Proof`,
/// strictly `< 512,000 B`) verifying `hop3_proof`, with optional deterministic `zk_seed` (P2-1!).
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

/// Verifies a bound `Hop 4` `WhirEnvelopeHeaderV2` envelope (`141 B` header + inner `F9 04`/`F9 05`
/// proof), strictly enforcing `< 512,000 B`, `envelopeVersion == 2`, exact `(innerVkDigest64,
/// claimDigest64, hop3VkDigest64, progRomDigest64)` binding, and full `Hop 4` AIR + `4`-ary GKR + WHIR.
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
    let hop4_params = custom_hop4_params
        .cloned()
        .unwrap_or_else(|| hop4_params_for_preset(hdr.is_zk(), hdr.preset));
    if hop4_params.log_n != hdr.log_n as usize
        || hop4_params.num_cols != hdr.num_cols as usize
        || hop4_params.query_pow_bits != hdr.query_pow_bits as usize
    {
        return Err(WireError::InvalidEnvelope(
            "envelope header geometry disagrees with Hop 4 WhirParams",
        ));
    }

    let air = Hop4WhirVerAir::new(
        hop3_params,
        hop3_rom,
        hdr.inner_vk_digest_64,
        hdr.claim_digest_64,
    );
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gadgets::{CoreChipAir, verify_air_trace_locally};
    use crate::hop3_v7_aggr_air::Hop3V7AggrAir;
    use crate::micro_vm::estimate_micro_vm_macro_rows;

    /// Fast ~2s standalone smoke test of `Hop 4` (`PROG_VERIFY_WHIR`) verifying a genuine
    /// `CoreChipAir` v2 transparent proof (`log_n = 17`), checking Micro-VM acceptance,
    /// ROM size, macro-row budget, and 100% local AIR + LogUp balance!
    #[test]
    fn hop4_micro_vm_fast_smoke() {
        let mut pb3 = ProgramBuilder::new();
        pb3.emit_prologue();
        pb3.emit_read_pub_digest64(0, 128);
        pb3.emit_read_pub_digest64(4, 144);
        pb3.movi(1);
        pb3.halt_accept();
        let prog3 = pb3.finish();
        let prog3_dig = compute_prog_rom_digest64(&prog3);
        let mem_size = 160usize;
        let fake_vk = WhirDomain::TxInit.hash_digest64(b"h4-smoke-vk");
        let fake_claim = WhirDomain::TxInit.hash_digest64(b"h4-smoke-claim");
        let mut pub_io3 = BTreeMap::new();
        for (base, d) in [(0u64, &fake_vk), (4u64, &fake_claim)] {
            for k in 0..4u64 {
                let w0 = d[2 * k as usize];
                let w1 = d[2 * k as usize + 1];
                pub_io3.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
            }
        }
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
            prove_air_transparent(&h3_air, &h3_params, &cols3, WhirBackend::Cpu, None);
        verify_air_transparent(&h3_air, &h3_params, &h3_proof).unwrap();

        let h3_rom = Hop3RomSpec {
            prog_rom_digest_64: prog3_dig,
            rom_len: prog3.len(),
            mem_size,
            enforce_cdhz25_floor: false,
        };
        let compiled_h4 = build_prog_verify_whir(&h3_params, &h3_rom);
        let (wit_s, wit_e) =
            encode_hop4_witness_tapes(&h3_params, &h3_rom, &fake_vk, &fake_claim, &h3_proof)
                .unwrap();
        let hop3_vk = compute_hop3_vk_digest64(&h3_params, &fake_vk);
        let mut pub_io4 = BTreeMap::new();
        for (base, d) in [(0u64, &fake_vk), (4u64, &fake_claim), (8u64, &hop3_vk)] {
            for k in 0..4u64 {
                let w0 = d[2 * k as usize];
                let w1 = d[2 * k as usize + 1];
                pub_io4.insert(base + k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
            }
        }
        let tr4 = match run_micro_vm(
            &compiled_h4.prog,
            &pub_io4,
            &wit_s,
            &wit_e,
            compiled_h4.mem_size,
            1 << 22,
        ) {
            Ok(tr) => tr,
            Err(msg) => {
                let mut extra = String::new();
                for tag in ["last_jump_pc=", "caller_ra=", "at pc="] {
                    if let Some(rest) = msg.split(tag).nth(1)
                        && let Some(num_str) = rest.split([',', ')', ' ']).next()
                        && let Ok(pc_v) = num_str.parse::<usize>()
                    {
                        extra.push_str(&format!(" {tag}{:?}", compiled_h4.nearest_label(pc_v)));
                    }
                }
                panic!("Hop 4 smoke failed: {msg} ({extra})");
            }
        };
        assert_eq!(tr4.wit_scalars_consumed, wit_s.len());
        assert_eq!(tr4.wit_ext5s_consumed, wit_e.len());
        let macro_rows = estimate_micro_vm_macro_rows(&compiled_h4.prog, &tr4);
        let mut h4_log_n = 18usize;
        while (1usize << (h4_log_n - 2)) - crate::gadgets::XOR_LUT_MACRO_ROWS < macro_rows {
            h4_log_n += 1;
        }
        eprintln!(
            "[Hop 4 smoke m3=17] rom_len={}, mem_size={}, steps={}, coproc={}, macro_rows={}, log_n={}",
            compiled_h4.prog.len(),
            compiled_h4.mem_size,
            tr4.steps.len(),
            tr4.coproc_events.len(),
            macro_rows,
            h4_log_n
        );
        assert!(h4_log_n <= 23, "Hop 4 smoke overflowed log_n=23: {macro_rows}");

        let h4_air = Hop4WhirVerAir::new(h3_params, h3_rom, fake_vk, fake_claim);
        let cols4 = compile_micro_vm_trace_to_air(&compiled_h4.prog, &tr4, h4_log_n);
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
        verify_air_trace_locally(&h4_air, &cols4, h4_log_n, zeta, alpha, beta)
            .expect("Hop 4 CoreChipAir v2 trace MUST pass 100% local AIR + LogUp verification!");
    }
}
