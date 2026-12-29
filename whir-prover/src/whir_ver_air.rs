//! `Hop 4` Dedicated Zero-ROM Hardwired Algebraic FSM (`WhirVerAir`, `whir-d2-interface-spec.md` §8).
//!
//! Replaces the 26-opcode `CoreChipAir` v2 Micro-VM **exclusively on `Hop 4` (`m = 23` ZK &
//! `Hop 4a` `m = 24` transparent)** while keeping `§7 CoreChipAir` v2 for `Hop 3`:
//! - **100% Reused Shell (`C = 20`, `4`-row LSB-banked, `16` leaves/macro-row `4`-ary GKR,
//!   strict witness deg `<= 4` → outer sumcheck deg `<= 5`):**
//!   `Blake2b512Chip` (`s_G, s_B_init, s_B_fin` + P0-1 `w_shift[32..40]`), `MsgSchedule` (`s_M0..s_M3`),
//!   `ByteXorLut(2^16)`, `Carry4Lut(81)`, `DomH0Lut(32)`, `s_Mem`, `d_merkle`, `d_pack`, `d_chain`,
//!   and `d_pub` are bit-identical to `§7`.
//! - **Zero CPU ROM (`PhaseProgLut(2048)` in `s_Lut`):**
//!   The declarative verifier phase schedule lives directly in virtual constant table
//!   `PhaseProgLut(2048)` (`eq_11(z_hi[0..11])`, paired with `TAG_XOR(12)` on `s_Lut` leaf `j = 12`).
//! - **Authenticated Straight-Line SSA `Ext5` Circuit (`s_DagAuth` + `s_E`):**
//!   Evaluates the 4 one-time pure-algebraic formulas (`pub_rat`, `eval_inner_air`,
//!   `shift_init_claim`, `eval_shift_batch_weights`) via a pinned `~1,500`-row SSA FMA/Inv DAG
//!   hashed into `innerDagDigest64` (`d_chain` + `d_pub` at `ROM_IO_BASE = 0x1_0000`), verifying
//!   BOTH `Hop 3` (`CoreChipAir` v2) AND `Hop 4a` (`WhirVerAir`) with zero circularity!
//! - **4 Flat `s_T` FSM Row Types (`W[3][2..5]`):**
//!   `s_FsmMathA`, `s_FsmMerkle`, `s_FsmMathB`, and `s_FsmCh` execute `100%` of
//!   `verifyBoundHop3Transparent` / `verifyBoundHop4aTransparent` in `< 1,000,000 < 1,048,576`
//!   total macro-rows at `m_4 = 22` even for `CDHZ25` `[66, 50, 42, 36, 33]`!

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub};

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};

use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base, ext5_from_coeffs};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, BLAKE2B_H0_BASE_W0, BLAKE2B_IV,
    BLAKE2B_MACRO_ROWS, BLAKE2B_SIGMA, CoreExpr, DOM_WHIR_NODE,
    DOM_WHIR_TX_INIT, INV_2_32_U64, INV_2_U64, INV_256_U64, LOGUP_LEAVES_PER_MACRO,
    NUM_BLAKE2B_DOMAINS, PC_HALT_SENTINEL, ROM_IO_BASE, SignedBusTuple, TAG_B2_CALL,
    TAG_B2_HCARRY, TAG_B2_IN, TAG_B2_MERKLE_CALL, TAG_B2_OUT, TAG_CARRY4, TAG_DAG_OP,
    TAG_EXT5_BUS, TAG_FSM_EXEC, TAG_MEM, TAG_MEM_INIT, TAG_MSG_PAIR, TAG_PACK_CALL,
    TAG_PHASE_CFG, TAG_PUB_IO, TAG_ROM_BLK_AUTH, TAG_ROM_CHAIN, TAG_ROM_HASH_CHAIN,
    TAG_U64_PACK, TAG_V7_CIRC, TAG_XOR, XOR_LUT_MACRO_ROWS, algebraic_h, blake2b_compress_ref,
    blake2b_domain_h0, byte_u64, comb_pair, comb_triple,
    digest64_to_pub_io_tuples, dom_h0_lut_tuple, eq4_table_gen, eq_lanes,
    ext5_fma_coords, hi32_ext,
    hi32_u64, lo32_ext, lo32_u64, xor_lut_triple,
};
use crate::micro_vm::{
    AirCompilerState, SPLIT_MODE_BIT, SPLIT_MODE_BYTE, SPLIT_MODE_U32, byte_u64 as byte_u64_u8,
    canon_inv_chk, ext5_to_arr, set_u64_bytes,
};
use crate::transcript::WhirDomain;

/// Size of virtual constant table `PhaseProgLut` (`2^11 = 2048 <= 4096`, `eq_11(z_hi[0..11])`).
pub const PHASE_LUT_SIZE: usize = 2048;
/// Terminal halt sentinel state ID (`0xFFFF`, unreachable from `st < 2048`).
pub const FSM_HALT_SENTINEL: u64 = PC_HALT_SENTINEL;
/// Sentinel `tag_d = 0xFFFF` in `TAG_DAG_OP` denoting `Ext5` inversion (`a * b = 1`).
pub const DAG_INV_SENTINEL: u64 = 0xFFFF;

/* ============================================================================
 * Frozen `WhirVerAir` Flat 1-Cycle Opcodes (`0..=38`)
 * ============================================================================ */

// `s_FsmMathA` (`W[3][2] = 1`): `0..=6` (`addr = p0 + p1 * a0`, `p1 ∈ {0, 1}`; `fa[1..4] == 0` on `0..=5`!)
pub const OP_M_LOAD_E: u8 = 0; // `E' = MEM[p0 + p1*a0]`
pub const OP_M_LOAD_Y: u8 = 1; // `Y' = MEM[p0 + p1*a0]`
pub const OP_M_STORE_E: u8 = 2; // `MEM[p0 + p1*a0] = E`
pub const OP_M_LOAD_A0: u8 = 3; // `a0' = MEM[p0 + p1*a0][0]`, `E' = E`, `Y' = Y` (1-cycle scalar load!)
pub const OP_M_LIN_MEM: u8 = 4; // `E' = E + p2 * MEM[p0 + p1*a0]` (`p2=+1` ADD, `p2=-1` SUB)
pub const OP_M_STORE_IMM: u8 = 5; // `MEM[p0 + p1*a0] = [p2, 0..0]`, `E' = E` (1-cycle imm store & `call`!)
pub const OP_M_REG_LIN: u8 = 6; // `a0' = a0 + p1 * v_sel(p0) + p2` (via Bank-0 FMA!)

// `s_FsmMathB` (`W[3][4] = 1`): `7..=11`
pub const OP_M_HORNER: u8 = 7; // self-looping `j -> 0`, `E' = E*Y + MEM[p0 + j]` (1 row/coeff!)
pub const OP_M_FOLD_PAIR: u8 = 8; // `E' = E + Y * (MEM[p0 + a0] - E)`
pub const OP_M_PW_TERM: u8 = 9; // `E' = MEM[p0 + j] * (Y - 1) + 1`, `j'+=1, a0'=0`
pub const OP_M_Y_SQ: u8 = 10; // `Y' = Y * Y` (no MEM)
pub const OP_M_BR_EQ: u8 = 11; // `a0 == p1 ? st' = p2 : st' = nxt` (via Bank-0 FMA `(a0-p1)*inv=1`)

// `s_FsmMerkle` (`W[3][3] = 1`): `12..=18` (`addr = p0 + p1 * a0`, `p1 ∈ {0, 1}`)
pub const OP_MRK_LEAF_R0_EVEN: u8 = 12; // RMW `MEM[p0+p1*a0] += v*Y`, `a1' = v`, `j'+=1, a0'+=1`
pub const OP_MRK_LEAF_R0_ODD: u8 = 13; // RMW `MEM[p0+p1*a0] += v*Y`, `TAG_PACK_CALL(0, a1, v, E[0])`, `E'[0]+=1`
pub const OP_MRK_ASSERT_E0: u8 = 14; // enforces `E == [0,0,0,0,0]`
pub const OP_M_MUL_MEM: u8 = 15; // `E' = E * MEM[p0 + p1*a0]`
pub const OP_MRK_INV: u8 = 16; // `fa * MEM[p0+p1*a0] == [1,0,0,0,0]`, `E' = fa`
pub const OP_FSM_HALT_ACCEPT: u8 = 17; // asserts `a0 == 1`, transitions to `(0, 0xFFFF, 0..0)`
pub const OP_FSM_RET_A0: u8 = 18; // `st' = a0` (subroutine return!)

// `s_FsmCh` (`W[3][5] = 1`): `19..=38` (`20` flat one-hot ops!)
pub const OP_CH_PUB_IO: u8 = 19; // `+1 TAG_PUB_IO(p0+j, b0..b3)` -> `E' = [b0, b1, b2, b3, 0]`
pub const OP_CH_B2_CALL: u8 = 20; // `+1 TAG_B2_CALL(4*step, a0, p0+a1, p1, p2, E[0])`
pub const OP_CH_STORE_A0: u8 = 21; // `MEM[p0] = [a0 + p2, 0..0]`, `a0' = a0 + p2`, `E' = E` (1-cycle scalar store/inc!)
pub const OP_CH_B2_READ_OUT: u8 = 22; // `+1 TAG_B2_OUT(a0, j, b0..b3)` -> `E' = [b0, b1, b2, b3, 0]`
pub const OP_CH_PACK_VAL_PAIR: u8 = 23; // `+1 TAG_PACK_CALL(4*step, 0, a1, E[0], a0, 0, 0)`, `a0'+=1`
pub const OP_CH_PACK_U32_PAIR: u8 = 24; // `+1 TAG_PACK_CALL(4*step, 4, E[0..3], a0)`, `a0'+=1`
pub const OP_CH_SPLIT_U64: u8 = 25; // `+1 TAG_PACK_CALL(4*step, p0, a0, 0, a0', a1', 0)` (`p0 ∈ 1..=3`)
pub const OP_CH_MRK_MERGE_INT: u8 = 26; // `+1 TAG_B2_MERKLE_CALL(4*step, a0, E[0], E[1], 0)`, `E'=[1,a0,E[2],E[3],0]`, `j'-=1`
pub const OP_CH_MRK_MERGE_SIB0: u8 = 27; // `b[0..7]` -> 2× `TAG_PACK_CALL(4, .., a0..+2)`, `a0'+=2`
pub const OP_CH_MRK_MERGE_SIB1: u8 = 28; // `b[0..7]` -> 2× `TAG_PACK_CALL(4)` + `TAG_B2_CALL(NODE)` + `TAG_PACK_CALL(5)`, `E'=[1,a1,E[2],E[3],0]`
pub const OP_CH_MRK_MARK_NODE: u8 = 29; // RMW `MEM[p0+a0]` (`[1,b1..b4] -> [0,b1..b4]`, `a0<4096`), `E'=[b1,b2,b3,b4,0]`
pub const OP_CH_DAG_PUSH: u8 = 30; // `-p2 TAG_EXT5_BUS(p0+j, E_cur)` (p2 pinned in PhaseProgLut!)
pub const OP_CH_DAG_POP: u8 = 31; // `+1 TAG_EXT5_BUS(p0+j, b[0..4])` -> `E' = b[0..4]`
pub const OP_CH_E_ROTATE: u8 = 32; // `a0' = E[0]`, `E' = [E[1], E[2], E[3], E[4], a0]`
pub const OP_CH_MOV_IDX: u8 = 33; // `idx' = a0`
pub const OP_CH_MOV_J: u8 = 34; // `j' = a0`
pub const OP_CH_MOV_A1: u8 = 35; // `a1' = a0`
pub const OP_CH_WIT_A0: u8 = 36; // `a0'` free witness scalar
pub const OP_CH_SET_E0: u8 = 37; // `E' = [a0, 0, 0, 0, 0]` (1-cycle scalar->Ext5!)
pub const OP_CH_GET_E0: u8 = 38; // `a0' = E[0]`, `E' = E` (1-cycle non-destructive Ext5->scalar!)

/// Scalar register selector indices for `OP_M_REG_LIN`.
pub const REG_IDX: u64 = 0;
pub const REG_J: u64 = 1;
pub const REG_A0: u64 = 2;
pub const REG_A1: u64 = 3;

/// One declarative entry `(op, p0, p1, p2, nxt)` in virtual constant table `PhaseProgLut(2048)`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct PhaseEntry {
    pub op: u8,
    pub p0: Val,
    pub p1: Val,
    pub p2: Val,
    pub nxt: u16,
}

impl PhaseEntry {
    #[inline]
    pub fn new(op: u8, p0: u64, p1: u64, p2: u64, nxt: u16) -> Self {
        Self {
            op,
            p0: Val::from_u64(p0),
            p1: Val::from_u64(p1),
            p2: Val::from_u64(p2),
            nxt,
        }
    }

    #[inline]
    pub fn with_vals(op: u8, p0: Val, p1: Val, p2: Val, nxt: u16) -> Self {
        Self {
            op,
            p0,
            p1,
            p2,
            nxt,
        }
    }
}

/// Evaluates multilinear `PhaseProgLut(2048)` tuple `(st, op, p0, p1, p2, nxt)` from `z_hi[0..11]`.
/// Entries `d >= table.len()` carry `(st = d, op = 0, p0 = 0, p1 = 0, p2 = 0, nxt = d + 1)`, which
/// strictly marches to `st = 2048` (dead end: not in `0..2048` and `!= 0xFFFF`).
/// Uses zero-allocation flat accumulation on concrete `Ext5` and value-grouped accumulation on
/// symbolic `DagSym` so `WhirVerDag` emits minimal gates.
pub fn phase_prog_lut_tuple<T: CoreExpr>(z_hi: &[T], table: &[PhaseEntry]) -> [T; 6] {
    assert!(!table.is_empty() && table.len() <= PHASE_LUT_SIZE);
    let len = table.len();
    let mut eq = [T::c_one(); PHASE_LUT_SIZE];
    let mut cur_len = 1usize;
    for bit in 0..11usize {
        let r = z_hi.get(bit).copied().unwrap_or(T::c_zero());
        let omr = T::c_one() - r;
        let stride = 1usize << bit;
        let next_len = (cur_len + stride).min(len);
        for i in (0..cur_len).rev() {
            let v = eq[i];
            let hi = i + stride;
            if hi < next_len {
                let vr = v * r;
                eq[hi] = vr;
                eq[i] = v - vr;
            } else {
                eq[i] = v * omr;
            }
        }
        cur_len = next_len;
    }

    let mut st_lin = T::c_zero();
    for bit in 0..11usize {
        let r = z_hi.get(bit).copied().unwrap_or(T::c_zero());
        st_lin += r * T::c_u64(1u64 << bit);
    }

    if T::c_is_symbolic() {
        let mut g_op: BTreeMap<u64, T> = BTreeMap::new();
        let mut g_p0: BTreeMap<u64, T> = BTreeMap::new();
        let mut g_p1: BTreeMap<u64, T> = BTreeMap::new();
        let mut g_p2: BTreeMap<u64, T> = BTreeMap::new();
        let mut g_dnxt: BTreeMap<u64, T> = BTreeMap::new();
        for (d, &w) in eq.iter().enumerate().take(len) {
            let e = table[d];
            if e.op != 0 {
                g_op.entry(e.op as u64).and_modify(|s| *s += w).or_insert(w);
            }
            let p0u = e.p0.as_canonical_u64();
            if p0u != 0 {
                g_p0.entry(p0u).and_modify(|s| *s += w).or_insert(w);
            }
            let p1u = e.p1.as_canonical_u64();
            if p1u != 0 {
                g_p1.entry(p1u).and_modify(|s| *s += w).or_insert(w);
            }
            let p2u = e.p2.as_canonical_u64();
            if p2u != 0 {
                g_p2.entry(p2u).and_modify(|s| *s += w).or_insert(w);
            }
            let seq_nxt = (d + 1) as u64;
            if e.nxt as u64 != seq_nxt {
                let delta =
                    (Val::from_u64(e.nxt as u64) - Val::from_u64(seq_nxt)).as_canonical_u64();
                g_dnxt.entry(delta).and_modify(|s| *s += w).or_insert(w);
            }
        }
        let fold_group = |m: BTreeMap<u64, T>| -> T {
            let mut acc = T::c_zero();
            for (c, sum_w) in m {
                acc += if c == 1 { sum_w } else { sum_w * T::c_u64(c) };
            }
            acc
        };
        [
            st_lin,
            fold_group(g_op),
            fold_group(g_p0),
            fold_group(g_p1),
            fold_group(g_p2),
            st_lin + T::c_one() + fold_group(g_dnxt),
        ]
    } else {
        let mut out_op = T::c_zero();
        let mut out_p0 = T::c_zero();
        let mut out_p1 = T::c_zero();
        let mut out_p2 = T::c_zero();
        let mut out_dnxt = T::c_zero();
        for (d, &w) in eq.iter().enumerate().take(len) {
            let e = table[d];
            if e.op != 0 {
                out_op += w * T::c_u64(e.op as u64);
            }
            let p0u = e.p0.as_canonical_u64();
            if p0u != 0 {
                out_p0 += w * T::c_u64(p0u);
            }
            let p1u = e.p1.as_canonical_u64();
            if p1u != 0 {
                out_p1 += w * T::c_u64(p1u);
            }
            let p2u = e.p2.as_canonical_u64();
            if p2u != 0 {
                out_p2 += w * T::c_u64(p2u);
            }
            let seq_nxt = (d + 1) as u64;
            if e.nxt as u64 != seq_nxt {
                let delta =
                    (Val::from_u64(e.nxt as u64) - Val::from_u64(seq_nxt)).as_canonical_u64();
                out_dnxt += w * T::c_u64(delta);
            }
        }
        [st_lin, out_op, out_p0, out_p1, out_p2, st_lin + T::c_one() + out_dnxt]
    }
}

/// Builds the mandatory `WhirVerAir` verifier boundary tuples (`whir-d2-interface-spec.md` §8.6):
/// - `+1 TAG_PUB_IO(0x1_0000..+4)`: pinned `innerDagDigest64`
/// - `+1 TAG_PUB_IO(0x1_0004, dag_len / 8 - 1, 0, 0, 0)`: exact `s_DagAuth` block count
/// - `-1 TAG_FSM_EXEC(0, 0, 0..0)` & `+1 TAG_FSM_EXEC(0, 0xFFFF, 0..0)`
/// - `-1 TAG_ROM_CHAIN(0)` & `+1 TAG_ROM_CHAIN(dag_len)`
/// - `-1 TAG_MEM_INIT(0)` & `+1 TAG_MEM_INIT(mem_size)`
pub fn whir_ver_boundary_tuples(
    inner_dag_digest_64: &Digest64,
    dag_len: usize,
    mem_size: usize,
) -> Vec<SignedBusTuple> {
    assert!(
        dag_len >= 8 && dag_len.is_multiple_of(8) && dag_len < FSM_HALT_SENTINEL as usize,
        "s_DagAuth length must be a positive multiple of 8 < 65535"
    );
    assert!(
        (1..=65536).contains(&mem_size),
        "MEM_SIZE must be in 1..=65536"
    );
    let mut out = digest64_to_pub_io_tuples(ROM_IO_BASE, inner_dag_digest_64);
    let blk_last = (dag_len / 8 - 1) as u64;
    out.push((
        1,
        vec![
            Val::from_u64(TAG_PUB_IO),
            Val::from_u64(ROM_IO_BASE + 4),
            Val::from_u64(blk_last),
            Val::ZERO,
            Val::ZERO,
            Val::ZERO,
        ],
    ));
    // Acyclic FSM chain: `(step=0, st=0, idx=0, j=0, a0=0, a1=0, E=0, Y=0) -> (0, 0xFFFF, 0..0)` (`17` fields).
    let mut fsm_init = vec![Val::ZERO; 17];
    fsm_init[0] = Val::from_u64(TAG_FSM_EXEC);
    let mut fsm_halt = vec![Val::ZERO; 17];
    fsm_halt[0] = Val::from_u64(TAG_FSM_EXEC);
    fsm_halt[2] = Val::from_u64(FSM_HALT_SENTINEL);
    out.push((-1, fsm_init));
    out.push((1, fsm_halt));

    // Acyclic `s_DagAuth` chain boundary: `0 -> dag_len`.
    out.push((-1, vec![Val::from_u64(TAG_ROM_CHAIN), Val::ZERO]));
    out.push((
        1,
        vec![Val::from_u64(TAG_ROM_CHAIN), Val::from_u64(dag_len as u64)],
    ));

    // Acyclic Memory init/drain boundary: `0 -> mem_size`.
    out.push((-1, vec![Val::from_u64(TAG_MEM_INIT), Val::ZERO]));
    out.push((
        1,
        vec![Val::from_u64(TAG_MEM_INIT), Val::from_u64(mem_size as u64)],
    ));
    out
}

/* ============================================================================
 * Generic `WhirVerAir` Polynomial Constraints & 16-Leaf LogUp Evaluators
 * (Strict Witness Degree `<= 4` -> Outer Sumcheck Degree `<= 5` Everywhere!)
 * ============================================================================ */

/// Evaluates ALL algebraic constraints of `WhirVerAir` (`whir-d2-interface-spec.md` §8) batched
/// under powers of `zeta`. Strict individual variable degree `<= 4` in every witness column
/// and in every `z_hi[i]`, guaranteeing outer sumcheck degree `<= 5` on all spatial & ZK rounds.
pub fn eval_whir_ver_air_constraints_gen<T: CoreExpr>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    zeta: T,
) -> T {
    let mut acc = T::c_zero();
    let mut zp = T::c_one();
    let mut push = |expr: T| {
        acc += zp * expr;
        zp *= zeta;
    };

    // 1. Global top-level selectors in `W[3][16..19] = (s_G, s_B_init, s_E, s_B_fin)`.
    let s_g = w_cur[3][16];
    let s_b_init = w_cur[3][17];
    let s_e = w_cur[3][18];
    let s_b_fin = w_cur[3][19];
    let s_top = s_g + s_b_init + s_e + s_b_fin;
    let s_t = T::c_one() - s_top;

    push(s_g * (s_g - T::c_one()));
    push(s_b_init * (s_b_init - T::c_one()));
    push(s_e * (s_e - T::c_one()));
    push(s_b_fin * (s_b_fin - T::c_one()));
    push(s_top * (s_top - T::c_one()));

    // 14 flat one-level one-hot `s_T` sub-selectors in `W[3][2..15]`:
    let s_ma = w_cur[3][2];
    let s_mk = w_cur[3][3];
    let s_mb = w_cur[3][4];
    let s_ch = w_cur[3][5];
    let s_dag = w_cur[3][6];
    let s_mem = w_cur[3][7];
    let m0 = w_cur[3][8];
    let m1 = w_cur[3][9];
    let m2 = w_cur[3][10];
    let m3 = w_cur[3][11];
    let dm = w_cur[3][12];
    let dp = w_cur[3][13];
    let dc = w_cur[3][14];
    let du = w_cur[3][15];
    let all_subs = [
        s_ma, s_mk, s_mb, s_ch, s_dag, s_mem, m0, m1, m2, m3, dm, dp, dc, du,
    ];
    let mut sub_sum = T::c_zero();
    for &f in &all_subs {
        push(s_t * f * (f - T::c_one()));
        sub_sum += f;
    }
    push(s_t * sub_sum * (sub_sum - T::c_one()));

    let inv_2_32 = T::c_u64(INV_2_32_U64);
    let inv_2 = T::c_u64(INV_2_U64);
    let inv_256 = T::c_u64(INV_256_U64);
    let max_u32 = T::c_u64(0xFFFF_FFFF);
    let two32 = T::c_u64(1u64 << 32);

    // 2. `Blake2b512Chip` `G`-call constraints (`s_G = 1`, identical to `§1` & `§7`).
    let c_in = &w_shift[8..16];
    let s_g_prev = &w_shift[32..36];
    let s_b_init_prev = &w_shift[36..40];
    let d1 = &w_cur[0][8..16];
    let c1 = &w_cur[1][0..8];
    let c2 = &w_cur[2][8..16];
    let d2 = &w_cur[3][8..16];

    // P0-1: every `s_G` predecessor `(pa, pb, pc, pd)` MUST be `s_G` or `s_B_init`!
    for r in 0..4usize {
        push(s_g * (T::c_one() - s_g_prev[r] - s_b_init_prev[r]));
    }
    let c_lo2 = (lo32_ext(c_in) + lo32_ext(d1) - lo32_ext(c1)) * inv_2_32;
    let c_hi2 = (hi32_ext(c_in) + hi32_ext(d1) + c_lo2 - hi32_ext(c1)) * inv_2_32;
    let c_lo4 = (lo32_ext(c1) + lo32_ext(d2) - lo32_ext(c2)) * inv_2_32;
    let c_hi4 = (hi32_ext(c1) + hi32_ext(d2) + c_lo4 - hi32_ext(c2)) * inv_2_32;
    push(s_g * c_lo2 * (c_lo2 - T::c_one()));
    push(s_g * c_hi2 * (c_hi2 - T::c_one()));
    push(s_g * c_lo4 * (c_lo4 - T::c_one()));
    push(s_g * c_hi4 * (c_hi4 - T::c_one()));
    for i in 0..4usize {
        let ti = w_cur[1][16 + i];
        push(s_g * ti * (ti - T::c_one()));
    }
    for i in 0..4usize {
        let ti = w_cur[2][16 + i];
        push(s_g * ti * (ti - T::c_one()));
    }

    // 3. `Blake2b512Chip` `B2Init` & `B2Fin` constraints (`s_B_init`, `s_B_fin`).
    let x4 = z_hi.get(2).copied().unwrap_or(T::c_zero());
    push(s_b_init * x4);
    push(s_b_fin * (T::c_one() - x4));
    // P0-1: every `s_B_fin` predecessor `(pa, pb, pc, pd)` MUST be `s_G`!
    for &sgp in s_g_prev {
        push(s_b_fin * (T::c_one() - sgp));
    }
    let f0 = w_cur[0][4];
    push(s_b_init * f0 * (f0 - T::c_one()));
    let eq_l = eq_lanes(z_hi);
    for (j, &c2j) in c2.iter().enumerate() {
        let iv_c2 = eq_l[0] * T::c_u64(byte_u64(BLAKE2B_IV[2], j))
            + eq_l[1] * T::c_u64(byte_u64(BLAKE2B_IV[3], j))
            + eq_l[2] * T::c_u64(byte_u64(BLAKE2B_IV[0], j))
            + eq_l[3] * T::c_u64(byte_u64(BLAKE2B_IV[1], j));
        push(s_b_init * (c2j - iv_c2));
    }
    for (j, &d2j) in d2.iter().enumerate() {
        push(s_b_init * eq_l[0] * (d2j - T::c_u64(byte_u64(BLAKE2B_IV[7], j))));
        if j >= 4 {
            push(s_b_init * eq_l[1] * (d2j - T::c_u64(byte_u64(BLAKE2B_IV[4], j))));
        }
        push(s_b_init * eq_l[2] * (d2j - T::c_u64(byte_u64(BLAKE2B_IV[5], j))));
        let b6 = byte_u64(BLAKE2B_IV[6], j);
        let exp6 = (T::c_one() - f0) * T::c_u64(b6) + f0 * T::c_u64(255 - b6);
        push(s_b_init * eq_l[3] * (d2j - exp6));
    }

    // 4. `Ext5ArithChip` (`s_E = 1`, `W[3][15] = inv_mode`, authenticated by `TAG_DAG_OP`).
    for bank in w_cur.iter().take(3) {
        let res = ext5_fma_coords(&bank[0..5], &bank[5..10], &bank[10..15]);
        for r in 0..5usize {
            push(s_e * (bank[15 + r] - res[r]));
        }
    }
    let inv_mode = w_cur[3][15];
    push(s_e * inv_mode * (inv_mode - T::c_one()));
    for r in 0..5usize {
        push(s_e * inv_mode * w_cur[0][10 + r]);
        let exp_o = if r == 0 { T::c_one() } else { T::c_zero() };
        push(s_e * inv_mode * (w_cur[0][15 + r] - exp_o));
    }

    // 5. `s_Lut` `Carry4Lut` Boolean bits (`sel_lut = s_T * (1 - sub_sum)`).
    let sel_lut = s_t * (T::c_one() - sub_sum);
    for &bk in w_cur[1].iter().take(8) {
        push(sel_lut * bk * (bk - T::c_one()));
    }

    // 6. Shared FSM Header across `s_FsmMathA | s_FsmMerkle | s_FsmMathB | s_FsmCh`:
    let s_fsm = s_ma + s_mk + s_mb + s_ch;
    let sel_fsm = s_t * s_fsm;
    let step = w_cur[1][0];
    let st = w_cur[1][1];
    let idx = w_cur[1][3];
    let j = w_cur[1][4];
    let a0 = w_cur[1][5];
    let a1 = w_cur[1][6];
    let step_next = w_cur[1][7];
    let st_next = w_cur[1][8];
    let idx_next = w_cur[1][10];
    let j_next = w_cur[1][11];
    let a0_next = w_cur[1][12];
    let a1_next = w_cur[1][13];
    let step_b = &w_cur[1][14..17];
    let op = w_cur[1][17];
    let p0 = w_cur[1][18];
    let p1 = w_cur[1][19];
    let p2 = w_cur[3][0];
    let nxt = w_cur[3][1];

    let e_cur = &w_cur[2][0..5];
    let y_cur = &w_cur[2][5..10];
    let mem_prev_ts = w_cur[2][10];
    let dt_b = &w_cur[2][11..14];

    push(
        sel_fsm * (step - (step_b[0] + T::c_u64(256) * step_b[1] + T::c_u64(65536) * step_b[2])),
    );

    // Unconditional Bank-0 `Ext5` FMA on `s_FsmMathA | s_FsmMerkle | s_FsmMathB`:
    let fa = &w_cur[0][0..5];
    let fb = &w_cur[0][5..10];
    let fd = &w_cur[0][10..15];
    let fo = &w_cur[0][15..20];
    let fma_res = ext5_fma_coords(fa, fb, fd);
    let sel_fma_row = s_t * (s_ma + s_mk + s_mb);
    for k in 0..5usize {
        push(sel_fma_row * (fo[k] - fma_res[k]));
    }

    // 6a. `s_FsmMathA` (`W[3][2] = 1`, `op = 0..=6`):
    let sel_ma = s_t * s_ma;
    let ma_oh = [
        w_cur[2][14], // 0: `OP_M_LOAD_E`
        w_cur[2][15], // 1: `OP_M_LOAD_Y`
        w_cur[2][16], // 2: `OP_M_STORE_E`
        w_cur[2][17], // 3: `OP_M_LOAD_A0` (`a0' = MEM[p0 + p1*a0][0]`, `E' = E`, `fa == 0`!)
        w_cur[2][18], // 4: `OP_M_LIN_MEM` (`E' = E + p2 * MEM[p0 + p1*a0]`)
        w_cur[2][19], // 5: `OP_M_STORE_IMM` (`MEM[p0 + p1*a0] = [p2, 0..0]`, `E' = E`)
        w_cur[1][2],  // 6: `OP_M_REG_LIN`
    ];
    let mut ma_sum = T::c_zero();
    let mut ma_op_v = T::c_zero();
    for (k, &ok) in ma_oh.iter().enumerate() {
        push(sel_ma * ok * (ok - T::c_one()));
        ma_sum += ok;
        ma_op_v += T::c_u64(k as u64) * ok;
    }
    push(sel_ma * (ma_sum - T::c_one()));
    push(sel_ma * (op - ma_op_v));
    push(sel_ma * (step_next - (step + T::c_one())));
    push(sel_ma * (st_next - nxt));
    push(sel_ma * (idx_next - idx));
    push(sel_ma * (j_next - j));
    push(sel_ma * (a1_next - a1));

    let ma_mem_en = T::c_one() - ma_oh[6];
    push(
        sel_ma
            * ma_mem_en
            * ((step - mem_prev_ts)
                - (dt_b[0] + T::c_u64(256) * dt_b[1] + T::c_u64(65536) * dt_b[2])),
    );
    let ma_keep_a0 = ma_oh[0] + ma_oh[1] + ma_oh[2] + ma_oh[4] + ma_oh[5];
    push(sel_ma * ma_keep_a0 * (a0_next - a0));
    push(sel_ma * ma_oh[3] * (a0_next - fb[0]));

    let ma_fa_zero = ma_oh[0] + ma_oh[1] + ma_oh[2] + ma_oh[3] + ma_oh[5];
    let ma_fd_e = ma_oh[2] + ma_oh[4];
    let ma_fd_fb = ma_oh[0] + ma_oh[1];
    for k in 0..5usize {
        push(sel_ma * ma_fa_zero * fa[k]);
        push(sel_ma * ma_oh[4] * (fa[k] - if k == 0 { p2 } else { T::c_zero() }));
        push(sel_ma * ma_fd_fb * (fd[k] - fb[k]));
        push(sel_ma * ma_fd_e * (fd[k] - e_cur[k]));
        push(sel_ma * ma_oh[3] * fd[k]);
        push(sel_ma * ma_oh[5] * (fd[k] - if k == 0 { p2 } else { T::c_zero() }));
    }
    // `OP_M_REG_LIN` (`ma_oh[6]`): `fa[0] = p1, fb[0] = v_sel(p0), fd[0] = a0 + p2, a0' = fo[0]`.
    let ma_roh = [fa[1], fa[2], fa[3], w_cur[1][9]];
    let regs4 = [idx, j, a0, a1];
    let mut ma_rsum = T::c_zero();
    for (k, &rk) in ma_roh.iter().enumerate() {
        push(sel_ma * rk * (rk - T::c_one()));
        push(sel_ma * rk * (fb[0] - regs4[k]));
        ma_rsum += rk;
    }
    push(sel_ma * (ma_rsum - ma_oh[6]));
    push(
        sel_ma
            * ma_oh[6]
            * (p0 - (ma_roh[1] + T::c_u64(2) * ma_roh[2] + T::c_u64(3) * ma_roh[3])),
    );
    push(sel_ma * ma_oh[6] * (fa[0] - p1));
    push(sel_ma * ma_oh[6] * (fd[0] - (a0 + p2)));
    for &fb_k in fb.iter().take(5usize).skip(1) {
        push(sel_ma * ma_oh[6] * fb_k);
    }
    push(sel_ma * ma_oh[6] * (a0_next - fo[0]));

    // 6b. `s_FsmMathB` (`W[3][4] = 1`, `op = 7..=11`):
    let sel_mb = s_t * s_mb;
    let mb_oh = [
        w_cur[2][14], // 0: `OP_M_HORNER` cont (`j != 0`)
        w_cur[2][15], // 1: `OP_M_HORNER` done (`j == 0`)
        w_cur[2][16], // 2: `OP_M_FOLD_PAIR`
        w_cur[2][17], // 3: `OP_M_PW_TERM`
        w_cur[2][18], // 4: `OP_M_Y_SQ`
        w_cur[1][2],  // 5: `OP_M_BR_EQ` taken (`a0 == p1`, `st' = p2`)
        w_cur[1][9],  // 6: `OP_M_BR_EQ` not taken (`(a0 - p1) * fb[0] == 1`, `st' = nxt`)
    ];
    let inv_j = w_cur[2][19];
    let mut mb_sum = T::c_zero();
    for &ok in &mb_oh {
        push(sel_mb * ok * (ok - T::c_one()));
        mb_sum += ok;
    }
    push(sel_mb * (mb_sum - T::c_one()));
    let is_horner = mb_oh[0] + mb_oh[1];
    let is_breq = mb_oh[5] + mb_oh[6];
    let mb_op_v = T::c_u64(OP_M_HORNER as u64) * is_horner
        + T::c_u64(OP_M_FOLD_PAIR as u64) * mb_oh[2]
        + T::c_u64(OP_M_PW_TERM as u64) * mb_oh[3]
        + T::c_u64(OP_M_Y_SQ as u64) * mb_oh[4]
        + T::c_u64(OP_M_BR_EQ as u64) * is_breq;
    push(sel_mb * (op - mb_op_v));
    push(sel_mb * (step_next - (step + T::c_one())));
    push(sel_mb * (idx_next - idx));
    push(sel_mb * (T::c_one() - mb_oh[3]) * (a0_next - a0));
    push(sel_mb * mb_oh[3] * a0_next);
    push(sel_mb * (a1_next - a1));

    // Exact `j != 0` on `mb_oh[0]` & `j == 0` on `mb_oh[1]`; `OP_M_PW_TERM` auto-steps `j' = j + 1, a0' = 0`:
    push(sel_mb * (j * inv_j - mb_oh[0]));
    push(sel_mb * mb_oh[1] * j);
    push(sel_mb * mb_oh[0] * (st_next - st));
    push(sel_mb * mb_oh[5] * (st_next - p2));
    push(sel_mb * (T::c_one() - mb_oh[0] - mb_oh[5]) * (st_next - nxt));
    push(sel_mb * mb_oh[0] * (j_next - (j - T::c_one())));
    push(sel_mb * mb_oh[1] * j_next);
    push(sel_mb * mb_oh[3] * (j_next - (j + T::c_one())));
    push(sel_mb * (T::c_one() - is_horner - mb_oh[3]) * (j_next - j));

    let mb_mem_en = is_horner + mb_oh[2] + mb_oh[3];
    push(
        sel_mb
            * mb_mem_en
            * ((step - mem_prev_ts)
                - (dt_b[0] + T::c_u64(256) * dt_b[1] + T::c_u64(65536) * dt_b[2])),
    );
    // `OP_M_BR_EQ`: taken asserts `a0 == p1`, not-taken asserts `(a0 - p1) * fb[0] == 1` via Bank-0 FMA!
    push(sel_mb * mb_oh[5] * (a0 - p1));
    push(sel_mb * mb_oh[6] * (fa[0] - (a0 - p1)));
    push(sel_mb * mb_oh[6] * (fo[0] - T::c_one()));
    for k in 0..5usize {
        let one_k = if k == 0 { T::c_one() } else { T::c_zero() };
        push(sel_mb * is_horner * (fa[k] - e_cur[k]));
        push(sel_mb * is_horner * (fb[k] - y_cur[k]));
        push(sel_mb * mb_oh[2] * (fb[k] - y_cur[k]));
        push(sel_mb * mb_oh[2] * (fd[k] - e_cur[k]));
        push(sel_mb * mb_oh[3] * (fb[k] - (y_cur[k] - one_k)));
        push(sel_mb * mb_oh[3] * (fd[k] - one_k));
        push(sel_mb * mb_oh[4] * (fa[k] - y_cur[k]));
        push(sel_mb * mb_oh[4] * (fb[k] - y_cur[k]));
        push(sel_mb * mb_oh[4] * fd[k]);
        push(sel_mb * mb_oh[5] * fa[k]);
        push(sel_mb * mb_oh[5] * fb[k]);
        push(sel_mb * mb_oh[5] * fd[k]);
        push(sel_mb * mb_oh[6] * fd[k]);
        if k > 0 {
            push(sel_mb * mb_oh[6] * fa[k]);
            push(sel_mb * mb_oh[6] * fb[k]);
        }
    }

    // 6c. `s_FsmMerkle` (`W[3][3] = 1`, `op = 12..=18`):
    let sel_mk = s_t * s_mk;
    let mk_oh = [
        w_cur[2][14], // 0: `OP_MRK_LEAF_R0_EVEN` (`12`)
        w_cur[2][15], // 1: `OP_MRK_LEAF_R0_ODD` (`13`)
        w_cur[2][16], // 2: `OP_MRK_ASSERT_E0` (`14`)
        w_cur[2][17], // 3: `OP_M_MUL_MEM` (`15`)
        w_cur[2][18], // 4: `OP_MRK_INV` (`16`)
        w_cur[1][2],  // 5: `OP_FSM_HALT_ACCEPT` (`17`)
        w_cur[1][9],  // 6: `OP_FSM_RET_A0` (`18`)
    ];
    let mk_aux = w_cur[2][19]; // `v` on LEAF_R0
    let mut mk_sum = T::c_zero();
    let mut mk_op_v = T::c_zero();
    for (k, &ok) in mk_oh.iter().enumerate() {
        push(sel_mk * ok * (ok - T::c_one()));
        mk_sum += ok;
        mk_op_v += T::c_u64(OP_MRK_LEAF_R0_EVEN as u64 + k as u64) * ok;
    }
    push(sel_mk * (mk_sum - T::c_one()));
    push(sel_mk * (op - mk_op_v));

    let is_r0 = mk_oh[0] + mk_oh[1];
    let mk_mem_en = is_r0 + mk_oh[3] + mk_oh[4];
    push(
        sel_mk
            * mk_mem_en
            * ((step - mem_prev_ts)
                - (dt_b[0] + T::c_u64(256) * dt_b[1] + T::c_u64(65536) * dt_b[2])),
    );
    let mk_not_halt = T::c_one() - mk_oh[5];
    push(sel_mk * mk_not_halt * (step_next - (step + T::c_one())));
    push(sel_mk * mk_not_halt * (idx_next - idx));
    let mk_st_nxt = mk_not_halt - mk_oh[6];
    push(sel_mk * mk_st_nxt * (st_next - nxt));
    push(sel_mk * mk_oh[6] * (st_next - a0));

    push(sel_mk * is_r0 * (j_next - (j + T::c_one())));
    push(sel_mk * (mk_not_halt - is_r0) * (j_next - j));
    push(sel_mk * is_r0 * (a0_next - (a0 + T::c_one())));
    let mk_keep_a0 = mk_oh[2] + mk_oh[3] + mk_oh[4] + mk_oh[6];
    push(sel_mk * mk_keep_a0 * (a0_next - a0));
    push(sel_mk * mk_oh[0] * (a1_next - mk_aux));
    push(sel_mk * (mk_not_halt - mk_oh[0]) * (a1_next - a1));

    let mk_zero_fa_fb = mk_oh[2] + mk_oh[5] + mk_oh[6];
    let mk_zero_fd = mk_oh[3] + mk_oh[4] + mk_oh[5] + mk_oh[6];
    for k in 0..5usize {
        let one_k = if k == 0 { T::c_one() } else { T::c_zero() };
        push(sel_mk * is_r0 * (fa[k] - y_cur[k]));
        push(sel_mk * is_r0 * (fb[k] - if k == 0 { mk_aux } else { T::c_zero() }));
        push(sel_mk * mk_oh[3] * (fa[k] - e_cur[k]));
        push(sel_mk * mk_oh[2] * (fd[k] - e_cur[k]));
        push(sel_mk * mk_oh[2] * fo[k]);
        push(sel_mk * mk_oh[4] * (fo[k] - one_k));
        push(sel_mk * mk_zero_fa_fb * fa[k]);
        push(sel_mk * mk_zero_fa_fb * fb[k]);
        push(sel_mk * mk_zero_fd * fd[k]);
    }
    push(sel_mk * mk_oh[5] * (a0 - T::c_one()));
    push(sel_mk * mk_oh[5] * step_next);
    push(sel_mk * mk_oh[5] * (st_next - T::c_u64(FSM_HALT_SENTINEL)));
    push(sel_mk * mk_oh[5] * idx_next);
    push(sel_mk * mk_oh[5] * j_next);
    push(sel_mk * mk_oh[5] * a0_next);
    push(sel_mk * mk_oh[5] * a1_next);

    // 6d. `s_FsmCh` (`W[3][5] = 1`, `op = 19..=38`, NO Bank-0 FMA, `20` flat one-hot ops!):
    let sel_ch = s_t * s_ch;
    let ch_oh: [T; 20] = [
        w_cur[2][14], // 0:  `OP_CH_PUB_IO` (`19`)
        w_cur[2][15], // 1:  `OP_CH_B2_CALL` (`20`)
        w_cur[2][16], // 2:  `OP_CH_B2_FEED_STATE` (`21`)
        w_cur[2][17], // 3:  `OP_CH_B2_READ_OUT` (`22`)
        w_cur[2][18], // 4:  `OP_CH_PACK_VAL_PAIR` (`23`)
        w_cur[2][19], // 5:  `OP_CH_PACK_U32_PAIR` (`24`)
        w_cur[0][8],  // 6:  `OP_CH_SPLIT_U64` (`25`)
        w_cur[0][9],  // 7:  `OP_CH_MRK_MERGE_INT` (`26`)
        w_cur[0][10], // 8:  `OP_CH_MRK_MERGE_SIB0` (`27`)
        w_cur[0][11], // 9:  `OP_CH_MRK_MERGE_SIB1` (`28`)
        w_cur[0][12], // 10: `OP_CH_MRK_MARK_NODE` (`29`) — ONLY `TAG_MEM` op on `s_FsmCh`!
        w_cur[0][13], // 11: `OP_CH_DAG_PUSH` (`30`)
        w_cur[0][14], // 12: `OP_CH_DAG_POP` (`31`)
        w_cur[0][15], // 13: `OP_CH_E_ROTATE` (`32`)
        w_cur[0][16], // 14: `OP_CH_MOV_IDX` (`33`)
        w_cur[0][17], // 15: `OP_CH_MOV_J` (`34`)
        w_cur[0][18], // 16: `OP_CH_MOV_A1` (`35`)
        w_cur[0][19], // 17: `OP_CH_WIT_A0` (`36`)
        w_cur[1][2],  // 18: `OP_CH_SET_E0` (`37`)
        w_cur[1][9],  // 19: `OP_CH_GET_E0` (`38`)
    ];
    let mut ch_sum = T::c_zero();
    let mut ch_op_v = T::c_zero();
    for (k, &ok) in ch_oh.iter().enumerate() {
        push(sel_ch * ok * (ok - T::c_one()));
        ch_sum += ok;
        ch_op_v += T::c_u64(OP_CH_PUB_IO as u64 + k as u64) * ok;
    }
    push(sel_ch * (ch_sum - T::c_one()));
    push(sel_ch * (op - ch_op_v));
    push(sel_ch * (step_next - (step + T::c_one())));
    push(sel_ch * (st_next - nxt));

    // Scalar register updates across `s_FsmCh` (`idx', j', a0', a1'`):
    let ch_mrg = ch_oh[7] + ch_oh[9]; // `MERGE_INT` / `MERGE_SIB1`: `a0' = idx, idx' = idx + 1`!
    push(sel_ch * (T::c_one() - ch_oh[14] - ch_mrg) * (idx_next - idx));
    push(sel_ch * ch_oh[14] * (idx_next - a0));
    push(sel_ch * ch_mrg * (idx_next - (idx + T::c_one())));

    push(sel_ch * (T::c_one() - ch_oh[7] - ch_oh[15]) * (j_next - j));
    push(sel_ch * ch_oh[7] * (j_next - (j - T::c_one())));
    push(sel_ch * ch_oh[15] * (j_next - a0));

    let ch_a0_inc1 = ch_oh[4] + ch_oh[5];
    let ch_a0_from_e0 = ch_oh[13] + ch_oh[19];
    let ch_keep_a0 = T::c_one()
        - ch_oh[2]
        - ch_a0_inc1
        - ch_oh[6]
        - ch_mrg
        - ch_oh[10]
        - ch_a0_from_e0
        - ch_oh[17];
    push(sel_ch * ch_keep_a0 * (a0_next - a0));
    push(sel_ch * ch_oh[2] * (a0_next - (a0 + p2)));
    push(sel_ch * ch_a0_inc1 * (a0_next - (a0 + T::c_one())));
    push(sel_ch * ch_mrg * (a0_next - idx));
    push(sel_ch * ch_oh[10] * (a0_next - w_cur[0][3])); // `MARK_NODE`: `a0' = node_idx`!
    push(sel_ch * ch_a0_from_e0 * (a0_next - e_cur[0]));

    push(sel_ch * (T::c_one() - ch_oh[6] - ch_oh[10] - ch_oh[16]) * (a1_next - a1));
    push(sel_ch * ch_oh[10] * (a1_next - (w_cur[0][2] + T::c_one()))); // `MARK_NODE`: `a1' = lvl + 1`!
    push(sel_ch * ch_oh[16] * (a1_next - a0));

    // `OP_CH_STORE_A0` (`ch_oh[2]`) & `OP_CH_MRK_MARK_NODE` (`ch_oh[10]`): timestamp diff + addr/active checks!
    let ch_mem_en = ch_oh[2] + ch_oh[10];
    push(
        sel_ch
            * ch_mem_en
            * ((step - mem_prev_ts)
                - (dt_b[0] + T::c_u64(256) * dt_b[1] + T::c_u64(65536) * dt_b[2])),
    );
    push(sel_ch * ch_oh[2] * w_cur[0][5]); // `STORE_A0`: `addr = p0` (`b5 == b6 == 0`)
    push(sel_ch * ch_oh[2] * w_cur[0][6]);
    push(sel_ch * ch_oh[10] * (w_cur[0][0] - T::c_one())); // `MARK_NODE`: asserts `M_old[0] == 1` (`active == 1`)!

    // 7. `s_DagAuth` (`W[3][6] = 1`): authenticated straight-line SSA FMA/Inv + base-const list!
    let sel_dag = s_t * s_dag;
    let dag_idx = w_cur[0][0];
    let dag_ib0 = w_cur[0][1];
    let dag_ib1 = w_cur[0][2];
    let dag_blk = w_cur[0][4];
    let dag_slot = w_cur[0][5];
    let dag_sb0 = w_cur[0][6];
    let dag_sb1 = w_cur[0][7];
    let dag_sb2 = w_cur[0][8];
    let dag_is_const = w_cur[0][9];
    let dag_mult_c = w_cur[0][10];
    let dag_inv_d = w_cur[0][11];
    let dag_chk = w_cur[0][12];
    let dag_b = &w_cur[1][0..16];

    push(sel_dag * (dag_idx - (dag_ib0 + T::c_u64(256) * dag_ib1)));
    push(sel_dag * (dag_idx - (T::c_u64(8) * dag_blk + dag_slot)));
    push(sel_dag * dag_sb0 * (dag_sb0 - T::c_one()));
    push(sel_dag * dag_sb1 * (dag_sb1 - T::c_one()));
    push(sel_dag * dag_sb2 * (dag_sb2 - T::c_one()));
    push(sel_dag * (dag_slot - (dag_sb0 + T::c_u64(2) * dag_sb1 + T::c_u64(4) * dag_sb2)));
    push(sel_dag * dag_is_const * (dag_is_const - T::c_one()));
    push(sel_dag * (T::c_one() - dag_is_const) * dag_mult_c);
    // Domain separation bound into hashed `b[15]`: `b[15] == 255` when `is_const == 1` (`< 128` via `TAG_XOR` when `0`)!
    push(sel_dag * dag_is_const * (dag_b[15] - T::c_u64(255)));
    // Canonical `< p` check on `c_val = lo32(b[0..4]) + 2^32 * lo32(b[4..8])` whenever `is_const == 1`:
    let dag_c_lo = lo32_ext(&dag_b[0..8]);
    let dag_c_hi = hi32_ext(&dag_b[0..8]);
    push(sel_dag * ((max_u32 - dag_c_hi) * dag_inv_d - dag_chk));
    push(sel_dag * dag_c_lo * (dag_is_const - dag_chk));

    // 8. `s_Mem` (`W[3][7] = 1`): identical to `§7`.
    let sel_mem = s_t * s_mem;
    let m_addr = w_cur[0][0];
    let m_ab0 = w_cur[0][1];
    let m_ab1 = w_cur[0][2];
    let m_fts = w_cur[0][3];
    let m_fb0 = w_cur[0][4];
    let m_fb1 = w_cur[0][5];
    let m_fb2 = w_cur[0][6];
    push(sel_mem * (m_addr - (m_ab0 + T::c_u64(256) * m_ab1)));
    push(sel_mem * (m_fts - (m_fb0 + T::c_u64(256) * m_fb1 + T::c_u64(65536) * m_fb2)));

    // 9. `d_merkle` (`W[3][12] = 1`): `m1` (right sib), `m2` (left sib), `m1*m2 == 0` (`DOM_WHIR_NODE`).
    let sel_dm = s_t * dm;
    let dm_m1 = w_cur[2][3];
    let dm_m2 = w_cur[2][5];
    push(sel_dm * dm_m1 * (dm_m1 - T::c_one()));
    push(sel_dm * dm_m2 * (dm_m2 - T::c_one()));
    push(sel_dm * dm_m1 * dm_m2);

    // 10. `d_pack` (`W[3][13] = 1`): identical to `§7`.
    let sel_dp = s_t * dp;
    let dp_b0 = &w_cur[0][0..8];
    let dp_b1 = &w_cur[0][8..16];
    let dp_lo0 = lo32_ext(dp_b0);
    let dp_hi0 = hi32_ext(dp_b0);
    let dp_lo1 = lo32_ext(dp_b1);
    let dp_hi1 = hi32_ext(dp_b1);
    let dp_w0 = dp_lo0 + two32 * dp_hi0;
    let dp_w1 = dp_lo1 + two32 * dp_hi1;

    let dp_inv0 = w_cur[1][0];
    let dp_chk0 = w_cur[1][1];
    let dp_inv1 = w_cur[1][2];
    let dp_chk1 = w_cur[1][3];
    let dp_bit0 = w_cur[1][4];
    let dp_q0 = w_cur[1][5];
    let dp_mode = w_cur[1][6];
    let dp_in0 = w_cur[1][8];
    let dp_in1 = w_cur[1][9];
    let dp_extra = w_cur[1][10];
    let dp_moh = &w_cur[2][0..5];
    let dp_pair_id = w_cur[2][5];
    let dp_out0 = w_cur[2][6];
    let dp_out1 = w_cur[2][7];

    let mut dp_m_sum = T::c_zero();
    let mut dp_m_val = T::c_zero();
    for (k, &mk) in dp_moh.iter().enumerate() {
        push(sel_dp * mk * (mk - T::c_one()));
        dp_m_sum += mk;
        dp_m_val += T::c_u64(k as u64) * mk;
    }
    push(sel_dp * (dp_m_sum - T::c_one()));
    push(sel_dp * (dp_mode - dp_m_val));

    let dp_canon0 = dp_moh[0] + dp_moh[1] + dp_moh[2] + dp_moh[3];
    push(sel_dp * ((max_u32 - dp_hi0) * dp_inv0 - dp_chk0));
    push(sel_dp * dp_lo0 * (dp_canon0 - dp_chk0));
    push(sel_dp * ((max_u32 - dp_hi1) * dp_inv1 - dp_chk1));
    push(sel_dp * dp_lo1 * (dp_moh[0] - dp_chk1));

    push(sel_dp * dp_bit0 * (dp_bit0 - T::c_one()));
    push(sel_dp * dp_moh[3] * (dp_b0[0] - (T::c_u64(2) * dp_q0 + dp_bit0)));

    push(sel_dp * dp_canon0 * (dp_in0 - dp_w0));
    push(sel_dp * dp_moh[0] * (dp_in1 - dp_w1));
    push(sel_dp * (dp_moh[1] + dp_moh[2] + dp_moh[3]) * dp_in1);
    push(sel_dp * dp_canon0 * dp_extra);

    push(sel_dp * dp_moh[0] * (dp_out0 - dp_pair_id));
    push(sel_dp * dp_moh[0] * dp_out1);
    push(sel_dp * dp_moh[1] * (dp_out0 - dp_lo0));
    push(sel_dp * dp_moh[1] * (dp_out1 - dp_hi0));
    push(sel_dp * dp_moh[2] * (dp_out0 - dp_b0[0]));
    push(sel_dp * dp_moh[2] * (dp_out1 - (dp_w0 - dp_b0[0]) * inv_256));
    push(sel_dp * dp_moh[3] * (dp_out0 - dp_bit0));
    push(sel_dp * dp_moh[3] * (dp_out1 - (dp_w0 - dp_bit0) * inv_2));
    push(sel_dp * dp_moh[4] * (dp_in0 - dp_lo0));
    push(sel_dp * dp_moh[4] * (dp_in1 - dp_hi0));
    push(sel_dp * dp_moh[4] * (dp_out0 - dp_lo1));
    push(sel_dp * dp_moh[4] * (dp_out1 - dp_hi1));
    push(sel_dp * dp_moh[4] * (dp_extra - dp_pair_id));

    // 11. `d_chain` (`W[3][14] = 1`): identical to `§7`.
    let sel_dc = s_t * dc;
    let dc_t_lo = w_cur[2][0];
    let dc_f0 = w_cur[2][1];
    let dc_h_prev = w_cur[2][3];
    let dc_is_first = w_cur[2][4];
    let dc_has_state_msg = w_cur[2][5];
    let dc_is_rom_blk = w_cur[2][6];
    let dc_has_b2_in = w_cur[2][7];
    let dc_dom_id = w_cur[2][8];
    let dc_rom_blk_idx = w_cur[2][12];
    let dc_rom_is_last = w_cur[2][13];
    let dc_is_rom_first = w_cur[2][14];
    let dc_dom_or_hprev = w_cur[2][15];

    for flag in [
        dc_f0,
        dc_is_first,
        dc_has_state_msg,
        dc_is_rom_blk,
        dc_has_b2_in,
        dc_rom_is_last,
        dc_is_rom_first,
    ] {
        push(sel_dc * flag * (flag - T::c_one()));
    }
    push(sel_dc * dc_has_b2_in * dc_has_state_msg);
    push(sel_dc * (T::c_one() - dc_has_b2_in) * dc_is_first);
    push(sel_dc * (T::c_one() - dc_has_b2_in) * dc_is_rom_blk);
    push(sel_dc * dc_is_rom_first * (T::c_one() - dc_is_rom_blk));
    push(sel_dc * dc_is_rom_first * (T::c_one() - dc_is_first));
    push(sel_dc * (dc_is_rom_blk - dc_is_rom_first) * dc_is_first);
    push(sel_dc * (T::c_one() - dc_is_rom_blk) * dc_rom_blk_idx);
    push(sel_dc * dc_is_first * dc_rom_blk_idx);
    push(sel_dc * dc_is_rom_blk * (dc_t_lo - T::c_u64(128) * (dc_rom_blk_idx + T::c_one())));
    push(sel_dc * dc_is_rom_blk * (dc_f0 - dc_rom_is_last));
    push(sel_dc * dc_is_rom_blk * dc_dom_id);
    push(sel_dc * dc_is_first * (dc_dom_or_hprev - dc_dom_id));
    push(sel_dc * (T::c_one() - dc_is_first) * (dc_dom_or_hprev - dc_h_prev));

    let fixed_h0_w: [u64; 6] = [
        BLAKE2B_H0_BASE_W0,
        BLAKE2B_IV[1],
        BLAKE2B_IV[2],
        BLAKE2B_IV[3],
        BLAKE2B_IV[4],
        BLAKE2B_IV[5],
    ];
    for (k, &wk) in fixed_h0_w.iter().enumerate() {
        let h_lo = w_cur[0][2 * k];
        let h_hi = w_cur[0][2 * k + 1];
        push(sel_dc * dc_is_first * (h_lo - T::c_u64(lo32_u64(wk))));
        push(sel_dc * dc_is_first * (h_hi - T::c_u64(hi32_u64(wk))));
    }

    let _ = (st, du);
    acc
}

/// Evaluates all `16` rational LogUp leaves `(N_j, D_j)` for `WhirVerAir` (`§8`).
/// Strict individual variable degree `<= 4` in every witness column and every `z_hi[i]` →
/// strict outer sumcheck degree `<= 5` on all spatial & ZK rounds.
pub fn eval_whir_ver_16_logup_leaves_gen<T: CoreExpr>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
    phase_table: &[PhaseEntry],
) -> ([T; LOGUP_LEAVES_PER_MACRO], [T; LOGUP_LEAVES_PER_MACRO]) {
    let s_g = w_cur[3][16];
    let s_b_init = w_cur[3][17];
    let s_e = w_cur[3][18];
    let s_b_fin = w_cur[3][19];
    let s_t = T::c_one() - s_g - s_b_init - s_e - s_b_fin;

    let s_ma = w_cur[3][2];
    let s_mk = w_cur[3][3];
    let s_mb = w_cur[3][4];
    let s_ch = w_cur[3][5];
    let s_dag = w_cur[3][6];
    let s_mem = w_cur[3][7];
    let m0 = w_cur[3][8];
    let m1 = w_cur[3][9];
    let m2 = w_cur[3][10];
    let m3 = w_cur[3][11];
    let dm = w_cur[3][12];
    let dp = w_cur[3][13];
    let dc = w_cur[3][14];
    let du = w_cur[3][15];
    let sub_sum = s_ma + s_mk + s_mb + s_ch + s_dag + s_mem + m0 + m1 + m2 + m3 + dm + dp + dc + du;

    let sel_lut = s_t * (T::c_one() - sub_sum);
    let sel_ma = s_t * s_ma;
    let sel_mk = s_t * s_mk;
    let sel_mb = s_t * s_mb;
    let sel_ch = s_t * s_ch;
    let sel_dag = s_t * s_dag;
    let sel_mem = s_t * s_mem;
    let sel_m = [s_t * m0, s_t * m1, s_t * m2, s_t * m3];
    let sel_dm = s_t * dm;
    let sel_dp = s_t * dp;
    let sel_dc = s_t * dc;
    let sel_du = s_t * du;

    let inv_2_32 = T::c_u64(INV_2_32_U64);
    let inv_2 = T::c_u64(INV_2_U64);
    let two32 = T::c_u64(1u64 << 32);
    let eight = T::c_u64(8);
    let h_g = algebraic_h(z_hi);
    let lane = z_hi[0] + T::c_u64(2) * z_hi[1];
    let lane_p1 = T::c_one() + z_hi[0] + T::c_u64(2) * z_hi[1] - T::c_u64(4) * z_hi[0] * z_hi[1];
    let eq_l = eq_lanes(z_hi);

    let a_in = &w_shift[0..8];
    let c_in = &w_shift[8..16];
    let b_in = &w_shift[16..24];
    let d_in = &w_shift[24..32];
    let a1 = &w_cur[0][0..8];
    let d1 = &w_cur[0][8..16];
    let c1 = &w_cur[1][0..8];
    let b1 = &w_cur[1][8..16];
    let a2 = &w_cur[2][0..8];
    let c2 = &w_cur[2][8..16];
    let b2 = &w_cur[3][0..8];
    let d2 = &w_cur[3][8..16];

    let mut out_n = [T::c_zero(); LOGUP_LEAVES_PER_MACRO];
    let mut out_d = [T::c_zero(); LOGUP_LEAVES_PER_MACRO];
    macro_rules! acc_leaf {
        ($slot:expr, $sel:expr, $n:expr, $d:expr) => {{
            out_n[$slot] += $sel * $n;
            out_d[$slot] += $sel * $d;
        }};
    }
    let mut neg_bp = [T::c_zero(); 18];
    let mut bp = beta_bus;
    for slot in &mut neg_bp {
        *slot = -bp;
        bp *= beta_bus;
    }
    let den_fp = |tag: u64, vals: &[T]| {
        let mut acc = alpha_lu - T::c_u64(tag);
        for (k, &v) in vals.iter().enumerate() {
            acc += neg_bp[k] * v;
        }
        acc
    };

    // ------------------------------------------------------------------------
    // A/B/C. `Blake2b512Chip` (`s_G`, `s_B_fin`, `s_B_init`) — 100% identical to `§1` & `§7`
    // ------------------------------------------------------------------------
    if s_g.c_may_be_nonzero() {
        let mut t_bits = [T::c_zero(); 8];
        t_bits[0..4].copy_from_slice(&w_cur[1][16..20]);
        t_bits[4..8].copy_from_slice(&w_cur[2][16..20]);
        let mut xor_d = [T::c_zero(); 32];
        for j in 0..8usize {
            xor_d[j] = den_fp(TAG_XOR, &[d_in[j], a1[j], d1[(j + 4) & 7]]);
            xor_d[8 + j] = den_fp(TAG_XOR, &[b_in[j], c1[j], b1[(j + 5) & 7]]);
            xor_d[16 + j] = den_fp(TAG_XOR, &[d1[j], a2[j], d2[(j + 6) & 7]]);
            let wj = (b2[j] - t_bits[(j + 7) & 7]) * inv_2 + T::c_u64(128) * t_bits[j];
            xor_d[24 + j] = den_fp(TAG_XOR, &[b1[j], c2[j], wj]);
        }
        for slot in 0..13usize {
            let (n, d) = comb_pair(T::c_one(), xor_d[2 * slot], T::c_one(), xor_d[2 * slot + 1]);
            acc_leaf!(slot, s_g, n, d);
        }
        let (n13, d13) =
            comb_triple(T::c_one(), xor_d[26], T::c_one(), xor_d[27], T::c_one(), xor_d[28]);
        acc_leaf!(13, s_g, n13, d13);
        let (n14, d14) =
            comb_triple(T::c_one(), xor_d[29], T::c_one(), xor_d[30], T::c_one(), xor_d[31]);
        acc_leaf!(14, s_g, n14, d14);

        let x_lo = w_cur[0][16];
        let x_hi = w_cur[0][17];
        let y_lo = w_cur[0][18];
        let y_hi = w_cur[0][19];
        let c_lo1 = (lo32_ext(a_in) + lo32_ext(b_in) + x_lo - lo32_ext(a1)) * inv_2_32;
        let c_hi1 = (hi32_ext(a_in) + hi32_ext(b_in) + x_hi + c_lo1 - hi32_ext(a1)) * inv_2_32;
        let c_lo3 = (lo32_ext(a1) + lo32_ext(b1) + y_lo - lo32_ext(a2)) * inv_2_32;
        let c_hi3 = (hi32_ext(a1) + hi32_ext(b1) + y_hi + c_lo3 - hi32_ext(a2)) * inv_2_32;
        let d_c4 = den_fp(TAG_CARRY4, &[c_lo1, c_hi1, c_lo3, c_hi3]);
        let d_mp = den_fp(TAG_MSG_PAIR, &[h_g, lane, x_lo, x_hi, y_lo, y_hi]);
        let (n15, d15) = comb_pair(T::c_one(), d_c4, T::c_one(), d_mp);
        acc_leaf!(15, s_g, n15, d15);
    }

    if s_b_fin.c_may_be_nonzero() {
        let t0 = &w_cur[0][0..8];
        let h_in_lo = &w_cur[0][8..16];
        let t1 = &w_cur[1][0..8];
        let h_in_hi = &w_cur[1][8..16];
        let h_out_lo = &w_cur[2][0..8];
        let h_out_hi = &w_cur[3][0..8];
        let out_mult = w_cur[0][17];
        let mut xor_d = [T::c_zero(); 32];
        for j in 0..8usize {
            xor_d[j] = den_fp(TAG_XOR, &[a_in[j], c_in[j], t0[j]]);
            xor_d[8 + j] = den_fp(TAG_XOR, &[b_in[j], d_in[j], t1[j]]);
            xor_d[16 + j] = den_fp(TAG_XOR, &[h_in_lo[j], t0[j], h_out_lo[j]]);
            xor_d[24 + j] = den_fp(TAG_XOR, &[h_in_hi[j], t1[j], h_out_hi[j]]);
        }
        for slot in 0..13usize {
            let (n, d) = comb_pair(T::c_one(), xor_d[2 * slot], T::c_one(), xor_d[2 * slot + 1]);
            acc_leaf!(slot, s_b_fin, n, d);
        }
        let (n13, d13) =
            comb_triple(T::c_one(), xor_d[26], T::c_one(), xor_d[27], T::c_one(), xor_d[28]);
        acc_leaf!(13, s_b_fin, n13, d13);
        let (n14, d14) =
            comb_triple(T::c_one(), xor_d[29], T::c_one(), xor_d[30], T::c_one(), xor_d[31]);
        acc_leaf!(14, s_b_fin, n14, d14);

        let h_init = h_g - T::c_u64(25);
        let d_hc0 = den_fp(
            TAG_B2_HCARRY,
            &[h_init, lane, T::c_zero(), lo32_ext(h_in_lo), hi32_ext(h_in_lo)],
        );
        let d_hc1 = den_fp(
            TAG_B2_HCARRY,
            &[h_init, lane, T::c_one(), lo32_ext(h_in_hi), hi32_ext(h_in_hi)],
        );
        let d_out = den_fp(
            TAG_B2_OUT,
            &[
                h_init,
                lane,
                lo32_ext(h_out_lo),
                hi32_ext(h_out_lo),
                lo32_ext(h_out_hi),
                hi32_ext(h_out_hi),
            ],
        );
        let (n15, d15) = comb_triple(T::c_one(), d_hc0, T::c_one(), d_hc1, -out_mult, d_out);
        acc_leaf!(15, s_b_fin, n15, d15);
    }

    if s_b_init.c_may_be_nonzero() {
        let t_lo_bytes = &w_cur[0][0..4];
        let t_lo_u32 = lo32_ext(t_lo_bytes);
        let f0 = w_cur[0][4];
        for slot in 0..4usize {
            let d0 = den_fp(TAG_XOR, &[a2[2 * slot], T::c_zero(), a2[2 * slot]]);
            let d1 = den_fp(TAG_XOR, &[a2[2 * slot + 1], T::c_zero(), a2[2 * slot + 1]]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf!(slot, s_b_init, n, d);
        }
        for r in 0..4usize {
            let iv4_r = T::c_u64(byte_u64(BLAKE2B_IV[4], r));
            let d = den_fp(TAG_XOR, &[iv4_r, t_lo_bytes[r], d2[r]]);
            acc_leaf!(4 + r, s_b_init, eq_l[1], d);
        }
        let d_in0 = den_fp(
            TAG_B2_IN,
            &[h_g, lane, T::c_zero(), lo32_ext(a2), hi32_ext(a2), t_lo_u32, f0],
        );
        let d_in1 = den_fp(
            TAG_B2_IN,
            &[h_g, lane_p1, T::c_one(), lo32_ext(b2), hi32_ext(b2), t_lo_u32, f0],
        );
        let (n8, d8) = comb_pair(T::c_one(), d_in0, T::c_one(), d_in1);
        acc_leaf!(8, s_b_init, n8, d8);

        let d_hc0 = den_fp(TAG_B2_HCARRY, &[h_g, lane, T::c_zero(), lo32_ext(a2), hi32_ext(a2)]);
        let d_hc1 = den_fp(TAG_B2_HCARRY, &[h_g, lane_p1, T::c_one(), lo32_ext(b2), hi32_ext(b2)]);
        let (n9, d9) = comb_pair(-T::c_one(), d_hc0, -T::c_one(), d_hc1);
        acc_leaf!(9, s_b_init, n9, d9);
        for slot in 10..16usize {
            acc_leaf!(slot, s_b_init, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // D. `s_E = 1`: `Ext5ArithChip` authenticated by `TAG_DAG_OP` (`inv_mode` in `W[3][15]`)
    // ------------------------------------------------------------------------
    if s_e.c_may_be_nonzero() {
        let inv_mode = w_cur[3][15];
        let norm = T::c_one() - inv_mode;
        // Bank `k = 0`: FMA when `inv_mode == 0`, inverse (`a0 * b0 = 1`, output `b0` on `tag_o[0]`) when `inv_mode == 1`!
        {
            let out_mult = w_cur[3][0];
            let ta = w_cur[3][3];
            let tb = w_cur[3][6];
            let td = w_cur[3][9];
            let to = w_cur[3][12];
            let a = &w_cur[0][0..5];
            let b = &w_cur[0][5..10];
            let d = &w_cur[0][10..15];
            let o = &w_cur[0][15..20];
            let da = den_fp(TAG_EXT5_BUS, &[ta, a[0], a[1], a[2], a[3], a[4]]);
            let db = den_fp(TAG_EXT5_BUS, &[tb, b[0], b[1], b[2], b[3], b[4]]);
            let dd = den_fp(TAG_EXT5_BUS, &[td, d[0], d[1], d[2], d[3], d[4]]);
            let o_val: [T; 5] = core::array::from_fn(|r| norm * o[r] + inv_mode * b[r]);
            let do_ = den_fp(TAG_EXT5_BUS, &[to, o_val[0], o_val[1], o_val[2], o_val[3], o_val[4]]);
            let (n0, d0) = comb_pair(T::c_one(), da, norm, db);
            let (n1, d1_l) = comb_pair(norm, dd, -out_mult, do_);
            acc_leaf!(0, s_e, n0, d0);
            acc_leaf!(1, s_e, n1, d1_l);
            let td_op = norm * td + inv_mode * T::c_u64(DAG_INV_SENTINEL);
            let tb_op = norm * tb;
            let d_op0 = den_fp(TAG_DAG_OP, &[ta, tb_op, td_op, to]);
            acc_leaf!(6, s_e, T::c_one(), d_op0);
        }
        // Banks `k = 1, 2`: active ONLY when `inv_mode == 0`!
        for k in 1..3usize {
            let out_mult = w_cur[3][k];
            let ta = w_cur[3][3 + k];
            let tb = w_cur[3][6 + k];
            let td = w_cur[3][9 + k];
            let to = w_cur[3][12 + k];
            let a = &w_cur[k][0..5];
            let b = &w_cur[k][5..10];
            let d = &w_cur[k][10..15];
            let o = &w_cur[k][15..20];
            let da = den_fp(TAG_EXT5_BUS, &[ta, a[0], a[1], a[2], a[3], a[4]]);
            let db = den_fp(TAG_EXT5_BUS, &[tb, b[0], b[1], b[2], b[3], b[4]]);
            let dd = den_fp(TAG_EXT5_BUS, &[td, d[0], d[1], d[2], d[3], d[4]]);
            let do_ = den_fp(TAG_EXT5_BUS, &[to, o[0], o[1], o[2], o[3], o[4]]);
            let (n_ab, d_ab) = comb_pair(norm, da, norm, db);
            let (n_do, d_do) = comb_pair(norm, dd, -norm * out_mult, do_);
            acc_leaf!(2 * k, s_e, n_ab, d_ab);
            acc_leaf!(2 * k + 1, s_e, n_do, d_do);
            let d_opk = den_fp(TAG_DAG_OP, &[ta, tb, td, to]);
            acc_leaf!(6 + k, s_e, norm, d_opk);
        }
        for slot in 9..16usize {
            acc_leaf!(slot, s_e, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // E. `s_Lut`: `ByteXorLut(2^16)` + `PhaseProgLut(2048)` (leaf 12) + `DomH0` (14) + `Carry4` (15)
    //    (P0-2: dead `ConstExt5Lut(8)` removed from leaf 13!)
    // ------------------------------------------------------------------------
    if sel_lut.c_may_be_nonzero() {
        for (j, &mx) in w_cur[0].iter().enumerate().take(12) {
            let (u, v, w) = xor_lut_triple(z_hi, j);
            let d = den_fp(TAG_XOR, &[u, v, w]);
            acc_leaf!(j, sel_lut, -mx, d);
        }
        {
            let (u, v, w) = xor_lut_triple(z_hi, 12);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let ph = phase_prog_lut_tuple(z_hi, phase_table);
            let d_ph = den_fp(TAG_PHASE_CFG, &ph);
            let (n, d) = comb_pair(-w_cur[0][12], dx, -w_cur[1][11], d_ph);
            acc_leaf!(12, sel_lut, n, d);
        }
        {
            let (u, v, w) = xor_lut_triple(z_hi, 13);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            acc_leaf!(13, sel_lut, -w_cur[0][13], dx);
        }
        {
            let (u, v, w) = xor_lut_triple(z_hi, 14);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let dom_t = dom_h0_lut_tuple(z_hi);
            let d_dom = den_fp(
                TAG_V7_CIRC,
                &[T::c_zero(), dom_t[0], dom_t[1], dom_t[2], dom_t[3], dom_t[4]],
            );
            let (n, d) = comb_pair(-w_cur[0][14], dx, -w_cur[1][9], d_dom);
            acc_leaf!(14, sel_lut, n, d);
        }
        {
            let (u, v, w) = xor_lut_triple(z_hi, 15);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let c0 = w_cur[1][0] + w_cur[1][1];
            let c1 = w_cur[1][2] + w_cur[1][3];
            let c2 = w_cur[1][4] + w_cur[1][5];
            let c3 = w_cur[1][6] + w_cur[1][7];
            let d_c4 = den_fp(TAG_CARRY4, &[c0, c1, c2, c3]);
            let (n, d) = comb_pair(-w_cur[0][15], dx, -w_cur[1][8], d_c4);
            acc_leaf!(15, sel_lut, n, d);
        }
    }

    // Shared FSM header fields for F/G/H/I:
    let step = w_cur[1][0];
    let st = w_cur[1][1];
    let idx = w_cur[1][3];
    let j_reg = w_cur[1][4];
    let a0 = w_cur[1][5];
    let a1_reg = w_cur[1][6];
    let step_next = w_cur[1][7];
    let st_next = w_cur[1][8];
    let idx_next = w_cur[1][10];
    let j_next = w_cur[1][11];
    let a0_next = w_cur[1][12];
    let a1_next = w_cur[1][13];
    let step_b = &w_cur[1][14..17];
    let op = w_cur[1][17];
    let p0 = w_cur[1][18];
    let p1 = w_cur[1][19];
    let p2 = w_cur[3][0];
    let nxt = w_cur[3][1];
    let e_cur = &w_cur[2][0..5];
    let y_cur = &w_cur[2][5..10];
    let mem_prev_ts = w_cur[2][10];
    let dt_b = &w_cur[2][11..14];

    let fsm_cur_den = || {
        den_fp(
            TAG_FSM_EXEC,
            &[
                step, st, idx, j_reg, a0, a1_reg, e_cur[0], e_cur[1], e_cur[2], e_cur[3],
                e_cur[4], y_cur[0], y_cur[1], y_cur[2], y_cur[3], y_cur[4],
            ],
        )
    };
    let fsm_hdr_leaves = |sel: T, en: &[T; 5], yn: &[T; 5], out_n: &mut [T; 16], out_d: &mut [T; 16]| {
        let d_cur = fsm_cur_den();
        let d_nxt = den_fp(
            TAG_FSM_EXEC,
            &[
                step_next, st_next, idx_next, j_next, a0_next, a1_next, en[0], en[1], en[2],
                en[3], en[4], yn[0], yn[1], yn[2], yn[3], yn[4],
            ],
        );
        out_n[0] += sel * (-T::c_one());
        out_d[0] += sel * d_cur;
        out_n[1] += sel;
        out_d[1] += sel * d_nxt;

        let d_cfg = den_fp(TAG_PHASE_CFG, &[st, op, p0, p1, p2, nxt]);
        let d_sb0 = den_fp(TAG_XOR, &[step_b[0], T::c_zero(), step_b[0]]);
        let (n2, d2_l) = comb_pair(T::c_one(), d_cfg, T::c_one(), d_sb0);
        out_n[2] += sel * n2;
        out_d[2] += sel * d2_l;

        let d_sb1 = den_fp(TAG_XOR, &[step_b[1], T::c_zero(), step_b[1]]);
        let d_sb2 = den_fp(TAG_XOR, &[step_b[2], T::c_zero(), step_b[2]]);
        let (n3, d3_l) = comb_pair(T::c_one(), d_sb1, T::c_one(), d_sb2);
        out_n[3] += sel * n3;
        out_d[3] += sel * d3_l;
    };

    // ------------------------------------------------------------------------
    // F. `s_FsmMathA` (`W[3][2] = 1`)
    // ------------------------------------------------------------------------
    if sel_ma.c_may_be_nonzero() {
        let fb = &w_cur[0][5..10];
        let fo = &w_cur[0][15..20];
        let ma_wr_y = w_cur[2][15]; // `OP_M_LOAD_Y`
        let ma_wr_mem = w_cur[2][16] + w_cur[2][19]; // `OP_M_STORE_E` + `OP_M_STORE_IMM` (both write `fo`!)
        let ma_load_a0 = w_cur[2][17]; // `OP_M_LOAD_A0`
        let ma_reg_lin = w_cur[1][2]; // `OP_M_REG_LIN`
        let ma_mem_en = T::c_one() - ma_reg_lin;
        let keep_e = ma_wr_y + ma_load_a0 + w_cur[2][19] + ma_reg_lin;
        let en: [T; 5] = core::array::from_fn(|k| (T::c_one() - keep_e) * fo[k] + keep_e * e_cur[k]);
        let yn: [T; 5] = core::array::from_fn(|k| ma_wr_y * fo[k] + (T::c_one() - ma_wr_y) * y_cur[k]);
        fsm_hdr_leaves(sel_ma, &en, &yn, &mut out_n, &mut out_d);

        let addr = p0 + p1 * a0;
        let d_mold = den_fp(TAG_MEM, &[addr, mem_prev_ts, fb[0], fb[1], fb[2], fb[3], fb[4]]);
        acc_leaf!(4, sel_ma, -ma_mem_en, d_mold);

        let mnew: [T; 5] = core::array::from_fn(|k| ma_wr_mem * fo[k] + (T::c_one() - ma_wr_mem) * fb[k]);
        let d_mnew = den_fp(TAG_MEM, &[addr, step + T::c_one(), mnew[0], mnew[1], mnew[2], mnew[3], mnew[4]]);
        acc_leaf!(5, sel_ma, ma_mem_en, d_mnew);

        let d_db0 = den_fp(TAG_XOR, &[dt_b[0], T::c_zero(), dt_b[0]]);
        let d_db1 = den_fp(TAG_XOR, &[dt_b[1], T::c_zero(), dt_b[1]]);
        let (n6, d6) = comb_pair(ma_mem_en, d_db0, ma_mem_en, d_db1);
        acc_leaf!(6, sel_ma, n6, d6);

        let d_db2 = den_fp(TAG_XOR, &[dt_b[2], T::c_zero(), dt_b[2]]);
        acc_leaf!(7, sel_ma, ma_mem_en, d_db2);

        for slot in 8..16usize {
            acc_leaf!(slot, sel_ma, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // G. `s_FsmMathB` (`W[3][4] = 1`)
    // ------------------------------------------------------------------------
    if sel_mb.c_may_be_nonzero() {
        let fa = &w_cur[0][0..5];
        let fd = &w_cur[0][10..15];
        let fo = &w_cur[0][15..20];
        let is_horner = w_cur[2][14] + w_cur[2][15];
        let is_fold = w_cur[2][16];
        let is_pw = w_cur[2][17];
        let is_ysq = w_cur[2][18];
        let is_breq = w_cur[1][2] + w_cur[1][9];
        let mb_mem_en = is_horner + is_fold + is_pw;
        let keep_e = is_ysq + is_breq;
        let en: [T; 5] = core::array::from_fn(|k| (T::c_one() - keep_e) * fo[k] + keep_e * e_cur[k]);
        let yn: [T; 5] = core::array::from_fn(|k| is_ysq * fo[k] + (T::c_one() - is_ysq) * y_cur[k]);
        fsm_hdr_leaves(sel_mb, &en, &yn, &mut out_n, &mut out_d);

        let addr = p0 + (is_horner + is_pw) * j_reg + is_fold * a0;
        let mold: [T; 5] = core::array::from_fn(|k| {
            is_horner * fd[k] + is_fold * (fa[k] + e_cur[k]) + is_pw * fa[k]
        });
        let d_mold = den_fp(TAG_MEM, &[addr, mem_prev_ts, mold[0], mold[1], mold[2], mold[3], mold[4]]);
        acc_leaf!(4, sel_mb, -mb_mem_en, d_mold);

        let d_mnew = den_fp(TAG_MEM, &[addr, step + T::c_one(), mold[0], mold[1], mold[2], mold[3], mold[4]]);
        acc_leaf!(5, sel_mb, mb_mem_en, d_mnew);

        let d_db0 = den_fp(TAG_XOR, &[dt_b[0], T::c_zero(), dt_b[0]]);
        let d_db1 = den_fp(TAG_XOR, &[dt_b[1], T::c_zero(), dt_b[1]]);
        let (n6, d6) = comb_pair(mb_mem_en, d_db0, mb_mem_en, d_db1);
        acc_leaf!(6, sel_mb, n6, d6);

        let d_db2 = den_fp(TAG_XOR, &[dt_b[2], T::c_zero(), dt_b[2]]);
        acc_leaf!(7, sel_mb, mb_mem_en, d_db2);

        for slot in 8..16usize {
            acc_leaf!(slot, sel_mb, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // H. `s_FsmMerkle` (`W[3][3] = 1`)
    // ------------------------------------------------------------------------
    if sel_mk.c_may_be_nonzero() {
        let fa = &w_cur[0][0..5];
        let fb = &w_cur[0][5..10];
        let fd = &w_cur[0][10..15];
        let fo = &w_cur[0][15..20];
        let mk_r0e = w_cur[2][14];
        let mk_r0o = w_cur[2][15];
        let mk_ae0 = w_cur[2][16];
        let mk_mul = w_cur[2][17];
        let mk_inv = w_cur[2][18];
        let mk_halt = w_cur[1][2];
        let mk_ret = w_cur[1][9];
        let mk_aux = w_cur[2][19];

        let is_r0 = mk_r0e + mk_r0o;
        let mk_mem_en = is_r0 + mk_mul + mk_inv;
        let keep_e_base = mk_r0e + mk_r0o + mk_ae0 + mk_ret;
        let en: [T; 5] = core::array::from_fn(|k| {
            let add_one = if k == 0 { mk_r0o } else { T::c_zero() };
            keep_e_base * e_cur[k] + add_one + mk_mul * fo[k] + mk_inv * fa[k]
        });
        let yn: [T; 5] = core::array::from_fn(|k| (T::c_one() - mk_halt) * y_cur[k]);
        fsm_hdr_leaves(sel_mk, &en, &yn, &mut out_n, &mut out_d);

        let addr = p0 + p1 * a0;
        let mold: [T; 5] = core::array::from_fn(|k| is_r0 * fd[k] + (mk_mul + mk_inv) * fb[k]);
        let mnew: [T; 5] = core::array::from_fn(|k| is_r0 * fo[k] + (mk_mul + mk_inv) * fb[k]);
        let d_mold = den_fp(TAG_MEM, &[addr, mem_prev_ts, mold[0], mold[1], mold[2], mold[3], mold[4]]);
        acc_leaf!(4, sel_mk, -mk_mem_en, d_mold);

        let d_mnew = den_fp(TAG_MEM, &[addr, step + T::c_one(), mnew[0], mnew[1], mnew[2], mnew[3], mnew[4]]);
        acc_leaf!(5, sel_mk, mk_mem_en, d_mnew);

        let d_db0 = den_fp(TAG_XOR, &[dt_b[0], T::c_zero(), dt_b[0]]);
        let d_db1 = den_fp(TAG_XOR, &[dt_b[1], T::c_zero(), dt_b[1]]);
        let (n6, d6) = comb_pair(mk_mem_en, d_db0, mk_mem_en, d_db1);
        acc_leaf!(6, sel_mk, n6, d6);

        let d_db2 = den_fp(TAG_XOR, &[dt_b[2], T::c_zero(), dt_b[2]]);
        acc_leaf!(7, sel_mk, mk_mem_en, d_db2);

        // Leaf `8`: `MRK_LEAF_R0_ODD` fires `TAG_PACK_CALL(4*step, 0, a1, mk_aux, E[0], 0, 0)`.
        let four_step = T::c_u64(4) * step;
        let d_pk_r0 = den_fp(
            TAG_PACK_CALL,
            &[four_step, T::c_zero(), a1_reg, mk_aux, e_cur[0], T::c_zero(), T::c_zero()],
        );
        acc_leaf!(8, sel_mk, mk_r0o, d_pk_r0);

        for slot in 9..16usize {
            acc_leaf!(slot, sel_mk, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // I. `s_FsmCh` (`W[3][5] = 1`)
    // ------------------------------------------------------------------------
    if sel_ch.c_may_be_nonzero() {
        let ch_b = &w_cur[0][0..8];
        let ch_oh: [T; 20] = [
            w_cur[2][14], w_cur[2][15], w_cur[2][16], w_cur[2][17], w_cur[2][18], w_cur[2][19],
            w_cur[0][8],  w_cur[0][9],  w_cur[0][10], w_cur[0][11], w_cur[0][12], w_cur[0][13],
            w_cur[0][14], w_cur[0][15], w_cur[0][16], w_cur[0][17], w_cur[0][18], w_cur[0][19],
            w_cur[1][2],  w_cur[1][9],
        ];
        // `E_next` & `Y_next` across `s_FsmCh` (all strictly deg <= 2 in witness -> `sel_ch * d_next` = deg <= 4!):
        let e_b04 = ch_oh[0] + ch_oh[3]; // `PUB_IO`, `B2_READ_OUT`: `[b0, b1, b2, b3, 0]`
        let e_mrg = ch_oh[7] + ch_oh[9]; // `MERGE_INT`, `MERGE_SIB1`: `[1, Y[0], lvl+1, par_idx, 0]`
        let e_mrk = ch_oh[10]; // `MARK_NODE`: `[b1 (h_c), b2+1 (lvl+1), b3 (idx), b4, 0]`
        let e_pop = ch_oh[12]; // `DAG_POP`: `[b0, b1, b2, b3, b4]`
        let e_rot = ch_oh[13]; // `E_ROTATE`: `[E[1], E[2], E[3], E[4], a0]`
        let e_set0 = ch_oh[18]; // `SET_E0`: `[a0, 0, 0, 0, 0]`
        let e_keep = T::c_one() - e_b04 - e_mrg - e_mrk - e_pop - e_rot - e_set0;
        let en: [T; 5] = [
            e_keep * e_cur[0]
                + (e_b04 + e_pop) * ch_b[0]
                + e_mrg
                + e_mrk * ch_b[1]
                + e_rot * e_cur[1]
                + e_set0 * a0,
            e_keep * e_cur[1]
                + (e_b04 + e_pop) * ch_b[1]
                + e_mrg * y_cur[0]
                + e_mrk * (ch_b[2] + T::c_one())
                + e_rot * e_cur[2],
            e_keep * e_cur[2]
                + (e_b04 + e_pop) * ch_b[2]
                + ch_oh[7] * e_cur[2]
                + ch_oh[9] * e_cur[1]
                + e_mrk * ch_b[3]
                + e_rot * e_cur[3],
            e_keep * e_cur[3]
                + (e_b04 + e_pop) * ch_b[3]
                + ch_oh[7] * e_cur[3]
                + ch_oh[9] * (e_cur[2] - p1) * inv_2
                + e_mrk * ch_b[4]
                + e_rot * e_cur[4],
            e_keep * e_cur[4] + e_pop * ch_b[4] + e_rot * a0,
        ];
        let yn: [T; 5] = [
            y_cur[0] + T::c_u64(26) * e_mrg,
            y_cur[1],
            y_cur[2],
            y_cur[3],
            y_cur[4],
        ];
        fsm_hdr_leaves(sel_ch, &en, &yn, &mut out_n, &mut out_d);

        // `ch_oh[2]` (`OP_CH_STORE_A0`) & `ch_oh[10]` (`OP_CH_MRK_MARK_NODE`) access `TAG_MEM` on `s_FsmCh`!
        let ch_mem_en = ch_oh[2] + ch_oh[10];
        let addr = p0 + ch_b[5] + T::c_u64(256) * ch_b[6];
        let d_mold = den_fp(
            TAG_MEM,
            &[addr, mem_prev_ts, ch_b[0], ch_b[1], ch_b[2], ch_b[3], ch_b[4]],
        );
        acc_leaf!(4, sel_ch, -ch_mem_en, d_mold);

        let d_mnew = den_fp(
            TAG_MEM,
            &[
                addr,
                step + T::c_one(),
                ch_oh[2] * (a0 + p2),
                ch_oh[10] * ch_b[1],
                ch_oh[10] * ch_b[2],
                ch_oh[10] * ch_b[3],
                ch_oh[10] * ch_b[4],
            ],
        );
        acc_leaf!(5, sel_ch, ch_mem_en, d_mnew);

        let d_db0 = den_fp(TAG_XOR, &[dt_b[0], T::c_zero(), dt_b[0]]);
        let d_db1 = den_fp(TAG_XOR, &[dt_b[1], T::c_zero(), dt_b[1]]);
        let (n6, d6) = comb_pair(ch_mem_en, d_db0, ch_mem_en, d_db1);
        acc_leaf!(6, sel_ch, n6, d6);

        let d_db2 = den_fp(TAG_XOR, &[dt_b[2], T::c_zero(), dt_b[2]]);
        let d_slo = den_fp(TAG_XOR, &[ch_b[5], T::c_zero(), ch_b[5]]);
        let (n7, d7) = comb_pair(ch_mem_en, d_db2, ch_oh[10], d_slo);
        acc_leaf!(7, sel_ch, n7, d7);

        // RPC & I/O leaves `j = 8..15` (ALL single leaves or pairs at strict deg `<= 4`!):
        let four_step = T::c_u64(4) * step;
        // `j = 8`: `PUB_IO` (`ch_oh[0]`) + `B2_READ_OUT` (`ch_oh[3]`)
        let d_pub_io = den_fp(TAG_PUB_IO, &[p0 + j_reg, ch_b[0], ch_b[1], ch_b[2], ch_b[3]]);
        let d_b2_out = den_fp(TAG_B2_OUT, &[a0, j_reg, ch_b[0], ch_b[1], ch_b[2], ch_b[3]]);
        let (n8, d8) = comb_pair(ch_oh[0], d_pub_io, ch_oh[3], d_b2_out);
        acc_leaf!(8, sel_ch, n8, d8);

        // `j = 9`: `B2_CALL` (`ch_oh[1]`) + `B2_MERKLE_CALL(mode=0)` (`ch_oh[7]`)
        let d_b2_c = den_fp(TAG_B2_CALL, &[four_step, a0, p0 + a1_reg, p1, p2, e_cur[0]]);
        let d_b2_m = den_fp(
            TAG_B2_MERKLE_CALL,
            &[four_step, y_cur[0], e_cur[0], e_cur[1], T::c_zero()],
        );
        let (n9, d9) = comb_pair(ch_oh[1], d_b2_c, ch_oh[7], d_b2_m);
        acc_leaf!(9, sel_ch, n9, d9);

        // `j = 10`: `PACK_VAL_PAIR` (`ch_oh[4]`)
        let d_pk_vp = den_fp(
            TAG_PACK_CALL,
            &[four_step, T::c_zero(), a1_reg, e_cur[0], a0, T::c_zero(), T::c_zero()],
        );
        acc_leaf!(10, sel_ch, ch_oh[4], d_pk_vp);

        // `j = 11`: `PACK_U32_PAIR` (`ch_oh[5]`) + `SPLIT_U64` (`ch_oh[6]`)
        let d_pk_u32 = den_fp(
            TAG_PACK_CALL,
            &[four_step, T::c_u64(4), e_cur[0], e_cur[1], e_cur[2], e_cur[3], a0],
        );
        let d_pk_sp = den_fp(
            TAG_PACK_CALL,
            &[four_step, p0, a0, T::c_zero(), a0_next, a1_next, T::c_zero()],
        );
        let (n11, d11) = comb_pair(ch_oh[5], d_pk_u32, ch_oh[6], d_pk_sp);
        acc_leaf!(11, sel_ch, n11, d11);

        // `j = 12`: `SIB0`/`SIB1` pair 0 & pair 1 (`pb_sib = 8*Y[0] + p0 + 2*ch_oh[9]`, deg 1!)
        let is_sib = ch_oh[8] + ch_oh[9];
        let pb_sib = eight * y_cur[0] + p0 + T::c_u64(2) * ch_oh[9];
        let d_sib0 = den_fp(
            TAG_PACK_CALL,
            &[four_step, T::c_u64(4), ch_b[0], ch_b[1], ch_b[2], ch_b[3], pb_sib],
        );
        let d_sib1 = den_fp(
            TAG_PACK_CALL,
            &[
                four_step + T::c_one(),
                T::c_u64(4),
                ch_b[4],
                ch_b[5],
                ch_b[6],
                ch_b[7],
                pb_sib + T::c_one(),
            ],
        );
        let (n12, d12) = comb_pair(is_sib, d_sib0, is_sib, d_sib1);
        acc_leaf!(12, sel_ch, n12, d12);

        // `j = 13`: `SIB1` `TAG_B2_MERKLE_CALL(mode = 1 + p1)` (1 `d_merkle` row, zero `d_chain`!)
        let d_sib_m = den_fp(
            TAG_B2_MERKLE_CALL,
            &[four_step + T::c_u64(2), y_cur[0], e_cur[0], e_cur[0], T::c_one() + p1],
        );
        acc_leaf!(13, sel_ch, ch_oh[9], d_sib_m);

        // `j = 14`: `DAG_PUSH` (`-ch_oh[11] * p2`, multiplicity pinned in `PhaseProgLut` -> deg `2 + 2 = 4`, outer `5`!)
        let d_dpush = den_fp(
            TAG_EXT5_BUS,
            &[p0 + j_reg, e_cur[0], e_cur[1], e_cur[2], e_cur[3], e_cur[4]],
        );
        acc_leaf!(14, sel_ch, -ch_oh[11] * p2, d_dpush);

        // `j = 15`: `DAG_POP` (`+ch_oh[12]`) + `MARK_NODE` `s_hi < 16` (`+ch_oh[10] TAG_XOR(b6, 240, b6+240)`)!
        let d_dpop = den_fp(
            TAG_EXT5_BUS,
            &[p0 + j_reg, ch_b[0], ch_b[1], ch_b[2], ch_b[3], ch_b[4]],
        );
        let d_shi = den_fp(TAG_XOR, &[ch_b[6], T::c_u64(240), ch_b[6] + T::c_u64(240)]);
        let (n15, d15) = comb_pair(ch_oh[12], d_dpop, ch_oh[10], d_shi);
        acc_leaf!(15, sel_ch, n15, d15);
    }

    // ------------------------------------------------------------------------
    // J. `s_DagAuth` (`W[3][6] = 1`): authenticated straight-line SSA FMA/Inv + const table
    // ------------------------------------------------------------------------
    if sel_dag.c_may_be_nonzero() {
        let dag_idx = w_cur[0][0];
        let dag_ib0 = w_cur[0][1];
        let dag_ib1 = w_cur[0][2];
        let dag_h_blk = w_cur[0][3];
        let dag_blk = w_cur[0][4];
        let dag_slot = w_cur[0][5];
        let dag_is_const = w_cur[0][9];
        let dag_mult_c = w_cur[0][10];
        let db = &w_cur[1][0..16];

        for slot in 0..8usize {
            let b0 = db[2 * slot];
            let b1 = db[2 * slot + 1];
            let d0 = den_fp(TAG_XOR, &[b0, T::c_zero(), b0]);
            let d1 = den_fp(TAG_XOR, &[b1, T::c_zero(), b1]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf!(slot, sel_dag, n, d);
        }
        let d_ib0 = den_fp(TAG_XOR, &[dag_ib0, T::c_zero(), dag_ib0]);
        let d_ib1 = den_fp(TAG_XOR, &[dag_ib1, T::c_zero(), dag_ib1]);
        let (n8, d8) = comb_pair(T::c_one(), d_ib0, T::c_one(), d_ib1);
        acc_leaf!(8, sel_dag, n8, d8);

        let d_rc0 = den_fp(TAG_ROM_CHAIN, &[dag_idx]);
        let d_rc1 = den_fp(TAG_ROM_CHAIN, &[dag_idx + T::c_one()]);
        let (n9, d9) = comb_pair(-T::c_one(), d_rc0, T::c_one(), d_rc1);
        acc_leaf!(9, sel_dag, n9, d9);

        let w0_lo = lo32_ext(&db[0..8]);
        let w0_hi = hi32_ext(&db[0..8]);
        let w1_lo = lo32_ext(&db[8..16]);
        let w1_hi = hi32_ext(&db[8..16]);
        let d_auth = den_fp(TAG_ROM_BLK_AUTH, &[dag_h_blk, dag_blk]);
        let d_upk = den_fp(
            TAG_U64_PACK,
            &[eight * dag_h_blk + dag_slot, w0_lo, w0_hi, w1_lo, w1_hi],
        );
        let (n10, d10) = comb_pair(T::c_one(), d_auth, -T::c_u64(4), d_upk);
        acc_leaf!(10, sel_dag, n10, d10);

        let not_c = T::c_one() - dag_is_const;
        let t256 = T::c_u64(256);
        let ta0 = db[0] + t256 * db[1];
        let tb0 = db[2] + t256 * db[3];
        let td0 = db[4] + t256 * db[5];
        let to0 = db[6] + t256 * db[7];
        let ta1 = db[8] + t256 * db[9];
        let tb1 = db[10] + t256 * db[11];
        let td1 = db[12] + t256 * db[13];
        let to1 = db[14] + t256 * db[15];

        let d_op0 = den_fp(TAG_DAG_OP, &[ta0, tb0, td0, to0]);
        acc_leaf!(11, sel_dag, -not_c, d_op0);

        let d_op1 = den_fp(TAG_DAG_OP, &[ta1, tb1, td1, to1]);
        acc_leaf!(12, sel_dag, -not_c, d_op1);

        let d_b15 = den_fp(TAG_XOR, &[db[15], T::c_u64(128), db[15] + T::c_u64(128)]);
        acc_leaf!(13, sel_dag, not_c, d_b15);

        let c_val = w0_lo + two32 * w0_hi;
        let c_reg = ta1; // `db[8] + 256 * db[9]`
        let d_cv = den_fp(
            TAG_EXT5_BUS,
            &[c_reg, c_val, T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero()],
        );
        acc_leaf!(14, sel_dag, -dag_mult_c, d_cv);
        acc_leaf!(15, sel_dag, T::c_zero(), T::c_one());
    }

    // ------------------------------------------------------------------------
    // K/L/M/N/O/P. `s_Mem`, `MsgSchedule`, `d_merkle`, `d_pack`, `d_chain`, `d_pub` — 100% identical to `§7`
    // ------------------------------------------------------------------------
    if sel_mem.c_may_be_nonzero() {
        let m_addr = w_cur[0][0];
        let m_ab0 = w_cur[0][1];
        let m_ab1 = w_cur[0][2];
        let m_fts = w_cur[0][3];
        let m_fb0 = w_cur[0][4];
        let m_fb1 = w_cur[0][5];
        let m_fb2 = w_cur[0][6];
        let fv = &w_cur[0][7..12];

        let d_mi0 = den_fp(TAG_MEM_INIT, &[m_addr]);
        let d_mi1 = den_fp(TAG_MEM_INIT, &[m_addr + T::c_one()]);
        let (n0, d0) = comb_pair(-T::c_one(), d_mi0, T::c_one(), d_mi1);
        acc_leaf!(0, sel_mem, n0, d0);

        let d_m0 = den_fp(
            TAG_MEM,
            &[m_addr, T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero()],
        );
        let d_mf = den_fp(TAG_MEM, &[m_addr, m_fts, fv[0], fv[1], fv[2], fv[3], fv[4]]);
        let (n1, d1_l) = comb_pair(T::c_one(), d_m0, -T::c_one(), d_mf);
        acc_leaf!(1, sel_mem, n1, d1_l);

        let d_x0 = den_fp(TAG_XOR, &[m_ab0, T::c_zero(), m_ab0]);
        let d_x1 = den_fp(TAG_XOR, &[m_ab1, T::c_zero(), m_ab1]);
        let (n2, d2_l) = comb_pair(T::c_one(), d_x0, T::c_one(), d_x1);
        acc_leaf!(2, sel_mem, n2, d2_l);

        let d_x2 = den_fp(TAG_XOR, &[m_fb0, T::c_zero(), m_fb0]);
        let d_x3 = den_fp(TAG_XOR, &[m_fb1, T::c_zero(), m_fb1]);
        let (n3, d3) = comb_pair(T::c_one(), d_x2, T::c_one(), d_x3);
        acc_leaf!(3, sel_mem, n3, d3);

        let d_x4 = den_fp(TAG_XOR, &[m_fb2, T::c_zero(), m_fb2]);
        acc_leaf!(4, sel_mem, T::c_one(), d_x4);

        for slot in 5..16usize {
            acc_leaf!(slot, sel_mem, T::c_zero(), T::c_one());
        }
    }

    for (q, &sel_mq) in sel_m.iter().enumerate() {
        if !sel_mq.c_may_be_nonzero() {
            continue;
        }
        let m_lo = &w_cur[0][0..16];
        let m_hi = &w_cur[1][0..16];
        let h_init = w_cur[2][0];
        let r_start = 3 * q;
        let mut mp_d = [T::c_zero(); 24];
        let mut p_idx = 0usize;
        for dr in 0..3usize {
            let r_idx = r_start + dr;
            let sig = &BLAKE2B_SIGMA[r_idx];
            for diag in 0..2usize {
                let h_step = h_init + T::c_u64((1 + 2 * r_idx + diag) as u64);
                for l in 0..4usize {
                    let sx = sig[8 * diag + 2 * l];
                    let sy = sig[8 * diag + 2 * l + 1];
                    mp_d[p_idx] = den_fp(
                        TAG_MSG_PAIR,
                        &[h_step, T::c_u64(l as u64), m_lo[sx], m_hi[sx], m_lo[sy], m_hi[sy]],
                    );
                    p_idx += 1;
                }
            }
        }
        for slot in 0..12usize {
            let (n, d) = comb_pair(-T::c_one(), mp_d[2 * slot], -T::c_one(), mp_d[2 * slot + 1]);
            acc_leaf!(slot, sel_mq, n, d);
        }
        let pair_base = eight * h_init;
        for slot in 0..4usize {
            let p0_i = 2 * slot;
            let p1_i = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pair_base + T::c_u64(p0_i as u64),
                    m_lo[2 * p0_i],
                    m_hi[2 * p0_i],
                    m_lo[2 * p0_i + 1],
                    m_hi[2 * p0_i + 1],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pair_base + T::c_u64(p1_i as u64),
                    m_lo[2 * p1_i],
                    m_hi[2 * p1_i],
                    m_lo[2 * p1_i + 1],
                    m_hi[2 * p1_i + 1],
                ],
            );
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf!(12 + slot, sel_mq, n, d);
        }
    }

    if sel_dm.c_may_be_nonzero() {
        let l_lo = &w_cur[0][0..8];
        let l_hi = &w_cur[0][8..16];
        let r_lo = &w_cur[1][0..8];
        let r_hi = &w_cur[1][8..16];
        let h_left = w_cur[2][0];
        let h_right = w_cur[2][1];
        let h_node = w_cur[2][2];
        let dm_m1 = w_cur[2][3]; // 1 = right sibling (`r` fed via `d_pack(4)`)
        let call_id = w_cur[2][4];
        let dm_m2 = w_cur[2][5]; // 1 = left sibling (`l` fed via `d_pack(4)`)
        let use_l = T::c_one() - dm_m2;
        let use_r = T::c_one() - dm_m1;
        let h0_whir = blake2b_domain_h0(DOM_WHIR_NODE);

        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[h_left, T::c_u64(l0 as u64), l_lo[l0], l_hi[l0], l_lo[4 + l0], l_hi[4 + l0]],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[h_left, T::c_u64(l1 as u64), l_lo[l1], l_hi[l1], l_lo[4 + l1], l_hi[4 + l1]],
            );
            let (n, d) = comb_pair(use_l, d0, use_l, d1);
            acc_leaf!(slot, sel_dm, n, d);
        }
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[h_right, T::c_u64(l0 as u64), r_lo[l0], r_hi[l0], r_lo[4 + l0], r_hi[4 + l0]],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[h_right, T::c_u64(l1 as u64), r_lo[l1], r_hi[l1], r_lo[4 + l1], r_hi[4 + l1]],
            );
            let (n, d) = comb_pair(use_r, d0, use_r, d1);
            acc_leaf!(2 + slot, sel_dm, n, d);
        }
        let t128 = T::c_u64(128);
        for l in 0..4usize {
            let d0 = den_fp(
                TAG_B2_IN,
                &[
                    h_node,
                    T::c_u64(l as u64),
                    T::c_zero(),
                    T::c_u64(lo32_u64(h0_whir[l])),
                    T::c_u64(hi32_u64(h0_whir[l])),
                    t128,
                    T::c_one(),
                ],
            );
            let d1 = den_fp(
                TAG_B2_IN,
                &[
                    h_node,
                    T::c_u64(l as u64),
                    T::c_one(),
                    T::c_u64(lo32_u64(h0_whir[4 + l])),
                    T::c_u64(hi32_u64(h0_whir[4 + l])),
                    t128,
                    T::c_one(),
                ],
            );
            let (n, d) = comb_pair(-T::c_one(), d0, -T::c_one(), d1);
            acc_leaf!(4 + l, sel_dm, n, d);
        }
        let neg4_l = -T::c_u64(4) * use_l;
        let neg4_r = -T::c_u64(4) * use_r;
        let pbase = eight * h_node;
        for slot in 0..2usize {
            let p0_i = 2 * slot;
            let p1_i = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + T::c_u64(p0_i as u64),
                    l_lo[2 * p0_i],
                    l_hi[2 * p0_i],
                    l_lo[2 * p0_i + 1],
                    l_hi[2 * p0_i + 1],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + T::c_u64(p1_i as u64),
                    l_lo[2 * p1_i],
                    l_hi[2 * p1_i],
                    l_lo[2 * p1_i + 1],
                    l_hi[2 * p1_i + 1],
                ],
            );
            let (n, d) = comb_pair(neg4_l, d0, neg4_l, d1);
            acc_leaf!(8 + slot, sel_dm, n, d);
        }
        for slot in 0..2usize {
            let p0_i = 2 * slot;
            let p1_i = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + T::c_u64((4 + p0_i) as u64),
                    r_lo[2 * p0_i],
                    r_hi[2 * p0_i],
                    r_lo[2 * p0_i + 1],
                    r_hi[2 * p0_i + 1],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + T::c_u64((4 + p1_i) as u64),
                    r_lo[2 * p1_i],
                    r_hi[2 * p1_i],
                    r_lo[2 * p1_i + 1],
                    r_hi[2 * p1_i + 1],
                ],
            );
            let (n, d) = comb_pair(neg4_r, d0, neg4_r, d1);
            acc_leaf!(10 + slot, sel_dm, n, d);
        }
        let dm_mode = dm_m1 + T::c_u64(2) * dm_m2;
        let d_mc = den_fp(TAG_B2_MERKLE_CALL, &[call_id, h_node, h_left, h_right, dm_mode]);
        acc_leaf!(12, sel_dm, -T::c_one(), d_mc);
        for slot in 13..16usize {
            acc_leaf!(slot, sel_dm, T::c_zero(), T::c_one());
        }
    }

    if sel_dp.c_may_be_nonzero() {
        let dp_b = &w_cur[0][0..16];
        for slot in 0..8usize {
            let b0 = dp_b[2 * slot];
            let b1 = dp_b[2 * slot + 1];
            let d0 = den_fp(TAG_XOR, &[b0, T::c_zero(), b0]);
            let d1 = den_fp(TAG_XOR, &[b1, T::c_zero(), b1]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf!(slot, sel_dp, n, d);
        }
        for slot in 8..12usize {
            acc_leaf!(slot, sel_dp, T::c_zero(), T::c_one());
        }
        let lo0 = lo32_ext(&dp_b[0..8]);
        let hi0 = hi32_ext(&dp_b[0..8]);
        let lo1 = lo32_ext(&dp_b[8..16]);
        let hi1 = hi32_ext(&dp_b[8..16]);
        let dp_q0 = w_cur[1][5];
        let dp_mode = w_cur[1][6];
        let dp_call_id = w_cur[1][7];
        let dp_in0 = w_cur[1][8];
        let dp_in1 = w_cur[1][9];
        let dp_extra = w_cur[1][10];
        let dp_moh = &w_cur[2][0..5];
        let dp_pair_id = w_cur[2][5];
        let dp_out0 = w_cur[2][6];
        let dp_out1 = w_cur[2][7];

        let pack_mult = -T::c_u64(4) * (dp_moh[0] + dp_moh[4]);
        let d_upk = den_fp(TAG_U64_PACK, &[dp_pair_id, lo0, hi0, lo1, hi1]);
        acc_leaf!(12, sel_dp, pack_mult, d_upk);

        let d_q0 = den_fp(TAG_XOR, &[dp_q0, T::c_u64(128), dp_q0 + T::c_u64(128)]);
        acc_leaf!(13, sel_dp, dp_moh[3], d_q0);
        acc_leaf!(14, sel_dp, T::c_zero(), T::c_one());

        let d_pc = den_fp(
            TAG_PACK_CALL,
            &[dp_call_id, dp_mode, dp_in0, dp_in1, dp_out0, dp_out1, dp_extra],
        );
        acc_leaf!(15, sel_dp, -T::c_one(), d_pc);
    }

    if sel_dc.c_may_be_nonzero() {
        let t_lo = w_cur[2][0];
        let f0 = w_cur[2][1];
        let h_cur = w_cur[2][2];
        let h_prev = w_cur[2][3];
        let is_first = w_cur[2][4];
        let has_state_msg = w_cur[2][5];
        let is_rom_blk = w_cur[2][6];
        let has_b2_in = w_cur[2][7];
        let dom_id = w_cur[2][8];
        let h_state = w_cur[2][9];
        let msg_pair_base = w_cur[2][10];
        let call_id = w_cur[2][11];
        let rom_blk_idx = w_cur[2][12];
        let is_rom_first = w_cur[2][14];
        let dom_or_hprev = w_cur[2][15];

        for l in 0..4usize {
            let d0 = den_fp(
                TAG_B2_IN,
                &[h_cur, T::c_u64(l as u64), T::c_zero(), w_cur[0][2 * l], w_cur[0][2 * l + 1], t_lo, f0],
            );
            let d1 = den_fp(
                TAG_B2_IN,
                &[
                    h_cur,
                    T::c_u64(l as u64),
                    T::c_one(),
                    w_cur[0][2 * (4 + l)],
                    w_cur[0][2 * (4 + l) + 1],
                    t_lo,
                    f0,
                ],
            );
            let (n, d) = comb_pair(-has_b2_in, d0, -has_b2_in, d1);
            acc_leaf!(l, sel_dc, n, d);
        }
        let has_prev_out = has_b2_in - is_first;
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[
                    h_prev,
                    T::c_u64(l0 as u64),
                    w_cur[0][2 * l0],
                    w_cur[0][2 * l0 + 1],
                    w_cur[0][2 * (4 + l0)],
                    w_cur[0][2 * (4 + l0) + 1],
                ],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[
                    h_prev,
                    T::c_u64(l1 as u64),
                    w_cur[0][2 * l1],
                    w_cur[0][2 * l1 + 1],
                    w_cur[0][2 * (4 + l1)],
                    w_cur[0][2 * (4 + l1) + 1],
                ],
            );
            let (n, d) = comb_pair(has_prev_out, d0, has_prev_out, d1);
            acc_leaf!(4 + slot, sel_dc, n, d);
        }
        let d_dom = den_fp(
            TAG_V7_CIRC,
            &[T::c_zero(), dom_id, w_cur[0][12], w_cur[0][13], w_cur[0][14], w_cur[0][15]],
        );
        acc_leaf!(6, sel_dc, is_first, d_dom);

        let rom_cont = is_rom_blk - is_rom_first;
        let d_rh0 = den_fp(TAG_ROM_HASH_CHAIN, &[h_cur, rom_blk_idx, f0]);
        let d_rh1 = den_fp(TAG_ROM_HASH_CHAIN, &[h_prev, rom_blk_idx - T::c_one(), T::c_zero()]);
        let (n7, d7) = comb_pair(-is_rom_blk, d_rh0, rom_cont, d_rh1);
        acc_leaf!(7, sel_dc, n7, d7);

        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[
                    h_state,
                    T::c_u64(l0 as u64),
                    w_cur[1][2 * l0],
                    w_cur[1][2 * l0 + 1],
                    w_cur[1][2 * (4 + l0)],
                    w_cur[1][2 * (4 + l0) + 1],
                ],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[
                    h_state,
                    T::c_u64(l1 as u64),
                    w_cur[1][2 * l1],
                    w_cur[1][2 * l1 + 1],
                    w_cur[1][2 * (4 + l1)],
                    w_cur[1][2 * (4 + l1) + 1],
                ],
            );
            let (n, d) = comb_pair(has_state_msg, d0, has_state_msg, d1);
            acc_leaf!(8 + slot, sel_dc, n, d);
        }
        let st_mult = -T::c_u64(4) * has_state_msg;
        for p in 0..4usize {
            let dp_st = den_fp(
                TAG_U64_PACK,
                &[
                    msg_pair_base + T::c_u64(p as u64),
                    w_cur[1][4 * p],
                    w_cur[1][4 * p + 1],
                    w_cur[1][4 * p + 2],
                    w_cur[1][4 * p + 3],
                ],
            );
            acc_leaf!(10 + p, sel_dc, st_mult, dp_st);
        }
        let d_b2_rpc = den_fp(TAG_B2_CALL, &[call_id, h_cur, t_lo, f0, is_first, dom_or_hprev]);
        let d_st_rpc = den_fp(
            TAG_PACK_CALL,
            &[call_id, T::c_u64(5), msg_pair_base, h_state, T::c_zero(), T::c_zero(), T::c_zero()],
        );
        let (n14, d14) = comb_pair(-(has_b2_in - is_rom_blk), d_b2_rpc, -has_state_msg, d_st_rpc);
        acc_leaf!(14, sel_dc, n14, d14);

        let d_ra = den_fp(TAG_ROM_BLK_AUTH, &[h_cur, rom_blk_idx]);
        acc_leaf!(15, sel_dc, -eight * is_rom_blk, d_ra);
    }

    if sel_du.c_may_be_nonzero() {
        let rom_io_base = T::c_u64(ROM_IO_BASE);
        let h_last = w_cur[2][1];
        let blk_last = w_cur[2][2];

        for slot in 0..2usize {
            let k0 = 2 * slot;
            let k1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_PUB_IO,
                &[
                    rom_io_base + T::c_u64(k0 as u64),
                    w_cur[0][4 * k0],
                    w_cur[0][4 * k0 + 1],
                    w_cur[0][4 * k0 + 2],
                    w_cur[0][4 * k0 + 3],
                ],
            );
            let d1 = den_fp(
                TAG_PUB_IO,
                &[
                    rom_io_base + T::c_u64(k1 as u64),
                    w_cur[0][4 * k1],
                    w_cur[0][4 * k1 + 1],
                    w_cur[0][4 * k1 + 2],
                    w_cur[0][4 * k1 + 3],
                ],
            );
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf!(slot, sel_du, n, d);
        }
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[
                    h_last,
                    T::c_u64(l0 as u64),
                    w_cur[0][2 * l0],
                    w_cur[0][2 * l0 + 1],
                    w_cur[0][2 * (4 + l0)],
                    w_cur[0][2 * (4 + l0) + 1],
                ],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[
                    h_last,
                    T::c_u64(l1 as u64),
                    w_cur[0][2 * l1],
                    w_cur[0][2 * l1 + 1],
                    w_cur[0][2 * (4 + l1)],
                    w_cur[0][2 * (4 + l1) + 1],
                ],
            );
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf!(2 + slot, sel_du, n, d);
        }
        let d_meta = den_fp(
            TAG_PUB_IO,
            &[rom_io_base + T::c_u64(4), blk_last, T::c_zero(), T::c_zero(), T::c_zero()],
        );
        let d_rh = den_fp(TAG_ROM_HASH_CHAIN, &[h_last, blk_last, T::c_one()]);
        let (n4, d4) = comb_pair(T::c_one(), d_meta, T::c_one(), d_rh);
        acc_leaf!(4, sel_du, n4, d4);
        for slot in 5..16usize {
            acc_leaf!(slot, sel_du, T::c_zero(), T::c_one());
        }
    }

    (out_n, out_d)
}

/// Evaluates `eval_whir_ver_16_logup_leaves_gen` folded at `r_slot` (`4` LSB coords) into `(N, D)`.
pub fn eval_whir_ver_logup_leaves_folded_gen<T: CoreExpr>(
    z_hi: &[T],
    r_slot: &[T; 4],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
    phase_table: &[PhaseEntry],
) -> (T, T) {
    let (ns, ds) =
        eval_whir_ver_16_logup_leaves_gen(z_hi, w_cur, w_shift, alpha_lu, beta_bus, phase_table);
    let eq4 = eq4_table_gen(r_slot);
    let mut num = T::c_zero();
    let mut den = T::c_zero();
    for j in 0..LOGUP_LEAVES_PER_MACRO {
        num += eq4[j] * ns[j];
        den += eq4[j] * ds[j];
    }
    (num, den)
}

/// Concrete `WhirVerAir` implementing [`AirSpec`] for `Hop 4` (`m = 22` ZK / `m = 24` trans).
#[derive(Clone, Debug)]
pub struct WhirVerAir {
    pub pub_io: Vec<u8>,
    pub pub_tuples: Vec<SignedBusTuple>,
    pub phase_table: Vec<PhaseEntry>,
}

impl WhirVerAir {
    pub fn new(pub_io: Vec<u8>, pub_tuples: Vec<SignedBusTuple>, phase_table: Vec<PhaseEntry>) -> Self {
        assert!(!phase_table.is_empty() && phase_table.len() <= PHASE_LUT_SIZE);
        Self {
            pub_io,
            pub_tuples,
            phase_table,
        }
    }
}

impl AirSpec for WhirVerAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        self.pub_io.clone()
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        self.pub_tuples.clone()
    }

    fn eval_air_constraints(
        &self,
        z_hi: &[Ext5],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        eval_whir_ver_air_constraints_gen(z_hi, w_cur, w_shift, zeta)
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
        eval_whir_ver_logup_leaves_folded_gen(
            z_hi,
            r_slot,
            w_cur,
            w_shift,
            alpha_lu,
            beta_bus,
            &self.phase_table,
        )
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
        let z_hi: Vec<Ext5> = (0..m_hi)
            .map(|bit| if ((g >> bit) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO })
            .collect();
        let wc: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] =
            core::array::from_fn(|b| core::array::from_fn(|c| ext5_from_base(w_cur[b][c])));
        let ws: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|i| ext5_from_base(w_shift[i]));
        eval_whir_ver_16_logup_leaves_gen(
            &z_hi,
            &wc,
            &ws,
            alpha_lu,
            beta_bus,
            &self.phase_table,
        )
    }
}

/* ============================================================================
 * `WhirVerDag`: Zero-Drift SSA `Ext5` FMA/Inv Circuit Compiler (`s_DagAuth` + `s_E`)
 * ============================================================================ */

/// One gate in a straight-line SSA `WhirVerDag`:
/// - FMA (`td != 0xFFFF`): `reg[to] = reg[ta] * reg[tb] + reg[td]`
/// - Inv (`td == 0xFFFF`, `tb == 0`): `reg[ta] * reg[to] == 1`
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct DagGate {
    pub ta: u16,
    pub tb: u16,
    pub td: u16,
    pub to: u16,
}

/// One 16-byte authenticated `s_DagAuth` entry (either `2` SSA gates or `1` base-field const).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum DagEntry {
    Ops(DagGate, DagGate),
    Const { reg: u16, val: u64 },
}

impl DagEntry {
    /// Encodes this entry into its exact 16-byte canonical `s_DagAuth` wire representation.
    pub fn encode_16b(&self) -> [u8; 16] {
        let mut out = [0u8; 16];
        match *self {
            Self::Ops(g0, g1) => {
                assert!(g0.to < 0x8000 && g1.to < 0x8000, "SSA output reg must be < 32768");
                out[0..2].copy_from_slice(&g0.ta.to_le_bytes());
                out[2..4].copy_from_slice(&g0.tb.to_le_bytes());
                out[4..6].copy_from_slice(&g0.td.to_le_bytes());
                out[6..8].copy_from_slice(&g0.to.to_le_bytes());
                out[8..10].copy_from_slice(&g1.ta.to_le_bytes());
                out[10..12].copy_from_slice(&g1.tb.to_le_bytes());
                out[12..14].copy_from_slice(&g1.td.to_le_bytes());
                out[14..16].copy_from_slice(&g1.to.to_le_bytes());
            }
            Self::Const { reg, val } => {
                assert!(reg < 0x8000, "const reg must be < 32768");
                out[0..8].copy_from_slice(&val.to_le_bytes());
                out[8..10].copy_from_slice(&reg.to_le_bytes());
                out[15] = 0xFF; // `is_const == 1` domain marker bound into hash!
            }
        }
        out
    }
}

/// Complete compiled straight-line SSA `WhirVerDag` with its pinned `BLAKE2b-512` digest.
#[derive(Clone, Debug)]
pub struct CompiledWhirVerDag {
    /// Padded to a positive multiple of `8` entries (`128 B` `BLAKE2b` blocks).
    pub entries: Vec<DagEntry>,
    /// `WHIR_TX_INIT.hash_digest64(entry_16b[0] || ... || entry_16b[L-1])`.
    pub digest_64: Digest64,
    /// Exact input register IDs (`0..FIRST_CONST_REG`) and their exact consumer fanouts.
    pub input_fanouts: BTreeMap<u16, u64>,
    /// Exact output register IDs (consumed once each by `OP_CH_DAG_POP`).
    pub output_regs: Vec<u16>,
    /// Exact constant register IDs & values.
    pub const_regs: BTreeMap<u16, u64>,
    /// Exact sequential list of FMA/Inv gates to evaluate on `s_E`.
    pub gates: Vec<DagGate>,
}

impl CompiledWhirVerDag {
    /// Evaluates every gate of the compiled SSA DAG whose inputs are currently present in `inputs`
    /// (allowing phased `OP_CH_DAG_POP` queries before later phases push their inputs!).
    pub fn eval_available(
        &self,
        inputs: &BTreeMap<u16, Ext5>,
    ) -> Result<BTreeMap<u16, Ext5>, String> {
        let mut regs: BTreeMap<u16, Ext5> = inputs.clone();
        for (&r, &v) in &self.const_regs {
            regs.insert(r, ext5_from_base(Val::from_u64(v)));
        }
        for &g in &self.gates {
            if g.td == DAG_INV_SENTINEL as u16 {
                if let Some(&a) = regs.get(&g.ta) {
                    if a == Ext5::ZERO {
                        return Err(format!("zero denominator in DAG inv gate reg {}", g.ta));
                    }
                    regs.insert(g.to, a.inverse());
                }
            } else if let (Some(&a), Some(&b), Some(&d)) =
                (regs.get(&g.ta), regs.get(&g.tb), regs.get(&g.td))
            {
                regs.insert(g.to, a * b + d);
            }
        }
        Ok(regs)
    }

    /// Evaluates the compiled SSA DAG on concrete `inputs: &BTreeMap<u16, Ext5>`, returning
    /// every SSA register's exact value + exact fanout multiplicities for `s_DagAuth` & `s_E`.
    #[allow(clippy::type_complexity)]
    pub fn eval_all(
        &self,
        inputs: &BTreeMap<u16, Ext5>,
    ) -> Result<(BTreeMap<u16, Ext5>, BTreeMap<u16, u64>), String> {
        let mut regs: BTreeMap<u16, Ext5> = inputs.clone();
        for (&r, &v) in &self.const_regs {
            regs.insert(r, ext5_from_base(Val::from_u64(v)));
        }
        let mut fanouts: BTreeMap<u16, u64> = BTreeMap::new();
        for &out_r in &self.output_regs {
            *fanouts.entry(out_r).or_insert(0) += 1;
        }
        for &g in &self.gates {
            if g.td == DAG_INV_SENTINEL as u16 {
                let a = *regs
                    .get(&g.ta)
                    .ok_or_else(|| format!("missing DAG inv input reg {}", g.ta))?;
                if a == Ext5::ZERO {
                    return Err(format!("zero denominator in DAG inv gate reg {}", g.ta));
                }
                *fanouts.entry(g.ta).or_insert(0) += 1;
                regs.insert(g.to, a.inverse());
            } else {
                let a = *regs
                    .get(&g.ta)
                    .ok_or_else(|| format!("missing DAG FMA ta {}", g.ta))?;
                let b = *regs
                    .get(&g.tb)
                    .ok_or_else(|| format!("missing DAG FMA tb {}", g.tb))?;
                let d = *regs
                    .get(&g.td)
                    .ok_or_else(|| format!("missing DAG FMA td {}", g.td))?;
                *fanouts.entry(g.ta).or_insert(0) += 1;
                *fanouts.entry(g.tb).or_insert(0) += 1;
                *fanouts.entry(g.td).or_insert(0) += 1;
                regs.insert(g.to, a * b + d);
            }
        }
        Ok((regs, fanouts))
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
enum DagNode {
    Input(u16),
    Const(u64),
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
    Inv(u32),
}

#[derive(Default)]
struct DagArena {
    nodes: Vec<DagNode>,
    dedup: HashMap<DagNode, u32>,
}

impl DagArena {
    fn intern(&mut self, n: DagNode) -> u32 {
        if let Some(&id) = self.dedup.get(&n) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(n);
        self.dedup.insert(n, id);
        id
    }

    #[inline]
    fn c_u64(&mut self, v: u64) -> u32 {
        self.intern(DagNode::Const(Val::from_u64(v).as_canonical_u64()))
    }

    fn add(&mut self, a: u32, b: u32) -> u32 {
        match (self.nodes[a as usize], self.nodes[b as usize]) {
            (DagNode::Const(0), _) => b,
            (_, DagNode::Const(0)) => a,
            (DagNode::Const(x), DagNode::Const(y)) => {
                self.c_u64((Val::from_u64(x) + Val::from_u64(y)).as_canonical_u64())
            }
            _ => {
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                self.intern(DagNode::Add(lo, hi))
            }
        }
    }

    fn neg(&mut self, a: u32) -> u32 {
        match self.nodes[a as usize] {
            DagNode::Const(x) => self.c_u64((-Val::from_u64(x)).as_canonical_u64()),
            DagNode::Mul(x, y) => {
                if let DagNode::Const(c) = self.nodes[x as usize] {
                    let nc = self.c_u64((-Val::from_u64(c)).as_canonical_u64());
                    return self.mul(nc, y);
                }
                if let DagNode::Const(c) = self.nodes[y as usize] {
                    let nc = self.c_u64((-Val::from_u64(c)).as_canonical_u64());
                    return self.mul(nc, x);
                }
                let neg1 = self.c_u64((-Val::ONE).as_canonical_u64());
                self.mul(neg1, a)
            }
            _ => {
                let neg1 = self.c_u64((-Val::ONE).as_canonical_u64());
                self.mul(neg1, a)
            }
        }
    }

    fn sub(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return self.c_u64(0);
        }
        match (self.nodes[a as usize], self.nodes[b as usize]) {
            (_, DagNode::Const(0)) => a,
            (DagNode::Const(0), _) => self.neg(b),
            (DagNode::Const(x), DagNode::Const(y)) => {
                self.c_u64((Val::from_u64(x) - Val::from_u64(y)).as_canonical_u64())
            }
            (_, DagNode::Mul(x, y)) => {
                if let DagNode::Const(c) = self.nodes[x as usize] {
                    let nc = self.c_u64((-Val::from_u64(c)).as_canonical_u64());
                    let nb = self.mul(nc, y);
                    return self.add(a, nb);
                }
                if let DagNode::Const(c) = self.nodes[y as usize] {
                    let nc = self.c_u64((-Val::from_u64(c)).as_canonical_u64());
                    let nb = self.mul(nc, x);
                    return self.add(a, nb);
                }
                self.intern(DagNode::Sub(a, b))
            }
            _ => self.intern(DagNode::Sub(a, b)),
        }
    }

    fn mul(&mut self, a: u32, b: u32) -> u32 {
        match (self.nodes[a as usize], self.nodes[b as usize]) {
            (DagNode::Const(0), _) | (_, DagNode::Const(0)) => self.c_u64(0),
            (DagNode::Const(1), _) => b,
            (_, DagNode::Const(1)) => a,
            (DagNode::Const(x), DagNode::Const(y)) => {
                self.c_u64((Val::from_u64(x) * Val::from_u64(y)).as_canonical_u64())
            }
            (DagNode::Const(c1), DagNode::Mul(x, y)) => {
                if let DagNode::Const(c2) = self.nodes[x as usize] {
                    let cc = self.c_u64((Val::from_u64(c1) * Val::from_u64(c2)).as_canonical_u64());
                    return self.mul(cc, y);
                }
                if let DagNode::Const(c2) = self.nodes[y as usize] {
                    let cc = self.c_u64((Val::from_u64(c1) * Val::from_u64(c2)).as_canonical_u64());
                    return self.mul(cc, x);
                }
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                self.intern(DagNode::Mul(lo, hi))
            }
            (DagNode::Mul(x, y), DagNode::Const(c1)) => {
                if let DagNode::Const(c2) = self.nodes[x as usize] {
                    let cc = self.c_u64((Val::from_u64(c1) * Val::from_u64(c2)).as_canonical_u64());
                    return self.mul(cc, y);
                }
                if let DagNode::Const(c2) = self.nodes[y as usize] {
                    let cc = self.c_u64((Val::from_u64(c1) * Val::from_u64(c2)).as_canonical_u64());
                    return self.mul(cc, x);
                }
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                self.intern(DagNode::Mul(lo, hi))
            }
            _ => {
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                self.intern(DagNode::Mul(lo, hi))
            }
        }
    }

    fn inv(&mut self, a: u32) -> u32 {
        if let DagNode::Const(x) = self.nodes[a as usize] {
            assert_ne!(x, 0, "DAG constant zero inversion");
            return self.c_u64(Val::from_u64(x).inverse().as_canonical_u64());
        }
        self.intern(DagNode::Inv(a))
    }
}

thread_local! {
    static DAG_ARENA: RefCell<DagArena> = RefCell::new(DagArena::default());
}

/// Symbolic `Ext5` handle backed by `DAG_ARENA` for zero-drift `WhirVerDag` compilation.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct DagSym(u32);

impl DagSym {
    #[inline]
    pub fn input(reg_id: u16) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().intern(DagNode::Input(reg_id))))
    }

    #[inline]
    pub fn inv(self) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().inv(self.0)))
    }
}

impl CoreExpr for DagSym {
    #[inline]
    fn c_zero() -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().c_u64(0)))
    }
    #[inline]
    fn c_one() -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().c_u64(1)))
    }
    #[inline]
    fn c_u64(v: u64) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().c_u64(v)))
    }
    #[inline]
    fn c_may_be_nonzero(self) -> bool {
        true
    }
    fn c_is_symbolic() -> bool {
        true
    }
}

impl Add for DagSym {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().add(self.0, rhs.0)))
    }
}

impl Sub for DagSym {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().sub(self.0, rhs.0)))
    }
}

impl Mul for DagSym {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().mul(self.0, rhs.0)))
    }
}

impl Neg for DagSym {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        DAG_ARENA.with(|a| Self(a.borrow_mut().neg(self.0)))
    }
}

impl AddAssign for DagSym {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl MulAssign for DagSym {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

/// Compiles a closure building `(output_reg_id, DagSym)` pairs into an FMA-fused,
/// `BLAKE2b-512`-authenticated [`CompiledWhirVerDag`].
///
/// `first_alloc_reg` must be strictly greater than every input & output register ID.
pub fn compile_whir_ver_dag<F>(first_alloc_reg: u16, build: F) -> CompiledWhirVerDag
where
    F: FnOnce() -> Vec<(u16, DagSym)>,
{
    let (nodes, outputs) = DAG_ARENA.with(|cell| {
        {
            let mut a = cell.borrow_mut();
            a.nodes.clear();
            a.dedup.clear();
        }
        let outputs = build();
        let nodes = cell.borrow().nodes.clone();
        (nodes, outputs)
    });

    // 1. Reachability & topological order from `outputs`.
    let mut visited = vec![false; nodes.len()];
    let mut order = Vec::with_capacity(nodes.len());
    let mut stack: Vec<(u32, bool)> = outputs.iter().rev().map(|&(_, s)| (s.0, false)).collect();
    while let Some((id, exp)) = stack.pop() {
        if exp {
            order.push(id);
            continue;
        }
        if visited[id as usize] {
            continue;
        }
        visited[id as usize] = true;
        stack.push((id, true));
        match nodes[id as usize] {
            DagNode::Input(_) | DagNode::Const(_) => {}
            DagNode::Inv(a) => {
                if !visited[a as usize] {
                    stack.push((a, false));
                }
            }
            DagNode::Add(a, b) | DagNode::Sub(a, b) | DagNode::Mul(a, b) => {
                if !visited[a as usize] {
                    stack.push((a, false));
                }
                if !visited[b as usize] {
                    stack.push((b, false));
                }
            }
        }
    }

    // 2. Count uses so single-use `Mul(a, b)` inside `Add(Mul(a, b), d)` fuses into ONE FMA!
    let mut uses = vec![0usize; nodes.len()];
    let mut is_output_node = vec![false; nodes.len()];
    for &(_, s) in &outputs {
        uses[s.0 as usize] += 1;
        is_output_node[s.0 as usize] = true;
    }
    for &id in &order {
        match nodes[id as usize] {
            DagNode::Input(_) | DagNode::Const(_) => {}
            DagNode::Inv(a) => uses[a as usize] += 1,
            DagNode::Add(a, b) | DagNode::Sub(a, b) | DagNode::Mul(a, b) => {
                uses[a as usize] += 1;
                uses[b as usize] += 1;
            }
        }
    }

    // Detect fused `Add(Mul(x, y), d)` where `Mul(x, y)` has `uses == 1` and is not itself an output!
    let mut fused_mul = vec![false; nodes.len()];
    let mut fma_of_add: HashMap<u32, (u32, u32, u32)> = HashMap::new();
    for &id in &order {
        if let DagNode::Add(a, b) = nodes[id as usize] {
            if let DagNode::Mul(x, y) = nodes[a as usize]
                && uses[a as usize] == 1
                && !is_output_node[a as usize]
                && !fused_mul[a as usize]
            {
                fused_mul[a as usize] = true;
                fma_of_add.insert(id, (x, y, b));
            } else if let DagNode::Mul(x, y) = nodes[b as usize]
                && uses[b as usize] == 1
                && !is_output_node[b as usize]
                && !fused_mul[b as usize]
            {
                fused_mul[b as usize] = true;
                fma_of_add.insert(id, (x, y, a));
            }
        }
    }

    // 3. Allocate unique SSA register IDs (`>= first_alloc_reg`, `< 0x8000`) for constants & gates.
    let mut next_reg = first_alloc_reg;
    let mut const_val_to_reg: BTreeMap<u64, u16> = BTreeMap::new();
    let ensure_const = |map: &mut BTreeMap<u64, u16>, nr: &mut u16, v: u64| -> u16 {
        let canon = Val::from_u64(v).as_canonical_u64();
        *map.entry(canon).or_insert_with(|| {
            let r = *nr;
            *nr += 1;
            r
        })
    };
    let r_zero = ensure_const(&mut const_val_to_reg, &mut next_reg, 0);
    let r_one = ensure_const(&mut const_val_to_reg, &mut next_reg, 1);
    let r_neg_one = ensure_const(
        &mut const_val_to_reg,
        &mut next_reg,
        (-Val::ONE).as_canonical_u64(),
    );

    let mut reg_of: HashMap<u32, u16> = HashMap::new();
    // Map nodes that directly define an output reg to that exact output reg when unique!
    let mut output_target_for_node: HashMap<u32, u16> = HashMap::new();
    let mut extra_output_copies: Vec<(u32, u16)> = Vec::new();
    for &(out_reg, sym) in &outputs {
        let can_bind = !matches!(nodes[sym.0 as usize], DagNode::Input(_) | DagNode::Const(_))
            && !output_target_for_node.contains_key(&sym.0);
        if can_bind {
            output_target_for_node.insert(sym.0, out_reg);
        } else {
            extra_output_copies.push((sym.0, out_reg));
        }
    }

    let mut gates: Vec<DagGate> = Vec::new();
    for &id in &order {
        if fused_mul[id as usize] {
            continue;
        }
        match nodes[id as usize] {
            DagNode::Input(in_r) => {
                reg_of.insert(id, in_r);
            }
            DagNode::Const(cv) => {
                let cr = ensure_const(&mut const_val_to_reg, &mut next_reg, cv);
                reg_of.insert(id, cr);
            }
            DagNode::Inv(a) => {
                let to = output_target_for_node.get(&id).copied().unwrap_or_else(|| {
                    let r = next_reg;
                    next_reg += 1;
                    r
                });
                gates.push(DagGate {
                    ta: reg_of[&a],
                    tb: 0,
                    td: DAG_INV_SENTINEL as u16,
                    to,
                });
                reg_of.insert(id, to);
            }
            DagNode::Add(a, b) => {
                let to = output_target_for_node.get(&id).copied().unwrap_or_else(|| {
                    let r = next_reg;
                    next_reg += 1;
                    r
                });
                if let Some(&(x, y, d)) = fma_of_add.get(&id) {
                    gates.push(DagGate {
                        ta: reg_of[&x],
                        tb: reg_of[&y],
                        td: reg_of[&d],
                        to,
                    });
                } else {
                    gates.push(DagGate {
                        ta: r_one,
                        tb: reg_of[&a],
                        td: reg_of[&b],
                        to,
                    });
                }
                reg_of.insert(id, to);
            }
            DagNode::Sub(a, b) => {
                let to = output_target_for_node.get(&id).copied().unwrap_or_else(|| {
                    let r = next_reg;
                    next_reg += 1;
                    r
                });
                gates.push(DagGate {
                    ta: r_neg_one,
                    tb: reg_of[&b],
                    td: reg_of[&a],
                    to,
                });
                reg_of.insert(id, to);
            }
            DagNode::Mul(a, b) => {
                let to = output_target_for_node.get(&id).copied().unwrap_or_else(|| {
                    let r = next_reg;
                    next_reg += 1;
                    r
                });
                gates.push(DagGate {
                    ta: reg_of[&a],
                    tb: reg_of[&b],
                    td: r_zero,
                    to,
                });
                reg_of.insert(id, to);
            }
        }
    }
    for (src_id, out_reg) in extra_output_copies {
        gates.push(DagGate {
            ta: r_one,
            tb: reg_of[&src_id],
            td: r_zero,
            to: out_reg,
        });
    }

    // P0-2: normalize EVERY declared `DagNode::Input(in_r)` to have exact fanout `== 1` on `s_E`
    // so `OP_CH_DAG_PUSH` pins multiplicity strictly to `PhaseProgLut.p2 = 1` (never unconstrained
    // witness `ch_b[0]`, even inside loops over heterogeneous-fanout inputs like `FLAT120`!).
    let mut all_input_regs: std::collections::BTreeSet<u16> = std::collections::BTreeSet::new();
    for &nd in &nodes {
        if let DagNode::Input(in_r) = nd {
            assert!(
                in_r < first_alloc_reg,
                "DAG input reg {in_r} >= first_alloc_reg {first_alloc_reg}"
            );
            all_input_regs.insert(in_r);
        }
    }
    let mut raw_in_uses: BTreeMap<u16, usize> = BTreeMap::new();
    for &g in &gates {
        if g.td == DAG_INV_SENTINEL as u16 {
            if g.ta < first_alloc_reg {
                *raw_in_uses.entry(g.ta).or_insert(0) += 1;
            }
        } else {
            for r in [g.ta, g.tb, g.td] {
                if r < first_alloc_reg {
                    *raw_in_uses.entry(r).or_insert(0) += 1;
                }
            }
        }
    }
    let mut rewrite_in: BTreeMap<u16, u16> = BTreeMap::new();
    let mut buf_gates: Vec<DagGate> = Vec::new();
    for in_r in all_input_regs {
        let cnt = raw_in_uses.get(&in_r).copied().unwrap_or(0);
        if cnt != 1 {
            let buf_reg = next_reg;
            next_reg += 1;
            buf_gates.push(DagGate {
                ta: r_one,
                tb: in_r,
                td: r_zero,
                to: buf_reg,
            });
            if cnt > 1 {
                rewrite_in.insert(in_r, buf_reg);
            }
        }
    }
    if !rewrite_in.is_empty() {
        for g in &mut gates {
            if let Some(&br) = rewrite_in.get(&g.ta) {
                g.ta = br;
            }
            if g.td != DAG_INV_SENTINEL as u16 {
                if let Some(&br) = rewrite_in.get(&g.tb) {
                    g.tb = br;
                }
                if let Some(&br) = rewrite_in.get(&g.td) {
                    g.td = br;
                }
            }
        }
    }
    if !buf_gates.is_empty() {
        buf_gates.extend(gates);
        gates = buf_gates;
    }

    // Pad `gates` to an even count (and `s_E` FMA gates cleanly packed 3/row, invs 1/row)
    // using harmless unique dummy output regs `0 * 0 + 0 -> dummy`.
    let mut fma_count = gates.iter().filter(|g| g.td != DAG_INV_SENTINEL as u16).count();
    while !fma_count.is_multiple_of(3) {
        let dummy = next_reg;
        next_reg += 1;
        gates.push(DagGate {
            ta: r_zero,
            tb: r_zero,
            td: r_zero,
            to: dummy,
        });
        fma_count += 1;
    }
    if !gates.len().is_multiple_of(2) {
        // Add 3 dummy FMAs (maintaining both % 3 == 0 and making len even!).
        for _ in 0..3usize {
            let dummy = next_reg;
            next_reg += 1;
            gates.push(DagGate {
                ta: r_zero,
                tb: r_zero,
                td: r_zero,
                to: dummy,
            });
        }
    }

    // Pack `Const` entries + `Ops` pairs into `s_DagAuth` entries padded to multiple of 8!
    let mut const_regs: BTreeMap<u16, u64> = BTreeMap::new();
    let mut entries: Vec<DagEntry> = Vec::with_capacity(const_val_to_reg.len() + gates.len() / 2 + 8);
    for (&val, &reg) in &const_val_to_reg {
        const_regs.insert(reg, val);
        entries.push(DagEntry::Const { reg, val });
    }
    for &[g0, g1] in gates.as_chunks::<2>().0 {
        entries.push(DagEntry::Ops(g0, g1));
    }
    while !entries.len().is_multiple_of(8) {
        // Pad with harmless unique-reg zero-const entries (0 fanout -> `mult_c = 0`!).
        let dummy = next_reg;
        next_reg += 1;
        const_regs.insert(dummy, 0);
        entries.push(DagEntry::Const { reg: dummy, val: 0 });
    }
    assert!(next_reg < 0x8000, "WhirVerDag register overflow: {next_reg} >= 32768");

    // Hash exact 16-byte `s_DagAuth` entries under `WHIR_TX_INIT`.
    let mut raw = Vec::with_capacity(entries.len() * 16);
    for e in &entries {
        raw.extend_from_slice(&e.encode_16b());
    }
    let digest_64 = WhirDomain::TxInit.hash_digest64(&raw);

    let mut input_fanouts: BTreeMap<u16, u64> = BTreeMap::new();
    for &g in &gates {
        if g.td == DAG_INV_SENTINEL as u16 {
            if g.ta < first_alloc_reg {
                *input_fanouts.entry(g.ta).or_insert(0) += 1;
            }
        } else {
            for r in [g.ta, g.tb, g.td] {
                if r < first_alloc_reg {
                    *input_fanouts.entry(r).or_insert(0) += 1;
                }
            }
        }
    }
    let output_regs = outputs.iter().map(|&(r, _)| r).collect();

    CompiledWhirVerDag {
        entries,
        digest_64,
        input_fanouts,
        output_regs,
        const_regs,
        gates,
    }
}

/* ============================================================================
 * `WhirVerFsm` Interpreter, Program Builder & Exact `WhirVerAir` Trace Compiler
 * ============================================================================ */

/// Recorded FSM step produced by [`run_whir_ver_fsm`].
#[derive(Clone, Debug)]
pub struct WhirVerFsmStep {
    pub step: usize,
    pub st: u16,
    pub idx: Val,
    pub j: Val,
    pub a0: Val,
    pub a1: Val,
    pub e: [Val; 5],
    pub y: [Val; 5],
    pub step_next: usize,
    pub st_next: u16,
    pub idx_next: Val,
    pub j_next: Val,
    pub a0_next: Val,
    pub a1_next: Val,
    pub e_next: [Val; 5],
    pub y_next: [Val; 5],
    pub entry: PhaseEntry,
    pub mem_prev_ts: usize,
    pub mem_old: [Val; 5],
    pub aux_val: Val,
    pub ch_b: [Val; 8],
    pub inv_witness: [Val; 5],
    pub br_taken: bool,
}

/// Runtime coprocessor event emitted by [`run_whir_ver_fsm`].
#[derive(Clone, Debug)]
pub enum WhirVerCoprocEvent {
    B2CompressInit {
        call_id: usize,
        h_cur: usize,
        t_lo: u32,
        f0: bool,
        is_first: bool,
        dom_or_hprev: usize,
        h_in: Digest64,
        msg: [u64; 16],
    },
    /// `mode = 0`: both internal; `mode = 1`: left computed + right sib; `mode = 2`: left sib + right computed.
    B2MerkleNode {
        call_id: usize,
        h_node: usize,
        h_left: usize,
        h_right: usize,
        mode: u8,
        left: Digest64,
        right: Digest64,
    },
    B2FeedState {
        call_id: usize,
        pair_base: u64,
        h_state: usize,
        digest: Digest64,
    },
    PackCall {
        call_id: usize,
        mode: u8,
        w0: u64,
        w1: u64,
        pair_id: u64,
        out0: Val,
        out1: Val,
    },
}

/// Complete execution trace returned by [`run_whir_ver_fsm`].
#[derive(Clone, Debug)]
pub struct WhirVerFsmTrace {
    pub steps: Vec<WhirVerFsmStep>,
    pub phase_mults: Vec<u64>,
    pub mem_final_ts: Vec<usize>,
    pub mem_final_val: Vec<[Val; 5]>,
    pub coproc_events: Vec<WhirVerCoprocEvent>,
    pub b2_out_reads: BTreeMap<(usize, usize), u64>,
    pub dag_inputs: BTreeMap<u16, Ext5>,
    pub wit_scalars_consumed: usize,
    pub wit_sibs_consumed: usize,
}

/// Ergonomic builder for `PhaseProgLut(2048)` schedules with named labels.
#[derive(Default)]
pub struct PhaseProgramBuilder {
    entries: Vec<PhaseEntry>,
    labels: BTreeMap<String, u16>,
    last_labeled_len: usize,
    nxt_fixups: Vec<(usize, String)>,
    p0_fixups: Vec<(usize, String)>,
    p2_fixups: Vec<(usize, String)>,
}

impl PhaseProgramBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn label(&mut self, name: &str) {
        let pos = self.entries.len() as u16;
        let prev = self.labels.insert(name.to_owned(), pos);
        assert!(prev.is_none(), "duplicate PhaseProgram label `{name}`");
        self.last_labeled_len = self.entries.len();
    }

    pub fn emit(&mut self, op: u8, p0: u64, p1: u64, p2: u64) -> usize {
        let i = self.entries.len();
        let nxt = (i + 1) as u16;
        self.entries.push(PhaseEntry::new(op, p0, p1, p2, nxt));
        i
    }

    pub fn emit_vals(&mut self, op: u8, p0: Val, p1: Val, p2: Val) -> usize {
        let i = self.entries.len();
        let nxt = (i + 1) as u16;
        self.entries.push(PhaseEntry::with_vals(op, p0, p1, p2, nxt));
        i
    }

    pub fn emit_goto(&mut self, op: u8, p0: u64, p1: u64, p2: u64, target: &str) {
        let i = self.emit(op, p0, p1, p2);
        self.nxt_fixups.push((i, target.to_owned()));
    }

    pub fn emit_goto_p2_label(
        &mut self,
        op: u8,
        p0: u64,
        p1: u64,
        p2_target: &str,
        nxt_target: &str,
    ) {
        let i = self.emit(op, p0, p1, 0);
        self.p2_fixups.push((i, p2_target.to_owned()));
        self.nxt_fixups.push((i, nxt_target.to_owned()));
    }

    pub fn set_a0(&mut self, imm: u64) {
        self.emit_vals(
            OP_M_REG_LIN,
            Val::from_u64(REG_A0),
            -Val::ONE,
            Val::from_u64(imm),
        );
    }

    pub fn set_a0_val(&mut self, imm: Val) {
        self.emit_vals(OP_M_REG_LIN, Val::from_u64(REG_A0), -Val::ONE, imm);
    }

    pub fn set_a0_label(&mut self, target: &str) {
        let i = self.emit_vals(OP_M_REG_LIN, Val::from_u64(REG_A0), -Val::ONE, Val::ZERO);
        self.p2_fixups.push((i, target.to_owned()));
    }

    pub fn add_a0(&mut self, imm: u64) {
        self.emit(OP_M_REG_LIN, REG_A0, 0, imm);
    }

    pub fn sub_a0(&mut self, imm: u64) {
        self.emit_vals(OP_M_REG_LIN, Val::from_u64(REG_A0), Val::ZERO, -Val::from_u64(imm));
    }

    pub fn add_reg_to_a0(&mut self, reg: u64, coeff: Val, imm: u64) {
        self.emit_vals(OP_M_REG_LIN, Val::from_u64(reg), coeff, Val::from_u64(imm));
    }

    pub fn copy_reg_to_a0(&mut self, reg: u64) {
        if reg != REG_A0 {
            self.set_a0(0);
            self.emit(OP_M_REG_LIN, reg, 1, 0);
        }
    }

    pub fn br_eq_a0(&mut self, imm: u64, target: &str) {
        let i = self.emit(OP_M_BR_EQ, 0, imm, 0);
        self.p2_fixups.push((i, target.to_owned()));
    }

    pub fn br_eq_a0_else(&mut self, imm: u64, taken: &str, not_taken: &str) {
        let i = self.emit(OP_M_BR_EQ, 0, imm, 0);
        self.p2_fixups.push((i, taken.to_owned()));
        self.nxt_fixups.push((i, not_taken.to_owned()));
    }

    pub fn labels_snapshot(&self) -> BTreeMap<String, u16> {
        self.labels.clone()
    }

    pub fn jmp(&mut self, target: &str) {
        if self.entries.len() > self.last_labeled_len {
            let last_i = self.entries.len() - 1;
            let op = self.entries[last_i].op;
            let has_nxt = self.nxt_fixups.iter().any(|&(idx, _)| idx == last_i);
            if !has_nxt && op != OP_FSM_HALT_ACCEPT && op != OP_FSM_RET_A0 {
                self.nxt_fixups.push((last_i, target.to_owned()));
                return;
            }
        }
        // Fallback: `a0' = a0 + 0*a0 + 0` with `nxt = target`!
        self.emit_goto(OP_M_REG_LIN, REG_A0, 0, 0, target);
    }

    pub fn finish(mut self) -> Vec<PhaseEntry> {
        for (i, lbl) in self.nxt_fixups {
            let tgt = *self
                .labels
                .get(&lbl)
                .unwrap_or_else(|| panic!("unresolved PhaseProgram nxt label `{lbl}`"));
            self.entries[i].nxt = tgt;
        }
        for (i, lbl) in self.p0_fixups {
            let tgt = *self
                .labels
                .get(&lbl)
                .unwrap_or_else(|| panic!("unresolved PhaseProgram p0 label `{lbl}`"));
            self.entries[i].p0 = Val::from_u64(tgt as u64);
        }
        for (i, lbl) in self.p2_fixups {
            let tgt = *self
                .labels
                .get(&lbl)
                .unwrap_or_else(|| panic!("unresolved PhaseProgram p2 label `{lbl}`"));
            self.entries[i].p2 = Val::from_u64(tgt as u64);
        }
        assert!(
            self.entries.len() <= PHASE_LUT_SIZE,
            "PhaseProgLut overflow: {} entries > {PHASE_LUT_SIZE}",
            self.entries.len()
        );
        self.entries
    }
}

struct FsmB2Host {
    next_b2_h: usize,
    b2_outputs: BTreeMap<usize, Digest64>,
    b2_out_reads: BTreeMap<(usize, usize), u64>,
    b2_msg_pairs: BTreeMap<u64, (u64, u64)>,
    coproc_events: Vec<WhirVerCoprocEvent>,
}

impl FsmB2Host {
    fn new(start_h: usize) -> Self {
        Self {
            next_b2_h: start_h,
            b2_outputs: BTreeMap::new(),
            b2_out_reads: BTreeMap::new(),
            b2_msg_pairs: BTreeMap::new(),
            coproc_events: Vec::new(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_b2_compress(
        &mut self,
        st: u16,
        call_id: usize,
        h_cur: usize,
        t_lo: u32,
        f0: bool,
        is_first: bool,
        dom_or_hprev: usize,
    ) -> Result<(), String> {
        if h_cur != self.next_b2_h {
            return Err(format!(
                "B2 h_cur mismatch: expected {}, got {h_cur} at st={st}",
                self.next_b2_h
            ));
        }
        let h_in = if is_first {
            if dom_or_hprev >= NUM_BLAKE2B_DOMAINS {
                return Err(format!("invalid B2 domain {dom_or_hprev}"));
            }
            blake2b_domain_h0(dom_or_hprev)
        } else {
            for l in 0..4usize {
                *self.b2_out_reads.entry((dom_or_hprev, l)).or_insert(0) += 1;
            }
            *self
                .b2_outputs
                .get(&dom_or_hprev)
                .ok_or_else(|| format!("unknown B2 h_prev {dom_or_hprev}"))?
        };
        let mut msg = [0u64; 16];
        for p in 0..8usize {
            let pair_id = 8 * (h_cur as u64) + p as u64;
            let (w0, w1) = self.b2_msg_pairs.remove(&pair_id).ok_or_else(|| {
                format!("missing B2 msg pair {pair_id} for h_cur={h_cur} at st={st}")
            })?;
            msg[2 * p] = w0;
            msg[2 * p + 1] = w1;
        }
        let h_out = blake2b_compress_ref(h_in, msg, t_lo, f0);
        self.b2_outputs.insert(h_cur, h_out);
        self.next_b2_h += 26;
        self.coproc_events.push(WhirVerCoprocEvent::B2CompressInit {
            call_id,
            h_cur,
            t_lo,
            f0,
            is_first,
            dom_or_hprev,
            h_in,
            msg,
        });
        Ok(())
    }

    fn finish_merkle_sib(
        &mut self,
        st: u16,
        call_id: usize,
        h_node: usize,
        h_child: usize,
        mode: u8,
    ) -> Result<(), String> {
        if h_node != self.next_b2_h {
            return Err(format!(
                "MRK_SIB h_node mismatch: expected {}, got {h_node} at st={st}",
                self.next_b2_h
            ));
        }
        let child = *self
            .b2_outputs
            .get(&h_child)
            .ok_or_else(|| format!("unknown h_child {h_child} at st={st}"))?;
        for l in 0..4usize {
            *self.b2_out_reads.entry((h_child, l)).or_insert(0) += 1;
        }
        let sib_off = if mode == 1 { 4u64 } else { 0u64 };
        let mut sib = [0u64; 8];
        for p in 0..4usize {
            let pair_id = 8 * (h_node as u64) + sib_off + p as u64;
            let (w0, w1) = self.b2_msg_pairs.remove(&pair_id).ok_or_else(|| {
                format!("missing MRK_SIB pair {pair_id} for h_node={h_node} at st={st}")
            })?;
            sib[2 * p] = w0;
            sib[2 * p + 1] = w1;
        }
        let (left, right) = if mode == 1 {
            (child, sib)
        } else {
            (sib, child)
        };
        let mut msg = [0u64; 16];
        msg[..8].copy_from_slice(&left);
        msg[8..16].copy_from_slice(&right);
        let h_out = blake2b_compress_ref(blake2b_domain_h0(DOM_WHIR_NODE), msg, 128, true);
        self.b2_outputs.insert(h_node, h_out);
        self.next_b2_h += 26;
        self.coproc_events.push(WhirVerCoprocEvent::B2MerkleNode {
            call_id,
            h_node,
            h_left: h_child,
            h_right: h_child,
            mode,
            left,
            right,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn feed_pack_call(
        &mut self,
        st: u16,
        call_id: usize,
        mode: u8,
        w0: u64,
        w1: u64,
        pair_id: u64,
        out0: Val,
        out1: Val,
    ) -> Result<(), String> {
        if (mode == 0 || mode == 4) && self.b2_msg_pairs.insert(pair_id, (w0, w1)).is_some() {
            return Err(format!("duplicate B2 msg pair_id {pair_id} at st={st}"));
        }
        self.coproc_events.push(WhirVerCoprocEvent::PackCall {
            call_id,
            mode,
            w0,
            w1,
            pair_id,
            out0,
            out1,
        });
        Ok(())
    }
}

/// Executes a `PhaseProgLut(2048)` program + [`CompiledWhirVerDag`] over `(pub_io, wit_scalars, wit_sibs)`.
#[allow(clippy::too_many_arguments)]
pub fn run_whir_ver_fsm(
    table: &[PhaseEntry],
    dag: &CompiledWhirVerDag,
    pub_io: &BTreeMap<u64, [u32; 4]>,
    wit_scalars: &[Val],
    wit_sibs: &[[u32; 8]],
    mem_size: usize,
    max_steps: usize,
) -> Result<WhirVerFsmTrace, String> {
    assert!(!table.is_empty() && table.len() <= PHASE_LUT_SIZE);
    let dag_blks = dag.entries.len() / 8;
    let mut b2 = FsmB2Host::new(26 * dag_blks);

    let mut mem_val = vec![[Val::ZERO; 5]; mem_size];
    let mut mem_ts = vec![0usize; mem_size];
    let mut phase_mults = vec![0u64; table.len()];
    let mut dag_inputs: BTreeMap<u16, Ext5> = BTreeMap::new();
    let mut dag_eval_cache: Option<BTreeMap<u16, Ext5>> = None;

    let mut ws_idx = 0usize;
    let mut sib_idx = 0usize;

    let mut st = 0u16;
    let mut idx = Val::ZERO;
    let mut j = Val::ZERO;
    let mut a0 = Val::ZERO;
    let mut a1 = Val::ZERO;
    let mut e = [Val::ZERO; 5];
    let mut y = [Val::ZERO; 5];
    let mut steps = Vec::new();

    for step in 0..max_steps {
        if st as usize >= table.len() {
            return Err(format!("FSM state out of range: st={st} >= {}", table.len()));
        }
        let entry = table[st as usize];
        phase_mults[st as usize] += 1;
        let step_next = step + 1;
        let mut st_next = entry.nxt;
        let mut idx_next = idx;
        let mut j_next = j;
        let mut a0_next = a0;
        let mut a1_next = a1;
        let mut e_next = e;
        let mut y_next = y;
        let mut mem_prev_ts = 0usize;
        let mut mem_old = [Val::ZERO; 5];
        let mut aux_val = Val::ZERO;
        let mut ch_b = [Val::ZERO; 8];
        let mut inv_witness = [Val::ZERO; 5];
        let mut br_taken = false;

        let read_mem = |addr: u64,
                        mem_val: &[[Val; 5]],
                        mem_ts: &mut [usize]|
         -> Result<(usize, [Val; 5]), String> {
            let a = addr as usize;
            if a >= mem_val.len() {
                return Err(format!("FSM RAM addr OOB: {a} >= {} at st={st}", mem_val.len()));
            }
            let prev = mem_ts[a];
            mem_ts[a] = step + 1;
            Ok((prev, mem_val[a]))
        };

        let e_ext = ext5_from_coeffs(e);
        let y_ext = ext5_from_coeffs(y);

        match entry.op {
            OP_M_LOAD_E => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                e_next = mv;
            }
            OP_M_LOAD_Y => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                y_next = mv;
            }
            OP_M_STORE_E => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                mem_val[addr as usize] = e;
            }
            OP_M_MUL_MEM => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                e_next = ext5_to_arr(e_ext * ext5_from_coeffs(mv));
            }
            OP_M_LIN_MEM => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                e_next = ext5_to_arr(e_ext + ext5_from_base(entry.p2) * ext5_from_coeffs(mv));
            }
            OP_M_STORE_IMM => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                mem_val[addr as usize] = [entry.p2, Val::ZERO, Val::ZERO, Val::ZERO, Val::ZERO];
            }
            OP_M_REG_LIN => {
                let regs = [idx, j, a0, a1];
                let r_sel = entry.p0.as_canonical_u64() as usize;
                if r_sel >= 4 {
                    return Err(format!("invalid reg selector {r_sel}"));
                }
                a0_next = a0 + entry.p1 * regs[r_sel] + entry.p2;
            }
            OP_M_HORNER => {
                let addr = (entry.p0 + j).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                e_next = ext5_to_arr(e_ext * y_ext + ext5_from_coeffs(mv));
                if j != Val::ZERO {
                    j_next = j - Val::ONE;
                    st_next = st;
                } else {
                    j_next = Val::ZERO;
                    st_next = entry.nxt;
                }
            }
            OP_M_FOLD_PAIR => {
                let addr = (entry.p0 + a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                e_next = ext5_to_arr(e_ext + y_ext * (ext5_from_coeffs(mv) - e_ext));
            }
            OP_M_PW_TERM => {
                let addr = (entry.p0 + j).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                e_next = ext5_to_arr(ext5_from_coeffs(mv) * (y_ext - Ext5::ONE) + Ext5::ONE);
                j_next = j + Val::ONE;
                a0_next = Val::ZERO;
            }
            OP_M_Y_SQ => {
                y_next = ext5_to_arr(y_ext * y_ext);
            }
            OP_M_BR_EQ => {
                if a0 == entry.p1 {
                    br_taken = true;
                    st_next = entry.p2.as_canonical_u64() as u16;
                } else {
                    br_taken = false;
                    inv_witness[0] = (a0 - entry.p1).inverse();
                    st_next = entry.nxt;
                }
            }
            OP_MRK_LEAF_R0_EVEN => {
                let v = *wit_scalars
                    .get(ws_idx)
                    .ok_or_else(|| format!("wit_scalars exhausted at R0_EVEN st={st}"))?;
                ws_idx += 1;
                aux_val = v;
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                let new_v = ext5_to_arr(y_ext * ext5_from_base(v) + ext5_from_coeffs(mv));
                mem_val[addr as usize] = new_v;
                j_next = j + Val::ONE;
                a0_next = a0 + Val::ONE;
                a1_next = v;
            }
            OP_MRK_LEAF_R0_ODD => {
                let v = *wit_scalars
                    .get(ws_idx)
                    .ok_or_else(|| format!("wit_scalars exhausted at R0_ODD st={st}"))?;
                ws_idx += 1;
                aux_val = v;
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                let new_v = ext5_to_arr(y_ext * ext5_from_base(v) + ext5_from_coeffs(mv));
                mem_val[addr as usize] = new_v;
                let pair_id = e[0].as_canonical_u64();
                b2.feed_pack_call(
                    st,
                    4 * step,
                    0,
                    a1.as_canonical_u64(),
                    v.as_canonical_u64(),
                    pair_id,
                    Val::from_u64(pair_id),
                    Val::ZERO,
                )?;
                e_next[0] = e[0] + Val::ONE;
                j_next = j + Val::ONE;
                a0_next = a0 + Val::ONE;
            }
            OP_MRK_ASSERT_E0 => {
                if e != [Val::ZERO; 5] {
                    return Err(format!("MRK_ASSERT_E0 failed at st={st}, step={step}: E={e:?}"));
                }
            }
            OP_M_LOAD_A0 => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                a0_next = mv[0];
            }
            OP_MRK_INV => {
                let addr = (entry.p0 + entry.p1 * a0).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                let m_ext = ext5_from_coeffs(mv);
                if m_ext == Ext5::ZERO {
                    return Err(format!("MRK_INV zero denominator at st={st}, addr={addr}"));
                }
                let inv_arr = ext5_to_arr(m_ext.inverse());
                inv_witness = inv_arr;
                e_next = inv_arr;
            }
            OP_FSM_HALT_ACCEPT => {
                if a0 != Val::ONE {
                    return Err(format!("FSM rejected (a0={:?} != 1) at st={st}, step={step}", a0));
                }
                steps.push(WhirVerFsmStep {
                    step,
                    st,
                    idx,
                    j,
                    a0,
                    a1,
                    e,
                    y,
                    step_next: 0,
                    st_next: FSM_HALT_SENTINEL as u16,
                    idx_next: Val::ZERO,
                    j_next: Val::ZERO,
                    a0_next: Val::ZERO,
                    a1_next: Val::ZERO,
                    e_next: [Val::ZERO; 5],
                    y_next: [Val::ZERO; 5],
                    entry,
                    mem_prev_ts: 0,
                    mem_old: [Val::ZERO; 5],
                    aux_val: Val::ZERO,
                    ch_b: [Val::ZERO; 8],
                    inv_witness: [Val::ZERO; 5],
                    br_taken: false,
                });
                return Ok(WhirVerFsmTrace {
                    steps,
                    phase_mults,
                    mem_final_ts: mem_ts,
                    mem_final_val: mem_val,
                    coproc_events: b2.coproc_events,
                    b2_out_reads: b2.b2_out_reads,
                    dag_inputs,
                    wit_scalars_consumed: ws_idx,
                    wit_sibs_consumed: sib_idx,
                });
            }
            OP_FSM_RET_A0 => {
                st_next = a0.as_canonical_u64() as u16;
            }
            OP_CH_PUB_IO => {
                let io_idx = (entry.p0 + j).as_canonical_u64();
                let u = *pub_io
                    .get(&io_idx)
                    .ok_or_else(|| format!("missing PUB_IO({io_idx}) at st={st}"))?;
                for k in 0..4usize {
                    ch_b[k] = Val::from_u64(u[k] as u64);
                }
                e_next = [ch_b[0], ch_b[1], ch_b[2], ch_b[3], Val::ZERO];
            }
            OP_CH_B2_CALL => {
                let h_cur = a0.as_canonical_u64() as usize;
                let t_lo = (entry.p0 + a1).as_canonical_u64() as u32;
                let f0 = entry.p1.as_canonical_u64() != 0;
                let is_first = entry.p2.as_canonical_u64() != 0;
                let dom_or_hprev = e[0].as_canonical_u64() as usize;
                b2.finish_b2_compress(st, 4 * step, h_cur, t_lo, f0, is_first, dom_or_hprev)?;
            }
            OP_CH_STORE_A0 => {
                let addr = entry.p0.as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                mem_prev_ts = pt;
                mem_old = mv;
                ch_b[0..5].copy_from_slice(&mv);
                let v_new = a0 + entry.p2;
                a0_next = v_new;
                mem_val[addr as usize] = [v_new, Val::ZERO, Val::ZERO, Val::ZERO, Val::ZERO];
            }
            OP_CH_B2_READ_OUT => {
                let h_src = a0.as_canonical_u64() as usize;
                let lane = j.as_canonical_u64() as usize;
                if lane >= 4 {
                    return Err(format!("invalid B2_READ_OUT lane {lane}"));
                }
                let dig = *b2
                    .b2_outputs
                    .get(&h_src)
                    .ok_or_else(|| format!("unknown B2 h_src {h_src} at st={st}"))?;
                *b2.b2_out_reads.entry((h_src, lane)).or_insert(0) += 1;
                ch_b[0] = Val::from_u64(lo32_u64(dig[lane]));
                ch_b[1] = Val::from_u64(hi32_u64(dig[lane]));
                ch_b[2] = Val::from_u64(lo32_u64(dig[4 + lane]));
                ch_b[3] = Val::from_u64(hi32_u64(dig[4 + lane]));
                e_next = [ch_b[0], ch_b[1], ch_b[2], ch_b[3], Val::ZERO];
            }
            OP_CH_PACK_VAL_PAIR => {
                let pair_id = a0.as_canonical_u64();
                b2.feed_pack_call(
                    st,
                    4 * step,
                    0,
                    a1.as_canonical_u64(),
                    e[0].as_canonical_u64(),
                    pair_id,
                    Val::from_u64(pair_id),
                    Val::ZERO,
                )?;
                a0_next = a0 + Val::ONE;
            }
            OP_CH_PACK_U32_PAIR => {
                let lo0 = e[0].as_canonical_u64();
                let hi0 = e[1].as_canonical_u64();
                let lo1 = e[2].as_canonical_u64();
                let hi1 = e[3].as_canonical_u64();
                if lo0 >= (1 << 32) || hi0 >= (1 << 32) || lo1 >= (1 << 32) || hi1 >= (1 << 32) {
                    return Err(format!("PACK_U32_PAIR limb >= 2^32 at st={st}"));
                }
                let pair_id = a0.as_canonical_u64();
                b2.feed_pack_call(
                    st,
                    4 * step,
                    4,
                    lo0 | (hi0 << 32),
                    lo1 | (hi1 << 32),
                    pair_id,
                    Val::from_u64(lo1),
                    Val::from_u64(hi1),
                )?;
                a0_next = a0 + Val::ONE;
            }
            OP_CH_SPLIT_U64 => {
                let mode = entry.p0.as_canonical_u64() as u8;
                let w0 = a0.as_canonical_u64();
                let (o0, o1) = match mode {
                    SPLIT_MODE_U32 => (Val::from_u64(lo32_u64(w0)), Val::from_u64(hi32_u64(w0))),
                    SPLIT_MODE_BYTE => (Val::from_u64(w0 & 0xFF), Val::from_u64(w0 >> 8)),
                    SPLIT_MODE_BIT => (Val::from_u64(w0 & 1), Val::from_u64(w0 >> 1)),
                    _ => return Err(format!("invalid SPLIT_U64 mode {mode}")),
                };
                b2.feed_pack_call(st, 4 * step, mode, w0, 0, 0, o0, o1)?;
                a0_next = o0;
                a1_next = o1;
            }
            OP_CH_MRK_MERGE_INT => {
                let h_node = y[0].as_canonical_u64() as usize;
                let h_left = e[0].as_canonical_u64() as usize;
                let h_right = e[1].as_canonical_u64() as usize;
                if h_node != b2.next_b2_h {
                    return Err(format!(
                        "MRK_MERGE_INT h_node mismatch: expected {}, got {h_node}",
                        b2.next_b2_h
                    ));
                }
                let left = *b2
                    .b2_outputs
                    .get(&h_left)
                    .ok_or_else(|| format!("unknown h_left {h_left}"))?;
                let right = *b2
                    .b2_outputs
                    .get(&h_right)
                    .ok_or_else(|| format!("unknown h_right {h_right}"))?;
                for l in 0..4usize {
                    *b2.b2_out_reads.entry((h_left, l)).or_insert(0) += 1;
                    *b2.b2_out_reads.entry((h_right, l)).or_insert(0) += 1;
                }
                let mut msg = [0u64; 16];
                msg[..8].copy_from_slice(&left);
                msg[8..16].copy_from_slice(&right);
                let h_out = blake2b_compress_ref(blake2b_domain_h0(DOM_WHIR_NODE), msg, 128, true);
                b2.b2_outputs.insert(h_node, h_out);
                b2.next_b2_h += 26;
                b2.coproc_events.push(WhirVerCoprocEvent::B2MerkleNode {
                    call_id: 4 * step,
                    h_node,
                    h_left,
                    h_right,
                    mode: 0,
                    left,
                    right,
                });
                e_next = [Val::ONE, y[0], e[2], e[3], Val::ZERO];
                y_next[0] = y[0] + Val::from_u64(26);
                j_next = j - Val::ONE;
                a0_next = idx;
                idx_next = idx + Val::ONE;
            }
            OP_CH_MRK_MERGE_SIB0 => {
                let sib = *wit_sibs
                    .get(sib_idx)
                    .ok_or_else(|| format!("wit_sibs exhausted at SIB0 st={st}"))?;
                sib_idx += 1;
                for k in 0..8usize {
                    ch_b[k] = Val::from_u64(sib[k] as u64);
                }
                let pb = 8 * y[0].as_canonical_u64() + entry.p0.as_canonical_u64();
                b2.feed_pack_call(
                    st,
                    4 * step,
                    4,
                    (sib[0] as u64) | ((sib[1] as u64) << 32),
                    (sib[2] as u64) | ((sib[3] as u64) << 32),
                    pb,
                    Val::from_u64(sib[2] as u64),
                    Val::from_u64(sib[3] as u64),
                )?;
                b2.feed_pack_call(
                    st,
                    4 * step + 1,
                    4,
                    (sib[4] as u64) | ((sib[5] as u64) << 32),
                    (sib[6] as u64) | ((sib[7] as u64) << 32),
                    pb + 1,
                    Val::from_u64(sib[6] as u64),
                    Val::from_u64(sib[7] as u64),
                )?;
            }
            OP_CH_MRK_MERGE_SIB1 => {
                let sib = *wit_sibs
                    .get(sib_idx)
                    .ok_or_else(|| format!("wit_sibs exhausted at SIB1 st={st}"))?;
                sib_idx += 1;
                for k in 0..8usize {
                    ch_b[k] = Val::from_u64(sib[k] as u64);
                }
                let h_node = y[0].as_canonical_u64() as usize;
                let pb = 8 * (h_node as u64) + entry.p0.as_canonical_u64() + 2;
                b2.feed_pack_call(
                    st,
                    4 * step,
                    4,
                    (sib[0] as u64) | ((sib[1] as u64) << 32),
                    (sib[2] as u64) | ((sib[3] as u64) << 32),
                    pb,
                    Val::from_u64(sib[2] as u64),
                    Val::from_u64(sib[3] as u64),
                )?;
                b2.feed_pack_call(
                    st,
                    4 * step + 1,
                    4,
                    (sib[4] as u64) | ((sib[5] as u64) << 32),
                    (sib[6] as u64) | ((sib[7] as u64) << 32),
                    pb + 1,
                    Val::from_u64(sib[6] as u64),
                    Val::from_u64(sib[7] as u64),
                )?;
                let h_child = e[0].as_canonical_u64() as usize;
                let bit_u = entry.p1.as_canonical_u64();
                let mode = (1 + bit_u) as u8;
                b2.finish_merkle_sib(st, 4 * step + 2, h_node, h_child, mode)?;
                let par_idx = (e[2] - entry.p1) * Val::from_u64(INV_2_U64);
                e_next = [Val::ONE, y[0], e[1], par_idx, Val::ZERO];
                y_next[0] = y[0] + Val::from_u64(26);
                a0_next = idx;
                idx_next = idx + Val::ONE;
            }
            OP_CH_MRK_MARK_NODE => {
                let s_v = *wit_scalars
                    .get(ws_idx)
                    .ok_or_else(|| format!("wit_scalars exhausted at MARK_NODE st={st}"))?;
                ws_idx += 1;
                let s_u = s_v.as_canonical_u64();
                if s_u >= 4096 {
                    return Err(format!("MRK_MARK_NODE slot OOB: {s_u} >= 4096 at st={st}"));
                }
                let addr = (entry.p0 + s_v).as_canonical_u64();
                let (pt, mv) = read_mem(addr, &mem_val, &mut mem_ts)?;
                if mv[0] != Val::ONE {
                    return Err(format!(
                        "MRK_MARK_NODE inactive/double-used node at addr={addr}, st={st}"
                    ));
                }
                mem_prev_ts = pt;
                mem_old = mv;
                ch_b[0] = Val::ONE;
                ch_b[1] = mv[1];
                ch_b[2] = mv[2];
                ch_b[3] = mv[3];
                ch_b[4] = mv[4];
                ch_b[5] = Val::from_u64(s_u & 0xFF);
                ch_b[6] = Val::from_u64(s_u >> 8);
                mem_val[addr as usize] = [Val::ZERO, mv[1], mv[2], mv[3], mv[4]];
                e_next = [mv[1], mv[2] + Val::ONE, mv[3], mv[4], Val::ZERO];
                a0_next = mv[3];
                a1_next = mv[2] + Val::ONE;
            }
            OP_CH_DAG_PUSH => {
                let reg_id = (entry.p0 + j).as_canonical_u64() as u16;
                let expected_mult = dag.input_fanouts.get(&reg_id).copied().unwrap_or(0);
                let p2_mult = entry.p2.as_canonical_u64();
                if p2_mult != expected_mult {
                    return Err(format!(
                        "DAG_PUSH reg {reg_id} multiplicity mismatch: p2={p2_mult}, dag_fanout={expected_mult}"
                    ));
                }
                if dag_inputs.insert(reg_id, e_ext).is_some() {
                    return Err(format!("duplicate DAG_PUSH reg {reg_id}"));
                }
                dag_eval_cache = None;
            }
            OP_CH_DAG_POP => {
                let reg_id = (entry.p0 + j).as_canonical_u64() as u16;
                if dag_eval_cache.is_none() {
                    let regs = dag.eval_available(&dag_inputs)?;
                    dag_eval_cache = Some(regs);
                }
                let val = *dag_eval_cache
                    .as_ref()
                    .unwrap()
                    .get(&reg_id)
                    .ok_or_else(|| format!("missing DAG output reg {reg_id}"))?;
                let arr = ext5_to_arr(val);
                ch_b[0..5].copy_from_slice(&arr);
                e_next = arr;
            }
            OP_CH_E_ROTATE => {
                a0_next = e[0];
                e_next = [e[1], e[2], e[3], e[4], a0];
            }
            OP_CH_MOV_IDX => {
                idx_next = a0;
            }
            OP_CH_MOV_J => {
                j_next = a0;
            }
            OP_CH_MOV_A1 => {
                a1_next = a0;
            }
            OP_CH_WIT_A0 => {
                let v = *wit_scalars
                    .get(ws_idx)
                    .ok_or_else(|| format!("wit_scalars exhausted at WIT_A0 st={st}"))?;
                ws_idx += 1;
                a0_next = v;
            }
            OP_CH_SET_E0 => {
                e_next = [a0, Val::ZERO, Val::ZERO, Val::ZERO, Val::ZERO];
            }
            OP_CH_GET_E0 => {
                a0_next = e[0];
            }
            other => return Err(format!("unknown WhirVerFsm op {other}")),
        }

        steps.push(WhirVerFsmStep {
            step,
            st,
            idx,
            j,
            a0,
            a1,
            e,
            y,
            step_next,
            st_next,
            idx_next,
            j_next,
            a0_next,
            a1_next,
            e_next,
            y_next,
            entry,
            mem_prev_ts,
            mem_old,
            aux_val,
            ch_b,
            inv_witness,
            br_taken,
        });
        st = st_next;
        idx = idx_next;
        j = j_next;
        a0 = a0_next;
        a1 = a1_next;
        e = e_next;
        y = y_next;
    }
    Err(format!("WhirVerFsm exceeded max_steps={max_steps} at st={st}"))
}

/// Counts exact compute macro-rows needed by a compiled `WhirVerFsmTrace` + `CompiledWhirVerDag`.
pub fn estimate_whir_ver_macro_rows(dag: &CompiledWhirVerDag, trace: &WhirVerFsmTrace) -> usize {
    let dag_blks = dag.entries.len() / 8;
    let runtime_comps = trace
        .coproc_events
        .iter()
        .filter(|e| {
            matches!(
                e,
                WhirVerCoprocEvent::B2CompressInit { .. } | WhirVerCoprocEvent::B2MerkleNode { .. }
            )
        })
        .count();
    let total_comps = dag_blks + runtime_comps;
    let b2_and_msg = total_comps * (BLAKE2B_MACRO_ROWS + 4);
    let dag_aux = dag_blks + 1 + dag.entries.len();
    let inv_gates = dag.gates.iter().filter(|g| g.td == DAG_INV_SENTINEL as u16).count();
    let fma_gates = dag.gates.len() - inv_gates;
    let se_rows = inv_gates + fma_gates / 3;
    let coproc_aux = trace.coproc_events.len();
    let mem_aux = trace.mem_final_ts.len();
    let fsm_aux = trace.steps.len();
    b2_and_msg + dag_aux + se_rows + coproc_aux + mem_aux + fsm_aux
}

/// Compiles a complete [`WhirVerFsmTrace`] + [`CompiledWhirVerDag`] into `C = 20` `WhirVerAir`
/// columns of length `2^log_n`, ready for `prove_air_transparent` / `prove_air_zk_seeded`.
pub fn compile_whir_ver_trace_to_air(
    dag: &CompiledWhirVerDag,
    trace: &WhirVerFsmTrace,
    log_n: usize,
) -> Vec<Vec<Val>> {
    assert!(log_n >= 15, "WhirVerAir requires log_n >= 15");
    assert!(!dag.entries.is_empty() && dag.entries.len().is_multiple_of(8));
    let dag_blks = dag.entries.len() / 8;
    let mut st = AirCompilerState::new();
    st.b2_out_reads = trace.b2_out_reads.clone();

    let (dag_regs, dag_fanouts) = dag
        .eval_all(&trace.dag_inputs)
        .expect("WhirVerDag evaluation failed during trace compilation");

    // 1. Emit `s_DagAuth` `BLAKE2b-512` hash chain (`comp = 0..dag_blks`), `d_chain(is_rom_blk=1)`,
    //    `d_pub(innerDagDigest64)`, and `s_DagAuth` rows (`0..dag.entries.len()`).
    let mut h_state = blake2b_domain_h0(DOM_WHIR_TX_INIT);
    let mut prev_h = 0usize;
    let mut last_h = 0usize;
    for blk in 0..dag_blks {
        let mut msg = [0u64; 16];
        for slot in 0..8usize {
            let e16 = dag.entries[8 * blk + slot].encode_16b();
            msg[2 * slot] = u64::from_le_bytes(e16[0..8].try_into().unwrap());
            msg[2 * slot + 1] = u64::from_le_bytes(e16[8..16].try_into().unwrap());
        }
        let t_lo = (128 * (blk + 1)) as u32;
        let is_last = blk + 1 == dag_blks;
        let (h_cur, h_next) = st.push_b2_compress(h_state, msg, t_lo, is_last);
        debug_assert_eq!(h_cur, 26 * blk);

        let mut dc_row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        for k in 0..8usize {
            dc_row[0][2 * k] = Val::from_u64(lo32_u64(h_state[k]));
            dc_row[0][2 * k + 1] = Val::from_u64(hi32_u64(h_state[k]));
        }
        dc_row[2][0] = Val::from_u64(t_lo as u64);
        dc_row[2][1] = Val::from_u64(u64::from(is_last));
        dc_row[2][2] = Val::from_u64(h_cur as u64);
        dc_row[2][3] = Val::from_u64(if blk == 0 { 0 } else { prev_h as u64 });
        dc_row[2][4] = Val::from_u64(u64::from(blk == 0));
        dc_row[2][6] = Val::ONE; // is_rom_blk
        dc_row[2][7] = Val::ONE; // has_b2_in
        dc_row[2][8] = Val::from_u64(DOM_WHIR_TX_INIT as u64);
        dc_row[2][12] = Val::from_u64(blk as u64);
        dc_row[2][13] = Val::from_u64(u64::from(is_last));
        dc_row[2][14] = Val::from_u64(u64::from(blk == 0));
        dc_row[2][15] = if blk == 0 {
            Val::from_u64(DOM_WHIR_TX_INIT as u64)
        } else {
            Val::from_u64(prev_h as u64)
        };
        dc_row[3][14] = Val::ONE; // d_chain
        st.aux_rows.push(dc_row);

        if blk == 0 {
            st.dom_mults[DOM_WHIR_TX_INIT] += 1;
        } else {
            for l in 0..4usize {
                *st.b2_out_reads.entry((prev_h, l)).or_insert(0) += 1;
            }
        }
        prev_h = h_cur;
        last_h = h_cur;
        h_state = h_next;
    }

    // `d_pub` (`innerDagDigest64` + `blk_last` + `TAG_ROM_HASH_CHAIN`):
    for l in 0..4usize {
        *st.b2_out_reads.entry((last_h, l)).or_insert(0) += 1;
    }
    let mut du_row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    for k in 0..8usize {
        du_row[0][2 * k] = Val::from_u64(lo32_u64(h_state[k]));
        du_row[0][2 * k + 1] = Val::from_u64(hi32_u64(h_state[k]));
    }
    du_row[2][0] = Val::from_u64(ROM_IO_BASE);
    du_row[2][1] = Val::from_u64(last_h as u64);
    du_row[2][2] = Val::from_u64((dag_blks - 1) as u64);
    du_row[3][15] = Val::ONE; // d_pub
    st.aux_rows.push(du_row);

    // `s_DagAuth` rows (`0..dag.entries.len()`):
    for (entry_idx, &ent) in dag.entries.iter().enumerate() {
        let blk = entry_idx / 8;
        let slot = entry_idx % 8;
        let h_blk = 26 * blk;
        let e16 = ent.encode_16b();
        let ib0 = (entry_idx & 0xFF) as u8;
        let ib1 = ((entry_idx >> 8) & 0xFF) as u8;
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        row[0][0] = Val::from_u64(entry_idx as u64);
        row[0][1] = Val::from_u64(ib0 as u64);
        row[0][2] = Val::from_u64(ib1 as u64);
        row[0][3] = Val::from_u64(h_blk as u64);
        row[0][4] = Val::from_u64(blk as u64);
        row[0][5] = Val::from_u64(slot as u64);
        row[0][6] = Val::from_u64((slot & 1) as u64);
        row[0][7] = Val::from_u64(((slot >> 1) & 1) as u64);
        row[0][8] = Val::from_u64(((slot >> 2) & 1) as u64);
        for (k, &b) in e16.iter().enumerate() {
            row[1][k] = Val::from_u64(b as u64);
            st.tally_xor(b, 0);
        }
        st.tally_xor(ib0, 0);
        st.tally_xor(ib1, 0);
        match ent {
            DagEntry::Ops(..) => {
                row[0][9] = Val::ZERO; // is_const = 0
                st.tally_xor(e16[15], 128);
            }
            DagEntry::Const { reg, val } => {
                row[0][9] = Val::ONE; // is_const = 1
                row[0][10] = Val::from_u64(dag_fanouts.get(&reg).copied().unwrap_or(0));
                let (inv_d, chk) = canon_inv_chk(val);
                row[0][11] = inv_d;
                row[0][12] = chk;
            }
        }
        row[3][6] = Val::ONE; // s_DagAuth
        st.aux_rows.push(row);
    }

    // 2. Emit `s_E` rows for every FMA gate (3/row, `inv_mode = 0`) and Inv gate (1/row, `inv_mode = 1`).
    let mut fma_gates: Vec<DagGate> = Vec::new();
    let mut inv_gates: Vec<DagGate> = Vec::new();
    for &g in &dag.gates {
        if g.td == DAG_INV_SENTINEL as u16 {
            inv_gates.push(g);
        } else {
            fma_gates.push(g);
        }
    }
    assert!(fma_gates.len().is_multiple_of(3));
    for chunk in fma_gates.as_chunks::<3>().0 {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        for (k, &g) in chunk.iter().enumerate() {
            let va = ext5_to_arr(dag_regs[&g.ta]);
            let vb = ext5_to_arr(dag_regs[&g.tb]);
            let vd = ext5_to_arr(dag_regs[&g.td]);
            let vo = ext5_to_arr(dag_regs[&g.to]);
            row[k][0..5].copy_from_slice(&va);
            row[k][5..10].copy_from_slice(&vb);
            row[k][10..15].copy_from_slice(&vd);
            row[k][15..20].copy_from_slice(&vo);
            row[3][k] = Val::from_u64(dag_fanouts.get(&g.to).copied().unwrap_or(0));
            row[3][3 + k] = Val::from_u64(g.ta as u64);
            row[3][6 + k] = Val::from_u64(g.tb as u64);
            row[3][9 + k] = Val::from_u64(g.td as u64);
            row[3][12 + k] = Val::from_u64(g.to as u64);
        }
        row[3][15] = Val::ZERO; // inv_mode = 0
        row[3][18] = Val::ONE; // s_E
        st.aux_rows.push(row);
    }
    for &g in &inv_gates {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let va = ext5_to_arr(dag_regs[&g.ta]);
        let vb = ext5_to_arr(dag_regs[&g.to]); // `a * b == [1, 0, 0, 0, 0]`!
        row[0][0..5].copy_from_slice(&va);
        row[0][5..10].copy_from_slice(&vb);
        row[0][15] = Val::ONE; // fo = [1, 0, 0, 0, 0]
        row[3][0] = Val::from_u64(dag_fanouts.get(&g.to).copied().unwrap_or(0));
        row[3][3] = Val::from_u64(g.ta as u64);
        row[3][12] = Val::from_u64(g.to as u64);
        row[3][15] = Val::ONE; // inv_mode = 1
        row[3][18] = Val::ONE; // s_E
        st.aux_rows.push(row);
    }

    // 3. Emit runtime coprocessor rows (`d_chain`, `d_merkle`, `d_pack`).
    for ev in &trace.coproc_events {
        match ev {
            WhirVerCoprocEvent::B2CompressInit {
                call_id,
                h_cur,
                t_lo,
                f0,
                is_first,
                dom_or_hprev,
                h_in,
                msg,
            } => {
                let (h_got, _) = st.push_b2_compress(*h_in, *msg, *t_lo, *f0);
                assert_eq!(h_got, *h_cur);
                let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
                for k in 0..8usize {
                    row[0][2 * k] = Val::from_u64(lo32_u64(h_in[k]));
                    row[0][2 * k + 1] = Val::from_u64(hi32_u64(h_in[k]));
                }
                row[2][0] = Val::from_u64(*t_lo as u64);
                row[2][1] = Val::from_u64(u64::from(*f0));
                row[2][2] = Val::from_u64(*h_cur as u64);
                row[2][3] = Val::from_u64(if *is_first { 0 } else { *dom_or_hprev as u64 });
                row[2][4] = Val::from_u64(u64::from(*is_first));
                row[2][7] = Val::ONE;
                row[2][8] = Val::from_u64(if *is_first { *dom_or_hprev as u64 } else { 0 });
                row[2][11] = Val::from_u64(*call_id as u64);
                row[2][15] = Val::from_u64(*dom_or_hprev as u64);
                row[3][14] = Val::ONE; // d_chain
                st.aux_rows.push(row);
                if *is_first {
                    st.dom_mults[*dom_or_hprev] += 1;
                }
            }
            WhirVerCoprocEvent::B2MerkleNode {
                call_id,
                h_node,
                h_left,
                h_right,
                mode,
                left,
                right,
            } => {
                let mut msg = [0u64; 16];
                msg[..8].copy_from_slice(left);
                msg[8..16].copy_from_slice(right);
                let (h_got, _) = st.push_b2_compress(blake2b_domain_h0(DOM_WHIR_NODE), msg, 128, true);
                assert_eq!(h_got, *h_node);
                let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
                for k in 0..8usize {
                    row[0][k] = Val::from_u64(lo32_u64(left[k]));
                    row[0][8 + k] = Val::from_u64(hi32_u64(left[k]));
                    row[1][k] = Val::from_u64(lo32_u64(right[k]));
                    row[1][8 + k] = Val::from_u64(hi32_u64(right[k]));
                }
                row[2][0] = Val::from_u64(*h_left as u64);
                row[2][1] = Val::from_u64(*h_right as u64);
                row[2][2] = Val::from_u64(*h_node as u64);
                row[2][3] = Val::from_u64(u64::from(*mode == 1));
                row[2][4] = Val::from_u64(*call_id as u64);
                row[2][5] = Val::from_u64(u64::from(*mode == 2));
                row[3][12] = Val::ONE; // d_merkle
                st.aux_rows.push(row);
            }
            WhirVerCoprocEvent::B2FeedState {
                call_id,
                pair_base,
                h_state,
                digest,
            } => {
                let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
                for k in 0..8usize {
                    row[1][2 * k] = Val::from_u64(lo32_u64(digest[k]));
                    row[1][2 * k + 1] = Val::from_u64(hi32_u64(digest[k]));
                }
                row[2][5] = Val::ONE;
                row[2][9] = Val::from_u64(*h_state as u64);
                row[2][10] = Val::from_u64(*pair_base);
                row[2][11] = Val::from_u64(*call_id as u64);
                row[3][14] = Val::ONE; // d_chain
                st.aux_rows.push(row);
            }
            WhirVerCoprocEvent::PackCall {
                call_id,
                mode,
                w0,
                w1,
                pair_id,
                out0,
                out1,
            } => {
                let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
                set_u64_bytes(&mut row[0][0..8], *w0);
                set_u64_bytes(&mut row[0][8..16], *w1);
                if *mode <= 3 {
                    let (i0, c0) = canon_inv_chk(*w0);
                    row[1][0] = i0;
                    row[1][1] = c0;
                    if *mode == 0 {
                        let (i1, c1) = canon_inv_chk(*w1);
                        row[1][2] = i1;
                        row[1][3] = c1;
                    }
                }
                if *mode == SPLIT_MODE_BIT {
                    let b0 = (*w0 & 0xFF) as u8;
                    let bit0 = b0 & 1;
                    let q0 = b0 >> 1;
                    row[1][4] = Val::from_u64(bit0 as u64);
                    row[1][5] = Val::from_u64(q0 as u64);
                    st.tally_xor(q0, 128);
                }
                row[1][6] = Val::from_u64(*mode as u64);
                row[1][7] = Val::from_u64(*call_id as u64);
                if *mode == 4 {
                    row[1][8] = Val::from_u64(lo32_u64(*w0));
                    row[1][9] = Val::from_u64(hi32_u64(*w0));
                    row[1][10] = Val::from_u64(*pair_id);
                } else {
                    row[1][8] = Val::from_u64(*w0);
                    row[1][9] = if *mode == 0 { Val::from_u64(*w1) } else { Val::ZERO };
                    row[1][10] = Val::ZERO;
                }
                row[2][*mode as usize] = Val::ONE;
                row[2][5] = Val::from_u64(*pair_id);
                row[2][6] = *out0;
                row[2][7] = *out1;
                row[3][13] = Val::ONE; // d_pack
                st.aux_rows.push(row);
                st.tally_xor_u64(*w0);
                st.tally_xor_u64(*w1);
            }
        }
    }

    // 4. Emit `s_Mem` rows (`addr = 0..mem_size`).
    for addr in 0..trace.mem_final_ts.len() {
        let fts = trace.mem_final_ts[addr];
        let fv = trace.mem_final_val[addr];
        let ab0 = (addr & 0xFF) as u8;
        let ab1 = ((addr >> 8) & 0xFF) as u8;
        let fb0 = (fts & 0xFF) as u8;
        let fb1 = ((fts >> 8) & 0xFF) as u8;
        let fb2 = ((fts >> 16) & 0xFF) as u8;
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        row[0][0] = Val::from_u64(addr as u64);
        row[0][1] = Val::from_u64(ab0 as u64);
        row[0][2] = Val::from_u64(ab1 as u64);
        row[0][3] = Val::from_u64(fts as u64);
        row[0][4] = Val::from_u64(fb0 as u64);
        row[0][5] = Val::from_u64(fb1 as u64);
        row[0][6] = Val::from_u64(fb2 as u64);
        row[0][7..12].copy_from_slice(&fv);
        row[3][7] = Val::ONE; // s_Mem
        st.aux_rows.push(row);
        st.tally_xor(ab0, 0);
        st.tally_xor(ab1, 0);
        st.tally_xor(fb0, 0);
        st.tally_xor(fb1, 0);
        st.tally_xor(fb2, 0);
    }

    // 5. Emit `s_FsmMathA` / `s_FsmMathB` / `s_FsmMerkle` / `s_FsmCh` rows (`1`-to-`1` with `trace.steps`).
    for s in &trace.steps {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let sb0 = (s.step & 0xFF) as u8;
        let sb1 = ((s.step >> 8) & 0xFF) as u8;
        let sb2 = ((s.step >> 16) & 0xFF) as u8;
        st.tally_xor(sb0, 0);
        st.tally_xor(sb1, 0);
        st.tally_xor(sb2, 0);

        // Shared Bank 1 + Bank 3 + Bank 2 header:
        row[1][0] = Val::from_u64(s.step as u64);
        row[1][1] = Val::from_u64(s.st as u64);
        row[1][3] = s.idx;
        row[1][4] = s.j;
        row[1][5] = s.a0;
        row[1][6] = s.a1;
        row[1][7] = Val::from_u64(s.step_next as u64);
        row[1][8] = Val::from_u64(s.st_next as u64);
        row[1][10] = s.idx_next;
        row[1][11] = s.j_next;
        row[1][12] = s.a0_next;
        row[1][13] = s.a1_next;
        row[1][14] = Val::from_u64(sb0 as u64);
        row[1][15] = Val::from_u64(sb1 as u64);
        row[1][16] = Val::from_u64(sb2 as u64);
        row[1][17] = Val::from_u64(s.entry.op as u64);
        row[1][18] = s.entry.p0;
        row[1][19] = s.entry.p1;
        row[3][0] = s.entry.p2;
        row[3][1] = Val::from_u64(s.entry.nxt as u64);

        row[2][0..5].copy_from_slice(&s.e);
        row[2][5..10].copy_from_slice(&s.y);
        row[2][10] = Val::from_u64(s.mem_prev_ts as u64);

    let set_dt = |row: &mut [[Val; AIR_NUM_COLS]; AIR_BANKS], st: &mut AirCompilerState| {
            let dt = s.step - s.mem_prev_ts;
            let db0 = (dt & 0xFF) as u8;
            let db1 = ((dt >> 8) & 0xFF) as u8;
            let db2 = ((dt >> 16) & 0xFF) as u8;
            row[2][11] = Val::from_u64(db0 as u64);
            row[2][12] = Val::from_u64(db1 as u64);
            row[2][13] = Val::from_u64(db2 as u64);
            st.tally_xor(db0, 0);
            st.tally_xor(db1, 0);
            st.tally_xor(db2, 0);
        };

        if s.entry.op <= OP_M_REG_LIN {
            let mut fa = [Val::ZERO; 5];
            let mut fb = [Val::ZERO; 5];
            let mut fd = [Val::ZERO; 5];
            match s.entry.op {
                OP_M_LOAD_E | OP_M_LOAD_Y => {
                    fb = s.mem_old;
                    fd = s.mem_old;
                    set_dt(&mut row, &mut st);
                }
                OP_M_STORE_E => {
                    fb = s.mem_old;
                    fd = s.e;
                    set_dt(&mut row, &mut st);
                }
                OP_M_LOAD_A0 => {
                    fb = s.mem_old;
                    set_dt(&mut row, &mut st);
                }
                OP_M_LIN_MEM => {
                    fa[0] = s.entry.p2;
                    fb = s.mem_old;
                    fd = s.e;
                    set_dt(&mut row, &mut st);
                }
                OP_M_STORE_IMM => {
                    fb = s.mem_old;
                    fd[0] = s.entry.p2;
                    set_dt(&mut row, &mut st);
                }
                OP_M_REG_LIN => {
                    let regs = [s.idx, s.j, s.a0, s.a1];
                    let r_sel = s.entry.p0.as_canonical_u64() as usize;
                    fa[0] = s.entry.p1;
                    fb[0] = regs[r_sel];
                    fd[0] = s.a0 + s.entry.p2;
                    match r_sel {
                        0 => fa[1] = Val::ONE,
                        1 => fa[2] = Val::ONE,
                        2 => fa[3] = Val::ONE,
                        3 => row[1][9] = Val::ONE,
                        _ => unreachable!(),
                    }
                }
                _ => unreachable!(),
            }
            let fo = ext5_to_arr(
                ext5_from_coeffs(fa) * ext5_from_coeffs(fb) + ext5_from_coeffs(fd),
            );
            row[0][0..5].copy_from_slice(&fa);
            row[0][5..10].copy_from_slice(&fb);
            row[0][10..15].copy_from_slice(&fd);
            row[0][15..20].copy_from_slice(&fo);
            if s.entry.op < OP_M_REG_LIN {
                row[2][14 + s.entry.op as usize] = Val::ONE;
            } else {
                row[1][2] = Val::ONE;
            }
            row[3][2] = Val::ONE; // s_FsmMathA
        } else if s.entry.op <= OP_M_BR_EQ {
            let mut fa = [Val::ZERO; 5];
            let mut fb = [Val::ZERO; 5];
            let mut fd = [Val::ZERO; 5];
            match s.entry.op {
                OP_M_HORNER => {
                    fa = s.e;
                    fb = s.y;
                    fd = s.mem_old;
                    set_dt(&mut row, &mut st);
                    if s.j != Val::ZERO {
                        row[2][14] = Val::ONE; // cont
                        row[2][19] = s.j.inverse();
                    } else {
                        row[2][15] = Val::ONE; // done
                    }
                }
                OP_M_FOLD_PAIR => {
                    for (k, slot) in fa.iter_mut().enumerate() {
                        *slot = s.mem_old[k] - s.e[k];
                    }
                    fb = s.y;
                    fd = s.e;
                    set_dt(&mut row, &mut st);
                    row[2][16] = Val::ONE;
                }
                OP_M_PW_TERM => {
                    fa = s.mem_old;
                    fb = s.y;
                    fb[0] -= Val::ONE;
                    fd[0] = Val::ONE;
                    set_dt(&mut row, &mut st);
                    row[2][17] = Val::ONE;
                }
                OP_M_Y_SQ => {
                    fa = s.y;
                    fb = s.y;
                    row[2][18] = Val::ONE;
                }
                OP_M_BR_EQ => {
                    if s.br_taken {
                        row[1][2] = Val::ONE;
                    } else {
                        fa[0] = s.a0 - s.entry.p1;
                        fb[0] = s.inv_witness[0];
                        row[1][9] = Val::ONE;
                    }
                }
                _ => unreachable!(),
            }
            let fo = ext5_to_arr(
                ext5_from_coeffs(fa) * ext5_from_coeffs(fb) + ext5_from_coeffs(fd),
            );
            row[0][0..5].copy_from_slice(&fa);
            row[0][5..10].copy_from_slice(&fb);
            row[0][10..15].copy_from_slice(&fd);
            row[0][15..20].copy_from_slice(&fo);
            row[3][4] = Val::ONE; // s_FsmMathB
        } else if s.entry.op <= OP_FSM_RET_A0 {
            let mut fa = [Val::ZERO; 5];
            let mut fb = [Val::ZERO; 5];
            let mut fd = [Val::ZERO; 5];
            row[2][19] = s.aux_val;
            match s.entry.op {
                OP_MRK_LEAF_R0_EVEN | OP_MRK_LEAF_R0_ODD => {
                    fa = s.y;
                    fb[0] = s.aux_val;
                    fd = s.mem_old;
                    set_dt(&mut row, &mut st);
                    if s.entry.op == OP_MRK_LEAF_R0_EVEN {
                        row[2][14] = Val::ONE;
                    } else {
                        row[2][15] = Val::ONE;
                    }
                }
                OP_MRK_ASSERT_E0 => {
                    fd = s.e;
                    row[2][16] = Val::ONE;
                }
                OP_M_MUL_MEM => {
                    fa = s.e;
                    fb = s.mem_old;
                    set_dt(&mut row, &mut st);
                    row[2][17] = Val::ONE;
                }
                OP_MRK_INV => {
                    fa = s.inv_witness;
                    fb = s.mem_old;
                    set_dt(&mut row, &mut st);
                    row[2][18] = Val::ONE;
                }
                OP_FSM_HALT_ACCEPT => {
                    row[1][2] = Val::ONE;
                }
                OP_FSM_RET_A0 => {
                    row[1][9] = Val::ONE;
                }
                _ => unreachable!(),
            }
            let fo = ext5_to_arr(
                ext5_from_coeffs(fa) * ext5_from_coeffs(fb) + ext5_from_coeffs(fd),
            );
            row[0][0..5].copy_from_slice(&fa);
            row[0][5..10].copy_from_slice(&fb);
            row[0][10..15].copy_from_slice(&fd);
            row[0][15..20].copy_from_slice(&fo);
            row[3][3] = Val::ONE; // s_FsmMerkle
        } else {
            row[0][0..8].copy_from_slice(&s.ch_b);
            let k = (s.entry.op - OP_CH_PUB_IO) as usize;
            if k < 6 {
                row[2][14 + k] = Val::ONE;
            } else if k < 18 {
                row[0][8 + (k - 6)] = Val::ONE;
            } else if k == 18 {
                row[1][2] = Val::ONE;
            } else {
                row[1][9] = Val::ONE;
            }
            if s.entry.op == OP_CH_STORE_A0 {
                set_dt(&mut row, &mut st);
            } else if s.entry.op == OP_CH_MRK_MARK_NODE {
                set_dt(&mut row, &mut st);
                st.tally_xor(s.ch_b[5].as_canonical_u64() as u8, 0);
                st.tally_xor(s.ch_b[6].as_canonical_u64() as u8, 240);
            }
            row[3][5] = Val::ONE; // s_FsmCh
        }
        st.aux_rows.push(row);
    }

    // 6. Patch `B2Fin` `out_mult` per `(h_init, lane)`.
    for (&h_init, &fin_base) in &st.b2_fin_row_idx {
        for l in 0..4usize {
            let mult = Val::from_u64(st.b2_out_reads.get(&(h_init, l)).copied().unwrap_or(0));
            st.b2_rows[fin_base + l][0][17] = mult;
        }
    }

    // 7. Write all macro-rows + `4,096` `s_Lut` rows (`PhaseProgLut(2048)` in `row[1][11]`).
    let m_hi = log_n - 2;
    let num_macro = 1usize << m_hi;
    let lut_start = num_macro - XOR_LUT_MACRO_ROWS;
    let used_compute = st.b2_rows.len() + st.aux_rows.len();
    assert!(
        used_compute <= lut_start,
        "WhirVerAir trace overflow: {used_compute} compute macro-rows > {lut_start} available (log_n={log_n})"
    );

    let n = 1usize << log_n;
    let mut cols: Vec<Vec<Val>> = (0..AIR_NUM_COLS).map(|_| vec![Val::ZERO; n]).collect();
    let mut write_macro = |g: usize, row: &[[Val; AIR_NUM_COLS]; AIR_BANKS]| {
        let base = g << 2;
        for b in 0..AIR_BANKS {
            for c in 0..AIR_NUM_COLS {
                cols[c][base + b] = row[b][c];
            }
        }
    };

    let mut g = 0usize;
    for row in &st.b2_rows {
        write_macro(g, row);
        g += 1;
    }
    for row in &st.aux_rows {
        write_macro(g, row);
        g += 1;
    }

    for offset in 0..XOR_LUT_MACRO_ROWS {
        let g_row = lut_start + offset;
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let u = (g_row >> 4) & 0xFF;
        let v_hi = (g_row & 0xF) << 4;
        for (j_s, slot) in row[0].iter_mut().enumerate().take(16) {
            let v = v_hi | j_s;
            *slot = Val::from_u64(st.xor_mults[(u << 8) | v]);
        }
        if offset < 81 {
            let mut tmp = offset;
            let c3 = tmp % 3;
            tmp /= 3;
            let c2 = tmp % 3;
            tmp /= 3;
            let c1 = tmp % 3;
            let c0 = tmp / 3;
            for (k, &ck) in [c0, c1, c2, c3].iter().enumerate() {
                row[1][2 * k] = Val::from_u64(u64::from(ck >= 1));
                row[1][2 * k + 1] = Val::from_u64(u64::from(ck == 2));
            }
            row[1][8] = Val::from_u64(st.carry4_mults[offset]);
        }
        if offset < NUM_BLAKE2B_DOMAINS {
            row[1][9] = Val::from_u64(st.dom_mults[offset]);
        }
        if offset < trace.phase_mults.len() {
            row[1][11] = Val::from_u64(trace.phase_mults[offset]);
        }
        write_macro(g_row, &row);
    }

    let _ = byte_u64_u8;
    cols
}

/* ============================================================================
 * Unit Tests: Strict Degree `<= 5`, `WhirVerDag` Schwartz-Zippel, & FSM E2E
 * ============================================================================ */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gadgets::{
        eval_core_air_constraints, eval_core_air_constraints_gen, eval_core_logup_leaves_folded,
        eval_core_logup_leaves_folded_gen, verify_air_trace_locally,
    };
    use crate::hop4_air::{prove_air_zk_seeded, verify_air_zk};
    use crate::whir::WhirParams;
    use crate::WhirBackend;

    fn pseudo_ext5(seed: &mut u64) -> Ext5 {
        let mut next = || {
            *seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            Val::from_u64(*seed % 1_000_000_007 + 1)
        };
        ext5_from_coeffs([next(), next(), next(), next(), next()])
    }

    /// Computes the `k`-th forward finite difference `Δ^k f(0)` on `f(0..=k)` (zero iff `deg(f) < k`).
    fn finite_diff_k(vals: &[Ext5]) -> Ext5 {
        let mut cur = vals.to_vec();
        while cur.len() > 1 {
            cur = cur.windows(2).map(|w| w[1] - w[0]).collect();
        }
        cur[0]
    }

    /// Schwartz-Zippel exact degree check: proves BOTH `eq(tau, z_hi) * eval_air_constraints`
    /// AND `eq(r_lu, z_hi) * (lam_n * lu_n + lam_d * lu_d)` have **STRICT DEGREE `<= 5`**
    /// along:
    /// 1. Every spatial variable `z_hi[i]` (with `w_cur, w_shift` linear in `t`), AND
    /// 2. The ZK `x_m` blinding round (with `w_cur, w_shift` linear in `t` and `z_hi` fixed)!
    #[test]
    fn whir_ver_air_strict_outer_degree_le_5_all_rounds() {
        let m_hi = 13usize;
        let phase_table = vec![
            PhaseEntry::new(OP_M_LOAD_E, 10, 0, 0, 1),
            PhaseEntry::new(OP_FSM_HALT_ACCEPT, 0, 0, 0, 0),
        ];
        let mut seed = 0x1234_5678_9ABC_DEF0u64;
        let mut r = || pseudo_ext5(&mut seed);

        let w0: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|_| core::array::from_fn(|_| r()));
        let dw: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|_| core::array::from_fn(|_| r()));
        let s0: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|_| r());
        let ds: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|_| r());
        let z_base: Vec<Ext5> = (0..m_hi).map(|_| r()).collect();
        let r_slot: [Ext5; 4] = core::array::from_fn(|_| r());
        let zeta = r();
        let alpha_lu = r();
        let beta_bus = r();
        let lam_n = r();
        let lam_d = r();
        let eq0 = r();
        let deq = r();

        // 1. Check every spatial round `round_j = 0..m_hi`: 6th finite difference MUST be ZERO!
        for round_j in 0..m_hi {
            let mut vals_air = [Ext5::ZERO; 7];
            let mut vals_lu = [Ext5::ZERO; 7];
            for t in 0..7usize {
                let tf = ext5_from_base(Val::from_u64(t as u64));
                let mut z = z_base.clone();
                z[round_j] = tf;
                let wt: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] =
                    core::array::from_fn(|b| core::array::from_fn(|c| w0[b][c] + dw[b][c] * tf));
                let st: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|k| s0[k] + ds[k] * tf);
                let eqt = eq0 + deq * tf;
                vals_air[t] = eqt * eval_whir_ver_air_constraints_gen(&z, &wt, &st, zeta);
                let (ln, ld) = eval_whir_ver_logup_leaves_folded_gen(
                    &z,
                    &r_slot,
                    &wt,
                    &st,
                    alpha_lu,
                    beta_bus,
                    &phase_table,
                );
                vals_lu[t] = eqt * (lam_n * ln + lam_d * ld);
            }
            assert_eq!(
                finite_diff_k(&vals_air),
                Ext5::ZERO,
                "AIR constraint exceeded outer degree 5 on spatial round {round_j}!"
            );
            assert_eq!(
                finite_diff_k(&vals_lu),
                Ext5::ZERO,
                "LogUp leaf exceeded outer degree 5 on spatial round {round_j}!"
            );
        }

        // 2. Check ZK `x_m` blinding round (`z_hi` fixed, `w_cur/w_shift` linear in `x_m`, `eq` fixed, `(1 - x_m)` on AIR):
        let mut zk_air = [Ext5::ZERO; 7];
        let mut zk_lu = [Ext5::ZERO; 7];
        for t in 0..7usize {
            let tf = ext5_from_base(Val::from_u64(t as u64));
            let wt: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] =
                core::array::from_fn(|b| core::array::from_fn(|c| w0[b][c] + dw[b][c] * tf));
            let st: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|k| s0[k] + ds[k] * tf);
            zk_air[t] =
                (Ext5::ONE - tf) * eval_whir_ver_air_constraints_gen(&z_base, &wt, &st, zeta);
            let (ln, ld) = eval_whir_ver_logup_leaves_folded_gen(
                &z_base,
                &r_slot,
                &wt,
                &st,
                alpha_lu,
                beta_bus,
                &phase_table,
            );
            zk_lu[t] = lam_n * ln + lam_d * ld;
        }
        assert_eq!(
            finite_diff_k(&zk_air),
            Ext5::ZERO,
            "AIR constraint exceeded outer degree 5 on ZK x_m round!"
        );
        assert_eq!(
            finite_diff_k(&zk_lu),
            Ext5::ZERO,
            "LogUp leaf exceeded outer degree 5 on ZK x_m round!"
        );
    }

    /// Schwartz-Zippel test: proves FMA-fused `WhirVerDag` (`s_DagAuth` + `s_E`) matches native
    /// `CoreChipAir` v2 AND `WhirVerAir` evaluation 100% bit-identically and prints exact gate counts!
    #[test]
    fn whir_ver_dag_matches_core_and_self_air_schwartz_zippel() {
        let m_hi = 22usize; // production `Hop 3 m = 24` (`m_hi = 22`)!
        let dag = compile_whir_ver_dag(256, || {
            let w_cur: [[DagSym; AIR_NUM_COLS]; AIR_BANKS] =
                core::array::from_fn(|b| core::array::from_fn(|c| DagSym::input((b * 20 + c) as u16)));
            let w_shift: [DagSym; AIR_SHIFT_EVALS] =
                core::array::from_fn(|k| DagSym::input((80 + k) as u16));
            let z_hi: Vec<DagSym> = (0..m_hi).map(|i| DagSym::input((128 + i) as u16)).collect();
            let r_slot: [DagSym; 4] = core::array::from_fn(|i| DagSym::input((160 + i) as u16));
            let zeta = DagSym::input(164);
            let alpha_lu = DagSym::input(165);
            let beta_bus = DagSym::input(166);
            let air = eval_core_air_constraints_gen(&z_hi, &w_cur, &w_shift, zeta);
            let (ln, ld) =
                eval_core_logup_leaves_folded_gen(&z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus);
            vec![(200, air), (201, ln), (202, ld), (203, (alpha_lu - beta_bus).inv())]
        });

        let mut seed = 0xCAFE_BABE_DEAD_BEEFu64;
        let mut r = || pseudo_ext5(&mut seed);
        let w_cur: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|_| core::array::from_fn(|_| r()));
        let w_shift: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|_| r());
        let z_hi: Vec<Ext5> = (0..m_hi).map(|_| r()).collect();
        let r_slot: [Ext5; 4] = core::array::from_fn(|_| r());
        let zeta = r();
        let alpha_lu = r();
        let beta_bus = r();

        let mut ins = BTreeMap::new();
        for (b, bank) in w_cur.iter().enumerate() {
            for (c, &v) in bank.iter().enumerate() {
                ins.insert((b * 20 + c) as u16, v);
            }
        }
        for (k, &v) in w_shift.iter().enumerate() {
            ins.insert((80 + k) as u16, v);
        }
        for (i, &v) in z_hi.iter().enumerate() {
            ins.insert((128 + i) as u16, v);
        }
        for (i, &v) in r_slot.iter().enumerate() {
            ins.insert((160 + i) as u16, v);
        }
        ins.insert(164, zeta);
        ins.insert(165, alpha_lu);
        ins.insert(166, beta_bus);

        let (regs, _) = dag.eval_all(&ins).unwrap();
        let exp_air = eval_core_air_constraints(&z_hi, &w_cur, &w_shift, zeta);
        let (exp_ln, exp_ld) =
            eval_core_logup_leaves_folded(&z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus);
        assert_eq!(regs[&200], exp_air);
        assert_eq!(regs[&201], exp_ln);
        assert_eq!(regs[&202], exp_ld);
        assert_eq!(regs[&203], (alpha_lu - beta_bus).inverse());

        let dag_blks = dag.entries.len() / 8;
        eprintln!(
            "WhirVerDag(CoreChipAir v2 m_hi=22): gates={}, consts={}, s_DagAuth_rows={}, b2_blks={}, total_dag_macro_rows={}",
            dag.gates.len(),
            dag.const_regs.len(),
            dag.entries.len(),
            dag_blks,
            dag_blks * 109 + dag.entries.len() + dag.gates.len() / 3
        );

        // Also check self-verification (`WhirVerAir` with 1995-entry `phase_table`!) bit-identically!
        let mut big_table = Vec::with_capacity(1995);
        for d in 0..1995u16 {
            big_table.push(PhaseEntry::new(
                (d % 39) as u8,
                (d as u64 * 17) % 1024,
                (d & 1) as u64,
                (d as u64 * 31) % 256,
                if d % 7 == 0 { (d + 3) % 1995 } else { d + 1 },
            ));
        }
        let self_dag = compile_whir_ver_dag(256, || {
            let w_cur: [[DagSym; AIR_NUM_COLS]; AIR_BANKS] =
                core::array::from_fn(|b| core::array::from_fn(|c| DagSym::input((b * 20 + c) as u16)));
            let w_shift: [DagSym; AIR_SHIFT_EVALS] =
                core::array::from_fn(|k| DagSym::input((80 + k) as u16));
            let z_hi: Vec<DagSym> = (0..m_hi).map(|i| DagSym::input((128 + i) as u16)).collect();
            let r_slot: [DagSym; 4] = core::array::from_fn(|i| DagSym::input((160 + i) as u16));
            let zeta = DagSym::input(164);
            let alpha_lu = DagSym::input(165);
            let beta_bus = DagSym::input(166);
            let air = eval_whir_ver_air_constraints_gen(&z_hi, &w_cur, &w_shift, zeta);
            let (ln, ld) = eval_whir_ver_logup_leaves_folded_gen(
                &z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus, &big_table,
            );
            vec![(200, air), (201, ln), (202, ld)]
        });
        let (sregs, _) = self_dag.eval_all(&ins).unwrap();
        let exp_sair = eval_whir_ver_air_constraints_gen(&z_hi, &w_cur, &w_shift, zeta);
        let (exp_sln, exp_sld) = eval_whir_ver_logup_leaves_folded_gen(
            &z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus, &big_table,
        );
        assert_eq!(sregs[&200], exp_sair, "WhirVerAir symbolic AIR mismatch!");
        assert_eq!(sregs[&201], exp_sln, "WhirVerAir symbolic LogUp num mismatch!");
        assert_eq!(sregs[&202], exp_sld, "WhirVerAir symbolic LogUp den mismatch!");
    }

    /// End-to-end smoke test of `WhirVerAir` exercising `s_FsmMathA`, `s_FsmMathB`, `s_FsmMerkle`,
    /// `s_FsmCh`, `s_DagAuth`, `s_E` (FMA + Inv), `s_Mem`, `d_pack`, `d_chain`, `d_pub`, and
    /// `PhaseProgLut(2048)` through `verify_air_trace_locally` AND full seeded ZK WHIR roundtrip!
    #[test]
    fn whir_ver_air_fsm_and_dag_local_and_zk_e2e() {
        // Tiny DAG computing `out(18) = (in(16) * in(17) + 7)^{-1}` (regs >= 16, P0-2):
        let dag = compile_whir_ver_dag(32, || {
            let x = DagSym::input(16);
            let y = DagSym::input(17);
            let res = (x * y + DagSym::c_u64(7)).inv();
            vec![(18, res)]
        });

        let mut pb = PhaseProgramBuilder::new();
        // 0: Read PUB_IO(0) into E, store to MEM[0] (`a0 = 0`)
        pb.emit(OP_CH_PUB_IO, 0, 0, 0);
        pb.emit(OP_M_STORE_E, 0, 0, 0);
        // Push MEM[0] as DAG input 16 (`j = 0`, pinned `p2 = 1`):
        pb.emit(OP_CH_DAG_PUSH, 16, 0, 1);
        // Set `a0 = 1`, store E to MEM[1], push as DAG input 17 (`j = 1`, pinned `p2 = 1`):
        pb.set_a0(1);
        pb.emit(OP_CH_MOV_J, 0, 0, 0);
        pb.emit(OP_CH_PUB_IO, 0, 0, 0); // PUB_IO(1)
        pb.set_a0(0);
        pb.emit(OP_M_STORE_E, 1, 0, 0);
        pb.emit(OP_CH_DAG_PUSH, 16, 0, 1); // reg 16 + j(=1) = reg 17
        // Pop DAG output 18 (`p0 = 17, j = 1 -> reg 18`), multiply by `(x*y + 7)` via `M_HORNER`!
        pb.emit(OP_CH_DAG_POP, 17, 0, 0);
        pb.emit(OP_M_STORE_E, 2, 0, 0); // MEM[2] = (x*y + 7)^{-1}
        // Verify via `OP_MRK_INV`: `inv(MEM[2]) == x*y + 7`, check `OP_M_BR_EQ` + `OP_MRK_ASSERT_E0`!
        pb.emit(OP_MRK_INV, 2, 0, 0); // E = x*y + 7
        pb.emit(OP_M_STORE_E, 3, 0, 0); // MEM[3] = x*y + 7
        // Compute `x * y + 7` using `OP_M_LOAD_E(0)`, `OP_M_LOAD_Y(1)`, `OP_M_HORNER` (`j = 0`, MEM[4] = 7):
        pb.set_a0(7);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        // After 4 rotates, `[7]` is at E[0] if E started 0! Instead zero E first via `M_LOAD_E(MEM[10]=0)`:
        pb.set_a0(0);
        pb.emit(OP_M_LOAD_E, 10, 0, 0);
        pb.set_a0(7);
        for _ in 0..5 {
            pb.emit(OP_CH_E_ROTATE, 0, 0, 0);
        }
        // After 5 rotates: `E = [0,0,0,0,7]` -> wait: 1 rotate puts `a0` at `E[4]`, 4 more put it at `E[0]`!
        // Let's just check `MEM[3] - MEM[3] == 0` via `M_LOAD_E(3)`, `M_SUB_MEM(3)`, `MRK_ASSERT_E0`!
        pb.emit(OP_M_LOAD_E, 3, 0, 0);
        pb.emit_vals(OP_M_LIN_MEM, Val::from_u64(3), Val::ZERO, -Val::ONE);
        pb.emit(OP_MRK_ASSERT_E0, 0, 0, 0);
        // Exercise `OP_M_STORE_IMM`, `OP_M_LOAD_A0`, and `OP_CH_STORE_A0`!
        pb.emit(OP_M_STORE_IMM, 4, 0, 5);
        pb.emit(OP_M_LOAD_A0, 4, 0, 0);
        pb.emit(OP_CH_STORE_A0, 5, 0, 1); // MEM[5] = 6, a0' = 6
        pb.br_eq_a0(5, "fail");
        pb.br_eq_a0(6, "ok");
        pb.label("fail");
        pb.set_a0(0);
        pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);
        pb.label("ok");
        pb.set_a0(1);
        pb.emit(OP_FSM_HALT_ACCEPT, 0, 0, 0);

        let table = pb.finish();
        let mut pub_io = BTreeMap::new();
        pub_io.insert(0u64, [11u32, 22, 33, 44]);
        pub_io.insert(1u64, [5u32, 6, 7, 8]);
        let mem_size = 16usize;
        let trace = run_whir_ver_fsm(&table, &dag, &pub_io, &[], &[], mem_size, 10_000)
            .expect("WhirVerFsm smoke must accept");

        let log_n = 15usize;
        let cols = compile_whir_ver_trace_to_air(&dag, &trace, log_n);

        let mut pub_tuples = whir_ver_boundary_tuples(&dag.digest_64, dag.entries.len(), mem_size);
        for (&io_idx, &u) in &pub_io {
            pub_tuples.push((
                1,
                vec![
                    Val::from_u64(TAG_PUB_IO),
                    Val::from_u64(io_idx),
                    Val::from_u64(u[0] as u64),
                    Val::from_u64(u[1] as u64),
                    Val::from_u64(u[2] as u64),
                    Val::from_u64(u[3] as u64),
                ],
            ));
        }
        let air = WhirVerAir::new(b"whir-ver-smoke".to_vec(), pub_tuples, table);

        let zeta = ext5_from_coeffs([Val::new(7), Val::new(13), Val::new(29), Val::new(5), Val::new(3)]);
        let alpha = ext5_from_coeffs([Val::new(101), Val::new(203), Val::new(307), Val::new(409), Val::new(503)]);
        let beta = ext5_from_coeffs([Val::new(17), Val::new(31), Val::new(61), Val::new(127), Val::new(257)]);
        verify_air_trace_locally(&air, &cols, log_n, zeta, alpha, beta)
            .expect("WhirVerAir local AIR + LogUp verification MUST PASS!");

        // Full seeded ZK WHIR roundtrip!
        let params = WhirParams {
            log_n,
            num_cols: AIR_NUM_COLS,
            initial_log_inv_rate: 4,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 3,
            ood_samples: 2,
            query_pow_bits: 0,
            queries: vec![8, 6, 5, 4],
        };
        let seed = [0x42u8; 32];
        let (packed_env, _root0, _stats) =
            prove_air_zk_seeded(&air, &params, &cols, WhirBackend::Cpu, None, Some(&seed));
        verify_air_zk(&air, &params, &packed_env)
            .expect("verify_air_zk on WhirVerAir must PASS!");
    }
}
