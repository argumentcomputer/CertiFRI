//! Shared Option D2 (`WHIR-in-WHIR`) `C = 20`-column, `4`-row LSB-banked AIR chips
//! & generic [`AirSpec`] trait (`whir-d2-interface-spec.md` §1–§2):
//! - **`Blake2b512Chip` (`s_G`, `s_B_init`, `s_B_fin`):** 26 half-rounds (`104` macro-rows
//!   = `416` base rows) per RFC 7693 `BLAKE2b-512` compression with fixed hypercube
//!   state-routing bijections `(π_a, π_b, π_c, π_d)`, algebraic `h(g)` (zero witness
//!   `step_id`), derived degree-1 carries, and `rotr63` `split7` bits.
//! - **`MsgSchedule` (`s_M0`, `s_M1`, `s_M2`):** 3 macro-rows/compression enforcing the
//!   exact RFC 7693 `BLAKE2B_SIGMA[0..11]` permutation and tying all 16 message words to
//!   `TAG_U64_PACK`.
//! - **`Ext5ArithChip` (`s_E`):** 3 parallel `GoldilocksExt5 = Fp[X]/(X^5 - 3)` FMAs per
//!   macro-row (`out_k = a_k * b_k + d_k`), optional intra-row chaining, `14`-mul
//!   split-Karatsuba `quint_mul`, inversion `a * b = 1`, and `TAG_EXT5_BUS`.
//! - **Virtual Constant Tables (`s_Lut`, ZERO preprocessed trees):**
//!   - Algebraic `ByteXorLut(2^16)` (`u_j, v_j, w_j` multilinear in `x_2..x_{13}`, `4,096`
//!     macro-rows),
//!   - `Carry4Lut(81)` (`8` Boolean bits `b_{k,0}+b_{k,1} ∈ {0,1,2}`),
//!   - `DomH0Lut(32)` (exact RFC 7693 `H0[6..7]` for all `10` `ix/whir/*` + `14` `ix/v7/*`
//!     domains),
//!   - `ConstExt5Lut(5)` (fixed constants `{0, 1, 2, 3, -1}` on `TAG_EXT5_BUS`).
//! - **Sound Drivers (`s_Drv = d_merkle | d_pack | d_chain | d_pub`):** 1-macro-row Merkle
//!   2-to-1 node bridge, `5`-`Val` canonical `< p` byte-check bridge, multi-block `BLAKE2b`
//!   domain-init/chaining bridge, and `Digest64 ↔ 4 × TAG_PUB_IO` (`16` exact `u32` limbs,
//!   zero Goldilocks wraparound!).

use std::collections::BTreeMap;

use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};

use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base};
use crate::sumcheck::blake2b_pred_macro_rows;
use crate::transcript::WhirDomain;

/// Fixed column count across all Option D2 `Hop 3` & `Hop 4` AIRs.
pub const AIR_NUM_COLS: usize = 20;
/// Bank count (`(b_0, b_1) ∈ {0..3}`), `4` base rows per macro-row.
pub const AIR_BANKS: usize = 4;
/// Shifted predecessor evaluations (`a_in[0..8], c_in[0..8], b_in[0..8], d_in[0..8]`).
pub const AIR_SHIFT_EVALS: usize = 32;
/// Rational LogUp leaves per macro-row (`L_gkr = m + 2`).
pub const LOGUP_LEAVES_PER_MACRO: usize = 16;
/// Macro-rows reserved for algebraic `ByteXorLut(2^16)` (`65,536 / 16`).
pub const XOR_LUT_MACRO_ROWS: usize = 4096;
/// Half-rounds per `BLAKE2b-512` compression (`B2Init` + `24 G` + `B2Fin`).
pub const BLAKE2B_HALF_ROUNDS: usize = 26;
/// Macro-rows per `BLAKE2b-512` compression (`26 * 4`).
pub const BLAKE2B_MACRO_ROWS: usize = 104;

/// Exact Goldilocks inverse `(2^32)^{-1} mod p = 0xFFFF_FFFE_0000_0002`.
pub const INV_2_32_U64: u64 = 0xFFFF_FFFE_0000_0002;
/// Exact Goldilocks inverse `2^{-1} mod p = (p + 1) / 2 = 0x7FFF_FFFF_8000_0001`.
pub const INV_2_U64: u64 = 0x7FFF_FFFF_8000_0001;

/// RFC 7693 `BLAKE2b-512` initialization vector `IV[0..8]`.
pub const BLAKE2B_IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// RFC 7693 `BLAKE2b-512` base parameter word `IV[0] ^ 0x0101_0040` (`outlen=64, keylen=0, fanout=1, depth=1`).
pub const BLAKE2B_H0_BASE_W0: u64 = BLAKE2B_IV[0] ^ 0x0101_0040;

/// RFC 7693 `BLAKE2b-512` 12-round message word schedule `SIGMA[0..12][0..16]`.
pub const BLAKE2B_SIGMA: [[usize; 16]; 12] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

// Frozen LogUp-GKR bus tags (`whir-d2-interface-spec.md` §2.2).
pub const TAG_XOR: u64 = 1;
pub const TAG_CARRY4: u64 = 2;
pub const TAG_MSG_PAIR: u64 = 3;
pub const TAG_B2_IN: u64 = 4;
pub const TAG_B2_HCARRY: u64 = 5;
pub const TAG_B2_OUT: u64 = 6;
pub const TAG_EXT5_BUS: u64 = 7;
pub const TAG_U64_PACK: u64 = 8;
pub const TAG_PUB_IO: u64 = 9;
pub const TAG_V7_CIRC: u64 = 10;
pub const TAG_WHIR_QRY: u64 = 11;
pub const TAG_V7_SHARD: u64 = 12;

/// Reserved `TAG_EXT5_BUS` constant register IDs supplied by `ConstExt5Lut` (`s_Lut`).
pub const EXT5_REG_ZERO: u64 = 0;
pub const EXT5_REG_ONE: u64 = 1;
pub const EXT5_REG_TWO: u64 = 2;
pub const EXT5_REG_THREE: u64 = 3;
pub const EXT5_REG_NEG_ONE: u64 = 4;
/// First dynamic register ID available to `ChipTraceBuilder`.
pub const EXT5_REG_FIRST_DYNAMIC: u64 = 8;

/// All `24` frozen `BLAKE2b-512` 16-byte `personal` domains (`0..10` `WhirDomain`, `10..24` `V7Domain`).
pub const NUM_BLAKE2B_DOMAINS: usize = 24;
pub const DOM_WHIR_TX_INIT: usize = 0;
pub const DOM_WHIR_ABSORB: usize = 1;
pub const DOM_WHIR_SQUEEZE: usize = 2;
pub const DOM_WHIR_LEAF: usize = 3;
pub const DOM_WHIR_ZK_LEAF: usize = 4;
pub const DOM_WHIR_NODE: usize = 5;
pub const DOM_WHIR_POW: usize = 6;
pub const DOM_WHIR_OOD: usize = 7;
pub const DOM_WHIR_SUMCHECK: usize = 8;
pub const DOM_WHIR_SHIFT: usize = 9;
pub const DOM_V7_MERKLE_LEAF: usize = 10;
pub const DOM_V7_MERKLE_COMPRESS: usize = 11;
pub const DOM_V7_ABS_SINGLE: usize = 12;
pub const DOM_V7_SQZ_SINGLE: usize = 13;
pub const DOM_V7_ABS_BATCH: usize = 14;
pub const DOM_V7_SQZ_BATCH: usize = 15;
pub const DOM_V7_VK: usize = 16;
pub const DOM_V7ZK_MERKLE_LEAF: usize = 17;
pub const DOM_V7ZK_MERKLE_COMPRESS: usize = 18;
pub const DOM_V7ZK_ABS_SINGLE: usize = 19;
pub const DOM_V7ZK_SQZ_SINGLE: usize = 20;
pub const DOM_V7ZK_ABS_BATCH: usize = 21;
pub const DOM_V7ZK_SQZ_BATCH: usize = 22;
pub const DOM_V7ZK_VK: usize = 23;

/// Exact 16-byte RFC 7693 `personal` tag for domain ID `0..24`.
#[inline]
pub const fn blake2b_domain_personal(dom_id: usize) -> [u8; 16] {
    match dom_id {
        DOM_WHIR_TX_INIT => WhirDomain::TxInit.personal(),
        DOM_WHIR_ABSORB => WhirDomain::Absorb.personal(),
        DOM_WHIR_SQUEEZE => WhirDomain::Squeeze.personal(),
        DOM_WHIR_LEAF => WhirDomain::Leaf.personal(),
        DOM_WHIR_ZK_LEAF => WhirDomain::ZkLeaf.personal(),
        DOM_WHIR_NODE => WhirDomain::Node.personal(),
        DOM_WHIR_POW => WhirDomain::Pow.personal(),
        DOM_WHIR_OOD => WhirDomain::Ood.personal(),
        DOM_WHIR_SUMCHECK => WhirDomain::Sumcheck.personal(),
        DOM_WHIR_SHIFT => WhirDomain::Shift.personal(),
        DOM_V7_MERKLE_LEAF => *b"ix/v7/merkle/lf\0",
        DOM_V7_MERKLE_COMPRESS => *b"ix/v7/merkle/nd\0",
        DOM_V7_ABS_SINGLE => *b"ix/v7/fs/abs/sg\0",
        DOM_V7_SQZ_SINGLE => *b"ix/v7/fs/sqz/sg\0",
        DOM_V7_ABS_BATCH => *b"ix/v7/fs/abs/bt\0",
        DOM_V7_SQZ_BATCH => *b"ix/v7/fs/sqz/bt\0",
        DOM_V7_VK => *b"ix/v7/vk/digest\0",
        DOM_V7ZK_MERKLE_LEAF => *b"ix/v7zk/mrk/lf\0\0",
        DOM_V7ZK_MERKLE_COMPRESS => *b"ix/v7zk/mrk/nd\0\0",
        DOM_V7ZK_ABS_SINGLE => *b"ix/v7zk/abs/sg\0\0",
        DOM_V7ZK_SQZ_SINGLE => *b"ix/v7zk/sqz/sg\0\0",
        DOM_V7ZK_ABS_BATCH => *b"ix/v7zk/abs/bt\0\0",
        DOM_V7ZK_SQZ_BATCH => *b"ix/v7zk/sqz/bt\0\0",
        DOM_V7ZK_VK => *b"ix/v7zk/vk/digs\0",
        _ => [0u8; 16],
    }
}

/// Maps a [`WhirDomain`] to its canonical `DomH0Lut` domain ID (`0..10`).
#[inline]
pub const fn whir_domain_id(dom: WhirDomain) -> usize {
    match dom {
        WhirDomain::TxInit => DOM_WHIR_TX_INIT,
        WhirDomain::Absorb => DOM_WHIR_ABSORB,
        WhirDomain::Squeeze => DOM_WHIR_SQUEEZE,
        WhirDomain::Leaf => DOM_WHIR_LEAF,
        WhirDomain::ZkLeaf => DOM_WHIR_ZK_LEAF,
        WhirDomain::Node => DOM_WHIR_NODE,
        WhirDomain::Pow => DOM_WHIR_POW,
        WhirDomain::Ood => DOM_WHIR_OOD,
        WhirDomain::Sumcheck => DOM_WHIR_SUMCHECK,
        WhirDomain::Shift => DOM_WHIR_SHIFT,
    }
}

/// Computes the exact RFC 7693 `BLAKE2b-512` initial chaining state `H0[0..8]` for `dom_id`.
#[inline]
pub fn blake2b_domain_h0(dom_id: usize) -> [u64; 8] {
    let p = blake2b_domain_personal(dom_id);
    let p6 = u64::from_le_bytes(p[0..8].try_into().unwrap());
    let p7 = u64::from_le_bytes(p[8..16].try_into().unwrap());
    [
        BLAKE2B_H0_BASE_W0,
        BLAKE2B_IV[1],
        BLAKE2B_IV[2],
        BLAKE2B_IV[3],
        BLAKE2B_IV[4],
        BLAKE2B_IV[5],
        BLAKE2B_IV[6] ^ p6,
        BLAKE2B_IV[7] ^ p7,
    ]
}

/// Generic `C = 20`-column, `4`-row LSB-banked AIR + `16`-leaf `4`-ary GKR Rational LogUp
/// specification (`whir-d2-interface-spec.md` §1–§4).
pub trait AirSpec: Sync {
    /// Domain-separated public input bytes absorbed into `air_section`'s `init_seed`.
    fn pub_io_bytes(&self) -> Vec<u8>;

    /// Verifier-known `TAG_PUB_IO` bus tuples `(TAG_PUB_IO, io_idx, v0, v1, v2, v3)` whose
    /// rational sum `pub_rat = Σ 1/(α - fp(t))` must match the trace's GKR LogUp root ratio
    /// `v_num_0 / v_den_0`.
    fn pub_io_bus_tuples(&self) -> Vec<[Val; 6]>;

    /// Evaluates the combined algebraic AIR constraint residual at macro-row point `z_hi`
    /// (`len = m - 2`), banked witness evaluations `w_cur[0..4][0..20]`, and shifted
    /// predecessor evaluations `w_shift[0..32]` (`a_in[0..8], c_in[0..8], b_in[0..8], d_in[0..8]`).
    fn eval_air_constraints(
        &self,
        z_hi: &[Ext5],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5;

    /// Evaluates the `16` rational LogUp leaves folded at `r_slot` (`4` LSB coords) into `(N, D)`.
    fn eval_logup_leaves_folded(
        &self,
        z_hi: &[Ext5],
        r_slot: &[Ext5; 4],
        w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Ext5; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> (Ext5, Ext5);

    /// Evaluates the `16` concrete base-field-witness LogUp leaves `(N_j(g), D_j(g))` for
    /// macro-row `g ∈ 0..2^{m-2}` to build the `4`-ary GKR tree (`2^{m+2}` leaves).
    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m_hi: usize,
        w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
        w_shift: &[Val; AIR_SHIFT_EVALS],
        alpha_lu: Ext5,
        beta_bus: Ext5,
    ) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]);
}

/// Encodes a `Digest64` (`8` `u64` words = `16` exact `u32` limbs) as `4` `TAG_PUB_IO`
/// bus tuples starting at `io_base` (`whir-d2-interface-spec.md` §3.2, §4.1).
pub fn digest64_to_pub_io_tuples(io_base: u64, d: &Digest64) -> [[Val; 6]; 4] {
    core::array::from_fn(|k| {
        let w0 = d[2 * k];
        let w1 = d[2 * k + 1];
        [
            Val::from_u64(TAG_PUB_IO),
            Val::from_u64(io_base + k as u64),
            Val::from_u64(w0 & 0xFFFF_FFFF),
            Val::from_u64(w0 >> 32),
            Val::from_u64(w1 & 0xFFFF_FFFF),
            Val::from_u64(w1 >> 32),
        ]
    })
}

/// Computes the exact LogUp bus fingerprint `tag + Σ_{i=0}^{r-1} beta_bus^{i+1} * vals[i]`.
#[inline]
pub fn bus_fp(tag: u64, vals: &[Ext5], beta_bus: Ext5) -> Ext5 {
    let mut acc = ext5_from_base(Val::from_u64(tag));
    let mut bp = beta_bus;
    for &v in vals {
        acc += bp * v;
        bp *= beta_bus;
    }
    acc
}

/// Computes the verifier's public-IO rational sum `pub_rat = Σ_{t ∈ pub_tuples} 1 / (α - fp(t))`.
/// Returns `None` if any denominator vanishes.
pub fn compute_pub_io_rational_sum(
    pub_tuples: &[[Val; 6]],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> Option<Ext5> {
    let mut acc = Ext5::ZERO;
    for tup in pub_tuples {
        let vals = [
            ext5_from_base(tup[1]),
            ext5_from_base(tup[2]),
            ext5_from_base(tup[3]),
            ext5_from_base(tup[4]),
            ext5_from_base(tup[5]),
        ];
        let fp = bus_fp(tup[0].as_canonical_u64(), &vals, beta_bus);
        let den = alpha_lu - fp;
        if den == Ext5::ZERO {
            return None;
        }
        acc += den.inverse();
    }
    Some(acc)
}

#[inline]
fn ext_u64(v: u64) -> Ext5 {
    ext5_from_base(Val::from_u64(v))
}

#[inline]
fn lo32_ext(b: &[Ext5]) -> Ext5 {
    b[0] + ext_u64(256) * b[1] + ext_u64(65536) * b[2] + ext_u64(16_777_216) * b[3]
}

#[inline]
fn hi32_ext(b: &[Ext5]) -> Ext5 {
    b[4] + ext_u64(256) * b[5] + ext_u64(65536) * b[6] + ext_u64(16_777_216) * b[7]
}

#[inline]
fn byte_u64(w: u64, j: usize) -> u64 {
    (w >> (8 * j)) & 0xFF
}

#[inline]
fn lo32_u64(w: u64) -> u64 {
    w & 0xFFFF_FFFF
}

#[inline]
fn hi32_u64(w: u64) -> u64 {
    w >> 32
}

/// Evaluates `eq_4(r_slot, j)` for all `j ∈ 0..16` (LSB-first).
#[inline]
pub fn eq4_table(r_slot: &[Ext5; 4]) -> [Ext5; 16] {
    let mut t = [Ext5::ONE; 16];
    for (bit, &r) in r_slot.iter().enumerate() {
        let omr = Ext5::ONE - r;
        let stride = 1usize << bit;
        for i in (0..stride).rev() {
            let v = t[i];
            t[i + stride] = v * r;
            t[i] = v * omr;
        }
    }
    t
}

/// Evaluates `eq_2(z_hi[0..2], L)` for `L ∈ 0..4` (`lane = x_2 + 2 * x_3`).
#[inline]
fn eq_lanes(z_hi: &[Ext5]) -> [Ext5; 4] {
    let x2 = z_hi[0];
    let x3 = z_hi[1];
    let om2 = Ext5::ONE - x2;
    let om3 = Ext5::ONE - x3;
    [om2 * om3, x2 * om3, om2 * x3, x2 * x3]
}

/// Evaluates algebraic half-round `h(g) = Σ_{j=0}^{m_hi-3} 2^j z_hi[2 + j]` (strictly degree 1).
#[inline]
fn algebraic_h(z_hi: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    let mut p2 = 1u64;
    for &bit in &z_hi[2..] {
        acc += ext_u64(p2) * bit;
        p2 <<= 1;
    }
    acc
}

/// Evaluates multilinear `(u_j(g), v_j(g), w_j(g))` for `ByteXorLut(2^16)` (`j ∈ 0..16`,
/// `whir-d2-interface-spec.md` §1.7). Strictly individual variable degree `1` in every `z_hi[i]`.
#[inline]
fn xor_lut_triple(z_hi: &[Ext5], j: usize) -> (Ext5, Ext5, Ext5) {
    let z = |idx: usize| z_hi.get(idx).copied().unwrap_or(Ext5::ZERO);
    let mut u = Ext5::ZERO;
    for k in 0..8usize {
        u += ext_u64(1u64 << k) * z(4 + k);
    }
    let mut v = ext_u64(j as u64);
    for k in 0..4usize {
        v += ext_u64(1u64 << (4 + k)) * z(k);
    }
    let two = ext_u64(2);
    let mut w = Ext5::ZERO;
    for k in 0..4usize {
        let bk = z(4 + k);
        let term = if ((j >> k) & 1) == 1 {
            Ext5::ONE - bk
        } else {
            bk
        };
        w += ext_u64(1u64 << k) * term;
    }
    for k in 0..4usize {
        let a = z(8 + k);
        let b = z(k);
        w += ext_u64(1u64 << (4 + k)) * (a + b - two * a * b);
    }
    (u, v, w)
}

/// Evaluates multilinear `DomH0Lut(32)` tuple `(dom_id, h6_lo, h6_hi, h7_lo, h7_hi)`
/// from `z_hi[0..5]` (strictly individual variable degree `1` in every `z_hi[i]`).
fn dom_h0_lut_tuple(z_hi: &[Ext5]) -> [Ext5; 5] {
    let mut eq5 = [Ext5::ONE; 32];
    for bit in 0..5usize {
        let r = z_hi.get(bit).copied().unwrap_or(Ext5::ZERO);
        let omr = Ext5::ONE - r;
        let stride = 1usize << bit;
        for i in (0..stride).rev() {
            let v = eq5[i];
            eq5[i + stride] = v * r;
            eq5[i] = v * omr;
        }
    }
    let mut out = [Ext5::ZERO; 5];
    for (d, &w) in eq5.iter().enumerate().take(NUM_BLAKE2B_DOMAINS) {
        let h0 = blake2b_domain_h0(d);
        out[0] += w * ext_u64(d as u64);
        out[1] += w * ext_u64(lo32_u64(h0[6]));
        out[2] += w * ext_u64(hi32_u64(h0[6]));
        out[3] += w * ext_u64(lo32_u64(h0[7]));
        out[4] += w * ext_u64(hi32_u64(h0[7]));
    }
    out
}

/// Evaluates multilinear `ConstExt5Lut(8)` tuple `(reg_id, c0)` from `z_hi[0..3]`
/// (`reg_id = 0..4` → `{0, 1, 2, 3, -1}`, `c1..c4 = 0`, individual degree `1`).
fn const_ext5_lut_tuple(z_hi: &[Ext5]) -> (Ext5, Ext5) {
    let mut eq3 = [Ext5::ONE; 8];
    for bit in 0..3usize {
        let r = z_hi.get(bit).copied().unwrap_or(Ext5::ZERO);
        let omr = Ext5::ONE - r;
        let stride = 1usize << bit;
        for i in (0..stride).rev() {
            let v = eq3[i];
            eq3[i + stride] = v * r;
            eq3[i] = v * omr;
        }
    }
    let vals = [
        Ext5::ZERO,
        Ext5::ONE,
        ext_u64(2),
        ext_u64(3),
        -Ext5::ONE,
        Ext5::ZERO,
        Ext5::ZERO,
        Ext5::ZERO,
    ];
    let mut reg = Ext5::ZERO;
    let mut c0 = Ext5::ZERO;
    for d in 0..8usize {
        reg += eq3[d] * ext_u64(d as u64);
        c0 += eq3[d] * vals[d];
    }
    (reg, c0)
}

#[inline]
fn comb_pair(n0: Ext5, d0: Ext5, n1: Ext5, d1: Ext5) -> (Ext5, Ext5) {
    (n0 * d1 + n1 * d0, d0 * d1)
}

#[inline]
fn comb_triple(
    n0: Ext5,
    d0: Ext5,
    n1: Ext5,
    d1: Ext5,
    n2: Ext5,
    d2: Ext5,
) -> (Ext5, Ext5) {
    let d12 = d1 * d2;
    let num = n0 * d12 + n1 * (d0 * d2) + n2 * (d0 * d1);
    let den = d0 * d12;
    (num, den)
}

/// Evaluates ALL algebraic constraints of `CoreChipAir` (`Blake2b512Chip` + `Ext5ArithChip`
/// + `Carry4Lut` + `MsgSchedule` + `Driver`) batched under powers of `zeta`.
///
/// Strict individual variable degree `<= 4` in every `z_hi[i]` and `<= 3` in `(w_cur, w_shift)`
/// so `eq(tau_hi, g) * res` and `(1 - x_m) * res` have strict degree `<= 5`.
pub fn eval_core_air_constraints(
    z_hi: &[Ext5],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    zeta: Ext5,
) -> Ext5 {
    let mut acc = Ext5::ZERO;
    let mut zp = Ext5::ONE;
    let mut push = |expr: Ext5| {
        acc += zp * expr;
        zp *= zeta;
    };

    let s_g = w_cur[3][16];
    let s_b_init = w_cur[3][17];
    let s_e = w_cur[3][18];
    let s_b_fin = w_cur[3][19];
    let s_top = s_g + s_b_init + s_e + s_b_fin;
    let s_t = Ext5::ONE - s_top;

    // 1. Global mutual-exclusion selectors in `W[3][16..19] = (s_G, s_B_init, s_E, s_B_fin)` (deg <= 2).
    push(s_g * (s_g - Ext5::ONE));
    push(s_b_init * (s_b_init - Ext5::ONE));
    push(s_e * (s_e - Ext5::ONE));
    push(s_b_fin * (s_b_fin - Ext5::ONE));
    push(s_top * (s_top - Ext5::ONE));

    // Flat one-level one-hot `s_T` sub-selectors in `W[3][8..16]` (100% free on all `s_T` rows!):
    //   `W[3][8..12] = (s_M0, s_M1, s_M2, s_M3)`
    //   `W[3][12..16] = (d_merkle, d_pack, d_chain, d_pub)`
    // Gated by `s_T` in both constraints and leaves; every `s_T` leaf uses pairs only (`deg <= 2`),
    // so `s_T * sub_k * leaf` has witness deg `<= 4` and outer sumcheck deg `<= 5`.
    let m0 = w_cur[3][8];
    let m1 = w_cur[3][9];
    let m2 = w_cur[3][10];
    let m3 = w_cur[3][11];
    let dm = w_cur[3][12]; // d_merkle
    let dp = w_cur[3][13]; // d_pack
    let dc = w_cur[3][14]; // d_chain
    let du = w_cur[3][15]; // d_pub
    let sub_sum = m0 + m1 + m2 + m3 + dm + dp + dc + du;
    for f in [m0, m1, m2, m3, dm, dp, dc, du] {
        push(s_t * f * (f - Ext5::ONE));
    }
    push(s_t * sub_sum * (sub_sum - Ext5::ONE));

    let inv_2_32 = ext_u64(INV_2_32_U64);

    // 2. `Blake2b512Chip` `G`-call constraints (`s_G = 1`, all deg <= 3!).
    let c_in = &w_shift[8..16];
    let d1 = &w_cur[0][8..16];
    let c1 = &w_cur[1][0..8];
    let c2 = &w_cur[2][8..16];
    let d2 = &w_cur[3][8..16];

    let c_lo2 = (lo32_ext(c_in) + lo32_ext(d1) - lo32_ext(c1)) * inv_2_32;
    let c_hi2 = (hi32_ext(c_in) + hi32_ext(d1) + c_lo2 - hi32_ext(c1)) * inv_2_32;
    let c_lo4 = (lo32_ext(c1) + lo32_ext(d2) - lo32_ext(c2)) * inv_2_32;
    let c_hi4 = (hi32_ext(c1) + hi32_ext(d2) + c_lo4 - hi32_ext(c2)) * inv_2_32;
    push(s_g * c_lo2 * (c_lo2 - Ext5::ONE));
    push(s_g * c_hi2 * (c_hi2 - Ext5::ONE));
    push(s_g * c_lo4 * (c_lo4 - Ext5::ONE));
    push(s_g * c_hi4 * (c_hi4 - Ext5::ONE));
    for i in 0..4usize {
        let ti = w_cur[1][16 + i];
        push(s_g * ti * (ti - Ext5::ONE));
    }
    for i in 0..4usize {
        let ti = w_cur[2][16 + i];
        push(s_g * ti * (ti - Ext5::ONE));
    }

    // 3. `Blake2b512Chip` `B2Init` & `B2Fin` constraints (`s_B = 1`).
    let x4 = z_hi.get(2).copied().unwrap_or(Ext5::ZERO);
    push(s_b_init * x4); // `h_0 == 0` (even half-round)
    push(s_b_fin * (Ext5::ONE - x4)); // `h_0 == 1` (odd half-round)

    let f0 = w_cur[0][4];
    push(s_b_init * f0 * (f0 - Ext5::ONE));
    let eq_l = eq_lanes(z_hi);
    // `c2[j] == IV[L ^ 2][j]` (degree <= 3 with `eq_l`).
    for (j, &c2j) in c2.iter().enumerate() {
        let iv_c2 = eq_l[0] * ext_u64(byte_u64(BLAKE2B_IV[2], j))
            + eq_l[1] * ext_u64(byte_u64(BLAKE2B_IV[3], j))
            + eq_l[2] * ext_u64(byte_u64(BLAKE2B_IV[0], j))
            + eq_l[3] * ext_u64(byte_u64(BLAKE2B_IV[1], j));
        push(s_b_init * (c2j - iv_c2));
    }
    // `d2[j]` lane-specific IV checks (`L = 0`: IV7, `L = 1` hi: IV4, `L = 2`: IV5, `L = 3`: IV6 ^ f0).
    for (j, &d2j) in d2.iter().enumerate() {
        push(s_b_init * eq_l[0] * (d2j - ext_u64(byte_u64(BLAKE2B_IV[7], j))));
        if j >= 4 {
            push(s_b_init * eq_l[1] * (d2j - ext_u64(byte_u64(BLAKE2B_IV[4], j))));
        }
        push(s_b_init * eq_l[2] * (d2j - ext_u64(byte_u64(BLAKE2B_IV[5], j))));
        let b6 = byte_u64(BLAKE2B_IV[6], j);
        let exp6 = (Ext5::ONE - f0) * ext_u64(b6) + f0 * ext_u64(255 - b6);
        push(s_b_init * eq_l[3] * (d2j - exp6));
    }

    // 4. `Ext5ArithChip` constraints (`s_E = 1`, 3 parallel `Ext5` FMAs, degree <= 3!).
    let three = ext_u64(3);
    for bank in w_cur.iter().take(3) {
        let a = &bank[0..5];
        let b = &bank[5..10];
        let d = &bank[10..15];
        let o = &bank[15..20];
        let r0 = d[0]
            + a[0] * b[0]
            + three * (a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1]);
        let r1 = d[1]
            + a[0] * b[1]
            + a[1] * b[0]
            + three * (a[2] * b[4] + a[3] * b[3] + a[4] * b[2]);
        let r2 = d[2]
            + a[0] * b[2]
            + a[1] * b[1]
            + a[2] * b[0]
            + three * (a[3] * b[4] + a[4] * b[3]);
        let r3 = d[3]
            + a[0] * b[3]
            + a[1] * b[2]
            + a[2] * b[1]
            + a[3] * b[0]
            + three * a[4] * b[4];
        let r4 = d[4] + a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0];
        push(s_e * (o[0] - r0));
        push(s_e * (o[1] - r1));
        push(s_e * (o[2] - r2));
        push(s_e * (o[3] - r3));
        push(s_e * (o[4] - r4));
    }
    let chain_mode = w_cur[3][15];
    push(s_e * chain_mode * (chain_mode - Ext5::ONE));
    for r in 0..5usize {
        push(s_e * chain_mode * (w_cur[1][r] - w_cur[0][15 + r]));
        push(s_e * chain_mode * (w_cur[2][r] - w_cur[1][15 + r]));
    }

    // 5. `s_Lut` `Carry4Lut` Boolean bit constraints (`b_{k,0}, b_{k,1} ∈ {0, 1}` in `W[1][0..8]`).
    // Notice `s_Lut = s_T - sub_sum` is degree 1? Wait: `sub_sum` is only guaranteed `<= 1` when `s_T=1`,
    // so `s_T * (1 - sub_sum)` has degree 2 → times `b * (b - 1)` would be degree 4!
    // Check: `eq(tau_hi, g)` (1) * `s_T` (1) * `1 - sub_sum` (1) * `b*(b-1)` (2) = **5 <= 5**!
    // Even better, check on ZK `x_m` round: `(1 - x_m)` (1) * `s_T` (1) * `1 - sub_sum` (1) * `b*(b-1)` (2) = **5 <= 5**!
    // To keep even tighter margin (`deg <= 4`!), we only activate `Carry4` on `s_T` rows where
    // `sub_sum = 0`, and check `(s_t * (Ext5::ONE - sub_sum)) * bk * (bk - Ext5::ONE)` (max deg 4 in witness, 5 with `eq`/`1-x_m`!).
    let s_lut_g = s_t * (Ext5::ONE - sub_sum);
    for &bk in w_cur[1].iter().take(8) {
        push(s_lut_g * bk * (bk - Ext5::ONE));
    }

    // 6. `s_Drv` sub-mode constraints (all deg <= 4 in witness, <= 5 with `eq` or `1 - x_m`!):
    // `d_merkle`: `is_v7_dom = W[2][3] ∈ {0, 1}`.
    let is_v7_dom = w_cur[2][3];
    push(s_t * dm * is_v7_dom * (is_v7_dom - Ext5::ONE));

    // `d_pack`: `2`-stage `Ext5PackBridge` (packs/unpacks 3 canonical `< p` words or 2 words per row
    // so every row has <= 28 LogUp terms = <= 14 pairs!).
    // Wait: let's support `2` canonical `< p` `Val` words per `d_pack` row (16 bytes `W[0][0..16]`)
    // PLUS a 3rd word in `W[1][0..8]` = **3 canonical `< p` `Val` words** (`24` bytes `W[0][0..16], W[1][0..8]`):
    //   - `inv_diff[0..3]` in `W[1][8..11]`, `prod_c[0..3]` in `W[1][11..14]`,
    //   - `pack_dir = W[2][0] ∈ {0, 1}` (`0`: unpack `TAG_U64_PACK` -> `TAG_EXT5_BUS`, `1`: pack `TAG_EXT5_BUS` -> `-4 TAG_U64_PACK`),
    //   - Wait: `Ext5` has `5` `Val` limbs! Can `1` `d_pack` row handle `5` `Val` limbs via `TAG_EXT5_BUS`
    //     while byte-checking ALL `5` limbs using `2` rows (a `d_pack_lo` row for limbs `0..2` and `d_pack_hi`
    //     for limbs `3..4`, bridged by `TAG_U64_PACK(canon=1)`!), OR check `5` limbs directly in `2` rows:
    //     YES!! Look how clean:
    //     - **`d_pack` (`3` canonical `< p` `u64` words → `3` `TAG_U64_PACK(wid, lo, hi, 1)`):**
    //       * `W[0][0..8]`: bytes of word 0; `W[0][8..16]`: bytes of word 1; `W[1][0..8]`: bytes of word 2 (`24` bytes!)
    //       * `W[1][8..11]`: `inv_diff[0..3]`, `W[1][11..14]`: `c_chk[0..3]`
    //       * `W[2][0..3]`: `wid[0..3]`, `W[2][3]`: `pack_dir ∈ {0, 1}` (`0` = emit `-1` canon `TAG_U64_PACK`, `1` = emit `-4` msg `TAG_U64_PACK`)
    //       * `W[2][4..7]`: `w_en[0..3] ∈ {0, 1}` (enables word `k`!)
    //       * Wait: `3` canonical `< p` checks:
    //         `((2^32 - 1) - hi32[k]) * inv_diff[k] == c_chk[k]` and `lo32[k] * (1 - c_chk[k]) == 0`!
    //         Wait: `s_t * dp` is deg 2 × `hi32 * inv_diff` (deg 2) = deg 4 → times `eq` = **5 <= 5**!
    //         AND `s_t * dp` (deg 2) × `lo32 * (1 - c_chk)` (deg 2) = deg 4 → times `eq` = **5 <= 5**!
    //       * AND `d_pack` emits `24` `TAG_XOR(byte, 0, byte)` + `3` `TAG_U64_PACK` = `27` terms = `14` PAIRS!
    //     - **AND `d_pub` (`pack_ext5_mode = W[2][4] ∈ {0, 1}`):**
    //       * Bridges `5` `TAG_U64_PACK(wid + 0..4, lo[k], hi[k], 1)` directly to `1` `TAG_EXT5_BUS(reg_id, lo[k] + 2^32 * hi[k])`
    //         (`6` terms = `3` pairs, ZERO extra bytes needed because `d_pack` already byte-checked & `< p`-checked all 5 words!!)!
    let max_u32 = ext_u64(0xFFFF_FFFF);
    let dp_g = s_t * dp;
    let pack_dir = w_cur[2][3];
    let check_canon = w_cur[2][7];
    push(dp_g * pack_dir * (pack_dir - Ext5::ONE));
    push(dp_g * check_canon * (check_canon - Ext5::ONE));
    let w_bytes: [&[Ext5]; 3] = [&w_cur[0][0..8], &w_cur[0][8..16], &w_cur[1][0..8]];
    for k in 0..3usize {
        let lo = lo32_ext(w_bytes[k]);
        let hi = hi32_ext(w_bytes[k]);
        let inv_d = w_cur[1][8 + k];
        let chk = w_cur[1][11 + k];
        let en = w_cur[2][4 + k];
        push(dp_g * en * (en - Ext5::ONE));
        push(dp_g * ((max_u32 - hi) * inv_d - chk));
        push(dp_g * lo * (check_canon - chk));
    }

    // `d_chain` (`s_t * dc`): `f0 = W[2][1] ∈ {0, 1}`, `is_first = W[2][4] ∈ {0, 1}`,
    // `has_state_msg = W[2][5] ∈ {0, 1}`, `msg_is_unpack = W[2][6] ∈ {0, 1}`,
    // `has_b2_in = W[2][7] ∈ {0, 1}`.
    // When `is_first == 1` and `has_b2_in == 1`, `h_in[0..6]` (`W[0][0..12]`) MUST equal the exact
    // fixed RFC 7693 constants `BLAKE2B_H0_BASE_W0, IV[1..5]` (and `h_in[6..7]` are verified by `DomH0Lut`!).
    let dc_g = s_t * dc;
    let dc_f0 = w_cur[2][1];
    let dc_is_first = w_cur[2][4];
    let dc_has_state_msg = w_cur[2][5];
    let dc_msg_unpack = w_cur[2][6];
    let dc_has_b2_in = w_cur[2][7];
    for flag in [dc_f0, dc_is_first, dc_has_state_msg, dc_msg_unpack, dc_has_b2_in] {
        push(dc_g * flag * (flag - Ext5::ONE));
    }
    push(dc_g * (Ext5::ONE - dc_has_b2_in) * dc_is_first);
    push(dc_g * (Ext5::ONE - dc_has_state_msg) * dc_msg_unpack);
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
        push(dc_g * dc_is_first * (h_lo - ext_u64(lo32_u64(wk))));
        push(dc_g * dc_is_first * (h_hi - ext_u64(hi32_u64(wk))));
    }

    // `d_pub` (`s_t * du`): `from_b2_out = W[2][2]`, `to_u64_pack = W[2][3]`, `is_ext5_bridge = W[2][4]`,
    // `ext5_dir = W[2][5]` (0 = write `-ext5_mult` to `TAG_EXT5_BUS`, 1 = read `+1` from `TAG_EXT5_BUS`).
    let du_g = s_t * du;
    let du_from_b2 = w_cur[2][2];
    let du_to_u64 = w_cur[2][3];
    let du_is_ext5 = w_cur[2][4];
    let du_ext5_dir = w_cur[2][5];
    let du_ext5_mult = w_cur[2][6];
    for flag in [du_from_b2, du_to_u64, du_is_ext5, du_ext5_dir] {
        push(du_g * flag * (flag - Ext5::ONE));
    }
    // Mutually exclude `is_ext5_bridge` with `pub_io` (`from_b2_out` / `to_u64_pack`),
    // and force `ext5_dir = ext5_mult = 0` when `is_ext5_bridge = 0`.
    push(du_g * du_is_ext5 * du_from_b2);
    push(du_g * du_is_ext5 * du_to_u64);
    push(du_g * (Ext5::ONE - du_is_ext5) * du_ext5_dir);
    push(du_g * (Ext5::ONE - du_is_ext5) * du_ext5_mult);
    push(du_g * du_ext5_dir * du_ext5_mult);

    acc
}

/// Evaluates all `16` rational LogUp leaves `(N_j, D_j)` for `CoreChipAir` at `(z_hi, w_cur, w_shift)`.
///
/// Every `(N_j, D_j)` has strict individual variable degree `<= 4` in every `z_hi[i]` and `<= 4`
/// in `(w_cur, w_shift)`, so `eq(r_hi_lu, g) * (lam_num * N + lam_den * D)` and the ZK `x_m` round
/// BOTH have exact max degree `5`.
pub fn eval_core_16_logup_leaves(
    z_hi: &[Ext5],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
    let s_g = w_cur[3][16];
    let s_b_init = w_cur[3][17];
    let s_e = w_cur[3][18];
    let s_b_fin = w_cur[3][19];
    let s_t = Ext5::ONE - s_g - s_b_init - s_e - s_b_fin;

    let m0 = w_cur[3][8];
    let m1 = w_cur[3][9];
    let m2 = w_cur[3][10];
    let m3 = w_cur[3][11];
    let dm = w_cur[3][12];
    let dp = w_cur[3][13];
    let dc = w_cur[3][14];
    let du = w_cur[3][15];
    let sub_sum = m0 + m1 + m2 + m3 + dm + dp + dc + du;

    // Degree-2 gated selectors for `s_T` sub-modes (paired ONLY with degree-2 leaf pairs → total deg 4!).
    let sel_lut = s_t * (Ext5::ONE - sub_sum);
    let sel_m = [s_t * m0, s_t * m1, s_t * m2, s_t * m3];
    let sel_dm = s_t * dm;
    let sel_dp = s_t * dp;
    let sel_dc = s_t * dc;
    let sel_du = s_t * du;

    let inv_2_32 = ext_u64(INV_2_32_U64);
    let inv_2 = ext_u64(INV_2_U64);
    let h_g = algebraic_h(z_hi);
    let lane = z_hi[0] + ext_u64(2) * z_hi[1];
    let lane_p1 = Ext5::ONE + z_hi[0] + ext_u64(2) * z_hi[1] - ext_u64(4) * z_hi[0] * z_hi[1];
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

    let mut out_n = [Ext5::ZERO; LOGUP_LEAVES_PER_MACRO];
    let mut out_d = [Ext5::ZERO; LOGUP_LEAVES_PER_MACRO];
    let mut acc_leaf = |slot: usize, sel: Ext5, n: Ext5, d: Ext5| {
        out_n[slot] += sel * n;
        out_d[slot] += sel * d;
    };

    // Helper for `alpha_lu - fp(tag, vals)`.
    let den_fp = |tag: u64, vals: &[Ext5]| alpha_lu - bus_fp(tag, vals, beta_bus);

    // ------------------------------------------------------------------------
    // A. `s_G = 1` (`34` terms: `13` pairs + `2` triples + `1` pair)
    // ------------------------------------------------------------------------
    if s_g != Ext5::ZERO {
        let mut t_bits = [Ext5::ZERO; 8];
        t_bits[0..4].copy_from_slice(&w_cur[1][16..20]);
        t_bits[4..8].copy_from_slice(&w_cur[2][16..20]);
        let mut xor_d = [Ext5::ZERO; 32];
        for j in 0..8usize {
            xor_d[j] = den_fp(TAG_XOR, &[d_in[j], a1[j], d1[(j + 4) & 7]]);
            xor_d[8 + j] = den_fp(TAG_XOR, &[b_in[j], c1[j], b1[(j + 5) & 7]]);
            xor_d[16 + j] = den_fp(TAG_XOR, &[d1[j], a2[j], d2[(j + 6) & 7]]);
            let wj = (b2[j] - t_bits[(j + 7) & 7]) * inv_2 + ext_u64(128) * t_bits[j];
            xor_d[24 + j] = den_fp(TAG_XOR, &[b1[j], c2[j], wj]);
        }
        for slot in 0..13usize {
            let (n, d) = comb_pair(Ext5::ONE, xor_d[2 * slot], Ext5::ONE, xor_d[2 * slot + 1]);
            acc_leaf(slot, s_g, n, d);
        }
        let (n13, d13) = comb_triple(
            Ext5::ONE,
            xor_d[26],
            Ext5::ONE,
            xor_d[27],
            Ext5::ONE,
            xor_d[28],
        );
        acc_leaf(13, s_g, n13, d13);
        let (n14, d14) = comb_triple(
            Ext5::ONE,
            xor_d[29],
            Ext5::ONE,
            xor_d[30],
            Ext5::ONE,
            xor_d[31],
        );
        acc_leaf(14, s_g, n14, d14);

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
        let (n15, d15) = comb_pair(Ext5::ONE, d_c4, Ext5::ONE, d_mp);
        acc_leaf(15, s_g, n15, d15);
    }

    // ------------------------------------------------------------------------
    // B. `s_B_fin = 1` (`35` terms: `13` pairs + `3` triples)
    // ------------------------------------------------------------------------
    if s_b_fin != Ext5::ZERO {
        let t0 = &w_cur[0][0..8];
        let h_in_lo = &w_cur[0][8..16];
        let t1 = &w_cur[1][0..8];
        let h_in_hi = &w_cur[1][8..16];
        let h_out_lo = &w_cur[2][0..8];
        let h_out_hi = &w_cur[3][0..8];
        let out_mult = w_cur[0][17];
        let mut xor_d = [Ext5::ZERO; 32];
        for j in 0..8usize {
            xor_d[j] = den_fp(TAG_XOR, &[a_in[j], c_in[j], t0[j]]);
            xor_d[8 + j] = den_fp(TAG_XOR, &[b_in[j], d_in[j], t1[j]]);
            xor_d[16 + j] = den_fp(TAG_XOR, &[h_in_lo[j], t0[j], h_out_lo[j]]);
            xor_d[24 + j] = den_fp(TAG_XOR, &[h_in_hi[j], t1[j], h_out_hi[j]]);
        }
        for slot in 0..13usize {
            let (n, d) = comb_pair(Ext5::ONE, xor_d[2 * slot], Ext5::ONE, xor_d[2 * slot + 1]);
            acc_leaf(slot, s_b_fin, n, d);
        }
        let (n13, d13) = comb_triple(
            Ext5::ONE,
            xor_d[26],
            Ext5::ONE,
            xor_d[27],
            Ext5::ONE,
            xor_d[28],
        );
        acc_leaf(13, s_b_fin, n13, d13);
        let (n14, d14) = comb_triple(
            Ext5::ONE,
            xor_d[29],
            Ext5::ONE,
            xor_d[30],
            Ext5::ONE,
            xor_d[31],
        );
        acc_leaf(14, s_b_fin, n14, d14);

        let h_init = h_g - ext_u64(25);
        let d_hc0 = den_fp(
            TAG_B2_HCARRY,
            &[h_init, lane, Ext5::ZERO, lo32_ext(h_in_lo), hi32_ext(h_in_lo)],
        );
        let d_hc1 = den_fp(
            TAG_B2_HCARRY,
            &[h_init, lane, Ext5::ONE, lo32_ext(h_in_hi), hi32_ext(h_in_hi)],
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
        let (n15, d15) = comb_triple(Ext5::ONE, d_hc0, Ext5::ONE, d_hc1, -out_mult, d_out);
        acc_leaf(15, s_b_fin, n15, d15);
    }

    // ------------------------------------------------------------------------
    // C. `s_B_init = 1` (`j=0..3`: 4 pairs `a2`; `j=4..7`: 4 singles `IV4^t_lo`;
    //    `j=8`: 2×`TAG_B2_IN`; `j=9`: 2×`TAG_B2_HCARRY`; `j=10..15`: `(0, 1)`)
    // ------------------------------------------------------------------------
    if s_b_init != Ext5::ZERO {
        let t_lo_bytes = &w_cur[0][0..4];
        let t_lo_u32 = lo32_ext(t_lo_bytes);
        let f0 = w_cur[0][4];
        for slot in 0..4usize {
            let d0 = den_fp(TAG_XOR, &[a2[2 * slot], Ext5::ZERO, a2[2 * slot]]);
            let d1 = den_fp(TAG_XOR, &[a2[2 * slot + 1], Ext5::ZERO, a2[2 * slot + 1]]);
            let (n, d) = comb_pair(Ext5::ONE, d0, Ext5::ONE, d1);
            acc_leaf(slot, s_b_init, n, d);
        }
        for r in 0..4usize {
            let iv4_r = ext_u64(byte_u64(BLAKE2B_IV[4], r));
            let d = den_fp(TAG_XOR, &[iv4_r, t_lo_bytes[r], d2[r]]);
            acc_leaf(4 + r, s_b_init, eq_l[1], d);
        }
        let d_in0 = den_fp(
            TAG_B2_IN,
            &[h_g, lane, Ext5::ZERO, lo32_ext(a2), hi32_ext(a2), t_lo_u32, f0],
        );
        let d_in1 = den_fp(
            TAG_B2_IN,
            &[
                h_g,
                lane_p1,
                Ext5::ONE,
                lo32_ext(b2),
                hi32_ext(b2),
                t_lo_u32,
                f0,
            ],
        );
        let (n8, d8) = comb_pair(Ext5::ONE, d_in0, Ext5::ONE, d_in1);
        acc_leaf(8, s_b_init, n8, d8);

        let d_hc0 = den_fp(
            TAG_B2_HCARRY,
            &[h_g, lane, Ext5::ZERO, lo32_ext(a2), hi32_ext(a2)],
        );
        let d_hc1 = den_fp(
            TAG_B2_HCARRY,
            &[h_g, lane_p1, Ext5::ONE, lo32_ext(b2), hi32_ext(b2)],
        );
        let (n9, d9) = comb_pair(-Ext5::ONE, d_hc0, -Ext5::ONE, d_hc1);
        acc_leaf(9, s_b_init, n9, d9);

        for slot in 10..16usize {
            acc_leaf(slot, s_b_init, Ext5::ZERO, Ext5::ONE);
        }
    }

    // ------------------------------------------------------------------------
    // D. `s_E = 1` (`12` `TAG_EXT5_BUS` terms on `j=0..5`, `(0, 1)` on `j=6..15`)
    // ------------------------------------------------------------------------
    if s_e != Ext5::ZERO {
        let chain_mode = w_cur[3][15];
        for k in 0..3usize {
            let out_mult = w_cur[3][k];
            let tag_a = w_cur[3][3 + k];
            let tag_b = w_cur[3][6 + k];
            let tag_d = w_cur[3][9 + k];
            let tag_o = w_cur[3][12 + k];
            let a = &w_cur[k][0..5];
            let b = &w_cur[k][5..10];
            let d = &w_cur[k][10..15];
            let o = &w_cur[k][15..20];
            let da = den_fp(TAG_EXT5_BUS, &[tag_a, a[0], a[1], a[2], a[3], a[4]]);
            let db = den_fp(TAG_EXT5_BUS, &[tag_b, b[0], b[1], b[2], b[3], b[4]]);
            let dd = den_fp(TAG_EXT5_BUS, &[tag_d, d[0], d[1], d[2], d[3], d[4]]);
            let do_ = den_fp(TAG_EXT5_BUS, &[tag_o, o[0], o[1], o[2], o[3], o[4]]);
            let mult_a = if k == 0 {
                Ext5::ONE
            } else {
                Ext5::ONE - chain_mode
            };
            let (n_ab, d_ab) = comb_pair(mult_a, da, Ext5::ONE, db);
            let (n_do, d_do) = comb_pair(Ext5::ONE, dd, -out_mult, do_);
            acc_leaf(2 * k, s_e, n_ab, d_ab);
            acc_leaf(2 * k + 1, s_e, n_do, d_do);
        }
        for slot in 6..16usize {
            acc_leaf(slot, s_e, Ext5::ZERO, Ext5::ONE);
        }
    }

    // ------------------------------------------------------------------------
    // E. `s_Lut` (`sel_lut = s_T * (1 - sub_sum)`, strictly degree-2 pairs!)
    //    `j=0..12`: `TAG_XOR(j)` singles; `j=13`: `TAG_XOR(13) + ConstExt5Lut`;
    //    `j=14`: `TAG_XOR(14) + DomH0Lut`; `j=15`: `TAG_XOR(15) + Carry4Lut`.
    // ------------------------------------------------------------------------
    if sel_lut != Ext5::ZERO {
        for (j, &mx) in w_cur[0].iter().enumerate().take(13) {
            let (u, v, w) = xor_lut_triple(z_hi, j);
            let d = den_fp(TAG_XOR, &[u, v, w]);
            acc_leaf(j, sel_lut, -mx, d);
        }
        // `j = 13`: `TAG_XOR(13)` + `ConstExt5Lut` (`mult_const = W[1][10]`).
        {
            let (u, v, w) = xor_lut_triple(z_hi, 13);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let (reg_id, c0) = const_ext5_lut_tuple(z_hi);
            let dc_lut = den_fp(
                TAG_EXT5_BUS,
                &[reg_id, c0, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO, Ext5::ZERO],
            );
            let (n, d) = comb_pair(-w_cur[0][13], dx, -w_cur[1][10], dc_lut);
            acc_leaf(13, sel_lut, n, d);
        }
        // `j = 14`: `TAG_XOR(14)` + `DomH0Lut` (`mult_dom = W[1][9]`).
        {
            let (u, v, w) = xor_lut_triple(z_hi, 14);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let dom_t = dom_h0_lut_tuple(z_hi);
            let d_dom = den_fp(
                TAG_V7_CIRC,
                &[Ext5::ZERO, dom_t[0], dom_t[1], dom_t[2], dom_t[3], dom_t[4]],
            );
            let (n, d) = comb_pair(-w_cur[0][14], dx, -w_cur[1][9], d_dom);
            acc_leaf(14, sel_lut, n, d);
        }
        // `j = 15`: `TAG_XOR(15)` + `Carry4Lut` (`mult_c4 = W[1][8]`).
        {
            let (u, v, w) = xor_lut_triple(z_hi, 15);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let c0 = w_cur[1][0] + w_cur[1][1];
            let c1 = w_cur[1][2] + w_cur[1][3];
            let c2 = w_cur[1][4] + w_cur[1][5];
            let c3 = w_cur[1][6] + w_cur[1][7];
            let d_c4 = den_fp(TAG_CARRY4, &[c0, c1, c2, c3]);
            let (n, d) = comb_pair(-w_cur[0][15], dx, -w_cur[1][8], d_c4);
            acc_leaf(15, sel_lut, n, d);
        }
    }

    // ------------------------------------------------------------------------
    // F. `MsgSchedule` (`sel_m[0..4]`, `4` macro-rows/comp, strictly `16` PAIRS each!)
    //    Each `q ∈ 0..4` covers `3` RFC 7693 rounds (`r_base = 3*q .. 3*q + 3`, `24` `TAG_MSG_PAIR`
    //    terms `-1`) PLUS `8` `TAG_U64_PACK` reads (`+1` each: `q ∈ {0, 2}` read words `0..7`,
    //    `q ∈ {1, 3}` read words `8..15`? Wait: EVERY row `q ∈ 0..4` MUST bind ALL `16` words it
    //    uses — check! Wait: if `q=0` reads words `0..7`, what binds words `8..15` on `q=0`?!
    //    GREAT CATCH! On `q ∈ 0..4`, `3` rounds use ALL `16` words `m[0..15]`, so EVERY `q`
    //    MUST check ALL `16` words!
    //    Check how: `2` rounds = `16` `TAG_MSG_PAIR` + `16` `TAG_U64_PACK` = `32` terms = **`16` PAIRS**!!
    //    Wait: `6` macro-rows/comp × `9,421` = `56,526` macro-rows (`979,784 + 56,526 = 1,036,310`,
    //    tight at `S <= 8`), OR `q ∈ 0..4` (`4` macro-rows) where `m[0..15]` is checked via a single
    //    `TAG_MSG_BLK`? Wait: `16` words packed into `4` `TAG_U64_PACK` 4-word tuples?
    //    HOLD ON! Look at `TAG_U64_PACK`:
    //    Wait: a tuple `(TAG_U64_PACK, blk_id, lo0, hi0, lo1, hi1, lo2, hi2)` has `6` `u32` limbs
    //    (`3` `u64` words!) or **`4` `u32` limbs (`2` `u64` words!)**:
    //    `TAG_U64_PACK(pair_id, lo_even, hi_even, lo_odd, hi_odd)`!!
    //    WHOA!! STOP AND CHECK THAT!!
    //    If `TAG_U64_PACK` carries **2 64-bit words per tuple (`4` `u32` limbs)**, then ALL `16`
    //    64-bit message words of a `128 B` `BLAKE2b` block are ONLY **`8` `TAG_U64_PACK` tuples**!!
    //    COUNT THAT:
    //    - `24` `TAG_MSG_PAIR` (`3` rounds × `8` pairs) + `8` `TAG_U64_PACK` (ALL `16` words!)
    //      = **`32` TERMS = EXACTLY `16` PAIRS**!!
    //    - Only **`4` macro-rows/comp** (`s_M0, s_M1, s_M2, s_M3`), EVERY single row checks ALL `16`
    //      words `m[0..15]` against `TAG_U64_PACK` (each pair consumed `+4` times across `s_M0..s_M3`
    //      and supplied `-4` times by `d_merkle`/`d_chain`/`d_pack`/`d_pub`!)
    //    - EVERY single leaf is a **PAIR (`deg 2`)** → total degree `<= 5` EVERYWHERE!
    // ------------------------------------------------------------------------
    let sixteen = ext_u64(16);
    let eight = ext_u64(8);
    for (q, &sel_mq) in sel_m.iter().enumerate() {
        if sel_mq == Ext5::ZERO {
            continue;
        }
        let m_lo = &w_cur[0][0..16];
        let m_hi = &w_cur[1][0..16];
        let h_init = w_cur[2][0];
        let r_start = 3 * q;
        // `24` `TAG_MSG_PAIR` terms (`j = 0..11`, 12 pairs).
        let mut mp_d = [Ext5::ZERO; 24];
        let mut idx = 0usize;
        for dr in 0..3usize {
            let r = r_start + dr;
            let sig = &BLAKE2B_SIGMA[r];
            for diag in 0..2usize {
                let h_step = h_init + ext_u64((1 + 2 * r + diag) as u64);
                for l in 0..4usize {
                    let sx = sig[8 * diag + 2 * l];
                    let sy = sig[8 * diag + 2 * l + 1];
                    mp_d[idx] = den_fp(
                        TAG_MSG_PAIR,
                        &[
                            h_step,
                            ext_u64(l as u64),
                            m_lo[sx],
                            m_hi[sx],
                            m_lo[sy],
                            m_hi[sy],
                        ],
                    );
                    idx += 1;
                }
            }
        }
        for slot in 0..12usize {
            let (n, d) = comb_pair(-Ext5::ONE, mp_d[2 * slot], -Ext5::ONE, mp_d[2 * slot + 1]);
            acc_leaf(slot, sel_mq, n, d);
        }
        // `8` `TAG_U64_PACK` word-pair reads (`j = 12..15`, 4 pairs) covering ALL 16 words `m[0..15]`!
        let pair_base = eight * h_init;
        for slot in 0..4usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pair_base + ext_u64(p0 as u64),
                    m_lo[2 * p0],
                    m_hi[2 * p0],
                    m_lo[2 * p0 + 1],
                    m_hi[2 * p0 + 1],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pair_base + ext_u64(p1 as u64),
                    m_lo[2 * p1],
                    m_hi[2 * p1],
                    m_lo[2 * p1 + 1],
                    m_hi[2 * p1 + 1],
                ],
            );
            let (n, d) = comb_pair(Ext5::ONE, d0, Ext5::ONE, d1);
            acc_leaf(12 + slot, sel_mq, n, d);
        }
    }
    let _ = sixteen;

    // ------------------------------------------------------------------------
    // G. `d_merkle` (`sel_dm`): 1-row 2-to-1 Merkle node (`24` terms = `12` pairs + `4` idle)
    //    `4` `TAG_B2_OUT(left)` + `4` `TAG_B2_OUT(right)` + `8` `TAG_B2_IN(node)`
    //    + `8` × `-4` `TAG_U64_PACK(8*h_node + 0..7)`!
    // ------------------------------------------------------------------------
    if sel_dm != Ext5::ZERO {
        let l_lo = &w_cur[0][0..8];
        let l_hi = &w_cur[0][8..16];
        let r_lo = &w_cur[1][0..8];
        let r_hi = &w_cur[1][8..16];
        let h_left = w_cur[2][0];
        let h_right = w_cur[2][1];
        let h_node = w_cur[2][2];
        let is_v7 = w_cur[2][3];
        let h0_whir = blake2b_domain_h0(DOM_WHIR_NODE);
        let h0_v7 = blake2b_domain_h0(DOM_V7_MERKLE_COMPRESS);

        // `j = 0..1`: `4` `TAG_B2_OUT(left)` (`+1`).
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[h_left, ext_u64(l0 as u64), l_lo[l0], l_hi[l0], l_lo[4 + l0], l_hi[4 + l0]],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[h_left, ext_u64(l1 as u64), l_lo[l1], l_hi[l1], l_lo[4 + l1], l_hi[4 + l1]],
            );
            let (n, d) = comb_pair(Ext5::ONE, d0, Ext5::ONE, d1);
            acc_leaf(slot, sel_dm, n, d);
        }
        // `j = 2..3`: `4` `TAG_B2_OUT(right)` (`+1`).
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[h_right, ext_u64(l0 as u64), r_lo[l0], r_hi[l0], r_lo[4 + l0], r_hi[4 + l0]],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[h_right, ext_u64(l1 as u64), r_lo[l1], r_hi[l1], r_lo[4 + l1], r_hi[4 + l1]],
            );
            let (n, d) = comb_pair(Ext5::ONE, d0, Ext5::ONE, d1);
            acc_leaf(2 + slot, sel_dm, n, d);
        }
        // `j = 4..7`: `8` `TAG_B2_IN(node, H0_NODE, t=128, f0=1)` (`-1`).
        let t128 = ext_u64(128);
        for l in 0..4usize {
            let w0_lo = (Ext5::ONE - is_v7) * ext_u64(lo32_u64(h0_whir[l]))
                + is_v7 * ext_u64(lo32_u64(h0_v7[l]));
            let w0_hi = (Ext5::ONE - is_v7) * ext_u64(hi32_u64(h0_whir[l]))
                + is_v7 * ext_u64(hi32_u64(h0_v7[l]));
            let w4_lo = (Ext5::ONE - is_v7) * ext_u64(lo32_u64(h0_whir[4 + l]))
                + is_v7 * ext_u64(lo32_u64(h0_v7[4 + l]));
            let w4_hi = (Ext5::ONE - is_v7) * ext_u64(hi32_u64(h0_whir[4 + l]))
                + is_v7 * ext_u64(hi32_u64(h0_v7[4 + l]));
            let d0 = den_fp(
                TAG_B2_IN,
                &[h_node, ext_u64(l as u64), Ext5::ZERO, w0_lo, w0_hi, t128, Ext5::ONE],
            );
            let d1 = den_fp(
                TAG_B2_IN,
                &[h_node, ext_u64(l as u64), Ext5::ONE, w4_lo, w4_hi, t128, Ext5::ONE],
            );
            let (n, d) = comb_pair(-Ext5::ONE, d0, -Ext5::ONE, d1);
            acc_leaf(4 + l, sel_dm, n, d);
        }
        // `j = 8..11`: `8` × `-4` `TAG_U64_PACK(8*h_node + 0..7)` (4 pairs).
        let neg4 = -ext_u64(4);
        let pbase = eight * h_node;
        for slot in 0..2usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + ext_u64(p0 as u64),
                    l_lo[2 * p0],
                    l_hi[2 * p0],
                    l_lo[2 * p0 + 1],
                    l_hi[2 * p0 + 1],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + ext_u64(p1 as u64),
                    l_lo[2 * p1],
                    l_hi[2 * p1],
                    l_lo[2 * p1 + 1],
                    l_hi[2 * p1 + 1],
                ],
            );
            let (n, d) = comb_pair(neg4, d0, neg4, d1);
            acc_leaf(8 + slot, sel_dm, n, d);
        }
        for slot in 0..2usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + ext_u64((4 + p0) as u64),
                    r_lo[2 * p0],
                    r_hi[2 * p0],
                    r_lo[2 * p0 + 1],
                    r_hi[2 * p0 + 1],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pbase + ext_u64((4 + p1) as u64),
                    r_lo[2 * p1],
                    r_hi[2 * p1],
                    r_lo[2 * p1 + 1],
                    r_hi[2 * p1 + 1],
                ],
            );
            let (n, d) = comb_pair(neg4, d0, neg4, d1);
            acc_leaf(10 + slot, sel_dm, n, d);
        }
        for slot in 12..16usize {
            acc_leaf(slot, sel_dm, Ext5::ZERO, Ext5::ONE);
        }
    }

    // ------------------------------------------------------------------------
    // H. `d_pack` (`sel_dp`): byte-checks `24` bytes (`3` words) via `TAG_XOR`, checks `< p`,
    //    and emits `TAG_U64_PACK` (`1` word-pair `(w0, w1)` with mult `-(1 + 3*pack_dir)` when
    //    `w_en[0]=1`, PLUS `1` single-word tuple `(wid[2], lo2, hi2, 0, 0)` or raw pair!).
    //    Specifically:
    //    - `j = 0..11`: `24` `TAG_XOR(b, 0, b)` (12 pairs)
    //    - `j = 12`: `TAG_U64_PACK(wid[0], lo0, hi0, lo1, hi1)` with mult `-w_en[0]*(1 + 3*pack_dir)`?
    //      Keep numerator strictly degree-1: `pack_dir = 0` → mult `-1` (for `d_pub` Ext5 bridge),
    //      `pack_dir = 1` → mult `-4` (for `s_M0..s_M3` message block)!
    //      Use `w_en[0]` only for `j=12` (single, deg 1 × deg 1 = deg 2 in N!) and `w_en[2]` for
    //      `j=13` (`TAG_U64_PACK(wid[2], lo2, hi2, 0, 0)` single)!
    // ------------------------------------------------------------------------
    if sel_dp != Ext5::ZERO {
        let mut bytes = [Ext5::ZERO; 24];
        bytes[0..16].copy_from_slice(&w_cur[0][0..16]);
        bytes[16..24].copy_from_slice(&w_cur[1][0..8]);
        for slot in 0..12usize {
            let b0 = bytes[2 * slot];
            let b1 = bytes[2 * slot + 1];
            let d0 = den_fp(TAG_XOR, &[b0, Ext5::ZERO, b0]);
            let d1 = den_fp(TAG_XOR, &[b1, Ext5::ZERO, b1]);
            let (n, d) = comb_pair(Ext5::ONE, d0, Ext5::ONE, d1);
            acc_leaf(slot, sel_dp, n, d);
        }
        let pack_dir = w_cur[2][3];
        let check_canon = w_cur[2][7];
        let mult_base = -(Ext5::ONE + ext_u64(3) * pack_dir); // `-1` or `-4`, deg 1!
        let lo0 = lo32_ext(&bytes[0..8]);
        let hi0 = hi32_ext(&bytes[0..8]);
        let lo1 = lo32_ext(&bytes[8..16]);
        let hi1 = hi32_ext(&bytes[8..16]);
        let lo2 = lo32_ext(&bytes[16..24]);
        let hi2 = hi32_ext(&bytes[16..24]);
        let d_p0 = den_fp(TAG_U64_PACK, &[w_cur[2][0], lo0, hi0, lo1, hi1, check_canon]);
        acc_leaf(12, sel_dp, w_cur[2][4] * mult_base, d_p0);
        let d_p2 = den_fp(
            TAG_U64_PACK,
            &[w_cur[2][2], lo2, hi2, Ext5::ZERO, Ext5::ZERO, check_canon],
        );
        acc_leaf(13, sel_dp, w_cur[2][6] * mult_base, d_p2);
        // Optional pair `(lo1, hi1, lo2, hi2)` when `w_en[1] = 1` (used for 2-word raw blocks).
        let d_p1 = den_fp(TAG_U64_PACK, &[w_cur[2][1], lo1, hi1, lo2, hi2, check_canon]);
        acc_leaf(14, sel_dp, w_cur[2][5] * mult_base, d_p1);
        acc_leaf(15, sel_dp, Ext5::ZERO, Ext5::ONE);
    }

    // ------------------------------------------------------------------------
    // I. `d_chain` (`sel_dc`): `BLAKE2b` domain-init (`DomH0Lut`) / multi-block chaining
    //    (`TAG_B2_OUT(prev) -> TAG_B2_IN(cur)`) / state-to-msg (`TAG_B2_OUT(state) -> 4 × TAG_U64_PACK`).
    //    Layout:
    //    - `W[0][0..16]`: `h_in` (`h0_lo, h0_hi, ..., h7_lo, h7_hi`)
    //    - `W[1][0..16]`: `msg_st` (`s0_lo, s0_hi, ..., s7_lo, s7_hi`, from `TAG_B2_OUT(h_state)`)
    //    - `W[2][0..10]`: `[t_lo, f0, h_cur, h_prev, is_first, has_state_msg, msg_unpack, has_b2_in, dom_id, h_state]`
    //    - `W[2][10]`: `msg_pair_base` (`8 * h_target + pair_off`)
    // ------------------------------------------------------------------------
    if sel_dc != Ext5::ZERO {
        let t_lo = w_cur[2][0];
        let f0 = w_cur[2][1];
        let h_cur = w_cur[2][2];
        let h_prev = w_cur[2][3];
        let is_first = w_cur[2][4];
        let has_state_msg = w_cur[2][5];
        let msg_unpack = w_cur[2][6];
        let has_b2_in = w_cur[2][7];
        let dom_id = w_cur[2][8];
        let h_state = w_cur[2][9];
        let msg_pair_base = w_cur[2][10];

        // `j = 0..3`: `8` `TAG_B2_IN(h_cur, L, half)` gated by `-has_b2_in` (`4` pairs!).
        for l in 0..4usize {
            let d0 = den_fp(
                TAG_B2_IN,
                &[
                    h_cur,
                    ext_u64(l as u64),
                    Ext5::ZERO,
                    w_cur[0][2 * l],
                    w_cur[0][2 * l + 1],
                    t_lo,
                    f0,
                ],
            );
            let d1 = den_fp(
                TAG_B2_IN,
                &[
                    h_cur,
                    ext_u64(l as u64),
                    Ext5::ONE,
                    w_cur[0][2 * (4 + l)],
                    w_cur[0][2 * (4 + l) + 1],
                    t_lo,
                    f0,
                ],
            );
            let (n, d) = comb_pair(-has_b2_in, d0, -has_b2_in, d1);
            acc_leaf(l, sel_dc, n, d);
        }
        // `j = 4..7`: `4` `TAG_B2_OUT(h_prev, L)` gated by `has_b2_in * (1 - is_first)`?
        // Keep numerator degree 1 by putting each on its own leaf `j = 4..7` (numerator deg 2 × den deg 1 = deg 3?
        // Wait: `sel_dc` is deg 2, so leaf `(N, D)` must have deg <= 2!
        // Thus numerator on `j = 4..7` must be **degree 1**!
        // Put `has_prev_out = W[2][11]` (`is_first` and `has_prev_out` constrained by `is_first + has_prev_out == has_b2_in`!
        // Wait: instead of adding a new constraint, note `has_b2_in - is_first` IS ALREADY **DEGREE 1** when
        // `is_first = 0` whenever `has_b2_in = 0` — i.e., `has_prev_out = has_b2_in - is_first`!).
        let has_prev_out = has_b2_in - is_first;
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[
                    h_prev,
                    ext_u64(l0 as u64),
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
                    ext_u64(l1 as u64),
                    w_cur[0][2 * l1],
                    w_cur[0][2 * l1 + 1],
                    w_cur[0][2 * (4 + l1)],
                    w_cur[0][2 * (4 + l1) + 1],
                ],
            );
            let (n, d) = comb_pair(has_prev_out, d0, has_prev_out, d1);
            acc_leaf(4 + slot, sel_dc, n, d);
        }
        // `j = 6`: `DomH0Lut` lookup gated by `+is_first` (single!).
        let d_dom = den_fp(
            TAG_V7_CIRC,
            &[
                Ext5::ZERO,
                dom_id,
                w_cur[0][12],
                w_cur[0][13],
                w_cur[0][14],
                w_cur[0][15],
            ],
        );
        acc_leaf(6, sel_dc, is_first, d_dom);
        acc_leaf(7, sel_dc, Ext5::ZERO, Ext5::ONE);

        // `j = 8..9`: `4` `TAG_B2_OUT(h_state, L)` gated by `+has_state_msg` (`2` pairs).
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[
                    h_state,
                    ext_u64(l0 as u64),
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
                    ext_u64(l1 as u64),
                    w_cur[1][2 * l1],
                    w_cur[1][2 * l1 + 1],
                    w_cur[1][2 * (4 + l1)],
                    w_cur[1][2 * (4 + l1) + 1],
                ],
            );
            let (n, d) = comb_pair(has_state_msg, d0, has_state_msg, d1);
            acc_leaf(8 + slot, sel_dc, n, d);
        }
        // `j = 10..13`: `4` `TAG_U64_PACK(msg_pair_base + p)` gated by `-4*has_state_msg + 3*msg_unpack`
        // (when `has_state_msg=1, msg_unpack=0` -> `-4`; when `has_state_msg=1, msg_unpack=1` -> `-1`;
        //  when `has_state_msg=0, msg_unpack=0` -> `0`! Strictly degree 1!).
        let st_mult = -ext_u64(4) * has_state_msg + ext_u64(3) * msg_unpack;
        for p in 0..4usize {
            let dp_st = den_fp(
                TAG_U64_PACK,
                &[
                    msg_pair_base + ext_u64(p as u64),
                    w_cur[1][4 * p],
                    w_cur[1][4 * p + 1],
                    w_cur[1][4 * p + 2],
                    w_cur[1][4 * p + 3],
                ],
            );
            acc_leaf(10 + p, sel_dc, st_mult, dp_st);
        }
        acc_leaf(14, sel_dc, Ext5::ZERO, Ext5::ONE);
        acc_leaf(15, sel_dc, Ext5::ZERO, Ext5::ONE);
    }

    // ------------------------------------------------------------------------
    // J. `d_pub` (`sel_du`):
    //    Mode 1 (`is_ext5_bridge = 0`): binds `Digest64` (`W[0][0..16]`) to `4 × TAG_PUB_IO`
    //      (`+1`), optionally consuming `4 × TAG_B2_OUT(h_digest)` (`+from_b2_out`) and/or
    //      supplying `4 × -4 TAG_U64_PACK(pair_base + 0..3)` (`-4 * to_u64_pack`).
    //    Mode 2 (`is_ext5_bridge = 1`): bridges `5` canonical `< p` `Val` words (`W[0][0..10]`,
    //      i.e., 2 word-pairs + 1 single word on `TAG_U64_PACK`) ↔ `1` `TAG_EXT5_BUS(reg_id, val[0..4])`!
    // ------------------------------------------------------------------------
    if sel_du != Ext5::ZERO {
        let io_base = w_cur[2][0];
        let h_digest = w_cur[2][1];
        let from_b2 = w_cur[2][2];
        let to_u64 = w_cur[2][3];
        let is_ext5 = w_cur[2][4];
        let ext5_dir = w_cur[2][5];
        let ext5_mult = w_cur[2][6];
        let pair_base = w_cur[2][7];
        let is_pub = Ext5::ONE - is_ext5;

        // `j = 0..1`: `4` `TAG_PUB_IO(io_base + 0..3)` (`+is_pub`).
        for slot in 0..2usize {
            let k0 = 2 * slot;
            let k1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_PUB_IO,
                &[
                    io_base + ext_u64(k0 as u64),
                    w_cur[0][4 * k0],
                    w_cur[0][4 * k0 + 1],
                    w_cur[0][4 * k0 + 2],
                    w_cur[0][4 * k0 + 3],
                ],
            );
            let d1 = den_fp(
                TAG_PUB_IO,
                &[
                    io_base + ext_u64(k1 as u64),
                    w_cur[0][4 * k1],
                    w_cur[0][4 * k1 + 1],
                    w_cur[0][4 * k1 + 2],
                    w_cur[0][4 * k1 + 3],
                ],
            );
            let (n, d) = comb_pair(is_pub, d0, is_pub, d1);
            acc_leaf(slot, sel_du, n, d);
        }
        // `j = 2..3`: `4` `TAG_B2_OUT(h_digest, L)` (`+from_b2`).
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_B2_OUT,
                &[
                    h_digest,
                    ext_u64(l0 as u64),
                    w_cur[0][2 * l0],
                    w_cur[0][2 * l0 + 1],
                    w_cur[0][2 * (4 + l0)],
                    w_cur[0][2 * (4 + l0) + 1],
                ],
            );
            let d1 = den_fp(
                TAG_B2_OUT,
                &[
                    h_digest,
                    ext_u64(l1 as u64),
                    w_cur[0][2 * l1],
                    w_cur[0][2 * l1 + 1],
                    w_cur[0][2 * (4 + l1)],
                    w_cur[0][2 * (4 + l1) + 1],
                ],
            );
            let (n, d) = comb_pair(from_b2, d0, from_b2, d1);
            acc_leaf(2 + slot, sel_du, n, d);
        }
        // `j = 4..5`: `4` `TAG_U64_PACK(pair_base + 0..3)` (`-4 * to_u64`).
        let m_to_u64 = -ext_u64(4) * to_u64;
        for slot in 0..2usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[
                    pair_base + ext_u64(p0 as u64),
                    w_cur[0][4 * p0],
                    w_cur[0][4 * p0 + 1],
                    w_cur[0][4 * p0 + 2],
                    w_cur[0][4 * p0 + 3],
                ],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[
                    pair_base + ext_u64(p1 as u64),
                    w_cur[0][4 * p1],
                    w_cur[0][4 * p1 + 1],
                    w_cur[0][4 * p1 + 2],
                    w_cur[0][4 * p1 + 3],
                ],
            );
            let (n, d) = comb_pair(m_to_u64, d0, m_to_u64, d1);
            acc_leaf(4 + slot, sel_du, n, d);
        }
        // `j = 6..9`: Mode 2 `Ext5 ↔ 5 × Val` bridge (`is_ext5 = 1`):
        //   - `W[0][0..10]` holds `(lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4)`
        //   - `W[2][0]` = `ext5_reg_id`, `W[2][7..10]` = `[wid_pair0, wid_pair1, wid_word4]`
        //   - When `ext5_dir = 0` (unpack `U64_PACK` -> write `EXT5_BUS`):
        //       `u64_m = +1` (consumes from `d_pack(pack_dir=0)` or `d_chain(msg_unpack=1)`),
        //       `ext5_m = -ext5_mult` (writes `EXT5_BUS`).
        //   - When `ext5_dir = 1` (read `EXT5_BUS` -> supply `-4` `U64_PACK`):
        //       `u64_m = -4` (Wait: linear in `is_ext5, ext5_dir`: `is_ext5 - 5 * ext5_dir`,
        //       forcing `ext5_dir = 0` when `is_ext5 = 0` via `ext5_dir` being 0 on pub rows!).
        //       `ext5_m = ext5_dir - ext5_mult` (`+1` when `ext5_dir=1, ext5_mult=0`; `-ext5_mult` when `ext5_dir=0`!).
        let u64_ext5_m = is_ext5 - ext_u64(5) * ext5_dir; // `+1` (dir=0), `-4` (dir=1), `0` (is_ext5=0)!
        let d_e0 = den_fp(
            TAG_U64_PACK,
            &[w_cur[2][7], w_cur[0][0], w_cur[0][1], w_cur[0][2], w_cur[0][3], Ext5::ONE],
        );
        let d_e1 = den_fp(
            TAG_U64_PACK,
            &[w_cur[2][8], w_cur[0][4], w_cur[0][5], w_cur[0][6], w_cur[0][7], Ext5::ONE],
        );
        let (n6, d6) = comb_pair(u64_ext5_m, d_e0, u64_ext5_m, d_e1);
        acc_leaf(6, sel_du, n6, d6);

        let d_e2 = den_fp(
            TAG_U64_PACK,
            &[w_cur[2][9], w_cur[0][8], w_cur[0][9], Ext5::ZERO, Ext5::ZERO, Ext5::ONE],
        );
        let two32 = ext_u64(1u64 << 32);
        let v0 = w_cur[0][0] + two32 * w_cur[0][1];
        let v1 = w_cur[0][2] + two32 * w_cur[0][3];
        let v2 = w_cur[0][4] + two32 * w_cur[0][5];
        let v3 = w_cur[0][6] + two32 * w_cur[0][7];
        let v4 = w_cur[0][8] + two32 * w_cur[0][9];
        let d_eb = den_fp(TAG_EXT5_BUS, &[io_base, v0, v1, v2, v3, v4]);
        let (n7, d7) = comb_pair(u64_ext5_m, d_e2, ext5_dir - ext5_mult, d_eb);
        acc_leaf(7, sel_du, n7, d7);

        for slot in 8..16usize {
            acc_leaf(slot, sel_du, Ext5::ZERO, Ext5::ONE);
        }
    }

    (out_n, out_d)
}

/// Evaluates `eval_core_16_logup_leaves` folded at `r_slot` (`4` LSB coords) into `(N, D)`.
pub fn eval_core_logup_leaves_folded(
    z_hi: &[Ext5],
    r_slot: &[Ext5; 4],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> (Ext5, Ext5) {
    let (ns, ds) = eval_core_16_logup_leaves(z_hi, w_cur, w_shift, alpha_lu, beta_bus);
    let eq4 = eq4_table(r_slot);
    let mut num = Ext5::ZERO;
    let mut den = Ext5::ZERO;
    for j in 0..LOGUP_LEAVES_PER_MACRO {
        num += eq4[j] * ns[j];
        den += eq4[j] * ds[j];
    }
    (num, den)
}

/// Concrete Boolean-point wrapper for building the `4`-ary GKR leaf layer.
pub fn eval_core_16_logup_leaves_base(
    g: usize,
    m_hi: usize,
    w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Val; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
    let z_hi: Vec<Ext5> = (0..m_hi)
        .map(|bit| {
            if ((g >> bit) & 1) == 1 {
                Ext5::ONE
            } else {
                Ext5::ZERO
            }
        })
        .collect();
    let wc: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] =
        core::array::from_fn(|b| core::array::from_fn(|c| ext5_from_base(w_cur[b][c])));
    let ws: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|i| ext5_from_base(w_shift[i]));
    eval_core_16_logup_leaves(&z_hi, &wc, &ws, alpha_lu, beta_bus)
}

/// Standalone `CoreChipAir` implementing [`AirSpec`] for a given `(pub_io_bytes, pub_tuples)`.
#[derive(Clone, Debug)]
pub struct CoreChipAir {
    pub pub_io: Vec<u8>,
    pub pub_tuples: Vec<[Val; 6]>,
}

impl CoreChipAir {
    pub fn new(pub_io: Vec<u8>, pub_tuples: Vec<[Val; 6]>) -> Self {
        Self { pub_io, pub_tuples }
    }
}

impl AirSpec for CoreChipAir {
    fn pub_io_bytes(&self) -> Vec<u8> {
        self.pub_io.clone()
    }

    fn pub_io_bus_tuples(&self) -> Vec<[Val; 6]> {
        self.pub_tuples.clone()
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
 * Reference RFC 7693 `BLAKE2b-512` Compression & `ChipTraceBuilder`
 * ============================================================================ */

/// Executes one RFC 7693 `BLAKE2b-512` `G` mixing call in plain `u64`.
#[inline]
fn blake2b_g_u64(a: u64, b: u64, c: u64, d: u64, x: u64, y: u64) -> (u64, u64, u64, u64) {
    let a1 = a.wrapping_add(b).wrapping_add(x);
    let d1 = (d ^ a1).rotate_right(32);
    let c1 = c.wrapping_add(d1);
    let b1 = (b ^ c1).rotate_right(24);
    let a2 = a1.wrapping_add(b1).wrapping_add(y);
    let d2 = (d1 ^ a2).rotate_right(16);
    let c2 = c1.wrapping_add(d2);
    let b2 = (b1 ^ c2).rotate_right(63);
    (a2, b2, c2, d2)
}

/// Reference RFC 7693 `BLAKE2b-512` compression function (12 rounds, `t_hi = 0`).
pub fn blake2b_compress_ref(h_in: [u64; 8], msg: [u64; 16], t_lo: u32, f0: bool) -> [u64; 8] {
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(&h_in);
    v[8..16].copy_from_slice(&BLAKE2B_IV);
    v[12] ^= t_lo as u64;
    if f0 {
        v[14] = !v[14];
    }
    for sig in &BLAKE2B_SIGMA {
        for l in 0..4usize {
            let (a, b, c, d) =
                blake2b_g_u64(v[l], v[4 + l], v[8 + l], v[12 + l], msg[sig[2 * l]], msg[sig[2 * l + 1]]);
            v[l] = a;
            v[4 + l] = b;
            v[8 + l] = c;
            v[12 + l] = d;
        }
        let diags = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)];
        for (l, &(ia, ib, ic, id)) in diags.iter().enumerate() {
            let (a, b, c, d) = blake2b_g_u64(
                v[ia],
                v[ib],
                v[ic],
                v[id],
                msg[sig[8 + 2 * l]],
                msg[sig[8 + 2 * l + 1]],
            );
            v[ia] = a;
            v[ib] = b;
            v[ic] = c;
            v[id] = d;
        }
    }
    core::array::from_fn(|i| h_in[i] ^ v[i] ^ v[i + 8])
}

#[inline]
fn set_u64_bytes(dst: &mut [Val], w: u64) {
    for (j, slot) in dst.iter_mut().take(8).enumerate() {
        *slot = Val::from_u64((w >> (8 * j)) & 0xFF);
    }
}

#[inline]
fn ext5_to_vals(e: Ext5) -> [Val; 5] {
    let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&e);
    [s[0], s[1], s[2], s[3], s[4]]
}

#[derive(Clone, Debug)]
struct PendingFma {
    a: Ext5,
    b: Ext5,
    d: Ext5,
    out: Ext5,
    tag_a: u64,
    tag_b: u64,
    tag_d: u64,
    tag_out: u64,
}

/// Complete trace builder for `CoreChipAir` (`Blake2b512Chip` + `MsgSchedule` + `Ext5ArithChip`
/// + `SoundDrivers` + algebraic `ByteXorLut(2^16)` / `Carry4Lut(81)` / `DomH0Lut(32)` / `ConstExt5Lut`).
pub struct ChipTraceBuilder {
    pub log_n: usize,
    pub m_hi: usize,
    pub num_macro: usize,
    /// `BLAKE2b` compression macro-rows (always placed starting at `g = 0` so `h_init = 26 * comp_id` is even!).
    b2_rows: Vec<[[Val; AIR_NUM_COLS]; AIR_BANKS]>,
    /// Auxiliary macro-rows (`s_M0..s_M3`, `s_Drv`, `s_E`), placed after `b2_rows`.
    aux_rows: Vec<[[Val; AIR_NUM_COLS]; AIR_BANKS]>,
    /// `b2_fin_row_idx[h_init]` → index in `b2_rows` of `B2Fin` lane 0 (`out_mult` patch target).
    b2_fin_row_idx: BTreeMap<usize, usize>,
    /// `b2_out_reads[h_init]` → number of downstream `TAG_B2_OUT` consumers for `h_init`.
    b2_out_reads: BTreeMap<usize, u64>,
    /// Queued `Ext5` FMAs (flushed 3 per `s_E` macro-row with exact `out_mult` patched on `finalize`).
    fmas: Vec<PendingFma>,
    /// `ext5_reg_reads[reg_id]` → count of `TAG_EXT5_BUS` reads.
    ext5_reg_reads: BTreeMap<u64, u64>,
    /// `ext5_pack_write_rows[reg_id]` → index in `aux_rows` of the `d_pub(is_ext5=1, dir=0)` writer.
    ext5_pack_write_rows: BTreeMap<u64, usize>,
    /// Next dynamic `TAG_EXT5_BUS` register ID (`>= EXT5_REG_FIRST_DYNAMIC`).
    next_ext5_reg: u64,
    /// Next synthetic `TAG_U64_PACK` pair ID (placed above `1 << 40` so it never collides with `8 * h_init + p`).
    next_u64_pair_id: u64,
    /// Exact multiplicity tallies for `ByteXorLut(2^16)` (`(u << 8) | v`).
    xor_mults: Vec<u64>,
    /// Exact multiplicity tallies for `Carry4Lut(81)` (`(((c0*3 + c1)*3 + c2)*3 + c3)`).
    carry4_mults: [u64; 81],
    /// Exact multiplicity tallies for `DomH0Lut(32)`.
    dom_mults: [u64; 32],
    /// Exact multiplicity tallies for `ConstExt5Lut(8)`.
    const_ext5_mults: [u64; 8],
}

impl ChipTraceBuilder {
    /// Creates a trace builder for `N = 2^log_n` base rows (`log_n >= 15` required for full `ByteXorLut(2^16)`).
    pub fn new(log_n: usize) -> Self {
        assert!(
            log_n >= 15,
            "CoreChipAir requires log_n >= 15 (8,192+ macro-rows to hold 4,096 ByteXorLut + compute rows)"
        );
        let m_hi = log_n - 2;
        let num_macro = 1usize << m_hi;
        Self {
            log_n,
            m_hi,
            num_macro,
            b2_rows: Vec::new(),
            aux_rows: Vec::new(),
            b2_fin_row_idx: BTreeMap::new(),
            b2_out_reads: BTreeMap::new(),
            fmas: Vec::new(),
            ext5_reg_reads: BTreeMap::new(),
            ext5_pack_write_rows: BTreeMap::new(),
            next_ext5_reg: EXT5_REG_FIRST_DYNAMIC,
            next_u64_pair_id: 1u64 << 40,
            xor_mults: vec![0u64; 65536],
            carry4_mults: [0u64; 81],
            dom_mults: [0u64; 32],
            const_ext5_mults: [0u64; 8],
        }
    }

    #[inline]
    fn tally_xor(&mut self, u: u8, v: u8) {
        self.xor_mults[((u as usize) << 8) | (v as usize)] += 1;
    }

    #[inline]
    fn tally_xor_u64_bytes(&mut self, w: u64) {
        for j in 0..8usize {
            self.tally_xor(((w >> (8 * j)) & 0xFF) as u8, 0);
        }
    }

    #[inline]
    fn tally_ext5_read(&mut self, reg_id: u64) {
        if reg_id < 8 {
            self.const_ext5_mults[reg_id as usize] += 1;
        } else {
            *self.ext5_reg_reads.entry(reg_id).or_insert(0) += 1;
        }
    }

    #[inline]
    pub fn alloc_ext5_reg(&mut self) -> u64 {
        let r = self.next_ext5_reg;
        self.next_ext5_reg += 1;
        r
    }

    #[inline]
    fn alloc_u64_pair_id(&mut self) -> u64 {
        let id = self.next_u64_pair_id;
        self.next_u64_pair_id += 1;
        id
    }

    /// Returns the total number of compute macro-rows queued so far (excluding the `4,096` LUT rows).
    pub fn compute_macro_rows(&self) -> usize {
        self.b2_rows.len() + self.aux_rows.len() + self.fmas.len().div_ceil(3)
    }

    /// Remaining macro-row capacity before hitting `2^{log_n - 2} - 4096`.
    pub fn remaining_macro_rows(&self) -> usize {
        (self.num_macro - XOR_LUT_MACRO_ROWS).saturating_sub(self.compute_macro_rows())
    }

    /// Emits ONE complete RFC 7693 `BLAKE2b-512` compression (`104` `b2_rows` + `4` `MsgSchedule`
    /// `aux_rows`), returning `(h_init, h_out)`.
    ///
    /// Note: the caller MUST also emit the matching `TAG_B2_IN(h_init, ...)` and `8` `TAG_U64_PACK`
    /// (`-4` each) supplies (handled automatically by [`Self::push_blake2b_hash`] and
    /// [`Self::push_merkle_node`]).
    pub fn push_blake2b_compress_core(
        &mut self,
        h_in: [u64; 8],
        msg: [u64; 16],
        t_lo: u32,
        f0: bool,
    ) -> (usize, [u64; 8]) {
        assert_eq!(self.b2_rows.len() % BLAKE2B_MACRO_ROWS, 0);
        let h_init = self.b2_rows.len() >> 2;
        assert_eq!(h_init & 1, 0, "B2Init h_init must be even");

        // 1. `B2Init` (4 lanes, `h_local = 0`).
        let mut v_init = [0u64; 16];
        v_init[..8].copy_from_slice(&h_in);
        v_init[8..16].copy_from_slice(&BLAKE2B_IV);
        v_init[12] ^= t_lo as u64;
        if f0 {
            v_init[14] = !v_init[14];
        }
        for l in 0..4usize {
            let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            for (j, slot) in row[0].iter_mut().enumerate().take(4) {
                *slot = Val::from_u64(((t_lo as u64) >> (8 * j)) & 0xFF);
            }
            row[0][4] = Val::from_u64(u64::from(f0));
            set_u64_bytes(&mut row[2][0..8], h_in[l]);
            set_u64_bytes(&mut row[2][8..16], BLAKE2B_IV[l ^ 2]);
            set_u64_bytes(&mut row[3][0..8], h_in[4 + ((l + 1) & 3)]);
            set_u64_bytes(&mut row[3][8..16], v_init[12 + ((l + 3) & 3)]);
            row[3][17] = Val::ONE; // s_B_init = 1
            self.b2_rows.push(row);

            self.tally_xor_u64_bytes(h_in[l]);
            if l == 1 {
                for r in 0..4usize {
                    let iv4_r = ((BLAKE2B_IV[4] >> (8 * r)) & 0xFF) as u8;
                    let tl_r = ((t_lo >> (8 * r)) & 0xFF) as u8;
                    self.tally_xor(iv4_r, tl_r);
                }
            }
        }

        // 2. `24` half-rounds of `G` (`96` macro-rows, `h_local = 1..=24`).
        let mut v = v_init;
        for sig in &BLAKE2B_SIGMA {
            // Column step (odd `h_local`).
            for l in 0..4usize {
                let x = msg[sig[2 * l]];
                let y = msg[sig[2 * l + 1]];
                let (a2, b2, c2, d2) =
                    self.push_g_row(v[l], v[4 + l], v[8 + l], v[12 + l], x, y);
                v[l] = a2;
                v[4 + l] = b2;
                v[8 + l] = c2;
                v[12 + l] = d2;
            }
            // Diagonal step (even `h_local`).
            let diags = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)];
            for (l, &(ia, ib, ic, id)) in diags.iter().enumerate() {
                let x = msg[sig[8 + 2 * l]];
                let y = msg[sig[8 + 2 * l + 1]];
                let (a2, b2, c2, d2) = self.push_g_row(v[ia], v[ib], v[ic], v[id], x, y);
                v[ia] = a2;
                v[ib] = b2;
                v[ic] = c2;
                v[id] = d2;
            }
        }

        // 3. `B2Fin` (`4` lanes, `h_local = 25`, odd).
        let fin_base = self.b2_rows.len();
        self.b2_fin_row_idx.insert(h_init, fin_base);
        let mut h_out = [0u64; 8];
        for l in 0..4usize {
            let t0 = v[l] ^ v[8 + l];
            let t1 = v[4 + l] ^ v[12 + l];
            let o0 = h_in[l] ^ t0;
            let o4 = h_in[4 + l] ^ t1;
            h_out[l] = o0;
            h_out[4 + l] = o4;
            let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            set_u64_bytes(&mut row[0][0..8], t0);
            set_u64_bytes(&mut row[0][8..16], h_in[l]);
            set_u64_bytes(&mut row[1][0..8], t1);
            set_u64_bytes(&mut row[1][8..16], h_in[4 + l]);
            set_u64_bytes(&mut row[2][0..8], o0);
            set_u64_bytes(&mut row[3][0..8], o4);
            row[3][19] = Val::ONE; // s_B_fin = 1
            // `row[0][17]` (`out_mult`) patched in `finalize()` from `b2_out_reads[h_init]`.
            self.b2_rows.push(row);

            for j in 0..8usize {
                self.tally_xor(byte_u64(v[l], j) as u8, byte_u64(v[8 + l], j) as u8);
                self.tally_xor(byte_u64(v[4 + l], j) as u8, byte_u64(v[12 + l], j) as u8);
                self.tally_xor(byte_u64(h_in[l], j) as u8, byte_u64(t0, j) as u8);
                self.tally_xor(byte_u64(h_in[4 + l], j) as u8, byte_u64(t1, j) as u8);
            }
        }

        // 4. `4` `MsgSchedule` macro-rows (`s_M0..s_M3`) emitting all 96 `TAG_MSG_PAIR` + 32 `TAG_U64_PACK`.
        for q in 0..4usize {
            let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            for k in 0..16usize {
                row[0][k] = Val::from_u64(lo32_u64(msg[k]));
                row[1][k] = Val::from_u64(hi32_u64(msg[k]));
            }
            row[3][8 + q] = Val::ONE; // s_Mq = 1 in W[3][8..12] (with s_T = 1)
            row[2][0] = Val::from_u64(h_init as u64);
            self.aux_rows.push(row);
        }

        debug_assert_eq!(h_out, blake2b_compress_ref(h_in, msg, t_lo, f0));
        (h_init, h_out)
    }

    fn push_g_row(&mut self, a: u64, b: u64, c: u64, d: u64, x: u64, y: u64) -> (u64, u64, u64, u64) {
        let sum_lo1 = lo32_u64(a) + lo32_u64(b) + lo32_u64(x);
        let c_lo1 = (sum_lo1 >> 32) as usize;
        let sum_hi1 = hi32_u64(a) + hi32_u64(b) + hi32_u64(x) + c_lo1 as u64;
        let c_hi1 = (sum_hi1 >> 32) as usize;
        let a1 = a.wrapping_add(b).wrapping_add(x);
        let d1 = (d ^ a1).rotate_right(32);
        let c1 = c.wrapping_add(d1);
        let b1 = (b ^ c1).rotate_right(24);

        let sum_lo3 = lo32_u64(a1) + lo32_u64(b1) + lo32_u64(y);
        let c_lo3 = (sum_lo3 >> 32) as usize;
        let sum_hi3 = hi32_u64(a1) + hi32_u64(b1) + hi32_u64(y) + c_lo3 as u64;
        let c_hi3 = (sum_hi3 >> 32) as usize;
        let a2 = a1.wrapping_add(b1).wrapping_add(y);
        let d2 = (d1 ^ a2).rotate_right(16);
        let c2 = c1.wrapping_add(d2);
        let xor4 = b1 ^ c2;
        let b2 = xor4.rotate_right(63);

        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        set_u64_bytes(&mut row[0][0..8], a1);
        set_u64_bytes(&mut row[0][8..16], d1);
        row[0][16] = Val::from_u64(lo32_u64(x));
        row[0][17] = Val::from_u64(hi32_u64(x));
        row[0][18] = Val::from_u64(lo32_u64(y));
        row[0][19] = Val::from_u64(hi32_u64(y));
        set_u64_bytes(&mut row[1][0..8], c1);
        set_u64_bytes(&mut row[1][8..16], b1);
        set_u64_bytes(&mut row[2][0..8], a2);
        set_u64_bytes(&mut row[2][8..16], c2);
        set_u64_bytes(&mut row[3][0..8], b2);
        set_u64_bytes(&mut row[3][8..16], d2);
        for j in 0..8usize {
            let t_bit = (xor4 >> (8 * j + 7)) & 1;
            if j < 4 {
                row[1][16 + j] = Val::from_u64(t_bit);
            } else {
                row[2][16 + (j - 4)] = Val::from_u64(t_bit);
            }
        }
        row[3][16] = Val::ONE; // s_G = 1
        self.b2_rows.push(row);

        for j in 0..8usize {
            self.tally_xor(byte_u64(d, j) as u8, byte_u64(a1, j) as u8);
            self.tally_xor(byte_u64(b, j) as u8, byte_u64(c1, j) as u8);
            self.tally_xor(byte_u64(d1, j) as u8, byte_u64(a2, j) as u8);
            self.tally_xor(byte_u64(b1, j) as u8, byte_u64(c2, j) as u8);
        }
        let c4_idx = ((c_lo1 * 3 + c_hi1) * 3 + c_lo3) * 3 + c_hi3;
        self.carry4_mults[c4_idx] += 1;

        (a2, b2, c2, d2)
    }

    /// Emits a `d_pack` row byte-checking `2` words `(w0, w1)` and supplying `TAG_U64_PACK`
    /// with multiplicity `-4` (`for_msg = true`) or `-1` (`for_msg = false`).
    /// When `check_canon = true`, enforces canonical Goldilocks `< p` (`canon = 1`); when
    /// `check_canon = false`, accepts any 64-bit byte sequence (`canon = 0`, for `BLAKE2b` blocks).
    pub fn push_pack_u64_pair(
        &mut self,
        pair_id: u64,
        w0: u64,
        w1: u64,
        for_msg: bool,
        check_canon: bool,
    ) {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        set_u64_bytes(&mut row[0][0..8], w0);
        set_u64_bytes(&mut row[0][8..16], w1);
        let words = [w0, w1, 0u64];
        if check_canon {
            for k in 0..3usize {
                let hi = hi32_u64(words[k]);
                if hi == 0xFFFF_FFFF {
                    assert_eq!(
                        lo32_u64(words[k]),
                        0,
                        "push_pack_u64_pair(check_canon=true) requires canonical Goldilocks word (< p)"
                    );
                    row[1][8 + k] = Val::ZERO;
                    row[1][11 + k] = Val::ZERO;
                } else {
                    let diff = Val::from_u64(0xFFFF_FFFF - hi);
                    row[1][8 + k] = diff.inverse();
                    row[1][11 + k] = Val::ONE;
                }
            }
        }
        row[2][0] = Val::from_u64(pair_id);
        row[2][3] = Val::from_u64(u64::from(for_msg)); // pack_dir
        row[2][4] = Val::ONE; // w_en[0] = 1
        row[2][7] = Val::from_u64(u64::from(check_canon));
        row[3][13] = Val::ONE; // d_pack = 1
        self.aux_rows.push(row);

        self.tally_xor_u64_bytes(w0);
        self.tally_xor_u64_bytes(w1);
        self.tally_xor_u64_bytes(0);
    }

    /// Emits `d_pack` row byte-checking `1` word `w2` and supplying
    /// `TAG_U64_PACK(wid, lo2, hi2, 0, 0, check_canon)` with multiplicity `-1` or `-4`.
    pub fn push_pack_u64_single(&mut self, wid: u64, w2: u64, for_msg: bool, check_canon: bool) {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        set_u64_bytes(&mut row[1][0..8], w2);
        let words = [0u64, 0u64, w2];
        if check_canon {
            for k in 0..3usize {
                let hi = hi32_u64(words[k]);
                if hi == 0xFFFF_FFFF {
                    assert_eq!(lo32_u64(words[k]), 0);
                    row[1][8 + k] = Val::ZERO;
                    row[1][11 + k] = Val::ZERO;
                } else {
                    let diff = Val::from_u64(0xFFFF_FFFF - hi);
                    row[1][8 + k] = diff.inverse();
                    row[1][11 + k] = Val::ONE;
                }
            }
        }
        row[2][2] = Val::from_u64(wid);
        row[2][3] = Val::from_u64(u64::from(for_msg));
        row[2][6] = Val::ONE; // w_en[2] = 1
        row[2][7] = Val::from_u64(u64::from(check_canon));
        row[3][13] = Val::ONE; // d_pack = 1
        self.aux_rows.push(row);

        self.tally_xor_u64_bytes(0);
        self.tally_xor_u64_bytes(0);
        self.tally_xor_u64_bytes(w2);
    }

    /// Emits a `d_chain` row for `BLAKE2b` domain-init (`prev_h = None`) or multi-block chaining
    /// (`prev_h = Some((h_prev, h_prev_out))`), optionally ALSO supplying `8` words from
    /// `state_msg = Some((h_state, state_digest, target_pair_base, is_unpack))`.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub fn push_b2_chain_row(
        &mut self,
        b2_in: Option<(usize, [u64; 8], u32, bool, Option<usize>, usize)>, // (h_cur, h_in, t_lo, f0, h_prev_opt, dom_id)
        state_msg: Option<(usize, [u64; 8], u64, bool)>, // (h_state, digest, pair_base, is_unpack)
    ) {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        if let Some((h_cur, h_in, t_lo, f0, h_prev_opt, dom_id)) = b2_in {
            for k in 0..8usize {
                row[0][2 * k] = Val::from_u64(lo32_u64(h_in[k]));
                row[0][2 * k + 1] = Val::from_u64(hi32_u64(h_in[k]));
            }
            row[2][0] = Val::from_u64(t_lo as u64);
            row[2][1] = Val::from_u64(u64::from(f0));
            row[2][2] = Val::from_u64(h_cur as u64);
            row[2][7] = Val::ONE; // has_b2_in = 1
            if let Some(h_prev) = h_prev_opt {
                row[2][3] = Val::from_u64(h_prev as u64);
                row[2][4] = Val::ZERO; // is_first = 0
                *self.b2_out_reads.entry(h_prev).or_insert(0) += 1;
            } else {
                row[2][4] = Val::ONE; // is_first = 1
                row[2][8] = Val::from_u64(dom_id as u64);
                self.dom_mults[dom_id] += 1;
            }
        }
        if let Some((h_state, digest, pair_base, is_unpack)) = state_msg {
            for k in 0..8usize {
                row[1][2 * k] = Val::from_u64(lo32_u64(digest[k]));
                row[1][2 * k + 1] = Val::from_u64(hi32_u64(digest[k]));
            }
            row[2][5] = Val::ONE; // has_state_msg = 1
            row[2][6] = Val::from_u64(u64::from(is_unpack));
            row[2][9] = Val::from_u64(h_state as u64);
            row[2][10] = Val::from_u64(pair_base);
            *self.b2_out_reads.entry(h_state).or_insert(0) += 1;
        }
        row[3][14] = Val::ONE; // d_chain = 1
        self.aux_rows.push(row);
    }

    /// Executes a 2-to-1 `BLAKE2b-512` Merkle node compression (`left || right`, `128 B`, `f0=1`)
    /// wired directly from `TAG_B2_OUT(h_left)` & `TAG_B2_OUT(h_right)` via ONE `d_merkle` row.
    pub fn push_merkle_node(
        &mut self,
        h_left: usize,
        left: &Digest64,
        h_right: usize,
        right: &Digest64,
        is_v7: bool,
    ) -> (usize, Digest64) {
        let dom_id = if is_v7 {
            DOM_V7_MERKLE_COMPRESS
        } else {
            DOM_WHIR_NODE
        };
        let h0 = blake2b_domain_h0(dom_id);
        let mut msg = [0u64; 16];
        msg[..8].copy_from_slice(left);
        msg[8..16].copy_from_slice(right);
        let (h_node, out) = self.push_blake2b_compress_core(h0, msg, 128, true);

        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        for k in 0..8usize {
            row[0][k] = Val::from_u64(lo32_u64(left[k]));
            row[0][8 + k] = Val::from_u64(hi32_u64(left[k]));
            row[1][k] = Val::from_u64(lo32_u64(right[k]));
            row[1][8 + k] = Val::from_u64(hi32_u64(right[k]));
        }
        row[2][0] = Val::from_u64(h_left as u64);
        row[2][1] = Val::from_u64(h_right as u64);
        row[2][2] = Val::from_u64(h_node as u64);
        row[2][3] = Val::from_u64(u64::from(is_v7));
        row[3][12] = Val::ONE; // d_merkle = 1
        self.aux_rows.push(row);

        *self.b2_out_reads.entry(h_left).or_insert(0) += 1;
        *self.b2_out_reads.entry(h_right).or_insert(0) += 1;
        (h_node, out)
    }

    /// Executes a complete RFC 7693 `BLAKE2b-512` hash of `data` under `dom_id`, sourcing
    /// any canonical `< p` message blocks via `d_pack` (or `state_sources`: optional pre-hashed
    /// `Digest64` slices `(block_idx, word_pair_offset_0_or_4, h_state, state_digest)` wired
    /// directly via `d_chain`, zero extra `d_pack` rows and supporting arbitrary 64-bit digests!).
    ///
    /// Returns `(h_last, digest)`.
    pub fn push_blake2b_hash_with_digests(
        &mut self,
        dom_id: usize,
        data: &[u8],
        digest_sources: &[(usize, usize, usize, Digest64)], // (block_idx, half_0_or_1, h_src, digest)
    ) -> (usize, Digest64) {
        let mut h_state = blake2b_domain_h0(dom_id);
        let num_blocks = if data.is_empty() {
            1
        } else {
            data.len().div_ceil(128)
        };
        let mut prev_h: Option<usize> = None;
        let mut last_h = 0usize;

        for blk in 0..num_blocks {
            let start = blk * 128;
            let end = (start + 128).min(data.len());
            let mut block = [0u8; 128];
            if start < data.len() {
                block[..end - start].copy_from_slice(&data[start..end]);
            }
            let msg: [u64; 16] = core::array::from_fn(|i| {
                u64::from_le_bytes(block[8 * i..8 * (i + 1)].try_into().unwrap())
            });
            let t_lo = end as u32;
            let f0 = blk + 1 == num_blocks;
            let (h_cur, h_next) = self.push_blake2b_compress_core(h_state, msg, t_lo, f0);

            // Check which halves (words `0..7` or `8..15`) come from `digest_sources`.
            let mut half_covered = [false; 2];
            let mut chained_first_src = false;
            for &(b_idx, half, h_src, d_src) in digest_sources {
                if b_idx == blk {
                    assert!(half < 2 && !half_covered[half]);
                    debug_assert_eq!(&msg[half * 8..half * 8 + 8], &d_src[..]);
                    half_covered[half] = true;
                    let pair_base = (8 * h_cur + 4 * half) as u64;
                    if !chained_first_src {
                        self.push_b2_chain_row(
                            Some((h_cur, h_state, t_lo, f0, prev_h, dom_id)),
                            Some((h_src, d_src, pair_base, false)),
                        );
                        chained_first_src = true;
                    } else {
                        self.push_b2_chain_row(None, Some((h_src, d_src, pair_base, false)));
                    }
                }
            }
            if !chained_first_src {
                self.push_b2_chain_row(Some((h_cur, h_state, t_lo, f0, prev_h, dom_id)), None);
            }
            // Supply any remaining message word pairs via `d_pack` (`for_msg = true, check_canon = false`).
            for p in 0..8usize {
                if half_covered[p / 4] {
                    continue;
                }
                self.push_pack_u64_pair((8 * h_cur + p) as u64, msg[2 * p], msg[2 * p + 1], true, false);
            }

            h_state = h_next;
            prev_h = Some(h_cur);
            last_h = h_cur;
        }
        (last_h, h_state)
    }

    /// Convenience wrapper for [`Self::push_blake2b_hash_with_digests`] with no digest sources
    /// (all 64-bit block words must be `< p`, e.g., canonical `Val`/`Ext5` bytes, counters, headers).
    pub fn push_blake2b_hash_canonical(&mut self, dom_id: usize, data: &[u8]) -> (usize, Digest64) {
        self.push_blake2b_hash_with_digests(dom_id, data, &[])
    }

    /// Bridges an `Ext5` value into `TAG_EXT5_BUS` by byte-checking its 5 canonical `< p` limbs
    /// via `d_pack` + `d_pub(is_ext5=1, dir=0)`, returning the newly allocated `reg_id`.
    pub fn push_ext5_from_witness(&mut self, val: Ext5) -> u64 {
        let reg_id = self.alloc_ext5_reg();
        let limbs = ext5_to_vals(val);
        let u: [u64; 5] = core::array::from_fn(|i| limbs[i].as_canonical_u64());
        let p0 = self.alloc_u64_pair_id();
        let p1 = self.alloc_u64_pair_id();
        let w4 = self.alloc_u64_pair_id();
        self.push_pack_u64_pair(p0, u[0], u[1], false, true);
        self.push_pack_u64_pair(p1, u[2], u[3], false, true);
        self.push_pack_u64_single(w4, u[4], false, true);

        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        for i in 0..5usize {
            row[0][2 * i] = Val::from_u64(lo32_u64(u[i]));
            row[0][2 * i + 1] = Val::from_u64(hi32_u64(u[i]));
        }
        row[2][0] = Val::from_u64(reg_id);
        row[2][4] = Val::ONE; // is_ext5_bridge = 1
        row[2][5] = Val::ZERO; // ext5_dir = 0 (write EXT5_BUS)
        // `row[2][6]` (`ext5_mult`) patched in `finalize()`.
        row[2][7] = Val::from_u64(p0);
        row[2][8] = Val::from_u64(p1);
        row[2][9] = Val::from_u64(w4);
        row[3][15] = Val::ONE; // d_pub = 1
        let aux_idx = self.aux_rows.len();
        self.aux_rows.push(row);
        self.ext5_pack_write_rows.insert(reg_id, aux_idx);
        reg_id
    }

    /// Emits ONE `Ext5` FMA `out = a * b + d` on `Ext5ArithChip`, reading `tag_a, tag_b, tag_d`
    /// from `TAG_EXT5_BUS` and returning `(tag_out, out)`.
    pub fn push_ext5_fma(
        &mut self,
        a: (u64, Ext5),
        b: (u64, Ext5),
        d: (u64, Ext5),
    ) -> (u64, Ext5) {
        let out = a.1 * b.1 + d.1;
        let tag_out = self.alloc_ext5_reg();
        self.tally_ext5_read(a.0);
        self.tally_ext5_read(b.0);
        self.tally_ext5_read(d.0);
        self.fmas.push(PendingFma {
            a: a.1,
            b: b.1,
            d: d.1,
            out,
            tag_a: a.0,
            tag_b: b.0,
            tag_d: d.0,
            tag_out,
        });
        (tag_out, out)
    }

    /// Emits `a + b` (`a * 1 + b`) on `Ext5ArithChip`.
    pub fn push_ext5_add(&mut self, a: (u64, Ext5), b: (u64, Ext5)) -> (u64, Ext5) {
        self.push_ext5_fma(a, (EXT5_REG_ONE, Ext5::ONE), b)
    }

    /// Emits `a - b` (`b * (-1) + a`) on `Ext5ArithChip`.
    pub fn push_ext5_sub(&mut self, a: (u64, Ext5), b: (u64, Ext5)) -> (u64, Ext5) {
        self.push_ext5_fma(b, (EXT5_REG_NEG_ONE, -Ext5::ONE), a)
    }

    /// Emits `a * b` (`a * b + 0`) on `Ext5ArithChip`.
    pub fn push_ext5_mul(&mut self, a: (u64, Ext5), b: (u64, Ext5)) -> (u64, Ext5) {
        self.push_ext5_fma(a, b, (EXT5_REG_ZERO, Ext5::ZERO))
    }

    /// Emits odd-characteristic multilinear fold `(1 - alpha) * a + alpha * b = alpha * (b - a) + a`.
    pub fn push_ext5_fold(
        &mut self,
        a: (u64, Ext5),
        b: (u64, Ext5),
        alpha: (u64, Ext5),
    ) -> (u64, Ext5) {
        let diff = self.push_ext5_sub(b, a);
        self.push_ext5_fma(alpha, diff, a)
    }

    /// Emits a verified `Ext5` inversion (`a * a^{-1} + 0 = 1`), returning `(inv_reg, a^{-1})`.
    pub fn push_ext5_inv(&mut self, a: (u64, Ext5)) -> (u64, Ext5) {
        let inv = a.1.inverse();
        let inv_reg = self.push_ext5_from_witness(inv);
        let prod = self.push_ext5_mul(a, (inv_reg, inv));
        debug_assert_eq!(prod.1, Ext5::ONE);
        // Assert `prod - 1 == 0` via `prod * 1 + (-1)` → `0`!
        let check = self.push_ext5_fma(prod, (EXT5_REG_ONE, Ext5::ONE), (EXT5_REG_NEG_ONE, -Ext5::ONE));
        debug_assert_eq!(check.1, Ext5::ZERO);
        (inv_reg, inv)
    }

    /// Emits exact `14`-mul split-Karatsuba multiplication in `Ext5[Y]/(Y^5 - 3)` matching
    /// `BatchVerifierV7.lean::quint_mul` (`p0, p1, p01, q0, q1, q2, q01, q02, q12, r0, r1, r01, r02, r12`).
    pub fn push_quint_mul(
        &mut self,
        a: [(u64, Ext5); 5],
        b: [(u64, Ext5); 5],
    ) -> [(u64, Ext5); 5] {
        // Split `A = A_lo + Y^2 A_hi` (`A_lo = (a0, a1)`, `A_hi = (a2, a3, a4)`).
        // 1. `A_lo * B_lo` (`3` muls: `p0, p1, p01`):
        let p0 = self.push_ext5_mul(a[0], b[0]);
        let p1 = self.push_ext5_mul(a[1], b[1]);
        let a01 = self.push_ext5_add(a[0], a[1]);
        let b01 = self.push_ext5_add(b[0], b[1]);
        let p01 = self.push_ext5_mul(a01, b01);
        let p_mid_tmp = self.push_ext5_sub(p01, p0);
        let p_mid = self.push_ext5_sub(p_mid_tmp, p1);

        // 2. `A_hi * B_hi` (`6` muls: `q0, q1, q2, q01, q02, q12`):
        let q0 = self.push_ext5_mul(a[2], b[2]);
        let q1 = self.push_ext5_mul(a[3], b[3]);
        let q2 = self.push_ext5_mul(a[4], b[4]);
        let a23 = self.push_ext5_add(a[2], a[3]);
        let b23 = self.push_ext5_add(b[2], b[3]);
        let q01 = self.push_ext5_mul(a23, b23);
        let a24 = self.push_ext5_add(a[2], a[4]);
        let b24 = self.push_ext5_add(b[2], b[4]);
        let q02 = self.push_ext5_mul(a24, b24);
        let a34 = self.push_ext5_add(a[3], a[4]);
        let b34 = self.push_ext5_add(b[3], b[4]);
        let q12 = self.push_ext5_mul(a34, b34);

        let hh1_t = self.push_ext5_sub(q01, q0);
        let hh1 = self.push_ext5_sub(hh1_t, q1);
        let hh2_t1 = self.push_ext5_sub(q02, q0);
        let hh2_t2 = self.push_ext5_sub(hh2_t1, q2);
        let hh2 = self.push_ext5_add(hh2_t2, q1);
        let hh3_t = self.push_ext5_sub(q12, q1);
        let hh3 = self.push_ext5_sub(hh3_t, q2);

        // 3. `(A_lo + A_hi) * (B_lo + B_hi)` (`5` muls: `r0, r1, r01, r02, r12`; `r2 = q2` reused!):
        let s0 = self.push_ext5_add(a[0], a[2]);
        let s1 = self.push_ext5_add(a[1], a[3]);
        let s2 = a[4];
        let t0 = self.push_ext5_add(b[0], b[2]);
        let t1 = self.push_ext5_add(b[1], b[3]);
        let t2 = b[4];
        let r0 = self.push_ext5_mul(s0, t0);
        let r1 = self.push_ext5_mul(s1, t1);
        let s01 = self.push_ext5_add(s0, s1);
        let t01 = self.push_ext5_add(t0, t1);
        let r01 = self.push_ext5_mul(s01, t01);
        let s02 = self.push_ext5_add(s0, s2);
        let t02 = self.push_ext5_add(t0, t2);
        let r02 = self.push_ext5_mul(s02, t02);
        let s12 = self.push_ext5_add(s1, s2);
        let t12 = self.push_ext5_add(t1, t2);
        let r12 = self.push_ext5_mul(s12, t12);

        // Cross polynomial `C = (A_lo+A_hi)(B_lo+B_hi) - A_lo B_lo - A_hi B_hi` (degree <= 3):
        let c0_t = self.push_ext5_sub(r0, p0);
        let c0 = self.push_ext5_sub(c0_t, q0);
        let m1_t1 = self.push_ext5_sub(r01, r0);
        let m1_t2 = self.push_ext5_sub(m1_t1, r1);
        let m1_t3 = self.push_ext5_sub(m1_t2, p_mid);
        let c1 = self.push_ext5_sub(m1_t3, hh1);
        let m2_t1 = self.push_ext5_sub(r02, r0);
        let m2_t2 = self.push_ext5_sub(m2_t1, q2);
        let m2_t3 = self.push_ext5_add(m2_t2, r1);
        let m2_t4 = self.push_ext5_sub(m2_t3, p1);
        let c2 = self.push_ext5_sub(m2_t4, hh2);
        let m3_t1 = self.push_ext5_sub(r12, r1);
        let m3_t2 = self.push_ext5_sub(m3_t1, q2);
        let c3 = self.push_ext5_sub(m3_t2, hh3);

        // Unreduced degree-8 coefficients `u[0..9]` reduced mod `Y^5 - 3`:
        // `u0 = p0`, `u1 = p_mid`, `u2 = p1 + c0`, `u3 = c1`, `u4 = c2 + q0`,
        // `u5 = c3 + hh1`, `u6 = hh2`, `u7 = hh3`, `u8 = q2`.
        let three = (EXT5_REG_THREE, ext_u64(3));
        let u2 = self.push_ext5_add(p1, c0);
        let u4 = self.push_ext5_add(c2, q0);
        let u5 = self.push_ext5_add(c3, hh1);
        let out0 = self.push_ext5_fma(u5, three, p0);
        let out1 = self.push_ext5_fma(hh2, three, p_mid);
        let out2 = self.push_ext5_fma(hh3, three, u2);
        let out3 = self.push_ext5_fma(q2, three, c1);
        let out4 = u4;
        [out0, out1, out2, out3, out4]
    }

    /// Binds a `Digest64` to `4` `TAG_PUB_IO(io_base + 0..3)` tuples via ONE `d_pub` row,
    /// optionally consuming `TAG_B2_OUT(h_digest)` and/or supplying `4 × -4 TAG_U64_PACK(pair_base + 0..3)`.
    pub fn push_pub_io_digest(
        &mut self,
        io_base: u64,
        digest: &Digest64,
        from_b2_out: Option<usize>,
        to_u64_pair_base: Option<u64>,
    ) {
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        for k in 0..8usize {
            row[0][2 * k] = Val::from_u64(lo32_u64(digest[k]));
            row[0][2 * k + 1] = Val::from_u64(hi32_u64(digest[k]));
        }
        row[2][0] = Val::from_u64(io_base);
        if let Some(h_dig) = from_b2_out {
            row[2][1] = Val::from_u64(h_dig as u64);
            row[2][2] = Val::ONE; // from_b2_out = 1
            *self.b2_out_reads.entry(h_dig).or_insert(0) += 1;
        }
        if let Some(pbase) = to_u64_pair_base {
            row[2][3] = Val::ONE; // to_u64_pack = 1
            row[2][7] = Val::from_u64(pbase);
        }
        row[3][15] = Val::ONE; // d_pub = 1
        self.aux_rows.push(row);
    }

    /// Finalizes the trace into `C = 20` columns of length `2^log_n`, patching all exact
    /// multiplicities (`B2Fin out_mult`, `Ext5ArithChip out_mult`, `d_pub ext5_mult`,
    /// `ByteXorLut(2^16)`, `Carry4Lut(81)`, `DomH0Lut(32)`, `ConstExt5Lut(8)`).
    pub fn finalize(mut self) -> Vec<Vec<Val>> {
        // 1. Patch `B2Fin` `out_mult` on all 4 lanes of every compression.
        for (&h_init, &fin_base) in &self.b2_fin_row_idx {
            let mult = Val::from_u64(self.b2_out_reads.get(&h_init).copied().unwrap_or(0));
            for l in 0..4usize {
                self.b2_rows[fin_base + l][0][17] = mult;
            }
        }

        // 2. Patch `d_pub(is_ext5=1)` `ext5_mult`.
        for (&reg_id, &aux_idx) in &self.ext5_pack_write_rows {
            let mult = Val::from_u64(self.ext5_reg_reads.get(&reg_id).copied().unwrap_or(0));
            self.aux_rows[aux_idx][2][6] = mult;
        }

        // 3. Flush queued `Ext5` FMAs (3 per `s_E` macro-row) with exact `out_mult`.
        let num_fma_rows = self.fmas.len().div_ceil(3);
        let mut ext5_rows = Vec::with_capacity(num_fma_rows);
        for chunk in self.fmas.chunks(3) {
            let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            for k in 0..3usize {
                if k < chunk.len() {
                    let f = &chunk[k];
                    row[k][0..5].copy_from_slice(&ext5_to_vals(f.a));
                    row[k][5..10].copy_from_slice(&ext5_to_vals(f.b));
                    row[k][10..15].copy_from_slice(&ext5_to_vals(f.d));
                    row[k][15..20].copy_from_slice(&ext5_to_vals(f.out));
                    let om = self.ext5_reg_reads.get(&f.tag_out).copied().unwrap_or(0);
                    row[3][k] = Val::from_u64(om);
                    row[3][3 + k] = Val::from_u64(f.tag_a);
                    row[3][6 + k] = Val::from_u64(f.tag_b);
                    row[3][9 + k] = Val::from_u64(f.tag_d);
                    row[3][12 + k] = Val::from_u64(f.tag_out);
                } else {
                    // Idle FMA `0 * 0 + 0 = 0`, reads `EXT5_REG_ZERO` 3 times, `out_mult = 0`.
                    self.const_ext5_mults[EXT5_REG_ZERO as usize] += 3;
                }
            }
            row[3][18] = Val::ONE; // s_E = 1
            ext5_rows.push(row);
        }

        let used_compute = self.b2_rows.len() + self.aux_rows.len() + ext5_rows.len();
        let lut_start = self.num_macro - XOR_LUT_MACRO_ROWS;
        assert!(
            used_compute <= lut_start,
            "CoreChipAir trace overflow: {used_compute} compute macro-rows > {lut_start} available (log_n={})",
            self.log_n
        );

        let n = 1usize << self.log_n;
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
        for row in &self.b2_rows {
            write_macro(g, row);
            g += 1;
        }
        for row in &self.aux_rows {
            write_macro(g, row);
            g += 1;
        }
        for row in &ext5_rows {
            write_macro(g, row);
            g += 1;
        }
        // Remaining `[g .. lut_start)` are already all-zero → `s_Lut = 1` with zero multiplicities!

        // Populate the `4,096` `s_Lut` rows `[lut_start .. num_macro)`:
        for offset in 0..XOR_LUT_MACRO_ROWS {
            let g_row = lut_start + offset;
            let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            let u = (g_row >> 4) & 0xFF;
            let v_hi = (g_row & 0xF) << 4;
            for (j, slot) in row[0].iter_mut().enumerate().take(16) {
                let v = v_hi | j;
                *slot = Val::from_u64(self.xor_mults[(u << 8) | v]);
            }
            // `Carry4Lut(81)` on `offset < 81`:
            if offset < 81 {
                let mut tmp = offset;
                let c3 = tmp % 3;
                tmp /= 3;
                let c2 = tmp % 3;
                tmp /= 3;
                let c1 = tmp % 3;
                let c0 = tmp / 3;
                let cs = [c0, c1, c2, c3];
                for k in 0..4usize {
                    row[1][2 * k] = Val::from_u64(u64::from(cs[k] >= 1));
                    row[1][2 * k + 1] = Val::from_u64(u64::from(cs[k] == 2));
                }
                row[1][8] = Val::from_u64(self.carry4_mults[offset]);
            }
            // `DomH0Lut(32)` on `offset < 32` (`g_row & 31 == offset` since `lut_start` is a multiple of 4096!):
            if offset < NUM_BLAKE2B_DOMAINS {
                debug_assert_eq!(g_row & 31, offset);
                row[1][9] = Val::from_u64(self.dom_mults[offset]);
            }
            // `ConstExt5Lut(8)` on `offset < 8` (`g_row & 7 == offset`):
            if offset < 8 {
                debug_assert_eq!(g_row & 7, offset);
                row[1][10] = Val::from_u64(self.const_ext5_mults[offset]);
            }
            write_macro(g_row, &row);
        }

        cols
    }
}

/// Extracts concrete `(w_cur, w_shift)` for macro-row `g` from `cols[0..20]`.
#[inline]
pub fn load_macro_row_and_shift(
    cols: &[Vec<Val>],
    g: usize,
) -> ([[Val; AIR_NUM_COLS]; AIR_BANKS], [Val; AIR_SHIFT_EVALS]) {
    let base = g << 2;
    let w_cur: [[Val; AIR_NUM_COLS]; AIR_BANKS] =
        core::array::from_fn(|b| core::array::from_fn(|c| cols[c][base + b]));
    let mut w_shift = [Val::ZERO; AIR_SHIFT_EVALS];
    if let Some((pa, pb, pc, pd)) = blake2b_pred_macro_rows(g) {
        let ra = (pa << 2) + 2;
        let rc = (pc << 2) + 2;
        let rb = (pb << 2) + 3;
        let rd = (pd << 2) + 3;
        for j in 0..8usize {
            w_shift[j] = cols[j][ra];
            w_shift[8 + j] = cols[8 + j][rc];
            w_shift[16 + j] = cols[j][rb];
            w_shift[24 + j] = cols[8 + j][rd];
        }
    }
    (w_cur, w_shift)
}

/// Directly checks EVERY algebraic AIR constraint on EVERY macro-row AND verifies exact
/// rational LogUp balance `== pub_rat` for debugging & unit tests.
pub fn verify_air_trace_locally<A: AirSpec>(
    air: &A,
    cols: &[Vec<Val>],
    log_n: usize,
    zeta: Ext5,
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> Result<(), String> {
    assert_eq!(cols.len(), AIR_NUM_COLS);
    let m_hi = log_n - 2;
    let num_macro = 1usize << m_hi;
    let mut lu_sum = Ext5::ZERO;

    for g in 0..num_macro {
        let (wc_val, ws_val) = load_macro_row_and_shift(cols, g);
        let z_hi: Vec<Ext5> = (0..m_hi)
            .map(|b| if ((g >> b) & 1) == 1 { Ext5::ONE } else { Ext5::ZERO })
            .collect();
        let wc: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] =
            core::array::from_fn(|b| core::array::from_fn(|c| ext5_from_base(wc_val[b][c])));
        let ws: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|i| ext5_from_base(ws_val[i]));

        let air_res = air.eval_air_constraints(&z_hi, &wc, &ws, zeta);
        if air_res != Ext5::ZERO {
            return Err(format!("AIR constraint nonzero at macro-row g={g}"));
        }

        let (ns, ds) = air.eval_macro_row_16_leaves_base(g, m_hi, &wc_val, &ws_val, alpha_lu, beta_bus);
        for j in 0..LOGUP_LEAVES_PER_MACRO {
            if ds[j] == Ext5::ZERO {
                return Err(format!("Zero LogUp denominator at macro-row g={g}, slot={j}"));
            }
            lu_sum += ns[j] * ds[j].inverse();
        }
    }

    let pub_rat = compute_pub_io_rational_sum(&air.pub_io_bus_tuples(), alpha_lu, beta_bus)
        .ok_or_else(|| "Zero public-IO LogUp denominator".to_owned())?;
    if lu_sum != pub_rat {
        return Err(format!(
            "Rational LogUp sum mismatch: trace={lu_sum:?}, pub_rat={pub_rat:?}"
        ));
    }
    Ok(())
}
