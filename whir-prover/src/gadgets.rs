//! Shared Option D2 (`WHIR-in-WHIR`) `CoreChipAir` v2 (`C = 20`-column, `4`-row LSB-banked
//! AIR + `16`-leaf `4`-ary GKR Rational LogUp, `whir-d2-interface-spec.md` §1–§2 & §7):
//! - **`Blake2b512Chip` (`s_G`, `s_B_init`, `s_B_fin`):** 26 half-rounds (`104` macro-rows
//!   = `416` base rows) per RFC 7693 `BLAKE2b-512` compression with fixed hypercube
//!   state-routing bijections `(π_a, π_b, π_c, π_d)`, algebraic `h(g)`, derived carries,
//!   and `rotr63` `split7` bits.
//! - **`MsgSchedule` (`s_M0..s_M3`):** 4 macro-rows/compression enforcing RFC 7693
//!   `BLAKE2B_SIGMA[0..11]` and tying all 16 message words to `TAG_U64_PACK`.
//! - **Unforgeable `s_CPU` Micro-VM (`s_CpuAlu`, `s_CpuMemExt`, `s_CpuIo`):**
//!   - Acyclic `TAG_CPU_EXEC` chain (`step < 2^24` via `TAG_XOR`, fixed `-1/+1` multiplicities,
//!     `HALT_ACCEPT` asserts `r0 == 1` → `(0, 0xFFFF, 0..0)`).
//!   - Inline Bank-0 `Ext5` FMA (`fo = fa * fb + fd`) + `5`-`Fp` `TAG_MEM` offline RAM.
//!   - Authenticated Read-Only Program ROM (`s_Rom`: acyclic `0 -> L` `TAG_ROM_CHAIN` +
//!     `TAG_ROM_BLK_AUTH` + `TAG_ROM_HASH_CHAIN` tied through `Blake2b512Chip` to pinned
//!     `TAG_PUB_IO(progRomDigest64)`).
//!   - Acyclic offline memory init/drain boundary (`s_Mem`: `0 -> MEM_SIZE`, `addr < 2^16`).
//!   - Strict coprocessor isolation: `d_pub` is restricted EXCLUSIVELY to `progRomDigest64`;
//!     all statement digests (`innerVk`, `claim`, `hop3Vk`) are consumed ONLY by `s_CpuIo(READ_PUB_IO)`;
//!     every non-ROM `d_chain`, `d_merkle`, and `d_pack` row MUST consume `-1` of its RPC call tag!
//! - **Virtual Constant Tables (`s_Lut`, ZERO preprocessed trees):**
//!   - Algebraic `ByteXorLut(2^16)`, `Carry4Lut(81)`, `DomH0Lut(32)`.
//!
//! The separate `_wide` entry points allow 32-bit CPU steps and timestamps
//! and 24-bit RAM addresses. They require the matching wide witness,
//! lookup multiplicities and public boundary. The original entry points
//! retain the v2 bounds and symbolic expression order.

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};

use crate::field_ext5::{Digest64, Ext5, GOLDILOCKS_ORDER, Val, ext5_from_base};
use crate::sumcheck::blake2b_pred_macro_rows;
use crate::transcript::WhirDomain;

/// Fixed column count across all Option D2 `Hop 3` & `Hop 4` AIRs.
pub const AIR_NUM_COLS: usize = 20;
/// Bank count (`(b_0, b_1) ∈ {0..3}`), `4` base rows per macro-row.
pub const AIR_BANKS: usize = 4;
/// Shifted predecessor evaluations (`a_in[0..8], c_in[0..8], b_in[0..8], d_in[0..8]`).
pub const AIR_SHIFT_EVALS: usize = 40;
/// Rational LogUp leaves per macro-row (`L_gkr = m + 2`).
pub const LOGUP_LEAVES_PER_MACRO: usize = 16;
/// Macro-rows reserved for algebraic `ByteXorLut(2^16)` (`65,536 / 16`).
pub const XOR_LUT_MACRO_ROWS: usize = 4096;
/// Half-rounds per `BLAKE2b-512` compression (`B2Init` + `24 G` + `B2Fin`).
pub const BLAKE2B_HALF_ROUNDS: usize = 26;
/// Macro-rows per `BLAKE2b-512` compression (`26 * 4`).
pub const BLAKE2B_MACRO_ROWS: usize = 104;
/// Terminal halt sentinel `pc` for `HALT_ACCEPT` (`0xFFFF`, unreachable from `pc < L < 65535`).
pub const PC_HALT_SENTINEL: u64 = 0xFFFF;

/// Exact Goldilocks inverse `(2^32)^{-1} mod p = 0xFFFF_FFFE_0000_0002`.
pub const INV_2_32_U64: u64 = 0xFFFF_FFFE_0000_0002;
/// Exact Goldilocks inverse `2^{-1} mod p = (p + 1) / 2 = 0x7FFF_FFFF_8000_0001`.
pub const INV_2_U64: u64 = 0x7FFF_FFFF_8000_0001;
/// Exact Goldilocks inverse `256^{-1} mod p = 0xFEFF_FFFF_0100_0001`.
pub const INV_256_U64: u64 = 0xFEFF_FFFF_0100_0001;

// For each b here, 2^b divides p-1, so -(p-1)/2^b is its field inverse.
const INV_2_16_U64: u64 = GOLDILOCKS_ORDER - ((GOLDILOCKS_ORDER - 1) >> 16);
const INV_2_24_U64: u64 = GOLDILOCKS_ORDER - ((GOLDILOCKS_ORDER - 1) >> 24);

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

// Frozen LogUp-GKR bus tags (`whir-d2-interface-spec.md` §2.2 & §7.2).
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
pub const TAG_CPU_EXEC: u64 = 13;
pub const TAG_ROM: u64 = 14;
pub const TAG_MEM: u64 = 15;
pub const TAG_MEM_INIT: u64 = 16;
pub const TAG_ROM_CHAIN: u64 = 17;
pub const TAG_ROM_BLK_AUTH: u64 = 18;
pub const TAG_ROM_HASH_CHAIN: u64 = 19;
pub const TAG_B2_CALL: u64 = 20;
pub const TAG_B2_MERKLE_CALL: u64 = 21;
pub const TAG_PACK_CALL: u64 = 22;
pub const TAG_FSM_EXEC: u64 = 23;
pub const TAG_PHASE_CFG: u64 = 24;
pub const TAG_DAG_OP: u64 = 25;

/// Fixed `TAG_PUB_IO` base index emitted exclusively by `d_pub` (`0x1_0000..=0x1_0004`),
/// algebraically disjoint from statement `TAG_PUB_IO(0..15)` with zero collision assumptions!
pub const ROM_IO_BASE: u64 = 0x1_0000;

/// All `25` frozen `BLAKE2b-512` 16-byte `personal` domains (`0..10` `WhirDomain`, `10..25` `V7Domain`).
pub const NUM_BLAKE2B_DOMAINS: usize = 25;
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
/// Dedicated `Hop 3` full verifying-key authentication domain (`"ix/v7/vk/auth\0\0\0"`),
/// binding `v7_vk_digest_64`, FRI params, `stage_1_pinning`, `cap_height`, per-circuit
/// `(prep_h, prep_idx, num_publics)`, `has_prep`, and `prep_commit`.
pub const DOM_V7_VK_AUTH: usize = 24;

/// Exact 16-byte RFC 7693 `personal` tag for domain ID `0..25`.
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
        DOM_V7_VK_AUTH => *b"ix/v7/vk/auth\0\0\0",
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

/// One signed verifier-known boundary term `(mult, [tag, v0, ...])` entering GKR layer-0 `pub_rat`.
pub type SignedBusTuple = (i64, Vec<Val>);

/// Generic `C = 20`-column, `4`-row LSB-banked AIR + `16`-leaf `4`-ary GKR Rational LogUp
/// specification (`whir-d2-interface-spec.md` §1–§4 & §7).
pub trait AirSpec: Sync {
    /// Domain-separated public input bytes absorbed into `air_section`'s `init_seed`.
    fn pub_io_bytes(&self) -> Vec<u8>;

    /// Verifier-known signed boundary tuples `(mult, [tag, v0, ...])` whose rational sum
    /// `pub_rat = Σ mult / (α - fp(t))` must match the trace's GKR LogUp root ratio `v_num_0 / v_den_0`.
    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple>;

    /// Evaluates the combined algebraic AIR constraint residual at macro-row point `z_hi`
    /// (`len = m - 2`), banked witness evaluations `w_cur[0..4][0..20]`, and shifted
    /// predecessor evaluations `w_shift[0..40]` (`a_in[0..8], c_in[0..8], b_in[0..8], d_in[0..8],`
    /// `s_g_prev[0..4], s_b_init_prev[0..4]`).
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

/// Encodes a `Digest64` (`8` `u64` words = `16` exact `u32` limbs) as `4` `+1` `TAG_PUB_IO`
/// signed bus tuples starting at `io_base` (`whir-d2-interface-spec.md` §3.2, §4.1, §7.5).
pub fn digest64_to_pub_io_tuples(io_base: u64, d: &Digest64) -> Vec<SignedBusTuple> {
    (0..4usize)
        .map(|k| {
            let w0 = d[2 * k];
            let w1 = d[2 * k + 1];
            (
                1i64,
                vec![
                    Val::from_u64(TAG_PUB_IO),
                    Val::from_u64(io_base + k as u64),
                    Val::from_u64(w0 & 0xFFFF_FFFF),
                    Val::from_u64(w0 >> 32),
                    Val::from_u64(w1 & 0xFFFF_FFFF),
                    Val::from_u64(w1 >> 32),
                ],
            )
        })
        .collect()
}

/// Builds the mandatory Micro-VM boundary tuples (`whir-d2-interface-spec.md` §7.5):
/// - `+1` `TAG_PUB_IO(ROM_IO_BASE..+4)`: pinned `progRomDigest64`
/// - `+1` `TAG_PUB_IO(ROM_IO_BASE + 4, rom_len / 8 - 1, 0, 0, 0)`: exact ROM block count
/// - `-1` `TAG_CPU_EXEC(0, 0, 0..0)` & `+1` `TAG_CPU_EXEC(0, 0xFFFF, 0..0)`
/// - `-1` `TAG_ROM_CHAIN(0)` & `+1` `TAG_ROM_CHAIN(rom_len)`
/// - `-1` `TAG_MEM_INIT(0)` & `+1` `TAG_MEM_INIT(mem_size)`
pub fn micro_vm_boundary_tuples(
    prog_rom_digest_64: &Digest64,
    rom_len: usize,
    mem_size: usize,
) -> Vec<SignedBusTuple> {
    micro_vm_boundary_tuples_impl::<false>(prog_rom_digest_64, rom_len, mem_size)
}

/// Wide CPU boundary with up to 2^24 RAM cells. The last address is
/// `mem_size - 1`. Only the public end of the chain can equal 2^24.
pub fn micro_vm_boundary_tuples_wide(
    prog_rom_digest_64: &Digest64,
    rom_len: usize,
    mem_size: usize,
) -> Vec<SignedBusTuple> {
    micro_vm_boundary_tuples_impl::<true>(prog_rom_digest_64, rom_len, mem_size)
}

fn micro_vm_boundary_tuples_impl<const WIDE: bool>(
    prog_rom_digest_64: &Digest64,
    rom_len: usize,
    mem_size: usize,
) -> Vec<SignedBusTuple> {
    assert!(
        rom_len >= 8 && rom_len.is_multiple_of(8) && rom_len < PC_HALT_SENTINEL as usize,
        "ROM length must be a positive multiple of 8 < 65535"
    );
    let max_cells = if WIDE { 1 << 24 } else { 1 << 16 };
    assert!((1..=max_cells).contains(&mem_size), "MEM_SIZE must be in 1..={max_cells}");
    let mut out = digest64_to_pub_io_tuples(ROM_IO_BASE, prog_rom_digest_64);
    let blk_last = (rom_len / 8 - 1) as u64;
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
    // CPU execution chain boundary: `(step=0, pc=0, 0..0) -> (step=0, pc=0xFFFF, 0..0)`.
    let mut cpu_init = vec![Val::ZERO; 12];
    cpu_init[0] = Val::from_u64(TAG_CPU_EXEC);
    let mut cpu_halt = vec![Val::ZERO; 12];
    cpu_halt[0] = Val::from_u64(TAG_CPU_EXEC);
    cpu_halt[2] = Val::from_u64(PC_HALT_SENTINEL);
    out.push((-1, cpu_init));
    out.push((1, cpu_halt));

    // Acyclic ROM chain boundary: `0 -> rom_len`.
    out.push((-1, vec![Val::from_u64(TAG_ROM_CHAIN), Val::ZERO]));
    out.push((1, vec![Val::from_u64(TAG_ROM_CHAIN), Val::from_u64(rom_len as u64)]));

    // Acyclic Memory init/drain boundary: `0 -> mem_size`.
    out.push((-1, vec![Val::from_u64(TAG_MEM_INIT), Val::ZERO]));
    out.push((1, vec![Val::from_u64(TAG_MEM_INIT), Val::from_u64(mem_size as u64)]));
    out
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

/// Computes the verifier's signed boundary rational sum `pub_rat = Σ mult_i / (α - fp(t_i))`.
/// Returns `None` if any denominator vanishes.
pub fn compute_pub_io_rational_sum(
    pub_tuples: &[SignedBusTuple],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> Option<Ext5> {
    let mut acc = Ext5::ZERO;
    for (mult, tup) in pub_tuples {
        if *mult == 0 {
            continue;
        }
        debug_assert!(!tup.is_empty());
        let tag = tup[0].as_canonical_u64();
        let vals: Vec<Ext5> = tup[1..].iter().map(|&v| ext5_from_base(v)).collect();
        let fp = bus_fp(tag, &vals, beta_bus);
        let den = alpha_lu - fp;
        if den == Ext5::ZERO {
            return None;
        }
        let m_ext = if *mult >= 0 {
            ext5_from_base(Val::from_u64(*mult as u64))
        } else {
            -ext5_from_base(Val::from_u64(mult.unsigned_abs()))
        };
        acc += m_ext * den.inverse();
    }
    Some(acc)
}

/// Algebraic expression trait enabling [`eval_core_air_constraints_gen`] and
/// [`eval_core_logup_leaves_folded_gen`] to run identically over native [`Ext5`] AND
/// symbolically compile into `MicroVM` bytecode (`vm_core_air_eval`) with zero drift!
pub trait CoreExpr:
    Copy
    + core::ops::Add<Output = Self>
    + core::ops::Sub<Output = Self>
    + core::ops::Mul<Output = Self>
    + core::ops::Neg<Output = Self>
    + core::ops::AddAssign
    + core::ops::MulAssign
{
    fn c_zero() -> Self;
    fn c_one() -> Self;
    fn c_u64(v: u64) -> Self;
    fn c_may_be_nonzero(self) -> bool;
    #[inline]
    fn c_is_symbolic() -> bool {
        false
    }
}

impl CoreExpr for Ext5 {
    #[inline]
    fn c_zero() -> Self {
        Ext5::ZERO
    }
    #[inline]
    fn c_one() -> Self {
        Ext5::ONE
    }
    #[inline]
    fn c_u64(v: u64) -> Self {
        ext5_from_base(Val::from_u64(v))
    }
    #[inline]
    fn c_may_be_nonzero(self) -> bool {
        self != Ext5::ZERO
    }
}

impl CoreExpr for Val {
    #[inline]
    fn c_zero() -> Self {
        Val::ZERO
    }
    #[inline]
    fn c_one() -> Self {
        Val::ONE
    }
    #[inline]
    fn c_u64(v: u64) -> Self {
        Val::from_u64(v)
    }
    #[inline]
    fn c_may_be_nonzero(self) -> bool {
        self != Val::ZERO
    }
}

/// Generic LogUp bus fingerprint `tag + Σ_{i=0}^{r-1} beta_bus^{i+1} * vals[i]`.
#[inline]
pub fn bus_fp_gen<T: CoreExpr>(tag: u64, vals: &[T], beta_bus: T) -> T {
    let mut acc = T::c_u64(tag);
    let mut bp = beta_bus;
    for &v in vals {
        acc += bp * v;
        bp *= beta_bus;
    }
    acc
}


#[inline]
pub(crate) fn lo32_ext<T: CoreExpr>(b: &[T]) -> T {
    b[0] + T::c_u64(256) * b[1] + T::c_u64(65536) * b[2] + T::c_u64(16_777_216) * b[3]
}

#[inline]
pub(crate) fn hi32_ext<T: CoreExpr>(b: &[T]) -> T {
    b[4] + T::c_u64(256) * b[5] + T::c_u64(65536) * b[6] + T::c_u64(16_777_216) * b[7]
}

#[inline]
pub(crate) fn byte_u64(w: u64, j: usize) -> u64 {
    (w >> (8 * j)) & 0xFF
}

#[inline]
pub(crate) fn lo32_u64(w: u64) -> u64 {
    w & 0xFFFF_FFFF
}

#[inline]
pub(crate) fn hi32_u64(w: u64) -> u64 {
    w >> 32
}

/// Evaluates `eq_4(r_slot, j)` for all `j ∈ 0..16` (LSB-first).
#[inline]
pub fn eq4_table_gen<T: CoreExpr>(r_slot: &[T; 4]) -> [T; 16] {
    let mut t = [T::c_one(); 16];
    for (bit, &r) in r_slot.iter().enumerate() {
        let omr = T::c_one() - r;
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
pub(crate) fn eq_lanes<T: CoreExpr>(z_hi: &[T]) -> [T; 4] {
    let x2 = z_hi[0];
    let x3 = z_hi[1];
    let om2 = T::c_one() - x2;
    let om3 = T::c_one() - x3;
    [om2 * om3, x2 * om3, om2 * x3, x2 * x3]
}

/// Evaluates algebraic half-round `h(g) = Σ_{j=0}^{m_hi-3} 2^j z_hi[2 + j]` (strictly degree 1).
#[inline]
pub(crate) fn algebraic_h<T: CoreExpr>(z_hi: &[T]) -> T {
    let mut acc = T::c_zero();
    let mut p2 = 1u64;
    for &bit in &z_hi[2..] {
        acc += T::c_u64(p2) * bit;
        p2 <<= 1;
    }
    acc
}

/// Evaluates multilinear `(u_j(g), v_j(g), w_j(g))` for `ByteXorLut(2^16)` (`j ∈ 0..16`).
#[inline]
pub(crate) fn xor_lut_triple<T: CoreExpr>(z_hi: &[T], j: usize) -> (T, T, T) {
    let z = |idx: usize| z_hi.get(idx).copied().unwrap_or(T::c_zero());
    let mut u = T::c_zero();
    for k in 0..8usize {
        u += T::c_u64(1u64 << k) * z(4 + k);
    }
    let mut v = T::c_u64(j as u64);
    for k in 0..4usize {
        v += T::c_u64(1u64 << (4 + k)) * z(k);
    }
    let two = T::c_u64(2);
    let mut w = T::c_zero();
    for k in 0..4usize {
        let bk = z(4 + k);
        let term = if ((j >> k) & 1) == 1 {
            T::c_one() - bk
        } else {
            bk
        };
        w += T::c_u64(1u64 << k) * term;
    }
    for k in 0..4usize {
        let a = z(8 + k);
        let b = z(k);
        w += T::c_u64(1u64 << (4 + k)) * (a + b - two * a * b);
    }
    (u, v, w)
}

/// Evaluates multilinear `DomH0Lut(32)` tuple `(dom_id, h6_lo, h6_hi, h7_lo, h7_hi)` from `z_hi[0..5]`.
pub(crate) fn dom_h0_lut_tuple<T: CoreExpr>(z_hi: &[T]) -> [T; 5] {
    let mut eq5 = [T::c_one(); 32];
    for bit in 0..5usize {
        let r = z_hi.get(bit).copied().unwrap_or(T::c_zero());
        let omr = T::c_one() - r;
        let stride = 1usize << bit;
        for i in (0..stride).rev() {
            let v = eq5[i];
            eq5[i + stride] = v * r;
            eq5[i] = v * omr;
        }
    }
    let mut out = [T::c_zero(); 5];
    for (d, &w) in eq5.iter().enumerate() {
        let dom_d = if d < NUM_BLAKE2B_DOMAINS { d } else { 0 };
        let h0 = blake2b_domain_h0(dom_d);
        out[0] += w * T::c_u64(dom_d as u64);
        out[1] += w * T::c_u64(lo32_u64(h0[6]));
        out[2] += w * T::c_u64(hi32_u64(h0[6]));
        out[3] += w * T::c_u64(lo32_u64(h0[7]));
        out[4] += w * T::c_u64(hi32_u64(h0[7]));
    }
    out
}

#[inline]
pub(crate) fn comb_pair<T: CoreExpr>(n0: T, d0: T, n1: T, d1: T) -> (T, T) {
    (n0 * d1 + n1 * d0, d0 * d1)
}

#[inline]
pub(crate) fn comb_triple<T: CoreExpr>(n0: T, d0: T, n1: T, d1: T, n2: T, d2: T) -> (T, T) {
    let d12 = d1 * d2;
    let num = n0 * d12 + n1 * (d0 * d2) + n2 * (d0 * d1);
    let den = d0 * d12;
    (num, den)
}

/// Evaluates `a * b + d` in `GoldilocksExt5 = Fp[X]/(X^5 - 3)` (degree 2 in `(a, b, d)`).
#[inline]
pub(crate) fn ext5_fma_coords<T: CoreExpr>(a: &[T], b: &[T], d: &[T]) -> [T; 5] {
    let three = T::c_u64(3);
    [
        d[0] + a[0] * b[0] + three * (a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1]),
        d[1] + a[0] * b[1] + a[1] * b[0] + three * (a[2] * b[4] + a[3] * b[3] + a[4] * b[2]),
        d[2] + a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + three * (a[3] * b[4] + a[4] * b[3]),
        d[3] + a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0] + three * a[4] * b[4],
        d[4] + a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0],
    ]
}

/// Evaluates ALL algebraic constraints of `CoreChipAir` v2 (`Blake2b512Chip` + `Ext5ArithChip` +
/// `s_CpuAlu` + `s_CpuMemExt` + `s_CpuIo` + `s_Rom` + `s_Mem` + `MsgSchedule` + restricted
/// `d_merkle`/`d_pack`/`d_chain`/`d_pub` + `Carry4Lut`) batched under powers of `zeta`.
///
/// Strict individual variable degree `<= 4` in every witness column and `<= 4` in `z_hi`,
/// so `eq(tau_hi, g) * res` and `(1 - x_m) * res` have strict max degree `5`.
pub fn eval_core_air_constraints_gen<T: CoreExpr>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    zeta: T,
) -> T {
    eval_core_air_constraints_impl::<T, false>(z_hi, w_cur, w_shift, zeta)
}

/// Wide CPU constraints. The four high-byte range checks are in the
/// matching wide LogUp leaves. The remaining powers of zeta are unchanged.
pub fn eval_core_air_constraints_wide_gen<T: CoreExpr>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    zeta: T,
) -> T {
    eval_core_air_constraints_impl::<T, true>(z_hi, w_cur, w_shift, zeta)
}

fn eval_core_air_constraints_impl<T: CoreExpr, const WIDE: bool>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    zeta: T,
) -> T {
    let mut acc = T::c_zero();
    let mut zp = T::c_one();
    visit_core_constraints::<T, WIDE, false>(z_hi, w_cur, w_shift, |expr| {
        acc += zp * expr;
        zp *= zeta;
    });
    acc
}

/// Check every active algebraic constraint individually on a base-field row.
/// A trace diagnostic must also check the LogUp multiset and public boundary.
pub fn check_core_air_constraints_wide(
    z_hi: &[Val],
    w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Val; AIR_SHIFT_EVALS],
) -> bool {
    let mut valid = true;
    visit_core_constraints::<Val, true, true>(z_hi, w_cur, w_shift, |expr| {
        valid &= expr == Val::ZERO;
    });
    valid
}

fn visit_core_constraints<T: CoreExpr, const WIDE: bool, const DIRECT: bool>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    mut push: impl FnMut(T),
) {
    // Only the direct zero test can omit a group whose selector vanishes.
    // Every batched or symbolic evaluation keeps the full sequence of pushes.
    let active = |sel: T| !DIRECT || sel.c_may_be_nonzero();
    // 1. Global top-level selectors in `W[3][16..19] = (s_G, s_B_init, 0 [reserved], s_B_fin)` (deg <= 2).
    //    Dead/unauthenticated `s_E` (`W[3][18]`) is removed from `CoreChipAir` v2 and pinned to `0` (P2-1).
    let s_g = w_cur[3][16];
    let s_b_init = w_cur[3][17];
    let s_b_fin = w_cur[3][19];
    let s_top = s_g + s_b_init + s_b_fin;
    let s_t = T::c_one() - s_top;

    push(s_g * (s_g - T::c_one()));
    push(s_b_init * (s_b_init - T::c_one()));
    push(w_cur[3][18]);
    push(s_b_fin * (s_b_fin - T::c_one()));
    push(s_top * (s_top - T::c_one()));

    // 13 flat one-level one-hot `s_T` sub-selectors in `W[3][3..15]`:
    //   `3: s_CpuAlu, 4: s_CpuMemExt, 5: s_CpuIo, 6: s_Rom, 7: s_Mem,`
    //   `8..11: s_M0..s_M3, 12: d_merkle, 13: d_pack, 14: d_chain, 15: d_pub`
    let s_cpu_alu = w_cur[3][3];
    let s_cpu_me = w_cur[3][4];
    let s_cpu_io = w_cur[3][5];
    let s_rom = w_cur[3][6];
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
        s_cpu_alu, s_cpu_me, s_cpu_io, s_rom, s_mem, m0, m1, m2, m3, dm, dp, dc, du,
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

    // 2. `Blake2b512Chip` `G`-call constraints (`s_G = 1`, all deg <= 3!).
    let c_in = &w_shift[8..16];
    let s_g_prev = &w_shift[32..36];
    let s_b_init_prev = &w_shift[36..40];
    let d1 = &w_cur[0][8..16];
    let c1 = &w_cur[1][0..8];
    let c2 = &w_cur[2][8..16];
    let d2 = &w_cur[3][8..16];

    if active(s_g) {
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
    }

    // 3. `Blake2b512Chip` `B2Init` & `B2Fin` constraints (`s_B_init`, `s_B_fin`).
    let x4 = z_hi.get(2).copied().unwrap_or(T::c_zero());
    push(s_b_init * x4);
    push(s_b_fin * (T::c_one() - x4));
    // P0-1: every `s_B_fin` predecessor `(pa, pb, pc, pd)` MUST be `s_G`!
    for &sgp in s_g_prev {
        push(s_b_fin * (T::c_one() - sgp));
    }
    if active(s_b_init) {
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
    }

    if DIRECT && !s_t.c_may_be_nonzero() {
        return;
    }

    // 4. `s_Lut` `Carry4Lut` Boolean bits (`sel_lut = s_T * (1 - sub_sum)`, deg 4 -> outer 5).
    let sel_lut = s_t * (T::c_one() - sub_sum);
    if active(sel_lut) {
        for &bk in w_cur[1].iter().take(8) {
            push(sel_lut * bk * (bk - T::c_one()));
        }
    }

    // 6. Shared `s_CPU` header (`W[1][0..19]`) across `s_CpuAlu | s_CpuMemExt | s_CpuIo`:
    let s_cpu = s_cpu_alu + s_cpu_me + s_cpu_io;
    let sel_cpu = s_t * s_cpu;
    let step = w_cur[1][0];
    let pc = w_cur[1][1];
    let r = &w_cur[1][2..6];
    let pc_next = w_cur[1][6];
    let r_next = &w_cur[1][7..11];
    let step_next = w_cur[1][11];
    let step_b = &w_cur[1][12..15];
    let op = w_cur[1][15];
    let a0 = w_cur[1][16];
    let a1 = w_cur[1][17];
    let a2 = w_cur[1][18];
    let imm = w_cur[1][19];
    if WIDE {
        push(T::c_zero());
    } else {
        push(sel_cpu * (step - (step_b[0] + T::c_u64(256) * step_b[1] + T::c_u64(65536) * step_b[2])));
    }

    // 6a. `s_CpuAlu` (`W[3][3] = 1`, `op = 0..9`):
    let sel_alu = s_t * s_cpu_alu;
    if active(sel_alu) {
        let alu_e_cur = &w_cur[0][0..5];
        let alu_e_next = &w_cur[0][5..10];
        let alu_oh = &w_cur[0][10..20];
        let mut alu_oh_sum = T::c_zero();
        let mut alu_op_val = T::c_zero();
        for (k, &ok) in alu_oh.iter().enumerate() {
            push(sel_alu * ok * (ok - T::c_one()));
            alu_oh_sum += ok;
            alu_op_val += T::c_u64(k as u64) * ok;
        }
        push(sel_alu * (alu_oh_sum - T::c_one()));
        push(sel_alu * (op - alu_op_val));

        let oh = &w_cur[2][0..4];
        let v_sel = w_cur[2][4];
        let eq_f = w_cur[2][5];
        let inv_diff = w_cur[2][6];
        let w_bpc = w_cur[2][7];
        let prod = w_cur[2][8];
        let lin_res = w_cur[2][9];
        let jmp_tgt = w_cur[2][10];
        let r3_jmp = w_cur[2][11];
        let mov_r = &w_cur[2][12..16];

        let mut oh_sum = T::c_zero();
        for (k, &ok) in oh.iter().enumerate() {
            push(sel_alu * ok * (ok - T::c_one()));
            push(sel_alu * ok * (v_sel - r[k]));
            push(sel_alu * (mov_r[k] - (ok * r[0] + (T::c_one() - ok) * r[k])));
            oh_sum += ok;
        }
        push(sel_alu * (oh_sum - T::c_one()));
        push(sel_alu * (a0 - (oh[1] + T::c_u64(2) * oh[2] + T::c_u64(3) * oh[3])));
        push(sel_alu * eq_f * (eq_f - T::c_one()));
        push(sel_alu * eq_f * (r[0] - v_sel));
        push(sel_alu * ((T::c_one() - eq_f) - (r[0] - v_sel) * inv_diff));
        push(sel_alu * (w_bpc - (eq_f * imm + (T::c_one() - eq_f) * (pc + T::c_one()))));
        push(sel_alu * (prod - r[0] * v_sel));
        push(sel_alu * (lin_res - (a1 * r[0] + a2 * v_sel + imm)));
        push(sel_alu * (jmp_tgt - ((T::c_one() - a2) * imm + a2 * r[3])));
        push(sel_alu * (r3_jmp - ((T::c_one() - a1) * r[3] + a1 * (pc + T::c_one()))));

        // Exact per-op transitions on `s_CpuAlu` (`op = 0..9`, all witness deg <= 4):
        let alu_keep_r0 = alu_oh[4] + alu_oh[5] + alu_oh[6] + alu_oh[8];
        let alu_keep_r12 = alu_oh[0]
            + alu_oh[1]
            + alu_oh[2]
            + alu_oh[4]
            + alu_oh[5]
            + alu_oh[6]
            + alu_oh[7]
            + alu_oh[8];
        let alu_keep_r3 =
            alu_oh[0] + alu_oh[1] + alu_oh[2] + alu_oh[4] + alu_oh[5] + alu_oh[7] + alu_oh[8];
        let alu_keep_e = T::c_one() - alu_oh[8] - alu_oh[9];
        let alu_pc_inc = alu_oh[0] + alu_oh[1] + alu_oh[2] + alu_oh[3] + alu_oh[7] + alu_oh[8];

        push(sel_alu * alu_keep_r0 * (r_next[0] - r[0]));
        push(sel_alu * alu_keep_r12 * (r_next[1] - r[1]));
        push(sel_alu * alu_keep_r12 * (r_next[2] - r[2]));
        push(sel_alu * alu_keep_r3 * (r_next[3] - r[3]));
        for k in 0..5usize {
            push(sel_alu * alu_keep_e * (alu_e_next[k] - alu_e_cur[k]));
        }
        push(sel_alu * alu_pc_inc * (pc_next - (pc + T::c_one())));
        push(sel_alu * (T::c_one() - alu_oh[9]) * (step_next - (step + T::c_one())));

        push(sel_alu * alu_oh[0] * (r_next[0] - lin_res));
        push(sel_alu * alu_oh[1] * (r_next[0] - (r[0] - v_sel + imm)));
        push(sel_alu * alu_oh[2] * (r_next[0] - (prod + imm)));
        for k in 0..4usize {
            push(sel_alu * alu_oh[3] * (r_next[k] - mov_r[k]));
        }
        push(sel_alu * alu_oh[4] * (pc_next - w_bpc));
        push(sel_alu * alu_oh[5] * (pc_next - (imm + pc + T::c_one() - w_bpc)));
        push(sel_alu * alu_oh[6] * (pc_next - jmp_tgt));
        push(sel_alu * alu_oh[6] * (r_next[3] - r3_jmp));
        // `alu_oh[9]` = `HALT_ACCEPT`: asserts `r[0] == 1`, transitions to `(0, 0xFFFF, 0..0)`!
        push(sel_alu * alu_oh[9] * (r[0] - T::c_one()));
        push(sel_alu * alu_oh[9] * (pc_next - T::c_u64(PC_HALT_SENTINEL)));
        push(sel_alu * alu_oh[9] * step_next);
        for &rn in r_next.iter() {
            push(sel_alu * alu_oh[9] * rn);
        }
        for &en in alu_e_next.iter() {
            push(sel_alu * alu_oh[9] * en);
        }
    }

    // 6b. `s_CpuMemExt` (`W[3][4] = 1`, `op = 10..17`, Bank-0 inline `T` FMA + 5-`Fp` `TAG_MEM`):
    let sel_me = s_t * s_cpu_me;
    if active(sel_me) {
        let fa = &w_cur[0][0..5];
        let fb = &w_cur[0][5..10];
        let fd = &w_cur[0][10..15];
        let fo = &w_cur[0][15..20];
        let me_fma = ext5_fma_coords(fa, fb, fd);
        for k in 0..5usize {
            push(sel_me * (fo[k] - me_fma[k]));
        }
        push(sel_me * (pc_next - (pc + T::c_one())));
        push(sel_me * (step_next - (step + T::c_one())));
        push(sel_me * (r_next[1] - r[1]));
        push(sel_me * (r_next[2] - r[2]));
        push(sel_me * (r_next[3] - r[3]));
        push(sel_me * a1 * (a1 - T::c_one()));

        let me_e_cur = &w_cur[2][0..5];
        let mem_prev_ts = w_cur[2][5];
        let dt_b = &w_cur[2][6..9];
        let me_oh = &w_cur[2][9..17];
        let limb_oh = [
            w_cur[2][17],
            w_cur[2][18],
            w_cur[2][19],
            w_cur[3][1],
            w_cur[3][2],
        ];
        let e_sel = w_cur[3][0];

        let mut me_oh_sum = T::c_zero();
        let mut me_op_val = T::c_u64(10);
        for (k, &ok) in me_oh.iter().enumerate() {
            push(sel_me * ok * (ok - T::c_one()));
            me_oh_sum += ok;
            if k > 0 {
                me_op_val += T::c_u64(k as u64) * ok;
            }
        }
        push(sel_me * (me_oh_sum - T::c_one()));
        push(sel_me * (op - me_op_val));

        let mut limb_sum = T::c_zero();
        let mut limb_idx = T::c_zero();
        for (k, &lk) in limb_oh.iter().enumerate() {
            push(sel_me * lk * (lk - T::c_one()));
            push(sel_me * lk * (e_sel - me_e_cur[k]));
            limb_sum += lk;
            limb_idx += T::c_u64(k as u64) * lk;
        }
        push(sel_me * (limb_sum - T::c_one()));
        push(sel_me * (a0 - limb_idx));

        let c_mem_en = me_oh[0] + me_oh[1] + me_oh[2] + me_oh[3] + me_oh[4];
        if WIDE {
            push(T::c_zero());
        } else {
            push(
                sel_me
                    * c_mem_en
                    * ((step - mem_prev_ts)
                        - (dt_b[0] + T::c_u64(256) * dt_b[1] + T::c_u64(65536) * dt_b[2])),
            );
        }

        // `r_next[0]` on `s_CpuMemExt`:
        let me_keep_r0 = T::c_one() - me_oh[0] - me_oh[7];
        push(sel_me * me_keep_r0 * (r_next[0] - r[0]));
        push(sel_me * me_oh[0] * (r_next[0] - fb[0]));
        push(sel_me * me_oh[7] * (r_next[0] - e_sel));

        // `fa, fb, fd` bindings for `op = 10..17`:
        let fa_zero = me_oh[0] + me_oh[1] + me_oh[7];
        let fa_e = me_oh[2] + me_oh[5] + me_oh[6];
        let fd_e = me_oh[1] + me_oh[3] + me_oh[4] + me_oh[7];
        let fd_zero = me_oh[2] + me_oh[5];
        for k in 0..5usize {
            push(sel_me * fa_zero * fa[k]);
            push(sel_me * fa_e * (fa[k] - me_e_cur[k]));
            push(sel_me * me_oh[3] * (fa[k] - if k == 0 { T::c_one() } else { T::c_zero() }));
            push(sel_me * me_oh[4] * (fa[k] - if k == 0 { -T::c_one() } else { T::c_zero() }));

            push(sel_me * me_oh[5] * (fb[k] - if k == 0 { r[0] } else { T::c_zero() }));
            push(sel_me * me_oh[6] * (fb[k] - if k == 1 { a1 } else { T::c_zero() }));
            push(sel_me * me_oh[7] * fb[k]);

            push(sel_me * me_oh[0] * (fd[k] - fb[k]));
            push(sel_me * fd_e * (fd[k] - me_e_cur[k]));
            push(sel_me * fd_zero * fd[k]);
            push(sel_me * me_oh[6] * (fd[k] - if k == 0 { r[0] } else { T::c_zero() }));
        }
    }

    // 6c. `s_CpuIo` (`W[3][5] = 1`, `op = 18..25`):
    let sel_io = s_t * s_cpu_io;
    if active(sel_io) {
        let io_oh = &w_cur[2][0..8];
        let mut io_sum = T::c_zero();
        let mut io_op_val = T::c_u64(18);
        for (k, &ok) in io_oh.iter().enumerate() {
            push(sel_io * ok * (ok - T::c_one()));
            io_sum += ok;
            if k > 0 {
                io_op_val += T::c_u64(k as u64) * ok;
            }
        }
        push(sel_io * (io_sum - T::c_one()));
        push(sel_io * (op - io_op_val));
        push(sel_io * (pc_next - (pc + T::c_one())));
        push(sel_io * (step_next - (step + T::c_one())));
        let io_keep_r01 = io_oh[1] + io_oh[2] + io_oh[3] + io_oh[4] + io_oh[5];
        let io_keep_r23 = io_keep_r01 + io_oh[7];
        push(sel_io * io_keep_r01 * (r_next[0] - r[0]));
        push(sel_io * io_keep_r01 * (r_next[1] - r[1]));
        push(sel_io * io_keep_r23 * (r_next[2] - r[2]));
        push(sel_io * io_keep_r23 * (r_next[3] - r[3]));
    }

    // 7. `s_Rom` (`W[3][6] = 1`): authenticated read-only ROM (`pc < 2^16`, `slot ∈ 0..7`, `< p` imm).
    let sel_rom = s_t * s_rom;
    if active(sel_rom) {
        let rom_pc = w_cur[0][0];
        let rom_pc_b0 = w_cur[0][1];
        let rom_pc_b1 = w_cur[0][2];
        let rom_blk = w_cur[0][4];
        let rom_slot = w_cur[0][5];
        let rom_sb0 = w_cur[0][6];
        let rom_sb1 = w_cur[0][7];
        let rom_sb2 = w_cur[0][8];
        push(sel_rom * (rom_pc - (rom_pc_b0 + T::c_u64(256) * rom_pc_b1)));
        push(sel_rom * (rom_pc - (T::c_u64(8) * rom_blk + rom_slot)));
        push(sel_rom * rom_sb0 * (rom_sb0 - T::c_one()));
        push(sel_rom * rom_sb1 * (rom_sb1 - T::c_one()));
        push(sel_rom * rom_sb2 * (rom_sb2 - T::c_one()));
        push(sel_rom * (rom_slot - (rom_sb0 + T::c_u64(2) * rom_sb1 + T::c_u64(4) * rom_sb2)));
        let rom_imm_lo = lo32_ext(&w_cur[1][0..8]);
        let rom_imm_hi = hi32_ext(&w_cur[1][0..8]);
        let rom_inv_d = w_cur[1][8];
        let rom_chk = w_cur[1][9];
        push(sel_rom * ((max_u32 - rom_imm_hi) * rom_inv_d - rom_chk));
        push(sel_rom * rom_imm_lo * (T::c_one() - rom_chk));
    }

    // 8. Acyclic offline memory. The wide mode checks the high bytes in LogUp.
    let sel_mem = s_t * s_mem;
    let m_addr = w_cur[0][0];
    let m_ab0 = w_cur[0][1];
    let m_ab1 = w_cur[0][2];
    let m_fts = w_cur[0][3];
    let m_fb0 = w_cur[0][4];
    let m_fb1 = w_cur[0][5];
    let m_fb2 = w_cur[0][6];
    if WIDE {
        push(T::c_zero());
        push(T::c_zero());
    } else {
        push(sel_mem * (m_addr - (m_ab0 + T::c_u64(256) * m_ab1)));
        push(sel_mem * (m_fts - (m_fb0 + T::c_u64(256) * m_fb1 + T::c_u64(65536) * m_fb2)));
    }

    // 9. `d_merkle` (`W[3][12] = 1`): `is_v7 ∈ {0, 1}`.
    let sel_dm = s_t * dm;
    let is_v7_dom = w_cur[2][3];
    push(sel_dm * is_v7_dom * (is_v7_dom - T::c_one()));

    // 10. `d_pack` (`W[3][13] = 1`, strictly RPC-authorized by `TAG_PACK_CALL`, `mode ∈ 0..4`):
    let sel_dp = s_t * dp;
    if active(sel_dp) {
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

        // Exact RPC input/output bindings per `mode_oh[0..4]` (all deg <= 4):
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
        // `mode = 4` (`B2_FEED_U32_PAIR`): `(in0, in1, out0, out1, extra) = (lo0, hi0, lo1, hi1, pair_id)`.
        push(sel_dp * dp_moh[4] * (dp_in0 - dp_lo0));
        push(sel_dp * dp_moh[4] * (dp_in1 - dp_hi0));
        push(sel_dp * dp_moh[4] * (dp_out0 - dp_lo1));
        push(sel_dp * dp_moh[4] * (dp_out1 - dp_hi1));
        push(sel_dp * dp_moh[4] * (dp_extra - dp_pair_id));
    }

    // 11. `d_chain` (`W[3][14] = 1`): ROM hash-chain (`is_rom_blk = 1`) OR RPC `B2_COMPRESS_INIT` / `B2_FEED_STATE`.
    let sel_dc = s_t * dc;
    if active(sel_dc) {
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
        // Mutually exclusive: either `has_b2_in == 1` OR `has_state_msg == 1` (not both).
        push(sel_dc * dc_has_b2_in * dc_has_state_msg);
        push(sel_dc * (T::c_one() - dc_has_b2_in) * dc_is_first);
        push(sel_dc * (T::c_one() - dc_has_b2_in) * dc_is_rom_blk);
        // `is_rom_first == is_rom_blk * is_first` at degree 2:
        push(sel_dc * dc_is_rom_first * (T::c_one() - dc_is_rom_blk));
        push(sel_dc * dc_is_rom_first * (T::c_one() - dc_is_first));
        push(sel_dc * (dc_is_rom_blk - dc_is_rom_first) * dc_is_first);
        // ROM block constraints (`t_lo = 128*(blk+1)`, `f0 = rom_is_last`, `dom_id = 0`, `blk=0` iff `is_first`):
        push(sel_dc * (T::c_one() - dc_is_rom_blk) * dc_rom_blk_idx);
        push(sel_dc * dc_is_first * dc_rom_blk_idx);
        push(sel_dc * dc_is_rom_blk * (dc_t_lo - T::c_u64(128) * (dc_rom_blk_idx + T::c_one())));
        push(sel_dc * dc_is_rom_blk * (dc_f0 - dc_rom_is_last));
        push(sel_dc * dc_is_rom_blk * dc_dom_id); // `DOM_WHIR_TX_INIT == 0`!
        // `dom_or_hprev` selector for `TAG_B2_CALL`:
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
    }

    // 12. `d_pub` (`W[3][15] = 1`): RESTRICTED EXCLUSIVELY to `progRomDigest64` (`from_b2_out=1`
    //     unconditional in leaves, no flags needed, zero unconstrained bypass!).
    let _ = du;
}

/// Evaluates all `16` rational LogUp leaves `(N_j, D_j)` for `CoreChipAir` v2.
///
/// Every `(N_j, D_j)` has strict individual variable degree `<= 4` in every `z_hi[i]` and `<= 4`
/// in `(w_cur, w_shift)` → outer sumcheck degree `<= 5` across both spatial and ZK `x_m` rounds.
pub fn eval_core_16_logup_leaves_gen<T: CoreExpr>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
) -> ([T; LOGUP_LEAVES_PER_MACRO], [T; LOGUP_LEAVES_PER_MACRO]) {
    eval_core_16_logup_leaves_impl::<T, false>(z_hi, w_cur, w_shift, alpha_lu, beta_bus)
}

/// Wide CPU leaves use a fourth byte for steps, enabled memory deltas
/// and final timestamps, and a third byte for the memory row address.
///
/// Each extra byte is determined by the full value and its checked low
/// bytes. Under exact bus balance, an enabled `TAG_XOR(hi,0,hi)` lookup
/// requires hi in 0..=255. The resulting decomposition is unique since
/// 2^32 is smaller than the Goldilocks modulus. A non-halting step must
/// have a matching successor, so step 2^32-1 can only halt. Every memory
/// timestamp consumed then comes from zero or a previous step plus one.
/// A negative step difference wraps to at least p - 2^32, outside the
/// allowed range. Thus prev_ts <= step and new_ts = step + 1 > prev_ts.
/// The 24-bit initialization chain ends at the exact public RAM size.
pub fn eval_core_16_logup_leaves_wide_gen<T: CoreExpr>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
) -> ([T; LOGUP_LEAVES_PER_MACRO], [T; LOGUP_LEAVES_PER_MACRO]) {
    eval_core_16_logup_leaves_impl::<T, true>(z_hi, w_cur, w_shift, alpha_lu, beta_bus)
}

#[inline]
fn upper_byte_32<T: CoreExpr>(full: T, bytes: &[T]) -> T {
    let low = bytes[0] + T::c_u64(256) * bytes[1] + T::c_u64(65536) * bytes[2];
    (full - low) * T::c_u64(INV_2_24_U64)
}

fn eval_core_16_logup_leaves_impl<T: CoreExpr, const WIDE: bool>(
    z_hi: &[T],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
) -> ([T; LOGUP_LEAVES_PER_MACRO], [T; LOGUP_LEAVES_PER_MACRO]) {
    let s_g = w_cur[3][16];
    let s_b_init = w_cur[3][17];
    let s_b_fin = w_cur[3][19];
    let s_t = T::c_one() - s_g - s_b_init - s_b_fin;

    let s_cpu_alu = w_cur[3][3];
    let s_cpu_me = w_cur[3][4];
    let s_cpu_io = w_cur[3][5];
    let s_rom = w_cur[3][6];
    let s_mem = w_cur[3][7];
    let m0 = w_cur[3][8];
    let m1 = w_cur[3][9];
    let m2 = w_cur[3][10];
    let m3 = w_cur[3][11];
    let dm = w_cur[3][12];
    let dp = w_cur[3][13];
    let dc = w_cur[3][14];
    let du = w_cur[3][15];
    let sub_sum =
        s_cpu_alu + s_cpu_me + s_cpu_io + s_rom + s_mem + m0 + m1 + m2 + m3 + dm + dp + dc + du;

    let sel_lut = s_t * (T::c_one() - sub_sum);
    let sel_alu = s_t * s_cpu_alu;
    let sel_me = s_t * s_cpu_me;
    let sel_io = s_t * s_cpu_io;
    let sel_rom = s_t * s_rom;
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
    let mut acc_leaf = |slot: usize, sel: T, n: T, d: T| {
        out_n[slot] += sel * n;
        out_d[slot] += sel * d;
    };
    let den_fp = |tag: u64, vals: &[T]| alpha_lu - bus_fp_gen(tag, vals, beta_bus);

    // ------------------------------------------------------------------------
    // A. `s_G = 1` (`34` terms: 13 pairs + 2 triples + 1 pair)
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
            acc_leaf(slot, s_g, n, d);
        }
        let (n13, d13) = comb_triple(T::c_one(), xor_d[26], T::c_one(), xor_d[27], T::c_one(), xor_d[28]);
        acc_leaf(13, s_g, n13, d13);
        let (n14, d14) = comb_triple(T::c_one(), xor_d[29], T::c_one(), xor_d[30], T::c_one(), xor_d[31]);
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
        let (n15, d15) = comb_pair(T::c_one(), d_c4, T::c_one(), d_mp);
        acc_leaf(15, s_g, n15, d15);
    }

    // ------------------------------------------------------------------------
    // B. `s_B_fin = 1` (`35` terms: 13 pairs + 3 triples)
    // ------------------------------------------------------------------------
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
            acc_leaf(slot, s_b_fin, n, d);
        }
        let (n13, d13) = comb_triple(T::c_one(), xor_d[26], T::c_one(), xor_d[27], T::c_one(), xor_d[28]);
        acc_leaf(13, s_b_fin, n13, d13);
        let (n14, d14) = comb_triple(T::c_one(), xor_d[29], T::c_one(), xor_d[30], T::c_one(), xor_d[31]);
        acc_leaf(14, s_b_fin, n14, d14);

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
        acc_leaf(15, s_b_fin, n15, d15);
    }

    // ------------------------------------------------------------------------
    // C. `s_B_init = 1`
    // ------------------------------------------------------------------------
    if s_b_init.c_may_be_nonzero() {
        let t_lo_bytes = &w_cur[0][0..4];
        let t_lo_u32 = lo32_ext(t_lo_bytes);
        let f0 = w_cur[0][4];
        for slot in 0..4usize {
            let d0 = den_fp(TAG_XOR, &[a2[2 * slot], T::c_zero(), a2[2 * slot]]);
            let d1 = den_fp(TAG_XOR, &[a2[2 * slot + 1], T::c_zero(), a2[2 * slot + 1]]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(slot, s_b_init, n, d);
        }
        for r in 0..4usize {
            let iv4_r = T::c_u64(byte_u64(BLAKE2B_IV[4], r));
            let d = den_fp(TAG_XOR, &[iv4_r, t_lo_bytes[r], d2[r]]);
            acc_leaf(4 + r, s_b_init, eq_l[1], d);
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
        acc_leaf(8, s_b_init, n8, d8);

        let d_hc0 = den_fp(TAG_B2_HCARRY, &[h_g, lane, T::c_zero(), lo32_ext(a2), hi32_ext(a2)]);
        let d_hc1 = den_fp(TAG_B2_HCARRY, &[h_g, lane_p1, T::c_one(), lo32_ext(b2), hi32_ext(b2)]);
        let (n9, d9) = comb_pair(-T::c_one(), d_hc0, -T::c_one(), d_hc1);
        acc_leaf(9, s_b_init, n9, d9);
        for slot in 10..16usize {
            acc_leaf(slot, s_b_init, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // E. `s_Lut` (`ByteXorLut(2^16)` + `DomH0Lut(32)` + `Carry4Lut(81)`; dead `s_E` & `ConstExt5Lut` removed!)
    // ------------------------------------------------------------------------
    if sel_lut.c_may_be_nonzero() {
        for (j, &mx) in w_cur[0].iter().enumerate().take(14) {
            let (u, v, w) = xor_lut_triple(z_hi, j);
            let d = den_fp(TAG_XOR, &[u, v, w]);
            acc_leaf(j, sel_lut, -mx, d);
        }
        {
            let (u, v, w) = xor_lut_triple(z_hi, 14);
            let dx = den_fp(TAG_XOR, &[u, v, w]);
            let dom_t = dom_h0_lut_tuple(z_hi);
            let d_dom = den_fp(TAG_V7_CIRC, &[T::c_zero(), dom_t[0], dom_t[1], dom_t[2], dom_t[3], dom_t[4]]);
            let (n, d) = comb_pair(-w_cur[0][14], dx, -w_cur[1][9], d_dom);
            acc_leaf(14, sel_lut, n, d);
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
            acc_leaf(15, sel_lut, n, d);
        }
    }

    // Shared `s_CPU` header fields for F/G/H (`W[1][0..19]`):
    let step = w_cur[1][0];
    let pc = w_cur[1][1];
    let r = &w_cur[1][2..6];
    let pc_next = w_cur[1][6];
    let r_next = &w_cur[1][7..11];
    let step_next = w_cur[1][11];
    let step_b = &w_cur[1][12..15];
    let op = w_cur[1][15];
    let a0 = w_cur[1][16];
    let a1_i = w_cur[1][17];
    let a2_i = w_cur[1][18];
    let imm = w_cur[1][19];

    // ------------------------------------------------------------------------
    // F. `s_CpuAlu` (`W[3][3] = 1`)
    // ------------------------------------------------------------------------
    if sel_alu.c_may_be_nonzero() {
        let ec = &w_cur[0][0..5];
        let en = &w_cur[0][5..10];
        let d_cur = den_fp(
            TAG_CPU_EXEC,
            &[step, pc, r[0], r[1], r[2], r[3], ec[0], ec[1], ec[2], ec[3], ec[4]],
        );
        let d_nxt = den_fp(
            TAG_CPU_EXEC,
            &[
                step_next, pc_next, r_next[0], r_next[1], r_next[2], r_next[3], en[0], en[1],
                en[2], en[3], en[4],
            ],
        );
        let (n0, d0) = comb_pair(-T::c_one(), d_cur, T::c_one(), d_nxt);
        acc_leaf(0, sel_alu, n0, d0);

        let d_rom = den_fp(TAG_ROM, &[pc, op, a0, a1_i, a2_i, imm]);
        let d_sb0 = den_fp(TAG_XOR, &[step_b[0], T::c_zero(), step_b[0]]);
        let (n1, d1_l) = comb_pair(T::c_one(), d_rom, T::c_one(), d_sb0);
        acc_leaf(1, sel_alu, n1, d1_l);

        let d_sb1 = den_fp(TAG_XOR, &[step_b[1], T::c_zero(), step_b[1]]);
        let d_sb2 = den_fp(TAG_XOR, &[step_b[2], T::c_zero(), step_b[2]]);
        let (n2, d2_l) = comb_pair(T::c_one(), d_sb1, T::c_one(), d_sb2);
        acc_leaf(2, sel_alu, n2, d2_l);

        for slot in 3..16usize {
            acc_leaf(slot, sel_alu, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // G. `s_CpuMemExt` (`W[3][4] = 1`)
    // ------------------------------------------------------------------------
    if sel_me.c_may_be_nonzero() {
        let fb = &w_cur[0][5..10];
        let fo = &w_cur[0][15..20];
        let ec = &w_cur[2][0..5];
        let mem_prev_ts = w_cur[2][5];
        let dt_b = &w_cur[2][6..9];
        let me_oh = &w_cur[2][9..17];
        let c_mem_en = me_oh[0] + me_oh[1] + me_oh[2] + me_oh[3] + me_oh[4];
        let c_mem_wr = me_oh[1];
        let addr = r[1] + imm;

        let d_cur = den_fp(
            TAG_CPU_EXEC,
            &[step, pc, r[0], r[1], r[2], r[3], ec[0], ec[1], ec[2], ec[3], ec[4]],
        );
        let d_nxt = den_fp(
            TAG_CPU_EXEC,
            &[
                step_next, pc_next, r_next[0], r_next[1], r_next[2], r_next[3], fo[0], fo[1],
                fo[2], fo[3], fo[4],
            ],
        );
        let (n0, d0) = comb_pair(-T::c_one(), d_cur, T::c_one(), d_nxt);
        acc_leaf(0, sel_me, n0, d0);

        let d_rom = den_fp(TAG_ROM, &[pc, op, a0, a1_i, a2_i, imm]);
        let d_sb0 = den_fp(TAG_XOR, &[step_b[0], T::c_zero(), step_b[0]]);
        let (n1, d1_l) = comb_pair(T::c_one(), d_rom, T::c_one(), d_sb0);
        acc_leaf(1, sel_me, n1, d1_l);

        let d_sb1 = den_fp(TAG_XOR, &[step_b[1], T::c_zero(), step_b[1]]);
        let d_sb2 = den_fp(TAG_XOR, &[step_b[2], T::c_zero(), step_b[2]]);
        let (n2, d2_l) = comb_pair(T::c_one(), d_sb1, T::c_one(), d_sb2);
        acc_leaf(2, sel_me, n2, d2_l);

        let d_mold = den_fp(TAG_MEM, &[addr, mem_prev_ts, fb[0], fb[1], fb[2], fb[3], fb[4]]);
        acc_leaf(3, sel_me, -c_mem_en, d_mold);

        let ts_new = step + T::c_one();
        let d_mld = den_fp(TAG_MEM, &[addr, ts_new, fb[0], fb[1], fb[2], fb[3], fb[4]]);
        let d_mst = den_fp(TAG_MEM, &[addr, ts_new, ec[0], ec[1], ec[2], ec[3], ec[4]]);
        let (n4, d4) = comb_pair(c_mem_en - c_mem_wr, d_mld, c_mem_wr, d_mst);
        acc_leaf(4, sel_me, n4, d4);

        let d_db0 = den_fp(TAG_XOR, &[dt_b[0], T::c_zero(), dt_b[0]]);
        let d_db1 = den_fp(TAG_XOR, &[dt_b[1], T::c_zero(), dt_b[1]]);
        let (n5, d5) = comb_pair(c_mem_en, d_db0, c_mem_en, d_db1);
        acc_leaf(5, sel_me, n5, d5);

        let d_db2 = den_fp(TAG_XOR, &[dt_b[2], T::c_zero(), dt_b[2]]);
        acc_leaf(6, sel_me, c_mem_en, d_db2);

        for slot in 7..16usize {
            acc_leaf(slot, sel_me, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // H. `s_CpuIo` (`W[3][5] = 1`)
    // ------------------------------------------------------------------------
    if sel_io.c_may_be_nonzero() {
        let ec = &w_cur[0][0..5];
        let io_oh = &w_cur[2][0..8];

        let d_cur = den_fp(
            TAG_CPU_EXEC,
            &[step, pc, r[0], r[1], r[2], r[3], ec[0], ec[1], ec[2], ec[3], ec[4]],
        );
        let d_nxt = den_fp(
            TAG_CPU_EXEC,
            &[
                step_next, pc_next, r_next[0], r_next[1], r_next[2], r_next[3], ec[0], ec[1],
                ec[2], ec[3], ec[4],
            ],
        );
        let (n0, d0) = comb_pair(-T::c_one(), d_cur, T::c_one(), d_nxt);
        acc_leaf(0, sel_io, n0, d0);

        let d_rom = den_fp(TAG_ROM, &[pc, op, a0, a1_i, a2_i, imm]);
        let d_sb0 = den_fp(TAG_XOR, &[step_b[0], T::c_zero(), step_b[0]]);
        let (n1, d1_l) = comb_pair(T::c_one(), d_rom, T::c_one(), d_sb0);
        acc_leaf(1, sel_io, n1, d1_l);

        let d_sb1 = den_fp(TAG_XOR, &[step_b[1], T::c_zero(), step_b[1]]);
        let d_sb2 = den_fp(TAG_XOR, &[step_b[2], T::c_zero(), step_b[2]]);
        let (n2, d2_l) = comb_pair(T::c_one(), d_sb1, T::c_one(), d_sb2);
        acc_leaf(2, sel_io, n2, d2_l);

        // `j=3`: `op=18` `READ_PUB_IO`
        let d_pub_io = den_fp(TAG_PUB_IO, &[r[1] + imm, r_next[0], r_next[1], r_next[2], r_next[3]]);
        acc_leaf(3, sel_io, io_oh[0], d_pub_io);
        // `j=4`: `op=19` `B2_COMPRESS_INIT`
        let d_b2_c = den_fp(TAG_B2_CALL, &[step, r[0], r[1], r[2], a1_i, r[3]]);
        acc_leaf(4, sel_io, io_oh[1], d_b2_c);
        // `j=5`: `op=20` `B2_MERKLE_NODE`
        let d_b2_m = den_fp(TAG_B2_MERKLE_CALL, &[step, r[0], r[1], r[2], a1_i]);
        acc_leaf(5, sel_io, io_oh[2], d_b2_m);
        // `j=6`: `op=21` `B2_FEED_VAL_PAIR`
        let d_pk_v = den_fp(TAG_PACK_CALL, &[step, T::c_zero(), r[1], r[2], r[0], T::c_zero(), T::c_zero()]);
        acc_leaf(6, sel_io, io_oh[3], d_pk_v);
        // `j=7`: `op=22` `B2_FEED_U32_PAIR`
        let d_pk_u = den_fp(TAG_PACK_CALL, &[step, T::c_u64(4), r[0], r[1], r[2], r[3], ec[0]]);
        acc_leaf(7, sel_io, io_oh[4], d_pk_u);
        // `j=8`: `op=23` `B2_FEED_STATE`
        let d_pk_s = den_fp(TAG_PACK_CALL, &[step, T::c_u64(5), r[0], r[1], T::c_zero(), T::c_zero(), T::c_zero()]);
        acc_leaf(8, sel_io, io_oh[5], d_pk_s);
        // `j=9`: `op=24` `B2_READ_OUT_LANE`
        let d_b2_o = den_fp(TAG_B2_OUT, &[r[0], a1_i, r_next[0], r_next[1], r_next[2], r_next[3]]);
        acc_leaf(9, sel_io, io_oh[6], d_b2_o);
        // `j=10`: `op=25` `SPLIT_U64`
        let d_pk_sp = den_fp(TAG_PACK_CALL, &[step, a1_i, r[0], T::c_zero(), r_next[0], r_next[1], T::c_zero()]);
        acc_leaf(10, sel_io, io_oh[7], d_pk_sp);

        for slot in 11..16usize {
            acc_leaf(slot, sel_io, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // I. `s_Rom` (`W[3][6] = 1`): acyclic ROM chain + `BLAKE2b` auth + `TAG_U64_PACK` + `TAG_ROM`
    // ------------------------------------------------------------------------
    if sel_rom.c_may_be_nonzero() {
        let rom_pc = w_cur[0][0];
        let rom_pc_b0 = w_cur[0][1];
        let rom_pc_b1 = w_cur[0][2];
        let rom_h_blk = w_cur[0][3];
        let rom_blk = w_cur[0][4];
        let rom_slot = w_cur[0][5];
        let rom_op = w_cur[0][9];
        let rom_a0 = w_cur[0][10];
        let rom_a1 = w_cur[0][11];
        let rom_a2 = w_cur[0][12];
        let mult_rom = w_cur[0][13];
        let ib = &w_cur[1][0..8];

        let xor_bytes = [
            rom_pc_b0, rom_pc_b1, rom_op, rom_a0, rom_a1, rom_a2, ib[0], ib[1], ib[2], ib[3],
            ib[4], ib[5], ib[6], ib[7],
        ];
        for slot in 0..7usize {
            let b0 = xor_bytes[2 * slot];
            let b1 = xor_bytes[2 * slot + 1];
            let d0 = den_fp(TAG_XOR, &[b0, T::c_zero(), b0]);
            let d1 = den_fp(TAG_XOR, &[b1, T::c_zero(), b1]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(slot, sel_rom, n, d);
        }

        let d_rc0 = den_fp(TAG_ROM_CHAIN, &[rom_pc]);
        let d_rc1 = den_fp(TAG_ROM_CHAIN, &[rom_pc + T::c_one()]);
        let (n7, d7) = comb_pair(-T::c_one(), d_rc0, T::c_one(), d_rc1);
        acc_leaf(7, sel_rom, n7, d7);

        let d_auth = den_fp(TAG_ROM_BLK_AUTH, &[rom_h_blk, rom_blk]);
        acc_leaf(8, sel_rom, T::c_one(), d_auth);

        let w0_lo = rom_op
            + T::c_u64(256) * rom_a0
            + T::c_u64(65536) * rom_a1
            + T::c_u64(16_777_216) * rom_a2;
        let imm_lo = lo32_ext(ib);
        let imm_hi = hi32_ext(ib);
        let imm_val = imm_lo + two32 * imm_hi;
        let d_upk = den_fp(
            TAG_U64_PACK,
            &[eight * rom_h_blk + rom_slot, w0_lo, rom_pc, imm_lo, imm_hi],
        );
        acc_leaf(9, sel_rom, -T::c_u64(4), d_upk);

        let d_rom = den_fp(TAG_ROM, &[rom_pc, rom_op, rom_a0, rom_a1, rom_a2, imm_val]);
        acc_leaf(10, sel_rom, -mult_rom, d_rom);

        for slot in 11..16usize {
            acc_leaf(slot, sel_rom, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // J. `s_Mem` (`W[3][7] = 1`): acyclic `TAG_MEM_INIT` + `TAG_MEM` init/drain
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
        acc_leaf(0, sel_mem, n0, d0);

        let d_m0 = den_fp(
            TAG_MEM,
            &[m_addr, T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero(), T::c_zero()],
        );
        let d_mf = den_fp(TAG_MEM, &[m_addr, m_fts, fv[0], fv[1], fv[2], fv[3], fv[4]]);
        let (n1, d1_l) = comb_pair(T::c_one(), d_m0, -T::c_one(), d_mf);
        acc_leaf(1, sel_mem, n1, d1_l);

        let d_x0 = den_fp(TAG_XOR, &[m_ab0, T::c_zero(), m_ab0]);
        let d_x1 = den_fp(TAG_XOR, &[m_ab1, T::c_zero(), m_ab1]);
        let (n2, d2_l) = comb_pair(T::c_one(), d_x0, T::c_one(), d_x1);
        acc_leaf(2, sel_mem, n2, d2_l);

        let d_x2 = den_fp(TAG_XOR, &[m_fb0, T::c_zero(), m_fb0]);
        let d_x3 = den_fp(TAG_XOR, &[m_fb1, T::c_zero(), m_fb1]);
        let (n3, d3) = comb_pair(T::c_one(), d_x2, T::c_one(), d_x3);
        acc_leaf(3, sel_mem, n3, d3);

        let d_x4 = den_fp(TAG_XOR, &[m_fb2, T::c_zero(), m_fb2]);
        acc_leaf(4, sel_mem, T::c_one(), d_x4);

        for slot in 5..16usize {
            acc_leaf(slot, sel_mem, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // K. `MsgSchedule` (`s_M0..s_M3`, `16` pairs each)
    // ------------------------------------------------------------------------
    for (q, &sel_mq) in sel_m.iter().enumerate() {
        if !sel_mq.c_may_be_nonzero() {
            continue;
        }
        let m_lo = &w_cur[0][0..16];
        let m_hi = &w_cur[1][0..16];
        let h_init = w_cur[2][0];
        let r_start = 3 * q;
        let mut mp_d = [T::c_zero(); 24];
        let mut idx = 0usize;
        for dr in 0..3usize {
            let r_idx = r_start + dr;
            let sig = &BLAKE2B_SIGMA[r_idx];
            for diag in 0..2usize {
                let h_step = h_init + T::c_u64((1 + 2 * r_idx + diag) as u64);
                for l in 0..4usize {
                    let sx = sig[8 * diag + 2 * l];
                    let sy = sig[8 * diag + 2 * l + 1];
                    mp_d[idx] = den_fp(
                        TAG_MSG_PAIR,
                        &[h_step, T::c_u64(l as u64), m_lo[sx], m_hi[sx], m_lo[sy], m_hi[sy]],
                    );
                    idx += 1;
                }
            }
        }
        for slot in 0..12usize {
            let (n, d) = comb_pair(-T::c_one(), mp_d[2 * slot], -T::c_one(), mp_d[2 * slot + 1]);
            acc_leaf(slot, sel_mq, n, d);
        }
        let pair_base = eight * h_init;
        for slot in 0..4usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(
                TAG_U64_PACK,
                &[pair_base + T::c_u64(p0 as u64), m_lo[2 * p0], m_hi[2 * p0], m_lo[2 * p0 + 1], m_hi[2 * p0 + 1]],
            );
            let d1 = den_fp(
                TAG_U64_PACK,
                &[pair_base + T::c_u64(p1 as u64), m_lo[2 * p1], m_hi[2 * p1], m_lo[2 * p1 + 1], m_hi[2 * p1 + 1]],
            );
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(12 + slot, sel_mq, n, d);
        }
    }

    // ------------------------------------------------------------------------
    // L. `d_merkle` (`W[3][12] = 1`): RPC-authorized `-1 TAG_B2_MERKLE_CALL`
    // ------------------------------------------------------------------------
    if sel_dm.c_may_be_nonzero() {
        let l_lo = &w_cur[0][0..8];
        let l_hi = &w_cur[0][8..16];
        let r_lo = &w_cur[1][0..8];
        let r_hi = &w_cur[1][8..16];
        let h_left = w_cur[2][0];
        let h_right = w_cur[2][1];
        let h_node = w_cur[2][2];
        let is_v7 = w_cur[2][3];
        let call_id = w_cur[2][4];
        let h0_whir = blake2b_domain_h0(DOM_WHIR_NODE);
        let h0_v7 = blake2b_domain_h0(DOM_V7_MERKLE_COMPRESS);

        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(TAG_B2_OUT, &[h_left, T::c_u64(l0 as u64), l_lo[l0], l_hi[l0], l_lo[4 + l0], l_hi[4 + l0]]);
            let d1 = den_fp(TAG_B2_OUT, &[h_left, T::c_u64(l1 as u64), l_lo[l1], l_hi[l1], l_lo[4 + l1], l_hi[4 + l1]]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(slot, sel_dm, n, d);
        }
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(TAG_B2_OUT, &[h_right, T::c_u64(l0 as u64), r_lo[l0], r_hi[l0], r_lo[4 + l0], r_hi[4 + l0]]);
            let d1 = den_fp(TAG_B2_OUT, &[h_right, T::c_u64(l1 as u64), r_lo[l1], r_hi[l1], r_lo[4 + l1], r_hi[4 + l1]]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(2 + slot, sel_dm, n, d);
        }
        let t128 = T::c_u64(128);
        for l in 0..4usize {
            let w0_lo = (T::c_one() - is_v7) * T::c_u64(lo32_u64(h0_whir[l])) + is_v7 * T::c_u64(lo32_u64(h0_v7[l]));
            let w0_hi = (T::c_one() - is_v7) * T::c_u64(hi32_u64(h0_whir[l])) + is_v7 * T::c_u64(hi32_u64(h0_v7[l]));
            let w4_lo = (T::c_one() - is_v7) * T::c_u64(lo32_u64(h0_whir[4 + l])) + is_v7 * T::c_u64(lo32_u64(h0_v7[4 + l]));
            let w4_hi = (T::c_one() - is_v7) * T::c_u64(hi32_u64(h0_whir[4 + l])) + is_v7 * T::c_u64(hi32_u64(h0_v7[4 + l]));
            let d0 = den_fp(TAG_B2_IN, &[h_node, T::c_u64(l as u64), T::c_zero(), w0_lo, w0_hi, t128, T::c_one()]);
            let d1 = den_fp(TAG_B2_IN, &[h_node, T::c_u64(l as u64), T::c_one(), w4_lo, w4_hi, t128, T::c_one()]);
            let (n, d) = comb_pair(-T::c_one(), d0, -T::c_one(), d1);
            acc_leaf(4 + l, sel_dm, n, d);
        }
        let neg4 = -T::c_u64(4);
        let pbase = eight * h_node;
        for slot in 0..2usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(TAG_U64_PACK, &[pbase + T::c_u64(p0 as u64), l_lo[2 * p0], l_hi[2 * p0], l_lo[2 * p0 + 1], l_hi[2 * p0 + 1]]);
            let d1 = den_fp(TAG_U64_PACK, &[pbase + T::c_u64(p1 as u64), l_lo[2 * p1], l_hi[2 * p1], l_lo[2 * p1 + 1], l_hi[2 * p1 + 1]]);
            let (n, d) = comb_pair(neg4, d0, neg4, d1);
            acc_leaf(8 + slot, sel_dm, n, d);
        }
        for slot in 0..2usize {
            let p0 = 2 * slot;
            let p1 = 2 * slot + 1;
            let d0 = den_fp(TAG_U64_PACK, &[pbase + T::c_u64((4 + p0) as u64), r_lo[2 * p0], r_hi[2 * p0], r_lo[2 * p0 + 1], r_hi[2 * p0 + 1]]);
            let d1 = den_fp(TAG_U64_PACK, &[pbase + T::c_u64((4 + p1) as u64), r_lo[2 * p1], r_hi[2 * p1], r_lo[2 * p1 + 1], r_hi[2 * p1 + 1]]);
            let (n, d) = comb_pair(neg4, d0, neg4, d1);
            acc_leaf(10 + slot, sel_dm, n, d);
        }
        let d_mc = den_fp(TAG_B2_MERKLE_CALL, &[call_id, h_node, h_left, h_right, is_v7]);
        acc_leaf(12, sel_dm, -T::c_one(), d_mc);
        for slot in 13..16usize {
            acc_leaf(slot, sel_dm, T::c_zero(), T::c_one());
        }
    }

    // ------------------------------------------------------------------------
    // M. `d_pack` (`W[3][13] = 1`): RPC-authorized `-1 TAG_PACK_CALL(mode = 0..4)`
    // ------------------------------------------------------------------------
    if sel_dp.c_may_be_nonzero() {
        let dp_b = &w_cur[0][0..16];
        for slot in 0..8usize {
            let b0 = dp_b[2 * slot];
            let b1 = dp_b[2 * slot + 1];
            let d0 = den_fp(TAG_XOR, &[b0, T::c_zero(), b0]);
            let d1 = den_fp(TAG_XOR, &[b1, T::c_zero(), b1]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(slot, sel_dp, n, d);
        }
        for slot in 8..12usize {
            acc_leaf(slot, sel_dp, T::c_zero(), T::c_one());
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
        acc_leaf(12, sel_dp, pack_mult, d_upk);

        let d_q0 = den_fp(TAG_XOR, &[dp_q0, T::c_u64(128), dp_q0 + T::c_u64(128)]);
        acc_leaf(13, sel_dp, dp_moh[3], d_q0);
        acc_leaf(14, sel_dp, T::c_zero(), T::c_one());

        let d_pc = den_fp(
            TAG_PACK_CALL,
            &[dp_call_id, dp_mode, dp_in0, dp_in1, dp_out0, dp_out1, dp_extra],
        );
        acc_leaf(15, sel_dp, -T::c_one(), d_pc);
    }

    // ------------------------------------------------------------------------
    // N. `d_chain` (`W[3][14] = 1`): ROM hash-chain OR RPC `TAG_B2_CALL` / `TAG_PACK_CALL(mode=5)`
    // ------------------------------------------------------------------------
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
            let d0 = den_fp(TAG_B2_IN, &[h_cur, T::c_u64(l as u64), T::c_zero(), w_cur[0][2 * l], w_cur[0][2 * l + 1], t_lo, f0]);
            let d1 = den_fp(TAG_B2_IN, &[h_cur, T::c_u64(l as u64), T::c_one(), w_cur[0][2 * (4 + l)], w_cur[0][2 * (4 + l) + 1], t_lo, f0]);
            let (n, d) = comb_pair(-has_b2_in, d0, -has_b2_in, d1);
            acc_leaf(l, sel_dc, n, d);
        }
        let has_prev_out = has_b2_in - is_first;
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(TAG_B2_OUT, &[h_prev, T::c_u64(l0 as u64), w_cur[0][2 * l0], w_cur[0][2 * l0 + 1], w_cur[0][2 * (4 + l0)], w_cur[0][2 * (4 + l0) + 1]]);
            let d1 = den_fp(TAG_B2_OUT, &[h_prev, T::c_u64(l1 as u64), w_cur[0][2 * l1], w_cur[0][2 * l1 + 1], w_cur[0][2 * (4 + l1)], w_cur[0][2 * (4 + l1) + 1]]);
            let (n, d) = comb_pair(has_prev_out, d0, has_prev_out, d1);
            acc_leaf(4 + slot, sel_dc, n, d);
        }
        let d_dom = den_fp(TAG_V7_CIRC, &[T::c_zero(), dom_id, w_cur[0][12], w_cur[0][13], w_cur[0][14], w_cur[0][15]]);
        acc_leaf(6, sel_dc, is_first, d_dom);

        let rom_cont = is_rom_blk - is_rom_first;
        let d_rh0 = den_fp(TAG_ROM_HASH_CHAIN, &[h_cur, rom_blk_idx, f0]);
        let d_rh1 = den_fp(TAG_ROM_HASH_CHAIN, &[h_prev, rom_blk_idx - T::c_one(), T::c_zero()]);
        let (n7, d7) = comb_pair(-is_rom_blk, d_rh0, rom_cont, d_rh1);
        acc_leaf(7, sel_dc, n7, d7);

        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(TAG_B2_OUT, &[h_state, T::c_u64(l0 as u64), w_cur[1][2 * l0], w_cur[1][2 * l0 + 1], w_cur[1][2 * (4 + l0)], w_cur[1][2 * (4 + l0) + 1]]);
            let d1 = den_fp(TAG_B2_OUT, &[h_state, T::c_u64(l1 as u64), w_cur[1][2 * l1], w_cur[1][2 * l1 + 1], w_cur[1][2 * (4 + l1)], w_cur[1][2 * (4 + l1) + 1]]);
            let (n, d) = comb_pair(has_state_msg, d0, has_state_msg, d1);
            acc_leaf(8 + slot, sel_dc, n, d);
        }
        let st_mult = -T::c_u64(4) * has_state_msg;
        for p in 0..4usize {
            let dp_st = den_fp(
                TAG_U64_PACK,
                &[msg_pair_base + T::c_u64(p as u64), w_cur[1][4 * p], w_cur[1][4 * p + 1], w_cur[1][4 * p + 2], w_cur[1][4 * p + 3]],
            );
            acc_leaf(10 + p, sel_dc, st_mult, dp_st);
        }
        let d_b2_rpc = den_fp(TAG_B2_CALL, &[call_id, h_cur, t_lo, f0, is_first, dom_or_hprev]);
        let d_st_rpc = den_fp(TAG_PACK_CALL, &[call_id, T::c_u64(5), msg_pair_base, h_state, T::c_zero(), T::c_zero(), T::c_zero()]);
        let (n14, d14) = comb_pair(-(has_b2_in - is_rom_blk), d_b2_rpc, -has_state_msg, d_st_rpc);
        acc_leaf(14, sel_dc, n14, d14);

        let d_ra = den_fp(TAG_ROM_BLK_AUTH, &[h_cur, rom_blk_idx]);
        acc_leaf(15, sel_dc, -eight * is_rom_blk, d_ra);
    }

    // ------------------------------------------------------------------------
    // O. `d_pub` (`W[3][15] = 1`): EXCLUSIVELY `progRomDigest64` at fixed `ROM_IO_BASE = 0x1_0000`!
    // ------------------------------------------------------------------------
    if sel_du.c_may_be_nonzero() {
        let rom_io_base = T::c_u64(ROM_IO_BASE);
        let h_last = w_cur[2][1];
        let blk_last = w_cur[2][2];

        for slot in 0..2usize {
            let k0 = 2 * slot;
            let k1 = 2 * slot + 1;
            let d0 = den_fp(TAG_PUB_IO, &[rom_io_base + T::c_u64(k0 as u64), w_cur[0][4 * k0], w_cur[0][4 * k0 + 1], w_cur[0][4 * k0 + 2], w_cur[0][4 * k0 + 3]]);
            let d1 = den_fp(TAG_PUB_IO, &[rom_io_base + T::c_u64(k1 as u64), w_cur[0][4 * k1], w_cur[0][4 * k1 + 1], w_cur[0][4 * k1 + 2], w_cur[0][4 * k1 + 3]]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(slot, sel_du, n, d);
        }
        for slot in 0..2usize {
            let l0 = 2 * slot;
            let l1 = 2 * slot + 1;
            let d0 = den_fp(TAG_B2_OUT, &[h_last, T::c_u64(l0 as u64), w_cur[0][2 * l0], w_cur[0][2 * l0 + 1], w_cur[0][2 * (4 + l0)], w_cur[0][2 * (4 + l0) + 1]]);
            let d1 = den_fp(TAG_B2_OUT, &[h_last, T::c_u64(l1 as u64), w_cur[0][2 * l1], w_cur[0][2 * l1 + 1], w_cur[0][2 * (4 + l1)], w_cur[0][2 * (4 + l1) + 1]]);
            let (n, d) = comb_pair(T::c_one(), d0, T::c_one(), d1);
            acc_leaf(2 + slot, sel_du, n, d);
        }
        let d_meta = den_fp(TAG_PUB_IO, &[rom_io_base + T::c_u64(4), blk_last, T::c_zero(), T::c_zero(), T::c_zero()]);
        let d_rh = den_fp(TAG_ROM_HASH_CHAIN, &[h_last, blk_last, T::c_one()]);
        let (n4, d4) = comb_pair(T::c_one(), d_meta, T::c_one(), d_rh);
        acc_leaf(4, sel_du, n4, d4);
        for slot in 5..16usize {
            acc_leaf(slot, sel_du, T::c_zero(), T::c_one());
        }
    }

    if WIDE {
        // These slots already contribute (0,1) for each selected family.
        // Add the difference to (1,den), preserving all other selectors'
        // contributions even at a non-Boolean sumcheck point. Gates have
        // degree at most three and each high-byte denominator is affine.
        let mut add_byte = |slot, gate: T, hi: T| {
            let den = den_fp(TAG_XOR, &[hi, T::c_zero(), hi]);
            acc_leaf(slot, gate, T::c_one(), den - T::c_one());
        };
        let cpu = sel_alu + sel_me + sel_io;
        if cpu.c_may_be_nonzero() {
            add_byte(15, cpu, upper_byte_32(step, step_b));
        }
        if sel_me.c_may_be_nonzero() {
            let enabled = w_cur[2][9..14].iter().fold(T::c_zero(), |a, &b| a + b);
            let delta = step - w_cur[2][5];
            add_byte(14, sel_me * enabled, upper_byte_32(delta, &w_cur[2][6..9]));
        }
        if sel_mem.c_may_be_nonzero() {
            let low = w_cur[0][1] + T::c_u64(256) * w_cur[0][2];
            add_byte(14, sel_mem, (w_cur[0][0] - low) * T::c_u64(INV_2_16_U64));
            add_byte(15, sel_mem, upper_byte_32(w_cur[0][3], &w_cur[0][4..7]));
        }
    }

    (out_n, out_d)
}

/// Evaluates `eval_core_16_logup_leaves` folded at `r_slot` (`4` LSB coords) into `(N, D)`.
pub fn eval_core_logup_leaves_folded_gen<T: CoreExpr>(
    z_hi: &[T],
    r_slot: &[T; 4],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
) -> (T, T) {
    eval_core_logup_leaves_folded_impl::<T, false>(
        z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus,
    )
}

/// Wide CPU LogUp evaluation at a four-coordinate slot point.
pub fn eval_core_logup_leaves_folded_wide_gen<T: CoreExpr>(
    z_hi: &[T],
    r_slot: &[T; 4],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
) -> (T, T) {
    eval_core_logup_leaves_folded_impl::<T, true>(
        z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus,
    )
}

fn eval_core_logup_leaves_folded_impl<T: CoreExpr, const WIDE: bool>(
    z_hi: &[T],
    r_slot: &[T; 4],
    w_cur: &[[T; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[T; AIR_SHIFT_EVALS],
    alpha_lu: T,
    beta_bus: T,
) -> (T, T) {
    let (ns, ds) =
        eval_core_16_logup_leaves_impl::<T, WIDE>(z_hi, w_cur, w_shift, alpha_lu, beta_bus);
    let eq4 = eq4_table_gen(r_slot);
    let mut num = T::c_zero();
    let mut den = T::c_zero();
    for j in 0..LOGUP_LEAVES_PER_MACRO {
        num += eq4[j] * ns[j];
        den += eq4[j] * ds[j];
    }
    (num, den)
}


/// Evaluates `eq_4(r_slot, j)` for all `j ∈ 0..16` (LSB-first).
#[inline]
pub fn eq4_table(r_slot: &[Ext5; 4]) -> [Ext5; 16] {
    eq4_table_gen(r_slot)
}

/// Evaluates ALL algebraic constraints of `CoreChipAir` v2 over [`Ext5`].
#[inline]
pub fn eval_core_air_constraints(
    z_hi: &[Ext5],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    zeta: Ext5,
) -> Ext5 {
    eval_core_air_constraints_gen(z_hi, w_cur, w_shift, zeta)
}

/// Wide CPU constraints over the quintic extension.
#[inline]
pub fn eval_core_air_constraints_wide(
    z_hi: &[Ext5],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    zeta: Ext5,
) -> Ext5 {
    eval_core_air_constraints_wide_gen(z_hi, w_cur, w_shift, zeta)
}

/// Evaluates all `16` rational LogUp leaves `(N_j, D_j)` for `CoreChipAir` v2 over [`Ext5`].
#[inline]
pub fn eval_core_16_logup_leaves(
    z_hi: &[Ext5],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
    eval_core_16_logup_leaves_gen(z_hi, w_cur, w_shift, alpha_lu, beta_bus)
}

/// Wide CPU numerator and denominator vectors over the quintic extension.
#[inline]
pub fn eval_core_16_logup_leaves_wide(
    z_hi: &[Ext5],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
    eval_core_16_logup_leaves_wide_gen(z_hi, w_cur, w_shift, alpha_lu, beta_bus)
}

/// Evaluates `eval_core_16_logup_leaves` folded at `r_slot` (`4` LSB coords) into `(N, D)` over [`Ext5`].
#[inline]
pub fn eval_core_logup_leaves_folded(
    z_hi: &[Ext5],
    r_slot: &[Ext5; 4],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> (Ext5, Ext5) {
    eval_core_logup_leaves_folded_gen(z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus)
}

/// Wide CPU folded LogUp leaves over the quintic extension.
#[inline]
pub fn eval_core_logup_leaves_folded_wide(
    z_hi: &[Ext5],
    r_slot: &[Ext5; 4],
    w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Ext5; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> (Ext5, Ext5) {
    eval_core_logup_leaves_folded_wide_gen(z_hi, r_slot, w_cur, w_shift, alpha_lu, beta_bus)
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
    eval_core_16_logup_leaves_base_impl::<false>(g, m_hi, w_cur, w_shift, alpha_lu, beta_bus)
}

/// Wide CPU Boolean-point leaf builder with base-field witness columns.
pub fn eval_core_16_logup_leaves_base_wide(
    g: usize,
    m_hi: usize,
    w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
    w_shift: &[Val; AIR_SHIFT_EVALS],
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
    eval_core_16_logup_leaves_base_impl::<true>(g, m_hi, w_cur, w_shift, alpha_lu, beta_bus)
}

fn eval_core_16_logup_leaves_base_impl<const WIDE: bool>(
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
    eval_core_16_logup_leaves_impl::<Ext5, WIDE>(&z_hi, &wc, &ws, alpha_lu, beta_bus)
}

/// Standalone `CoreChipAir` implementing [`AirSpec`] for a given `(pub_io_bytes, signed_tuples)`.
#[derive(Clone, Debug)]
pub struct CoreChipAir {
    pub pub_io: Vec<u8>,
    pub pub_tuples: Vec<SignedBusTuple>,
}

impl CoreChipAir {
    pub fn new(pub_io: Vec<u8>, pub_tuples: Vec<SignedBusTuple>) -> Self {
        Self { pub_io, pub_tuples }
    }
}

impl AirSpec for CoreChipAir {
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

/// Executes one RFC 7693 `BLAKE2b-512` `G` mixing call in plain `u64`.
#[inline]
pub fn blake2b_g_u64(a: u64, b: u64, c: u64, d: u64, x: u64, y: u64) -> (u64, u64, u64, u64) {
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
        // P0-1: shifted predecessor selectors `s_G` (col 16, bank 3) & `s_B_init` (col 17, bank 3).
        let preds = [pa, pb, pc, pd];
        for (r, &pr) in preds.iter().enumerate() {
            let row3 = (pr << 2) + 3;
            w_shift[32 + r] = cols[16][row3];
            w_shift[36 + r] = cols[17][row3];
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

        let (ns, ds) =
            air.eval_macro_row_16_leaves_base(g, m_hi, &wc_val, &ws_val, alpha_lu, beta_bus);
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

#[cfg(test)]
mod wide_tests {
    use super::*;

    type Banks = [[Val; AIR_NUM_COLS]; AIR_BANKS];
    const BLANK: Banks = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    const SHIFT: [Val; AIR_SHIFT_EVALS] = [Val::ZERO; AIR_SHIFT_EVALS];

    fn bits<const N: usize>(g: usize) -> [Val; N] {
        core::array::from_fn(|j| Val::from_u64(((g >> j) & 1) as u64))
    }

    fn low(dst: &mut [Val], x: u64) {
        for (j, d) in dst.iter_mut().enumerate() {
            *d = Val::from_u64(byte_u64(x, j));
        }
    }

    // One algebraically valid macro-row for each family. The global
    // execution and ROM chains are checked separately by the trace tests.
    fn cpu(selector: usize, step: u64) -> Banks {
        let mut w = BLANK;
        w[3][selector] = Val::ONE;
        w[1][0] = Val::from_u64(step);
        w[1][6] = Val::ONE;
        w[1][11] = Val::from_u64(step + 1);
        low(&mut w[1][12..15], step);
        match selector {
            3 => {
                // ADD_LIN with equal operands and an immediate of zero.
                w[0][10] = Val::ONE;
                w[2][0] = Val::ONE;
                w[2][5] = Val::ONE;
            }
            4 => {
                // LOAD_MEM at timestamp zero.
                w[1][15] = Val::from_u64(10);
                w[2][9] = Val::ONE;
                w[2][17] = Val::ONE;
                low(&mut w[2][6..9], step);
            }
            5 => {
                // READ_PUB_IO.
                w[1][15] = Val::from_u64(18);
                w[2][0] = Val::ONE;
            }
            _ => unreachable!(),
        }
        w
    }

    fn memory(addr: u64, timestamp: u64) -> Banks {
        let mut w = BLANK;
        w[3][7] = Val::ONE;
        w[0][0] = Val::from_u64(addr);
        low(&mut w[0][1..3], addr);
        w[0][3] = Val::from_u64(timestamp);
        low(&mut w[0][4..7], timestamp);
        w
    }

    fn leaf(w: &Banks, slot: usize) -> (Val, Val) {
        let (n, d) = eval_core_16_logup_leaves_wide_gen(
            &bits::<12>(0), w, &SHIFT, Val::from_u64(1_000_003), Val::from_u64(7),
        );
        (n[slot], d[slot])
    }

    fn byte_den(x: Val) -> Val {
        Val::from_u64(1_000_003) - bus_fp_gen(TAG_XOR, &[x, Val::ZERO, x], Val::from_u64(7))
    }

    fn check_byte(w: &Banks, slot: usize, byte: u8) {
        let (n, d) = leaf(w, slot);
        assert_eq!((n, d), (Val::ONE, byte_den(Val::from_u64(u64::from(byte)))));
        // Exactly one matching negative lookup at (byte, 0, byte).
        let mut lut = BLANK;
        lut[0][0] = Val::ONE;
        let alpha = Val::from_u64(1_000_003);
        let beta = Val::from_u64(7);
        let (num, den) = eval_core_16_logup_leaves_wide_gen(
            &bits::<12>(usize::from(byte) << 4), &lut, &SHIFT, alpha, beta,
        );
        assert_eq!((num[0], den[0]), (-n, d));
        let ext = ext5_from_base;
        let (nums, dens) = eval_core_16_logup_leaves_base_wide(
            0, 12, w, &SHIFT, ext(alpha), ext(beta),
        );
        assert_eq!((nums[slot], dens[slot]), (ext(n), ext(d)));
        let banks = w.map(|bank| bank.map(ext5_from_base));
        let folded = eval_core_logup_leaves_folded_wide(
            &bits::<12>(0).map(ext5_from_base), &bits::<4>(slot).map(ext5_from_base),
            &banks, &SHIFT.map(ext5_from_base), ext(alpha), ext(beta),
        );
        assert_eq!(folded, (ext(n), ext(d)));
    }

    fn invalid_byte(w: &Banks, slot: usize, high: Val) {
        let (n, d) = leaf(w, slot);
        assert_eq!((n, d), (Val::ONE, byte_den(high)));
        for byte in 0..=255 {
            assert_ne!(d, byte_den(Val::from_u64(byte)));
        }
    }

    fn legacy_valid(w: &Banks) -> bool {
        let mut valid = true;
        visit_core_constraints::<Val, false, false>(&bits::<12>(0), w, &SHIFT, |c| {
            valid &= c == Val::ZERO;
        });
        valid
    }

    #[test]
    fn wide_cpu_steps_use_one_extra_lookup_for_each_family() {
        for family in [3, 4, 5] {
            let small = cpu(family, 0x00fe_dcba);
            assert!(legacy_valid(&small));
            check_byte(&small, 15, 0);
            let mut w = cpu(family, 0x7afe_dcba);
            assert!(!legacy_valid(&w));
            assert!(check_core_air_constraints_wide(&bits::<12>(0), &w, &SHIFT));
            check_byte(&w, 15, 0x7a);
            let (n, d) = eval_core_16_logup_leaves_gen(
                &bits::<12>(0), &w, &SHIFT, Val::from_u64(1_000_003), Val::from_u64(7),
            );
            assert_eq!((n[15], d[15]), (Val::ZERO, Val::ONE));
            // Changing only the full step must still violate the successor equation.
            w[1][0] += Val::from_u64(1 << 24);
            assert!(!check_core_air_constraints_wide(&bits::<12>(0), &w, &SHIFT));
            check_byte(&w, 15, 0x7b);
            invalid_byte(&cpu(family, 1 << 32), 15, Val::from_u64(256));
        }
    }

    #[test]
    fn wide_delta_is_nonnegative_and_enabled_only_on_memory_access() {
        let mut w = cpu(4, 0xeb12_3456);
        w[2][5] = Val::from_u64(0x7000_0000);
        check_byte(&w, 14, 0x7b);
        w[2][5] += Val::from_u64(1 << 24);
        check_byte(&w, 14, 0x7a);
        // Equal timestamps are legal: the new timestamp is step + 1.
        w[2][5] = w[1][0];
        low(&mut w[2][6..9], 0);
        check_byte(&w, 14, 0);
        w[2][5] += Val::ONE;
        low(&mut w[2][6..9], 0xff_ffff);
        invalid_byte(&w, 14, -Val::ONE);
        // EXT5_MUL_R0 does not read memory. Its delta slot must be inert.
        w[1][15] = Val::from_u64(15);
        w[2][9] = Val::ZERO;
        w[2][14] = Val::ONE;
        assert!(check_core_air_constraints_wide(&bits::<12>(0), &w, &SHIFT));
        assert_eq!(leaf(&w, 14), (Val::ZERO, Val::ONE));
        check_byte(&w, 15, 0xeb);
    }

    #[test]
    fn wide_ram_boundary_and_independent_high_bytes() {
        let digest = [11; 8];
        assert_eq!(micro_vm_boundary_tuples_wide(&digest, 8, 65536),
                   micro_vm_boundary_tuples(&digest, 8, 65536));
        let capped = micro_vm_boundary_tuples_wide(&digest, 8, 1 << 24);
        assert_eq!(capped.last().unwrap().1[1], Val::from_u64(1 << 24));
        assert!(legacy_valid(&memory(0xffff, 0xff_ffff)));
        assert!(!legacy_valid(&memory(0x1_0000, 0)));
        assert!(!legacy_valid(&memory(0, 0x100_0000)));
        let mut w = memory(0xfe_1234, 0xab56_789a);
        assert!(check_core_air_constraints_wide(&bits::<12>(0), &w, &SHIFT));
        check_byte(&w, 14, 0xfe);
        check_byte(&w, 15, 0xab);
        w[0][0] += Val::from_u64(1 << 16);
        check_byte(&w, 14, 0xff);
        check_byte(&w, 15, 0xab);
        w[0][3] += Val::from_u64(1 << 24);
        check_byte(&w, 14, 0xff);
        check_byte(&w, 15, 0xac);
        invalid_byte(&memory(1 << 24, 0), 14, Val::from_u64(256));
        invalid_byte(&memory(0, 1 << 32), 15, Val::from_u64(256));
    }

    #[test]
    #[should_panic(expected = "MEM_SIZE")]
    fn legacy_ram_limit_unchanged() {
        micro_vm_boundary_tuples(&[0; 8], 8, 65537);
    }

    #[test]
    #[should_panic(expected = "MEM_SIZE")]
    fn wide_ram_limit_enforced() {
        micro_vm_boundary_tuples_wide(&[0; 8], 8, (1 << 24) + 1);
    }

    #[test]
    fn wide_non_boolean_delta_preserves_the_selector_polynomial() {
        let mut w = cpu(4, 0x8701_2345);
        w[3][16] = Val::from_u64(3);
        w[3][4] = Val::from_u64(2);
        w[2][9] = Val::from_u64(4);
        let (n, d) = eval_core_16_logup_leaves_gen(
            &bits::<12>(0), &w, &SHIFT, Val::from_u64(1_000_003), Val::from_u64(7),
        );
        let step = (Val::ONE - w[3][16]) * w[3][4];
        for (slot, gate) in [(14, step * w[2][9]), (15, step)] {
            assert_eq!(leaf(&w, slot), (n[slot] + gate,
                d[slot] + gate * (byte_den(Val::from_u64(0x87)) - Val::ONE)));
        }
    }

    #[test]
    fn wide_direct_diagnostic_does_not_cancel_opposite_residuals() {
        let mut w = cpu(5, 0x0100_0000);
        w[1][6] += Val::ONE;
        w[1][11] -= Val::ONE;
        let z = bits::<12>(0);
        assert_eq!(eval_core_air_constraints_wide_gen(&z, &w, &SHIFT, Val::ONE), Val::ZERO);
        assert!(!check_core_air_constraints_wide(&z, &w, &SHIFT));
    }

    // Formal upper bounds for the degree in one active sumcheck coordinate.
    // Use max for both addition and subtraction, so no cancellation is assumed.
    #[derive(Clone, Copy)]
    struct Degree(u8);

    impl core::ops::Add for Degree {
        type Output = Self;
        fn add(self, rhs: Self) -> Self { Self(self.0.max(rhs.0)) }
    }
    impl core::ops::Sub for Degree {
        type Output = Self;
        fn sub(self, rhs: Self) -> Self { Self(self.0.max(rhs.0)) }
    }
    impl core::ops::Mul for Degree {
        type Output = Self;
        fn mul(self, rhs: Self) -> Self { Self(self.0.checked_add(rhs.0).unwrap()) }
    }
    impl core::ops::Neg for Degree {
        type Output = Self;
        fn neg(self) -> Self { self }
    }
    impl core::ops::AddAssign for Degree {
        fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
    }
    impl core::ops::MulAssign for Degree {
        fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
    }
    impl CoreExpr for Degree {
        fn c_zero() -> Self { Self(0) }
        fn c_one() -> Self { Self(0) }
        fn c_u64(_: u64) -> Self { Self(0) }
        fn c_may_be_nonzero(self) -> bool { true }
        fn c_is_symbolic() -> bool { true }
    }

    #[test]
    fn wide_degree_at_most_four_before_equality_weight() {
        let w = [[Degree(1); AIR_NUM_COLS]; AIR_BANKS];
        let shift = [Degree(1); AIR_SHIFT_EVALS];
        for axis in 0..30 {
            // The selected spatial bit and every multilinear witness input
            // vary together. All other bits and transcript coins are fixed.
            let mut z = [Degree(0); 30];
            z[axis] = Degree(1);
            let air = eval_core_air_constraints_wide_gen(&z, &w, &shift, Degree(0));
            assert!(air.0 <= 4);
            let (n, d) = eval_core_16_logup_leaves_wide_gen(
                &z, &w, &shift, Degree(0), Degree(0),
            );
            for slot in 0..LOGUP_LEAVES_PER_MACRO {
                assert!(n[slot].0 <= 4 && d[slot].0 <= 4, "axis {axis}, slot {slot}");
            }
        }
    }
}
