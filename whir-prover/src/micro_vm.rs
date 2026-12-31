//! Unforgeable `CoreChipAir` v2 Micro-VM (`whir-d2-interface-spec.md` §7):
//! - Compact 26-opcode deterministic ISA (`op = 0..25`) operating over `4` scalar
//!   Goldilocks registers `(r0..r3)`, `1` `GoldilocksExt5` accumulator `E = [e0..e4]`,
//!   `5`-`Fp` offline RAM (`TAG_MEM`), `progRomDigest64`-authenticated ROM (`TAG_ROM`),
//!   verifier-bound `TAG_PUB_IO`, and RPC-authenticated `Blake2b512Chip` / `d_pack` bridges.
//! - Ergonomic [`ProgramBuilder`] assembler with labels, subroutines (`jal`/`ret`), and
//!   structured `Ext5` / `BLAKE2b-512` / Fiat-Shamir macros.
//! - Reference pure-Rust interpreter [`run_micro_vm`] producing a complete [`MicroVmTrace`].
//! - Exact deterministic compiler [`compile_micro_vm_trace_to_air`] emitting `C = 20`
//!   `CoreChipAir` v2 columns (`100%` verified by [`crate::gadgets::verify_air_trace_locally`],
//!   zero skipped instructions, zero unconstrained witness injection).

use std::collections::BTreeMap;

use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};

use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base, ext5_from_coeffs};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, BLAKE2B_IV, BLAKE2B_MACRO_ROWS, BLAKE2B_SIGMA, DOM_V7_MERKLE_COMPRESS,
    DOM_WHIR_NODE, DOM_WHIR_TX_INIT, INV_2_U64, INV_256_U64, NUM_BLAKE2B_DOMAINS,
    PC_HALT_SENTINEL, ROM_IO_BASE, XOR_LUT_MACRO_ROWS, blake2b_compress_ref, blake2b_domain_h0,
    hi32_u64, lo32_u64,
};
use crate::transcript::WhirDomain;

// Frozen `s_CPU` opcodes (`whir-d2-interface-spec.md` §7.3).
// `s_CpuAlu` (`W[3][3] = 1`): `0..=9`
pub const OP_ADD_LIN: u8 = 0;
pub const OP_SUB: u8 = 1;
pub const OP_MUL: u8 = 2;
pub const OP_MOV_FROM_R0: u8 = 3;
pub const OP_BEQ: u8 = 4;
pub const OP_BNE: u8 = 5;
pub const OP_JMP_JAL_JR: u8 = 6;
pub const OP_READ_WIT_SCALAR: u8 = 7;
pub const OP_READ_WIT_EXT5: u8 = 8;
pub const OP_HALT_ACCEPT: u8 = 9;
// `s_CpuMemExt` (`W[3][4] = 1`): `10..=17`
pub const OP_LOAD_MEM: u8 = 10;
pub const OP_STORE_MEM: u8 = 11;
pub const OP_EXT5_MUL_MEM: u8 = 12;
pub const OP_EXT5_ADD_MEM: u8 = 13;
pub const OP_EXT5_SUB_MEM: u8 = 14;
pub const OP_EXT5_MUL_R0: u8 = 15;
pub const OP_EXT5_MUL_X_ADD_R0: u8 = 16;
pub const OP_EXT5_GET_LIMB: u8 = 17;
// `s_CpuIo` (`W[3][5] = 1`): `18..=25`
pub const OP_READ_PUB_IO: u8 = 18;
pub const OP_B2_COMPRESS_INIT: u8 = 19;
pub const OP_B2_MERKLE_NODE: u8 = 20;
pub const OP_B2_FEED_VAL_PAIR: u8 = 21;
pub const OP_B2_FEED_U32_PAIR: u8 = 22;
pub const OP_B2_FEED_STATE: u8 = 23;
pub const OP_B2_READ_OUT_LANE: u8 = 24;
pub const OP_SPLIT_U64: u8 = 25;

// `SPLIT_U64` sub-modes (`a1`):
pub const SPLIT_MODE_U32: u8 = 1;
pub const SPLIT_MODE_BYTE: u8 = 2;
pub const SPLIT_MODE_BIT: u8 = 3;

/// One 16-byte Micro-VM instruction `(op, a0, a1, a2, imm)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct MicroInstr {
    pub op: u8,
    pub a0: u8,
    pub a1: u8,
    pub a2: u8,
    pub imm: Val,
}

impl MicroInstr {
    #[inline]
    pub const fn new(op: u8, a0: u8, a1: u8, a2: u8, imm: Val) -> Self {
        Self { op, a0, a1, a2, imm }
    }

    #[inline]
    pub fn nop() -> Self {
        Self::new(OP_ADD_LIN, 0, 1, 0, Val::ZERO)
    }
}

/// Encodes one ROM entry `(pc, instr)` into its exact 16-byte canonical representation hashed
/// into `progRomDigest64` (`w0_lo = op | a0<<8 | a1<<16 | a2<<24`, `w0_hi = pc`, `w1 = imm`).
#[inline]
pub fn encode_rom_entry_16b(pc: usize, instr: MicroInstr) -> [u8; 16] {
    let w0_lo = (instr.op as u32)
        | ((instr.a0 as u32) << 8)
        | ((instr.a1 as u32) << 16)
        | ((instr.a2 as u32) << 24);
    let w0_hi = pc as u32;
    let imm_u = instr.imm.as_canonical_u64();
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&w0_lo.to_le_bytes());
    out[4..8].copy_from_slice(&w0_hi.to_le_bytes());
    out[8..16].copy_from_slice(&imm_u.to_le_bytes());
    out
}

/// Computes the canonical `progRomDigest64` (`WHIR_TX_INIT.hashBytes(entry_16B[0..L])`) for a
/// padded (`L % 8 == 0`) program ROM.
pub fn compute_prog_rom_digest64(prog: &[MicroInstr]) -> Digest64 {
    assert!(
        !prog.is_empty() && prog.len().is_multiple_of(8) && prog.len() < PC_HALT_SENTINEL as usize,
        "ROM length must be a positive multiple of 8 < 65535"
    );
    let mut bytes = Vec::with_capacity(prog.len() * 16);
    for (pc, &instr) in prog.iter().enumerate() {
        bytes.extend_from_slice(&encode_rom_entry_16b(pc, instr));
    }
    WhirDomain::TxInit.hash_digest64(&bytes)
}

/// Ergonomic assembler for `CoreChipAir` v2 Micro-VM programs (supports forward labels,
/// subroutine calls, and 8-instruction block padding).
#[derive(Default)]
pub struct ProgramBuilder {
    instrs: Vec<MicroInstr>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<(usize, String)>,
    rom_b2_start_fixups: Vec<usize>,
    tmp_label_ctr: usize,
}

impl ProgramBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn pc(&self) -> usize {
        self.instrs.len()
    }

    pub fn label(&mut self, name: &str) {
        let prev = self.labels.insert(name.to_owned(), self.instrs.len());
        assert!(prev.is_none(), "duplicate label {name}");
    }

    pub fn labels_snapshot(&self) -> BTreeMap<String, usize> {
        self.labels.clone()
    }

    pub fn emit(&mut self, instr: MicroInstr) {
        self.instrs.push(instr);
    }

    /// Loads `26 * (final_padded_rom_len / 8)` (the first runtime `BLAKE2b` `h_init` handle)
    /// into `r0`, automatically resolved during [`Self::finish`].
    pub fn movi_rom_b2_start(&mut self) {
        let idx = self.instrs.len();
        self.rom_b2_start_fixups.push(idx);
        self.emit(MicroInstr::new(OP_ADD_LIN, 0, 0, 0, Val::ZERO));
    }

    // --- Scalar ALU & control-flow helpers ---
    pub fn movi(&mut self, val: u64) {
        self.emit(MicroInstr::new(OP_ADD_LIN, 0, 0, 0, Val::from_u64(val)));
    }
    pub fn movi_val(&mut self, val: Val) {
        self.emit(MicroInstr::new(OP_ADD_LIN, 0, 0, 0, val));
    }
    pub fn mov_to_r0(&mut self, src: u8) {
        self.emit(MicroInstr::new(OP_ADD_LIN, src, 0, 1, Val::ZERO));
    }
    pub fn mov_from_r0(&mut self, dst: u8) {
        self.emit(MicroInstr::new(OP_MOV_FROM_R0, dst, 0, 0, Val::ZERO));
    }
    pub fn set_reg(&mut self, dst: u8, val: u64) {
        self.movi(val);
        if dst != 0 {
            self.mov_from_r0(dst);
        }
    }
    pub fn addi(&mut self, imm: u64) {
        self.emit(MicroInstr::new(OP_ADD_LIN, 0, 1, 0, Val::from_u64(imm)));
    }
    pub fn addi_val(&mut self, imm: Val) {
        self.emit(MicroInstr::new(OP_ADD_LIN, 0, 1, 0, imm));
    }
    pub fn add_r(&mut self, rs: u8) {
        self.emit(MicroInstr::new(OP_ADD_LIN, rs, 1, 1, Val::ZERO));
    }
    pub fn sub_r(&mut self, rs: u8) {
        self.emit(MicroInstr::new(OP_SUB, rs, 0, 0, Val::ZERO));
    }
    pub fn subi(&mut self, imm: u64) {
        // `r0 - r0 + (r0 - imm)`: simply `r0 + (-imm)` via `ADD_LIN`!
        let neg = -Val::from_u64(imm);
        self.emit(MicroInstr::new(OP_ADD_LIN, 0, 1, 0, neg));
    }
    pub fn mul_r(&mut self, rs: u8) {
        self.emit(MicroInstr::new(OP_MUL, rs, 0, 0, Val::ZERO));
    }
    pub fn scale_r0(&mut self, factor_u8: u8, imm: u64) {
        self.emit(MicroInstr::new(
            OP_ADD_LIN,
            0,
            factor_u8,
            0,
            Val::from_u64(imm),
        ));
    }
    pub fn beq(&mut self, rs: u8, target: &str) {
        let idx = self.instrs.len();
        self.fixups.push((idx, target.to_owned()));
        self.emit(MicroInstr::new(OP_BEQ, rs, 0, 0, Val::ZERO));
    }
    pub fn bne(&mut self, rs: u8, target: &str) {
        let idx = self.instrs.len();
        self.fixups.push((idx, target.to_owned()));
        self.emit(MicroInstr::new(OP_BNE, rs, 0, 0, Val::ZERO));
    }
    /// Branches to `target` if `r0 == val` (preserves `r0, r1, r3, E` on fallthrough; clobbers `r2`).
    pub fn beq_imm(&mut self, val: u64, target: &str) {
        self.mov_from_r0(2);
        self.movi(val);
        self.beq(2, target);
        self.mov_to_r0(2);
    }
    /// Branches to `target` if `r0 != val` (preserves `r0, r1, r3, E` on both taken and
    /// fallthrough paths for non-`"fail"` targets; clobbers `r2`).
    pub fn bne_imm(&mut self, val: u64, target: &str) {
        self.mov_from_r0(2);
        self.movi(val);
        if target == "fail" {
            self.bne(2, target);
        } else {
            let skip = format!("__bne_imm_skip_{}", self.tmp_label_ctr);
            self.tmp_label_ctr += 1;
            self.beq(2, &skip);
            self.mov_to_r0(2);
            self.jmp(target);
            self.label(&skip);
        }
    }
    pub fn jmp(&mut self, target: &str) {
        let idx = self.instrs.len();
        self.fixups.push((idx, target.to_owned()));
        self.emit(MicroInstr::new(OP_JMP_JAL_JR, 0, 0, 0, Val::ZERO));
    }
    /// Subroutine call: saves `pc + 1` in `r3` and jumps to `target`.
    pub fn jal(&mut self, target: &str) {
        let idx = self.instrs.len();
        self.fixups.push((idx, target.to_owned()));
        self.emit(MicroInstr::new(OP_JMP_JAL_JR, 0, 1, 0, Val::ZERO));
    }
    /// Subroutine return: jumps to `r3`.
    pub fn ret(&mut self) {
        self.emit(MicroInstr::new(OP_JMP_JAL_JR, 0, 0, 1, Val::ZERO));
    }
    pub fn read_wit_scalar(&mut self) {
        self.emit(MicroInstr::new(OP_READ_WIT_SCALAR, 0, 0, 0, Val::ZERO));
    }
    pub fn read_wit_ext5(&mut self) {
        self.emit(MicroInstr::new(OP_READ_WIT_EXT5, 0, 0, 0, Val::ZERO));
    }
    /// Asserts `r0 == r[rs]` by jumping to `fail_label` if unequal (where `fail_label` halts with `r0 = 0`,
    /// which violates `HALT_ACCEPT`!).
    pub fn assert_eq_r(&mut self, rs: u8, fail_label: &str) {
        self.bne(rs, fail_label);
    }
    pub fn halt_accept(&mut self) {
        self.emit(MicroInstr::new(OP_HALT_ACCEPT, 0, 0, 0, Val::ZERO));
    }

    // --- Memory & Bank-0 `Ext5` FMA helpers (`addr = r1 + off`) ---
    pub fn load_mem(&mut self, off: u64) {
        self.emit(MicroInstr::new(OP_LOAD_MEM, 0, 0, 0, Val::from_u64(off)));
    }
    pub fn store_mem(&mut self, off: u64) {
        self.emit(MicroInstr::new(OP_STORE_MEM, 0, 0, 0, Val::from_u64(off)));
    }
    pub fn ext5_mul_mem(&mut self, off: u64) {
        self.emit(MicroInstr::new(OP_EXT5_MUL_MEM, 0, 0, 0, Val::from_u64(off)));
    }
    pub fn ext5_add_mem(&mut self, off: u64) {
        self.emit(MicroInstr::new(OP_EXT5_ADD_MEM, 0, 0, 0, Val::from_u64(off)));
    }
    pub fn ext5_sub_mem(&mut self, off: u64) {
        self.emit(MicroInstr::new(OP_EXT5_SUB_MEM, 0, 0, 0, Val::from_u64(off)));
    }
    pub fn ext5_mul_r0(&mut self) {
        self.emit(MicroInstr::new(OP_EXT5_MUL_R0, 0, 0, 0, Val::ZERO));
    }
    /// Sets `E' = [r0, 0, 0, 0, 0]`.
    pub fn ext5_from_r0(&mut self) {
        self.emit(MicroInstr::new(OP_EXT5_MUL_X_ADD_R0, 0, 0, 0, Val::ZERO));
    }
    /// Sets `E' = E * X + [r0, 0, 0, 0, 0]`.
    pub fn ext5_mul_x_add_r0(&mut self) {
        self.emit(MicroInstr::new(OP_EXT5_MUL_X_ADD_R0, 0, 1, 0, Val::ZERO));
    }
    /// Sets `r0' = E[limb]`, preserving `E`.
    pub fn ext5_get_limb(&mut self, limb: u8) {
        assert!(limb < 5);
        self.emit(MicroInstr::new(OP_EXT5_GET_LIMB, limb, 0, 0, Val::ZERO));
    }

    // --- Convenience absolute-address helpers (clobber `r1`!) ---
    pub fn load_abs(&mut self, addr: u64) {
        self.set_reg(1, addr);
        self.load_mem(0);
    }
    pub fn store_abs(&mut self, addr: u64) {
        self.set_reg(1, addr);
        self.store_mem(0);
    }
    pub fn store_r0_abs(&mut self, addr: u64) {
        self.ext5_from_r0();
        self.store_abs(addr);
        self.ext5_get_limb(0);
    }
    pub fn ext5_mul_abs(&mut self, addr: u64) {
        self.set_reg(1, addr);
        self.ext5_mul_mem(0);
    }
    pub fn ext5_add_abs(&mut self, addr: u64) {
        self.set_reg(1, addr);
        self.ext5_add_mem(0);
    }
    pub fn ext5_sub_abs(&mut self, addr: u64) {
        self.set_reg(1, addr);
        self.ext5_sub_mem(0);
    }

    // --- I/O, `BLAKE2b`, and `SPLIT_U64` helpers ---
    /// Reads `TAG_PUB_IO(r1 + off)` into `(r0', r1', r2', r3')`.
    pub fn read_pub_io(&mut self, off: u64) {
        self.emit(MicroInstr::new(OP_READ_PUB_IO, 0, 0, 0, Val::from_u64(off)));
    }
    /// Dispatches `d_chain(h_cur = r0, t_lo = r1, f0 = r2, is_first, dom_or_hprev = r3)`.
    pub fn b2_compress_init(&mut self, is_first: bool) {
        self.emit(MicroInstr::new(
            OP_B2_COMPRESS_INIT,
            0,
            u8::from(is_first),
            0,
            Val::ZERO,
        ));
    }
    /// Dispatches `d_merkle(h_node = r0, h_left = r1, h_right = r2, is_v7)`.
    pub fn b2_merkle_node(&mut self, is_v7: bool) {
        self.emit(MicroInstr::new(
            OP_B2_MERKLE_NODE,
            0,
            u8::from(is_v7),
            0,
            Val::ZERO,
        ));
    }
    /// Feeds canonical `< p` pair `(w0 = r1, w1 = r2)` to `TAG_U64_PACK(pair_id = r0)`.
    pub fn b2_feed_val_pair(&mut self) {
        self.emit(MicroInstr::new(OP_B2_FEED_VAL_PAIR, 0, 0, 0, Val::ZERO));
    }
    /// Feeds arbitrary 64-bit pair `(lo0=r0, hi0=r1, lo1=r2, hi1=r3)` to `TAG_U64_PACK(pair_id = E[0])`.
    pub fn b2_feed_u32_pair(&mut self) {
        self.emit(MicroInstr::new(OP_B2_FEED_U32_PAIR, 0, 0, 0, Val::ZERO));
    }
    /// Feeds all 8 words (`64 B`) of `TAG_B2_OUT(h_src = r1)` to `TAG_U64_PACK(pair_base = r0 .. +4)`.
    pub fn b2_feed_state(&mut self) {
        self.emit(MicroInstr::new(OP_B2_FEED_STATE, 0, 0, 0, Val::ZERO));
    }
    /// Reads lane `0..3` of `TAG_B2_OUT(h_src = r0)` into `(r0', r1', r2', r3')`.
    pub fn b2_read_out_lane(&mut self, lane: u8) {
        assert!(lane < 4);
        self.emit(MicroInstr::new(OP_B2_READ_OUT_LANE, 0, lane, 0, Val::ZERO));
    }
    /// Splits `r0` (`< p`) via `d_pack`: `1`→`(lo32, hi32)`, `2`→`(byte0, r0>>8)`, `3`→`(bit0, r0>>1)` into `(r0', r1')`.
    pub fn split_u64(&mut self, mode: u8) {
        assert!((1..=3).contains(&mode));
        self.emit(MicroInstr::new(OP_SPLIT_U64, 0, mode, 0, Val::ZERO));
    }

    /// Emits a standard rejection trap (`r0 = 0; HALT_ACCEPT` — fails AIR constraint `r0 == 1`).
    pub fn emit_fail_trap(&mut self, label: &str) {
        self.label(label);
        self.movi(0);
        self.halt_accept();
    }

    /// Resolves all label & ROM-start fixups and pads to a positive multiple of 8 instructions (`< 65535`).
    pub fn finish(mut self) -> Vec<MicroInstr> {
        for (idx, lbl) in self.fixups {
            let target = *self
                .labels
                .get(&lbl)
                .unwrap_or_else(|| panic!("unresolved MicroVM label `{lbl}`"));
            self.instrs[idx].imm = Val::from_u64(target as u64);
        }
        while self.instrs.is_empty() || !self.instrs.len().is_multiple_of(8) {
            self.instrs.push(MicroInstr::nop());
        }
        assert!(
            self.instrs.len() < PC_HALT_SENTINEL as usize,
            "ROM overflow: {} >= 65535",
            self.instrs.len()
        );
        let rom_b2_start = Val::from_u64((26 * (self.instrs.len() / 8)) as u64);
        for idx in self.rom_b2_start_fixups {
            self.instrs[idx].imm = rom_b2_start;
        }
        self.instrs
    }
}

/// Recorded step of a deterministic `MicroVM` execution (1-to-1 with `s_CPU` AIR rows).
#[derive(Clone, Debug)]
pub struct MicroVmStep {
    pub step: usize,
    pub pc: usize,
    pub pc_next: usize,
    pub step_next: usize,
    pub r: [Val; 4],
    pub r_next: [Val; 4],
    pub e: [Val; 5],
    pub e_next: [Val; 5],
    pub instr: MicroInstr,
    pub mem_prev_ts: usize,
    pub mem_old: [Val; 5],
}

/// Recorded runtime `d_chain` (`B2_COMPRESS_INIT` / `B2_FEED_STATE`), `d_merkle`, or `d_pack` event.
#[derive(Clone, Debug)]
pub enum MicroVmCoprocEvent {
    B2CompressInit {
        call_id: usize,
        h_cur: usize,
        t_lo: u32,
        f0: bool,
        is_first: bool,
        dom_or_hprev: usize,
        h_in: [u64; 8],
        msg: [u64; 16],
    },
    B2MerkleNode {
        call_id: usize,
        h_node: usize,
        h_left: usize,
        h_right: usize,
        is_v7: bool,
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

/// Complete execution trace returned by [`run_micro_vm`].
#[derive(Clone, Debug)]
pub struct MicroVmTrace {
    pub steps: Vec<MicroVmStep>,
    pub rom_mults: Vec<u64>,
    pub mem_final_ts: Vec<usize>,
    pub mem_final_val: Vec<[Val; 5]>,
    pub coproc_events: Vec<MicroVmCoprocEvent>,
    pub b2_out_reads: BTreeMap<(usize, usize), u64>,
    pub wit_scalars_consumed: usize,
    pub wit_ext5s_consumed: usize,
}

#[inline]
pub(crate) fn ext5_to_arr(e: Ext5) -> [Val; 5] {
    let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&e);
    [s[0], s[1], s[2], s[3], s[4]]
}

#[inline]
fn arr_to_ext5(a: [Val; 5]) -> Ext5 {
    ext5_from_coeffs(a)
}

/// Executes `prog` deterministically from `(step = 0, pc = 0, r = 0, E = 0, mem = 0)` until
/// `HALT_ACCEPT` with `r0 == 1`, enforcing all bounds (`step < 2^24`, `addr < mem_size`,
/// `pc < prog.len()`). Returns `Err` if the program rejects (`r0 != 1` at halt), exceeds
/// `max_steps`, or violates any invariant.
pub fn run_micro_vm(
    prog: &[MicroInstr],
    pub_io: &BTreeMap<u64, [u32; 4]>,
    wit_scalars: &[Val],
    wit_ext5s: &[Ext5],
    mem_size: usize,
    max_steps: usize,
) -> Result<MicroVmTrace, String> {
    assert!((1..=65536).contains(&mem_size));
    assert!(max_steps < (1 << 24));
    execute_micro_vm::<true, true>(
        prog, pub_io, wit_scalars, wit_ext5s, mem_size, max_steps, |_| Ok(()),
    )
    .map(|(trace, _)| trace)
}

/// Counts from executing the program without materializing an AIR trace.
pub(crate) struct ExecutionCounts {
    pub steps: usize,
    pub coproc_events: usize,
    pub runtime_compressions: usize,
    pub compute_macro_rows: usize,
}

/// Benchmarks may run past the 16-bit memory and 24-bit time limits of
/// CoreChipAir. Only counters leave this function. No truncated timestamps
/// or addresses are ever used to construct witness columns.
pub(crate) fn count_micro_vm(
    prog: &[MicroInstr],
    pub_io: &BTreeMap<u64, [u32; 4]>,
    wit_scalars: &[Val],
    wit_ext5s: &[Ext5],
    mem_size: usize,
    max_steps: usize,
) -> Result<ExecutionCounts, String> {
    let (trace, counts) = execute_micro_vm::<false, false>(
        prog, pub_io, wit_scalars, wit_ext5s, mem_size, max_steps, |_| Ok(()),
    )?;
    if trace.wit_scalars_consumed != wit_scalars.len() || trace.wit_ext5s_consumed != wit_ext5s.len() {
        return Err("unused witness tape at halt".into());
    }
    Ok(counts)
}

fn execute_micro_vm<const RECORD_STEPS: bool, const RECORD_EVENTS: bool>(
    prog: &[MicroInstr],
    pub_io: &BTreeMap<u64, [u32; 4]>,
    wit_scalars: &[Val],
    wit_ext5s: &[Ext5],
    mem_size: usize,
    max_steps: usize,
    mut visit: impl FnMut(&MicroVmStep) -> Result<(), String>,
) -> Result<(MicroVmTrace, ExecutionCounts), String> {
    assert!(
        !prog.is_empty() && prog.len().is_multiple_of(8) && prog.len() < PC_HALT_SENTINEL as usize
    );

    let rom_blks = prog.len() / 8;
    let mut mem_val = vec![[Val::ZERO; 5]; mem_size];
    let mut mem_ts = vec![0usize; mem_size];
    let mut rom_mults = vec![0u64; prog.len()];
    let mut steps = Vec::new();
    let mut coproc_events = Vec::new();
    let mut event_count = 0usize;
    let mut record_event = |event| {
        event_count += 1;
        if RECORD_EVENTS {
            coproc_events.push(event);
        }
    };
    let mut b2_out_reads: BTreeMap<(usize, usize), u64> = BTreeMap::new();

    // Pending `TAG_U64_PACK(pair_id -> (w0, w1))` fed before `B2_COMPRESS_INIT(h_cur)`.
    let mut pending_pairs: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
    let mut b2_outputs: BTreeMap<usize, Digest64> = BTreeMap::new();
    let mut next_expected_comp = rom_blks;

    let mut step = 0usize;
    let mut pc = 0usize;
    let mut last_jump_pc = 0usize;
    let mut r = [Val::ZERO; 4];
    let mut e = [Val::ZERO; 5];
    let mut ws_idx = 0usize;
    let mut we_idx = 0usize;

    loop {
        if step >= max_steps {
            return Err(format!("MicroVM step limit ({max_steps}) exceeded at pc={pc}"));
        }
        if pc >= prog.len() {
            return Err(format!("MicroVM pc out of bounds: {pc} >= {}", prog.len()));
        }
        let instr = prog[pc];
        rom_mults[pc] += 1;

        let mut pc_next = pc + 1;
        let mut step_next = step + 1;
        let mut r_next = r;
        let mut e_next = e;
        let mut mem_prev_ts = 0usize;
        let mut mem_old = [Val::ZERO; 5];

        match instr.op {
            OP_ADD_LIN => {
                let v_sel = r[instr.a0 as usize];
                r_next[0] =
                    Val::from_u64(instr.a1 as u64) * r[0] + Val::from_u64(instr.a2 as u64) * v_sel
                        + instr.imm;
            }
            OP_SUB => {
                let v_sel = r[instr.a0 as usize];
                r_next[0] = r[0] - v_sel + instr.imm;
            }
            OP_MUL => {
                let v_sel = r[instr.a0 as usize];
                r_next[0] = r[0] * v_sel + instr.imm;
            }
            OP_MOV_FROM_R0 => {
                r_next[instr.a0 as usize] = r[0];
            }
            OP_BEQ => {
                let v_sel = r[instr.a0 as usize];
                if r[0] == v_sel {
                    pc_next = instr.imm.as_canonical_u64() as usize;
                }
            }
            OP_BNE => {
                let v_sel = r[instr.a0 as usize];
                if r[0] != v_sel {
                    pc_next = instr.imm.as_canonical_u64() as usize;
                }
            }
            OP_JMP_JAL_JR => {
                if instr.a1 == 1 {
                    r_next[3] = Val::from_u64((pc + 1) as u64);
                }
                pc_next = if instr.a2 == 1 {
                    r[3].as_canonical_u64() as usize
                } else {
                    instr.imm.as_canonical_u64() as usize
                };
            }
            OP_READ_WIT_SCALAR => {
                if ws_idx >= wit_scalars.len() {
                    return Err(format!("witness scalar tape exhausted at step={step}, pc={pc}"));
                }
                r_next[0] = wit_scalars[ws_idx];
                ws_idx += 1;
            }
            OP_READ_WIT_EXT5 => {
                if we_idx >= wit_ext5s.len() {
                    return Err(format!("witness Ext5 tape exhausted at step={step}, pc={pc}"));
                }
                e_next = ext5_to_arr(wit_ext5s[we_idx]);
                we_idx += 1;
            }
            OP_HALT_ACCEPT => {
                if r[0] != Val::ONE {
                    let sp_cur = mem_val[ram::SP as usize][0].as_canonical_u64() as usize;
                    let caller_ra = if sp_cur > ram::CALL_STACK_BASE as usize && sp_cur <= mem_size {
                        mem_val[sp_cur - 1][0].as_canonical_u64()
                    } else {
                        0
                    };
                    return Err(format!(
                        "MicroVM rejected at HALT_ACCEPT (step={step}, pc={pc}, last_jump_pc={last_jump_pc}, caller_ra={caller_ra}, ws={ws_idx}, we={we_idx}, r0={})",
                        r[0].as_canonical_u64()
                    ));
                }
                pc_next = PC_HALT_SENTINEL as usize;
                step_next = 0;
                r_next = [Val::ZERO; 4];
                e_next = [Val::ZERO; 5];
            }
            OP_LOAD_MEM | OP_STORE_MEM | OP_EXT5_MUL_MEM | OP_EXT5_ADD_MEM | OP_EXT5_SUB_MEM => {
                let addr_u = (r[1] + instr.imm).as_canonical_u64();
                let addr = usize::try_from(addr_u)
                    .ok()
                    .filter(|&a| a < mem_size)
                    .ok_or_else(|| format!("RAM addr out of bounds: {addr_u} >= {mem_size} at pc={pc}"))?;
                mem_prev_ts = mem_ts[addr];
                mem_old = mem_val[addr];
                mem_ts[addr] = step + 1;
                match instr.op {
                    OP_LOAD_MEM => {
                        e_next = mem_old;
                        r_next[0] = mem_old[0];
                    }
                    OP_STORE_MEM => {
                        mem_val[addr] = e;
                    }
                    OP_EXT5_MUL_MEM => {
                        e_next = ext5_to_arr(arr_to_ext5(e) * arr_to_ext5(mem_old));
                    }
                    OP_EXT5_ADD_MEM => {
                        e_next = ext5_to_arr(arr_to_ext5(e) + arr_to_ext5(mem_old));
                    }
                    OP_EXT5_SUB_MEM => {
                        e_next = ext5_to_arr(arr_to_ext5(e) - arr_to_ext5(mem_old));
                    }
                    _ => unreachable!(),
                }
            }
            OP_EXT5_MUL_R0 => {
                e_next = ext5_to_arr(arr_to_ext5(e) * ext5_from_base(r[0]));
            }
            OP_EXT5_MUL_X_ADD_R0 => {
                let b = if instr.a1 == 1 {
                    ext5_from_coeffs([Val::ZERO, Val::ONE, Val::ZERO, Val::ZERO, Val::ZERO])
                } else {
                    Ext5::ZERO
                };
                e_next = ext5_to_arr(arr_to_ext5(e) * b + ext5_from_base(r[0]));
            }
            OP_EXT5_GET_LIMB => {
                assert!(instr.a0 < 5);
                r_next[0] = e[instr.a0 as usize];
            }
            OP_READ_PUB_IO => {
                let io_idx = (r[1] + instr.imm).as_canonical_u64();
                let limbs = pub_io
                    .get(&io_idx)
                    .ok_or_else(|| format!("missing PUB_IO slot {io_idx} at pc={pc}"))?;
                for k in 0..4usize {
                    r_next[k] = Val::from_u64(limbs[k] as u64);
                }
            }
            OP_B2_COMPRESS_INIT => {
                let h_cur = r[0].as_canonical_u64() as usize;
                let expected_h = 26 * next_expected_comp;
                if h_cur != expected_h {
                    return Err(format!(
                        "B2_COMPRESS_INIT h_cur={h_cur} != expected {expected_h} at step={step}, pc={pc}"
                    ));
                }
                next_expected_comp += 1;
                let t_lo = r[1].as_canonical_u64() as u32;
                let f0 = r[2].as_canonical_u64() != 0;
                let is_first = instr.a1 != 0;
                let dom_or_hprev = r[3].as_canonical_u64() as usize;
                let h_in = if is_first {
                    assert!(dom_or_hprev < NUM_BLAKE2B_DOMAINS);
                    blake2b_domain_h0(dom_or_hprev)
                } else {
                    for l in 0..4usize {
                        *b2_out_reads.entry((dom_or_hprev, l)).or_insert(0) += 1;
                    }
                    *b2_outputs
                        .get(&dom_or_hprev)
                        .ok_or_else(|| format!("B2_COMPRESS_INIT unknown h_prev={dom_or_hprev}"))?
                };
                let mut msg = [0u64; 16];
                for p in 0..8usize {
                    let pid = (8 * h_cur + p) as u64;
                    let (w0, w1) = pending_pairs.remove(&pid).ok_or_else(|| {
                        format!("B2_COMPRESS_INIT missing msg pair {pid} (h_cur={h_cur}, p={p})")
                    })?;
                    msg[2 * p] = w0;
                    msg[2 * p + 1] = w1;
                }
                let out = blake2b_compress_ref(h_in, msg, t_lo, f0);
                b2_outputs.insert(h_cur, out);
                record_event(MicroVmCoprocEvent::B2CompressInit {
                    call_id: step,
                    h_cur,
                    t_lo,
                    f0,
                    is_first,
                    dom_or_hprev,
                    h_in,
                    msg,
                });
            }
            OP_B2_MERKLE_NODE => {
                let h_node = r[0].as_canonical_u64() as usize;
                let expected_h = 26 * next_expected_comp;
                if h_node != expected_h {
                    return Err(format!(
                        "B2_MERKLE_NODE h_node={h_node} != expected {expected_h} at step={step}, pc={pc}"
                    ));
                }
                next_expected_comp += 1;
                let h_left = r[1].as_canonical_u64() as usize;
                let h_right = r[2].as_canonical_u64() as usize;
                let is_v7 = instr.a1 != 0;
                let left = *b2_outputs
                    .get(&h_left)
                    .ok_or_else(|| format!("B2_MERKLE_NODE unknown h_left={h_left}"))?;
                let right = *b2_outputs
                    .get(&h_right)
                    .ok_or_else(|| format!("B2_MERKLE_NODE unknown h_right={h_right}"))?;
                for l in 0..4usize {
                    *b2_out_reads.entry((h_left, l)).or_insert(0) += 1;
                    *b2_out_reads.entry((h_right, l)).or_insert(0) += 1;
                }
                let dom = if is_v7 {
                    DOM_V7_MERKLE_COMPRESS
                } else {
                    DOM_WHIR_NODE
                };
                let mut msg = [0u64; 16];
                msg[..8].copy_from_slice(&left);
                msg[8..16].copy_from_slice(&right);
                let out = blake2b_compress_ref(blake2b_domain_h0(dom), msg, 128, true);
                b2_outputs.insert(h_node, out);
                record_event(MicroVmCoprocEvent::B2MerkleNode {
                    call_id: step,
                    h_node,
                    h_left,
                    h_right,
                    is_v7,
                    left,
                    right,
                });
            }
            OP_B2_FEED_VAL_PAIR => {
                let pair_id = r[0].as_canonical_u64();
                let w0 = r[1].as_canonical_u64();
                let w1 = r[2].as_canonical_u64();
                if pending_pairs.insert(pair_id, (w0, w1)).is_some() {
                    return Err(format!("duplicate B2_FEED_VAL_PAIR pair_id={pair_id}"));
                }
                record_event(MicroVmCoprocEvent::PackCall {
                    call_id: step,
                    mode: 0,
                    w0,
                    w1,
                    pair_id,
                    out0: Val::from_u64(pair_id),
                    out1: Val::ZERO,
                });
            }
            OP_B2_FEED_U32_PAIR => {
                let lo0 = r[0].as_canonical_u64();
                let hi0 = r[1].as_canonical_u64();
                let lo1 = r[2].as_canonical_u64();
                let hi1 = r[3].as_canonical_u64();
                if (lo0 | hi0 | lo1 | hi1) > 0xFFFF_FFFF {
                    return Err(format!("B2_FEED_U32_PAIR non-u32 limb at step={step}, pc={pc}"));
                }
                let pair_id = e[0].as_canonical_u64();
                let w0 = lo0 | (hi0 << 32);
                let w1 = lo1 | (hi1 << 32);
                if pending_pairs.insert(pair_id, (w0, w1)).is_some() {
                    return Err(format!("duplicate B2_FEED_U32_PAIR pair_id={pair_id}"));
                }
                record_event(MicroVmCoprocEvent::PackCall {
                    call_id: step,
                    mode: 4,
                    w0,
                    w1,
                    pair_id,
                    out0: Val::from_u64(lo1),
                    out1: Val::from_u64(hi1),
                });
            }
            OP_B2_FEED_STATE => {
                let pair_base = r[0].as_canonical_u64();
                let h_state = r[1].as_canonical_u64() as usize;
                let dig = *b2_outputs
                    .get(&h_state)
                    .ok_or_else(|| format!("B2_FEED_STATE unknown h_state={h_state}"))?;
                for l in 0..4usize {
                    *b2_out_reads.entry((h_state, l)).or_insert(0) += 1;
                }
                for p in 0..4usize {
                    let pid = pair_base + p as u64;
                    if pending_pairs.insert(pid, (dig[2 * p], dig[2 * p + 1])).is_some() {
                        return Err(format!("duplicate B2_FEED_STATE pair_id={pid}"));
                    }
                }
                record_event(MicroVmCoprocEvent::B2FeedState {
                    call_id: step,
                    pair_base,
                    h_state,
                    digest: dig,
                });
            }
            OP_B2_READ_OUT_LANE => {
                let h_src = r[0].as_canonical_u64() as usize;
                let lane = instr.a1 as usize;
                assert!(lane < 4);
                let dig = *b2_outputs
                    .get(&h_src)
                    .ok_or_else(|| format!("B2_READ_OUT_LANE unknown h_src={h_src}"))?;
                *b2_out_reads.entry((h_src, lane)).or_insert(0) += 1;
                r_next[0] = Val::from_u64(lo32_u64(dig[lane]));
                r_next[1] = Val::from_u64(hi32_u64(dig[lane]));
                r_next[2] = Val::from_u64(lo32_u64(dig[4 + lane]));
                r_next[3] = Val::from_u64(hi32_u64(dig[4 + lane]));
            }
            OP_SPLIT_U64 => {
                let v = r[0].as_canonical_u64();
                let (o0, o1) = match instr.a1 {
                    SPLIT_MODE_U32 => (Val::from_u64(lo32_u64(v)), Val::from_u64(hi32_u64(v))),
                    SPLIT_MODE_BYTE => {
                        let b0 = Val::from_u64(v & 0xFF);
                        let q = (r[0] - b0) * Val::from_u64(INV_256_U64);
                        debug_assert_eq!(q.as_canonical_u64(), v >> 8);
                        (b0, q)
                    }
                    SPLIT_MODE_BIT => {
                        let bit0 = Val::from_u64(v & 1);
                        let q = (r[0] - bit0) * Val::from_u64(INV_2_U64);
                        debug_assert_eq!(q.as_canonical_u64(), v >> 1);
                        (bit0, q)
                    }
                    m => return Err(format!("invalid SPLIT_U64 mode {m}")),
                };
                r_next[0] = o0;
                r_next[1] = o1;
                record_event(MicroVmCoprocEvent::PackCall {
                    call_id: step,
                    mode: instr.a1,
                    w0: v,
                    w1: 0,
                    pair_id: 0,
                    out0: o0,
                    out1: o1,
                });
            }
            other => return Err(format!("unknown opcode {other} at pc={pc}")),
        }

        let halted = instr.op == OP_HALT_ACCEPT;
        let executed = MicroVmStep {
            step,
            pc,
            pc_next,
            step_next,
            r,
            r_next,
            e,
            e_next,
            instr,
            mem_prev_ts,
            mem_old,
        };
        visit(&executed)?;
        if RECORD_STEPS {
            steps.push(executed);
        }

        if halted {
            break;
        }
        step = step_next;
        if pc_next != pc + 1 {
            last_jump_pc = pc;
        }
        pc = pc_next;
        r = r_next;
        e = e_next;
    }

    if !pending_pairs.is_empty() {
        return Err(format!(
            "MicroVM left {} unconsumed TAG_U64_PACK pairs at halt",
            pending_pairs.len()
        ));
    }

    let counts = ExecutionCounts {
        steps: step + 1,
        coproc_events: event_count,
        runtime_compressions: next_expected_comp - rom_blks,
        compute_macro_rows: compute_macro_rows(
            prog.len(), next_expected_comp - rom_blks, event_count, mem_size, step + 1,
        ),
    };
    let trace = MicroVmTrace {
        steps,
        rom_mults,
        mem_final_ts: mem_ts,
        mem_final_val: mem_val,
        coproc_events,
        b2_out_reads,
        wit_scalars_consumed: ws_idx,
        wit_ext5s_consumed: we_idx,
    };
    Ok((trace, counts))
}

#[inline]
pub(crate) fn set_u64_bytes(dst: &mut [Val], w: u64) {
    for (j, slot) in dst.iter_mut().take(8).enumerate() {
        *slot = Val::from_u64((w >> (8 * j)) & 0xFF);
    }
}

#[inline]
pub(crate) fn byte_u64(w: u64, j: usize) -> u8 {
    ((w >> (8 * j)) & 0xFF) as u8
}

#[inline]
pub(crate) fn canon_inv_chk(w: u64) -> (Val, Val) {
    let hi = hi32_u64(w);
    if hi == 0xFFFF_FFFF {
        assert_eq!(lo32_u64(w), 0, "expected canonical Goldilocks word < p");
        (Val::ZERO, Val::ZERO)
    } else {
        (Val::from_u64(0xFFFF_FFFF - hi).inverse(), Val::ONE)
    }
}

pub(crate) struct AirCompilerState {
    pub(crate) b2_rows: Vec<[[Val; AIR_NUM_COLS]; AIR_BANKS]>,
    pub(crate) aux_rows: Vec<[[Val; AIR_NUM_COLS]; AIR_BANKS]>,
    pub(crate) b2_fin_row_idx: BTreeMap<usize, usize>,
    pub(crate) b2_out_reads: BTreeMap<(usize, usize), u64>,
    pub(crate) xor_mults: Vec<u64>,
    pub(crate) carry4_mults: [u64; 81],
    pub(crate) dom_mults: [u64; 32],
}

impl AirCompilerState {
    pub(crate) fn new() -> Self {
        Self {
            b2_rows: Vec::new(),
            aux_rows: Vec::new(),
            b2_fin_row_idx: BTreeMap::new(),
            b2_out_reads: BTreeMap::new(),
            xor_mults: vec![0u64; 65536],
            carry4_mults: [0u64; 81],
            dom_mults: [0u64; 32],
        }
    }

    #[inline]
    pub(crate) fn tally_xor(&mut self, u: u8, v: u8) {
        self.xor_mults[((u as usize) << 8) | (v as usize)] += 1;
    }

    #[inline]
    pub(crate) fn tally_xor_u64(&mut self, w: u64) {
        for j in 0..8usize {
            self.tally_xor(byte_u64(w, j), 0);
        }
    }

    pub(crate) fn push_b2_compress(
        &mut self,
        h_in: [u64; 8],
        msg: [u64; 16],
        t_lo: u32,
        f0: bool,
    ) -> (usize, [u64; 8]) {
        let (h_init, h_out) = self.push_b2_body(0, h_in, msg, t_lo, f0);
        self.push_b2_messages(h_init, &msg);
        (h_init, h_out)
    }

    // Row indices inside the scratch buffer are local. Hash handles always
    // refer to the full trace, including any already emitted B2 blocks.
    fn push_b2_body(
        &mut self,
        emitted: usize,
        h_in: [u64; 8],
        msg: [u64; 16],
        t_lo: u32,
        f0: bool,
    ) -> (usize, [u64; 8]) {
        let base = emitted + self.b2_rows.len();
        assert_eq!(base % BLAKE2B_MACRO_ROWS, 0);
        let h_init = base >> 2;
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
            row[3][17] = Val::ONE; // s_B_init
            self.b2_rows.push(row);

            self.tally_xor_u64(h_in[l]);
            if l == 1 {
                for r in 0..4usize {
                    self.tally_xor(byte_u64(BLAKE2B_IV[4], r), byte_u64(t_lo as u64, r));
                }
            }
        }

        let mut v = v_init;
        for sig in &BLAKE2B_SIGMA {
            for l in 0..4usize {
                let (a2, b2, c2, d2) =
                    self.push_g_row(v[l], v[4 + l], v[8 + l], v[12 + l], msg[sig[2 * l]], msg[sig[2 * l + 1]]);
                v[l] = a2;
                v[4 + l] = b2;
                v[8 + l] = c2;
                v[12 + l] = d2;
            }
            let diags = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)];
            for (l, &(ia, ib, ic, id)) in diags.iter().enumerate() {
                let (a2, b2, c2, d2) = self.push_g_row(
                    v[ia],
                    v[ib],
                    v[ic],
                    v[id],
                    msg[sig[8 + 2 * l]],
                    msg[sig[8 + 2 * l + 1]],
                );
                v[ia] = a2;
                v[ib] = b2;
                v[ic] = c2;
                v[id] = d2;
            }
        }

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
            row[3][19] = Val::ONE; // s_B_fin
            self.b2_rows.push(row);

            for j in 0..8usize {
                self.tally_xor(byte_u64(v[l], j), byte_u64(v[8 + l], j));
                self.tally_xor(byte_u64(v[4 + l], j), byte_u64(v[12 + l], j));
                self.tally_xor(byte_u64(h_in[l], j), byte_u64(t0, j));
                self.tally_xor(byte_u64(h_in[4 + l], j), byte_u64(t1, j));
            }
        }

        (h_init, h_out)
    }

    fn push_b2_messages(&mut self, h_init: usize, msg: &[u64; 16]) {
        for q in 0..4usize {
            let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            for k in 0..16usize {
                row[0][k] = Val::from_u64(lo32_u64(msg[k]));
                row[1][k] = Val::from_u64(hi32_u64(msg[k]));
            }
            row[2][0] = Val::from_u64(h_init as u64);
            row[3][8 + q] = Val::ONE; // s_Mq
            self.aux_rows.push(row);
        }
    }

    fn push_g_row(&mut self, a: u64, b: u64, c: u64, d: u64, x: u64, y: u64) -> (u64, u64, u64, u64) {
        let c_lo1 = ((lo32_u64(a) + lo32_u64(b) + lo32_u64(x)) >> 32) as usize;
        let c_hi1 = ((hi32_u64(a) + hi32_u64(b) + hi32_u64(x) + c_lo1 as u64) >> 32) as usize;
        let a1 = a.wrapping_add(b).wrapping_add(x);
        let d1 = (d ^ a1).rotate_right(32);
        let c1 = c.wrapping_add(d1);
        let b1 = (b ^ c1).rotate_right(24);

        let c_lo3 = ((lo32_u64(a1) + lo32_u64(b1) + lo32_u64(y)) >> 32) as usize;
        let c_hi3 = ((hi32_u64(a1) + hi32_u64(b1) + hi32_u64(y) + c_lo3 as u64) >> 32) as usize;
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
        row[3][16] = Val::ONE; // s_G
        self.b2_rows.push(row);

        for j in 0..8usize {
            self.tally_xor(byte_u64(d, j), byte_u64(a1, j));
            self.tally_xor(byte_u64(b, j), byte_u64(c1, j));
            self.tally_xor(byte_u64(d1, j), byte_u64(a2, j));
            self.tally_xor(byte_u64(b1, j), byte_u64(c2, j));
        }
        let c4_idx = ((c_lo1 * 3 + c_hi1) * 3 + c_lo3) * 3 + c_hi3;
        self.carry4_mults[c4_idx] += 1;
        (a2, b2, c2, d2)
    }
}

/// A macro-row in bank-major order. Bank b, column c holds the value
/// at column c, ordinary row 4*g+b for macro index g.
pub type MicroVmAirRow = [[Val; AIR_NUM_COLS]; AIR_BANKS];

fn emit_rom(st: &mut AirCompilerState, prog: &[MicroInstr], rom_mults: &[u64]) {
    let rom_blks = prog.len() / 8;
    // 1. Emit ROM `BLAKE2b-512` hash-chain (`comp = 0..rom_blks`), `d_chain(is_rom_blk=1)`,
    //    `d_pub(progRomDigest64)`, and `s_Rom` rows (`pc = 0..prog.len()`).
    let mut h_state = blake2b_domain_h0(DOM_WHIR_TX_INIT);
    let mut prev_h = 0usize;
    let mut last_h = 0usize;
    for blk in 0..rom_blks {
        let mut msg = [0u64; 16];
        for slot in 0..8usize {
            let pc = 8 * blk + slot;
            let e16 = encode_rom_entry_16b(pc, prog[pc]);
            msg[2 * slot] = u64::from_le_bytes(e16[0..8].try_into().unwrap());
            msg[2 * slot + 1] = u64::from_le_bytes(e16[8..16].try_into().unwrap());
        }
        let t_lo = (128 * (blk + 1)) as u32;
        let is_last = blk + 1 == rom_blks;
        let (h_cur, h_next) = st.push_b2_compress(h_state, msg, t_lo, is_last);
        debug_assert_eq!(h_cur, 26 * blk);

        // `d_chain` (`is_rom_blk = 1`):
        let mut dc_row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        for k in 0..8usize {
            dc_row[0][2 * k] = Val::from_u64(lo32_u64(h_state[k]));
            dc_row[0][2 * k + 1] = Val::from_u64(hi32_u64(h_state[k]));
        }
        dc_row[2][0] = Val::from_u64(t_lo as u64);
        dc_row[2][1] = Val::from_u64(u64::from(is_last)); // f0
        dc_row[2][2] = Val::from_u64(h_cur as u64);
        dc_row[2][3] = Val::from_u64(if blk == 0 { 0 } else { prev_h as u64 });
        dc_row[2][4] = Val::from_u64(u64::from(blk == 0)); // is_first
        dc_row[2][6] = Val::ONE; // is_rom_blk
        dc_row[2][7] = Val::ONE; // has_b2_in
        dc_row[2][8] = Val::from_u64(DOM_WHIR_TX_INIT as u64);
        dc_row[2][12] = Val::from_u64(blk as u64);
        dc_row[2][13] = Val::from_u64(u64::from(is_last)); // rom_is_last
        dc_row[2][14] = Val::from_u64(u64::from(blk == 0)); // is_rom_first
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

    // `d_pub` (`progRomDigest64` + `blk_last` + `TAG_ROM_HASH_CHAIN`):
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
    du_row[2][2] = Val::from_u64((rom_blks - 1) as u64);
    du_row[3][15] = Val::ONE; // d_pub
    st.aux_rows.push(du_row);

    // `s_Rom` rows (`pc = 0..prog.len()`):
    for (pc, &instr) in prog.iter().enumerate() {
        let blk = pc / 8;
        let slot = pc % 8;
        let h_blk = 26 * blk;
        let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let pc_b0 = (pc & 0xFF) as u8;
        let pc_b1 = ((pc >> 8) & 0xFF) as u8;
        row[0][0] = Val::from_u64(pc as u64);
        row[0][1] = Val::from_u64(pc_b0 as u64);
        row[0][2] = Val::from_u64(pc_b1 as u64);
        row[0][3] = Val::from_u64(h_blk as u64);
        row[0][4] = Val::from_u64(blk as u64);
        row[0][5] = Val::from_u64(slot as u64);
        row[0][6] = Val::from_u64((slot & 1) as u64);
        row[0][7] = Val::from_u64(((slot >> 1) & 1) as u64);
        row[0][8] = Val::from_u64(((slot >> 2) & 1) as u64);
        row[0][9] = Val::from_u64(instr.op as u64);
        row[0][10] = Val::from_u64(instr.a0 as u64);
        row[0][11] = Val::from_u64(instr.a1 as u64);
        row[0][12] = Val::from_u64(instr.a2 as u64);
        row[0][13] = Val::from_u64(rom_mults[pc]);

        let imm_u = instr.imm.as_canonical_u64();
        set_u64_bytes(&mut row[1][0..8], imm_u);
        let (inv_d, chk) = canon_inv_chk(imm_u);
        row[1][8] = inv_d;
        row[1][9] = chk;
        row[3][6] = Val::ONE; // s_Rom
        st.aux_rows.push(row);

        st.tally_xor(pc_b0, 0);
        st.tally_xor(pc_b1, 0);
        st.tally_xor(instr.op, 0);
        st.tally_xor(instr.a0, 0);
        st.tally_xor(instr.a1, 0);
        st.tally_xor(instr.a2, 0);
        st.tally_xor_u64(imm_u);
    }
}

// The column compiler produces both sections together. The streaming
// compiler visits each event twice so B2 rows stay contiguous and no
// buffer proportional to the number of emitted rows is needed.
#[derive(Copy, Clone)]
enum CoprocPass {
    Together,
    B2Only(usize),
    AuxOnly,
}

impl CoprocPass {
    fn compression(
        self,
        st: &mut AirCompilerState,
        expected: usize,
        h_in: Digest64,
        msg: [u64; 16],
        t_lo: u32,
        f0: bool,
    ) -> bool {
        match self {
            Self::Together => {
                let (handle, _) = st.push_b2_compress(h_in, msg, t_lo, f0);
                assert_eq!(handle, expected);
                true
            }
            Self::B2Only(emitted) => {
                let (handle, _) = st.push_b2_body(emitted, h_in, msg, t_lo, f0);
                assert_eq!(handle, expected);
                false
            }
            Self::AuxOnly => {
                st.push_b2_messages(expected, &msg);
                true
            }
        }
    }
}

fn emit_coprocessor(st: &mut AirCompilerState, ev: &MicroVmCoprocEvent, pass: CoprocPass) {
    if matches!(pass, CoprocPass::B2Only(_))
        && !matches!(ev, MicroVmCoprocEvent::B2CompressInit { .. } | MicroVmCoprocEvent::B2MerkleNode { .. })
    {
        return;
    }
    match ev {
        MicroVmCoprocEvent::B2CompressInit {
            call_id,
            h_cur,
            t_lo,
            f0,
            is_first,
            dom_or_hprev,
            h_in,
            msg,
        } => {
            if !pass.compression(st, *h_cur, *h_in, *msg, *t_lo, *f0) {
                return;
            }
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
            row[2][7] = Val::ONE; // has_b2_in
            row[2][8] = Val::from_u64(if *is_first { *dom_or_hprev as u64 } else { 0 });
            row[2][11] = Val::from_u64(*call_id as u64);
            row[2][15] = Val::from_u64(*dom_or_hprev as u64);
            row[3][14] = Val::ONE; // d_chain
            st.aux_rows.push(row);
            if *is_first {
                st.dom_mults[*dom_or_hprev] += 1;
            }
        }
        MicroVmCoprocEvent::B2MerkleNode {
            call_id,
            h_node,
            h_left,
            h_right,
            is_v7,
            left,
            right,
        } => {
            let dom = if *is_v7 {
                DOM_V7_MERKLE_COMPRESS
            } else {
                DOM_WHIR_NODE
            };
            let mut msg = [0u64; 16];
            msg[..8].copy_from_slice(left);
            msg[8..16].copy_from_slice(right);
            if !pass.compression(st, *h_node, blake2b_domain_h0(dom), msg, 128, true) {
                return;
            }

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
            row[2][3] = Val::from_u64(u64::from(*is_v7));
            row[2][4] = Val::from_u64(*call_id as u64);
            row[3][12] = Val::ONE; // d_merkle
            st.aux_rows.push(row);
        }
        MicroVmCoprocEvent::B2FeedState {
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
            row[2][5] = Val::ONE; // has_state_msg
            row[2][9] = Val::from_u64(*h_state as u64);
            row[2][10] = Val::from_u64(*pair_base);
            row[2][11] = Val::from_u64(*call_id as u64);
            row[3][14] = Val::ONE; // d_chain
            st.aux_rows.push(row);
        }
        MicroVmCoprocEvent::PackCall {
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

fn memory_row<const WIDE: bool>(
    st: &mut AirCompilerState,
    addr: usize,
    fts: usize,
    fv: [Val; 5],
) -> MicroVmAirRow {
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
    st.tally_xor(ab0, 0);
    st.tally_xor(ab1, 0);
    st.tally_xor(fb0, 0);
    st.tally_xor(fb1, 0);
    st.tally_xor(fb2, 0);
    if WIDE {
        st.tally_xor((addr >> 16) as u8, 0);
        st.tally_xor((fts >> 24) as u8, 0);
    }
    row
}

fn cpu_row<const WIDE: bool>(st: &mut AirCompilerState, s: &MicroVmStep) -> MicroVmAirRow {
    let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    let sb0 = (s.step & 0xFF) as u8;
    let sb1 = ((s.step >> 8) & 0xFF) as u8;
    let sb2 = ((s.step >> 16) & 0xFF) as u8;
    st.tally_xor(sb0, 0);
    st.tally_xor(sb1, 0);
    st.tally_xor(sb2, 0);
    if WIDE {
        st.tally_xor((s.step >> 24) as u8, 0);
    }

    // Shared Bank 1 header:
    row[1][0] = Val::from_u64(s.step as u64);
    row[1][1] = Val::from_u64(s.pc as u64);
    row[1][2..6].copy_from_slice(&s.r);
    row[1][6] = Val::from_u64(s.pc_next as u64);
    row[1][7..11].copy_from_slice(&s.r_next);
    row[1][11] = Val::from_u64(s.step_next as u64);
    row[1][12] = Val::from_u64(sb0 as u64);
    row[1][13] = Val::from_u64(sb1 as u64);
    row[1][14] = Val::from_u64(sb2 as u64);
    row[1][15] = Val::from_u64(s.instr.op as u64);
    row[1][16] = Val::from_u64(s.instr.a0 as u64);
    row[1][17] = Val::from_u64(s.instr.a1 as u64);
    row[1][18] = Val::from_u64(s.instr.a2 as u64);
    row[1][19] = s.instr.imm;

    if s.instr.op <= OP_HALT_ACCEPT {
        row[0][0..5].copy_from_slice(&s.e);
        row[0][5..10].copy_from_slice(&s.e_next);
        row[0][10 + s.instr.op as usize] = Val::ONE;
        let a0 = s.instr.a0 as usize;
        row[2][a0] = Val::ONE;
        let v_sel = s.r[a0];
        row[2][4] = v_sel;
        let (eq_f, inv_diff) = if s.r[0] == v_sel {
            (Val::ONE, Val::ZERO)
        } else {
            (Val::ZERO, (s.r[0] - v_sel).inverse())
        };
        let pc_v = Val::from_u64(s.pc as u64);
        let a1_v = Val::from_u64(s.instr.a1 as u64);
        let a2_v = Val::from_u64(s.instr.a2 as u64);
        row[2][5] = eq_f;
        row[2][6] = inv_diff;
        row[2][7] = eq_f * s.instr.imm + (Val::ONE - eq_f) * (pc_v + Val::ONE);
        row[2][8] = s.r[0] * v_sel;
        row[2][9] = a1_v * s.r[0] + a2_v * v_sel + s.instr.imm;
        row[2][10] = (Val::ONE - a2_v) * s.instr.imm + a2_v * s.r[3];
        row[2][11] = (Val::ONE - a1_v) * s.r[3] + a1_v * (pc_v + Val::ONE);
        for k in 0..4usize {
            row[2][12 + k] = if k == a0 { s.r[0] } else { s.r[k] };
        }
        row[3][3] = Val::ONE; // s_CpuAlu
    } else if s.instr.op <= OP_EXT5_GET_LIMB {
        let mut fa = [Val::ZERO; 5];
        let mut fb = [Val::ZERO; 5];
        let mut fd = [Val::ZERO; 5];
        match s.instr.op {
            OP_LOAD_MEM => {
                fb = s.mem_old;
                fd = s.mem_old;
            }
            OP_STORE_MEM => {
                fb = s.mem_old;
                fd = s.e;
            }
            OP_EXT5_MUL_MEM => {
                fa = s.e;
                fb = s.mem_old;
            }
            OP_EXT5_ADD_MEM => {
                fa[0] = Val::ONE;
                fb = s.mem_old;
                fd = s.e;
            }
            OP_EXT5_SUB_MEM => {
                fa[0] = -Val::ONE;
                fb = s.mem_old;
                fd = s.e;
            }
            OP_EXT5_MUL_R0 => {
                fa = s.e;
                fb[0] = s.r[0];
            }
            OP_EXT5_MUL_X_ADD_R0 => {
                fa = s.e;
                fb[1] = Val::from_u64(s.instr.a1 as u64);
                fd[0] = s.r[0];
            }
            OP_EXT5_GET_LIMB => {
                fd = s.e;
            }
            _ => unreachable!(),
        }
        row[0][0..5].copy_from_slice(&fa);
        row[0][5..10].copy_from_slice(&fb);
        row[0][10..15].copy_from_slice(&fd);
        row[0][15..20].copy_from_slice(&s.e_next);
        row[2][0..5].copy_from_slice(&s.e);
        row[2][5] = Val::from_u64(s.mem_prev_ts as u64);
        let is_mem = s.instr.op <= OP_EXT5_SUB_MEM;
        if is_mem {
            let dt = s.step - s.mem_prev_ts;
            let db0 = (dt & 0xFF) as u8;
            let db1 = ((dt >> 8) & 0xFF) as u8;
            let db2 = ((dt >> 16) & 0xFF) as u8;
            row[2][6] = Val::from_u64(db0 as u64);
            row[2][7] = Val::from_u64(db1 as u64);
            row[2][8] = Val::from_u64(db2 as u64);
            st.tally_xor(db0, 0);
            st.tally_xor(db1, 0);
            st.tally_xor(db2, 0);
            if WIDE {
                st.tally_xor((dt >> 24) as u8, 0);
            }
        }
        row[2][9 + (s.instr.op - OP_LOAD_MEM) as usize] = Val::ONE;
        let limb = s.instr.a0 as usize;
        row[3][0] = s.e[limb];
        match limb {
            0 => row[2][17] = Val::ONE,
            1 => row[2][18] = Val::ONE,
            2 => row[2][19] = Val::ONE,
            3 => row[3][1] = Val::ONE,
            4 => row[3][2] = Val::ONE,
            _ => panic!("invalid limb {limb}"),
        }
        row[3][4] = Val::ONE; // s_CpuMemExt
    } else {
        row[0][0..5].copy_from_slice(&s.e);
        row[2][(s.instr.op - OP_READ_PUB_IO) as usize] = Val::ONE;
        row[3][5] = Val::ONE; // s_CpuIo
    }
    row
}

fn patch_b2(st: &mut AirCompilerState) {
    // 5. Patch `B2Fin` `out_mult` per `(h_init, lane)` on all 4 lanes of every compression.
    for (&h_init, &fin_base) in &st.b2_fin_row_idx {
        for l in 0..4usize {
            let mult = Val::from_u64(st.b2_out_reads.get(&(h_init, l)).copied().unwrap_or(0));
            st.b2_rows[fin_base + l][0][17] = mult;
        }
    }
}

fn lookup_row(st: &AirCompilerState, lut_start: usize, offset: usize) -> MicroVmAirRow {
    let g_row = lut_start + offset;
    let mut row = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    let u = (g_row >> 4) & 0xFF;
    let v_hi = (g_row & 0xF) << 4;
    for (j, slot) in row[0].iter_mut().enumerate().take(16) {
        let v = v_hi | j;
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
    row
}

/// Compiles a complete [`MicroVmTrace`] + authenticated program ROM into `C = 20` `CoreChipAir` v2
/// columns of length `2^log_n`, ready for `prove_air_transparent` / `prove_air_zk_seeded`.
pub fn compile_micro_vm_trace_to_air(
    prog: &[MicroInstr],
    trace: &MicroVmTrace,
    log_n: usize,
) -> Vec<Vec<Val>> {
    assert!(log_n >= 15, "CoreChipAir v2 requires log_n >= 15");
    assert!(!prog.is_empty() && prog.len().is_multiple_of(8));
    let mut st = AirCompilerState::new();
    st.b2_out_reads = trace.b2_out_reads.clone();
    emit_rom(&mut st, prog, &trace.rom_mults);
    for ev in &trace.coproc_events {
        emit_coprocessor(&mut st, ev, CoprocPass::Together);
    }
    for addr in 0..trace.mem_final_ts.len() {
        let row = memory_row::<false>(
            &mut st, addr, trace.mem_final_ts[addr], trace.mem_final_val[addr],
        );
        st.aux_rows.push(row);
    }
    for step in &trace.steps {
        let row = cpu_row::<false>(&mut st, step);
        st.aux_rows.push(row);
    }
    patch_b2(&mut st);

    // 6. Write all macro-rows + `4,096` `s_Lut` rows into `C = 20` columns of length `2^log_n`.
    let m_hi = log_n - 2;
    let num_macro = 1usize << m_hi;
    let lut_start = num_macro - XOR_LUT_MACRO_ROWS;
    let used_compute = st.b2_rows.len() + st.aux_rows.len();
    assert!(
        used_compute <= lut_start,
        "CoreChipAir v2 trace overflow: {used_compute} compute macro-rows > {lut_start} available (log_n={log_n})"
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
        write_macro(lut_start + offset, &lookup_row(&st, lut_start, offset));
    }

    cols
}

/// The exact ordered section boundaries of a successfully streamed wide AIR.
/// All offsets count four-bank macro-rows, including `total_macros`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideAirStats {
    pub steps: usize,
    pub macros: usize,
    pub cpu_start: usize,
    pub lut_start: usize,
    pub total_macros: usize,
    pub runtime_compressions: usize,
    pub coproc_events: usize,
    pub rom_digest: Digest64,
}

// Keep the callback and the next absolute macro index together across
// sections. The caller can commit each row as soon as it arrives.
struct OrderedRows<F> {
    emit: F,
    next: usize,
}

impl<F: FnMut(usize, &MicroVmAirRow) -> Result<(), String>> OrderedRows<F> {
    #[inline]
    fn push(&mut self, row: &MicroVmAirRow) -> Result<(), String> {
        (self.emit)(self.next, row)?;
        self.next += 1;
        Ok(())
    }

    fn drain(&mut self, rows: &mut Vec<MicroVmAirRow>) -> Result<(), String> {
        for row in &*rows {
            self.push(row)?;
        }
        rows.clear();
        Ok(())
    }

    fn flush_b2(&mut self, st: &mut AirCompilerState) -> Result<(), String> {
        patch_b2(st);
        self.drain(&mut st.b2_rows)?;
        st.b2_fin_row_idx.clear();
        Ok(())
    }
}

/// Stream a CPU verifier trace with 24-bit memory addresses and 32-bit
/// timestamps. The callback receives all macro-rows in increasing order:
/// BLAKE2b, ROM and coprocessor auxiliaries, memory, CPU, padding and LUT.
/// The low-byte layout is shared with the narrow compiler. The extra high
/// bytes are derived in the wide AIR and counted in its XOR lookup table.
///
/// The first execution checks acceptance and tape exhaustion before any
/// callback, retaining only RAM, ROM multiplicities, hash read counts and
/// compact coprocessor events. A second execution supplies one CPU row at
/// a time. Only a successful return commits the stream. A sink receiving
/// an error must discard partial output. Use the matching wide AIR and
/// public boundaries with this stream.
pub fn stream_wide_micro_vm_air(
    prog: &[MicroInstr],
    pub_io: &BTreeMap<u64, [u32; 4]>,
    wit_scalars: &[Val],
    wit_ext5s: &[Ext5],
    mem_size: usize,
    log_n: usize,
    emit: impl FnMut(usize, &MicroVmAirRow) -> Result<(), String>,
) -> Result<WideAirStats, String> {
    if prog.is_empty() || !prog.len().is_multiple_of(8) || prog.len() >= PC_HALT_SENTINEL as usize {
        return Err("wide MicroVM requires a padded ROM shorter than the halt sentinel".into());
    }
    if !(1..=1 << 24).contains(&mem_size) {
        return Err("wide MicroVM requires 1..=2^24 memory cells".into());
    }
    if usize::BITS < 64 || log_n < 15 || log_n >= usize::BITS as usize {
        return Err("wide MicroVM requires a 64-bit host and a representable log_n >= 15".into());
    }
    let total_macros = 1usize << (log_n - 2);
    let lut_start = total_macros - XOR_LUT_MACRO_ROWS;
    // Every instruction uses one compute row. The clock also has to fit
    // strictly below 2^32, including the accepting instruction.
    let limit = lut_start.min(u32::MAX as usize);
    let (mut trace, counts) = execute_micro_vm::<false, true>(
        prog, pub_io, wit_scalars, wit_ext5s, mem_size, limit, |_| Ok(()),
    )?;
    if trace.wit_scalars_consumed != wit_scalars.len() || trace.wit_ext5s_consumed != wit_ext5s.len() {
        return Err("unused witness tape at halt".into());
    }
    if counts.compute_macro_rows > lut_start {
        return Err(format!(
            "wide MicroVM needs {} compute macro-rows, got {lut_start}",
            counts.compute_macro_rows,
        ));
    }
    let cpu_start = counts.compute_macro_rows - counts.steps;
    let mut output = OrderedRows { emit, next: 0 };
    let mut st = AirCompilerState::new();
    st.b2_out_reads = std::mem::take(&mut trace.b2_out_reads);

    // Output multiplicities are known before any compression is flushed.
    // The ROM has fewer than 8192 blocks. Runtime compression storage is
    // bounded independently of the event count.
    emit_rom(&mut st, prog, &trace.rom_mults);
    output.flush_b2(&mut st)?;
    st.b2_rows = Vec::new();
    for event in &trace.coproc_events {
        emit_coprocessor(&mut st, event, CoprocPass::B2Only(output.next));
        if st.b2_rows.len() >= 64 * BLAKE2B_MACRO_ROWS {
            output.flush_b2(&mut st)?;
        }
    }
    output.flush_b2(&mut st)?;
    let blocks = prog.len() / 8 + counts.runtime_compressions;
    if output.next != blocks * BLAKE2B_MACRO_ROWS {
        return Err("wide MicroVM compression row count mismatch".into());
    }
    st.b2_out_reads.clear();

    output.drain(&mut st.aux_rows)?;
    for event in &trace.coproc_events {
        emit_coprocessor(&mut st, event, CoprocPass::AuxOnly);
        output.drain(&mut st.aux_rows)?;
    }
    drop(trace.coproc_events);
    for addr in 0..mem_size {
        let row = memory_row::<true>(
            &mut st, addr, trace.mem_final_ts[addr], trace.mem_final_val[addr],
        );
        output.push(&row)?;
    }
    if output.next != cpu_start {
        return Err("wide MicroVM auxiliary row count mismatch".into());
    }

    let (replay, replay_counts) = execute_micro_vm::<false, false>(
        prog, pub_io, wit_scalars, wit_ext5s, mem_size, counts.steps,
        |step| output.push(&cpu_row::<true>(&mut st, step)),
    )?;
    if replay_counts.steps != counts.steps
        || replay_counts.coproc_events != counts.coproc_events
        || replay_counts.runtime_compressions != counts.runtime_compressions
        || replay.wit_scalars_consumed != wit_scalars.len()
        || replay.wit_ext5s_consumed != wit_ext5s.len()
        || replay.rom_mults != trace.rom_mults
        || replay.mem_final_ts != trace.mem_final_ts
        || replay.mem_final_val != trace.mem_final_val
        || output.next != counts.compute_macro_rows
    {
        return Err("wide MicroVM deterministic replay mismatch".into());
    }

    let blank = [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    while output.next < lut_start {
        output.push(&blank)?;
    }
    for offset in 0..XOR_LUT_MACRO_ROWS {
        output.push(&lookup_row(&st, lut_start, offset))?;
    }
    Ok(WideAirStats {
        steps: counts.steps,
        macros: counts.compute_macro_rows,
        cpu_start,
        lut_start,
        total_macros,
        runtime_compressions: counts.runtime_compressions,
        coproc_events: counts.coproc_events,
        rom_digest: compute_prog_rom_digest64(prog),
    })
}

/// Counts how many compute macro-rows (`b2_rows + aux_rows`) a compiled `MicroVmTrace` will use,
/// allowing callers to select or assert `log_n` with zero silent skipping!
pub fn estimate_micro_vm_macro_rows(prog: &[MicroInstr], trace: &MicroVmTrace) -> usize {
    let runtime_comps = trace
        .coproc_events
        .iter()
        .filter(|e| {
            matches!(
                e,
                MicroVmCoprocEvent::B2CompressInit { .. } | MicroVmCoprocEvent::B2MerkleNode { .. }
            )
        })
        .count();
    compute_macro_rows(
        prog.len(),
        runtime_comps,
        trace.coproc_events.len(),
        trace.mem_final_ts.len(),
        trace.steps.len(),
    )
}

fn compute_macro_rows(
    prog_len: usize,
    runtime_comps: usize,
    coproc_aux: usize,
    mem_aux: usize,
    cpu_aux: usize,
) -> usize {
    let rom_blks = prog_len / 8;
    let total_comps = rom_blks + runtime_comps;
    let b2_and_msg = total_comps * (BLAKE2B_MACRO_ROWS + 4);
    let rom_aux = rom_blks + 1 + prog_len;
    b2_and_msg + rom_aux + coproc_aux + mem_aux + cpu_aux
}

/* ============================================================================
 * High-Level Structured Macro Library for `ProgramBuilder`
 * (`Ext5`, `BLAKE2b-512` Multi-Block Hashing, `WhirChallenger` / `V7Challenger`)
 * ============================================================================ */

/// Fixed RAM layout conventions used by `Hop 3` & `Hop 4` Micro-VM programs (`[0..128)`).
pub mod ram {
    /// `[0]`: next `BLAKE2b` `h_init` handle (`initialized to 26 * rom_blks`, incremented by `26`).
    pub const B2_NEXT_H: u64 = 0;
    /// `[1..8]`: general scratch cells (`Ext5` or scalar).
    pub const SCRATCH0: u64 = 1;
    pub const SCRATCH1: u64 = 2;
    pub const SCRATCH2: u64 = 3;
    pub const SCRATCH3: u64 = 4;
    pub const SCRATCH4: u64 = 5;
    pub const SCRATCH5: u64 = 6;
    pub const SCRATCH6: u64 = 7;
    pub const SCRATCH7: u64 = 8;
    /// `[9]`: subroutine call-stack pointer (initialized to `CALL_STACK_BASE = 10`).
    pub const SP: u64 = 9;
    /// `[10..42]`: 32-deep return-address stack (`RA` saved via `emit_push_ra` / `emit_pop_ra_and_ret`).
    pub const CALL_STACK_BASE: u64 = 10;
    /// `[42..46]`: runtime constants initialized by `emit_prologue`.
    pub const CONST_ONE: u64 = 42;
    pub const CONST_ZERO: u64 = 43;
    pub const CONST_INV2: u64 = 44;
    pub const CONST_THREE: u64 = 45;
    /// `[46..62]`: `16` staging words for streaming `BLAKE2b-512` (`BLK_W[w]` holds `[lo32, hi32, 0, 0, 0]`).
    pub const BLK_W: u64 = 46;
    /// `[62..72]`: streaming `BLAKE2b-512` state:
    /// `BLK_WORD_IDX` (`0..16`), `BLK_BYTE_IN_WORD` (`0..8`), `BLK_BYTE_MUL` (`1,256,65536,16777216`),
    /// `BLK_TOTAL_BYTES`, `BLK_IS_FIRST`, `BLK_DOM_OR_HPREV`, `BLK_LAST_H`, `BLK_CUR_LO`, `BLK_CUR_HI`, `BLK_TMP`.
    pub const BLK_WORD_IDX: u64 = 62;
    pub const BLK_BYTE_IN_WORD: u64 = 63;
    pub const BLK_BYTE_MUL: u64 = 64;
    pub const BLK_TOTAL_BYTES: u64 = 65;
    pub const BLK_IS_FIRST: u64 = 66;
    pub const BLK_DOM_OR_HPREV: u64 = 67;
    pub const BLK_LAST_H: u64 = 68;
    pub const BLK_CUR_LO: u64 = 69;
    pub const BLK_CUR_HI: u64 = 70;
    pub const BLK_TMP: u64 = 71;
    /// `[72..76]`: `BLAKE2b` helper scratch slots (isolated from `SCRATCH0..7`).
    pub const B2_S0: u64 = 72;
    pub const B2_S1: u64 = 73;
    pub const B2_S2: u64 = 74;
    pub const B2_S3: u64 = 75;
    /// `[76..96]`: unified chained-absorb / counter-squeeze challenger state:
    /// `CH_ABS_DOM`, `CH_SQZ_DOM`, `CH_STATE_H`, `CH_ROUND_ID`, `CH_SQZ_CTR`, `CH_OUT_POS`,
    /// `CH_DIRTY`, `CH_TMP0`, `CH_TMP1`, `CH_TMP2`, `CH_WORDS[0..8]` (`[lo32, hi32, 0,0,0]`).
    pub const CH_ABS_DOM: u64 = 76;
    pub const CH_SQZ_DOM: u64 = 77;
    pub const CH_STATE_H: u64 = 78;
    pub const CH_ROUND_ID: u64 = 79;
    pub const CH_SQZ_CTR: u64 = 80;
    pub const CH_OUT_POS: u64 = 81;
    pub const CH_DIRTY: u64 = 82;
    pub const CH_TMP0: u64 = 83;
    pub const CH_TMP1: u64 = 84;
    pub const CH_TMP2: u64 = 85;
    pub const CH_WORDS: u64 = 86; // 8 cells: 86..94
    /// `[94..102]`: challenger pending-absorb dynamic byte buffer metadata & secondary scratch.
    /// `CH_PEND_BASE` (`>= APP_BASE` or dedicated pending buffer), `CH_PEND_LEN` (bytes).
    pub const CH_PEND_BASE: u64 = 94;
    pub const CH_PEND_LEN: u64 = 95;
    pub const CH_S0: u64 = 96;
    pub const CH_S1: u64 = 97;
    pub const CH_S2: u64 = 98;
    pub const CH_S3: u64 = 99;
    /// `[100..128]`: reserved for stdlib subroutine arguments / results (`ARG0..7`, `RET0..3`, `STD_S0..7`).
    pub const ARG0: u64 = 100;
    pub const ARG1: u64 = 101;
    pub const ARG2: u64 = 102;
    pub const ARG3: u64 = 103;
    pub const ARG4: u64 = 104;
    pub const ARG5: u64 = 105;
    pub const ARG6: u64 = 106;
    pub const ARG7: u64 = 107;
    pub const RET0: u64 = 108;
    pub const RET1: u64 = 109;
    pub const STD_S0: u64 = 110;
    pub const STD_S1: u64 = 111;
    pub const STD_S2: u64 = 112;
    pub const STD_S3: u64 = 113;
    pub const STD_S4: u64 = 114;
    pub const STD_S5: u64 = 115;
    pub const STD_S6: u64 = 116;
    pub const STD_S7: u64 = 117;
    /// First free application RAM address (`>= 128`).
    pub const APP_BASE: u64 = 128;
}

impl ProgramBuilder {
    /// Initializes runtime constants (`B2_NEXT_H`, `SP`, `CONST_ONE`, `CONST_INV2`, `CONST_THREE`).
    pub fn emit_prologue(&mut self) {
        self.movi_rom_b2_start();
        self.store_r0_abs(ram::B2_NEXT_H);
        self.movi(ram::CALL_STACK_BASE);
        self.store_r0_abs(ram::SP);
        self.movi(1);
        self.store_r0_abs(ram::CONST_ONE);
        self.movi(INV_2_U64);
        self.store_r0_abs(ram::CONST_INV2);
        self.movi(3);
        self.store_r0_abs(ram::CONST_THREE);
    }

    /// Pushes link register `r3` onto the RAM call stack (clobbers `r0, r1, r2, r3, E`).
    pub fn emit_push_ra(&mut self) {
        self.mov_to_r0(3);
        self.mov_from_r0(2); // r2 = saved RA
        self.set_reg(1, 0);
        self.load_mem(ram::SP); // r0 = sp
        self.mov_from_r0(3); // r3 = sp
        self.addi(1);
        self.ext5_from_r0();
        self.store_mem(ram::SP); // SP = sp + 1 (r1 == 0!)
        self.mov_to_r0(3);
        self.mov_from_r0(1); // r1 = sp
        self.mov_to_r0(2);
        self.ext5_from_r0(); // E = [RA, 0, 0, 0, 0]
        self.store_mem(0); // MEM[sp] = RA
    }

    /// Pops return address from the RAM call stack into `r3` and returns (clobbers `r0, r1, E`).
    pub fn emit_pop_ra_and_ret(&mut self) {
        self.set_reg(1, 0);
        self.load_mem(ram::SP);
        self.subi(1);
        self.ext5_from_r0();
        self.store_mem(ram::SP); // SP = sp - 1 (r0 STILL sp - 1!)
        self.mov_from_r0(1); // r1 = sp - 1
        self.load_mem(0); // r0 = MEM[sp - 1]
        self.mov_from_r0(3); // r3 = RA
        self.ret();
    }

    /// Allocates the next `h_cur` from `ram::B2_NEXT_H` (incrementing by `26`), returning it in `r0`
    /// (and leaving `r1 == 0`).
    pub fn emit_alloc_b2_h(&mut self) {
        self.set_reg(1, 0);
        self.load_mem(ram::B2_NEXT_H);
        self.mov_from_r0(2); // save old h_cur in r2
        self.addi(26);
        self.ext5_from_r0();
        self.store_mem(ram::B2_NEXT_H);
        self.mov_to_r0(2);
    }

    /// Asserts `E == [0, 0, 0, 0, 0]` (clobbers `r0, r2`).
    pub fn emit_assert_ext5_zero(&mut self, fail_label: &str) {
        self.set_reg(2, 0);
        for limb in 0..5u8 {
            self.ext5_get_limb(limb);
            self.assert_eq_r(2, fail_label);
        }
    }

    /// Asserts `E == MEM[addr]` (clobbers `E, r0, r1, r2`).
    pub fn emit_assert_ext5_eq_abs(&mut self, addr: u64, fail_label: &str) {
        self.ext5_sub_abs(addr);
        self.emit_assert_ext5_zero(fail_label);
    }

    /// Computes `E' = E^{-1}` using an untrusted witness `Ext5`, verified via `E * wit == [1,0,0,0,0]`
    /// (clobbers `r0, r1, r2, SCRATCH0, SCRATCH1`).
    pub fn emit_ext5_inv(&mut self, fail_label: &str) {
        self.store_abs(ram::SCRATCH0); // save E
        self.read_wit_ext5(); // E = wit_inv
        self.store_abs(ram::SCRATCH1); // save wit_inv
        self.ext5_mul_abs(ram::SCRATCH0); // E = wit_inv * orig
        self.ext5_sub_abs(ram::CONST_ONE); // E = wit_inv * orig - 1
        self.emit_assert_ext5_zero(fail_label);
        self.load_abs(ram::SCRATCH1); // E = wit_inv
    }

    /// Packs live `(r0, r1, r2, r3)` into `E = [r3, r2, r1, r0, 0]` and stores into `dst_cell`
    /// WITHOUT clobbering `r1, r2, r3` before reading them (`limb 3=r0, 2=r1, 1=r2, 0=r3`)!
    pub fn emit_pack_r0123_to_cell(&mut self, dst_cell: u64) {
        self.ext5_from_r0(); // [r0]
        self.mov_to_r0(1);
        self.ext5_mul_x_add_r0(); // [r1, r0]
        self.mov_to_r0(2);
        self.ext5_mul_x_add_r0(); // [r2, r1, r0]
        self.mov_to_r0(3);
        self.ext5_mul_x_add_r0(); // [r3, r2, r1, r0, 0]
        self.store_abs(dst_cell);
    }

    /// Reads `4` `TAG_PUB_IO` tuples (`io_base .. io_base + 4`) into `16` consecutive RAM slots
    /// `dst_base .. dst_base + 16` (`dst_base + 2*w = lo32(w)`, `dst_base + 2*w + 1 = hi32(w)`).
    pub fn emit_read_pub_digest64(&mut self, io_base: u64, dst_base: u64) {
        for k in 0..4u64 {
            self.set_reg(1, io_base + k);
            self.read_pub_io(0); // r0=w2k_lo, r1=w2k_hi, r2=w2k+1_lo, r3=w2k+1_hi
            self.emit_pack_r0123_to_cell(ram::SCRATCH0);
            for j in 0..4u64 {
                self.load_abs(ram::SCRATCH0);
                self.ext5_get_limb((3 - j) as u8);
                self.store_r0_abs(dst_base + 4 * k + j);
            }
        }
    }

    /// Reads all 4 lanes of `TAG_B2_OUT(h_src = MEM[h_addr])` into `16` RAM slots `dst_base..+16`
    /// (`dst_base + 2*w = lo32(w)`, `dst_base + 2*w + 1 = hi32(w)`).
    pub fn emit_read_b2_digest64(&mut self, h_addr: u64, dst_base: u64) {
        for lane in 0..4u64 {
            self.load_abs(h_addr);
            self.b2_read_out_lane(lane as u8); // r0=w_L_lo, r1=w_L_hi, r2=w_{L+4}_lo, r3=w_{L+4}_hi
            self.emit_pack_r0123_to_cell(ram::SCRATCH0);
            let dsts = [
                dst_base + 2 * lane,
                dst_base + 2 * lane + 1,
                dst_base + 2 * (4 + lane),
                dst_base + 2 * (4 + lane) + 1,
            ];
            for (j, &dst) in dsts.iter().enumerate() {
                self.load_abs(ram::SCRATCH0);
                self.ext5_get_limb((3 - j) as u8);
                self.store_r0_abs(dst);
            }
        }
    }

    /// Asserts that `TAG_B2_OUT(h_src = MEM[h_addr])` equals the `16` `u32` limbs at `expected_base..+16`.
    pub fn emit_assert_b2_eq_limbs(&mut self, h_addr: u64, expected_base: u64, fail_label: &str) {
        for lane in 0..4u64 {
            self.load_abs(h_addr);
            self.b2_read_out_lane(lane as u8);
            self.emit_pack_r0123_to_cell(ram::SCRATCH0);
            let exp_addrs = [
                expected_base + 2 * lane,
                expected_base + 2 * lane + 1,
                expected_base + 2 * (4 + lane),
                expected_base + 2 * (4 + lane) + 1,
            ];
            for (j, &exp_a) in exp_addrs.iter().enumerate() {
                self.load_abs(ram::SCRATCH0);
                self.ext5_get_limb((3 - j) as u8);
                self.mov_from_r0(2);
                self.load_abs(exp_a);
                self.assert_eq_r(2, fail_label);
            }
        }
    }

    /// Emits `OP_B2_FEED_U32_PAIR` from a single packed 5-limb `Ext5` RAM cell `[pair_id, lo0, hi0, lo1, hi1]`.
    pub fn emit_feed_u32_pair_from_packed_cell(&mut self, cell_addr: u64) {
        self.load_abs(cell_addr); // E = [pair_id, lo0, hi0, lo1, hi1]
        self.ext5_get_limb(4);
        self.mov_from_r0(3); // r3 = hi1
        self.ext5_get_limb(3);
        self.mov_from_r0(2); // r2 = lo1
        self.ext5_get_limb(2);
        self.mov_from_r0(1); // r1 = hi0
        self.ext5_get_limb(1); // r0 = lo0 (E[0] is STILL pair_id!)
        self.b2_feed_u32_pair();
    }

    /// Packs `(r0, r1, r2, r3)` + `pair_id` into `E = [pair_id, lo0, hi0, lo1, hi1]` using
    /// `EXT5_MUL_X_ADD_R0` (4 shifts!) and invokes `OP_B2_FEED_U32_PAIR` directly!
    /// Caller provides `lo0, hi0, lo1, hi1` in RAM addresses `a_lo0, a_hi0, a_lo1, a_hi1`, and
    /// `pair_id` at `a_pair_id` (`+ pair_off`).
    pub fn emit_feed_u32_pair_from_addrs(
        &mut self,
        pair_base_addr: u64,
        pair_off: u64,
        a_lo0: u64,
        a_hi0: u64,
        a_lo1: u64,
        a_hi1: u64,
    ) {
        // Build `E = [pair_id, lo0, hi0, lo1, hi1]` via Horner `E = E*X + c`:
        // Start with `hi1` -> `E*X + lo1` -> `E*X + hi0` -> `E*X + lo0` -> `E*X + pair_id`!
        // Note: `load_abs` clobbers `E`, so load each scalar into `r2`/`r3` first, OR save `E` to `SCRATCH6`!
        self.load_abs(a_hi1);
        self.store_abs(ram::SCRATCH6); // SCRATCH6 = [hi1, 0, 0, 0, 0]
        for &addr in &[a_lo1, a_hi0, a_lo0] {
            self.load_abs(addr);
            self.mov_from_r0(2); // r2 = next_limb
            self.load_abs(ram::SCRATCH6);
            self.mov_to_r0(2);
            self.ext5_mul_x_add_r0();
            self.store_abs(ram::SCRATCH6);
        }
        self.load_abs(pair_base_addr);
        self.addi(pair_off);
        self.mov_from_r0(2); // r2 = pair_id
        self.load_abs(ram::SCRATCH6);
        self.mov_to_r0(2);
        self.ext5_mul_x_add_r0(); // E = [pair_id, lo0, hi0, lo1, hi1]!
        self.ext5_get_limb(4);
        self.mov_from_r0(3);
        self.ext5_get_limb(3);
        self.mov_from_r0(2);
        self.ext5_get_limb(2);
        self.mov_from_r0(1);
        self.ext5_get_limb(1);
        self.b2_feed_u32_pair();
    }

    /// Zero-clobber `B2_COMPRESS_INIT` from RAM addresses (`r0 = h_cur, r1 = t_lo, r2 = f0, r3 = dom_or_hprev`).
    pub fn emit_b2_compress_init_clean(
        &mut self,
        h_addr: u64,
        t_lo_imm_or_addr: Result<u64, u64>, // Ok(imm) or Err(addr)
        f0: bool,
        is_first: bool,
        dp_imm_or_addr: Result<u64, u64>, // Ok(imm) or Err(addr)
    ) {
        self.set_reg(1, 0);
        match dp_imm_or_addr {
            Ok(v) => self.set_reg(3, v),
            Err(a) => {
                self.load_mem(a);
                self.mov_from_r0(3);
            }
        }
        match t_lo_imm_or_addr {
            Ok(t_v) => {
                self.load_mem(h_addr); // E[0] = h_cur (r3 = dp)
                self.set_reg(1, t_v); // r1 = t_lo (E[0] preserved!)
                self.set_reg(2, u64::from(f0)); // r2 = f0
                self.ext5_get_limb(0); // r0 = h_cur!
            }
            Err(t_a) => {
                self.load_mem(t_a); // r0 = t_lo (r1 = 0, r3 = dp)
                self.mov_from_r0(2); // r2 = t_lo
                self.load_mem(h_addr); // E[0] = h_cur (r2 = t_lo, r3 = dp)
                self.mov_to_r0(2);
                self.mov_from_r0(1); // r1 = t_lo
                self.set_reg(2, u64::from(f0)); // r2 = f0
                self.ext5_get_limb(0); // r0 = h_cur!
            }
        }
        self.b2_compress_init(is_first);
    }

    /// Zero-clobber `B2_FEED_VAL_PAIR(pair_id = MEM[p_addr] + p_off, w0 = MEM[w0_addr], w1 = MEM[w1_addr])`.
    pub fn emit_b2_feed_val_pair_clean(
        &mut self,
        pair_base_addr: u64,
        pair_off: u64,
        w0_addr: u64,
        w1_addr: u64,
    ) {
        self.set_reg(1, 0);
        self.load_mem(w1_addr);
        self.mov_from_r0(2); // r2 = w1
        self.load_mem(pair_base_addr);
        if pair_off > 0 {
            self.addi(pair_off);
        }
        self.mov_from_r0(3); // r3 = pair_id
        self.load_mem(w0_addr);
        self.mov_from_r0(1); // r1 = w0
        self.mov_to_r0(3); // r0 = pair_id (r1 = w0, r2 = w1!)
        self.b2_feed_val_pair();
    }

    /// Zero-clobber `B2_FEED_STATE(pair_base = MEM[p_addr] + p_off, h_src = MEM[h_src_addr])`.
    pub fn emit_b2_feed_state_clean(&mut self, pair_base_addr: u64, pair_off: u64, h_src_addr: u64) {
        self.set_reg(1, 0);
        self.load_mem(pair_base_addr);
        if pair_off > 0 {
            self.addi(pair_off);
        }
        self.mov_from_r0(2); // r2 = pair_base
        self.load_mem(h_src_addr);
        self.mov_from_r0(1); // r1 = h_src
        self.mov_to_r0(2); // r0 = pair_base
        self.b2_feed_state();
    }

    /// Zero-clobber `B2_MERKLE_NODE(h_node = alloc, h_left = MEM[hl_addr], h_right = MEM[hr_addr], is_v7)`
    /// storing the resulting `h_node` at `dst_h_addr`.
    pub fn emit_b2_merkle_node_clean(
        &mut self,
        hl_addr: u64,
        hr_addr: u64,
        dst_h_addr: u64,
        is_v7: bool,
    ) {
        self.emit_alloc_b2_h(); // r0 = r2 = h_node, r1 == 0!
        self.mov_from_r0(3); // r3 = h_node
        self.ext5_from_r0();
        self.store_mem(dst_h_addr);
        self.load_mem(hr_addr);
        self.mov_from_r0(2); // r2 = h_right
        self.load_mem(hl_addr);
        self.mov_from_r0(1); // r1 = h_left
        self.mov_to_r0(3); // r0 = h_node (r1 = h_left, r2 = h_right!)
        self.b2_merkle_node(is_v7);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_ext5::{bytes_to_digest64, digest64_to_bytes};
    use crate::gadgets::{
        CoreChipAir, DOM_V7_MERKLE_COMPRESS, DOM_WHIR_NODE, digest64_to_pub_io_tuples,
        micro_vm_boundary_tuples, verify_air_trace_locally,
    };
    use crate::hop4_air::{prove_air_transparent, prove_air_zk_seeded, verify_air_transparent, verify_air_zk};
    use crate::whir::WhirParams;
    use crate::WhirBackend;

    fn test_params(log_n: usize) -> WhirParams {
        WhirParams {
            log_n,
            num_cols: 20,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: log_n - 12,
            ood_samples: 2,
            query_pow_bits: 0,
            queries: vec![8, 6, 4, 4],
        }
    }

    #[test]
    fn wide_stream_matches_narrow_columns_across_compression_flush() {
        let mut pb = ProgramBuilder::new();
        pb.emit_prologue();
        pb.emit_alloc_b2_h();
        pb.store_r0_abs(160);
        pb.scale_r0(8, 0);
        pb.store_r0_abs(161);
        pb.movi(37);
        pb.store_r0_abs(162);
        for p in 0..8 {
            pb.emit_b2_feed_val_pair_clean(161, p, 162, 162);
        }
        pb.emit_b2_compress_init_clean(160, Ok(128), true, true, Ok(DOM_WHIR_TX_INIT as u64));
        // The last node consumes output from the preceding flushed batch.
        let (mut src, mut dst) = (160, 163);
        for _ in 0..64 {
            pb.emit_b2_merkle_node_clean(src, src, dst, true);
            std::mem::swap(&mut src, &mut dst);
        }
        pb.movi(1);
        pb.halt_accept();
        let prog = pb.finish();
        let public = BTreeMap::new();
        let memory = 192;
        let trace = run_micro_vm(&prog, &public, &[], &[], memory, 10_000).unwrap();
        let log_n = 18;
        let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);
        let steps = trace.steps.len();
        let mem_ops = trace.steps.iter().filter(|s| {
            (OP_LOAD_MEM..=OP_EXT5_SUB_MEM).contains(&s.instr.op)
        }).count();
        let macros = estimate_micro_vm_macro_rows(&prog, &trace);
        let lut_start = (1 << (log_n - 2)) - XOR_LUT_MACRO_ROWS;
        let extra_zero_lookups = Val::from_u64((steps + mem_ops + 2 * memory) as u64);
        let mut next = 0;
        let stats = stream_wide_micro_vm_air(
            &prog, &public, &[], &[], memory, log_n,
            |g, row| {
                assert_eq!(g, next);
                next += 1;
                for (bank, values) in row.iter().enumerate() {
                    for (col, &value) in values.iter().enumerate() {
                        let mut expected = cols[col][g * AIR_BANKS + bank];
                        // All high bytes here are zero, so only the LUT
                        // multiplicity at (0, 0) changes in the wide AIR.
                        if g == lut_start && bank == 0 && col == 0 {
                            expected += extra_zero_lookups;
                        }
                        assert_eq!(value, expected, "g={g} bank={bank} column={col}");
                    }
                }
                Ok(())
            },
        ).unwrap();
        assert_eq!(stats.rom_digest, compute_prog_rom_digest64(&prog));
        assert_eq!(stats.macros, macros);
        assert_eq!(stats.cpu_start, macros - steps);
        assert_eq!(stats.steps, steps);
        assert_eq!(stats.runtime_compressions, 65);
        assert_eq!(stats.coproc_events, trace.coproc_events.len());
        assert_eq!(stats.lut_start, lut_start);
        assert_eq!(stats.total_macros, 1 << (log_n - 2));
        assert_eq!(stats.total_macros, next);
    }

    #[test]
    fn wide_high_bytes_are_tallied_for_their_own_selectors() {
        let mut st = AirCompilerState::new();
        let mut step = MicroVmStep {
            step: 0x7b00_0402,
            pc: 0,
            pc_next: 1,
            step_next: 0x7b00_0403,
            r: [Val::ZERO; 4],
            r_next: [Val::ZERO; 4],
            e: [Val::ZERO; 5],
            e_next: [Val::ZERO; 5],
            instr: MicroInstr::new(OP_LOAD_MEM, 0, 0, 0, Val::ZERO),
            mem_prev_ts: 0x0100_0001,
            mem_old: [Val::ZERO; 5],
        };
        let cpu = cpu_row::<true>(&mut st, &step);
        assert_eq!(cpu[1][0], Val::new(0x7b00_0402));
        assert_eq!(st.xor_mults[0x7b00], 1);
        assert_eq!(st.xor_mults[0x7a00], 1);
        assert_eq!(st.xor_mults.iter().sum::<u64>(), 8);
        // Same instruction family, but no memory access or delta lookup.
        step.instr.op = OP_EXT5_MUL_R0;
        let _ = cpu_row::<true>(&mut st, &step);
        assert_eq!(st.xor_mults[0x7b00], 2);
        assert_eq!(st.xor_mults[0x7a00], 1);
        assert_eq!(st.xor_mults.iter().sum::<u64>(), 12);
        let mem = memory_row::<true>(&mut st, 0xff_0102, 0xfe00_0001, [Val::ZERO; 5]);
        assert_eq!(mem[0][0], Val::new(0xff_0102));
        assert_eq!(mem[0][3], Val::new(0xfe00_0001));
        assert_eq!(st.xor_mults[0xff00], 1);
        assert_eq!(st.xor_mults[0xfe00], 1);
        assert_eq!(st.xor_mults.iter().sum::<u64>(), 19);
    }

    #[test]
    fn wide_stream_emits_large_memory_padding_and_propagates_errors() {
        let mut pb = ProgramBuilder::new();
        pb.movi(1);
        pb.store_r0_abs(65536);
        pb.load_abs(65536);
        pb.halt_accept();
        let prog = pb.finish();
        let public = BTreeMap::new();
        let mem_start = compute_macro_rows(prog.len(), 0, 0, 0, 0);
        let mut mem_rows = 0usize;
        let mut last = None;
        let mut padding = 0usize;
        let stats = stream_wide_micro_vm_air(
            &prog, &public, &[], &[], 65537, 19,
            |g, row| {
                if (mem_start..mem_start + 65537).contains(&g) {
                    assert_eq!(row[3][7], Val::ONE);
                    assert_eq!(row[0][0], Val::from_u64(mem_rows as u64));
                    mem_rows += 1;
                    if row[0][0] == Val::new(65536) {
                        assert_eq!(row[0][7], Val::ONE);
                        last = Some(g);
                    }
                }
                if last.is_some() && g < (1 << 17) - XOR_LUT_MACRO_ROWS
                    && *row == [[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]
                {
                    padding += 1;
                }
                Ok(())
            },
        ).unwrap();
        assert_eq!(mem_rows, 65537);
        assert_eq!(last, Some(stats.cpu_start - 1));
        assert_eq!(padding, stats.lut_start - stats.macros);

        for (memory, log_n, words) in [
            (0, 19, &[][..]),
            ((1 << 24) + 1, 19, &[][..]),
            (65536, 19, &[][..]),
            (65537, 14, &[][..]),
            (65537, 18, &[][..]),
            (65537, 19, &[Val::ONE][..]),
        ] {
            let invalid = stream_wide_micro_vm_air(
                &prog, &public, words, &[], memory, log_n, |_, _| panic!("invalid trace emitted"),
            );
            assert!(invalid.is_err());
        }
        let mut received = 0usize;
        let err = stream_wide_micro_vm_air(
            &prog, &public, &[], &[], 65537, 19,
            |_, _| {
                received += 1;
                if received == 5 { Err("write failed".into()) } else { Ok(()) }
            },
        ).unwrap_err();
        assert_eq!(err, "write failed");
        assert_eq!(received, 5);
    }

    /// Exercises EVERY SINGLE ONE of the 26 `MicroVM` opcodes (`0..=25`) in one authenticated
    /// program, verifying 100% local AIR + LogUp balance AND full transparent + ZK WHIR proofs!
    #[test]
    fn micro_vm_all_26_opcodes_local_and_zk_e2e() {
        let mut pb = ProgramBuilder::new();
        pb.emit_prologue();
        pb.emit_read_pub_digest64(0, 128);
        pb.read_wit_scalar(); // r0 = 7
        pb.mov_from_r0(2); // r2 = 7
        pb.movi(10);
        pb.add_r(2); // 17
        pb.sub_r(2); // 10
        pb.mul_r(2); // 70
        pb.bne_imm(70, "fail");
        pb.beq(2, "after_branch");
        pb.jmp("fail");
        pb.label("after_branch");
        pb.jal("sub_double");
        pb.load_abs(ram::RET0);
        pb.bne_imm(140, "fail");

        pb.movi(0x0000_0002_0000_0305);
        pb.split_u64(SPLIT_MODE_U32);
        pb.bne_imm(0x305, "fail");
        pb.mov_to_r0(1);
        pb.bne_imm(2, "fail");

        pb.movi(0x1234);
        pb.split_u64(SPLIT_MODE_BYTE);
        pb.bne_imm(0x34, "fail");
        pb.mov_to_r0(1);
        pb.bne_imm(0x12, "fail");

        pb.movi(0x5B);
        pb.split_u64(SPLIT_MODE_BIT);
        pb.bne_imm(1, "fail");
        pb.mov_to_r0(1);
        pb.bne_imm(0x2D, "fail");

        pb.read_wit_ext5(); // a
        pb.store_abs(150);
        pb.read_wit_ext5(); // b
        pb.store_abs(151);
        pb.load_abs(150);
        pb.ext5_mul_abs(151);
        pb.ext5_add_abs(150);
        pb.ext5_sub_abs(151);
        pb.movi(5);
        pb.ext5_mul_r0();
        pb.store_abs(152);
        pb.emit_ext5_inv("fail");
        pb.ext5_mul_abs(152);
        pb.ext5_sub_abs(ram::CONST_ONE);
        pb.emit_assert_ext5_zero("fail");

        pb.movi(9);
        pb.ext5_from_r0();
        pb.movi(4);
        pb.ext5_mul_x_add_r0();
        pb.ext5_get_limb(1);
        pb.bne_imm(9, "fail");
        pb.ext5_get_limb(0);
        pb.bne_imm(4, "fail");

        pb.emit_alloc_b2_h();
        pb.store_r0_abs(160);
        pb.scale_r0(8, 0);
        pb.store_r0_abs(161);
        pb.movi(0);
        pb.store_r0_abs(162);
        for p in 0..4u64 {
            pb.emit_b2_feed_val_pair_clean(161, p, 162, 162);
        }
        for p in 4..8u64 {
            pb.emit_feed_u32_pair_from_addrs(161, p, 162, 162, 162, 162);
        }
        pb.emit_b2_compress_init_clean(160, Ok(128), true, true, Ok(DOM_WHIR_TX_INIT as u64));

        pb.emit_alloc_b2_h();
        pb.store_r0_abs(163);
        pb.scale_r0(8, 0);
        pb.store_r0_abs(164);
        pb.emit_b2_feed_state_clean(164, 0, 160);
        for p in 4..8u64 {
            pb.emit_b2_feed_val_pair_clean(164, p, 162, 162);
        }
        pb.emit_b2_compress_init_clean(163, Ok(256), true, false, Err(160));

        pb.emit_b2_merkle_node_clean(160, 163, 165, false);
        pb.emit_assert_b2_eq_limbs(165, 128, "fail");
        pb.emit_b2_merkle_node_clean(160, 163, 166, true);

        pb.movi(1);
        pb.halt_accept();

        pb.label("sub_double");
        pb.store_r0_abs(ram::ARG0);
        pb.emit_push_ra();
        pb.load_abs(ram::ARG0);
        pb.scale_r0(2, 0);
        pb.store_r0_abs(ram::RET0);
        pb.emit_pop_ra_and_ret();

        pb.emit_fail_trap("fail");
        let prog = pb.finish();
        let prog_digest = compute_prog_rom_digest64(&prog);

        // Compute exact expected digest `h2 = NODE(h0, h1)`:
        let h0_ref = blake2b_compress_ref(blake2b_domain_h0(DOM_WHIR_TX_INIT), [0u64; 16], 128, true);
        let mut msg1 = [0u64; 16];
        msg1[..8].copy_from_slice(&h0_ref);
        let h1_ref = blake2b_compress_ref(h0_ref, msg1, 256, true);
        let mut msg2 = [0u64; 16];
        msg2[..8].copy_from_slice(&h0_ref);
        msg2[8..16].copy_from_slice(&h1_ref);
        let h2_ref = blake2b_compress_ref(blake2b_domain_h0(DOM_WHIR_NODE), msg2, 128, true);
        let _h3_ref =
            blake2b_compress_ref(blake2b_domain_h0(DOM_V7_MERKLE_COMPRESS), msg2, 128, true);

        let a = ext5_from_coeffs([Val::new(3), Val::new(5), Val::new(7), Val::new(11), Val::new(13)]);
        let b = ext5_from_coeffs([Val::new(17), Val::new(19), Val::new(23), Val::new(29), Val::new(31)]);
        let val_e = (a * b + a - b) * ext5_from_base(Val::new(5));
        let wit_scalars = vec![Val::new(7)];
        let wit_ext5s = vec![a, b, val_e.inverse()];

        let mut pub_io_map = BTreeMap::new();
        for k in 0..4u64 {
            let w0 = h2_ref[2 * k as usize];
            let w1 = h2_ref[2 * k as usize + 1];
            pub_io_map.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }

        let mem_size = 192usize;
        let trace = run_micro_vm(&prog, &pub_io_map, &wit_scalars, &wit_ext5s, mem_size, 10_000)
            .expect("MicroVM execution must succeed");
        assert_eq!(trace.wit_scalars_consumed, wit_scalars.len());
        assert_eq!(trace.wit_ext5s_consumed, wit_ext5s.len());

        let log_n = 17usize;
        let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);

        let mut pub_tuples = digest64_to_pub_io_tuples(0, &h2_ref);
        pub_tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
        let air = CoreChipAir::new(digest64_to_bytes(&h2_ref).to_vec(), pub_tuples);

        // 1. Direct local algebraic + rational LogUp verification:
        let zeta = ext5_from_coeffs([Val::new(101), Val::new(202), Val::new(303), Val::new(404), Val::new(505)]);
        let alpha = ext5_from_coeffs([Val::new(77), Val::new(88), Val::new(99), Val::new(111), Val::new(222)]);
        let beta = ext5_from_coeffs([Val::new(13), Val::new(29), Val::new(47), Val::new(61), Val::new(83)]);
        verify_air_trace_locally(&air, &cols, log_n, zeta, alpha, beta)
            .expect("CoreChipAir v2 all-26-opcode trace must pass local AIR + LogUp verification");

        // 2. Full transparent & ZK WHIR proof verification:
        let params = test_params(log_n);
        let (tp, tr, _) = prove_air_transparent(&air, &params, &cols, WhirBackend::Cpu, Some(4));
        assert_eq!(verify_air_transparent(&air, &params, &tp).unwrap().0, tr);

        let seed = [0x3Cu8; 32];
        let (zp, zr, _) =
            prove_air_zk_seeded(&air, &params, &cols, WhirBackend::Cpu, Some(5), Some(&seed));
        assert_eq!(verify_air_zk(&air, &params, &zp).unwrap().0, zr);

        // 3. Adversarial Control #1: `forged_pub_io_only_claim_rejected`
        //    Attempt to replace statement digest in `air` (keeping proof) OR forge a `d_pub` row
        //    with tampered `h_last` / digest!
        let mut fake_dig = h2_ref;
        fake_dig[0] ^= 1;
        let mut fake_tuples = digest64_to_pub_io_tuples(0, &fake_dig);
        fake_tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
        let fake_air = CoreChipAir::new(digest64_to_bytes(&fake_dig).to_vec(), fake_tuples);
        assert!(verify_air_trace_locally(&fake_air, &cols, log_n, zeta, alpha, beta).is_err());
        assert!(verify_air_zk(&fake_air, &params, &zp).is_err());

        // Forge attempt #1b: corrupt `d_pub` row digest limb (`w_cur[0][0]`)!
        let mut forged_dpub_cols = cols.clone();
        for g in 0..(1usize << (log_n - 2)) {
            let b3 = (g << 2) + 3;
            let b0 = g << 2;
            if forged_dpub_cols[15][b3] == Val::ONE
                && forged_dpub_cols[16][b3] == Val::ZERO
                && forged_dpub_cols[17][b3] == Val::ZERO
                && forged_dpub_cols[18][b3] == Val::ZERO
                && forged_dpub_cols[19][b3] == Val::ZERO
            {
                forged_dpub_cols[0][b0] += Val::ONE;
            }
        }
        assert!(verify_air_trace_locally(&air, &forged_dpub_cols, log_n, zeta, alpha, beta).is_err());
        let (fp_bad, _, _) = prove_air_zk_seeded(&air, &params, &forged_dpub_cols, WhirBackend::Cpu, None, Some(&seed));
        assert!(verify_air_zk(&air, &params, &fp_bad).is_err());

        // 4. Adversarial Control #2: `tampered_rom_instruction_rejected`
        //    Flip one instruction in `s_Rom` while keeping the pinned `progRomDigest64`!
        let mut tampered_rom_cols = cols.clone();
        for g in 0..(1usize << (log_n - 2)) {
            let b3 = (g << 2) + 3;
            let b0 = g << 2;
            if tampered_rom_cols[6][b3] == Val::ONE
                && tampered_rom_cols[16][b3] == Val::ZERO
                && tampered_rom_cols[17][b3] == Val::ZERO
                && tampered_rom_cols[18][b3] == Val::ZERO
                && tampered_rom_cols[19][b3] == Val::ZERO
            {
                // Flip `a0` on first `s_Rom` row:
                tampered_rom_cols[10][b0] += Val::ONE;
                break;
            }
        }
        assert!(verify_air_trace_locally(&air, &tampered_rom_cols, log_n, zeta, alpha, beta).is_err());
        let (tr_bad, _, _) = prove_air_zk_seeded(&air, &params, &tampered_rom_cols, WhirBackend::Cpu, None, Some(&seed));
        assert!(verify_air_zk(&air, &params, &tr_bad).is_err());

        // 5. Adversarial Control #3: `skipped_cpu_step_rejected`
        //    Skip a CPU instruction by jumping `pc_next` illegally on an `s_CpuAlu` row!
        let mut skipped_cols = cols;
        for g in 0..(1usize << (log_n - 2)) {
            let b3 = (g << 2) + 3;
            let b1 = (g << 2) + 1;
            if skipped_cols[3][b3] == Val::ONE
                && skipped_cols[16][b3] == Val::ZERO
                && skipped_cols[17][b3] == Val::ZERO
                && skipped_cols[18][b3] == Val::ZERO
                && skipped_cols[19][b3] == Val::ZERO
            {
                skipped_cols[6][b1] += Val::ONE; // tamper pc_next
                break;
            }
        }
        assert!(verify_air_trace_locally(&air, &skipped_cols, log_n, zeta, alpha, beta).is_err());
        let (sk_bad, _, _) = prove_air_zk_seeded(&air, &params, &skipped_cols, WhirBackend::Cpu, None, Some(&seed));
        assert!(verify_air_zk(&air, &params, &sk_bad).is_err());
        let _ = bytes_to_digest64;
    }
}
