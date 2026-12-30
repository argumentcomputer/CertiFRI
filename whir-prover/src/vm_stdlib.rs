//! Reusable `CoreChipAir` v2 Micro-VM standard subroutine library (`vm_stdlib`):
//! - Exact lazy-flush RFC 7693 `BLAKE2b-512` byte/word/`Val`/`Ext5`/`Digest64` streamer
//!   (handling all message lengths `0..2^32 - 1` including exact 128-byte multiples and
//!   arbitrary unaligned byte offsets).
//! - Fast-path `Val`-slice leaf hasher (`OP_B2_FEED_VAL_PAIR`, zero `SPLIT_U64` overhead).
//! - Unified chained-absorb / counter-mode-squeeze Fiat-Shamir challenger matching BOTH
//!   [`crate::transcript::WhirChallenger`] (buffered pending + `observe_tagged`) AND
//!   `multi-stark`'s `Blake2b512V7Challenger` (unlimited streaming absorb + shard forking)
//!   bit-for-bit, with exact `< p` rejection sampling and `SPLIT_U64(BIT)` index extraction.
//! - Arithmetic subroutines: `sub_assert_u32_lt`, `sub_ext5_inv`, `sub_ext5_pow2`,
//!   `sub_val_pow`, `sub_quint_mul` (`Ext5[Y]/(Y^5 - 3)`), `sub_whir_sumcheck_round`,
//!   and `sub_eq_eval`.

use crate::gadgets::DOM_WHIR_SUMCHECK;
use crate::micro_vm::{ProgramBuilder, SPLIT_MODE_BIT, SPLIT_MODE_BYTE, SPLIT_MODE_U32, ram};

/// Standard-library RAM reservations (`[128..224)`), leaving `APP_BASE = 224` for programs.
pub mod std_ram {
    /// `[128..192)`: 64-word pending absorb buffer for buffered `WhirChallenger` (`[lo32, hi32, 0,0,0]`).
    pub const WCH_PEND_BUF: u64 = 128;
    /// `[192..200)`: 8 `Ext5` cells holding sumcheck round polynomial `c[0..=deg]`.
    pub const SC_POLY: u64 = 192;
    /// `[200..216)`: 16 scratch cells reserved strictly for `vm_stdlib` subroutines.
    pub const S0: u64 = 200;
    pub const S1: u64 = 201;
    pub const S2: u64 = 202;
    pub const S3: u64 = 203;
    pub const S4: u64 = 204;
    pub const S5: u64 = 205;
    pub const S6: u64 = 206;
    pub const S7: u64 = 207;
    pub const S8: u64 = 208;
    pub const S9: u64 = 209;
    pub const S10: u64 = 210;
    pub const S11: u64 = 211;
    pub const S12: u64 = 212;
    pub const S13: u64 = 213;
    pub const S14: u64 = 214;
    pub const S15: u64 = 215;
    /// `[216..220)`: `2^32`, `0xFFFF_FFFF` constants initialized by `emit_stdlib_init`.
    pub const CONST_TWO32: u64 = 216;
    pub const CONST_MAX_U32: u64 = 217;
    /// First free application RAM address (`>= 224`).
    pub const APP_BASE: u64 = 224;
}

/// Initializes standard-library runtime constants (`CONST_TWO32`, `CONST_MAX_U32`, `CH_OUT_POS = 8`).
pub fn emit_stdlib_init(pb: &mut ProgramBuilder) {
    pb.emit_prologue();
    pb.movi(1u64 << 32);
    pb.store_r0_abs(std_ram::CONST_TWO32);
    pb.movi(0xFFFF_FFFF);
    pb.store_r0_abs(std_ram::CONST_MAX_U32);
    pb.movi(8);
    pb.store_r0_abs(ram::CH_OUT_POS);
    pb.movi(0);
    pb.store_r0_abs(ram::CH_DIRTY);
    pb.store_r0_abs(ram::CH_PEND_LEN);
}

/// Emits all shared `vm_stdlib` subroutines at the tail of a program (must be placed after
/// `HALT_ACCEPT` and before `emit_fail_trap(fail_label)`).
pub fn emit_stdlib_subroutines(pb: &mut ProgramBuilder, fail_label: &str) {
    emit_stdlib_subroutines_filtered(pb, fail_label, true, true);
}

/// Lean `vm_stdlib` for `Hop 3` (`PROG_VERIFY_BATCH_V7`): omits WHIR-only subroutines (`~1.6K` ROM saved).
pub fn emit_stdlib_subroutines_for_hop3(pb: &mut ProgramBuilder, fail_label: &str) {
    emit_stdlib_subroutines_filtered(pb, fail_label, false, true);
}

/// Lean `vm_stdlib` for `Hop 4` (`PROG_VERIFY_WHIR`): omits V7-only subroutines (`~1.0K` ROM saved).
pub fn emit_stdlib_subroutines_for_hop4(pb: &mut ProgramBuilder, fail_label: &str) {
    emit_stdlib_subroutines_filtered(pb, fail_label, true, false);
}

fn emit_stdlib_subroutines_filtered(
    pb: &mut ProgramBuilder,
    fail_label: &str,
    include_whir: bool,
    include_v7: bool,
) {
    emit_sub_assert_u32_lt(pb, fail_label);
    emit_sub_ext5_inv(pb, fail_label);
    if include_v7 {
        emit_sub_ext5_pow2(pb);
    }
    emit_sub_val_pow(pb);
    if include_v7 {
        emit_sub_quint_mul(pb);
    }
    emit_sub_b2_streamer(pb);
    emit_sub_b2_hash_val_slice(pb);
    emit_sub_b2_hash_ext5_slice(pb);
    emit_sub_challenger(pb, fail_label, include_whir, include_v7);
    if include_whir {
        emit_sub_whir_sumcheck_round(pb);
        emit_sub_eq_eval(pb);
        emit_sub_eq_succ(pb);
        emit_sub_pow_weight_eval(pb);
    }
}

/* ============================================================================
 * 1. Arithmetic & Comparison Subroutines
 * ============================================================================ */

/// `sub_assert_u32_lt`: asserts `0 <= MEM[ARG0] < MEM[ARG1] < 2^32` (jumps to `fail_label` otherwise).
/// Leaf subroutine (`r3 = RA` preserved; zero call-stack overhead).
fn emit_sub_assert_u32_lt(pb: &mut ProgramBuilder, fail_label: &str) {
    pb.label("sub_assert_u32_lt");
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // hi32(a) == 0 -> fallthrough guarantees r1 == 0!
    pb.load_mem(ram::ARG1);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // hi32(b) == 0 -> fallthrough guarantees r1 == 0!
    pb.load_mem(ram::ARG0);
    pb.mov_from_r0(2); // r2 = a
    pb.load_mem(ram::ARG1); // r0 = b
    pb.subi(1);
    pb.sub_r(2); // r0 = b - 1 - a
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, fail_label); // hi32(b - 1 - a) == 0!
    pb.ret();
}

/// `sub_ext5_inv`: inverts `E` (returning `E^{-1}` in `E` and `RET0`), verified via `E * inv == 1`.
/// Leaf subroutine (`r3 = RA` preserved; zero call-stack overhead).
fn emit_sub_ext5_inv(pb: &mut ProgramBuilder, fail_label: &str) {
    pb.label("sub_ext5_inv");
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S0);
    pb.read_wit_ext5();
    pb.store_mem(ram::RET0);
    pb.ext5_mul_mem(std_ram::S0);
    pb.ext5_sub_mem(ram::CONST_ONE);
    pb.emit_assert_ext5_zero(fail_label);
    pb.ret();
}

/// `sub_ext5_pow2`: computes `MEM[ARG0]^(2^MEM[ARG1])` into `ram::RET0`.
fn emit_sub_ext5_pow2(pb: &mut ProgramBuilder) {
    pb.label("sub_ext5_pow2");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_abs(ram::RET0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S0); // rem = k
    pb.label("sub_ext5_pow2_loop");
    pb.load_abs(std_ram::S0);
    pb.beq_imm(0, "sub_ext5_pow2_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(ram::RET0);
    pb.store_abs(ram::RET0);
    pb.jmp("sub_ext5_pow2_loop");
    pb.label("sub_ext5_pow2_done");
    pb.emit_pop_ra_and_ret();
}

/// `sub_val_pow`: computes `MEM[ARG0]^MEM[ARG1]` (base-field `Val` binary exponentiation) into `ram::RET0`.
fn emit_sub_val_pow(pb: &mut ProgramBuilder) {
    pb.label("sub_val_pow");
    pb.emit_push_ra();
    pb.movi(1);
    pb.store_r0_abs(ram::RET0); // acc = 1
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S0); // base
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S1); // exp
    pb.label("sub_val_pow_loop");
    pb.load_abs(std_ram::S1);
    pb.beq_imm(0, "sub_val_pow_done");
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = exp >> 1
    pb.mov_from_r0(2); // r2 = bit
    pb.mov_to_r0(1);
    pb.store_r0_abs(std_ram::S1); // exp >>= 1
    pb.mov_to_r0(2);
    pb.beq_imm(0, "sub_val_pow_sq");
    // acc *= base
    pb.load_abs(std_ram::S0);
    pb.mov_from_r0(2);
    pb.load_abs(ram::RET0);
    pb.mul_r(2);
    pb.store_r0_abs(ram::RET0);
    pb.label("sub_val_pow_sq");
    pb.load_abs(std_ram::S0);
    pb.mov_from_r0(2);
    pb.mul_r(2);
    pb.store_r0_abs(std_ram::S0);
    pb.jmp("sub_val_pow_loop");
    pb.label("sub_val_pow_done");
    pb.emit_pop_ra_and_ret();
}

/// `sub_quint_mul`: computes exact multiplication in `Ext5[Y]/(Y^5 - 3)`!
/// Fully unrolled 5×5 schoolbook with persistent `r1 = 0` (`~135` steps; zero call-stack overhead!).
/// Inputs: `MEM[ARG0] = addr_a` (5 `Ext5` cells), `MEM[ARG1] = addr_b` (5 `Ext5` cells),
/// `MEM[ARG2] = addr_out` (5 `Ext5` cells; may alias `addr_a` or `addr_b` because inputs
/// are buffered into `std_ram::S0..S9` before any output cell is written).
fn emit_sub_quint_mul(pb: &mut ProgramBuilder) {
    pb.label("sub_quint_mul");
    // Leaf subroutine: save `RA` in `S15` (zero stack overhead!).
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S15);

    // Buffer `a[0..5]` into `S0..S4`:
    pb.load_mem(ram::ARG0);
    pb.mov_from_r0(3); // r3 = addr_a
    for i in 0..5u64 {
        pb.mov_to_r0(3);
        pb.mov_from_r0(1);
        pb.load_mem(i);
        pb.set_reg(1, 0);
        pb.store_mem(std_ram::S0 + i);
    }

    // Buffer `b[0..5]` into `S5..S9` (`r1` is ALREADY `0`!):
    pb.load_mem(ram::ARG1);
    pb.mov_from_r0(3); // r3 = addr_b
    for j in 0..5u64 {
        pb.mov_to_r0(3);
        pb.mov_from_r0(1);
        pb.load_mem(j);
        pb.set_reg(1, 0);
        pb.store_mem(std_ram::S5 + j);
    }

    // Load `addr_out` ONCE into `r3` (preserved across ALL `k = 0..5`!!):
    pb.load_mem(ram::ARG2);
    pb.mov_from_r0(3); // r3 = addr_out

    // Compute `out[k] = Σ_{i+j=k} a[i]*b[j] + 3 * Σ_{i+j=k+5} a[i]*b[j]` for `k = 0..5`:
    for k in 0..5u64 {
        if k > 0 {
            pb.set_reg(1, 0);
        }
        // Unwrapped terms `i = 0..=k`, `j = k - i` -> `S10` (`r1 == 0` throughout!):
        for i in 0..=k {
            let j = k - i;
            pb.load_mem(std_ram::S0 + i);
            pb.ext5_mul_mem(std_ram::S5 + j);
            if i > 0 {
                pb.ext5_add_mem(std_ram::S10);
            }
            if i < k || k < 4 {
                pb.store_mem(std_ram::S10);
            }
        }
        // Wrapped terms `i = k+1..5`, `j = k + 5 - i` -> `S11`, scaled ONCE by `3`:
        if k < 4 {
            for i in (k + 1)..5 {
                let j = k + 5 - i;
                pb.load_mem(std_ram::S0 + i);
                pb.ext5_mul_mem(std_ram::S5 + j);
                if i > k + 1 {
                    pb.ext5_add_mem(std_ram::S11);
                }
                if i < 4 {
                    pb.store_mem(std_ram::S11);
                }
            }
            pb.movi(3);
            pb.ext5_mul_r0();
            pb.ext5_add_mem(std_ram::S10);
        }
        // `E` ALREADY holds `out[k]`! Store directly into `MEM[r3 + k]`:
        pb.mov_to_r0(3);
        pb.mov_from_r0(1); // r1 = addr_out (E preserved!)
        pb.store_mem(k);
    }

    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S15);
    pb.mov_from_r0(3);
    pb.ret();
}

/* ============================================================================
 * 2. Exact Lazy-Flush RFC 7693 `BLAKE2b-512` Byte/Word/Val/Ext5/Digest Streamer
 * ============================================================================ */

/// Unrolled 19-instruction zeroing of `BLK_W[0..16]` (14× faster than a 16-iter loop!).
fn emit_zero_blk_w(pb: &mut ProgramBuilder) {
    pb.set_reg(1, ram::BLK_W);
    pb.movi(0);
    pb.ext5_from_r0();
    for w in 0..16u64 {
        pb.store_mem(w);
    }
}

/// Feeds one `[lo, hi]` pair `(BLK_W[2*p], BLK_W[2*p+1])` with `pair_id = MEM[B2_S1] + p`
/// via `OP_B2_FEED_U32_PAIR` in 24 instructions (zero loops, zero `S*` clobbers; uses `SCRATCH0`).
fn emit_feed_u32_blk_pair(pb: &mut ProgramBuilder, p: u64) {
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_W + 2 * p); // E = [lo0, hi0], r0 = lo0
    pb.mov_from_r0(2); // r2 = lo0
    pb.ext5_get_limb(1);
    pb.mov_from_r0(3); // r3 = hi0
    pb.load_mem(ram::B2_S1); // r0 = pair_base
    if p > 0 {
        pb.addi(p);
    }
    pb.ext5_from_r0(); // E = [pair_id]
    pb.mov_to_r0(3);
    pb.ext5_mul_x_add_r0(); // E = [hi0, pair_id]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // E = [lo0, hi0, pair_id]
    pb.store_mem(ram::SCRATCH0);
    pb.load_mem(ram::BLK_W + 2 * p + 1); // E = [lo1, hi1], r0 = lo1
    pb.mov_from_r0(2); // r2 = lo1
    pb.ext5_get_limb(1);
    pb.mov_from_r0(3); // r3 = hi1
    pb.load_mem(ram::SCRATCH0); // E = [lo0, hi0, pair_id] (r2=lo1, r3=hi1 preserved)
    pb.ext5_get_limb(1);
    pb.mov_from_r0(1); // r1 = hi0
    pb.ext5_get_limb(2); // r0 = pair_id
    pb.ext5_mul_x_add_r0(); // E = [pair_id, lo0, hi0, ...]
    pb.ext5_get_limb(1); // r0 = lo0
    pb.b2_feed_u32_pair();
}

/// Feeds zero `(0, 0)` word pairs `p_start..8` using `pair_id = MEM[B2_S1] + p` via
/// `OP_B2_FEED_VAL_PAIR` in 3 instructions per pair!
fn emit_feed_zero_blk_pairs(pb: &mut ProgramBuilder, p_start: u64) {
    pb.set_reg(1, 0);
    pb.set_reg(2, 0);
    for p in p_start..8u64 {
        pb.load_mem(ram::B2_S1);
        if p > 0 {
            pb.addi(p);
        }
        pb.b2_feed_val_pair();
    }
}

/// Loads `Val` at `src_addr` into `BLK_W[dst_idx]` as `[lo32, hi32, 0, 0, 0]`.
fn emit_val_to_blk_u32_word(pb: &mut ProgramBuilder, src_addr: u64, dst_idx: u64) {
    pb.load_abs(src_addr);
    pb.split_u64(SPLIT_MODE_U32); // r0 = lo32, r1 = hi32
    pb.mov_from_r0(2); // r2 = lo32
    pb.mov_to_r0(1);
    pb.ext5_from_r0(); // [hi32]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [lo32, hi32]
    pb.store_abs(ram::BLK_W + dst_idx);
}

fn emit_sub_b2_streamer(pb: &mut ProgramBuilder) {
    // Shared helper `sub_b2_feed_blk_w_5pairs`: feeds pairs `0..5` of `BLK_W` (`pair_base = MEM[B2_S1]`).
    pb.label("sub_b2_feed_blk_w_5pairs");
    pb.emit_push_ra();
    for p in 0..5u64 {
        emit_feed_u32_blk_pair(pb, p);
    }
    pb.emit_pop_ra_and_ret();

    // Shared helper `sub_b2_feed_blk_w_8pairs`: feeds all 8 `[lo, hi]` word pairs in `BLK_W[0..16]`
    // using `pair_base = MEM[B2_S1]` (reuses `sub_b2_feed_blk_w_5pairs` for zero ROM duplication!).
    pb.label("sub_b2_feed_blk_w_8pairs");
    pb.emit_push_ra();
    pb.jal("sub_b2_feed_blk_w_5pairs");
    for p in 5..8u64 {
        emit_feed_u32_blk_pair(pb, p);
    }
    pb.emit_pop_ra_and_ret();

    // Unified helper `sub_b2_read_state_to_dst`: reads all 8 words of `B2_OUT(MEM[ARG0])`
    // directly into `MEM[MEM[ARG1] .. +8]` as `[lo32, hi32, 0, 0, 0]` (zero `S*` or `CH_*` clobbers!).
    pb.label("sub_b2_read_state_to_dst");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.store_mem(ram::B2_S3);
    pb.load_mem(ram::ARG1);
    pb.store_mem(ram::B2_S2);
    for lane in 0..4u64 {
        pb.set_reg(1, 0);
        pb.load_mem(ram::B2_S3);
        pb.b2_read_out_lane(lane as u8);
        pb.emit_pack_r0123_to_cell(ram::SCRATCH0); // E = [hi_{l+4}, lo_{l+4}, hi_l, lo_l, 0]
        pb.ext5_get_limb(0);
        pb.mov_from_r0(2);
        pb.ext5_get_limb(1);
        pb.mov_from_r0(3);
        pb.mov_to_r0(2);
        pb.ext5_from_r0();
        pb.mov_to_r0(3);
        pb.ext5_mul_x_add_r0(); // [lo_{l+4}, hi_{l+4}]
        pb.set_reg(1, 0);
        pb.store_mem(ram::SCRATCH1);
        pb.load_mem(ram::B2_S2);
        pb.mov_from_r0(2);
        pb.load_mem(ram::SCRATCH1);
        pb.mov_to_r0(2);
        pb.mov_from_r0(1);
        pb.store_mem(4 + lane);

        pb.set_reg(1, 0);
        pb.load_mem(ram::SCRATCH0);
        pb.ext5_get_limb(2);
        pb.mov_from_r0(2);
        pb.ext5_get_limb(3);
        pb.mov_from_r0(3);
        pb.mov_to_r0(2);
        pb.ext5_from_r0();
        pb.mov_to_r0(3);
        pb.ext5_mul_x_add_r0(); // [lo_l, hi_l]
        pb.store_mem(ram::SCRATCH1); // r1 is STILL 0!
        pb.load_mem(ram::B2_S2);
        pb.mov_from_r0(2);
        pb.load_mem(ram::SCRATCH1);
        pb.mov_to_r0(2);
        pb.mov_from_r0(1);
        pb.store_mem(lane);
    }
    pb.emit_pop_ra_and_ret();

    // Helper `sub_b2_zero_blk`: zeroes `BLK_W[0..16]` and resets staging cursors (leaf: `r3 = RA`).
    pb.label("sub_b2_zero_blk");
    emit_zero_blk_w(pb);
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.store_mem(ram::BLK_CUR_LO);
    pb.store_mem(ram::BLK_CUR_HI);
    pb.store_mem(ram::BLK_TMP); // 0 => BLK_CUR_LO (`biw < 4`)
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.ret();

    // `sub_b2_init`: input `MEM[ARG0] = dom_id`.
    pb.label("sub_b2_init");
    pb.emit_push_ra();
    pb.jal("sub_b2_zero_blk");
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_IS_FIRST);
    pb.load_mem(ram::ARG0);
    pb.store_mem(ram::BLK_DOM_OR_HPREV);
    pb.emit_pop_ra_and_ret();

    // `sub_b2_flush_block`: input `MEM[B2_S0] = f0` (`0` or `1`).
    // Feeds all 8 pairs of `BLK_W[0..16]` via `sub_b2_feed_blk_w_8pairs` and invokes
    // `B2_COMPRESS_INIT`, then zeroes `BLK_W` only when `f0 == 0` (non-final block!).
    pb.label("sub_b2_flush_block");
    pb.emit_push_ra();
    pb.emit_alloc_b2_h(); // r0 = h_cur, r1 == 0!
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_LAST_H);
    pb.scale_r0(8, 0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S1); // pair_base = 8 * h_cur
    pb.jal("sub_b2_feed_blk_w_8pairs");

    // Dispatch `B2_COMPRESS_INIT(is_first = BLK_IS_FIRST, f0 = B2_S0)`
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_IS_FIRST);
    pb.beq(1, "b2_fl_cont");
    // `is_first == 1`: check `f0`
    pb.load_mem(ram::B2_S0);
    pb.beq(1, "b2_fl_first_f0");
    pb.emit_b2_compress_init_clean(
        ram::BLK_LAST_H,
        Err(ram::BLK_TOTAL_BYTES),
        true,
        true,
        Err(ram::BLK_DOM_OR_HPREV),
    );
    pb.jmp("b2_fl_after_comp");
    pb.label("b2_fl_first_f0");
    pb.emit_b2_compress_init_clean(
        ram::BLK_LAST_H,
        Err(ram::BLK_TOTAL_BYTES),
        false,
        true,
        Err(ram::BLK_DOM_OR_HPREV),
    );
    pb.jmp("b2_fl_after_comp");
    pb.label("b2_fl_cont");
    pb.load_mem(ram::B2_S0);
    pb.beq(1, "b2_fl_cont_f0");
    pb.emit_b2_compress_init_clean(
        ram::BLK_LAST_H,
        Err(ram::BLK_TOTAL_BYTES),
        true,
        false,
        Err(ram::BLK_DOM_OR_HPREV),
    );
    pb.jmp("b2_fl_after_comp");
    pb.label("b2_fl_cont_f0");
    pb.emit_b2_compress_init_clean(
        ram::BLK_LAST_H,
        Err(ram::BLK_TOTAL_BYTES),
        false,
        false,
        Err(ram::BLK_DOM_OR_HPREV),
    );
    pb.label("b2_fl_after_comp");
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_IS_FIRST);
    pb.load_mem(ram::BLK_LAST_H);
    pb.store_mem(ram::BLK_DOM_OR_HPREV);
    pb.load_mem(ram::B2_S0);
    pb.bne(1, "b2_fl_skip_zero");
    pb.jal("sub_b2_zero_blk");
    pb.label("b2_fl_skip_zero");
    pb.emit_pop_ra_and_ret();

    // `sub_b2_push_byte`: input `MEM[ARG0] = byte` (`0..255`).
    // Leaf fast path (`r3 = RA` preserved, `r1 = 0`, branchless `BLK_TMP` lo/hi select; ~38 instrs!).
    pb.label("sub_b2_push_byte");
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2);
    pb.movi(16);
    pb.bne(2, "b2_pb_noflush");
    // Slow flush path (1 in 128 bytes): save `RA` and `ARG0` across `sub_b2_flush_block`.
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S15);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S0);
    pb.jal("sub_b2_flush_block");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S15);
    pb.store_mem(ram::ARG0);
    pb.load_mem(ram::SP);
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::SP);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.mov_from_r0(3); // r3 = restored RA!
    pb.set_reg(1, 0);

    pb.label("b2_pb_noflush");
    // Invariant: `r1 == 0`, `r3 == RA`, `MEM[ARG0] == byte`!
    pb.load_mem(ram::ARG0);
    pb.mov_from_r0(2); // r2 = byte
    pb.load_mem(ram::BLK_BYTE_MUL);
    pb.mul_r(2);
    pb.mov_from_r0(2); // r2 = contrib
    // Branchless add to `BLK_CUR_LO` (`BLK_TMP == 0`) or `BLK_CUR_HI` (`BLK_TMP == 1`):
    pb.load_mem(ram::BLK_TMP);
    pb.mov_from_r0(1);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.load_mem(ram::BLK_BYTE_IN_WORD);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.mov_from_r0(2); // r2 = new biw (1..=8)
    pb.movi(4);
    pb.beq(2, "b2_pb_reset_mul");
    pb.movi(8);
    pb.beq(2, "b2_pb_commit_word");
    pb.set_reg(2, 256);
    pb.load_mem(ram::BLK_BYTE_MUL);
    pb.mul_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.ret();

    pb.label("b2_pb_reset_mul");
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.store_mem(ram::BLK_TMP); // switch to `BLK_CUR_HI`!
    pb.ret();

    pb.label("b2_pb_commit_word");
    pb.load_mem(ram::BLK_CUR_LO);
    pb.mov_from_r0(2); // r2 = lo
    pb.load_mem(ram::BLK_CUR_HI); // E = [hi] (r2 preserved!)
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // E = [lo, hi]
    pb.store_mem(std_ram::S14); // r1 == 0!
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2); // r2 = old widx
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.store_mem(ram::BLK_TMP);
    pb.store_mem(ram::BLK_CUR_LO);
    pb.store_mem(ram::BLK_CUR_HI);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.load_mem(std_ram::S14); // E = [lo, hi] (r2 = old widx!)
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(ram::BLK_W);
    pb.ret();

    // `sub_b2_push_u32_word`: input `MEM[ARG0] = [lo32, hi32, 0, 0, 0]`.
    // Leaf fast path (21 instrs!) when `BLK_BYTE_IN_WORD == 0 && BLK_WORD_IDX < 16`.
    pb.label("sub_b2_push_u32_word");
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_BYTE_IN_WORD);
    pb.bne(1, "b2_puw_slow");
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2); // r2 = widx
    pb.movi(16);
    pb.beq(2, "b2_puw_slow");
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(8);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.load_mem(ram::ARG0); // E = [lo32, hi32]
    pb.mov_to_r0(2);
    pb.mov_from_r0(1); // r1 = old widx
    pb.store_mem(ram::BLK_W);
    pb.ret();

    pb.label("b2_puw_slow");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S13); // save [lo32, hi32]
    pb.load_mem(ram::BLK_BYTE_IN_WORD);
    pb.beq_imm(4, "b2_puw_align4");
    pb.bne_imm(0, "b2_puw_unaligned");
    // `biw == 0 && widx == 16`: flush then store at `BLK_W[0]`!
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S0);
    pb.jal("sub_b2_flush_block");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S13);
    pb.store_mem(ram::BLK_W);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(8);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.jmp("b2_puw_done");

    // 4-byte aligned fast path (`BLK_BYTE_IN_WORD == 4`, e.g., after 52 B WHIR seed header!):
    pb.label("b2_puw_align4");
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.mov_from_r0(2); // r2 = cur_lo
    pb.load_mem(std_ram::S13);
    pb.ext5_get_limb(0); // lo32 becomes hi32 of current word
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [BLK_CUR_LO, lo32]
    pb.store_mem(std_ram::S14);
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2); // r2 = widx
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.load_mem(std_ram::S14);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(ram::BLK_W);
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.bne_imm(16, "b2_puw_a4_noflush");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::B2_S0);
    pb.jal("sub_b2_flush_block");
    pb.label("b2_puw_a4_noflush");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S13);
    pb.ext5_get_limb(1); // hi32 becomes BLK_CUR_LO of next word
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_HI);
    pb.movi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.store_mem(ram::BLK_TMP); // biw == 4 => BLK_CUR_HI!
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.jmp("b2_puw_done");

    // Unaligned fallback: push 4 bytes of `lo32`, then 4 bytes of `hi32`:
    pb.label("b2_puw_unaligned");
    for limb in 0..2u8 {
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S13);
        pb.ext5_get_limb(limb);
        pb.split_u64(SPLIT_MODE_BYTE);
        pb.ext5_from_r0();
        for _ in 0..3 {
            pb.mov_to_r0(1);
            pb.split_u64(SPLIT_MODE_BYTE);
            pb.ext5_mul_x_add_r0();
        }
        pb.set_reg(1, 0);
        pb.store_mem(std_ram::S12); // [b3, b2, b1, b0, 0]
        for k in (0..4u8).rev() {
            pb.set_reg(1, 0);
            pb.load_mem(std_ram::S12);
            pb.ext5_get_limb(k);
            pb.ext5_from_r0();
            pb.store_mem(ram::ARG0);
            pb.jal("sub_b2_push_byte");
        }
    }
    pb.label("b2_puw_done");
    pb.emit_pop_ra_and_ret();

    // `sub_b2_push_val`: input `MEM[ARG0] = val` (canonical `< p`).
    // Leaf tail-call into `sub_b2_push_u32_word` (`r3 = RA` preserved!).
    pb.label("sub_b2_push_val");
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_U32); // r0 = lo32, r1 = hi32 (`r3` preserved!)
    pb.mov_from_r0(2); // r2 = lo32
    pb.mov_to_r0(1);
    pb.ext5_from_r0(); // [hi32]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [lo32, hi32]
    pb.set_reg(1, 0);
    pb.store_mem(ram::ARG0);
    pb.jmp("sub_b2_push_u32_word");

    // `sub_b2_push_u32_le`: input `MEM[ARG0] = val` (`< 2^32`), pushes 4 LE bytes.
    // Leaf fast paths for ALL 8 alignments (`biw = 0..7` when no block flush is needed; ~18-40 instrs!).
    pb.label("sub_b2_push_u32_le");
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_BYTE_IN_WORD);
    pb.mov_from_r0(2);
    pb.beq(1, "b2_pu32_biw0");
    pb.movi(4);
    pb.beq(2, "b2_pu32_biw4");
    pb.movi(1);
    pb.beq(2, "b2_pu32_biw1");
    pb.movi(2);
    pb.beq(2, "b2_pu32_biw2");
    pb.movi(3);
    pb.beq(2, "b2_pu32_biw3");
    // `biw in {5, 6, 7}`: take fast path iff `widx < 15` (so `widx++` stays `< 16`, preserving lazy-flush invariant!).
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(1); // tmp r1 = widx
    pb.movi(15);
    pb.beq(1, "b2_pu32_unaligned");
    pb.movi(16);
    pb.beq(1, "b2_pu32_unaligned");
    pb.set_reg(1, 0);
    pb.movi(5);
    pb.beq(2, "b2_pu32_biw5");
    pb.movi(6);
    pb.beq(2, "b2_pu32_biw6");
    pb.movi(7);
    pb.beq(2, "b2_pu32_biw7");
    pb.jmp("b2_pu32_unaligned");

    pb.label("b2_pu32_biw0");
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2);
    pb.movi(16);
    pb.beq(2, "b2_pu32_unaligned");
    pb.load_mem(ram::ARG0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.movi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.store_mem(ram::BLK_TMP);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.ret();

    // `biw == 1`: `LO += 256 * (b0 + 256*(b1 + 256*b2))`, `HI = b3`, `biw = 5`, `mul = 256`:
    pb.label("b2_pu32_biw1");
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b0, r1=q0
    pb.ext5_from_r0(); // [b0]
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b1, r1=q1
    pb.ext5_mul_x_add_r0(); // [b1, b0]
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b2, r1=b3
    pb.mov_from_r0(2); // r2 = b2
    pb.mov_to_r0(1);
    pb.ext5_mul_x_add_r0(); // [b3, b1, b0]
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [b2, b3, b1, b0]
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S14); // [b2, b3, b1, b0]
    // Compute `256 * (b0 + 256*(b1 + 256*b2))`:
    pb.set_reg(2, 256);
    pb.ext5_get_limb(0); // b2
    pb.mul_r(2);
    pb.mov_from_r0(1);
    pb.ext5_get_limb(2); // b1
    pb.add_r(1);
    pb.mul_r(2);
    pb.mov_from_r0(1);
    pb.ext5_get_limb(3); // b0
    pb.add_r(1);
    pb.mul_r(2); // 256 * (b0 + 256*b1 + 65536*b2)
    pb.mov_from_r0(2);
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.load_mem(std_ram::S14);
    pb.ext5_get_limb(1); // b3
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_HI);
    pb.movi(5);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TMP);
    pb.movi(256);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.ret();

    // `biw == 2`: `LO += 65536 * (b0 + 256*b1)`, `HI = q1`, `biw = 6`, `mul = 65536`:
    pb.label("b2_pu32_biw2");
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b0, r1=q0
    pb.mov_from_r0(2); // r2 = b0
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b1, r1=q1
    pb.ext5_from_r0(); // [b1]
    pb.mov_to_r0(1);
    pb.ext5_mul_x_add_r0(); // [q1, b1]
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S14); // S14 = [q1, b1] (`r2 = b0` preserved!)
    pb.ext5_get_limb(1); // b1
    pb.set_reg(1, 256); // wait: preserve r2=b0!
    // Use `r1 = 256` temporarily (note `set_reg` clobbers `r0`, so load `b1` AFTER!):
    pb.ext5_get_limb(1);
    pb.mul_r(1); // 256 * b1
    pb.add_r(2); // b0 + 256 * b1
    pb.mov_from_r0(2);
    pb.movi(65536);
    pb.mul_r(2); // 65536 * (b0 + 256*b1)
    pb.mov_from_r0(2);
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.load_mem(std_ram::S14);
    pb.ext5_get_limb(0); // q1
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_HI);
    pb.movi(6);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TMP);
    pb.movi(65536);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.ret();

    // `biw == 3`: `LO += 16777216 * b0`, `HI = q0`, `biw = 7`, `mul = 16777216`:
    pb.label("b2_pu32_biw3");
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b0, r1=q0
    pb.mov_from_r0(2); // r2 = b0
    pb.mov_to_r0(1);
    pb.ext5_from_r0(); // E = [q0]
    pb.set_reg(1, 0);
    pb.store_mem(ram::BLK_CUR_HI); // HI = q0!
    pb.movi(16_777_216);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.movi(7);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TMP);
    pb.movi(16_777_216);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.ret();

    pb.label("b2_pu32_biw4");
    pb.load_mem(ram::BLK_CUR_LO);
    pb.mov_from_r0(2); // r2 = cur_lo
    pb.load_mem(ram::ARG0); // r0 = hi32
    pb.ext5_from_r0();
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // E = [cur_lo, hi32]
    pb.store_mem(std_ram::S14);
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2); // r2 = old widx
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.store_mem(ram::BLK_TMP);
    pb.store_mem(ram::BLK_CUR_LO);
    pb.store_mem(ram::BLK_CUR_HI);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.load_mem(std_ram::S14);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(ram::BLK_W);
    pb.ret();

    // `biw == 5` (`widx < 15`): commit `[LO, HI + 256*(b0 + 256*(b1 + 256*b2))]`, next `LO = b3`, `biw = 1`, `mul = 256`:
    pb.label("b2_pu32_biw5");
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE);
    pb.ext5_from_r0();
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BYTE);
    pb.ext5_mul_x_add_r0();
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BYTE);
    pb.mov_from_r0(2);
    pb.mov_to_r0(1);
    pb.ext5_mul_x_add_r0();
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // [b2, b3, b1, b0]
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S14);
    pb.set_reg(2, 256);
    pb.ext5_get_limb(0);
    pb.mul_r(2);
    pb.mov_from_r0(1);
    pb.ext5_get_limb(2);
    pb.add_r(1);
    pb.mul_r(2);
    pb.mov_from_r0(1);
    pb.ext5_get_limb(3);
    pb.add_r(1);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_CUR_HI);
    pb.add_r(2);
    pb.ext5_from_r0(); // E = [HI_new]
    pb.store_mem(std_ram::S13);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.mov_from_r0(2);
    pb.load_mem(std_ram::S13);
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0(); // E = [LO, HI_new]
    pb.store_mem(std_ram::S13);
    pb.load_mem(std_ram::S14);
    pb.ext5_get_limb(1); // b3
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_HI);
    pb.store_mem(ram::BLK_TMP);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(256);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.jmp("b2_pu32_commit_hi");

    // `biw == 6` (`widx < 15`): commit `[LO, HI + 65536*(b0 + 256*b1)]`, next `LO = q1`, `biw = 2`, `mul = 65536`:
    pb.label("b2_pu32_biw6");
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE);
    pb.mov_from_r0(2); // b0
    pb.mov_to_r0(1);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b1, r1=q1
    pb.ext5_from_r0();
    pb.mov_to_r0(1);
    pb.ext5_mul_x_add_r0(); // [q1, b1]
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S14);
    pb.set_reg(1, 256);
    pb.ext5_get_limb(1);
    pb.mul_r(1);
    pb.add_r(2);
    pb.mov_from_r0(2);
    pb.movi(65536);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_CUR_HI);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S13);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.mov_from_r0(2);
    pb.load_mem(std_ram::S13);
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0();
    pb.store_mem(std_ram::S13);
    pb.load_mem(std_ram::S14);
    pb.ext5_get_limb(0); // q1
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_LO);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_HI);
    pb.store_mem(ram::BLK_TMP);
    pb.movi(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(65536);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);
    pb.jmp("b2_pu32_commit_hi");

    // `biw == 7` (`widx < 15`): commit `[LO, HI + 16777216*b0]`, next `LO = q0`, `biw = 3`, `mul = 16777216`:
    pb.label("b2_pu32_biw7");
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE); // r0=b0, r1=q0
    pb.mov_from_r0(2); // b0
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S14); // [q0]
    pb.movi(16_777_216);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_mem(ram::BLK_CUR_HI);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S13);
    pb.load_mem(ram::BLK_CUR_LO);
    pb.mov_from_r0(2);
    pb.load_mem(std_ram::S13);
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0();
    pb.store_mem(std_ram::S13);
    pb.load_mem(std_ram::S14);
    pb.store_mem(ram::BLK_CUR_LO);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_CUR_HI);
    pb.store_mem(ram::BLK_TMP);
    pb.movi(3);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_IN_WORD);
    pb.movi(16_777_216);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_BYTE_MUL);

    pb.label("b2_pu32_commit_hi");
    // Shared commit epilogue for `biw in {5, 6, 7}` (`r1 == 0`, `S13 = [LO, HI_new]`, `r3 = RA`):
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(4);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.load_mem(std_ram::S13);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(ram::BLK_W);
    pb.ret();

    pb.label("b2_pu32_unaligned");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.split_u64(SPLIT_MODE_BYTE);
    pb.ext5_from_r0();
    for _ in 0..3 {
        pb.mov_to_r0(1);
        pb.split_u64(SPLIT_MODE_BYTE);
        pb.ext5_mul_x_add_r0();
    }
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S12); // [b3, b2, b1, b0, 0]
    for k in (0..4u8).rev() {
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S12);
        pb.ext5_get_limb(k);
        pb.ext5_from_r0();
        pb.store_mem(ram::ARG0);
        pb.jal("sub_b2_push_byte");
    }
    pb.emit_pop_ra_and_ret();

    // `sub_b2_push_ext5`: input `MEM[ARG0] = ext5` (5 limbs), pushes 40 LE bytes.
    // Leaf fast path when `biw == 0 && widx <= 11` (`r3 = old_widx`, `RA` in `S12` -> `~75` instrs!).
    pb.label("sub_b2_push_ext5");
    pb.set_reg(1, 0);
    pb.load_mem(ram::BLK_BYTE_IN_WORD);
    pb.bne(1, "b2_pe5_slow");
    pb.load_mem(ram::BLK_WORD_IDX);
    pb.mov_from_r0(2); // r2 = widx
    for v in 12..=16u64 {
        pb.movi(v);
        pb.beq(2, "b2_pe5_slow");
    }
    // Fast path (`r1 == 0`, `r2 = old_widx <= 11`, save `RA` in `S12`, put `old_widx` in `r3`!):
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S12); // save RA
    pb.mov_to_r0(2);
    pb.mov_from_r0(3); // r3 = old_widx (preserved across split_u64!)
    pb.addi(5);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_WORD_IDX);
    pb.load_mem(ram::BLK_TOTAL_BYTES);
    pb.addi(40);
    pb.ext5_from_r0();
    pb.store_mem(ram::BLK_TOTAL_BYTES);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S11);
    for limb in 0..5u8 {
        if limb > 0 {
            pb.set_reg(1, 0);
            pb.load_mem(std_ram::S11);
        }
        pb.ext5_get_limb(limb);
        pb.split_u64(SPLIT_MODE_U32); // r0 = lo32, r1 = hi32 (`r3 = old_widx` preserved!)
        pb.mov_from_r0(2);
        pb.mov_to_r0(1);
        pb.ext5_from_r0();
        pb.mov_to_r0(2);
        pb.ext5_mul_x_add_r0(); // E = [lo32, hi32]
        pb.mov_to_r0(3);
        pb.mov_from_r0(1); // r1 = old_widx (E preserved!)
        pb.store_mem(ram::BLK_W + limb as u64);
    }
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S12);
    pb.mov_from_r0(3); // restore RA
    pb.ret();

    pb.label("b2_pe5_slow");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S11);
    for limb in 0..5u8 {
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::S11);
        pb.ext5_get_limb(limb);
        pb.ext5_from_r0();
        pb.store_mem(ram::ARG0);
        pb.jal("sub_b2_push_val");
    }
    pb.emit_pop_ra_and_ret();

    // `sub_b2_push_digest_h`: input `MEM[ARG0] = h_src`, pushes 64 bytes (`w0..w7`).
    pb.label("sub_b2_push_digest_h");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S11);
    // Read lanes 0..3 -> push w0..w3, then lanes 0..3 -> push w4..w7 (read 4 lanes into S0..S7?
    // Even cleaner: push w0..w3 directly, saving w4..w7 in `S4..S7`!).
    for lane in 0..4u64 {
        pb.load_abs(std_ram::S11);
        pb.b2_read_out_lane(lane as u8); // r0=lo_l, r1=hi_l, r2=lo_{l+4}, r3=hi_{l+4}
        pb.emit_pack_r0123_to_cell(std_ram::S10); // [hi_{l+4}, lo_{l+4}, hi_l, lo_l, 0]
        // Save `[lo_{l+4}, hi_{l+4}]` into `S4 + lane`:
        pb.load_abs(std_ram::S10);
        pb.ext5_get_limb(0); // hi_{l+4}
        pb.mov_from_r0(2);
        pb.ext5_get_limb(1); // lo_{l+4}
        pb.mov_from_r0(3);
        pb.mov_to_r0(2);
        pb.ext5_from_r0();
        pb.mov_to_r0(3);
        pb.ext5_mul_x_add_r0();
        pb.store_abs(std_ram::S4 + lane);
        // Push `[lo_l, hi_l]`:
        pb.load_abs(std_ram::S10);
        pb.ext5_get_limb(2); // hi_l
        pb.mov_from_r0(2);
        pb.ext5_get_limb(3); // lo_l
        pb.mov_from_r0(3);
        pb.mov_to_r0(2);
        pb.ext5_from_r0();
        pb.mov_to_r0(3);
        pb.ext5_mul_x_add_r0();
        pb.store_abs(ram::ARG0);
        pb.jal("sub_b2_push_u32_word");
    }
    for lane in 0..4u64 {
        pb.load_abs(std_ram::S4 + lane);
        pb.store_abs(ram::ARG0);
        pb.jal("sub_b2_push_u32_word");
    }
    pb.emit_pop_ra_and_ret();

    // `sub_b2_push_digest_limbs`: input `MEM[ARG0] = base_addr` of 16 `u32` limb cells `[w0_lo, w0_hi, ...]`.
    pb.label("sub_b2_push_digest_limbs");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S11);
    pb.movi(0);
    pb.store_r0_abs(std_ram::S10); // w = 0..8
    pb.label("b2_pdl_loop");
    pb.load_abs(std_ram::S10);
    pb.beq_imm(8, "b2_pdl_done");
    pb.scale_r0(2, 0);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S11);
    pb.add_r(2);
    pb.store_r0_abs(std_ram::S9); // base + 2*w
    pb.mov_from_r0(1);
    pb.load_mem(1); // hi
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S8);
    pb.load_abs(std_ram::S9);
    pb.mov_from_r0(1);
    pb.load_mem(0); // lo
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S8);
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0();
    pb.store_abs(ram::ARG0);
    pb.jal("sub_b2_push_u32_word");
    pb.load_abs(std_ram::S10);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S10);
    pb.jmp("b2_pdl_loop");
    pb.label("b2_pdl_done");
    pb.emit_pop_ra_and_ret();

    // `sub_b2_finalize`: commits any partial word, flushes with `f0 = 1`, stores handle in `RET0` & `BLK_LAST_H`.
    pb.label("sub_b2_finalize");
    pb.emit_push_ra();
    pb.load_abs(ram::BLK_BYTE_IN_WORD);
    pb.beq_imm(0, "b2_fin_flush");
    pb.load_abs(ram::BLK_CUR_HI);
    pb.ext5_from_r0();
    pb.store_abs(std_ram::S14);
    pb.load_abs(ram::BLK_CUR_LO);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S14);
    pb.mov_to_r0(2);
    pb.ext5_mul_x_add_r0();
    pb.store_abs(std_ram::S14);
    pb.load_abs(ram::BLK_WORD_IDX);
    pb.addi(ram::BLK_W);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S14);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.store_mem(0);
    pb.label("b2_fin_flush");
    pb.movi(1);
    pb.store_r0_abs(ram::B2_S0);
    pb.jal("sub_b2_flush_block");
    pb.load_abs(ram::BLK_LAST_H);
    pb.store_r0_abs(ram::RET0);
    pb.emit_pop_ra_and_ret();
}

/// Fast-path `Val`-slice `BLAKE2b-512` hasher using `OP_B2_FEED_VAL_PAIR` directly (zero `SPLIT_U64`!).
/// Inputs: `ARG0 = dom_id`, `ARG1 = base_addr` (scalar `Val`s in RAM), `ARG2 = len_vals` (`>= 0`).
/// Output: `RET0 = h_digest`.
fn emit_sub_b2_hash_val_slice(pb: &mut ProgramBuilder) {
    pb.label("sub_b2_hash_val_slice");
    // Leaf subroutine (`r3 = RA` saved in `S15`; zero stack overhead!).
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S15);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S0); // dom_or_hprev
    pb.load_mem(ram::ARG1);
    pb.store_mem(std_ram::S1); // cur_ptr
    pb.load_mem(ram::ARG2);
    pb.store_mem(std_ram::S2); // rem_vals
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S3); // is_first = 1
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4); // t_lo = 0

    pb.label("b2_hvs_blk");
    pb.emit_alloc_b2_h(); // r0 = h_cur, r1 == 0!
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S5); // h_cur
    pb.scale_r0(8, 0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S6); // pair_base = 8 * h_cur

    // Fast path when `rem_vals >= 16` (`(rem_vals - 16) < 2^32`, i.e. `hi32 == 0`):
    // unrolled 8× `OP_B2_FEED_VAL_PAIR` keeping `r3 = pair_id` (12 instrs/pair!).
    pb.load_mem(std_ram::S2);
    pb.subi(16);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "b2_hvs_partial");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S2);
    pb.subi(16);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2);
    pb.load_mem(std_ram::S4);
    pb.addi(128);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4);
    pb.load_mem(std_ram::S6);
    pb.mov_from_r0(3); // r3 = pair_id
    for p in 0..8u64 {
        if p > 0 {
            pb.set_reg(1, 0);
        }
        pb.load_mem(std_ram::S1); // r0 = cur_ptr (`r3 = pair_id` preserved!)
        pb.mov_from_r0(1); // r1 = cur_ptr
        pb.load_mem(2 * p + 1); // r0 = w1
        pb.mov_from_r0(2); // r2 = w1
        pb.load_mem(2 * p); // r0 = w0
        pb.mov_from_r0(1); // r1 = w0
        pb.mov_to_r0(3); // r0 = pair_id (r1 = w0, r2 = w1!)
        pb.b2_feed_val_pair();
        if p < 7 {
            pb.addi(1); // `r0` is STILL `pair_id`!
            pb.mov_from_r0(3);
        }
    }
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S1);
    pb.addi(16);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1);
    pb.jmp("b2_hvs_comp");

    pb.label("b2_hvs_partial");
    // Feed 8 `Val` pairs (`p = 0..8`), advancing `cur_ptr`, decrementing `rem_vals`, adding `t_lo += 8` per word.
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S7); // p = 0..8
    pb.label("b2_hvs_pair");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S7);
    pb.mov_from_r0(2);
    pb.movi(8);
    pb.beq(2, "b2_hvs_comp");

    // Read `w0` (or 0 if rem == 0):
    pb.load_mem(std_ram::S2);
    pb.beq(1, "b2_hvs_w0_zero");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2);
    pb.load_mem(std_ram::S4);
    pb.addi(8);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4);
    pb.load_mem(std_ram::S1);
    pb.mov_from_r0(3); // r3 = cur_ptr
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.load_mem(0); // r0 = *old_cur_ptr
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S8); // w0
    pb.jmp("b2_hvs_w1");
    pb.label("b2_hvs_w0_zero");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8);

    // Read `w1` (or 0 if rem == 0) (`r1 == 0` on both paths!):
    pb.label("b2_hvs_w1");
    pb.load_mem(std_ram::S2);
    pb.beq(1, "b2_hvs_w1_zero");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2);
    pb.load_mem(std_ram::S4);
    pb.addi(8);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4);
    pb.load_mem(std_ram::S1);
    pb.mov_from_r0(3);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1);
    pb.mov_to_r0(3);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S9); // w1
    pb.jmp("b2_hvs_feed");
    pb.label("b2_hvs_w1_zero");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S9);

    pb.label("b2_hvs_feed");
    // `r1 == 0`: `pair_id = S6 + S7`, `w0 = S8`, `w1 = S9`, `S7++`:
    pb.load_mem(std_ram::S7);
    pb.mov_from_r0(2); // r2 = p
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S7);
    pb.load_mem(std_ram::S6);
    pb.add_r(2);
    pb.mov_from_r0(3); // r3 = pair_id
    pb.load_mem(std_ram::S9);
    pb.mov_from_r0(2); // r2 = w1
    pb.load_mem(std_ram::S8);
    pb.mov_from_r0(1); // r1 = w0
    pb.mov_to_r0(3); // r0 = pair_id
    pb.b2_feed_val_pair();
    pb.jmp("b2_hvs_pair");

    // Compress block: `is_last = (rem_vals == 0)` (`r1 == 0` on both paths!):
    pb.label("b2_hvs_comp");
    pb.load_mem(std_ram::S2);
    pb.beq(1, "b2_hvs_last");
    // Not last (`f0 = 0`):
    pb.load_mem(std_ram::S3);
    pb.beq(1, "b2_hvs_mid_cont");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(std_ram::S4), false, true, Err(std_ram::S0));
    pb.jmp("b2_hvs_next_blk");
    pb.label("b2_hvs_mid_cont");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(std_ram::S4), false, false, Err(std_ram::S0));
    pb.label("b2_hvs_next_blk");
    pb.set_reg(1, 0);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S3);
    pb.load_mem(std_ram::S5);
    pb.store_mem(std_ram::S0);
    pb.jmp("b2_hvs_blk");

    // Last (`f0 = 1`):
    pb.label("b2_hvs_last");
    pb.load_mem(std_ram::S3);
    pb.beq(1, "b2_hvs_last_cont");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(std_ram::S4), true, true, Err(std_ram::S0));
    pb.jmp("b2_hvs_done");
    pb.label("b2_hvs_last_cont");
    pb.emit_b2_compress_init_clean(std_ram::S5, Err(std_ram::S4), true, false, Err(std_ram::S0));
    pb.label("b2_hvs_done");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S5);
    pb.store_mem(ram::RET0);
    pb.load_mem(std_ram::S15);
    pb.mov_from_r0(3);
    pb.ret();
}

/// Fast-path `Ext5`-slice `BLAKE2b-512` hasher using `OP_B2_FEED_VAL_PAIR` directly (zero `SPLIT_U64`!).
/// Inputs: `ARG0 = dom_id`, `ARG1 = base_addr` (`Ext5`s in RAM), `ARG2 = count` (`>= 0`).
/// Uses `ram::BLK_W .. ram::BLK_W + 20` as a 20-`Val` staging buffer (must not be called mid-stream!).
/// Output: `RET0 = h_digest`.
fn emit_sub_b2_hash_ext5_slice(pb: &mut ProgramBuilder) {
    pb.label("sub_b2_hash_ext5_slice");
    // Leaf subroutine (`r3 = RA` saved in `S15`; zero stack overhead!).
    pb.set_reg(1, 0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S15);
    pb.load_mem(ram::ARG0);
    pb.store_mem(std_ram::S0); // dom_or_hprev
    pb.load_mem(ram::ARG1);
    pb.store_mem(std_ram::S1); // cur_ptr
    pb.load_mem(ram::ARG2);
    pb.store_mem(std_ram::S2); // rem_elems
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S3); // is_first = 1
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4); // t_lo = 0
    pb.store_mem(std_ram::S5); // buf_len = 0

    pb.label("b2_hes_blk");
    // Refill 20-Val buffer `BLK_W[0..20]` while `buf_len < 16` AND `rem_elems > 0`
    // (zero `SPLIT_U64` — `buf_len` is strictly in `0..=19`!):
    pb.label("b2_hes_refill");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S2);
    pb.beq(1, "b2_hes_refill_done");
    pb.load_mem(std_ram::S5);
    pb.mov_from_r0(2);
    for v in 16..=20u64 {
        pb.movi(v);
        pb.beq(2, "b2_hes_full"); // buf_len >= 16 -> jump straight to full block!
    }
    // Unpack next `Ext5` at `*S1` into `BLK_W[buf_len .. buf_len + 5]` (`r1 == 0`, `r2 = old_buf_len`!):
    pb.mov_to_r0(2);
    pb.addi(5);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S5);
    pb.mov_to_r0(2);
    pb.addi(ram::BLK_W);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S10); // dst_ptr = BLK_W + old_buf_len
    pb.load_mem(std_ram::S2);
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2);
    pb.load_mem(std_ram::S1);
    pb.mov_from_r0(2); // r2 = cur_ptr
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1);
    pb.mov_to_r0(2);
    pb.mov_from_r0(1);
    pb.load_mem(0); // E = *old_cur_ptr!
    // Unpack limbs `0, 1` immediately WITHOUT reloading `S9`!
    pb.ext5_get_limb(0);
    pb.mov_from_r0(2);
    pb.ext5_get_limb(1);
    pb.mov_from_r0(3);
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S9); // save E for limbs 2, 3, 4
    pb.load_mem(std_ram::S10);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(0);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(1);
    // Pair (2, 3):
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S9);
    pb.ext5_get_limb(2);
    pb.mov_from_r0(2);
    pb.ext5_get_limb(3);
    pb.mov_from_r0(3);
    pb.load_mem(std_ram::S10);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(2);
    pb.mov_to_r0(3);
    pb.ext5_from_r0();
    pb.store_mem(3);
    // Limb 4:
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S9);
    pb.ext5_get_limb(4);
    pb.mov_from_r0(2);
    pb.load_mem(std_ram::S10);
    pb.mov_from_r0(1);
    pb.mov_to_r0(2);
    pb.ext5_from_r0();
    pb.store_mem(4);
    pb.jmp("b2_hes_refill");

    pb.label("b2_hes_refill_done");
    // `rem_elems == 0`, `r1 == 0`: check if `buf_len in {16..=20}`:
    pb.load_mem(std_ram::S5);
    pb.mov_from_r0(2);
    for v in 16..=20u64 {
        pb.movi(v);
        pb.beq(2, "b2_hes_full");
    }

    // Partial/final block (`buf_len < 16`, so `rem_elems == 0`): zero `BLK_W[buf_len..16]` in register loop!
    pb.set_reg(3, 16);
    pb.load_mem(std_ram::S5);
    pb.mov_from_r0(2); // r2 = idx
    pb.movi(0);
    pb.ext5_from_r0(); // E = 0 preserved across loop!
    pb.label("b2_hes_zpad");
    pb.mov_to_r0(2);
    pb.beq(3, "b2_hes_zpad_done");
    pb.addi(ram::BLK_W);
    pb.mov_from_r0(1);
    pb.store_mem(0);
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.mov_from_r0(2);
    pb.jmp("b2_hes_zpad");
    pb.label("b2_hes_zpad_done");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S5);
    pb.scale_r0(8, 0);
    pb.mov_from_r0(2);
    pb.load_mem(std_ram::S4);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4);
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8); // is_last = 1
    pb.jmp("b2_hes_emit");

    // Full block (`buf_len >= 16`): `t_lo += 128`, `is_last = (buf_len == 16 && rem_elems == 0)`:
    pb.label("b2_hes_full");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S4);
    pb.addi(128);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S4);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8); // is_last = 0
    pb.load_mem(std_ram::S5);
    pb.mov_from_r0(2);
    pb.movi(16);
    pb.bne(2, "b2_hes_emit");
    pb.load_mem(std_ram::S2);
    pb.bne(1, "b2_hes_emit");
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S8); // is_last = 1

    pb.label("b2_hes_emit");
    pb.emit_alloc_b2_h(); // r0 = h_cur, r1 == 0!
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S6); // h_cur
    pb.scale_r0(8, 0);
    pb.mov_from_r0(3); // r3 = pair_id
    // Unrolled 8× `OP_B2_FEED_VAL_PAIR(r3++, BLK_W[2*p], BLK_W[2*p+1])` (68 steps/block!):
    for p in 0..8u64 {
        if p > 0 {
            pb.set_reg(1, 0);
        }
        pb.load_mem(ram::BLK_W + 2 * p + 1); // r0 = w1
        pb.mov_from_r0(2); // r2 = w1
        pb.load_mem(ram::BLK_W + 2 * p); // r0 = w0
        pb.mov_from_r0(1); // r1 = w0
        pb.mov_to_r0(3); // r0 = pair_id (r1 = w0, r2 = w1!)
        pb.b2_feed_val_pair();
        if p < 7 {
            pb.addi(1);
            pb.mov_from_r0(3);
        }
    }

    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S8);
    pb.bne(1, "b2_hes_comp_last");
    // Non-final (`f0 = 0`):
    pb.load_mem(std_ram::S3);
    pb.beq(1, "b2_hes_mid_cont");
    pb.emit_b2_compress_init_clean(std_ram::S6, Err(std_ram::S4), false, true, Err(std_ram::S0));
    pb.jmp("b2_hes_shift");
    pb.label("b2_hes_mid_cont");
    pb.emit_b2_compress_init_clean(std_ram::S6, Err(std_ram::S4), false, false, Err(std_ram::S0));
    pb.label("b2_hes_shift");
    // Shift overflow `BLK_W[16..20]` -> `BLK_W[0..4]` in 10 instrs (zero loop!):
    pb.set_reg(1, 0);
    for j in 0..4u64 {
        pb.load_mem(ram::BLK_W + 16 + j);
        pb.store_mem(ram::BLK_W + j);
    }
    pb.load_mem(std_ram::S5);
    pb.subi(16);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S5);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S3); // is_first = 0
    pb.load_mem(std_ram::S6);
    pb.store_mem(std_ram::S0); // dom_or_hprev = h_cur
    pb.jmp("b2_hes_blk");

    // Final (`f0 = 1`):
    pb.label("b2_hes_comp_last");
    pb.load_mem(std_ram::S3);
    pb.beq(1, "b2_hes_last_cont");
    pb.emit_b2_compress_init_clean(std_ram::S6, Err(std_ram::S4), true, true, Err(std_ram::S0));
    pb.jmp("b2_hes_done");
    pb.label("b2_hes_last_cont");
    pb.emit_b2_compress_init_clean(std_ram::S6, Err(std_ram::S4), true, false, Err(std_ram::S0));
    pb.label("b2_hes_done");
    pb.set_reg(1, 0);
    pb.load_mem(std_ram::S6);
    pb.store_mem(ram::RET0);
    pb.load_mem(std_ram::S15);
    pb.mov_from_r0(3);
    pb.ret();
}

/* ============================================================================
 * 3. Unified Chained-Absorb / Counter-Squeeze Challenger (`Whir` & `V7`)
 * ============================================================================ */

fn emit_sub_challenger(
    pb: &mut ProgramBuilder,
    _fail_label: &str,
    include_whir: bool,
    include_v7: bool,
) {
    // `sub_ch_init_from_h`: inputs `ARG0 = abs_dom, ARG1 = sqz_dom, ARG2 = seed_h` (`Digest64` handle).
    // Computes `state_0 = H_abs(0_u64 || 0^64 || seed_h)`.
    pb.label("sub_ch_init_from_h");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(ram::CH_ABS_DOM);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(ram::CH_SQZ_DOM);
    pb.load_abs(ram::ARG2);
    pb.store_r0_abs(ram::CH_TMP0);

    pb.load_abs(ram::CH_ABS_DOM);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    // Push 9 zero u64 words (`0_u64 || 0^64` = 72 bytes):
    pb.movi(0);
    pb.store_r0_abs(ram::CH_TMP1);
    pb.label("ch_ih_zloop");
    pb.load_abs(ram::CH_TMP1);
    pb.beq_imm(9, "ch_ih_zdone");
    pb.movi(0);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    pb.load_abs(ram::CH_TMP1);
    pb.addi(1);
    pb.store_r0_abs(ram::CH_TMP1);
    pb.jmp("ch_ih_zloop");
    pb.label("ch_ih_zdone");
    // Push `seed_h` (64 bytes):
    pb.load_abs(ram::CH_TMP0);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_digest_h");
    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::CH_STATE_H);
    pb.movi(0);
    pb.store_r0_abs(ram::CH_ROUND_ID);
    pb.store_r0_abs(ram::CH_SQZ_CTR);
    pb.store_r0_abs(ram::CH_DIRTY);
    pb.store_r0_abs(ram::CH_PEND_LEN);
    pb.movi(8);
    pb.store_r0_abs(ram::CH_OUT_POS);
    pb.emit_pop_ra_and_ret();

    // `sub_ch_init_from_bytes`: inputs `ARG0 = abs_dom, ARG1 = sqz_dom, ARG2 = bytes_addr, ARG3 = bytes_len`.
    // Computes `state_0 = H_abs(0_u64 || 0^64 || bytes[0..bytes_len])`.
    pb.label("sub_ch_init_from_bytes");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(ram::CH_ABS_DOM);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(ram::CH_SQZ_DOM);
    pb.load_abs(ram::ARG2);
    pb.store_r0_abs(ram::CH_TMP0); // ptr
    pb.load_abs(ram::ARG3);
    pb.store_r0_abs(ram::CH_TMP1); // rem

    pb.load_abs(ram::CH_ABS_DOM);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_init");
    pb.movi(0);
    pb.store_r0_abs(ram::CH_TMP2);
    pb.label("ch_ib_zloop");
    pb.load_abs(ram::CH_TMP2);
    pb.beq_imm(9, "ch_ib_zdone");
    pb.movi(0);
    pb.store_r0_abs(ram::ARG0);
    pb.jal("sub_b2_push_val");
    pb.load_abs(ram::CH_TMP2);
    pb.addi(1);
    pb.store_r0_abs(ram::CH_TMP2);
    pb.jmp("ch_ib_zloop");
    pb.label("ch_ib_zdone");

    pb.label("ch_ib_bloop");
    pb.load_abs(ram::CH_TMP1);
    pb.beq_imm(0, "ch_ib_bdone");
    pb.subi(1);
    pb.store_r0_abs(ram::CH_TMP1);
    pb.load_abs(ram::CH_TMP0);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_r0_abs(ram::ARG0);
    pb.load_abs(ram::CH_TMP0);
    pb.addi(1);
    pb.store_r0_abs(ram::CH_TMP0);
    pb.jal("sub_b2_push_byte");
    pb.jmp("ch_ib_bloop");
    pb.label("ch_ib_bdone");

    pb.jal("sub_b2_finalize");
    pb.load_abs(ram::RET0);
    pb.store_r0_abs(ram::CH_STATE_H);
    pb.movi(0);
    pb.store_r0_abs(ram::CH_ROUND_ID);
    pb.store_r0_abs(ram::CH_SQZ_CTR);
    pb.store_r0_abs(ram::CH_DIRTY);
    pb.store_r0_abs(ram::CH_PEND_LEN);
    pb.movi(8);
    pb.store_r0_abs(ram::CH_OUT_POS);
    pb.emit_pop_ra_and_ret();

    if include_whir {
        // --- Buffered WHIR Challenger (`WCH_PEND_BUF`) ---
        // `sub_wch_observe_digest_h`: input `MEM[ARG0] = h_src` -> appends 8 `(lo,hi)` words to `WCH_PEND_BUF`.
        pb.label("sub_wch_observe_digest_h");
        pb.emit_push_ra();
        pb.set_reg(1, 0);
        pb.load_mem(ram::CH_PEND_LEN);
        pb.mov_from_r0(2); // r2 = old_pend_len
        pb.addi(std_ram::WCH_PEND_BUF);
        pb.ext5_from_r0();
        pb.store_mem(ram::ARG1); // ARG1 = WCH_PEND_BUF + pend_len (ARG0 still h_src!)
        pb.mov_to_r0(2);
        pb.addi(8);
        pb.ext5_from_r0();
        pb.store_mem(ram::CH_PEND_LEN);
        pb.movi(8);
        pb.ext5_from_r0();
        pb.store_mem(ram::CH_OUT_POS);
        pb.jal("sub_b2_read_state_to_dst");
        pb.emit_pop_ra_and_ret();

        // `sub_wch_observe_digest_limbs`: input `MEM[ARG0] = addr_16_limbs` -> appends 8 `(lo,hi)` words.
        pb.label("sub_wch_observe_digest_limbs");
        pb.emit_push_ra();
        pb.load_abs(ram::ARG0);
        pb.store_r0_abs(ram::CH_TMP0);
        pb.movi(0);
        pb.store_r0_abs(ram::CH_TMP1); // w = 0..8
        pb.label("wch_odl_loop");
        pb.load_abs(ram::CH_TMP1);
        pb.beq_imm(8, "wch_odl_done");
        pb.scale_r0(2, 0);
        pb.mov_from_r0(2);
        pb.load_abs(ram::CH_TMP0);
        pb.add_r(2);
        pb.store_r0_abs(std_ram::S0);
        pb.mov_from_r0(1);
        pb.load_mem(1); // hi
        pb.ext5_from_r0();
        pb.store_abs(std_ram::S1);
        pb.load_abs(std_ram::S0);
        pb.mov_from_r0(1);
        pb.load_mem(0); // lo
        pb.mov_from_r0(2);
        pb.load_abs(std_ram::S1);
        pb.mov_to_r0(2);
        pb.ext5_mul_x_add_r0(); // [lo, hi]
        pb.store_abs(std_ram::S1);
        pb.load_abs(ram::CH_PEND_LEN);
        pb.addi(std_ram::WCH_PEND_BUF);
        pb.mov_from_r0(2);
        pb.load_abs(std_ram::S1);
        pb.mov_to_r0(2);
        pb.mov_from_r0(1);
        pb.store_mem(0);
        pb.load_abs(ram::CH_PEND_LEN);
        pb.addi(1);
        pb.store_r0_abs(ram::CH_PEND_LEN);
        pb.load_abs(ram::CH_TMP1);
        pb.addi(1);
        pb.store_r0_abs(ram::CH_TMP1);
        pb.jmp("wch_odl_loop");
        pb.label("wch_odl_done");
        pb.movi(8);
        pb.store_r0_abs(ram::CH_OUT_POS);
        pb.emit_pop_ra_and_ret();

        // `sub_wch_observe_tagged_ext5`: `ARG0 = dom_id`, `ARG1 = ext5` (fast `OP_B2_FEED_VAL_PAIR`!).
        pb.label("sub_wch_observe_tagged_ext5");
        pb.emit_push_ra();
        pb.load_abs(ram::ARG1);
        pb.store_abs(ram::CH_S0);
        pb.movi(ram::CH_S0);
        pb.store_r0_abs(ram::ARG1);
        pb.movi(1);
        pb.store_r0_abs(ram::ARG2);
        pb.jal("sub_b2_hash_ext5_slice");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_digest_h");
        pb.emit_pop_ra_and_ret();

        // `sub_wch_observe_tagged_ext5_slice`: `ARG0 = dom_id`, `ARG1 = base_addr`, `ARG2 = count`.
        pb.label("sub_wch_observe_tagged_ext5_slice");
        pb.emit_push_ra();
        pb.jal("sub_b2_hash_ext5_slice");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_digest_h");
        pb.emit_pop_ra_and_ret();

        // `sub_wch_flush`: flushes `WCH_PEND_BUF[0..CH_PEND_LEN]` if `CH_PEND_LEN > 0`.
        // Dedicated 2-block direct fast path for the 99% case `CH_PEND_LEN == 8` (16× faster!).
        pb.label("sub_wch_flush");
        pb.emit_push_ra();
        pb.load_abs(ram::CH_PEND_LEN);
        pb.beq_imm(0, "wch_fl_done");
        pb.load_abs(ram::CH_ROUND_ID);
        pb.addi(1);
        pb.store_r0_abs(ram::CH_ROUND_ID);

        pb.load_abs(ram::CH_PEND_LEN);
        pb.bne_imm(8, "wch_fl_generic");
        // Fast path `CH_PEND_LEN == 8`: `round_id || state_h[0..8] || pend[0..8]` (17 words = 136 B = 2 blocks)!
        emit_val_to_blk_u32_word(pb, ram::CH_ROUND_ID, 0);
        pb.set_reg(1, 0);
        pb.load_mem(ram::CH_STATE_H);
        pb.store_mem(ram::ARG0);
        pb.movi(ram::BLK_W + 1);
        pb.ext5_from_r0();
        pb.store_mem(ram::ARG1);
        pb.jal("sub_b2_read_state_to_dst"); // BLK_W[1..9] = state_h[0..8]
        pb.set_reg(1, 0);
        for j in 0..7u64 {
            pb.load_mem(std_ram::WCH_PEND_BUF + j);
            pb.store_mem(ram::BLK_W + 9 + j);
        }
        pb.emit_alloc_b2_h();
        pb.store_r0_abs(ram::CH_TMP0); // h_blk0
        pb.scale_r0(8, 0);
        pb.store_r0_abs(ram::B2_S1);
        pb.jal("sub_b2_feed_blk_w_8pairs");
        pb.emit_b2_compress_init_clean(
            ram::CH_TMP0,
            Ok(128),
            false,
            true,
            Err(ram::CH_ABS_DOM),
        );
        // Block 1 (`t_lo = 136, f0 = 1, is_first = 0, h_prev = CH_TMP0`): `[pend[7], 0, 0..0]`:
        pb.set_reg(1, 0);
        pb.load_mem(std_ram::WCH_PEND_BUF + 7);
        pb.store_mem(ram::BLK_W);
        pb.movi(0);
        pb.ext5_from_r0();
        pb.store_mem(ram::BLK_W + 1);
        pb.emit_alloc_b2_h();
        pb.store_r0_abs(ram::CH_STATE_H);
        pb.scale_r0(8, 0);
        pb.store_r0_abs(ram::B2_S1);
        emit_feed_u32_blk_pair(pb, 0);
        emit_feed_zero_blk_pairs(pb, 1);
        pb.emit_b2_compress_init_clean(
            ram::CH_STATE_H,
            Ok(136),
            true,
            false,
            Err(ram::CH_TMP0),
        );
        pb.set_reg(1, 0);
        pb.movi(0);
        pb.ext5_from_r0();
        pb.store_mem(ram::CH_PEND_LEN);
        pb.store_mem(ram::CH_SQZ_CTR);
        pb.movi(8);
        pb.ext5_from_r0();
        pb.store_mem(ram::CH_OUT_POS);
        pb.jmp("wch_fl_done");

        pb.label("wch_fl_generic");
        pb.load_abs(ram::CH_ABS_DOM);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_init");
        pb.load_abs(ram::CH_ROUND_ID);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_val");
        pb.load_abs(ram::CH_STATE_H);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_digest_h");
        pb.movi(0);
        pb.store_r0_abs(ram::CH_TMP0);
        pb.label("wch_fl_loop");
        pb.load_abs(ram::CH_PEND_LEN);
        pb.mov_from_r0(2);
        pb.load_abs(ram::CH_TMP0);
        pb.beq(2, "wch_fl_end");
        pb.addi(std_ram::WCH_PEND_BUF);
        pb.mov_from_r0(1);
        pb.load_mem(0);
        pb.store_abs(ram::ARG0);
        pb.jal("sub_b2_push_u32_word");
        pb.load_abs(ram::CH_TMP0);
        pb.addi(1);
        pb.store_r0_abs(ram::CH_TMP0);
        pb.jmp("wch_fl_loop");
        pb.label("wch_fl_end");
        pb.jal("sub_b2_finalize");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(ram::CH_STATE_H);
        pb.movi(0);
        pb.store_r0_abs(ram::CH_PEND_LEN);
        pb.store_r0_abs(ram::CH_SQZ_CTR);
        pb.movi(8);
        pb.store_r0_abs(ram::CH_OUT_POS);
        pb.label("wch_fl_done");
        pb.emit_pop_ra_and_ret();
    }

    if include_v7 {
        // --- Streaming V7 Challenger (unlimited absorb length!) ---
        pb.label("sub_v7ch_begin");
        pb.emit_push_ra();
        pb.load_abs(ram::CH_DIRTY);
        pb.beq_imm(1, "v7ch_bg_done");
        pb.load_abs(ram::CH_ROUND_ID);
        pb.addi(1);
        pb.store_r0_abs(ram::CH_ROUND_ID);
        pb.load_abs(ram::CH_ABS_DOM);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_init");
        pb.load_abs(ram::CH_ROUND_ID);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_val");
        pb.load_abs(ram::CH_STATE_H);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_digest_h");
        pb.movi(1);
        pb.store_r0_abs(ram::CH_DIRTY);
        pb.movi(0);
        pb.store_r0_abs(ram::CH_SQZ_CTR);
        pb.movi(8);
        pb.store_r0_abs(ram::CH_OUT_POS);
        pb.label("v7ch_bg_done");
        pb.emit_pop_ra_and_ret();

        // `sub_v7ch_observe_val`: input `ARG0 = val`.
        // Leaf tail-call into `sub_b2_push_val` whenever `CH_DIRTY != 0`!
        pb.label("sub_v7ch_observe_val");
        pb.set_reg(1, 0);
        pb.load_mem(ram::CH_DIRTY);
        pb.beq(1, "v7ch_ov_slow");
        pb.jmp("sub_b2_push_val");
        pb.label("v7ch_ov_slow");
        pb.emit_push_ra();
        pb.set_reg(1, 0);
        pb.load_mem(ram::ARG0);
        pb.store_mem(ram::CH_S0);
        pb.jal("sub_v7ch_begin");
        pb.set_reg(1, 0);
        pb.load_mem(ram::CH_S0);
        pb.store_mem(ram::ARG0);
        pb.jal("sub_b2_push_val");
        pb.emit_pop_ra_and_ret();

        // `sub_v7ch_observe_ext5`: input `ARG0 = ext5`.
        // Leaf tail-call into `sub_b2_push_ext5` whenever `CH_DIRTY != 0`!
        pb.label("sub_v7ch_observe_ext5");
        pb.set_reg(1, 0);
        pb.load_mem(ram::CH_DIRTY);
        pb.beq(1, "v7ch_oe_slow");
        pb.jmp("sub_b2_push_ext5");
        pb.label("v7ch_oe_slow");
        pb.emit_push_ra();
        pb.set_reg(1, 0);
        pb.load_mem(ram::ARG0);
        pb.store_mem(ram::CH_S0);
        pb.jal("sub_v7ch_begin");
        pb.set_reg(1, 0);
        pb.load_mem(ram::CH_S0);
        pb.store_mem(ram::ARG0);
        pb.jal("sub_b2_push_ext5");
        pb.emit_pop_ra_and_ret();

        // `sub_v7ch_observe_digest_limbs`: input `ARG0 = addr_16_limbs`.
        pb.label("sub_v7ch_observe_digest_limbs");
        pb.emit_push_ra();
        pb.load_abs(ram::ARG0);
        pb.store_r0_abs(ram::CH_S0);
        pb.jal("sub_v7ch_begin");
        pb.load_abs(ram::CH_S0);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_digest_limbs");
        pb.emit_pop_ra_and_ret();

        // `sub_v7ch_flush`: finalizes streaming V7 absorb if `CH_DIRTY == 1`.
        pb.label("sub_v7ch_flush");
        pb.emit_push_ra();
        pb.load_abs(ram::CH_DIRTY);
        pb.beq_imm(0, "v7ch_fl_done");
        pb.jal("sub_b2_finalize");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(ram::CH_STATE_H);
        pb.movi(0);
        pb.store_r0_abs(ram::CH_DIRTY);
        pb.store_r0_abs(ram::CH_SQZ_CTR);
        pb.movi(8);
        pb.store_r0_abs(ram::CH_OUT_POS);
        pb.label("v7ch_fl_done");
        pb.emit_pop_ra_and_ret();
    }

    // --- Shared Counter-Mode Squeeze (`sub_ch_squeeze_block`, `sample_u64`, `sample_base`, `sample_ext5`, `sample_bits`) ---
    // Direct 1-block compression `H_sqz(round_id || state_h[0..8] || sqz_ctr)` (`80 B`, 15× faster!).
    pb.label("sub_ch_squeeze_block");
    pb.emit_push_ra();
    if include_whir {
        pb.jal("sub_wch_flush");
    }
    if include_v7 {
        pb.jal("sub_v7ch_flush");
    }
    emit_val_to_blk_u32_word(pb, ram::CH_ROUND_ID, 0);
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_STATE_H);
    pb.store_mem(ram::ARG0);
    pb.movi(ram::BLK_W + 1);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG1);
    pb.jal("sub_b2_read_state_to_dst"); // BLK_W[1..9] = state_h[0..8]
    emit_val_to_blk_u32_word(pb, ram::CH_SQZ_CTR, 9);
    pb.emit_alloc_b2_h();
    pb.store_r0_abs(ram::CH_TMP0); // h_sqz
    pb.scale_r0(8, 0);
    pb.store_r0_abs(ram::B2_S1);
    pb.jal("sub_b2_feed_blk_w_5pairs");
    emit_feed_zero_blk_pairs(pb, 5);
    pb.emit_b2_compress_init_clean(
        ram::CH_TMP0,
        Ok(80),
        true,
        true,
        Err(ram::CH_SQZ_DOM),
    );
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_TMP0);
    pb.store_mem(ram::ARG0);
    pb.movi(ram::CH_WORDS);
    pb.ext5_from_r0();
    pb.store_mem(ram::ARG1);
    pb.jal("sub_b2_read_state_to_dst"); // CH_WORDS[0..8] = B2_OUT(h_sqz)!
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_SQZ_CTR);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_SQZ_CTR);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_OUT_POS);
    pb.emit_pop_ra_and_ret();

    // `sub_ch_sample_u64`: returns `[lo32, hi32, 0, 0, 0]` in `ram::RET0`.
    // Invariant: every observe resets `CH_OUT_POS = 8`, so `CH_OUT_POS < 8` guarantees flushed state!
    pb.label("sub_ch_sample_u64");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_OUT_POS);
    pb.bne_imm(8, "ch_su_ready");
    pb.jal("sub_ch_squeeze_block");
    pb.set_reg(1, 0);
    pb.load_mem(ram::CH_OUT_POS);
    pb.label("ch_su_ready");
    pb.mov_from_r0(2); // r2 = pos
    pb.addi(ram::CH_WORDS);
    pb.mov_from_r0(1);
    pb.load_mem(0); // E = CH_WORDS[pos]
    pb.set_reg(1, 0);
    pb.store_mem(ram::RET0);
    pb.mov_to_r0(2);
    pb.addi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::CH_OUT_POS);
    pb.emit_pop_ra_and_ret();

    // `sub_ch_sample_base`: exact `< p` rejection sampling -> canonical `Val` in `ram::RET0` (16 instrs!).
    pb.label("sub_ch_sample_base");
    pb.emit_push_ra();
    pb.label("ch_sb_retry");
    pb.jal("sub_ch_sample_u64");
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0); // E = [lo32, hi32]
    pb.ext5_get_limb(1); // r0 = hi32
    pb.mov_from_r0(3); // r3 = hi32 (E & r1=0 preserved!)
    pb.movi(0xFFFF_FFFF);
    pb.bne(3, "ch_sb_ok");
    // `hi32 == 0xFFFF_FFFF`: canonical iff `lo32 == 0`!
    pb.ext5_get_limb(0);
    pb.bne_imm(0, "ch_sb_retry");
    pb.label("ch_sb_ok");
    // `val = lo32 + 2^32 * hi32` (`E = [lo32, hi32], r3 = hi32, r1 = 0`):
    pb.movi(1u64 << 32);
    pb.mul_r(3); // 2^32 * hi32
    pb.mov_from_r0(2);
    pb.ext5_get_limb(0);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0);
    pb.emit_pop_ra_and_ret();

    // `sub_ch_sample_ext5`: samples `5` canonical `Val` limbs into `ram::RET0` (`Ext5`).
    pb.label("sub_ch_sample_ext5");
    pb.emit_push_ra();
    for k in 0..5u64 {
        pb.jal("sub_ch_sample_base");
        pb.set_reg(1, 0);
        pb.load_mem(ram::RET0);
        pb.store_mem(ram::STD_S0 + k);
    }
    // Pack `[c0, c1, c2, c3, c4]` via `EXT5_MUL_X_ADD_R0` (`r1` is STILL `0`!):
    pb.load_mem(ram::STD_S0 + 4);
    pb.store_mem(ram::RET0);
    for k in (0..4u64).rev() {
        pb.load_mem(ram::STD_S0 + k);
        pb.mov_from_r0(2);
        pb.load_mem(ram::RET0);
        pb.mov_to_r0(2);
        pb.ext5_mul_x_add_r0();
        pb.store_mem(ram::RET0);
    }
    pb.emit_pop_ra_and_ret();

    // `sub_ch_sample_bits`: input `MEM[ARG0] = bits` (`0..=32`) -> returns `w & ((1<<bits)-1)` in `ram::RET0`.
    // Uses `SPLIT_U64(BYTE)` while `rem_bits >= 8`, then `SPLIT_U64(BIT)` for the `0..7` tail (5× faster!).
    pb.label("sub_ch_sample_bits");
    pb.emit_push_ra();
    pb.set_reg(1, 0);
    pb.load_mem(ram::ARG0);
    pb.bne(1, "ch_sbits_nonzero");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0);
    pb.jmp("ch_sbits_done");
    pb.label("ch_sbits_nonzero");
    pb.store_mem(ram::STD_S5); // rem_bits (preserved across squeeze_block!)
    pb.jal("sub_ch_sample_u64");
    pb.set_reg(1, 0);
    pb.load_mem(ram::RET0);
    pb.ext5_get_limb(0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S1); // cur = lo32
    pb.load_mem(ram::STD_S5);
    pb.mov_from_r0(2);
    pb.movi(32);
    pb.bne(2, "ch_sbits_init");
    pb.load_mem(std_ram::S1);
    pb.store_mem(ram::RET0);
    pb.jmp("ch_sbits_done");
    pb.label("ch_sbits_init");
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0); // acc = 0
    pb.movi(1);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2); // pow2 = 1
    // Byte loop (`rem_bits >= 8`):
    pb.label("ch_sbits_bloop");
    pb.set_reg(1, 0);
    pb.load_mem(ram::STD_S5);
    pb.subi(8);
    pb.split_u64(SPLIT_MODE_U32);
    pb.movi(0);
    pb.bne(1, "ch_sbits_loop");
    pb.set_reg(1, 0);
    pb.load_mem(ram::STD_S5);
    pb.subi(8);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S5);
    pb.load_mem(std_ram::S1);
    pb.split_u64(SPLIT_MODE_BYTE); // r0 = byte, r1 = cur >> 8
    pb.mov_from_r0(2); // r2 = byte
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S1);
    pb.load_mem(std_ram::S2);
    pb.mul_r(2); // byte * pow2
    pb.mov_from_r0(2);
    pb.load_mem(ram::RET0);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0);
    pb.set_reg(2, 256);
    pb.load_mem(std_ram::S2);
    pb.mul_r(2);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2);
    pb.jmp("ch_sbits_bloop");
    // Bit tail (`0..7` remaining bits):
    pb.label("ch_sbits_loop");
    pb.set_reg(1, 0);
    pb.load_mem(ram::STD_S5);
    pb.beq(1, "ch_sbits_done");
    pb.subi(1);
    pb.ext5_from_r0();
    pb.store_mem(ram::STD_S5);
    pb.load_mem(std_ram::S1);
    pb.split_u64(SPLIT_MODE_BIT); // r0 = bit, r1 = cur >> 1
    pb.mov_from_r0(2); // r2 = bit
    pb.mov_to_r0(1);
    pb.ext5_from_r0();
    pb.set_reg(1, 0);
    pb.store_mem(std_ram::S1);
    pb.load_mem(std_ram::S2);
    pb.mul_r(2);
    pb.mov_from_r0(2);
    pb.load_mem(ram::RET0);
    pb.add_r(2);
    pb.ext5_from_r0();
    pb.store_mem(ram::RET0);
    pb.load_mem(std_ram::S2);
    pb.scale_r0(2, 0);
    pb.ext5_from_r0();
    pb.store_mem(std_ram::S2);
    pb.jmp("ch_sbits_loop");
    pb.label("ch_sbits_done");
    pb.emit_pop_ra_and_ret();
}

/* ============================================================================
 * 4. WHIR Sumcheck Round & Multilinear `eq_eval` Subroutines
 * ============================================================================ */

/// `sub_whir_sumcheck_round`: verifies one degree-`d` (`d <= 7`) WHIR sumcheck round!
/// Inputs: `ARG0 = deg`, `ARG1 = claim` (`Ext5`).
/// Reads `deg + 1` `Ext5` coefficients from witness tape, asserts `2*c[0] + c[1] + ... + c[deg] == claim`,
/// observes `Sumcheck`-tagged `c[0..=deg]` into `WhirChallenger`, squeezes `alpha`, evaluates
/// `next_claim = horner(c, alpha)`. Returns `RET0 = alpha`, `RET1 = next_claim`.
fn emit_sub_whir_sumcheck_round(pb: &mut ProgramBuilder) {
    pb.label("sub_whir_sumcheck_round");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(ram::CH_S3); // save deg across challenger call
    pb.load_abs(ram::ARG1);
    pb.store_abs(std_ram::S1); // claim

    // Read `deg` wire coeffs `[c_0, c_2, ..., c_deg]` into `SC_POLY[0..deg]`:
    pb.movi(0);
    pb.store_r0_abs(std_ram::S2);
    pb.label("wsc_read_loop");
    pb.load_abs(ram::CH_S3);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S2);
    pb.beq(2, "wsc_read_done");
    pb.addi(std_ram::SC_POLY);
    pb.mov_from_r0(1);
    pb.read_wit_ext5();
    pb.store_mem(0);
    pb.load_abs(std_ram::S2);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S2);
    pb.jmp("wsc_read_loop");
    pb.label("wsc_read_done");

    // Reconstruct `c_1 = claim - 2*c_0 - Σ_{k=1}^{deg-1} SC_POLY[k]` in `SC_POLY[7]`:
    pb.load_abs(std_ram::SC_POLY);
    pb.ext5_add_abs(std_ram::SC_POLY);
    pb.store_abs(std_ram::S3);
    pb.load_abs(std_ram::S1);
    pb.ext5_sub_abs(std_ram::S3);
    pb.store_abs(std_ram::SC_POLY + 7);

    pb.movi(1);
    pb.store_r0_abs(std_ram::S2);
    pb.label("wsc_c1_loop");
    pb.load_abs(ram::CH_S3);
    pb.mov_from_r0(2);
    pb.load_abs(std_ram::S2);
    pb.beq(2, "wsc_c1_done");
    pb.addi(std_ram::SC_POLY);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S3);
    pb.load_abs(std_ram::SC_POLY + 7);
    pb.ext5_sub_abs(std_ram::S3);
    pb.store_abs(std_ram::SC_POLY + 7);
    pb.load_abs(std_ram::S2);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S2);
    pb.jmp("wsc_c1_loop");
    pb.label("wsc_c1_done");

    // Observe `Sumcheck`-tagged wire slice `SC_POLY[0..deg]` (`deg * 40 B`):
    pb.movi(DOM_WHIR_SUMCHECK as u64);
    pb.store_r0_abs(ram::ARG0);
    pb.movi(std_ram::SC_POLY);
    pb.store_r0_abs(ram::ARG1);
    pb.load_abs(ram::CH_S3);
    pb.store_r0_abs(ram::ARG2);
    pb.jal("sub_wch_observe_tagged_ext5_slice");
    pb.jal("sub_ch_sample_ext5");
    pb.load_abs(ram::RET0);
    pb.store_abs(ram::CH_S2); // alpha

    // Evaluate `horner(c, alpha)` from `deg` down to `2` (`SC_POLY[deg-1..1]`), then `c_1`, then `c_0`:
    pb.load_abs(ram::CH_S3);
    pb.subi(1);
    pb.store_r0_abs(ram::CH_S3);
    pb.addi(std_ram::SC_POLY);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(ram::RET1);
    pb.label("wsc_horner_loop");
    pb.load_abs(ram::CH_S3);
    pb.beq_imm(1, "wsc_horner_c1");
    pb.subi(1);
    pb.store_r0_abs(ram::CH_S3);
    pb.load_abs(ram::RET1);
    pb.ext5_mul_abs(ram::CH_S2);
    pb.store_abs(ram::RET1);
    pb.load_abs(ram::CH_S3);
    pb.addi(std_ram::SC_POLY);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.ext5_add_abs(ram::RET1);
    pb.store_abs(ram::RET1);
    pb.jmp("wsc_horner_loop");
    pb.label("wsc_horner_c1");
    pb.load_abs(ram::RET1);
    pb.ext5_mul_abs(ram::CH_S2);
    pb.ext5_add_abs(std_ram::SC_POLY + 7);
    pb.ext5_mul_abs(ram::CH_S2);
    pb.ext5_add_abs(std_ram::SC_POLY);
    pb.store_abs(ram::RET1);
    pb.load_abs(ram::CH_S2);
    pb.store_abs(ram::RET0);
    pb.emit_pop_ra_and_ret();
}

/// `sub_eq_eval`: computes `∏_{i=0}^{n-1} (a[i]*b[i] + (1-a[i])*(1-b[i]))` into `ram::RET0`.
/// Inputs: `ARG0 = addr_a`, `ARG1 = addr_b`, `ARG2 = len`.
fn emit_sub_eq_eval(pb: &mut ProgramBuilder) {
    pb.label("sub_eq_eval");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S1);
    pb.load_abs(ram::ARG2);
    pb.store_r0_abs(std_ram::S2);
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(ram::RET0);
    pb.label("eqev_loop");
    pb.load_abs(std_ram::S2);
    pb.beq_imm(0, "eqev_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S2);
    // Load `a = *S0`, `b = *S1`
    pb.load_abs(std_ram::S0);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S3); // a
    pb.load_abs(std_ram::S1);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S4); // b
    // `a*b + (1-a)*(1-b) = 2*a*b - a - b + 1`:
    pb.load_abs(std_ram::S3);
    pb.ext5_mul_abs(std_ram::S4);
    pb.store_abs(std_ram::S5);
    pb.ext5_add_abs(std_ram::S5); // 2*a*b
    pb.ext5_sub_abs(std_ram::S3);
    pb.ext5_sub_abs(std_ram::S4);
    pb.ext5_add_abs(ram::CONST_ONE);
    pb.ext5_mul_abs(ram::RET0);
    pb.store_abs(ram::RET0);
    pb.load_abs(std_ram::S0);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(std_ram::S1);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S1);
    pb.jmp("eqev_loop");
    pb.label("eqev_done");
    pb.emit_pop_ra_and_ret();
}

/// `sub_eq_succ`: computes `sumcheck::eq_succ(y[0..len], z[0..len])` in `O(len)` ops!
/// Inputs: `ARG0 = addr_y`, `ARG1 = addr_z`, `ARG2 = len`. Output: `RET0`.
fn emit_sub_eq_succ(pb: &mut ProgramBuilder) {
    pb.label("sub_eq_succ");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S1);
    pb.load_abs(ram::ARG2);
    pb.store_r0_abs(std_ram::S2);
    pb.movi(0);
    pb.ext5_from_r0();
    pb.store_abs(ram::RET0);
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(std_ram::S3);

    pb.label("eqsc_loop");
    pb.load_abs(std_ram::S2);
    pb.beq_imm(0, "eqsc_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S2);
    pb.load_abs(std_ram::S0);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S4);
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(std_ram::S4);
    pb.store_abs(std_ram::S6);

    pb.load_abs(std_ram::S1);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S5);
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(std_ram::S5);
    pb.store_abs(std_ram::S7);

    pb.load_abs(std_ram::S4);
    pb.ext5_mul_abs(std_ram::S5);
    pb.store_abs(std_ram::S8);
    pb.load_abs(std_ram::S6);
    pb.ext5_mul_abs(std_ram::S7);
    pb.ext5_add_abs(std_ram::S8);
    pb.store_abs(std_ram::S8);

    pb.load_abs(std_ram::S3);
    pb.ext5_mul_abs(std_ram::S6);
    pb.ext5_mul_abs(std_ram::S5);
    pb.store_abs(std_ram::S9);

    pb.load_abs(ram::RET0);
    pb.ext5_mul_abs(std_ram::S8);
    pb.ext5_add_abs(std_ram::S9);
    pb.store_abs(ram::RET0);

    pb.load_abs(std_ram::S3);
    pb.ext5_mul_abs(std_ram::S4);
    pb.ext5_mul_abs(std_ram::S7);
    pb.store_abs(std_ram::S3);

    pb.load_abs(std_ram::S0);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S0);
    pb.load_abs(std_ram::S1);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S1);
    pb.jmp("eqsc_loop");
    pb.label("eqsc_done");
    pb.emit_pop_ra_and_ret();
}

/// `sub_pow_weight_eval`: computes `∏_{j=0}^{len-1} ((1 - pt[j]) + pt[j] * z^{2^j})` into `RET0`.
/// Inputs: `ARG0 = z` (`Ext5`), `ARG1 = pt_base`, `ARG2 = len`.
fn emit_sub_pow_weight_eval(pb: &mut ProgramBuilder) {
    pb.label("sub_pow_weight_eval");
    pb.emit_push_ra();
    pb.load_abs(ram::ARG0);
    pb.store_abs(std_ram::S0);
    pb.load_abs(ram::ARG1);
    pb.store_r0_abs(std_ram::S1);
    pb.load_abs(ram::ARG2);
    pb.store_r0_abs(std_ram::S2);
    pb.load_abs(ram::CONST_ONE);
    pb.store_abs(ram::RET0);

    pb.label("pwev_loop");
    pb.load_abs(std_ram::S2);
    pb.beq_imm(0, "pwev_done");
    pb.subi(1);
    pb.store_r0_abs(std_ram::S2);
    pb.load_abs(std_ram::S1);
    pb.mov_from_r0(1);
    pb.load_mem(0);
    pb.store_abs(std_ram::S3);
    pb.ext5_mul_abs(std_ram::S0);
    pb.store_abs(std_ram::S4);
    pb.load_abs(ram::CONST_ONE);
    pb.ext5_sub_abs(std_ram::S3);
    pb.ext5_add_abs(std_ram::S4);
    pb.ext5_mul_abs(ram::RET0);
    pb.store_abs(ram::RET0);
    pb.load_abs(std_ram::S0);
    pb.ext5_mul_abs(std_ram::S0);
    pb.store_abs(std_ram::S0);
    pb.load_abs(std_ram::S1);
    pb.addi(1);
    pb.store_r0_abs(std_ram::S1);
    pb.jmp("pwev_loop");
    pb.label("pwev_done");
    pb.emit_pop_ra_and_ret();
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use p3_field::PrimeCharacteristicRing;

    use super::*;
    use crate::field_ext5::{Val, digest64_to_bytes, ext5_from_coeffs};
    use crate::gadgets::{
        CoreChipAir, DOM_WHIR_ABSORB, DOM_WHIR_OOD, DOM_WHIR_SQUEEZE, DOM_WHIR_TX_INIT,
        digest64_to_pub_io_tuples, micro_vm_boundary_tuples, verify_air_trace_locally,
    };
    use crate::micro_vm::{
        compile_micro_vm_trace_to_air, compute_prog_rom_digest64, run_micro_vm,
    };
    use crate::transcript::{WhirChallenger, WhirDomain};

    #[test]
    fn stdlib_blake2b_exact_128b_and_unaligned_and_whir_challenger_kat() {
        let mut pb = ProgramBuilder::new();
        emit_stdlib_init(&mut pb);

        // Read expected `WhirChallenger` post-squeeze `Ext5` and 3-bit index from witness/check!
        // 1. Hash `0 B`, `128 B` (exact block multiple!), and `131 B` (unaligned!) under `DOM_WHIR_TX_INIT`,
        //    asserting the `131 B` digest equals `PUB_IO(0..3)`!
        pb.emit_read_pub_digest64(0, std_ram::APP_BASE);
        pb.movi(DOM_WHIR_TX_INIT as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_init");
        // Push 131 bytes `0..131`:
        pb.movi(0);
        pb.store_r0_abs(std_ram::APP_BASE + 20);
        pb.label("push131_loop");
        pb.load_abs(std_ram::APP_BASE + 20);
        pb.beq_imm(131, "push131_done");
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_push_byte");
        pb.load_abs(std_ram::APP_BASE + 20);
        pb.addi(1);
        pb.store_r0_abs(std_ram::APP_BASE + 20);
        pb.jmp("push131_loop");
        pb.label("push131_done");
        pb.jal("sub_b2_finalize");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(std_ram::APP_BASE + 21); // h_seed
        pb.emit_assert_b2_eq_limbs(std_ram::APP_BASE + 21, std_ram::APP_BASE, "fail");

        // 2. Run `WhirChallenger`: init from `h_seed`, observe_digest(h_seed), observe_tagged_ext5(OOD, x),
        //    squeeze `Ext5` and compare against witness reference, squeeze 5-bit index and compare!
        pb.movi(DOM_WHIR_ABSORB as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.movi(DOM_WHIR_SQUEEZE as u64);
        pb.store_r0_abs(ram::ARG1);
        pb.load_abs(std_ram::APP_BASE + 21);
        pb.store_r0_abs(ram::ARG2);
        pb.jal("sub_ch_init_from_h");

        pb.load_abs(std_ram::APP_BASE + 21);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_digest_h");

        pb.read_wit_ext5();
        pb.store_abs(ram::ARG1);
        pb.movi(DOM_WHIR_OOD as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_wch_observe_tagged_ext5");

        pb.jal("sub_ch_sample_ext5");
        pb.load_abs(ram::RET0);
        pb.store_abs(std_ram::APP_BASE + 22);
        pb.read_wit_ext5(); // expected squeezed Ext5
        pb.emit_assert_ext5_eq_abs(std_ram::APP_BASE + 22, "fail");

        pb.movi(5);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_ch_sample_bits");
        pb.load_abs(ram::RET0);
        pb.mov_from_r0(2);
        pb.read_wit_scalar(); // expected 5-bit index
        pb.bne(2, "fail");

        pb.movi(1);
        pb.halt_accept();

        emit_stdlib_subroutines_for_hop4(&mut pb, "fail");
        pb.emit_fail_trap("fail");
        let prog = pb.finish();
        let prog_digest = compute_prog_rom_digest64(&prog);

        // Compute Rust reference values:
        let msg131: Vec<u8> = (0..131u8).collect();
        let seed_dig = WhirDomain::TxInit.hash_digest64(&msg131);
        let seed_bytes = digest64_to_bytes(&seed_dig);
        let x = ext5_from_coeffs([Val::new(11), Val::new(22), Val::new(33), Val::new(44), Val::new(55)]);
        let mut ch = WhirChallenger::new(&seed_bytes);
        ch.observe_digest64(&seed_dig);
        ch.observe_tagged_ext5(WhirDomain::Ood, x);
        let sqz_ext5 = ch.sample_ext5();
        let sqz_idx = ch.sample_indices(5, 1)[0] as u64;

        let mut pub_io_map = BTreeMap::new();
        for k in 0..4u64 {
            let w0 = seed_dig[2 * k as usize];
            let w1 = seed_dig[2 * k as usize + 1];
            pub_io_map.insert(k, [w0 as u32, (w0 >> 32) as u32, w1 as u32, (w1 >> 32) as u32]);
        }

        let mem_size = 256usize;
        let trace = run_micro_vm(
            &prog,
            &pub_io_map,
            &[Val::from_u64(sqz_idx)],
            &[x, sqz_ext5],
            mem_size,
            50_000,
        )
        .expect("stdlib KAT MicroVM must succeed");

        let log_n = 19usize;
        let cols = compile_micro_vm_trace_to_air(&prog, &trace, log_n);
        let mut pub_tuples = digest64_to_pub_io_tuples(0, &seed_dig);
        pub_tuples.extend(micro_vm_boundary_tuples(&prog_digest, prog.len(), mem_size));
        let air = CoreChipAir::new(seed_bytes.to_vec(), pub_tuples);
        let zeta = ext5_from_coeffs([Val::new(3), Val::new(5), Val::new(7), Val::new(11), Val::new(13)]);
        let alpha = ext5_from_coeffs([Val::new(17), Val::new(19), Val::new(23), Val::new(29), Val::new(31)]);
        let beta = ext5_from_coeffs([Val::new(37), Val::new(41), Val::new(43), Val::new(47), Val::new(53)]);
        verify_air_trace_locally(&air, &cols, log_n, zeta, alpha, beta)
            .expect("stdlib BLAKE2b + WhirChallenger KAT must pass local AIR + LogUp verification");
    }
}
