//! Native 16-row-per-compression BLAKE3 AIR chip.
//!
//! Each BLAKE3 compression occupies 16 consecutive rows (`14` half-round rows,
//! `1` finalization row, and `1` tail/message-drain row), followed by a single
//! 7-row trace-wide drain tail for the final compression's digest words.
//!
//! # Row schedule (per compression, rows `0..16`)
//!
//! - Even rows `0, 2, 4, 6, 8, 10, 12` (`P_COL = 1`): 4 parallel column
//!   G-functions `(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15)`. Outputs
//!   are written into `Next` state row-shifted by `(0, 3, 2, 1)` so the
//!   diagonal half-round reads the exact same column slots with zero muxing.
//!   Message words half-swap into `Next`.
//! - Odd rows `1, 3, 5, 7, 9, 11, 13` (`P_DIAG = 1`): 4 parallel diagonal
//!   G-functions in the same column slots. Outputs unshift back by `(0, 1, 2, 3)`
//!   into `Next` state. Message words apply `PERM ∘ half-swap` into `Next`.
//! - Row `14` (`P_FIN = 1`): finalizes `out[0..8] = s[0..8] ^ s[8..16]` via
//!   32 XOR lookups, loads `out[0..8]` into `obuf_next[0..8]`, and half-swaps
//!   `m` into row `15`.
//! - Row `15` (`tail`): holds the final message word `m_orig[15]` in `m[0]`
//!   and `out[0..8]` in `obuf[0..8]`. Either chains `obuf[0..8]` into the next
//!   compression's initial CV (`P_CHAIN_CV = 1`), or begins draining `obuf[0]`
//!   across 8 consecutive rows (`row 15` and rows `0..6` of the next
//!   compression / final drain tail).
//!
//! # Soundness invariants
//!
//! - Requires a prime field with `p > 3 · 2^32` (such as Goldilocks) so
//!   word-level 3-input carries `c ∈ {0, 1, 2}` and 2-input carries `c ∈ {0, 1}`
//!   enforce exact integer addition without field wraparound.
//! - Every byte entering a byte-level XOR/split lookup is range-checked to
//!   `[0, 255]` by the `XOR` / `XOR_SPLIT4` / `XOR_SPLIT7` tables; bridge bytes
//!   are checked by the `BYTE` table.
//! - Every transition constraint is gated by a preprocessed selector that is
//!   identically `0` on the last active row and all padding rows (including
//!   row `H - 1`), so wraparound from `H - 1 → 0` is unconstrained and the
//!   circuit is safe under horizontal packing.

use crate::expr::Expr;
use crate::lookup::Lookup;
use crate::p3_adapter::domain_blake3::Blake3Domain;
use crate::system::CircuitInputs;
use crate::traits::Field;
use p3_matrix::{Matrix, dense::RowMajorMatrix};
use p3_maybe_rayon::prelude::*;

/// Number of trace rows per BLAKE3 compression.
pub const ROWS_PER_COMPRESSION: usize = 16;
/// Trailing drain rows appended after the last compression so its 8-word
/// output shift register finishes draining (`out[1..8]`).
pub const DRAIN_TAIL_ROWS: usize = 7;
/// Stage-1 advice width of the `Blake3Air` main trace.
pub const MAIN_WIDTH: usize = 224;
/// Preprocessed width of the `Blake3Air` main trace.
pub const PREP_WIDTH: usize = 32;
/// Number of auxiliary fixed lookup tables (`XOR`, `XOR_SPLIT4`, `XOR_SPLIT7`, `BYTE`).
pub const NUM_TABLE_CIRCUITS: usize = 4;
/// Total `CircuitInputs` emitted by `Blake3AirProgram` (`1` AIR + `4` tables).
pub const NUM_CIRCUITS: usize = 1 + NUM_TABLE_CIRCUITS;

/// Table IDs on channel `(namespace, 4, 2, tid, ...)`.
pub const TID_XOR: usize = 0;
pub const TID_XOR_SPLIT4: usize = 1;
pub const TID_XOR_SPLIT7: usize = 2;
pub const TID_BYTE: usize = 3;

/// Minimum prime-field order required for integer-exact word carries (`3 · 2^32`).
pub const MIN_FIELD_BOUND: usize = 3usize * (1usize << 32);

const IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// Bijection mapping row `r ∈ 0..16` within a compression to the original
/// message word index `0..16` currently residing in column `m[0]`.
const MSG_WORD_AT_ROW: [usize; 16] = [0, 8, 2, 1, 3, 6, 10, 4, 12, 7, 9, 13, 11, 14, 5, 15];

const FLAG_CHUNK_START: u32 = 1 << 0;
const FLAG_CHUNK_END: u32 = 1 << 1;
const FLAG_PARENT: u32 = 1 << 2;
const FLAG_ROOT: u32 = 1 << 3;

// Main column layout (MAIN_WIDTH = 224):
const COL_S: usize = 0; // 16 words × 4 LE bytes = 64 cols (0..64)
const COL_M: usize = 64; // 16 u32 words = 16 cols (64..80)
const COL_G: usize = 80; // 4 lanes × 32 cols = 128 cols (80..208)
const G_STRIDE: usize = 32;
const G_A0: usize = 0; // 4 bytes
const G_X0: usize = 4; // 4 bytes
const G_C0: usize = 8; // 4 bytes
const G_LO1: usize = 12; // 4 nibbles
const G_HI1: usize = 16; // 4 nibbles
const G_X2: usize = 20; // 4 bytes
const G_LO3: usize = 24; // 4 low-7-bit limbs
const G_HI3: usize = 28; // 4 high-1-bit limbs
// Reused on row 14 (P_FIN = 1, where P_COL = P_DIAG = 0): 8 output words × 4 bytes.
const COL_FIN_OUT: usize = COL_G; // 32 cols (80..112)
const COL_OBUF: usize = 208; // 8 u32 words (208..216)
const COL_IN_B: usize = 216; // 4 LE bytes of m[0] (216..220)
const COL_OUT_B: usize = 220; // 4 LE bytes of obuf[0] (220..224)

// Preprocessed column layout (PREP_WIDTH = 32):
const P_COL: usize = 0;
const P_DIAG: usize = 1;
const P_FIN: usize = 2;
const P_INIT: usize = 3;
const P_INIT_CV: usize = 4;
const P_CHAIN_CV: usize = 5;
const P_SHIFT_OBUF: usize = 6;
const P_ACT: usize = 7;

const P_IN_BYTES: usize = 8;
const P_IN_M0: usize = 9;
const P_IN_PARENT: usize = 13;
const P_IN_CALL: usize = 14;
const P_IN_OFF: usize = 15;

const P_OUT_BRIDGE: usize = 16;
const P_OUT_PARENT: usize = 17;
const P_OUT_CALL: usize = 18;
const P_OUT_OFF: usize = 19;

const P_CV: usize = 20; // 8 u32 words (20..28)
const P_TLO: usize = 28;
const P_THI: usize = 29;
const P_LEN: usize = 30;
const P_FLAGS: usize = 31;

#[inline]
fn f<F: Field>(x: usize) -> F {
    F::from_usize(x)
}

#[inline]
fn c<F: Field>(x: usize) -> Expr<F> {
    Expr::constant(f(x))
}

#[inline]
fn m<F: Field>(col: usize) -> Expr<F> {
    Expr::main(u32::try_from(col).expect("main col fits u32"))
}

#[inline]
fn mn<F: Field>(col: usize) -> Expr<F> {
    Expr::main_next(u32::try_from(col).expect("main_next col fits u32"))
}

#[inline]
fn p<F: Field>(col: usize) -> Expr<F> {
    Expr::preprocessed(u32::try_from(col).expect("prep col fits u32"))
}

fn word4<F: Field>(b: [Expr<F>; 4]) -> Expr<F> {
    let [b0, b1, b2, b3] = b;
    b0 + c(256) * b1 + c(65_536) * b2 + c(16_777_216) * b3
}

fn s_word<F: Field>(w: usize) -> Expr<F> {
    let base = COL_S + w * 4;
    word4([m(base), m(base + 1), m(base + 2), m(base + 3)])
}

fn s_next_word<F: Field>(w: usize) -> Expr<F> {
    let base = COL_S + w * 4;
    word4([mn(base), mn(base + 1), mn(base + 2), mn(base + 3)])
}

fn fin_out_word<F: Field>(w: usize) -> Expr<F> {
    let base = COL_FIN_OUT + w * 4;
    word4([m(base), m(base + 1), m(base + 2), m(base + 3)])
}

fn table_query<F: Field>(
    namespace: F,
    mult: Expr<F>,
    tid: usize,
    args: Vec<Expr<F>>,
) -> Lookup<Expr<F>> {
    let mut full = Vec::with_capacity(4 + args.len());
    full.push(Expr::constant(namespace));
    full.push(c(4));
    full.push(c(2));
    full.push(c(tid));
    full.extend(args);
    Lookup::pull(mult, full)
}

#[derive(Clone, Copy, Debug)]
enum InitCv {
    Fixed([u32; 8]),
    Chained,
}

#[derive(Clone, Copy, Debug)]
enum MsgSource {
    CallBytes {
        call_id: usize,
        byte_offset: usize,
        block_len: usize,
    },
    ParentBus {
        lo_link_base: usize,
        hi_link_base: usize,
    },
}

#[derive(Clone, Copy, Debug)]
enum OutputDest {
    ChainNext,
    CallDigest { call_id: usize, input_len: usize },
    ParentBus { link_base: usize },
}

#[derive(Clone, Copy, Debug)]
struct CompressionSpec {
    cv: InitCv,
    msg: MsgSource,
    counter: u64,
    block_len: u32,
    flags: u32,
    dest: OutputDest,
}

/// Static compression schedule for one or more BLAKE3 hash calls.
#[derive(Clone, Debug, Default)]
pub struct Blake3AirProgram {
    compressions: Vec<CompressionSpec>,
    next_parent_link: usize,
    num_calls: usize,
    max_byte_offset: usize,
}

#[derive(Clone, Copy, Debug)]
struct PreparedCompression {
    init_cv: [u32; 8],
    msg: [u32; 16],
    out_cv: [u32; 8],
}

/// Witness-dependent precomputation for [`Blake3AirProgram`]: compact per-compression
/// inputs/outputs (`128` bytes per compression) and the 4 lookup-table histograms.
#[derive(Clone, Debug)]
pub struct PreparedAir {
    compressions: Vec<PreparedCompression>,
    multiplicities: [Vec<usize>; NUM_TABLE_CIRCUITS],
}

impl Blake3AirProgram {
    pub fn new() -> Self {
        Self::default()
    }

    /// Build a schedule from `(domain, input_len)` descriptors.
    pub fn from_calls(calls: &[(Blake3Domain, usize)]) -> Self {
        let mut program = Self::new();
        for &(domain, input_len) in calls {
            program.add_call(domain, input_len);
        }
        program
    }

    /// Append one BLAKE3 call and return its assigned `call_id`.
    pub fn add_call(&mut self, domain: Blake3Domain, input_len: usize) -> usize {
        let call_id = self.num_calls;
        self.num_calls += 1;
        self.max_byte_offset = self
            .max_byte_offset
            .max(input_len.saturating_add(32));
        self.emit_subtree(
            call_id,
            0,
            input_len,
            0,
            domain,
            OutputDest::CallDigest { call_id, input_len },
        );
        call_id
    }

    /// Emits the compressions hashing the `len` input bytes at `base_offset`
    /// and sends the resulting chaining value to `dest`. The subtree is the
    /// root of its hash exactly when its output is the call's digest.
    fn emit_subtree(
        &mut self,
        call_id: usize,
        base_offset: usize,
        len: usize,
        counter: u64,
        domain: Blake3Domain,
        dest: OutputDest,
    ) {
        let key_words = domain.key_words();
        let domain_flags = domain.domain_flags();
        let is_root = matches!(dest, OutputDest::CallDigest { .. });
        let root_flag = if is_root { FLAG_ROOT } else { 0 };
        if len > 1024 {
            let chunks = len.div_ceil(1024);
            let left = 1usize << (usize::BITS - 1 - (chunks - 1).leading_zeros());
            let split = left * 1024;
            let lo_link_base = self.next_parent_link;
            self.next_parent_link += 8;
            self.emit_subtree(
                call_id,
                base_offset,
                split,
                counter,
                domain,
                OutputDest::ParentBus {
                    link_base: lo_link_base,
                },
            );
            let hi_link_base = self.next_parent_link;
            self.next_parent_link += 8;
            self.emit_subtree(
                call_id,
                base_offset + split,
                len - split,
                counter + u64::try_from(left).expect("chunk counter overflow"),
                domain,
                OutputDest::ParentBus {
                    link_base: hi_link_base,
                },
            );
            self.compressions.push(CompressionSpec {
                cv: InitCv::Fixed(key_words),
                msg: MsgSource::ParentBus {
                    lo_link_base,
                    hi_link_base,
                },
                counter: 0,
                block_len: 64,
                flags: FLAG_PARENT | domain_flags | root_flag,
                dest,
            });
            return;
        }
        let blocks = len.div_ceil(64).max(1);
        for i in 0..blocks {
            let block_len = len.saturating_sub(i * 64).min(64);
            let is_first = i == 0;
            let is_last = i + 1 == blocks;
            let flags = (if is_first { FLAG_CHUNK_START } else { 0 })
                | (if is_last { FLAG_CHUNK_END } else { 0 })
                | domain_flags
                | (if is_last { root_flag } else { 0 });
            self.compressions.push(CompressionSpec {
                cv: if is_first {
                    InitCv::Fixed(key_words)
                } else {
                    InitCv::Chained
                },
                msg: MsgSource::CallBytes {
                    call_id,
                    byte_offset: base_offset + i * 64,
                    block_len,
                },
                counter,
                block_len: u32::try_from(block_len).expect("block_len <= 64"),
                flags,
                dest: if is_last {
                    dest
                } else {
                    OutputDest::ChainNext
                },
            });
        }
    }

    pub fn num_calls(&self) -> usize {
        self.num_calls
    }

    pub fn num_compressions(&self) -> usize {
        self.compressions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.compressions.is_empty()
    }

    pub fn active_rows(&self) -> usize {
        if self.compressions.is_empty() {
            0
        } else {
            self.compressions.len() * ROWS_PER_COMPRESSION + DRAIN_TAIL_ROWS
        }
    }

    pub fn trace_height(&self) -> usize {
        self.active_rows().max(2).next_power_of_two()
    }

    /// Largest integer label or arithmetic bound that must embed injectively in `F`.
    pub fn max_field_bound(&self) -> usize {
        if self.compressions.is_empty() {
            0
        } else {
            MIN_FIELD_BOUND
                .max(self.next_parent_link)
                .max(self.num_calls)
                .max(self.max_byte_offset)
        }
    }

    /// `(height, main_width, preprocessed_width)` for the AIR and its 4 lookup tables.
    pub fn layouts(&self) -> Vec<(usize, usize, usize)> {
        if self.compressions.is_empty() {
            return vec![];
        }
        vec![
            (self.trace_height(), MAIN_WIDTH, PREP_WIDTH),
            (65_536, 1, 3),
            (65_536, 1, 4),
            (65_536, 1, 4),
            (256, 1, 1),
        ]
    }

    /// Mandatory activation claim preventing adversarial deactivation of the AIR circuit.
    pub fn claims<F: Field>(&self, namespace: F) -> Vec<Vec<F>> {
        if self.compressions.is_empty() {
            return vec![];
        }
        vec![vec![namespace, f(4), f(3), F::ZERO]]
    }

    /// Build the preprocessed matrix for the `Blake3Air` main trace.
    pub fn build_preprocessed<F: Field>(&self) -> RowMajorMatrix<F> {
        let height = self.trace_height();
        let mut data = F::zero_vec(height * PREP_WIDTH);
        if self.compressions.is_empty() {
            return RowMajorMatrix::new(data, PREP_WIDTH);
        }
        data[P_ACT] = F::ONE;

        for (comp_idx, spec) in self.compressions.iter().enumerate() {
            let base = comp_idx * ROWS_PER_COMPRESSION;

            // Row 0 initialization.
            {
                let row0 = &mut data[base * PREP_WIDTH..(base + 1) * PREP_WIDTH];
                row0[P_INIT] = F::ONE;
                let tlo = u32::try_from(spec.counter & 0xffff_ffff).expect("masked u32");
                let thi = u32::try_from(spec.counter >> 32).expect("shifted u32");
                row0[P_TLO] = F::from_u32(tlo);
                row0[P_THI] = F::from_u32(thi);
                row0[P_LEN] = F::from_u32(spec.block_len);
                row0[P_FLAGS] = F::from_u32(spec.flags);
                if let InitCv::Fixed(cv) = spec.cv {
                    row0[P_INIT_CV] = F::ONE;
                    for (w, &word) in cv.iter().enumerate() {
                        row0[P_CV + w] = F::from_u32(word);
                    }
                }
            }

            // Half-round selectors (`0..14`) and finalize selector (`14`).
            for r in 0..14 {
                let row = &mut data[(base + r) * PREP_WIDTH..(base + r + 1) * PREP_WIDTH];
                if r % 2 == 0 {
                    row[P_COL] = F::ONE;
                } else {
                    row[P_DIAG] = F::ONE;
                }
            }
            data[(base + 14) * PREP_WIDTH + P_FIN] = F::ONE;

            // Message word `m[0]` input bridge / zero-padding / parent-CV bus on rows `0..16`.
            for (r, &word_idx) in MSG_WORD_AT_ROW.iter().enumerate() {
                let row = &mut data[(base + r) * PREP_WIDTH..(base + r + 1) * PREP_WIDTH];
                match spec.msg {
                    MsgSource::CallBytes {
                        call_id,
                        byte_offset,
                        block_len,
                    } => {
                        row[P_IN_BYTES] = F::ONE;
                        let word_byte_start = word_idx * 4;
                        let present = block_len.saturating_sub(word_byte_start).min(4);
                        if present > 0 {
                            row[P_IN_CALL] = f(call_id);
                            row[P_IN_OFF] = f(byte_offset + word_byte_start);
                            row[P_IN_M0..P_IN_M0 + present].fill(F::ONE);
                        }
                    }
                    MsgSource::ParentBus {
                        lo_link_base,
                        hi_link_base,
                    } => {
                        row[P_IN_PARENT] = F::ONE;
                        let link_id = if word_idx < 8 {
                            lo_link_base + word_idx
                        } else {
                            hi_link_base + (word_idx - 8)
                        };
                        row[P_IN_CALL] = f(link_id);
                    }
                }
            }

            // Output destination: chained CV on row 15, or 8-row `obuf` drain across `base + 15..23`.
            match spec.dest {
                OutputDest::ChainNext => {
                    data[(base + 15) * PREP_WIDTH + P_CHAIN_CV] = F::ONE;
                }
                OutputDest::CallDigest { call_id, input_len } => {
                    for w in 0..8 {
                        let drain = base + 15 + w;
                        let row = &mut data[drain * PREP_WIDTH..(drain + 1) * PREP_WIDTH];
                        row[P_OUT_BRIDGE] = F::ONE;
                        row[P_OUT_CALL] = f(call_id);
                        row[P_OUT_OFF] = f(input_len + 4 * w);
                        if w < 7 {
                            row[P_SHIFT_OBUF] = F::ONE;
                        }
                    }
                }
                OutputDest::ParentBus { link_base } => {
                    for w in 0..8 {
                        let drain = base + 15 + w;
                        let row = &mut data[drain * PREP_WIDTH..(drain + 1) * PREP_WIDTH];
                        row[P_OUT_PARENT] = F::ONE;
                        row[P_OUT_CALL] = f(link_base + w);
                        if w < 7 {
                            row[P_SHIFT_OBUF] = F::ONE;
                        }
                    }
                }
            }
        }

        RowMajorMatrix::new(data, PREP_WIDTH)
    }

    /// Build the 5 [`CircuitInputs`] (`Blake3Air` + 4 fixed tables) for `namespace`.
    pub fn definitions<F: Field>(&self, namespace: F) -> Vec<CircuitInputs<F>> {
        if self.compressions.is_empty() {
            return vec![];
        }
        assert!(
            F::prime_order_exceeds(self.max_field_bound()),
            "Blake3Air requires prime field order > 3 * 2^32 and label bounds"
        );

        let inv_2_32 = Expr::constant(F::from_u64(1u64 << 32).inverse());
        let ns = Expr::constant(namespace);
        let p_col = p::<F>(P_COL);
        let p_diag = p::<F>(P_DIAG);
        let p_fin = p::<F>(P_FIN);
        let p_init = p::<F>(P_INIT);
        let p_init_cv = p::<F>(P_INIT_CV);
        let p_chain_cv = p::<F>(P_CHAIN_CV);
        let p_shift_obuf = p::<F>(P_SHIFT_OBUF);
        let is_half = p_col.clone() + p_diag.clone();
        let p_m_swap = p_col.clone() + p_fin.clone();
        let p_in_bytes = p::<F>(P_IN_BYTES);
        let p_out_bridge = p::<F>(P_OUT_BRIDGE);

        let mut constraints = Vec::with_capacity(78);
        let mut lookups = Vec::with_capacity(115);

        // 1. Mandatory activation claim.
        lookups.push(Lookup::pull(
            p(P_ACT),
            vec![ns.clone(), c(4), c(3), c(0)],
        ));

        // 2. Four parallel G-function lanes.
        for k in 0..4 {
            let base = COL_G + k * G_STRIDE;
            let a_w = s_word::<F>(k);
            let b_w = s_word::<F>(4 + k);
            let c_w = s_word::<F>(8 + k);
            let mx = m::<F>(COL_M + 2 * k);
            let my = m::<F>(COL_M + 2 * k + 1);

            let a0: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_A0 + i));
            let x0: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_X0 + i));
            let c0: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_C0 + i));
            let lo1: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_LO1 + i));
            let hi1: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_HI1 + i));
            let x2: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_X2 + i));
            let lo3: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_LO3 + i));
            let hi3: [Expr<F>; 4] = std::array::from_fn(|i| m(base + G_HI3 + i));

            let a0_w = word4(a0.clone());
            let d0: [Expr<F>; 4] = std::array::from_fn(|i| x0[(i + 2) % 4].clone());
            let d0_w = word4(d0.clone());
            let c0_w = word4(c0.clone());
            let b0: [Expr<F>; 4] =
                std::array::from_fn(|i| hi1[(i + 1) % 4].clone() + c(16) * lo1[(i + 2) % 4].clone());
            let b0_w = word4(b0.clone());

            let a1_word_idx = k;
            let c1_word_idx = 8 + (k + 2) % 4;
            let a1: [Expr<F>; 4] = std::array::from_fn(|i| mn(COL_S + a1_word_idx * 4 + i));
            let c1: [Expr<F>; 4] = std::array::from_fn(|i| mn(COL_S + c1_word_idx * 4 + i));
            let a1_w = word4(a1.clone());
            let c1_w = word4(c1.clone());

            let d_out: [Expr<F>; 4] = std::array::from_fn(|i| x2[(i + 1) % 4].clone());
            let d_out_w = word4(d_out);
            let b_out: [Expr<F>; 4] =
                std::array::from_fn(|i| hi3[i].clone() + c(2) * lo3[(i + 1) % 4].clone());
            let b_out_w = word4(b_out);

            // Word-level carry range checks (eliminating 16 carry witness columns):
            // 3-input adds have carry ∈ {0, 1, 2} (deg 4); 2-input adds have carry ∈ {0, 1} (deg 3).
            let carry0 = (a_w + b_w + mx - a0_w.clone()) * inv_2_32.clone();
            constraints.push(
                is_half.clone() * carry0.clone() * (carry0.clone() - c(1)) * (carry0 - c(2)),
            );

            let carry1 = (c_w + d0_w - c0_w.clone()) * inv_2_32.clone();
            constraints.push(is_half.clone() * carry1.clone() * (carry1 - c(1)));

            let carry2 = (a0_w + b0_w + my - a1_w) * inv_2_32.clone();
            constraints.push(
                is_half.clone() * carry2.clone() * (carry2.clone() - c(1)) * (carry2 - c(2)),
            );

            let carry3 = (c0_w + d_out_w.clone() - c1_w) * inv_2_32.clone();
            constraints.push(is_half.clone() * carry3.clone() * (carry3 - c(1)));

            // Route `b_out` and `d_out` into row-shifted (even) or unshifted (odd) `Next` state.
            let b_col_dst = 4 + (k + 3) % 4;
            let b_diag_dst = 4 + (k + 1) % 4;
            constraints.push(
                p_col.clone() * (s_next_word(b_col_dst) - b_out_w.clone())
                    + p_diag.clone() * (s_next_word(b_diag_dst) - b_out_w),
            );

            let d_col_dst = 12 + (k + 1) % 4;
            let d_diag_dst = 12 + (k + 3) % 4;
            constraints.push(
                p_col.clone() * (s_next_word(d_col_dst) - d_out_w.clone())
                    + p_diag.clone() * (s_next_word(d_diag_dst) - d_out_w),
            );

            // 16 fused byte-table lookups per lane (all args & mults degree 1).
            for i in 0..4 {
                lookups.push(table_query(
                    namespace,
                    is_half.clone(),
                    TID_XOR,
                    vec![m(COL_S + (12 + k) * 4 + i), a0[i].clone(), x0[i].clone()],
                ));
                lookups.push(table_query(
                    namespace,
                    is_half.clone(),
                    TID_XOR_SPLIT4,
                    vec![
                        m(COL_S + (4 + k) * 4 + i),
                        c0[i].clone(),
                        lo1[i].clone(),
                        hi1[i].clone(),
                    ],
                ));
                lookups.push(table_query(
                    namespace,
                    is_half.clone(),
                    TID_XOR,
                    vec![d0[i].clone(), a1[i].clone(), x2[i].clone()],
                ));
                lookups.push(table_query(
                    namespace,
                    is_half.clone(),
                    TID_XOR_SPLIT7,
                    vec![b0[i].clone(), c1[i].clone(), lo3[i].clone(), hi3[i].clone()],
                ));
            }
        }

        // 3. Message schedule transitions across rows `0..15`.
        for (i, &perm_i) in PERM.iter().enumerate() {
            constraints.push(
                p_m_swap.clone() * (mn(COL_M + i) - m(COL_M + (i + 8) % 16))
                    + p_diag.clone() * (mn(COL_M + i) - m(COL_M + (perm_i + 8) % 16)),
            );
        }

        // 4. Row-0 state initialization (`cv`, `IV[0..4]`, `t_lo`, `t_hi`, `block_len`, `flags`).
        for w in 0..8 {
            constraints.push(p_init_cv.clone() * (s_word(w) - p(P_CV + w)));
        }
        for (k, &iv_word) in IV[..4].iter().enumerate() {
            constraints.push(p_init.clone() * (s_word(8 + k) - Expr::constant(F::from_u32(iv_word))));
        }
        constraints.push(p_init.clone() * (s_word(12) - p(P_TLO)));
        constraints.push(p_init.clone() * (s_word(13) - p(P_THI)));
        constraints.push(p_init.clone() * (s_word(14) - p(P_LEN)));
        constraints.push(p_init * (s_word(15) - p(P_FLAGS)));

        // 5. Finalization XOR (`row 14`) + `obuf` load/shift + chained CV (`row 15`).
        for w in 0..8 {
            for i in 0..4 {
                lookups.push(table_query(
                    namespace,
                    p_fin.clone(),
                    TID_XOR,
                    vec![
                        m(COL_S + w * 4 + i),
                        m(COL_S + (w + 8) * 4 + i),
                        m(COL_FIN_OUT + w * 4 + i),
                    ],
                ));
            }
        }
        for w in 0..7 {
            constraints.push(
                p_fin.clone() * (mn(COL_OBUF + w) - fin_out_word(w))
                    + p_shift_obuf.clone() * (mn(COL_OBUF + w) - m(COL_OBUF + w + 1)),
            );
        }
        constraints.push(p_fin * (mn(COL_OBUF + 7) - fin_out_word(7)));
        for w in 0..8 {
            constraints.push(p_chain_cv.clone() * (s_next_word(w) - m(COL_OBUF + w)));
        }

        // 6. Input/output byte-word links, zero-padding constraints, BYTE checks, bridge & parent bus.
        let in_b: [Expr<F>; 4] = std::array::from_fn(|i| m(COL_IN_B + i));
        let out_b: [Expr<F>; 4] = std::array::from_fn(|i| m(COL_OUT_B + i));
        constraints.push(p_in_bytes.clone() * (word4(in_b.clone()) - m(COL_M)));
        for (i, b) in in_b.iter().enumerate() {
            constraints.push((p_in_bytes.clone() - p(P_IN_M0 + i)) * b.clone());
            lookups.push(table_query(
                namespace,
                p_in_bytes.clone(),
                TID_BYTE,
                vec![b.clone()],
            ));
            lookups.push(Lookup::pull(
                p(P_IN_M0 + i),
                vec![
                    ns.clone(),
                    c(4),
                    c(4),
                    p(P_IN_CALL),
                    p(P_IN_OFF) + c(i),
                    b.clone(),
                ],
            ));
        }
        constraints.push(p_out_bridge.clone() * (word4(out_b.clone()) - m(COL_OBUF)));
        for (i, b) in out_b.iter().enumerate() {
            lookups.push(table_query(
                namespace,
                p_out_bridge.clone(),
                TID_BYTE,
                vec![b.clone()],
            ));
            lookups.push(Lookup::push(
                p_out_bridge.clone(),
                vec![
                    ns.clone(),
                    c(4),
                    c(4),
                    p(P_OUT_CALL),
                    p(P_OUT_OFF) + c(i),
                    b.clone(),
                ],
            ));
        }

        // Internal Merkle-tree parent-CV word bus `(ns, 4, 5, link_id, word_u32)`.
        lookups.push(Lookup::pull(
            p(P_IN_PARENT),
            vec![ns.clone(), c(4), c(5), p(P_IN_CALL), m(COL_M)],
        ));
        lookups.push(Lookup::push(
            p(P_OUT_PARENT),
            vec![ns.clone(), c(4), c(5), p(P_OUT_CALL), m(COL_OBUF)],
        ));

        let mut defs = Vec::with_capacity(NUM_CIRCUITS);
        defs.push(CircuitInputs {
            main_width: MAIN_WIDTH,
            preprocessed: Some(self.build_preprocessed()),
            constraints,
            lookups,
            lookup_group_size: 3,
            ..Default::default()
        });

        // 4 fixed lookup tables: XOR (65536×3), XOR_SPLIT4 (65536×4), XOR_SPLIT7 (65536×4), BYTE (256×1).
        let xor: Vec<F> = (0..256)
            .flat_map(|a| (0..256).flat_map(move |b| [f(a), f(b), f(a ^ b)]))
            .collect();
        let xor_split4: Vec<F> = (0..256)
            .flat_map(|a| {
                (0..256).flat_map(move |b| {
                    let x = a ^ b;
                    [f(a), f(b), f(x & 0x0f), f(x >> 4)]
                })
            })
            .collect();
        let xor_split7: Vec<F> = (0..256)
            .flat_map(|a| {
                (0..256).flat_map(move |b| {
                    let x = a ^ b;
                    [f(a), f(b), f(x & 0x7f), f(x >> 7)]
                })
            })
            .collect();
        let byte: Vec<F> = (0..256).map(f).collect();

        for (tid, (data, width)) in [
            (xor, 3usize),
            (xor_split4, 4usize),
            (xor_split7, 4usize),
            (byte, 1usize),
        ]
        .into_iter()
        .enumerate()
        {
            let mut args = Vec::with_capacity(4 + width);
            args.push(ns.clone());
            args.push(c(4));
            args.push(c(2));
            args.push(c(tid));
            args.extend((0..width).map(p));
            defs.push(CircuitInputs {
                main_width: 1,
                preprocessed: Some(RowMajorMatrix::new(data, width)),
                lookups: vec![Lookup::push(m(0), args)],
                ..Default::default()
            });
        }
        defs
    }

    /// Execute all compressions in native `u32` and accumulate the 4 table multiplicity histograms.
    pub fn prepare(&self, messages: &[Vec<u8>]) -> PreparedAir {
        let mut parent_words = vec![0u32; self.next_parent_link];
        let mut compressions = Vec::with_capacity(self.compressions.len());
        let mut prev_out = [0u32; 8];

        for spec in &self.compressions {
            let init_cv = match spec.cv {
                InitCv::Fixed(v) => v,
                InitCv::Chained => prev_out,
            };
            let msg = match spec.msg {
                MsgSource::CallBytes {
                    call_id,
                    byte_offset,
                    block_len,
                } => {
                    let mut block = [0u8; 64];
                    block[..block_len]
                        .copy_from_slice(&messages[call_id][byte_offset..byte_offset + block_len]);
                    std::array::from_fn(|w| {
                        u32::from_le_bytes([
                            block[4 * w],
                            block[4 * w + 1],
                            block[4 * w + 2],
                            block[4 * w + 3],
                        ])
                    })
                }
                MsgSource::ParentBus {
                    lo_link_base,
                    hi_link_base,
                } => std::array::from_fn(|w| {
                    if w < 8 {
                        parent_words[lo_link_base + w]
                    } else {
                        parent_words[hi_link_base + (w - 8)]
                    }
                }),
            };
            let out_cv = compress_u32(init_cv, msg, spec.counter, spec.block_len, spec.flags);
            prev_out = out_cv;
            if let OutputDest::ParentBus { link_base } = spec.dest {
                parent_words[link_base..link_base + 8].copy_from_slice(&out_cv);
            }
            compressions.push(PreparedCompression {
                init_cv,
                msg,
                out_cv,
            });
        }

        // Accumulate lookup-table histograms in parallel chunks (no large witness matrix retained).
        const HIST_CHUNK: usize = 2048;
        let partials: Vec<[Vec<usize>; NUM_TABLE_CIRCUITS]> = self
            .compressions
            .par_chunks(HIST_CHUNK)
            .zip(compressions.par_chunks(HIST_CHUNK))
            .map(|(spec_chunk, prep_chunk)| {
                let mut h_xor = vec![0usize; 65_536];
                let mut h_xs4 = vec![0usize; 65_536];
                let mut h_xs7 = vec![0usize; 65_536];
                let mut h_byte = vec![0usize; 256];
                for (spec, pc) in spec_chunk.iter().zip(prep_chunk) {
                    accumulate_compression_histograms(
                        spec,
                        pc,
                        &mut h_xor,
                        &mut h_xs4,
                        &mut h_xs7,
                        &mut h_byte,
                    );
                }
                [h_xor, h_xs4, h_xs7, h_byte]
            })
            .collect();

        let mut multiplicities = [
            vec![0usize; 65_536],
            vec![0usize; 65_536],
            vec![0usize; 65_536],
            vec![0usize; 256],
        ];
        for part in partials {
            for (dst_hist, src_hist) in multiplicities.iter_mut().zip(&part) {
                for (dst, src) in dst_hist.iter_mut().zip(src_hist) {
                    *dst += *src;
                }
            }
        }

        PreparedAir {
            compressions,
            multiplicities,
        }
    }

    /// Generate all 5 stage-1 traces (`Blake3Air` main trace + 4 table multiplicity columns).
    pub fn traces<F: Field>(
        &self,
        prepared: &PreparedAir,
        defs: &[CircuitInputs<F>],
    ) -> Vec<RowMajorMatrix<F>> {
        (0..defs.len())
            .map(|index| self.trace(prepared, defs, index))
            .collect()
    }

    /// Generate one trace (`index = 0` for `Blake3Air`, `1..=4` for the 4 lookup tables).
    pub fn trace<F: Field>(
        &self,
        prepared: &PreparedAir,
        defs: &[CircuitInputs<F>],
        index: usize,
    ) -> RowMajorMatrix<F> {
        let def = &defs[index];
        if index >= 1 {
            return RowMajorMatrix::new(
                prepared.multiplicities[index - 1]
                    .iter()
                    .map(|&n| F::from_usize(n))
                    .collect(),
                def.main_width,
            );
        }

        let height = def.preprocessed.as_ref().expect("Blake3Air prep").height();
        let mut values = F::zero_vec(height * MAIN_WIDTH);
        if self.compressions.is_empty() {
            return RowMajorMatrix::new(values, MAIN_WIDTH);
        }

        let bytes: [F; 256] = std::array::from_fn(F::from_usize);
        let n = self.compressions.len();
        let comp_stride = ROWS_PER_COMPRESSION * MAIN_WIDTH;

        // Fill all `n` compressions in parallel; compression `c`'s rows `0..7` also
        // receive compression `c - 1`'s `obuf` drain (read-only from `prepared.compressions`).
        const TRACE_CHUNK_COMPS: usize = 256;
        values[..n * comp_stride]
            .par_chunks_mut(TRACE_CHUNK_COMPS * comp_stride)
            .enumerate()
            .for_each(|(chunk_idx, out_chunk)| {
                let start_c = chunk_idx * TRACE_CHUNK_COMPS;
                let count = out_chunk.len() / comp_stride;
                for local in 0..count {
                    let c_idx = start_c + local;
                    let prev_drain = if c_idx > 0 {
                        match self.compressions[c_idx - 1].dest {
                            OutputDest::ChainNext => None,
                            OutputDest::CallDigest { .. } => {
                                Some((prepared.compressions[c_idx - 1].out_cv, true))
                            }
                            OutputDest::ParentBus { .. } => {
                                Some((prepared.compressions[c_idx - 1].out_cv, false))
                            }
                        }
                    } else {
                        None
                    };
                    let comp_slice = &mut out_chunk[local * comp_stride..(local + 1) * comp_stride];
                    fill_compression_rows(
                        &self.compressions[c_idx],
                        &prepared.compressions[c_idx],
                        prev_drain,
                        comp_slice,
                        &bytes,
                    );
                }
            });

        // Fill the final 7 drain tail rows for the last compression (`n - 1`).
        let last_spec = &self.compressions[n - 1];
        let last_out = prepared.compressions[n - 1].out_cv;
        let last_is_bridge = matches!(last_spec.dest, OutputDest::CallDigest { .. });
        if !matches!(last_spec.dest, OutputDest::ChainNext) {
            for w in 1..8 {
                let row_idx = n * ROWS_PER_COMPRESSION + (w - 1);
                let row = &mut values[row_idx * MAIN_WIDTH..(row_idx + 1) * MAIN_WIDTH];
                for (dst, &word) in row[COL_OBUF..COL_OBUF + (8 - w)].iter_mut().zip(&last_out[w..8]) {
                    *dst = F::from_u32(word);
                }
                if last_is_bridge {
                    for (i, b) in last_out[w].to_le_bytes().into_iter().enumerate() {
                        row[COL_OUT_B + i] = bytes[usize::from(b)];
                    }
                }
            }
        }

        RowMajorMatrix::new(values, MAIN_WIDTH)
    }
}

fn init_state_words(
    init_cv: [u32; 8],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let tlo = u32::try_from(counter & 0xffff_ffff).expect("masked u32");
    let thi = u32::try_from(counter >> 32).expect("shifted u32");
    [
        init_cv[0], init_cv[1], init_cv[2], init_cv[3], init_cv[4], init_cv[5], init_cv[6],
        init_cv[7], IV[0], IV[1], IV[2], IV[3], tlo, thi, block_len, flags,
    ]
}

#[inline]
fn g_step(a: u32, b: u32, c_val: u32, d: u32, mx: u32, my: u32) -> (u32, u32, u32, u32) {
    let a0 = a.wrapping_add(b).wrapping_add(mx);
    let d0 = (d ^ a0).rotate_right(16);
    let c0 = c_val.wrapping_add(d0);
    let b0 = (b ^ c0).rotate_right(12);
    let a1 = a0.wrapping_add(b0).wrapping_add(my);
    let d1 = (d0 ^ a1).rotate_right(8);
    let c1 = c0.wrapping_add(d1);
    let b1 = (b0 ^ c1).rotate_right(7);
    (a1, b1, c1, d1)
}

fn compress_u32(
    init_cv: [u32; 8],
    mut msg: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 8] {
    let mut s = init_state_words(init_cv, counter, block_len, flags);
    for _ in 0..7 {
        for (k, [a, b, c_i, d]) in [
            [0, 4, 8, 12],
            [1, 5, 9, 13],
            [2, 6, 10, 14],
            [3, 7, 11, 15],
            [0, 5, 10, 15],
            [1, 6, 11, 12],
            [2, 7, 8, 13],
            [3, 4, 9, 14],
        ]
        .into_iter()
        .enumerate()
        {
            (s[a], s[b], s[c_i], s[d]) = g_step(s[a], s[b], s[c_i], s[d], msg[2 * k], msg[2 * k + 1]);
        }
        msg = PERM.map(|i| msg[i]);
    }
    std::array::from_fn(|i| s[i] ^ s[i + 8])
}

fn accumulate_compression_histograms(
    spec: &CompressionSpec,
    pc: &PreparedCompression,
    h_xor: &mut [usize],
    h_xs4: &mut [usize],
    h_xs7: &mut [usize],
    h_byte: &mut [usize],
) {
    let mut state = init_state_words(pc.init_cv, spec.counter, spec.block_len, spec.flags);
    let mut msg = pc.msg;

    for r in 0..14 {
        let mut next_state = [0u32; 16];
        for k in 0..4 {
            let a = state[k];
            let b = state[4 + k];
            let c_val = state[8 + k];
            let d = state[12 + k];
            let mx = msg[2 * k];
            let my = msg[2 * k + 1];

            let a0 = a.wrapping_add(b).wrapping_add(mx);
            let x0 = d ^ a0;
            let d0 = x0.rotate_right(16);

            let c0 = c_val.wrapping_add(d0);
            let x1 = b ^ c0;
            let b0 = x1.rotate_right(12);

            let a1 = a0.wrapping_add(b0).wrapping_add(my);
            let x2 = d0 ^ a1;
            let d_out = x2.rotate_right(8);

            let c1 = c0.wrapping_add(d_out);
            let x3 = b0 ^ c1;
            let b_out = x3.rotate_right(7);

            for (db, a0b) in d.to_le_bytes().into_iter().zip(a0.to_le_bytes()) {
                h_xor[usize::from(db) * 256 + usize::from(a0b)] += 1;
            }
            for (bb, c0b) in b.to_le_bytes().into_iter().zip(c0.to_le_bytes()) {
                h_xs4[usize::from(bb) * 256 + usize::from(c0b)] += 1;
            }
            for (d0b, a1b) in d0.to_le_bytes().into_iter().zip(a1.to_le_bytes()) {
                h_xor[usize::from(d0b) * 256 + usize::from(a1b)] += 1;
            }
            for (b0b, c1b) in b0.to_le_bytes().into_iter().zip(c1.to_le_bytes()) {
                h_xs7[usize::from(b0b) * 256 + usize::from(c1b)] += 1;
            }

            next_state[k] = a1;
            next_state[8 + (k + 2) % 4] = c1;
            if r % 2 == 0 {
                next_state[4 + (k + 3) % 4] = b_out;
                next_state[12 + (k + 1) % 4] = d_out;
            } else {
                next_state[4 + (k + 1) % 4] = b_out;
                next_state[12 + (k + 3) % 4] = d_out;
            }
        }
        state = next_state;
        msg = if r % 2 == 0 {
            std::array::from_fn(|i| msg[(i + 8) % 16])
        } else {
            std::array::from_fn(|i| msg[(PERM[i] + 8) % 16])
        };
    }

    // Finalization XOR (`row 14`).
    for w in 0..8 {
        for (lo, hi) in state[w]
            .to_le_bytes()
            .into_iter()
            .zip(state[w + 8].to_le_bytes())
        {
            h_xor[usize::from(lo) * 256 + usize::from(hi)] += 1;
        }
    }

    // Input `BYTE` checks (`16` words × `4` bytes when `CallBytes`).
    if matches!(spec.msg, MsgSource::CallBytes { .. }) {
        for word in pc.msg {
            for b in word.to_le_bytes() {
                h_byte[usize::from(b)] += 1;
            }
        }
    }

    // Output `BYTE` checks (`8` words × `4` bytes when `CallDigest`).
    if matches!(spec.dest, OutputDest::CallDigest { .. }) {
        for word in pc.out_cv {
            for b in word.to_le_bytes() {
                h_byte[usize::from(b)] += 1;
            }
        }
    }
}

#[inline]
fn write_u32_bytes<F: Field>(dst: &mut [F], word: u32, bytes: &[F; 256]) {
    for (out, b) in dst.iter_mut().zip(word.to_le_bytes()) {
        *out = bytes[usize::from(b)];
    }
}

fn fill_compression_rows<F: Field>(
    spec: &CompressionSpec,
    pc: &PreparedCompression,
    prev_drain: Option<([u32; 8], bool)>,
    out_slice: &mut [F],
    bytes: &[F; 256],
) {
    let mut state = init_state_words(pc.init_cv, spec.counter, spec.block_len, spec.flags);
    let mut msg = pc.msg;
    let is_call_bytes = matches!(spec.msg, MsgSource::CallBytes { .. });

    // Rows 0..14: 14 half-round rows.
    for r in 0..14 {
        let row = &mut out_slice[r * MAIN_WIDTH..(r + 1) * MAIN_WIDTH];
        for (w, &word) in state.iter().enumerate() {
            write_u32_bytes(&mut row[COL_S + w * 4..COL_S + (w + 1) * 4], word, bytes);
        }
        for (w, &word) in msg.iter().enumerate() {
            row[COL_M + w] = F::from_u32(word);
        }
        if is_call_bytes {
            write_u32_bytes(&mut row[COL_IN_B..COL_IN_B + 4], msg[0], bytes);
        }

        let mut next_state = [0u32; 16];
        for k in 0..4 {
            let a = state[k];
            let b = state[4 + k];
            let c_val = state[8 + k];
            let d = state[12 + k];
            let mx = msg[2 * k];
            let my = msg[2 * k + 1];

            let a0 = a.wrapping_add(b).wrapping_add(mx);
            let x0 = d ^ a0;
            let d0 = x0.rotate_right(16);

            let c0 = c_val.wrapping_add(d0);
            let x1 = b ^ c0;
            let b0 = x1.rotate_right(12);

            let a1 = a0.wrapping_add(b0).wrapping_add(my);
            let x2 = d0 ^ a1;
            let d_out = x2.rotate_right(8);

            let c1 = c0.wrapping_add(d_out);
            let x3 = b0 ^ c1;
            let b_out = x3.rotate_right(7);

            let gbase = COL_G + k * G_STRIDE;
            write_u32_bytes(&mut row[gbase + G_A0..gbase + G_A0 + 4], a0, bytes);
            write_u32_bytes(&mut row[gbase + G_X0..gbase + G_X0 + 4], x0, bytes);
            write_u32_bytes(&mut row[gbase + G_C0..gbase + G_C0 + 4], c0, bytes);
            for (i, xb) in x1.to_le_bytes().into_iter().enumerate() {
                row[gbase + G_LO1 + i] = bytes[usize::from(xb & 0x0f)];
                row[gbase + G_HI1 + i] = bytes[usize::from(xb >> 4)];
            }
            write_u32_bytes(&mut row[gbase + G_X2..gbase + G_X2 + 4], x2, bytes);
            for (i, xb) in x3.to_le_bytes().into_iter().enumerate() {
                row[gbase + G_LO3 + i] = bytes[usize::from(xb & 0x7f)];
                row[gbase + G_HI3 + i] = bytes[usize::from(xb >> 7)];
            }

            next_state[k] = a1;
            next_state[8 + (k + 2) % 4] = c1;
            if r % 2 == 0 {
                next_state[4 + (k + 3) % 4] = b_out;
                next_state[12 + (k + 1) % 4] = d_out;
            } else {
                next_state[4 + (k + 1) % 4] = b_out;
                next_state[12 + (k + 3) % 4] = d_out;
            }
        }
        state = next_state;
        msg = if r % 2 == 0 {
            std::array::from_fn(|i| msg[(i + 8) % 16])
        } else {
            std::array::from_fn(|i| msg[(PERM[i] + 8) % 16])
        };
    }

    // Row 14: finalization XOR (`out[0..8] = state[0..8] ^ state[8..16]`).
    {
        let row14 = &mut out_slice[14 * MAIN_WIDTH..15 * MAIN_WIDTH];
        for (w, &word) in state.iter().enumerate() {
            write_u32_bytes(&mut row14[COL_S + w * 4..COL_S + (w + 1) * 4], word, bytes);
        }
        for (w, &word) in msg.iter().enumerate() {
            row14[COL_M + w] = F::from_u32(word);
        }
        if is_call_bytes {
            write_u32_bytes(&mut row14[COL_IN_B..COL_IN_B + 4], msg[0], bytes);
        }
        for w in 0..8 {
            let out_w = state[w] ^ state[w + 8];
            debug_assert_eq!(out_w, pc.out_cv[w]);
            write_u32_bytes(
                &mut row14[COL_FIN_OUT + w * 4..COL_FIN_OUT + (w + 1) * 4],
                out_w,
                bytes,
            );
        }
    }
    msg = std::array::from_fn(|i| msg[(i + 8) % 16]);

    // Row 15: tail row (holds `m_orig[15]` in `m[0]` and `out_cv[0..8]` in `obuf[0..8]`).
    {
        let row15 = &mut out_slice[15 * MAIN_WIDTH..16 * MAIN_WIDTH];
        for (w, &word) in msg.iter().enumerate() {
            row15[COL_M + w] = F::from_u32(word);
        }
        if is_call_bytes {
            write_u32_bytes(&mut row15[COL_IN_B..COL_IN_B + 4], msg[0], bytes);
        }
        for (w, &word) in pc.out_cv.iter().enumerate() {
            row15[COL_OBUF + w] = F::from_u32(word);
        }
        if matches!(spec.dest, OutputDest::CallDigest { .. }) {
            write_u32_bytes(&mut row15[COL_OUT_B..COL_OUT_B + 4], pc.out_cv[0], bytes);
        }
    }

    // Drain previous compression's `out_cv[1..8]` across rows `0..7` of this compression.
    if let Some((prev_out, prev_is_bridge)) = prev_drain {
        for w in 1..8 {
            let row = &mut out_slice[(w - 1) * MAIN_WIDTH..w * MAIN_WIDTH];
            for (dst, &word) in row[COL_OBUF..COL_OBUF + (8 - w)].iter_mut().zip(&prev_out[w..8]) {
                *dst = F::from_u32(word);
            }
            if prev_is_bridge {
                write_u32_bytes(&mut row[COL_OUT_B..COL_OUT_B + 4], prev_out[w], bytes);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;
    use crate::eval::{VarValues, eval_expr};
    use crate::plonkish::{
        CircuitBuilder,
        gadgets::{ByteGadgets, blake3_domain},
    };
    use crate::system::{System, SystemWitness};
    use crate::traits::Algebra;
    use crate::types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val};

    fn check_standalone_relations(
        defs: &[CircuitInputs<Val>],
        traces: &[RowMajorMatrix<Val>],
        claims: &[Vec<Val>],
        expected_bridge_delta: &HashMap<Vec<Val>, Val>,
    ) -> Result<(), String> {
        let mut balance: HashMap<Vec<Val>, Val> = HashMap::new();
        for claim in claims {
            *balance.entry(claim.clone()).or_insert(Val::ZERO) += Val::ONE;
        }
        for (ci, (def, trace)) in defs.iter().zip(traces).enumerate() {
            let prep = def.preprocessed.as_ref().expect("preprocessed");
            let h = trace.height();
            if h != prep.height() {
                return Err(format!("circuit {ci} height mismatch"));
            }
            for row in 0..h {
                let next = (row + 1) % h;
                let cur_m = trace.row_slice(row).unwrap();
                let next_m = trace.row_slice(next).unwrap();
                let cur_p = prep.row_slice(row).unwrap();
                let next_p = prep.row_slice(next).unwrap();
                let view = VarValues {
                    main: [&cur_m, &next_m],
                    preprocessed: [&cur_p, &next_p],
                    stage2: [&[], &[]],
                    publics: &[],
                    is_first_row: Val::from_bool(row == 0),
                    is_last_row: Val::from_bool(row + 1 == h),
                    is_transition: Val::from_bool(row + 1 < h),
                };
                for (ki, expr) in def.constraints.iter().enumerate() {
                    let v = eval_expr(expr, &view);
                    if v != Val::ZERO {
                        return Err(format!(
                            "circuit {ci} row {row} constraint {ki} nonzero: {v:?}"
                        ));
                    }
                }
                for lk in &def.lookups {
                    let mult = eval_expr(&lk.multiplicity, &view);
                    if mult == Val::ZERO {
                        continue;
                    }
                    let args: Vec<Val> = lk.args.iter().map(|a| eval_expr(a, &view)).collect();
                    *balance.entry(args).or_insert(Val::ZERO) += mult;
                }
            }
        }
        // Apply expected external bridge messages (simulating `Comp`).
        for (k, &v) in expected_bridge_delta {
            *balance.entry(k.clone()).or_insert(Val::ZERO) += v;
        }
        for (k, v) in balance {
            if v != Val::ZERO {
                return Err(format!("unbalanced lookup tuple {k:?}: {v:?}"));
            }
        }
        Ok(())
    }

    #[test]
    fn blake3_air_standalone_matches_official_blake3_all_domains_and_boundaries() {
        let domains = [
            Blake3Domain::Plain,
            Blake3Domain::MerkleLeaf,
            Blake3Domain::MerkleCompress,
            Blake3Domain::TranscriptSingle,
            Blake3Domain::TranscriptBatch,
            Blake3Domain::VerifyingKey,
            Blake3Domain::ZkMerkleLeaf,
            Blake3Domain::ZkMerkleCompress,
            Blake3Domain::ZkTranscriptSingle,
            Blake3Domain::ZkTranscriptBatch,
            Blake3Domain::ZkVerifyingKey,
        ];
        let lengths = [
            0usize, 1, 3, 4, 31, 32, 63, 64, 65, 127, 128, 1023, 1024, 1025, 2048, 2049, 4096, 5000,
        ];
        let mut program = Blake3AirProgram::new();
        let mut messages = Vec::new();
        let mut expected_bridge: HashMap<Vec<Val>, Val> = HashMap::new();
        let ns = Val::from_u8(107);

        for (idx, &len) in lengths.iter().enumerate() {
            let domain = domains[idx % domains.len()];
            let call_id = program.add_call(domain, len);
            let msg: Vec<u8> = (0..len)
                .map(|i| u8::try_from((i * 37 + idx * 13 + 5) % 256).unwrap())
                .collect();
            let digest = domain.hash_bytes(&msg);
            // Cross-check against the official `blake3` crate directly.
            let official = match domain.context() {
                None => *blake3::hash(&msg).as_bytes(),
                Some(ctx) => blake3::derive_key(ctx, &msg),
            };
            assert_eq!(digest, official);
            for (off, &b) in msg.iter().enumerate() {
                *expected_bridge
                    .entry(vec![
                        ns,
                        Val::from_u8(4),
                        Val::from_u8(4),
                        Val::from_usize(call_id),
                        Val::from_usize(off),
                        Val::from_u8(b),
                    ])
                    .or_insert(Val::ZERO) += Val::ONE;
            }
            for (off, &b) in digest.iter().enumerate() {
                *expected_bridge
                    .entry(vec![
                        ns,
                        Val::from_u8(4),
                        Val::from_u8(4),
                        Val::from_usize(call_id),
                        Val::from_usize(len + off),
                        Val::from_u8(b),
                    ])
                    .or_insert(Val::ZERO) += Val::NEG_ONE;
            }
            messages.push(msg);
        }

        let defs = program.definitions(ns);
        assert_eq!(defs.len(), NUM_CIRCUITS);
        let prepared = program.prepare(&messages);
        let traces = program.traces(&prepared, &defs);
        let claims = program.claims(ns);
        check_standalone_relations(&defs, &traces, &claims, &expected_bridge)
            .expect("honest Blake3Air traces must satisfy all constraints and lookups");

        // Verify the last preprocessed row is identically zero (wrap-around safety).
        let prep = defs[0].preprocessed.as_ref().unwrap();
        let last_row = prep.row_slice(prep.height() - 1).unwrap();
        assert!(last_row.iter().all(|&v| v == Val::ZERO));

        // Soundness tamper check: single-cell mutations across every main column family fail.
        let sample_cols = [
            COL_S,
            COL_S + 16,
            COL_S + 32,
            COL_S + 48,
            COL_M,
            COL_M + 5,
            COL_G + G_A0,
            COL_G + G_X0,
            COL_G + G_C0,
            COL_G + G_LO1,
            COL_G + G_HI1,
            COL_G + G_X2,
            COL_G + G_LO3,
            COL_G + G_HI3,
            COL_OBUF,
            COL_IN_B,
            COL_OUT_B,
        ];
        for &col in &sample_cols {
            let mut bad = traces.clone();
            // Pick a row where `col` is active (row 15 for obuf/out_b of comp 0,
            // row 16 = comp 1 row 0 for state/msg/G-lanes/active input byte).
            let target_row = if col == COL_OBUF || col == COL_OUT_B {
                15
            } else {
                16
            };
            bad[0].values[target_row * MAIN_WIDTH + col] += Val::ONE;
            assert!(
                check_standalone_relations(&defs, &bad, &claims, &expected_bridge).is_err(),
                "tampered col {col} at row {target_row} must be rejected"
            );
        }
        // Also tamper a finalization output byte on row 14 (comp 0).
        let mut bad_fin = traces;
        bad_fin[0].values[14 * MAIN_WIDTH + COL_FIN_OUT] += Val::ONE;
        assert!(
            check_standalone_relations(&defs, &bad_fin, &claims, &expected_bridge).is_err(),
            "tampered finalization output must be rejected"
        );
    }

    #[test]
    fn blake3_air_plonkish_end_to_end_prove_and_verify() {
        let mut b = CircuitBuilder::<Val>::new();
        b.enable_blake3_air();
        let bytes = ByteGadgets::new(&mut b);
        let input: Vec<_> = (0..130)
            .map(|i| bytes.input(&mut b, &format!("b{i}")))
            .collect();
        let d1 = blake3_domain(&mut b, &bytes, Blake3Domain::MerkleLeaf, &input);
        let d2 = blake3_domain(&mut b, &bytes, Blake3Domain::MerkleCompress, &d1);
        for byte in d2 {
            b.expose_public(byte.value());
        }
        let compiled = b
            .finish()
            .lower_to_multi_stark_sharded(Val::from_u8(107), 1 << 16)
            .unwrap()
            .merge_table_traces(1 << 16)
            .unwrap();
        assert!(compiled.is_blake3_air());
        let defs = compiled.circuit_inputs();
        let cfg = GoldilocksBlake3V6Config::new(
            CommitmentParameters {
                log_blowup: 2,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 20,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
        );
        let (system, key) = System::new(cfg, defs);

        let msg: Vec<u8> = (0..130)
            .map(|i| u8::try_from((i * 11 + 3) % 256).unwrap())
            .collect();
        let mid = Blake3Domain::MerkleLeaf.hash_bytes(&msg);
        let expected = Blake3Domain::MerkleCompress.hash_bytes(&mid);

        let mut w = compiled.witness();
        for (wire, &byte) in input.iter().zip(&msg) {
            w.set(wire.value(), Val::from_u8(byte)).unwrap();
        }
        let assignment = w.generate().unwrap();
        assert_eq!(assignment.public_values(), expected.map(Val::from_u8));
        let traces = compiled.traces(&assignment).unwrap();
        let claims = compiled.claims(&expected.map(Val::from_u8)).unwrap();
        let refs: Vec<_> = claims.iter().map(Vec::as_slice).collect();
        let proof = system.prove_multiple_claims(
            &key,
            &refs,
            SystemWitness::from_stage_1(traces, &system),
        );
        system.verify_multiple_claims(&refs, &proof).unwrap();
    }
}
