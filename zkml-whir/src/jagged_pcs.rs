//! Jagged PCS (`ePrint 2025/917`) Adapter over `CertiWHIR`.
//!
//! Stacks heterogeneous unequal-height ML tensors & `254–512`-row lookup tables
//! (`Fp8QuireLut`, `int8_range`, `zkAttn exp`, projection weights, etc.) contiguously
//! into ONE power-of-2 `CertiWHIR` dense oracle (`64 B` root `C_dense`) with **ZERO
//! inter-table padding waste**, reducing arbitrary multi-table MLE evaluations
//! `(f̃_0(z^{(0)}), ..., f̃_{T-1}(z^{(T-1)}))` to ONE single dense `CertiWHIR` evaluation
//! via a degree-2 sparse indicator sumcheck and an `O(T · log N_dense)` 4-state
//! `(carry, le)` branching-program verifier!

use p3_field::PrimeCharacteristicRing;
use rayon::prelude::*;
use whir_prover::field_ext5::{
    Digest64, EXT5_BYTES, Ext5, Val, digest64_to_bytes, ext5_from_base, ext5_from_le_bytes,
    ext5_to_le_bytes,
};
use whir_prover::sumcheck::{
    degree2_round_coeffs, eq_table, eval_quad, fold_lsb_once, mle_eval_base, observe_sumcheck_quad,
};
use whir_prover::transcript::{WhirChallenger, WhirDomain};
use whir_prover::whir::WhirParams;
use whir_prover::wire::WireError;

use crate::weight_commit::{
    SecurityPreset, WeightCommitment, ml_whir_params, verify_open_weight_mle,
};

/// 4-byte wire header for Jagged PCS (`ePrint 2025/917`) reduction over `CertiWHIR`.
pub const HEADER_JAGGED_PCS: [u8; 4] = [0xF9, 0x0B, 0x00, 0x06];

/// Layout descriptor for `T` heterogeneous tables packed contiguously into one
/// power-of-2 dense oracle (`2^log_dense`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JaggedLayout {
    /// Exact non-zero heights `[h_0, ..., h_{T-1}]` (arbitrary non-powers-of-2 allowed!).
    pub heights: Vec<usize>,
    /// Cumulative start offsets `[t_0 = 0, t_1 = h_0, ..., t_{T-1}]`.
    pub offsets: Vec<usize>,
    /// Total unpadded element count `Σ h_i`.
    pub total_len: usize,
    /// Log dense oracle length `log_dense >= ceil(log2(total_len))` (min `6` for WHIR).
    pub log_dense: usize,
}

impl JaggedLayout {
    /// Constructs and validates a contiguous zero-inter-table-padding `JaggedLayout`.
    pub fn from_heights(heights: Vec<usize>) -> Result<Self, WireError> {
        if heights.is_empty() {
            return Err(WireError::InvalidParams("jagged layout has zero tables"));
        }
        let mut offsets = Vec::with_capacity(heights.len());
        let mut total = 0usize;
        for &h in &heights {
            if h == 0 {
                return Err(WireError::InvalidParams("jagged table height must be >= 1"));
            }
            offsets.push(total);
            total = total
                .checked_add(h)
                .ok_or(WireError::InvalidParams("jagged total_len overflow"))?;
        }
        let min_log = total.next_power_of_two().trailing_zeros() as usize;
        let log_dense = min_log.max(6);
        Ok(Self {
            heights,
            offsets,
            total_len: total,
            log_dense,
        })
    }

    /// Number of bits required to index rows of table `i`: `ceil(log2(max(h_i, 1)))`.
    #[inline]
    pub fn table_log_height(&self, i: usize) -> usize {
        self.heights[i]
            .next_power_of_two()
            .trailing_zeros() as usize
    }

    /// Compares total dense cells `2^log_dense` against naive rectangular stacking
    /// (`T * max_i(next_pow2(h_i))`) and per-table power-of-2 padding (`Σ next_pow2(h_i)`).
    pub fn padding_comparison(&self) -> (usize, usize, usize) {
        let jagged_cells = 1usize << self.log_dense;
        let sum_pow2: usize = self.heights.iter().map(|&h| h.next_power_of_two()).sum();
        let max_pow2 = self
            .heights
            .iter()
            .map(|&h| h.next_power_of_two())
            .max()
            .unwrap_or(1);
        let rect_cells = self.heights.len() * max_pow2;
        (jagged_cells, sum_pow2, rect_cells)
    }
}

/// Exact `O(m_dense)` 4-state `(carry, le)` branching-program evaluator for one
/// contiguous jagged piece occupying `[offset, offset + height)` inside `{0, ..., 2^m_dense - 1}`:
///
/// Computes:
/// `jagged_piece_eval(r_dense, z_table, offset, height) = Σ_{r=0}^{height-1} eq(z_table, r) * eq(r_dense, offset + r)`
///
/// where `z_table` is implicitly zero-padded from `z_table.len()` to `r_dense.len()`
/// (so `r >= 2^{z_table.len()}` contributes `0`), for ALL `1 <= height <= 2^m_dense`
/// and `offset + height <= 2^m_dense` with ZERO special cases!
///
/// Matches `Cryptix.CertiWHIR.Zkml.JaggedPcs.jaggedPieceEval` **bit-for-bit**.
pub fn jagged_piece_eval(
    r_dense: &[Ext5],
    z_table: &[Ext5],
    offset: usize,
    height: usize,
) -> Ext5 {
    let m = r_dense.len();
    assert!(height >= 1);
    assert!(offset + height <= (1usize << m));
    assert!(z_table.len() <= m);
    let upper = height - 1;
    // dp[carry][le] for carry ∈ {0, 1}, le ∈ {0, 1}.
    // At bit 0 (empty prefix): carry = 0, 0 <= 0 => le = 1.
    let mut dp = [[Ext5::ZERO; 2]; 2];
    dp[0][1] = Ext5::ONE;

    for (j, &x_j) in r_dense.iter().enumerate() {
        let t_j = (offset >> j) & 1;
        let u_j = (upper >> j) & 1;
        let z_j = if j < z_table.len() {
            z_table[j]
        } else {
            Ext5::ZERO
        };
        let wz = [Ext5::ONE - z_j, z_j];
        let wx = [Ext5::ONE - x_j, x_j];

        let mut next = [[Ext5::ZERO; 2]; 2];
        for (b, &w_b) in wz.iter().enumerate() {
            for (carry, dp_carry) in dp.iter().enumerate() {
                let sum = t_j + b + carry;
                let k_j = sum & 1;
                let next_carry = sum >> 1;
                let factor = w_b * wx[k_j];
                for (le, &cur) in dp_carry.iter().enumerate() {
                    if cur == Ext5::ZERO {
                        continue;
                    }
                    let next_le = if b < u_j {
                        1
                    } else if b > u_j {
                        0
                    } else {
                        le
                    };
                    next[next_carry][next_le] += cur * factor;
                }
            }
        }
        dp = next;
    }
    // Because `offset + upper < 2^m`, every valid `r <= upper` has final carry = 0.
    dp[0][1]
}

/// Offline `CertiWHIR` commitment to a heterogeneous stack of `T` unequal-height tables
/// packed contiguously into ONE dense power-of-2 oracle (`64 B` root `C_dense`).
#[derive(Clone)]
pub struct JaggedCommitment {
    pub layout: JaggedLayout,
    pub tables: Vec<Vec<Val>>,
    pub dense_comm: WeightCommitment,
}

impl JaggedCommitment {
    /// Packs `tables` (arbitrary non-power-of-2 heights `h_i >= 1`) into one dense
    /// `2^log_dense` vector (zero inter-table padding!) and commits ONCE via `CertiWHIR`.
    pub fn commit(
        tables: Vec<Vec<Val>>,
        preset: SecurityPreset,
        use_cut_tree: bool,
    ) -> Result<Self, WireError> {
        let heights: Vec<usize> = tables.iter().map(Vec::len).collect();
        let layout = JaggedLayout::from_heights(heights)?;
        let dense_len = 1usize << layout.log_dense;
        let mut dense = vec![Val::ZERO; dense_len];
        for (i, tbl) in tables.iter().enumerate() {
            let off = layout.offsets[i];
            dense[off..off + tbl.len()].copy_from_slice(tbl);
        }
        let params = ml_whir_params(layout.log_dense, 1, preset);
        let dense_comm = WeightCommitment::commit_vector(params, dense, use_cut_tree);
        Ok(Self {
            layout,
            tables,
            dense_comm,
        })
    }

    #[inline]
    pub fn root(&self) -> Digest64 {
        self.dense_comm.root()
    }

    #[inline]
    pub fn params(&self) -> &WhirParams {
        self.dense_comm.params()
    }

    /// Evaluates table `i`'s zero-extended multilinear extension `f̃_i(z_i)` directly.
    pub fn eval_table_mle(&self, table_idx: usize, z_i: &[Ext5]) -> Ext5 {
        let log_h = self.layout.table_log_height(table_idx);
        assert_eq!(z_i.len(), log_h);
        let mut padded = vec![Val::ZERO; 1usize << log_h];
        padded[..self.tables[table_idx].len()].copy_from_slice(&self.tables[table_idx]);
        mle_eval_base(&padded, z_i)
    }
}

/// One table evaluation claim `(z_i, v_i = f̃_i(z_i))` in a batched Jagged PCS opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JaggedEvalClaim {
    pub point: Vec<Ext5>,
    pub value: Ext5,
}

/// Serialized Jagged PCS opening proof + verified reduced dense evaluation metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JaggedEvalProof {
    pub bytes: Vec<u8>,
    pub lambda: Ext5,
    pub r_dense: Vec<Ext5>,
    pub q_eval: Ext5,
    pub v_dense: Ext5,
}

/// Size and timing breakdown for a Jagged PCS opening proof.
#[derive(Clone, Debug, Default)]
pub struct JaggedProofStats {
    pub num_tables: usize,
    pub total_unpadded_elems: usize,
    pub dense_oracle_len: usize,
    pub sum_pow2_baseline_len: usize,
    pub rect_baseline_len: usize,
    pub total_bytes: usize,
    pub sumcheck_bytes: usize,
    pub whir_bytes: usize,
    pub q_build_ms: f64,
    pub sumcheck_ms: f64,
    pub whir_open_ms: f64,
    pub total_prove_ms: f64,
}

fn jagged_init_seed(
    layout: &JaggedLayout,
    root_dense: &Digest64,
    claims: &[JaggedEvalClaim],
) -> [u8; 64] {
    let mut buf = Vec::new();
    buf.extend_from_slice(&HEADER_JAGGED_PCS);
    buf.extend_from_slice(&(layout.log_dense as u64).to_le_bytes());
    buf.extend_from_slice(&(layout.heights.len() as u64).to_le_bytes());
    for &h in &layout.heights {
        buf.extend_from_slice(&(h as u64).to_le_bytes());
    }
    buf.extend_from_slice(&digest64_to_bytes(root_dense));
    for c in claims {
        buf.extend_from_slice(&(c.point.len() as u64).to_le_bytes());
        for &z in &c.point {
            buf.extend_from_slice(&ext5_to_le_bytes(z));
        }
        buf.extend_from_slice(&ext5_to_le_bytes(c.value));
    }
    WhirDomain::TxInit.hash_bytes(&buf)
}

/// Proves multi-table MLE evaluation claims `(f̃_0(z^{(0)}) = v_0, ..., f̃_{T-1}(z^{(T-1)}) = v_{T-1})`
/// against a single dense `CertiWHIR` commitment `C_dense` via Jagged PCS (`ePrint 2025/917`).
pub fn prove_jagged_eval(
    comm: &JaggedCommitment,
    points: &[Vec<Ext5>],
    use_cut_tree: bool,
) -> Result<(Vec<JaggedEvalClaim>, JaggedEvalProof, JaggedProofStats), WireError> {
    let t_total = std::time::Instant::now();
    let num_tables = comm.layout.heights.len();
    if points.len() != num_tables {
        return Err(WireError::InvalidParams("jagged points count != num_tables"));
    }
    let mut claims = Vec::with_capacity(num_tables);
    for (i, pt) in points.iter().enumerate() {
        if pt.len() != comm.layout.table_log_height(i) {
            return Err(WireError::InvalidParams("jagged point length != ceil(log2(h_i))"));
        }
        let val = comm.eval_table_mle(i, pt);
        claims.push(JaggedEvalClaim {
            point: pt.clone(),
            value: val,
        });
    }

    let root_dense = comm.root();
    let seed = jagged_init_seed(&comm.layout, &root_dense, &claims);
    let mut ch = WhirChallenger::new(&seed);
    let lambda = ch.sample_ext5();

    let t_q = std::time::Instant::now();
    let dense_len = 1usize << comm.layout.log_dense;
    let mut q_hat = vec![Ext5::ZERO; dense_len];
    let mut claim = Ext5::ZERO;
    let mut lam_pow = Ext5::ONE;
    for (i, c) in claims.iter().enumerate() {
        claim += lam_pow * c.value;
        let eq_i = eq_table(&c.point);
        let off = comm.layout.offsets[i];
        let h_i = comm.layout.heights[i];
        for r in 0..h_i {
            q_hat[off + r] = lam_pow * eq_i[r];
        }
        lam_pow *= lambda;
    }
    let p_dense: Vec<Ext5> = comm
        .dense_comm
        .padded_values()
        .par_iter()
        .map(|&v| ext5_from_base(v))
        .collect();
    let q_build_ms = t_q.elapsed().as_secs_f64() * 1000.0;

    let mut out = Vec::new();
    out.extend_from_slice(&HEADER_JAGGED_PCS);

    let t_sc = std::time::Instant::now();
    let mut cur_q = q_hat;
    let mut cur_p = p_dense;
    let mut r_dense = Vec::with_capacity(comm.layout.log_dense);
    for _ in 0..comm.layout.log_dense {
        let (c0, c1, c2) = degree2_round_coeffs(&cur_q, &cur_p, claim);
        out.extend_from_slice(&ext5_to_le_bytes(c0));
        out.extend_from_slice(&ext5_to_le_bytes(c2));
        observe_sumcheck_quad(&mut ch, c0, c2);
        let alpha = ch.sample_ext5();
        claim = eval_quad(c0, c1, c2, alpha);
        cur_q = fold_lsb_once(&cur_q, alpha);
        cur_p = fold_lsb_once(&cur_p, alpha);
        r_dense.push(alpha);
    }
    let q_eval = cur_q[0];
    let v_dense = cur_p[0];
    let sumcheck_ms = t_sc.elapsed().as_secs_f64() * 1000.0;

    // Cross-check prover `q_eval` against sublinear `O(T · log N)` branching program!
    let mut q_bp = Ext5::ZERO;
    let mut lp = Ext5::ONE;
    for (i, c) in claims.iter().enumerate() {
        q_bp += lp * jagged_piece_eval(&r_dense, &c.point, comm.layout.offsets[i], comm.layout.heights[i]);
        lp *= lambda;
    }
    assert_eq!(q_eval, q_bp, "Jagged branching-program evaluator mismatch!");
    assert_eq!(q_eval * v_dense, claim, "Jagged sumcheck terminal mismatch!");

    out.extend_from_slice(&ext5_to_le_bytes(v_dense));
    let sumcheck_bytes = out.len();

    let (whir_proof, opened_v_dense, open_stats) =
        comm.dense_comm.open_weight_mle(&r_dense, use_cut_tree);
    assert_eq!(opened_v_dense, v_dense);
    out.extend_from_slice(&(whir_proof.len() as u32).to_le_bytes());
    out.extend_from_slice(&whir_proof);

    let (jagged_cells, sum_pow2, rect_cells) = comm.layout.padding_comparison();
    let stats = JaggedProofStats {
        num_tables,
        total_unpadded_elems: comm.layout.total_len,
        dense_oracle_len: jagged_cells,
        sum_pow2_baseline_len: sum_pow2,
        rect_baseline_len: rect_cells,
        total_bytes: out.len(),
        sumcheck_bytes,
        whir_bytes: whir_proof.len(),
        q_build_ms,
        sumcheck_ms,
        whir_open_ms: open_stats.prove_ms,
        total_prove_ms: t_total.elapsed().as_secs_f64() * 1000.0,
    };
    let proof = JaggedEvalProof {
        bytes: out,
        lambda,
        r_dense,
        q_eval,
        v_dense,
    };
    Ok((claims, proof, stats))
}

/// Verifies a Jagged PCS (`ePrint 2025/917`) multi-table evaluation proof in
/// `O(T · log N_dense + CertiWHIR)` time — NEVER touching the dense table!
///
/// Matches `Cryptix.CertiWHIR.Zkml.JaggedPcs.verifyJaggedEval` **bit-for-bit**.
pub fn verify_jagged_eval(
    params: &WhirParams,
    layout: &JaggedLayout,
    root_dense: &Digest64,
    claims: &[JaggedEvalClaim],
    proof_bytes: &[u8],
) -> Result<JaggedEvalProof, WireError> {
    if params.num_cols != 1 || params.log_n != layout.log_dense {
        return Err(WireError::InvalidParams("jagged WhirParams mismatch"));
    }
    let num_tables = layout.heights.len();
    if claims.len() != num_tables || num_tables == 0 {
        return Err(WireError::InvalidParams("jagged claims count mismatch"));
    }
    // Validate layout integrity fail-closed (even if constructed manually).
    let mut expected_off = 0usize;
    for (i, c) in claims.iter().enumerate() {
        let h_i = layout.heights[i];
        if h_i == 0 || layout.offsets[i] != expected_off {
            return Err(WireError::InvalidParams("invalid jagged layout offsets/heights"));
        }
        if c.point.len() != layout.table_log_height(i) {
            return Err(WireError::InvalidParams("jagged claim point length mismatch"));
        }
        expected_off = expected_off
            .checked_add(h_i)
            .ok_or(WireError::InvalidParams("jagged layout overflow"))?;
    }
    if expected_off != layout.total_len || expected_off > (1usize << layout.log_dense) {
        return Err(WireError::InvalidParams("jagged total_len exceeds dense oracle"));
    }

    if proof_bytes.len() < 4 {
        return Err(WireError::TruncatedHeader);
    }
    let header: [u8; 4] = proof_bytes[0..4].try_into().unwrap();
    if header != HEADER_JAGGED_PCS {
        return Err(WireError::InvalidHeader {
            expected: HEADER_JAGGED_PCS,
            got: header,
        });
    }
    let mut pos = 4usize;
    let read_ext5 = |buf: &[u8], p: &mut usize| -> Result<Ext5, WireError> {
        let end = p.checked_add(EXT5_BYTES).ok_or(WireError::ProofExhausted)?;
        if end > buf.len() {
            return Err(WireError::ProofExhausted);
        }
        let val = ext5_from_le_bytes(buf[*p..end].try_into().unwrap())?;
        *p = end;
        Ok(val)
    };

    let seed = jagged_init_seed(layout, root_dense, claims);
    let mut ch = WhirChallenger::new(&seed);
    let lambda = ch.sample_ext5();

    let mut claim = Ext5::ZERO;
    let mut lp = Ext5::ONE;
    for c in claims {
        claim += lp * c.value;
        lp *= lambda;
    }

    let mut r_dense = Vec::with_capacity(layout.log_dense);
    for _ in 0..layout.log_dense {
        let c0 = read_ext5(proof_bytes, &mut pos)?;
        let c2 = read_ext5(proof_bytes, &mut pos)?;
        let c1 = claim - (c0 + c0) - c2;
        observe_sumcheck_quad(&mut ch, c0, c2);
        let alpha = ch.sample_ext5();
        claim = eval_quad(c0, c1, c2, alpha);
        r_dense.push(alpha);
    }

    let v_dense = read_ext5(proof_bytes, &mut pos)?;
    let mut q_eval = Ext5::ZERO;
    let mut lp2 = Ext5::ONE;
    for (i, c) in claims.iter().enumerate() {
        q_eval += lp2 * jagged_piece_eval(&r_dense, &c.point, layout.offsets[i], layout.heights[i]);
        lp2 *= lambda;
    }
    if q_eval * v_dense != claim {
        return Err(WireError::TerminalMismatch);
    }

    let len_end = pos.checked_add(4).ok_or(WireError::ProofExhausted)?;
    if len_end > proof_bytes.len() {
        return Err(WireError::ProofExhausted);
    }
    let whir_len = u32::from_le_bytes(proof_bytes[pos..len_end].try_into().unwrap()) as usize;
    pos = len_end;
    let whir_end = pos.checked_add(whir_len).ok_or(WireError::ProofExhausted)?;
    if whir_end > proof_bytes.len() {
        return Err(WireError::ProofExhausted);
    }
    if whir_end != proof_bytes.len() {
        return Err(WireError::TrailingBytes(proof_bytes.len() - whir_end));
    }
    let whir_proof = &proof_bytes[pos..whir_end];

    verify_open_weight_mle(params, root_dense, &r_dense, v_dense, whir_proof)?;

    Ok(JaggedEvalProof {
        bytes: proof_bytes.to_vec(),
        lambda,
        r_dense,
        q_eval,
        v_dense,
    })
}
