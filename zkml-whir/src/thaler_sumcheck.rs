//! Degree-2 Thaler Matmul Sumcheck + Batched `Q, K, V` Multi-Matmul over
//! offline non-depleting `CertiWHIR` RS Weight MLE commitments (`C_W`).
//!
//! Proves `C̃(r2, r1) = Σ_{k ∈ {0,1}^{log K}} Ã(k, r1) · W̃(r2, k)` in
//! `MK + KN + 2K` `Goldilocks^5` operations with **ZERO intermediate AIR witness
//! commitment**, opening `W̃(r2, r_k)` directly against offline `C_W`:
//! - **Open-Weight Mode (`HEADER_THALER_OPEN = [0xF9, 0x08, 0x00, 0x06]`):**
//!   Direct `CertiWHIR` opening of `W̃(r2 || r_k)` against `C_W`.
//! - **Private-Weight Blinded `ZOOK` Mode (`HEADER_THALER_PRIVATE = [0xF9, 0x09, 0x00, 0x06]`):**
//!   Commits a fresh per-query masking oracle `C_M` + cross-term `δ = Σ_k Ã(k, r1) M̃(r2, k)`
//!   strictly BEFORE squeezing `ρ`, then runs degree-2 Thaler sumcheck on `W + ρ · M`,
//!   verifying ONLY `u_W = W̃(r2 || r_k) + ρ · M̃(r2 || r_k)` (`tvDist = 0` for `ρ != 0`,
//!   zero linear-algebra recovery of `W` across ∞ queries!).
//! - **Batched `Q, K, V` Multi-Matmul (`HEADER_THALER_BATCHED = [0xF9, 0x0A, 0x00, 0x06]`):**
//!   Folds shared activation `X` **ONCE**, combines `L` weight matrices (`Q, K, V` or
//!   FFN `gate, up`) under random `γ`, runs **ONE** `log K`-round degree-2 sumcheck,
//!   and verifies all `L` weight evaluations in **ONE** `< 500 KiB` `CertiWHIR` proof!

use p3_field::PrimeCharacteristicRing;
use rayon::prelude::*;
use whir_prover::field_ext5::{
    DIGEST64_BYTES, Digest64, EXT5_BYTES, Ext5, Val, bytes_to_digest64, digest64_to_bytes,
    ext5_from_base, ext5_from_le_bytes, ext5_to_le_bytes, val_to_le_bytes,
};
use whir_prover::sumcheck::{degree2_round_coeffs, eq_table, eval_quad, fold_lsb_once, mle_eval_base, observe_sumcheck_quad};
use whir_prover::transcript::{WhirChallenger, WhirDomain};
use whir_prover::whir::WhirParams;
use whir_prover::wire::WireError;

use crate::b2m16::{b2m16_root, pad_matrix_row_major};
use crate::weight_commit::{
    MultiWeightCommitment, PrivateWeightMaskOracle, WeightCommitment, verify_open_weight_mle,
    verify_open_weight_multi_mle, verify_private_weight_zook,
};

/// 4-byte wire header for open-weight degree-2 Thaler matmul sumcheck.
pub const HEADER_THALER_OPEN: [u8; 4] = [0xF9, 0x08, 0x00, 0x06];

/// 4-byte wire header for private-weight `ZOOK`-blinded degree-2 Thaler matmul sumcheck.
pub const HEADER_THALER_PRIVATE: [u8; 4] = [0xF9, 0x09, 0x00, 0x06];

/// 4-byte wire header for batched multi-matmul (`Q, K, V = X W_{Q,K,V}`) sumcheck.
pub const HEADER_THALER_BATCHED: [u8; 4] = [0xF9, 0x0A, 0x00, 0x06];

/// Canonical `B2M16` digest of a row-major `Val` slice (8 canonical LE bytes per element).
pub fn b2m16_vals_digest(vals: &[Val]) -> Digest64 {
    let mut bytes = Vec::with_capacity(vals.len() * 8);
    for &v in vals {
        bytes.extend_from_slice(&val_to_le_bytes(v));
    }
    b2m16_root(&bytes)
}

/// Computes exact matrix multiplication `C = A * W` over Goldilocks `Val`
/// (`A`: `m × k`, `W`: `k × n`, `C`: `m × n`, row-major).
///
/// For `INT8` (`K <= 2^47`) and OCP `FP8 E4M3FN` scaled by `2^9` (`K <= 2^27`),
/// single-limb Goldilocks accumulation is 100% exact with zero wraparound.
pub fn compute_matmul_goldilocks(a: &[Val], w: &[Val], m: usize, k: usize, n: usize) -> Vec<Val> {
    assert_eq!(a.len(), m * k);
    assert_eq!(w.len(), k * n);
    let mut c = vec![Val::ZERO; m * n];
    c.par_chunks_mut(n).enumerate().for_each(|(i, c_row)| {
        let a_row = &a[i * k..(i + 1) * k];
        for kk in 0..k {
            let aik = a_row[kk];
            if aik == Val::ZERO {
                continue;
            }
            let w_row = &w[kk * n..(kk + 1) * n];
            for j in 0..n {
                c_row[j] += aik * w_row[j];
            }
        }
    });
    c
}

/// Folds rows of `A` (`2^log_m × 2^log_k`, row-major) with `eq_r1`:
/// `a[k] = Σ_{i=0}^{M-1} eq_r1[i] * A[i, k]` in `M * K` base-by-`Ext5` ops.
pub fn fold_rows_eq_base(a_padded: &[Val], log_m: usize, log_k: usize, eq_r1: &[Ext5]) -> Vec<Ext5> {
    let m = 1usize << log_m;
    let k = 1usize << log_k;
    assert_eq!(a_padded.len(), m * k);
    assert_eq!(eq_r1.len(), m);
    (0..k)
        .into_par_iter()
        .map(|kk| {
            let mut acc = Ext5::ZERO;
            for i in 0..m {
                let v = a_padded[i * k + kk];
                if v != Val::ZERO {
                    acc += eq_r1[i] * ext5_from_base(v);
                }
            }
            acc
        })
        .collect()
}

/// Folds columns of `W` (`2^log_k × 2^log_n`, row-major) with `eq_r2`:
/// `b[k] = Σ_{j=0}^{N-1} W[k, j] * eq_r2[j]` in `K * N` base-by-`Ext5` ops.
pub fn fold_cols_eq_base(w_padded: &[Val], log_k: usize, log_n: usize, eq_r2: &[Ext5]) -> Vec<Ext5> {
    let k = 1usize << log_k;
    let n = 1usize << log_n;
    assert_eq!(w_padded.len(), k * n);
    assert_eq!(eq_r2.len(), n);
    (0..k)
        .into_par_iter()
        .map(|kk| {
            let row = &w_padded[kk * n..(kk + 1) * n];
            let mut acc = Ext5::ZERO;
            for j in 0..n {
                let v = row[j];
                if v != Val::ZERO {
                    acc += ext5_from_base(v) * eq_r2[j];
                }
            }
            acc
        })
        .collect()
}

/// Folds columns of an `Ext5` matrix `M` (`2^log_k × 2^log_n`, row-major) with `eq_r2`.
fn fold_cols_eq_ext5(m_padded: &[Ext5], log_k: usize, log_n: usize, eq_r2: &[Ext5]) -> Vec<Ext5> {
    let k = 1usize << log_k;
    let n = 1usize << log_n;
    assert_eq!(m_padded.len(), k * n);
    assert_eq!(eq_r2.len(), n);
    (0..k)
        .into_par_iter()
        .map(|kk| {
            let row = &m_padded[kk * n..(kk + 1) * n];
            let mut acc = Ext5::ZERO;
            for j in 0..n {
                acc += row[j] * eq_r2[j];
            }
            acc
        })
        .collect()
}

/// Performance breakdown for a single Thaler matmul sumcheck proof.
#[derive(Clone, Debug, Default)]
pub struct ThalerMatmulStats {
    pub total_bytes: usize,
    pub sumcheck_bytes: usize,
    pub whir_bytes: usize,
    pub fold_ms: f64,
    pub sumcheck_ms: f64,
    pub whir_open_ms: f64,
    pub total_prove_ms: f64,
}

/// Performance breakdown for a batched multi-matmul (`Q, K, V`) proof.
#[derive(Clone, Debug, Default)]
pub struct BatchedMatmulStats {
    pub num_matrices: usize,
    pub total_bytes: usize,
    pub sumcheck_bytes: usize,
    pub whir_bytes: usize,
    pub fold_ms: f64,
    pub sumcheck_ms: f64,
    pub whir_open_ms: f64,
    pub total_prove_ms: f64,
}

/// Verified claim summary returned by `verify_thaler_matmul_open_claims`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenMatmulProof {
    pub bytes: Vec<u8>,
    pub r1: Vec<Ext5>,
    pub r2: Vec<Ext5>,
    pub r_k: Vec<Ext5>,
    pub v_c: Ext5,
    pub v_a: Ext5,
    pub v_w: Ext5,
}

/// Verified claim summary returned by `verify_thaler_matmul_private_claims`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivateMatmulProof {
    pub bytes: Vec<u8>,
    pub root_m: Digest64,
    pub rho: Ext5,
    pub delta: Ext5,
    pub r1: Vec<Ext5>,
    pub r2: Vec<Ext5>,
    pub r_k: Vec<Ext5>,
    pub v_c: Ext5,
    pub v_a: Ext5,
    /// Blinded weight evaluation `u_W = W̃(r2 || r_k) + ρ · M̃(r2 || r_k)` (`tvDist = 0`!).
    pub u_w: Ext5,
}

/// Verified claim summary returned by `verify_batched_qkv_matmul_claims`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchedMatmulProof {
    pub bytes: Vec<u8>,
    pub r1: Vec<Ext5>,
    pub r2: Vec<Ext5>,
    pub r_k: Vec<Ext5>,
    pub batch_gamma: Ext5,
    pub v_ys: Vec<Ext5>,
    pub v_x: Ext5,
    pub v_ws: Vec<Ext5>,
}

fn thaler_init_seed(
    header: [u8; 4],
    log_m: usize,
    log_k: usize,
    log_n: usize,
    root_w: &Digest64,
    digest_a: &Digest64,
    digest_c: &Digest64,
) -> [u8; 64] {
    let mut buf = Vec::with_capacity(4 + 24 + 3 * DIGEST64_BYTES);
    buf.extend_from_slice(&header);
    buf.extend_from_slice(&(log_m as u64).to_le_bytes());
    buf.extend_from_slice(&(log_k as u64).to_le_bytes());
    buf.extend_from_slice(&(log_n as u64).to_le_bytes());
    buf.extend_from_slice(&digest64_to_bytes(root_w));
    buf.extend_from_slice(&digest64_to_bytes(digest_a));
    buf.extend_from_slice(&digest64_to_bytes(digest_c));
    WhirDomain::TxInit.hash_bytes(&buf)
}

fn batched_thaler_init_seed(
    log_m: usize,
    log_k: usize,
    log_n: usize,
    root_w_multi: &Digest64,
    digest_x: &Digest64,
    digest_ys: &[Digest64],
) -> [u8; 64] {
    let mut buf = Vec::with_capacity(4 + 32 + (2 + digest_ys.len()) * DIGEST64_BYTES);
    buf.extend_from_slice(&HEADER_THALER_BATCHED);
    buf.extend_from_slice(&(log_m as u64).to_le_bytes());
    buf.extend_from_slice(&(log_k as u64).to_le_bytes());
    buf.extend_from_slice(&(log_n as u64).to_le_bytes());
    buf.extend_from_slice(&(digest_ys.len() as u64).to_le_bytes());
    buf.extend_from_slice(&digest64_to_bytes(root_w_multi));
    buf.extend_from_slice(&digest64_to_bytes(digest_x));
    for d in digest_ys {
        buf.extend_from_slice(&digest64_to_bytes(d));
    }
    WhirDomain::TxInit.hash_bytes(&buf)
}

/// Runs `log_k` degree-2 sumcheck rounds on `(a, b)`, writing `(c0, c2)` pairs to `out`,
/// returning `(r_k, final_a, final_b, final_claim)`.
fn run_degree2_sumcheck_prover(
    mut a: Vec<Ext5>,
    mut b: Vec<Ext5>,
    mut claim: Ext5,
    log_k: usize,
    ch: &mut WhirChallenger,
    out: &mut Vec<u8>,
) -> (Vec<Ext5>, Ext5, Ext5, Ext5) {
    let mut r_k = Vec::with_capacity(log_k);
    for _ in 0..log_k {
        let (c0, c1, c2) = degree2_round_coeffs(&a, &b, claim);
        out.extend_from_slice(&ext5_to_le_bytes(c0));
        out.extend_from_slice(&ext5_to_le_bytes(c2));
        observe_sumcheck_quad(ch, c0, c2);
        let alpha = ch.sample_ext5();
        claim = eval_quad(c0, c1, c2, alpha);
        a = fold_lsb_once(&a, alpha);
        b = fold_lsb_once(&b, alpha);
        r_k.push(alpha);
    }
    assert_eq!(a.len(), 1);
    assert_eq!(b.len(), 1);
    debug_assert_eq!(a[0] * b[0], claim, "Thaler sumcheck terminal mismatch");
    (r_k, a[0], b[0], claim)
}

/// Cursor helper for deterministic canonical byte reading with fail-closed bounds checks.
struct ByteCursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> ByteCursor<'a> {
    fn new(buf: &'a [u8], expected_header: [u8; 4]) -> Result<Self, WireError> {
        if buf.len() < 4 {
            return Err(WireError::TruncatedHeader);
        }
        let got: [u8; 4] = buf[0..4].try_into().unwrap();
        if got != expected_header {
            return Err(WireError::InvalidHeader {
                expected: expected_header,
                got,
            });
        }
        Ok(Self { buf, pos: 4 })
    }

    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let end = self.pos.checked_add(n).ok_or(WireError::ProofExhausted)?;
        if end > self.buf.len() {
            return Err(WireError::ProofExhausted);
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn read_u32(&mut self) -> Result<u32, WireError> {
        Ok(u32::from_le_bytes(self.read_bytes(4)?.try_into().unwrap()))
    }

    fn read_digest64(&mut self) -> Result<Digest64, WireError> {
        Ok(bytes_to_digest64(
            self.read_bytes(DIGEST64_BYTES)?.try_into().unwrap(),
        ))
    }

    fn read_ext5(&mut self) -> Result<Ext5, WireError> {
        ext5_from_le_bytes(self.read_bytes(EXT5_BYTES)?.try_into().unwrap())
    }

    fn finish(self) -> Result<(), WireError> {
        if self.pos != self.buf.len() {
            return Err(WireError::TrailingBytes(self.buf.len() - self.pos));
        }
        Ok(())
    }
}

/// Pads `w_point = r2 ++ r_k` with zero MSB coordinates if `params.log_n > log_k + log_n`
/// (only occurs for tiny matrices with `log_k + log_n < 6`).
fn pad_weight_eval_point(r2: &[Ext5], r_k: &[Ext5], target_log_n: usize) -> Vec<Ext5> {
    let mut pt = Vec::with_capacity(target_log_n);
    pt.extend_from_slice(r2);
    pt.extend_from_slice(r_k);
    assert!(pt.len() <= target_log_n);
    pt.resize(target_log_n, Ext5::ZERO);
    pt
}

/* ============================================================================
 * 1. Open-Weight Degree-2 Thaler Matmul Sumcheck
 * ============================================================================ */

/// Proves `C = A * W` (`A`: `m × k`, `W`: committed offline as `C_W`, `C`: `m × n`)
/// via degree-2 Thaler matmul sumcheck (`MK + KN + 2K` `Fp^5` ops, ZERO intermediate AIR
/// commitment) + direct `CertiWHIR` opening against offline `C_W`.
pub fn prove_thaler_matmul_open(
    a_raw: &[Val],
    w_comm: &WeightCommitment,
    c_raw: &[Val],
    m: usize,
    k: usize,
    n: usize,
    use_cut_tree: bool,
) -> (OpenMatmulProof, ThalerMatmulStats) {
    let t_total = std::time::Instant::now();
    assert_eq!(w_comm.rows, k);
    assert_eq!(w_comm.cols, n);
    let (a_pad, log_m, log_k) = pad_matrix_row_major(a_raw, m, k);
    let (c_pad, log_m_c, log_n) = pad_matrix_row_major(c_raw, m, n);
    assert_eq!(log_m, log_m_c);
    assert_eq!(log_k, w_comm.log_rows);
    assert_eq!(log_n, w_comm.log_cols);

    let root_w = w_comm.root();
    let digest_a = b2m16_vals_digest(&a_pad);
    let digest_c = b2m16_vals_digest(&c_pad);

    let seed = thaler_init_seed(
        HEADER_THALER_OPEN,
        log_m,
        log_k,
        log_n,
        &root_w,
        &digest_a,
        &digest_c,
    );
    let mut ch = WhirChallenger::new(&seed);
    let r1 = ch.sample_ext5_vec(log_m);
    let r2 = ch.sample_ext5_vec(log_n);

    let t_fold = std::time::Instant::now();
    let eq_r1 = eq_table(&r1);
    let eq_r2 = eq_table(&r2);
    let a_fold = fold_rows_eq_base(&a_pad, log_m, log_k, &eq_r1);
    let w_slice = &w_comm.padded_values()[..(1usize << (log_k + log_n))];
    let b_fold = fold_cols_eq_base(w_slice, log_k, log_n, &eq_r2);
    // Compute `v_c = C̃(r2 || r1)` directly from `c_pad` using `eq_r1, eq_r2` (`MN` ops).
    let m_pad = 1usize << log_m;
    let n_pad = 1usize << log_n;
    let v_c: Ext5 = (0..m_pad)
        .into_par_iter()
        .map(|i| {
            let row = &c_pad[i * n_pad..(i + 1) * n_pad];
            let mut row_dot = Ext5::ZERO;
            for j in 0..n_pad {
                if row[j] != Val::ZERO {
                    row_dot += ext5_from_base(row[j]) * eq_r2[j];
                }
            }
            eq_r1[i] * row_dot
        })
        .reduce(|| Ext5::ZERO, |x, y| x + y);
    let fold_ms = t_fold.elapsed().as_secs_f64() * 1000.0;

    let mut out = Vec::new();
    out.extend_from_slice(&HEADER_THALER_OPEN);
    out.extend_from_slice(&ext5_to_le_bytes(v_c));
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_c);

    let t_sc = std::time::Instant::now();
    let (r_k, v_a, v_w, _claim_fin) =
        run_degree2_sumcheck_prover(a_fold, b_fold, v_c, log_k, &mut ch, &mut out);
    let sumcheck_ms = t_sc.elapsed().as_secs_f64() * 1000.0;

    out.extend_from_slice(&ext5_to_le_bytes(v_a));
    out.extend_from_slice(&ext5_to_le_bytes(v_w));
    let sumcheck_bytes = out.len();

    let w_eval_pt = pad_weight_eval_point(&r2, &r_k, w_comm.params().log_n);
    let (whir_proof, opened_v_w, open_stats) = w_comm.open_weight_mle(&w_eval_pt, use_cut_tree);
    assert_eq!(opened_v_w, v_w, "Thaler sumcheck v_w != CertiWHIR opened v_w");

    out.extend_from_slice(&(whir_proof.len() as u32).to_le_bytes());
    out.extend_from_slice(&whir_proof);

    let stats = ThalerMatmulStats {
        total_bytes: out.len(),
        sumcheck_bytes,
        whir_bytes: whir_proof.len(),
        fold_ms,
        sumcheck_ms,
        whir_open_ms: open_stats.prove_ms,
        total_prove_ms: t_total.elapsed().as_secs_f64() * 1000.0,
    };
    let proof = OpenMatmulProof {
        bytes: out,
        r1,
        r2,
        r_k,
        v_c,
        v_a,
        v_w,
    };
    (proof, stats)
}

/// Claim-level sublinear verifier for Open-Weight Thaler Matmul Sumcheck
/// (`O(log K + CertiWHIR)` — never touches the weight matrix `W`!).
///
/// Matches `Cryptix.CertiWHIR.Zkml.ThalerSumcheck.verifyThalerOpen` **bit-for-bit**.
#[allow(clippy::too_many_arguments)]
pub fn verify_thaler_matmul_open_claims(
    w_params: &WhirParams,
    log_m: usize,
    log_k: usize,
    log_n: usize,
    root_w: &Digest64,
    digest_a: &Digest64,
    digest_c: &Digest64,
    proof_bytes: &[u8],
) -> Result<OpenMatmulProof, WireError> {
    if log_k + log_n > w_params.log_n || w_params.num_cols != 1 {
        return Err(WireError::InvalidParams("Thaler dims vs WhirParams mismatch"));
    }
    let mut cur = ByteCursor::new(proof_bytes, HEADER_THALER_OPEN)?;
    let seed = thaler_init_seed(
        HEADER_THALER_OPEN,
        log_m,
        log_k,
        log_n,
        root_w,
        digest_a,
        digest_c,
    );
    let mut ch = WhirChallenger::new(&seed);
    let r1 = ch.sample_ext5_vec(log_m);
    let r2 = ch.sample_ext5_vec(log_n);

    let v_c = cur.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_c);

    let mut claim = v_c;
    let mut r_k = Vec::with_capacity(log_k);
    for _ in 0..log_k {
        let c0 = cur.read_ext5()?;
        let c2 = cur.read_ext5()?;
        let c1 = claim - (c0 + c0) - c2;
        observe_sumcheck_quad(&mut ch, c0, c2);
        let alpha = ch.sample_ext5();
        claim = eval_quad(c0, c1, c2, alpha);
        r_k.push(alpha);
    }

    let v_a = cur.read_ext5()?;
    let v_w = cur.read_ext5()?;
    if v_a * v_w != claim {
        return Err(WireError::TerminalMismatch);
    }
    let whir_len = cur.read_u32()? as usize;
    let whir_proof = cur.read_bytes(whir_len)?;
    cur.finish()?;

    let w_eval_pt = pad_weight_eval_point(&r2, &r_k, w_params.log_n);
    verify_open_weight_mle(w_params, root_w, &w_eval_pt, v_w, whir_proof)?;

    Ok(OpenMatmulProof {
        bytes: proof_bytes.to_vec(),
        r1,
        r2,
        r_k,
        v_c,
        v_a,
        v_w,
    })
}

/// Full end-to-end verifier for Open-Weight Thaler Matmul Sumcheck given public `(A, C)`
/// and offline `64 B` weight commitment `root_w` (NEVER touches `W`!).
#[allow(clippy::too_many_arguments)]
pub fn verify_thaler_matmul_open(
    w_params: &WhirParams,
    a_raw: &[Val],
    c_raw: &[Val],
    m: usize,
    k: usize,
    n: usize,
    root_w: &Digest64,
    proof_bytes: &[u8],
) -> Result<OpenMatmulProof, WireError> {
    let (a_pad, log_m, log_k) = pad_matrix_row_major(a_raw, m, k);
    let (c_pad, log_m_c, log_n) = pad_matrix_row_major(c_raw, m, n);
    if log_m != log_m_c {
        return Err(WireError::InvalidParams("A/C row count mismatch"));
    }
    let digest_a = b2m16_vals_digest(&a_pad);
    let digest_c = b2m16_vals_digest(&c_pad);
    let verified = verify_thaler_matmul_open_claims(
        w_params,
        log_m,
        log_k,
        log_n,
        root_w,
        &digest_a,
        &digest_c,
        proof_bytes,
    )?;
    // Verify `v_c == C̃(r2 || r1)` and `v_a == Ã(r_k || r1)`.
    let mut pt_c = Vec::with_capacity(log_n + log_m);
    pt_c.extend_from_slice(&verified.r2);
    pt_c.extend_from_slice(&verified.r1);
    if mle_eval_base(&c_pad, &pt_c) != verified.v_c {
        return Err(WireError::TerminalMismatch);
    }
    let mut pt_a = Vec::with_capacity(log_k + log_m);
    pt_a.extend_from_slice(&verified.r_k);
    pt_a.extend_from_slice(&verified.r1);
    if mle_eval_base(&a_pad, &pt_a) != verified.v_a {
        return Err(WireError::TerminalMismatch);
    }
    Ok(verified)
}

/* ============================================================================
 * 2. Private-Weight Blinded `ZOOK` Degree-2 Thaler Matmul Sumcheck
 * ============================================================================ */

/// Proves `C = A * W` while keeping the weight matrix `W` **completely hidden**
/// (`tvDist = 0` on `δ`, all sumcheck round polynomials, and blinded terminal evaluation
/// `u_W = W̃(r2 || r_k) + ρ · M̃(r2 || r_k)` across ∞ queries!).
pub fn prove_thaler_matmul_private(
    a_raw: &[Val],
    w_comm: &WeightCommitment,
    c_raw: &[Val],
    m: usize,
    k: usize,
    n: usize,
    use_cut_tree: bool,
) -> (PrivateMatmulProof, ThalerMatmulStats) {
    let t_total = std::time::Instant::now();
    assert_eq!(w_comm.rows, k);
    assert_eq!(w_comm.cols, n);
    let (a_pad, log_m, log_k) = pad_matrix_row_major(a_raw, m, k);
    let (c_pad, log_m_c, log_n) = pad_matrix_row_major(c_raw, m, n);
    assert_eq!(log_m, log_m_c);
    assert_eq!(log_k, w_comm.log_rows);
    assert_eq!(log_n, w_comm.log_cols);

    let root_w = w_comm.root();
    let digest_a = b2m16_vals_digest(&a_pad);
    let digest_c = b2m16_vals_digest(&c_pad);

    let seed = thaler_init_seed(
        HEADER_THALER_PRIVATE,
        log_m,
        log_k,
        log_n,
        &root_w,
        &digest_a,
        &digest_c,
    );
    let mut ch = WhirChallenger::new(&seed);
    let r1 = ch.sample_ext5_vec(log_m);
    let r2 = ch.sample_ext5_vec(log_n);

    // Sample fresh per-query CSPRNG masking oracle `C_M`.
    let mask = PrivateWeightMaskOracle::sample(w_comm.params(), use_cut_tree);
    let m_data = mask.data_half_ext5();

    let t_fold = std::time::Instant::now();
    let eq_r1 = eq_table(&r1);
    let eq_r2 = eq_table(&r2);
    let a_fold = fold_rows_eq_base(&a_pad, log_m, log_k, &eq_r1);
    let w_slice = &w_comm.padded_values()[..(1usize << (log_k + log_n))];
    let b_fold = fold_cols_eq_base(w_slice, log_k, log_n, &eq_r2);
    let m_slice = &m_data[..(1usize << (log_k + log_n))];
    let m_fold = fold_cols_eq_ext5(m_slice, log_k, log_n, &eq_r2);

    let m_pad = 1usize << log_m;
    let n_pad = 1usize << log_n;
    let v_c: Ext5 = (0..m_pad)
        .into_par_iter()
        .map(|i| {
            let row = &c_pad[i * n_pad..(i + 1) * n_pad];
            let mut row_dot = Ext5::ZERO;
            for j in 0..n_pad {
                if row[j] != Val::ZERO {
                    row_dot += ext5_from_base(row[j]) * eq_r2[j];
                }
            }
            eq_r1[i] * row_dot
        })
        .reduce(|| Ext5::ZERO, |x, y| x + y);

    // Mask cross-term `δ = Σ_k a_fold[k] * m_fold[k]` — committed strictly BEFORE `ρ`!
    let delta: Ext5 = a_fold
        .par_iter()
        .zip(m_fold.par_iter())
        .map(|(&ak, &mk)| ak * mk)
        .reduce(|| Ext5::ZERO, |x, y| x + y);
    let fold_ms = t_fold.elapsed().as_secs_f64() * 1000.0;

    let mut out = Vec::new();
    out.extend_from_slice(&HEADER_THALER_PRIVATE);
    out.extend_from_slice(&ext5_to_le_bytes(v_c));
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_c);

    // STRICT ZOOK BLINDING ORDER: absorb `root_m` and `delta` BEFORE squeezing `rho`!
    out.extend_from_slice(&digest64_to_bytes(&mask.root));
    ch.observe_digest64(&mask.root);
    out.extend_from_slice(&ext5_to_le_bytes(delta));
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, delta);

    let rho = ch.sample_ext5();
    assert_ne!(rho, Ext5::ZERO, "sampled ZOOK rho was zero");

    let sigma_blind = v_c + rho * delta;
    let u_fold: Vec<Ext5> = b_fold
        .par_iter()
        .zip(m_fold.par_iter())
        .map(|(&bk, &mk)| bk + rho * mk)
        .collect();

    let t_sc = std::time::Instant::now();
    let (r_k, v_a, u_w, _claim_fin) =
        run_degree2_sumcheck_prover(a_fold, u_fold, sigma_blind, log_k, &mut ch, &mut out);
    let sumcheck_ms = t_sc.elapsed().as_secs_f64() * 1000.0;

    out.extend_from_slice(&ext5_to_le_bytes(v_a));
    out.extend_from_slice(&ext5_to_le_bytes(u_w));
    let sumcheck_bytes = out.len();

    let w_eval_pt = pad_weight_eval_point(&r2, &r_k, w_comm.params().log_n);
    let (whir_proof, opened_u_w, open_stats) =
        w_comm.open_private_weight_zook_bound(&mask, rho, &w_eval_pt, use_cut_tree);
    assert_eq!(opened_u_w, u_w, "Private Thaler u_w != CertiWHIR ZOOK opened u_w");

    out.extend_from_slice(&(whir_proof.len() as u32).to_le_bytes());
    out.extend_from_slice(&whir_proof);

    let stats = ThalerMatmulStats {
        total_bytes: out.len(),
        sumcheck_bytes,
        whir_bytes: whir_proof.len(),
        fold_ms,
        sumcheck_ms,
        whir_open_ms: open_stats.prove_ms,
        total_prove_ms: t_total.elapsed().as_secs_f64() * 1000.0,
    };
    let proof = PrivateMatmulProof {
        bytes: out,
        root_m: mask.root,
        rho,
        delta,
        r1,
        r2,
        r_k,
        v_c,
        v_a,
        u_w,
    };
    (proof, stats)
}

/// Claim-level sublinear verifier for Private-Weight Blinded `ZOOK` Thaler Matmul Sumcheck.
///
/// Matches `Cryptix.CertiWHIR.Zkml.ThalerSumcheck.verifyThalerPrivate` **bit-for-bit**.
#[allow(clippy::too_many_arguments)]
pub fn verify_thaler_matmul_private_claims(
    w_params: &WhirParams,
    log_m: usize,
    log_k: usize,
    log_n: usize,
    root_w: &Digest64,
    digest_a: &Digest64,
    digest_c: &Digest64,
    proof_bytes: &[u8],
) -> Result<PrivateMatmulProof, WireError> {
    if log_k + log_n > w_params.log_n || w_params.num_cols != 1 {
        return Err(WireError::InvalidParams("Thaler dims vs WhirParams mismatch"));
    }
    let mut cur = ByteCursor::new(proof_bytes, HEADER_THALER_PRIVATE)?;
    let seed = thaler_init_seed(
        HEADER_THALER_PRIVATE,
        log_m,
        log_k,
        log_n,
        root_w,
        digest_a,
        digest_c,
    );
    let mut ch = WhirChallenger::new(&seed);
    let r1 = ch.sample_ext5_vec(log_m);
    let r2 = ch.sample_ext5_vec(log_n);

    let v_c = cur.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_c);

    let root_m = cur.read_digest64()?;
    ch.observe_digest64(&root_m);
    let delta = cur.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, delta);

    let rho = ch.sample_ext5();
    if rho == Ext5::ZERO {
        return Err(WireError::TerminalMismatch);
    }

    let mut claim = v_c + rho * delta;
    let mut r_k = Vec::with_capacity(log_k);
    for _ in 0..log_k {
        let c0 = cur.read_ext5()?;
        let c2 = cur.read_ext5()?;
        let c1 = claim - (c0 + c0) - c2;
        observe_sumcheck_quad(&mut ch, c0, c2);
        let alpha = ch.sample_ext5();
        claim = eval_quad(c0, c1, c2, alpha);
        r_k.push(alpha);
    }

    let v_a = cur.read_ext5()?;
    let u_w = cur.read_ext5()?;
    if v_a * u_w != claim {
        return Err(WireError::TerminalMismatch);
    }
    let whir_len = cur.read_u32()? as usize;
    let whir_proof = cur.read_bytes(whir_len)?;
    cur.finish()?;

    let w_eval_pt = pad_weight_eval_point(&r2, &r_k, w_params.log_n);
    let _ = verify_private_weight_zook(
        w_params,
        root_w,
        &w_eval_pt,
        Some((&root_m, rho, u_w)),
        whir_proof,
    )?;

    Ok(PrivateMatmulProof {
        bytes: proof_bytes.to_vec(),
        root_m,
        rho,
        delta,
        r1,
        r2,
        r_k,
        v_c,
        v_a,
        u_w,
    })
}

/// Full end-to-end verifier for Private-Weight Blinded `ZOOK` Thaler Matmul Sumcheck.
#[allow(clippy::too_many_arguments)]
pub fn verify_thaler_matmul_private(
    w_params: &WhirParams,
    a_raw: &[Val],
    c_raw: &[Val],
    m: usize,
    k: usize,
    n: usize,
    root_w: &Digest64,
    proof_bytes: &[u8],
) -> Result<PrivateMatmulProof, WireError> {
    let (a_pad, log_m, log_k) = pad_matrix_row_major(a_raw, m, k);
    let (c_pad, log_m_c, log_n) = pad_matrix_row_major(c_raw, m, n);
    if log_m != log_m_c {
        return Err(WireError::InvalidParams("A/C row count mismatch"));
    }
    let digest_a = b2m16_vals_digest(&a_pad);
    let digest_c = b2m16_vals_digest(&c_pad);
    let verified = verify_thaler_matmul_private_claims(
        w_params,
        log_m,
        log_k,
        log_n,
        root_w,
        &digest_a,
        &digest_c,
        proof_bytes,
    )?;
    let mut pt_c = Vec::with_capacity(log_n + log_m);
    pt_c.extend_from_slice(&verified.r2);
    pt_c.extend_from_slice(&verified.r1);
    if mle_eval_base(&c_pad, &pt_c) != verified.v_c {
        return Err(WireError::TerminalMismatch);
    }
    let mut pt_a = Vec::with_capacity(log_k + log_m);
    pt_a.extend_from_slice(&verified.r_k);
    pt_a.extend_from_slice(&verified.r1);
    if mle_eval_base(&a_pad, &pt_a) != verified.v_a {
        return Err(WireError::TerminalMismatch);
    }
    Ok(verified)
}

/* ============================================================================
 * 3. Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`) Folding `X` ONCE!
 * ============================================================================ */

/// Proves `Y_ℓ = X * W_ℓ` for `ℓ = 0..L` (`L = w_multi.params.num_cols`, e.g. `L = 3`
/// for Transformer `Q, K, V` projections or `L = 2` for SwiGLU `gate, up`),
/// folding `X` **ONCE**, running **ONE** degree-2 Thaler sumcheck, and opening all `L`
/// weight matrices in **ONE** `< 500 KiB` `CertiWHIR` proof!
pub fn prove_batched_qkv_matmul(
    x_raw: &[Val],
    w_multi: &MultiWeightCommitment,
    ys_raw: &[&[Val]],
    m: usize,
    k: usize,
    n: usize,
    use_cut_tree: bool,
) -> (BatchedMatmulProof, BatchedMatmulStats) {
    let t_total = std::time::Instant::now();
    let num_mats = ys_raw.len();
    assert!(num_mats >= 1);
    assert_eq!(w_multi.params.num_cols, num_mats);
    let (x_pad, log_m, log_k) = pad_matrix_row_major(x_raw, m, k);
    let mut y_pads = Vec::with_capacity(num_mats);
    let mut log_n = 0usize;
    for (idx, y) in ys_raw.iter().enumerate() {
        let (yp, lm, ln) = pad_matrix_row_major(y, m, n);
        assert_eq!(lm, log_m);
        if idx == 0 {
            log_n = ln;
        } else {
            assert_eq!(ln, log_n);
        }
        y_pads.push(yp);
    }
    assert!(log_k + log_n <= w_multi.params.log_n);

    let root_w_multi = w_multi.root;
    let digest_x = b2m16_vals_digest(&x_pad);
    let digest_ys: Vec<Digest64> = y_pads.iter().map(|yp| b2m16_vals_digest(yp)).collect();

    let seed = batched_thaler_init_seed(
        log_m,
        log_k,
        log_n,
        &root_w_multi,
        &digest_x,
        &digest_ys,
    );
    let mut ch = WhirChallenger::new(&seed);
    let r1 = ch.sample_ext5_vec(log_m);
    let r2 = ch.sample_ext5_vec(log_n);
    let batch_gamma = ch.sample_ext5();

    let t_fold = std::time::Instant::now();
    let eq_r1 = eq_table(&r1);
    let eq_r2 = eq_table(&r2);
    // Fold shared activation `X` ONCE (`3×` fewer `X` passes for `Q, K, V`!).
    let a_fold = fold_rows_eq_base(&x_pad, log_m, log_k, &eq_r1);

    let m_pad = 1usize << log_m;
    let n_pad = 1usize << log_n;
    let k_pad = 1usize << log_k;
    let kn_pad = 1usize << (log_k + log_n);

    let v_ys: Vec<Ext5> = y_pads
        .iter()
        .map(|yp| {
            (0..m_pad)
                .into_par_iter()
                .map(|i| {
                    let row = &yp[i * n_pad..(i + 1) * n_pad];
                    let mut row_dot = Ext5::ZERO;
                    for j in 0..n_pad {
                        if row[j] != Val::ZERO {
                            row_dot += ext5_from_base(row[j]) * eq_r2[j];
                        }
                    }
                    eq_r1[i] * row_dot
                })
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        })
        .collect();

    let mut gamma_pows = Vec::with_capacity(num_mats);
    let mut gp = Ext5::ONE;
    for _ in 0..num_mats {
        gamma_pows.push(gp);
        gp *= batch_gamma;
    }

    let mut b_batch = vec![Ext5::ZERO; k_pad];
    for (ell, &g_ell) in gamma_pows.iter().enumerate() {
        let w_slice = &w_multi.cols[ell][..kn_pad];
        let b_ell = fold_cols_eq_base(w_slice, log_k, log_n, &eq_r2);
        for kk in 0..k_pad {
            b_batch[kk] += g_ell * b_ell[kk];
        }
    }
    let fold_ms = t_fold.elapsed().as_secs_f64() * 1000.0;

    let mut sigma_batch = Ext5::ZERO;
    for (&g_ell, &vy) in gamma_pows.iter().zip(&v_ys) {
        sigma_batch += g_ell * vy;
    }

    let mut out = Vec::new();
    out.extend_from_slice(&HEADER_THALER_BATCHED);
    for &vy in &v_ys {
        out.extend_from_slice(&ext5_to_le_bytes(vy));
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &v_ys);

    let t_sc = std::time::Instant::now();
    let (r_k, v_x, v_w_batch, _claim_fin) =
        run_degree2_sumcheck_prover(a_fold, b_batch, sigma_batch, log_k, &mut ch, &mut out);
    let sumcheck_ms = t_sc.elapsed().as_secs_f64() * 1000.0;

    let w_eval_pt = pad_weight_eval_point(&r2, &r_k, w_multi.params.log_n);
    let (whir_proof, v_ws, open_stats) = w_multi.open_direct(&w_eval_pt, use_cut_tree);

    let mut check_batch = Ext5::ZERO;
    for (&g_ell, &vw) in gamma_pows.iter().zip(&v_ws) {
        check_batch += g_ell * vw;
    }
    assert_eq!(check_batch, v_w_batch, "batched QKV v_w linear combo mismatch");

    out.extend_from_slice(&ext5_to_le_bytes(v_x));
    for &vw in &v_ws {
        out.extend_from_slice(&ext5_to_le_bytes(vw));
    }
    let sumcheck_bytes = out.len();
    out.extend_from_slice(&(whir_proof.len() as u32).to_le_bytes());
    out.extend_from_slice(&whir_proof);

    let stats = BatchedMatmulStats {
        num_matrices: num_mats,
        total_bytes: out.len(),
        sumcheck_bytes,
        whir_bytes: whir_proof.len(),
        fold_ms,
        sumcheck_ms,
        whir_open_ms: open_stats.prove_ms,
        total_prove_ms: t_total.elapsed().as_secs_f64() * 1000.0,
    };
    let proof = BatchedMatmulProof {
        bytes: out,
        r1,
        r2,
        r_k,
        batch_gamma,
        v_ys,
        v_x,
        v_ws,
    };
    (proof, stats)
}

/// Claim-level sublinear verifier for Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`).
///
/// Matches `Cryptix.CertiWHIR.Zkml.ThalerSumcheck.verifyThalerBatched` **bit-for-bit**.
#[allow(clippy::too_many_arguments)]
pub fn verify_batched_qkv_matmul_claims(
    w_params: &WhirParams,
    log_m: usize,
    log_k: usize,
    log_n: usize,
    root_w_multi: &Digest64,
    digest_x: &Digest64,
    digest_ys: &[Digest64],
    proof_bytes: &[u8],
) -> Result<BatchedMatmulProof, WireError> {
    let num_mats = digest_ys.len();
    if num_mats == 0 || w_params.num_cols != num_mats || log_k + log_n > w_params.log_n {
        return Err(WireError::InvalidParams("batched QKV params mismatch"));
    }
    let mut cur = ByteCursor::new(proof_bytes, HEADER_THALER_BATCHED)?;
    let seed = batched_thaler_init_seed(
        log_m,
        log_k,
        log_n,
        root_w_multi,
        digest_x,
        digest_ys,
    );
    let mut ch = WhirChallenger::new(&seed);
    let r1 = ch.sample_ext5_vec(log_m);
    let r2 = ch.sample_ext5_vec(log_n);
    let batch_gamma = ch.sample_ext5();

    let mut v_ys = Vec::with_capacity(num_mats);
    for _ in 0..num_mats {
        v_ys.push(cur.read_ext5()?);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &v_ys);

    let mut claim = Ext5::ZERO;
    let mut gp = Ext5::ONE;
    for &vy in &v_ys {
        claim += gp * vy;
        gp *= batch_gamma;
    }

    let mut r_k = Vec::with_capacity(log_k);
    for _ in 0..log_k {
        let c0 = cur.read_ext5()?;
        let c2 = cur.read_ext5()?;
        let c1 = claim - (c0 + c0) - c2;
        observe_sumcheck_quad(&mut ch, c0, c2);
        let alpha = ch.sample_ext5();
        claim = eval_quad(c0, c1, c2, alpha);
        r_k.push(alpha);
    }

    let v_x = cur.read_ext5()?;
    let mut v_ws = Vec::with_capacity(num_mats);
    let mut v_w_batch = Ext5::ZERO;
    let mut gp2 = Ext5::ONE;
    for _ in 0..num_mats {
        let vw = cur.read_ext5()?;
        v_ws.push(vw);
        v_w_batch += gp2 * vw;
        gp2 *= batch_gamma;
    }
    if v_x * v_w_batch != claim {
        return Err(WireError::TerminalMismatch);
    }

    let whir_len = cur.read_u32()? as usize;
    let whir_proof = cur.read_bytes(whir_len)?;
    cur.finish()?;

    let w_eval_pt = pad_weight_eval_point(&r2, &r_k, w_params.log_n);
    verify_open_weight_multi_mle(w_params, root_w_multi, &w_eval_pt, &v_ws, whir_proof)?;

    Ok(BatchedMatmulProof {
        bytes: proof_bytes.to_vec(),
        r1,
        r2,
        r_k,
        batch_gamma,
        v_ys,
        v_x,
        v_ws,
    })
}

/// Full end-to-end verifier for Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`).
#[allow(clippy::too_many_arguments)]
pub fn verify_batched_qkv_matmul(
    w_params: &WhirParams,
    x_raw: &[Val],
    ys_raw: &[&[Val]],
    m: usize,
    k: usize,
    n: usize,
    root_w_multi: &Digest64,
    proof_bytes: &[u8],
) -> Result<BatchedMatmulProof, WireError> {
    let (x_pad, log_m, log_k) = pad_matrix_row_major(x_raw, m, k);
    let mut y_pads = Vec::with_capacity(ys_raw.len());
    let mut log_n = 0usize;
    for (idx, y) in ys_raw.iter().enumerate() {
        let (yp, lm, ln) = pad_matrix_row_major(y, m, n);
        if lm != log_m {
            return Err(WireError::InvalidParams("X/Y row count mismatch"));
        }
        if idx == 0 {
            log_n = ln;
        } else if ln != log_n {
            return Err(WireError::InvalidParams("Y col count mismatch"));
        }
        y_pads.push(yp);
    }
    let digest_x = b2m16_vals_digest(&x_pad);
    let digest_ys: Vec<Digest64> = y_pads.iter().map(|yp| b2m16_vals_digest(yp)).collect();
    let verified = verify_batched_qkv_matmul_claims(
        w_params,
        log_m,
        log_k,
        log_n,
        root_w_multi,
        &digest_x,
        &digest_ys,
        proof_bytes,
    )?;
    let mut pt_y = Vec::with_capacity(log_n + log_m);
    pt_y.extend_from_slice(&verified.r2);
    pt_y.extend_from_slice(&verified.r1);
    for (yp, &vy) in y_pads.iter().zip(&verified.v_ys) {
        if mle_eval_base(yp, &pt_y) != vy {
            return Err(WireError::TerminalMismatch);
        }
    }
    let mut pt_x = Vec::with_capacity(log_k + log_m);
    pt_x.extend_from_slice(&verified.r_k);
    pt_x.extend_from_slice(&verified.r1);
    if mle_eval_base(&x_pad, &pt_x) != verified.v_x {
        return Err(WireError::TerminalMismatch);
    }
    Ok(verified)
}
