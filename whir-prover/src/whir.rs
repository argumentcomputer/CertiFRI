//! Transparent Protocol `v7-whir-128` prover & verifier over `GoldilocksExt5`
//! and `BLAKE2b-512` (`cap_height = 0`, odd-char multilinear folding,
//! `k = 3` 8-ary leaf packing, `domain_shrink = 1`, `fln = 8`, `ood_samples = 2`,
//! `qpow = 28`, `CutTree` prover optimization).
//!
//! Both single-target (`num_cols = 1`) and multi-column (`num_cols >= 1`)
//! proofs use the unified `Cryptix.CertiWHIR.verifyTransparentMulti` /
//! `verifyTransparent` wire format and single-`TxInit` `WhirChallenger::new`
//! transcript schedule (`P1-1.1` bit-for-bit Rust↔Lean parity).

use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, TwoAdicField};
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_util::reverse_bits_len;
use rayon::prelude::*;

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, EXT5_BYTES, Ext5, GOLDILOCKS_GENERATOR, VAL_BYTES, Val, ext5_from_base,
    ext5_from_le_bytes, horner_eval, two_adic_root, val_from_le_bytes, val_to_le_bytes,
};
use crate::merkle::{MerkleTree, verify_pruned_opening};
use crate::sumcheck::{
    add_pow_weight_table, eq_table, mle_eval, pow_weight_eval, prove_sumcheck_rounds,
    verify_sumcheck_rounds,
};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::wire::{HEADER_TRANSPARENT, ProofReader, ProofWriter, WireError};

/// Complete parameter specification for a WHIR proof ladder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirParams {
    /// `log2(N)` — number of multilinear variables of the committed witness polynomial.
    pub log_n: usize,
    /// Number of base-field columns committed in round 0.
    pub num_cols: usize,
    /// Initial inverse-rate exponent `b_0` (`rate = 2^{-b_0}`).
    pub initial_log_inv_rate: usize,
    /// Folding factor `k` per round (`2^k`-ary leaf packing).
    pub folding_factor: usize,
    /// Domain reduction per round (`domain_shrink = 1` => `b_{r+1} = b_r + k - 1`).
    pub domain_shrink: usize,
    /// Log size of the final residual polynomial (`2^fln` `Ext5` coeffs).
    pub final_log_len: usize,
    /// Number of univariate OOD evaluation samples per commitment.
    pub ood_samples: usize,
    /// PoW grinding bits per round (`28` for 128-bit PQ presets).
    pub query_pow_bits: usize,
    /// Number of queries per round (`len == num_rounds`).
    pub queries: Vec<usize>,
}

impl WhirParams {
    /// Locked transparent `v7-J` 128-bit PQ preset:
    /// `N = 2^20, C = 20, b0 = 5, k = 3, shrink = 1, fln = 8, ood = 2, qpow = 28`,
    /// `queries = [100, 70, 54, 44]`.
    pub fn v7_j_2p20(query_pow_bits: usize) -> Self {
        Self {
            log_n: 20,
            num_cols: 20,
            initial_log_inv_rate: 5,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![100, 70, 54, 44],
        }
    }

    /// Locked MSB-blinded `v7-J` `v7-zk` 128-bit PQ preset matching
    /// `Cryptix.CertiWHIR.v7JParams .zk`:
    /// `N = 2^20` (`m_ext = 21`, `fln_ext = 9`), `C = 20, b0 = 6, k = 3, shrink = 1, ood = 2, qpow = 28`,
    /// `queries = [84, 61, 49, 41]` (full Hop-4 + GKR LogUp `< 500 KiB` + full 20-col MCA!).
    pub fn v7_j_2p20_zk(query_pow_bits: usize) -> Self {
        Self {
            log_n: 20,
            num_cols: 20,
            initial_log_inv_rate: 6,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![84, 61, 49, 41],
        }
    }

    /// Locked transparent `CDHZ25` 128-bit PQ preset:
    /// `N = 2^20, C = 20, b0 = 5, k = 3, shrink = 1, fln = 8, ood = 2, qpow = 28`,
    /// `queries = [106, 73, 56, 46]`.
    pub fn cdhz25_2p20(query_pow_bits: usize) -> Self {
        Self {
            log_n: 20,
            num_cols: 20,
            initial_log_inv_rate: 5,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![106, 73, 56, 46],
        }
    }

    /// Locked MSB-blinded `CDHZ25` `v7-zk` 128-bit PQ preset matching
    /// `Cryptix.CertiWHIR.cdhz25Params .zk`:
    /// `N = 2^20` (`m_ext = 21`, `fln_ext = 9`), `C = 20, b0 = 6, k = 3, shrink = 1, ood = 2, qpow = 28`,
    /// `queries = [86, 63, 50, 41]` (full Hop-4 + GKR LogUp `< 500 KiB`!).
    pub fn cdhz25_2p20_zk(query_pow_bits: usize) -> Self {
        Self {
            log_n: 20,
            num_cols: 20,
            initial_log_inv_rate: 6,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![86, 63, 50, 41],
        }
    }

    /// Small unit-test configuration (`log_n = 10, C = 4, b0 = 3, k = 3, fln = 4, ood = 2`).
    pub fn small_test(query_pow_bits: usize) -> Self {
        Self {
            log_n: 10,
            num_cols: 4,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 4,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![12, 8],
        }
    }

    /// MSB-blinded extended parameters (`log_n + 1`, `final_log_len + 1`) matching
    /// `Cryptix.CertiWHIR.WhirParams.zkExtParams`.
    pub fn zk_ext_params(&self) -> Self {
        Self {
            log_n: self.log_n + 1,
            final_log_len: self.final_log_len + 1,
            ..self.clone()
        }
    }

    /// Number of WHIR rounds (`queries.len()`).
    pub fn num_rounds(&self) -> usize {
        self.queries.len()
    }

    /// Number of variables remaining at the start of round `r`.
    pub fn vars_at_round(&self, r: usize) -> usize {
        self.log_n - r * self.folding_factor
    }

    /// Inverse-rate exponent `b_r` at round `r`.
    pub fn log_inv_rate_at_round(&self, r: usize) -> usize {
        self.initial_log_inv_rate + r * (self.folding_factor - self.domain_shrink)
    }

    /// Number of leaf-depth bits at round `r`: `log_leaves = m_r - k + b_r`.
    pub fn log_leaves_at_round(&self, r: usize) -> usize {
        self.vars_at_round(r) - self.folding_factor + self.log_inv_rate_at_round(r)
    }

    /// Total RS evaluation domain exponent at round `r`: `log_domain = m_r + b_r`.
    pub fn log_domain_at_round(&self, r: usize) -> usize {
        self.vars_at_round(r) + self.log_inv_rate_at_round(r)
    }

    /// Validates structural consistency of the WHIR ladder (`P1-1.1` hardened):
    /// checks Round-0 (largest!) domain `<= Val::TWO_ADICITY`, `q > 0`, `qpow < 64`,
    /// and `0 < log_leaves_at_round(r) < 63` for every round `r`.
    pub fn validate(&self) -> Result<(), WireError> {
        if self.num_cols == 0 || self.folding_factor == 0 || self.queries.is_empty() {
            return Err(WireError::InvalidParams("empty cols/folding/queries"));
        }
        if self.queries.iter().any(|&q| q == 0) {
            return Err(WireError::InvalidParams("zero query count"));
        }
        if self.query_pow_bits >= 64 {
            return Err(WireError::InvalidParams("query_pow_bits >= 64"));
        }
        if self.domain_shrink > self.folding_factor {
            return Err(WireError::InvalidParams("domain_shrink > folding_factor"));
        }
        let folded = self
            .num_rounds()
            .checked_mul(self.folding_factor)
            .ok_or(WireError::InvalidParams("folding round overflow"))?;
        if folded > self.log_n {
            return Err(WireError::InvalidParams("too many fold rounds for log_n"));
        }
        if self.log_n - folded != self.final_log_len {
            return Err(WireError::InvalidParams(
                "log_n - num_rounds * k != final_log_len",
            ));
        }
        // Round 0 has the largest RS domain (`log_n + initial_log_inv_rate`).
        let dom0 = self
            .log_n
            .checked_add(self.initial_log_inv_rate)
            .ok_or(WireError::InvalidParams("domain overflow"))?;
        if dom0 > Val::TWO_ADICITY {
            return Err(WireError::InvalidParams("RS domain exceeds 2-adicity"));
        }
        for r in 0..self.num_rounds() {
            let dom_r = self.log_domain_at_round(r);
            if dom_r > Val::TWO_ADICITY {
                return Err(WireError::InvalidParams("RS domain exceeds 2-adicity"));
            }
            if dom_r <= self.folding_factor {
                return Err(WireError::InvalidParams("log_leaves must be > 0"));
            }
            let ll = self.log_leaves_at_round(r);
            if ll == 0 || ll >= 63 {
                return Err(WireError::InvalidParams("log_leaves out of (0, 63)"));
            }
        }
        Ok(())
    }

    /// Validates structural and MSB-blinding zero-knowledge consistency (`P0-1.2` + `P1-1.1` + `P0-1.A` + `P1-1`):
    /// validates `self`, validates `self.zk_ext_params()`, and enforces
    /// `q_0 * 2^k + 5 * (ood_samples + 2) <= 2^log_n` (accounting for Round-0 coset openings,
    /// `ood_samples` `Ext5` OOD evaluations (`5 * ood_samples` `Fp` equations), and up to `2` extra
    /// `Ext5` openings such as `col_evals_ext` / `r_dots` / `ExtraMaskOpening`) so Round-0 MSB-blinded
    /// openings achieve exact `tvDist = 0` conditioned on non-zero Fiat-Shamir challenges
    /// (`tvDist <= (m + 3) / p^5 ≈ 2^-315` unconditionally, matching `WhirZk.lean`'s `hρ : ρ ≠ 0`).
    pub fn validate_zk(&self) -> Result<(), WireError> {
        self.validate()?;
        self.zk_ext_params().validate()?;
        let r0_fp_eqs = (self.queries[0] as u128)
            .checked_mul(1u128 << self.folding_factor)
            .and_then(|p| {
                let ood_and_extra = (self.ood_samples as u128)
                    .checked_add(2)?
                    .checked_mul(5)?;
                p.checked_add(ood_and_extra)
            })
            .ok_or(WireError::InvalidParams("ZK round-0 points overflow"))?;
        if r0_fp_eqs > (1u128 << self.log_n) {
            return Err(WireError::InvalidParams(
                "ZK MSB-blinding budget violated: q_0 * 2^k + 5 * (ood_samples + 2) > 2^log_n",
            ));
        }
        Ok(())
    }

    /// Builds the 10 `u64` parameter words included in `initSeed` (#425).
    pub fn init_seed_scalars(&self, zk_salt_bytes: usize) -> [u64; 10] {
        [
            self.log_n as u64,
            self.num_cols as u64,
            self.initial_log_inv_rate as u64,
            self.folding_factor as u64,
            self.domain_shrink as u64,
            self.final_log_len as u64,
            self.ood_samples as u64,
            self.query_pow_bits as u64,
            zk_salt_bytes as u64,
            self.num_rounds() as u64,
        ]
    }
}

/// Component-level size breakdown of a serialized WHIR proof.
#[derive(Clone, Debug, Default)]
pub struct WhirProofStats {
    pub total_bytes: usize,
    pub front_bytes: usize,
    pub openings_bytes: usize,
    pub round_leaf_bytes: Vec<usize>,
    pub round_salt_bytes: Vec<usize>,
    pub round_sibling_count: Vec<usize>,
    pub residual_bytes: usize,
    pub prove_ms: f64,
}

/// Bit-reversed coset base point `x_idx = 7 * ω_D^{bitrev(idx, log_leaves)}`
/// matching `p3_dft::coset_dft_batch(_, Val::GENERATOR).bit_reverse_rows()`.
#[inline]
pub fn coset_base_point(idx: usize, log_leaves: usize, log_domain: usize) -> Val {
    let omega_d = two_adic_root(log_domain);
    let exp = reverse_bits_len(idx, log_leaves) as u64;
    Val::new(GOLDILOCKS_GENERATOR) * omega_d.exp_u64(exp)
}

/// Folds `2^k` bit-reversed coset values `[v_0, ..., v_{2^k-1}]` at base point
/// `x_base` using `k` odd-char challenges `alphas[0..k]`.
pub fn fold_coset_ext5(mut vals: Vec<Ext5>, x_base: Val, alphas: &[Ext5]) -> (Ext5, Ext5) {
    let k = alphas.len();
    assert_eq!(vals.len(), 1usize << k);
    let inv2 = Val::ONE.div_2exp_u64(1);
    let mut x_cur = x_base;
    for (s, &alpha) in alphas.iter().enumerate() {
        let log_cur = k - s;
        let half = 1usize << (log_cur - 1);
        let omega_cur = two_adic_root(log_cur);
        let mut next = Vec::with_capacity(half);
        for i in 0..half {
            let exp = if log_cur - 1 == 0 {
                0
            } else {
                reverse_bits_len(i, log_cur - 1) as u64
            };
            let x_pair = x_cur * omega_cur.exp_u64(exp);
            let inv_2x = ext5_from_base(x_pair.inverse() * inv2);
            let v0 = vals[2 * i];
            let v1 = vals[2 * i + 1];
            let f0 = (v0 + v1) * ext5_from_base(inv2);
            let f1 = (v0 - v1) * inv_2x;
            next.push(f0 + alpha * (f1 - f0));
        }
        vals = next;
        x_cur = x_cur.square();
    }
    (vals[0], ext5_from_base(x_cur))
}

/// Encodes `cols` (each of length `2^m`) onto a coset of size `2^{m + b}` in
/// bit-reversed row order using `p3-dft::Radix2DitParallel`.
pub fn encode_base_columns(cols: &[Vec<Val>], log_n: usize, log_inv_rate: usize) -> RowMajorMatrix<Val> {
    let n = 1usize << log_n;
    let domain_len = 1usize << (log_n + log_inv_rate);
    let num_cols = cols.len();
    let mut mat = vec![Val::ZERO; domain_len * num_cols];
    mat[..n * num_cols]
        .par_chunks_mut(num_cols)
        .enumerate()
        .for_each(|(r, dst)| {
            for (c, col) in cols.iter().enumerate() {
                dst[c] = col[r];
            }
        });
    let dft = Radix2DitParallel::<Val>::default();
    dft.coset_dft_batch(RowMajorMatrix::new(mat, num_cols), Val::new(GOLDILOCKS_GENERATOR))
        .bit_reverse_rows()
        .to_row_major_matrix()
}

/// Encodes an `Ext5` coefficient vector (length `2^m`) onto `g * H_{2^{m + b}}`
/// in bit-reversed row order by batch-encoding its 5 base-field coordinates.
pub fn encode_ext5_poly(poly: &[Ext5], log_m: usize, log_inv_rate: usize) -> RowMajorMatrix<Val> {
    let n = 1usize << log_m;
    assert_eq!(poly.len(), n);
    let domain_len = 1usize << (log_m + log_inv_rate);
    let mut mat = vec![Val::ZERO; domain_len * 5];
    mat[..n * 5]
        .par_chunks_mut(5)
        .zip(poly.par_iter())
        .for_each(|(dst, &x)| {
            let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x);
            dst.copy_from_slice(s);
        });
    let dft = Radix2DitParallel::<Val>::default();
    dft.coset_dft_batch(RowMajorMatrix::new(mat, 5), Val::new(GOLDILOCKS_GENERATOR))
        .bit_reverse_rows()
        .to_row_major_matrix()
}

/// Writes round-0 leaf payload (`num_cols` contiguous blocks of `2^k` LE `Val`s).
#[inline]
pub fn write_base_leaf_payload(
    lde: &RowMajorMatrix<Val>,
    leaf_idx: usize,
    k: usize,
    out: &mut Vec<u8>,
) {
    let lane_len = 1usize << k;
    let num_cols = lde.width();
    let base_row = leaf_idx * lane_len;
    out.reserve(num_cols * lane_len * VAL_BYTES);
    for c in 0..num_cols {
        for u in 0..lane_len {
            let v = lde.values[(base_row + u) * num_cols + c];
            out.extend_from_slice(&val_to_le_bytes(v));
        }
    }
}

/// Decodes a round-0 base leaf payload and combines the `num_cols` columns using `γ^c`.
pub fn decode_and_combine_base_leaf(
    payload: &[u8],
    num_cols: usize,
    k: usize,
    gamma: Ext5,
) -> Result<Vec<Ext5>, WireError> {
    let lane_len = 1usize << k;
    if payload.len() != num_cols * lane_len * VAL_BYTES {
        return Err(WireError::MerkleMismatch);
    }
    let mut combined = vec![Ext5::ZERO; lane_len];
    let mut gamma_pow = Ext5::ONE;
    for c in 0..num_cols {
        for u in 0..lane_len {
            let off = (c * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload[off..off + 8].try_into().unwrap();
            let v = val_from_le_bytes(&bytes)?;
            combined[u] += gamma_pow * ext5_from_base(v);
        }
        gamma_pow *= gamma;
    }
    Ok(combined)
}

/// Writes a round `>= 1` leaf payload (`2^k` contiguous `Ext5` LE values, `40 B` each).
#[inline]
pub fn write_ext5_leaf_payload(
    lde: &RowMajorMatrix<Val>,
    leaf_idx: usize,
    k: usize,
    out: &mut Vec<u8>,
) {
    let lane_len = 1usize << k;
    let base_row = leaf_idx * lane_len;
    out.reserve(lane_len * EXT5_BYTES);
    for u in 0..lane_len {
        let row = &lde.values[(base_row + u) * 5..(base_row + u + 1) * 5];
        for &v in row {
            out.extend_from_slice(&val_to_le_bytes(v));
        }
    }
}

/// Decodes a round `>= 1` leaf payload into `2^k` `Ext5` values.
pub fn decode_ext5_leaf(payload: &[u8], k: usize) -> Result<Vec<Ext5>, WireError> {
    let lane_len = 1usize << k;
    if payload.len() != lane_len * EXT5_BYTES {
        return Err(WireError::MerkleMismatch);
    }
    let mut vals = Vec::with_capacity(lane_len);
    for u in 0..lane_len {
        let off = u * EXT5_BYTES;
        let bytes: [u8; EXT5_BYTES] = payload[off..off + EXT5_BYTES].try_into().unwrap();
        vals.push(ext5_from_le_bytes(&bytes)?);
    }
    Ok(vals)
}

/// A glued univariate evaluation claim `(weight_scalar, fold_start, point_y)`.
struct GluedClaim {
    scalar: Ext5,
    fold_start: usize,
    y: Ext5,
}

/// Pre-committed transparent Round-0 witness state (reused by `hop4_air` so
/// `root_0` is committed BEFORE sampling AIR/LogUp challenges!).
pub struct CommittedBaseOracle {
    pub lde0: RowMajorMatrix<Val>,
    pub tree0: MerkleTree,
    pub root0: Digest64,
}

/// Commits `cols` into Round-0 RS LDE + binary `BLAKE2b-512` Merkle tree.
pub fn commit_base_oracle(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
) -> CommittedBaseOracle {
    params.validate().expect("valid WhirParams");
    assert_eq!(cols.len(), params.num_cols);
    let k = params.folding_factor;
    let lde0 = encode_base_columns(cols, params.log_n, params.initial_log_inv_rate);
    let log_leaves0 = params.log_leaves_at_round(0);
    let num_leaves0 = 1usize << log_leaves0;
    let tree0 = if use_cut_tree {
        MerkleTree::build_cut(num_leaves0, None, |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    } else {
        MerkleTree::build_full(num_leaves0, None, |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    };
    let root0 = tree0.root();
    CommittedBaseOracle { lde0, tree0, root0 }
}

/// Generates a transparent `v7-whir-128` proof (`[0xF9, 0x04, 0x00, 0x06]`) matching
/// `Cryptix.CertiWHIR.verifyTransparentMulti` (and `verifyTransparent` when `num_cols = 1`)
/// **bit-for-bit**, using an already-committed Round-0 oracle.
pub fn prove_whir_precommitted(
    params: &WhirParams,
    cols: &[Vec<Val>],
    oracle: CommittedBaseOracle,
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, WhirProofStats) {
    let t0 = std::time::Instant::now();
    params.validate().expect("valid WhirParams");
    assert_eq!(cols.len(), params.num_cols);
    assert_eq!(eval_point.len(), params.log_n);
    let n = 1usize << params.log_n;
    for col in cols {
        assert_eq!(col.len(), n);
    }
    let k = params.folding_factor;
    let num_rounds = params.num_rounds();
    let root0 = oracle.root0;

    let mut w = eq_table(eval_point);
    let targets: Vec<Ext5> = cols
        .iter()
        .map(|col| {
            col.par_iter()
                .zip(w.par_iter())
                .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        })
        .collect();

    let init_seed = build_whir_multi_init_seed(
        HEADER_TRANSPARENT,
        &params.init_seed_scalars(0),
        &params.queries,
        eval_point,
        &targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_TRANSPARENT);

    writer.push_digest64(&root0);
    ch.observe_digest64(&root0);
    let gamma = ch.sample_ext5();

    let mut gamma_pows = Vec::with_capacity(params.num_cols);
    let mut gp = Ext5::ONE;
    for _ in 0..params.num_cols {
        gamma_pows.push(gp);
        gp *= gamma;
    }
    let mut claim = Ext5::ZERO;
    for (&gc, &tc) in gamma_pows.iter().zip(&targets) {
        claim += gc * tc;
    }
    let mut f: Vec<Ext5> = (0..n)
        .into_par_iter()
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(cols[c][i]);
            }
            acc
        })
        .collect();

    let mut stats = WhirProofStats::default();

    let ood0_pts = ch.sample_ext5_vec(params.ood_samples);
    let ood0_vals: Vec<Ext5> = ood0_pts.par_iter().map(|&z| horner_eval(&f, z)).collect();
    for &yv in &ood0_vals {
        writer.push_ext5(yv);
        ch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let comb_rand = ch.sample_ext5();
    let mut cr_pow = comb_rand;
    for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
        add_pow_weight_table(&mut w, cr_pow, z);
        claim += cr_pow * yv;
        cr_pow *= comb_rand;
    }

    let mut cur_base_lde: Option<RowMajorMatrix<Val>> = Some(oracle.lde0);
    let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
    let mut cur_tree = oracle.tree0;

    for r in 0..num_rounds {
        let log_leaves = params.log_leaves_at_round(r);
        let log_domain = params.log_domain_at_round(r);

        let alphas = prove_sumcheck_rounds(&mut f, &mut w, &mut claim, k, &mut writer, &mut ch);

        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_m = params.vars_at_round(r + 1);
            let next_b = params.log_inv_rate_at_round(r + 1);
            let next_log_leaves = params.log_leaves_at_round(r + 1);
            let next_lde = encode_ext5_poly(&f, next_m, next_b);
            let next_tree = if use_cut_tree {
                MerkleTree::build_cut(1usize << next_log_leaves, None, |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            } else {
                MerkleTree::build_full(1usize << next_log_leaves, None, |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            };
            let next_root = next_tree.root();
            writer.push_digest64(&next_root);
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(params.ood_samples);
            let ood_vals: Vec<Ext5> = ood_pts.par_iter().map(|&z| horner_eval(&f, z)).collect();
            for &yv in &ood_vals {
                writer.push_ext5(yv);
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_tree, next_lde, ood_pts, ood_vals))
        } else {
            stats.residual_bytes = f.len() * EXT5_BYTES;
            writer.push_ext5_slice(&f);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &f);
            None
        };

        if params.query_pow_bits > 0 {
            let nonce = ch.grind_pow(params.query_pow_bits);
            writer.push_val(nonce);
        }
        let queries = ch.sample_indices(log_leaves, params.queries[r]);

        let (opening_bytes, sib_count) = if r == 0 {
            let lde = cur_base_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_base_leaf_payload(lde, idx, k, buf);
            })
        } else {
            let lde = cur_ext_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_ext5_leaf_payload(lde, idx, k, buf);
            })
        };
        let leaf_unit = if r == 0 {
            params.num_cols * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let mut uniq = queries.clone();
        uniq.sort_unstable();
        uniq.dedup();
        stats.round_leaf_bytes.push(uniq.len() * leaf_unit);
        stats.round_salt_bytes.push(0);
        stats.round_sibling_count.push(sib_count);
        writer.push_opening(opening_bytes);

        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for &q in &queries {
            let x_base = coset_base_point(q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                let lde = cur_base_lde.as_ref().unwrap();
                let mut buf = Vec::new();
                write_base_leaf_payload(lde, q, k, &mut buf);
                decode_and_combine_base_leaf(&buf, params.num_cols, k, gamma).unwrap()
            } else {
                let lde = cur_ext_lde.as_ref().unwrap();
                let mut buf = Vec::new();
                write_ext5_leaf_payload(lde, q, k, &mut buf);
                decode_ext5_leaf(&buf, k).unwrap()
            };
            let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
            folded_vals.push(fv);
            ys.push(y);
        }

        if let Some((next_tree, next_lde, ood_pts, ood_vals)) = next_step {
            let shift_rand = ch.sample_ext5();
            let mut sr_pow = shift_rand;
            for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                add_pow_weight_table(&mut w, sr_pow, z);
                claim += sr_pow * yv;
                sr_pow *= shift_rand;
            }
            for (&y, &fv) in ys.iter().zip(&folded_vals) {
                add_pow_weight_table(&mut w, sr_pow, y);
                claim += sr_pow * fv;
                sr_pow *= shift_rand;
            }
            cur_base_lde = None;
            cur_ext_lde = Some(next_lde);
            cur_tree = next_tree;
        } else {
            for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                assert_eq!(horner_eval(&f, y), fv, "prover final query {qi} mismatch");
            }
        }
    }

    let _tail = prove_sumcheck_rounds(
        &mut f,
        &mut w,
        &mut claim,
        params.final_log_len,
        &mut writer,
        &mut ch,
    );

    stats.front_bytes = writer.front_len();
    stats.openings_bytes = writer.openings_bytes();
    let proof = writer.into_proof();
    stats.total_bytes = proof.len();
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, targets, stats)
}

/// Generates a transparent `v7-whir-128` proof (`[0xF9, 0x04, 0x00, 0x06]`) matching
/// `Cryptix.CertiWHIR.verifyTransparent` (`num_cols == 1`) and `verifyTransparentMulti`
/// **bit-for-bit** (single-`TxInit` challenger, external `targets`).
pub fn prove_whir(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, WhirProofStats) {
    let t0 = std::time::Instant::now();
    let oracle = commit_base_oracle(params, cols, use_cut_tree);
    let (proof, root0, targets, mut stats) =
        prove_whir_precommitted(params, cols, oracle, eval_point, use_cut_tree);
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, targets, stats)
}

/// Generates a transparent `v7-whir-128` proof using the specified [`WhirBackend`].
pub fn prove_whir_with_backend(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
    backend: WhirBackend,
) -> (Vec<u8>, Digest64, Vec<Ext5>, WhirProofStats) {
    match backend {
        WhirBackend::Cpu => prove_whir(params, cols, eval_point, use_cut_tree),
        #[cfg(feature = "cuda")]
        WhirBackend::Cuda => prove_whir_cuda(params, cols, eval_point, use_cut_tree),
    }
}

/// Generates a transparent `v7-whir-128` proof on NVIDIA CUDA GPU, producing
/// **100% bit-identical proof bytes** to [`prove_whir`].
#[cfg(feature = "cuda")]
pub fn prove_whir_cuda(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, WhirProofStats) {
    crate::cuda::CudaContext::default()
        .prove_whir(params, cols, eval_point, use_cut_tree)
        .expect("CUDA prove_whir failed")
}

/// Proves a transparent multi-column `v7-whir-128` proof matching
/// `Cryptix.CertiWHIR.verifyTransparentMulti` **bit-for-bit** (returns `(proof, root0, targets)`).
pub fn prove_whir_multi(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>) {
    let (proof, root0, targets, _stats) = prove_whir(params, cols, eval_point, use_cut_tree);
    (proof, root0, targets)
}

/// Verifies a transparent `v7-whir-128` proof matching
/// `Cryptix.CertiWHIR.verifyTransparent` (`targets.len() == 1`) and `verifyTransparentMulti`
/// **bit-for-bit**.
pub fn verify_whir(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<Digest64, WireError> {
    verify_whir_multi(params, proof, eval_point, targets)
}

/// Verifies a transparent multi-column `v7-whir-128` proof matching
/// `Cryptix.CertiWHIR.verifyTransparentMulti` **bit-for-bit**.
pub fn verify_whir_multi(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<Digest64, WireError> {
    params.validate()?;
    if eval_point.len() != params.log_n || targets.len() != params.num_cols {
        return Err(WireError::InvalidParams("eval_point/targets length mismatch"));
    }
    let mut reader = ProofReader::new(proof, HEADER_TRANSPARENT)?;
    let init_seed = build_whir_multi_init_seed(
        HEADER_TRANSPARENT,
        &params.init_seed_scalars(0),
        &params.queries,
        eval_point,
        targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);
    let gamma = ch.sample_ext5();
    let mut claim = Ext5::ZERO;
    let mut gp = Ext5::ONE;
    for &tc in targets {
        claim += gp * tc;
        gp *= gamma;
    }

    let k = params.folding_factor;
    let num_rounds = params.num_rounds();
    let mut all_folds: Vec<Ext5> = Vec::with_capacity(params.log_n);
    let mut glued: Vec<GluedClaim> = Vec::new();

    let ood0_pts = ch.sample_ext5_vec(params.ood_samples);
    let ood0_vals = reader.read_ext5_vec(params.ood_samples)?;
    for &yv in &ood0_vals {
        ch.observe_tagged_ext5(WhirDomain::Ood, yv);
    }
    let comb_rand = ch.sample_ext5();
    let mut cr_pow = comb_rand;
    for (&z, &yv) in ood0_pts.iter().zip(&ood0_vals) {
        glued.push(GluedClaim {
            scalar: cr_pow,
            fold_start: 0,
            y: z,
        });
        claim += cr_pow * yv;
        cr_pow *= comb_rand;
    }

    let mut current_root = root0;
    let mut residual = Vec::new();
    for r in 0..num_rounds {
        let log_leaves = params.log_leaves_at_round(r);
        let log_domain = params.log_domain_at_round(r);
        let alphas = verify_sumcheck_rounds(&mut claim, k, &mut reader, &mut ch)?;
        all_folds.extend_from_slice(&alphas);
        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_root = reader.read_digest64()?;
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(params.ood_samples);
            let ood_vals = reader.read_ext5_vec(params.ood_samples)?;
            for &yv in &ood_vals {
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_root, ood_pts, ood_vals))
        } else {
            let res_len = 1usize << params.final_log_len;
            residual = reader.read_ext5_vec(res_len)?;
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &residual);
            None
        };
        if params.query_pow_bits > 0 {
            let nonce = reader.read_val()?;
            ch.check_pow(params.query_pow_bits, nonce)?;
        }
        let queries = ch.sample_indices(log_leaves, params.queries[r]);
        let payload_bytes = if r == 0 {
            params.num_cols * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let opened = verify_pruned_opening(
            &mut reader,
            &current_root,
            log_leaves,
            &queries,
            payload_bytes,
            false,
        )?;
        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for (q, payload) in queries.iter().zip(opened.iter()) {
            let x_base = coset_base_point(*q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                decode_and_combine_base_leaf(payload, params.num_cols, k, gamma)?
            } else {
                decode_ext5_leaf(payload, k)?
            };
            let (fv, y) = fold_coset_ext5(lane_vals, x_base, &alphas);
            folded_vals.push(fv);
            ys.push(y);
        }
        if let Some((next_root, ood_pts, ood_vals)) = next_step {
            let shift_rand = ch.sample_ext5();
            let mut sr_pow = shift_rand;
            let fold_start = all_folds.len();
            for (&z, &yv) in ood_pts.iter().zip(&ood_vals) {
                glued.push(GluedClaim {
                    scalar: sr_pow,
                    fold_start,
                    y: z,
                });
                claim += sr_pow * yv;
                sr_pow *= shift_rand;
            }
            for (&y, &fv) in ys.iter().zip(&folded_vals) {
                glued.push(GluedClaim {
                    scalar: sr_pow,
                    fold_start,
                    y,
                });
                claim += sr_pow * fv;
                sr_pow *= shift_rand;
            }
            current_root = next_root;
        } else {
            for (qi, (&y, &fv)) in ys.iter().zip(&folded_vals).enumerate() {
                if horner_eval(&residual, y) != fv {
                    return Err(WireError::QueryMismatch {
                        round: r,
                        query: qi,
                    });
                }
            }
        }
    }
    let tail = verify_sumcheck_rounds(&mut claim, params.final_log_len, &mut reader, &mut ch)?;
    reader.finish()?;
    all_folds.extend_from_slice(&tail);
    let mut terminal_weight = crate::sumcheck::eq_eval(eval_point, &all_folds);
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    if terminal_weight * mle_eval(&residual, &tail) != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok(root0)
}
