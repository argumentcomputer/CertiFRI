//! ZOOK (`ePrint 2026/391`) zero-knowledge WHIR (`v7-whir-128-zk`,
//! header `[0xF9, 0x05, 0x00, 0x06]`), matching `Cryptix.CertiWHIR.verifyZkMulti`
//! and `Cryptix.CertiWHIR.verifyZk` **bit-for-bit**!
//!
//! ## Security guarantees (closes `P0-1.1` and `P0-1.2`):
//! 1. **Unconditional MSB Witness Blinding (`P0-1.2`, `P2-1`):**
//!    Every witness column `P_col` (length `N = 2^m`) is unconditionally blinded in
//!    the MSB variable (`P_ext(X) = P_col(X) + X^N P_rnd(X)`, length `2*N = 2^(m+1)`,
//!    evaluated at `ext_point = eval_point ++ [0]`). Because `x^N != 0` on the shifted
//!    coset `7 * <omega_D>` and `q_0 * 2^k + 5 * (ood_samples + 2) <= N`, ALL Round-0
//!    coset evaluations (including antipodal pairs `(x, -x)`) are jointly uniformly random
//!    (`tvDist = 0` for the Round-0 openings, and `tvDist = 0` for the full algebraic view
//!    conditioned on non-zero Fiat-Shamir challenges such as `zook_rho != 0`, matching
//!    `WhirZk.lean`'s `hρ : ρ ≠ 0`, i.e. unconditional `tvDist <= (m + 3)/p^5 ≈ 2^-315`).
//!    Raw unblinded witness columns are NEVER opened!
//! 2. **Strict ZOOK Fiat-Shamir Order (`P0-1.1`):**
//!    `root_0` (`64 B`, committing `C` MSB-blinded witness columns + `5` base columns
//!    encoding the uniform `Fp^5` masking polynomial `g_ext`, with `64 B` leaf salts)
//!    is observed, then **`maskTarget` (`40 B`) is read AND observed under
//!    `WhirDomain::Sumcheck` STRICTLY BEFORE squeezing `zookRho` and `batchGamma`**.
//! 3. **Single-`TxInit` Rust↔Lean Parity (`P1-1.1`):**
//!    Both `prove_whir_zk` (`num_cols >= 1`) and `prove_whir_zk_multi` share the exact
//!    unified `Cryptix.CertiWHIR.verifyZkMulti` / `verifyZk` wire layout.

use std::collections::BTreeMap;

use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use rayon::prelude::*;

use crate::WhirBackend;
use crate::field_ext5::{
    Digest64, EXT5_BYTES, Ext5, VAL_BYTES, Val, ext5_from_base, ext5_from_coeffs, horner_eval,
    val_from_le_bytes,
};
use crate::merkle::{
    MerkleTree, ZK_SUBSEED_KIND_COL, derive_zk_subseed, random_salt_seed, salt_seed_for_round,
    verify_pruned_opening,
};
use crate::sumcheck::{
    add_pow_weight_table, eq_eval, eq_table, mle_eval, pow_weight_eval, prove_sumcheck_rounds,
    verify_sumcheck_rounds,
};
use crate::transcript::{WhirChallenger, WhirDomain, build_whir_multi_init_seed};
use crate::whir::{
    PanelStreamConfig, WhirParams, WhirProofStats, build_paneled_base_merkle_tree,
    coset_base_point, decode_ext5_leaf, encode_base_columns, encode_ext5_poly, fold_coset_ext5,
    recompute_base_leaves_from_coeffs, write_base_leaf_payload, write_ext5_leaf_payload,
};
use crate::wire::{HEADER_ZK, ProofReader, ProofWriter, WireError, ZK_LEAF_SALT_BYTES};

/// Number of extra base-field columns holding the `Fp^5` ZOOK masking polynomial `g_ext`.
pub const ZOOK_MASK_BASE_COLS: usize = 5;

/// Generates uniform Goldilocks elements via keyed `BLAKE2b-512` counter mode
/// with exact rejection sampling (zero modulo bias) from an explicit 256-bit `seed`
/// (`whir-d2-interface-spec.md` §6, closes `audit-w3-helium` P2-1).
pub fn csprng_val_vec_with_seed(count: usize, seed: &[u8; 32]) -> Vec<Val> {
    if count == 0 {
        return Vec::new();
    }
    const CHUNK: usize = 4096;
    let mut out = vec![Val::ZERO; count];
    out.par_chunks_mut(CHUNK)
        .enumerate()
        .for_each(|(ci, dst)| {
            let mut p = blake2b_simd::Params::new();
            p.hash_length(64)
                .key(seed)
                .personal(b"ix/v7zk/csprng\0\0");
            let ci_le = (ci as u64).to_le_bytes();
            let mut ctr = 0u64;
            let mut buf = [0u8; 64];
            let mut pos = 64usize;
            for slot in dst.iter_mut() {
                loop {
                    if pos == 64 {
                        let mut msg = [0u8; 16];
                        msg[..8].copy_from_slice(&ci_le);
                        msg[8..16].copy_from_slice(&ctr.to_le_bytes());
                        ctr += 1;
                        buf.copy_from_slice(p.hash(&msg).as_bytes());
                        pos = 0;
                    }
                    let mut w = [0u8; 8];
                    w.copy_from_slice(&buf[pos..pos + 8]);
                    pos += 8;
                    let u = u64::from_le_bytes(w);
                    if u < 0xFFFF_FFFF_0000_0001 {
                        *slot = Val::new(u);
                        break;
                    }
                }
            }
        });
    out
}

/// Generates uniform OS CSPRNG Goldilocks elements via keyed `BLAKE2b-512`
/// counter mode with exact rejection sampling (zero modulo bias).
pub fn csprng_val_vec(count: usize) -> Vec<Val> {
    if count == 0 {
        return Vec::new();
    }
    let seed = random_salt_seed();
    csprng_val_vec_with_seed(count, &seed)
}

/// Applies MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`) with an
/// explicit randomizer slice `rnd` (length `col.len()`):
/// `ext[0..N] = col[0..N]` (MSB `b_m = 0`), `ext[N..2*N] = rnd[0..N]` (MSB `b_m = 1`).
pub fn msb_blind_column_with_rand(col: &[Val], rnd: &[Val]) -> Vec<Val> {
    assert_eq!(col.len(), rnd.len());
    let mut out = Vec::with_capacity(2 * col.len());
    out.extend_from_slice(col);
    out.extend_from_slice(rnd);
    out
}

/// Applies MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`) using
/// deterministic `BLAKE2b-512` CSPRNG when `zk_seed` is `Some(seed)`, or OS CSPRNG
/// when `None`.
pub fn msb_blind_column_seeded(
    col: &[Val],
    zk_seed: Option<&[u8; 32]>,
    col_idx: usize,
) -> Vec<Val> {
    let rnd = match zk_seed {
        Some(seed) => {
            let sub = derive_zk_subseed(seed, ZK_SUBSEED_KIND_COL, col_idx as u64);
            csprng_val_vec_with_seed(col.len(), &sub)
        }
        None => csprng_val_vec(col.len()),
    };
    msb_blind_column_with_rand(col, &rnd)
}

/// Applies MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`) using
/// uniform OS CSPRNG randomness (`P0-1.2` fix).
///
/// On the Round-0 coset `7 * <omega_D>`, `x^N != 0` everywhere, so any `t <= N`
/// distinct coset evaluations — including antipodal pairs `(x, -x)` — are jointly
/// uniform (`tvDist = 0` on the Round-0 evaluations; full-view `tvDist = 0` conditioned
/// on non-zero Fiat-Shamir challenges such as `zook_rho != 0`, unconditional
/// `tvDist <= (m + 3)/p^5 ≈ 2^-315`, matching `WhirZk.lean`'s `hρ : ρ ≠ 0`).
pub fn msb_blind_column(col: &[Val]) -> Vec<Val> {
    msb_blind_column_seeded(col, None, 0)
}

/// Decodes a Round-0 ZK leaf payload of `(num_cols + 5) * 2^k * 8 B` and combines:
/// `(Σ_{c=0}^{num_cols-1} γ^c * col_c[u]) + zook_rho * Ext5(col_{num_cols..num_cols+5}[u])`.
pub fn decode_and_combine_zk_base_leaf(
    payload: &[u8],
    num_cols: usize,
    k: usize,
    gamma: Ext5,
    zook_rho: Ext5,
) -> Result<Vec<Ext5>, WireError> {
    let lane_len = 1usize << k;
    let total_cols = num_cols + ZOOK_MASK_BASE_COLS;
    if payload.len() != total_cols * lane_len * VAL_BYTES {
        return Err(WireError::MerkleMismatch);
    }
    let mut combined = vec![Ext5::ZERO; lane_len];
    let mut gamma_pow = Ext5::ONE;
    for c in 0..num_cols {
        for (u, dst) in combined.iter_mut().enumerate().take(lane_len) {
            let off = (c * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload[off..off + 8].try_into().unwrap();
            let v = val_from_le_bytes(&bytes)?;
            *dst += gamma_pow * ext5_from_base(v);
        }
        gamma_pow *= gamma;
    }
    for (u, dst) in combined.iter_mut().enumerate().take(lane_len) {
        let mut coeffs = [Val::ZERO; 5];
        for (b, cslot) in coeffs.iter_mut().enumerate() {
            let c = num_cols + b;
            let off = (c * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload[off..off + 8].try_into().unwrap();
            *cslot = val_from_le_bytes(&bytes)?;
        }
        *dst += zook_rho * ext5_from_coeffs(coeffs);
    }
    Ok(combined)
}

/// Glued univariate evaluation claim `(weight_scalar, fold_start, point_y)`.
struct GluedClaim {
    scalar: Ext5,
    fold_start: usize,
    y: Ext5,
}

/// Pre-committed MSB-blinded Round-0 ZK oracle (`C` MSB-blinded witness columns +
/// `5` base columns encoding the uniform `Fp^5` masking polynomial `g_ext`),
/// reused by `hop4_air` so `root_0` is committed BEFORE sampling AIR/LogUp
/// challenges AND authenticates the outer AIR ZOOK mask `g_air` stored in
/// `g_ext[N .. N + total_slots]`.
pub struct CommittedZkOracle {
    /// Length `C + 5`, each column of length `2 * N = 2^(log_n + 1)`.
    pub ext_cols: Vec<Vec<Val>>,
    pub lde0: Option<RowMajorMatrix<Val>>,
    pub tree0: MerkleTree,
    pub root0: Digest64,
    pub panel_cols: usize,
    /// Optional caller-supplied deterministic seed forwarded to Round >= 1 leaf salts.
    pub zk_seed: Option<[u8; 32]>,
}

impl CommittedZkOracle {
    /// Extracts `g_ext[idx]` as an `Ext5` from the last 5 base columns.
    #[inline]
    pub fn mask_coeff(&self, num_cols: usize, idx: usize) -> Ext5 {
        ext5_from_coeffs([
            self.ext_cols[num_cols][idx],
            self.ext_cols[num_cols + 1][idx],
            self.ext_cols[num_cols + 2][idx],
            self.ext_cols[num_cols + 3][idx],
            self.ext_cols[num_cols + 4][idx],
        ])
    }
}

/// Builds MSB-blinded `ext_cols` (`C` witness columns + `5` mask columns) deterministically
/// from `zk_seed` when `Some(seed)` or from OS CSPRNG when `None`.
pub(crate) fn build_zk_ext_cols(
    params: &WhirParams,
    cols: &[Vec<Val>],
    zk_seed: Option<&[u8; 32]>,
) -> Vec<Vec<Val>> {
    let p_ext = params.zk_ext_params();
    let n_ext = 1usize << p_ext.log_n;
    let mut ext_cols: Vec<Vec<Val>> = Vec::with_capacity(params.num_cols + ZOOK_MASK_BASE_COLS);
    for (c, col) in cols.iter().enumerate() {
        ext_cols.push(msb_blind_column_seeded(col, zk_seed, c));
    }
    for m_idx in 0..ZOOK_MASK_BASE_COLS {
        let mask_col = match zk_seed {
            Some(seed) => {
                let sub =
                    derive_zk_subseed(seed, ZK_SUBSEED_KIND_COL, (params.num_cols + m_idx) as u64);
                csprng_val_vec_with_seed(n_ext, &sub)
            }
            None => csprng_val_vec(n_ext),
        };
        ext_cols.push(mask_col);
    }
    ext_cols
}

/// Builds a Round-0 MSB-blinded `C + 5` salted Merkle oracle (`64 B` leaf salts)
/// using OS CSPRNG entropy.
pub fn commit_zk_oracle(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
) -> CommittedZkOracle {
    commit_zk_oracle_paneled_seeded(params, cols, use_cut_tree, None, PanelStreamConfig::default())
}

/// Builds a Round-0 MSB-blinded `C + 5` salted Merkle oracle (`64 B` leaf salts),
/// using deterministic `BLAKE2b-512` CSPRNG + leaf-salt derivation when `zk_seed` is
/// `Some(seed)` and OS CSPRNG when `None` (closes `audit-w3-helium` P2-1).
pub fn commit_zk_oracle_seeded(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
    zk_seed: Option<&[u8; 32]>,
) -> CommittedZkOracle {
    commit_zk_oracle_paneled_seeded(
        params,
        cols,
        use_cut_tree,
        zk_seed,
        PanelStreamConfig::default(),
    )
}

/// Builds a Round-0 MSB-blinded `C + 5` salted Merkle oracle with explicit [`PanelStreamConfig`]
/// and optional deterministic `zk_seed`. Produces **100% bit-identical** `root0` and proofs
/// whether resident or panel-streamed mode is selected.
pub fn commit_zk_oracle_paneled_seeded(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
    zk_seed: Option<&[u8; 32]>,
    cfg: PanelStreamConfig,
) -> CommittedZkOracle {
    params.validate_zk().expect("valid ZK WhirParams");
    assert_eq!(cols.len(), params.num_cols);
    let n_base = 1usize << params.log_n;
    for col in cols {
        assert_eq!(col.len(), n_base);
    }
    let p_ext = params.zk_ext_params();
    let k = p_ext.folding_factor;

    let ext_cols = build_zk_ext_cols(params, cols, zk_seed);
    let salt_seed0 = salt_seed_for_round(zk_seed, 0);
    let domain_len = 1usize << p_ext.log_domain_at_round(0);
    let total_cols = params.num_cols + ZOOK_MASK_BASE_COLS;
    let lde_bytes = total_cols
        .saturating_mul(domain_len)
        .saturating_mul(VAL_BYTES);
    let can_stream = p_ext.log_n >= k;

    if can_stream && lde_bytes > cfg.resident_threshold_bytes {
        let tree0 = build_paneled_base_merkle_tree(
            &ext_cols,
            p_ext.log_n,
            p_ext.initial_log_inv_rate,
            k,
            use_cut_tree,
            Some(salt_seed0),
            cfg,
        );
        let root0 = tree0.root();
        return CommittedZkOracle {
            ext_cols,
            lde0: None,
            tree0,
            root0,
            panel_cols: cfg.panel_cols,
            zk_seed: zk_seed.copied(),
        };
    }

    let lde0 = encode_base_columns(&ext_cols, p_ext.log_n, p_ext.initial_log_inv_rate);
    let log_leaves0 = p_ext.log_leaves_at_round(0);
    let tree0 = if use_cut_tree {
        MerkleTree::build_cut(1usize << log_leaves0, Some(salt_seed0), |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    } else {
        MerkleTree::build_full(1usize << log_leaves0, Some(salt_seed0), |idx, buf| {
            write_base_leaf_payload(&lde0, idx, k, buf);
        })
    };
    let root0 = tree0.root();
    CommittedZkOracle {
        ext_cols,
        lde0: Some(lde0),
        tree0,
        root0,
        panel_cols: cfg.panel_cols,
        zk_seed: zk_seed.copied(),
    }
}

/// Optional extra linear-functional opening bundled into WHIR-ZK for `hop4_air`:
/// opens the witness columns at `(eval_point, msb_coord)` (with random `msb_coord = z_m`
/// in Hop-4 ZK, where the verifier explicitly rejects `z_m == 1` and `z_m != 0` holds
/// except with probability `1/p^5 ≈ 2^-320`, giving exact `tvDist = 0` conditioned on
/// non-zero Fiat-Shamir challenges and unconditional `tvDist <= (m + 3)/p^5 ≈ 2^-315`)
/// AND opens an arbitrary MSB-half sparse weight `W` (supported exclusively on `b_m = 1`,
/// indices `N .. N + msb_weights.len()`) against `(r_dots[0..C], mask_eval)`,
/// cryptographically authenticating ALL Hop-4 ZK-GKR and outer AIR ZOOK mask equations
/// via `root_0` with zero extra columns and zero extra Merkle trees!
#[derive(Clone, Debug)]
pub struct ExtraMaskOpening<'a> {
    /// MSB evaluation coordinate `z_m` appended to `eval_point` (`ext_point = eval_point ++ [msb_coord]`).
    pub msb_coord: Ext5,
    /// Dense prefix of MSB-half weights `W[N + off]` (`off = 0..msb_weights.len()`, `len <= N`).
    pub msb_weights: &'a [Ext5],
    /// Random-half inner products `⟨W, ext_cols[c]⟩` (`c = 0..C`),
    /// depending ONLY on the fresh CSPRNG upper half `rnd_c` (zero witness leakage!).
    pub r_dots: &'a [Ext5],
    /// Claimed mask inner product `⟨W, g_ext⟩`.
    pub mask_eval: Ext5,
}

/// Evaluates the multilinear extension of an MSB-half weight vector `msb_weights`
/// (supported on indices `N + off ↦ msb_weights[off]`, `off < msb_weights.len() <= N`)
/// at `full_point` (length `m + 1`, LSB-first, MSB bit at index `m`).
pub fn eval_msb_sparse_weight(msb_weights: &[Ext5], full_point: &[Ext5]) -> Ext5 {
    let m = full_point.len() - 1;
    let n = 1usize << m;
    assert!(msb_weights.len() <= n);
    if msb_weights.is_empty() {
        return Ext5::ZERO;
    }
    let s_bits = msb_weights.len().next_power_of_two().trailing_zeros() as usize;
    let eq_lo = eq_table(&full_point[..s_bits]);
    let mut hi_factor = full_point[m];
    for &fp in &full_point[s_bits..m] {
        hi_factor *= Ext5::ONE - fp;
    }
    let mut acc = Ext5::ZERO;
    for (off, &wt) in msb_weights.iter().enumerate() {
        acc += wt * eq_lo[off];
    }
    hi_factor * acc
}

/// Adds `beta * W` into the length-`2*N` WHIR weight table `w` on the MSB half `w[N .. N + len]`.
fn add_msb_sparse_weight_table(w: &mut [Ext5], beta: Ext5, msb_weights: &[Ext5]) {
    let n = w.len() / 2;
    assert_eq!(w.len(), 2 * n);
    assert!(msb_weights.len() <= n, "MSB mask weights exceed 2^log_n");
    for (off, &wt) in msb_weights.iter().enumerate() {
        w[n + off] += beta * wt;
    }
}

/// Core MSB-blinded WHIR-ZK prover over a pre-committed `CommittedZkOracle`.
/// When `extra_mask` is `None`, the wire format matches `Cryptix.CertiWHIR.verifyZkMulti`
/// (and `verifyZk` for `num_cols = 1`) **bit-for-bit**!
pub fn prove_whir_zk_precommitted(
    params: &WhirParams,
    oracle: CommittedZkOracle,
    eval_point: &[Ext5],
    extra_mask: Option<ExtraMaskOpening<'_>>,
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    let t0 = std::time::Instant::now();
    params.validate_zk().expect("valid ZK WhirParams");
    assert_eq!(eval_point.len(), params.log_n);
    assert_eq!(oracle.ext_cols.len(), params.num_cols + ZOOK_MASK_BASE_COLS);

    let p_ext = params.zk_ext_params();
    let n_ext = 1usize << p_ext.log_n;
    let k = p_ext.folding_factor;
    let num_rounds = p_ext.num_rounds();
    let root0 = oracle.root0;

    // MSB-blinded evaluation point: `ext_point = eval_point ++ [msb_coord]`.
    // In standalone WHIR-ZK (`extra_mask = None`), `msb_coord = 0` (`P̃_{c,ext}(z, 0) = P̃_c(z)`).
    // In Hop-4 ZK (`extra_mask = Some(em)`), `msb_coord = z_m` (verifier rejects `z_m == 1`;
    // `z_m != 0` except with probability `1/p^5`, matching `WhirZk.lean`'s `hρ : ρ ≠ 0`).
    let msb_coord = match &extra_mask {
        Some(em) => em.msb_coord,
        None => Ext5::ZERO,
    };
    let mut ext_point = Vec::with_capacity(p_ext.log_n);
    ext_point.extend_from_slice(eval_point);
    ext_point.push(msb_coord);

    let mut w = eq_table(&ext_point);
    // Witness targets `f̃_c(eval_point) = P̃_{c,ext}(eval_point ++ [0])` (MSB half has w[i]=0).
    let targets: Vec<Ext5> = (0..params.num_cols)
        .map(|c| {
            oracle.ext_cols[c]
                .par_iter()
                .zip(w.par_iter())
                .map(|(&ci, &wi)| ext5_from_base(ci) * wi)
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        })
        .collect();

    // `mask_target = g̃_ext(eval_point ++ [0])` — computed BEFORE squeezing `zook_rho`!
    let mask_target: Ext5 = (0..n_ext)
        .into_par_iter()
        .map(|i| oracle.mask_coeff(params.num_cols, i) * w[i])
        .reduce(|| Ext5::ZERO, |a, b| a + b);

    // Bind witness `(params, eval_point, targets)` under `WHIR_TX_INIT`.
    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        &targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);

    // 1. Transmit & observe `root_0`.
    writer.push_digest64(&root0);
    ch.observe_digest64(&root0);

    // 2. STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1):
    //    Write & observe `mask_target` BEFORE squeezing `zook_rho` and `gamma`!
    writer.push_ext5(mask_target);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

    if let Some(ref em) = extra_mask {
        assert_eq!(em.r_dots.len(), params.num_cols);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.msb_coord);
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, em.r_dots);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.mask_eval);
    }

    let zook_rho = ch.sample_ext5();
    let gamma = ch.sample_ext5();
    let beta_mask = if extra_mask.is_some() {
        ch.sample_ext5()
    } else {
        Ext5::ZERO
    };

    let mut gamma_pows = Vec::with_capacity(params.num_cols);
    let mut gp = Ext5::ONE;
    for _ in 0..params.num_cols {
        gamma_pows.push(gp);
        gp *= gamma;
    }

    let mut claim = zook_rho * mask_target;
    for (&gc, &tc) in gamma_pows.iter().zip(&targets) {
        claim += gc * tc;
    }
    if let Some(ref em) = extra_mask {
        let mut extra_claim = zook_rho * em.mask_eval;
        for (&gc, &rd) in gamma_pows.iter().zip(em.r_dots.iter()) {
            extra_claim += gc * rd;
        }
        claim += beta_mask * extra_claim;
        add_msb_sparse_weight_table(&mut w, beta_mask, em.msb_weights);
    }

    // Virtual combined polynomial `h_ext = (Σ γ^c P_{c,ext}) + zook_rho * g_ext`.
    let mut h: Vec<Ext5> = (0..n_ext)
        .into_par_iter()
        .map(|i| {
            let mut acc = Ext5::ZERO;
            for (c, &gc) in gamma_pows.iter().enumerate() {
                acc += gc * ext5_from_base(oracle.ext_cols[c][i]);
            }
            acc + zook_rho * oracle.mask_coeff(params.num_cols, i)
        })
        .collect();
    let zk_seed = oracle.zk_seed;
    let panel_cols0 = oracle.panel_cols;
    // Keep `ext_cols` only until Round 0 query opening when `lde0` is panel-streamed (`None`).
    let mut ext_cols_for_r0 = if oracle.lde0.is_none() {
        Some(oracle.ext_cols)
    } else {
        drop(oracle.ext_cols);
        None
    };

    let mut stats = WhirProofStats::default();

    // 3. Round-0 OOD samples on `h_ext`.
    let ood0_pts = ch.sample_ext5_vec(p_ext.ood_samples);
    let ood0_vals: Vec<Ext5> = ood0_pts.par_iter().map(|&z| horner_eval(&h, z)).collect();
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

    let mut cur_base_lde: Option<RowMajorMatrix<Val>> = oracle.lde0;
    let mut cur_ext_lde: Option<RowMajorMatrix<Val>> = None;
    let mut cur_tree = oracle.tree0;

    for r in 0..num_rounds {
        let log_leaves = p_ext.log_leaves_at_round(r);
        let log_domain = p_ext.log_domain_at_round(r);

        let alphas = prove_sumcheck_rounds(&mut h, &mut w, &mut claim, k, &mut writer, &mut ch);

        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_m = p_ext.vars_at_round(r + 1);
            let next_b = p_ext.log_inv_rate_at_round(r + 1);
            let next_log_leaves = p_ext.log_leaves_at_round(r + 1);
            let next_lde = encode_ext5_poly(&h, next_m, next_b);
            let salt_seed_r = salt_seed_for_round(zk_seed.as_ref(), r + 1);
            let next_tree = if use_cut_tree {
                MerkleTree::build_cut(1usize << next_log_leaves, Some(salt_seed_r), |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            } else {
                MerkleTree::build_full(1usize << next_log_leaves, Some(salt_seed_r), |idx, buf| {
                    write_ext5_leaf_payload(&next_lde, idx, k, buf);
                })
            };
            let next_root = next_tree.root();
            writer.push_digest64(&next_root);
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(p_ext.ood_samples);
            let ood_vals: Vec<Ext5> = ood_pts.par_iter().map(|&z| horner_eval(&h, z)).collect();
            for &yv in &ood_vals {
                writer.push_ext5(yv);
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_tree, next_lde, ood_pts, ood_vals))
        } else {
            stats.residual_bytes = h.len() * EXT5_BYTES;
            writer.push_ext5_slice(&h);
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &h);
            None
        };

        if p_ext.query_pow_bits > 0 {
            let nonce = ch.grind_pow(p_ext.query_pow_bits);
            writer.push_val(nonce);
        }
        let queries = ch.sample_indices(log_leaves, p_ext.queries[r]);

        let mut r0_recomputed: Option<BTreeMap<usize, Vec<u8>>> = None;
        let (opening_bytes, sib_count) = if r == 0 {
            if let Some(lde) = cur_base_lde.as_ref() {
                cur_tree.open_pruned(&queries, |idx, buf| {
                    write_base_leaf_payload(lde, idx, k, buf);
                })
            } else {
                let touched = cur_tree.touched_leaves(&queries);
                let map = recompute_base_leaves_from_coeffs(
                    ext_cols_for_r0.as_ref().expect("ext_cols retained for streamed Round-0"),
                    p_ext.log_n,
                    p_ext.initial_log_inv_rate,
                    k,
                    &touched,
                    panel_cols0,
                );
                let res = cur_tree.open_pruned(&queries, |idx, buf| {
                    buf.extend_from_slice(&map[&idx]);
                });
                r0_recomputed = Some(map);
                res
            }
        } else {
            let lde = cur_ext_lde.as_ref().unwrap();
            cur_tree.open_pruned(&queries, |idx, buf| {
                write_ext5_leaf_payload(lde, idx, k, buf);
            })
        };
        let leaf_unit = if r == 0 {
            (p_ext.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let mut uniq = queries.clone();
        uniq.sort_unstable();
        uniq.dedup();
        stats.round_leaf_bytes.push(uniq.len() * leaf_unit);
        stats.round_salt_bytes.push(uniq.len() * ZK_LEAF_SALT_BYTES);
        stats.round_sibling_count.push(sib_count);
        writer.push_opening(opening_bytes);

        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for &q in &queries {
            let x_base = coset_base_point(q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                if let Some(lde) = cur_base_lde.as_ref() {
                    let mut buf = Vec::new();
                    write_base_leaf_payload(lde, q, k, &mut buf);
                    decode_and_combine_zk_base_leaf(&buf, p_ext.num_cols, k, gamma, zook_rho)
                        .unwrap()
                } else {
                    let buf = &r0_recomputed.as_ref().unwrap()[&q];
                    decode_and_combine_zk_base_leaf(buf, p_ext.num_cols, k, gamma, zook_rho)
                        .unwrap()
                }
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
        if r == 0 {
            ext_cols_for_r0 = None;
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
                assert_eq!(horner_eval(&h, y), fv, "ZK prover final query {qi} mismatch");
            }
        }
    }

    let _tail = prove_sumcheck_rounds(
        &mut h,
        &mut w,
        &mut claim,
        p_ext.final_log_len,
        &mut writer,
        &mut ch,
    );

    stats.front_bytes = writer.front_len();
    stats.openings_bytes = writer.openings_bytes();
    let proof = writer.into_proof();
    stats.total_bytes = proof.len();
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, targets, mask_target, stats)
}

/// Core MSB-blinded WHIR-ZK verifier. When `extra_mask` is `None`, matches
/// `Cryptix.CertiWHIR.verifyZkMulti` (and `verifyZk` for `num_cols = 1`) **bit-for-bit**!
pub fn verify_whir_zk_with_weight(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
    extra_mask: Option<ExtraMaskOpening<'_>>,
) -> Result<(Digest64, Ext5), WireError> {
    params.validate_zk()?;
    if eval_point.len() != params.log_n || targets.len() != params.num_cols {
        return Err(WireError::InvalidParams("eval_point/targets length mismatch"));
    }
    let p_ext = params.zk_ext_params();
    let msb_coord = match &extra_mask {
        Some(em) => em.msb_coord,
        None => Ext5::ZERO,
    };
    let mut ext_point = Vec::with_capacity(p_ext.log_n);
    ext_point.extend_from_slice(eval_point);
    ext_point.push(msb_coord);

    let mut reader = ProofReader::new(proof, HEADER_ZK)?;
    let init_seed = build_whir_multi_init_seed(
        HEADER_ZK,
        &params.init_seed_scalars(ZK_LEAF_SALT_BYTES),
        &params.queries,
        eval_point,
        targets,
    );
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    // STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1):
    // Read & observe `mask_target` BEFORE squeezing `zook_rho` and `gamma`!
    let mask_target = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, mask_target);

    if let Some(ref em) = extra_mask {
        if em.r_dots.len() != params.num_cols {
            return Err(WireError::InvalidParams("r_dots length != num_cols"));
        }
        if em.msb_weights.len() > (1usize << params.log_n) {
            return Err(WireError::InvalidParams("msb_weights exceeds 2^log_n"));
        }
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.msb_coord);
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, em.r_dots);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, em.mask_eval);
    }

    let zook_rho = ch.sample_ext5();
    let gamma = ch.sample_ext5();
    let beta_mask = if extra_mask.is_some() {
        ch.sample_ext5()
    } else {
        Ext5::ZERO
    };

    let mut claim = zook_rho * mask_target;
    let mut gp = Ext5::ONE;
    for &tc in targets {
        claim += gp * tc;
        gp *= gamma;
    }
    if let Some(ref em) = extra_mask {
        let mut extra_claim = zook_rho * em.mask_eval;
        let mut gp2 = Ext5::ONE;
        for &rd in em.r_dots {
            extra_claim += gp2 * rd;
            gp2 *= gamma;
        }
        claim += beta_mask * extra_claim;
    }

    let k = p_ext.folding_factor;
    let num_rounds = p_ext.num_rounds();
    let mut all_folds: Vec<Ext5> = Vec::with_capacity(p_ext.log_n);
    let mut glued: Vec<GluedClaim> = Vec::new();

    let ood0_pts = ch.sample_ext5_vec(p_ext.ood_samples);
    let ood0_vals = reader.read_ext5_vec(p_ext.ood_samples)?;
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
        let log_leaves = p_ext.log_leaves_at_round(r);
        let log_domain = p_ext.log_domain_at_round(r);
        let alphas = verify_sumcheck_rounds(&mut claim, k, &mut reader, &mut ch)?;
        all_folds.extend_from_slice(&alphas);
        let is_final = r + 1 == num_rounds;
        let next_step = if !is_final {
            let next_root = reader.read_digest64()?;
            ch.observe_digest64(&next_root);
            let ood_pts = ch.sample_ext5_vec(p_ext.ood_samples);
            let ood_vals = reader.read_ext5_vec(p_ext.ood_samples)?;
            for &yv in &ood_vals {
                ch.observe_tagged_ext5(WhirDomain::Ood, yv);
            }
            Some((next_root, ood_pts, ood_vals))
        } else {
            let res_len = 1usize << p_ext.final_log_len;
            residual = reader.read_ext5_vec(res_len)?;
            ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &residual);
            None
        };
        if p_ext.query_pow_bits > 0 {
            let nonce = reader.read_val()?;
            ch.check_pow(p_ext.query_pow_bits, nonce)?;
        }
        let queries = ch.sample_indices(log_leaves, p_ext.queries[r]);
        let payload_bytes = if r == 0 {
            (p_ext.num_cols + ZOOK_MASK_BASE_COLS) * (1usize << k) * VAL_BYTES
        } else {
            (1usize << k) * EXT5_BYTES
        };
        let opened = verify_pruned_opening(
            &mut reader,
            &current_root,
            log_leaves,
            &queries,
            payload_bytes,
            true,
        )?;
        let mut ys = Vec::with_capacity(queries.len());
        let mut folded_vals = Vec::with_capacity(queries.len());
        for (q, payload) in queries.iter().zip(opened.iter()) {
            let x_base = coset_base_point(*q, log_leaves, log_domain);
            let lane_vals = if r == 0 {
                decode_and_combine_zk_base_leaf(payload, p_ext.num_cols, k, gamma, zook_rho)?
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
    let tail = verify_sumcheck_rounds(&mut claim, p_ext.final_log_len, &mut reader, &mut ch)?;
    reader.finish()?;
    all_folds.extend_from_slice(&tail);
    let mut terminal_weight = eq_eval(&ext_point, &all_folds);
    if let Some(ref em) = extra_mask {
        terminal_weight += beta_mask * eval_msb_sparse_weight(em.msb_weights, &all_folds);
    }
    for g in &glued {
        terminal_weight += g.scalar * pow_weight_eval(g.y, &all_folds[g.fold_start..]);
    }
    if terminal_weight * mle_eval(&residual, &tail) != claim {
        return Err(WireError::TerminalMismatch);
    }
    Ok((root0, mask_target))
}

/// Proves a hiding `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) matching
/// `Cryptix.CertiWHIR.verifyZk` (`num_cols == 1`) and `verifyZkMulti` **bit-for-bit**
/// (MSB witness blinding, strict ZOOK FS order, `64 B` leaf salts, single-`TxInit`),
/// using deterministic `BLAKE2b-512` CSPRNG + leaf salts when `zk_seed` is `Some(seed)`
/// and OS CSPRNG when `None` (closes `audit-w3-helium` P2-1).
pub fn prove_whir_zk_seeded(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
    zk_seed: Option<&[u8; 32]>,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    let t0 = std::time::Instant::now();
    let oracle = commit_zk_oracle_seeded(params, cols, use_cut_tree, zk_seed);
    let (proof, root0, targets, mask_target, mut stats) =
        prove_whir_zk_precommitted(params, oracle, eval_point, None, use_cut_tree);
    stats.prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (proof, root0, targets, mask_target, stats)
}

/// Proves a hiding `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) matching
/// `Cryptix.CertiWHIR.verifyZk` (`num_cols == 1`) and `verifyZkMulti` **bit-for-bit**
/// (MSB witness blinding, strict ZOOK FS order, `64 B` leaf salts, single-`TxInit`).
pub fn prove_whir_zk(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    prove_whir_zk_seeded(params, cols, eval_point, use_cut_tree, None)
}

/// Proves a hiding `v7-whir-128-zk` proof using the specified [`WhirBackend`] and optional `zk_seed`.
pub fn prove_whir_zk_with_backend_seeded(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
    backend: WhirBackend,
    zk_seed: Option<&[u8; 32]>,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    match backend {
        WhirBackend::Cpu => prove_whir_zk_seeded(params, cols, eval_point, use_cut_tree, zk_seed),
        #[cfg(feature = "cuda")]
        WhirBackend::Cuda => prove_whir_zk_cuda_seeded(params, cols, eval_point, use_cut_tree, zk_seed),
    }
}

/// Proves a hiding `v7-whir-128-zk` proof using the specified [`WhirBackend`].
pub fn prove_whir_zk_with_backend(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
    backend: WhirBackend,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    prove_whir_zk_with_backend_seeded(params, cols, eval_point, use_cut_tree, backend, None)
}

/// Proves a hiding `v7-whir-128-zk` proof on NVIDIA CUDA GPU with optional deterministic `zk_seed`.
#[cfg(feature = "cuda")]
pub fn prove_whir_zk_cuda_seeded(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
    zk_seed: Option<&[u8; 32]>,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    crate::cuda::CudaContext::default()
        .prove_whir_zk_seeded(params, cols, eval_point, use_cut_tree, zk_seed)
        .expect("CUDA prove_whir_zk_seeded failed")
}

/// Proves a hiding `v7-whir-128-zk` proof on NVIDIA CUDA GPU, preserving MSB
/// witness blinding (`P0-1.2`), strict ZOOK Fiat-Shamir ordering (`P0-1.1`),
/// and `64 B` keyed `BLAKE2b-512` leaf salts.
#[cfg(feature = "cuda")]
pub fn prove_whir_zk_cuda(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5, WhirProofStats) {
    prove_whir_zk_cuda_seeded(params, cols, eval_point, use_cut_tree, None)
}

/// Proves a hiding multi-column `v7-whir-128-zk` proof matching
/// `Cryptix.CertiWHIR.verifyZkMulti` **bit-for-bit**.
pub fn prove_whir_zk_multi(
    params: &WhirParams,
    cols: &[Vec<Val>],
    eval_point: &[Ext5],
    use_cut_tree: bool,
) -> (Vec<u8>, Digest64, Vec<Ext5>, Ext5) {
    let (proof, root0, targets, mask_target, _stats) =
        prove_whir_zk(params, cols, eval_point, use_cut_tree);
    (proof, root0, targets, mask_target)
}

/// Verifies a hiding `v7-whir-128-zk` proof matching `Cryptix.CertiWHIR.verifyZk`
/// (`targets.len() == 1`) and `verifyZkMulti` **bit-for-bit**.
pub fn verify_whir_zk(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<(Digest64, Ext5), WireError> {
    verify_whir_zk_with_weight(params, proof, eval_point, targets, None)
}

/// Verifies a hiding multi-column `v7-whir-128-zk` proof matching
/// `Cryptix.CertiWHIR.verifyZkMulti` **bit-for-bit**.
pub fn verify_whir_zk_multi(
    params: &WhirParams,
    proof: &[u8],
    eval_point: &[Ext5],
    targets: &[Ext5],
) -> Result<(Digest64, Ext5), WireError> {
    verify_whir_zk_with_weight(params, proof, eval_point, targets, None)
}
