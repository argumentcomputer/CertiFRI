//! Generic `C = 20`-column, `4`-row LSB-banked AIR + `4`-ary GKR Rational LogUp +
//! degree-5 outer AIR + degree-2 shift-batching sumcheck engine over unmodified
//! `CertiWHIR` (`whir-d2-interface-spec.md` §4.3).
//!
//! Used uniformly by BOTH:
//! - **`Hop 3` (`hop3_v7_aggr_air.rs`):** transparent `F9 04` fixed-VK `BatchVerifierV7`
//!   (`S <= 8` shards), and
//! - **`Hop 4` (`hop4_whir_ver_air.rs`):** hiding `F9 05` ZK (`< 500 KiB`) / transparent
//!   `F9 04` verifying `Hop 3`'s `F9 04` proof.
//!
//! ## Zero-Knowledge & Security Guarantees
//! 1. **Commit `root_0` FIRST:** all `C = 20` witness columns (MSB-blinded in ZK mode,
//!    with caller-supplied `zk_seed: Option<&[u8; 32]>` or OS CSPRNG) are committed in
//!    `root_0` and absorbed BEFORE sampling `alpha_lu`, `beta_bus`, or any AIR challenge.
//! 2. **`4`-Ary GKR Rational LogUp (`L_gkr = m + 2`, `16` leaves/macro-row):**
//!    - Cuts `L = 24` GKR proof bytes from `39.88 KiB` to `32.38 KiB`, delivering
//!      `488.39 KiB` (`v7-J` ZK) and `~495.1 KiB` (`CDHZ25` ZK) strictly `< 512,000 B`.
//!    - Verifier binds public statement tuples on `TAG_PUB_IO` directly at GKR layer 0
//!      via `v_num_0 = pub_rat * v_den_0` (zero extra proof bytes!).
//!    - In ZK mode, exact `tvDist = 0` conditioned on non-zero Fiat-Shamir challenges
//!      (`alpha_lu ∉ Fp`, `y_*, z_m, z_m_sh, zook_rho != 0`); all `2*L_layers + 4` mask
//!      linear functionals on `g_ext` (`982` slots at `m = 22`) are batched under `η` and
//!      authenticated inside WHIR-ZK via ONE `ExtraMaskOpening`.
//! 3. **Degree-2 Shift-Batching Sumcheck:** reduces all `80` banked `W_cur` + `32` shifted
//!    `W_shift` (`π_a, π_b, π_c, π_d`) evaluations to ONE standard `C = 20` WHIR opening.

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use rayon::prelude::*;

pub use crate::gadgets::AirSpec;
use crate::WhirBackend;
use crate::field_ext5::{Digest64, Ext5, Val, ext5_from_base, ext5_from_coeffs};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, LOGUP_LEAVES_PER_MACRO,
    compute_pub_io_rational_sum, load_macro_row_and_shift,
};
use crate::sumcheck::{
    ZookMaskPoly, blake2b_pred_macro_rows, build_shift_batch_weight_tables, eq_eval, eq_table,
    eval_shift_batch_weights, fold_lsb_once, fold_pair, interpolate_small_nodes,
    recv_sumcheck_poly, send_sumcheck_poly,
};
use crate::transcript::{WhirChallenger, WhirDomain};
use crate::whir::{
    PanelStreamConfig, WhirParams, WhirProofStats, commit_base_oracle, commit_base_oracle_paneled,
    prove_whir_precommitted, verify_whir_multi,
};
use crate::wire::{
    HEADER_TRANSPARENT, HEADER_ZK, ProofReader, ProofWriter, WireError, ZK_LEAF_SALT_BYTES,
};
use crate::zook::{
    ExtraMaskOpening, commit_zk_oracle_paneled_seeded, commit_zk_oracle_seeded,
    prove_whir_zk_precommitted, verify_whir_zk_with_weight,
};

/// Combined end-to-end AIR + GKR-LogUp + WHIR proof size & timing summary.
#[derive(Clone, Debug)]
pub struct Hop4ProofStats {
    pub total_bytes: usize,
    pub air_sumcheck_bytes: usize,
    pub whir_stats: WhirProofStats,
    pub prove_ms: f64,
    pub verify_ms: f64,
}

/// Builds the canonical `air_section` challenger init seed (`whir-d2-interface-spec.md` §4.3):
/// `WHIR_TX_INIT.hashBytes(header4 || init_seed_scalars(saltB) || queries || pub_io_bytes)`.
pub fn build_air_init_seed(
    header: [u8; 4],
    params: &WhirParams,
    salt_bytes: usize,
    pub_io_bytes: &[u8],
) -> [u8; 64] {
    let scalars = params.init_seed_scalars(salt_bytes);
    let mut buf = Vec::with_capacity(4 + scalars.len() * 8 + params.queries.len() * 8 + pub_io_bytes.len());
    buf.extend_from_slice(&header);
    for &s in &scalars {
        buf.extend_from_slice(&s.to_le_bytes());
    }
    for &q in &params.queries {
        buf.extend_from_slice(&(q as u64).to_le_bytes());
    }
    buf.extend_from_slice(pub_io_bytes);
    WhirDomain::TxInit.hash_bytes(&buf)
}

/// Returns `true` iff `x ∈ Ext5` lies in the prime base field `Fp` (`c1..c4 == 0`).
#[inline]
pub(crate) fn is_base_field_ext5(x: Ext5) -> bool {
    let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x);
    s[1] == Val::ZERO && s[2] == Val::ZERO && s[3] == Val::ZERO && s[4] == Val::ZERO
}

/// Bilinear fold of 4 values `(v0, v1, v2, v3)` at `(b0, b1)` (LSB-first: `b0` = bit 0, `b1` = bit 1).
#[inline]
pub(crate) fn fold_quad(v0: Ext5, v1: Ext5, v2: Ext5, v3: Ext5, b0: Ext5, b1: Ext5) -> Ext5 {
    fold_pair(fold_pair(v0, v1, b0), fold_pair(v2, v3, b0), b1)
}

/// `4`-ary rational-addition GKR gate (degree `4` in `(n0..3, d0..3)`):
/// `(n0*d1*d2*d3 + n1*d0*d2*d3 + n2*d0*d1*d3 + n3*d0*d1*d2) + lam * (d0*d1*d2*d3)`.
#[inline]
pub(crate) fn gate_4ary(n: &[Ext5; 4], d: &[Ext5; 4], lam: Ext5) -> Ext5 {
    let d01 = d[0] * d[1];
    let d23 = d[2] * d[3];
    let num = (n[0] * d[1] + n[1] * d[0]) * d23 + (n[2] * d[3] + n[3] * d[2]) * d01;
    let den = d01 * d23;
    num + lam * den
}

/// Binary rational-addition GKR gate (degree `2` in `(n0, n1, d0, d1)`).
#[inline]
pub(crate) fn gate_binary(n: &[Ext5; 2], d: &[Ext5; 2], lam: Ext5) -> Ext5 {
    (n[0] * d[1] + n[1] * d[0]) + lam * (d[0] * d[1])
}

/// Layer schedule `(depth_bits, step_bits)` for `4`-ary GKR over `l_gkr = m + 2` bits:
/// - If `l_gkr` is even: `(0, 2), (2, 2), ..., (l_gkr - 2, 2)` (`l_gkr / 2` `4`-ary layers).
/// - If `l_gkr` is odd: `(0, 1), (1, 2), (3, 2), ..., (l_gkr - 2, 2)` (`1` binary + `(l_gkr - 1)/2` `4`-ary).
pub fn gkr_layer_schedule(l_gkr: usize) -> Vec<(usize, usize)> {
    assert!(l_gkr >= 2);
    let mut out = Vec::new();
    let mut depth = 0usize;
    if (l_gkr & 1) == 1 {
        out.push((0, 1));
        depth = 1;
    }
    while depth < l_gkr {
        out.push((depth, 2));
        depth += 2;
    }
    out
}

#[inline]
fn gkr_parent_4ary(n: &[Ext5], d: &[Ext5]) -> (Ext5, Ext5) {
    let d01 = d[0] * d[1];
    let d23 = d[2] * d[3];
    let num = (n[0] * d[1] + n[1] * d[0]) * d23 + (n[2] * d[3] + n[3] * d[2]) * d01;
    (num, d01 * d23)
}

/// Builds the `4`-ary (with optional top binary layer if `L_gkr` odd) rational-addition GKR
/// tree over `2^{m+2}` leaves (`16` leaves per macro-row).
///
/// `layers_num[k]` and `layers_den[k]` hold the `2^{depth_k}` nodes at the input of layer `k`,
/// with the last pair empty when the CPU caller defers leaf storage.
#[allow(clippy::type_complexity)]
fn build_gkr_logup_tree_4ary<A: AirSpec>(
    air: &A,
    cols: &[Vec<Val>],
    log_n: usize,
    alpha_lu: Ext5,
    beta_bus: Ext5,
    defer_leaves: bool,
) -> (Vec<(usize, usize)>, Vec<Vec<Ext5>>, Vec<Vec<Ext5>>) {
    let m_hi = log_n - 2;
    let num_macro = 1usize << m_hi;
    let l_gkr = log_n + 2;
    let schedule = gkr_layer_schedule(l_gkr);
    let num_layers = schedule.len();

    let mut layers_num: Vec<Vec<Ext5>> = vec![Vec::new(); num_layers + 1];
    let mut layers_den: Vec<Vec<Ext5>> = vec![Vec::new(); num_layers + 1];

    // A whole bottom gate lies within a single macro-row. Allow the
    // external CPU prover to retain just the four parents per row.
    let bottom = num_layers - usize::from(defer_leaves);
    let width = if defer_leaves { LOGUP_LEAVES_PER_MACRO / 4 } else { LOGUP_LEAVES_PER_MACRO };
    let mut bottom_n = vec![Ext5::ZERO; num_macro * width];
    let mut bottom_d = vec![Ext5::ZERO; num_macro * width];
    bottom_n.par_chunks_exact_mut(width)
        .zip(bottom_d.par_chunks_exact_mut(width))
        .enumerate()
        .for_each(|(g, (ns, ds))| {
            let (wc, ws) = load_macro_row_and_shift(cols, g);
            let (n, d) = air.eval_macro_row_16_leaves_base(g, m_hi, &wc, &ws, alpha_lu, beta_bus);
            if defer_leaves {
                for i in 0..width {
                    (ns[i], ds[i]) = gkr_parent_4ary(&n[4 * i..], &d[4 * i..]);
                }
            } else {
                ns.copy_from_slice(&n);
                ds.copy_from_slice(&d);
            }
        });
    layers_num[bottom] = bottom_n;
    layers_den[bottom] = bottom_d;

    for k in (0..bottom).rev() {
        let (depth, step) = schedule[k];
        let parent_len = 1usize << depth;
        let prev_n = &layers_num[k + 1];
        let prev_d = &layers_den[k + 1];
        let (cur_n, cur_d): (Vec<Ext5>, Vec<Ext5>) = if step == 2 {
            (0..parent_len)
                .into_par_iter()
                .map(|i| gkr_parent_4ary(&prev_n[4 * i..], &prev_d[4 * i..]))
                .unzip()
        } else {
            (0..parent_len)
                .into_par_iter()
                .map(|i| {
                    let n0 = prev_n[2 * i];
                    let n1 = prev_n[2 * i + 1];
                    let d0 = prev_d[2 * i];
                    let d1 = prev_d[2 * i + 1];
                    (n0 * d1 + n1 * d0, d0 * d1)
                })
                .unzip()
        };
        layers_num[k] = cur_n;
        layers_den[k] = cur_d;
    }

    (schedule, layers_num, layers_den)
}

/// Regenerate the bottom layer only after releasing all large parent
/// layers. Write each macro-row directly into child-major sumcheck order.
/// At log_n=27 the eight vectors occupy 40 GiB together. During eq_table
/// construction at most 7.5 GiB more is live alongside the 20 GiB trace.
fn gkr_leaf_columns<A: AirSpec>(
    air: &A,
    cols: &[Vec<Val>],
    log_n: usize,
    alpha_lu: Ext5,
    beta_bus: Ext5,
) -> ([Vec<Ext5>; 4], [Vec<Ext5>; 4]) {
    const _: () = assert!(LOGUP_LEAVES_PER_MACRO == 16);
    let len = 1usize << log_n;
    let mut cn = core::array::from_fn(|_| vec![Ext5::ZERO; len]);
    let mut cd = core::array::from_fn(|_| vec![Ext5::ZERO; len]);
    let [n0, n1, n2, n3] = &mut cn;
    let [d0, d1, d2, d3] = &mut cd;
    (
        n0.par_chunks_exact_mut(4), n1.par_chunks_exact_mut(4),
        n2.par_chunks_exact_mut(4), n3.par_chunks_exact_mut(4),
        d0.par_chunks_exact_mut(4), d1.par_chunks_exact_mut(4),
        d2.par_chunks_exact_mut(4), d3.par_chunks_exact_mut(4),
    )
        .into_par_iter()
        .enumerate()
        .for_each(|(g, (n0, n1, n2, n3, d0, d1, d2, d3))| {
            let (wc, ws) = load_macro_row_and_shift(cols, g);
            let (n, d) = air.eval_macro_row_16_leaves_base(
                g, log_n - 2, &wc, &ws, alpha_lu, beta_bus,
            );
            let ns = [n0, n1, n2, n3];
            for (child, (nc, dc)) in ns.into_iter().zip([d0, d1, d2, d3]).enumerate() {
                for i in 0..4 {
                    nc[i] = n[4 * i + child];
                    dc[i] = d[4 * i + child];
                }
            }
        });
    (cn, cd)
}

/// Evaluates one degree-5 `4`-ary GKR sumcheck round at `t = 0, 1, 2, 3, 4, 5`.
fn eval_gkr_4ary_round(
    eq_l: &[Ext5],
    cn: &[Vec<Ext5>; 4],
    cd: &[Vec<Ext5>; 4],
    lam: Ext5,
    pairs: usize,
) -> [Ext5; 6] {
    let eval_pair = |p: usize| -> [Ext5; 6] {
        let eq0 = eq_l[2 * p];
        let deq = eq_l[2 * p + 1] - eq0;
        let mut n0 = [Ext5::ZERO; 4];
        let mut dn = [Ext5::ZERO; 4];
        let mut d0 = [Ext5::ZERO; 4];
        let mut dd = [Ext5::ZERO; 4];
        for c in 0..4usize {
            n0[c] = cn[c][2 * p];
            dn[c] = cn[c][2 * p + 1] - n0[c];
            d0[c] = cd[c][2 * p];
            dd[c] = cd[c][2 * p + 1] - d0[c];
        }
        let mut acc = [Ext5::ZERO; 6];
        for (t, dst) in acc.iter_mut().enumerate() {
            let tf = ext5_from_base(Val::from_u64(t as u64));
            let eqt = eq0 + deq * tf;
            let nt: [Ext5; 4] = core::array::from_fn(|c| n0[c] + dn[c] * tf);
            let dt: [Ext5; 4] = core::array::from_fn(|c| d0[c] + dd[c] * tf);
            *dst = eqt * gate_4ary(&nt, &dt, lam);
        }
        acc
    };
    if pairs >= 2048 {
        (0..pairs)
            .into_par_iter()
            .map(eval_pair)
            .reduce(
                || [Ext5::ZERO; 6],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    } else {
        let mut sum = [Ext5::ZERO; 6];
        for p in 0..pairs {
            let v = eval_pair(p);
            for i in 0..6usize {
                sum[i] += v[i];
            }
        }
        sum
    }
}

/// Builds the `4`-row banked `W_cur[4][20]` and `W_shift[32]` macro-row tables (length `2^{m-2}`).
fn build_macro_tables_ext5(
    cols: &[Vec<Val>],
    log_n: usize,
) -> (Vec<Vec<Ext5>>, Vec<Vec<Ext5>>) {
    let m_hi = log_n - 2;
    let num_macro = 1usize << m_hi;
    // `cur_w` flattened as `bank * 20 + col` (`80` vectors of length `num_macro`).
    let cur_w: Vec<Vec<Ext5>> = (0..AIR_BANKS * AIR_NUM_COLS)
        .into_par_iter()
        .map(|slot| {
            let b = slot / AIR_NUM_COLS;
            let c = slot % AIR_NUM_COLS;
            let col = &cols[c];
            (0..num_macro)
                .map(|g| ext5_from_base(col[(g << 2) + b]))
                .collect()
        })
        .collect();
    // `cur_shift` (`40` vectors of length `num_macro`: 32 byte-state + 8 P0-1 selector shifts).
    let cur_shift: Vec<Vec<Ext5>> = (0..AIR_SHIFT_EVALS)
        .into_par_iter()
        .map(|idx| {
            let mut v = vec![Ext5::ZERO; num_macro];
            if idx < 32 {
                let group = idx / 8;
                let j = idx % 8;
                let col = if group == 0 || group == 2 {
                    &cols[j]
                } else {
                    &cols[8 + j]
                };
                let bank = if group < 2 { 2usize } else { 3usize };
                for (g, dst) in v.iter_mut().enumerate().take(num_macro).skip(4) {
                    let (pa, pb, pc, pd) = blake2b_pred_macro_rows(g).unwrap();
                    let pred = match group {
                        0 => pa,
                        1 => pc,
                        2 => pb,
                        _ => pd,
                    };
                    *dst = ext5_from_base(col[(pred << 2) + bank]);
                }
            } else {
                let sel_col = 16 + (idx - 32) / 4; // 16 = s_G, 17 = s_B_init (bank 3)
                let r = (idx - 32) % 4;
                let col = &cols[sel_col];
                for (g, dst) in v.iter_mut().enumerate().take(num_macro).skip(4) {
                    let (pa, pb, pc, pd) = blake2b_pred_macro_rows(g).unwrap();
                    let pred = [pa, pb, pc, pd][r];
                    *dst = ext5_from_base(col[(pred << 2) + 3]);
                }
            }
            v
        })
        .collect();
    (cur_w, cur_shift)
}

/// Fold two base-field entries at an extension challenge.
#[inline]
fn fold_base_pair(lo: Val, hi: Val, alpha: Ext5) -> Ext5 {
    ext5_from_base(lo) + alpha * (hi - lo)
}

/// Build the 120 extension columns directly at the first or second
/// challenge. In the latter case each output uses four raw macro-rows.
fn folded_macro_tables(cols: &[Vec<Val>], pairs: usize, alpha: Ext5, second: Option<Ext5>)
    -> (Vec<Vec<Ext5>>, Vec<Vec<Ext5>>)
{
    const WIDTH: usize = AIR_BANKS * AIR_NUM_COLS;
    let mut columns: Vec<Vec<_>> = (0..WIDTH + AIR_SHIFT_EVALS)
        .into_par_iter()
        .map(|slot| {
            let get = |g: usize| {
                if slot < WIDTH {
                    return cols[slot % AIR_NUM_COLS][4 * g + slot / AIR_NUM_COLS];
                }
                let Some((a, b, c, d)) = blake2b_pred_macro_rows(g) else {
                    return Val::ZERO;
                };
                let i = slot - WIDTH;
                match i {
                    0..=7 => cols[i][4 * a + 2],
                    8..=15 => cols[i][4 * c + 2],
                    16..=23 => cols[i - 16][4 * b + 3],
                    24..=31 => cols[i - 16][4 * d + 3],
                    _ => cols[16 + (i - 32) / 4][4 * [a, b, c, d][i % 4] + 3],
                }
            };
            if let Some(beta) = second {
                (0..pairs)
                    .map(|i| {
                        let a = fold_base_pair(get(4*i), get(4*i+1), alpha);
                        let b = fold_base_pair(get(4*i+2), get(4*i+3), alpha);
                        fold_pair(a, b, beta)
                    })
                    .collect()
            } else {
                (0..pairs)
                    .map(|i| fold_pair(ext5_from_base(get(2*i)), ext5_from_base(get(2*i+1)), alpha))
                    .collect()
            }
        })
        .collect();
    let shifted = columns.split_off(WIDTH);
    (columns, shifted)
}

/// Evaluates one degree-5 `4`-row banked outer AIR + LogUp-leaf sumcheck round at `t = 0..=5`.
#[allow(clippy::too_many_arguments)]
fn eval_banked_air_round<A: AirSpec>(
    air: &A,
    m_hi: usize,
    round_j: usize,
    z_prefix: &[Ext5],
    r_slot: &[Ext5; 4],
    eq_tau: &[Ext5],
    eq_rlu: &[Ext5],
    base: Option<&[Vec<Val>]>,
    cur_w: &[Vec<Ext5>],
    cur_shift: &[Vec<Ext5>],
    zeta: Ext5,
    alpha_lu: Ext5,
    beta_bus: Ext5,
    lam_num: Ext5,
    lam_den: Ext5,
    lu_scale: Ext5,
    pairs: usize,
) -> [Ext5; 6] {
    let eval_pair = |p: usize| -> [Ext5; 6] {
        let e0 = eq_tau[2 * p];
        let de = eq_tau[2 * p + 1] - e0;
        let l0 = eq_rlu[2 * p];
        let dl = eq_rlu[2 * p + 1] - l0;

        let mut w0 = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let mut dw = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let mut s0 = [Ext5::ZERO; AIR_SHIFT_EVALS];
        let mut ds = [Ext5::ZERO; AIR_SHIFT_EVALS];
        if let (Some(cols), 1) = (base, round_j) {
            // The first challenge has been sampled, but we have not
            // allocated half-height tables. Recover their two adjacent
            // entries including each raw row's own shifted predecessors.
            let alpha = z_prefix[0];
            let (a, sa) = load_macro_row_and_shift(cols, 4 * p);
            let (b, sb) = load_macro_row_and_shift(cols, 4 * p + 1);
            let (c, sc) = load_macro_row_and_shift(cols, 4 * p + 2);
            let (d, sd) = load_macro_row_and_shift(cols, 4 * p + 3);
            for bank in 0..AIR_BANKS {
                for k in 0..AIR_NUM_COLS {
                    let lo = fold_base_pair(a[bank][k], b[bank][k], alpha);
                    let hi = fold_base_pair(c[bank][k], d[bank][k], alpha);
                    w0[bank][k] = lo;
                    dw[bank][k] = hi - lo;
                }
            }
            for k in 0..AIR_SHIFT_EVALS {
                let lo = fold_base_pair(sa[k], sb[k], alpha);
                let hi = fold_base_pair(sc[k], sd[k], alpha);
                s0[k] = lo;
                ds[k] = hi - lo;
            }
        } else if let Some(cols) = base {
            debug_assert_eq!(round_j, 0);
            let (lo, ls) = load_macro_row_and_shift(cols, 2 * p);
            let (hi, hs) = load_macro_row_and_shift(cols, 2 * p + 1);
            for b in 0..AIR_BANKS {
                for c in 0..AIR_NUM_COLS {
                    w0[b][c] = ext5_from_base(lo[b][c]);
                    dw[b][c] = ext5_from_base(hi[b][c] - lo[b][c]);
                }
            }
            for k in 0..AIR_SHIFT_EVALS {
                s0[k] = ext5_from_base(ls[k]);
                ds[k] = ext5_from_base(hs[k] - ls[k]);
            }
        } else {
            for b in 0..AIR_BANKS {
                for c in 0..AIR_NUM_COLS {
                    let idx = b * AIR_NUM_COLS + c;
                    let v0 = cur_w[idx][2 * p];
                    w0[b][c] = v0;
                    dw[b][c] = cur_w[idx][2 * p + 1] - v0;
                }
            }
            for k in 0..AIR_SHIFT_EVALS {
                let v0 = cur_shift[k][2 * p];
                s0[k] = v0;
                ds[k] = cur_shift[k][2 * p + 1] - v0;
            }
        }

        let mut z_pt = vec![Ext5::ZERO; m_hi];
        z_pt[..round_j].copy_from_slice(z_prefix);
        for (k, dst) in z_pt.iter_mut().enumerate().take(m_hi).skip(round_j + 1) {
            if ((p >> (k - round_j - 1)) & 1) == 1 {
                *dst = Ext5::ONE;
            }
        }

        let mut acc = [Ext5::ZERO; 6];
        for (t, dst) in acc.iter_mut().enumerate() {
            let tf = ext5_from_base(Val::from_u64(t as u64));
            z_pt[round_j] = tf;
            let et = e0 + de * tf;
            let lt = l0 + dl * tf;
            let mut wt = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
            for b in 0..AIR_BANKS {
                for c in 0..AIR_NUM_COLS {
                    wt[b][c] = w0[b][c] + dw[b][c] * tf;
                }
            }
            let st: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|k| s0[k] + ds[k] * tf);
            let air_v = air.eval_air_constraints(&z_pt, &wt, &st, zeta);
            let (lu_n, lu_d) =
                air.eval_logup_leaves_folded(&z_pt, r_slot, &wt, &st, alpha_lu, beta_bus);
            *dst = et * air_v + lu_scale * lt * (lam_num * lu_n + lam_den * lu_d);
        }
        acc
    };

    if pairs >= 256 {
        (0..pairs)
            .into_par_iter()
            .map(eval_pair)
            .reduce(
                || [Ext5::ZERO; 6],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    } else {
        let mut sum = [Ext5::ZERO; 6];
        for p in 0..pairs {
            let v = eval_pair(p);
            for i in 0..6usize {
                sum[i] += v[i];
            }
        }
        sum
    }
}

/// Evaluates one degree-2 round polynomial for the 4-group shift-batching inner product
/// `Σ_G Σ_x w_G(x) * f_G(x)` at `t = 0, 1, 2`.
fn shift_batch_deg2_coeffs(
    f_groups: &[Vec<Ext5>; 4],
    w_groups: &[Vec<Ext5>; 4],
    claim: Ext5,
) -> [Ext5; 3] {
    let pairs = f_groups[0].len() / 2;
    let eval_pair = |p: usize| -> (Ext5, Ext5, Ext5) {
        let mut q0 = Ext5::ZERO;
        let mut q1 = Ext5::ZERO;
        let mut q2 = Ext5::ZERO;
        for g in 0..4usize {
            let f0 = f_groups[g][2 * p];
            let f1 = f_groups[g][2 * p + 1];
            let w0 = w_groups[g][2 * p];
            let w1 = w_groups[g][2 * p + 1];
            let f2 = f1 + f1 - f0;
            let w2 = w1 + w1 - w0;
            q0 += f0 * w0;
            q1 += f1 * w1;
            q2 += f2 * w2;
        }
        (q0, q1, q2)
    };
    let (q0, q1, q2) = if pairs >= 2048 {
        (0..pairs).into_par_iter().map(eval_pair).reduce(
            || (Ext5::ZERO, Ext5::ZERO, Ext5::ZERO),
            |(a0, a1, a2), (b0, b1, b2)| (a0 + b0, a1 + b1, a2 + b2),
        )
    } else {
        let mut acc = (Ext5::ZERO, Ext5::ZERO, Ext5::ZERO);
        for p in 0..pairs {
            let v = eval_pair(p);
            acc.0 += v.0;
            acc.1 += v.1;
            acc.2 += v.2;
        }
        acc
    };
    let inv2 = crate::field_ext5::inv_pow2_ext5(1);
    let c0 = q0;
    let c2 = (q0 + q2) * inv2 - q1;
    let c1 = claim - (c0 + c0) - c2;
    [c0, c1, c2]
}

/* ============================================================================
 * Transparent `air_section` Prover & Verifier (`F9 04`, `Hop 3` & `Hop 4`)
 * ============================================================================ */

/// Full parsed transparent `air_section` verification transcript (also consumed by
/// `Hop 4` in-circuit verifier `hop4_whir_ver_air.rs` to trace-generate verification of `Hop 3`).
#[derive(Clone, Debug)]
pub struct AirTransparentVerifyResult {
    pub root0: Digest64,
    pub alpha_lu: Ext5,
    pub beta_bus: Ext5,
    pub z_hi: Vec<Ext5>,
    pub w_cur: [[Ext5; AIR_NUM_COLS]; AIR_BANKS],
    pub w_shift: [Ext5; AIR_SHIFT_EVALS],
    pub z_whir: Vec<Ext5>,
    pub targets: [Ext5; AIR_NUM_COLS],
}

/// Experimental PCS obligation left by the transparent AIR verifier.
///
/// Each target is the multilinear evaluation of one Goldilocks column, in
/// trace order, at the shared LSB-first quintic extension point. The caller
/// must authenticate all 20 evaluations under `root0` before accepting.
///
/// An fp128 PCS needs a separate proof of this evaluation relation. One
/// option commits to canonical 64-bit entries and verifies their multilinear
/// folds using range-checked Goldilocks arithmetic in the outer relation.
/// Represent each Ext5 value by five coefficients, enforce reduction modulo
/// the Goldilocks prime and X^5 - 3, and bind the same commitment, point
/// and targets. Casting coefficients to fp128 alone does not preserve these
/// field operations.
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use = "the returned trace evaluations still require authentication"]
pub struct ExternalAirOpening {
    pub root0: Digest64,
    pub point: Vec<Ext5>,
    pub targets: [Ext5; AIR_NUM_COLS],
}

/// Experimental AIR, GKR LogUp and shift-batching proof before the PCS step.
/// Only `payload` is serialized. A verifier derives `opening` independently.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalAirProof {
    pub payload: Vec<u8>,
    pub opening: ExternalAirOpening,
}

fn validate_air_columns(cols: &[Vec<Val>], log_n: usize) -> Result<(), WireError> {
    // The GKR tree indexes 2^(log_n + 2) leaves.
    if !(5..=32).contains(&log_n) || log_n + 2 >= usize::BITS as usize {
        return Err(WireError::InvalidParams("unsupported AIR trace height"));
    }
    let n = 1usize << log_n;
    if cols.len() != AIR_NUM_COLS || cols.iter().any(|col| col.len() != n) {
        return Err(WireError::InvalidParams("expected 20 AIR columns of length 2^log_n"));
    }
    Ok(())
}

// Factor eq(point, row) at the low/high bit boundary. Both tables are
// shared by every column, with O(sqrt(N)) auxiliary field elements.
fn air_targets(cols: &[Vec<Val>], point: &[Ext5]) -> [Ext5; AIR_NUM_COLS] {
    let (low_bits, high_bits) = point.split_at(point.len() / 2);
    let low = eq_table(low_bits);
    let high = eq_table(high_bits);
    let mut targets = [Ext5::ZERO; AIR_NUM_COLS];
    targets.par_iter_mut().zip(cols.par_iter()).for_each(|(dst, col)| {
        *dst = col
            .par_chunks_exact(low.len())
            .zip(high.par_iter())
            .map(|(block, &weight)| {
                let partial = block.iter().zip(&low).fold(Ext5::ZERO, |acc, (&x, &w)| {
                    acc + w * x
                });
                partial * weight
            })
            .reduce(|| Ext5::ZERO, |a, b| a + b);
    });
    targets
}

/// Check a disclosed trace against all 20 external opening targets on CPU.
/// The caller must separately check that this trace commits to the root.
pub fn check_air_targets(
    cols: &[Vec<Val>],
    opening: &ExternalAirOpening,
) -> Result<(), WireError> {
    validate_air_columns(cols, opening.point.len())?;
    if air_targets(cols, &opening.point) != opening.targets {
        return Err(WireError::TerminalMismatch);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn prove_gkr_logup_4ary_transparent<A: AirSpec>(
    air: &A,
    cols: &[Vec<Val>],
    log_n: usize,
    alpha_lu: Ext5,
    beta_bus: Ext5,
    pub_rat: Ext5,
    writer: &mut ProofWriter,
    ch: &mut WhirChallenger,
    compact_cpu: bool,
    #[cfg(feature = "cuda")] cuda_ctx: Option<crate::cuda::CudaContext>,
) -> Result<(Vec<Ext5>, Ext5, Ext5), WireError> {
    let (schedule, mut layers_num, mut layers_den) =
        build_gkr_logup_tree_4ary(air, cols, log_n, alpha_lu, beta_bus, compact_cpu);
    let den_0 = layers_den[0][0];
    if den_0 == Ext5::ZERO || layers_num[0][0] != pub_rat * den_0 {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    writer.push_ext5(den_0);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, den_0);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(log_n + 2);
    let mut v_num = pub_rat * den_0;
    let mut v_den = den_0;

    for (k, &(l, step)) in schedule.iter().enumerate() {
        let lam = ch.sample_ext5();
        let mut claim = v_num + lam * v_den;
        let arity = 1usize << step;
        let deg = if step == 2 { 5usize } else { 3usize };
        let len = 1usize << l;

        let (u_l, children_n, children_d): (Vec<Ext5>, Vec<Ext5>, Vec<Ext5>) = if l == 0 {
            let cn = layers_num[k + 1][..arity].to_vec();
            let cd = layers_den[k + 1][..arity].to_vec();
            (Vec::new(), cn, cd)
        } else if step == 2 {
            let (mut cn, mut cd) = if compact_cpu && k + 1 == schedule.len() {
                gkr_leaf_columns(air, cols, log_n, alpha_lu, beta_bus)
            } else {
                let mut cn = core::array::from_fn(|_| Vec::with_capacity(len));
                let mut cd = core::array::from_fn(|_| Vec::with_capacity(len));
                for i in 0..len {
                    for c in 0..4usize {
                        cn[c].push(layers_num[k + 1][4 * i + c]);
                        cd[c].push(layers_den[k + 1][4 * i + c]);
                    }
                }
                layers_num[k + 1] = Vec::new();
                layers_den[k + 1] = Vec::new();
                (cn, cd)
            };
            #[cfg(feature = "cuda")]
            let gpu_res = if let Some(ctx) = cuda_ctx.filter(|_| len >= 2 * crate::cuda::GPU_SUMCHECK_MIN_PAIRS) {
                match ctx.init_gkr_4ary_state(&r_cur, &cn, &cd) {
                    Ok(mut st) => {
                        let mut u_l = Vec::with_capacity(l);
                        for _ in 0..l {
                            let evals = st.eval_round(lam).expect("CUDA gkr_4ary eval_round failed");
                            let coeffs = interpolate_small_nodes(&evals);
                            let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                            claim = next_claim;
                            u_l.push(alpha);
                            st.fold_lsb(alpha).expect("CUDA gkr_4ary fold_lsb failed");
                        }
                        let (_eq_v, on, od) = st.finish_scalars().expect("CUDA gkr_4ary finish failed");
                        Some((u_l, on.to_vec(), od.to_vec()))
                    }
                    Err(e) => {
                        eprintln!(
                            "[whir-cuda] gkr_4ary layer len={len} VRAM tight ({e}); falling back to CPU for this layer"
                        );
                        None
                    }
                }
            } else {
                None
            };
            #[cfg(not(feature = "cuda"))]
            let gpu_res: Option<(Vec<Ext5>, Vec<Ext5>, Vec<Ext5>)> = None;

            if let Some(res) = gpu_res {
                res
            } else {
                let mut eq_l = eq_table(&r_cur);
                let mut cur_len = len;
                let mut u_l = Vec::with_capacity(l);
                for _ in 0..l {
                    let evals = eval_gkr_4ary_round(&eq_l, &cn, &cd, lam, cur_len / 2);
                    let coeffs = interpolate_small_nodes(&evals);
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    eq_l = fold_lsb_once(&eq_l, alpha);
                    for c in 0..4usize {
                        cn[c] = fold_lsb_once(&cn[c], alpha);
                        cd[c] = fold_lsb_once(&cd[c], alpha);
                    }
                    cur_len /= 2;
                }
                let out_n = vec![cn[0][0], cn[1][0], cn[2][0], cn[3][0]];
                let out_d = vec![cd[0][0], cd[1][0], cd[2][0], cd[3][0]];
                (u_l, out_n, out_d)
            }
        } else {
            // Binary layer at `l > 0` (unreachable since binary only runs at `l == 0`, kept for completeness).
            unreachable!("binary layer only occurs at l == 0")
        };
        let _ = deg;

        let mut flat = Vec::with_capacity(2 * arity);
        flat.extend_from_slice(&children_n);
        flat.extend_from_slice(&children_d);
        for &v in &flat {
            writer.push_ext5(v);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat);

        if step == 2 {
            let b0 = ch.sample_ext5();
            let b1 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 2);
            r_next.push(b0);
            r_next.push(b1);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_quad(children_n[0], children_n[1], children_n[2], children_n[3], b0, b1);
            v_den = fold_quad(children_d[0], children_d[1], children_d[2], children_d[3], b0, b1);
        } else {
            let b0 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 1);
            r_next.push(b0);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_pair(children_n[0], children_n[1], b0);
            v_den = fold_pair(children_d[0], children_d[1], b0);
        }
    }

    Ok((r_cur, v_num, v_den))
}

fn verify_gkr_logup_4ary_transparent(
    log_n: usize,
    pub_rat: Ext5,
    reader: &mut ProofReader<'_>,
    ch: &mut WhirChallenger,
) -> Result<(Vec<Ext5>, Ext5, Ext5), WireError> {
    let schedule = gkr_layer_schedule(log_n + 2);
    let den_0 = reader.read_ext5()?;
    if den_0 == Ext5::ZERO {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, den_0);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(log_n + 2);
    let mut v_num = pub_rat * den_0;
    let mut v_den = den_0;

    for &(l, step) in &schedule {
        let lam = ch.sample_ext5();
        let mut claim = v_num + lam * v_den;
        let deg = if step == 2 { 5usize } else { 3usize };
        let arity = 1usize << step;

        let mut u_l = Vec::with_capacity(l);
        for _ in 0..l {
            let (alpha, next_claim) = recv_sumcheck_poly(deg, claim, reader, ch)?;
            claim = next_claim;
            u_l.push(alpha);
        }

        let flat = reader.read_ext5_vec(2 * arity)?;
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat);
        let eq_v = if l == 0 {
            Ext5::ONE
        } else {
            eq_eval(&r_cur, &u_l)
        };
        let gate_val = if step == 2 {
            let cn = [flat[0], flat[1], flat[2], flat[3]];
            let cd = [flat[4], flat[5], flat[6], flat[7]];
            gate_4ary(&cn, &cd, lam)
        } else {
            let cn = [flat[0], flat[1]];
            let cd = [flat[2], flat[3]];
            gate_binary(&cn, &cd, lam)
        };
        if eq_v * gate_val != claim {
            return Err(WireError::Hop4ConstraintMismatch);
        }

        if step == 2 {
            let b0 = ch.sample_ext5();
            let b1 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 2);
            r_next.push(b0);
            r_next.push(b1);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_quad(flat[0], flat[1], flat[2], flat[3], b0, b1);
            v_den = fold_quad(flat[4], flat[5], flat[6], flat[7], b0, b1);
        } else {
            let b0 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 1);
            r_next.push(b0);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_pair(flat[0], flat[1], b0);
            v_den = fold_pair(flat[2], flat[3], b0);
        }
    }

    Ok((r_cur, v_num, v_den))
}

struct OuterAirTransparentProveResult {
    z_whir: Vec<Ext5>,
    targets: [Ext5; AIR_NUM_COLS],
    air_section: Vec<u8>,
}

fn run_air_outer_prove_transparent<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    cols: &[Vec<Val>],
    root0: &Digest64,
    compact_cpu: bool,
    #[cfg(feature = "cuda")] cuda_ctx: Option<crate::cuda::CudaContext>,
) -> Result<OuterAirTransparentProveResult, WireError> {
    assert_eq!(params.num_cols, AIR_NUM_COLS);
    assert!(params.log_n >= 5);
    let m_hi = params.log_n - 2;
    let pub_io = air.pub_io_bytes();
    let init_seed = build_air_init_seed(HEADER_TRANSPARENT, params, 0, &pub_io);
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_TRANSPARENT);

    // 1. Commit `root0` FIRST.
    writer.push_digest64(root0);
    ch.observe_digest64(root0);

    // 2. Bus challenges + `4`-ary GKR Rational LogUp over `L_gkr = m + 2`.
    let alpha_lu = ch.sample_ext5();
    let beta_bus = ch.sample_ext5();
    let pub_rat = compute_pub_io_rational_sum(&air.pub_io_bus_tuples(), alpha_lu, beta_bus)
        .ok_or(WireError::Hop4ConstraintMismatch)?;
    let (r_lu, v_num, v_den) = prove_gkr_logup_4ary_transparent(
        air,
        cols,
        params.log_n,
        alpha_lu,
        beta_bus,
        pub_rat,
        &mut writer,
        &mut ch,
        compact_cpu,
        #[cfg(feature = "cuda")]
        cuda_ctx,
    )?;
    let r_slot: [Ext5; 4] = [r_lu[0], r_lu[1], r_lu[2], r_lu[3]];
    let r_hi_lu = &r_lu[4..];

    // 3. Outer degree-5 banked AIR + LogUp-leaf sumcheck (`m_hi = m - 2` rounds).
    let tau_hi = ch.sample_ext5_vec(m_hi);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let mut claim = lam_num * v_num + lam_den * v_den;
    let mut eq_tau = eq_table(&tau_hi);
    let mut eq_rlu = eq_table(r_hi_lu);
    let (mut cur_w, mut cur_shift) = (Vec::new(), Vec::new());
    let mut cur_len = 1usize << m_hi;
    let mut z_hi = Vec::with_capacity(m_hi);

    // At log_n=27 a half-height bank table alone needs 75 GiB.
    // The second challenge brings the total table size to 37.5 GiB.
    let materialize_after = usize::from(compact_cpu);
    for j in 0..m_hi {
        let evals = eval_banked_air_round(
            air,
            m_hi,
            j,
            &z_hi,
            &r_slot,
            &eq_tau,
            &eq_rlu,
            (j <= materialize_after).then_some(cols),
            &cur_w,
            &cur_shift,
            zeta,
            alpha_lu,
            beta_bus,
            lam_num,
            lam_den,
            Ext5::ONE,
            cur_len / 2,
        );
        // Reject a bad witness before the sumcheck sender's debug assertion.
        if evals[0] + evals[1] != claim {
            return Err(WireError::Hop4ConstraintMismatch);
        }
        let coeffs = interpolate_small_nodes(&evals);
        let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
        claim = next_claim;
        z_hi.push(alpha);
        eq_tau = fold_lsb_once(&eq_tau, alpha);
        eq_rlu = fold_lsb_once(&eq_rlu, alpha);
        if j == materialize_after {
            (cur_w, cur_shift) =
                folded_macro_tables(cols, cur_len / 2, z_hi[0], z_hi.get(1).copied());
        } else if j > materialize_after {
            // The inner folds are also parallel. Bound simultaneous
            // allocations for the largest columns to 8 x 160 MiB.
            let batch = if compact_cpu && cur_len >= 1 << 20 { 8 } else { cur_w.len() };
            for table in [&mut cur_w, &mut cur_shift] {
                for chunk in table.chunks_mut(batch) {
                    chunk.par_iter_mut().for_each(|col| *col = fold_lsb_once(col, alpha));
                }
            }
        }
        cur_len /= 2;
    }

    let mut flat_evals = Vec::with_capacity(AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS);
    let mut w_cur_final = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    for b in 0..AIR_BANKS {
        for c in 0..AIR_NUM_COLS {
            let v = cur_w[b * AIR_NUM_COLS + c][0];
            w_cur_final[b][c] = v;
            flat_evals.push(v);
        }
    }
    let mut w_shift_final = [Ext5::ZERO; AIR_SHIFT_EVALS];
    for k in 0..AIR_SHIFT_EVALS {
        let v = cur_shift[k][0];
        w_shift_final[k] = v;
        flat_evals.push(v);
    }
    for &v in &flat_evals {
        writer.push_ext5(v);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat_evals);

    // 4. Degree-2 shift-batching sumcheck (`m` rounds) → ONE standard WHIR opening.
    let z_0 = ch.sample_ext5();
    let z_1 = ch.sample_ext5();
    let mu_a = ch.sample_ext5();
    let mu_b = ch.sample_ext5();
    let mu_c = ch.sample_ext5();
    let mu_d = ch.sample_ext5();
    let gamma_sh = ch.sample_ext5();

    let eq_b = [
        (Ext5::ONE - z_0) * (Ext5::ONE - z_1),
        z_0 * (Ext5::ONE - z_1),
        (Ext5::ONE - z_0) * z_1,
        z_0 * z_1,
    ];
    let mut gamma_pows = [Ext5::ONE; AIR_NUM_COLS];
    for c in 1..AIR_NUM_COLS {
        gamma_pows[c] = gamma_pows[c - 1] * gamma_sh;
    }

    let mut claim_sh = Ext5::ZERO;
    for c in 0..AIR_NUM_COLS {
        let cur_c = eq_b[0] * w_cur_final[0][c]
            + eq_b[1] * w_cur_final[1][c]
            + eq_b[2] * w_cur_final[2][c]
            + eq_b[3] * w_cur_final[3][c];
        let term = if c < 8 {
            cur_c + mu_a * w_shift_final[c] + mu_b * w_shift_final[16 + c]
        } else if c < 16 {
            cur_c + mu_c * w_shift_final[c] + mu_d * w_shift_final[16 + c]
        } else if c == 16 {
            cur_c
                + mu_a * w_shift_final[32]
                + mu_b * w_shift_final[33]
                + mu_c * w_shift_final[34]
                + mu_d * w_shift_final[35]
        } else if c == 17 {
            cur_c
                + mu_a * w_shift_final[36]
                + mu_b * w_shift_final[37]
                + mu_c * w_shift_final[38]
                + mu_d * w_shift_final[39]
        } else {
            cur_c
        };
        claim_sh += gamma_pows[c] * term;
    }

    let n = 1usize << params.log_n;
    let mut f_groups: [Vec<Ext5>; 4] = [
        (0..n)
            .into_par_iter()
            .map(|i| {
                let mut a = Ext5::ZERO;
                for c in 0..8usize {
                    a += gamma_pows[c] * ext5_from_base(cols[c][i]);
                }
                a
            })
            .collect(),
        (0..n)
            .into_par_iter()
            .map(|i| {
                let mut a = Ext5::ZERO;
                for c in 8..16usize {
                    a += gamma_pows[c] * ext5_from_base(cols[c][i]);
                }
                a
            })
            .collect(),
        (0..n)
            .into_par_iter()
            .map(|i| {
                let mut a = Ext5::ZERO;
                for c in 16..18usize {
                    a += gamma_pows[c] * ext5_from_base(cols[c][i]);
                }
                a
            })
            .collect(),
        (0..n)
            .into_par_iter()
            .map(|i| {
                let mut a = Ext5::ZERO;
                for c in 18..20usize {
                    a += gamma_pows[c] * ext5_from_base(cols[c][i]);
                }
                a
            })
            .collect(),
    ];
    let mut w_groups = build_shift_batch_weight_tables(z_0, z_1, &z_hi, mu_a, mu_b, mu_c, mu_d);

    let mut z_whir = Vec::with_capacity(params.log_n);
    for _ in 0..params.log_n {
        let coeffs = shift_batch_deg2_coeffs(&f_groups, &w_groups, claim_sh);
        let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim_sh, &mut writer, &mut ch);
        claim_sh = next_claim;
        z_whir.push(alpha);
        for g in 0..4usize {
            f_groups[g] = fold_lsb_once(&f_groups[g], alpha);
            w_groups[g] = fold_lsb_once(&w_groups[g], alpha);
        }
    }

    let targets = air_targets(cols, &z_whir);
    for &t in &targets {
        writer.push_ext5(t);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &targets);

    Ok(OuterAirTransparentProveResult {
        z_whir,
        targets,
        air_section: writer.into_proof(),
    })
}

/// Parses and cryptographically verifies a transparent `air_section` against `air` and `params`.
pub fn parse_air_transparent_section<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    air_bytes: &[u8],
) -> Result<AirTransparentVerifyResult, WireError> {
    if params.num_cols != AIR_NUM_COLS || params.log_n < 5 {
        return Err(WireError::InvalidParams("AIR requires C = 20 and log_n >= 5"));
    }
    let m_hi = params.log_n - 2;
    let mut reader = ProofReader::new(air_bytes, HEADER_TRANSPARENT)?;
    let pub_io = air.pub_io_bytes();
    let init_seed = build_air_init_seed(HEADER_TRANSPARENT, params, 0, &pub_io);
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    let alpha_lu = ch.sample_ext5();
    let beta_bus = ch.sample_ext5();
    let pub_rat = compute_pub_io_rational_sum(&air.pub_io_bus_tuples(), alpha_lu, beta_bus)
        .ok_or(WireError::Hop4ConstraintMismatch)?;
    let (r_lu, v_num, v_den) =
        verify_gkr_logup_4ary_transparent(params.log_n, pub_rat, &mut reader, &mut ch)?;
    let r_slot: [Ext5; 4] = [r_lu[0], r_lu[1], r_lu[2], r_lu[3]];
    let r_hi_lu = &r_lu[4..];

    let tau_hi = ch.sample_ext5_vec(m_hi);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let mut claim = lam_num * v_num + lam_den * v_den;
    let mut z_hi = Vec::with_capacity(m_hi);
    for _ in 0..m_hi {
        let (alpha, next_claim) = recv_sumcheck_poly(5, claim, &mut reader, &mut ch)?;
        claim = next_claim;
        z_hi.push(alpha);
    }

    let flat_evals = reader.read_ext5_vec(AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat_evals);
    let mut w_cur = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    for b in 0..AIR_BANKS {
        for c in 0..AIR_NUM_COLS {
            w_cur[b][c] = flat_evals[b * AIR_NUM_COLS + c];
        }
    }
    let mut w_shift = [Ext5::ZERO; AIR_SHIFT_EVALS];
    w_shift.copy_from_slice(&flat_evals[AIR_BANKS * AIR_NUM_COLS..]);

    let eq_tau_z = eq_eval(&tau_hi, &z_hi);
    let eq_rlu_z = eq_eval(r_hi_lu, &z_hi);
    let air_v = air.eval_air_constraints(&z_hi, &w_cur, &w_shift, zeta);
    let (lu_n, lu_d) =
        air.eval_logup_leaves_folded(&z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus);
    let expected = eq_tau_z * air_v + eq_rlu_z * (lam_num * lu_n + lam_den * lu_d);
    if expected != claim {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    // Shift-batching degree-2 sumcheck verification (`m` rounds).
    let z_0 = ch.sample_ext5();
    let z_1 = ch.sample_ext5();
    let mu_a = ch.sample_ext5();
    let mu_b = ch.sample_ext5();
    let mu_c = ch.sample_ext5();
    let mu_d = ch.sample_ext5();
    let gamma_sh = ch.sample_ext5();

    let eq_b = [
        (Ext5::ONE - z_0) * (Ext5::ONE - z_1),
        z_0 * (Ext5::ONE - z_1),
        (Ext5::ONE - z_0) * z_1,
        z_0 * z_1,
    ];
    let mut gamma_pows = [Ext5::ONE; AIR_NUM_COLS];
    for c in 1..AIR_NUM_COLS {
        gamma_pows[c] = gamma_pows[c - 1] * gamma_sh;
    }

    let mut claim_sh = Ext5::ZERO;
    for c in 0..AIR_NUM_COLS {
        let cur_c = eq_b[0] * w_cur[0][c]
            + eq_b[1] * w_cur[1][c]
            + eq_b[2] * w_cur[2][c]
            + eq_b[3] * w_cur[3][c];
        let term = if c < 8 {
            cur_c + mu_a * w_shift[c] + mu_b * w_shift[16 + c]
        } else if c < 16 {
            cur_c + mu_c * w_shift[c] + mu_d * w_shift[16 + c]
        } else if c == 16 {
            cur_c
                + mu_a * w_shift[32]
                + mu_b * w_shift[33]
                + mu_c * w_shift[34]
                + mu_d * w_shift[35]
        } else if c == 17 {
            cur_c
                + mu_a * w_shift[36]
                + mu_b * w_shift[37]
                + mu_c * w_shift[38]
                + mu_d * w_shift[39]
        } else {
            cur_c
        };
        claim_sh += gamma_pows[c] * term;
    }

    let mut z_whir = Vec::with_capacity(params.log_n);
    for _ in 0..params.log_n {
        let (alpha, next_claim) = recv_sumcheck_poly(2, claim_sh, &mut reader, &mut ch)?;
        claim_sh = next_claim;
        z_whir.push(alpha);
    }

    let tgt_vec = reader.read_ext5_vec(AIR_NUM_COLS)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &tgt_vec);
    reader.finish()?;
    let mut targets = [Ext5::ZERO; AIR_NUM_COLS];
    targets.copy_from_slice(&tgt_vec);

    let [w_a, w_b, w_s, w_c] =
        eval_shift_batch_weights(&z_whir, z_0, z_1, &z_hi, mu_a, mu_b, mu_c, mu_d);
    let sum_a: Ext5 = (0..8)
        .map(|c| gamma_pows[c] * targets[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let sum_b: Ext5 = (8..16)
        .map(|c| gamma_pows[c] * targets[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let sum_s: Ext5 = (16..18)
        .map(|c| gamma_pows[c] * targets[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let sum_c: Ext5 = (18..20)
        .map(|c| gamma_pows[c] * targets[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    if w_a * sum_a + w_b * sum_b + w_s * sum_s + w_c * sum_c != claim_sh {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    Ok(AirTransparentVerifyResult {
        root0,
        alpha_lu,
        beta_bus,
        z_hi,
        w_cur,
        w_shift,
        z_whir,
        targets,
    })
}

/// Run the transparent reduction on CPU with a precomputed commitment digest.
///
/// The caller must compute `root0` from the same ordered columns and the
/// intended PCS parameters before this call. All WHIR seed parameters and
/// public AIR inputs still enter the existing transparent transcript. This
/// function performs no WHIR encoding, commitment or opening.
pub fn prove_air_external_cpu<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    cols: &[Vec<Val>],
    root0: &Digest64,
) -> Result<ExternalAirProof, WireError> {
    params.validate()?;
    if params.num_cols != AIR_NUM_COLS {
        return Err(WireError::InvalidParams("AIR requires 20 columns"));
    }
    validate_air_columns(cols, params.log_n)?;
    let outer = run_air_outer_prove_transparent(
        air,
        params,
        cols,
        root0,
        params.log_n >= 25,
        #[cfg(feature = "cuda")]
        None,
    )?;
    let opening = verify_air_external(air, params, root0, &outer.air_section)?;
    if opening.point != outer.z_whir || opening.targets != outer.targets {
        return Err(WireError::TerminalMismatch);
    }
    Ok(ExternalAirProof {
        payload: outer.air_section,
        opening,
    })
}

/// Verify the transparent AIR section and return the pending PCS opening.
///
/// Supply the expected root independently, e.g. from an authenticated
/// commitment. The section contains its own F9 04 header and root. The
/// existing field decoder checks every coefficient for canonical encoding
/// and requires exact consumption of the payload. The caller still has to
/// verify the returned evaluation claim against the external commitment.
pub fn verify_air_external<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    root0: &Digest64,
    payload: &[u8],
) -> Result<ExternalAirOpening, WireError> {
    params.validate()?;
    let mut header = ProofReader::new(payload, HEADER_TRANSPARENT)?;
    if header.read_digest64()? != *root0 {
        return Err(WireError::MerkleMismatch);
    }
    let parsed = parse_air_transparent_section(air, params, payload)?;
    Ok(ExternalAirOpening {
        root0: parsed.root0,
        point: parsed.z_whir,
        targets: parsed.targets,
    })
}

/* ============================================================================
 * Zero-Knowledge `4`-Ary GKR-LogUp + Banked Outer AIR + Shift-Batching (`F9 05`)
 * ============================================================================ */

/// Deterministic slot layout inside `g_ext[N .. N + total_slots]` for `4`-ary GKR +
/// degree-5 banked outer AIR + degree-2 shift-batching (`whir-d2-interface-spec.md` §4.3):
/// - `[0]`: `r_{d,0}` (`1` slot)
/// - Per GKR layer `k`: `2 * 2^{step_k}` child randomizers + `1 + deg_k * (l_k + 1)` ZOOK coeffs
/// - `air_poly_off`: `1 + 5 * (m - 1)` ZOOK coeffs for degree-5 `g_air`
/// - `sh_poly_off`: `1 + 2 * (m + 1)` ZOOK coeffs for degree-2 `g_sh`
///
/// Total at `m = 22` (`12` `4`-ary layers): **`982` slots** (`<< 32,768` residual mixing bound!).
#[derive(Clone, Debug)]
pub struct AirZkMaskLayout {
    pub log_n: usize,
    pub schedule: Vec<(usize, usize)>,
    child_offs: Vec<usize>,
    gkr_poly_offs: Vec<usize>,
    air_poly_off: usize,
    sh_poly_off: usize,
    total_slots: usize,
}

impl AirZkMaskLayout {
    pub fn new(log_n: usize) -> Self {
        let schedule = gkr_layer_schedule(log_n + 2);
        let mut cursor = 1usize; // [0] = r_{d,0}
        let mut child_offs = Vec::with_capacity(schedule.len());
        let mut gkr_poly_offs = Vec::with_capacity(schedule.len());
        for &(_l, step) in &schedule {
            child_offs.push(cursor);
            cursor += 2 * (1usize << step);
        }
        for &(l, step) in &schedule {
            let deg = if step == 2 { 5usize } else { 3usize };
            gkr_poly_offs.push(cursor);
            cursor += 1 + deg * (l + 1);
        }
        let air_poly_off = cursor;
        let m_hi = log_n - 2;
        cursor += 1 + 5 * (m_hi + 1); // m - 1 variables, degree 5
        let sh_poly_off = cursor;
        cursor += 1 + 2 * (log_n + 1); // m + 1 variables, degree 2
        Self {
            log_n,
            schedule,
            child_offs,
            gkr_poly_offs,
            air_poly_off,
            sh_poly_off,
            total_slots: cursor,
        }
    }

    #[inline]
    pub fn total_slots(&self) -> usize {
        self.total_slots
    }
}

/// Validates Option D2 `AirSpec` ZK parameter budgets (`P1-1` hardened):
/// 1. `params.validate_zk()?`
/// 2. `params.num_cols == 20`, `params.log_n >= 5`
/// 3. `q_0 * 2^k + 5 * (ood_samples + 8) + total_slots <= 2^log_n`
/// 4. Terminal residual mixing: `2^(num_rounds * k) > total_slots`.
pub fn validate_air_zk_layout(params: &WhirParams) -> Result<AirZkMaskLayout, WireError> {
    params.validate_zk()?;
    if params.num_cols != AIR_NUM_COLS || params.log_n < 5 {
        return Err(WireError::InvalidParams(
            "Option D2 AIR ZK requires num_cols == 20 and log_n >= 5",
        ));
    }
    let n = 1u128 << params.log_n;
    let layout = AirZkMaskLayout::new(params.log_n);
    let total_slots = layout.total_slots() as u128;
    if total_slots > n {
        return Err(WireError::InvalidParams(
            "AIR ZK mask layout exceeds 2^log_n MSB slots",
        ));
    }
    let budget = (params.queries[0] as u128)
        .checked_mul(1u128 << params.folding_factor)
        .and_then(|v| {
            let ood_and_evals = (params.ood_samples as u128)
                .checked_add(8)?
                .checked_mul(5)?;
            v.checked_add(ood_and_evals)?.checked_add(total_slots)
        })
        .ok_or(WireError::InvalidParams("AIR ZK blinding budget overflow"))?;
    if budget > n {
        return Err(WireError::InvalidParams(
            "AIR ZK blinding budget violated: q_0 * 2^k + 5*(ood+8) + total_slots > 2^log_n",
        ));
    }
    let fold_bits = params
        .num_rounds()
        .checked_mul(params.folding_factor)
        .ok_or(WireError::InvalidParams("AIR ZK fold_bits overflow"))?;
    if fold_bits >= 128 || (1u128 << fold_bits) <= total_slots {
        return Err(WireError::InvalidParams(
            "AIR ZK residual mixing violated: 2^(num_rounds * k) <= total_slots",
        ));
    }
    Ok(layout)
}

/// Public validator alias matching legacy `validate_hop4_zk_params`.
pub fn validate_hop4_zk_params(params: &WhirParams) -> Result<(), WireError> {
    validate_air_zk_layout(params).map(|_| ())
}

#[inline]
fn mask_coeff_from_ext_cols(ext_cols: &[Vec<Val>], num_cols: usize, idx: usize) -> Ext5 {
    ext5_from_coeffs([
        ext_cols[num_cols][idx],
        ext_cols[num_cols + 1][idx],
        ext_cols[num_cols + 2][idx],
        ext_cols[num_cols + 3][idx],
        ext_cols[num_cols + 4][idx],
    ])
}

fn read_oracle_zook_poly_deg(
    ext_cols: &[Vec<Val>],
    num_cols: usize,
    n: usize,
    poly_off: usize,
    num_vars: usize,
    degree: usize,
) -> ZookMaskPoly {
    let len = 1 + degree * num_vars;
    let slice: Vec<Ext5> = (0..len)
        .map(|i| mask_coeff_from_ext_cols(ext_cols, num_cols, n + poly_off + i))
        .collect();
    ZookMaskPoly::from_flat_slice(num_vars, degree, &slice)
}

fn add_zook_sum_weights_deg(
    w_slots: &mut [Ext5],
    poly_off: usize,
    num_vars: usize,
    degree: usize,
    scale: Ext5,
) {
    debug_assert!(num_vars >= 1);
    let two_m = ext5_from_base(Val::from_u64(1u64 << num_vars));
    let two_m1 = ext5_from_base(Val::from_u64(1u64 << (num_vars - 1)));
    w_slots[poly_off] += scale * two_m;
    let coeff_count = degree * num_vars;
    let s1 = scale * two_m1;
    for i in 1..=coeff_count {
        w_slots[poly_off + i] += s1;
    }
}

fn add_zook_eval_weights_deg(
    w_slots: &mut [Ext5],
    poly_off: usize,
    point: &[Ext5],
    degree: usize,
    scale: Ext5,
) {
    w_slots[poly_off] += scale;
    for (j, &pj) in point.iter().enumerate() {
        let mut zp = pj;
        for e in 0..degree {
            w_slots[poly_off + 1 + degree * j + e] += scale * zp;
            zp *= pj;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn add_layer_rand_weights_4ary(
    w_slots: &mut [Ext5],
    layout: &AirZkMaskLayout,
    layer_idx: usize,
    r_cur: &[Ext5],
    y_cur: Ext5,
    pub_rat: Ext5,
    lam_num: Ext5,
    lam_den: Ext5,
    scale: Ext5,
) {
    if layer_idx == 0 {
        // `v_num_0 = pub_rat * v_den_0` => spillover `y_0 * (lam_num * pub_rat + lam_den) * r_{d,0}`!
        w_slots[0] += scale * y_cur * (lam_num * pub_rat + lam_den);
    } else {
        let (_prev_l, prev_step) = layout.schedule[layer_idx - 1];
        let coff = layout.child_offs[layer_idx - 1];
        let sy = scale * y_cur;
        if prev_step == 2 {
            let b0 = r_cur[0];
            let b1 = r_cur[1];
            let om0 = Ext5::ONE - b0;
            let om1 = Ext5::ONE - b1;
            let w = [om0 * om1, b0 * om1, om0 * b1, b0 * b1];
            for c in 0..4usize {
                w_slots[coff + c] += sy * lam_num * w[c];
                w_slots[coff + 4 + c] += sy * lam_den * w[c];
            }
        } else {
            let b0 = r_cur[0];
            let om0 = Ext5::ONE - b0;
            w_slots[coff] += sy * lam_num * om0;
            w_slots[coff + 1] += sy * lam_num * b0;
            w_slots[coff + 2] += sy * lam_den * om0;
            w_slots[coff + 3] += sy * lam_den * b0;
        }
    }
}

struct GkrZkLayerRecord4 {
    r_cur: Vec<Ext5>,
    y_cur: Ext5,
    lam: Ext5,
    offset: Ext5,
    u_l: Vec<Ext5>,
    y_next: Ext5,
    g_eval: Ext5,
}

#[allow(clippy::too_many_arguments)]
fn build_air_zk_mask_batch(
    layout: &AirZkMaskLayout,
    pub_rat: Ext5,
    gkr_records: &[GkrZkLayerRecord4],
    r_lu: &[Ext5],
    y_leaf: Ext5,
    lam_num: Ext5,
    lam_den: Ext5,
    offset_air: Ext5,
    z_air_ext: &[Ext5],
    mask_eval_air: Ext5,
    offset_sh: Ext5,
    z_sh_ext: &[Ext5],
    mask_eval_sh: Ext5,
    eta: Ext5,
) -> (Vec<Ext5>, Ext5) {
    let mut w_slots = vec![Ext5::ZERO; layout.total_slots()];
    let mut mask_comb = Ext5::ZERO;
    let mut eta_pow = Ext5::ONE;

    for (k, rec) in gkr_records.iter().enumerate() {
        let (l, step) = layout.schedule[k];
        let deg = if step == 2 { 5usize } else { 3usize };
        let poff = layout.gkr_poly_offs[k];

        // 1. `offset_k = G_k.hypercube_sum() - spill_k`
        add_zook_sum_weights_deg(&mut w_slots, poff, l + 1, deg, eta_pow);
        add_layer_rand_weights_4ary(
            &mut w_slots,
            layout,
            k,
            &rec.r_cur,
            rec.y_cur,
            pub_rat,
            Ext5::ONE,
            rec.lam,
            -eta_pow,
        );
        mask_comb += eta_pow * rec.offset;
        eta_pow *= eta;

        // 2. `g_eval_k = G_k(u_l ++ [y_next])`
        let mut pt = Vec::with_capacity(l + 1);
        pt.extend_from_slice(&rec.u_l);
        pt.push(rec.y_next);
        add_zook_eval_weights_deg(&mut w_slots, poff, &pt, deg, eta_pow);
        mask_comb += eta_pow * rec.g_eval;
        eta_pow *= eta;
    }

    // 3. `offset_air = g_air.hypercube_sum() - spill_air`
    add_zook_sum_weights_deg(
        &mut w_slots,
        layout.air_poly_off,
        layout.log_n - 1,
        5,
        eta_pow,
    );
    add_layer_rand_weights_4ary(
        &mut w_slots,
        layout,
        layout.schedule.len(),
        r_lu,
        y_leaf,
        pub_rat,
        lam_num,
        lam_den,
        -eta_pow,
    );
    mask_comb += eta_pow * offset_air;
    eta_pow *= eta;

    // 4. `mask_eval_air = g_air(z_hi ++ [z_m])`
    add_zook_eval_weights_deg(&mut w_slots, layout.air_poly_off, z_air_ext, 5, eta_pow);
    mask_comb += eta_pow * mask_eval_air;
    eta_pow *= eta;

    // 5. `offset_sh = g_sh.hypercube_sum()` (zero spill!)
    add_zook_sum_weights_deg(
        &mut w_slots,
        layout.sh_poly_off,
        layout.log_n + 1,
        2,
        eta_pow,
    );
    mask_comb += eta_pow * offset_sh;
    eta_pow *= eta;

    // 6. `mask_eval_sh = g_sh(z_whir ++ [z_m_sh])`
    add_zook_eval_weights_deg(&mut w_slots, layout.sh_poly_off, z_sh_ext, 2, eta_pow);
    mask_comb += eta_pow * mask_eval_sh;

    (w_slots, mask_comb)
}

#[allow(clippy::too_many_arguments)]
fn prove_gkr_logup_4ary_zk<A: AirSpec>(
    air: &A,
    cols: &[Vec<Val>],
    ext_cols: &[Vec<Val>],
    layout: &AirZkMaskLayout,
    alpha_lu: Ext5,
    beta_bus: Ext5,
    pub_rat: Ext5,
    writer: &mut ProofWriter,
    ch: &mut WhirChallenger,
    #[cfg(feature = "cuda")] cuda_ctx: Option<crate::cuda::CudaContext>,
) -> (Vec<Ext5>, Ext5, Ext5, Ext5, Vec<GkrZkLayerRecord4>) {
    assert!(
        !is_base_field_ext5(alpha_lu),
        "alpha_lu unexpectedly landed in base field Fp"
    );
    let n = 1usize << layout.log_n;
    let (schedule, layers_num, layers_den) =
        build_gkr_logup_tree_4ary(air, cols, layout.log_n, alpha_lu, beta_bus, false);

    let y_0 = ch.sample_ext5();
    let r_d0 = mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n);
    let mut v_den = fold_pair(layers_den[0][0], r_d0, y_0);
    let mut v_num = pub_rat * v_den;
    writer.push_ext5(v_den);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den);

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(layout.log_n + 2);
    let mut y_cur = y_0;
    let mut records = Vec::with_capacity(schedule.len());

    for (k, &(l, step)) in schedule.iter().enumerate() {
        let lam = ch.sample_ext5();
        let deg = if step == 2 { 5usize } else { 3usize };
        let arity = 1usize << step;
        let g_poly = read_oracle_zook_poly_deg(
            ext_cols,
            AIR_NUM_COLS,
            n,
            layout.gkr_poly_offs[k],
            l + 1,
            deg,
        );
        let spill = if k == 0 {
            y_0 * (pub_rat + lam) * r_d0
        } else {
            let (_pl, prev_step) = schedule[k - 1];
            let coff = layout.child_offs[k - 1];
            if prev_step == 2 {
                let rn: [Ext5; 4] = core::array::from_fn(|c| {
                    mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + c)
                });
                let rd: [Ext5; 4] = core::array::from_fn(|c| {
                    mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + 4 + c)
                });
                let (b0, b1) = (r_cur[0], r_cur[1]);
                y_cur
                    * (fold_quad(rn[0], rn[1], rn[2], rn[3], b0, b1)
                        + lam * fold_quad(rd[0], rd[1], rd[2], rd[3], b0, b1))
            } else {
                let rn0 = mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff);
                let rn1 = mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + 1);
                let rd0 = mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + 2);
                let rd1 = mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + 3);
                let b0 = r_cur[0];
                y_cur * (fold_pair(rn0, rn1, b0) + lam * fold_pair(rd0, rd1, b0))
            }
        };
        let offset = g_poly.hypercube_sum() - spill;
        writer.push_ext5(offset);
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset);

        let mut claim = (v_num + lam * v_den) + offset;
        let scale = Ext5::ONE - y_cur;
        let len = 1usize << l;

        let (u_l, eq_val, raw_n, raw_d): (Vec<Ext5>, Ext5, Vec<Ext5>, Vec<Ext5>) = if l == 0 {
            (
                Vec::new(),
                Ext5::ONE,
                layers_num[k + 1][..arity].to_vec(),
                layers_den[k + 1][..arity].to_vec(),
            )
        } else {
            debug_assert_eq!(step, 2);
            let mut cn: [Vec<Ext5>; 4] = core::array::from_fn(|_| Vec::with_capacity(len));
            let mut cd: [Vec<Ext5>; 4] = core::array::from_fn(|_| Vec::with_capacity(len));
            for i in 0..len {
                for c in 0..4usize {
                    cn[c].push(layers_num[k + 1][4 * i + c]);
                    cd[c].push(layers_den[k + 1][4 * i + c]);
                }
            }
            #[cfg(feature = "cuda")]
            let gpu_res = if let Some(ctx) = cuda_ctx.filter(|_| len >= 2 * crate::cuda::GPU_SUMCHECK_MIN_PAIRS) {
                let mut st = ctx
                    .init_gkr_4ary_state(&r_cur, &cn, &cd)
                    .expect("CUDA init_gkr_4ary_state(zk) failed");
                let mut u_l = Vec::with_capacity(l);
                for j in 0..l {
                    let raw_evals = st.eval_round(lam).expect("CUDA gkr_4ary(zk) eval_round failed");
                    let scaled: [Ext5; 6] = core::array::from_fn(|t| scale * raw_evals[t]);
                    let mut coeffs = interpolate_small_nodes(&scaled);
                    let gp = g_poly.round_poly(j, &u_l);
                    for d in 0..=deg {
                        coeffs[d] += gp[d];
                    }
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    st.fold_lsb(alpha).expect("CUDA gkr_4ary(zk) fold_lsb failed");
                }
                let (eq_v, on, od) = st.finish_scalars().expect("CUDA gkr_4ary(zk) finish failed");
                Some((u_l, eq_v, on.to_vec(), od.to_vec()))
            } else {
                None
            };
            #[cfg(not(feature = "cuda"))]
            #[allow(clippy::type_complexity)]
            let gpu_res: Option<(Vec<Ext5>, Ext5, Vec<Ext5>, Vec<Ext5>)> = None;

            if let Some(res) = gpu_res {
                res
            } else {
                let mut eq_l = eq_table(&r_cur);
                let mut cur_len = len;
                let mut u_l = Vec::with_capacity(l);
                for j in 0..l {
                    let raw_evals = eval_gkr_4ary_round(&eq_l, &cn, &cd, lam, cur_len / 2);
                    let scaled: [Ext5; 6] = core::array::from_fn(|t| scale * raw_evals[t]);
                    let mut coeffs = interpolate_small_nodes(&scaled);
                    let gp = g_poly.round_poly(j, &u_l);
                    for d in 0..=deg {
                        coeffs[d] += gp[d];
                    }
                    let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, writer, ch);
                    claim = next_claim;
                    u_l.push(alpha);
                    eq_l = fold_lsb_once(&eq_l, alpha);
                    for c in 0..4usize {
                        cn[c] = fold_lsb_once(&cn[c], alpha);
                        cd[c] = fold_lsb_once(&cd[c], alpha);
                    }
                    cur_len /= 2;
                }
                (
                    u_l,
                    eq_l[0],
                    vec![cn[0][0], cn[1][0], cn[2][0], cn[3][0]],
                    vec![cd[0][0], cd[1][0], cd[2][0], cd[3][0]],
                )
            }
        };

        // Extra blinding variable `y` round (`j = l`):
        let coff = layout.child_offs[k];
        let rand_n: Vec<Ext5> = (0..arity)
            .map(|c| mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + c))
            .collect();
        let rand_d: Vec<Ext5> = (0..arity)
            .map(|c| mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + coff + arity + c))
            .collect();

        let mut evals_y = vec![Ext5::ZERO; deg + 1];
        for (t, dst) in evals_y.iter_mut().enumerate().take(deg + 1) {
            let tf = ext5_from_base(Val::from_u64(t as u64));
            let gv = if step == 2 {
                let nt: [Ext5; 4] = core::array::from_fn(|c| fold_pair(raw_n[c], rand_n[c], tf));
                let dt: [Ext5; 4] = core::array::from_fn(|c| fold_pair(raw_d[c], rand_d[c], tf));
                gate_4ary(&nt, &dt, lam)
            } else {
                let nt = [
                    fold_pair(raw_n[0], rand_n[0], tf),
                    fold_pair(raw_n[1], rand_n[1], tf),
                ];
                let dt = [
                    fold_pair(raw_d[0], rand_d[0], tf),
                    fold_pair(raw_d[1], rand_d[1], tf),
                ];
                gate_binary(&nt, &dt, lam)
            };
            *dst = scale * eq_val * (Ext5::ONE - tf) * gv;
        }
        let mut coeffs_y = interpolate_small_nodes(&evals_y);
        let gp_y = g_poly.round_poly(l, &u_l);
        for d in 0..=deg {
            coeffs_y[d] += gp_y[d];
        }
        let (y_next, claim_end) = send_sumcheck_poly(&coeffs_y, claim, writer, ch);

        let hn: Vec<Ext5> = (0..arity)
            .map(|c| fold_pair(raw_n[c], rand_n[c], y_next))
            .collect();
        let hd: Vec<Ext5> = (0..arity)
            .map(|c| fold_pair(raw_d[c], rand_d[c], y_next))
            .collect();
        let mut flat = Vec::with_capacity(2 * arity);
        flat.extend_from_slice(&hn);
        flat.extend_from_slice(&hd);
        for &v in &flat {
            writer.push_ext5(v);
        }
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat);

        let gv_end = if step == 2 {
            gate_4ary(&[hn[0], hn[1], hn[2], hn[3]], &[hd[0], hd[1], hd[2], hd[3]], lam)
        } else {
            gate_binary(&[hn[0], hn[1]], &[hd[0], hd[1]], lam)
        };
        let gate_end = scale * eq_val * (Ext5::ONE - y_next) * gv_end;
        let g_eval = claim_end - gate_end;

        records.push(GkrZkLayerRecord4 {
            r_cur: r_cur.clone(),
            y_cur,
            lam,
            offset,
            u_l: u_l.clone(),
            y_next,
            g_eval,
        });

        if step == 2 {
            let b0 = ch.sample_ext5();
            let b1 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 2);
            r_next.push(b0);
            r_next.push(b1);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_quad(hn[0], hn[1], hn[2], hn[3], b0, b1);
            v_den = fold_quad(hd[0], hd[1], hd[2], hd[3], b0, b1);
        } else {
            let b0 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 1);
            r_next.push(b0);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_pair(hn[0], hn[1], b0);
            v_den = fold_pair(hd[0], hd[1], b0);
        }
        y_cur = y_next;
    }

    (r_cur, y_cur, v_num, v_den, records)
}

#[allow(clippy::type_complexity)]
fn verify_gkr_logup_4ary_zk(
    layout: &AirZkMaskLayout,
    alpha_lu: Ext5,
    pub_rat: Ext5,
    reader: &mut ProofReader<'_>,
    ch: &mut WhirChallenger,
) -> Result<(Vec<Ext5>, Ext5, Ext5, Ext5, Vec<GkrZkLayerRecord4>), WireError> {
    if is_base_field_ext5(alpha_lu) {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    let y_0 = ch.sample_ext5();
    if y_0 == Ext5::ONE {
        return Err(WireError::Hop4ConstraintMismatch);
    }
    let mut v_den = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, v_den);
    let mut v_num = pub_rat * v_den;

    let mut r_cur: Vec<Ext5> = Vec::with_capacity(layout.log_n + 2);
    let mut y_cur = y_0;
    let mut records = Vec::with_capacity(layout.schedule.len());

    for &(l, step) in &layout.schedule {
        let lam = ch.sample_ext5();
        let deg = if step == 2 { 5usize } else { 3usize };
        let arity = 1usize << step;
        let offset = reader.read_ext5()?;
        ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset);

        let mut claim = (v_num + lam * v_den) + offset;
        let mut u_l = Vec::with_capacity(l);
        for _ in 0..l {
            let (alpha, next_claim) = recv_sumcheck_poly(deg, claim, reader, ch)?;
            claim = next_claim;
            u_l.push(alpha);
        }
        let (y_next, claim_end) = recv_sumcheck_poly(deg, claim, reader, ch)?;
        if y_next == Ext5::ONE {
            return Err(WireError::Hop4ConstraintMismatch);
        }

        let flat = reader.read_ext5_vec(2 * arity)?;
        ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat);
        let eq_v = if l == 0 {
            Ext5::ONE
        } else {
            eq_eval(&r_cur, &u_l)
        };
        let gv = if step == 2 {
            gate_4ary(
                &[flat[0], flat[1], flat[2], flat[3]],
                &[flat[4], flat[5], flat[6], flat[7]],
                lam,
            )
        } else {
            gate_binary(&[flat[0], flat[1]], &[flat[2], flat[3]], lam)
        };
        let gate_end = (Ext5::ONE - y_cur) * eq_v * (Ext5::ONE - y_next) * gv;
        let g_eval = claim_end - gate_end;

        records.push(GkrZkLayerRecord4 {
            r_cur: r_cur.clone(),
            y_cur,
            lam,
            offset,
            u_l: u_l.clone(),
            y_next,
            g_eval,
        });

        if step == 2 {
            let b0 = ch.sample_ext5();
            let b1 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 2);
            r_next.push(b0);
            r_next.push(b1);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_quad(flat[0], flat[1], flat[2], flat[3], b0, b1);
            v_den = fold_quad(flat[4], flat[5], flat[6], flat[7], b0, b1);
        } else {
            let b0 = ch.sample_ext5();
            let mut r_next = Vec::with_capacity(l + 1);
            r_next.push(b0);
            r_next.extend_from_slice(&u_l);
            r_cur = r_next;
            v_num = fold_pair(flat[0], flat[1], b0);
            v_den = fold_pair(flat[2], flat[3], b0);
        }
        y_cur = y_next;
    }

    Ok((r_cur, y_cur, v_num, v_den, records))
}

struct OuterAirZkProveResult {
    z_whir: Vec<Ext5>,
    z_m_sh: Ext5,
    msb_weights: Vec<Ext5>,
    r_dots: [Ext5; AIR_NUM_COLS],
    mask_comb: Ext5,
    air_section: Vec<u8>,
}

fn run_air_outer_prove_zk<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    cols: &[Vec<Val>],
    ext_cols: &[Vec<Val>],
    root0: &Digest64,
    layout: &AirZkMaskLayout,
    #[cfg(feature = "cuda")] cuda_ctx: Option<crate::cuda::CudaContext>,
) -> OuterAirZkProveResult {
    let m_hi = params.log_n - 2;
    let n = 1usize << params.log_n;
    let pub_io = air.pub_io_bytes();
    let init_seed = build_air_init_seed(HEADER_ZK, params, ZK_LEAF_SALT_BYTES, &pub_io);
    let mut ch = WhirChallenger::new(&init_seed);
    let mut writer = ProofWriter::new(HEADER_ZK);

    // 1. Bind `root0` FIRST.
    writer.push_digest64(root0);
    ch.observe_digest64(root0);

    // 2. ZK `4`-ary GKR Rational LogUp.
    let alpha_lu = ch.sample_ext5();
    let beta_bus = ch.sample_ext5();
    let pub_rat = compute_pub_io_rational_sum(&air.pub_io_bus_tuples(), alpha_lu, beta_bus)
        .expect("nonzero public-IO LogUp denominator");
    let (r_lu, y_leaf, v_num, v_den, gkr_records) = prove_gkr_logup_4ary_zk(
        air,
        cols,
        ext_cols,
        layout,
        alpha_lu,
        beta_bus,
        pub_rat,
        &mut writer,
        &mut ch,
        #[cfg(feature = "cuda")]
        cuda_ctx,
    );
    let r_slot: [Ext5; 4] = [r_lu[0], r_lu[1], r_lu[2], r_lu[3]];
    let r_hi_lu = &r_lu[4..];

    // 3. Outer degree-5 `(m - 1)`-round banked AIR + LogUp-leaf sumcheck.
    let tau_hi = ch.sample_ext5_vec(m_hi);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let g_air = read_oracle_zook_poly_deg(
        ext_cols,
        AIR_NUM_COLS,
        n,
        layout.air_poly_off,
        m_hi + 1,
        5,
    );
    let last_k = layout.schedule.len() - 1;
    let last_coff = layout.child_offs[last_k];
    debug_assert_eq!(layout.schedule[last_k].1, 2);
    let rn_last: [Ext5; 4] = core::array::from_fn(|c| {
        mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + last_coff + c)
    });
    let rd_last: [Ext5; 4] = core::array::from_fn(|c| {
        mask_coeff_from_ext_cols(ext_cols, AIR_NUM_COLS, n + last_coff + 4 + c)
    });
    let spill_air = y_leaf
        * (lam_num * fold_quad(rn_last[0], rn_last[1], rn_last[2], rn_last[3], r_lu[0], r_lu[1])
            + lam_den
                * fold_quad(rd_last[0], rd_last[1], rd_last[2], rd_last[3], r_lu[0], r_lu[1]));
    let offset_air = g_air.hypercube_sum() - spill_air;
    writer.push_ext5(offset_air);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_air);

    let scale_leaf = Ext5::ONE - y_leaf;
    let mut claim = (lam_num * v_num + lam_den * v_den) + offset_air;
    let mut eq_tau = eq_table(&tau_hi);
    let mut eq_rlu = eq_table(r_hi_lu);
    let (mut cur_w, mut cur_shift) = build_macro_tables_ext5(cols, params.log_n);
    let mut cur_len = 1usize << m_hi;
    let mut z_hi = Vec::with_capacity(m_hi);

    for j in 0..m_hi {
        let evals = eval_banked_air_round(
            air,
            m_hi,
            j,
            &z_hi,
            &r_slot,
            &eq_tau,
            &eq_rlu,
            None,
            &cur_w,
            &cur_shift,
            zeta,
            alpha_lu,
            beta_bus,
            lam_num,
            lam_den,
            scale_leaf,
            cur_len / 2,
        );
        let mut coeffs = interpolate_small_nodes(&evals);
        let gp = g_air.round_poly(j, &z_hi);
        for d in 0..=5usize {
            coeffs[d] += gp[d];
        }
        let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim, &mut writer, &mut ch);
        claim = next_claim;
        z_hi.push(alpha);
        eq_tau = fold_lsb_once(&eq_tau, alpha);
        eq_rlu = fold_lsb_once(&eq_rlu, alpha);
        cur_w.par_iter_mut().for_each(|col| *col = fold_lsb_once(col, alpha));
        cur_shift
            .par_iter_mut()
            .for_each(|col| *col = fold_lsb_once(col, alpha));
        cur_len /= 2;
    }

    let eq_tau_z = eq_tau[0];
    let eq_rlu_z = eq_rlu[0];
    let mut p_w_cur = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    for b in 0..AIR_BANKS {
        for c in 0..AIR_NUM_COLS {
            p_w_cur[b][c] = cur_w[b * AIR_NUM_COLS + c][0];
        }
    }
    let p_w_shift: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|k| cur_shift[k][0]);

    // Randomizer-half evaluations `r_w_cur[4][20]` & `r_w_shift[32]` at `z_hi`:
    let eq_zhi = eq_table(&z_hi);
    let num_macro = 1usize << m_hi;
    let r_w_cur: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|b| {
        core::array::from_fn(|c| {
            let r_slice = &ext_cols[c][n..2 * n];
            (0..num_macro)
                .into_par_iter()
                .map(|g| ext5_from_base(r_slice[(g << 2) + b]) * eq_zhi[g])
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        })
    });
    let r_w_shift: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|idx| {
        if idx < 32 {
            let group = idx / 8;
            let j = idx % 8;
            let r_slice = if group == 0 || group == 2 {
                &ext_cols[j][n..2 * n]
            } else {
                &ext_cols[8 + j][n..2 * n]
            };
            let bank = if group < 2 { 2usize } else { 3usize };
            (4..num_macro)
                .into_par_iter()
                .map(|g| {
                    let (pa, pb, pc, pd) = blake2b_pred_macro_rows(g).unwrap();
                    let pred = match group {
                        0 => pa,
                        1 => pc,
                        2 => pb,
                        _ => pd,
                    };
                    ext5_from_base(r_slice[(pred << 2) + bank]) * eq_zhi[g]
                })
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        } else {
            let sel_col = 16 + (idx - 32) / 4;
            let r = (idx - 32) % 4;
            let r_slice = &ext_cols[sel_col][n..2 * n];
            (4..num_macro)
                .into_par_iter()
                .map(|g| {
                    let (pa, pb, pc, pd) = blake2b_pred_macro_rows(g).unwrap();
                    let pred = [pa, pb, pc, pd][r];
                    ext5_from_base(r_slice[(pred << 2) + 3]) * eq_zhi[g]
                })
                .reduce(|| Ext5::ZERO, |a, b| a + b)
        }
    });

    // Extra MSB blinding round `j = m_hi` (`x_m` variable, degree 5!):
    let mut evals_m = [Ext5::ZERO; 6];
    for (t, dst) in evals_m.iter_mut().enumerate() {
        let tf = ext5_from_base(Val::from_u64(t as u64));
        let wt: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|b| {
            core::array::from_fn(|c| fold_pair(p_w_cur[b][c], r_w_cur[b][c], tf))
        });
        let st: [Ext5; AIR_SHIFT_EVALS] =
            core::array::from_fn(|k| fold_pair(p_w_shift[k], r_w_shift[k], tf));
        let air_v = air.eval_air_constraints(&z_hi, &wt, &st, zeta);
        let (lu_n, lu_d) =
            air.eval_logup_leaves_folded(&z_hi, &r_slot, &wt, &st, alpha_lu, beta_bus);
        *dst = (Ext5::ONE - tf)
            * (eq_tau_z * air_v + scale_leaf * eq_rlu_z * (lam_num * lu_n + lam_den * lu_d));
    }
    let mut coeffs_m = interpolate_small_nodes(&evals_m);
    let gp_m = g_air.round_poly(m_hi, &z_hi);
    for d in 0..=5usize {
        coeffs_m[d] += gp_m[d];
    }
    let (z_m, claim_air_end) = send_sumcheck_poly(&coeffs_m, claim, &mut writer, &mut ch);

    // Emit ONLY MSB-blinded `w_cur_ext[4][20]` & `w_shift_ext[32]` (`112` `Ext5`s).
    let mut w_cur_ext = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    let mut flat_evals = Vec::with_capacity(AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS);
    for b in 0..AIR_BANKS {
        for c in 0..AIR_NUM_COLS {
            let v = fold_pair(p_w_cur[b][c], r_w_cur[b][c], z_m);
            w_cur_ext[b][c] = v;
            flat_evals.push(v);
        }
    }
    let mut w_shift_ext = [Ext5::ZERO; AIR_SHIFT_EVALS];
    for k in 0..AIR_SHIFT_EVALS {
        let v = fold_pair(p_w_shift[k], r_w_shift[k], z_m);
        w_shift_ext[k] = v;
        flat_evals.push(v);
    }
    for &v in &flat_evals {
        writer.push_ext5(v);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat_evals);

    let air_v_ext = air.eval_air_constraints(&z_hi, &w_cur_ext, &w_shift_ext, zeta);
    let (lu_n_ext, lu_d_ext) =
        air.eval_logup_leaves_folded(&z_hi, &r_slot, &w_cur_ext, &w_shift_ext, alpha_lu, beta_bus);
    let expected_no_mask = (Ext5::ONE - z_m)
        * (eq_tau_z * air_v_ext
            + scale_leaf * eq_rlu_z * (lam_num * lu_n_ext + lam_den * lu_d_ext));
    let mask_eval_air = claim_air_end - expected_no_mask;

    // 4. Degree-2 ZK shift-batching sumcheck (`m + 1` rounds over `(x_0..x_{m-1}, x_m)`).
    let z_0 = ch.sample_ext5();
    let z_1 = ch.sample_ext5();
    let mu_a = ch.sample_ext5();
    let mu_b = ch.sample_ext5();
    let mu_c = ch.sample_ext5();
    let mu_d = ch.sample_ext5();
    let gamma_sh = ch.sample_ext5();

    let g_sh = read_oracle_zook_poly_deg(
        ext_cols,
        AIR_NUM_COLS,
        n,
        layout.sh_poly_off,
        params.log_n + 1,
        2,
    );
    let offset_sh = g_sh.hypercube_sum();
    writer.push_ext5(offset_sh);
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_sh);

    let eq_b = [
        (Ext5::ONE - z_0) * (Ext5::ONE - z_1),
        z_0 * (Ext5::ONE - z_1),
        (Ext5::ONE - z_0) * z_1,
        z_0 * z_1,
    ];
    let mut gamma_pows = [Ext5::ONE; AIR_NUM_COLS];
    for c in 1..AIR_NUM_COLS {
        gamma_pows[c] = gamma_pows[c - 1] * gamma_sh;
    }

    let mut claim_sh = offset_sh;
    for c in 0..AIR_NUM_COLS {
        let cur_c = eq_b[0] * w_cur_ext[0][c]
            + eq_b[1] * w_cur_ext[1][c]
            + eq_b[2] * w_cur_ext[2][c]
            + eq_b[3] * w_cur_ext[3][c];
        let term = if c < 8 {
            cur_c + mu_a * w_shift_ext[c] + mu_b * w_shift_ext[16 + c]
        } else if c < 16 {
            cur_c + mu_c * w_shift_ext[c] + mu_d * w_shift_ext[16 + c]
        } else if c == 16 {
            cur_c
                + mu_a * w_shift_ext[32]
                + mu_b * w_shift_ext[33]
                + mu_c * w_shift_ext[34]
                + mu_d * w_shift_ext[35]
        } else if c == 17 {
            cur_c
                + mu_a * w_shift_ext[36]
                + mu_b * w_shift_ext[37]
                + mu_c * w_shift_ext[38]
                + mu_d * w_shift_ext[39]
        } else {
            cur_c
        };
        claim_sh += gamma_pows[c] * term;
    }

    // Spatial rounds `0..m`: sum over `x_m ∈ {0, 1}` first (`eq(z_m, 0) = 1 - z_m`, `eq(z_m, 1) = z_m`).
    let om_zm = Ext5::ONE - z_m;
    let build_comb_group = |c_range: core::ops::Range<usize>| -> Vec<Ext5> {
        (0..n)
            .into_par_iter()
            .map(|i| {
                let mut acc = Ext5::ZERO;
                for c in c_range.clone() {
                    let vp = ext5_from_base(ext_cols[c][i]);
                    let vr = ext5_from_base(ext_cols[c][n + i]);
                    acc += gamma_pows[c] * (om_zm * vp + z_m * vr);
                }
                acc
            })
            .collect()
    };
    let mut f_groups = [
        build_comb_group(0..8),
        build_comb_group(8..16),
        build_comb_group(16..18),
        build_comb_group(18..20),
    ];
    let mut w_groups = build_shift_batch_weight_tables(z_0, z_1, &z_hi, mu_a, mu_b, mu_c, mu_d);

    let mut z_whir = Vec::with_capacity(params.log_n);
    for j in 0..params.log_n {
        let raw_claim_j = claim_sh;
        let gp = g_sh.round_poly(j, &z_whir);
        let g_sum_j = gp[0] + gp[0] + gp[1] + gp[2];
        let mut coeffs = shift_batch_deg2_coeffs(&f_groups, &w_groups, raw_claim_j - g_sum_j);
        for d in 0..=2usize {
            coeffs[d] += gp[d];
        }
        let (alpha, next_claim) = send_sumcheck_poly(&coeffs, claim_sh, &mut writer, &mut ch);
        claim_sh = next_claim;
        z_whir.push(alpha);
        for g in 0..4usize {
            f_groups[g] = fold_lsb_once(&f_groups[g], alpha);
            w_groups[g] = fold_lsb_once(&w_groups[g], alpha);
        }
    }

    // Final `x_m` round (`j = m`) of degree-2 shift-batching sumcheck:
    let eq_zw = eq_table(&z_whir);
    let p_tgts: [Ext5; AIR_NUM_COLS] = core::array::from_fn(|c| {
        ext_cols[c][..n]
            .par_iter()
            .zip(eq_zw.par_iter())
            .map(|(&v, &e)| ext5_from_base(v) * e)
            .reduce(|| Ext5::ZERO, |a, b| a + b)
    });
    let r_tgts: [Ext5; AIR_NUM_COLS] = core::array::from_fn(|c| {
        ext_cols[c][n..2 * n]
            .par_iter()
            .zip(eq_zw.par_iter())
            .map(|(&v, &e)| ext5_from_base(v) * e)
            .reduce(|| Ext5::ZERO, |a, b| a + b)
    });
    let [w_a, w_b, w_s, w_c] =
        eval_shift_batch_weights(&z_whir, z_0, z_1, &z_hi, mu_a, mu_b, mu_c, mu_d);
    let combine_t = |arr: &[Ext5; AIR_NUM_COLS]| -> Ext5 {
        let sa: Ext5 = (0..8).map(|c| gamma_pows[c] * arr[c]).fold(Ext5::ZERO, |a, b| a + b);
        let sb: Ext5 = (8..16).map(|c| gamma_pows[c] * arr[c]).fold(Ext5::ZERO, |a, b| a + b);
        let ss: Ext5 = (16..18).map(|c| gamma_pows[c] * arr[c]).fold(Ext5::ZERO, |a, b| a + b);
        let sc: Ext5 = (18..20).map(|c| gamma_pows[c] * arr[c]).fold(Ext5::ZERO, |a, b| a + b);
        w_a * sa + w_b * sb + w_s * ss + w_c * sc
    };
    let val_p = combine_t(&p_tgts);
    let val_r = combine_t(&r_tgts);
    let mut evals_sh_m = [Ext5::ZERO; 3];
    for (t, dst) in evals_sh_m.iter_mut().enumerate() {
        let tf = ext5_from_base(Val::from_u64(t as u64));
        let eq_zm_t = (Ext5::ONE - z_m) * (Ext5::ONE - tf) + z_m * tf;
        *dst = eq_zm_t * fold_pair(val_p, val_r, tf);
    }
    let mut coeffs_sh_m = interpolate_small_nodes(&evals_sh_m);
    let gp_sh_m = g_sh.round_poly(params.log_n, &z_whir);
    for d in 0..=2usize {
        coeffs_sh_m[d] += gp_sh_m[d];
    }
    let (z_m_sh, claim_sh_end) = send_sumcheck_poly(&coeffs_sh_m, claim_sh, &mut writer, &mut ch);

    // Emit ONLY MSB-blinded `targets_ext[0..20]`.
    let targets_ext: [Ext5; AIR_NUM_COLS] =
        core::array::from_fn(|c| fold_pair(p_tgts[c], r_tgts[c], z_m_sh));
    for &v in &targets_ext {
        writer.push_ext5(v);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &targets_ext);

    let eq_zm_sh = (Ext5::ONE - z_m) * (Ext5::ONE - z_m_sh) + z_m * z_m_sh;
    let mask_eval_sh = claim_sh_end - eq_zm_sh * combine_t(&targets_ext);

    // 5. Batch ALL `2 * num_gkr_layers + 4` mask linear functionals under `η`.
    let mut z_air_ext = Vec::with_capacity(m_hi + 1);
    z_air_ext.extend_from_slice(&z_hi);
    z_air_ext.push(z_m);
    let mut z_sh_ext = Vec::with_capacity(params.log_n + 1);
    z_sh_ext.extend_from_slice(&z_whir);
    z_sh_ext.push(z_m_sh);

    let eta = ch.sample_ext5();
    let (msb_weights, mask_comb) = build_air_zk_mask_batch(
        layout,
        pub_rat,
        &gkr_records,
        &r_lu,
        y_leaf,
        lam_num,
        lam_den,
        offset_air,
        &z_air_ext,
        mask_eval_air,
        offset_sh,
        &z_sh_ext,
        mask_eval_sh,
        eta,
    );

    let mut r_dots = [Ext5::ZERO; AIR_NUM_COLS];
    for c in 0..AIR_NUM_COLS {
        let mut acc = Ext5::ZERO;
        for (off, &wt) in msb_weights.iter().enumerate() {
            acc += wt * ext5_from_base(ext_cols[c][n + off]);
        }
        r_dots[c] = acc;
        writer.push_ext5(r_dots[c]);
    }
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &r_dots);

    OuterAirZkProveResult {
        z_whir,
        z_m_sh,
        msb_weights,
        r_dots,
        mask_comb,
        air_section: writer.into_proof(),
    }
}

struct OuterAirZkVerifyResult {
    root0: Digest64,
    z_whir: Vec<Ext5>,
    z_m_sh: Ext5,
    targets_ext: [Ext5; AIR_NUM_COLS],
    msb_weights: Vec<Ext5>,
    r_dots: [Ext5; AIR_NUM_COLS],
    mask_comb: Ext5,
}

fn run_air_outer_verify_zk<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    air_bytes: &[u8],
    layout: &AirZkMaskLayout,
) -> Result<OuterAirZkVerifyResult, WireError> {
    let m_hi = params.log_n - 2;
    let mut reader = ProofReader::new(air_bytes, HEADER_ZK)?;
    let pub_io = air.pub_io_bytes();
    let init_seed = build_air_init_seed(HEADER_ZK, params, ZK_LEAF_SALT_BYTES, &pub_io);
    let mut ch = WhirChallenger::new(&init_seed);

    let root0 = reader.read_digest64()?;
    ch.observe_digest64(&root0);

    let alpha_lu = ch.sample_ext5();
    let beta_bus = ch.sample_ext5();
    let pub_rat = compute_pub_io_rational_sum(&air.pub_io_bus_tuples(), alpha_lu, beta_bus)
        .ok_or(WireError::Hop4ConstraintMismatch)?;
    let (r_lu, y_leaf, v_num, v_den, gkr_records) =
        verify_gkr_logup_4ary_zk(layout, alpha_lu, pub_rat, &mut reader, &mut ch)?;
    let r_slot: [Ext5; 4] = [r_lu[0], r_lu[1], r_lu[2], r_lu[3]];
    let r_hi_lu = &r_lu[4..];

    let tau_hi = ch.sample_ext5_vec(m_hi);
    let zeta = ch.sample_ext5();
    let lam_num = ch.sample_ext5();
    let lam_den = ch.sample_ext5();

    let offset_air = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_air);

    let mut claim = (lam_num * v_num + lam_den * v_den) + offset_air;
    let mut z_hi = Vec::with_capacity(m_hi);
    for _ in 0..m_hi {
        let (alpha, next_claim) = recv_sumcheck_poly(5, claim, &mut reader, &mut ch)?;
        claim = next_claim;
        z_hi.push(alpha);
    }
    let (z_m, claim_air_end) = recv_sumcheck_poly(5, claim, &mut reader, &mut ch)?;
    if z_m == Ext5::ONE {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    let flat_evals = reader.read_ext5_vec(AIR_BANKS * AIR_NUM_COLS + AIR_SHIFT_EVALS)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &flat_evals);
    let mut w_cur_ext = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
    for b in 0..AIR_BANKS {
        for c in 0..AIR_NUM_COLS {
            w_cur_ext[b][c] = flat_evals[b * AIR_NUM_COLS + c];
        }
    }
    let mut w_shift_ext = [Ext5::ZERO; AIR_SHIFT_EVALS];
    w_shift_ext.copy_from_slice(&flat_evals[AIR_BANKS * AIR_NUM_COLS..]);

    let eq_tau_z = eq_eval(&tau_hi, &z_hi);
    let eq_rlu_z = eq_eval(r_hi_lu, &z_hi);
    let air_v_ext = air.eval_air_constraints(&z_hi, &w_cur_ext, &w_shift_ext, zeta);
    let (lu_n_ext, lu_d_ext) =
        air.eval_logup_leaves_folded(&z_hi, &r_slot, &w_cur_ext, &w_shift_ext, alpha_lu, beta_bus);
    let expected_no_mask = (Ext5::ONE - z_m)
        * (eq_tau_z * air_v_ext
            + (Ext5::ONE - y_leaf) * eq_rlu_z * (lam_num * lu_n_ext + lam_den * lu_d_ext));
    let mask_eval_air = claim_air_end - expected_no_mask;

    // Degree-2 ZK shift-batching sumcheck (`m + 1` rounds).
    let z_0 = ch.sample_ext5();
    let z_1 = ch.sample_ext5();
    let mu_a = ch.sample_ext5();
    let mu_b = ch.sample_ext5();
    let mu_c = ch.sample_ext5();
    let mu_d = ch.sample_ext5();
    let gamma_sh = ch.sample_ext5();

    let offset_sh = reader.read_ext5()?;
    ch.observe_tagged_ext5(WhirDomain::Sumcheck, offset_sh);

    let eq_b = [
        (Ext5::ONE - z_0) * (Ext5::ONE - z_1),
        z_0 * (Ext5::ONE - z_1),
        (Ext5::ONE - z_0) * z_1,
        z_0 * z_1,
    ];
    let mut gamma_pows = [Ext5::ONE; AIR_NUM_COLS];
    for c in 1..AIR_NUM_COLS {
        gamma_pows[c] = gamma_pows[c - 1] * gamma_sh;
    }

    let mut claim_sh = offset_sh;
    for c in 0..AIR_NUM_COLS {
        let cur_c = eq_b[0] * w_cur_ext[0][c]
            + eq_b[1] * w_cur_ext[1][c]
            + eq_b[2] * w_cur_ext[2][c]
            + eq_b[3] * w_cur_ext[3][c];
        let term = if c < 8 {
            cur_c + mu_a * w_shift_ext[c] + mu_b * w_shift_ext[16 + c]
        } else if c < 16 {
            cur_c + mu_c * w_shift_ext[c] + mu_d * w_shift_ext[16 + c]
        } else if c == 16 {
            cur_c
                + mu_a * w_shift_ext[32]
                + mu_b * w_shift_ext[33]
                + mu_c * w_shift_ext[34]
                + mu_d * w_shift_ext[35]
        } else if c == 17 {
            cur_c
                + mu_a * w_shift_ext[36]
                + mu_b * w_shift_ext[37]
                + mu_c * w_shift_ext[38]
                + mu_d * w_shift_ext[39]
        } else {
            cur_c
        };
        claim_sh += gamma_pows[c] * term;
    }

    let mut z_whir = Vec::with_capacity(params.log_n);
    for _ in 0..params.log_n {
        let (alpha, next_claim) = recv_sumcheck_poly(2, claim_sh, &mut reader, &mut ch)?;
        claim_sh = next_claim;
        z_whir.push(alpha);
    }
    let (z_m_sh, claim_sh_end) = recv_sumcheck_poly(2, claim_sh, &mut reader, &mut ch)?;
    if z_m_sh == Ext5::ONE {
        return Err(WireError::Hop4ConstraintMismatch);
    }

    let tgt_vec = reader.read_ext5_vec(AIR_NUM_COLS)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &tgt_vec);
    let mut targets_ext = [Ext5::ZERO; AIR_NUM_COLS];
    targets_ext.copy_from_slice(&tgt_vec);

    let [w_a, w_b, w_s, w_c] =
        eval_shift_batch_weights(&z_whir, z_0, z_1, &z_hi, mu_a, mu_b, mu_c, mu_d);
    let sum_a: Ext5 = (0..8)
        .map(|c| gamma_pows[c] * targets_ext[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let sum_b: Ext5 = (8..16)
        .map(|c| gamma_pows[c] * targets_ext[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let sum_s: Ext5 = (16..18)
        .map(|c| gamma_pows[c] * targets_ext[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let sum_c: Ext5 = (18..20)
        .map(|c| gamma_pows[c] * targets_ext[c])
        .fold(Ext5::ZERO, |a, b| a + b);
    let eq_zm_sh = (Ext5::ONE - z_m) * (Ext5::ONE - z_m_sh) + z_m * z_m_sh;
    let mask_eval_sh =
        claim_sh_end - eq_zm_sh * (w_a * sum_a + w_b * sum_b + w_s * sum_s + w_c * sum_c);

    let mut z_air_ext = Vec::with_capacity(m_hi + 1);
    z_air_ext.extend_from_slice(&z_hi);
    z_air_ext.push(z_m);
    let mut z_sh_ext = Vec::with_capacity(params.log_n + 1);
    z_sh_ext.extend_from_slice(&z_whir);
    z_sh_ext.push(z_m_sh);

    let eta = ch.sample_ext5();
    let (msb_weights, mask_comb) = build_air_zk_mask_batch(
        layout,
        pub_rat,
        &gkr_records,
        &r_lu,
        y_leaf,
        lam_num,
        lam_den,
        offset_air,
        &z_air_ext,
        mask_eval_air,
        offset_sh,
        &z_sh_ext,
        mask_eval_sh,
        eta,
    );

    let rd_vec = reader.read_ext5_vec(AIR_NUM_COLS)?;
    ch.observe_tagged_ext5_slice(WhirDomain::Sumcheck, &rd_vec);
    reader.finish()?;
    let mut r_dots = [Ext5::ZERO; AIR_NUM_COLS];
    r_dots.copy_from_slice(&rd_vec);

    Ok(OuterAirZkVerifyResult {
        root0,
        z_whir,
        z_m_sh,
        targets_ext,
        msb_weights,
        r_dots,
        mask_comb,
    })
}

/* ============================================================================
 * Envelope Packing & Generic `AirSpec` Prover / Verifier Entry Points
 * ============================================================================ */

/// Packs `(air_section, whir_proof)` into one length-prefixed envelope keeping
/// the exact 4-byte `Ix 0.6.0` header prefix `[0xF9, 0x04|0x05, 0x00, 0x06]`.
pub fn pack_hop4_envelope(air_section: &[u8], whir_proof: &[u8]) -> Vec<u8> {
    let header = &whir_proof[..4];
    let mut out = Vec::with_capacity(4 + 4 + (air_section.len() - 4) + (whir_proof.len() - 4));
    out.extend_from_slice(header);
    out.extend_from_slice(&(air_section.len() as u32).to_le_bytes());
    out.extend_from_slice(&air_section[4..]);
    out.extend_from_slice(&whir_proof[4..]);
    out
}

/// Unpacks `(air_section, whir_proof)` from a Hop-4 envelope, checking exact header.
pub fn unpack_hop4_envelope(
    envelope: &[u8],
    expected_header: [u8; 4],
) -> Result<(Vec<u8>, Vec<u8>), WireError> {
    if envelope.len() < 8 {
        return Err(WireError::TruncatedHeader);
    }
    let got: [u8; 4] = envelope[..4].try_into().unwrap();
    if got != expected_header {
        return Err(WireError::InvalidHeader {
            expected: expected_header,
            got,
        });
    }
    let air_len = u32::from_le_bytes(envelope[4..8].try_into().unwrap()) as usize;
    if air_len < 4 || envelope.len() < 8 + (air_len - 4) {
        return Err(WireError::ProofExhausted);
    }
    let air_body_len = air_len - 4;
    let mut air = Vec::with_capacity(air_len);
    air.extend_from_slice(&got);
    air.extend_from_slice(&envelope[8..8 + air_body_len]);
    let mut whir = Vec::with_capacity(4 + envelope.len() - 8 - air_body_len);
    whir.extend_from_slice(&got);
    whir.extend_from_slice(&envelope[8 + air_body_len..]);
    Ok((air, whir))
}

/// Proves a generic [`AirSpec`] witness in transparent `F9 04` mode (`panel_cols = Some(p)`
/// enables panel-streamed Round-0 LDE + `CutTree` for bounded RAM/VRAM).
pub fn prove_air_transparent<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    cols: &[Vec<Val>],
    backend: WhirBackend,
    panel_cols: Option<usize>,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    params.validate().expect("valid WhirParams");
    match backend {
        WhirBackend::Cpu => {
            let oracle = if let Some(pc) = panel_cols {
                commit_base_oracle_paneled(
                    params,
                    cols,
                    true,
                    PanelStreamConfig::force_streamed(pc, 8usize << 30),
                )
            } else {
                commit_base_oracle(params, cols, true)
            };
            let root0 = oracle.root0;
            let outer = run_air_outer_prove_transparent(
                air,
                params,
                cols,
                &root0,
                false,
                #[cfg(feature = "cuda")]
                None,
            )
            .expect("valid transparent AIR witness");
            let (whir_proof, whir_root0, _targets, whir_stats) =
                prove_whir_precommitted(params, cols, oracle, &outer.z_whir, true);
            assert_eq!(whir_root0, root0);
            let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
            let stats = Hop4ProofStats {
                total_bytes: env.len(),
                air_sumcheck_bytes: outer.air_section.len(),
                whir_stats,
                prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
                verify_ms: 0.0,
            };
            (env, root0, stats)
        }
        #[cfg(feature = "cuda")]
        WhirBackend::Cuda => {
            let ctx = crate::cuda::CudaContext::default();
            let oracle = if let Some(pc) = panel_cols {
                ctx.commit_base_oracle_paneled(params, cols, pc, true)
                    .expect("CUDA commit_base_oracle_paneled failed")
            } else {
                ctx.commit_base_oracle(params, cols, true)
                    .expect("CUDA commit_base_oracle failed")
            };
            let root0 = oracle.root0;
            let outer = run_air_outer_prove_transparent(air, params, cols, &root0, false, Some(ctx))
                .expect("valid transparent AIR witness");
            let (whir_proof, whir_root0, _targets, whir_stats) = ctx
                .prove_whir_precommitted(params, oracle, &outer.z_whir, true)
                .expect("CUDA prove_whir_precommitted failed");
            assert_eq!(whir_root0, root0);
            let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
            let stats = Hop4ProofStats {
                total_bytes: env.len(),
                air_sumcheck_bytes: outer.air_section.len(),
                whir_stats,
                prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
                verify_ms: 0.0,
            };
            (env, root0, stats)
        }
    }
}

/// Verifies a generic [`AirSpec`] transparent `F9 04` proof.
pub fn verify_air_transparent<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    params.validate()?;
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_TRANSPARENT)?;
    let outer = parse_air_transparent_section(air, params, &air_section)?;
    let whir_root0 = verify_whir_multi(params, &whir_proof, &outer.z_whir, &outer.targets)?;
    if whir_root0 != outer.root0 {
        return Err(WireError::MerkleMismatch);
    }
    Ok((outer.root0, t0.elapsed().as_secs_f64() * 1000.0))
}

/// Proves a generic [`AirSpec`] witness in hiding `F9 05` ZK mode with optional deterministic
/// `zk_seed: Option<&[u8; 32]>` (closes `audit-w3-helium` P2-1!) and optional panel streaming.
pub fn prove_air_zk_seeded<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    cols: &[Vec<Val>],
    backend: WhirBackend,
    panel_cols: Option<usize>,
    zk_seed: Option<&[u8; 32]>,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    let t0 = std::time::Instant::now();
    let layout = validate_air_zk_layout(params).expect("valid Option D2 AIR ZK params");
    match backend {
        WhirBackend::Cpu => {
            let oracle = if let Some(pc) = panel_cols {
                commit_zk_oracle_paneled_seeded(
                    params,
                    cols,
                    true,
                    zk_seed,
                    PanelStreamConfig::force_streamed(pc, 8usize << 30),
                )
            } else {
                commit_zk_oracle_seeded(params, cols, true, zk_seed)
            };
            let root0 = oracle.root0;
            let outer = run_air_outer_prove_zk(
                air,
                params,
                cols,
                &oracle.ext_cols,
                &root0,
                &layout,
                #[cfg(feature = "cuda")]
                None,
            );
            let extra = ExtraMaskOpening {
                msb_coord: outer.z_m_sh,
                msb_weights: &outer.msb_weights,
                r_dots: &outer.r_dots,
                mask_eval: outer.mask_comb,
            };
            let (whir_proof, whir_root0, _targets, _mask_target, whir_stats) =
                prove_whir_zk_precommitted(params, oracle, &outer.z_whir, Some(extra), true);
            assert_eq!(whir_root0, root0);
            let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
            let stats = Hop4ProofStats {
                total_bytes: env.len(),
                air_sumcheck_bytes: outer.air_section.len(),
                whir_stats,
                prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
                verify_ms: 0.0,
            };
            (env, root0, stats)
        }
        #[cfg(feature = "cuda")]
        WhirBackend::Cuda => {
            let ctx = crate::cuda::CudaContext::default();
            let oracle = if let Some(pc) = panel_cols {
                ctx.commit_zk_oracle_paneled_seeded(params, cols, pc, true, zk_seed)
                    .expect("CUDA commit_zk_oracle_paneled_seeded failed")
            } else {
                ctx.commit_zk_oracle_seeded(params, cols, true, zk_seed)
                    .expect("CUDA commit_zk_oracle_seeded failed")
            };
            let root0 = oracle.root0;
            let outer =
                run_air_outer_prove_zk(air, params, cols, &oracle.ext_cols, &root0, &layout, Some(ctx));
            let extra = ExtraMaskOpening {
                msb_coord: outer.z_m_sh,
                msb_weights: &outer.msb_weights,
                r_dots: &outer.r_dots,
                mask_eval: outer.mask_comb,
            };
            let (whir_proof, whir_root0, _targets, _mask_target, whir_stats) = ctx
                .prove_whir_zk_precommitted(params, oracle, &outer.z_whir, Some(extra), true)
                .expect("CUDA prove_whir_zk_precommitted failed");
            assert_eq!(whir_root0, root0);
            let env = pack_hop4_envelope(&outer.air_section, &whir_proof);
            let stats = Hop4ProofStats {
                total_bytes: env.len(),
                air_sumcheck_bytes: outer.air_section.len(),
                whir_stats,
                prove_ms: t0.elapsed().as_secs_f64() * 1000.0,
                verify_ms: 0.0,
            };
            (env, root0, stats)
        }
    }
}

/// Proves a generic [`AirSpec`] witness in hiding `F9 05` ZK mode using fresh OS CSPRNG entropy.
pub fn prove_air_zk<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    cols: &[Vec<Val>],
    backend: WhirBackend,
    panel_cols: Option<usize>,
) -> (Vec<u8>, Digest64, Hop4ProofStats) {
    prove_air_zk_seeded(air, params, cols, backend, panel_cols, None)
}

/// Verifies a generic [`AirSpec`] hiding `F9 05` ZK proof.
pub fn verify_air_zk<A: AirSpec>(
    air: &A,
    params: &WhirParams,
    proof: &[u8],
) -> Result<(Digest64, f64), WireError> {
    let t0 = std::time::Instant::now();
    let layout = validate_air_zk_layout(params)?;
    let (air_section, whir_proof) = unpack_hop4_envelope(proof, HEADER_ZK)?;
    let outer = run_air_outer_verify_zk(air, params, &air_section, &layout)?;
    let extra = ExtraMaskOpening {
        msb_coord: outer.z_m_sh,
        msb_weights: &outer.msb_weights,
        r_dots: &outer.r_dots,
        mask_eval: outer.mask_comb,
    };
    let (whir_root0, _mask_target) = verify_whir_zk_with_weight(
        params,
        &whir_proof,
        &outer.z_whir,
        &outer.targets_ext,
        Some(extra),
    )?;
    if whir_root0 != outer.root0 {
        return Err(WireError::MerkleMismatch);
    }
    Ok((outer.root0, t0.elapsed().as_secs_f64() * 1000.0))
}

/* ============================================================================
 * Synthetic Toy Witness (STRICTLY `#[cfg(test)]` ONLY!)
 * ============================================================================ */

#[cfg(test)]
mod tests {
    use super::*;
    use p3_field::Field;
    use crate::gadgets::{
        CoreChipAir, DOM_WHIR_TX_INIT, SignedBusTuple, digest64_to_pub_io_tuples,
        micro_vm_boundary_tuples,
    };
    use crate::micro_vm::{
        ProgramBuilder, compile_micro_vm_trace_to_air, compute_prog_rom_digest64, ram, run_micro_vm,
    };
    use crate::vm_stdlib::{emit_stdlib_init, emit_stdlib_subroutines, std_ram};

    /// Synthetic toy `AirSpec` kept strictly under `#[cfg(test)]` for fast unit-testing
    /// of the `4`-ary GKR + degree-5 outer AIR + degree-2 shift-batching + `ExtraMaskOpening` engine.
    struct ToyBankedAir;

    impl ToyBankedAir {
        fn generate_valid_cols(log_n: usize, seed: u64) -> Vec<Vec<Val>> {
            let n = 1usize << log_n;
            let mut cols: Vec<Vec<Val>> = (0..AIR_NUM_COLS).map(|_| vec![Val::ZERO; n]).collect();
            for i in 0..n {
                let x = i as u64;
                for k in 0..4usize {
                    let ak = Val::from_u64(x.wrapping_mul(17 + k as u64).wrapping_add(3 + seed));
                    let bk = Val::from_u64(x.wrapping_mul(31 + k as u64).wrapping_add(7 + seed));
                    let dk = Val::from_u64(x.wrapping_mul(13 + k as u64).wrapping_add(11 + seed));
                    cols[k][i] = ak;
                    cols[4 + k][i] = bk;
                    cols[12 + k][i] = dk;
                    cols[8 + k][i] = ak * bk + dk;
                }
                let qi = cols[0][i];
                cols[16][i] = qi;
                cols[17][i ^ 4] = qi; // Permutation across macro-rows!
                cols[18][i] = Val::ONE;
                cols[19][i] = qi + cols[12][i];
            }
            cols
        }
    }

    #[test]
    fn first_fold_matches_all_materialized_columns_and_round() {
        let log_n = 12;
        let cols = ToyBankedAir::generate_valid_cols(log_n, 39);
        let alpha = ext5_from_coeffs([3, 7, 11, 19, 23].map(Val::from_u64));
        let (w, s) = build_macro_tables_ext5(&cols, log_n);
        let pairs = 1 << (log_n - 3);
        let (fw, fs) = folded_macro_tables(&cols, pairs, alpha, None);
        assert_eq!(fw.len(), AIR_BANKS * AIR_NUM_COLS);
        assert_eq!(fs.len(), AIR_SHIFT_EVALS);
        for (source, folded) in w.iter().chain(&s).zip(fw.iter().chain(&fs)) {
            assert_eq!(fold_lsb_once(source, alpha), *folded);
        }
        let eq = eq_table(&vec![alpha; log_n - 2]);
        let eval = |base, cur: &[Vec<Ext5>], shift: &[Vec<Ext5>]| {
            eval_banked_air_round(
                &ToyBankedAir, log_n - 2, 0, &[], &[alpha; 4], &eq, &eq, base, cur, shift,
                alpha, alpha + Ext5::ONE, -alpha, alpha, alpha, Ext5::ONE, pairs,
            )
        };
        assert_eq!(eval(None, &w, &s), eval(Some(&cols), &[], &[]));
    }

    #[test]
    fn compact_cpu_second_round_matches_all_banks_and_predecessors() {
        let log_n = 8;
        let cols = ToyBankedAir::generate_valid_cols(log_n, 57);
        let air = CoreChipAir::new(Vec::new(), Vec::new());
        let alpha = ext5_from_coeffs([3, 5, 7, 11, 13].map(Val::from_u64));
        let beta = ext5_from_coeffs([17, 19, 23, 29, 31].map(Val::from_u64));
        let len = 1 << (log_n - 3);
        let (w, s) = folded_macro_tables(&cols, len, alpha, None);
        let (ww, ss) = folded_macro_tables(&cols, len / 2, alpha, Some(beta));
        assert_eq!((ww.len(), ss.len()), (AIR_BANKS * AIR_NUM_COLS, AIR_SHIFT_EVALS));
        for (source, folded) in w.iter().chain(&s).zip(ww.iter().chain(&ss)) {
            assert_eq!(fold_lsb_once(source, beta), *folded);
        }
        // Use the real CoreChipAir gates here to exercise shifted lanes.
        let tau = eq_table(&vec![alpha; log_n - 3]);
        let lu = eq_table(&vec![beta; log_n - 3]);
        let eval = |base, cur: &[Vec<Ext5>], shift: &[Vec<Ext5>]| {
            eval_banked_air_round(
                &air, log_n - 2, 1, &[alpha], &[beta; 4], &tau, &lu, base, cur, shift,
                beta, -alpha, alpha + beta, alpha, beta, Ext5::ONE, len / 2,
            )
        };
        assert_eq!(eval(None, &w, &s), eval(Some(&cols), &[], &[]));
    }

    #[test]
    fn compact_cpu_gkr_reconstructs_every_core_leaf() {
        let log_n = 7;
        let cols = ToyBankedAir::generate_valid_cols(log_n, 93);
        let air = CoreChipAir::new(Vec::new(), Vec::new());
        let a = ext5_from_coeffs([3, 5, 7, 11, 13].map(Val::from_u64));
        let b = ext5_from_coeffs([17, 19, 23, 29, 31].map(Val::from_u64));
        let (layers, n, d) = build_gkr_logup_tree_4ary(&air, &cols, log_n, a, b, false);
        let (schedule, sn, sd) = build_gkr_logup_tree_4ary(&air, &cols, log_n, a, b, true);
        assert_eq!(schedule, layers);
        let last = layers.len();
        assert_eq!(sn[..last], n[..last]);
        assert_eq!(sd[..last], d[..last]);
        assert!(sn[last].is_empty() && sd[last].is_empty());
        let (cn, cd) = gkr_leaf_columns(&air, &cols, log_n, a, b);
        for c in 0..4 {
            for i in 0..1 << log_n {
                assert_eq!(cn[c][i], n[last][4 * i + c]);
                assert_eq!(cd[c][i], d[last][4 * i + c]);
            }
        }
    }

    impl AirSpec for ToyBankedAir {
        fn pub_io_bytes(&self) -> Vec<u8> {
            b"toy-banked-test".to_vec()
        }

        fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
            Vec::new()
        }

        fn eval_air_constraints(
            &self,
            _z_hi: &[Ext5],
            w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
            _w_shift: &[Ext5; AIR_SHIFT_EVALS],
            zeta: Ext5,
        ) -> Ext5 {
            let mut acc = Ext5::ZERO;
            let mut zp = Ext5::ONE;
            for bank in w_cur.iter() {
                for i in 0..4usize {
                    let gate = bank[8 + i] - (bank[i] * bank[4 + i] + bank[12 + i]);
                    acc += zp * gate;
                    zp *= zeta;
                }
                acc += zp * (bank[18] - Ext5::ONE);
                zp *= zeta;
                acc += zp * (bank[19] - (bank[16] + bank[12]));
                zp *= zeta;
            }
            acc
        }

        fn eval_logup_leaves_folded(
            &self,
            _z_hi: &[Ext5],
            r_slot: &[Ext5; 4],
            w_cur: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
            _w_shift: &[Ext5; AIR_SHIFT_EVALS],
            alpha_lu: Ext5,
            _beta_bus: Ext5,
        ) -> (Ext5, Ext5) {
            let eq4 = crate::gadgets::eq4_table(r_slot);
            let mut num = Ext5::ZERO;
            let mut den = Ext5::ZERO;
            for slot in 0..LOGUP_LEAVES_PER_MACRO {
                let (ns, ds) = if slot < 4 {
                    let dq = alpha_lu - w_cur[slot][16];
                    let dt = alpha_lu - w_cur[slot][17];
                    (dt - w_cur[slot][18] * dq, dq * dt)
                } else {
                    (Ext5::ZERO, Ext5::ONE)
                };
                num += eq4[slot] * ns;
                den += eq4[slot] * ds;
            }
            (num, den)
        }

        fn eval_macro_row_16_leaves_base(
            &self,
            _g: usize,
            _m_hi: usize,
            w_cur: &[[Val; AIR_NUM_COLS]; AIR_BANKS],
            _w_shift: &[Val; AIR_SHIFT_EVALS],
            alpha_lu: Ext5,
            _beta_bus: Ext5,
        ) -> ([Ext5; LOGUP_LEAVES_PER_MACRO], [Ext5; LOGUP_LEAVES_PER_MACRO]) {
            let mut ns = [Ext5::ZERO; LOGUP_LEAVES_PER_MACRO];
            let mut ds = [Ext5::ONE; LOGUP_LEAVES_PER_MACRO];
            for slot in 0..4usize {
                let dq = alpha_lu - ext5_from_base(w_cur[slot][16]);
                let dt = alpha_lu - ext5_from_base(w_cur[slot][17]);
                ns[slot] = dt - ext5_from_base(w_cur[slot][18]) * dq;
                ds[slot] = dq * dt;
            }
            (ns, ds)
        }
    }

    fn external_params(log_n: usize) -> WhirParams {
        WhirParams {
            log_n,
            num_cols: AIR_NUM_COLS,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: log_n - 3,
            ood_samples: 2,
            query_pow_bits: 4,
            queries: vec![8],
        }
    }

    #[test]
    fn compact_cpu_replays_identical_transparent_sections() {
        for log_n in [5, 6, 12] {
            let params = external_params(log_n);
            let mut cols = ToyBankedAir::generate_valid_cols(log_n, 12);
            let root = WhirDomain::TxInit.hash_digest64(b"external-air/compact");
            let reference = prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root).unwrap();
            let compact = |trace: &[Vec<Val>]| {
                run_air_outer_prove_transparent(
                    &ToyBankedAir,
                    &params,
                    trace,
                    &root,
                    true,
                    #[cfg(feature = "cuda")]
                    None,
                )
            };
            let out = compact(&cols).unwrap();
            assert_eq!(out.air_section, reference.payload);
            assert_eq!(out.z_whir, reference.opening.point);
            assert_eq!(out.targets, reference.opening.targets);
            let replay = verify_air_external(&ToyBankedAir, &params, &root, &out.air_section).unwrap();
            check_air_targets(&cols, &replay).unwrap();
            cols[8][1] += Val::ONE;
            assert!(matches!(compact(&cols), Err(WireError::Hop4ConstraintMismatch)));
            cols[8][1] -= Val::ONE;
            cols[17][0] += Val::ONE;
            assert!(matches!(compact(&cols), Err(WireError::Hop4ConstraintMismatch)));
        }
    }

    #[test]
    fn external_air_arithmetic_and_canonical_roundtrip() {
        // Exercise both top-layer arities and odd/even target table splits.
        for log_n in [5, 6] {
            let params = external_params(log_n);
            let cols = ToyBankedAir::generate_valid_cols(log_n, 42);
            let root = WhirDomain::TxInit.hash_digest64(b"external-air/fixture");
            let proof = prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root).unwrap();
            let opening = verify_air_external(&ToyBankedAir, &params, &root, &proof.payload).unwrap();
            assert_eq!(proof.opening, opening);
            assert_eq!(opening.root0, root);
            assert_eq!(opening.point.len(), log_n);
            check_air_targets(&cols, &opening).unwrap();
            for (col, target) in cols.iter().zip(opening.targets) {
                assert_eq!(crate::sumcheck::mle_eval_base(col, &opening.point), target);
            }

            // The inner payload is exactly a transparent header, one raw
            // digest and canonical Ext5 elements, with no PCS suffix.
            let mut input = ProofReader::new(&proof.payload, HEADER_TRANSPARENT).unwrap();
            let mut output = ProofWriter::new(HEADER_TRANSPARENT);
            output.push_digest64(&input.read_digest64().unwrap());
            while input.remaining() != 0 {
                output.push_ext5(input.read_ext5().unwrap());
            }
            input.finish().unwrap();
            assert_eq!(output.into_proof(), proof.payload);
            if log_n == 5 {
                assert_eq!(proof.payload.len(), 4 + 64 + 239 * 40);
            }
        }
    }

    #[test]
    fn external_air_rejects_changed_commitment_and_wire_data() {
        let params = external_params(5);
        let cols = ToyBankedAir::generate_valid_cols(5, 42);
        let root = [17; 8];
        let proof = prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root).unwrap();
        let verify = |payload: &[u8]| verify_air_external(&ToyBankedAir, &params, &root, payload);
        let mut wrong = root;
        wrong[0] ^= 1;
        assert_eq!(
            verify_air_external(&ToyBankedAir, &params, &wrong, &proof.payload),
            Err(WireError::MerkleMismatch),
        );
        let mut swapped = proof.payload.clone();
        swapped[4] ^= 1;
        assert_eq!(verify(&swapped), Err(WireError::MerkleMismatch));
        // Patching both root copies must still change the Fiat-Shamir draws.
        assert!(verify_air_external(&ToyBankedAir, &params, &wrong, &swapped).is_err());

        let mut noncanonical = proof.payload.clone();
        let modulus = crate::field_ext5::GOLDILOCKS_ORDER;
        noncanonical[68..76].copy_from_slice(&modulus.to_le_bytes());
        assert_eq!(verify(&noncanonical), Err(WireError::NonCanonicalFieldElement(modulus)));
        let mut changed = proof.payload.clone();
        changed[1] ^= 1;
        assert!(matches!(verify(&changed), Err(WireError::InvalidHeader { .. })));
        let len = proof.payload.len();
        assert_eq!(verify(&proof.payload[..len - 1]), Err(WireError::ProofExhausted));
        changed.clone_from(&proof.payload);
        changed[len - 1] ^= 1;
        assert!(verify(&changed).is_err());
        changed.clone_from(&proof.payload);
        changed.push(0);
        assert_eq!(verify(&changed), Err(WireError::TrailingBytes(1)));

        let mut other = params.clone();
        other.query_pow_bits += 1;
        assert!(verify_air_external(&ToyBankedAir, &other, &root, &proof.payload).is_err());
        other.num_cols -= 1;
        assert!(matches!(
            prove_air_external_cpu(&ToyBankedAir, &other, &cols, &root),
            Err(WireError::InvalidParams(_))
        ));
        other.queries.clear();
        assert!(matches!(
            verify_air_external(&ToyBankedAir, &other, &root, &proof.payload),
            Err(WireError::InvalidParams(_))
        ));
    }

    #[test]
    fn external_air_rejects_incorrect_trace_and_targets() {
        let params = external_params(5);
        let mut cols = ToyBankedAir::generate_valid_cols(5, 42);
        let root = [23; 8];
        let proof = prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root).unwrap();
        let mut wrong = proof.opening.clone();
        wrong.targets[19] += Ext5::ONE;
        assert_eq!(check_air_targets(&cols, &wrong), Err(WireError::TerminalMismatch));
        wrong.point.pop();
        assert!(matches!(check_air_targets(&cols, &wrong), Err(WireError::InvalidParams(_))));
        assert!(matches!(
            prove_air_external_cpu(&ToyBankedAir, &params, &cols[..19], &root),
            Err(WireError::InvalidParams(_))
        ));
        cols[8][1] += Val::ONE;
        assert_eq!(check_air_targets(&cols, &proof.opening), Err(WireError::TerminalMismatch));
        assert_eq!(
            prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root),
            Err(WireError::Hop4ConstraintMismatch),
        );
        cols[8][1] -= Val::ONE;
        cols[17][0] += Val::ONE;
        assert_eq!(
            prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root),
            Err(WireError::Hop4ConstraintMismatch),
        );
        cols[0].pop();
        assert!(matches!(
            prove_air_external_cpu(&ToyBankedAir, &params, &cols, &root),
            Err(WireError::InvalidParams(_))
        ));
        assert!(matches!(
            check_air_targets(&cols, &proof.opening),
            Err(WireError::InvalidParams(_))
        ));
    }

    #[test]
    fn mask_layout_matches_spec_982_at_m22() {
        let layout = AirZkMaskLayout::new(22);
        assert_eq!(layout.schedule.len(), 12);
        assert_eq!(layout.total_slots(), 982);
        let layout23 = AirZkMaskLayout::new(23);
        assert_eq!(layout23.schedule.len(), 13);
        assert_eq!(layout23.total_slots(), 1057);
        validate_air_zk_layout(&WhirParams::hop4_v7_j_zk(32)).unwrap();
        validate_air_zk_layout(&WhirParams::hop4_cdhz25_zk(34)).unwrap();
    }

    #[test]
    fn toy_banked_4ary_gkr_transparent_and_zk_seeded_roundtrip() {
        let params = WhirParams {
            log_n: 11,
            num_cols: 20,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 2,
            ood_samples: 2,
            query_pow_bits: 4,
            queries: vec![12, 8, 6],
        };
        let air = ToyBankedAir;
        let cols = ToyBankedAir::generate_valid_cols(11, 42);

        let (tp, tr, _) = prove_air_transparent(&air, &params, &cols, WhirBackend::Cpu, Some(4));
        assert_eq!(verify_air_transparent(&air, &params, &tp).unwrap().0, tr);
        let (section, _) = unpack_hop4_envelope(&tp, HEADER_TRANSPARENT).unwrap();
        let external = prove_air_external_cpu(&air, &params, &cols, &tr).unwrap();
        assert_eq!(external.payload, section);
        check_air_targets(&cols, &external.opening).unwrap();

        let seed = [0x5Au8; 32];
        let (zp1, zr1, _) =
            prove_air_zk_seeded(&air, &params, &cols, WhirBackend::Cpu, Some(5), Some(&seed));
        let (zp2, zr2, _) =
            prove_air_zk_seeded(&air, &params, &cols, WhirBackend::Cpu, None, Some(&seed));
        assert_eq!(zr1, zr2, "panel-streamed ZK root0 must match monolithic");
        assert_eq!(zp1, zp2, "seeded ZK proof must be 100% bit-identical");
        assert_eq!(verify_air_zk(&air, &params, &zp1).unwrap().0, zr1);

        // Negative control: corrupt AIR gate and LogUp multiset!
        let mut bad_cols = cols.clone();
        bad_cols[8][5] += Val::ONE;
        let (bp, _, _) = prove_air_zk_seeded(&air, &params, &bad_cols, WhirBackend::Cpu, None, Some(&seed));
        assert!(verify_air_zk(&air, &params, &bp).is_err());

        let mut bad_lu = cols;
        bad_lu[17][0] += Val::ONE;
        bad_lu[17][4] -= Val::ONE;
        let (blp, _, _) = prove_air_zk_seeded(&air, &params, &bad_lu, WhirBackend::Cpu, None, Some(&seed));
        assert!(verify_air_zk(&air, &params, &blp).is_err());
    }

    #[test]
    fn core_chip_air_blake2b_and_ext5_end_to_end_zk_unit() {
        let msg = b"ix/0.6.0/option-d2-core-chip-kat";
        let dig = WhirDomain::TxInit.hash_digest64(msg);
        let mut pb = ProgramBuilder::new();
        emit_stdlib_init(&mut pb);
        pb.emit_read_pub_digest64(0, std_ram::APP_BASE);
        pb.movi(DOM_WHIR_TX_INIT as u64);
        pb.store_r0_abs(ram::ARG0);
        pb.jal("sub_b2_init");
        for &b in msg {
            pb.movi(b as u64);
            pb.store_r0_abs(ram::ARG0);
            pb.jal("sub_b2_push_byte");
        }
        pb.jal("sub_b2_finalize");
        pb.load_abs(ram::RET0);
        pb.store_r0_abs(std_ram::APP_BASE + 16);
        pb.emit_assert_b2_eq_limbs(std_ram::APP_BASE + 16, std_ram::APP_BASE, "fail");
        pb.read_wit_ext5();
        pb.store_abs(std_ram::APP_BASE + 20);
        pb.read_wit_ext5();
        pb.ext5_mul_abs(std_ram::APP_BASE + 20);
        pb.jal("sub_ext5_inv");
        pb.movi(1);
        pb.halt_accept();
        emit_stdlib_subroutines(&mut pb, "fail");
        pb.emit_fail_trap("fail");
        let prog = pb.finish();
        let rom_dig = compute_prog_rom_digest64(&prog);
        let mem_size = 512usize;

        let a = ext5_from_coeffs([Val::new(3), Val::new(5), Val::new(7), Val::new(11), Val::new(13)]);
        let b = ext5_from_coeffs([Val::new(17), Val::new(19), Val::new(23), Val::new(29), Val::new(31)]);
        let inv = (a * b).inverse();
        let mut pub_io_map = std::collections::BTreeMap::new();
        for k in 0..4usize {
            pub_io_map.insert(
                k as u64,
                [
                    dig[2 * k] as u32,
                    (dig[2 * k] >> 32) as u32,
                    dig[2 * k + 1] as u32,
                    (dig[2 * k + 1] >> 32) as u32,
                ],
            );
        }
        let trace = run_micro_vm(&prog, &pub_io_map, &[], &[a, b, inv], mem_size, 1 << 18)
            .expect("core chip unit MicroVM failed");
        let cols = compile_micro_vm_trace_to_air(&prog, &trace, 19);

        let mut tuples: Vec<SignedBusTuple> = digest64_to_pub_io_tuples(0, &dig);
        tuples.extend(micro_vm_boundary_tuples(&rom_dig, prog.len(), mem_size));
        let air = CoreChipAir::new(msg.to_vec(), tuples);
        let params = WhirParams {
            log_n: 19,
            num_cols: 20,
            initial_log_inv_rate: 3,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 4,
            ood_samples: 2,
            query_pow_bits: 0,
            queries: vec![4, 4, 3, 3, 3],
        };
        let (tp, tr, _) = prove_air_transparent(&air, &params, &cols, WhirBackend::Cpu, Some(4));
        assert_eq!(verify_air_transparent(&air, &params, &tp).unwrap().0, tr);

        let seed = [0xA5u8; 32];
        let (zp, zr, _) =
            prove_air_zk_seeded(&air, &params, &cols, WhirBackend::Cpu, Some(5), Some(&seed));
        assert_eq!(verify_air_zk(&air, &params, &zp).unwrap().0, zr);

        // Wrong public digest MUST fail verification!
        let mut wrong_dig = dig;
        wrong_dig[0] ^= 1;
        let mut wrong_tuples: Vec<SignedBusTuple> = digest64_to_pub_io_tuples(0, &wrong_dig);
        wrong_tuples.extend(micro_vm_boundary_tuples(&rom_dig, prog.len(), mem_size));
        let wrong_air = CoreChipAir::new(msg.to_vec(), wrong_tuples);
        assert!(verify_air_zk(&wrong_air, &params, &zp).is_err());
    }
}
