// SPDX-License-Identifier: MIT OR Apache-2.0
//
// Shared `__host__ __device__` WHIR arithmetic & hashing building blocks
// compiled BOTH by `nvcc` inside `whir_kernels.cu` AND by `g++`/`clang++`
// in our CPU host C++ parity harness against Rust `whir-prover`.
#pragma once

#include "blake2b512_whir.cuh"
#include "ext5_whir.cuh"

namespace whir_cuda {

// Bit-reverses the bottom `bits` bits of `x` (matching `p3_util::reverse_bits_len`).
WHIR_HD uint32_t bit_reverse_u32(uint32_t x, uint32_t bits) {
    uint32_t r = 0U;
    for (uint32_t i = 0U; i < bits; ++i) {
        r = (r << 1) | (x & 1U);
        x >>= 1;
    }
    return r;
}

// Two-factor L2-resident twiddle lookup for any `exp < 2^31`:
// `tw_lo[a] = omega^a` (`a < 65536`), `tw_hi[b] = omega^(b * 65536)`.
WHIR_HD uint64_t twiddle_at(
    const uint64_t* tw_lo,
    const uint64_t* tw_hi,
    uint64_t exp) {
    const uint64_t lo = tw_lo[exp & 0xFFFFULL];
    const uint64_t hi_idx = exp >> 16;
    return hi_idx == 0ULL ? lo : gl_mul(lo, tw_hi[hi_idx]);
}

// Gentleman-Sande (DIF) radix-2 butterfly:
// `(u, v) -> (u + v, (u - v) * tw)`.
WHIR_HD void ntt_dif_radix2_butterfly(uint64_t& u, uint64_t& v, uint64_t tw) {
    const uint64_t a = u;
    const uint64_t b = v;
    u = gl_add(a, b);
    v = gl_mul(gl_sub(a, b), tw);
}

// Fused 2-stage Gentleman-Sande (DIF) radix-4 butterfly:
// Applies stage `s` (stride `4q`, twiddles `w1` and `w1 * omega4`) followed by
// stage `s-1` (stride `2q`, twiddle `w2 = w1^2`).
WHIR_HD void ntt_dif_radix4_butterfly(
    uint64_t& a0, uint64_t& a1, uint64_t& a2, uint64_t& a3,
    uint64_t w1, uint64_t w2, uint64_t omega4) {
    const uint64_t b0 = gl_add(a0, a2);
    const uint64_t b1 = gl_add(a1, a3);
    const uint64_t b2 = gl_mul(gl_sub(a0, a2), w1);
    const uint64_t b3 = gl_mul(gl_sub(a1, a3), gl_mul(w1, omega4));

    a0 = gl_add(b0, b1);
    a1 = gl_mul(gl_sub(b0, b1), w2);
    a2 = gl_add(b2, b3);
    a3 = gl_mul(gl_sub(b2, b3), w2);
}

// Hashes a Round-0 base-field Merkle leaf from column-major LDE storage
// `lde_cm[c * col_stride + local_row]`, matching `write_base_leaf_payload`
// (`for c in 0..num_cols: for u in 0..2^k: val(base_row + u, c)`) followed
// by optional `64 B` keyed `BLAKE2b-512` salt (`WHIR_ZK_LEAF` vs `WHIR_LEAF`).
WHIR_HD Digest64 hash_base_leaf_col_major(
    const uint64_t* lde_cm,
    size_t col_stride,
    uint32_t num_cols,
    size_t local_leaf_idx,
    uint32_t k,
    bool is_zk,
    const uint64_t* h_keyed_salt,
    uint64_t total_leaves,
    uint64_t global_leaf_idx) {
    const size_t lane_len = static_cast<size_t>(1U) << k;
    const size_t base_row = local_leaf_idx * lane_len;

    Blake2b512WordHasher hasher;
    hasher.init(is_zk ? personal_whir_zk_leaf() : personal_whir_leaf());

    for (uint32_t c = 0U; c < num_cols; ++c) {
        const uint64_t* col_ptr = lde_cm + static_cast<size_t>(c) * col_stride + base_row;
        for (size_t u = 0; u < lane_len; ++u) {
            hasher.push_word(gl_canon(col_ptr[u]));
        }
    }

    if (is_zk) {
        uint64_t salt[8];
        blake2b512_derive_zk_salt_from_key_state(h_keyed_salt, total_leaves, global_leaf_idx, salt);
        hasher.push_words8(salt);
    }

    return hasher.finalize();
}

// Hashes a Round `>= 1` `Ext5` Merkle leaf from 5-column column-major LDE storage
// `lde_cm[b * col_stride + local_row]`, matching `write_ext5_leaf_payload`
// (`for u in 0..2^k: for b in 0..5: val(base_row + u, b)`) followed by optional
// `64 B` keyed `BLAKE2b-512` salt.
WHIR_HD Digest64 hash_ext5_leaf_col_major(
    const uint64_t* lde_cm,
    size_t col_stride,
    size_t local_leaf_idx,
    uint32_t k,
    bool is_zk,
    const uint64_t* h_keyed_salt,
    uint64_t total_leaves,
    uint64_t global_leaf_idx) {
    const size_t lane_len = static_cast<size_t>(1U) << k;
    const size_t base_row = local_leaf_idx * lane_len;

    Blake2b512WordHasher hasher;
    hasher.init(is_zk ? personal_whir_zk_leaf() : personal_whir_leaf());

    for (size_t u = 0; u < lane_len; ++u) {
        const size_t row = base_row + u;
        for (size_t b = 0; b < 5; ++b) {
            hasher.push_word(gl_canon(lde_cm[b * col_stride + row]));
        }
    }

    if (is_zk) {
        uint64_t salt[8];
        blake2b512_derive_zk_salt_from_key_state(h_keyed_salt, total_leaves, global_leaf_idx, salt);
        hasher.push_words8(salt);
    }

    return hasher.finalize();
}

// Exact `MerkleTree` level offset helper matching `src/merkle.rs::level_start`.
WHIR_HD size_t merkle_level_start(size_t num_leaves, uint32_t level) {
    return 2 * num_leaves - ((2 * num_leaves) >> level);
}

// Computes the `(q0, q1, q2)` contribution of one degree-2 WHIR sumcheck pair
// `(f0, f1), (w0, w1)`, matching `sumcheck::degree2_round_coeffs`.
WHIR_HD void sumcheck_deg2_pair_eval(
    Ext5 f0, Ext5 f1, Ext5 w0, Ext5 w1,
    Ext5& q0_out, Ext5& q1_out, Ext5& q2_out) {
    const Ext5 f2 = ext5_sub(ext5_add(f1, f1), f0);
    const Ext5 w2 = ext5_sub(ext5_add(w1, w1), w0);
    q0_out = ext5_mul(f0, w0);
    q1_out = ext5_mul(f1, w1);
    q2_out = ext5_mul(f2, w2);
}

// Evaluates Hop-4 row-wise AIR constraint residual matching `hop4_air::eval_hop4_constraints`:
// `sum_{i=0..3} zeta^i * (c_i - (a_i * b_i + d_i)) + zeta^4 * (m - 1) + zeta^5 * (h - (q + d_0))`.
WHIR_HD Ext5 eval_hop4_constraints_ext5(const Ext5 vals[20], Ext5 zeta) {
    Ext5 acc = ext5_zero();
    Ext5 zp = ext5_one();
    for (int i = 0; i < 4; ++i) {
        const Ext5 gate = ext5_sub(vals[8 + i], ext5_add(ext5_mul(vals[i], vals[4 + i]), vals[12 + i]));
        acc = ext5_add(acc, ext5_mul(zp, gate));
        zp = ext5_mul(zp, zeta);
    }
    acc = ext5_add(acc, ext5_mul(zp, ext5_sub(vals[18], ext5_one())));
    zp = ext5_mul(zp, zeta);
    acc = ext5_add(acc, ext5_mul(zp, ext5_sub(vals[19], ext5_add(vals[16], vals[12]))));
    return acc;
}

// Evaluates Hop-4 Rational LogUp leaf `(num, den)` matching `hop4_air::eval_logup_leaf`.
WHIR_HD void eval_hop4_logup_leaf_ext5(
    const Ext5 vals[20],
    Ext5 alpha_lu,
    Ext5& num_out,
    Ext5& den_out) {
    const Ext5 dq = ext5_sub(alpha_lu, vals[16]);
    const Ext5 dt = ext5_sub(alpha_lu, vals[17]);
    num_out = ext5_sub(dt, ext5_mul(vals[18], dq));
    den_out = ext5_mul(dq, dt);
}

// Evaluates one pair `p` of the Hop-4 degree-3 outer AIR sumcheck at `t = 0, 1, 2, 3`,
// matching `hop4_air::eval_air_outer_round`.
WHIR_HD void eval_hop4_air_outer_pair(
    Ext5 e0, Ext5 e1,
    Ext5 l0, Ext5 l1,
    const Ext5 c0[20], const Ext5 c1[20],
    Ext5 zeta, Ext5 alpha_lu, Ext5 lam_num, Ext5 lam_den, Ext5 lu_scale,
    Ext5 acc_out[4]) {
    const Ext5 de = ext5_sub(e1, e0);
    const Ext5 dl = ext5_sub(l1, l0);
    Ext5 dc[20];
    for (int c = 0; c < 20; ++c) {
        dc[c] = ext5_sub(c1[c], c0[c]);
    }

    Ext5 et = e0;
    Ext5 lt = l0;
    Ext5 ct[20];
    for (int c = 0; c < 20; ++c) {
        ct[c] = c0[c];
    }

    for (int t = 0; t < 4; ++t) {
        const Ext5 air_val = eval_hop4_constraints_ext5(ct, zeta);
        Ext5 lu_num, lu_den;
        eval_hop4_logup_leaf_ext5(ct, alpha_lu, lu_num, lu_den);
        const Ext5 lu_comb = ext5_add(ext5_mul(lam_num, lu_num), ext5_mul(lam_den, lu_den));
        acc_out[t] = ext5_add(
            ext5_mul(et, air_val),
            ext5_mul(ext5_mul(lu_scale, lt), lu_comb));
        if (t < 3) {
            et = ext5_add(et, de);
            lt = ext5_add(lt, dl);
            for (int c = 0; c < 20; ++c) {
                ct[c] = ext5_add(ct[c], dc[c]);
            }
        }
    }
}

// Evaluates one pair `p` of the Hop-4 degree-3 GKR fractional-addition sumcheck at `t = 0, 1, 2, 3`,
// matching `hop4_air::eval_gkr_layer_round`.
WHIR_HD void eval_hop4_gkr_layer_pair(
    Ext5 eq0, Ext5 eq1,
    Ext5 en0, Ext5 en1,
    Ext5 on0, Ext5 on1,
    Ext5 ed0, Ext5 ed1,
    Ext5 od0, Ext5 od1,
    Ext5 lam_l,
    Ext5 acc_out[4]) {
    const Ext5 deq = ext5_sub(eq1, eq0);
    const Ext5 den_e = ext5_sub(en1, en0);
    const Ext5 don = ext5_sub(on1, on0);
    const Ext5 ded = ext5_sub(ed1, ed0);
    const Ext5 dod = ext5_sub(od1, od0);

    Ext5 eqt = eq0;
    Ext5 ent = en0;
    Ext5 ont = on0;
    Ext5 edt = ed0;
    Ext5 odt = od0;

    for (int t = 0; t < 4; ++t) {
        const Ext5 num_term = ext5_add(ext5_mul(ent, odt), ext5_mul(ont, edt));
        const Ext5 den_term = ext5_mul(edt, odt);
        acc_out[t] = ext5_mul(eqt, ext5_add(num_term, ext5_mul(lam_l, den_term)));
        if (t < 3) {
            eqt = ext5_add(eqt, deq);
            ent = ext5_add(ent, den_e);
            ont = ext5_add(ont, don);
            edt = ext5_add(edt, ded);
            odt = ext5_add(odt, dod);
        }
    }
}

// ============================================================================
// Option D2 (`WHIR-in-WHIR`) Shared Host+Device Building Blocks
// ============================================================================

// Evaluates the `4`-ary rational-addition GKR gate (degree `4` in `(n[0..3], d[0..3])`):
// `(n0*d1*d2*d3 + n1*d0*d2*d3 + n2*d0*d1*d3 + n3*d0*d1*d2) + lam * (d0*d1*d2*d3)`,
// matching `hop4_air::gate_4ary` bit-for-bit.
WHIR_HD Ext5 gate_4ary_ext5(const Ext5 n[4], const Ext5 d[4], Ext5 lam) {
    const Ext5 d01 = ext5_mul(d[0], d[1]);
    const Ext5 d23 = ext5_mul(d[2], d[3]);
    const Ext5 num01 = ext5_add(ext5_mul(n[0], d[1]), ext5_mul(n[1], d[0]));
    const Ext5 num23 = ext5_add(ext5_mul(n[2], d[3]), ext5_mul(n[3], d[2]));
    const Ext5 num = ext5_add(ext5_mul(num01, d23), ext5_mul(num23, d01));
    const Ext5 den = ext5_mul(d01, d23);
    return ext5_add(num, ext5_mul(lam, den));
}

// Evaluates one pair `p` of the Option D2 degree-5 `4`-ary GKR sumcheck at `t = 0..5`,
// matching `hop4_air::eval_gkr_4ary_round` bit-for-bit.
WHIR_HD void eval_gkr_4ary_pair(
    Ext5 eq0, Ext5 eq1,
    const Ext5 n0[4], const Ext5 n1[4],
    const Ext5 d0[4], const Ext5 d1[4],
    Ext5 lam,
    Ext5 acc_out[6]) {
    const Ext5 deq = ext5_sub(eq1, eq0);
    Ext5 dn[4], dd[4], nt[4], dt[4];
    for (int c = 0; c < 4; ++c) {
        dn[c] = ext5_sub(n1[c], n0[c]);
        dd[c] = ext5_sub(d1[c], d0[c]);
        nt[c] = n0[c];
        dt[c] = d0[c];
    }
    Ext5 eqt = eq0;
    for (int t = 0; t < 6; ++t) {
        acc_out[t] = ext5_mul(eqt, gate_4ary_ext5(nt, dt, lam));
        if (t < 5) {
            eqt = ext5_add(eqt, deq);
            for (int c = 0; c < 4; ++c) {
                nt[c] = ext5_add(nt[c], dn[c]);
                dt[c] = ext5_add(dt[c], dd[c]);
            }
        }
    }
}

// Exact Option D2 `Blake2b512Chip` predecessor macro-row routing `(pi_a, pi_b, pi_c, pi_d)`
// for macro-row `g = 4 * h + L` (`h >= 1`), matching `sumcheck::blake2b_pred_macro_rows`.
WHIR_HD bool blake2b_pred_macro_rows_cu(
    size_t g,
    size_t& pa, size_t& pb, size_t& pc, size_t& pd) {
    const size_t h = g >> 2;
    if (h == 0U) {
        return false;
    }
    const size_t l = g & 3U;
    const size_t base = (h - 1U) << 2;
    pa = base | l;
    pc = base | (l ^ 2U);
    if ((h & 1U) == 0U) {
        pb = base | ((l + 1U) & 3U);
        pd = base | ((l + 3U) & 3U);
    } else {
        pb = base | ((l + 3U) & 3U);
        pd = base | ((l + 1U) & 3U);
    }
    return true;
}

// Evaluates one Option D2 `Ext5ArithChip` FMA residual `out - (d + a * b)` in `Fp[X]/(X^5 - 3)`
// (5 basis coordinates, matching `gadgets::eval_core_air_constraints` section 4 bit-for-bit).
WHIR_HD void eval_ext5_fma_residual(
    const Ext5 a[5], const Ext5 b[5], const Ext5 d[5], const Ext5 o[5],
    Ext5 res_out[5]) {
    const Ext5 three = ext5_from_base(3ULL);
    const Ext5 r0 = ext5_add(
        ext5_add(d[0], ext5_mul(a[0], b[0])),
        ext5_mul(three, ext5_add(
            ext5_add(ext5_mul(a[1], b[4]), ext5_mul(a[2], b[3])),
            ext5_add(ext5_mul(a[3], b[2]), ext5_mul(a[4], b[1])))));
    const Ext5 r1 = ext5_add(
        ext5_add(d[1], ext5_add(ext5_mul(a[0], b[1]), ext5_mul(a[1], b[0]))),
        ext5_mul(three, ext5_add(
            ext5_mul(a[2], b[4]),
            ext5_add(ext5_mul(a[3], b[3]), ext5_mul(a[4], b[2])))));
    const Ext5 r2 = ext5_add(
        ext5_add(d[2], ext5_add(
            ext5_mul(a[0], b[2]),
            ext5_add(ext5_mul(a[1], b[1]), ext5_mul(a[2], b[0])))),
        ext5_mul(three, ext5_add(ext5_mul(a[3], b[4]), ext5_mul(a[4], b[3]))));
    const Ext5 r3 = ext5_add(
        ext5_add(d[3], ext5_add(
            ext5_add(ext5_mul(a[0], b[3]), ext5_mul(a[1], b[2])),
            ext5_add(ext5_mul(a[2], b[1]), ext5_mul(a[3], b[0])))),
        ext5_mul(three, ext5_mul(a[4], b[4])));
    const Ext5 r4 = ext5_add(
        d[4],
        ext5_add(
            ext5_add(ext5_mul(a[0], b[4]), ext5_mul(a[1], b[3])),
            ext5_add(ext5_mul(a[2], b[2]), ext5_add(ext5_mul(a[3], b[1]), ext5_mul(a[4], b[0])))));
    res_out[0] = ext5_sub(o[0], r0);
    res_out[1] = ext5_sub(o[1], r1);
    res_out[2] = ext5_sub(o[2], r2);
    res_out[3] = ext5_sub(o[3], r3);
    res_out[4] = ext5_sub(o[4], r4);
}

} // namespace whir_cuda
