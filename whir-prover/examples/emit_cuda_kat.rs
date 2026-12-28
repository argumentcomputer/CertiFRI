//! Emits binary KAT frames on stdout for `cuda/host_kat_test.cpp` to verify
//! bit-for-bit parity between the CUDA C++ headers (`ext5_whir.cuh`,
//! `blake2b512_whir.cuh`, `whir_ops.cuh`) and Rust `whir-prover`.

use std::io::{self, BufWriter, Write};

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use whir_prover::field_ext5::{
    Digest64, Ext5, GOLDILOCKS_ORDER, Val, ext5_from_base, ext5_from_coeffs, ext5_to_coeffs,
    two_adic_root,
};
use whir_prover::merkle::{MerkleTree, derive_zk_leaf_salt, hash_node};
use whir_prover::sumcheck::{
    blake2b_pred_macro_rows, degree2_round_coeffs, fold_lsb_once, fold_pair,
};
use whir_prover::transcript::{WhirChallenger, WhirDomain};
use whir_prover::whir::{
    encode_base_columns, encode_ext5_poly, write_base_leaf_payload, write_ext5_leaf_payload,
};

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_val(&mut self) -> Val {
        loop {
            let x = self.next_u64();
            if x < GOLDILOCKS_ORDER {
                return Val::new(x);
            }
        }
    }

    fn next_ext5(&mut self) -> Ext5 {
        ext5_from_coeffs(core::array::from_fn(|_| self.next_val()))
    }
}

fn write_u32(w: &mut impl Write, v: u32) {
    w.write_all(&v.to_le_bytes()).unwrap();
}

fn write_u64(w: &mut impl Write, v: u64) {
    w.write_all(&v.to_le_bytes()).unwrap();
}

fn write_ext5(w: &mut impl Write, x: Ext5) {
    for c in ext5_to_coeffs(x) {
        write_u64(w, c.as_canonical_u64());
    }
}

fn write_digest(w: &mut impl Write, d: &Digest64) {
    for &word in d {
        write_u64(w, word);
    }
}

fn eval_hop4_constraints_ref(vals: &[Ext5; 20], zeta: Ext5) -> Ext5 {
    let mut acc = Ext5::ZERO;
    let mut zp = Ext5::ONE;
    for i in 0..4 {
        let gate = vals[8 + i] - (vals[i] * vals[4 + i] + vals[12 + i]);
        acc += zp * gate;
        zp *= zeta;
    }
    acc += zp * (vals[18] - Ext5::ONE);
    zp *= zeta;
    acc += zp * (vals[19] - (vals[16] + vals[12]));
    acc
}

fn eval_logup_leaf_ref(vals: &[Ext5; 20], alpha_lu: Ext5) -> (Ext5, Ext5) {
    let dq = alpha_lu - vals[16];
    let dt = alpha_lu - vals[17];
    (dt - vals[18] * dq, dq * dt)
}

fn main() {
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    let mut rng = SplitMix64(0xC0DE_CAFE_2026_0600);

    // ------------------------------------------------------------------------
    // Section 1: Goldilocks + Ext5 Arithmetic Parity
    // ------------------------------------------------------------------------
    let mut ext5_cases: Vec<(Ext5, Ext5, Ext5, Val, u64)> = vec![
        (
            Ext5::ONE,
            ext5_from_coeffs([Val::new(GOLDILOCKS_ORDER - 1); 5]),
            ext5_from_base(Val::new(7)),
            Val::new(GOLDILOCKS_ORDER - 1),
            17,
        ),
        (
            ext5_from_coeffs([
                Val::new(GOLDILOCKS_ORDER - 1),
                Val::new(GOLDILOCKS_ORDER - 2),
                Val::new(0xFFFF_FFFF),
                Val::new(1 << 32),
                Val::new(GOLDILOCKS_ORDER - (1 << 32)),
            ]),
            ext5_from_coeffs([
                Val::new(GOLDILOCKS_ORDER - 1),
                Val::new(0xFFFF_FFFF),
                Val::new(GOLDILOCKS_ORDER - 3),
                Val::new(1),
                Val::new(GOLDILOCKS_ORDER - 1),
            ]),
            ext5_from_coeffs([
                Val::new(3),
                Val::new(5),
                Val::new(7),
                Val::new(11),
                Val::new(13),
            ]),
            Val::new(0xFFFF_FFFF),
            0x0123_4567_89AB,
        ),
        (
            ext5_from_coeffs([Val::ZERO, Val::ONE, Val::ZERO, Val::ZERO, Val::ZERO]),
            ext5_from_coeffs([Val::ZERO, Val::ZERO, Val::ZERO, Val::ZERO, Val::ONE]),
            Ext5::ZERO,
            Val::ZERO,
            5,
        ),
    ];
    for _ in 0..64 {
        let a = rng.next_ext5();
        let b = rng.next_ext5();
        let alpha = rng.next_ext5();
        let s = rng.next_val();
        let exp = rng.next_u64() & 0xFFFF_FFFF;
        ext5_cases.push((a, b, alpha, s, exp));
    }
    write_u32(&mut out, ext5_cases.len() as u32);
    for (a, b, alpha, s, exp) in ext5_cases {
        write_ext5(&mut out, a);
        write_ext5(&mut out, b);
        write_ext5(&mut out, alpha);
        write_u64(&mut out, s.as_canonical_u64());
        write_u64(&mut out, exp);

        write_ext5(&mut out, a + b);
        write_ext5(&mut out, a - b);
        write_ext5(&mut out, a * b);
        write_ext5(&mut out, a.square());
        write_ext5(&mut out, a * ext5_from_base(s));
        write_ext5(&mut out, a.exp_u64(exp));
        write_ext5(&mut out, a.inverse());
        write_ext5(&mut out, fold_pair(a, b, alpha));
    }

    for bits in 0..=32usize {
        write_u64(&mut out, two_adic_root(bits).as_canonical_u64());
    }

    // ------------------------------------------------------------------------
    // Section 2: RFC 7693 BLAKE2b-512 Domains, ZK Salts, Nodes & PoW Parity
    // ------------------------------------------------------------------------
    let lens = [0usize, 1, 7, 64, 72, 127, 128, 129, 255, 256, 1280];
    write_u32(&mut out, (WhirDomain::ALL.len() * lens.len()) as u32);
    for (dom_idx, &dom) in WhirDomain::ALL.iter().enumerate() {
        for &len in &lens {
            let msg: Vec<u8> = (0..len)
                .map(|i| ((i * 37 + dom_idx * 19 + len) & 0xFF) as u8)
                .collect();
            let digest = dom.hash_digest64(&msg);
            write_u32(&mut out, dom_idx as u32);
            write_u32(&mut out, len as u32);
            out.write_all(&msg).unwrap();
            write_digest(&mut out, &digest);
        }
    }

    let salt_specs = [
        ([0x11u8; 32], 16usize, 0usize),
        ([0x42u8; 32], 1usize << 22, 123_456usize),
        ([0xA5u8; 32], 1usize << 24, (1usize << 24) - 1),
    ];
    write_u32(&mut out, salt_specs.len() as u32);
    for (seed, num_leaves, leaf_idx) in salt_specs {
        let salt = derive_zk_leaf_salt(&seed, num_leaves, leaf_idx);
        out.write_all(&seed).unwrap();
        write_u64(&mut out, num_leaves as u64);
        write_u64(&mut out, leaf_idx as u64);
        out.write_all(&salt).unwrap();
    }

    let left: Digest64 = core::array::from_fn(|_| rng.next_u64());
    let right: Digest64 = core::array::from_fn(|_| rng.next_u64());
    let node = hash_node(&left, &right);
    write_digest(&mut out, &left);
    write_digest(&mut out, &right);
    write_digest(&mut out, &node);

    let mut ch = WhirChallenger::new(b"cuda-kat-pow-seed");
    let (pow_state, _) = ch.state_after_flush();
    let pow_bits = 10usize;
    let pow_nonce = ch.grind_pow(pow_bits).as_canonical_u64();
    out.write_all(&pow_state).unwrap();
    write_u32(&mut out, pow_bits as u32);
    write_u64(&mut out, pow_nonce);

    // ------------------------------------------------------------------------
    // Section 3: Coset NTT + Merkle Trees (all NTT stage shapes + Base/Ext5 + ZK)
    // ------------------------------------------------------------------------
    // `(log_n, log_inv_rate, num_cols, k, cut, is_ext5, is_zk)`
    let ntt_specs: [(usize, usize, usize, usize, usize, bool, bool); 6] = [
        (8, 3, 4, 2, 0, false, false),
        (10, 3, 20, 3, 4, false, false),
        (11, 3, 5, 3, 4, true, true),
        (12, 2, 25, 3, 4, false, true),
        (13, 2, 3, 3, 0, false, false),
        (8, 0, 2, 2, 0, false, false),
    ];
    write_u32(&mut out, ntt_specs.len() as u32);
    for (idx, &(log_n, log_inv_rate, num_cols, k, cut, is_ext5, is_zk)) in
        ntt_specs.iter().enumerate()
    {
        let n = 1usize << log_n;
        let salt_seed = [(idx as u8).wrapping_mul(29).wrapping_add(7); 32];
        let salt_opt = is_zk.then_some(salt_seed);

        let (in_cm, lde_rm, tree) = if is_ext5 {
            assert_eq!(num_cols, 5);
            let poly: Vec<Ext5> = (0..n).map(|_| rng.next_ext5()).collect();
            let mut cm = vec![0u64; 5 * n];
            for (i, &x) in poly.iter().enumerate() {
                let cs = ext5_to_coeffs(x);
                for b in 0..5 {
                    cm[b * n + i] = cs[b].as_canonical_u64();
                }
            }
            let lde = encode_ext5_poly(&poly, log_n, log_inv_rate);
            let num_leaves = 1usize << (log_n + log_inv_rate - k);
            let tree = MerkleTree::build_with_cut(num_leaves, cut, salt_opt, |li, buf| {
                write_ext5_leaf_payload(&lde, li, k, buf);
            });
            (cm, lde, tree)
        } else {
            let cols: Vec<Vec<Val>> = (0..num_cols)
                .map(|_| (0..n).map(|_| rng.next_val()).collect())
                .collect();
            let mut cm = Vec::with_capacity(num_cols * n);
            for col in &cols {
                for &v in col {
                    cm.push(v.as_canonical_u64());
                }
            }
            let lde = encode_base_columns(&cols, log_n, log_inv_rate);
            let num_leaves = 1usize << (log_n + log_inv_rate - k);
            let tree = MerkleTree::build_with_cut(num_leaves, cut, salt_opt, |li, buf| {
                write_base_leaf_payload(&lde, li, k, buf);
            });
            (cm, lde, tree)
        };

        write_u32(&mut out, log_n as u32);
        write_u32(&mut out, log_inv_rate as u32);
        write_u32(&mut out, num_cols as u32);
        write_u32(&mut out, k as u32);
        write_u32(&mut out, cut as u32);
        write_u32(&mut out, u32::from(is_ext5));
        write_u32(&mut out, u32::from(is_zk));
        out.write_all(&salt_seed).unwrap();
        for &w in &in_cm {
            write_u64(&mut out, w);
        }
        for &v in &lde_rm.values {
            write_u64(&mut out, v.as_canonical_u64());
        }
        write_digest(&mut out, &tree.root());
    }

    // ------------------------------------------------------------------------
    // Section 4: Fp^5 Sumcheck Degree-2 + LSB Fold + Hop-4 AIR/GKR Evaluators
    // ------------------------------------------------------------------------
    {
        let len = 256usize;
        let f: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let w: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let claim: Ext5 = f
            .iter()
            .zip(w.iter())
            .map(|(&fi, &wi)| fi * wi)
            .fold(Ext5::ZERO, |a, b| a + b);
        let alpha = rng.next_ext5();
        let (c0, c1, c2) = degree2_round_coeffs(&f, &w, claim);
        let f_fold = fold_lsb_once(&f, alpha);

        write_u32(&mut out, len as u32);
        for &x in &f {
            write_ext5(&mut out, x);
        }
        for &x in &w {
            write_ext5(&mut out, x);
        }
        write_ext5(&mut out, claim);
        write_ext5(&mut out, alpha);
        write_ext5(&mut out, c0);
        write_ext5(&mut out, c1);
        write_ext5(&mut out, c2);
        for &x in &f_fold {
            write_ext5(&mut out, x);
        }
    }

    {
        let pairs = 64usize;
        let len = 2 * pairs;
        let eq_tau: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let eq_rlu: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let cols: Vec<Vec<Ext5>> = (0..20)
            .map(|_| (0..len).map(|_| rng.next_ext5()).collect())
            .collect();
        let zeta = rng.next_ext5();
        let alpha_lu = rng.next_ext5();
        let lam_num = rng.next_ext5();
        let lam_den = rng.next_ext5();
        let lu_scale = rng.next_ext5();

        let mut air_evals = [Ext5::ZERO; 4];
        for p in 0..pairs {
            let e0 = eq_tau[2 * p];
            let de = eq_tau[2 * p + 1] - e0;
            let l0 = eq_rlu[2 * p];
            let dl = eq_rlu[2 * p + 1] - l0;
            let mut c0 = [Ext5::ZERO; 20];
            let mut dc = [Ext5::ZERO; 20];
            for c in 0..20 {
                c0[c] = cols[c][2 * p];
                dc[c] = cols[c][2 * p + 1] - c0[c];
            }
            for (t, dst) in air_evals.iter_mut().enumerate() {
                let tf = ext5_from_base(Val::from_u64(t as u64));
                let et = e0 + de * tf;
                let lt = l0 + dl * tf;
                let mut ct = [Ext5::ZERO; 20];
                for c in 0..20 {
                    ct[c] = c0[c] + dc[c] * tf;
                }
                let air_v = eval_hop4_constraints_ref(&ct, zeta);
                let (ln, ld) = eval_logup_leaf_ref(&ct, alpha_lu);
                *dst += et * air_v + lu_scale * lt * (lam_num * ln + lam_den * ld);
            }
        }

        write_u32(&mut out, pairs as u32);
        for &x in &eq_tau {
            write_ext5(&mut out, x);
        }
        for &x in &eq_rlu {
            write_ext5(&mut out, x);
        }
        for col in &cols {
            for &x in col {
                write_ext5(&mut out, x);
            }
        }
        write_ext5(&mut out, zeta);
        write_ext5(&mut out, alpha_lu);
        write_ext5(&mut out, lam_num);
        write_ext5(&mut out, lam_den);
        write_ext5(&mut out, lu_scale);
        for &x in &air_evals {
            write_ext5(&mut out, x);
        }

        let eq_l: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let e_num: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let o_num: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let e_den: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let o_den: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let lam_l = rng.next_ext5();
        let mut gkr_evals = [Ext5::ZERO; 4];
        for p in 0..pairs {
            let eq0 = eq_l[2 * p];
            let deq = eq_l[2 * p + 1] - eq0;
            let en0 = e_num[2 * p];
            let den_e = e_num[2 * p + 1] - en0;
            let on0 = o_num[2 * p];
            let don = o_num[2 * p + 1] - on0;
            let ed0 = e_den[2 * p];
            let ded = e_den[2 * p + 1] - ed0;
            let od0 = o_den[2 * p];
            let dod = o_den[2 * p + 1] - od0;
            for (t, dst) in gkr_evals.iter_mut().enumerate() {
                let tf = ext5_from_base(Val::from_u64(t as u64));
                let eqt = eq0 + deq * tf;
                let ent = en0 + den_e * tf;
                let ont = on0 + don * tf;
                let edt = ed0 + ded * tf;
                let odt = od0 + dod * tf;
                *dst += eqt * ((ent * odt + ont * edt) + lam_l * (edt * odt));
            }
        }
        for v in [&eq_l, &e_num, &o_num, &e_den, &o_den] {
            for &x in v {
                write_ext5(&mut out, x);
            }
        }
        write_ext5(&mut out, lam_l);
        for &x in &gkr_evals {
            write_ext5(&mut out, x);
        }
    }

    // ------------------------------------------------------------------------
    // Section 5: Option D2 `4`-Ary GKR + `Blake2b512Chip` Routing + `Ext5ArithChip` FMA
    // ------------------------------------------------------------------------
    {
        let pairs = 32usize;
        let len = 2 * pairs;
        let eq_l: Vec<Ext5> = (0..len).map(|_| rng.next_ext5()).collect();
        let cn: [Vec<Ext5>; 4] =
            core::array::from_fn(|_| (0..len).map(|_| rng.next_ext5()).collect());
        let cd: [Vec<Ext5>; 4] =
            core::array::from_fn(|_| (0..len).map(|_| rng.next_ext5()).collect());
        let lam = rng.next_ext5();
        let mut gkr4_evals = [Ext5::ZERO; 6];
        for p in 0..pairs {
            let eq0 = eq_l[2 * p];
            let deq = eq_l[2 * p + 1] - eq0;
            let n0: [Ext5; 4] = core::array::from_fn(|c| cn[c][2 * p]);
            let dn: [Ext5; 4] = core::array::from_fn(|c| cn[c][2 * p + 1] - n0[c]);
            let d0: [Ext5; 4] = core::array::from_fn(|c| cd[c][2 * p]);
            let dd: [Ext5; 4] = core::array::from_fn(|c| cd[c][2 * p + 1] - d0[c]);
            for (t, dst) in gkr4_evals.iter_mut().enumerate() {
                let tf = ext5_from_base(Val::from_u64(t as u64));
                let eqt = eq0 + deq * tf;
                let nt: [Ext5; 4] = core::array::from_fn(|c| n0[c] + dn[c] * tf);
                let dt: [Ext5; 4] = core::array::from_fn(|c| d0[c] + dd[c] * tf);
                let d01 = dt[0] * dt[1];
                let d23 = dt[2] * dt[3];
                let num = (nt[0] * dt[1] + nt[1] * dt[0]) * d23
                    + (nt[2] * dt[3] + nt[3] * dt[2]) * d01;
                *dst += eqt * (num + lam * (d01 * d23));
            }
        }
        write_u32(&mut out, pairs as u32);
        for &x in &eq_l {
            write_ext5(&mut out, x);
        }
        for col in &cn {
            for &x in col {
                write_ext5(&mut out, x);
            }
        }
        for col in &cd {
            for &x in col {
                write_ext5(&mut out, x);
            }
        }
        write_ext5(&mut out, lam);
        for &x in &gkr4_evals {
            write_ext5(&mut out, x);
        }

        // Predecessor routing KAT (`g = 4..68`).
        write_u32(&mut out, 64u32);
        for g in 4..68usize {
            let (pa, pb, pc, pd) = blake2b_pred_macro_rows(g).unwrap();
            write_u64(&mut out, g as u64);
            write_u64(&mut out, pa as u64);
            write_u64(&mut out, pb as u64);
            write_u64(&mut out, pc as u64);
            write_u64(&mut out, pd as u64);
        }

        // `Ext5ArithChip` FMA residual KAT.
        let a: [Ext5; 5] = core::array::from_fn(|_| rng.next_ext5());
        let b: [Ext5; 5] = core::array::from_fn(|_| rng.next_ext5());
        let d: [Ext5; 5] = core::array::from_fn(|_| rng.next_ext5());
        let o: [Ext5; 5] = core::array::from_fn(|_| rng.next_ext5());
        let three = ext5_from_base(Val::from_u64(3));
        let exp_res = [
            o[0] - (d[0] + a[0] * b[0] + three * (a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1])),
            o[1] - (d[1] + a[0] * b[1] + a[1] * b[0] + three * (a[2] * b[4] + a[3] * b[3] + a[4] * b[2])),
            o[2] - (d[2] + a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + three * (a[3] * b[4] + a[4] * b[3])),
            o[3] - (d[3] + a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0] + three * a[4] * b[4]),
            o[4] - (d[4] + a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0]),
        ];
        for arr in [&a, &b, &d, &o, &exp_res] {
            for &x in arr {
                write_ext5(&mut out, x);
            }
        }
    }

    out.flush().unwrap();
}
