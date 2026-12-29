//! Transparent Protocol `v7-whir-128` prover & verifier over `GoldilocksExt5`
//! and `BLAKE2b-512` (`cap_height = 0`, odd-char multilinear folding,
//! `k = 3` 8-ary leaf packing, `domain_shrink = 1`, `fln = 8`, `ood_samples = 2`,
//! `qpow = 28`, `CutTree` prover optimization).
//!
//! Both single-target (`num_cols = 1`) and multi-column (`num_cols >= 1`)
//! proofs use the unified `Cryptix.CertiWHIR.verifyTransparentMulti` /
//! `verifyTransparent` wire format and single-`TxInit` `WhirChallenger::new`
//! transcript schedule (`P1-1.1` bit-for-bit Rust↔Lean parity).

use std::collections::BTreeMap;

use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, TwoAdicField};
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_util::reverse_bits_len;
use rayon::prelude::*;

use crate::WhirBackend;
use crate::field_ext5::{
    DIGEST64_BYTES, Digest64, EXT5_BYTES, Ext5, GOLDILOCKS_GENERATOR, VAL_BYTES, Val,
    bytes_to_digest64, ext5_from_base, ext5_from_le_bytes, horner_eval, two_adic_root,
    val_from_le_bytes, val_to_le_bytes,
};
use crate::merkle::{MerkleTree, derive_zk_leaf_salt, hash_node, verify_pruned_opening};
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

    /// Option D2 Option A (`#1295`) `Hop 4` `v7-J` ZOOK MSB ZK 128-bit PQ preset (`F9 05`, `~525.9 KiB < 560,000 B`):
    /// `m = 23` (`m_ext = 24`, `2,093,056` macro-rows), `C = 20, b0 = 8, k = 3, s = 1, fln = 8, ood = 2, qpow = 32`,
    /// `numRounds = 5`, `d0 = 32` (`640 GiB` panel-streamed LDE).
    /// Kernel-certified queries `[65, 49, 41, 35, 32]` (`Cryptix.CertiWHIR.hop4V7JM23ZkParams`, reuses `hop3V7J1ShB8Cert`).
    pub fn hop4_v7_j_zk(query_pow_bits: usize) -> Self {
        Self {
            log_n: 23,
            num_cols: 20,
            initial_log_inv_rate: 8,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![65, 49, 41, 35, 32],
        }
    }

    /// Option D2 Option A (`#1295`) `Hop 4` `CDHZ25` ZOOK MSB ZK 128-bit PQ preset (`F9 05`, `~527.5 KiB < 560,000 B` at `qpow = 34`):
    /// `m = 23` (`m_ext = 24`, `2,093,056` macro-rows), `C = 20, b0 = 8, k = 3, s = 1, fln = 8, ood = 2, qpow = 34`,
    /// `numRounds = 5`, `d0 = 32` (`640 GiB` panel-streamed LDE).
    /// Synced with `Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams`.
    pub fn hop4_cdhz25_zk(query_pow_bits: usize) -> Self {
        let queries = if query_pow_bits >= 34 {
            vec![65, 49, 41, 36, 32]
        } else {
            vec![66, 50, 42, 36, 33]
        };
        Self {
            log_n: 23,
            num_cols: 20,
            initial_log_inv_rate: 8,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries,
        }
    }

    /// Option D2 Option A (`#1295`) `Hop 4` `v7-J` transparent 128-bit PQ preset (`F9 04`, `~449.2 KiB < 512,000 B`):
    /// `m = 23` (`2,093,056` macro-rows), `C = 20, b0 = 9, k = 3, s = 1, fln = 8, ood = 2, qpow = 28`,
    /// `numRounds = 5`, `d0 = 32` (`640 GiB` panel-streamed LDE).
    /// Kernel-certified queries `[58, 46, 39, 34, 31]` (`Cryptix.CertiWHIR.hop4V7JM23TransParams`).
    pub fn hop4_v7_j_transparent(query_pow_bits: usize) -> Self {
        Self {
            log_n: 23,
            num_cols: 20,
            initial_log_inv_rate: 9,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![58, 46, 39, 34, 31],
        }
    }

    /// Option D2 Option A (`#1295`) `Hop 4` `CDHZ25` transparent 128-bit PQ preset (`F9 04`, `~460.3 KiB < 512,000 B`):
    /// `m = 23` (`2,093,056` macro-rows), `C = 20, b0 = 9, k = 3, s = 1, fln = 8, ood = 2, qpow = 28`,
    /// `numRounds = 5`, `d0 = 32` (`640 GiB` panel-streamed LDE).
    /// Kernel-certified queries `[60, 47, 40, 35, 32]` (`Cryptix.CertiWHIR.hop4Cdhz25M23TransParams`).
    pub fn hop4_cdhz25_transparent(query_pow_bits: usize) -> Self {
        Self {
            log_n: 23,
            num_cols: 20,
            initial_log_inv_rate: 9,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![60, 47, 40, 35, 32],
        }
    }

    /// Option D2 `Hop 3` `v7-J` transparent `S = 1` fast-path preset (`F9 04`, `b0 = 5`):
    /// `m = 24, C = 20, b0 = 5, k = 3, s = 1, fln = 9, ood = 2, qpow = 28`,
    /// `numRounds = 5`, `d0 = 29` (`336M` cells, `80 GiB` LDE).
    /// Kernel-certified queries `[100, 69, 54, 44, 37]` (`~7,601` BLAKE2b comps).
    pub fn hop3_v7_j_1sh(query_pow_bits: usize) -> Self {
        Self {
            log_n: 24,
            num_cols: 20,
            initial_log_inv_rate: 5,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 9,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![100, 69, 54, 44, 37],
        }
    }

    /// Option D2 Path I `Hop 3` `v7-J` `S = 1` `b0 = 8` / `Hop 4a` `v7-J` `m = 24` transparent
    /// preset (`F9 04`, `482.92 KiB < 512,000 B`, `m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9,
    /// ood = 2, qpow = 32, R = 5, d0 = 32`).
    /// Kernel-certified queries `[65, 49, 41, 35, 32]` (`Cryptix.CertiWHIR.hop3V7J1ShB8Params` /
    /// `hop4V7JM24TransParams`, `#1276`).
    pub fn hop3_v7_j_1sh_b8(query_pow_bits: usize) -> Self {
        Self {
            log_n: 24,
            num_cols: 20,
            initial_log_inv_rate: 8,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 9,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![65, 49, 41, 35, 32],
        }
    }

    /// Option D2 Path I `Hop 4a` `v7-J` transparent `m = 24` bridge preset (`F9 04`, `482.92 KiB < 512,000 B`).
    /// Identical ladder to [`Self::hop3_v7_j_1sh_b8`] (`Cryptix.CertiWHIR.hop4V7JM24TransParams`).
    pub fn hop4_v7_j_m24_transparent(query_pow_bits: usize) -> Self {
        Self::hop3_v7_j_1sh_b8(query_pow_bits)
    }

    /// Option D2 Path I `Hop 4a` `CDHZ25` transparent `m = 24` bridge preset (`F9 04`, `491.48 KiB < 512,000 B`,
    /// `m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, ood = 2, qpow = 32, R = 5, d0 = 32`).
    /// Kernel-certified queries `[66, 50, 42, 36, 33]` (`Cryptix.CertiWHIR.hop4Cdhz25M24TransParams`, `#1276`).
    pub fn hop4_cdhz25_m24_transparent(query_pow_bits: usize) -> Self {
        Self {
            log_n: 24,
            num_cols: 20,
            initial_log_inv_rate: 8,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 9,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![66, 50, 42, 36, 33],
        }
    }

    /// Option D2 `Hop 3` `v7-J` transparent `S <= 5` preset (`F9 04`, covers `Init-32` & `Mathlib-128`):
    /// `m = 26, C = 20, b0 = 5, k = 3, s = 1, fln = 8, ood = 2, qpow = 28`,
    /// `numRounds = 6`, `d0 = 31` (`1.34B` cells, `320 GiB` panel-streamed LDE).
    /// Kernel-certified queries `[101, 69, 54, 44, 38, 33]` (`~8,874` BLAKE2b comps).
    pub fn hop3_v7_j_5sh(query_pow_bits: usize) -> Self {
        Self {
            log_n: 26,
            num_cols: 20,
            initial_log_inv_rate: 5,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![101, 69, 54, 44, 38, 33],
        }
    }

    /// Option D2 `Hop 3` `v7-J` transparent `S <= 8` preset (`F9 04`, `b0 = 5, d0 = 32`):
    /// `m = 27, C = 20, b0 = 5, k = 3, s = 1, fln = 9, ood = 2, qpow = 28`,
    /// `numRounds = 6`, `d0 = 32` (`2.68B` cells, `640 GiB` panel-streamed LDE).
    /// Kernel-certified queries `[103, 70, 54, 45, 38, 34]` (`~9,421` BLAKE2b comps).
    pub fn hop3_v7_j_8sh(query_pow_bits: usize) -> Self {
        Self {
            log_n: 27,
            num_cols: 20,
            initial_log_inv_rate: 5,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 9,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![103, 70, 54, 45, 38, 34],
        }
    }

    /// Option D2 `Hop 3` `v7-J` transparent `S <= 5` `b0 = 4` preset (`F9 04`, `d0 = 30`, `160 GiB` LDE):
    /// `m = 26, C = 20, b0 = 4, k = 3, s = 1, fln = 8, ood = 2`, `numRounds = 6`.
    /// Kernel-certified queries `[126, 81, 60, 48, 40, 35]` (`Cryptix.CertiWHIR.hop3V7J5ShB4Params`).
    pub fn hop3_v7_j_5sh_b4(query_pow_bits: usize) -> Self {
        Self {
            log_n: 26,
            num_cols: 20,
            initial_log_inv_rate: 4,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 8,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![126, 81, 60, 48, 40, 35],
        }
    }

    /// Option D2 `Hop 3` `v7-J` transparent `S <= 8` `b0 = 4` preset (`F9 04`, `d0 = 31`, `320 GiB` LDE):
    /// `m = 27, C = 20, b0 = 4, k = 3, s = 1, fln = 9, ood = 2`, `numRounds = 6`.
    /// Kernel-certified queries `[128, 81, 61, 49, 41, 35]`.
    pub fn hop3_v7_j_8sh_b4(query_pow_bits: usize) -> Self {
        Self {
            log_n: 27,
            num_cols: 20,
            initial_log_inv_rate: 4,
            folding_factor: 3,
            domain_shrink: 1,
            final_log_len: 9,
            ood_samples: 2,
            query_pow_bits,
            queries: vec![128, 81, 61, 49, 41, 35],
        }
    }

    /// Canonical little-endian seed header bytes matching `Cryptix.CertiWHIR.WhirParams.encodeSeedHeader`.
    pub fn encode_seed_header(&self, header4: [u8; 4], zk_salt_bytes: usize) -> Vec<u8> {
        let scalars = self.init_seed_scalars(zk_salt_bytes);
        let mut out = Vec::with_capacity(4 + (scalars.len() + self.queries.len()) * 8);
        out.extend_from_slice(&header4);
        for s in scalars {
            out.extend_from_slice(&s.to_le_bytes());
        }
        for &q in &self.queries {
            out.extend_from_slice(&(q as u64).to_le_bytes());
        }
        out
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
        if self.queries.contains(&0) {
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
        for (u, dst) in combined.iter_mut().enumerate().take(lane_len) {
            let off = (c * lane_len + u) * VAL_BYTES;
            let bytes: [u8; 8] = payload[off..off + 8].try_into().unwrap();
            let v = val_from_le_bytes(&bytes)?;
            *dst += gamma_pow * ext5_from_base(v);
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

/// Configuration for column-panel + sub-coset streamed Round-0 LDE + `CutTree`
/// commitment (`whir-d2-interface-spec.md`, keeping peak RAM/VRAM bounded while
/// producing **100% bit-identical** Merkle roots and pruned openings to monolithic LDE).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct PanelStreamConfig {
    /// Number of columns evaluated per NTT panel (typically `2..=5`, e.g. `4` for `C = 20`,
    /// `5` for `C + 5 = 25`). Clamped to `1..=num_cols`.
    pub panel_cols: usize,
    /// Maximum working bytes allocated for a single `(panel_cols × chunk_q × N)` LDE panel.
    pub max_panel_bytes: usize,
    /// Threshold (in bytes) above which automatic Round-0 commit switches from monolithic
    /// resident LDE to panel-streamed mode with on-the-fly query leaf recomputation.
    pub resident_threshold_bytes: usize,
}

impl Default for PanelStreamConfig {
    fn default() -> Self {
        Self {
            panel_cols: 4,
            // Default host panel cap: 8 GiB per panel (fits <= 16 GiB total RAM alongside CutTree).
            max_panel_bytes: 8usize << 30,
            // Keep LDE resident only when <= 2 GiB on CPU; stream larger LDEs (80–640 GiB!).
            resident_threshold_bytes: 2usize << 30,
        }
    }
}

impl PanelStreamConfig {
    /// Constructs a custom panel-streaming config (useful for testing streaming parity on small domains).
    pub const fn new(panel_cols: usize, max_panel_bytes: usize, resident_threshold_bytes: usize) -> Self {
        Self {
            panel_cols,
            max_panel_bytes,
            resident_threshold_bytes,
        }
    }

    /// Forces panel-streamed mode regardless of domain size (for parity testing and bounded RAM).
    pub const fn force_streamed(panel_cols: usize, max_panel_bytes: usize) -> Self {
        Self {
            panel_cols,
            max_panel_bytes,
            resident_threshold_bytes: 0,
        }
    }
}

/// Evaluates `panel_cols` base-field columns on a single bit-reversed blowup sub-coset
/// `q ∈ 0..2^log_inv_rate`, producing row-major `[N][panel_cols]` bit-identical to rows
/// `q*N .. (q+1)*N` of [`encode_base_columns`].
pub fn encode_base_subcoset_panel(
    panel_cols: &[Vec<Val>],
    log_n: usize,
    log_inv_rate: usize,
    subcoset_q: usize,
) -> RowMajorMatrix<Val> {
    let n = 1usize << log_n;
    let width = panel_cols.len();
    assert!(width > 0);
    let log_domain = log_n + log_inv_rate;
    let omega_d = two_adic_root(log_domain);
    let br_q = if log_inv_rate == 0 {
        0u64
    } else {
        reverse_bits_len(subcoset_q, log_inv_rate) as u64
    };
    let shift_q = Val::new(GOLDILOCKS_GENERATOR) * omega_d.exp_u64(br_q);

    let mut mat = vec![Val::ZERO; n * width];
    mat.par_chunks_mut(width)
        .enumerate()
        .for_each(|(r, dst)| {
            for (c, col) in panel_cols.iter().enumerate() {
                dst[c] = col[r];
            }
        });
    let dft = Radix2DitParallel::<Val>::default();
    dft.coset_dft_batch(RowMajorMatrix::new(mat, width), shift_q)
        .bit_reverse_rows()
        .to_row_major_matrix()
}

/// Builds a Round-0 `CutTree` (`cut = 4` for `depth >= 6`) over `cols` using bounded-memory
/// column-panel + sub-coset streaming (5–10 panels of `2..=5` columns), producing a
/// [`MerkleTree`] **100% bit-identical** to monolithic [`encode_base_columns`] + [`MerkleTree::build_cut`].
pub fn build_paneled_base_merkle_tree(
    cols: &[Vec<Val>],
    log_n: usize,
    log_inv_rate: usize,
    k: usize,
    use_cut_tree: bool,
    salt_seed: Option<[u8; 32]>,
    cfg: PanelStreamConfig,
) -> MerkleTree {
    let num_cols = cols.len();
    assert!(num_cols > 0);
    let n = 1usize << log_n;
    for col in cols {
        assert_eq!(col.len(), n);
    }
    let log_domain = log_n + log_inv_rate;
    assert!(log_domain >= k && log_n >= k, "panel streaming requires log_n >= k");
    let log_leaves = log_domain - k;
    let num_leaves = 1usize << log_leaves;
    let cut = if use_cut_tree {
        MerkleTree::default_cut_for(num_leaves)
    } else {
        0
    };
    let group_size = 1usize << cut;
    let lane_len = 1usize << k;
    let total_q = 1usize << log_inv_rate;
    let panel_w = cfg.panel_cols.clamp(1, num_cols);

    // Choose power-of-2 sub-cosets per chunk so `chunk_rows >= 2^(k + cut)` and
    // `panel_w * chunk_rows * 8 <= max_panel_bytes`.
    let min_rows = 1usize << (k + cut);
    let mut min_q = 1usize;
    while min_q * n < min_rows && min_q < total_q {
        min_q <<= 1;
    }
    let mut chunk_q = total_q;
    while chunk_q > min_q
        && panel_w
            .saturating_mul(chunk_q)
            .saturating_mul(n)
            .saturating_mul(VAL_BYTES)
            > cfg.max_panel_bytes
    {
        chunk_q >>= 1;
    }

    let leaves_per_q = n >> k;
    let chunk_leaves = chunk_q * leaves_per_q;
    let leaf_dom = if salt_seed.is_some() {
        WhirDomain::ZkLeaf
    } else {
        WhirDomain::Leaf
    };
    let cut_width = num_leaves >> cut;
    let mut cut_nodes = vec![[0u64; 8]; cut_width];

    for q_start in (0..total_q).step_by(chunk_q) {
        let leaf_base = q_start * leaves_per_q;
        let mut states: Vec<blake2b_simd::State> =
            (0..chunk_leaves).map(|_| leaf_dom.state()).collect();

        // Stream across column panels (`panel_w` columns at a time), hashing exact
        // `write_base_leaf_payload` byte order (`col` outer, `lane u = 0..2^k` inner)!
        let mut c_start = 0usize;
        while c_start < num_cols {
            let c_end = (c_start + panel_w).min(num_cols);
            let cur_w = c_end - c_start;
            let panel_slice = &cols[c_start..c_end];

            for q_off in 0..chunk_q {
                let sub_lde = encode_base_subcoset_panel(
                    panel_slice,
                    log_n,
                    log_inv_rate,
                    q_start + q_off,
                );
                let local_leaf_off = q_off * leaves_per_q;
                states[local_leaf_off..local_leaf_off + leaves_per_q]
                    .par_iter_mut()
                    .enumerate()
                    .for_each(|(l, st)| {
                        let base_row = l * lane_len;
                        let mut buf = Vec::with_capacity(cur_w * lane_len * VAL_BYTES);
                        for c in 0..cur_w {
                            for u in 0..lane_len {
                                let v = sub_lde.values[(base_row + u) * cur_w + c];
                                buf.extend_from_slice(&val_to_le_bytes(v));
                            }
                        }
                        st.update(&buf);
                    });
            }
            c_start = c_end;
        }

        // Finalize leaves (appending 64 B salt in ZK mode) & climb `cut` levels locally.
        let chunk_groups = chunk_leaves >> cut;
        let dst_group_base = leaf_base >> cut;
        cut_nodes[dst_group_base..dst_group_base + chunk_groups]
            .par_iter_mut()
            .enumerate()
            .for_each(|(g, dst)| {
                let mut scratch = vec![[0u64; 8]; group_size];
                let local_base = g << cut;
                for (i, slot) in scratch.iter_mut().enumerate().take(group_size) {
                    let local_idx = local_base + i;
                    let global_idx = leaf_base + local_idx;
                    let mut st = states[local_idx].clone();
                    if let Some(seed) = &salt_seed {
                        let salt = derive_zk_leaf_salt(seed, num_leaves, global_idx);
                        st.update(&salt);
                    }
                    let h = st.finalize();
                    let mut out = [0u8; DIGEST64_BYTES];
                    out.copy_from_slice(h.as_bytes());
                    *slot = bytes_to_digest64(&out);
                }
                let mut m = group_size;
                while m > 1 {
                    for i in 0..(m / 2) {
                        scratch[i] = hash_node(&scratch[2 * i], &scratch[2 * i + 1]);
                    }
                    m /= 2;
                }
                *dst = scratch[0];
            });
    }

    MerkleTree::from_cut_level_nodes(num_leaves, cut, cut_nodes, salt_seed)
}

/// Recomputes exact Round-0 leaf payload bytes for `touched_leaves` directly from
/// polynomial coefficients `cols` using panel-streamed sub-coset NTTs (touching ONLY
/// the sub-cosets referenced by `touched_leaves`, matching [`write_base_leaf_payload`]
/// bit-for-bit!).
pub fn recompute_base_leaves_from_coeffs(
    cols: &[Vec<Val>],
    log_n: usize,
    log_inv_rate: usize,
    k: usize,
    touched_leaves: &[usize],
    panel_cols: usize,
) -> BTreeMap<usize, Vec<u8>> {
    let num_cols = cols.len();
    let n = 1usize << log_n;
    let lane_len = 1usize << k;
    let leaves_per_q = n >> k;
    let payload_bytes = num_cols * lane_len * VAL_BYTES;
    let panel_w = panel_cols.clamp(1, num_cols);

    // Group touched leaves by sub-coset `q = leaf_idx / leaves_per_q`.
    let mut by_q: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &leaf_idx in touched_leaves {
        by_q.entry(leaf_idx / leaves_per_q).or_default().push(leaf_idx);
    }

    let mut leaf_map: BTreeMap<usize, Vec<u8>> = touched_leaves
        .iter()
        .map(|&idx| (idx, Vec::with_capacity(payload_bytes)))
        .collect();

    for (q, q_leaves) in by_q {
        let mut c_start = 0usize;
        while c_start < num_cols {
            let c_end = (c_start + panel_w).min(num_cols);
            let cur_w = c_end - c_start;
            let sub_lde =
                encode_base_subcoset_panel(&cols[c_start..c_end], log_n, log_inv_rate, q);
            for &leaf_idx in &q_leaves {
                let local_leaf = leaf_idx - q * leaves_per_q;
                let base_row = local_leaf * lane_len;
                let buf = leaf_map.get_mut(&leaf_idx).unwrap();
                for c in 0..cur_w {
                    for u in 0..lane_len {
                        let v = sub_lde.values[(base_row + u) * cur_w + c];
                        buf.extend_from_slice(&val_to_le_bytes(v));
                    }
                }
            }
            c_start = c_end;
        }
    }

    leaf_map
}

/// Pre-committed transparent Round-0 witness state (reused by `hop4_air` so
/// `root_0` is committed BEFORE sampling AIR/LogUp challenges!).
///
/// When `lde0` is `Some(mat)`, query openings slice directly from `mat`; when
/// `lde0` is `None` (panel-streamed mode for `80–640 GiB` LDEs), touched leaves
/// are recomputed on the fly from `cols` via [`recompute_base_leaves_from_coeffs`].
pub struct CommittedBaseOracle {
    pub lde0: Option<RowMajorMatrix<Val>>,
    pub tree0: MerkleTree,
    pub root0: Digest64,
    pub panel_cols: usize,
}

/// Commits `cols` into Round-0 RS LDE + binary `BLAKE2b-512` Merkle tree using
/// automatic panel-streaming when the full LDE exceeds [`PanelStreamConfig::default`]'s
/// resident threshold.
pub fn commit_base_oracle(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
) -> CommittedBaseOracle {
    commit_base_oracle_paneled(params, cols, use_cut_tree, PanelStreamConfig::default())
}

/// Commits `cols` into Round-0 RS LDE + binary `BLAKE2b-512` `CutTree` with an explicit
/// [`PanelStreamConfig`]. Produces **100% bit-identical** `root0` and proofs regardless
/// of whether resident or panel-streamed mode is selected.
pub fn commit_base_oracle_paneled(
    params: &WhirParams,
    cols: &[Vec<Val>],
    use_cut_tree: bool,
    cfg: PanelStreamConfig,
) -> CommittedBaseOracle {
    params.validate().expect("valid WhirParams");
    assert_eq!(cols.len(), params.num_cols);
    let k = params.folding_factor;
    let domain_len = 1usize << params.log_domain_at_round(0);
    let lde_bytes = params
        .num_cols
        .saturating_mul(domain_len)
        .saturating_mul(VAL_BYTES);
    let can_stream = params.log_n >= k;

    if can_stream && lde_bytes > cfg.resident_threshold_bytes {
        let tree0 = build_paneled_base_merkle_tree(
            cols,
            params.log_n,
            params.initial_log_inv_rate,
            k,
            use_cut_tree,
            None,
            cfg,
        );
        let root0 = tree0.root();
        return CommittedBaseOracle {
            lde0: None,
            tree0,
            root0,
            panel_cols: cfg.panel_cols,
        };
    }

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
    CommittedBaseOracle {
        lde0: Some(lde0),
        tree0,
        root0,
        panel_cols: cfg.panel_cols,
    }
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

    let mut cur_base_lde: Option<RowMajorMatrix<Val>> = oracle.lde0;
    let panel_cols0 = oracle.panel_cols;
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

        let mut r0_recomputed: Option<BTreeMap<usize, Vec<u8>>> = None;
        let (opening_bytes, sib_count) = if r == 0 {
            if let Some(lde) = cur_base_lde.as_ref() {
                cur_tree.open_pruned(&queries, |idx, buf| {
                    write_base_leaf_payload(lde, idx, k, buf);
                })
            } else {
                let touched = cur_tree.touched_leaves(&queries);
                let map = recompute_base_leaves_from_coeffs(
                    cols,
                    params.log_n,
                    params.initial_log_inv_rate,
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
                if let Some(lde) = cur_base_lde.as_ref() {
                    let mut buf = Vec::new();
                    write_base_leaf_payload(lde, q, k, &mut buf);
                    decode_and_combine_base_leaf(&buf, params.num_cols, k, gamma).unwrap()
                } else {
                    let buf = &r0_recomputed.as_ref().unwrap()[&q];
                    decode_and_combine_base_leaf(buf, params.num_cols, k, gamma).unwrap()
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
