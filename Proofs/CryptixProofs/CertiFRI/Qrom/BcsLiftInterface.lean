import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CryptixProofs.CertiFRI.P3.DigestCard

/-!
# QROM BCS Lifting Interface and Concrete 128-bit QROM-Q1 Bounds (Tier 1)

This module defines an explicit, axiom-free parametric interface `QromBcsLiftingModel`
for Quantum Random Oracle Model (QROM) BCS lifting bounds of the form

  `forgeProb ≤ C1 * (Q + Nv) ^ 2 * ε_rbr + C2 * (Q + Nv) ^ 3 / |D|`

for a round-by-round sound IOP with per-round error `ε_rbr`, digest space `D`,
`Q` quantum adversary queries, and `Nv` verifier queries.

## Scope & honesty note

* `QromBcsLiftingModel` is a plain Lean structure (NOT a custom axiom). Any theorem
  taking `m : QromBcsLiftingModel D` is conditional on instantiating `m` — either
  from literature QROM BCS lifting theorems (CMS19 / DFMS22) or unconditionally from
  the mechanized Zhandry compressed-oracle proof in `CryptixProofs.CertiFRI.Qrom.CompressedOracle`.
* Standard literature constant profiles:
  * `cms19Conservative : QromConstants := ⟨32, 128⟩` (Chiesa–Manohar–Spooner TCC 2019
    conservative constants);
  * `dfms22Constants : QromConstants := ⟨8, 32⟩` (Don–Fehr–Majenz–Schaffner EUROCRYPT 2022).
* Concrete Protocol `v7` 128-bit QROM-Q1 arithmetic theorems over `Digest64`
  (`Fintype.card Digest64 = 2 ^ 512`) at `ε_rbr ≤ (3 / 4) / 2 ^ 261`:
  * `v7_qrom_q1_bound_cms19`: `≤ ((N : ℝ) / 2 ^ 128) ^ 2` for all `N ≤ 2 ^ 128`;
  * `v7_qrom_q1_sub_one_at_128`: strictly `< 1` (`≤ 3 / 4 + 1 / 2 ^ 121`) at `N = 2 ^ 128`;
  * `v7_qrom_q1_advantage_decay`: `≤ 1 / 2 ^ (2 * s)` for all `s ≤ 128`, `N ≤ 2 ^ (128 - s)`;
  * `qrom_bcs_soundness_of_model`: wrapper applying the bound to any `QromBcsLiftingModel`.
-/

namespace Cryptix.CertiFRI.Qrom

/-- Constant pair `(C1, C2)` for a QROM BCS lifting bound
`C1 * (Q + Nv) ^ 2 * ε_rbr + C2 * (Q + Nv) ^ 3 / |D|`. -/
structure QromConstants where
  /-- Multiplicative constant on the round-by-round soundness term `(Q + Nv) ^ 2 * ε_rbr`. -/
  C1 : ℝ
  /-- Multiplicative constant on the BHT collision term `(Q + Nv) ^ 3 / |D|`. -/
  C2 : ℝ

/-- Conservative constants for Chiesa–Manohar–Spooner (TCC 2019) QROM BCS lifting. -/
def cms19Conservative : QromConstants := ⟨32, 128⟩

/-- Tighter constants for Don–Fehr–Majenz–Schaffner (EUROCRYPT 2022) QROM BCS lifting. -/
def dfms22Constants : QromConstants := ⟨8, 32⟩

/-- Parametric QROM BCS lifting model (Tier 1 interface; a plain structure, NOT an axiom).
Encapsulates the lifting constants `C1, C2 ≥ 0`, query budgets `Q` (quantum adversary)
and `Nv` (verifier), per-round RBR error `ε_rbr`, and the QROM forgery bound over
digest space `D`. -/
structure QromBcsLiftingModel (D : Type*) [Fintype D] where
  /-- Constant on the RBR hitting term `(Q + Nv) ^ 2 * ε_rbr`. -/
  C1 : ℝ
  /-- Constant on the BHT collision term `(Q + Nv) ^ 3 / |D|`. -/
  C2 : ℝ
  /-- Nonnegativity of `C1`. -/
  hC1 : 0 ≤ C1
  /-- Nonnegativity of `C2`. -/
  hC2 : 0 ≤ C2
  /-- Number of quantum queries made by the adversary. -/
  Q : ℕ
  /-- Number of queries made by the verifier. -/
  Nv : ℕ
  /-- Per-round round-by-round soundness error of the underlying IOP. -/
  ε_rbr : ℝ
  /-- Nonnegativity of `ε_rbr`. -/
  hε_nonneg : 0 ≤ ε_rbr
  /-- Adversary's QROM forgery probability. -/
  forgeProb : ℝ
  /-- Nonnegativity of `forgeProb`. -/
  hforge_nonneg : 0 ≤ forgeProb
  /-- QROM BCS lifting inequality. -/
  hbound :
    forgeProb ≤
      C1 * (Q + Nv : ℝ) ^ 2 * ε_rbr +
      C2 * (Q + Nv : ℝ) ^ 3 / (Fintype.card D : ℝ)

/-! ## Concrete Protocol `v7` 128-bit QROM-Q1 arithmetic over `Digest64` -/

/-- Exact evaluation of the CMS19 RBR term at `ε_rbr = (3 / 4) / 2 ^ 261`:
`32 * N ^ 2 * ((3 / 4) / 2 ^ 261) = (3 / 4) * (N / 2 ^ 128) ^ 2`. -/
theorem v7_qrom_rbr_term_eq (N : ℕ) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) = (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
  have h261 : (2 : ℝ) ^ 261 = 32 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [← pow_mul, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add]
  rw [h261, div_pow]
  field_simp

/-- Tight bound on the CMS19 BHT collision term over `Digest64` (`|Digest64| = 2 ^ 512`)
for `N ≤ 2 ^ 128`: `128 * N ^ 3 / |Digest64| ≤ (1 / 2 ^ 121) * (N / 2 ^ 128) ^ 2`. -/
theorem v7_qrom_coll_term_le {N : ℕ} (hN : N ≤ 2 ^ 128) :
    128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      (1 / (2 : ℝ) ^ 121) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
  rw [Cryptix.CertiFRI.P3.card_digest64, Nat.cast_pow, Nat.cast_ofNat]
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ 128 := by exact_mod_cast hN
  have h512 : (2 : ℝ) ^ 512 = 128 * (2 : ℝ) ^ 128 * (2 : ℝ) ^ 121 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [← pow_mul, show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  have hN3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 * (2 : ℝ) ^ 128 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hNr (sq_nonneg _)
  calc 128 * (N : ℝ) ^ 3 / (2 : ℝ) ^ 512
      ≤ 128 * ((N : ℝ) ^ 2 * (2 : ℝ) ^ 128) / (2 : ℝ) ^ 512 := by gcongr
    _ = 128 * ((N : ℝ) ^ 2 * (2 : ℝ) ^ 128) /
          (128 * (2 : ℝ) ^ 128 * (2 : ℝ) ^ 121 * ((2 : ℝ) ^ 128) ^ 2) := by rw [h512]
    _ = (1 / (2 : ℝ) ^ 121) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
        rw [div_pow]
        field_simp

/-- Tight CMS19 QROM-Q1 bound for Protocol `v7` over `Digest64` at `ε_rbr = (3 / 4) / 2 ^ 261`:
for all `N ≤ 2 ^ 128`, the bound is at most `(3 / 4 + 1 / 2 ^ 121) * (N / 2 ^ 128) ^ 2`. -/
theorem v7_qrom_q1_bound_cms19_tight {N : ℕ} (hN : N ≤ 2 ^ 128) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
      128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      (3 / 4 + 1 / (2 : ℝ) ^ 121) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
  calc 32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
        128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)
      ≤ (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 128) ^ 2 +
          (1 / (2 : ℝ) ^ 121) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
        rw [v7_qrom_rbr_term_eq]
        exact add_le_add le_rfl (v7_qrom_coll_term_le hN)
    _ = (3 / 4 + 1 / (2 : ℝ) ^ 121) * ((N : ℝ) / 2 ^ 128) ^ 2 := by ring

/-- **Protocol `v7` 128-bit QROM-Q1 bound (CMS19 conservative constants).**
For any `N ≤ 2 ^ 128`, the CMS19 QROM BCS bound over `Digest64` at
`ε_rbr = (3 / 4) / 2 ^ 261` is at most `(N / 2 ^ 128) ^ 2`. -/
theorem v7_qrom_q1_bound_cms19 {N : ℕ} (hN : N ≤ 2 ^ 128) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
      128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      ((N : ℝ) / 2 ^ 128) ^ 2 := by
  have hcoef : (3 / 4 : ℝ) + 1 / (2 : ℝ) ^ 121 ≤ 1 := by norm_num
  calc 32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
        128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)
      ≤ (3 / 4 + 1 / (2 : ℝ) ^ 121) * ((N : ℝ) / 2 ^ 128) ^ 2 :=
        v7_qrom_q1_bound_cms19_tight hN
    _ ≤ 1 * ((N : ℝ) / 2 ^ 128) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = ((N : ℝ) / 2 ^ 128) ^ 2 := one_mul _

/-- **Protocol `v7` 128-bit QROM-Q1 bound (DFMS22 constants).**
Under the tighter DFMS22 constants `⟨8, 32⟩`, the bound is at most
`(1 / 4) * (N / 2 ^ 128) ^ 2` for all `N ≤ 2 ^ 128`. -/
theorem v7_qrom_q1_bound_dfms22 {N : ℕ} (hN : N ≤ 2 ^ 128) :
    8 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
      32 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      (1 / 4 : ℝ) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
  have hcms := v7_qrom_q1_bound_cms19 hN
  have hscale :
      8 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
        32 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) =
      (1 / 4 : ℝ) * (32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
        128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)) := by
    generalize ((3 / 4 : ℝ) / 2 ^ 261) = e
    ring
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hcms (by norm_num)

/-- At `N = 2 ^ 128`, the CMS19 QROM-Q1 bound equals `3 / 4 + 1 / 2 ^ 121` (in particular
`≤ 3 / 4 + 1 / 2 ^ 121`). -/
theorem v7_qrom_q1_le_at_128 :
    32 * ((2 ^ 128 : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
      128 * ((2 ^ 128 : ℕ) : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      3 / 4 + 1 / (2 : ℝ) ^ 121 := by
  have h := v7_qrom_q1_bound_cms19_tight (N := 2 ^ 128) le_rfl
  have hone : (((2 ^ 128 : ℕ) : ℝ) / 2 ^ 128) ^ 2 = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), one_pow]
  rwa [hone, mul_one] at h

set_option maxRecDepth 4000 in
/-- **Strict sub-unit forgery bound at `N = 2 ^ 128`.**
Even at the full `2 ^ 128` quantum query budget, the CMS19 QROM-Q1 bound is
at most `3 / 4 + 1 / 2 ^ 121 < 1`. -/
theorem v7_qrom_q1_sub_one_at_128 :
    32 * ((2 ^ 128 : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
      128 * ((2 ^ 128 : ℕ) : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) < 1 := by
  have h := v7_qrom_q1_le_at_128
  have hlt : ∀ {k : ℕ}, 2 < k → (3 / 4 : ℝ) + 1 / (2 : ℝ) ^ k < 1 := by
    intro k hk
    have hnat : 4 < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    have h2k : (4 : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hnat
    have h1 : 1 / (2 : ℝ) ^ k < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) h2k
    linarith
  have hk : (2 : ℕ) < 121 := by decide
  generalize (121 : ℕ) = k at hk h
  exact h.trans_lt (hlt hk)

/-- **Quadratic advantage decay below 128 bits.**
For any `s ≤ 128` and query budget `N ≤ 2 ^ (128 - s)`, the CMS19 QROM-Q1 bound
decays at least as `1 / 2 ^ (2 * s)`. -/
theorem v7_qrom_q1_advantage_decay {s N : ℕ} (hs : s ≤ 128) (hN : N ≤ 2 ^ (128 - s)) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) +
      128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : N ≤ 2 ^ 128 :=
    hN.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 128 s))
  have hbase := v7_qrom_q1_bound_cms19 hN128
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ (128 - s) := by exact_mod_cast hN
  have hratio : (N : ℝ) / (2 : ℝ) ^ 128 ≤ 1 / (2 : ℝ) ^ s := by
    have hsplit : (2 : ℝ) ^ 128 = (2 : ℝ) ^ (128 - s) * (2 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [hsplit]
    calc (N : ℝ) / ((2 : ℝ) ^ (128 - s) * (2 : ℝ) ^ s)
        ≤ (2 : ℝ) ^ (128 - s) / ((2 : ℝ) ^ (128 - s) * (2 : ℝ) ^ s) := by gcongr
      _ = 1 / (2 : ℝ) ^ s := by field_simp
  have hsq : ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hratio 2
  have hpow : (1 / (2 : ℝ) ^ s) ^ 2 = 1 / (2 : ℝ) ^ (2 * s) := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]
  exact hbase.trans (hsq.trans_eq hpow)

/-! ## Lifting wrapper over any `QromBcsLiftingModel` -/

/-- **Lifting wrapper (`qrom_bcs_soundness_of_model`).**
Given ANY `QromBcsLiftingModel Digest64` whose lifting constants are bounded by the
conservative CMS19 profile (`C1 ≤ 32`, `C2 ≤ 128`), with per-round RBR soundness error
`ε_rbr ≤ (3 / 4) / 2 ^ 261` and total query budget `Q + Nv ≤ 2 ^ 128`, the adversary's
QROM forgery probability is at most `((Q + Nv : ℝ) / 2 ^ 128) ^ 2`. -/
theorem qrom_bcs_soundness_of_model
    (m : QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    (hε : m.ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 := by
  have hNcast : ((m.Q + m.Nv : ℕ) : ℝ) = (m.Q + m.Nv : ℝ) := Nat.cast_add m.Q m.Nv
  have hcms := v7_qrom_q1_bound_cms19 hN
  rw [hNcast] at hcms
  have hterm1 :
      m.C1 * (m.Q + m.Nv : ℝ) ^ 2 * m.ε_rbr ≤
        32 * (m.Q + m.Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) := by
    have h1 : m.C1 * (m.Q + m.Nv : ℝ) ^ 2 ≤ 32 * (m.Q + m.Nv : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)
    exact mul_le_mul h1 hε m.hε_nonneg (by positivity)
  have hterm2 :
      m.C2 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
        128 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (m.Q + m.Nv : ℝ) := by positivity
    have hnum : m.C2 * (m.Q + m.Nv : ℝ) ^ 3 ≤ 128 * (m.Q + m.Nv : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg hN0 3)
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  exact m.hbound.trans ((add_le_add hterm1 hterm2).trans hcms)

/-- Tighter lifting wrapper: for any `QromBcsLiftingModel Digest64` bounded by CMS19
constants with `ε_rbr ≤ (3 / 4) / 2 ^ 261` and `Q + Nv ≤ 2 ^ 128`, the forgery
probability is strictly `< 1` (in fact `≤ (3 / 4 + 1 / 2 ^ 121) * ((Q + Nv) / 2 ^ 128) ^ 2`). -/
theorem qrom_bcs_sub_one_of_model
    (m : QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    (hε : m.ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb < 1 := by
  have hNcast : ((m.Q + m.Nv : ℕ) : ℝ) = (m.Q + m.Nv : ℝ) := Nat.cast_add m.Q m.Nv
  have htight := v7_qrom_q1_bound_cms19_tight hN
  rw [hNcast] at htight
  have hterm1 :
      m.C1 * (m.Q + m.Nv : ℝ) ^ 2 * m.ε_rbr ≤
        32 * (m.Q + m.Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) := by
    have h1 : m.C1 * (m.Q + m.Nv : ℝ) ^ 2 ≤ 32 * (m.Q + m.Nv : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)
    exact mul_le_mul h1 hε m.hε_nonneg (by positivity)
  have hterm2 :
      m.C2 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
        128 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (m.Q + m.Nv : ℝ) := by positivity
    have hnum : m.C2 * (m.Q + m.Nv : ℝ) ^ 3 ≤ 128 * (m.Q + m.Nv : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg hN0 3)
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  have hratio_le : ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 ≤ 1 := by
    have h1 : (m.Q + m.Nv : ℝ) / 2 ^ 128 ≤ 1 := by
      rw [div_le_one (by positivity), ← hNcast]
      exact_mod_cast hN
    calc ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 := one_pow 2
  calc m.forgeProb
      ≤ (3 / 4 + 1 / (2 : ℝ) ^ 121) * ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 :=
        m.hbound.trans ((add_le_add hterm1 hterm2).trans htight)
    _ ≤ (3 / 4 + 1 / (2 : ℝ) ^ 121) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ < 1 := by norm_num

/-- Lifting wrapper for quadratic advantage decay: if `Q + Nv ≤ 2 ^ (128 - s)` for
`s ≤ 128`, then `m.forgeProb ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_bcs_advantage_decay_of_model
    (m : QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    (hε : m.ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    {s : ℕ} (hs : s ≤ 128) (hN : m.Q + m.Nv ≤ 2 ^ (128 - s)) :
    m.forgeProb ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have hNcast : ((m.Q + m.Nv : ℕ) : ℝ) = (m.Q + m.Nv : ℝ) := Nat.cast_add m.Q m.Nv
  have hdec := v7_qrom_q1_advantage_decay hs hN
  rw [hNcast] at hdec
  have hterm1 :
      m.C1 * (m.Q + m.Nv : ℝ) ^ 2 * m.ε_rbr ≤
        32 * (m.Q + m.Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) := by
    have h1 : m.C1 * (m.Q + m.Nv : ℝ) ^ 2 ≤ 32 * (m.Q + m.Nv : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)
    exact mul_le_mul h1 hε m.hε_nonneg (by positivity)
  have hterm2 :
      m.C2 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
        128 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (m.Q + m.Nv : ℝ) := by positivity
    have hnum : m.C2 * (m.Q + m.Nv : ℝ) ^ 3 ≤ 128 * (m.Q + m.Nv : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg hN0 3)
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  exact m.hbound.trans ((add_le_add hterm1 hterm2).trans hdec)

/-! ## Concrete Protocol `v6` 64-bit QROM-Q1 arithmetic over 32-byte `Digest` (`|Digest| = 2 ^ 256`)

For Release 0.5 (`Goldilocks^3` + 32-byte `BLAKE3-256` + Stage-1 pinning) at `ε_rbr ≤ (3 / 4) / 2 ^ 133`:
* Under conservative CMS19 constants (`C1 = 32, C2 = 128`):
  `32 * N ^ 2 * ((3 / 4) / 2 ^ 133) + 128 * N ^ 3 / 2 ^ 256 ≤ (3 / 4 + 1 / 2 ^ 57) * (N / 2 ^ 64) ^ 2 < 1`
  for all `N ≤ 2 ^ 64`.
* Under Zhandry compressed-oracle constants (`C1 = 16, C2 = 16`):
  even `ε_rbr ≤ (3 / 4) / 2 ^ 132` clears `(3 / 4 + 1 / 2 ^ 60) * (N / 2 ^ 64) ^ 2 < 1`,
  and at `ε_rbr ≤ (3 / 4) / 2 ^ 133` gives `(3 / 8 + 1 / 2 ^ 60) * (N / 2 ^ 64) ^ 2 < 1 / 2`. -/

/-- Exact evaluation of the CMS19 RBR term at `ε_rbr = (3 / 4) / 2 ^ 133`:
`32 * N ^ 2 * ((3 / 4) / 2 ^ 133) = (3 / 4) * (N / 2 ^ 64) ^ 2`. -/
theorem v6_qrom_rbr_term_eq (N : ℕ) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) = (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
  have h133 : (2 : ℝ) ^ 133 = 32 * ((2 : ℝ) ^ 64) ^ 2 := by
    rw [← pow_mul, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add]
  rw [h133, div_pow]
  field_simp

/-- Tight bound on the CMS19 BHT collision term over 32-byte `Digest` (`|Digest| = 2 ^ 256`)
for `N ≤ 2 ^ 64`: `128 * N ^ 3 / |Digest| ≤ (1 / 2 ^ 57) * (N / 2 ^ 64) ^ 2`. -/
theorem v6_qrom_coll_term_le {N : ℕ} (hN : N ≤ 2 ^ 64) :
    128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      (1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
  rw [Cryptix.CertiFRI.P3.card_digest, Nat.cast_pow, Nat.cast_ofNat]
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ 64 := by exact_mod_cast hN
  have h256 : (2 : ℝ) ^ 256 = 128 * (2 : ℝ) ^ 64 * (2 : ℝ) ^ 57 * ((2 : ℝ) ^ 64) ^ 2 := by
    rw [← pow_mul, show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  have hN3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 * (2 : ℝ) ^ 64 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hNr (sq_nonneg _)
  calc 128 * (N : ℝ) ^ 3 / (2 : ℝ) ^ 256
      ≤ 128 * ((N : ℝ) ^ 2 * (2 : ℝ) ^ 64) / (2 : ℝ) ^ 256 := by gcongr
    _ = 128 * ((N : ℝ) ^ 2 * (2 : ℝ) ^ 64) /
          (128 * (2 : ℝ) ^ 64 * (2 : ℝ) ^ 57 * ((2 : ℝ) ^ 64) ^ 2) := by rw [h256]
    _ = (1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
        rw [div_pow]
        field_simp

/-- Tight CMS19 QROM-Q1 bound for Protocol `v6` over 32-byte `Digest` at `ε_rbr = (3 / 4) / 2 ^ 133`:
for all `N ≤ 2 ^ 64`, the bound is at most `(3 / 4 + 1 / 2 ^ 57) * (N / 2 ^ 64) ^ 2`. -/
theorem v6_qrom_q1_bound_cms19_tight {N : ℕ} (hN : N ≤ 2 ^ 64) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
      128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      (3 / 4 + 1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
  calc 32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
        128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)
      ≤ (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 64) ^ 2 +
          (1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
        rw [v6_qrom_rbr_term_eq]
        exact add_le_add le_rfl (v6_qrom_coll_term_le hN)
    _ = (3 / 4 + 1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2 := by ring

/-- **Protocol `v6` 64-bit QROM-Q1 bound (CMS19 conservative constants `C1 = 32, C2 = 128`).**
For any `N ≤ 2 ^ 64`, the CMS19 QROM BCS bound over `Digest` at `ε_rbr = (3 / 4) / 2 ^ 133`
is at most `(N / 2 ^ 64) ^ 2`. -/
theorem v6_qrom_q1_bound_cms19 {N : ℕ} (hN : N ≤ 2 ^ 64) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
      128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      ((N : ℝ) / 2 ^ 64) ^ 2 := by
  have hcoef : (3 / 4 : ℝ) + 1 / (2 : ℝ) ^ 57 ≤ 1 := by norm_num
  calc 32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
        128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)
      ≤ (3 / 4 + 1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2 :=
        v6_qrom_q1_bound_cms19_tight hN
    _ ≤ 1 * ((N : ℝ) / 2 ^ 64) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = ((N : ℝ) / 2 ^ 64) ^ 2 := one_mul _

set_option maxRecDepth 2000 in
/-- **Strict sub-unit forgery bound at `N = 2 ^ 64` (CMS19 conservative constants).** -/
theorem v6_qrom_q1_sub_one_at_64 :
    32 * ((2 ^ 64 : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
      128 * ((2 ^ 64 : ℕ) : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) < 1 := by
  have h := v6_qrom_q1_bound_cms19_tight (N := 2 ^ 64) le_rfl
  have hone : (((2 ^ 64 : ℕ) : ℝ) / 2 ^ 64) ^ 2 = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), one_pow]
  rw [hone, mul_one] at h
  have hlt : ∀ {k : ℕ}, 2 < k → (3 / 4 : ℝ) + 1 / (2 : ℝ) ^ k < 1 := by
    intro k hk
    have hnat : 4 < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    have h2k : (4 : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hnat
    have h1 : 1 / (2 : ℝ) ^ k < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) h2k
    linarith
  have hk : (2 : ℕ) < 57 := by decide
  generalize (57 : ℕ) = k at hk h
  exact h.trans_lt (hlt hk)

/-- **Quadratic advantage decay below 64 bits (CMS19 conservative constants).**
For any `s ≤ 64` and `N ≤ 2 ^ (64 - s)`, the CMS19 QROM-Q1 bound is at most `1 / 2 ^ (2 * s)`. -/
theorem v6_qrom_q1_advantage_decay {s N : ℕ} (hs : s ≤ 64) (hN : N ≤ 2 ^ (64 - s)) :
    32 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
      128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hN64 : N ≤ 2 ^ 64 :=
    hN.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 64 s))
  have hbase := v6_qrom_q1_bound_cms19 hN64
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ (64 - s) := by exact_mod_cast hN
  have hratio : (N : ℝ) / (2 : ℝ) ^ 64 ≤ 1 / (2 : ℝ) ^ s := by
    have hsplit : (2 : ℝ) ^ 64 = (2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [hsplit]
    calc (N : ℝ) / ((2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s)
        ≤ (2 : ℝ) ^ (64 - s) / ((2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s) := by gcongr
      _ = 1 / (2 : ℝ) ^ s := by field_simp
  have hsq : ((N : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hratio 2
  have hpow : (1 / (2 : ℝ) ^ s) ^ 2 = 1 / (2 : ℝ) ^ (2 * s) := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]
  exact hbase.trans (hsq.trans_eq hpow)

/-- **Protocol `v6` 64-bit QROM-Q1 bound under Zhandry compressed-oracle constants (`C1 = 16, C2 = 16`)**:
clears `(3 / 4 + 1 / 2 ^ 60) * (N / 2 ^ 64) ^ 2 ≤ (N / 2 ^ 64) ^ 2` even at `ε_rbr = (3 / 4) / 2 ^ 132`. -/
theorem v6_qrom_q1_bound_compressed_tight {N : ℕ} (hN : N ≤ 2 ^ 64) :
    16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 132) +
      16 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      (3 / 4 + 1 / (2 : ℝ) ^ 60) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
  have h132 : (2 : ℝ) ^ 132 = 16 * ((2 : ℝ) ^ 64) ^ 2 := by
    rw [← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
  have hrbr : 16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 132) = (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
    rw [h132, div_pow]; field_simp
  have hcoll : 16 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      (1 / (2 : ℝ) ^ 60) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
    have hc := v6_qrom_coll_term_le hN
    have hscale : 16 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) =
        (1 / 8 : ℝ) * (128 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)) := by ring
    have hpow : (1 / 8 : ℝ) * ((1 / (2 : ℝ) ^ 57) * ((N : ℝ) / 2 ^ 64) ^ 2) =
        (1 / (2 : ℝ) ^ 60) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
      have : (2 : ℝ) ^ 60 = 8 * (2 : ℝ) ^ 57 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
      rw [this]; field_simp
    rw [hscale, ← hpow]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  calc 16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 132) +
        16 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)
      ≤ (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 64) ^ 2 + (1 / (2 : ℝ) ^ 60) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
        rw [hrbr]; exact add_le_add le_rfl hcoll
    _ = (3 / 4 + 1 / (2 : ℝ) ^ 60) * ((N : ℝ) / 2 ^ 64) ^ 2 := by ring

/-- Under Zhandry compressed-oracle constants (`C1 = 16, C2 = 16`) at `ε_rbr = (3 / 4) / 2 ^ 133`,
the bound is strictly below `(1 / 2) * (N / 2 ^ 64) ^ 2` for all `N ≤ 2 ^ 64`. -/
theorem v6_qrom_q1_bound_compressed {N : ℕ} (hN : N ≤ 2 ^ 64) :
    16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) +
      16 * (N : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
      (3 / 8 + 1 / (2 : ℝ) ^ 60) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
  have h133 : (2 : ℝ) ^ 133 = 2 * (2 : ℝ) ^ 132 := by
    rw [show (133 : ℕ) = 1 + 132 by decide, pow_add, pow_one]
  have htight := v6_qrom_q1_bound_compressed_tight hN
  have hrbr : 16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) =
      (1 / 2 : ℝ) * (16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 132)) := by
    rw [h133]; ring
  have hrbr_eq : 16 * (N : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 132) =
      (3 / 4 : ℝ) * ((N : ℝ) / 2 ^ 64) ^ 2 := by
    have h132 : (2 : ℝ) ^ 132 = 16 * ((2 : ℝ) ^ 64) ^ 2 := by
      rw [← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
    rw [h132, div_pow]; field_simp
  linarith

/-- Lifting wrapper (`qrom_bcs_soundness_v6_of_model`) over 32-byte `Digest`:
given ANY `QromBcsLiftingModel Digest` bounded by conservative CMS19 constants
(`C1 ≤ 32, C2 ≤ 128`) with `ε_rbr ≤ (3 / 4) / 2 ^ 133` and `Q + Nv ≤ 2 ^ 64`,
`m.forgeProb ≤ ((Q + Nv : ℝ) / 2 ^ 64) ^ 2`. -/
theorem qrom_bcs_soundness_v6_of_model
    (m : QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    (hε : m.ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (hN : m.Q + m.Nv ≤ 2 ^ 64) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hNcast : ((m.Q + m.Nv : ℕ) : ℝ) = (m.Q + m.Nv : ℝ) := Nat.cast_add m.Q m.Nv
  have hcms := v6_qrom_q1_bound_cms19 hN
  rw [hNcast] at hcms
  have hterm1 :
      m.C1 * (m.Q + m.Nv : ℝ) ^ 2 * m.ε_rbr ≤
        32 * (m.Q + m.Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) := by
    have h1 : m.C1 * (m.Q + m.Nv : ℝ) ^ 2 ≤ 32 * (m.Q + m.Nv : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)
    exact mul_le_mul h1 hε m.hε_nonneg (by positivity)
  have hterm2 :
      m.C2 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
        128 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (m.Q + m.Nv : ℝ) := by positivity
    have hnum : m.C2 * (m.Q + m.Nv : ℝ) ^ 3 ≤ 128 * (m.Q + m.Nv : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg hN0 3)
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  exact m.hbound.trans ((add_le_add hterm1 hterm2).trans hcms)

/-- Sub-unit corollary over 32-byte `Digest`: `m.forgeProb < 1` for all `Q + Nv ≤ 2 ^ 64`. -/
theorem qrom_bcs_sub_one_v6_of_model
    (m : QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    (hε : m.ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (hN : m.Q + m.Nv ≤ 2 ^ 64) :
    m.forgeProb < 1 := by
  have hNcast : ((m.Q + m.Nv : ℕ) : ℝ) = (m.Q + m.Nv : ℝ) := Nat.cast_add m.Q m.Nv
  have htight := v6_qrom_q1_bound_cms19_tight hN
  rw [hNcast] at htight
  have hterm1 :
      m.C1 * (m.Q + m.Nv : ℝ) ^ 2 * m.ε_rbr ≤
        32 * (m.Q + m.Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) := by
    have h1 : m.C1 * (m.Q + m.Nv : ℝ) ^ 2 ≤ 32 * (m.Q + m.Nv : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)
    exact mul_le_mul h1 hε m.hε_nonneg (by positivity)
  have hterm2 :
      m.C2 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
        128 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (m.Q + m.Nv : ℝ) := by positivity
    have hnum : m.C2 * (m.Q + m.Nv : ℝ) ^ 3 ≤ 128 * (m.Q + m.Nv : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg hN0 3)
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  have hratio_le : ((m.Q + m.Nv : ℝ) / 2 ^ 64) ^ 2 ≤ 1 := by
    have h1 : (m.Q + m.Nv : ℝ) / 2 ^ 64 ≤ 1 := by
      rw [div_le_one (by positivity), ← hNcast]
      exact_mod_cast hN
    calc ((m.Q + m.Nv : ℝ) / 2 ^ 64) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 := one_pow 2
  calc m.forgeProb
      ≤ (3 / 4 + 1 / (2 : ℝ) ^ 57) * ((m.Q + m.Nv : ℝ) / 2 ^ 64) ^ 2 :=
        m.hbound.trans ((add_le_add hterm1 hterm2).trans htight)
    _ ≤ (3 / 4 + 1 / (2 : ℝ) ^ 57) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ < 1 := by norm_num

/-- Quadratic advantage decay over 32-byte `Digest`: for `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`,
`m.forgeProb ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_bcs_advantage_decay_v6_of_model
    (m : QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    (hε : m.ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {s : ℕ} (hs : s ≤ 64) (hN : m.Q + m.Nv ≤ 2 ^ (64 - s)) :
    m.forgeProb ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have hNcast : ((m.Q + m.Nv : ℕ) : ℝ) = (m.Q + m.Nv : ℝ) := Nat.cast_add m.Q m.Nv
  have hdec := v6_qrom_q1_advantage_decay hs hN
  rw [hNcast] at hdec
  have hterm1 :
      m.C1 * (m.Q + m.Nv : ℝ) ^ 2 * m.ε_rbr ≤
        32 * (m.Q + m.Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) := by
    have h1 : m.C1 * (m.Q + m.Nv : ℝ) ^ 2 ≤ 32 * (m.Q + m.Nv : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)
    exact mul_le_mul h1 hε m.hε_nonneg (by positivity)
  have hterm2 :
      m.C2 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) ≤
        128 * (m.Q + m.Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (m.Q + m.Nv : ℝ) := by positivity
    have hnum : m.C2 * (m.Q + m.Nv : ℝ) ^ 3 ≤ 128 * (m.Q + m.Nv : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg hN0 3)
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  exact m.hbound.trans ((add_le_add hterm1 hterm2).trans hdec)

end Cryptix.CertiFRI.Qrom
