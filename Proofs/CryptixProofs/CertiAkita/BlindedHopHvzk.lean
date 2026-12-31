import CryptixProofs.CertiAkita.BlindedHopTarget
import CryptixProofs.CertiAkita.BlindedHopPrivacy

/-!
# Algebraic privacy of the revised M22 profile

First fix the challenges. Then sample fresh, independent, public
uniform challenges in the algebraic experiment. Both are classical
views. Neither distribution includes the Fiat–Shamir oracle, its
auxiliary quantum state, or the weighted high-half mask opening.
The unopened-leaf result is a separate ROM game.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.WhirZk

/-- 123 first-round queries, eight base positions per query and one
additional evaluation. Fewer distinct positions are also allowed. -/
def sampleCap := cert.params.queries.headD 0 * 2 ^ cert.params.foldingFactor + 1

theorem cap : sampleCap = 985 ∧ sampleCap ≤ 2 ^ cert.params.logNumRows := by decide +kernel

theorem antipodal (f : Columns) (c : Fin 20)
    {xs : Fin 492 → GoldilocksField} (inj : Function.Injective xs)
    (nonzero : ∀ i, xs i ≠ 0) (disjoint : ∀ i j, xs i ≠ -xs j) :
    IsUniformPushforward (fun r : Fin (2 ^ 22) → GoldilocksField => fun i : Fin 492 =>
      ((msbBlindPoly (2 ^ 22) (polyOfFin (f c)) r).eval (xs i) +
       (msbBlindPoly (2 ^ 22) (polyOfFin (f c)) r).eval (-xs i)) *
        (2 : GoldilocksField)⁻¹) :=
  msb_antipodal_avg_uniform (polyOfFin (f c)) (by decide : 2 * 492 ≤ 2 ^ 22)
    (by decide) inj nonzero disjoint

abbrev Full := Fin (2 * 2 ^ 22) → Fp5Model
abbrev View (k : ℕ) (R : Type*) :=
  (Fin 20 → Fin k → GoldilocksField) × (Fin k → Fp5Model) × Fp5Model × R
abbrev Downstream (R : Type*) := Fp5Model → Fp5Model → Full → R

variable {k : ℕ} {R : Type*} {point targets : Array GoldilocksExt5} {f : Columns}
  {xs : Fin k → GoldilocksField}

/-- The real and simulated views have different input coin spaces.
Both report witness and mask evaluations, the mask target, and all
specified public functions of the combined polynomial. -/
def real (point : Array GoldilocksExt5) (f : Columns) (xs : Fin k → GoldilocksField)
    (rest : Downstream R) (γ ρ : Fp5Model) : Columns × Full → View k R :=
  realZkAlgebraicView Fp5Model.embedHom f xs (weight point) γ ρ (rest γ ρ)

def sim (point targets : Array GoldilocksExt5) (xs : Fin k → GoldilocksField)
    (rest : Downstream R) (γ ρ : Fp5Model) :
    (Fin 20 → Fin k → GoldilocksField) × Full → View k R :=
  fullZkAlgebraicView Fp5Model.embedHom xs (weight point) (target point targets γ) γ ρ (rest γ ρ)

variable [Fintype R] (h : honest point targets f) (hk : k ≤ sampleCap)
  (inj : Function.Injective xs) (nz : ∀ i, xs i ≠ 0) (rest : Downstream R)

include h hk inj nz in
theorem fixed (γ ρ : Fp5Model) (hρ : ρ ≠ 0) :
    tvDist (real point f xs rest γ ρ) (sim point targets xs rest γ ρ) = 0 := by
  have hu := msb_baseField_and_combinedVirtualPoly_uniform Fp5Model.embedHom f
    (hk.trans cap.2) inj nz γ hρ
  unfold real
  rw [realZkAlgebraicView_eq_comp Fp5Model.embedHom f xs (weight point) (upper_zero point)
    (target point targets γ) γ (honest_batched h γ) hρ (rest γ ρ)]
  exact tvDist_comp_eq_zero_of_eq
    (unifMass_eq_of_isUniformPushforward hu isUniformPushforward_id)
    (sim point targets xs rest γ ρ)

theorem rho_zero_budget : 1 / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 := by
  have hc : (2 : ℕ) ^ 319 ≤ Fintype.card Fp5Model := by
    rw [Fp5Model.card_fp5Model]
    decide +kernel
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hc

include h hk inj nz in
/-- The algebraic experiment additionally reveals both public coins.
Only the single value ρ = 0 is charged. -/
theorem uniform :
    tvDist (tagged fun γ => tagged (real point f xs rest γ))
      (tagged fun γ => tagged (sim point targets xs rest γ)) ≤ 1 / (2 : ℝ) ^ 319 := by
  rw [tagged_tv]
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun γ _ =>
    (tagged_one_exception _ _ 0 (fixed h hk inj nz rest γ)).trans rho_zero_budget))
    (Nat.cast_nonneg _)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) < (Fintype.card Fp5Model : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm, mul_div_cancel_right₀ _ hc.ne']

include h hk inj nz in
/-- A wrapper can use both public coins, the algebraic view and fresh
independent randomness. Its output type may encode failure and metadata. -/
theorem wrapped_uniform {U B : Type*} [Fintype U] [Nonempty U] [Fintype B]
    (wrap : Fp5Model × Fp5Model × View k R → U → B) :
    tvDist (wrapped wrap (tagged fun γ => tagged (real point f xs rest γ)))
      (wrapped wrap (tagged fun γ => tagged (sim point targets xs rest γ))) ≤
        1 / (2 : ℝ) ^ 319 :=
  (data_processing wrap _ _).trans (uniform h hk inj nz rest)

/-- Number of Round-0 leaf commitments after the extra blinding bit
and the first group of three folds. -/
def leaves := 2 ^ cert.params.activeParams.roundLeaves 0

theorem leaf_shape : leaves = 2 ^ 24 ∧ cert.params.zkSaltBytes = 64 := by decide +kernel

/-- A separate classical random-oracle game for the unopened leaves.
This does not by itself combine their distribution with the algebraic
view or give a quantum-oracle hiding theorem. -/
theorem salted {q : ℕ} (hq : q ≤ 2 ^ 128)
    {Row Digest : Type} [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (rows : Fin leaves → Row) (opened : Finset (Fin leaves))
    (D : SaltedMerkleView leaves Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns leaves Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound q) :
    let depth := cert.params.activeParams.roundLeaves 0
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 360 := by
  refine (whir_salted_merkle_hiding_64B _ rows opened D hD).trans ?_
  have bound : (Finset.univ \ opened).card ≤ 2 ^ 24 := by
    refine (Finset.card_le_card (Finset.subset_univ _)).trans ?_
    rw [Finset.card_fin,leaf_shape.1]
  have num : (q : ℝ) * ((Finset.univ \ opened).card : ℝ) ≤ (2 : ℝ) ^ 152 := by
    have h := Nat.mul_le_mul hq bound
    rw [← pow_add] at h
    exact_mod_cast h
  refine (div_le_div_of_nonneg_right num (by positivity : (0:ℝ) ≤ 2 ^ 512)).trans ?_
  rw [show (2:ℝ)^512 = 2^152 * 2^360 by rw [← pow_add]]
  exact le_of_eq (by field_simp)

end Cryptix.CertiAkita.BlindedHop
