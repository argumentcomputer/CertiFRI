import CryptixProofs.CertiAkita.DirectExtractDisturbanceConditional

/-!
# The two-copy comparison bounds joint oracle and public-output variation

The test selecting the positive part of the difference may depend
on the entire oracle. Consequently the per-event comparison controls
the actual disturbance term in the measured registry theorem.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

variable {W L K V : Type} [Fintype W] [Fintype L] [Fintype K] [Fintype V]

theorem disturbance_of_tests (A : Prover Space Digest64 V) (Q : ℕ)
    (M : Prover Space Digest64 W) (R : ℕ) (keep : W → V)
    {ε : ℝ} (bound : ∀ P : V → Hash → Prop,
      probability A xor Q P ≤ probability M xor R (fun w => P (keep w)) + ε) :
    disturbance A Q M R keep ≤ ε := by
  let a := law A Q id
  let b := law M R keep
  let P := fun v H => b (H,v) < a (H,v)
  have x : probability A xor Q P =
      ∑ o : Hash × V, if P o.2 o.1 then a o else 0 := law_event A Q id P
  have y := law_event M R keep P
  have eq : disturbance A Q M R keep =
      probability A xor Q P - probability M xor R (fun w => P (keep w)) := by
    rw [x,y,← Finset.sum_sub_distrib,disturbance]
    refine Finset.sum_congr rfl fun o _ => ?_
    change max (a o - b o) 0 =
      (if b o < a o then a o else 0) - (if b o < a o then b o else 0)
    split
    · next h => exact max_eq_left (sub_nonneg.mpr h.le)
    · next h => rw [sub_self,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  rw [eq]
  linarith only [bound P]

def forget (x : (W × L) × K) := x.1.1

variable (A : Prover Space Digest64 W) (r : Read W L) (s : Read (W × L) K)
    (Q : ℕ) (g : Hash → L) (k : Hash → L → K)

theorem joint_bound (order : r.round ≤ s.round) (after : s.round ≤ Q) :
    disturbance A Q (record s (record r A)) Q forget ≤
      charge A r g + conditionalCharge A r s k := by
  refine disturbance_of_tests A Q _ Q forget fun P => ?_
  let first := fun l : W × L => P l.1
  have left := comparison A r Q (order.trans after) P g
  have right := conditional_comparison A r s order Q after first k
  change probability A xor Q P ≤
    probability (record s (record r A)) xor Q (fun x => first x.1) + _
  change probability A xor Q P ≤ probability (record r A) xor Q first + _ at left
  linarith only [left,right]

def omission (e : Hash → ℝ) :=
  (1 / (Fintype.card Hash : ℝ)) * ∑ H, e H

theorem root_average (e : Hash → ℝ) (nonnegative : ∀ H, 0 ≤ e H)
    (ε : ℝ) (bound : omission e ≤ ε) :
    (1 / (Fintype.card Hash : ℝ)) * (∑ H, 2 * Real.sqrt (e H)) ≤ 2 * Real.sqrt ε := by
  let n : ℝ := Fintype.card Hash
  have positive : 0 < n := by unfold n;positivity
  have av : (∑ H, e H) ≤ ε*n := by
    change (1/n)*(∑ H, e H) ≤ ε at bound
    rw [one_div,← div_eq_inv_mul,div_le_iff₀ positive] at bound
    exact bound
  have nz : 0 ≤ ε := by
    refine le_trans ?_ bound
    exact mul_nonneg (div_nonneg zero_le_one positive.le)
      (Finset.sum_nonneg fun H _ => nonnegative H)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Hash => (1:ℝ)) (fun H => Real.sqrt (e H))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (nonnegative _)] at cs
  have sq : (∑ H, Real.sqrt (e H)) ^ 2 ≤ (n*Real.sqrt ε)^2 := by
    rw [mul_pow,Real.sq_sqrt nz,show n^2*ε = n*(ε*n) by ring]
    exact cs.trans (mul_le_mul_of_nonneg_left av positive.le)
  have rhs : 0 ≤ n * Real.sqrt ε := by positivity
  have le : (∑ H, Real.sqrt (e H)) ≤ n*Real.sqrt ε := le_of_sq_le_sq sq rhs
  rw [← Finset.mul_sum,one_div,← div_eq_inv_mul,div_le_iff₀ positive]
  change 2 * _ ≤ 2 * _ * n
  linarith only [le]

theorem two_tail_bound (order : r.round ≤ s.round) (after : s.round ≤ Q)
    {ε₁ ε₂ : ℝ} (first : omission (fun H => miss A r H (g H)) ≤ ε₁)
    (second : omission (fun H => conditionalMiss A r s H (k H)) ≤ ε₂) :
    disturbance A Q (record s (record r A)) Q forget ≤
      2 * Real.sqrt ε₁ + 2 * Real.sqrt ε₂ := by
  refine (joint_bound A r s Q g k order after).trans (add_le_add ?_ ?_)
  · exact root_average _ (fun _ => CertiFRI.Qrom.measProb_nonneg _ _) ε₁ first
  · exact root_average _ (fun _ => CertiFRI.Qrom.measProb_nonneg _ _) ε₂ second

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
