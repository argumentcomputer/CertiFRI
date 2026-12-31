import CryptixProofs.CertiAkita.V7TailPrice
import CryptixProofs.CertiAkita.V7PhysicalThreshold

/-!
# Physical query estimate over all terminal depths

The verifier may select its terminal round using the measured proof.
Charge each of the 33 candidate paths in a union bound on the original
experiment. Events may overlap. No independence or uniqueness of the
selected depth is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverPrice

open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open Qrom.Chain (price)
open WireHash (Reply share)
open scoped Classical

set_option exponentiation.threshold 1024

variable {Q N : ℕ}

/-- At most 100 path queries leave the measured prover inside the
same query share. The second term pays both link discovery and
recording on the 512-bit answer alphabet. -/
theorem path {V : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε) (depth : V ≤ 100)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    price Q V ε ≤ (8 * 2^256 * ε + 1/2^187) * share N := by
  let m : ℝ := ((Q+1+V : ℕ):ℝ)
  have positive : 0 ≤ m := by unfold m; positivity
  have fits : m ≤ (N:ℝ) := by unfold m;exact_mod_cast (show Q+1+V ≤ N by omega)
  have large : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have reads : (V:ℝ) ≤ 100 := by exact_mod_cast depth
  have link : max ε (2*m/2^512) ≤ ε + 2*2^64/2^512 := by
    refine max_le (le_add_of_nonneg_right (by positivity))
      (le_trans ?_ (le_add_of_nonneg_left nonneg))
    gcongr
    exact fits.trans large
  have scaled : 8*m^2 * max ε (2*m/2^512) ≤ 8*(N:ℝ)^2 * (ε + 2*2^64/2^512) := by
    gcongr
  change 8*m^2*max ε (2*m/2^512) + 2*(V:ℝ)/2^512 ≤ _
  rw [share]
  linarith only [scaled,reads,one_le_pow₀ one (n := 2)]

theorem terminal (k : Fin 33) (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    price Q (7+k.val+1) Schedule.terminalRate ≤ 13/256/33 * share N := by
  have nn : 0 ≤ Schedule.terminalRate := by unfold Schedule.terminalRate;positivity
  refine (path nn (by omega) cost cap).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  norm_num [Schedule.terminalRate]

theorem depths (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (∑ k : Fin 33, price Q (7+k.val+1) Schedule.terminalRate) ≤ 13/256 * share N := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ => terminal k cost cap
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
  {M : Qrom.Prover X Reply W} {P : W → (X → Reply) → Prop}

theorem union {I : Type} [Fintype I] {branch : I → W → (X → Reply) → Prop}
    (covers : ∀ w T, P w T → ∃ i, branch i w T) :
    Qrom.probability M Qrom.xor Q P ≤
      ∑ i, Qrom.probability M Qrom.xor Q (branch i) := by
  unfold Qrom.probability
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_) (by positivity)
  unfold measProb sqNorm
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases hit : P t.2.2 T
  · obtain ⟨i,yes⟩ := covers _ _ hit
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    simp only [proj,ite_eq_left hit,ite_eq_left yes,le_refl]
  · rw [proj,ite_eq_right hit,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem total {branch : Fin 33 → W → (X → Reply) → Prop}
    (bounds : ∀ k, Qrom.probability M Qrom.xor Q (branch k) ≤
      price Q (7+k.val+1) Schedule.terminalRate)
    (covers : ∀ w T, P w T → ∃ k, branch k w T)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    Qrom.probability M Qrom.xor Q P ≤ 13/256 * share N :=
  (union covers).trans ((Finset.sum_le_sum fun k _ => bounds k).trans (depths cost cap))

end Cryptix.CertiAkita.V7.RecoverPrice
