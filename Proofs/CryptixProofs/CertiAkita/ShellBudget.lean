import CryptixProofs.CertiAkita.ShellExact
import CryptixProofs.CertiAkita.ShellSound

/-!
# One shell extraction and the verifier's row tests on the same oracle

A single probability covers every assigned row comparison touched
by the verifier. Excess acceptance at a designated fold must give a
validated signed witness or a lower bound on exact block recovery.
The recovery experiment uses the same measured ticket on both reads.
No hardness or small recovery probability is assumed in the alternative.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

set_option exponentiation.threshold 1024

private theorem solve {a w r e l t : ℝ} (pos : 0 ≤ l)
    (h : (max 0 (a - w - l * r))^3 ≤ l^3 * e) (cap : e ≤ t^3) :
    a ≤ w + l*r + l*t := by
  have u := h.trans (mul_le_mul_of_nonneg_left cap (pow_nonneg pos _))
  rw [← mul_pow] at u
  have b := (Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp u
  linarith only [(le_max_right _ _).trans b]

variable {α B W : Type} [Fintype W] (p : Plan) (rows : ∀ v, Rows (atSite p v))
  (src : ∀ v, Supply (rows v)) (choose : B → Lane p) (P : B → Oracle p → Prop)
  (value : ∀ x : Lane p, B → (rows x.1).Value)
  (packet : W → B) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

theorem one_budget {t : ℝ}
    (cap : mean p packet choose A Q (exactBlock p rows src choose P value) ≤ t^3) :
    Qrom.probability A Qrom.xor Q (event p packet (bounded p rows src choose P value)) ≤
      Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet) +
        1/128 * (((Q+1:ℕ):ℝ) / 2^128)^2 + factor Q*t := by
  have h := fs_to_exact p rows src choose P value packet A Q
  exact (solve (sq_nonneg _) h cap).trans
    (add_le_add (add_le_add le_rfl (slot_budget Q)) le_rfl)

variable (cmp : ∀ x : Site p, Comparison (atSite p x))
  (verifier : W → ScalarProgram p α) (Nv : ℕ)
  (budget : ∀ w, (verifier w).QueryBound Nv)

def joint (w : W) (H : Table p) :=
  hitRow p cmp verifier w H ∨ event p packet (bounded p rows src choose P value) w H

include budget

theorem joint_budget {t : ℝ}
    (cap : mean p packet choose A Q (exactBlock p rows src choose P value) ≤ t^3) :
    Qrom.probability A Qrom.xor Q (joint p rows src choose P value packet cmp verifier) ≤
      Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet) +
        35/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 + factor Q*t := by
  have h := Qrom.probability_split A Qrom.xor Q
    (joint p rows src choose P value packet cmp verifier) (hitRow p cmp verifier)
    (event p packet (bounded p rows src choose P value)) fun _ _ h => h
  have row := row_bound p cmp verifier A Q Nv budget
  have one := one_budget p rows src choose P value packet A Q cap
  have le : (((Q+1:ℕ):ℝ) / 2^128)^2 ≤ (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
    gcongr
    omega
  linarith only [h,row,one,le]

theorem extract_or_bound (t : ℝ) :
    let success := Qrom.probability A Qrom.xor Q (joint p rows src choose P value packet cmp verifier)
    let witnessMass := Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet)
    let exactMass := mean p packet choose A Q (exactBlock p rows src choose P value)
    success ≤ witnessMass + 35/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 + factor Q*t ∨
      t^3 < exactMass := by
  intro success witnessMass exactMass
  rcases le_or_gt exactMass (t^3) with cap|gt
  · exact .inl (joint_budget p rows src choose P value packet A Q cmp verifier Nv budget cap)
  · exact .inr gt

theorem at_64 (limit : Q+Nv+1 ≤ 2^64) :
    let success := Qrom.probability A Qrom.xor Q (joint p rows src choose P value packet cmp verifier)
    let witnessMass := Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet)
    let exactMass := mean p packet choose A Q (exactBlock p rows src choose P value)
    success ≤ witnessMass + 37/256 * (1/2^128) ∨ rate^3 < exactMass := by
  dsimp only
  refine Or.imp_left ?_ (extract_or_bound p rows src choose P value packet A Q cmp verifier Nv budget rate)
  · intro h
    have lim : (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 ≤ 1/2^128 := by
      have b : ((Q+Nv+1:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast limit
      calc
        _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
        _ = _ := by norm_num
    have q : (((Q+1:ℕ):ℝ) / 2^128)^2 ≤ 1/2^128 := by
      refine le_trans ?_ lim
      gcongr
      omega
    refine le_trans h ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    linarith only [lim,q,slot_budget Q]

omit budget in
theorem rate_cube : rate^3 = (1:ℝ)/2^795 := by rw [rate,div_pow,one_pow,←pow_mul]

end Cryptix.CertiAkita.Shallow.ShellTicket
