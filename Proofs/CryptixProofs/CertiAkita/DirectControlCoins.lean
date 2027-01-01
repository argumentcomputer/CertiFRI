import CryptixProofs.CertiAkita.DirectControlProgram

/-!
# Independent classical digest tapes

Each retry consumes one 64-byte classical word. Splitting a uniform
tape commutes with taking finite averages, even for computations
whose state depends on all previous replies.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_prod)

abbrev Coins (R : ℕ) := Fin R → Digest64

variable {R : ℕ}

def rest (t : Coins (R+1)) : Coins R := fun i => t i.succ

def splitCoins (R : ℕ) : Coins (R+1) ≃ Digest64 × Coins R where
  toFun t := (t 0,rest t)
  invFun p := Fin.cases p.1 p.2
  left_inv t := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rest]
  right_inv p := by
    exact Prod.ext (by simp) (funext fun i => by simp [rest])

theorem average_head (f : Digest64 → Coins R → ℝ) :
    avg (fun t : Coins (R+1) => f (t 0) (rest t)) =
      avg (fun y => avg (f y)) := by
  refine Eq.trans ?_ (avg_prod (Function.uncurry f))
  unfold avg
  rw [Fintype.card_congr (splitCoins R)]
  exact congrArg (· / (Fintype.card (Digest64 × Coins R) : ℝ))
    (Equiv.sum_comp (splitCoins R) (Function.uncurry f))

theorem swap_avg {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

theorem Can.average {I α A : Type} [Fintype A] {q : ℕ} {P : Law I α} (can : Can q P)
    (i : I) (H : Hash) (f : A → α → ℝ) :
    P i H (fun x => avg (fun j => f j x)) = avg (fun j => P i H (f j)) := by
  obtain ⟨M,rfl⟩ := can
  simp only [Machine.law,expect,Function.comp_apply,avg,← mul_div_assoc,Finset.mul_sum,
    ← Finset.sum_div]
  rw [Finset.sum_comm]

end Cryptix.CertiAkita.Direct.Control
