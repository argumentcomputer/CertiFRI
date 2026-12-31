import Cryptix.CertiAkita.OuterPinned
import CryptixProofs.CertiAkita.OuterSecurity

/-!
# End-to-end bound for the public 22-round product sum

The statement is a fixed explicit polynomial. The adversary chooses the
claimed sum and the proof together. The verifier evaluates the final point
itself, so no external opening hypothesis appears in this example.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterPinned

open Fp128 OuterRound Cryptix.CertiBlake2b Polynomial
open scoped Classical

theorem table_append (xs : List Ext) (r : Ext) :
    table (xs ++ [r]) = table xs * fifth r := by
  induction xs with
  | nil => simp [table]
  | cons x xs ih => rw [List.cons_append, table, table, ih, mul_assoc]

theorem mass_eq (n : ℕ) : mass n = Ext.embed 33 ^ n := by
  induction n with
  | zero => rw [mass, pow_zero]
  | succ n ih => rw [mass, ih, pow_succ']

theorem cube_eq (n : ℕ) (xs : List Ext) : cube table n xs = table xs * mass n := by
  induction n generalizing xs with
  | zero => simp [cube, mass]
  | succ n ih =>
    rw [cube, ih, ih, table_append, table_append, ← add_mul, ← mul_add,
      show fifth 0 + fifth 1 = Ext.embed 33 by decide +kernel, mul_assoc, mass]

theorem low_degree (n : ℕ) : LowDegree .air n table := by
  intro xs j _
  refine ⟨C (table xs) * ((1 + X)^5) * C (mass j), ?_, ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.add_zero]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.zero_add, natDegree_pow]
    have h : (1 + X : Polynomial Ext).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    exact (Nat.mul_le_mul_left 5 h).trans (by decide)
  · intro r
    rw [cube_eq, table_append, eval_mul, eval_mul, eval_C, eval_C, eval_pow,
      eval_add, eval_one, eval_X]
    unfold fifth
    ring

theorem expected : cube table rounds [] = mass rounds := by
  rw [cube_eq, table, one_mul]

variable {W : Type} [Fintype W] (stdin : W → ByteArray)
  (A : Qrom.Prover (Key .air rounds) Digest64 W) (Q : ℕ)

private theorem mono
    (P R : W → (Key .air rounds → Digest64) → Prop)
    (imp : ∀ w H, P w H → R w H) :
    Qrom.probability A Qrom.xor Q P ≤ Qrom.probability A Qrom.xor Q R := by
  unfold Qrom.probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => ?_
  exact Cryptix.CertiFRI.Qrom.measProb_mono (fun a h => imp a.2.2 H h) _

/-- The claimed sum occupies the first 32 bytes,
including the canonical representation of both field coordinates. -/
theorem false_sum_128 :
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyWith H (stdin w) = true ∧
        (stdin w).extract 0 32 ≠ (mass rounds).encode) ≤
      (((Q+1+rounds : ℕ) : ℝ) / 2^128)^2 / 32 := by
  have imp (w : W) (H : Key .air rounds → Digest64) (ok : verifyWith H (stdin w) = true)
      (bad : (stdin w).extract 0 32 ≠ (mass rounds).encode) :
      (frame (stdin w)).miss (fun _ => table) H := by
    obtain ⟨_,header,out,run,good⟩ := acceptsWith ok
    exact ⟨fun e => bad (header.trans (congrArg Ext.encode (e.trans expected))), out,run,good⟩
  refine le_trans ?_ (stage_bound_128 (fun _ => table) (fun _ => low_degree rounds)
    (fun w => frame (stdin w)) A Q)
  exact mono A Q _ _ fun w H h => imp w H h.1 h.2

theorem false_sum_64 (hQ : Q+1+rounds ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyWith H (stdin w) = true ∧
        (stdin w).extract 0 32 ≠ (mass rounds).encode) ≤ 1 / 2^133 := by
  have h : ((Q+1+rounds : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (false_sum_128 stdin A Q).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 32 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.OuterPinned
