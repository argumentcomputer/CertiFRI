import CryptixProofs.CertiAkita.DirectControlWaitExpansion

/-!
# A row of the retry dynamic program

The final slot is the weight one of an already finished family.
Every other slot uses the same slot and its successor in the
previous budget row. This computes the mathematical weights
without enumerating the Cartesian product of delay choices.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Shallow.ShellAdvantage.Shared (Delays count)

def waitTable {m : ℕ} (miss take : Fin m → ℝ) : ℕ → Vector ℝ (m+1)
  | 0 => Vector.ofFn fun i => if i.val < m then 0 else 1
  | R+1 =>
    let prior := waitTable miss take R
    Vector.ofFn fun i =>
      if live : i.val < m then
        let j : Fin m := ⟨i.val,live⟩
        miss j * prior.get i + take j * prior.get j.succ
      else 1

theorem waitTable_last {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ) :
    (waitTable miss take R).get (Fin.last m) = 1 := by
  cases R <;> simp [waitTable]

theorem waitTable_step {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ) (i : Fin m) :
    (waitTable miss take (R+1)).get i.castSucc =
      miss i * (waitTable miss take R).get i.castSucc +
        take i * (waitTable miss take R).get i.succ := by
  rw [waitTable]
  dsimp only
  rw [Vector.get_ofFn,dite_eq_left (show i.castSucc.val < m from i.isLt)]
  rfl

theorem waitTable_tail {m : ℕ} (miss take : Fin (m+1) → ℝ) (R : ℕ)
    (i : Fin (m+1)) :
    (waitTable miss take R).get i.succ =
      (waitTable (fun j : Fin m => miss j.succ) (fun j : Fin m => take j.succ) R).get i := by
  induction R generalizing i with
  | zero =>
    simp only [waitTable,Vector.get_ofFn,Fin.val_succ,Nat.succ_lt_succ_iff]
  | succ R ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl,waitTable_last,waitTable_last]
    · rw [show j.castSucc.succ = j.succ.castSucc from rfl,waitTable_step,waitTable_step,
        ← show j.castSucc.succ = j.succ.castSucc from rfl,ih,ih]

theorem waitTable_eq {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ) :
    (waitTable miss take R).get 0 = wait miss take R := by
  induction R generalizing m with
  | zero =>
    cases m with
    | zero => exact (waitTable_last miss take 0).trans (wait_zero miss take 0).symm
    | succ m => simp only [waitTable,Vector.get_ofFn,Fin.val_zero,Nat.zero_lt_succ,ite_true,wait_empty]
  | succ R ih =>
    cases m with
    | zero => exact (waitTable_last miss take (R+1)).trans (wait_zero miss take (R+1)).symm
    | succ m =>
      have row := waitTable_step miss take R 0
      rw [Fin.castSucc_zero,waitTable_tail,ih,ih] at row
      exact row.trans (wait_step miss take R).symm

end Cryptix.CertiAkita.Direct.Control
