import CryptixProofs.CertiAkita.DirectControlLoopPrefix
import CryptixProofs.CertiAkita.DirectControlWaitExpansion

/-!
# Hitting a prescribed suffix after a retained prefix

At a live lane, the only successful branch that can still reach
the prescribed list takes the head of its remaining suffix. The
rate formula is needed only for the current input and oracle. A
miss retains all rates, and a hit shifts them by one coordinate.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Loop

open TraceLine (Hash)
open scoped Classical

variable {I Y : Type} {m q : ℕ}

variable [Fintype Y] (step : Law (I × Fin (m+1)) (Option Y)) (i : I) (H : Hash)

def Rates (acc : List Y) {k : ℕ} (miss : Fin k → ℝ) (take : Fin k → Y → ℝ) :=
  ∀ (j : Fin k) (slot : Fin (m+1)), slot.val = acc.length + j.val →
    ∀ f, step (i,slot) H f = miss j * f none + ∑ y, take j y * f (some y)

theorem rates_next {k : ℕ} {acc : List Y} {miss : Fin (k+1) → ℝ}
    {take : Fin (k+1) → Y → ℝ} (good : Rates step i H acc miss take) (y : Y) :
    Rates step i H (acc ++ [y]) (fun j : Fin k => miss j.succ) (fun j => take j.succ) := by
  intro j slot atSlot
  apply good j.succ slot
  simp only [List.length_append,List.length_cons,List.length_nil] at atSlot
  rw [Fin.val_succ]
  omega

theorem rates_here {k : ℕ} {acc : List Y} {miss : Fin (k+1) → ℝ}
    {take : Fin (k+1) → Y → ℝ} (good : Rates step i H acc miss take)
    (live : acc.length < m+1) (f : Option Y → ℝ) :
    step (i,position m acc) H f = miss 0 * f none + ∑ y, take 0 y * f (some y) :=
  good 0 _ (by rw [position_val _ live,Fin.val_zero,Nat.add_zero]) f

theorem suffix_hit (has : Can q step) (R : ℕ) {k : ℕ} (acc : List Y)
    (miss : Fin k → ℝ) (take : Fin k → Y → ℝ)
    (fit : acc.length+k = m+1) (rates : Rates step i H acc miss take) (ys : Fin k → Y) :
    run step R (i,acc) H (indicator (acc ++ List.ofFn ys)) =
      wait miss (fun j => take j (ys j)) R := by
  induction R generalizing k acc with
  | zero =>
    cases k with
    | zero =>
      rw [wait_zero]
      change indicator _ acc = 1
      simp [indicator]
    | succ k =>
      rw [wait_empty]
      change indicator _ acc = 0
      apply ite_eq_right
      intro eq
      have bad := congrArg List.length eq
      rw [List.length_append,List.length_ofFn] at bad
      omega
  | succ R ih =>
    cases k with
    | zero =>
      rw [wait_zero,full_run step has i H _ _ _ (by omega)]
      simp [indicator]
    | succ k =>
      have live : acc.length < m+1 := by omega
      change step (i,position m acc) H (fun y =>
        run step R (i,update m acc y) H (indicator (acc ++ List.ofFn ys))) = _
      rw [rates_here step i H rates live,wait_step]
      congr 1
      · rw [update_none,ih acc miss take fit rates ys]
      · rw [Finset.sum_eq_single_of_mem (ys 0) (Finset.mem_univ _)]
        · have tail : acc ++ List.ofFn ys =
              (acc ++ [ys 0]) ++ List.ofFn (fun j : Fin k => ys j.succ) := by
            rw [List.ofFn_succ,List.append_assoc,List.singleton_append]
          have len : (acc ++ [ys 0]).length+k = m+1 := by
            rw [List.length_append,List.length_cons,List.length_nil]
            omega
          rw [update_some _ _ live,tail]
          exact congrArg (take 0 (ys 0) * ·) (ih _ _ _ len
            (rates_next step i H rates (ys 0)) (fun j => ys j.succ))
        · intro y _ ne
          rw [update_some _ _ live,wrong_head step has i H R acc ys y ne,mul_zero]

end Cryptix.CertiAkita.Direct.Control.Loop
