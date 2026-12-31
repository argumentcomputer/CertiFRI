import Cryptix.CertiAkita.DisclosureBudget
import Cryptix.CertiAkita.PairedPinned
import CryptixProofs.CertiAkita.PairedJoint
import CryptixProofs.CertiAkita.PairedHonest

/-!
# Fixed-statement consistency of the compact paired verifier

The public multiplication table is periodic, so every true D block is
constant. The executable profile enforces the same shape on every claimed
D block. In this case a difference between partials always separates
the challenge support. The only remaining term is the joint probability
of acceptance with one of the named bounded matrix discrepancies.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned

open Fp128
open FirstFold (Setup)
open scoped Classical

def modeled (H : Oracle 9) (G : Coins) (b : ByteArray) :=
  compactInput b &&
    (if b.size ≥ 100000 then false else
      (setup? seed).any fun s => Paired.verifyWith (Work.coins H) G s
        Example.context Example.commitment b)

theorem modeled_blake (b : ByteArray) : modeled Work.raw Paired.blake b = verify b := rfl

variable {s : Setup}

theorem specialize (pin : Example.pin? = some s) (H : Oracle 9) (G : Coins) (b : ByteArray) :
    modeled H G b = true ↔ compactInput b = true ∧
      Paired.verifyWith (Work.coins H) G s Example.context (commit s (grid Example.rows)) b =
        true := by
  obtain ⟨setup,cm⟩ := (Example.pin_iff s).mp pin
  rw [modeled,setup,cm,Bool.and_eq_true]
  apply and_congr_right
  intro short
  have lim : ¬b.size ≥ 100000 := by
    intro h
    rw [compactInput,ite_eq_left h] at short
    cases short
  rw [ite_eq_right lim]
  rfl

theorem separates_at {b : ByteArray} {H : Oracle 9} {G : Coins}
    (short : compactInput b = true)
    (pass : Paired.verifyWith H G s Example.context (commit s (grid Example.rows)) b = true) :
    ¬Exceptional (grid Example.rows)
      (selected H Example.context (commit s (grid Example.rows)) b) := by
  obtain ⟨o,r,p,read,run,pt,_⟩ := (accepted_iff ..).mp pass
  rw [selected_eq read run pt]
  rw [compactInput] at short
  split at short
  · cases short
  rw [read] at short
  rintro ⟨different,exceptional⟩
  exact exceptional (compact_separates _ p _ (reference_compact p) short (Ne.symm different))

variable {W : Type} [Fintype W] (packet : W → ByteArray) (A : Adversary W) (Q : ℕ)

def failure (s : Setup) (w : W) (H : Oracle 9) (G : Coins) :=
  modeled H G (packet w) = true ∧
    ¬Consistent s Example.context (grid Example.rows) (packet w) (Work.coins H) G

def matrixEvent (s : Setup) (w : W) (H : Oracle 9) (G : Coins) :=
  modeled H G (packet w) = true ∧
    Matrix s Example.context (grid Example.rows) (packet w) (Work.coins H) G

/-- Unconditional reduction given the reference commitment equality.
No computational security of these matrix dimensions is asserted. -/
theorem reduction (pin : Example.pin? = some s) :
    A.probability₂ Qrom.xor Q (failure packet s) ≤
      A.probability₂ Qrom.xor Q (matrixEvent packet s) + 6/256 * curve Q := by
  refine le_trans ?_ (add_le_add le_rfl
    (information s Example.context (grid Example.rows) packet A Q))
  apply Qrom.Joint.probability₂_split
  rintro w H G ⟨ok,bad⟩
  have ⟨short,yes⟩ := (specialize pin H G _).mp ok
  rcases reduce yes bad with matrix|exc|rest
  · exact Or.inl ⟨ok,matrix⟩
  · exact False.elim (separates_at short yes exc)
  · exact Or.inr rest

theorem at_64 (pin : Example.pin? = some s) (limit : count Q ≤ 2^64) :
    A.probability₂ Qrom.xor Q (failure packet s) ≤
      A.probability₂ Qrom.xor Q (matrixEvent packet s) + 6 / 2^136 := by
  have cap : (count Q : ℝ) ≤ 2^64 := by exact_mod_cast limit
  refine le_trans (reduction packet A Q pin) (add_le_add le_rfl ?_)
  rw [curve]
  calc
    _ ≤ 6/256 * ((2:ℝ)^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

/-- The standalone profile can allocate at most the remaining part of
the query curve to the matrix event. This premise is not a check on an
individual proof, and is not supplied by the executable. -/
theorem conditional_bound (pin : Example.pin? = some s) (limit : count Q ≤ 2^64)
    (binding : A.probability₂ Qrom.xor Q (matrixEvent packet s) ≤ 250/256 * curve Q) :
    A.probability₂ Qrom.xor Q (failure packet s) ≤ curve Q ∧ curve Q ≤ 1 / 2^128 := by
  constructor
  · refine (reduction packet A Q pin).trans ((add_le_add binding le_rfl).trans ?_)
    exact le_of_eq (by ring)
  · have cap : (count Q : ℝ) ≤ 2^64 := by exact_mod_cast limit
    rw [curve]
    calc
      _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
      _ = _ := by norm_num

end Cryptix.CertiAkita.OuterAir.Paired.Pinned
