import CryptixProofs.CertiAkita.LinkPath

/-!
# A last draw distinct from all earlier draws

If a prior step already returned the selected digest, two recorded
absorptions have different round indices and the same output. The
path estimate already charges this event. Outside it a random color
separates the selected draw from the previous 31 or fewer draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Key Full)
open Qrom.Chain (Color Plenty separates)

abbrev Database := Qrom.Chain.DB Key 15

variable {p : Input} {H : Full} {i j : ℕ} {D : Database}

def Recorded (p : Input) (H : Full) (j : ℕ) (D : Database) :=
  Qrom.Chain.path Key.prev D (keys p H j) (state p H j)

theorem Recorded.uncons (h : Recorded p H (j+1) D) :
    (∃ x, D (.inl (advance p j (state p H j))) = some x ∧ x 0 = state p H (j+1)) ∧
    Recorded p H j D := by
  obtain ⟨u,get,eq,rest⟩ := h
  exact ⟨⟨u,get,eq⟩,rest⟩

theorem Recorded.take (h : Recorded p H j D) (le : i ≤ j) : Recorded p H i D := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.uncons.2

theorem Recorded.fresh (h : Recorded p H (j+1) D) (bound : j < 32)
    (clean : ¬Qrom.Linked.clash Qrom.Chain.level D) : state p H (j+1) ∉ prior p H j := by
  intro used
  obtain ⟨k,sel,eq⟩ := List.mem_map.mp used
  have lt := List.mem_range.mp sel
  obtain ⟨u,hu,eu⟩ := (h.take (show k+1 ≤ j+1 by omega)).uncons.1
  obtain ⟨v,hv,ev⟩ := h.uncons.1
  have same := Qrom.Linked.unique_parent clean hu hv (Prod.ext rfl (eu.trans (eq.trans ev.symm)))
  have index := congrArg (fun m : LinkDigest.Message => m.index.val) (Key.step.inj same)
  change k % 32 = j % 32 at index
  rw [Nat.mod_eq_of_lt (lt.trans bound),Nat.mod_eq_of_lt bound] at index
  exact lt.ne index

def Good (p : Input) (H : Full) (j : ℕ) (color : Color) :=
  state p H (j+1) ∉ prior p H j → separates (prior p H j) (state p H (j+1)) color

theorem good_plenty (p : Input) (H : Full) (j : ℕ) (bound : j < 32) :
    Plenty (Good p H j) := by
  by_cases fresh : state p H (j+1) ∉ prior p H j
  · exact (Qrom.Chain.separates_plenty (by rw [prior_length]; omega) fresh).mono
      fun _ ok _ => ok
  · exact Qrom.Chain.Plenty.true.mono fun _ _ h => False.elim (fresh h)

end Cryptix.CertiAkita.LinkPath
