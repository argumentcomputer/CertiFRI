import CryptixProofs.CertiAkita.CubeOutcome

/-!
# Exact output partition on the measured recursive history

The selector rejects nonfresh tapes. On a fresh tape the retained
mass of all 3,281 measurements splits without overlap. Projecting to
the nine designated replies only determines which outcome to report.
It does not change the probability of any measured path.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Fp128 OuterAir Paired.Pinned
open FirstFold (Setup)
open scoped Classical

attribute [local irreducible] tape Fresh Strategy.path Strategy.mass

section Output

variable {s : Setup} {t : Paired.Ticket} {c : Seed} {u : Coins axes} {z : Log}

theorem inactive (bad : ¬Fresh axes c u) : extract s c u z = none := by
  rw [extract,ite_eq_right bad]

theorem Opened.grid (h : Opened s t c u z) (fresh : Fresh axes c u) :
    ∃ g, extract s c u z = some (.inl g) ∧ commit s g = t.1.cm ∧
      (∀ j, (project z j).1 = CommitBinding.blocks s g) ∧
      t.1.es = QuadraticRoot.partials g t.1.point ∧
      t.1.value = eval t.1.point.coords (packed 9 (asTrace g)) := by
  obtain ⟨diff,g,out,checks⟩ := h
  exact ⟨g,by rw [extract,ite_eq_left fresh,diff,out];rfl,checks⟩

theorem Conflict.selected (h : Conflict s t c u z) (fresh : Fresh axes c u) :
    ∃ w, extract s c u z = some (.inr w) ∧
      matrixOutput s (project z) = some w ∧ MatrixWitness.Relation s w := by
  obtain ⟨i,hit,info⟩ := h
  exact ⟨witness s (project z) i,by rw [extract,ite_eq_left fresh,hit],
    by rw [matrixOutput,hit,Option.map_some],info.2.2.2.2.2.2⟩

theorem Recode.failed (h : Recode c u z) (fresh : Fresh axes c u) :
    extract s c u z = none := by
  rw [extract,ite_eq_left fresh,h.1,h.2.1]
  rfl

theorem failed_iff (fresh : Fresh axes c u) (ok : ∀ j, check s t (tape c u j) (z j)) :
    extract s c u z = none ↔ Recode c u z := by
  refine ⟨?_,fun h => h.failed fresh⟩
  intro none
  rcases outcome fresh ok with hit|bad|conflict
  · obtain ⟨g,eq,_⟩ := hit.grid fresh
    cases none.symm.trans eq
  · exact bad
  · obtain ⟨w,eq,_⟩ := conflict.selected fresh
    cases none.symm.trans eq

end Output

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S) (c : Seed) (u : Coins axes)

theorem accepted_mass (fresh : Fresh axes c u) :
    U.mass (check s t) (tape c u) x =
      U.event (check s t) (tape c u) x (Opened s t c u) +
      U.event (check s t) (tape c u) x (Recode c u) +
      U.event (check s t) (tape c u) x (Conflict s t c u) := by
  have cover := U.event_eq_mass (check s t) (tape c u) x
    (fun z => Opened s t c u z ∨ Recode c u z ∨ Conflict s t c u z)
    (fun _ ok => outcome fresh ok)
  rw [←cover]
  unfold Strategy.event
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have stable (same : mismatch (project z) = none) : ¬Conflict s t c u z := by
    rintro ⟨i,hit,_⟩
    rw [same] at hit
    cases hit
  by_cases good : Opened s t c u z
  · obtain ⟨g,hit,_⟩ := good.2
    have no : ¬Recode c u z := by
      intro bad
      cases hit.symm.trans bad.2.1
    simp only [good,no,stable good.1,true_or,ite_true,ite_false,add_zero]
  by_cases bad : Recode c u z
  · simp only [good,bad,stable bad.1,true_or,false_or,ite_true,ite_false,zero_add,add_zero]
  · simp only [good,bad,false_or,ite_false,zero_add]

theorem matrix_event (fresh : Fresh axes c u) :
    U.event (check s t) (tape c u) x (Conflict s t c u) =
      U.event (check s t) (tape c u) x
        (fun z => MatrixWitness.Success s (matrixOutput s (project z))) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases zero : U.path (check s t) (tape c u) z x = 0
  · simp [zero]
  · simp only [conflict_iff fresh (U.path_valid _ _ _ _ zero)]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
