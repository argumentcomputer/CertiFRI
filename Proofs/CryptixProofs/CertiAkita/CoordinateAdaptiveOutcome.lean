import CryptixProofs.CertiAkita.CoordinateAdaptive
import CryptixProofs.CertiAkita.MatrixWitnessInputs

/-!
# Outcomes when the B inputs are read at each probe

Compare the anchor with each of its eight neighbors in order. On the
first discrepancy the two accepted replies determine a matrix witness
for the same setup. If no discrepancy occurs, the common B inputs and
the ticket form the fixed prefix required by coordinate extraction.
-/

namespace Cryptix.CertiAkita.Quantum.Track.Adaptive

open Fp128 OuterAir
open FirstFold (Setup Blocks)
open Paired.Pinned

def mismatch (z : History) : Option (Fin 8) :=
  (List.finRange 8).find? fun i => decide ((z 0).1 ≠ (z i.succ).1)

def witness (s : Setup) (z : History) (i : Fin 8) : MatrixWitness.Witness :=
  MatrixWitness.input s (z 0).1 (z i.succ).1

def matrixOutput (s : Setup) (z : History) := (mismatch z).map (witness s z)

def responses (z : History) : Track.History := fun i => (z i).2

def extract (s : Setup) (c : Seed) (z : History) : Option (Grid ⊕ MatrixWitness.Witness) :=
  match mismatch z with
  | some i => some (.inr (witness s z i))
  | none => (Track.recover c (responses z)).map Sum.inl

def fixed (s : Setup) (t : Paired.Ticket) (xs : Blocks) : Track.Prefix :=
  ⟨s,t.1.cm,request t,t.1.point,t.1.msg,xs,t.1.es⟩

def Opened (s : Setup) (t : Paired.Ticket) (c : Seed) (z : History) :=
  mismatch z = none ∧ Track.Opened (fixed s t (z 0).1) c (responses z)

def Recode (c : Seed) (z : History) :=
  mismatch z = none ∧ Track.Recode c (responses z)

def Conflict (s : Setup) (t : Paired.Ticket) (c : Seed) (z : History) : Prop :=
  ∃ i : Fin 8, mismatch z = some i ∧
    check s t c (z 0) ∧ check s t (probe c i.succ) (z i.succ) ∧
    (z 0).1 ≠ (z i.succ).1 ∧
    FirstFold.inputPayload s (z 0).1 = t.1.cm ∧
    FirstFold.inputPayload s (z i.succ).1 = t.1.cm ∧
    MatrixWitness.Relation s (witness s z i)

variable {s : Setup} {t : Paired.Ticket} {c : Seed} {z : History}

theorem equal_inputs : mismatch z = none ↔ ∀ i, (z i).1 = (z 0).1 := by
  simp only [mismatch,List.find?_eq_none,decide_eq_true_iff,not_not]
  constructor
  · intro h i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact (h j (List.mem_finRange j)).symm
  · exact fun h j _ => (h j.succ).symm

theorem different {i : Fin 8} (hit : mismatch z = some i) : (z 0).1 ≠ (z i.succ).1 :=
  by
    unfold mismatch at hit
    have ne := List.find?_some hit
    exact of_decide_eq_true ne

theorem conflict {i : Fin 8} (hit : mismatch z = some i)
    (a : check s t c (z 0)) (b : check s t (probe c i.succ) (z i.succ)) :
    Conflict s t c z :=
  ⟨i,hit,a,b,different hit,payload a,payload b,
    MatrixWitness.input_relation (different hit) ((payload a).trans (payload b).symm)⟩

theorem Conflict.selected (h : Conflict s t c z) :
    ∃ w, matrixOutput s z = some w ∧ extract s c z = some (.inr w) ∧
      MatrixWitness.Relation s w := by
  obtain ⟨i,hit,_,_,_,_,_,rel⟩ := h
  exact ⟨_,by rw [matrixOutput,hit,Option.map_some],by rw [extract,hit],rel⟩

theorem Opened.grid (h : Opened s t c z) :
    ∃ g, extract s c z = some (.inl g) ∧ commit s g = t.1.cm ∧
      (∀ j, (z j).1 = CommitBinding.blocks s g) ∧
      t.1.es = QuadraticRoot.partials g t.1.point ∧
      t.1.value = eval t.1.point.coords (packed 9 (asTrace g)) := by
  obtain ⟨same,g,hit,cm,inputs,es,value⟩ := h
  exact ⟨g,by rw [extract,same,hit];rfl,cm,
    fun j => (equal_inputs.mp same j).trans inputs,es,value⟩

theorem Recode.failed (h : Recode c z) : extract s c z = none := by
  rw [extract,h.1,h.2.1]
  rfl

theorem compatible (same : mismatch z = none)
    (ok : ∀ i, check s t (probe c i) (z i)) :
    ∀ i, Track.check (fixed s t (z 0).1) (probe c i) (responses z i) := by
  intro i
  rw [←equal_inputs.mp same i]
  exact ok i

theorem outcome (ok : ∀ i, check s t (probe c i) (z i)) :
    Opened s t c z ∨ Recode c z ∨ Conflict s t c z := by
  cases diff : mismatch z with
  | some i => exact .inr (.inr (conflict diff (ok 0) (ok i.succ)))
  | none =>
    rcases Track.outcome _ _ _ (compatible diff ok) with good|bad
    · exact .inl ⟨diff,good⟩
    · exact .inr (.inl ⟨diff,bad⟩)

theorem conflict_iff (ok : ∀ i, check s t (probe c i) (z i)) :
    Conflict s t c z ↔ MatrixWitness.Success s (matrixOutput s z) := by
  constructor
  · intro h
    obtain ⟨w,read,_,rel⟩ := h.selected
    exact ⟨w,read,rel⟩
  · rintro ⟨w,hit,_⟩
    obtain ⟨i,first,_⟩ := Option.map_eq_some_iff.mp hit
    exact conflict first (ok 0) (ok i.succ)

end Cryptix.CertiAkita.Quantum.Track.Adaptive
