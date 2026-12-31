import CryptixProofs.CertiAkita.CubeGridIndex

/-!
# A deterministic grid or matrix output on a fresh recursive tape

Only the anchor and the eight scheduled neighbors are compared. The
input blocks are in the measured replies. If they agree at those nine
positions the unchanged ticket and sampled words furnish a coordinate
fork. A discrepancy selects a pair of original accepted responses.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Fp128 OuterAir Paired.Pinned
open FirstFold (Setup)
open scoped Classical

def draws (c : Seed) (u : Coins axes) (z : Log) : Coordinate.Neighbors :=
  Vector.ofFn fun i => (sample (tape c u (pick i)), (z (pick i)).2)

def recover (c : Seed) (u : Coins axes) (z : Log) : Option Grid :=
  Coordinate.opening? (sample c) (z 0).2 (draws c u z)

def pair (z : Log) (i : Axis) : Pair.Answers :=
  Fin.cases (z 0) (fun _ => z (pick i))

def extract (s : Setup) (c : Seed) (u : Coins axes) (z : Log) :
    Option (Grid ⊕ MatrixWitness.Witness) :=
  if Fresh axes c u then
    match mismatch (project z) with
    | some i => some (.inr (witness s (project z) i))
    | none => (recover c u z).map Sum.inl
  else none

def Opened (s : Setup) (t : Paired.Ticket) (c : Seed) (u : Coins axes) (z : Log) :=
  mismatch (project z) = none ∧
    ∃ g, recover c u z = some g ∧ commit s g = t.1.cm ∧
      (∀ j, (project z j).1 = CommitBinding.blocks s g) ∧
      t.1.es = QuadraticRoot.partials g t.1.point ∧
      t.1.value = eval t.1.point.coords (packed 9 (asTrace g))

def Recode (c : Seed) (u : Coins axes) (z : Log) :=
  mismatch (project z) = none ∧ recover c u z = none ∧
    Coordinate.canonical (Coordinate.restore (sample c) (z 0).2 (draws c u z)) = false

def Conflict (s : Setup) (t : Paired.Ticket) (c : Seed) (u : Coins axes) (z : Log) :=
  ∃ i : Axis, mismatch (project z) = some i ∧
    Pair.Conflict s t i c (tape c u (pick i)) (pair z i)

attribute [local irreducible] tape Coordinate.opening? Coordinate.block? FirstFold.checkRows

variable {s : Setup} {t : Paired.Ticket} {c : Seed} {u : Coins axes} {z : Log}

theorem fork (fresh : Fresh axes c u) (same : mismatch (project z) = none)
    (ok : ∀ j, check s t (tape c u j) (z j)) :
    Coordinate.Fork s t.1.cm (request t) t.1.point (opening t (z 0))
      (sample c) (draws c u z) := by
  have head := ok 0
  rw [anchor] at head
  refine ⟨sample_valid c,head,?_,?_,?_⟩
  · intro i
    rw [draws,get_ofFn]
    exact sample_valid _ _
  · intro i j
    rw [draws,get_ofFn]
    exact varies c u fresh i j
  · intro i
    have inputs : (z (pick i)).1 = (z 0).1 := equal_inputs.mp same i.succ
    rw [draws,get_ofFn]
    change FirstFold.checkRows s t.1.cm (request t) t.1.point
      ⟨t.1.msg,(z 0).1,t.1.es,(z (pick i)).2⟩ (sample (tape c u (pick i))) = true
    rw [←inputs]
    exact ok (pick i)

theorem conflict {i : Axis} (fresh : Fresh axes c u) (hit : mismatch (project z) = some i)
    (ok : ∀ j, check s t (tape c u j) (z j)) : Conflict s t c u z := by
  have a : check s t c (z 0) := (anchor c u) ▸ ok 0
  have b := ok (pick i)
  have distinct : (z 0).1 ≠ (z (pick i)).1 := different hit
  have changeWord : c i ≠ tape c u (pick i) i := by
    rw [picked,Pair.replace,Function.update_self]
    exact fresh i
  exact ⟨i,hit,changeWord,distinct,a,b,payload a,payload b,
    MatrixWitness.input_relation distinct ((payload a).trans (payload b).symm)⟩

theorem outcome (fresh : Fresh axes c u) (ok : ∀ j, check s t (tape c u j) (z j)) :
    Opened s t c u z ∨ Recode c u z ∨ Conflict s t c u z := by
  cases diff : mismatch (project z) with
  | some i => exact .inr (.inr (conflict fresh diff ok))
  | none =>
    have h := fork fresh diff ok
    rcases h.output_or_recode with ⟨g,hit,_⟩ | bad
    · obtain ⟨cm,inputs,part,claim⟩ := h.opened hit
      exact .inl ⟨diff,g,hit,cm,fun j => (equal_inputs.mp diff j).trans inputs,part,claim⟩
    · exact .inr (.inl ⟨diff,bad⟩)

theorem conflict_iff (fresh : Fresh axes c u) (ok : ∀ j, check s t (tape c u j) (z j)) :
    Conflict s t c u z ↔ MatrixWitness.Success s (matrixOutput s (project z)) := by
  constructor
  · rintro ⟨i,hit,info⟩
    exact ⟨witness s (project z) i,by rw [matrixOutput,hit,Option.map_some],info.2.2.2.2.2.2⟩
  · rintro ⟨w,read,_⟩
    obtain ⟨i,hit,_⟩ := Option.map_eq_some_iff.mp read
    exact conflict fresh hit ok

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
