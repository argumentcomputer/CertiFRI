import CryptixProofs.CertiAkita.CoordinatePairReadout

/-!
# What a distinct accepted pair certifies

The two probes share their ticket and seven words. If the B inputs
agree the deterministic extractor obtains the matrix image and both
carrier projections for the selected coordinate. Otherwise the two
accepted replies supply a witness for the setup's matrix relation.
One recovered coordinate does not determine the other seven.
-/

namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair

open Fp128 OuterAir Paired.Pinned
open FirstFold (Setup)
open QuadraticResponse (Response)

abbrev Answers := Fin 2 → Reply

def block (i : Fin 8) (c d : Seed) (z : Answers) : Option Response :=
  Coordinate.block? i (sample c) (sample d) (z 0).2 (z 1).2

def select (s : Setup) (i : Fin 8) (c d : Seed) (z : Answers) :
    Option (Response ⊕ MatrixWitness.Witness) :=
  if c i = d i then none
  else if (z 0).1 = (z 1).1 then (block i c d z).map Sum.inl
  else some (.inr (MatrixWitness.input s (z 0).1 (z 1).1))

def Recovered (s : Setup) (t : Paired.Ticket) (i : Fin 8) (c d : Seed) (z : Answers) : Prop :=
  c i ≠ d i ∧ (z 0).1 = (z 1).1 ∧
    ∃ y, block i c d z = some y ∧ Coordinate.AtBlock s t.1.point (opening t (z 0)) i y

def Conflict (s : Setup) (t : Paired.Ticket) (i : Fin 8) (c d : Seed) (z : Answers) : Prop :=
  c i ≠ d i ∧ (z 0).1 ≠ (z 1).1 ∧
    check s t c (z 0) ∧ check s t d (z 1) ∧
    FirstFold.inputPayload s (z 0).1 = t.1.cm ∧
    FirstFold.inputPayload s (z 1).1 = t.1.cm ∧
    MatrixWitness.Relation s (MatrixWitness.input s (z 0).1 (z 1).1)

variable {s : Setup} {t : Paired.Ticket} {i : Fin 8} {c d : Seed} {z : Answers}

theorem Recovered.block_output (h : Recovered s t i c d z) :
    ∃ y, select s i c d z = some (.inl y) ∧
      Coordinate.AtBlock s t.1.point (opening t (z 0)) i y := by
  obtain ⟨fresh,same,y,hit,atBlock⟩ := h
  exact ⟨y,by rw [select,ite_eq_right fresh,ite_eq_left same,hit,Option.map_some],atBlock⟩

theorem Conflict.matrix_output (h : Conflict s t i c d z) :
    ∃ w, select s i c d z = some (.inr w) ∧ MatrixWitness.Relation s w :=
  ⟨_,by rw [select,ite_eq_right h.1,ite_eq_right h.2.1],h.2.2.2.2.2.2⟩

theorem apart (i : Fin 8) (c : Seed) (a : Qrom.Word) (fresh : c i ≠ replace i c a i)
    (j : Fin 8) : (sample c).get j ≠ (sample (replace i c a)).get j ↔ j = i := by
  rw [sample,sample,get_ofFn,get_ofFn,Track.distinct]
  by_cases h : j = i
  · subst j
    exact iff_of_true fresh rfl
  · simp [replace,h]

attribute [local irreducible] FirstFold.checkRows Track.sample Coordinate.block?

theorem outcome {a : Qrom.Word} (fresh : c i ≠ replace i c a i)
    (ok : ∀ j, check s t (tape c (replace i c a) j) (z j)) :
    Recovered s t i c (replace i c a) z ∨ Conflict s t i c (replace i c a) z := by
  have first : check s t c (z 0) := ok 0
  have second : check s t (replace i c a) (z 1) := ok 1
  by_cases same : (z 0).1 = (z 1).1
  · have neighbor : FirstFold.checkRows s t.1.cm (request t) t.1.point
        (Paired.again (opening t (z 0)) (z 1).2) (sample (replace i c a)) = true := by
      change FirstFold.checkRows s t.1.cm (request t) t.1.point
        ⟨t.1.msg,(z 0).1,t.1.es,(z 1).2⟩ (sample (replace i c a)) = true
      rw [same]
      exact second
    exact .inl ⟨fresh,same,Coordinate.accepted (s := s) (p := t.1.point)
      (o := opening t (z 0)) (i := i) (a := sample c) (b := sample (replace i c a))
      (w := (z 1).2) (cm := t.1.cm) (r := request t) (sample_valid c i)
      (sample_valid (replace i c a) i) (apart i c a fresh) first neighbor⟩
  · exact .inr ⟨fresh,same,first,second,payload first,payload second,
      MatrixWitness.input_relation same ((payload first).trans (payload second).symm)⟩

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair
