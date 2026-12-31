import Cryptix.CertiAkita.CommitBindingDisclosure

/-!
# Checking bounded matrix evidence under the shared public setup

A stage fixes the dimensions and the digit alphabet. The checker
uses packed matrix arithmetic. Its specification uses the ordinary
negacyclic product on the exact same scalar stream. The diagnostic
selector only inspects digit arrays taken from the two given grids.
-/

namespace Cryptix.CertiAkita.Fp128.CommitBinding

def Stage.width : Stage → Nat
  | .a => 52
  | .b => 344
  | .first => 2048
  | .last => 256

def Stage.dimension : Stage → Nat
  | .a => 512
  | .b => 64
  | .first => 32
  | .last => 16

def Stage.radius : Stage → Nat
  | .a => 512
  | .b => 4
  | .first | .last => 1

theorem Stage.fits (stage : Stage) : stage.width * stage.dimension ≤ 65536 := by
  cases stage <;> decide

abbrev Input (stage : Stage) := Fin stage.width → Poly q stage.dimension

structure Evidence (stage : Stage) where
  left : Input stage
  right : Input stage

namespace Evidence

variable {stage : Stage}

private def same (x y : Input stage) : Bool :=
  (List.finRange stage.width).all fun j =>
    (List.finRange stage.dimension).all fun k => x j k == y j k

private theorem same_iff (x y : Input stage) : same x y = true ↔ x = y := by
  simp only [same, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
  exact ⟨fun h => funext fun i => funext (h i), fun h _ _ => by rw [h]⟩

private def bounded (x : Input stage) : Bool :=
  (List.finRange stage.width).all fun j =>
    (List.finRange stage.dimension).all fun k =>
      decide ((x j k + Fin.ofNat q stage.radius).val < 2 * stage.radius)

private theorem range_iff (x : F) (m : Nat) :
    (x + Fin.ofNat q m).val < 2*m ↔ ∃ u, u < 2*m ∧ x = Fin.ofNat q u - Fin.ofNat q m := by
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [Fin.ofNat_val_eq_self]
    grind only
  · rintro ⟨u,hu,rfl⟩
    rw [show (Fin.ofNat q u - Fin.ofNat q m + Fin.ofNat q m) = Fin.ofNat q u by grind only,
      Fin.val_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hu

private theorem bounded_iff (x : Input stage) : bounded x = true ↔ Bounded stage.radius x := by
  simp only [bounded, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq,
    Bounded, range_iff]

/-- This check only uses the two matrix inputs, stage and public setup.
It has no access to the opening verifier, grids or oracle. -/
def check (s : Setup) (e : Evidence stage) : Bool :=
  !same e.left e.right && bounded e.left && bounded e.right &&
    image s e.left stage.fits == image s e.right stage.fits

theorem check_iff (s : Setup) (e : Evidence stage) :
    check s e = true ↔ Mismatch s stage.radius e.left e.right := by
  have spec (x : Input stage) :
      image s x stage.fits = directImage (Poly.read s.get) x :=
    image_correct s x stage.fits _ fun _ h => by
      have := Nat.lt_of_lt_of_le h stage.fits
      simp [Poly.read,this]
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    same_iff, bounded_iff, beq_iff_eq, spec, and_assoc, Mismatch, ne_eq]

end Evidence

/-- The witness set consists only of the actual input pairs from the
chosen layer, in source block order. Neither operand is chosen freely. -/
def pairs (s : Setup) (x y : Grid) : (stage : Stage) → List (Evidence stage)
  | .a => List.ofFn (fun i : Fin 8 => ⟨innerDigits x i,innerDigits y i⟩)
  | .b =>
    let u := blocks s x
    let v := blocks s y
    List.ofFn (fun i : Fin 8 => ⟨outerDigits (u.get i), outerDigits (v.get i)⟩)
  | .first => [⟨compressionDigits (stack s (blocks s x)) (by decide),
      compressionDigits (stack s (blocks s y)) (by decide)⟩]
  | .last => [⟨compressionDigits (first s (stack s (blocks s x))) (by decide),
      compressionDigits (first s (stack s (blocks s y))) (by decide)⟩]

theorem pairs_iff (s : Setup) (x y : Grid) (stage : Stage) :
    (∃ e ∈ pairs s x y stage, Evidence.check s e = true) ↔ AtMap s x y stage := by
  cases stage <;> simp only [pairs, Evidence.check_iff, AtMap, List.mem_ofFn,
    List.mem_singleton, exists_eq_left, Stage.radius]
  case first => rfl
  case last => rfl
  all_goals
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,⟨i,rfl⟩,h⟩

end Cryptix.CertiAkita.Fp128.CommitBinding

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128.CommitBinding (Stage Evidence pairs)

/-- The selected evidence is completely determined by the disclosure,
reference grid, setup and stage. Invalid disclosures, other stages and
identical grids give no evidence. -/
def evidence? (s : Setup) (g : Grid) (b : ByteArray) (stage : Stage) : Option (Evidence stage) := do
  let t ← decode? (openingBytes b)
  if Fp128.CommitBinding.select s t g = some stage then
    (pairs s t g stage).find? (Evidence.check s)
  else none

theorem evidence_checked (s : Setup) (g : Grid) (b : ByteArray) (stage : Stage)
    (e : Evidence stage) (h : evidence? s g b stage = some e) :
    MapEvent s g b stage ∧ Evidence.check s e = true ∧
      ∃ t, decode? (openingBytes b) = some t ∧ e ∈ pairs s t g stage := by
  unfold evidence? at h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next sel =>
    exact ⟨⟨t,ht,sel,Fp128.CommitBinding.select_map s t g stage sel⟩,
      List.find?_some h, t,ht,List.mem_of_find?_eq_some h⟩
  · cases h

theorem mapEvent_evidence (s : Setup) (g : Grid) (b : ByteArray) (stage : Stage)
    (h : MapEvent s g b stage) :
    ∃ e, evidence? s g b stage = some e ∧ Evidence.check s e = true := by
  have someE : (evidence? s g b stage).isSome = true := by
    obtain ⟨t,read,sel,atMap⟩ := h
    unfold evidence?
    rw [read]
    change (if _ then _ else none).isSome = true
    rw [ite_eq_left sel, List.find?_isSome]
    exact (Fp128.CommitBinding.pairs_iff s t g stage).mpr atMap
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp someE
  exact ⟨e,he,(evidence_checked s g b stage e he).2.1⟩

end Cryptix.CertiAkita.OuterAir.Disclosure
