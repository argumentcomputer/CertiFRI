import CryptixProofs.CertiAkita.MatrixWitnessBits
import CryptixProofs.CertiAkita.MatrixWitnessStandard
import CryptixProofs.CertiAkita.MatrixWitnessPublic

/-!
# Fixed output format for metered matrix extraction

The all-zero output represents absence. A present output occupies the
same fixed circuit width including zero padding. Outside the specified
integer ranges no encoding is available. Both extraction programs
always have encodable results under their stated premises.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128 OuterGkr
open FirstFold (Setup)

namespace Bits

def within (w : Witness) : Bool :=
  (List.finRange w.stage.width).all fun j =>
    (List.finRange w.stage.dimension).all fun k =>
      decide ((w.coeff j k).natAbs ≤ limit w.stage)

theorem within_iff (w : Witness) : within w = true ↔ Valid w := by
  simp [within, Valid]

def code : Option Witness → Option (Meter.Word (3 + capacity))
  | none => some (fun _ => false)
  | some w => if within w then some (word w) else none

theorem live (w : Witness) : word w (Fin.castAdd capacity 0) = true := by
  rw [word, Fin.append_left, present]

private theorem distinct (w : Witness) : word w ≠ fun _ => false := by
  intro e
  have h := live w
  rw [e] at h
  cases h

theorem unique {a b : Option Witness} {v : Meter.Word (3 + capacity)}
    (left : code a = some v) (right : code b = some v) : a = b := by
  have good (w : Witness) (h : code (some w) = some v) : Valid w ∧ word w = v := by
    rw [code] at h
    split at h
    · next yes => exact ⟨(within_iff w).mp yes,Option.some.inj h⟩
    · cases h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some w => exact False.elim (distinct w ((good w right).2.trans (Option.some.inj left).symm))
  | some u =>
    cases b with
    | none => exact False.elim (distinct u ((good u left).2.trans (Option.some.inj right).symm))
    | some w =>
      obtain ⟨a,e⟩ := good u left
      obtain ⟨b,f⟩ := good w right
      exact congrArg some (word_inj a b (e.trans f.symm))

end Bits

def output : Meter.Output (Option Witness) :=
  ⟨3 + Bits.capacity, Bits.code, Bits.unique⟩

theorem width : output.width = 532483 := rfl

theorem relation_code {s : Setup} {w : Witness} (h : Relation s w) :
    output.code (some w) = some (Bits.word w) := by
  change Bits.code (some w) = _
  rw [Bits.code, ite_eq_left ((Bits.within_iff w).mpr h.2.1)]

theorem encodable {s : Setup} {a : Option Witness}
    (verified : ∀ w, a = some w → Relation s w) : ∃ v, output.code a = some v := by
  cases a with
  | none => exact ⟨fun _ => false,rfl⟩
  | some w => exact ⟨_,relation_code (verified w rfl)⟩

theorem pinned_code {s : Setup} (pin : Example.pin? = some s) (b : ByteArray) (H : Hash) :
    ∃ v, output.code ((extract s b).run H) = some v :=
  encodable (s := s) fun _ h => (emitted (fun _ : Unit => b) (z := ()) pin h).1

theorem public_code (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray) (H : Hash) :
    ∃ v, output.code ((extractPublic s ctx g b).run H) = some v :=
  encodable (s := s) fun _ h => (public_emitted s ctx g b H h).1

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
