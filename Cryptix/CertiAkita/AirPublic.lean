import Cryptix.CertiAkita.AirDisclosure
import Cryptix.CertiAkita.Air

/-!
# Public opening backend for the 14-variable commitment

Only for public traces. The checker receives the expected commitment
and setup independently of the packet. It recomputes the Akita digest
from canonical 16-bit cells, enforces zero padding, and evaluates the
disclosed base table at the derived quadratic point.
-/

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128 OuterGkr

abbrev Setup := Vector F 65536
abbrev frameSize := OuterAir.byteSize 9 + byteSize

def prefixBytes (b : ByteArray) := b.extract 0 (OuterAir.byteSize 9)
def openingBytes (b : ByteArray) := b.extract (OuterAir.byteSize 9) b.size

/-- Compare the fixed sixteen limbs explicitly so the IxCC source
shape stays on the array projection path. -/
def same (a b : Commitment) : Bool :=
  (List.range 16).all fun i => a.toArray[i]?.getD 0 == b.toArray[i]?.getD 0

theorem same_iff (a b : Commitment) : same a b = true ↔ a = b := by
  simp only [same, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    apply Vector.ext
    intro i hi
    simpa [hi] using h i hi
  · rintro rfl _ _
    rfl

def check (s : Setup) (cm : Commitment) (r : Request) (b : ByteArray) : Bool :=
  if r.point.length != 14 then false
  else (decode? b).any fun t =>
    padded t && same (Fp128.commit s t) cm &&
      decide (r.value = eval r.point (packed 9 (asTrace t)))

def verifyWith (H : Oracle 9) (s : Setup) (ctx : Context) (cm : Commitment) (b : ByteArray) :=
  if b.size != frameSize then false
  else OuterAir.verifyWith H ctx cm (prefixBytes b) (openingBytes b) (check s)

def verify (s : Setup) (ctx : Context) (cm : Commitment) (b : ByteArray) :=
  verifyWith Key.blake s ctx cm b

theorem sizes : V2.byteSize 14 = 8796 ∧ OuterAir.byteSize 9 = 11340 ∧
    frameSize = 44108 ∧ OuterAir.queries 9 = 83 := by decide +kernel

theorem check_iff (s : Setup) (cm : Commitment) (r : Request) (b : ByteArray) :
    check s cm r b = true ↔ r.point.length = 14 ∧ ∃ t, decode? b = some t ∧
      padded t = true ∧ Fp128.commit s t = cm ∧
        r.value = eval r.point (packed 9 (asTrace t)) := by
  unfold check
  split
  · next bad => simp [show r.point.length ≠ 14 by simpa using bad]
  · next ok =>
    have he : r.point.length = 14 := by simpa using ok
    simp only [he, true_and, Option.any_eq_true, Bool.and_eq_true, same_iff, decide_eq_true_eq, and_assoc]

theorem accepted {H : Oracle 9} {s : Setup} {ctx : Context} {cm : Commitment} {b : ByteArray}
    (h : verifyWith H s ctx cm b = true) :
    b.size = frameSize ∧ ∃ r t, requestWith H ctx cm (prefixBytes b) = some r ∧
      r.point.length = 14 ∧ decode? (openingBytes b) = some t ∧
      padded t = true ∧ Fp128.commit s t = cm ∧
        r.value = eval r.point (packed 9 (asTrace t)) := by
  unfold verifyWith at h
  split at h
  · contradiction
  next len =>
    obtain ⟨r,run,hr⟩ := (OuterAir.verify_iff ..).mp h
    obtain ⟨size,t,ok⟩ := (check_iff ..).mp hr
    exact ⟨Decidable.byContradiction (fun ne => len (bne_iff_ne.mpr ne)), r,t,run,size,ok⟩

end Cryptix.CertiAkita.OuterAir.Disclosure
