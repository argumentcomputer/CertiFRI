import Cryptix.CertiAkita.AirWork
import Cryptix.CertiAkita.DisclosureBudget
import Cryptix.CertiAkita.QuadraticRoot

/-!
# Public AIR replay with a quadratic opening message

The first 44,108 bytes contain the higher-work AIR prefix and a fully
disclosed grid. The last 512 bytes must be the canonical quadratic first
message at the derived point. The verifier recomputes the commitment.
This experiment gives no succinct or private opening.
-/

namespace Cryptix.CertiAkita.OuterAir.WorkRoot

open Fp128 OuterGkr

abbrev size := Disclosure.frameSize + 512

def core (b : ByteArray) := b.extract 0 Disclosure.frameSize
def payload (b : ByteArray) := b.extract Disclosure.frameSize b.size
def pre (b : ByteArray) := Disclosure.prefixBytes (core b)

def pack (s : Disclosure.Setup) (g : Grid) (body : ByteArray) (point : QuadraticRoot.Point) :=
  body ++ Disclosure.encode g ++ QuadraticRoot.encode (QuadraticRoot.opening s g point)

theorem layout (s : Disclosure.Setup) (g : Grid) (body : ByteArray)
    (point : QuadraticRoot.Point) (width : body.size = byteSize 9) :
    let b := pack s g body point
    b.size = size ∧ core b = body ++ Disclosure.encode g ∧ pre b = body ∧
      payload b = QuadraticRoot.encode (QuadraticRoot.opening s g point) := by
  have len : (body ++ Disclosure.encode g).size = Disclosure.frameSize := by
    rw [ByteArray.size_append, width, Disclosure.encode_size]
  have bodyEq : core (pack s g body point) = body ++ Disclosure.encode g :=
    ByteArray.extract_append_eq_left len.symm
  refine ⟨?_,bodyEq,?_,?_⟩
  · rw [pack, ByteArray.size_append, len, QuadraticRoot.encode_size]
  · rw [pre, bodyEq, Disclosure.prefixBytes, ByteArray.extract_append_eq_left width.symm]
  · rw [payload, pack, ByteArray.extract_append_eq_right len.symm ByteArray.size_append]

def verifyWith (H : Oracle 9) (s : Disclosure.Setup) (ctx : Context)
    (cm : Commitment) (b : ByteArray) : Bool :=
  if b.size != size then false
  else (requestWith H ctx cm (pre b)).any fun r =>
    (Disclosure.recover? (core b)).any fun g =>
      padded g && QuadraticRoot.check s g r (payload b) &&
        Disclosure.same (commit s g) cm

theorem verify_iff (H : Oracle 9) (s : Disclosure.Setup) (ctx : Context)
    (cm : Commitment) (b : ByteArray) :
    verifyWith H s ctx cm b = true ↔
    b.size = size ∧ ∃ r g, requestWith H ctx cm (pre b) = some r ∧
      Disclosure.recover? (core b) = some g ∧ padded g = true ∧
      QuadraticRoot.check s g r (payload b) = true ∧ commit s g = cm := by
  unfold verifyWith
  by_cases sz : b.size = size
  · rw [ite_eq_right (by simp [sz]), and_iff_right sz]
    simp only [Option.any_eq_true, Bool.and_eq_true, Disclosure.same_iff, and_assoc]
    constructor
    · rintro ⟨r,run,g,h⟩
      exact ⟨r,g,run,h⟩
    · rintro ⟨r,g,run,h⟩
      exact ⟨r,run,g,h⟩
  · rw [ite_eq_left (bne_iff_ne.mpr sz)]
    exact ⟨fun e => (by cases e), fun h => False.elim (sz h.1)⟩

def verify (b : ByteArray) : Bool :=
  if b.size != size then false
  else (setup? seed).any fun s => verifyWith Work.challenge s Example.context Example.commitment b

theorem accepts (b : ByteArray) (ok : verify b = true) :
    b.size = size ∧ ∃ s r g, setup? seed = some s ∧
      Work.request? 9 Example.context Example.commitment (pre b) = some r ∧
      Disclosure.recover? (core b) = some g ∧ padded g = true ∧
      QuadraticRoot.check s g r (payload b) = true ∧ commit s g = Example.commitment := by
  unfold verify at ok
  split at ok
  · contradiction
  obtain ⟨s,hs,run⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨sz,r,g,steps⟩ := (verify_iff ..).mp run
  exact ⟨sz,s,r,g,hs,steps⟩

end Cryptix.CertiAkita.OuterAir.WorkRoot
