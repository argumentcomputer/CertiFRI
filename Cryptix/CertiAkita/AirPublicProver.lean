import Cryptix.CertiAkita.AirPublic
import Cryptix.CertiAkita.AirGenerate

/-!
# Public trace proof generation

Build the commitment from the same grid used to create GKR, the AIR
messages and the 16-bit disclosure. Return the commitment separately
so a verifier can compare it to its own expected statement.
-/

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128 OuterGkr

def prove? (s : Setup) (ctx : Context) (tries : Nat) (g : Grid) :
    Option (Commitment × ByteArray) := do
  if !padded g then return ← none
  let opening ← encode? g
  let cm := Fp128.commit s g
  let (b,_) ← Prover.generate? 9 tries ctx cm (asTrace g)
  return (cm,b ++ opening)

theorem generated {s : Setup} {ctx : Context} {tries : Nat} {g : Grid}
    {cm : Commitment} {b : ByteArray} (h : prove? s ctx tries g = some (cm,b)) :
    cm = Fp128.commit s g ∧ b.size = frameSize ∧
      padded g = true ∧ decode? (openingBytes b) = some g ∧
      ∃ req, Prover.generate? 9 tries ctx cm (asTrace g) = some (prefixBytes b,req) := by
  unfold prove? at h
  split at h
  · cases h
  next pad =>
    obtain ⟨opening,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨proof,r⟩,gen,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨_,p,_,_,parsed,_⟩ := Prover.generate_trace gen
    have size := parse_size _ _ _ parsed
    have read := (decode_iff ..).mpr ((encode_iff ..).mp ho)
    have len := decode_size _ _ read
    refine ⟨rfl, by rw [ByteArray.size_append,size,len], by simpa using pad, ?_,r,?_⟩
    · rw [openingBytes, ByteArray.extract_append_eq_right size.symm ByteArray.size_append]
      exact read
    · rw [prefixBytes, ByteArray.extract_append_eq_left size.symm]
      exact gen

end Cryptix.CertiAkita.OuterAir.Disclosure
