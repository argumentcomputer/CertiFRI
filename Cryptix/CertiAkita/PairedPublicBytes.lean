import Cryptix.CertiAkita.PairedPublicFixture

/-!
# Comparing an APQ2 frame with a fixed public statement

The expected statement already fixes all 324 initial bytes, including
the canonical field representation. The byte comparison and the
general parser with caller authorization give exactly the same Bool on
all inputs. Both paths use the same scoped AIR and fold oracles.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128
open Cryptix.CertiBlake2b (Digest64)

namespace Public

def payload (bs : ByteArray) := bs.extract 324 bs.size

def framedFor (expected : Statement) (bs : ByteArray) : Bool :=
  bs.size < 100000 && bs.extract 0 324 == header ++ scopeBytes expected

private theorem prefix_size (expected : Statement) :
    (header ++ scopeBytes expected).size = 324 := by
  rw [ByteArray.size_append,header_size,scope_size]

theorem payload_encode (expected : Statement) (b : ByteArray) :
    payload (encode expected b) = b := by
  rw [payload,encode,← ByteArray.append_assoc]
  exact ByteArray.extract_append_eq_right (prefix_size expected).symm ByteArray.size_append

theorem framedFor_iff (expected : Statement) (bs : ByteArray) :
    framedFor expected bs = true ↔ parse? bs = some (expected,payload bs) := by
  rw [framedFor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,parse_iff]
  apply and_congr_right
  intro _
  constructor
  · intro eq
    rw [encode,← ByteArray.append_assoc,← eq,payload,
      ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
      ByteArray.extract_zero_max_size]
  · intro eq
    have read := ByteArray.extract_append_eq_left (b := payload bs) (prefix_size expected).symm
    rw [encode,← ByteArray.append_assoc] at eq
    rwa [eq] at read

def verifyBytes (expected : Statement) (s : FirstFold.Setup)
    (context : Digest64 → OuterGkr.Context) (bs : ByteArray) : Bool :=
  framedFor expected bs &&
    Paired.verifyWith (fun k => Work.filter k (raw expected k)) (fold expected) s
      (context expected.claim) expected.cm (payload bs)

attribute [local irreducible] parse? Paired.verifyWith

theorem verifyBytes_eq (expected : Statement) (s : FirstFold.Setup)
    (context : Digest64 → OuterGkr.Context) (bs : ByteArray) :
    verifyBytes expected s context bs = verifyFor expected s context bs := by
  apply Bool.eq_iff_iff.mpr
  rw [verifyBytes,Bool.and_eq_true,framedFor_iff,verifyFor_iff]
  constructor
  · rintro ⟨parse,passed⟩
    refine ⟨?_,_,parse⟩
    rw [verify,verifyWith,parse]
    exact passed
  · rintro ⟨yes,b,parse⟩
    have eq : payload bs = b := by
      rw [← ((parse_iff ..).mp parse).2,payload_encode]
    rw [verify,verifyWith,parse] at yes
    rw [eq]
    exact ⟨parse,yes⟩

end Public

namespace PublicFixture.Bytes

def verify (bs : ByteArray) : Bool :=
  if bs.size ≥ 100000 then false
  else (setup? seed).any fun s => Public.verifyBytes expected s context bs

theorem verify_eq (bs : ByteArray) : verify bs = PublicFixture.verify bs := by
  simp only [verify,PublicFixture.verify,Public.verifyBytes_eq]

theorem accepts (bs : ByteArray) (ok : verify bs = true) :
    bs.size < 100000 ∧ ∃ (s : FirstFold.Setup) (o : Paired.Proof),
      setup? seed = some s ∧ Public.verifyFor expected s context bs = true ∧
      Public.parse? bs = some (expected,Paired.encode o) ∧
      Public.encode expected (Paired.encode o) = bs ∧
      Paired.Fits o ∧ (Paired.encode o).size < 99676 :=
  PublicFixture.accepts bs ((verify_eq bs).symm.trans ok)

end PublicFixture.Bytes
end Cryptix.CertiAkita.OuterAir.Paired
