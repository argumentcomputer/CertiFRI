import CryptixProofs.CertiAkita.DirectPairReportShape

/-!
# Finite checks on the declared shape and digest evidence

Both edges are enumerated explicitly. Shape checks run before reading
any column of an internally supplied candidate. A digest check uses
the complete BLAKE2b-512 output under a permitted personalization.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open ExtractRegistry (blocks positions)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)

def checkShape (wide : Bool) (radius d n bound : ℕ) : Bool :=
  decide (
    (d = 1024 ∧ n = 8*width wide ∧ bound = 65535) ∨
    (d = 256 ∧ n = 8*(4*width wide) ∧ bound = 65535) ∨
    (d = 256 ∧ n = 8*(2*width wide) ∧ bound = 65535) ∨
    (d = 1024 ∧ n = positions .first ∧ bound = 2*radius) ∨
    (d = 1024 ∧ n = positions .second ∧ bound = 2*radius) ∨
    (d = 256 ∧ n = 8*(16*blocks ⟨.first,wide⟩) ∧ bound = 15) ∨
    (d = 256 ∧ n = 8*(16*blocks ⟨.second,wide⟩) ∧ bound = 15) ∨
    (d = 1024 ∧ n = 8*width wide ∧ bound = 32768*QuadSuccessor.span + width wide*64*32768) ∨
    (d = 1024 ∧ n = 1024 ∧ bound = 8*Fold.span5 + blocks ⟨.first,wide⟩*64*8) ∨
    (d = 32 ∧ n = 1024 ∧ bound = 1) ∨
    (d = 16 ∧ n = 256 ∧ bound = 1))

theorem checkShape_iff (wide : Bool) (radius d n bound : ℕ) :
    checkShape wide radius d n bound = true ↔ ShapeOK wide radius d n bound := by
  rw [checkShape,decide_eq_true_eq]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact .source
    · exact .image
    · exact .opening
    · exact .digit .first
    · exact .digit .second
    · exact .narrow .first
    · exact .narrow .second
    · exact .sourceZ
    · exact .childZ
    · exact .firstBits
    · exact .secondBits
  · intro h
    cases h with
    | digit e | narrow e => cases e <;> simp
    | _ => simp

def checkHashBy (hash : ByteArray → ByteArray → Digest64) (tag left right : ByteArray) : Bool :=
  decide (tag = foldTag ∨ tag = rootTag ∨ tag = "IX.Akita.PFold02".toUTF8) &&
    decide (tag.size = 16) && decide (left ≠ right) &&
    decide (hash tag left = hash tag right)

def checkHash (tag left right : ByteArray) : Bool := checkHashBy hashWithPersonal tag left right

theorem checkHash_iff (tag left right : ByteArray) :
    checkHash tag left right = true ↔ HashScore tag left right := by
  simp only [checkHash,checkHashBy,Bool.and_eq_true,decide_eq_true_eq,HashScore,HashHit,and_assoc]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
