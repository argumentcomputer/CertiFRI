import CryptixProofs.CertiAkita.DirectTailSignRowsShape

/-!
# Executable score test for the signed comparison

The finite shape check precedes the coefficient and matrix scans.
A single setup receipt is reused across all supplied rows.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open DigitCheck (shape)
open Product.Physical

def verifyShape (a : Profile) (d n b : ℕ) : Bool :=
  decide (
    (d = 256 ∧ n = 8*(16*blocks a) ∧ b = R a+8) ∨
    (d = 32 ∧ n = 1024 ∧ b = R a+1) ∨
    (d = 16 ∧ n = 256 ∧ b = R a+1) ∨
    (d = 1024 ∧ n = 256 ∧ b = R a+height a) ∨
    (d = 256 ∧ n = 8*(2*blocks a) ∧ b = 2*R a) ∨
    (d = 32 ∧ n = 1024 ∧ b = 2*R a) ∨
    (d = 16 ∧ n = 256 ∧ b = 2*R a) ∨
    (d = 1024 ∧ n = ExtractRegistry.positions .second ∧ b = 16) ∨
    (d = 256 ∧ n = 8*(16*ExtractRegistry.blocks (shape .second a)) ∧ b = 15) ∨
    (d = 32 ∧ n = 1024 ∧ b = 1) ∨
    (d = 16 ∧ n = 256 ∧ b = 1))

theorem verifyShape_iff (a : Profile) (d n b : ℕ) :
    verifyShape a d n b = true ↔ RowShape a d n b := by
  rw [verifyShape,decide_eq_true_eq]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact .image
    · exact .imageFirst
    · exact .imageSecond
    · exact .response
    · exact .opening
    · exact .openingFirst
    · exact .openingSecond
    · exact .digit
    · exact .narrow
    · exact .firstBits
    · exact .secondBits
  · intro ok
    cases ok <;> simp

def verifyRow (a : Profile) (s : Array F) : Pair.Output → Bool
  | .digest _ _ _ => false
  | .row wide d n bound x y =>
    decide (wide = (shape .second a).wide) && verifyShape a d n bound &&
      Pair.Check.row s bound x y

theorem verifyRow_iff {a : Profile} {s : Array F} (pin : QuadSetup.Receipt a.capacity s)
    (out : Pair.Output) : verifyRow a s out = true ↔ RowScore a s out := by
  cases out with
  | digest => simp [verifyRow,RowScore]
  | row wide d n b x y =>
    simp only [verifyRow,RowScore,Bool.and_eq_true,decide_eq_true_eq,verifyShape_iff]
    constructor
    · rintro ⟨⟨w,ok⟩,row⟩
      exact ⟨w,pin,ok,(Pair.Check.row_iff _ _ _ _ (ok.room.trans_eq pin.size.symm)).mp row⟩
    · rintro ⟨w,_,ok,row⟩
      exact ⟨⟨w,ok⟩,(Pair.Check.row_iff _ _ _ _ (ok.room.trans_eq pin.size.symm)).mpr row⟩

end Cryptix.CertiAkita.Direct.Tail.Sign
