import CryptixProofs.CertiAkita.DirectTailZFold
import CryptixProofs.CertiAkita.DirectTailPathBinding
import CryptixProofs.CertiAkita.DirectPairWireLists
import CryptixProofs.CertiAkita.DirectPairKernel

/-!
# Matrix evidence shapes for the tail signed comparison

The profile fixes the largest amplitude admissible at the energy
gate. Both observations use the same setup. A digest pair never
counts as row evidence, even if its personalization is valid for a
different verifier experiment.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open DigitCheck (shape)
open Product.Physical

def R (a : Profile) := (maxEnergy a).sqrt

inductive RowShape (a : Profile) : ℕ → ℕ → ℕ → Prop
  | image : RowShape a 256 (8*(16*blocks a)) (R a+8)
  | imageFirst : RowShape a 32 1024 (R a+1)
  | imageSecond : RowShape a 16 256 (R a+1)
  | response : RowShape a 1024 256 (R a+height a)
  | opening : RowShape a 256 (8*(2*blocks a)) (2*R a)
  | openingFirst : RowShape a 32 1024 (2*R a)
  | openingSecond : RowShape a 16 256 (2*R a)
  | digit : RowShape a 1024 (ExtractRegistry.positions .second) 16
  | narrow : RowShape a 256 (8*(16*ExtractRegistry.blocks (shape .second a))) 15
  | firstBits : RowShape a 32 1024 1
  | secondBits : RowShape a 16 256 1

variable {a : Profile} {s : Array F} {d n b : ℕ}

theorem RowShape.room (h : RowShape a d n b) : n*d ≤ a.capacity := by
  cases h <;> cases a <;> decide +kernel

theorem RowShape.fits (h : RowShape a d n b) : Pair.Wire.RowFits d n b := by
  cases h <;> cases a <;> decide +kernel

def RowScore (a : Profile) (s : Array F) : Pair.Output → Prop
  | .digest _ _ _ => False
  | .row wide d n bound x y =>
    wide = (shape .second a).wide ∧ QuadSetup.Receipt a.capacity s ∧
      RowShape a d n bound ∧ Pair.SharedRow s x y bound

theorem RowScore.fits {out : Pair.Output} (ok : RowScore a s out) :
    Pair.Wire.Fits (some out) := by
  cases out with
  | digest => exact False.elim ok
  | row => exact ok.2.2.1.fits

theorem radius_le {e : ℕ} (small : e ≤ maxEnergy a) : e.sqrt ≤ R a :=
  Nat.sqrt_le_sqrt small

end Cryptix.CertiAkita.Direct.Tail.Sign
