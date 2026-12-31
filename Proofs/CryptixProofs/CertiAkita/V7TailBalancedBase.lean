import CryptixProofs.CertiAkita.LinkedPath
import CryptixProofs.CertiAkita.V7SampleWords
import CryptixProofs.CertiAkita.V7SampleBits
import Cryptix.CertiBlake2b.P3Bridge

/-!
# Ordered bit fields in a 24-digest v7 tail

Index zero supplies the 28-bit grinding challenge. Query j reads the
low n bits of word j + 1, leaving four unused words at the end. These
functions only inspect the supplied finite row of digests.
-/

namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiBlake2b.P3Bridge
open Qrom.Chain (Row)

abbrev Challenges (n : ℕ) := Fin (2^28) × (Fin 187 → Fin (2^n))

def word (row : Row 23) (i : Fin 192) : UInt64 :=
  V7Sample.words (m := 24) (toP3Digest ∘ row) i

def index (j : Fin 187) : Fin 192 := ⟨j.val + 1,by omega⟩

def wordAt (row : Row 23) (j : Fin 187) : UInt64 := word row (index j)

def projection (n : ℕ) (row : Row 23) : Challenges n :=
  (Fin.ofNat (2^28) (word row 0).toNat, fun j => Fin.ofNat (2^n) (wordAt row j).toNat)

theorem projection_fst (n : ℕ) (row : Row 23) :
    (projection n row).1.val = (word row 0).toNat % 2^28 := rfl

theorem projection_snd (n : ℕ) (row : Row 23) (j : Fin 187) :
    ((projection n row).2 j).val = (wordAt row j).toNat % 2^n := rfl

theorem index_injective : Function.Injective index := by
  intro j k h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

theorem index_ne_zero (j : Fin 187) : index j ≠ 0 := by
  intro h
  exact Nat.succ_ne_zero j.val (congrArg Fin.val h)

theorem index_end (j : Fin 187) : (index j).val < 188 := Nat.succ_lt_succ j.isLt

end Cryptix.CertiAkita.V7.Tail
