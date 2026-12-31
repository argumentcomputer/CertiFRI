import CryptixProofs.CertiAkita.V7TailBalancedBase
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Exact uniform projection of the v7 tail

Unpack 24 digests by a bijection, retain the first 188 of 192
words, split off the first word, then reduce each word modulo its
own power of two. The joint map has equal-sized fibers. This is a
finite counting result on the specified row type and has no
hypothesis about the distribution of real verifier calls.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b.P3Bridge
open Qrom.Chain (Row)
open scoped Classical

private def asP3 : Cryptix.CertiBlake2b.Digest64 ≃ Digest64 :=
  ⟨toP3Digest,ofP3Digest,ofP3Digest_toP3Digest,toP3Digest_ofP3Digest⟩

theorem balanced_word : Balanced word := by
  have convert : Balanced (fun row : Row 23 => toP3Digest ∘ row) :=
    (Balanced.of_equiv asP3).postcomp
  exact (Balanced.of_equiv (V7Sample.unpack 24)).comp convert

theorem balanced_parts :
    Balanced (fun row : Row 23 => (word row 0,wordAt row)) := by
  let initial : Fin 188 → Fin 192 := Fin.castLE (by decide)
  have take : Balanced (fun w : Fin 192 → UInt64 => w ∘ initial) :=
    Balanced.precomp_injective (Fin.castLE_injective (by decide))
  exact (Balanced.finConsSplit 187).comp (take.comp balanced_word)

theorem low {n : ℕ} (le : n ≤ 32) :
    Balanced (fun w : UInt64 => Fin.ofNat (2^n) w.toNat) := by
  have h : n ≤ 64 := by omega
  exact (Balanced.finMod h).comp (Balanced.of_equiv uint64EquivFin)

theorem balanced {n : ℕ} (le : n ≤ 32) : Balanced (projection n) :=
  ((low (n := 28) (by decide)).prodMap ((low le).postcomp (ι := Fin 187))).comp balanced_parts

theorem fraction {n : ℕ} (le : n ≤ 32) {P : Challenges n → Prop} {ε : ℝ}
    (bound : FractionLE P ε) : FractionLE (fun row => P (projection n row)) ε :=
  FractionLE.comap (balanced le) bound

end Cryptix.CertiAkita.V7.Tail
