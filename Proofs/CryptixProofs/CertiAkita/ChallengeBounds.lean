import CryptixProofs.CertiAkita.Digest
import Cryptix.CertiAkita.Fp128
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Counting accepted fp128 challenges in a 512-bit digest

A noncanonical 128-bit word fails. We count in the original space of
digests, including those failures. The unused words remain unrestricted.
-/

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle Fp128
open scoped Classical

set_option exponentiation.threshold 512

/-- No reduction modulo q and no conditioning on the draw succeeding. -/
def sample (p : F → Prop) (u : Word) : Prop := ∃ h : u.val < q, p ⟨u.val, h⟩

def triple (p : F → Prop) (d : Digest64) : Prop :=
  sample p (unpack d).1 ∧ sample p (unpack d).2.1 ∧ sample p (unpack d).2.2.1

private def widen (r : F) : Word := ⟨r.val, lt_trans r.isLt (by decide : q < 2^128)⟩

private theorem mem_image (p : F → Prop) [DecidablePred p] {u : Word}
    (h : sample p u) : u ∈ (Finset.univ.filter p).image widen := by
  obtain ⟨hu, hp⟩ := h
  exact Finset.mem_image.mpr ⟨⟨u.val,hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩, rfl⟩

private theorem cover (p : Digest64 → Prop) (s : Finset Words) (n k : ℕ)
    (size : s.card ≤ n * 2^k) (mem : ∀ d, p d → unpack d ∈ s) :
    FractionLE p ((n : ℝ) * 2^k / 2^512) := by
  refine ⟨s.image words.symm, ?_, fun d hd => Finset.mem_image.mpr
    ⟨words d, mem d hd, words.symm_apply_apply d⟩⟩
  rw [digest_card, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast Finset.card_image_le.trans size

/-- One slot, as used for a single round. -/
theorem one_rate (p : F → Prop) [DecidablePred p] (b : ℕ)
    (small : (Finset.univ.filter p).card ≤ b) :
    FractionLE (fun d : Digest64 => sample p (unpack d).1) ((b : ℝ) / 2^128) := by
  let s := (Finset.univ.filter p).image widen
  have hs : s.card ≤ b := Finset.card_image_le.trans small
  let good := s ×ˢ (Finset.univ : Finset (Word × Word × Word))
  have bound : good.card ≤ b * 2^384 := by
    rw [Finset.card_product, Finset.card_univ]
    simp only [Word, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.mul_le_mul_right _ hs
  refine (cover (fun d => sample p (unpack d).1) good b 384 bound ?_).mono_right ?_
  · intro d hd
    simp only [good, Finset.mem_product, Finset.mem_univ, and_true]
    exact mem_image p hd
  rw [show (512 : ℕ) = 384 + 128 by rfl, pow_add]
  exact le_of_eq (by field_simp)

/-- All three slots must land in the same fixed set of at most b roots.
The last 128 bits do not affect the decision. -/
theorem triple_rate (p : F → Prop) [DecidablePred p] (b : ℕ)
    (small : (Finset.univ.filter p).card ≤ b) :
    FractionLE (triple p) ((b : ℝ)^3 / 2^384) := by
  let s := (Finset.univ.filter p).image widen
  have hs : s.card ≤ b := Finset.card_image_le.trans small
  let good := s ×ˢ (s ×ˢ (s ×ˢ (Finset.univ : Finset Word)))
  have bound : good.card ≤ b^3 * 2^128 := by
    simp only [good, Finset.card_product, Finset.card_univ, Word, Fintype.card_fin,
      show b^3 = b * b * b by ring, mul_assoc]
    exact Nat.mul_le_mul hs (Nat.mul_le_mul hs (Nat.mul_le_mul_right _ hs))
  refine (cover (triple p) good (b^3) 128 bound ?_).mono_right ?_
  · intro d hd
    simp only [good, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨mem_image p hd.1, mem_image p hd.2.1, mem_image p hd.2.2⟩
  rw [Nat.cast_pow, show (512 : ℕ) = 128 + 384 by rfl, pow_add]
  exact le_of_eq (by field_simp)

end Cryptix.CertiAkita.Qrom
