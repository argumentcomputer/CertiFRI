import CryptixProofs.CertiAkita.QuadShellValid

/-!
# Exact sign word and joint rank distribution

The recovered signs are ordered by increasing nonzero position.
The high 203 bits choose a support rank and the low 64 bits are
independent of it. The support rank ranges over the same initial
segment as the original d256 decoder.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell

open Cryptix.CertiBlake2b (Digest64)
open QuadField (F scalar)
open Cryptix.CertiFRI.Oracle (Balanced FractionLE)
set_option exponentiation.threshold 512


private theorem sign_char (bits : ℕ) :
    let c := convert (Fp128.Sparse.sign bits 1)
    isUnit c = true ∧ (if c = -1 then 1 else 0) = bits % 2 := by
  rcases show bits % 2 = 0 ∨ bits % 2 = 1 by omega with even|odd
  · simp only [Fp128.Sparse.sign,even]
    decide +kernel
  · simp only [Fp128.Sparse.sign,odd]
    decide +kernel

private theorem sign_count (mask : List Bool) (bits : ℕ) :
    let xs := (Fp128.Sparse.expand mask [] bits 0).map convert
    signBits xs = bits % 2^((xs.filter isUnit).length) := by
  induction mask generalizing bits with
  | nil => simp [Fp128.Sparse.expand,signBits,Nat.mod_one]
  | cons a mask ih =>
    cases a with
    | false =>
      have zero : isUnit (convert 0) = false := by decide
      simp [Fp128.Sparse.expand,signBits,zero,ih]
    | true =>
      obtain ⟨unit,bit⟩ := sign_char bits
      simp [Fp128.Sparse.expand,signBits,unit,bit,ih,Nat.pow_succ',Nat.mod_mul]

private theorem original_expansion (d w k : ℕ) (x : Fin (2^k)) :
    ∃ mask, (Fp128.UnitShell.decode d w k x).toList =
      Fp128.Sparse.expand mask [] x.val 0 := by
  unfold Fp128.UnitShell.decode
  exact ⟨_,rfl⟩

attribute [local irreducible] Fp128.UnitShell.decode

private theorem expansion (x : Slot) :
    ∃ mask, (decode x).toList = (Fp128.Sparse.expand mask [] x.val 0).map convert := by
  obtain ⟨mask,eq⟩ := original_expansion 256 64 267 x
  rw [decode,Vector.toList_map,eq]
  exact ⟨mask,rfl⟩

theorem signs_decode (x : Slot) :
    signBits (decode x).toList = x.val % 2^64 := by
  obtain ⟨mask,eq⟩ := expansion x
  have wt := (decode_valid x).1
  rw [eq] at wt ⊢
  have h := sign_count mask x.val
  dsimp only at h
  rw [wt] at h
  exact h

theorem signWord_val (d : Digest64) :
    (signWord (draw d)).val = (slot d).val % 2^64 := by
  change signBits (decode (slot d)).toList % 2^64 = _
  rw [signs_decode,Nat.mod_mod]

theorem rank_val (d : Digest64) :
    (supportRank (draw d)).val = (slot d).val / 2^64 := by
  have bound : (slot d).val / 2^64 < 2^203 := by
    rw [Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_add]
    exact (slot d).isLt
  change encode (draw d) / 2^64 % 2^203 = _
  rw [encode_draw,Nat.mod_eq_of_lt bound]

def split : Slot ≃ Fin (2^203) × Fin (2^64) :=
  (finCongr (show 2^267 = (2 : ℕ)^203 * 2^64 by rw [← Nat.pow_add])).trans
    finProdFinEquiv.symm

theorem split_draw (d : Digest64) :
    split (slot d) = (supportRank (draw d),signWord (draw d)) :=
  Prod.ext (Fin.ext (rank_val d).symm) (Fin.ext (signWord_val d).symm)

theorem slot_balanced : Balanced slot := Fp128.UnitShell.slot_balanced .d256

theorem joint_balanced :
    Balanced (fun d => (supportRank (draw d),signWord (draw d))) :=
  ((Balanced.of_equiv split).comp slot_balanced).congr split_draw

theorem sign_balanced : Balanced (fun d => signWord (draw d)) :=
  Balanced.snd.comp joint_balanced

theorem rank_balanced : Balanced (fun d => supportRank (draw d)) :=
  Balanced.fst.comp joint_balanced

end Cryptix.CertiAkita.QuadShell
