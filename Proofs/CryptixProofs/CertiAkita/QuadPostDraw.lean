import Cryptix.CertiAkita.QuadPost
import CryptixProofs.CertiAkita.QuadDraw
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# The separate work and unweighted quadratic sample rates

The first two slots have 256 uniform bits. An upper bound for a
successful draw with work can ignore both coordinates and inspect
the third slot alone.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p F E L model)
open scoped Classical

set_option exponentiation.threshold 512


open Cryptix.CertiFRI.Oracle (Balanced)
open Qrom (Word)

private theorem pair_card (n : ℕ) : Fintype.card (Fin (2^n) × Fin (2^n)) = 2^(n+n) := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_add]

private def splitWords : Digest64 ≃ (Word × Word) × (Word × Word) :=
  Qrom.words.trans (Equiv.prodAssoc Word Word (Word × Word)).symm

private def low (d : Digest64) : Word × Word :=
  ((Qrom.unpack d).1,(Qrom.unpack d).2.1)

private theorem low_rate (v : Word × Word) : FractionLE (fun d => low d = v) (1/2^256) := by
  have uniform : Balanced low := Balanced.fst.comp (Balanced.of_equiv splitWords)
  have h := (Cryptix.CertiFRI.Oracle.FractionLE.eq v).comap uniform
  have card : Fintype.card (Word × Word) = 2^256 := pair_card 128
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

private def wide (x : F) : Word :=
  ⟨x.val,lt_trans x.isLt (by decide : p < 2^128)⟩

private def limbs (x : L) : Word × Word :=
  let v := QuadField.equiv.symm x
  (wide v.re,wide v.im)

private theorem forced (d : Digest64) (x : E) (ok : plain? d = some x) :
    low d = limbs (model x) := by
  obtain ⟨re,im⟩ := (plain_iff d x).mp ok
  have restore : QuadField.equiv.symm (model x) = x := QuadField.equiv.symm_apply_apply x
  rw [limbs,restore]
  exact Prod.ext (Fin.ext re) (Fin.ext im)

theorem plain_rate (s : Finset L) (n : ℕ) (small : s.card ≤ n) :
    FractionLE (fun d => ∃ x, plain? d = some x ∧ model x ∈ s) ((n : ℝ)/2^256) := by
  have all := FractionLE.exists_mem_list (p := fun y d => low d = limbs y)
    s.toList (fun y _ => low_rate (limbs y))
  rw [Finset.length_toList,← mul_div_assoc,mul_one] at all
  refine (all.mono_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr small)
    (by positivity))).mono_left ?_
  rintro d ⟨x,read,mem⟩
  exact ⟨model x,Finset.mem_toList.mpr mem,forced d x read⟩

private theorem low_segment {m n : ℕ} (le : m ≤ n) (pos : 0 < n) :
    FractionLE (fun i : Fin n => i.val < m) ((m : ℝ)/n) := by
  let cast : Fin m → Fin n := fun x => ⟨x.val,x.isLt.trans_le le⟩
  refine ⟨Finset.univ.image cast,?_,?_⟩
  · rw [Fintype.card_fin,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
    exact Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin _)))
  · intro i hi
    exact Finset.mem_image.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩

theorem work_rate : FractionLE (fun d => ∃ x, draw? d = some x) (1/2^24) := by
  have uniform : Balanced (fun d => (Qrom.unpack d).2.2.1) :=
    Balanced.fst.comp (Balanced.snd.comp (Balanced.snd.comp (Balanced.of_equiv Qrom.words)))
  have h := (low_segment (m := 2^104) (n := 2^128) (by decide) (by decide)).comap uniform
  have rate : (((2 : ℕ)^104 : ℕ) : ℝ) / ((2 : ℕ)^128 : ℕ) = 1/2^24 := by norm_num
  exact (h.mono_right rate.le).mono_left fun d ⟨x,ok⟩ => ((draw_iff d x).mp ok).2.2

end Cryptix.CertiAkita.QuadDraw
