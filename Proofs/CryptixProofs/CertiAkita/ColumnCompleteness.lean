import CryptixProofs.CertiAkita.ColumnSecurity
import Mathlib.Order.Interval.Finset.Fin

/-!
# Honest acceptance in the three-point experiment

A noncanonical scalar rejects the request. Count the successful digests
exactly, with the last 128 bits unrestricted. These are counts for one
fresh digest and truthful evaluation replies.
-/

namespace Cryptix.CertiAkita.ColumnBatch.Prefix

open Cryptix.CertiBlake2b Fp128 Qrom
set_option exponentiation.threshold 512

variable (a : Prefix)

theorem word_iff (honest : ¬a.wrong) (u : Word) :
    checkWord a.z a.v a.exactAt u = true ↔ u.val < q := by
  unfold checkWord
  split
  · next hu =>
    refine iff_of_true ?_ hu
    simp only [exactAt, beq_iff_eq, powers_eq, packed, expected]
    exact mle_congr _ (fun i hi => of_not_not fun h =>
      honest ⟨i, by simpa only [curve_length] using hi,h⟩)
  · simp_all

theorem three_iff (honest : ¬a.wrong) (d : Digest64) :
    checkThree a.z a.v a.exactAt d = true ↔
      (unpack d).1.val < q ∧ (unpack d).2.1.val < q ∧ (unpack d).2.2.1.val < q := by
  simp only [checkThree, Bool.and_eq_true, word_iff a honest, and_assoc]

theorem honest_card (honest : ¬a.wrong) :
    (Finset.univ.filter (fun d : Digest64 => checkThree a.z a.v a.exactAt d = true)).card =
      q^3 * 2^128 := by
  let cutoff : Word := ⟨q, by decide⟩
  let S := Finset.Iio cutoff
  let allowed := S ×ˢ (S ×ˢ (S ×ˢ (Finset.univ : Finset Word)))
  have size : S.card = q := Fin.card_Iio cutoff
  have image : (Finset.univ.filter fun d : Digest64 => checkThree a.z a.v a.exactAt d = true).image
      words = allowed := by
    ext u
    obtain ⟨d,rfl⟩ := words.surjective u
    simp only [Finset.mem_image, words.injective.eq_iff, exists_eq_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, three_iff a honest, allowed,
      Finset.mem_product, S, Finset.mem_Iio, and_true, words_apply]
    rfl
  rw [← Finset.card_image_of_injective _ words.injective, image]
  simp only [allowed, Finset.card_product, size, Finset.card_univ, Word, Fintype.card_fin]
  ring

/-- There are admissible claims on every choice of row coordinates. -/
theorem exists_honest (z : List F) : ∃ a : Prefix, a.z = z ∧ ¬a.wrong := by
  let v : Vector F 20 := Vector.replicate _ 0
  let table := fun _ : ℕ => (0 : F)
  have zero (xs : List F) : mle xs table = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have same : bindBit x table = table := by
        funext i
        simp [bindBit, table, lerp]
      rw [mle, same, ih]
  refine ⟨⟨z,v,table⟩,rfl,?_⟩
  rintro ⟨j, _, diff⟩
  apply diff
  change mle z table = padded v j
  rw [zero]
  simp [padded, v]

end Cryptix.CertiAkita.ColumnBatch.Prefix
