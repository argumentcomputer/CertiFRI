import CryptixProofs.CertiAkita.TaggedRate
import Mathlib.Algebra.Field.ZMod

/-!
# The two-scalar draw at Akita's mixing step

The low base-q digit is zeta and the next is gamma. For fixed coefficients
of a nontrivial affine equality, one retained digit determines both on
every hit. The count includes the linking half and excludes the incomplete
block of `q²` possibilities at the top of the coin interval.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle

variable {q : ℕ} [NeZero q]

def mixHit (base delta binary : Fin q) (w : Word) : Prop :=
  fitsDraw q 2 w.2 = true ∧ (base ≠ 0 ∨ delta ≠ 0 ∨ binary ≠ 0) ∧
    base + digit q w 1 * delta = digit q w 0 * binary

private theorem unpack_two {a b : ℕ} (high : a / q^2 = b / q^2)
    (lo : Fin.ofNat q a = Fin.ofNat q b)
    (hi : Fin.ofNat q (a/q) = Fin.ofNat q (b/q)) : a = b := by
  have h₀ : a % q = b % q := congrArg Fin.val lo
  have h₁ : a / q % q = b / q % q := congrArg Fin.val hi
  have h₂ : a / q / q = b / q / q := by
    simpa only [Nat.div_div_eq_div_mul, Nat.pow_two] using high
  have h : a / q = b / q := by
    calc
      _ = a / q % q + q * (a / q / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [h₁, h₂, Nat.mod_add_div]
  calc
    _ = a % q + q * (a / q) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [h₀, h, Nat.mod_add_div]

private theorem pair_rate (width : ℕ) (hit : Fin q → Fin q → Prop)
    (keep : Fin q → Fin q → Fin q)
    (unique : ∀ z g z' g', hit z g → hit z' g' → keep z g = keep z' g' → z = z' ∧ g = g') :
    FractionLE (fun w : Fin width × Fin width => w.2.val < width / q^2 * q^2 ∧
      hit (Fin.ofNat q w.2.val) (Fin.ofNat q (w.2.val / q))) (1 / (q : ℝ)) := by
  classical
  let hits := Finset.univ.filter fun w : Fin width × Fin width =>
    w.2.val < width / q^2 * q^2 ∧ hit (Fin.ofNat q w.2.val) (Fin.ofNat q (w.2.val / q))
  let target := (Finset.univ : Finset (Fin width)) ×ˢ
    (Finset.range (width / q^2) ×ˢ (Finset.univ : Finset (Fin q)))
  have count : hits.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun w =>
      (w.1, w.2.val / q^2, keep (Fin.ofNat q w.2.val) (Fin.ofNat q (w.2.val / q)))) ?_ ?_
    · intro w hw
      simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [target, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, true_and, and_true]
      exact (Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos q) 2)).mpr hw.1
    · intro w hw v hv he
      simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw hv
      obtain ⟨link, high, same⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
      obtain ⟨lo, hi⟩ := unique _ _ _ _ hw.2 hv.2 same
      exact Prod.ext link (Fin.ext (unpack_two high lo hi))
  have bound : hits.card * q ≤ Fintype.card (Fin width × Fin width) := by
    refine (Nat.mul_le_mul_right q count).trans ?_
    simp only [target, Finset.card_product, Finset.card_univ, Finset.card_range,
      Fintype.card_prod, Fintype.card_fin]
    calc
      _ = width * ((width / q^2) * q^2) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  refine ⟨hits, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))).mpr
    exact_mod_cast bound
  · intro w hw
    simpa only [hits, Finset.mem_filter, Finset.mem_univ, true_and] using hw

open scoped Fin.CommRing

/-- Probability of a nontrivial affine equality under the tagged mix
draw, allowing any choice of the three coefficients before the reply. -/
theorem mix_rate (hq : Nat.Prime q) (base delta binary : Fin q) :
    FractionLE (mixHit base delta binary) (1 / (q : ℝ)) := by
  let hit := fun z g : Fin q =>
    (base ≠ 0 ∨ delta ≠ 0 ∨ binary ≠ 0) ∧ base + g * delta = z * binary
  let keep := fun z g : Fin q => if binary = 0 then z else g
  suffices h : ∀ z g z' g', hit z g → hit z' g' → keep z g = keep z' g' → z = z' ∧ g = g' by
    unfold mixHit
    simpa only [fitsDraw, digit, decide_eq_true_eq, pow_zero, pow_one,
      Nat.div_one, hit, and_assoc] using pair_rate (2^256) hit keep h
  let _ : IsDomain (Fin q) := by
    cases q with
    | zero => exact (Nat.not_prime_zero hq).elim
    | succ k =>
      let _ : Fact (Nat.Prime (k+1)) := ⟨hq⟩
      exact inferInstanceAs (IsDomain (ZMod (k+1)))
  rintro z g z' g' ⟨nonzero, lhs⟩ ⟨_, rhs⟩ same
  by_cases hb : binary = 0
  · have hd : delta ≠ 0 := by
      intro hd
      have hbase : base = 0 := by simpa [hd, hb] using lhs
      simp [hd, hb, hbase] at nonzero
    refine ⟨by simpa [keep, hb] using same, mul_right_cancel₀ hd ?_⟩
    apply add_left_cancel (a := base)
    rw [lhs, rhs, hb, mul_zero, mul_zero]
  · have eq : g = g' := by simpa [keep, hb] using same
    refine ⟨mul_right_cancel₀ hb ?_, eq⟩
    rw [← lhs, ← rhs, eq]

end Cryptix.CertiAkita.OracleReplay.Tagged
