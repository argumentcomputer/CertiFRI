import CryptixProofs.CertiAkita.OracleReplayTagged
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent

/-!
# Scalar draws from the tagged Akita oracle

Count the entire 512-bit answer, including the unconstrained link.
An accepted scalar uses one of the complete blocks of length `q` in
the second half. The trailing partial block contributes zero hits.
This also covers an empty accepted interval.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle

private theorem block_rate (width : ℕ) {q : ℕ} [NeZero q]
    (p : Fin q → Prop) [DecidablePred p] (b : ℕ)
    (small : (Finset.univ.filter p).card ≤ b) :
    FractionLE (fun w : Fin width × Fin width =>
      w.2.val < width / q * q ∧ p (Fin.ofNat q w.2.val)) ((b : ℝ) / q) := by
  let hits := Finset.univ.filter fun w : Fin width × Fin width =>
    w.2.val < width / q * q ∧ p (Fin.ofNat q w.2.val)
  let target := (Finset.univ : Finset (Fin width)) ×ˢ
    (Finset.range (width / q) ×ˢ Finset.univ.filter p)
  have hq := NeZero.pos q
  have count : hits.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun w =>
      (w.1, w.2.val / q, Fin.ofNat q w.2.val)) ?_ ?_
    · intro w hw
      simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [target, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Nat.div_lt_iff_lt_mul hq).mpr hw.1, hw.2⟩
    · intro w _ v _ he
      obtain ⟨link, div, res⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
      refine Prod.ext link (Fin.ext ?_)
      have rem : w.2.val % q = v.2.val % q := congrArg Fin.val res
      calc
        w.2.val = w.2.val % q + q * (w.2.val / q) := (Nat.mod_add_div _ _).symm
        _ = v.2.val := by rw [rem, div, Nat.mod_add_div]
  have bound : hits.card * q ≤ b * Fintype.card (Fin width × Fin width) := by
    refine (Nat.mul_le_mul_right q count).trans ?_
    simp only [target, Finset.card_product, Finset.card_univ, Finset.card_range,
      Fintype.card_prod, Fintype.card_fin]
    calc
      _ = (Finset.univ.filter p).card * (width * ((width / q) * q)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul small (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  refine ⟨hits, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact_mod_cast bound
  · intro w hw
    simpa only [hits, Finset.mem_filter, Finset.mem_univ, true_and] using hw

/-- A successful draw into a set of at most `b` residues has probability
at most `b/q` under a uniform word. The predicate is fixed before the draw. -/
theorem scalar_rate {q : ℕ} [NeZero q] (p : Fin q → Prop) [DecidablePred p] (b : ℕ)
    (small : (Finset.univ.filter p).card ≤ b) :
    FractionLE (fun w : Word => fitsDraw q 1 w.2 = true ∧ p (digit q w 0)) ((b : ℝ) / q) := by
  simpa only [fitsDraw, digit, decide_eq_true_eq, pow_one, pow_zero, Nat.div_one]
    using block_rate (2^256) p b small

end Cryptix.CertiAkita.OracleReplay.Tagged
