import CryptixProofs.CertiAkita.LinkCoinGoldWords
import CryptixProofs.CertiAkita.LinkLiftMixer

/-!
# Physical mixer bound on the original 80 digest answers

For a fixed draw position in each of five separate blocks, the five
selected low words are uniform. A union over the 16⁵ possible position
tuples costs twenty bits. The resulting bound includes failed draws in
the denominator and requires no conditioning on successful sampling.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiFRI.P3 (GoldilocksExt5 Fp5Model)
open Cryptix.CertiFRI.Oracle (FractionLE)

theorem picked_rate (p : GoldChoice) (z : Fp5Model) :
    FractionLE (fun v : GoldRow => pickedWords p v = goldWords z) (1 / (2:ℝ)^320) := by
  have card : Fintype.card GoldWords = 2^320 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  have bound := (FractionLE.eq (goldWords z)).comap (picked_balanced p)
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at bound
  exact bound

theorem gold_rate (z : Fp5Model) :
    FractionLE (fun v : GoldRow => ∃ g, golds v = some g ∧
      (GoldilocksExt5.ofBasis g).toModel = z) (1 / (2:ℝ)^300) := by
  classical
  let choices := (Finset.univ : Finset GoldChoice).toList
  have count : choices.length = 2^20 := by
    rw [show choices = (Finset.univ : Finset GoldChoice).toList from rfl,
      Finset.length_toList,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    decide
  have cover := FractionLE.exists_mem_list
    (p := fun p (v : GoldRow) => pickedWords p v = goldWords z)
    choices (fun p _ => picked_rate p z)
  refine (cover.mono_left ?_).mono_right ?_
  · rintro v ⟨g,read,rfl⟩
    obtain ⟨p,hit⟩ := golds_picked read
    exact ⟨p,by simp [choices],hit⟩
  · rw [count,Nat.cast_pow,Nat.cast_ofNat,show (320 : ℕ) = 20+300 from rfl,
      pow_add,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

/-- Transfer a root count on quintic values to the bounded sampler.
The event only occurs on a successfully decoded mixer. -/
theorem gold_transfer {P : Fp5Model → Prop} {n : ℝ}
    (rate : FractionLE P (n / (Fintype.card Fp5Model : ℝ))) :
    FractionLE (fun v : GoldRow => ∃ g, golds v = some g ∧
      P (GoldilocksExt5.ofBasis g).toModel) (n / (2:ℝ)^300) := by
  classical
  obtain ⟨bad,size,inside⟩ := rate
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at size
  have cover := FractionLE.exists_mem_list
    (p := fun z (v : GoldRow) => ∃ g, golds v = some g ∧
      (GoldilocksExt5.ofBasis g).toModel = z)
    bad.toList (fun z _ => gold_rate z)
  refine (cover.mono_left ?_).mono_right ?_
  · rintro v ⟨g,read,hit⟩
    exact ⟨_,Finset.mem_toList.mpr (inside _ hit),g,read,rfl⟩
  · rw [Finset.length_toList,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right size (by positivity)

theorem gold_mismatch (xs ys : Fin 20 → Fp5Model) (wrong : ∃ i, xs i ≠ ys i) :
    FractionLE (fun v : GoldRow => ∃ g, golds v = some g ∧
      LinkAxis.combine xs (GoldilocksExt5.ofBasis g).toModel =
        LinkAxis.combine ys (GoldilocksExt5.ofBasis g).toModel) (19 / (2:ℝ)^300) := by
  apply gold_transfer (P := fun z => LinkAxis.combine xs z = LinkAxis.combine ys z)
  simpa only [LinkAxis.combine,Nat.cast_ofNat] using
    LinkLift.univariate_rate (n := 19) xs ys wrong

end Cryptix.CertiAkita.LinkCoin
