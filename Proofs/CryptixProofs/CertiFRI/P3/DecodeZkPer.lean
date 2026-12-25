import CryptixProofs.CertiFRI.P3.DecodeZk
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsPer

/-!
# The shipped decoding for per-circuit widths and slices

`DecodeZk.Layout` and `DecodeZk.decH` for the model `HCircuitPer`: circuit `c` has `w c` columns,
each opened at `ζ` and at `g ζ`, and `S c` quotient slices of `3` coordinates each, so the layout
places the weights of circuit `c` on `Fin (w c)` and on `Fin (S c) × Fin 3`.

* `Layout n w S P R`: the FRI level of each layer and, for every weight of the model, its opening
  group and column;
* `decH`: the decoding of the verifier's challenges at the layout;
* `hGood_decH`, `hGood_of_not_bad`: the decoding is `HGood` for good challenges. The proofs are
  those of `DecodeZk`, which read neither the widths nor the slice counts.
-/

namespace Cryptix.CertiFRI.P3.DecodeZkPer

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Polynomial Module
open DecodeZk

/-! ## The layout and the decoding -/

section Decode

/-- Public data that places the objects of the per-circuit model in the claims of the verifier:
the FRI level of each height layer, and for each weight of the model the opening group (its
index among the groups of its height) and the column. Circuit `c` has `w c` columns and `S c`
slices. -/
structure Layout (n : ℕ) (w S : Fin n → ℕ) (P R : ℕ) where
  lvl : Fin (R + 1) → ℕ
  oZ : (c : Fin n) → Fin (w c) → ℕ
  cZ : (c : Fin n) → Fin (w c) → ℕ
  oZg : (c : Fin n) → Fin (w c) → ℕ
  cZg : (c : Fin n) → Fin (w c) → ℕ
  oS : (c : Fin n) → Fin (S c) × Fin 3 → ℕ
  cS : (c : Fin n) → Fin (S c) × Fin 3 → ℕ
  oM : Fin P × Fin 3 → ℕ
  cM : Fin P × Fin 3 → ℕ
  /-- The opening group of the randomizer (columns `0, …, W_R - 1`). -/
  oR : ℕ

open Zk.HidingHeightsPer in
/-- **The shipped decoding.** From the challenges the verifier draws: `ζ`; on each layer the
distinct query points of its level, enumerated in increasing order of the finset enumeration; and
every batching weight, `decWeight` at the group and column of the layout. -/
noncomputable def decH {σ : Type} {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}
    (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3) :
    HChal C WR where
  ζ := GoldilocksExt3.toModel c.1.zeta
  mq h := (layerPts c.2 nLog (L.lvl h)).card
  xs h ℓ := ((layerPts c.2 nLog (L.lvl h)).equivFin.symm ℓ).1
  wZ a i := decWeight c.2 (L.oZ a i) (L.cZ a i)
  wZg a i := decWeight c.2 (L.oZg a i) (L.cZg a i)
  wS a sj := decWeight c.2 (L.oS a sj) (L.cS a sj)
  wM pj := decWeight c.2 (L.oM pj) (L.cM pj)
  cR i := decWeight c.2 L.oR i

end Decode

/-! ## Good decoded challenges -/

section Good

open Zk.HidingHeightsPer

variable {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}

/-- **Good decoded challenges.** For a batch whose layers have heights `2 ^ kN h`, `kN h ≤ 32`,
denominators `X ^ N - 1`, and enough rows for the queries, the decoding `decH` is `HGood` as soon
as `ζ` is outside the base field and the randomizer weights span the extension. -/
theorem hGood_decH {σ : Type} (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32)
    (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hcount : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h)
    (hmask : 3 + (R + 1) * c.2.indices.size + 1 ≤ 2 * C.N C.lm)
    (hζ : GoldilocksExt3.toModel c.1.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hspan : Submodule.span GoldilocksField
      (Set.range fun i : Fin WR => decWeight c.2 L.oR i) = ⊤) :
    HGood C (decH C WR L nLog c) := by
  set ch := decH C WR L nLog c
  have hmq : ∀ h, ch.mq h ≤ c.2.indices.size := fun h => card_layerPts_le _ _ _
  have hxsN : ∀ h ℓ, ch.xs h ℓ ^ C.N h ≠ 1 := by
    intro h ℓ
    obtain ⟨idx, -, hidx⟩ := mem_layerPts.mp
      ((layerPts c.2 nLog (L.lvl h)).equivFin.symm ℓ).2
    change ((layerPts c.2 nLog (L.lvl h)).equivFin.symm ℓ).1 ^ C.N h ≠ 1
    rw [← hidx, hN h]
    exact ldePoint_pow_ne_one hn (hk h)
  have hζN : ∀ h, ch.ζ ^ C.N h ≠ 1 := fun h h1 =>
    hζ (mem_range_of_pow_eq_one (hk h) (by rw [← hN h]; exact h1))
  have hM : MPts ch ⊆ Finset.univ.biUnion fun h => Finset.univ.image (ch.xs h) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨C.lm, Finset.mem_univ _, hx⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨C.lay i, Finset.mem_univ _, hi⟩
  have hMcard : (MPts ch).card ≤ (R + 1) * c.2.indices.size := by
    refine (Finset.card_le_card hM).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ h : Fin (R + 1), (Finset.univ.image (ch.xs h)).card
        ≤ ∑ _h : Fin (R + 1), c.2.indices.size :=
          Finset.sum_le_sum fun h _ => Finset.card_image_le.trans (by simpa using hmq h)
      _ = (R + 1) * c.2.indices.size := by simp
  refine
    { ζ_out := hζ
      ζ_N := hζN
      xs_inj := fun h => Subtype.val_injective.comp (Equiv.injective _)
      xs_N := hxsN
      den_ζ := fun i => ?_
      den_x := fun i ℓ => ?_
      span := hspan
      count := fun h => ?_
      one_nmem := fun h1 => ?_
      mask_count := ?_ }
  · rw [hDen i]
    simp only [map_sub, map_pow, aeval_X, map_one]
    exact sub_ne_zero.mpr (hζN _)
  · rw [hDen i]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    exact sub_ne_zero.mpr (hxsN _ ℓ)
  · rw [finrank_fp3Model]
    have hc : (ptSetL ch h).card ≤ 2 * c.2.indices.size := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := (Finset.card_image_le (s := Finset.univ) (f := ch.xs h)).trans
        ((le_of_eq (by simp)).trans (hmq h))
      have h2 := (Finset.card_image_le (s := Finset.univ)
        (f := fun ℓ => C.g h * ch.xs h ℓ)).trans ((le_of_eq (by simp)).trans (hmq h))
      omega
    have := hcount h
    omega
  · obtain ⟨h, -, hx⟩ := Finset.mem_biUnion.mp (hM h1)
    obtain ⟨ℓ, -, hℓ⟩ := Finset.mem_image.mp hx
    exact hxsN h ℓ (by rw [hℓ, one_pow])
  · rw [finrank_fp3Model]
    omega

/-- **Good decoded challenges from a good sample**: if the algebraic sample of the verifier's
challenges is neither `AlgBad` nor `BetaBad`, the decoding is `HGood` and the first folding
challenge is not a conjugate of `ζ` other than `ζ`. -/
theorem hGood_of_not_bad {σ D : Type} (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R)
    (nLog : ℕ) (chal : Challenger σ Goldilocks GoldilocksExt3 D) (s : σ) {mw mo : ℕ}
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (hsched : c.2.schedule = (Fri.TensorSchedule.sample chal s mw mo).1) (hWR : 4 ≤ WR)
    (hmw : WR ≤ mw) (hoR : L.oR < mo)
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32)
    (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hcount : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h)
    (hmask : 3 + (R + 1) * c.2.indices.size + 1 ≤ 2 * C.N C.lm)
    (hbad : ∀ h : L.oR < 2 ^ c.2.schedule.openChallenges.size,
      ¬ (AlgBad ⟨L.oR, h⟩ (algSampleOf c) ∨ BetaBad (algSampleOf c))) :
    HGood C (decH C WR L nLog c) ∧
      (Zk.conjQuot GoldilocksField (decH C WR L nLog c).ζ).eval
        (GoldilocksExt3.toModel (c.2.betas.getD 0 0)) ≠ 0 := by
  have hoR' : L.oR < 2 ^ c.2.schedule.openChallenges.size := by
    obtain ⟨-, -, -, hopenS⟩ := sample_spec chal s mw mo
    rw [hsched, hopenS]
    exact lt_two_pow_tensorNumChallenges hoR
  have hb := hbad hoR'
  rw [not_or] at hb
  refine ⟨hGood_decH C WR L nLog c kN hN hk hn hDen hcount hmask
    (fun h => hb.1 (Or.inl h))
    (span_cR_of_not_algBad chal s c hsched hWR hmw hoR fun _ => hb.1), hb.2⟩

end Good

end Cryptix.CertiFRI.P3.DecodeZkPer
