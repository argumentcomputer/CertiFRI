import CryptixProofs.CertiFRI.Exec.Zk.WholeProofMaskFloor
import CryptixProofs.CertiFRI.P3.ByteZkBad

/-!
# Good decoded challenges with per-mask point sets

`DecodeZk.hGood_decH` gives `HGood` of the decoded challenges from the old mask count
`3 + (R + 1) q + 1 ≤ 2 N_lm`, which fails with more than `16` distinct heights at
`compact400KBBalanced` and `compact400KBFast`. Here the per-mask condition `HGoodM` for the shipped
reading `rdAdj` (circuit `c` reads masks `c` and `c - 1`), from the floor
`q · 2 ^ max a 1 + 2 · 3 ≤ N_lm` that `ZkKey.check` and the accepted shape give
(`MaskFloor.maskCountP_of_check_shape`), for any number of heights:

* `hGoodM_decH`: `HGoodM rd` of the decoding from the per-mask count;
* `hGoodM_decH_floor`: `HGoodM rdAdj` of the decoding from the floor;
* `heightsFriGoodM_of_not_bad`: `HGoodM rdAdj` and `FriGood` of the decoding from a good
  algebraic sample, under `ShippedShapeM` (`ShippedShape` with the floor in place of the old mask
  count).
-/

namespace Cryptix.CertiFRI.P3.DecodeZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Polynomial Module
open Zk.HidingHeights Zk.HidingHeightsMask Zk.WholeProof.MaskFloor

section GoodM

variable {σ : Type} {n w S P R : ℕ}

/-- **Good decoded challenges, per mask.** As `hGood_decH`, with the per-mask count of `HGoodM`
in place of the mask count over all layers. -/
theorem hGoodM_decH (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32)
    (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hcount : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h)
    (hmaskP : ∀ p, 3 + (MPtsP rd (decH C WR L nLog c) p).card + 1 ≤ 2 * C.N C.lm)
    (hζ : GoldilocksExt3.toModel c.1.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hspan : Submodule.span GoldilocksField
      (Set.range fun i : Fin WR => decWeight c.2 L.oR i) = ⊤) :
    HGoodM rd C (decH C WR L nLog c) := by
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
  refine
    { ζ_out := hζ
      ζ_N := hζN
      xs_inj := fun h => Subtype.val_injective.comp (Equiv.injective _)
      xs_N := hxsN
      den_ζ := fun i => ?_
      den_x := fun i ℓ => ?_
      span := hspan
      count := fun h => ?_
      one_nmem := fun p h1 => ?_
      mask_count := fun p => ?_ }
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
  · obtain ⟨h, -, hx⟩ := Finset.mem_biUnion.mp (hM (MPtsP_subset rd ch p h1))
    obtain ⟨ℓ, -, hℓ⟩ := Finset.mem_image.mp hx
    exact hxsN h ℓ (by rw [hℓ, one_pow])
  · rw [finrank_fp3Model]
    exact hmaskP p

/-- **Good decoded challenges for the shipped reading of the masks**, from the floor
`q · 2 ^ max a 1 + 2 · 3 ≤ N_lm`, `q` the number of query indices, for any number of layers. -/
theorem hGoodM_decH_floor (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32)
    (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hcount : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h) {a : ℕ}
    (hfloor : c.2.indices.size * 2 ^ max a 1 + 2 * 3 ≤ C.N C.lm)
    (hζ : GoldilocksExt3.toModel c.1.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hspan : Submodule.span GoldilocksField
      (Set.range fun i : Fin WR => decWeight c.2 L.oR i) = ⊤) :
    HGoodM rdAdj C (decH C WR L nLog c) :=
  hGoodM_decH C WR L nLog c rdAdj kN hN hk hn hDen hcount
    (fun p => by
      have := maskCountP_of_floor (decH C WR L nLog c) finrank_fp3Model (by norm_num) hfloor
        (fun h => card_layerPts_le _ _ _) p
      rw [finrank_fp3Model] at this
      exact this)
    hζ hspan

end GoodM

end Cryptix.CertiFRI.P3.DecodeZk

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open ByteOracle DecodeZk
open scoped Polynomial
open Polynomial Module Cryptix.CertiFRI.Zk Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Zk.WholeProof.MaskFloor

section GoodM

variable {n w S P R : ℕ}

/-- **What the challenges of the verifier satisfy, per mask**: `ShippedShape` with the floor
`q · 2 ^ max a 1 + 2 · 3 ≤ N_lm` in place of the mask count over all layers. -/
structure ShippedShapeM {σ D : Type} (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog a : ℕ)
    (chal : Challenger σ Goldilocks GoldilocksExt3 D)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (rs : List (ℕ × Fp3Model)) (Q : ℕ → Set Fp3Model) (Pq : ℕ → Finset Fp3Model)
    (s : Fin R → Fp3Model) : Prop where
  sched : ∃ (st : σ) (mw mo : ℕ), c.2.schedule = (Fri.TensorSchedule.sample chal st mw mo).1 ∧
    WR ≤ mw ∧ L.oR < mo
  count : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h
  floor : c.2.indices.size * 2 ^ max a 1 + 2 * 3 ≤ C.N C.lm
  arity : ∃ j, mrArity rs 0 = 2 ^ j
  beta0 : mrChal rs 0 = GoldilocksExt3.toModel (c.2.betas.getD 0 0)
  pqBase : ∀ y ∈ Pq 1, y ∈ (algebraMap GoldilocksField Fp3Model).range
  shape : FriShapeOk C (decH C WR L nLog c) rs Q Pq s

/-- **Good decoded challenges from a good algebraic sample, per mask**: `HGoodM rdAdj` and
`FriGood`, for any number of layers. -/
theorem heightsFriGoodM_of_not_bad {σ D : Type}
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (WR : ℕ) (L : Layout n w S P R)
    (nLog a : ℕ) (chal : Challenger σ Goldilocks GoldilocksExt3 D)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (rs : List (ℕ × Fp3Model)) (Q : ℕ → Set Fp3Model) (Pq : ℕ → Finset Fp3Model)
    (s : Fin R → Fp3Model) (hWR : 4 ≤ WR) (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h)
    (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32) (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hsh : ShippedShapeM C WR L nLog a chal c rs Q Pq s)
    (hbad : ∀ h : L.oR < 2 ^ c.2.schedule.openChallenges.size,
      ¬ (AlgBad ⟨L.oR, h⟩ (algSampleOf c) ∨ BetaBad (algSampleOf c))) :
    HGoodM rdAdj C (decH C WR L nLog c) ∧ FriGood C (decH C WR L nLog c) rs Q Pq s := by
  obtain ⟨st, mw, mo, hsched, hmw, hoR⟩ := hsh.sched
  have hoR' : L.oR < 2 ^ c.2.schedule.openChallenges.size := by
    obtain ⟨-, -, -, hopenS⟩ := sample_spec chal st mw mo
    rw [hsched, hopenS]
    exact lt_two_pow_tensorNumChallenges hoR
  have hb := hbad hoR'
  rw [not_or] at hb
  have hζ : GoldilocksExt3.toModel c.1.zeta ∉ (algebraMap GoldilocksField Fp3Model).range :=
    fun h => hb.1 (Or.inl h)
  have hG := hGoodM_decH_floor C WR L nLog c kN hN hk hn hDen hsh.count hsh.floor hζ
    (span_cR_of_not_algBad chal st c hsched hWR hmw hoR fun _ => hb.1)
  obtain ⟨j, hA⟩ := hsh.arity
  refine ⟨hG, ⟨hsh.shape.hlen, hsh.shape.hrs, hsh.shape.hA, hsh.shape.hQP, hsh.shape.hxQ,
    ?_, hinj_of_not_mem_range hζ hA, hdisj_of_not_mem_range hζ hA Pq hsh.pqBase, hsh.shape.hD,
    hsh.shape.hEdeg, hsh.shape.hPt, hsh.shape.hnW⟩⟩
  rw [hsh.beta0]
  exact hb.2

end GoodM

end Cryptix.CertiFRI.P3.ByteZk
