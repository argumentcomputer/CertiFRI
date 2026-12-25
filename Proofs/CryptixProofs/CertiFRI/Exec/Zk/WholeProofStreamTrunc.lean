import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamGood
import CryptixProofs.CertiFRI.Theory.Zk.MultiRollTrunc

/-!
# Good records with the folding rounds truncated at the last roll-in

The key's schedule can have more folding rounds than roll-in layers: the rounds past the last
layer fold down to the final height with nothing rolled in. `FriGood.hlen` asks for exactly `R`
rounds, so at the full rounds `recRs2` no record is good (`not_friGoodAt_of_sum`).

The rounds `recRsT pub R x = mrTrunc (recRs2 pub x) R` are the first `R` rounds, so `R` by
construction. The model's roll-ins `mrRescale s Wf i` vanish for `i > R`, so the full FRI view is
the extension `mrExt` of the view of the truncated rounds (`multiRollView_mrTrunc`), and the
reader `erRecT = erRec2 ∘ mrExt` gives the same view map (`friV_recRsT`, for
`R ≤ |pubSchedule|`). The arities, challenges and segment products of the truncated rounds agree
with those of `recRs2` below `R`, so the conditions of `FriShapeOk` at `recRs2` transfer
(`friShapeOk_decRecT`), and the records of the runs are good at `recRsT` under the conditions of
`friGoodAt_runChalOf` without the round count (`friGoodAt_runChalOfT`).

The roll-in of layer `k + 1` is at round `k + 1` in this model (`rollAt`, `LevelMatch`): the layers
sit on the levels `cumLogArity 0, …, cumLogArity R` of the schedule, in order. A key whose layer
heights skip a fold level, so that a layer is rolled in at a later round, is outside the model.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Zk.HidingHeightsMask Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.WholeProof.MaskFloor
open Polynomial Module

/-! ## The truncated rounds and the view -/

section View

variable {kOpen mw mo nR q lg : ℕ}

/-- The first `R` rounds of the shifted model. -/
noncomputable def recRsT (pub : ByteZk.SinglePublic) (R : ℕ) (x : Rec kOpen mw mo nR q lg) :
    List (ℕ × Fp3Model) :=
  mrTrunc (recRs2 pub x) R

theorem length_recRsT (pub : ByteZk.SinglePublic) (R : ℕ) (x : Rec kOpen mw mo nR q lg) :
    (recRsT pub R x).length = R :=
  length_mrTrunc _ _

/-- The reader of the truncated view: the full view rebuilt by `mrExt`, read by `erRec2`. -/
noncomputable def erRecT (pub : ByteZk.SinglePublic) (R : ℕ)
    (Pq : Rec kOpen mw mo nR q (pubLogMaxHeight pub) → ℕ → Finset Fp3Model)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) :
    FriPart (recRsT pub R x) (recQ pub x) (Pq x) → FriRead :=
  fun F => erRec2 pub Pq x (mrExt (recRs2 pub x) R (recQ pub x) (Pq x) F)

/-- **The truncated rounds with the reader `erRecT` give the view map of the full rounds.** -/
theorem friV_recRsT (pub : ByteZk.SinglePublic) (R : ℕ)
    (Pq : Rec kOpen mw mo nR q (pubLogMaxHeight pub) → ℕ → Finset Fp3Model)
    (sc : Fin R → Fp3Model) (hR : R ≤ (pubSchedule pub).length) :
    friV (recRsT pub R) (recCw pub) (recQ pub) Pq (fun _ => sc) (erRecT pub R Pq) =
      friV (recRs2 pub) (recCw pub) (recQ pub) Pq (fun _ => sc) (erRec2 pub Pq) := by
  funext x G Wf
  simp only [friV, friMap, erRecT, recRsT]
  rw [multiRollView_mrTrunc (recRs2 pub x) (by rw [length_recRs2]; exact hR) _ _ _ _ _
    (fun i hi => mrRescale_eq_zero _ _ hi)]

theorem mrArity_recRsT (pub : ByteZk.SinglePublic) {R : ℕ} (x : Rec kOpen mw mo nR q lg)
    (hR : 0 < R) (h0 : 0 < (pubSchedule pub).length) :
    mrArity (recRsT pub R x) 0 = 2 ^ (pubSchedule pub).getD 0 1 := by
  rw [recRsT, mrArity_mrTrunc _ hR]
  exact mrArity_recRs2 pub x h0

theorem mrChal_recRsT (pub : ByteZk.SinglePublic) {R : ℕ} (x : Rec kOpen mw mo nR q lg)
    (hR : 0 < R) (h0 : 0 < (pubSchedule pub).length) :
    mrChal (recRsT pub R x) 0 = recBeta x 0 * recT pub 0 := by
  rw [recRsT, mrChal_mrTrunc _ hR]
  exact mrChal_recRs2 pub x h0

theorem mrSeg_recRsT (pub : ByteZk.SinglePublic) {R j i : ℕ} (x : Rec kOpen mw mo nR q lg)
    (hi : i ≤ R) : mrSeg (recRsT pub R x) j i = mrSeg (recRs2 pub x) j i :=
  mrSeg_mrTrunc _ hi

end View

/-! ## The shape conditions at the truncated rounds -/

section Shape

variable {n w S P R WR kOpen mw mo nR q : ℕ}

/-- **`FriShapeOk` at a record for the truncated rounds** `recRsT`: the conditions of
`friShapeOk_decRec` with `R ≥ 1` in place of the round count. -/
theorem friShapeOk_decRecT (pub : ByteZk.SinglePublic)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (L : DecodeZk.Layout n w S P R) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
    (Pq : ℕ → Finset Fp3Model) {a : ℕ} (hfl : q * 2 ^ max a 1 + 2 * 3 ≤ C.N 0) (hq : 2 ≤ q)
    (hR : 0 < R) (h0 : 0 < (pubSchedule pub).length)
    (ha0 : 1 ≤ (pubSchedule pub).getD 0 1) (haa : (pubSchedule pub).getD 0 1 ≤ max a 1)
    (hlvl : L.lvl 0 = 0)
    (hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ recQ pub x j, y ^ mrSeg (recRs2 pub x) j i ∈ Pq i)
    (hPq1 : (Pq 1).card ≤ q)
    (hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1),
      recSc pub R k * y ∈ rollPts (decRec (C := C) WR L x) k)
    (hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg (recRs2 pub x) 0 ((k : ℕ) + 1) <
      2 * C.N 0 - 1) :
    ByteZk.FriShapeOk C (decRec WR L x) (recRsT pub R x) (recQ pub x) Pq (recSc pub R) := by
  have hA : mrArity (recRsT pub R x) 0 = 2 ^ (pubSchedule pub).getD 0 1 :=
    mrArity_recRsT pub x hR h0
  refine ⟨length_recRsT pub R x, mrTrunc_pos (fun p hp => ?_) R, ?_,
    fun j i hji hi y hy => ?_, xs_zero_mem_recQ pub L x hlvl h0, ?_, ?_, hPt, fun k => ?_⟩
  · obtain ⟨ai, -, rfl⟩ := List.mem_map.mp hp
    exact Nat.two_pow_pos _
  · rw [hA]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ha0
  · rw [mrSeg_recRsT pub x hi]
    exact hQP j i hji hi y hy
  · rw [finrank_fp3Model]
    exact Floor.friGood_hD_of_floor hfl (by norm_num) (card_levelPts_le x _)
  · rw [finrank_fp3Model]
    exact Floor.friGood_hEdeg_of_floor hfl
      (by rw [hA]; exact Nat.pow_le_pow_right (by norm_num) haa) hPq1 (by norm_num) (by omega)
  · rw [mrSeg_recRsT pub x (by omega : (k : ℕ) + 1 ≤ R)]
    exact hnW k

end Shape

/-! ## Good records of the runs at the truncated rounds -/

section Good

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- **The record of a run whose algebraic sample is not bad is good at the truncated rounds**
`recRsT`: `friGoodAt_runChalOf` with a nonempty schedule in place of the round count. -/
theorem friGoodAt_runChalOfT (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZk.Layout n w S P R)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (oR : Fin (2 ^ kOpen))
    (toAlg : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) →
      DecodeZk.AlgSample kOpen)
    (htoAlg : ∀ cl c, toAlg (toCRec pk cl c) = scaleβ (recT pk.pub 0) (algSampleRC kOpen c))
    (hoR : oR.val = L.oR) (hWR : 4 ≤ WR) (hmw : WR ≤ mw) (hmo : L.oR < mo) (hnR : 0 < nR)
    (hmwD : ∀ x z, WR ≤ mwOf pk dummy x z) (hmoD : ∀ x z, L.oR < moOf pk dummy x z)
    (hkD : ∀ x z, Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen)
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C₀.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32)
    (hlg : pubLogMaxHeight pk.pub ≤ 32) (hDen : ∀ i, C₀.Den i = X ^ C₀.N (C₀.lay i) - 1)
    {a : ℕ} (hfl : ∀ h, pk.pub.sys.fri.numQueries * 2 ^ max a 1 + 2 * 3 ≤ C₀.N h)
    (hq : 2 ≤ pk.pub.sys.fri.numQueries)
    (h0 : 0 < (pubSchedule pk.pub).length) (hR : 0 < R)
    (ha0 : 1 ≤ (pubSchedule pk.pub).getD 0 1) (haa : (pubSchedule pk.pub).getD 0 1 ≤ max a 1)
    (hlvl : L.lvl 0 = 0)
    (hQP : ∀ cl c j i, j < i → i ≤ R → ∀ y ∈ recQ pk.pub
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c) j,
      y ^ mrSeg (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c))
        j i ∈ Pq (toCRec pk cl c) i)
    (hPq1 : ∀ cl c, (Pq (toCRec pk cl c) 1).card ≤ pk.pub.sys.fri.numQueries)
    (hPqB : ∀ cl c, ∀ y ∈ Pq (toCRec pk cl c) 1, y ∈ (algebraMap GoldilocksField Fp3Model).range)
    (hPt : ∀ cl c (k : Fin R), ∀ y ∈ Pq (toCRec pk cl c) ((k : ℕ) + 1),
      recSc pk.pub R k * y ∈ rollPts (decOf (WR := WR) C₀ numAt L
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c)) k)
    (hnW : ∀ cl c (k : Fin R), (rollDeg C₀ k - 1) *
      mrSeg (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c)) 0
        ((k : ℕ) + 1) < 2 * C₀.N 0 - 1)
    (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts) (cl : ByteZk.Claims)
    (hb : ¬ (DecodeZk.AlgBad oR (toAlg (toCRec pk cl (runChalOf G pk dummy salts cl fuel))) ∨
      DecodeZk.BetaBad (toAlg (toCRec pk cl (runChalOf G pk dummy salts cl fuel))))) :
    FriGoodAt C₀ (numOfRec numAt) rdAdj (decOf (WR := WR) C₀ numAt L) (recRsT pk.pub R)
      (recQ pk.pub) Pq (fun _ => recSc pk.pub R)
      (toCRec pk cl (runChalOf G pk dummy salts cl fuel)) := by
  have hsz := size_indices_runChalOf G pk dummy salts cl fuel
  obtain ⟨xd, zd, st, hsched⟩ := sched_runChalOf G pk dummy salts cl fuel
  set c := runChalOf G pk dummy salts cl fuel with hc
  set x := toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c with hx
  set C := circOf C₀ (numOfRec numAt) x
  have hE := decRec_toRec_eq C WR L cl c (recT pk.pub 0) hsz hmw hmo (kOpen := kOpen) (nR := nR)
    (lg := pubLogMaxHeight pk.pub)
  set c' := chalOfRun (recT pk.pub 0) c with hc'
  set D := DecodeZk.decH C WR L (pubLogMaxHeight pk.pub) c'
  have hD : D = withW (decRec (C := C) WR L x) D.wZ D.wZg D.wS D.wM := by
    rw [hE]
    rfl
  have hS := friShapeOk_decRecT pk.pub C L x (Pq x) (hfl 0) hq hR h0 ha0 haa hlvl
    (hQP cl c) (hPq1 cl c) (hPt cl c) (hnW cl c)
  have hSD : ByteZk.FriShapeOk C D (recRsT pk.pub R x) (recQ pk.pub x) (Pq x)
      (recSc pk.pub R) := by
    rw [hD]
    exact friShapeOk_withW hS _ _ _ _
  have h2 : 2 ≤ 2 ^ max a 1 :=
    (Nat.pow_le_pow_right (by norm_num) (le_max_right a 1)).trans' (by norm_num)
  have hsh : ByteZk.ShippedShapeM C WR L (pubLogMaxHeight pk.pub) a (chalS G) c'
      (recRsT pk.pub R x) (recQ pk.pub x) (Pq x) (recSc pk.pub R) :=
    { sched := ⟨st, _, _, hsched, hmwD xd zd, hmoD xd zd⟩
      count := fun h => by
        have := hfl h
        have := Nat.mul_le_mul_left pk.pub.sys.fri.numQueries h2
        show 2 * 3 + 2 * c.indices.size ≤ C₀.N h
        omega
      floor := by
        show c.indices.size * 2 ^ max a 1 + 2 * 3 ≤ C₀.N C₀.lm
        rw [hsz]
        exact hfl _
      arity := ⟨_, mrArity_recRsT pk.pub x hR h0⟩
      beta0 := by
        rw [mrChal_recRsT pk.pub x hR h0]
        simp only [c', chalOfRun, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
          List.getElem?_cons_zero, Option.getD_some, toModel_eOf, recBeta, hnR, ↓reduceDIte,
          x, toRec]
        ring
      pqBase := hPqB cl c
      shape := hSD }
  have hsize : c'.2.schedule.openChallenges.size = kOpen := by
    show c.sched.openChallenges.size = kOpen
    rw [hsched, (DecodeZk.sample_spec (chalS G) st _ _).2.2.2, hkD]
  have hb' : ¬ (DecodeZk.AlgBad oR (ByteZk.algSampleK kOpen c') ∨
      DecodeZk.BetaBad (ByteZk.algSampleK kOpen c')) := by
    rw [hc', algSampleK_chalOfRun, ← htoAlg]
    exact hb
  have hbad : ∀ h : L.oR < 2 ^ c'.2.schedule.openChallenges.size,
      ¬ (DecodeZk.AlgBad ⟨L.oR, h⟩ (DecodeZk.algSampleOf c') ∨
        DecodeZk.BetaBad (DecodeZk.algSampleOf c')) := by
    intro h
    have h' : oR.val < 2 ^ c'.2.schedule.openChallenges.size := hoR ▸ h
    have := ByteZk.not_bad_algSampleOf oR c' hsize hb' h'
    rwa [show (⟨oR.val, h'⟩ : Fin (2 ^ _)) = ⟨L.oR, h⟩ from Fin.ext hoR] at this
  obtain ⟨hG, hF⟩ := ByteZk.heightsFriGoodM_of_not_bad C WR L (pubLogMaxHeight pk.pub) a
    (chalS G) c' (recRsT pk.pub R x) (recQ pk.pub x) (Pq x) (recSc pk.pub R) hWR kN hN hk hlg
    hDen hsh hbad
  show HGoodM rdAdj C (decRec WR L x) ∧
    ByteZk.FriGood C (decRec WR L x) (recRsT pk.pub R x) (recQ pk.pub x) (Pq x) (recSc pk.pub R)
  rw [hE]
  exact ⟨hGoodM_withW _ hG _ _ _ _, friGood_withW hF _ _ _ _⟩

end Good

end Cryptix.CertiFRI.Zk.WholeProof
