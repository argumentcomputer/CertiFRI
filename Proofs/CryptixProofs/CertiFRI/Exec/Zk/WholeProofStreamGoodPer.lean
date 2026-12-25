import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamTrunc
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoGoodPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfReproducePer

/-!
# Good records of the stream run at the truncated rounds, per-circuit widths and slices

`WholeProofStreamDecode.lean`, `WholeProofStreamGood.lean` and `WholeProofStreamTrunc.lean` for
the model `HCircuitPer` and the layout `DecodeZkPer.Layout`. The run's schedule, query indices,
verifier challenges `chalOfRun` and the truncated rounds `recRsT` read no circuit and are shared.

* `withW`: the decoded challenges with the trace, quotient and mask weights replaced, which
  `HGoodM`, `FriGood` and `FriShapeOk` do not read;
* `decRec_toRec_eq`: `decRec` of the record of a run is `decH` of `chalOfRun u c`, up to `withW`;
* `xs_zero_mem_recQ`: the decoded points of layer `0` are queried points of round `0`;
* `friShapeOk_decRecT`: `FriShapeOk` at a record for the truncated rounds;
* `friGoodAt_runChalOfT`: the record of every run whose algebraic sample is not bad is good at the
  truncated rounds.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.HidingHeightsPerMask Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.WholeProof.MaskFloor (rdAdj)
open Polynomial Module

/-! ## The conditions do not read the trace, quotient and mask weights -/

section Weights

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}
  {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R}

/-- The decoded challenges with the weights of the trace, quotient and mask columns replaced. -/
def withW (ch : HChal C WR) (a b : (c : Fin n) → Fin (w c) → Fp3Model)
    (s : (c : Fin n) → Fin (S c) × Fin 3 → Fp3Model) (m : Fin P × Fin 3 → Fp3Model) :
    HChal C WR :=
  { ch with wZ := a, wZg := b, wS := s, wM := m }

theorem hGoodM_withW (rd : Fin n → Fin P → Prop) [DecidableRel rd] {ch : HChal C WR}
    (h : HGoodM rd C ch) (a b : (c : Fin n) → Fin (w c) → Fp3Model)
    (s : (c : Fin n) → Fin (S c) × Fin 3 → Fp3Model) (m : Fin P × Fin 3 → Fp3Model) :
    HGoodM rd C (withW ch a b s m) :=
  ⟨h.ζ_out, h.ζ_N, h.xs_inj, h.xs_N, h.den_ζ, h.den_x, h.span, h.count, h.one_nmem,
    h.mask_count⟩

theorem friGood_withW {ch : HChal C WR} {rs : List (ℕ × Fp3Model)} {Q : ℕ → Set Fp3Model}
    {Pq : ℕ → Finset Fp3Model} {sc : Fin R → Fp3Model} (h : FriGood C ch rs Q Pq sc)
    (a b : (c : Fin n) → Fin (w c) → Fp3Model) (s : (c : Fin n) → Fin (S c) × Fin 3 → Fp3Model)
    (m : Fin P × Fin 3 → Fp3Model) :
    FriGood C (withW ch a b s m) rs Q Pq sc :=
  ⟨h.hlen, h.hrs, h.hA, h.hQP, h.hxQ, h.hβ, h.hinj, h.hdisj, h.hD, h.hEdeg, h.hPt, h.hnW⟩

theorem friShapeOk_withW {ch : HChal C WR} {rs : List (ℕ × Fp3Model)} {Q : ℕ → Set Fp3Model}
    {Pq : ℕ → Finset Fp3Model} {sc : Fin R → Fp3Model} (h : FriShapeOk C ch rs Q Pq sc)
    (a b : (c : Fin n) → Fin (w c) → Fp3Model) (s : (c : Fin n) → Fin (S c) × Fin 3 → Fp3Model)
    (m : Fin P × Fin 3 → Fp3Model) :
    FriShapeOk C (withW ch a b s m) rs Q Pq sc :=
  ⟨h.hlen, h.hrs, h.hA, h.hQP, h.hxQ, h.hD, h.hEdeg, h.hPt, h.hnW⟩

end Weights

/-! ## The decoding of a record of a run is the verifier's decoding -/

section Bridge

variable {kOpen mw mo nR q lg : ℕ} {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}

/-- **`decRec` of the record of a run is the verifier's decoding**, up to the trace, quotient
and mask weights, when the run has `q` query indices and the randomizer group and columns lie
within the bounds of the record. -/
theorem decRec_toRec_eq (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (WR : ℕ)
    (L : DecodeZkPer.Layout n w S P R) (cl : ByteZk.Claims) (c : RunChal) (u : Fp3Model)
    (hq : c.indices.size = q) (hmw : WR ≤ mw) (hmo : L.oR < mo) :
    decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c) =
      withW (DecodeZkPer.decH C WR L lg (chalOfRun u c))
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wZ
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wZg
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wS
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wM := by
  have hp : (toRec kOpen mw mo nR q lg cl c).levelPts =
      DecodeZk.layerPts (chalOfRun u c).2 lg :=
    funext (levelPts_toRec cl c hq _ rfl)
  have hR : (fun i : Fin WR => (toRec kOpen mw mo nR q lg cl c).weight L.oR i) =
      fun i : Fin WR => DecodeZk.decWeight (chalOfRun u c).2 L.oR i := by
    funext i
    simp only [Rec.weight, hmo, lt_of_lt_of_le i.isLt hmw, ↓reduceDIte, toRec,
      DecodeZk.decWeight, chalOfRun, GoldilocksExt3.toModel_mul]
  unfold withW decRec DecodeZkPer.decH
  rw [hp, hR]
  rfl

end Bridge

/-! ## The shape conditions at a record, at the truncated rounds -/

section Shape

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR q : ℕ}

/-- **The points of layer `0` are queried points of round `0`**, when layer `0` sits on the
first FRI level. -/
theorem xs_zero_mem_recQ (pub : ByteZk.SinglePublic)
    {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R}
    (L : DecodeZkPer.Layout n w S P R) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
    (hlvl : L.lvl 0 = 0) (h0 : 0 < (pubSchedule pub).length)
    (k : Fin ((decRec (C := C) WR L x).mq 0)) :
    algebraMap GoldilocksField Fp3Model ((decRec (C := C) WR L x).xs 0 k) ∈ recQ pub x 0 := by
  have hm : (decRec (C := C) WR L x).xs 0 k ∈ x.levelPts (L.lvl 0) :=
    ((x.levelPts (L.lvl 0)).equivFin.symm k).2
  rw [hlvl] at hm
  obtain ⟨t, ht⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hm)
  refine ⟨t, (x.idx t).val % 2 ^ (pubSchedule pub).getD 0 1, Nat.mod_lt _ (Nat.two_pow_pos _),
    ?_⟩
  rw [← ht]
  congr 1
  unfold DecodeZk.ldePoint friPt friRow
  rw [cumLogArity_succ_getD h0, cumLogArity_zero, zero_add, Nat.shiftRight_zero, pow_zero,
    pow_one, Nat.shiftRight_eq_div_pow, Nat.div_add_mod', Goldilocks.toZMod_mul]

/-- **`FriShapeOk` at a record for the truncated rounds** `recRsT`: from the floor
`q · 2 ^ max a 1 + 2 · 3 ≤ N₀`, `R ≥ 1`, a first arity `2 ≤ 2 ^ a₀ ≤ 2 ^ max a 1`, layer `0` on
the first level, and the conditions on `Pq`. -/
theorem friShapeOk_decRecT (pub : ByteZk.SinglePublic)
    (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (L : DecodeZkPer.Layout n w S P R) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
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
    FriShapeOk C (decRec WR L x) (recRsT pub R x) (recQ pub x) Pq (recSc pub R) := by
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

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}

/-- **The record of a run whose algebraic sample is not bad is good at the truncated rounds**
`recRsT`, at the concrete decoding `decOf`, the queried points `recQ` and the rescalings `recSc`,
for every oracle and salts. The algebraic sample `toAlg` is the run's sample with `β₀` scaled by
the shift `t₀` of round `0`.

Hypotheses: the randomizer group and its `W_R ≥ 4` columns lie within the record bounds and
within the widest matrix and the most opening groups of the dummy's claims (which have `kOpen`
opening challenges); the heights `2 ^ kN h ≤ 2 ^ 32` and the first domain `≤ 2 ^ 32`, the
denominators `X ^ N - 1`, and the floor `q · 2 ^ max a 1 + 2 · 3 ≤ N h` at every layer with
`q ≥ 2`; a nonempty schedule whose first arity `2 ^ a₀` has `1 ≤ a₀ ≤ max a 1`, `R ≥ 1`; layer `0`
on the first level; and the conditions of `FriShapeOk` on `Pq` at the records of runs. -/
theorem friGoodAt_runChalOfT (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZkPer.Layout n w S P R)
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
  set D := DecodeZkPer.decH C WR L (pubLogMaxHeight pk.pub) c'
  have hD : D = withW (decRec (C := C) WR L x) D.wZ D.wZg D.wS D.wM := by
    rw [hE]
    rfl
  have hS := friShapeOk_decRecT pk.pub C L x (Pq x) (hfl 0) hq hR h0 ha0 haa hlvl
    (hQP cl c) (hPq1 cl c) (hPt cl c) (hnW cl c)
  have hSD : FriShapeOk C D (recRsT pk.pub R x) (recQ pk.pub x) (Pq x)
      (recSc pk.pub R) := by
    rw [hD]
    exact friShapeOk_withW hS _ _ _ _
  have h2 : 2 ≤ 2 ^ max a 1 :=
    (Nat.pow_le_pow_right (by norm_num) (le_max_right a 1)).trans' (by norm_num)
  have hsh : ShippedShapeM C WR L (pubLogMaxHeight pk.pub) a (chalS G) c'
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
  obtain ⟨hG, hF⟩ := heightsFriGoodM_of_not_bad C WR L (pubLogMaxHeight pk.pub) a
    (chalS G) c' (recRsT pk.pub R x) (recQ pk.pub x) (Pq x) (recSc pk.pub R) hWR kN hN hk hlg
    hDen hsh hbad
  show HGoodM rdAdj C (decRec WR L x) ∧
    FriGood C (decRec WR L x) (recRsT pk.pub R x) (recQ pk.pub x) (Pq x) (recSc pk.pub R)
  rw [hE]
  exact ⟨hGoodM_withW _ hG _ _ _ _, friGood_withW hF _ _ _ _⟩

end Good

end Cryptix.CertiFRI.Zk.WholeProofPer
