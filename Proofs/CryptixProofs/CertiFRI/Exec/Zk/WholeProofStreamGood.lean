import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamDecode

/-!
# Good records of the stream run at the concrete decoding

The good-record premise of the whole-proof theorem fails over all records at the concrete
decoding (`not_hgood_concrete`), but the bad-record bound `WholeBadBound` only reads it at the
records of the stream run. There it holds: the tensor schedule of a run is sampled by the
challenger for the widest matrix and the most opening groups of the run's claims, so the
randomizer weights are tensor weights of at least two column challenges, and they span the
extension as soon as the algebraic sample is not bad.

The record of the run challenges `c` decodes (`decRec`) to the verifier's decoding `decH` of
`chalOfRun u c` (`decRec_toRec_eq`), whose first folding challenge is `u · β₀` with `u = t₀` the
shift of round `0`: the first round of the shifted model (`recRs2`) folds with `β₀ · t₀`, and the
algebraic sample of the record is `scaleβ t₀` of the run's sample. So `BetaBad` of the scaled
sample is `hβ` of the shifted rounds.

* `sched_runChalOf`, `size_indices_runChalOf`: the schedule of a run is sampled for `mwOf`,
  `moOf` of its drawn values, and the run has `q` query indices;
* `xs_zero_mem_recQ`: the decoded points of layer `0` are queried points of round `0`;
* `friShapeOk_decRec`: `FriShapeOk` of every record of a run from the floor, the schedule and
  the conditions on `Pq`;
* `friGoodAt_runChalOf`: the record of every run whose algebraic sample is not bad is good;
* `length_eq_of_friGoodAt`, `not_friGoodAt_of_sum`: a good record needs a schedule of exactly
  `R` rounds, one per roll-in layer; a schedule whose arities sum past `R` times the arity cap
  has more, and then no record is good.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Zk.HidingHeightsMask Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.WholeProof.MaskFloor
open Polynomial Module

/-! ## The schedule and the query indices of a run -/

section Run

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (cl : ByteZk.Claims) (fuel : ℕ)

/-- The values a STARK run draws before `ζ`. -/
def preZOf (sr : StarkRun) : PreZ :=
  (sr.stage1Commit, (sr.ch.beta, sr.ch.gamma, sr.lookupState), sr.stage2Commit,
    (sr.ch.alpha, default), sr.quotientCommit)

/-- A STARK run whose accumulators are those of `alg` is `mkSR` of the values it draws. -/
theorem eq_mkSR (sr : StarkRun) (h : sr.accs = alg.accs sr.ch.beta sr.ch.gamma) :
    sr = mkSR alg (preZOf sr) (sr.ch.zeta, sr.state) := by
  obtain ⟨c1, c2, c3, accs, ⟨b, g, al, z⟩, ls, st⟩ := sr
  simp only at h
  subst h
  rfl

/-- The opening claims of a run are `clOf` of the values it draws. -/
theorem honestClaims_eq_clOf :
    honestClaims G pk alg salts cl =
      clOf pk alg (preZOf (starkRun G pk alg salts cl))
        ((starkRun G pk alg salts cl).ch.zeta, (starkRun G pk alg salts cl).state) := by
  unfold clOf
  rw [← eq_mkSR alg (starkRun G pk alg salts cl) rfl]

/-- **The schedule of a run is sampled** by the challenger for the widest matrix and the most
opening groups of the claims of its drawn values. -/
theorem sched_runChalOf : ∃ (x : PreZ) (z : Ext × ChallengerState) (st : ChallengerState),
    (runChalOf G pk alg salts cl fuel).sched =
      (TensorSchedule.sample (chalS G) st (mwOf pk alg x z) (moOf pk alg x z)).1 := by
  refine ⟨preZOf (starkRun G pk alg salts cl),
    ((starkRun G pk alg salts cl).ch.zeta, (starkRun G pk alg salts cl).state), ?_⟩
  unfold mwOf moOf
  rw [← honestClaims_eq_clOf]
  exact ⟨_, rfl⟩

/-- A run has `q` query indices. -/
theorem size_indices_runChalOf :
    (runChalOf G pk alg salts cl fuel).indices.size = pk.pub.sys.fri.numQueries := by
  simp only [runChalOf, friOut, List.size_toArray,
    Exec.CompletenessChecks.length_sampleIndices]

end Run

/-! ## The shape conditions at a record -/

section Shape

variable {n w S P R WR kOpen mw mo nR q : ℕ}

/-- **The points of layer `0` are queried points of round `0`**, when layer `0` sits on the
first FRI level: the point `s · ω^i` of the query `i` is the point of the row `i >> a₀`, entry
`i mod 2 ^ a₀`, of the codeword of round `0`. -/
theorem xs_zero_mem_recQ (pub : ByteZk.SinglePublic)
    {C : HCircuit GoldilocksField Fp3Model 3 n w S P R}
    (L : DecodeZk.Layout n w S P R) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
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

/-- The number of points of a level of a record is at most the number of queries. -/
theorem card_levelPts_le {lg : ℕ} (x : Rec kOpen mw mo nR q lg) (j : ℕ) :
    (x.levelPts j).card ≤ q :=
  (List.toFinset_card_le _).trans (by simp)

theorem mrArity_recRs2 (pub : ByteZk.SinglePublic) {lg : ℕ} (x : Rec kOpen mw mo nR q lg)
    (h0 : 0 < (pubSchedule pub).length) :
    mrArity (recRs2 pub x) 0 = 2 ^ (pubSchedule pub).getD 0 1 := by
  unfold mrArity
  simp only [recRs2_getD, h0, ↓reduceIte]

theorem mrChal_recRs2 (pub : ByteZk.SinglePublic) {lg : ℕ} (x : Rec kOpen mw mo nR q lg)
    (h0 : 0 < (pubSchedule pub).length) :
    mrChal (recRs2 pub x) 0 = recBeta x 0 * recT pub 0 := by
  unfold mrChal
  simp only [recRs2_getD, h0, ↓reduceIte]

/-- **`FriShapeOk` at a record**, for the rounds `recRs2`, the queried points `recQ` and the
rescalings `recSc`: from the floor `q · 2 ^ max a 1 + 2 · 3 ≤ N₀`, a first arity
`2 ≤ 2 ^ a₀ ≤ 2 ^ max a 1`, layer `0` on the first level, and the conditions on `Pq`. -/
theorem friShapeOk_decRec (pub : ByteZk.SinglePublic)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (L : DecodeZk.Layout n w S P R) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
    (Pq : ℕ → Finset Fp3Model) {a : ℕ} (hfl : q * 2 ^ max a 1 + 2 * 3 ≤ C.N 0) (hq : 2 ≤ q)
    (hlen : (pubSchedule pub).length = R) (h0 : 0 < (pubSchedule pub).length)
    (ha0 : 1 ≤ (pubSchedule pub).getD 0 1) (haa : (pubSchedule pub).getD 0 1 ≤ max a 1)
    (hlvl : L.lvl 0 = 0)
    (hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ recQ pub x j, y ^ mrSeg (recRs2 pub x) j i ∈ Pq i)
    (hPq1 : (Pq 1).card ≤ q)
    (hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1),
      recSc pub R k * y ∈ rollPts (decRec (C := C) WR L x) k)
    (hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg (recRs2 pub x) 0 ((k : ℕ) + 1) <
      2 * C.N 0 - 1) :
    ByteZk.FriShapeOk C (decRec WR L x) (recRs2 pub x) (recQ pub x) Pq (recSc pub R) := by
  have hA : mrArity (recRs2 pub x) 0 = 2 ^ (pubSchedule pub).getD 0 1 := mrArity_recRs2 pub x h0
  refine ⟨by rw [length_recRs2, hlen], fun p hp => ?_, ?_, hQP,
    xs_zero_mem_recQ pub L x hlvl h0, ?_, ?_, hPt, hnW⟩
  · obtain ⟨ai, -, rfl⟩ := List.mem_map.mp hp
    exact Nat.two_pow_pos _
  · rw [hA]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ha0
  · rw [finrank_fp3Model]
    exact Floor.friGood_hD_of_floor hfl (by norm_num) (card_levelPts_le x _)
  · rw [finrank_fp3Model]
    exact Floor.friGood_hEdeg_of_floor hfl
      (by rw [hA]; exact Nat.pow_le_pow_right (by norm_num) haa) hPq1 (by norm_num) (by omega)

end Shape

/-! ## Good records of the runs -/

section Good

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- **The record of a run whose algebraic sample is not bad is good**, at the concrete decoding
`decOf`, the rounds `recRs2`, the queried points `recQ` and the rescalings `recSc`, for every
oracle and salts. The algebraic sample `toAlg` is the run's sample with `β₀` scaled by the shift
`t₀` of round `0`.

Hypotheses: the randomizer group and its `W_R ≥ 4` columns lie within the record bounds and
within the widest matrix and the most opening groups of the dummy's claims (which have `kOpen`
opening challenges); the heights `2 ^ kN h ≤ 2 ^ 32` and the first domain `≤ 2 ^ 32`, the
denominators `X ^ N - 1`, and the floor `q · 2 ^ max a 1 + 2 · 3 ≤ N h` at every layer with
`q ≥ 2`; a schedule of `R ≥ 1` rounds whose first arity `2 ^ a₀` has `1 ≤ a₀ ≤ max a 1`; layer `0`
on the first level; and the conditions of `FriShapeOk` on `Pq` at the records of runs. -/
theorem friGoodAt_runChalOf (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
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
    (hlen : (pubSchedule pk.pub).length = R) (hR : 0 < R)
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
    FriGoodAt C₀ (numOfRec numAt) rdAdj (decOf (WR := WR) C₀ numAt L) (recRs2 pk.pub)
      (recQ pk.pub) Pq (fun _ => recSc pk.pub R)
      (toCRec pk cl (runChalOf G pk dummy salts cl fuel)) := by
  have hsz := size_indices_runChalOf G pk dummy salts cl fuel
  obtain ⟨xd, zd, st, hsched⟩ := sched_runChalOf G pk dummy salts cl fuel
  set c := runChalOf G pk dummy salts cl fuel with hc
  set x := toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c with hx
  set C := circOf C₀ (numOfRec numAt) x
  have h0 : 0 < (pubSchedule pk.pub).length := hlen ▸ hR
  have hE := decRec_toRec_eq C WR L cl c (recT pk.pub 0) hsz hmw hmo (kOpen := kOpen) (nR := nR)
    (lg := pubLogMaxHeight pk.pub)
  set c' := chalOfRun (recT pk.pub 0) c with hc'
  set D := DecodeZk.decH C WR L (pubLogMaxHeight pk.pub) c'
  have hD : D = withW (decRec (C := C) WR L x) D.wZ D.wZg D.wS D.wM := by
    rw [hE]
    rfl
  have hS := friShapeOk_decRec pk.pub C L x (Pq x) (hfl 0) hq hlen h0 ha0 haa hlvl
    (hQP cl c) (hPq1 cl c) (hPt cl c) (hnW cl c)
  have hSD : ByteZk.FriShapeOk C D (recRs2 pk.pub x) (recQ pk.pub x) (Pq x)
      (recSc pk.pub R) := by
    rw [hD]
    exact friShapeOk_withW hS _ _ _ _
  have h2 : 2 ≤ 2 ^ max a 1 :=
    (Nat.pow_le_pow_right (by norm_num) (le_max_right a 1)).trans' (by norm_num)
  have hsh : ByteZk.ShippedShapeM C WR L (pubLogMaxHeight pk.pub) a (chalS G) c'
      (recRs2 pk.pub x) (recQ pk.pub x) (Pq x) (recSc pk.pub R) :=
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
      arity := ⟨_, mrArity_recRs2 pk.pub x h0⟩
      beta0 := by
        rw [mrChal_recRs2 pk.pub x h0]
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
    (chalS G) c' (recRs2 pk.pub x) (recQ pk.pub x) (Pq x) (recSc pk.pub R) hWR kN hN hk hlg
    hDen hsh hbad
  show HGoodM rdAdj C (decRec WR L x) ∧
    ByteZk.FriGood C (decRec WR L x) (recRs2 pk.pub x) (recQ pk.pub x) (Pq x) (recSc pk.pub R)
  rw [hE]
  exact ⟨hGoodM_withW _ hG _ _ _ _, friGood_withW hF _ _ _ _⟩

end Good

/-! ## The number of rounds -/

section Rounds

variable {n w S P R WR kOpen mw mo nR q lg : ℕ}

/-- **A good record has one folding round per roll-in layer**: `FriGood.hlen` at the rounds
`recRs2` is `(pubSchedule pub).length = R`, a condition on the key alone. -/
theorem length_eq_of_friGoodAt (pub : ByteZk.SinglePublic)
    (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Rec kOpen mw mo nR q lg → NumFam n w P) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (dec : (x : Rec kOpen mw mo nR q lg) → HChal (circOf C₀ NumOf x) WR)
    (Q : Rec kOpen mw mo nR q lg → ℕ → Set Fp3Model)
    (Pq : Rec kOpen mw mo nR q lg → ℕ → Finset Fp3Model)
    (sc : Rec kOpen mw mo nR q lg → Fin R → Fp3Model) (x : Rec kOpen mw mo nR q lg)
    (h : FriGoodAt C₀ NumOf rd dec (recRs2 pub) Q Pq sc x) :
    (pubSchedule pub).length = R :=
  (length_recRs2 pub x).symm.trans h.2.hlen

/-- **No record is good when the schedule folds further than `R` rounds can**: if every arity of
the schedule is at most `2 ^ m` and the log arities sum to more than `R · m`, the schedule has
more than `R` rounds. -/
theorem not_friGoodAt_of_sum (pub : ByteZk.SinglePublic)
    (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Rec kOpen mw mo nR q lg → NumFam n w P) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (dec : (x : Rec kOpen mw mo nR q lg) → HChal (circOf C₀ NumOf x) WR)
    (Q : Rec kOpen mw mo nR q lg → ℕ → Set Fp3Model)
    (Pq : Rec kOpen mw mo nR q lg → ℕ → Finset Fp3Model)
    (sc : Rec kOpen mw mo nR q lg → Fin R → Fp3Model) {m : ℕ}
    (hm : ∀ a ∈ pubSchedule pub, a ≤ m) (hsum : R * m < (pubSchedule pub).sum)
    (x : Rec kOpen mw mo nR q lg) :
    ¬ FriGoodAt C₀ NumOf rd dec (recRs2 pub) Q Pq sc x := by
  intro h
  have hlen := length_eq_of_friGoodAt pub C₀ NumOf rd dec Q Pq sc x h
  have hle := List.sum_le_length_nsmul (pubSchedule pub) m hm
  rw [smul_eq_mul, hlen] at hle
  omega

end Rounds

end Cryptix.CertiFRI.Zk.WholeProof
