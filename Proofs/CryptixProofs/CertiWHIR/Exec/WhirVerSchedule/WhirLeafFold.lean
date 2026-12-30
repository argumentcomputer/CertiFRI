import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirLeafHash

/-!
# WHIR Phases 3d–3f: Coset Leaf Folding, Pruned Merkle Opening & Query Mapping (`WhirLeafFold`)

Proves:
1. `NoLeafAlias` (P0-2 non-aliasing guard for `prod160`, unconditionally discharged by
   `noLeafAlias_of_ge_256` whenever `256 ≤ sp.L.maxQueries`), plus `LeafTagLtRound` (across-round
   freshness preventing stale `leafTag` reuse).
2. `mdagTree_leaves_idx_inj`: every valid root-anchored `MdagTree` has pairwise-distinct leaf
   indices (eliminating duplicate-leaf collision assumptions completely!).
3. `Phase3fSlices` & `peel_phase3f` (`101` instructions at `pcs.phase3f`).
4. `phase3f_fold_spec` (`pcs.phase3f → pcs.phase3d + 8`): packs `NODES[u]`, computes
   `xCur = bitrevT0[b0] * bitrevT1[b1] * bitrevT2[b2] * bitrevT3[b3]`, runs the 3-stage
   butterfly fold (`foldCosetLeaf_k3_eq`), and writes `leafFv[u]` and `leafY[u]`.
5. `phase3df_openAndMap_spec` (`pcs.phase3d → pcs.phase3g`): composes `whir_u_loop`,
   `sub_verifyMdag_spec`, `whir_map_loop`, `query_div_mod_recover`, `sampleQueryIndicesWith_of_words`,
   `prunedAuthTreeOfMdag`, and `prunedAuthTree_readAndVerify` to construct the exact back-cursor
   pruned Merkle opening `openingBytes` accepted by `readAndVerifyPrunedOpeningWith` and prove
   that `roundYs[0..qCount-1]` and `roundFvs[0..qCount-1]` match `foldCosetLeaf` bit-for-bit!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. `NoLeafAlias`, `LeafTagLtRound`, `MdagTree` Leaf Injectivity & `sub_foldBfly_frame` -/

/-- **P0-2 Non-Aliasing Guard (`NoLeafAlias`):**
For `H4MemLayout.prod160` (`maxQueries = 160 < 256`), `emitPhase3d` (`nUnique`) and `emitPhase3f`
(`map_s`) only range-check `< 256` via `splitModeByte`, so non-aliasing requires witnessing
`nUnique ≤ L.maxQueries` at `pcs.phase3d` and `map_s < L.maxQueries` at `pcs.phase3f + 77`.
For `H4MemLayout.safe256` (`256 ≤ L.maxQueries`), `noLeafAlias_of_ge_256` discharges this
unconditionally from the FSM's own `splitModeByte` checks! -/
def NoLeafAlias (table : Array PhaseEntry) (pubIo : PubIoMap) (memSize : Nat)
    (tape : FsmTape) (L : H4MemLayout) (pcs : SubPc) : Prop :=
  (∀ f s, s.st = pcs.phase3d →
    runWhirVerFsmFuel table pubIo memSize tape f s = some true →
    (tape.witScalar s.step).toNat ≤ L.maxQueries) ∧
  (∀ f s, s.st = pcs.phase3f + 77 →
    runWhirVerFsmFuel table pubIo memSize tape f s = some true →
    (tape.witScalar s.step).toNat < L.maxQueries)

/-- Across-round tag freshness: before round `r`, every `leafTag[u]` (`u < L.maxQueries`)
has `c0 = k` for some `k ≤ r` (so `c0 ≠ r + 1`, preventing stale tag hits in `whir_map_loop`). -/
def LeafTagLtRound (L : H4MemLayout) (mem : Nat → GoldilocksExt5) (r : Nat) : Prop :=
  ∀ u < L.maxQueries, ∃ k ≤ r, (mem (L.leafTag + u)).c0 = Goldilocks.ofNat k

theorem leafTagLtRound_of_zero {L : H4MemLayout} {mem : Nat → GoldilocksExt5}
    (hz : ∀ a, 1804 ≤ a → mem a = GoldilocksExt5.zero) :
    LeafTagLtRound L mem 0 := fun u _ =>
  ⟨0, le_refl _, by
    have hlt : 1804 ≤ L.leafTag + u := by
      unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
        H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
        H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued
      omega
    rw [hz _ hlt]; rfl⟩

theorem leafTagLtRound_congr {L : H4MemLayout} {m1 m2 : Nat → GoldilocksExt5} {r : Nat}
    (h : LeafTagLtRound L m1 r)
    (hkept : MemKept m1 m2 (fun a => L.leafTag ≤ a ∧ a < L.leafTag + L.maxQueries)) :
    LeafTagLtRound L m2 r := fun u hu => by
  rw [hkept _ ⟨by omega, by omega⟩]; exact h u hu

/-- In ANY valid `MdagTree`, leaf indices are pairwise distinct across slots!
(Eliminates duplicate-leaf collision assumptions when constructing `PrunedAuthTree`.) -/
theorem mdagTree_leaves_idx_inj {H : WhirHashOracle} (t : MdagTree) :
    ∀ {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p : Nat}
      {u1 u2 : Nat} {i1 i2 : Goldilocks} {d1 d2 : Digest64},
      t.Valid H lvl idx d → idx = Goldilocks.ofNat p →
      (p + 1) * 2 ^ lvl ≤ Goldilocks.order →
      (u1, i1, d1) ∈ t.leaves → (u2, i2, d2) ∈ t.leaves →
      i1 = i2 → u1 = u2 := by
  induction t with
  | leaf u i dig =>
    intro _ _ _ _ u1 u2 i1 i2 d1 d2 _ _ _ h1 h2 _
    simp only [MdagTree.leaves, List.mem_singleton, Prod.mk.injEq] at h1 h2
    exact h1.1.trans h2.1.symm
  | sibR l _ _ _ c ih =>
    intro lvl idx d p u1 u2 i1 i2 d1 d2 hv hp hbd h1 h2 heq
    rcases hv with ⟨rfl, rfl, _, hvc⟩
    have hpow : (2 * p + 1) * 2 ^ l ≤ Goldilocks.order := by
      have : (2 * p + 1) * 2 ^ l ≤ (p + 1) * 2 ^ (l + 1) := by
        rw [Nat.pow_succ]; nlinarith [Nat.two_pow_pos l]
      omega
    exact ih hvc (gl_mul_inv2Base_eq_ofNat hp) hpow h1 h2 heq
  | sibL l _ _ _ c ih =>
    intro lvl idx d p u1 u2 i1 i2 d1 d2 hv hp hbd h1 h2 heq
    rcases hv with ⟨rfl, rfl, _, hvc⟩
    have hpow : (2 * p + 1 + 1) * 2 ^ l ≤ Goldilocks.order := by
      have : (2 * p + 1 + 1) * 2 ^ l = (p + 1) * 2 ^ (l + 1) := by rw [Nat.pow_succ]; ring
      omega
    exact ih hvc (gl_sub_one_mul_inv2Base_eq_ofNat hp) hpow h1 h2 heq
  | both l i _ _ left right ihL ihR =>
    intro lvl idx d p u1 u2 i1 i2 d1 d2 hv hp hbd h1 h2 heq
    rcases hv with ⟨rfl, rfl, _, hvL, hvR⟩
    have hLidx : i = Goldilocks.ofNat (2 * p) := gl_mul_inv2Base_eq_ofNat hp
    have hRidx : i.add Goldilocks.one = Goldilocks.ofNat (2 * p + 1) := by
      rw [hLidx, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
    have hbdL : (2 * p + 1) * 2 ^ l ≤ Goldilocks.order := by
      have : (2 * p + 1) * 2 ^ l ≤ (p + 1) * 2 ^ (l + 1) := by
        rw [Nat.pow_succ]; nlinarith [Nat.two_pow_pos l]
      omega
    have hbdR : (2 * p + 1 + 1) * 2 ^ l ≤ Goldilocks.order := by
      have : (2 * p + 1 + 1) * 2 ^ l = (p + 1) * 2 ^ (l + 1) := by rw [Nat.pow_succ]; ring
      omega
    simp only [MdagTree.leaves, List.mem_append] at h1 h2
    rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
    · exact ihL hvL hLidx hbdL h1L h2L heq
    · obtain ⟨q1, hq1Eq, _, hq1Hi, _, _⟩ := mdagTree_root_down left hvL hLidx h1L
      obtain ⟨q2, hq2Eq, hq2Lo, hq2Hi, _, _⟩ := mdagTree_root_down right hvR hRidx h2R
      exfalso; apply gl_ofNat_ne_of_ne (by omega) (by omega) (show q1 ≠ q2 by omega)
      exact hq1Eq.symm.trans (heq.trans hq2Eq)
    · obtain ⟨q1, hq1Eq, hq1Lo, hq1Hi, _, _⟩ := mdagTree_root_down right hvR hRidx h1R
      obtain ⟨q2, hq2Eq, _, hq2Hi, _, _⟩ := mdagTree_root_down left hvL hLidx h2L
      exfalso; apply gl_ofNat_ne_of_ne (by omega) (by omega) (show q1 ≠ q2 by omega)
      exact hq1Eq.symm.trans (heq.trans hq2Eq)
    · exact ihR hvR hRidx hbdR h1R h2R heq

section LeafFoldFsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Frame-only `sub_foldBfly` elimination (does not require `xCur = embed x`, used for the
vacuous `¬(leafIdx.toNat < 2 ^ 29)` branch prior to `sub_verifyMdag_spec`). -/
private theorem sub_foldBfly_frame {pcs : SubPc} {fuel retSt src dst twAddr : Nat}
    {α : GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.foldBfly (emitSubFoldBfly pcs))
    (hst : s.st = pcs.foldBfly)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst)
    (harg2 : (s.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat twAddr)
    (hy : s.y = α)
    (hsrc_lt : src + 2 < Goldilocks.order) (hdst_lt : dst < Goldilocks.order)
    (htw_lt : twAddr < Goldilocks.order) (hdst_ne : dst ≠ H4MemLayout.raL0)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧ s'.y = α ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ dst) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have htw_n : (s.mem H4MemLayout.arg2).c0.toNat = twAddr := by rw [harg2, gl_toNat_ofNat_lt htw_lt]
  have hsrc_n : (s.mem H4MemLayout.arg0).c0.toNat = src := by rw [harg0, gl_toNat_ofNat_lt (by omega)]
  have hdst_n : (s.mem H4MemLayout.arg1).c0.toNat = dst := by rw [harg1, gl_toNat_ofNat_lt hdst_lt]
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_loadE_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_mulMem_idx (by ps_at hsub, 2) (by rw [htw_n]; omega) hr2; dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeE_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨_, _, invV, f5, _, _, hf5, hr5⟩ := elim_inv_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
  have hsrc_7 : ∀ v, (memWrite (memWrite s.mem H4MemLayout.t2 v) H4MemLayout.t3 invV H4MemLayout.arg0).c0.toNat = src := fun _ => by
    rw [mw_ne (by decide), mw_ne (by decide)]; exact hsrc_n
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_idx (by ps_at hsub, 7) (by rw [hsrc_7]; omega) hr7; dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_addMem_idx (by ps_at hsub, 8) (by rw [hsrc_7]; omega) hr8; dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_mulMem_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_loadE_idx (by ps_at hsub, 11) (by rw [hsrc_7]; omega) hr11; dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_subMem_idx (by ps_at hsub, 12) (by rw [hsrc_7]; omega) hr12; dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_mulMem_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
  obtain ⟨f16, hf16, hr16⟩ := elim_setA0 (by ps_at hsub, 15) hr15; dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
  obtain ⟨_, f18, hf18, hr18⟩ := elim_foldPair (by ps_at hsub, 17)
    (by dsimp only; unfold H4MemLayout.t5 Goldilocks.order; decide) hr17; dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_loadA0_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr18; dsimp only at hr19
  have hdst_19 : ∀ v1 v2 v3, (memWrite (memWrite (memWrite (memWrite s.mem H4MemLayout.t2 v1) H4MemLayout.t3 invV)
      H4MemLayout.t4 v2) H4MemLayout.t5 v3 H4MemLayout.arg1).c0.toNat = dst := fun _ _ _ => by
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]; exact hdst_n
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_idx (by ps_at hsub, 19) (by rw [hdst_19]; omega) hr19; dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_ret (by ps_at hsub, 20) (by ps_at hsub, 21)
    (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
  simp only [hdst_19, Nat.zero_add] at hr21
  refine ⟨f21, _, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21; omega,
    by dsimp only; omega, ?_, (by dsimp only; exact hy), ?_, hr21⟩
  · dsimp only; rw [mw_ne (Ne.symm hdst_ne), mw_ne (by decide), mw_ne (by decide),
      mw_ne (by decide), mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · intro a ha; dsimp only
    rw [mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1, mw_ne ha.1]

/-! ## 2. Phase 3f Peeling (`emitPhase3f`, `101` instructions) & `noLeafAlias_of_ge_256` -/

/-- Decomposed instruction slices for `emitPhase3f` (`101` instructions at `pcs.phase3f`). -/
structure Phase3fSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hNode1  : PhaseSlice table pcs.phase3f (seqEmit pcs.phase3f
    [ iLoadA0 H4MemLayout.t6, iOp opChMovA1 0 0 0, iLoadA0 H4MemLayout.t0,
      iOp opChMovIdx 0 0 0, iLoadE H4MemLayout.constZero, iSetA0 1, iOp opChERotate 0 0 0 ])
  hNodeC1 : PhaseSlice table (pcs.phase3f + 7) (seqEmit (pcs.phase3f + 7) (iCopyReg regA1))
  hNode2  : PhaseSlice table (pcs.phase3f + 9) (seqEmit (pcs.phase3f + 9)
    [ iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0 ])
  hNodeC2 : PhaseSlice table (pcs.phase3f + 12) (seqEmit (pcs.phase3f + 12) (iCopyReg regIdx))
  hNode3  : PhaseSlice table (pcs.phase3f + 14) (seqEmit (pcs.phase3f + 14)
    [ iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0 ])
  hStNode : PhaseSlice table (pcs.phase3f + 17) (seqEmit (pcs.phase3f + 17)
    (iStoreIdxE sp.L.nodes H4MemLayout.i0))
  hBit0   : PhaseSlice table (pcs.phase3f + 19) (seqEmit (pcs.phase3f + 19)
    [ iLoadA0 H4MemLayout.t0, iOp opChSplitU64 splitModeByte 0 0,
      iOp opMLoadE H4MemLayout.bitrevT0 1 0 ])
  hBitC1  : PhaseSlice table (pcs.phase3f + 22) (seqEmit (pcs.phase3f + 22) (iCopyReg regA1))
  hBit1   : PhaseSlice table (pcs.phase3f + 24) (seqEmit (pcs.phase3f + 24)
    [ iOp opChSplitU64 splitModeByte 0 0, iOp opMMulMem H4MemLayout.bitrevT1 1 0 ])
  hBitC2  : PhaseSlice table (pcs.phase3f + 26) (seqEmit (pcs.phase3f + 26) (iCopyReg regA1))
  hBit2   : PhaseSlice table (pcs.phase3f + 28) (seqEmit (pcs.phase3f + 28)
    [ iOp opChSplitU64 splitModeByte 0 0, iOp opMMulMem H4MemLayout.bitrevT2 1 0 ])
  hBitC3  : PhaseSlice table (pcs.phase3f + 30) (seqEmit (pcs.phase3f + 30) (iCopyReg regA1))
  hBit3   : PhaseSlice table (pcs.phase3f + 32) (seqEmit (pcs.phase3f + 32)
    [ iOp opMMulMem H4MemLayout.bitrevT3 1 0, iStoreE H4MemLayout.xCur,
      iStoreImm H4MemLayout.i1 0, iStoreImm H4MemLayout.i2 4,
      iStoreImm H4MemLayout.arg2 H4MemLayout.twid2x ])
  hFcHead : PhaseSlice table (pcs.phase3f + 37) (seqEmit (pcs.phase3f + 37)
    [ iLoadA0 H4MemLayout.i1, iBrEq 3 (pcs.phase3f + 64),
      iOp opMLoadY H4MemLayout.roundAlphas 1 0,
      iStoreImm H4MemLayout.arg0 H4MemLayout.cosetBuf,
      iStoreImm H4MemLayout.arg1 H4MemLayout.cosetBuf,
      iLoadA0 H4MemLayout.i2, iStoreA0 H4MemLayout.t6 ])
  hFcBody : PhaseSlice table (pcs.phase3f + 44) (seqEmit (pcs.phase3f + 44)
    [ iLoadA0 H4MemLayout.t6, iBrEq 0 (pcs.phase3f + 54),
      iOp opChStoreA0 H4MemLayout.t6 0 pNeg1, iCall H4MemLayout.raL0 pcs.foldBfly,
      iLoadA0 H4MemLayout.arg0, iOp opChStoreA0 H4MemLayout.arg0 0 2 ])
  hFcInc1 : PhaseSlice table (pcs.phase3f + 50) (seqEmit (pcs.phase3f + 50)
    (iIncMem H4MemLayout.arg1))
  hFcInc2 : PhaseSlice table (pcs.phase3f + 52) (seqEmit (pcs.phase3f + 52)
    (iIncMemTo H4MemLayout.arg2 (pcs.phase3f + 44)))
  hFcNxt1 : PhaseSlice table (pcs.phase3f + 54) (seqEmit (pcs.phase3f + 54)
    [ iLoadE H4MemLayout.xCur, iMulMem H4MemLayout.xCur, iStoreE H4MemLayout.xCur,
      iLoadA0 H4MemLayout.i2, iOp opChSplitU64 splitModeBit 0 0 ])
  hFcNxtC : PhaseSlice table (pcs.phase3f + 59) (seqEmit (pcs.phase3f + 59) (iCopyReg regA1))
  hFcNxt2 : PhaseSlice table (pcs.phase3f + 61) (seqEmit (pcs.phase3f + 61)
    [ iStoreA0 H4MemLayout.i2 ])
  hFcNxt3 : PhaseSlice table (pcs.phase3f + 62) (seqEmit (pcs.phase3f + 62)
    (iIncMemTo H4MemLayout.i1 (pcs.phase3f + 37)))
  hStFv   : PhaseSlice table (pcs.phase3f + 64) (seqEmit (pcs.phase3f + 64)
    (iStoreIdxFrom sp.L.leafFv H4MemLayout.i0 H4MemLayout.cosetBuf))
  hStY    : PhaseSlice table (pcs.phase3f + 67) (seqEmit (pcs.phase3f + 67)
    (iStoreIdxFrom sp.L.leafY H4MemLayout.i0 H4MemLayout.xCur))
  hUInc   : PhaseSlice table (pcs.phase3f + 70) (seqEmit (pcs.phase3f + 70)
    [ iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3d + 8) ])
  hMdag   : PhaseSlice table (pcs.phase3f + 71) (seqEmit (pcs.phase3f + 71)
    [ iCall H4MemLayout.raL0 pcs.verifyMdag, iStoreImm H4MemLayout.i0 0,
      iLoadE H4MemLayout.rCurQ, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0,
      iBrEq 0 (pcs.phase3f + 101),
      iOp opChWitA0 0 0 0, iStoreA0 H4MemLayout.t0, iOp opChSplitU64 splitModeByte 0 0 ])
  hMapC   : PhaseSlice table (pcs.phase3f + 80) (seqEmit (pcs.phase3f + 80) (iCopyReg regA1))
  hMapOk  : PhaseSlice table (pcs.phase3f + 82) (seqEmit (pcs.phase3f + 82)
    [ iBrEqElse 0 (pcs.phase3f + 83) pcs.failPc,
      iLoadA0 H4MemLayout.i0, iOp opMLoadE H4MemLayout.queries 1 0,
      iMulMem H4MemLayout.constExtX, iAddMem H4MemLayout.rCur, iAddMem H4MemLayout.constOne,
      iStoreE H4MemLayout.t1, iLoadA0 H4MemLayout.t0, iOp opMLoadE sp.L.leafTag 1 0,
      iSubMem H4MemLayout.t1, iOp opMrkAssertE0 0 0 0, iOp opMLoadE sp.L.leafFv 1 0 ])
  hStRFv  : PhaseSlice table (pcs.phase3f + 94) (seqEmit (pcs.phase3f + 94)
    (iStoreIdxE sp.L.roundFvs H4MemLayout.i0))
  hLdLY   : PhaseSlice table (pcs.phase3f + 96) (seqEmit (pcs.phase3f + 96)
    [ iLoadA0 H4MemLayout.t0, iOp opMLoadE sp.L.leafY 1 0 ])
  hStRY   : PhaseSlice table (pcs.phase3f + 98) (seqEmit (pcs.phase3f + 98)
    (iStoreIdxE sp.L.roundYs H4MemLayout.i0))
  hMapInc : PhaseSlice table (pcs.phase3f + 100) (seqEmit (pcs.phase3f + 100)
    [ iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3f + 73) ])

theorem peel_phase3f {sp : ScheduleParams} {pcs : SubPc}
    (h3f : PhaseSlice table pcs.phase3f (emitPhase3f sp pcs)) :
    Phase3fSlices table sp pcs := by
  unfold emitPhase3f at h3f
  simp only [List.append_assoc] at h3f
  obtain ⟨hNode1, h1⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.t6, iOp opChMovA1 0 0 0, iLoadA0 H4MemLayout.t0,
      iOp opChMovIdx 0 0 0, iLoadE H4MemLayout.constZero, iSetA0 1, iOp opChERotate 0 0 0 ]) h3f
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
  obtain ⟨hNodeC1, h2⟩ := phaseSlice_seqEmit_split h1
  simp only [iCopyReg, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h2
  obtain ⟨hNode2, h3⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0 ]) h2
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h3
  obtain ⟨hNodeC2, h4⟩ := phaseSlice_seqEmit_split h3
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h4
  obtain ⟨hNode3, h5⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0 ]) h4
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h5
  obtain ⟨hStNode, h6⟩ := phaseSlice_seqEmit_split h5
  simp only [iStoreIdxE, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h6
  obtain ⟨hBit0, h7⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.t0, iOp opChSplitU64 splitModeByte 0 0,
      iOp opMLoadE H4MemLayout.bitrevT0 1 0 ]) h6
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h7
  obtain ⟨hBitC1, h8⟩ := phaseSlice_seqEmit_split h7
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h8
  obtain ⟨hBit1, h9⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChSplitU64 splitModeByte 0 0, iOp opMMulMem H4MemLayout.bitrevT1 1 0 ]) h8
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h9
  obtain ⟨hBitC2, h10⟩ := phaseSlice_seqEmit_split h9
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h10
  obtain ⟨hBit2, h11⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChSplitU64 splitModeByte 0 0, iOp opMMulMem H4MemLayout.bitrevT2 1 0 ]) h10
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h11
  obtain ⟨hBitC3, h12⟩ := phaseSlice_seqEmit_split h11
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h12
  obtain ⟨hBit3, h13⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opMMulMem H4MemLayout.bitrevT3 1 0, iStoreE H4MemLayout.xCur,
      iStoreImm H4MemLayout.i1 0, iStoreImm H4MemLayout.i2 4,
      iStoreImm H4MemLayout.arg2 H4MemLayout.twid2x ]) h12
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h13
  obtain ⟨hFcHead, h14⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i1, iBrEq 3 (pcs.phase3f + 64),
      iOp opMLoadY H4MemLayout.roundAlphas 1 0,
      iStoreImm H4MemLayout.arg0 H4MemLayout.cosetBuf,
      iStoreImm H4MemLayout.arg1 H4MemLayout.cosetBuf,
      iLoadA0 H4MemLayout.i2, iStoreA0 H4MemLayout.t6 ]) h13
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14
  obtain ⟨hFcBody, h15⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.t6, iBrEq 0 (pcs.phase3f + 54),
      iOp opChStoreA0 H4MemLayout.t6 0 pNeg1, iCall H4MemLayout.raL0 pcs.foldBfly,
      iLoadA0 H4MemLayout.arg0, iOp opChStoreA0 H4MemLayout.arg0 0 2 ]) h14
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h15
  obtain ⟨hFcInc1, h16⟩ := phaseSlice_seqEmit_split h15
  simp only [iIncMem, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h16
  obtain ⟨hFcInc2, h17⟩ := phaseSlice_seqEmit_split h16
  simp only [iIncMemTo_len, Nat.add_assoc, Nat.reduceAdd] at h17
  obtain ⟨hFcNxt1, h18⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadE H4MemLayout.xCur, iMulMem H4MemLayout.xCur, iStoreE H4MemLayout.xCur,
      iLoadA0 H4MemLayout.i2, iOp opChSplitU64 splitModeBit 0 0 ]) h17
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h18
  obtain ⟨hFcNxtC, h19⟩ := phaseSlice_seqEmit_split h18
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h19
  obtain ⟨hFcNxt2, h20⟩ := phaseSlice_seqEmit_split (xs := [ iStoreA0 H4MemLayout.i2 ]) h19
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h20
  obtain ⟨hFcNxt3, h21⟩ := phaseSlice_seqEmit_split h20
  simp only [iIncMemTo_len, Nat.add_assoc, Nat.reduceAdd] at h21
  obtain ⟨hStFv, h22⟩ := phaseSlice_seqEmit_split h21
  simp only [iStoreIdxFrom_len, Nat.add_assoc, Nat.reduceAdd] at h22
  obtain ⟨hStY, h23⟩ := phaseSlice_seqEmit_split h22
  simp only [iStoreIdxFrom_len, Nat.add_assoc, Nat.reduceAdd] at h23
  obtain ⟨hUInc, h24⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3d + 8) ]) h23
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h24
  obtain ⟨hMdag, h25⟩ := phaseSlice_seqEmit_split (xs :=
    [ iCall H4MemLayout.raL0 pcs.verifyMdag, iStoreImm H4MemLayout.i0 0,
      iLoadE H4MemLayout.rCurQ, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0,
      iBrEq 0 (pcs.phase3f + 101),
      iOp opChWitA0 0 0 0, iStoreA0 H4MemLayout.t0, iOp opChSplitU64 splitModeByte 0 0 ]) h24
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h25
  obtain ⟨hMapC, h26⟩ := phaseSlice_seqEmit_split h25
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h26
  obtain ⟨hMapOk, h27⟩ := phaseSlice_seqEmit_split (xs :=
    [ iBrEqElse 0 (pcs.phase3f + 83) pcs.failPc,
      iLoadA0 H4MemLayout.i0, iOp opMLoadE H4MemLayout.queries 1 0,
      iMulMem H4MemLayout.constExtX, iAddMem H4MemLayout.rCur, iAddMem H4MemLayout.constOne,
      iStoreE H4MemLayout.t1, iLoadA0 H4MemLayout.t0, iOp opMLoadE sp.L.leafTag 1 0,
      iSubMem H4MemLayout.t1, iOp opMrkAssertE0 0 0 0, iOp opMLoadE sp.L.leafFv 1 0 ]) h26
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h27
  obtain ⟨hStRFv, h28⟩ := phaseSlice_seqEmit_split h27
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h28
  obtain ⟨hLdLY, h29⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.t0, iOp opMLoadE sp.L.leafY 1 0 ]) h28
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h29
  obtain ⟨hStRY, hMapInc⟩ := phaseSlice_seqEmit_split h29
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at hMapInc
  exact ⟨hNode1, hNodeC1, hNode2, hNodeC2, hNode3, hStNode, hBit0, hBitC1, hBit1, hBitC2,
    hBit2, hBitC3, hBit3, hFcHead, hFcBody, hFcInc1, hFcInc2, hFcNxt1, hFcNxtC, hFcNxt2,
    hFcNxt3, hStFv, hStY, hUInc, hMdag, hMapC, hMapOk, hStRFv, hLdLY, hStRY, hMapInc⟩

/-- **Unconditional `NoLeafAlias` Discharge for `safe256` (`256 ≤ sp.L.maxQueries`):**
whenever the layout allocates at least `256` leaf slots, the FSM's own `splitModeByte` checks
guarantee `NoLeafAlias` for EVERY `tape` with ZERO extra hypotheses! -/
theorem noLeafAlias_of_ge_256 {sp : ScheduleParams} {pcs : SubPc}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (h256 : 256 ≤ sp.L.maxQueries) :
    NoLeafAlias table pubIo memSize tape sp.L pcs := by
  have h3d := peel_phase3d hs.hPhase3d
  have h3f := peel_phase3f hs.hPhase3f
  have hfail := scheduleSlices_isFailTrap hs
  have h3dLt : pcs.phase3d + 10 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3fLt : pcs.phase3f + 90 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hfailLt : pcs.failPc < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  constructor
  · intro f s hst hrun
    obtain ⟨f1, _, hr1⟩ := elim_witA0 (by rw [hst]; ps_at h3d.hNuPre, 0) hrun
    set w := tape.witScalar s.step
    by_cases hw0 : w = Goldilocks.ofNat 0
    · rw [hw0]; exact Nat.zero_le _
    · obtain ⟨f2, _, hr2⟩ := elim_brEq_notTaken (by ps_at h3d.hNuPre, 1) (by omega) hw0 hr1
      obtain ⟨_, f3, _, hr3⟩ := elim_storeA0_abs (by ps_at h3d.hNuPre, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      obtain ⟨f4, _, hr4⟩ := elim_splitByte (by ps_at h3d.hNuPre, 3) hr3; dsimp only at hr4
      obtain ⟨f5, _, hr5⟩ := elim_copyReg (by ps_at h3d.hNuC1, 0) (by ps_at h3d.hNuC1, 1) (Or.inr (Or.inr rfl)) hr4
      simp only [fsmRegSel, regA1] at hr5
      rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr5
      have hdiv0 : w.toNat / 256 = 0 := by
        by_contra hne
        have hlt : w.toNat / 256 < Goldilocks.order := by
          have := Goldilocks.toNat_lt_order w; omega
        obtain ⟨_, _, hrF⟩ := elim_brEq_notTaken (by ps_at h3d.hULoop, 0) (by omega)
          (gl_ofNat_ne_of_ne hlt (by decide) hne) hr5
        exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
      omega
  · intro f s hst hrun
    obtain ⟨f1, _, hr1⟩ := elim_witA0 (by rw [hst]; ps_at h3f.hMdag, 6) hrun
    set w := tape.witScalar s.step
    obtain ⟨_, f2, _, hr2⟩ := elim_storeA0_abs (by ps_at h3f.hMdag, 7) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
    obtain ⟨f3, _, hr3⟩ := elim_splitByte (by ps_at h3f.hMdag, 8) hr2; dsimp only at hr3
    obtain ⟨f4, _, hr4⟩ := elim_copyReg (by ps_at h3f.hMapC, 0) (by ps_at h3f.hMapC, 1) (Or.inr (Or.inr rfl)) hr3
    simp only [fsmRegSel, regA1] at hr4
    rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr4
    have hdiv0 : w.toNat / 256 = 0 := by
      by_contra hne
      have hlt : w.toNat / 256 < Goldilocks.order := by
        have := Goldilocks.toNat_lt_order w; omega
      obtain ⟨_, _, hrF⟩ := elim_brEq_notTaken (by ps_at h3f.hMapOk, 0) (by omega)
        (gl_ofNat_ne_of_ne hlt (by decide) hne) hr4
      exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
    omega

/-! ## 3. Phase 3f Coset Folding (`pcs.phase3f → pcs.phase3d + 8`) -/

/-- One butterfly iteration of `fc_i_loop` (`b+44..53 → b+44`) in the exact `xCur = embed x` case. -/
private theorem phase3f_fcStep_exact {sp : ScheduleParams} {pcs : SubPc}
    {rem src dst twIdx fuel : Nat} {α v0 v1 : GoldilocksExt5} {x tw : Goldilocks} {s : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hrem : 0 < rem) (hremLt : rem < 8)
    (hsrcLt : src + 2 < Goldilocks.order) (hdstLt : dst < Goldilocks.order) (htwLt : twIdx < 15)
    (hdisj : src ≠ H4MemLayout.t2 ∧ src ≠ H4MemLayout.t3 ∧ src ≠ H4MemLayout.t4 ∧ src ≠ H4MemLayout.t5 ∧
      src + 1 ≠ H4MemLayout.t2 ∧ src + 1 ≠ H4MemLayout.t3 ∧ src + 1 ≠ H4MemLayout.t4 ∧ src + 1 ≠ H4MemLayout.t5 ∧
      dst ≠ H4MemLayout.raL0 ∧ dst ≠ H4MemLayout.t6 ∧ dst ≠ H4MemLayout.arg0 ∧ dst ≠ H4MemLayout.arg1 ∧
      dst ≠ H4MemLayout.arg2 ∧ dst ≠ H4MemLayout.xCur ∧ dst ≠ H4MemLayout.constInv2 ∧ dst ≠ H4MemLayout.twid2x + twIdx ∧
      src ≠ H4MemLayout.raL0 ∧ src ≠ H4MemLayout.t6 ∧ src + 1 ≠ H4MemLayout.raL0 ∧ src + 1 ≠ H4MemLayout.t6)
    (hst : s.st = pcs.phase3f + 44)
    (hinv2 : s.mem H4MemLayout.constInv2 = invTwoExt5)
    (ht6 : (s.mem H4MemLayout.t6).c0 = Goldilocks.ofNat rem)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst)
    (harg2 : (s.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + twIdx))
    (hx : s.mem H4MemLayout.xCur = GoldilocksExt5.embed x) (hy : s.y = α)
    (htw : s.mem (H4MemLayout.twid2x + twIdx) = GoldilocksExt5.embed (tw.add tw))
    (hv0 : s.mem src = v0) (hv1 : s.mem (src + 1) = v1)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    x.mul tw ≠ Goldilocks.zero ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3f + 44 ∧ s'.y = α ∧
      (s'.mem H4MemLayout.t6).c0 = Goldilocks.ofNat (rem - 1) ∧
      (s'.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat (src + 2) ∧
      (s'.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat (dst + 1) ∧
      (s'.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + (twIdx + 1)) ∧
      s'.mem dst = foldPair α ((v0.add v1).mul invTwoExt5)
        (((v0.sub v1).mul invTwoExt5).mul (GoldilocksExt5.embed (x.mul tw).inv)) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ dst) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3f.hFcBody, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3f.hFcBody, 1) (by omega)
    (by dsimp only; rw [ht6]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at h3f.hFcBody, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3f.hFcBody, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨hne0, f5, s5, hf5, hstep5, hst5, hy5, hdst5, hkept5, hr5⟩ :=
    sub_foldBfly_spec (src := src) (dst := dst) (twAddr := H4MemLayout.twid2x + twIdx)
      (v0 := v0) (v1 := v1) (α := α) (x := x) (tw := tw) hs.hFoldBfly rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hinv2])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg2])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx])
      (by dsimp only; exact hy)
      (by dsimp only; rw [mw_ne (by unfold H4MemLayout.twid2x H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.twid2x H4MemLayout.t6; omega), htw])
      (by dsimp only; rw [mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv0])
      (by dsimp only; rw [mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hv1])
      hsrcLt hdstLt (by unfold H4MemLayout.twid2x Goldilocks.order; omega)
      ⟨hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2.1, hdisj.2.2.2.2.1, hdisj.2.2.2.2.2.1,
       hdisj.2.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.2.2.1⟩
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr4
  obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by rw [hst5]; ps_at h3f.hFcBody, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at h3f.hFcBody, 5) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_incMem (by ps_at h3f.hFcInc1, 0) (by ps_at h3f.hFcInc1, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_incMem (by ps_at h3f.hFcInc2, 0) (by ps_at h3f.hFcInc2, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
  obtain ⟨s9, hs9, hr9⟩ : ∃ s9, s9 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f9 s9 = some true := ⟨_, rfl, hr9⟩
  have ht6Dec : (s.mem H4MemLayout.t6).c0.add (Goldilocks.ofNat pNeg1) = Goldilocks.ofNat (rem - 1) := by
    rw [ht6, show Goldilocks.ofNat pNeg1 = glNegOne from rfl]; apply toZMod_injective
    rw [gl_toZMod_add, toZMod_ofNat, toZMod_ofNat, gl_toZMod_negOne]
    have hrm : (rem : ZMod Goldilocks.order) = ((rem - 1 : Nat) : ZMod Goldilocks.order) + 1 := by
      have h1 : rem = (rem - 1) + 1 := by omega
      rw [h1]; push_cast; rfl
    rw [hrm]; ring
  have hkeep9 : MemKept s.mem s9.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
      a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
      a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ dst) := fun a ha => by
    rw [hs9]; dsimp only
    rw [mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1,
      hkept5 a ⟨ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2⟩]
    dsimp only; rw [mw_ne ha.1, mw_ne ha.2.2.2.2.2.2.2.2.1]
  refine ⟨hne0, f9, s9, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9; omega,
    by rw [hs9]; dsimp only at hstep5 ⊢; omega, by rw [hs9], by rw [hs9]; exact hy5, ?_, ?_, ?_, ?_, ?_, hkeep9, hr9⟩
  · rw [hs9]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept5 _ ⟨by decide, by decide, by decide, by decide, Ne.symm hdisj.2.2.2.2.2.2.2.2.2.1⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq]; exact ht6Dec
  · rw [hs9]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hkept5 _ ⟨by decide, by decide, by decide, by decide, Ne.symm hdisj.2.2.2.2.2.2.2.2.2.2.1⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0, gl_ofNat_add]
  · rw [hs9]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [mw_ne (by decide), hkept5 _ ⟨by decide, by decide, by decide, by decide, Ne.symm hdisj.2.2.2.2.2.2.2.2.2.2.2.1⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
  · rw [hs9]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [mw_ne (by decide), mw_ne (by decide), hkept5 _ ⟨by decide, by decide, by decide, by decide, Ne.symm hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg2, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, Nat.add_assoc]
  · rw [hs9]; dsimp only
    rw [mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1, mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.2.1,
      mw_ne hdisj.2.2.2.2.2.2.2.2.2.2.1, hdst5]

/-- Frame-only `fc_i_loop` (`b+44..53 → b+54`) for `rem` iterations (arbitrary `xCur`). -/
private theorem phase3f_fcInner_frame {sp : ScheduleParams} {pcs : SubPc}
    {rem src dst twIdx fuel : Nat} {α : GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hrem : rem ≤ 4) (hsrc : src + 2 * rem ≤ 8) (hdst : dst + rem ≤ 8) (htw : twIdx + rem ≤ 15)
    (hst : s.st = pcs.phase3f + 44) (hy : s.y = α)
    (ht6 : (s.mem H4MemLayout.t6).c0 = Goldilocks.ofNat rem)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat (H4MemLayout.cosetBuf + src))
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat (H4MemLayout.cosetBuf + dst))
    (harg2 : (s.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + twIdx))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3f + 54 ∧
      (s'.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + (twIdx + rem)) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  induction rem generalizing src dst twIdx fuel s with
  | zero =>
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3f.hFcBody, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3f.hFcBody, 1) (by omega) (by dsimp only; exact ht6) hr1
    dsimp only at hr2
    obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
    exact ⟨f2, s2, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
      by rw [hs2, Nat.add_zero]; exact harg2, fun _ _ => by rw [hs2], hr2⟩
  | succ r ih =>
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3f.hFcBody, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3f.hFcBody, 1) (by omega)
      (by dsimp only; rw [ht6]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at h3f.hFcBody, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3f.hFcBody, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
    obtain ⟨f5, s5, hf5, hstep5, hst5, hy5, hkept5, hr5⟩ :=
      sub_foldBfly_frame (α := α) (src := H4MemLayout.cosetBuf + src) (dst := H4MemLayout.cosetBuf + dst)
        (twAddr := H4MemLayout.twid2x + twIdx) hs.hFoldBfly rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg2])
        (by dsimp only; exact hy)
        (by unfold H4MemLayout.cosetBuf Goldilocks.order; omega)
        (by unfold H4MemLayout.cosetBuf Goldilocks.order; omega)
        (by unfold H4MemLayout.twid2x Goldilocks.order; omega)
        (by unfold H4MemLayout.cosetBuf H4MemLayout.raL0; omega)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr4
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by rw [hst5]; ps_at h3f.hFcBody, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
    obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at h3f.hFcBody, 5) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_incMem (by ps_at h3f.hFcInc1, 0) (by ps_at h3f.hFcInc1, 1)
      (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_incMem (by ps_at h3f.hFcInc2, 0) (by ps_at h3f.hFcInc2, 1)
      (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
    have ht6Dec : (s.mem H4MemLayout.t6).c0.add (Goldilocks.ofNat pNeg1) = Goldilocks.ofNat r := by
      rw [ht6, show Goldilocks.ofNat pNeg1 = glNegOne from rfl]; apply toZMod_injective
      rw [gl_toZMod_add, toZMod_ofNat, toZMod_ofNat, gl_toZMod_negOne]; push_cast; ring
    obtain ⟨s9, hs9, hr9⟩ : ∃ s9, s9 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f9 s9 = some true := ⟨_, rfl, hr9⟩
    obtain ⟨f', s', hf', hstep', hst', harg2', hkept', hr'⟩ :=
      ih (src := src + 2) (dst := dst + 1) (twIdx := twIdx + 1) (by omega) (by omega) (by omega) (by omega)
        (by rw [hs9]) (by rw [hs9]; exact hy5)
        (by rw [hs9]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept5 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.cosetBuf H4MemLayout.t6; omega⟩]
            dsimp only; rw [mw_ne (by decide), mw_eq]; exact ht6Dec)
        (by rw [hs9]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [hkept5 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.cosetBuf H4MemLayout.arg0; omega⟩]
            dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0, gl_ofNat_add, Nat.add_assoc])
        (by rw [hs9]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_ne (by decide), hkept5 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.cosetBuf H4MemLayout.arg1; omega⟩]
            dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, Nat.add_assoc])
        (by rw [hs9]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_ne (by decide), mw_ne (by decide), hkept5 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.cosetBuf H4MemLayout.arg2; omega⟩]
            dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg2, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, Nat.add_assoc])
        hr9
    refine ⟨f', s', by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf'; omega,
      by rw [hs9] at hstep'; clear * - hstep5 hstep'; dsimp only at *; omega, hst',
      by rw [harg2']; congr 1; omega, fun a ha => ?_, hr'⟩
    rw [hkept' a ha, hs9]; dsimp only
    rw [mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1,
      hkept5 a ⟨ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
        by intro heq; exact ha.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩⟩]
    dsimp only; rw [mw_ne ha.1, mw_ne ha.2.2.2.2.2.2.2.2.1]

/-- Exact `k = 3` 3-stage butterfly fold helper (`pcs.phase3f + 37 → pcs.phase3f + 64`). -/
private theorem phase3f_exact3Stage {sp : ScheduleParams} {pcs : SubPc} {f32 : Nat}
    {x0 : Goldilocks} {cosetVals roundAlphas : Array GoldilocksExt5} {s32 : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hcosSz : cosetVals.size = 8) (hrASz : roundAlphas.size = 3)
    (hst32 : s32.st = pcs.phase3f + 37)
    (hx32 : s32.mem H4MemLayout.xCur = GoldilocksExt5.embed x0)
    (hi1_32 : (s32.mem H4MemLayout.i1).c0 = Goldilocks.ofNat 0)
    (hi2_32 : (s32.mem H4MemLayout.i2).c0 = Goldilocks.ofNat 4)
    (ha2_32 : (s32.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat H4MemLayout.twid2x)
    (htwM : ∀ idx < 7, s32.mem (H4MemLayout.twid2x + idx) = GoldilocksExt5.embed (twid2xEntry 3 idx))
    (hinv2_32 : s32.mem H4MemLayout.constInv2 = invTwoExt5)
    (hαM : ∀ idx (hidx : idx < 3), s32.mem (H4MemLayout.roundAlphas + idx) = roundAlphas[idx]'(by omega))
    (hcos32 : ∀ j (hj : j < 8), s32.mem (H4MemLayout.cosetBuf + j) = cosetVals[j]'(by omega))
    (hr32 : runWhirVerFsmFuel table pubIo memSize tape f32 s32 = some true) :
    ∃ fD sD, fD < f32 ∧ s32.step < sD.step ∧ sD.st = pcs.phase3f + 64 ∧
      foldCosetLeaf cosetVals x0 roundAlphas =
        some (sD.mem H4MemLayout.cosetBuf, ((x0.mul x0).mul (x0.mul x0)).mul ((x0.mul x0).mul (x0.mul x0))) ∧
      sD.mem H4MemLayout.xCur =
        GoldilocksExt5.embed (((x0.mul x0).mul (x0.mul x0)).mul ((x0.mul x0).mul (x0.mul x0))) ∧
      MemKept s32.mem sD.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape fD sD = some true := by
  have hbLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have htw3 := twid2xEntry_3_vals
  have hstageHd : ∀ {stIdx i2v fS : Nat} {sS : FsmState} (hstLt : stIdx < 3),
      sS.st = pcs.phase3f + 37 →
      (sS.mem H4MemLayout.i1).c0 = Goldilocks.ofNat stIdx →
      (sS.mem H4MemLayout.i2).c0 = Goldilocks.ofNat i2v →
      sS.mem (H4MemLayout.roundAlphas + stIdx) = roundAlphas[stIdx]'(by omega) →
      runWhirVerFsmFuel table pubIo memSize tape fS sS = some true →
      ∃ fH sH, fH < fS ∧ sS.step < sH.step ∧ sH.st = pcs.phase3f + 44 ∧
        sH.y = roundAlphas[stIdx]'(by omega) ∧
        (sH.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat H4MemLayout.cosetBuf ∧
        (sH.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat H4MemLayout.cosetBuf ∧
        (sH.mem H4MemLayout.t6).c0 = Goldilocks.ofNat i2v ∧
        MemKept sS.mem sH.mem (fun a => a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.t6) ∧
        runWhirVerFsmFuel table pubIo memSize tape fH sH = some true := by
    intro stIdx i2v fS sS hstLt hstS hi1S hi2S hαS hrS
    have hi1N : (sS.mem H4MemLayout.i1).c0.toNat = stIdx := by
      rw [hi1S]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstS]; ps_at h3f.hFcHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrS
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3f.hFcHead, 1) (by omega)
      (by dsimp only; rw [hi1S]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadY_idx (by ps_at h3f.hFcHead, 2)
      (by dsimp only; rw [hi1N]; unfold H4MemLayout.roundAlphas Goldilocks.order; omega) hr2; dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3f.hFcHead, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at h3f.hFcHead, 4) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at h3f.hFcHead, 5) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at h3f.hFcHead, 6) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
    obtain ⟨sH, hsH, hr7⟩ : ∃ sH, sH = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f7 sH = some true := ⟨_, rfl, hr7⟩
    exact ⟨f7, sH, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega, by rw [hsH]; dsimp only; omega, by rw [hsH],
      by rw [hsH]; dsimp only; rw [hi1N, hαS],
      by rw [hsH]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
      by rw [hsH]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl,
      by rw [hsH]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
         rw [mw_ne (by decide), mw_ne (by decide), hi2S, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero],
      fun a ha => by rw [hsH]; dsimp only; rw [mw_ne ha.2.2, mw_ne ha.2.1, mw_ne ha.1], hr7⟩
  have hstageTl : ∀ {stIdx i2v fT : Nat} {xC : Goldilocks} {sT : FsmState},
      i2v < 8 → sT.st = pcs.phase3f + 44 →
      (sT.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 0 →
      sT.mem H4MemLayout.xCur = GoldilocksExt5.embed xC →
      (sT.mem H4MemLayout.i1).c0 = Goldilocks.ofNat stIdx →
      (sT.mem H4MemLayout.i2).c0 = Goldilocks.ofNat i2v →
      runWhirVerFsmFuel table pubIo memSize tape fT sT = some true →
      ∃ fN sN, fN < fT ∧ sT.step < sN.step ∧ sN.st = pcs.phase3f + 37 ∧
        sN.mem H4MemLayout.xCur = GoldilocksExt5.embed (xC.mul xC) ∧
        (sN.mem H4MemLayout.i1).c0 = Goldilocks.ofNat (stIdx + 1) ∧
        (sN.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (i2v / 2) ∧
        MemKept sT.mem sN.mem (fun a => a ≠ H4MemLayout.xCur ∧ a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2) ∧
        runWhirVerFsmFuel table pubIo memSize tape fN sN = some true := by
    intro stIdx i2v fT xC sT hi2Lt hstT ht6T hxT hi1T hi2T hrT
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstT]; ps_at h3f.hFcBody, 0) (gl_lt_order_of_le_65536 (by decide)) hrT
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3f.hFcBody, 1) (by omega) (by dsimp only; exact ht6T) hr1
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at h3f.hFcNxt1, 0) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_mulMem_abs (by ps_at h3f.hFcNxt1, 1) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by ps_at h3f.hFcNxt1, 2) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at h3f.hFcNxt1, 3) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
    obtain ⟨f7, hf7, hr7⟩ := elim_splitBit (by ps_at h3f.hFcNxt1, 4) hr6; dsimp only at hr7
    rw [mw_ne (by decide), hi2T, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hr7
    obtain ⟨f8, hf8, hr8⟩ := elim_copyReg (by ps_at h3f.hFcNxtC, 0) (by ps_at h3f.hFcNxtC, 1) (Or.inr (Or.inr rfl)) hr7
    simp only [fsmRegSel, regA1] at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at h3f.hFcNxt2, 0) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_incMem (by ps_at h3f.hFcNxt3, 0) (by ps_at h3f.hFcNxt3, 1)
      (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
    obtain ⟨sN, hsN, hr10⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f10 sN = some true := ⟨_, rfl, hr10⟩
    exact ⟨f10, sN, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10; omega,
      by rw [hsN]; dsimp only; omega, by rw [hsN],
      by rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hxT, ext5_embed_mul],
      by rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
         rw [mw_ne (by decide), mw_ne (by decide), hi1T, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add],
      by rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
         rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero],
      fun a ha => by rw [hsN]; dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2, mw_ne ha.1], hr10⟩
  have hcosDisj : ∀ (srcOff dstOff twI : Nat), srcOff < 7 → dstOff < 8 → twI < 15 →
      (H4MemLayout.cosetBuf + srcOff) ≠ H4MemLayout.t2 ∧ (H4MemLayout.cosetBuf + srcOff) ≠ H4MemLayout.t3 ∧
      (H4MemLayout.cosetBuf + srcOff) ≠ H4MemLayout.t4 ∧ (H4MemLayout.cosetBuf + srcOff) ≠ H4MemLayout.t5 ∧
      (H4MemLayout.cosetBuf + srcOff) + 1 ≠ H4MemLayout.t2 ∧ (H4MemLayout.cosetBuf + srcOff) + 1 ≠ H4MemLayout.t3 ∧
      (H4MemLayout.cosetBuf + srcOff) + 1 ≠ H4MemLayout.t4 ∧ (H4MemLayout.cosetBuf + srcOff) + 1 ≠ H4MemLayout.t5 ∧
      (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.raL0 ∧ (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.t6 ∧
      (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.arg0 ∧ (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.arg1 ∧
      (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.arg2 ∧ (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.xCur ∧
      (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.constInv2 ∧
      (H4MemLayout.cosetBuf + dstOff) ≠ H4MemLayout.twid2x + twI ∧
      (H4MemLayout.cosetBuf + srcOff) ≠ H4MemLayout.raL0 ∧ (H4MemLayout.cosetBuf + srcOff) ≠ H4MemLayout.t6 ∧
      (H4MemLayout.cosetBuf + srcOff) + 1 ≠ H4MemLayout.raL0 ∧ (H4MemLayout.cosetBuf + srcOff) + 1 ≠ H4MemLayout.t6 := fun sO dO tI _ _ _ => by
    refine ⟨by unfold H4MemLayout.cosetBuf H4MemLayout.t2; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t3; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.t4; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t5; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.t2; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t3; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.t4; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t5; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.raL0; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t6; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.arg0; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.arg1; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.arg2; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.xCur; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.constInv2; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.twid2x; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.raL0; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t6; omega,
      by unfold H4MemLayout.cosetBuf H4MemLayout.raL0; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.t6; omega⟩
  let keepC : Nat → Prop := fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
    a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
    a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i1 ∧
    a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)
  -- Stage 0 (`i1 = 0`, `4` butterflies, `twid2x[0..3]`):
  obtain ⟨f0h, s0h, hf0h, hstep0h, hst0h, hy0h, ha0_0h, ha1_0h, ht6_0h, hk0h, hr0h⟩ :=
    hstageHd (stIdx := 0) (i2v := 4) (by decide) hst32 hi1_32 hi2_32 (hαM 0 (by decide)) hr32
  obtain ⟨hne00, f0a, s0a, hf0a, hstep0a, hst0a, hy0a, ht6_0a, ha0_0a, ha1_0a, ha2_0a, hd0a, hk0a, hr0a⟩ :=
    phase3f_fcStep_exact (rem := 4) (src := H4MemLayout.cosetBuf) (dst := H4MemLayout.cosetBuf) (twIdx := 0)
      (x := x0) (tw := powBase (Goldilocks.twoAdicGenerator 3) 0) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 0 0 0 (by decide) (by decide) (by decide)) hst0h
      (by rw [hk0h _ ⟨by decide, by decide, by decide⟩, hinv2_32]) ht6_0h ha0_0h ha1_0h
      (by rw [hk0h _ ⟨by decide, by decide, by decide⟩, ha2_32]; rfl)
      (by rw [hk0h _ ⟨by decide, by decide, by decide⟩, hx32]) hy0h
      (by rw [hk0h _ ⟨by unfold H4MemLayout.twid2x H4MemLayout.arg0; omega, by unfold H4MemLayout.twid2x H4MemLayout.arg1; omega,
        by unfold H4MemLayout.twid2x H4MemLayout.t6; omega⟩, htwM 0 (by decide), htw3.1])
      (by exact (hk0h _ ⟨by decide, by decide, by decide⟩).trans (hcos32 0 (by decide)))
      (by exact (hk0h _ ⟨by decide, by decide, by decide⟩).trans (hcos32 1 (by decide))) hr0h
  obtain ⟨hne01, f0b, s0b, hf0b, hstep0b, hst0b, hy0b, ht6_0b, ha0_0b, ha1_0b, ha2_0b, hd0b, hk0b, hr0b⟩ :=
    phase3f_fcStep_exact (rem := 3) (src := H4MemLayout.cosetBuf + 2) (dst := H4MemLayout.cosetBuf + 1) (twIdx := 1)
      (x := x0) (tw := powBase (Goldilocks.twoAdicGenerator 3) 2) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 2 1 1 (by decide) (by decide) (by decide)) hst0a
      (by rw [hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hinv2_32]) ht6_0a ha0_0a ha1_0a ha2_0a
      (by rw [hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hx32]) hy0a
      (by rw [hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, htwM 1 (by decide), htw3.2.1])
      (by exact ((hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk0h _ ⟨by decide, by decide, by decide⟩)).trans (hcos32 2 (by decide)))
      (by exact ((hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk0h _ ⟨by decide, by decide, by decide⟩)).trans (hcos32 3 (by decide))) hr0a
  obtain ⟨hne02, f0c, s0c, hf0c, hstep0c, hst0c, hy0c, ht6_0c, ha0_0c, ha1_0c, ha2_0c, hd0c, hk0c, hr0c⟩ :=
    phase3f_fcStep_exact (rem := 2) (src := H4MemLayout.cosetBuf + 4) (dst := H4MemLayout.cosetBuf + 2) (twIdx := 2)
      (x := x0) (tw := powBase (Goldilocks.twoAdicGenerator 3) 1) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 4 2 2 (by decide) (by decide) (by decide)) hst0b
      (by rw [hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hinv2_32]) ht6_0b ha0_0b ha1_0b ha2_0b
      (by rw [hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hx32]) hy0b
      (by rw [hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, htwM 2 (by decide), htw3.2.2.1])
      (by exact (((hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)).trans
        (hk0h _ ⟨by decide, by decide, by decide⟩)).trans (hcos32 4 (by decide)))
      (by exact (((hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)).trans
        (hk0h _ ⟨by decide, by decide, by decide⟩)).trans (hcos32 5 (by decide))) hr0b
  obtain ⟨hne03, f0d, s0d, hf0d, hstep0d, hst0d, _, ht6_0d, _, _, ha2_0d, hd0d, hk0d, hr0d⟩ :=
    phase3f_fcStep_exact (rem := 1) (src := H4MemLayout.cosetBuf + 6) (dst := H4MemLayout.cosetBuf + 3) (twIdx := 3)
      (x := x0) (tw := powBase (Goldilocks.twoAdicGenerator 3) 3) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 6 3 3 (by decide) (by decide) (by decide)) hst0c
      (by rw [hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hinv2_32]) ht6_0c ha0_0c ha1_0c ha2_0c
      (by rw [hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hx32]) hy0c
      (by rw [hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, htwM 3 (by decide), htw3.2.2.2.1])
      (by exact ((((hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)).trans
        (hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)).trans
        (hk0h _ ⟨by decide, by decide, by decide⟩)).trans (hcos32 6 (by decide)))
      (by exact ((((hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)).trans
        (hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)).trans
        (hk0h _ ⟨by decide, by decide, by decide⟩)).trans (hcos32 7 (by decide))) hr0c
  have hkeep0d : MemKept s32.mem s0d.mem keepC := fun a ha => by
    have hnc : ∀ j < 8, a ≠ H4MemLayout.cosetBuf + j := fun j hj heq => ha.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩
    rw [hk0d a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc 3 (by decide)⟩,
      hk0c a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc 2 (by decide)⟩,
      hk0b a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc 1 (by decide)⟩,
      hk0a a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc 0 (by decide)⟩,
      hk0h a ⟨ha.2.1, ha.2.2.1, ha.2.2.2.2.2.2.2.2.1⟩]
  obtain ⟨f0t, s0t, hf0t, hstep0t, hst0t, hx0t, hi1_0t, hi2_0t, hk0t, hr0t⟩ :=
    hstageTl (stIdx := 0) (i2v := 4) (xC := x0) (by decide) hst0d ht6_0d
      (by rw [hk0d _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hx32])
      (by rw [hk0d _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hi1_32])
      (by rw [hk0d _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk0h _ ⟨by decide, by decide, by decide⟩, hi2_32]) hr0d
  have hkeep0t : MemKept s32.mem s0t.mem keepC := fun a ha => by
    rw [hk0t a ⟨ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1⟩, hkeep0d a ha]
  have ha2_0t : (s0t.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + 4) := by
    rw [hk0t _ ⟨by decide, by decide, by decide⟩, ha2_0d]
  have hs1_0 := (hk0t _ ⟨by decide, by decide, by decide⟩).trans
    ((hk0d _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
    ((hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
    ((hk0b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hd0a)))
  have hs1_1 := (hk0t _ ⟨by decide, by decide, by decide⟩).trans
    ((hk0d _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
    ((hk0c _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hd0b))
  have hs1_2 := (hk0t _ ⟨by decide, by decide, by decide⟩).trans
    ((hk0d _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hd0c)
  have hs1_3 := (hk0t _ ⟨by decide, by decide, by decide⟩).trans hd0d
  -- Stage 1 (`i1 = 1`, `2` butterflies, `twid2x[4..5]`):
  obtain ⟨f1h, s1h, hf1h, hstep1h, hst1h, hy1h, ha0_1h, ha1_1h, ht6_1h, hk1h, hr1h⟩ :=
    hstageHd (stIdx := 1) (i2v := 2) (by decide) hst0t hi1_0t hi2_0t
      (by rw [hkeep0t _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by unfold H4MemLayout.roundAlphas H4MemLayout.cosetBuf; omega⟩, hαM 1 (by decide)]) hr0t
  obtain ⟨_, f1a, s1a, hf1a, hstep1a, hst1a, hy1a, ht6_1a, ha0_1a, ha1_1a, ha2_1a, hd1a, hk1a, hr1a⟩ :=
    phase3f_fcStep_exact (rem := 2) (src := H4MemLayout.cosetBuf) (dst := H4MemLayout.cosetBuf) (twIdx := 4)
      (x := x0.mul x0) (tw := powBase (Goldilocks.twoAdicGenerator 2) 0) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 0 0 4 (by decide) (by decide) (by decide)) hst1h
      (by rw [hk1h _ ⟨by decide, by decide, by decide⟩, hkeep0t _ ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.constInv2 H4MemLayout.cosetBuf; omega⟩, hinv2_32])
      ht6_1h ha0_1h ha1_1h (by rw [hk1h _ ⟨by decide, by decide, by decide⟩, ha2_0t])
      (by rw [hk1h _ ⟨by decide, by decide, by decide⟩, hx0t]) hy1h
      (by rw [hk1h _ ⟨by decide, by decide, by decide⟩, hkeep0t _ ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.twid2x H4MemLayout.cosetBuf; omega⟩, htwM 4 (by decide), htw3.2.2.2.2.1])
      (by exact (hk1h _ ⟨by decide, by decide, by decide⟩).trans hs1_0)
      (by exact (hk1h _ ⟨by decide, by decide, by decide⟩).trans hs1_1) hr1h
  obtain ⟨_, f1b, s1b, hf1b, hstep1b, hst1b, _, ht6_1b, _, _, ha2_1b, hd1b, hk1b, hr1b⟩ :=
    phase3f_fcStep_exact (rem := 1) (src := H4MemLayout.cosetBuf + 2) (dst := H4MemLayout.cosetBuf + 1) (twIdx := 5)
      (x := x0.mul x0) (tw := powBase (Goldilocks.twoAdicGenerator 2) 1) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 2 1 5 (by decide) (by decide) (by decide)) hst1a
      (by rw [hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1h _ ⟨by decide, by decide, by decide⟩, hkeep0t _ ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.constInv2 H4MemLayout.cosetBuf; omega⟩, hinv2_32])
      ht6_1a ha0_1a ha1_1a ha2_1a
      (by rw [hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1h _ ⟨by decide, by decide, by decide⟩, hx0t]) hy1a
      (by rw [hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1h _ ⟨by decide, by decide, by decide⟩, hkeep0t _ ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.twid2x H4MemLayout.cosetBuf; omega⟩, htwM 5 (by decide), htw3.2.2.2.2.2.1])
      (by exact ((hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk1h _ ⟨by decide, by decide, by decide⟩)).trans hs1_2)
      (by exact ((hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans
        (hk1h _ ⟨by decide, by decide, by decide⟩)).trans hs1_3) hr1a
  obtain ⟨f1t, s1t, hf1t, hstep1t, hst1t, hx1t, hi1_1t, hi2_1t, hk1t, hr1t⟩ :=
    hstageTl (stIdx := 1) (i2v := 2) (xC := x0.mul x0) (by decide) hst1b ht6_1b
      (by rw [hk1b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1h _ ⟨by decide, by decide, by decide⟩, hx0t])
      (by rw [hk1b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1h _ ⟨by decide, by decide, by decide⟩, hi1_0t])
      (by rw [hk1b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk1h _ ⟨by decide, by decide, by decide⟩, hi2_0t]) hr1b
  have hkeep1t : MemKept s32.mem s1t.mem keepC := fun a ha => by
    have hnc : ∀ j < 8, a ≠ H4MemLayout.cosetBuf + j := fun j hj heq => ha.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩
    rw [hk1t a ⟨ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1⟩,
      hk1b a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc 1 (by decide)⟩,
      hk1a a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc 0 (by decide)⟩,
      hk1h a ⟨ha.2.1, ha.2.2.1, ha.2.2.2.2.2.2.2.2.1⟩, hkeep0t a ha]
  have ha2_1t : (s1t.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + 6) := by
    rw [hk1t _ ⟨by decide, by decide, by decide⟩, ha2_1b]
  have hs2_0 := (hk1t _ ⟨by decide, by decide, by decide⟩).trans
    ((hk1b _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hd1a)
  have hs2_1 := (hk1t _ ⟨by decide, by decide, by decide⟩).trans hd1b
  -- Stage 2 (`i1 = 2`, `1` butterfly, `twid2x[6] = 2 * 1`), then exit `i1 = 3 → b+64`:
  obtain ⟨f2h, s2h, hf2h, hstep2h, hst2h, hy2h, ha0_2h, ha1_2h, ht6_2h, hk2h, hr2h⟩ :=
    hstageHd (stIdx := 2) (i2v := 1) (by decide) hst1t hi1_1t hi2_1t
      (by rw [hkeep1t _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by unfold H4MemLayout.roundAlphas H4MemLayout.cosetBuf; omega⟩, hαM 2 (by decide)]) hr1t
  obtain ⟨_, f2a, s2a, hf2a, hstep2a, hst2a, _, ht6_2a, _, _, _, hd2a, hk2a, hr2a⟩ :=
    phase3f_fcStep_exact (rem := 1) (src := H4MemLayout.cosetBuf) (dst := H4MemLayout.cosetBuf) (twIdx := 6)
      (x := (x0.mul x0).mul (x0.mul x0)) (tw := Goldilocks.one) hs h3f hpcs (by decide) (by decide)
      (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide) (by unfold H4MemLayout.cosetBuf Goldilocks.order; decide)
      (by decide) (hcosDisj 0 0 6 (by decide) (by decide) (by decide)) hst2h
      (by rw [hk2h _ ⟨by decide, by decide, by decide⟩, hkeep1t _ ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.constInv2 H4MemLayout.cosetBuf; omega⟩, hinv2_32])
      ht6_2h ha0_2h ha1_2h (by rw [hk2h _ ⟨by decide, by decide, by decide⟩, ha2_1t])
      (by rw [hk2h _ ⟨by decide, by decide, by decide⟩, hx1t]) hy2h
      (by rw [hk2h _ ⟨by decide, by decide, by decide⟩, hkeep1t _ ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.twid2x H4MemLayout.cosetBuf; omega⟩, htwM 6 (by decide), htw3.2.2.2.2.2.2])
      (by exact (hk2h _ ⟨by decide, by decide, by decide⟩).trans hs2_0)
      (by exact (hk2h _ ⟨by decide, by decide, by decide⟩).trans hs2_1) hr2h
  obtain ⟨f2t, s2t, hf2t, hstep2t, hst2t, hx2t, hi1_2t, _, hk2t, hr2t⟩ :=
    hstageTl (stIdx := 2) (i2v := 1) (xC := (x0.mul x0).mul (x0.mul x0)) (by decide) hst2a ht6_2a
      (by rw [hk2a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk2h _ ⟨by decide, by decide, by decide⟩, hx1t])
      (by rw [hk2a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk2h _ ⟨by decide, by decide, by decide⟩, hi1_1t])
      (by rw [hk2a _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hk2h _ ⟨by decide, by decide, by decide⟩, hi2_1t]) hr2a
  obtain ⟨_, fx1, hfx1, hrx1⟩ := elim_loadA0_abs (by rw [hst2t]; ps_at h3f.hFcHead, 0) (gl_lt_order_of_le_65536 (by decide)) hr2t
  obtain ⟨fx2, hfx2, hrx2⟩ := elim_brEq_taken (by ps_at h3f.hFcHead, 1) (by omega) (by dsimp only; exact hi1_2t) hrx1
  obtain ⟨sD, hsD, hrx2⟩ : ∃ sD, sD = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fx2 sD = some true := ⟨_, rfl, hrx2⟩
  have hkeepD : MemKept s32.mem sD.mem keepC := fun a ha => by
    have hnc0 : a ≠ H4MemLayout.cosetBuf := fun heq => ha.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩
    rw [hsD]; dsimp only
    rw [hk2t a ⟨ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1⟩,
      hk2a a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, hnc0⟩,
      hk2h a ⟨ha.2.1, ha.2.2.1, ha.2.2.2.2.2.2.2.2.1⟩, hkeep1t a ha]
  have hfoldEq : foldCosetLeaf cosetVals x0 roundAlphas =
      some (sD.mem H4MemLayout.cosetBuf, ((x0.mul x0).mul (x0.mul x0)).mul ((x0.mul x0).mul (x0.mul x0))) := by
    have hraEq : roundAlphas = #[roundAlphas[0]'(by omega), roundAlphas[1]'(by omega), roundAlphas[2]'(by omega)] := by
      apply Array.ext
      · simp [hrASz]
      · intro k hk _; have hkeq : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hkeq with rfl | rfl | rfl <;> rfl
    rw [hraEq]
    have hf3 := foldCosetLeaf_k3_eq cosetVals x0 (roundAlphas[0]'(by omega)) (roundAlphas[1]'(by omega))
      (roundAlphas[2]'(by omega)) hcosSz hne00 hne01 hne02 hne03
    rw [hsD]; dsimp only; rw [hk2t _ ⟨by decide, by decide, by decide⟩, hd2a, gl_mul_one]
    have hget : ∀ j (hj : j < 8), cosetVals[j]! = cosetVals[j]'(by omega) := fun j hj => getElem!_pos cosetVals j (by omega)
    simpa [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)] using hf3
  exact ⟨fx2, sD,
    by clear * - hf0h hf0a hf0b hf0c hf0d hf0t hf1h hf1a hf1b hf1t hf2h hf2a hf2t hfx1 hfx2; omega,
    by rw [hsD]; clear * - hstep0h hstep0a hstep0b hstep0c hstep0d hstep0t hstep1h hstep1a hstep1b hstep1t hstep2h hstep2a hstep2t; dsimp only at *; omega,
    by rw [hsD], hfoldEq, by rw [hsD]; exact hx2t, hkeepD, hrx2⟩

/-- Frame-only 3-stage butterfly fold helper (`pcs.phase3f + 37 → pcs.phase3f + 64`). -/
private theorem phase3f_frame3Stage {sp : ScheduleParams} {pcs : SubPc} {f32 : Nat} {s32 : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst32 : s32.st = pcs.phase3f + 37)
    (hi1_32 : (s32.mem H4MemLayout.i1).c0 = Goldilocks.ofNat 0)
    (hi2_32 : (s32.mem H4MemLayout.i2).c0 = Goldilocks.ofNat 4)
    (ha2_32 : (s32.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat H4MemLayout.twid2x)
    (hr32 : runWhirVerFsmFuel table pubIo memSize tape f32 s32 = some true) :
    ∃ fD sD, fD < f32 ∧ s32.step < sD.step ∧ sD.st = pcs.phase3f + 64 ∧
      MemKept s32.mem sD.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape fD sD = some true := by
  have hbLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hstageF : ∀ {stIdx i2v tw0 fS : Nat} {sS : FsmState},
      stIdx < 3 → i2v ≤ 4 → tw0 + i2v ≤ 15 → sS.st = pcs.phase3f + 37 →
      (sS.mem H4MemLayout.i1).c0 = Goldilocks.ofNat stIdx →
      (sS.mem H4MemLayout.i2).c0 = Goldilocks.ofNat i2v →
      (sS.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + tw0) →
      runWhirVerFsmFuel table pubIo memSize tape fS sS = some true →
      ∃ fN sN, fN < fS ∧ sS.step < sN.step ∧ sN.st = pcs.phase3f + 37 ∧
        (sN.mem H4MemLayout.i1).c0 = Goldilocks.ofNat (stIdx + 1) ∧
        (sN.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (i2v / 2) ∧
        (sN.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat (H4MemLayout.twid2x + (tw0 + i2v)) ∧
        MemKept sS.mem sN.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
          a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
          a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i1 ∧
          a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fN sN = some true := by
    intro stIdx i2v tw0 fS sS hstLt hi2Le htwLe hstS hi1S hi2S ha2S hrS
    have hi1N : (sS.mem H4MemLayout.i1).c0.toNat = stIdx := by
      rw [hi1S]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstS]; ps_at h3f.hFcHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrS
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3f.hFcHead, 1) (by omega)
      (by dsimp only; rw [hi1S]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadY_idx (by ps_at h3f.hFcHead, 2)
      (by dsimp only; rw [hi1N]; unfold H4MemLayout.roundAlphas Goldilocks.order; omega) hr2; dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3f.hFcHead, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at h3f.hFcHead, 4) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at h3f.hFcHead, 5) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at h3f.hFcHead, 6) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
    obtain ⟨f8, s8, hf8, hstep8, hst8, ha2_8, hk8, hr8⟩ :=
      phase3f_fcInner_frame (rem := i2v) (src := 0) (dst := 0) (twIdx := tw0) hs h3f hpcs hi2Le
        (by omega) (by omega) htwLe rfl rfl
        (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_ne (by decide), mw_ne (by decide), hi2S, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), ha2S]) hr7
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_abs (by rw [hst8]; ps_at h3f.hFcNxt1, 0) (gl_lt_order_of_le_65536 (by decide)) hr8
    obtain ⟨_, f10, hf10, hr10⟩ := elim_mulMem_abs (by ps_at h3f.hFcNxt1, 1) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
    obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_abs (by ps_at h3f.hFcNxt1, 2) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
    obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at h3f.hFcNxt1, 3) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
    obtain ⟨f13, hf13, hr13⟩ := elim_splitBit (by ps_at h3f.hFcNxt1, 4) hr12; dsimp only at hr13
    have hi2_8 : (s8.mem H4MemLayout.i2).c0 = Goldilocks.ofNat i2v := by
      rw [hk8 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.i2 H4MemLayout.cosetBuf; omega⟩]
      dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hi2S]
    rw [mw_ne (by decide), hi2_8, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hr13
    obtain ⟨f14, hf14, hr14⟩ := elim_copyReg (by ps_at h3f.hFcNxtC, 0) (by ps_at h3f.hFcNxtC, 1) (Or.inr (Or.inr rfl)) hr13
    simp only [fsmRegSel, regA1] at hr14
    obtain ⟨_, f15, hf15, hr15⟩ := elim_storeA0_abs (by ps_at h3f.hFcNxt2, 0) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
    obtain ⟨_, f16, hf16, hr16⟩ := elim_incMem (by ps_at h3f.hFcNxt3, 0) (by ps_at h3f.hFcNxt3, 1)
      (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
    obtain ⟨sN, hsN, hr16⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f16 sN = some true := ⟨_, rfl, hr16⟩
    exact ⟨f16, sN, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16; omega,
      by rw [hsN]; dsimp only at hstep8 ⊢; omega, by rw [hsN],
      by rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
         rw [mw_ne (by decide), mw_ne (by decide), hk8 _ ⟨by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide, by unfold H4MemLayout.i1 H4MemLayout.cosetBuf; omega⟩]
         dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hi1S,
           show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add],
      by rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
         rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero],
      by rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), ha2_8],
      (fun a ha => by
        rw [hsN]; dsimp only
        rw [mw_ne ha.2.2.2.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.2.2.2.2.1,
          mw_ne ha.2.2.2.2.2.2.2.2.2.2.2.1,
          hk8 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2⟩]
        dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1]), hr16⟩
  obtain ⟨fS1, sS1, hfS1, hstepS1, hstS1, hi1S1, hi2S1, ha2S1, hkS1, hrS1⟩ :=
    hstageF (stIdx := 0) (i2v := 4) (tw0 := 0) (by decide) (by decide) (by decide) hst32 hi1_32 hi2_32 ha2_32 hr32
  obtain ⟨fS2, sS2, hfS2, hstepS2, hstS2, hi1S2, hi2S2, ha2S2, hkS2, hrS2⟩ :=
    hstageF (stIdx := 1) (i2v := 2) (tw0 := 4) (by decide) (by decide) (by decide) hstS1 hi1S1 hi2S1 ha2S1 hrS1
  obtain ⟨fS3, sS3, hfS3, hstepS3, hstS3, hi1S3, _, _, hkS3, hrS3⟩ :=
    hstageF (stIdx := 2) (i2v := 1) (tw0 := 6) (by decide) (by decide) (by decide) hstS2 hi1S2 hi2S2 ha2S2 hrS2
  obtain ⟨_, fx1, hfx1, hrx1⟩ := elim_loadA0_abs (by rw [hstS3]; ps_at h3f.hFcHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrS3
  obtain ⟨fx2, hfx2, hrx2⟩ := elim_brEq_taken (by ps_at h3f.hFcHead, 1) (by omega) (by dsimp only; exact hi1S3) hrx1
  obtain ⟨sD, hsD, hrx2⟩ : ∃ sD, sD = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fx2 sD = some true := ⟨_, rfl, hrx2⟩
  exact ⟨fx2, sD, by clear * - hfS1 hfS2 hfS3 hfx1 hfx2; omega,
    by rw [hsD]; clear * - hstepS1 hstepS2 hstepS3; dsimp only at *; omega, by rw [hsD],
    fun a ha => by rw [hsD]; dsimp only; rw [hkS3 a ha, hkS2 a ha, hkS1 a ha], hrx2⟩

/-- **Phase 3f Coset-Leaf Folding Spec (`pcs.phase3f → pcs.phase3d + 8`):**
packs `NODES[u] := ⟨1, hLeaf, 0, leafIdx, 0⟩`, computes `xCur := bitrevT0[b0] * ... * bitrevT3[b3]`,
runs 3-stage odd-char butterfly folding (`foldCosetLeaf_k3_eq`), stores `leafFv[u]` and `leafY[u]`,
increments `i0`, and returns to `whir_u_loop` (`pcs.phase3d + 8`)! -/
theorem phase3f_fold_spec {sp : ScheduleParams} {pcs : SubPc} {u hLeaf fuel : Nat}
    {leafIdx : Goldilocks} {cosetVals roundAlphas : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hk3 : sp.p.foldingFactor = 3)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (huLt : u < sp.L.maxQueries) (hu4096 : u < 4096)
    (_hhLeafLt : hLeaf < 2 ^ 60)
    (hcosSz : cosetVals.size = 8) (hrASz : roundAlphas.size = 3)
    (hst : s.st = pcs.phase3f)
    (hnext : B2NextHOk s)
    (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hbt : BitrevTablesMem s.mem sp.p.foldingFactor)
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat u)
    (ht0 : (s.mem H4MemLayout.t0).c0 = leafIdx)
    (ht6 : (s.mem H4MemLayout.t6).c0 = Goldilocks.ofNat hLeaf)
    (hcos : MemHasExt5Array s.mem H4MemLayout.cosetBuf cosetVals)
    (hrAlphas : MemHasExt5Array s.mem H4MemLayout.roundAlphas roundAlphas)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3d + 8 ∧
      s'.mem (sp.L.nodes + u) = ⟨Goldilocks.one, Goldilocks.ofNat hLeaf, Goldilocks.zero, leafIdx, Goldilocks.zero⟩ ∧
      (s'.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (u + 1) ∧
      B2NextHOk s' ∧ StartupConstsMem s'.mem sp.p sp.isBridged ∧ BitrevTablesMem s'.mem sp.p.foldingFactor ∧
      (∀ (ll : Nat), ll ≤ 29 → leafIdx.toNat < 2 ^ ll →
        ∃ (xLeaf leafYBase : Goldilocks) (leafFv : GoldilocksExt5),
          cosetLeafPoint (ll + 3) ll leafIdx.toNat = some xLeaf ∧
          foldCosetLeaf cosetVals xLeaf roundAlphas = some (leafFv, leafYBase) ∧
          s'.mem (sp.L.leafFv + u) = leafFv ∧
          s'.mem (sp.L.leafY + u) = GoldilocksExt5.embed leafYBase) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i0 ∧
        a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        a ≠ sp.L.nodes + u ∧ a ≠ sp.L.leafFv + u ∧ a ≠ sp.L.leafY + u) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have huNat : (s.mem H4MemLayout.i0).c0.toNat = u := by
    rw [hi0]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  have hnd3468 := nodes_ge_3468 sp.L
  have hfv1804 : 1804 ≤ sp.L.leafFv := by
    unfold H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs
      H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
      H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hly1804 : 1804 ≤ sp.L.leafY := by
    unfold H4MemLayout.leafY; omega
  have hfvNeNd : sp.L.leafFv + u ≠ sp.L.nodes + u := by
    unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega
  have hlyNeNd : sp.L.leafY + u ≠ sp.L.nodes + u := by
    unfold H4MemLayout.nodes H4MemLayout.leafY; omega
  have hlyNeFv : sp.L.leafY + u ≠ sp.L.leafFv + u := by
    unfold H4MemLayout.leafY; omega
  -- `b+0..18`: pack `NODES[u] := ⟨1, hLeaf, 0, leafIdx, 0⟩`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3f.hNode1, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movA1 (by ps_at h3f.hNode1, 1) hr1; dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at h3f.hNode1, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨f4, hf4, hr4⟩ := elim_movIdx (by ps_at h3f.hNode1, 3) hr3; dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by ps_at h3f.hNode1, 4) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
  obtain ⟨f6, hf6, hr6⟩ := elim_setA0 (by ps_at h3f.hNode1, 5) hr5; dsimp only at hr6
  obtain ⟨f7, hf7, hr7⟩ := elim_eRotate (by ps_at h3f.hNode1, 6) hr6; dsimp only at hr7
  obtain ⟨f8, hf8, hr8⟩ := elim_copyReg (by ps_at h3f.hNodeC1, 0) (by ps_at h3f.hNodeC1, 1) (Or.inr (Or.inr rfl)) hr7
  simp only [fsmRegSel, regA1] at hr8
  obtain ⟨f9, hf9, hr9⟩ := elim_eRotate (by ps_at h3f.hNode2, 0) hr8; dsimp only at hr9
  obtain ⟨f10, hf10, hr10⟩ := elim_setA0 (by ps_at h3f.hNode2, 1) hr9; dsimp only at hr10
  obtain ⟨f11, hf11, hr11⟩ := elim_eRotate (by ps_at h3f.hNode2, 2) hr10; dsimp only at hr11
  obtain ⟨f12, hf12, hr12⟩ := elim_copyReg (by ps_at h3f.hNodeC2, 0) (by ps_at h3f.hNodeC2, 1) (Or.inl rfl) hr11
  simp only [fsmRegSel, regIdx] at hr12
  obtain ⟨f13, hf13, hr13⟩ := elim_eRotate (by ps_at h3f.hNode3, 0) hr12; dsimp only at hr13
  obtain ⟨f14, hf14, hr14⟩ := elim_setA0 (by ps_at h3f.hNode3, 1) hr13; dsimp only at hr14
  obtain ⟨f15, hf15, hr15⟩ := elim_eRotate (by ps_at h3f.hNode3, 2) hr14; dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at h3f.hStNode, 0) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_storeE_idx (by ps_at h3f.hStNode, 1) (by dsimp only; rw [huNat]; omega) hr16; dsimp only at hr17
  have hnodeVal : (⟨Goldilocks.ofNat 1, (s.mem H4MemLayout.t6).c0, Goldilocks.ofNat 0,
      (s.mem H4MemLayout.t0).c0, Goldilocks.ofNat 0⟩ : GoldilocksExt5) =
      ⟨Goldilocks.one, Goldilocks.ofNat hLeaf, Goldilocks.zero, leafIdx, Goldilocks.zero⟩ := by
    rw [ht6, ht0]; rfl
  rw [huNat, hnodeVal] at hr17
  -- `b+19..36`: compute `xCur` from `bitrevT0..T3`, initialize `i1 := 0, i2 := 4, arg2 := twid2x`:
  set qN : Nat := leafIdx.toNat
  have hqLtOrd : qN < Goldilocks.order := Goldilocks.toNat_lt_order leafIdx
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadA0_abs (by ps_at h3f.hBit0, 0) (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
  obtain ⟨f19, hf19, hr19⟩ := elim_splitByte (by ps_at h3f.hBit0, 1) hr18; dsimp only at hr19
  rw [mw_ne (by unfold H4MemLayout.t0; omega), ht0] at hr19
  have hb0N : (Goldilocks.ofNat (qN % 256)).toNat = qN % 256 := gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  obtain ⟨_, f20, hf20, hr20⟩ := elim_loadE_idx (by ps_at h3f.hBit0, 2)
    (by dsimp only; rw [hb0N]; unfold H4MemLayout.bitrevT0 Goldilocks.order; omega) hr19; dsimp only at hr20
  obtain ⟨f21, hf21, hr21⟩ := elim_copyReg (by ps_at h3f.hBitC1, 0) (by ps_at h3f.hBitC1, 1) (Or.inr (Or.inr rfl)) hr20
  simp only [fsmRegSel, regA1] at hr21
  obtain ⟨f22, hf22, hr22⟩ := elim_splitByte (by ps_at h3f.hBit1, 0) hr21; dsimp only at hr22
  have hq1N : (Goldilocks.ofNat (qN / 256)).toNat = qN / 256 := gl_toNat_ofNat_lt (by omega)
  rw [hq1N] at hr22
  have hb1N : (Goldilocks.ofNat ((qN / 256) % 256)).toNat = (qN / 256) % 256 := gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  obtain ⟨_, f23, hf23, hr23⟩ := elim_mulMem_idx (by ps_at h3f.hBit1, 1)
    (by dsimp only; rw [hb1N]; unfold H4MemLayout.bitrevT1 Goldilocks.order; omega) hr22; dsimp only at hr23
  obtain ⟨f24, hf24, hr24⟩ := elim_copyReg (by ps_at h3f.hBitC2, 0) (by ps_at h3f.hBitC2, 1) (Or.inr (Or.inr rfl)) hr23
  simp only [fsmRegSel, regA1] at hr24
  obtain ⟨f25, hf25, hr25⟩ := elim_splitByte (by ps_at h3f.hBit2, 0) hr24; dsimp only at hr25
  have hq2N : (Goldilocks.ofNat (qN / 256 / 256)).toNat = qN / 65536 := by
    rw [gl_toNat_ofNat_lt (by omega), Nat.div_div_eq_div_mul]
  rw [hq2N] at hr25
  have hb2N : (Goldilocks.ofNat ((qN / 65536) % 256)).toNat = (qN / 65536) % 256 := gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  obtain ⟨_, f26, hf26, hr26⟩ := elim_mulMem_idx (by ps_at h3f.hBit2, 1)
    (by dsimp only; rw [hb2N]; unfold H4MemLayout.bitrevT2 Goldilocks.order; omega) hr25; dsimp only at hr26
  obtain ⟨f27, hf27, hr27⟩ := elim_copyReg (by ps_at h3f.hBitC3, 0) (by ps_at h3f.hBitC3, 1) (Or.inr (Or.inr rfl)) hr26
  simp only [fsmRegSel, regA1] at hr27
  have hq3N : (Goldilocks.ofNat (qN / 65536 / 256)).toNat = qN / 16777216 := by
    rw [gl_toNat_ofNat_lt (by omega), Nat.div_div_eq_div_mul]
  obtain ⟨_, f28, hf28, hr28⟩ := elim_mulMem_idx (by ps_at h3f.hBit3, 0)
    (by dsimp only; rw [hq3N]; unfold Goldilocks.order at hqLtOrd ⊢; unfold H4MemLayout.bitrevT3; omega) hr27; dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeE_abs (by ps_at h3f.hBit3, 1) (gl_lt_order_of_le_65536 (by decide)) hr28; dsimp only at hr29
  obtain ⟨_, f30, hf30, hr30⟩ := elim_storeImm_abs (by ps_at h3f.hBit3, 2) (gl_lt_order_of_le_65536 (by decide)) hr29; dsimp only at hr30
  obtain ⟨_, f31, hf31, hr31⟩ := elim_storeImm_abs (by ps_at h3f.hBit3, 3) (gl_lt_order_of_le_65536 (by decide)) hr30; dsimp only at hr31
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeImm_abs (by ps_at h3f.hBit3, 4) (gl_lt_order_of_le_65536 (by decide)) hr31; dsimp only at hr32
  obtain ⟨s32, hs32, hr32⟩ : ∃ s32, s32 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f32 s32 = some true := ⟨_, rfl, hr32⟩
  have hkeep32 : MemKept s.mem s32.mem (fun a => a ≠ sp.L.nodes + u ∧ a ≠ H4MemLayout.xCur ∧
      a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.arg2) := fun a ha => by
    rw [hs32]; dsimp only
    rw [mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1, mw_ne ha.1]
  -- Helper: finish `b+64..70` (`leafFv[u] := cosetBuf[0]; leafY[u] := xCur; i0 += 1; jmp uLoop`):
  have hfinish : ∀ {fD : Nat} {sD : FsmState},
      sD.st = pcs.phase3f + 64 →
      (sD.mem H4MemLayout.i0).c0 = Goldilocks.ofNat u →
      MemKept s32.mem sD.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) →
      s32.step < sD.step →
      runWhirVerFsmFuel table pubIo memSize tape fD sD = some true →
      ∃ fF sF, fF < fD ∧ sD.step < sF.step ∧ sF.st = pcs.phase3d + 8 ∧
        sF.mem (sp.L.nodes + u) = ⟨Goldilocks.one, Goldilocks.ofNat hLeaf, Goldilocks.zero, leafIdx, Goldilocks.zero⟩ ∧
        sF.mem (sp.L.leafFv + u) = sD.mem H4MemLayout.cosetBuf ∧
        sF.mem (sp.L.leafY + u) = sD.mem H4MemLayout.xCur ∧
        (sF.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (u + 1) ∧
        B2NextHOk sF ∧ StartupConstsMem sF.mem sp.p sp.isBridged ∧ BitrevTablesMem sF.mem sp.p.foldingFactor ∧
        MemKept s.mem sF.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
          a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
          a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i0 ∧
          a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
          ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
          a ≠ sp.L.nodes + u ∧ a ≠ sp.L.leafFv + u ∧ a ≠ sp.L.leafY + u) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro fD sD hstD hi0D hkD hstepD hrD
    have huD : (sD.mem H4MemLayout.i0).c0.toNat = u := by
      rw [hi0D]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
    obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hstD]; ps_at h3f.hStFv, 0) (gl_lt_order_of_le_65536 (by decide)) hrD
    obtain ⟨_, fb, hfb, hrb⟩ := elim_loadE_abs (by ps_at h3f.hStFv, 1) (gl_lt_order_of_le_65536 (by decide)) hra; dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_storeE_idx (by ps_at h3f.hStFv, 2)
      (by dsimp only; rw [huD]; unfold H4MemLayout.nodes H4MemLayout.leafY at hndLt; omega) hrb; dsimp only at hrc
    obtain ⟨_, fd, hfd, hrd⟩ := elim_loadA0_abs (by ps_at h3f.hStY, 0) (gl_lt_order_of_le_65536 (by decide)) hrc; dsimp only at hrd
    obtain ⟨_, fe, hfe, hre⟩ := elim_loadE_abs (by ps_at h3f.hStY, 1) (gl_lt_order_of_le_65536 (by decide)) hrd; dsimp only at hre
    obtain ⟨_, ff, hff, hrf⟩ := elim_storeE_idx (by ps_at h3f.hStY, 2)
      (by dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega), huD]; unfold H4MemLayout.nodes at hndLt; omega) hre; dsimp only at hrf
    obtain ⟨_, fg, hfg, hrg⟩ := elim_storeA0_abs (by ps_at h3f.hUInc, 0) (gl_lt_order_of_le_65536 (by decide)) hrf; dsimp only at hrg
    obtain ⟨sF, hsF, hrg⟩ : ∃ sF, sF = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fg sF = some true := ⟨_, rfl, hrg⟩
    have hkeptF : MemKept s.mem sF.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.i0 ∧
        a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        a ≠ sp.L.nodes + u ∧ a ≠ sp.L.leafFv + u ∧ a ≠ sp.L.leafY + u) := fun a ha => by
      rw [hsF]; dsimp only
      rw [mw_ne ha.2.2.2.2.2.2.2.2.2.1, mw_ne (by rw [mw_ne (by unfold H4MemLayout.i0; omega), huD]; exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
        mw_ne (by rw [huD]; exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hkD a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        hkeep32 a ⟨ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.1⟩]
    refine ⟨fg, sF, by clear * - hfa hfb hfc hfd hfe hff hfg; omega, by rw [hsF]; dsimp only; omega, by rw [hsF],
      by rw [hsF]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega),
          mw_ne (by rw [mw_ne (by unfold H4MemLayout.i0; omega), huD]; exact Ne.symm hlyNeNd),
          mw_ne (by rw [huD]; exact Ne.symm hfvNeNd),
          hkD _ ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.arg0; omega, by unfold H4MemLayout.arg1; omega,
            by unfold H4MemLayout.arg2; omega, by unfold H4MemLayout.t2; omega, by unfold H4MemLayout.t3; omega,
            by unfold H4MemLayout.t4; omega, by unfold H4MemLayout.t5; omega, by unfold H4MemLayout.t6; omega,
            by unfold H4MemLayout.i1; omega, by unfold H4MemLayout.i2; omega, by unfold H4MemLayout.xCur; omega,
            by unfold H4MemLayout.cosetBuf; omega⟩, hs32]; dsimp only
         rw [mw_ne (by unfold H4MemLayout.arg2; omega), mw_ne (by unfold H4MemLayout.i2; omega),
           mw_ne (by unfold H4MemLayout.i1; omega), mw_ne (by unfold H4MemLayout.xCur; omega), mw_eq],
      by rw [hsF]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega),
          mw_ne (by rw [mw_ne (by unfold H4MemLayout.i0; omega), huD]; exact Ne.symm hlyNeFv), huD, mw_eq],
      by rw [hsF]; dsimp only
         rw [mw_ne (show sp.L.leafY + u ≠ H4MemLayout.i0 by unfold H4MemLayout.i0; omega),
           huD, mw_ne (show H4MemLayout.i0 ≠ sp.L.leafFv + u by unfold H4MemLayout.i0; omega),
           huD, mw_eq, mw_ne (show H4MemLayout.xCur ≠ sp.L.leafFv + u by unfold H4MemLayout.xCur; omega)],
      by rw [hsF]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
         rw [mw_ne (by unfold H4MemLayout.i0; omega), hi0D, gl_ofNat_add],
      b2NextHOk_preserved hnext (by rw [hsF]; rw [hs32] at hstepD; dsimp only at hstepD ⊢; omega)
        (hkeptF _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.cosetBuf; omega,
          by unfold H4MemLayout.b2NextH; omega, by unfold H4MemLayout.b2NextH; omega, by unfold H4MemLayout.b2NextH; omega⟩),
      startupConstsMem_preserved hsc (fun a ha => hkeptF a ⟨by omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.t2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t3 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.t4 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t5 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.t6 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.i1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.i2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.xCur at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.cosetBuf at *; omega, by unfold H4MemLayout.raL0 at *; omega,
        by unfold H4MemLayout.raL0 at *; omega, by unfold H4MemLayout.raL0 at *; omega⟩),
      bitrevTablesMem_preserved hbt (fun a ha => hkeptF a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.t2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t3 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.t4 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t5 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.t6 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.i1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.i2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.xCur at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.cosetBuf at *; omega, by unfold H4MemLayout.bitrevT3 at *; omega,
        by unfold H4MemLayout.bitrevT3 at *; omega, by unfold H4MemLayout.bitrevT3 at *; omega⟩),
      hkeptF, hrg⟩
  -- Split on `qN < 2 ^ 29`:
  by_cases h29 : qN < 2 ^ 29
  · -- Exact `k = 3` 3-stage butterfly fold!
    set om := fun b => powBase (Goldilocks.twoAdicGenerator 32) (2 ^ (28 - b))
    set x0 : Goldilocks :=
      (((Goldilocks.generator.mul (prodBits om 8 (qN % 256))).mul
        (prodBits (fun b => om (8 + b)) 8 ((qN / 256) % 256))).mul
        (prodBits (fun b => om (16 + b)) 8 ((qN / 65536) % 256))).mul
        (prodBits (fun b => om (24 + b)) 5 (qN / 16777216))
    have hx32 : s32.mem H4MemLayout.xCur = GoldilocksExt5.embed x0 := by
      rw [hs32]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq,
        hb0N, hb1N, hb2N, hq3N,
        mw_ne (by unfold H4MemLayout.bitrevT0; omega), mw_ne (by unfold H4MemLayout.bitrevT1; omega),
        mw_ne (by unfold H4MemLayout.bitrevT2; omega), mw_ne (by unfold H4MemLayout.bitrevT3; omega)]
      have hbt3 : BitrevTablesMem s.mem 3 := hk3 ▸ hbt
      rw [hbt3.1 _ (Nat.mod_lt _ (by decide)), hbt3.2.1 _ (Nat.mod_lt _ (by decide)),
        hbt3.2.2.1 _ (Nat.mod_lt _ (by decide)), hbt3.2.2.2 _ (by omega),
        ext5_embed_mul, ext5_embed_mul, ext5_embed_mul]
    have htw3 := twid2xEntry_3_vals
    have htwM : ∀ idx < 7, s32.mem (H4MemLayout.twid2x + idx) = GoldilocksExt5.embed (twid2xEntry 3 idx) := fun idx hidx => by
      rw [hkeep32 _ ⟨by unfold H4MemLayout.twid2x; omega, by unfold H4MemLayout.twid2x H4MemLayout.xCur; omega,
        by unfold H4MemLayout.twid2x H4MemLayout.i1; omega, by unfold H4MemLayout.twid2x H4MemLayout.i2; omega,
        by unfold H4MemLayout.twid2x H4MemLayout.arg2; omega⟩, ← hk3]
      exact startupConstsMem_twid2x hsc (by omega)
    have hinv2_32 : s32.mem H4MemLayout.constInv2 = invTwoExt5 := by
      rw [hkeep32 _ ⟨by unfold H4MemLayout.constInv2; omega, by decide, by decide, by decide, by decide⟩]
      exact startupConstsMem_constInv2 hsc
    have hαM : ∀ idx (hidx : idx < 3), s32.mem (H4MemLayout.roundAlphas + idx) = roundAlphas[idx]'(by omega) := fun idx hidx => by
      rw [hkeep32 _ ⟨by unfold H4MemLayout.roundAlphas; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.xCur; omega,
        by unfold H4MemLayout.roundAlphas H4MemLayout.i1; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.i2; omega,
        by unfold H4MemLayout.roundAlphas H4MemLayout.arg2; omega⟩]
      exact hrAlphas idx (by omega)
    have hcos32 : ∀ j (hj : j < 8), s32.mem (H4MemLayout.cosetBuf + j) = cosetVals[j]'(by omega) := fun j hj => by
      rw [hkeep32 _ ⟨by unfold H4MemLayout.cosetBuf; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.xCur; omega,
        by unfold H4MemLayout.cosetBuf H4MemLayout.i1; omega, by unfold H4MemLayout.cosetBuf H4MemLayout.i2; omega,
        by unfold H4MemLayout.cosetBuf H4MemLayout.arg2; omega⟩]
      exact hcos j (by omega)
    obtain ⟨fD, sD, hfD, hstepD, hstD, hfoldEq, hxD, hkeepD, hrD⟩ :=
      phase3f_exact3Stage hs h3f hpcs hcosSz hrASz (by rw [hs32]) hx32
        (by rw [hs32]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by rw [hs32]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
        (by rw [hs32]; dsimp only; rw [mw_eq]; rfl)
        htwM hinv2_32 hαM hcos32 hr32
    obtain ⟨fF, sF, hfF, hstepF, hstF, hndF, hfvF, hlyF, hi0F, hnextF, hscF, hbtF, hkeptF, hrF⟩ :=
      hfinish hstD
        (by rw [hkeepD _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by unfold H4MemLayout.i0 H4MemLayout.cosetBuf; omega⟩,
          hkeep32 _ ⟨by unfold H4MemLayout.i0; omega, by decide, by decide, by decide, by decide⟩, hi0])
        hkeepD hstepD hrD
    refine ⟨fF, sF,
      by have h1 : f32 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32; omega
         clear * - h1 hfD hfF; omega,
      by rw [hs32] at hstepD; clear * - hstepD hstepF; dsimp only at *; omega,
      hstF, hndF, hi0F, hnextF, hscF, hbtF, fun ll hll hqll => ?_, hkeptF, hrF⟩
    exact ⟨x0, ((x0.mul x0).mul (x0.mul x0)).mul ((x0.mul x0).mul (x0.mul x0)), sD.mem H4MemLayout.cosetBuf,
      bitrevTables_mul_eq_cosetLeafPoint hll hqll, hfoldEq, hfvF, by rw [hlyF]; exact hxD⟩
  · -- Vacuous `¬(qN < 2 ^ 29)` branch: step 3 stages using `phase3f_frame3Stage`!
    obtain ⟨fD, sD, hfD, hstepD, hstD, hkeepD, hrD⟩ :=
      phase3f_frame3Stage hs h3f hpcs (by rw [hs32])
        (by rw [hs32]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by rw [hs32]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
        (by rw [hs32]; dsimp only; rw [mw_eq]; rfl) hr32
    obtain ⟨fF, sF, hfF, hstepF, hstF, hndF, _, _, hi0F, hnextF, hscF, hbtF, hkeptF, hrF⟩ :=
      hfinish hstD
        (by rw [hkeepD _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by unfold H4MemLayout.i0 H4MemLayout.cosetBuf; omega⟩,
          hkeep32 _ ⟨by unfold H4MemLayout.i0; omega, by decide, by decide, by decide, by decide⟩, hi0])
        hkeepD hstepD hrD
    refine ⟨fF, sF,
      by have h1 : f32 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32; omega
         clear * - h1 hfD hfF; omega,
      by rw [hs32] at hstepD; clear * - hstepD hstepF; dsimp only at *; omega,
      hstF, hndF, hi0F, hnextF, hscF, hbtF, fun ll hll hqll => ?_, hkeptF, hrF⟩
    exfalso; apply h29
    exact Nat.lt_of_lt_of_le hqll (Nat.pow_le_pow_right (by decide) hll)

/-! ## 4. Full Phase 3d–3f Pruned Opening & Query Mapping (`pcs.phase3d → pcs.phase3g`) -/

end LeafFoldFsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
