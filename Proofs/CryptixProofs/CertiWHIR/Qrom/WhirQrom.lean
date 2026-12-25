import CryptixProofs.CertiWHIR.Qrom.WhirTranscript

/-!
# Unconditional 128-bit Post-Quantum QROM-Q1 Soundness for Executable `Cryptix.CertiWHIR` (`P0-1.B`)

Closes Carbon Pass-2 audit **`P0-1.B`** completely:
* **Unified Hash-Only QROM Oracle:** ZERO separate `.chal` oracle tag, ZERO separate `y.2.2`
  answer product. `whirOracleOfDb D` serves EVERY `compressPair` / `hashBytes` call (including
  `V7Challenger` XOF squeezes) directly from `D : WhirQromX → Option WhirQromY` — certified by
  `whirOracleOfDb_queries_hit_db`.
* **Tightened Forgery Structures (`WhirCommittedRunTransparent`, `WhirCommittedRunZk`):**
  binds `(evalPointArr, targetsArr)` directly inside `WhirQromCtx` (eliminating separate unbound
  `evalPoint`/`targets`), binds `root0` directly to `proof` via `proofRoot0`, binds
  `ExistsValidWhirOpening{Transparent,Zk}` directly to `D` and `root0`, and derives ALL Round-0
  consistency directly from executable `run.hacc` (`verifyTransparentMultiWith` /
  `verifyZkMultiWith`) — ZERO assumed `hScInitTrue`, `hScFinEq`, `hStep*`, or
  `DbHasFlip ∨ DbHasCollision`!
* **Genuine `run.hacc` Reductions (`whirForgeTransparent_implies_bad`, `whirForgeZk_implies_bad`)**
  driving `whir_qrom_db_bound_128` across ALL 4 locked presets (`v7-J` and `CDHZ25`, transparent
  and MSB-blinded ZOOK ZK).
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Locked Contexts & Kernel-Checked `OK` Certificates (All 4 Presets) -/

def v7JTransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.v7JParams .transparent, v7JRound0, v7JRound1, evalPointArr, targetsArr⟩

def v7JZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.v7JParams .zk, v7JZkRound0, v7JZkRound1, evalPointArr, targetsArr⟩

def cdhz25TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.cdhz25Params .transparent, cdhz25Round0, cdhz25Round1, evalPointArr, targetsArr⟩

def cdhz25ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromCtx :=
  ⟨Cryptix.CertiWHIR.cdhz25Params .zk, cdhz25ZkRound0, cdhz25ZkRound1, evalPointArr, targetsArr⟩

private theorem whirQromCtx_ok_of_eq {p : WhirParams} {rc0 rc1 : WhirMCA.WhirRoundCert}
    {e1 t1 e2 t2 : Array GoldilocksExt5} (h : (WhirQromCtx.mk p rc0 rc1 e1 t1).OK) :
    (WhirQromCtx.mk p rc0 rc1 e2 t2).OK :=
  { numCols20 := h.numCols20, foldK3 := h.foldK3, ood2 := h.ood2, roundsGe2 := h.roundsGe2,
    shapeOk := h.shapeOk, logRowsGe3 := h.logRowsGe3, q0Eq := h.q0Eq, q0Pos := h.q0Pos,
    q0Bound := h.q0Bound, qpowPos := h.qpowPos, qpowLt := h.qpowLt, qpowEq := h.qpowEq,
    dom0Eq := h.dom0Eq, dom0Le32 := h.dom0Le32, n0Eq := h.n0Eq, d0Eq := h.d0Eq,
    κ0Ge3 := h.κ0Ge3, dom1Eq := h.dom1Eq, dom1Le32 := h.dom1Le32, n1Eq := h.n1Eq,
    d1Eq := h.d1Eq, d0Div8 := h.d0Div8, step0Ok := h.step0Ok, sub1Ok := h.sub1Ok,
    sub2Ok := h.sub2Ok, sub3Ok := h.sub3Ok, rc1Ok := h.rc1Ok, rc1OodShift := h.rc1OodShift }

private theorem v7JTransCtx_ok_0 : (v7JTransCtx #[] #[]).OK := by
  have hfull := v7JWhirLadder_fullQrom_ok
  have h0 := hfull.2.2 v7JRound0 (by simp [v7JWhirLadder])
  have h1 := hfull.2.2 v7JRound1 (by simp [v7JWhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, roundsGe2 := by decide,
      shapeOk := by decide, logRowsGe3 := by decide,
      q0Eq := rfl, q0Pos := by decide, q0Bound := by decide,
      qpowPos := by decide, qpowLt := by decide, qpowEq := rfl,
      dom0Eq := rfl, dom0Le32 := by decide, n0Eq := rfl, d0Eq := rfl, κ0Ge3 := by decide,
      dom1Eq := rfl, dom1Le32 := by decide, n1Eq := rfl, d1Eq := rfl, d0Div8 := rfl,
      step0Ok := v7JRound0_step0_ok, sub1Ok := h0.1, sub2Ok := h0.2.1, sub3Ok := h0.2.2.1,
      rc1Ok := v7JRound1_ok, rc1OodShift := h1.2.2.2 }

theorem v7JTransCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (v7JTransCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq v7JTransCtx_ok_0

private theorem v7JZkCtx_ok_0 : (v7JZkCtx #[] #[]).OK := by
  have hfull := v7JZkWhirLadder_fullQrom_ok
  have h0 := hfull.2.2 v7JZkRound0 (by simp [v7JZkWhirLadder])
  have h1 := hfull.2.2 v7JZkRound1 (by simp [v7JZkWhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, roundsGe2 := by decide,
      shapeOk := by decide, logRowsGe3 := by decide,
      q0Eq := rfl, q0Pos := by decide, q0Bound := by decide,
      qpowPos := by decide, qpowLt := by decide, qpowEq := rfl,
      dom0Eq := rfl, dom0Le32 := by decide, n0Eq := rfl, d0Eq := rfl, κ0Ge3 := by decide,
      dom1Eq := rfl, dom1Le32 := by decide, n1Eq := rfl, d1Eq := rfl, d0Div8 := rfl,
      step0Ok := v7JZkRound0_step0_ok, sub1Ok := h0.1, sub2Ok := h0.2.1, sub3Ok := h0.2.2.1,
      rc1Ok := v7JZkRound1_ok, rc1OodShift := h1.2.2.2 }

theorem v7JZkCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (v7JZkCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq v7JZkCtx_ok_0

private theorem cdhz25TransCtx_ok_0 : (cdhz25TransCtx #[] #[]).OK := by
  have hfull := cdhz25WhirLadder_fullQrom_ok
  have h0 := hfull.2.2 cdhz25Round0 (by simp [cdhz25WhirLadder])
  have h1 := hfull.2.2 cdhz25Round1 (by simp [cdhz25WhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, roundsGe2 := by decide,
      shapeOk := by decide, logRowsGe3 := by decide,
      q0Eq := rfl, q0Pos := by decide, q0Bound := by decide,
      qpowPos := by decide, qpowLt := by decide, qpowEq := rfl,
      dom0Eq := rfl, dom0Le32 := by decide, n0Eq := rfl, d0Eq := rfl, κ0Ge3 := by decide,
      dom1Eq := rfl, dom1Le32 := by decide, n1Eq := rfl, d1Eq := rfl, d0Div8 := rfl,
      step0Ok := cdhz25Round0_step0_ok, sub1Ok := h0.1, sub2Ok := h0.2.1, sub3Ok := h0.2.2.1,
      rc1Ok := cdhz25Round1_ok, rc1OodShift := h1.2.2.2 }

theorem cdhz25TransCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (cdhz25TransCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq cdhz25TransCtx_ok_0

private theorem cdhz25ZkCtx_ok_0 : (cdhz25ZkCtx #[] #[]).OK := by
  have hfull := cdhz25ZkWhirLadder_fullQrom_ok
  have h0 := hfull.2.2 cdhz25ZkRound0 (by simp [cdhz25ZkWhirLadder])
  have h1 := hfull.2.2 cdhz25ZkRound1 (by simp [cdhz25ZkWhirLadder])
  exact
    { numCols20 := rfl, foldK3 := rfl, ood2 := rfl, roundsGe2 := by decide,
      shapeOk := by decide, logRowsGe3 := by decide,
      q0Eq := rfl, q0Pos := by decide, q0Bound := by decide,
      qpowPos := by decide, qpowLt := by decide, qpowEq := rfl,
      dom0Eq := rfl, dom0Le32 := by decide, n0Eq := rfl, d0Eq := rfl, κ0Ge3 := by decide,
      dom1Eq := rfl, dom1Le32 := by decide, n1Eq := rfl, d1Eq := rfl, d0Div8 := rfl,
      step0Ok := cdhz25ZkRound0_step0_ok, sub1Ok := h0.1, sub2Ok := h0.2.1, sub3Ok := h0.2.2.1,
      rc1Ok := cdhz25ZkRound1_ok, rc1OodShift := h1.2.2.2 }

theorem cdhz25ZkCtx_ok (evalPointArr targetsArr : Array GoldilocksExt5) :
    (cdhz25ZkCtx evalPointArr targetsArr).OK := whirQromCtx_ok_of_eq cdhz25ZkCtx_ok_0

/-! ## 2. Canonical Key Builders, `V7Challenger` Metadata & Causal Alignment Helpers -/

theorem ext5Bytes_size_le (v : GoldilocksExt5) :
    (GoldilocksExt5.pushBytes ByteArray.empty v).size ≤ whirMaxHashBytes := by
  rw [goldilocksExt5_pushBytes_size]
  have h0 : ByteArray.empty.size = 0 := rfl
  rw [h0]; unfold whirMaxHashBytes; omega

theorem scRoundBytes_size_le (c0 c2 : GoldilocksExt5) :
    (encodeSumcheckRound c0 c2).size ≤ whirMaxHashBytes := by
  rw [encodeSumcheckRound_size]; unfold whirMaxHashBytes; omega

/-- Canonical 40-byte tagged `GoldilocksExt5` key in `WhirQromX`. -/
def ext5HashKey (dom : Blake2bDomain) (v : GoldilocksExt5) : WhirQromX :=
  .hash dom (BoundedBytes.ofByteArray (GoldilocksExt5.pushBytes ByteArray.empty v) (ext5Bytes_size_le v))

/-- Canonical 80-byte `.whirSumcheck` `(c0, c2)` key in `WhirQromX`. -/
def scHashKey (c0 c2 : GoldilocksExt5) : WhirQromX :=
  .hash .whirSumcheck (BoundedBytes.ofByteArray (encodeSumcheckRound c0 c2) (scRoundBytes_size_le c0 c2))

/-- Exact `V7Challenger` metadata invariant tracked across Round 0. -/
def ChMeta (c : V7Challenger) (r : UInt64) (st : Digest64) (pend : ByteArray) : Prop :=
  c.absorbDomain = .whirAbsorb ∧ c.squeezeDomain = .whirSqueeze ∧
  c.round = r ∧ c.state = st ∧ c.pending = pend

theorem chInitWith_meta (H : WhirHashOracle) (seed : ByteArray) :
    let ch := chInitWith H seed .whirAbsorb .whirSqueeze
    ChMeta ch 0 ch.state ByteArray.empty :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem byteArray_empty_append (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext; apply Array.ext <;> simp

theorem observeDigest64_meta_empty {c : V7Challenger} {r : UInt64} {st : Digest64}
    (hm : ChMeta c r st ByteArray.empty) (d : Digest64) :
    ChMeta (c.observeDigest64 d) r st (digest64Bytes d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  refine ⟨h1, h2, h3, h4, ?_⟩
  change c.pending ++ digest64Bytes d = digest64Bytes d
  rw [h5, byteArray_empty_append]

theorem observeDigest64_meta_one {c : V7Challenger} {r : UInt64} {st d0 : Digest64}
    (hm : ChMeta c r st (digest64Bytes d0)) (d1 : Digest64) :
    ChMeta (c.observeDigest64 d1) r st (digest64PairBytes d0 d1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  refine ⟨h1, h2, h3, h4, ?_⟩
  change c.pending ++ digest64Bytes d1 = digest64PairBytes d0 d1
  rw [h5]; rfl

theorem chFlushWith_meta {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDb D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    cFl.squeezeCtr = 0 ∧ cFl.outPos = 8 ∧ cFl.outWords.size ≤ 8 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  have hbeq : (pend.size == 0) = false := beq_false_of_ne hne
  have hst : (chFlushWith (whirOracleOfDb D) c).state = yAbs 0 := by
    unfold chFlushWith
    simp only [h1, h3, h4, h5, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact whirOracleOfDb_hashBytes_ne_sqz (by decide) hsz hAbs
  have hfl : chFlushWith (whirOracleOfDb D) c =
      { c with
        state := (chFlushWith (whirOracleOfDb D) c).state
        round := r + 1
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 } := by
    unfold chFlushWith
    simp only [h5, hbeq, Bool.false_eq_true, ↓reduceIte, h3]
  rw [hfl, hst]
  exact ⟨⟨h1, h2, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩

theorem chSampleU64With_meta {H : WhirHashOracle} {c : V7Challenger} {r : UInt64} {st : Digest64}
    (hm : ChMeta (chFlushWith H c) r st ByteArray.empty) :
    ChMeta (chSampleU64With H c).1 r st ByteArray.empty := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  unfold chSampleU64With
  dsimp only
  split_ifs
  · exact ⟨h1, h2, h3, h4, h5⟩
  · unfold chSqueezeBlockWith
    rw [chFlushWith_idem]
    exact ⟨h1, h2, h3, h4, h5⟩

theorem chSampleBaseAuxWith_meta_flushed {H : WhirHashOracle} :
    ∀ (fuel : ℕ) (c : V7Challenger) (r : UInt64) (st : Digest64),
      ChMeta c r st ByteArray.empty →
      ChMeta (chSampleBaseAuxWith H fuel c).1 r st ByteArray.empty
  | 0, _, _, _, hm => hm
  | fuel + 1, c, r, st, hm => by
    unfold chSampleBaseAuxWith
    have hfl0 : chFlushWith H c = c := by unfold chFlushWith; simp [hm.2.2.2.2]
    have hm1 := chSampleU64With_meta (by rwa [hfl0])
    cases hch : chSampleU64With H c with
    | mk c1 w =>
      rw [hch] at hm1
      dsimp only at hm1 ⊢
      cases Goldilocks.ofCanonical? w with
      | some _ => exact hm1
      | none => exact chSampleBaseAuxWith_meta_flushed fuel c1 r st hm1

theorem sampleChallengeExt5With_meta {H : WhirHashOracle} {c c' : V7Challenger}
    {r : UInt64} {st : Digest64} {x : GoldilocksExt5}
    (hm : ChMeta (chFlushWith H c) r st ByteArray.empty)
    (hs : sampleChallengeExt5With H c = some (c', x)) :
    ChMeta c' r st ByteArray.empty := by
  rw [sampleChallengeExt5With_eq_flush] at hs
  unfold sampleChallengeExt5With chSampleExt5AuxWith at hs
  have h1 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel (chFlushWith H c) r st hm
  cases hc0 : chSampleBaseAuxWith H sampleFuel (chFlushWith H c) with
  | mk c1 o0 =>
    rw [hc0] at h1 hs; dsimp only at h1 hs
    cases o0 with
    | none => simp at hs
    | some _ =>
      have h2 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c1 r st h1
      cases hc1 : chSampleBaseAuxWith H sampleFuel c1 with
      | mk c2 o1 =>
        rw [hc1] at h2 hs; dsimp only at h2 hs
        cases o1 with
        | none => simp at hs
        | some _ =>
          have h3 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c2 r st h2
          cases hc2 : chSampleBaseAuxWith H sampleFuel c2 with
          | mk c3 o2 =>
            rw [hc2] at h3 hs; dsimp only at h3 hs
            cases o2 with
            | none => simp at hs
            | some _ =>
              have h4 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c3 r st h3
              cases hc3 : chSampleBaseAuxWith H sampleFuel c3 with
              | mk c4 o3 =>
                rw [hc3] at h4 hs; dsimp only at h4 hs
                cases o3 with
                | none => simp at hs
                | some _ =>
                  have h5 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c4 r st h4
                  cases hc4 : chSampleBaseAuxWith H sampleFuel c4 with
                  | mk c5 o4 =>
                    rw [hc4] at h5 hs; dsimp only at h5 hs
                    cases o4 with
                    | none => simp at hs
                    | some _ =>
                      injection hs with heq
                      rcases Prod.mk.inj heq with ⟨rfl, _⟩
                      exact h5

theorem chFlushWith_aligned_1to6 {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hr16 : 1 ≤ (r + 1).toNat ∧ (r + 1).toNat ≤ 6)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDb D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => yAbs i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDb D) c
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hsq : cFl.squeezeDomain = .whirSqueeze := hmFl.2.1
  have hr16' : 1 ≤ cFl.round.toNat ∧ cFl.round.toNat ≤ 6 := by rw [hrEq]; exact hr16
  have hsz' : (absorbMsg cFl.round st pend).size ≤ whirMaxHashBytes := by rw [hrEq]; exact hsz
  have hAbs' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg cFl.round st pend) hsz')) = some yAbs := by
    revert hsz'
    rw [hrEq]
    intro _
    exact hAbs
  exact ⟨hmFl, xofStreamAligned_abs_zero hNoCol hemp hsq hr16' hctr hpos hws hAbs' hmFl.2.2.2.1.symm⟩

theorem chFlushWith_aligned_8 {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {st7 dPow : Digest64} {nonce : UInt64} {yAbs8 yPow : WhirQromY}
    (hm : ChMeta c 7 st7 (digest64Bytes dPow))
    (hAbs8 : D (absorb1Key 8 st7 dPow) = some yAbs8)
    (hPow : D (powKey nonce st7) = some yPow) (hPow0 : yPow 0 = dPow) :
    let cFl := chFlushWith (whirOracleOfDb D) c
    ChMeta cFl 8 (yAbs8 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => yPow i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDb D) c
  have hne : (digest64Bytes dPow).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hsz := absorbMsg_digest64_size_le 8 st7 dPow
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta (r := 7) hm hne hsz hAbs8
  change ChMeta cFl 8 (yAbs8 0) ByteArray.empty at hmFl
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  exact ⟨hmFl, xofStreamAligned_pow_zero hNoCol hemp hmFl.2.1 hmFl.2.2.1 hctr hpos hws
    hAbs8 hmFl.2.2.2.1.symm hPow hPow0⟩

theorem dbAbsorbInfo_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs) :
    dbAbsorbInfo D (yAbs 0) = some (r, stPrev, pend, yAbs) := by
  unfold dbAbsorbInfo
  rw [dbPreimage_of_eq hNoCol hAbs, Option.bind_some]
  simp only [absorbKeyInfoOfOpt, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg, Option.bind_some, hAbs,
    Option.map_some]

theorem dbPreimageExt5_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {dom : Blake2bDomain} {v : GoldilocksExt5} {y : WhirQromY}
    (hD : D (ext5HashKey dom v) = some y) :
    dbPreimageExt5 D dom (y 0) = some v := by
  unfold dbPreimageExt5
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedExt5OfOpt, ext5HashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeExt5Bytes_pushBytes]

theorem dbPreimageSc_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c0 c2 : GoldilocksExt5} {y : WhirQromY}
    (hD : D (scHashKey c0 c2) = some y) :
    dbPreimageSc D (y 0) = some (c0, c2) := by
  unfold dbPreimageSc
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedScOfOpt, scHashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeSumcheckRound_eq]

private theorem sumcheckEvalDeg2_refines (claim c0 c2 α : GoldilocksExt5) :
    GoldilocksExt5.toModel (sumcheckEvalDeg2 c0 (sumcheckRecoverC1 claim c0 c2) c2 α) =
      (proverScPoly (GoldilocksExt5.toModel claim) (GoldilocksExt5.toModel c0)
        (GoldilocksExt5.toModel c2)).eval (GoldilocksExt5.toModel α) := by
  unfold sumcheckEvalDeg2 sumcheckRecoverC1
  change GoldilocksExt5.toModel (c0 + α * ((((claim - c0) - c0) - c2) + α * c2)) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_add,
    GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub,
    GoldilocksExt5.toModel_mul, proverScPoly_eval]
  ring

private theorem poly_eq_of_agree_on_finset {d : ℕ} {P Q : Fp5Model[X]} {B : Finset Fp5Model}
    (hP : P.degree < d) (hQ : Q.degree < d) (hB : d ≤ B.card)
    (hag : ∀ x ∈ B, P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree < d := by
    have hd : (P - Q).degree < d := (Polynomial.degree_sub_le P Q).trans_lt (max_lt hP hQ)
    rw [Polynomial.degree_eq_natDegree hsub] at hd
    exact_mod_cast hd
  have hroots : B ⊆ (P - Q).roots.toFinset := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hag x hx, sub_self]
  have hle : B.card ≤ (P - Q).natDegree :=
    (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

private theorem polyTable_linear_comb {m n : ℕ} (cs : Fin n → Fp5Model)
    (vs : Fin n → Fp5Model[X]) :
    Multilinear.mleEval (polyTable m (∑ k : Fin n, Polynomial.C (cs k) * vs k)) =
      fun pt => ∑ k : Fin n, cs k * Multilinear.mleEval (polyTable m (vs k)) pt := by
  funext pt
  unfold Multilinear.mleEval polyTable
  have hcoeff : ∀ b : Fin m → Bool,
      (∑ k : Fin n, Polynomial.C (cs k) * vs k).coeff (natOfBits b) =
        ∑ k : Fin n, cs k * (vs k).coeff (natOfBits b) := fun b => by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => Polynomial.coeff_C_mul _
  simp_rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

private theorem arrayToFinExt5_eq_of_eq {n m : ℕ} (h : n = m) (arr : Array GoldilocksExt5)
    (i : Fin n) :
    arrayToFinExt5 n arr i = arrayToFinExt5 m arr ⟨i.val, by omega⟩ := rfl

private theorem mleEval_polyTable_cast_zk {m0 m1 : ℕ} (h : m0 = m1 + 1)
    (P : Fp5Model[X]) (arr : Array GoldilocksExt5) :
    Multilinear.mleEval (polyTable (m1 + 1) P)
      (fun i : Fin (m1 + 1) => if i.val < m1 then GoldilocksExt5.toModel arr[i.val]! else 0) =
    Multilinear.mleEval (polyTable m0 P)
      (fun i : Fin m0 => if i.val < m1 then GoldilocksExt5.toModel arr[i.val]! else 0) := by
  subst h; rfl

private theorem zkShift_sum_eq (f : Fin 20 → Fp5Model) (g γ ρ : Fp5Model) :
    (∑ c : Fin 20, γ ^ c.val * (if c.val = 0 then f 0 + ρ * g else f c)) =
    (∑ c : Fin 20, γ ^ c.val * f c) + ρ * g := by
  have h1 : (∑ c : Fin 20, γ ^ c.val * (if c.val = 0 then f 0 + ρ * g else f c)) =
      (f 0 + ρ * g) + ∑ i : Fin 19, γ ^ i.succ.val * f i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul]
    exact congrArg ((f 0 + ρ * g) + ·) (Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte])
  have h2 : (∑ c : Fin 20, γ ^ c.val * f c) =
      f 0 + ∑ i : Fin 19, γ ^ i.succ.val * f i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
  rw [h1, h2, add_right_comm]

private theorem degree_C_mul_lt {d : ℕ} {a : Fp5Model} {P : Fp5Model[X]} (hP : P.degree < d) :
    (Polynomial.C a * P).degree < d := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.degree_C_mul ha]; exact hP

private theorem d0_le_thrLo {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.rc0.cert.d ≤ ctx.rc0.cert.thrLo := by
  have h1 := hctx.step0Ok.1.1.D_lt
  have h3 : 1 ≤ 2 ^ ctx.rc0.cert.κ := Nat.one_le_two_pow
  unfold WhirMCA.WhirCert.D at h1
  unfold WhirMCA.WhirCert.d
  omega

private theorem zkSaltBytes_eq_zero_of_transparent {p : WhirParams}
    (hsh : p.shapeValid = true) (hm : p.mode = .transparent) :
    p.zkSaltBytes = 0 := by
  unfold WhirParams.shapeValid at hsh
  simp only [hm, Bool.and_eq_true, beq_iff_eq] at hsh
  exact hsh.2

private theorem forIn_list_option_push_size {α γ : Type}
    (sz : γ → ℕ) (f : α → γ → Option (ForInStep γ))
    (hf : ∀ a g s, f a g = some s → ∃ g', s = .yield g' ∧ sz g' = sz g + 1) :
    ∀ (xs : List α) (g res : γ), forIn xs g f = some res → sz res = sz g + xs.length
  | [], g, res, h => by simp at h; subst h; simp
  | a :: tl, g, res, h => by
    simp only [List.forIn_cons] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨s, hs, hcont⟩
    obtain ⟨g', rfl, hsz⟩ := hf a g s hs
    have htl := forIn_list_option_push_size sz f hf tl g' res hcont
    simp [List.length_cons, hsz, htl]; omega

private theorem decodeBaseColsLeaf_size {payload : ByteArray} {numCols leafLen : ℕ}
    {cols : Array (Array Goldilocks)}
    (hdec : decodeBaseColsLeaf payload numCols leafLen = some cols) :
    cols.size = numCols := by
  unfold decodeBaseColsLeaf at hdec
  split_ifs at hdec with hne
  dsimp only at hdec
  rw [range_zero_forIn_eq_list] at hdec
  rcases Option.bind_eq_some_iff.mp hdec with ⟨res, hloop, hret⟩
  injection hret with hcols
  have hsz := forIn_list_option_push_size
    (fun st : Array (Array Goldilocks) × ℕ => st.1.size) _
    (fun _ st s hs => by
      rcases Option.bind_eq_some_iff.mp hs with ⟨inner, _, hret2⟩
      injection hret2 with hsEq
      refine ⟨(st.1.push inner.2, inner.1), hsEq.symm, by simp [Array.size_push]⟩)
    (List.range numCols) (Array.mkEmpty numCols, 0) res hloop
  rw [← hcols, hsz]
  simp

private theorem xofHit1_not_elim {ws : Fin 192 → UInt64} {P : Fp5Model → Prop}
    (h : ¬ xofHit1 ws P) :
    ∃ p x, xofScanExt5 ws 0 = some (p, x) ∧ ¬ P (GoldilocksExt5.toModel x) := by
  cases hsc : xofScanExt5 ws 0 with
  | none => exact False.elim (h (Or.inl hsc))
  | some px => exact ⟨px.1, px.2, rfl, fun hp => h (Or.inr ⟨px.1, px.2, hsc, hp⟩)⟩

private theorem xofHitAt_not_elim {ws : Fin 192 → UInt64} {pos : ℕ} {P : Fp5Model → Prop}
    (h : ¬ xofHitAt ws pos P) :
    ∃ p x, xofScanExt5 ws pos = some (p, x) ∧ ¬ P (GoldilocksExt5.toModel x) := by
  cases hsc : xofScanExt5 ws pos with
  | none => exact False.elim (h (Or.inl hsc))
  | some px => exact ⟨px.1, px.2, rfl, fun hp => h (Or.inr ⟨px.1, px.2, hsc, hp⟩)⟩

private theorem xofHit2_not_elim {ws : Fin 192 → UInt64} {P1 : Fp5Model → Prop}
    {P2 : Fp5Model → Fp5Model → Prop} (h : ¬ xofHit2 ws P1 P2) :
    ∃ p1 x1 p2 x2,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanTwoExt5 ws 0 = some (p2, x1, x2) ∧
      ¬ P1 (GoldilocksExt5.toModel x1) ∧
      ¬ P2 (GoldilocksExt5.toModel x1) (GoldilocksExt5.toModel x2) := by
  cases hsc : xofScanTwoExt5 ws 0 with
  | none => exact False.elim (h (Or.inl hsc))
  | some r =>
    rcases r with ⟨p2, x1, x2⟩
    have hscU := hsc
    unfold xofScanTwoExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2', a2⟩, ha2, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨p1, a1, p2', a2, ha1, ha2, rfl,
      fun h1 => h (Or.inr ⟨p2', a1, a2, hsc, Or.inl h1⟩),
      fun h2 => h (Or.inr ⟨p2', a1, a2, hsc, Or.inr h2⟩)⟩

private theorem xofScanThreeExt5_of_ne_none {ws : Fin 192 → UInt64}
    (hne : xofScanThreeExt5 ws 0 ≠ none) :
    ∃ p1 x1 p2 x2 p3 x3,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanExt5 ws p2 = some (p3, x3) ∧
      xofScanThreeExt5 ws 0 = some (p3, x1, x2, x3) := by
  cases hsc : xofScanThreeExt5 ws 0 with
  | none => exact False.elim (hne hsc)
  | some r =>
    rcases r with ⟨p3, x1, x2, x3⟩
    have hscU := hsc
    unfold xofScanThreeExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2, a2⟩, ha2, hb2⟩
    rcases Option.bind_eq_some_iff.mp hb2 with ⟨⟨p3', a3⟩, ha3, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    exact ⟨p1, a1, p2, a2, p3', a3, ha1, ha2, ha3, rfl⟩

private theorem xofScanFourExt5_of_ne_none {ws : Fin 192 → UInt64}
    (hne : xofScanFourExt5 ws 0 ≠ none) :
    ∃ p1 x1 p2 x2 p3 x3 p4 x4,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanExt5 ws p2 = some (p3, x3) ∧
      xofScanExt5 ws p3 = some (p4, x4) ∧
      xofScanTwoExt5 ws 0 = some (p2, x1, x2) ∧
      xofScanFourExt5 ws 0 = some (p4, x1, x2, x3, x4) := by
  cases hsc : xofScanFourExt5 ws 0 with
  | none => exact False.elim (hne hsc)
  | some r =>
    rcases r with ⟨p4, x1, x2, x3, x4⟩
    have hscU := hsc
    unfold xofScanFourExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2, a2⟩, ha2, hb2⟩
    rcases Option.bind_eq_some_iff.mp hb2 with ⟨⟨p3, a3⟩, ha3, hb3⟩
    rcases Option.bind_eq_some_iff.mp hb3 with ⟨⟨p4', a4⟩, ha4, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEq
    have h2 : xofScanTwoExt5 ws 0 = some (p2, a1, a2) := by
      dsimp only [xofScanTwoExt5]; rw [ha1]
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      rw [ha2]; rfl
    exact ⟨p1, a1, p2, a2, p3, a3, p4', a4, ha1, ha2, ha3, ha4, h2, rfl⟩

private theorem powDigestWith_unp {H : WhirHashOracle} {t3 tPow : V7Challenger}
    {nonce : Goldilocks} {dPow st7 d : Digest64}
    (hpowDig : powDigestWith H t3 nonce = (tPow, dPow))
    (hst : (chFlushWith H t3).state = st7)
    (hd : H.hashBytes .whirPow (powMsg nonce.val st7) = d) :
    tPow = chFlushWith H t3 ∧ dPow = d := by
  unfold powDigestWith at hpowDig
  rcases Prod.mk.inj hpowDig with ⟨h1, h2⟩
  refine ⟨h1.symm, ?_⟩
  rw [← h2, hst]
  exact hd

private theorem dbR1OfSt_eq_trans {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .transparent)
    {st0 root0 st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64Bytes root0, y1))
    (hsc : xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, γ, z0, z1)) :
    dbR1OfSt ctx D st1 = some ⟨root0, none, none, γ, z0, z1⟩ := by
  unfold dbR1OfSt
  rw [hA, Option.bind_some]
  have h1 : ((1 : UInt64) == 1) = true := rfl
  rw [ite_eq_left h1, hmode]
  dsimp only
  rw [decodeDigest64_digest64Bytes, Option.bind_some]
  change (xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR1OfSt_eq_zk {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .zk)
    {st0 root0 dM st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {mt ρ γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64PairBytes root0 dM, y1))
    (hmt : dbPreimageExt5 D .whirSumcheck dM = some mt)
    (hsc : xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, ρ, γ, z0, z1)) :
    dbR1OfSt ctx D st1 = some ⟨root0, some mt, some ρ, γ, z0, z1⟩ := by
  unfold dbR1OfSt
  rw [hA, Option.bind_some]
  have h1 : ((1 : UInt64) == 1) = true := rfl
  rw [ite_eq_left h1, hmode]
  dsimp only
  rw [decodeDigest64Pair_eq, Option.bind_some, hmt, Option.bind_some]
  change (xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR2OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st1 d0 d1 st2 : Digest64} {r1 : R1State} {v0 v1 comb : GoldilocksExt5} {y2 : WhirQromY} {p2 : ℕ}
    (hA : dbAbsorbInfo D st2 = some (2, st1, digest64PairBytes d0 d1, y2))
    (hr1 : dbR1OfSt ctx D st1 = some r1)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1)
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y2 i.succ) 0 = some (p2, comb)) :
    dbR2OfSt ctx D st2 = some ⟨r1, v0, v1, comb⟩ := by
  unfold dbR2OfSt
  rw [hA, Option.bind_some]
  have h2 : ((2 : UInt64) == 2) = true := rfl
  rw [ite_eq_left h2, decodeDigest64Pair_eq, Option.bind_some, hr1, Option.bind_some,
    hv0, Option.bind_some, hv1, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y2 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR3OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st2 dSc st3 : Digest64} {r2 : R2State} {c0 c2 α0 : GoldilocksExt5} {y3 : WhirQromY} {p3 : ℕ}
    (hA : dbAbsorbInfo D st3 = some (3, st2, digest64Bytes dSc, y3))
    (hr2 : dbR2OfSt ctx D st2 = some r2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y3 i.succ) 0 = some (p3, α0)) :
    dbR3OfSt ctx D st3 = some ⟨r2, c0, c2, α0⟩ := by
  unfold dbR3OfSt
  rw [hA, Option.bind_some]
  have h3 : ((3 : UInt64) == 3) = true := rfl
  rw [ite_eq_left h3, decodeDigest64_digest64Bytes, Option.bind_some, hr2, Option.bind_some,
    hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y3 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR4OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st3 dSc st4 : Digest64} {r3 : R3State} {c0 c2 α1 : GoldilocksExt5} {y4 : WhirQromY} {p4 : ℕ}
    (hA : dbAbsorbInfo D st4 = some (4, st3, digest64Bytes dSc, y4))
    (hr3 : dbR3OfSt ctx D st3 = some r3)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y4 i.succ) 0 = some (p4, α1)) :
    dbR4OfSt ctx D st4 = some ⟨r3, c0, c2, α1⟩ := by
  unfold dbR4OfSt
  rw [hA, Option.bind_some]
  have h4 : ((4 : UInt64) == 4) = true := rfl
  rw [ite_eq_left h4, decodeDigest64_digest64Bytes, Option.bind_some, hr3, Option.bind_some,
    hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y4 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR5OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st4 dSc st5 : Digest64} {r4 : R4State} {c0 c2 α2 : GoldilocksExt5} {y5 : WhirQromY} {p5 : ℕ}
    (hA : dbAbsorbInfo D st5 = some (5, st4, digest64Bytes dSc, y5))
    (hr4 : dbR4OfSt ctx D st4 = some r4)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y5 i.succ) 0 = some (p5, α2)) :
    dbR5OfSt ctx D st5 = some ⟨r4, c0, c2, α2⟩ := by
  unfold dbR5OfSt
  rw [hA, Option.bind_some]
  have h5 : ((5 : UInt64) == 5) = true := rfl
  rw [ite_eq_left h5, decodeDigest64_digest64Bytes, Option.bind_some, hr4, Option.bind_some,
    hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y5 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR6OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st5 root1 st6 : Digest64} {r5 : R5State} {z0 z1 : GoldilocksExt5} {y6 : WhirQromY} {p6 : ℕ}
    (hA : dbAbsorbInfo D st6 = some (6, st5, digest64Bytes root1, y6))
    (hr5 : dbR5OfSt ctx D st5 = some r5)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y6 i.succ) 0 = some (p6, z0, z1)) :
    dbR6OfSt ctx D st6 = some ⟨r5, root1, z0, z1⟩ := by
  unfold dbR6OfSt
  rw [hA, Option.bind_some]
  have h6 : ((6 : UInt64) == 6) = true := rfl
  rw [ite_eq_left h6, decodeDigest64_digest64Bytes, Option.bind_some, hr5, Option.bind_some]
  change (xofScanTwoExt5 (xofWords fun i : Fin 24 => y6 i.succ) 0).map _ = _
  rw [hsc]; rfl

private theorem dbR7OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st6 d0 d1 st7 : Digest64} {r6 : R6State} {v0 v1 : GoldilocksExt5} {y7 : WhirQromY}
    (hA : dbAbsorbInfo D st7 = some (7, st6, digest64PairBytes d0 d1, y7))
    (hr6 : dbR6OfSt ctx D st6 = some r6)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbR7OfSt ctx D st7 = some ⟨r6, v0, v1⟩ := by
  unfold dbR7OfSt
  rw [hA, Option.bind_some]
  have h7 : ((7 : UInt64) == 7) = true := rfl
  rw [ite_eq_left h7, decodeDigest64Pair_eq, Option.bind_some, hr6, Option.bind_some,
    hv0, Option.bind_some, hv1, Option.map_some]

private theorem r8BadQuerySet_eq_of_unique {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {r7 : R7State} {P₁ : Fp5Model[X]}
    (hP₁L1 : P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1)
    (hP₁Ood : P₁.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0)
    (hUniq : ∀ P ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1,
      P.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0 → P = P₁)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
      foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
        (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
            (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
          (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
        (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
      P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)).card < ctx.rc0.cert.thrLo) :
    r8BadQuerySet ctx D r7 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
        foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
        P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) := by
  classical
  unfold r8BadQuerySet r8BadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · have hch : h1.choose = P₁ := hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2
    rw [hch]
  · have hch : h1.choose = P₁ := hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2
    rw [hch] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨P₁, hP₁L1, hP₁Ood⟩)

/-! ## 3. Tightened Opening & Forgery Predicates (Bound to `D`, `proof`, `(evalPointArr, targetsArr)`) -/

/-- Deterministically extract `root0` from bytes `[4..68)` of `proof`. -/
def proofRoot0 (proof : ByteArray) : Option Digest64 :=
  (TwoCursor.mk proof 4 proof.size).readFrontDigest64.map Prod.snd

/-- **Valid Committed Transparent Opening in `D`:**
there exist `C = 20` degree-`< rc0.cert.d` polynomials `v_0, ..., v_{19}` agreeing with
`dbExtractTransCols D p root0` on a subset `B ⊆ D₀` of size `≥ rc0.cert.thrLo` whose
multilinear evaluations at `evalPointArr` equal `targetsArr` for EVERY column `c < 20`! -/
def ExistsValidWhirOpeningTransparent (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPointArr targetsArr : Array GoldilocksExt5) (root0 : Digest64) : Prop :=
  ∃ v : Fin 20 → Fp5Model[X],
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    (∃ B ⊆ cosetDom0 (p.roundDomain 0) (p.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      ∀ c : Fin 20, ∀ x ∈ B, dbExtractTransCols D p root0 c x = (v c).eval x) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable p.logNumRows (v c))
        (arrayToFinExt5 p.logNumRows evalPointArr) =
      GoldilocksExt5.toModel targetsArr[c.val]!)

/-- **Valid Committed MSB-Blinded ZK Opening in `D`:**
there exist `C = 20` degree-`< rc0.cert.d` MSB-extended polynomials `v_0, ..., v_{19}` agreeing
with `dbExtractZkCols D p root0` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`) whose multilinear
evaluations at `extPoint = evalPointArr ++ [0]` equal `targetsArr` for EVERY column `c < 20`! -/
def ExistsValidWhirOpeningZk (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPointArr targetsArr : Array GoldilocksExt5) (root0 : Digest64) : Prop :=
  ∃ v : Fin 20 → Fp5Model[X],
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    (∃ B ⊆ cosetDom0 (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      ∀ c : Fin 20, ∀ x ∈ B, dbExtractZkCols D p root0 c x = (v c).eval x) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable (p.logNumRows + 1) (v c))
        (fun i : Fin (p.logNumRows + 1) =>
          if i.val < p.logNumRows then GoldilocksExt5.toModel evalPointArr[i.val]! else 0) =
      GoldilocksExt5.toModel targetsArr[c.val]!)

/-- Intermediate Round-0 transcript digests `dO00..dPow` (flat record, zero nested `let`s). -/
structure Round0RestDigests where
  dO00 : Digest64
  dO01 : Digest64
  st2 : Digest64
  dS0 : Digest64
  st3 : Digest64
  dS1 : Digest64
  st4 : Digest64
  dS2 : Digest64
  st5 : Digest64
  st6 : Digest64
  dO10 : Digest64
  dO11 : Digest64
  st7 : Digest64
  dPow : Digest64

/-- Flat structure witnessing that every Round-0 transcript query after `r = 1` matches `w`
and is recorded in `D` (ZERO nested `Exists`/`And` unpacking overhead!). -/
structure Round0TranscriptRestKeys (D : WhirQromX → Option WhirQromY) (st1 : Digest64)
    (ood0v0 ood0v1 : GoldilocksExt5) (c0s c2s : Fin 3 → GoldilocksExt5)
    (root1 : Digest64) (ood1v0 ood1v1 : GoldilocksExt5) (nonce : Goldilocks)
    (w : Round0RestDigests) : Prop where
  hdO00R : w.dO00 = (whirOracleOfDb D).hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood0v0)
  hdO01R : w.dO01 = (whirOracleOfDb D).hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood0v1)
  hst2R : w.st2 = (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 2 st1 (digest64PairBytes w.dO00 w.dO01))
  hdS0R : w.dS0 = (whirOracleOfDb D).hashBytes .whirSumcheck (encodeSumcheckRound (c0s 0) (c2s 0))
  hst3R : w.st3 = (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 3 w.st2 (digest64Bytes w.dS0))
  hdS1R : w.dS1 = (whirOracleOfDb D).hashBytes .whirSumcheck (encodeSumcheckRound (c0s 1) (c2s 1))
  hst4R : w.st4 = (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 4 w.st3 (digest64Bytes w.dS1))
  hdS2R : w.dS2 = (whirOracleOfDb D).hashBytes .whirSumcheck (encodeSumcheckRound (c0s 2) (c2s 2))
  hst5R : w.st5 = (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 5 w.st4 (digest64Bytes w.dS2))
  hst6R : w.st6 = (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 6 w.st5 (digest64Bytes root1))
  hdO10R : w.dO10 = (whirOracleOfDb D).hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood1v0)
  hdO11R : w.dO11 = (whirOracleOfDb D).hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood1v1)
  hst7R : w.st7 = (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 7 w.st6 (digest64PairBytes w.dO10 w.dO11))
  hdPowR : w.dPow = (whirOracleOfDb D).hashBytes .whirPow (powMsg nonce.val w.st7)
  hO00S : (D (ext5HashKey .whirOod ood0v0)).isSome
  hO01S : (D (ext5HashKey .whirOod ood0v1)).isSome
  hA2S : (D (absorb2Key 2 st1 w.dO00 w.dO01)).isSome
  hS0S : (D (scHashKey (c0s 0) (c2s 0))).isSome
  hA3S : (D (absorb1Key 3 w.st2 w.dS0)).isSome
  hS1S : (D (scHashKey (c0s 1) (c2s 1))).isSome
  hA4S : (D (absorb1Key 4 w.st3 w.dS1)).isSome
  hS2S : (D (scHashKey (c0s 2) (c2s 2))).isSome
  hA5S : (D (absorb1Key 5 w.st4 w.dS2)).isSome
  hA6S : (D (absorb1Key 6 w.st5 root1)).isSome
  hO10S : (D (ext5HashKey .whirOod ood1v0)).isSome
  hO11S : (D (ext5HashKey .whirOod ood1v1)).isSome
  hA7S : (D (absorb2Key 7 w.st6 w.dO10 w.dO11)).isSome
  hPowS : (D (powKey nonce.val w.st7)).isSome
  hA8S : (D (absorb1Key 8 w.st7 w.dPow)).isSome

/-- Rest of Round-0 transcript keys in `D` given `st1`. -/
def round0TranscriptRestKeysInDb (D : WhirQromX → Option WhirQromY) (st1 : Digest64)
    (ood0v0 ood0v1 : GoldilocksExt5) (c0s c2s : Fin 3 → GoldilocksExt5)
    (root1 : Digest64) (ood1v0 ood1v1 : GoldilocksExt5) (nonce : Goldilocks) : Prop :=
  ∃ w : Round0RestDigests,
    Round0TranscriptRestKeys D st1 ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce w

/-- Exact Round-0 transcript query-recording predicate: every `.whirAbsorb` (`r = 1..8`),
`.whirOod`, `.whirSumcheck`, and `.whirPow` query executed by `verify*MultiWith (whirOracleOfDb D)`
is present in `D`. -/
noncomputable def round0TranscriptKeysInDb (D : WhirQromX → Option WhirQromY) (st0 root0 : Digest64)
    (maskTargetOpt : Option GoldilocksExt5)
    (ood0v0 ood0v1 : GoldilocksExt5) (c0s c2s : Fin 3 → GoldilocksExt5)
    (root1 : Digest64) (ood1v0 ood1v1 : GoldilocksExt5) (nonce : Goldilocks) : Prop :=
  let H := whirOracleOfDb D
  match maskTargetOpt with
  | none =>
    (D (absorb1Key 1 st0 root0)).isSome ∧
    round0TranscriptRestKeysInDb D
      (H.hashBytes .whirAbsorb (absorbMsg 1 st0 (digest64Bytes root0)))
      ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce
  | some mt =>
    let dM := H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty mt)
    (D (ext5HashKey .whirSumcheck mt)).isSome ∧
    (D (absorb2Key 1 st0 root0 dM)).isSome ∧
    round0TranscriptRestKeysInDb D
      (H.hashBytes .whirAbsorb (absorbMsg 1 st0 (digest64PairBytes root0 dM)))
      ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce

private theorem round0TranscriptKeysInDb_zk_rest
    {D : WhirQromX → Option WhirQromY} {st0 root0 dM st1 : Digest64}
    {mt ood0v0 ood0v1 : GoldilocksExt5} {c0s c2s : Fin 3 → GoldilocksExt5}
    {root1 : Digest64} {ood1v0 ood1v1 : GoldilocksExt5} {nonce : Goldilocks}
    (h : round0TranscriptKeysInDb D st0 root0 (some mt) ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce)
    (hdM : (whirOracleOfDb D).hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty mt) = dM)
    (hst1 : (whirOracleOfDb D).hashBytes .whirAbsorb (absorbMsg 1 st0 (digest64PairBytes root0 dM)) = st1) :
    round0TranscriptRestKeysInDb D st1 ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce := by
  have hrest := h.2.2
  rw [hdM, hst1] at hrest
  exact hrest

/-- Exact Round-0 Merkle query-recording predicate: every opened Round-0 leaf hash and every
climbed `.whirNode` compression pair executed by `prunedMmcs.verifyMultiBatch` is present in `D`. -/
def round0MerkleKeysInDb (D : WhirQromX → Option WhirQromY) (leafDom : Blake2bDomain)
    (logLeaves : ℕ) (queries : Array ℕ) (openedRows : Array (Array (Array ByteArray)))
    (siblings : Array Digest64) : Prop :=
  let H := whirOracleOfDb D
  ∀ (q idx : ℕ) (leaf : ByteArray) (hsz : leaf.size ≤ whirMaxHashBytes),
    queries[q]? = some idx → openedRows[q]? = some #[#[leaf]] →
    (D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz))).isSome ∧
    ∀ paths path,
      restorePaths (whirMerkleHasherWith H leafDom)
        #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = some paths →
      paths[q]? = some path →
      ∀ p ∈ whirClimbPairs H idx (H.hashBytes leafDom leaf) path,
        (D (.compress .whirNode p.1 p.2)).isSome

/-- Round-1 entry claim: the Round-1 commitment `root1` has a Johnson-list polynomial `P₁ ∈ L₁`
matching the shifted claim `claimAfter0` entering Round 1. -/
noncomputable def round1EntryClaim (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (combRand ood0Pt0 ood0Pt1 α0 α1 α2 : GoldilocksExt5)
    (root1 : Digest64) (ood1Pt0 ood1Pt1 : GoldilocksExt5)
    (foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5))
    (shiftRand0 claimAfter0 : GoldilocksExt5) : Prop :=
  let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
    (GoldilocksExt5.toModel ood0Pt0) (GoldilocksExt5.toModel ood0Pt1)
  let wt3 := foldFirst (GoldilocksExt5.toModel α2)
    (foldFirst (GoldilocksExt5.toModel α1) (foldFirst (GoldilocksExt5.toModel α0) wt0))
  ∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
    GoldilocksExt5.toModel claimAfter0 =
      whirClaimSum wt3 (polyTable ctx.m1 P₁) +
      (GoldilocksExt5.toModel shiftRand0) * P₁.eval (GoldilocksExt5.toModel ood1Pt0) +
      (GoldilocksExt5.toModel shiftRand0) ^ 2 * P₁.eval (GoldilocksExt5.toModel ood1Pt1) +
      ∑ j : Fin ctx.rc0.numQueries,
        (GoldilocksExt5.toModel shiftRand0) ^ (3 + j.val) *
          P₁.eval (GoldilocksExt5.toModel (foldedQueries[j.val]!).1)

/-- **Tightened Committed Transparent Verifier Run (`WhirCommittedRunTransparent`):**
Requires ONLY:
1. `hacc`: executable `Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDb D)` accepts,
2. `hDbAndR1`: every Round-0 `.hash`/`.compress` query executed by `verifyTransparentMultiWith`
   is recorded in `D`, and the Round-1 entry claim holds for some `P₁ ∈ dbRound1JohnsonList D`.

ZERO assumed `hScInitTrue`, ZERO assumed `hScFinEq`, ZERO assumed `hStep*`, ZERO separate `.chal`! -/
structure WhirCommittedRunTransparent (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (proof : ByteArray) : Prop where
  hacc : Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDb D) ctx.p
    ctx.evalPointArr ctx.targetsArr proof = true
  hDbAndR1 :
    let H := whirOracleOfDb D
    let ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
    ∀ (cur1 cur2 : TwoCursor) (ch2 ch3 ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (r0 : Digest64) (bg : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (c1 c2 c3 c4 c5 : TwoCursor) (t1 t3 t4 t5 t6 : V7Challenger)
      (claim1 claimAfter0 : GoldilocksExt5) (roundAlphas : Array GoldilocksExt5)
      (root1 : Digest64) (oods1 : Array (GoldilocksExt5 × GoldilocksExt5))
      (queries0 : Array ℕ) (payloads0 : Array ByteArray)
      (foldedQueries0 : Array (GoldilocksExt5 × GoldilocksExt5)) (shiftRand0 : GoldilocksExt5)
      (c0s c2s : Fin 3 → GoldilocksExt5) (nonce : Goldilocks) (tPow : V7Challenger) (dPow : Digest64)
      (openedRows0 : Array (Array (Array ByteArray))) (siblings0 : Array Digest64),
      (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (cur1, r0) →
      sampleChallengeExt5With H (ch0.observeDigest64 r0) = some (ch2, bg) →
      readOodSamplesWith H cur1 ch2 2 = some (cur2, ch3, baseOods) →
      sampleChallengeExt5With H ch3 = some (ch4, combRand) →
      runSumcheckRoundsWith H cur2 ch4 claim0 3 = some (c1, t1, claim1, roundAlphas) →
      (∃ (curs : Fin 4 → TwoCursor) (chs : Fin 4 → V7Challenger) (sigmas : Fin 4 → GoldilocksExt5),
        curs 0 = cur2 ∧ chs 0 = ch4 ∧ sigmas 0 = claim0 ∧
        ∀ j : Fin 3, ∃ cMid,
          (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
          cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
          sampleChallengeExt5With H
            (observeTaggedWith H (chs j.castSucc) .whirSumcheck (encodeSumcheckRound (c0s j) (c2s j))) =
              some (chs j.succ, roundAlphas[j.val]!)) →
      c1.readFrontDigest64 = some (c2, root1) →
      readOodSamplesWith H c2 (t1.observeDigest64 root1) 2 = some (c3, t3, oods1) →
      c3.readFrontBase = some (c4, nonce) →
      powDigestWith H t3 nonce = (tPow, dPow) →
      t4 = tPow.observeDigest64 dPow →
      sampleQueryIndicesWith H t4 ctx.logLeaves0 ctx.rc0.numQueries = some (t5, queries0) →
      readAndVerifyPrunedOpeningWith H c4 r0 ctx.logLeaves0 queries0
        (ctx.p.numCols * 8 * 8) ctx.p.zkSaltBytes ctx.p.mode.leafDomain = some (c5, payloads0) →
      (prunedMmcs (whirMerkleHasherWith H ctx.p.mode.leafDomain)).verifyMultiBatch r0
        #[{ width := 1, logHeight := ctx.logLeaves0 }] queries0 openedRows0 ⟨siblings0⟩ = true →
      (∀ i (_hi : i < queries0.size), ∃ lf salt,
        openedRows0[i]? = some #[#[lf]] ∧ lf = payloads0[i]! ++ salt ∧
        payloads0[i]!.size = ctx.p.numCols * 8 * 8 ∧ salt.size = ctx.p.zkSaltBytes) →
      sampleChallengeExt5With H t5 = some (t6, shiftRand0) →
      GoldilocksExt5.toModel claimAfter0 =
        GoldilocksExt5.toModel claim1 +
        (∑ i : Fin oods1.size, (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) *
          GoldilocksExt5.toModel oods1[i.val].2) +
        (∑ j : Fin foldedQueries0.size, (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
          GoldilocksExt5.toModel foldedQueries0[j.val].2) →
      round0TranscriptKeysInDb D ch0.state r0 none (baseOods[0]!).2 (baseOods[1]!).2
        c0s c2s root1 (oods1[0]!).2 (oods1[1]!).2 nonce ∧
      round0MerkleKeysInDb D ctx.p.mode.leafDomain ctx.logLeaves0 queries0 openedRows0 siblings0 ∧
      round1EntryClaim ctx D combRand (baseOods[0]!).1 (baseOods[1]!).1
        roundAlphas[0]! roundAlphas[1]! roundAlphas[2]! root1 (oods1[0]!).1 (oods1[1]!).1
        foldedQueries0 shiftRand0 claimAfter0

/-- **Tightened Committed ZK Verifier Run (`WhirCommittedRunZk`):**
Requires ONLY executable `verifyZkMultiWith (whirOracleOfDb D) = true` + Round-0 DB query
recording & Round-1 entry claim. -/
structure WhirCommittedRunZk (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (proof : ByteArray) : Prop where
  hacc : Cryptix.CertiWHIR.verifyZkMultiWith (whirOracleOfDb D) ctx.p
    ctx.evalPointArr ctx.targetsArr proof = true
  hDbAndR1 :
    let H := whirOracleOfDb D
    let ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
    ∀ (cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (r0 : Digest64) (maskTarget zookRho bg : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (c1 c2 c3 c4 c5 : TwoCursor) (t1 t3 t4 t5 t6 : V7Challenger)
      (claim1 claimAfter0 : GoldilocksExt5) (roundAlphas : Array GoldilocksExt5)
      (root1 : Digest64) (oods1 : Array (GoldilocksExt5 × GoldilocksExt5))
      (queries0 : Array ℕ) (payloads0 : Array ByteArray)
      (foldedQueries0 : Array (GoldilocksExt5 × GoldilocksExt5)) (shiftRand0 : GoldilocksExt5)
      (c0s c2s : Fin 3 → GoldilocksExt5) (nonce : Goldilocks) (tPow : V7Challenger) (dPow : Digest64)
      (openedRows0 : Array (Array (Array ByteArray))) (siblings0 : Array Digest64),
      (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (cur1, r0) →
      cur1.readFrontExt5 = some (cur2, maskTarget) →
      let ch2 := observeTaggedWith H (ch0.observeDigest64 r0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      sampleChallengeExt5With H ch2 = some (ch3, zookRho) →
      sampleChallengeExt5With H ch3 = some (ch4, bg) →
      readOodSamplesWith H cur2 ch4 2 = some (cur3, ch5, baseOods) →
      sampleChallengeExt5With H ch5 = some (ch6, combRand) →
      runSumcheckRoundsWith H cur3 ch6 claim0 3 = some (c1, t1, claim1, roundAlphas) →
      (∃ (curs : Fin 4 → TwoCursor) (chs : Fin 4 → V7Challenger) (sigmas : Fin 4 → GoldilocksExt5),
        curs 0 = cur3 ∧ chs 0 = ch6 ∧ sigmas 0 = claim0 ∧
        ∀ j : Fin 3, ∃ cMid,
          (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
          cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
          sampleChallengeExt5With H
            (observeTaggedWith H (chs j.castSucc) .whirSumcheck (encodeSumcheckRound (c0s j) (c2s j))) =
              some (chs j.succ, roundAlphas[j.val]!)) →
      c1.readFrontDigest64 = some (c2, root1) →
      readOodSamplesWith H c2 (t1.observeDigest64 root1) 2 = some (c3, t3, oods1) →
      c3.readFrontBase = some (c4, nonce) →
      powDigestWith H t3 nonce = (tPow, dPow) →
      t4 = tPow.observeDigest64 dPow →
      sampleQueryIndicesWith H t4 ctx.logLeaves0 ctx.rc0.numQueries = some (t5, queries0) →
      readAndVerifyPrunedOpeningWith H c4 r0 ctx.logLeaves0 queries0
        ((ctx.p.numCols + 5) * 8 * 8) ctx.p.zkSaltBytes ctx.p.mode.leafDomain = some (c5, payloads0) →
      (prunedMmcs (whirMerkleHasherWith H ctx.p.mode.leafDomain)).verifyMultiBatch r0
        #[{ width := 1, logHeight := ctx.logLeaves0 }] queries0 openedRows0 ⟨siblings0⟩ = true →
      (∀ i (_hi : i < queries0.size), ∃ lf salt,
        openedRows0[i]? = some #[#[lf]] ∧ lf = payloads0[i]! ++ salt ∧
        payloads0[i]!.size = (ctx.p.numCols + 5) * 8 * 8 ∧ salt.size = ctx.p.zkSaltBytes) →
      sampleChallengeExt5With H t5 = some (t6, shiftRand0) →
      GoldilocksExt5.toModel claimAfter0 =
        GoldilocksExt5.toModel claim1 +
        (∑ i : Fin oods1.size, (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) *
          GoldilocksExt5.toModel oods1[i.val].2) +
        (∑ j : Fin foldedQueries0.size, (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
          GoldilocksExt5.toModel foldedQueries0[j.val].2) →
      round0TranscriptKeysInDb D ch0.state r0 (some maskTarget) (baseOods[0]!).2 (baseOods[1]!).2
        c0s c2s root1 (oods1[0]!).2 (oods1[1]!).2 nonce ∧
      round0MerkleKeysInDb D ctx.p.mode.leafDomain ctx.logLeaves0 queries0 openedRows0 siblings0 ∧
      round1EntryClaim ctx D combRand (baseOods[0]!).1 (baseOods[1]!).1
        roundAlphas[0]! roundAlphas[1]! roundAlphas[2]! root1 (oods1[0]!).1 (oods1[1]!).1
        foldedQueries0 shiftRand0 claimAfter0

/-- **Unified Hash-Only Transparent Forgery Event (`WhirForgeTransparent`):**
executable `verifyTransparentMultiWith (whirOracleOfDb s.2)` accepts on `proofOf s`, yet NO valid
committed transparent opening exists in `s.2` for `(evalPointArr, targetsArr, root0)`! -/
def WhirForgeTransparent {W : Type*} (ctx : WhirQromCtx)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    (s : COState (WhirQromX × W) WhirQromX WhirQromY) : Prop :=
  ∃ root0 : Digest64,
    proofRoot0 (proofOf s) = some root0 ∧
    WhirCommittedRunTransparent ctx s.2 (proofOf s) ∧
    ¬ ExistsValidWhirOpeningTransparent s.2 ctx.p ctx.rc0 ctx.evalPointArr ctx.targetsArr root0

/-- **Unified Hash-Only ZK Forgery Event (`WhirForgeZk`):**
executable `verifyZkMultiWith (whirOracleOfDb s.2)` accepts on `proofOf s`, yet NO valid
committed MSB-blinded opening exists in `s.2` for `(evalPointArr, targetsArr, root0)`! -/
def WhirForgeZk {W : Type*} (ctx : WhirQromCtx)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    (s : COState (WhirQromX × W) WhirQromX WhirQromY) : Prop :=
  ∃ root0 : Digest64,
    proofRoot0 (proofOf s) = some root0 ∧
    WhirCommittedRunZk ctx s.2 (proofOf s) ∧
    ¬ ExistsValidWhirOpeningZk s.2 ctx.p ctx.rc0 ctx.evalPointArr ctx.targetsArr root0

/-! ## 4. Shared Round-0 Core Causal Reduction (`whirRound0Core_implies_batchedOpening`) -/

/-- **Shared Round-0 Core Causal Reduction (runs identically for Transparent and ZK modes!):**
Given `¬ WhirDbBad ctx D`, a valid `r1 : R1State` already aligned in `D` (`dbR1OfSt ctx D st1 = some r1`,
`ChMeta chAfterR1 1 st1 ByteArray.empty`), exact `claim0` matching `r2.claim0`, and the Round-0
execution extracted from `verifyWhirCoreWith (whirOracleOfDb D) = true` plus recorded Round-0
keys and Round-1 entry claim:
derives a Round-0 combined codeword `P₀ : Fp5Model[X]` (`P₀.degree < ctx.rc0.cert.d`) agreeing with
`dbRound0Word ctx D r1` on `B₀ ⊆ cosetDom0` (`ctx.rc0.cert.thrLo ≤ B₀.card`) whose multilinear
evaluation at `ctx.evalPt` equals `r1.batchedClaim ctx`! -/
private theorem whirRound0Core_implies_batchedOpening
    {ctx : WhirQromCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBad ctx D)
    {st1 : Digest64} {r1 : R1State} (hr1Db : dbR1OfSt ctx D st1 = some r1)
    {chAfterR1 : V7Challenger} (hm1 : ChMeta chAfterR1 1 st1 ByteArray.empty)
    {curOod0 curCore : TwoCursor} {chAfterOod0 chCore : V7Challenger}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)} {combRand claim0 : GoldilocksExt5}
    (hoods0 : readOodSamplesWith (whirOracleOfDb D) curOod0 chAfterR1 2 =
      some (curCore, chAfterOod0, baseOods))
    (hbo0 : (baseOods[0]!).1 = r1.ood0Pt0) (hbo1 : (baseOods[1]!).1 = r1.ood0Pt1)
    (hcomb : sampleChallengeExt5With (whirOracleOfDb D) chAfterOod0 = some (chCore, combRand))
    (hclaim0 : GoldilocksExt5.toModel claim0 =
      r1.batchedClaim ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2)
    {c2 c3 : TwoCursor} {t1 t3 t4 t5 t6 : V7Challenger}
    {claim1 claimAfter0 : GoldilocksExt5} {roundAlphas : Array GoldilocksExt5}
    {root1 : Digest64} {oods1 : Array (GoldilocksExt5 × GoldilocksExt5)}
    {queries0 : Array ℕ}
    {foldedQueries0 : Array (GoldilocksExt5 × GoldilocksExt5)} {shiftRand0 : GoldilocksExt5}
    {c0s c2s : Fin 3 → GoldilocksExt5} {nonce : Goldilocks} {tPow : V7Challenger} {dPow : Digest64}
    (hscExt : ∃ (curs : Fin 4 → TwoCursor) (chs : Fin 4 → V7Challenger) (sigmas : Fin 4 → GoldilocksExt5),
      curs 0 = curCore ∧ chs 0 = chCore ∧ chs (Fin.last 3) = t1 ∧
      sigmas 0 = claim0 ∧ sigmas (Fin.last 3) = claim1 ∧
      roundAlphas.size = 3 ∧
      ∀ j : Fin 3, ∃ cMid,
        (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
        cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
        sampleChallengeExt5With (whirOracleOfDb D)
          (observeTaggedWith (whirOracleOfDb D) (chs j.castSucc) .whirSumcheck
            (encodeSumcheckRound (c0s j) (c2s j))) =
            some (chs j.succ, roundAlphas[j.val]!) ∧
        sigmas j.succ = sumcheckEvalDeg2 (c0s j)
          (sumcheckRecoverC1 (sigmas j.castSucc) (c0s j) (c2s j)) (c2s j) roundAlphas[j.val]!)
    (hoods1 : readOodSamplesWith (whirOracleOfDb D) c2 (t1.observeDigest64 root1) 2 =
      some (c3, t3, oods1))
    (hpowDig : powDigestWith (whirOracleOfDb D) t3 nonce = (tPow, dPow))
    (hpowChk : checkPowDigest ctx.rc0.qpow dPow = true)
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hqs : sampleQueryIndicesWith (whirOracleOfDb D) t4 ctx.logLeaves0 ctx.rc0.numQueries =
      some (t5, queries0))
    (hqsLt : ∀ i (hi : i < queries0.size), queries0[i]'hi < 2 ^ ctx.logLeaves0)
    (hshift : sampleChallengeExt5With (whirOracleOfDb D) t5 = some (t6, shiftRand0))
    (hfqSz : foldedQueries0.size = queries0.size)
    (hfqAlign : ∀ (i : Fin queries0.size),
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨queries0[i.val], hqsLt i.val i.isLt⟩
      let w₀ := dbRound0Word ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (foldedQueries0[i.val]'(by omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (foldedQueries0[i.val]'(by omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)
    (hclaimAfter : GoldilocksExt5.toModel claimAfter0 =
      GoldilocksExt5.toModel claim1 +
      (∑ i : Fin oods1.size, (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) *
        GoldilocksExt5.toModel oods1[i.val].2) +
      (∑ j : Fin foldedQueries0.size, (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
        GoldilocksExt5.toModel foldedQueries0[j.val].2))
    (hRecKeys : round0TranscriptRestKeysInDb D st1 (baseOods[0]!).2 (baseOods[1]!).2
      c0s c2s root1 (oods1[0]!).2 (oods1[1]!).2 nonce)
    (hR1 : round1EntryClaim ctx D combRand (baseOods[0]!).1 (baseOods[1]!).1
      roundAlphas[0]! roundAlphas[1]! roundAlphas[2]! root1 (oods1[0]!).1 (oods1[1]!).1
      foldedQueries0 shiftRand0 claimAfter0) :
    ∃ (P₀ : Fp5Model[X]) (B₀ : Finset Fp5Model),
      P₀.degree < ctx.rc0.cert.d ∧
      B₀ ⊆ cosetDom0 ctx.logDom0 ctx.logLeaves0 ∧
      ctx.rc0.cert.thrLo ≤ B₀.card ∧
      (∀ x ∈ B₀, dbRound0Word ctx D r1 x = P₀.eval x) ∧
      r1.batchedClaim ctx = Multilinear.mleEval (polyTable ctx.m0 P₀) ctx.evalPt := by
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAt ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  set H := whirOracleOfDb D
  obtain ⟨w, hK⟩ := hRecKeys
  -- === Round 2: baseOods observations + combRand ===
  obtain ⟨hboSz, chs0_1, _, chs0_2, h010, h020, h02L, _, _, h01st, h02st⟩ :=
    readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  -- `chs0_1 2 = chs0_2 0` has `ChMeta _ 1 st1 empty`
  have hm1_1 : ChMeta (chs0_1 1) 1 st1 ByteArray.empty := by
    have hfl : chFlushWith H (chs0_1 0) = chs0_1 0 := by
      rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
    have hst := h01st 0
    change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl, h010]; exact hm1) hst
  have hm1_2 : ChMeta (chs0_2 0) 1 st1 ByteArray.empty := by
    rw [h020]
    have hfl : chFlushWith H (chs0_1 1) = chs0_1 1 := by unfold chFlushWith; simp [hm1_1.2.2.2.2]
    have hst := h01st 1
    change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hst
    exact sampleChallengeExt5With_meta (by rw [hfl]; exact hm1_1) hst
  obtain ⟨yO00, hyO00⟩ := Option.isSome_iff_exists.mp hK.hO00S
  obtain ⟨yO01, hyO01⟩ := Option.isSome_iff_exists.mp hK.hO01S
  have hdO00 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]!).2) = yO00 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hyO00
  have hdO01 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]!).2) = yO01 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hyO01
  have hm_ood0_1 : ChMeta (chs0_2 1) 1 st1 (digest64Bytes (yO00 0)) := by
    have hst0 := (h02st 0).2
    change chs0_2 1 = observeTaggedWith H (chs0_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[0]'(by omega)).2) at hst0
    rw [← hbo0E] at hst0
    rw [hst0]; unfold observeTaggedWith; rw [hdO00]
    exact observeDigest64_meta_empty hm1_2 (yO00 0)
  have hm_ood0_2 : ChMeta chAfterOod0 1 st1 (digest64PairBytes (yO00 0) (yO01 0)) := by
    have hst1 := (h02st 1).2
    change chs0_2 (Fin.last 2) = observeTaggedWith H (chs0_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (baseOods[1]'(by omega)).2) at hst1
    rw [← hbo1E] at hst1
    rw [← h02L, hst1]
    unfold observeTaggedWith; rw [hdO01]
    exact observeDigest64_meta_one hm_ood0_1 (yO01 0)
  have hdO00V : w.dO00 = yO00 0 := hK.hdO00R.trans hdO00
  have hdO01V : w.dO01 = yO01 0 := hK.hdO01R.trans hdO01
  have hA2S' : (D (absorb2Key 2 st1 (yO00 0) (yO01 0))).isSome := hdO00V ▸ hdO01V ▸ hK.hA2S
  obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.mp hA2S'
  have hst2Eq : H.hashBytes .whirAbsorb (absorbMsg 2 st1 (digest64PairBytes (yO00 0) (yO01 0))) = y2 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64Pair_size_le 2 st1 _ _) hy2
  have hst2V : w.st2 = y2 0 := (hK.hst2R.trans (by rw [hdO00V, hdO01V])).trans hst2Eq
  obtain ⟨hmFl2, hal2⟩ := chFlushWith_aligned_1to6 hNoCol hm_ood0_2
    (by rw [digest64PairBytes_size]; decide) (by decide)
    (absorbMsg_digest64Pair_size_le 2 st1 _ _) hy2
  have hm2 : ChMeta chCore 2 (y2 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl2 hcomb
  -- Extract `¬ whirR2BadAt`
  have hPreO00 := dbPreimageExt5_of_noCol hNoCol hyO00
  have hPreO01 := dbPreimageExt5_of_noCol hNoCol hyO01
  have hNoR2 : ¬ whirR2BadAt ctx D st1 (digest64PairBytes (yO00 0) (yO01 0)) y2 := fun hbad =>
    hNoKey _ y2 hy2 (Or.inl ⟨_, 2, st1, digest64PairBytes (yO00 0) (yO01 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inl ⟨rfl, hbad⟩)⟩)
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => y2 i.succ)
      (combRandBad (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
        ctx.evalPt (r1.batchedClaim ctx)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)) := fun hh =>
    hNoR2 ⟨yO00 0, yO01 0, r1, (baseOods[0]!).2, (baseOods[1]!).2,
      decodeDigest64Pair_eq _ _, hr1Db, hPreO00, hPreO01, hh⟩
  obtain ⟨p2, x2, hsc2, hNoCombBad'⟩ := xofHit1_not_elim hNoHit2
  have hcombEq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hcomb).1
  have hNoCombBad : ¬ combRandBad
      (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
      ctx.evalPt (r1.batchedClaim ctx)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel (baseOods[0]!).2)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel (baseOods[1]!).2)
      (GoldilocksExt5.toModel combRand) := by
    rw [hcombEq]; exact hNoCombBad'
  let r2 : R2State := ⟨r1, (baseOods[0]!).2, (baseOods[1]!).2, combRand⟩
  have hr2Db : dbR2OfSt ctx D (y2 0) = some r2 :=
    dbR2OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hy2) hr1Db hPreO00 hPreO01 (hcombEq ▸ hsc2)
  have hr2Cl : r2.claim0 ctx = GoldilocksExt5.toModel claim0 := by
    unfold R2State.claim0; dsimp only [r2]; rw [hclaim0]
  -- === Rounds 3, 4, 5: 3 sumcheck steps ===
  obtain ⟨_, chsSc, sigmasSc, _, hchSc0, hchScL, hsig0, hsigL, halSz, hscStep⟩ := hscExt
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := hscStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := hscStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := hscStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (chsSc 0) .whirSumcheck (encodeSumcheckRound (c0s 0) (c2s 0))) =
    some (chsSc 1, roundAlphas[0]!) at hsc0_s
  change sigmasSc 1 = sumcheckEvalDeg2 (c0s 0)
    (sumcheckRecoverC1 (sigmasSc 0) (c0s 0) (c2s 0)) (c2s 0) roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (chsSc 1) .whirSumcheck (encodeSumcheckRound (c0s 1) (c2s 1))) =
    some (chsSc 2, roundAlphas[1]!) at hsc1_s
  change sigmasSc 2 = sumcheckEvalDeg2 (c0s 1)
    (sumcheckRecoverC1 (sigmasSc 1) (c0s 1) (c2s 1)) (c2s 1) roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (chsSc 2) .whirSumcheck (encodeSumcheckRound (c0s 2) (c2s 2))) =
    some (chsSc (Fin.last 3), roundAlphas[2]!) at hsc2_s
  change sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (c0s 2)
    (sumcheckRecoverC1 (sigmasSc 2) (c0s 2) (c2s 2)) (c2s 2) roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  -- Round 3 (step 0)
  obtain ⟨yS0, hyS0⟩ := Option.isSome_iff_exists.mp hK.hS0S
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (c0s 0) (c2s 0)) = yS0 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hyS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hyS0
  have hdS0V : w.dS0 = yS0 0 := hK.hdS0R.trans hdS0
  have hA3S' : (D (absorb1Key 3 (y2 0) (yS0 0))).isSome := hst2V ▸ hdS0V ▸ hK.hA3S
  obtain ⟨y3, hy3⟩ := Option.isSome_iff_exists.mp hA3S'
  have hst3Eq : H.hashBytes .whirAbsorb (absorbMsg 3 (y2 0) (digest64Bytes (yS0 0))) = y3 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le 3 _ _) hy3
  have hst3V : w.st3 = y3 0 := (hK.hst3R.trans (by rw [hst2V, hdS0V])).trans hst3Eq
  have hm_sc0 : ChMeta (observeTaggedWith H chCore .whirSumcheck (encodeSumcheckRound (c0s 0) (c2s 0)))
      2 (y2 0) (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hm2 (yS0 0)
  obtain ⟨hmFl3, hal3⟩ := chFlushWith_aligned_1to6 hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 3 _ _) hy3
  have hm3 : ChMeta (chsSc 1) 3 (y3 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl3 hsc0_s
  have hNoR3 : ¬ whirR3BadAt ctx D (y2 0) (digest64Bytes (yS0 0)) y3 := fun hb =>
    hNoKey _ y3 hy3 (Or.inl ⟨_, 3, y2 0, digest64Bytes (yS0 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))⟩)
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => y3 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 2) ((ctx.rc0.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord (dbRound0Word ctx D r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord (dbRound0Word ctx D r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2)
        (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
        (fun P => polyTable (ctx.m1 + 3) P)
        (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
          (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1))
        (r2.claim0 ctx) (GoldilocksExt5.toModel (c0s 0)) (GoldilocksExt5.toModel (c2s 0)) α0M :=
    fun hh => hNoR3 ⟨yS0 0, r2, c0s 0, c2s 0, decodeDigest64_digest64Bytes _, hr2Db, hPreS0, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc0_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 2) ((ctx.rc0.cert.thrLo + 1) / 2)
        (evenWord (dbRound0Word ctx D r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord (dbRound0Word ctx D r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel roundAlphas[0]!) ∨
      scStepBad (m := ctx.m1 + 2)
        (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
        (fun P => polyTable (ctx.m1 + 3) P)
        (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
          (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1))
        (r2.claim0 ctx) (GoldilocksExt5.toModel (c0s 0)) (GoldilocksExt5.toModel (c2s 0))
        (GoldilocksExt5.toModel roundAlphas[0]!)) := by
    have : (ctx.rc0.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = (ctx.rc0.cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad3'
  let r3 : R3State := ⟨r2, c0s 0, c2s 0, roundAlphas[0]!⟩
  have hr3Db : dbR3OfSt ctx D (y3 0) = some r3 :=
    dbR3OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hy3) hr2Db hPreS0 (hα0Eq ▸ hsc3)
  have hr3Cl : r3.claim1 ctx = GoldilocksExt5.toModel (sigmasSc 1) := by
    unfold R3State.claim1; dsimp only [r3]; rw [hr2Cl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Round 4 (step 1)
  obtain ⟨yS1, hyS1⟩ := Option.isSome_iff_exists.mp hK.hS1S
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (c0s 1) (c2s 1)) = yS1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hyS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hyS1
  have hdS1V : w.dS1 = yS1 0 := hK.hdS1R.trans hdS1
  have hA4S' : (D (absorb1Key 4 (y3 0) (yS1 0))).isSome := hst3V ▸ hdS1V ▸ hK.hA4S
  obtain ⟨y4, hy4⟩ := Option.isSome_iff_exists.mp hA4S'
  have hst4Eq : H.hashBytes .whirAbsorb (absorbMsg 4 (y3 0) (digest64Bytes (yS1 0))) = y4 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le 4 _ _) hy4
  have hst4V : w.st4 = y4 0 := (hK.hst4R.trans (by rw [hst3V, hdS1V])).trans hst4Eq
  have hm_sc1 : ChMeta (observeTaggedWith H (chsSc 1) .whirSumcheck (encodeSumcheckRound (c0s 1) (c2s 1)))
      3 (y3 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm3 (yS1 0)
  obtain ⟨hmFl4, hal4⟩ := chFlushWith_aligned_1to6 hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 4 _ _) hy4
  have hm4 : ChMeta (chsSc 2) 4 (y4 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl4 hsc1_s
  have hNoR4 : ¬ whirR4BadAt ctx D (y3 0) (digest64Bytes (yS1 0)) y4 := fun hb =>
    hNoKey _ y4 hy4 (Or.inl ⟨_, 4, y3 0, digest64Bytes (yS1 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))⟩)
  let w₀ := dbRound0Word ctx D r1
  let α0M := GoldilocksExt5.toModel roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
  let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
    ctx.rc0.cert.d ctx.rc0.cert.thrLo w₀
  let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
    (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1)
  let wt1 := foldFirst α0M wt0
  have hNoHit4 : ¬ xofHit1 (xofWords fun i : Fin 24 => y4 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 4) ((ctx.rc0.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1 ctx) (GoldilocksExt5.toModel (c0s 1)) (GoldilocksExt5.toModel (c2s 1)) α1M :=
    fun hh => hNoR4 ⟨yS1 0, r3, c0s 1, c2s 1, decodeDigest64_digest64Bytes _, hr3Db, hPreS1, hh⟩
  obtain ⟨p4, x4, hsc4, hNoBad4'⟩ := xofHit1_not_elim hNoHit4
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4 hsc1_s).1
  have hNoBad4 : ¬ (lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 4) ((ctx.rc0.cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel roundAlphas[1]!) ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1 ctx) (GoldilocksExt5.toModel (c0s 1)) (GoldilocksExt5.toModel (c2s 1))
        (GoldilocksExt5.toModel roundAlphas[1]!)) := by
    have : (ctx.rc0.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = (ctx.rc0.cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad4'
  let r4 : R4State := ⟨r3, c0s 1, c2s 1, roundAlphas[1]!⟩
  have hr4Db : dbR4OfSt ctx D (y4 0) = some r4 :=
    dbR4OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hy4) hr3Db hPreS1 (hα1Eq ▸ hsc4)
  have hr4Cl : r4.claim2 ctx = GoldilocksExt5.toModel (sigmasSc 2) := by
    unfold R4State.claim2; dsimp only [r4]; rw [hr3Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Round 5 (step 2)
  obtain ⟨yS2, hyS2⟩ := Option.isSome_iff_exists.mp hK.hS2S
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (c0s 2) (c2s 2)) = yS2 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hyS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hyS2
  have hdS2V : w.dS2 = yS2 0 := hK.hdS2R.trans hdS2
  have hA5S' : (D (absorb1Key 5 (y4 0) (yS2 0))).isSome := hst4V ▸ hdS2V ▸ hK.hA5S
  obtain ⟨y5, hy5⟩ := Option.isSome_iff_exists.mp hA5S'
  have hst5Eq : H.hashBytes .whirAbsorb (absorbMsg 5 (y4 0) (digest64Bytes (yS2 0))) = y5 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le 5 _ _) hy5
  have hst5V : w.st5 = y5 0 := (hK.hst5R.trans (by rw [hst4V, hdS2V])).trans hst5Eq
  have hm_sc2 : ChMeta (observeTaggedWith H (chsSc 2) .whirSumcheck (encodeSumcheckRound (c0s 2) (c2s 2)))
      4 (y4 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm4 (yS2 0)
  obtain ⟨hmFl5, hal5⟩ := chFlushWith_aligned_1to6 hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 5 _ _) hy5
  have hm5 : ChMeta t1 5 (y5 0) ByteArray.empty := by
    rw [← hchScL]; exact sampleChallengeExt5With_meta hmFl5 hsc2_s
  have hNoR5 : ¬ whirR5BadAt ctx D (y4 0) (digest64Bytes (yS2 0)) y5 := fun hb =>
    hNoKey _ y5 hy5 (Or.inl ⟨_, 5, y4 0, digest64Bytes (yS2 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))))⟩)
  let α1M := GoldilocksExt5.toModel roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
  let wt2 := foldFirst α1M wt1
  have hNoHit5 : ¬ xofHit1 (xofWords fun i : Fin 24 => y5 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 8) ((ctx.rc0.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2 ctx) (GoldilocksExt5.toModel (c0s 2)) (GoldilocksExt5.toModel (c2s 2)) α2M :=
    fun hh => hNoR5 ⟨yS2 0, r4, c0s 2, c2s 2, decodeDigest64_digest64Bytes _, hr4Db, hPreS2, hh⟩
  obtain ⟨p5, x5, hsc5, hNoBad5'⟩ := xofHit1_not_elim hNoHit5
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal5 hsc5 hsc2_s).1
  have hNoBad5 : ¬ (lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 8) ((ctx.rc0.cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (GoldilocksExt5.toModel roundAlphas[2]!) ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2 ctx) (GoldilocksExt5.toModel (c0s 2)) (GoldilocksExt5.toModel (c2s 2))
        (GoldilocksExt5.toModel roundAlphas[2]!)) := by
    have : (ctx.rc0.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = (ctx.rc0.cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad5'
  let r5 : R5State := ⟨r4, c0s 2, c2s 2, roundAlphas[2]!⟩
  have hr5Db : dbR5OfSt ctx D (y5 0) = some r5 :=
    dbR5OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hy5) hr4Db hPreS2 (hα2Eq ▸ hsc5)
  have hr5Cl : r5.claim3 ctx = GoldilocksExt5.toModel claim1 := by
    unfold R5State.claim3; dsimp only [r5]
    rw [hr4Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Round 6: root1 + oods1 ===
  obtain ⟨ho1Sz, chs1_1, _, chs1_2, h110, h120, h12L, _, _, h11st, h12st⟩ :=
    readOodSamplesWith_extract hoods1
  have ho10E : oods1[0]! = oods1[0]'(by omega) := getElem!_pos oods1 0 (by omega)
  have ho11E : oods1[1]! = oods1[1]'(by omega) := getElem!_pos oods1 1 (by omega)
  have hA6S' : (D (absorb1Key 6 (y5 0) root1)).isSome := hst5V ▸ hK.hA6S
  obtain ⟨y6, hy6⟩ := Option.isSome_iff_exists.mp hA6S'
  have hst6Eq : H.hashBytes .whirAbsorb (absorbMsg 6 (y5 0) (digest64Bytes root1)) = y6 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le 6 _ _) hy6
  have hst6V : w.st6 = y6 0 := (hK.hst6R.trans (by rw [hst5V])).trans hst6Eq
  have hm_r1 : ChMeta (chs1_1 0) 5 (y5 0) (digest64Bytes root1) := by
    rw [h110]; exact observeDigest64_meta_empty hm5 root1
  obtain ⟨hmFl6, hal6⟩ := chFlushWith_aligned_1to6 hNoCol hm_r1
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 6 _ _) hy6
  have hNoR6 : ¬ whirR6BadAt ctx D (digest64Bytes root1) y6 := fun hb =>
    hNoKey _ y6 hy6 (Or.inl ⟨_, 6, y5 0, digest64Bytes root1, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))))⟩)
  have hNoHit6 : ¬ xofHit2 (xofWords fun i : Fin 24 => y6 i.succ)
      (fun z0 => ∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
        ∃ P₂ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoR6 ⟨root1, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p6a, z10', p6b, z11', hsc6a, hsc6c, hsc6, hNoOod1Col, _⟩ := xofHit2_not_elim hNoHit6
  have hs10 := h11st 0
  change sampleChallengeExt5With H (chs1_1 0) = some (chs1_1 1, (oods1[0]'(by omega)).1) at hs10
  rw [← ho10E] at hs10
  obtain ⟨hz10Eq, hal6b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal6 hsc6a hs10
  have hfl6_1 : chFlushWith H (chs1_1 1) = chs1_1 1 := by
    have hm6a := sampleChallengeExt5With_meta hmFl6 hs10
    unfold chFlushWith; simp [hm6a.2.2.2.2]
  have hs11 := h11st 1
  change sampleChallengeExt5With H (chs1_1 1) = some (chs1_1 (Fin.last 2), (oods1[1]'(by omega)).1) at hs11
  rw [← ho11E] at hs11
  have hz11Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl6_1]) hsc6c hs11).1
  have hOod1Uniq : ∀ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
      ∀ P₂ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
        P₁.eval (GoldilocksExt5.toModel (oods1[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (oods1[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOod1Col ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz10Eq]; exact hev⟩
  let r6 : R6State := ⟨r5, root1, (oods1[0]!).1, (oods1[1]!).1⟩
  have hr6Db : dbR6OfSt ctx D (y6 0) = some r6 :=
    dbR6OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hy6) hr5Db (hz10Eq ▸ hz11Eq ▸ hsc6)
  have hm6_1 : ChMeta (chs1_1 1) 6 (y6 0) ByteArray.empty :=
    sampleChallengeExt5With_meta hmFl6 hs10
  have hm6_2 : ChMeta (chs1_2 0) 6 (y6 0) ByteArray.empty := by
    rw [h120]; exact sampleChallengeExt5With_meta (by rw [hfl6_1]; exact hm6_1) hs11
  -- === Round 7 & 8: oods1 observations + PoW + queries0 + shiftRand0 ===
  obtain ⟨yO10, hyO10⟩ := Option.isSome_iff_exists.mp hK.hO10S
  obtain ⟨yO11, hyO11⟩ := Option.isSome_iff_exists.mp hK.hO11S
  have hdO10 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (oods1[0]!).2) = yO10 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hyO10
  have hdO11 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (oods1[1]!).2) = yO11 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hyO11
  have hPreO10 := dbPreimageExt5_of_noCol hNoCol hyO10
  have hPreO11 := dbPreimageExt5_of_noCol hNoCol hyO11
  have hm_ood1_1 : ChMeta (chs1_2 1) 6 (y6 0) (digest64Bytes (yO10 0)) := by
    have hst0 := (h12st 0).2
    change chs1_2 1 = observeTaggedWith H (chs1_2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (oods1[0]'(by omega)).2) at hst0
    rw [← ho10E] at hst0
    rw [hst0]; unfold observeTaggedWith; rw [hdO10]
    exact observeDigest64_meta_empty hm6_2 (yO10 0)
  have hm_ood1_2 : ChMeta t3 6 (y6 0) (digest64PairBytes (yO10 0) (yO11 0)) := by
    have hst1 := (h12st 1).2
    change chs1_2 (Fin.last 2) = observeTaggedWith H (chs1_2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (oods1[1]'(by omega)).2) at hst1
    rw [← ho11E] at hst1
    rw [← h12L, hst1]
    unfold observeTaggedWith; rw [hdO11]
    exact observeDigest64_meta_one hm_ood1_1 (yO11 0)
  have hdO10V : w.dO10 = yO10 0 := hK.hdO10R.trans hdO10
  have hdO11V : w.dO11 = yO11 0 := hK.hdO11R.trans hdO11
  have hA7S' : (D (absorb2Key 7 (y6 0) (yO10 0) (yO11 0))).isSome := hst6V ▸ hdO10V ▸ hdO11V ▸ hK.hA7S
  obtain ⟨y7, hy7⟩ := Option.isSome_iff_exists.mp hA7S'
  have hst7Eq : H.hashBytes .whirAbsorb (absorbMsg 7 (y6 0) (digest64PairBytes (yO10 0) (yO11 0))) = y7 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64Pair_size_le 7 _ _ _) hy7
  have hst7V : w.st7 = y7 0 := (hK.hst7R.trans (by rw [hst6V, hdO10V, hdO11V])).trans hst7Eq
  obtain ⟨hmFl7, _, _, _⟩ := chFlushWith_meta hm_ood1_2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le 7 _ _ _) hy7
  have hPowS' : (D (powKey nonce.val (y7 0))).isSome := hst7V ▸ hK.hPowS
  obtain ⟨yPow, hyPow⟩ := Option.isSome_iff_exists.mp hPowS'
  have hdPowEq : H.hashBytes .whirPow (powMsg nonce.val (y7 0)) = yPow 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) hyPow
  have hdPowV : w.dPow = yPow 0 := (hK.hdPowR.trans (by rw [hst7V])).trans hdPowEq
  have hpowUnp : tPow = chFlushWith H t3 ∧ dPow = yPow 0 :=
    powDigestWith_unp hpowDig hmFl7.2.2.2.1 hdPowEq
  have hA8S' : (D (absorb1Key 8 (y7 0) (yPow 0))).isSome := hst7V ▸ hdPowV ▸ hK.hA8S
  obtain ⟨y8, hy8⟩ := Option.isSome_iff_exists.mp hA8S'
  have hm_t4 : ChMeta t4 7 (y7 0) (digest64Bytes (yPow 0)) := by
    rw [ht4, hpowUnp.1, hpowUnp.2]; exact observeDigest64_meta_empty hmFl7 (yPow 0)
  obtain ⟨_, hal8⟩ := chFlushWith_aligned_8 hNoCol hm_t4 hy8 hyPow rfl
  have hq0Le192 : ctx.rc0.numQueries ≤ 192 := by have := hctx.q0Bound; omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal8 hctx.q0Pos hq0Le192 hqs
  let r7 : R7State := ⟨r6, (oods1[0]!).2, (oods1[1]!).2⟩
  have hr7Db : dbR7OfSt ctx D (y7 0) = some r7 :=
    dbR7OfSt_eq (dbAbsorbInfo_of_noCol hNoCol hy7) hr6Db hPreO10 hPreO11
  have hNoPow : ¬ whirPowBadAt ctx D (y7 0) yPow := fun hb =>
    hNoKey _ yPow hyPow (Or.inr ⟨_, nonce.val, y7 0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg], hb⟩)
  have hlogLt : ctx.logLeaves0 < 64 := by have := hctx.dom0Eq; have := hctx.dom0Le32; omega
  let wsPow := xofWords fun i : Fin 24 => yPow i.succ
  let qIdx : Fin ctx.rc0.numQueries → Fin (2 ^ ctx.logLeaves0) := fun j =>
    ⟨maskQueryWord ctx.logLeaves0 (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  have hqIdxEq : ∀ j : Fin ctx.rc0.numQueries,
      (⟨queries0[j.val]'(by omega), hqsLt j.val (by omega)⟩ : Fin (2 ^ ctx.logLeaves0)) =
        qIdx j := fun j => by
    apply Fin.ext; dsimp only [qIdx, maskQueryWord]
    exact hqVal j
  have hNoPowBody : ¬ ((checkPowDigest ctx.rc0.qpow (yPow 0) = true ∧
      ∀ j : Fin ctx.rc0.numQueries, qIdx j ∈ r8BadQuerySet ctx D r7) ∨
    xofHitAt wsPow ctx.rc0.numQueries fun srM =>
      let qPts : Fin ctx.rc0.numQueries → Fp5Model := fun j =>
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)
      let w₃ := foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      let qVals : Fin ctx.rc0.numQueries → Fp5Model := fun j => w₃ (qPts j)
      shiftBatchBad (dbRound1JohnsonList D ctx.pAct ctx.rc1 root1)
        (foldFirst (GoldilocksExt5.toModel roundAlphas[2]!) wt2) (r5.claim3 ctx)
        (GoldilocksExt5.toModel (oods1[0]!).1) (GoldilocksExt5.toModel (oods1[0]!).2)
        (GoldilocksExt5.toModel (oods1[1]!).1) (GoldilocksExt5.toModel (oods1[1]!).2)
        qPts qVals srM) := fun hb =>
    hNoPow ⟨hlogLt, hctx.q0Bound, r7, hr7Db, hb⟩
  have hNotAllInB : ¬ ∀ j : Fin ctx.rc0.numQueries, qIdx j ∈ r8BadQuerySet ctx D r7 := by
    intro hall; exact hNoPowBody (Or.inl ⟨hpowUnp.2 ▸ hpowChk, hall⟩)
  have hflT5 : chFlushWith H t5 = t5 := by
    unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p8, x8, hsc8, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc8 hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRound1JohnsonList D ctx.pAct ctx.rc1 root1)
      (foldFirst (GoldilocksExt5.toModel roundAlphas[2]!) wt2) (r5.claim3 ctx)
      (GoldilocksExt5.toModel (oods1[0]!).1) (GoldilocksExt5.toModel (oods1[0]!).2)
      (GoldilocksExt5.toModel (oods1[1]!).1) (GoldilocksExt5.toModel (oods1[1]!).2)
      (fun j => cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j))
      (fun j => foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
        (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)))
      (GoldilocksExt5.toModel shiftRand0) := by
    rw [hsrEq]; exact hNoShift'
  -- === BACKWARDS PEELING ===
  -- (i) Round-1 entry claim + `¬ shiftBatchBad`
  obtain ⟨P₁, hP₁L1, hR1Eq⟩ := hR1
  rw [hbo0, hbo1] at hR1Eq
  have hclA_exp : GoldilocksExt5.toModel claimAfter0 =
      r5.claim3 ctx +
      GoldilocksExt5.toModel shiftRand0 * GoldilocksExt5.toModel (oods1[0]!).2 +
      (GoldilocksExt5.toModel shiftRand0) ^ 2 * GoldilocksExt5.toModel (oods1[1]!).2 +
      ∑ j : Fin ctx.rc0.numQueries,
        (GoldilocksExt5.toModel shiftRand0) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
            (cosetRep3 ctx.logDom0 ctx.logLeaves0)
            (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)) := by
    rw [hclaimAfter, ← hr5Cl]
    have ho1Sum : ∑ i : Fin oods1.size,
        (GoldilocksExt5.toModel shiftRand0) ^ (1 + i.val) * GoldilocksExt5.toModel oods1[i.val].2 =
        GoldilocksExt5.toModel shiftRand0 * GoldilocksExt5.toModel (oods1[0]!).2 +
        (GoldilocksExt5.toModel shiftRand0) ^ 2 * GoldilocksExt5.toModel (oods1[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr ho1Sz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero,
        pow_one, ho10E, ho11E]
    have hfqSum : ∑ j : Fin foldedQueries0.size,
        (GoldilocksExt5.toModel shiftRand0) ^ (1 + oods1.size + j.val) *
          GoldilocksExt5.toModel foldedQueries0[j.val].2 =
        ∑ j : Fin ctx.rc0.numQueries,
          (GoldilocksExt5.toModel shiftRand0) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
              (cosetRep3 ctx.logDom0 ctx.logLeaves0)
              (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)) := by
      rw [← Equiv.sum_comp (finCongr (hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, ho1Sz]
      rw [halj]
    rw [ho1Sum, hfqSum]; ring
  have hR1_exp : GoldilocksExt5.toModel claimAfter0 =
      whirClaimSum (foldFirst (GoldilocksExt5.toModel roundAlphas[2]!) wt2) (polyTable ctx.m1 P₁) +
      GoldilocksExt5.toModel shiftRand0 * P₁.eval (GoldilocksExt5.toModel (oods1[0]!).1) +
      (GoldilocksExt5.toModel shiftRand0) ^ 2 * P₁.eval (GoldilocksExt5.toModel (oods1[1]!).1) +
      ∑ j : Fin ctx.rc0.numQueries,
        (GoldilocksExt5.toModel shiftRand0) ^ (3 + j.val) *
          P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)) := by
    rw [hR1Eq]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos foldedQueries0 j.val (by omega), hptj]
  have hShiftZero :
      (r5.claim3 ctx - whirClaimSum (foldFirst (GoldilocksExt5.toModel roundAlphas[2]!) wt2)
          (polyTable ctx.m1 P₁)) +
        GoldilocksExt5.toModel shiftRand0 *
          (GoldilocksExt5.toModel (oods1[0]!).2 - P₁.eval (GoldilocksExt5.toModel (oods1[0]!).1)) +
        (GoldilocksExt5.toModel shiftRand0) ^ 2 *
          (GoldilocksExt5.toModel (oods1[1]!).2 - P₁.eval (GoldilocksExt5.toModel (oods1[1]!).1)) +
        ∑ j : Fin ctx.rc0.numQueries,
          (GoldilocksExt5.toModel shiftRand0) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
                (cosetRep3 ctx.logDom0 ctx.logLeaves0)
                (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)) -
              P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j))) = 0 := by
    have hsub := sub_eq_zero.mpr (hclA_exp.symm.trans hR1_exp)
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hP1Match :
      r5.claim3 ctx = whirClaimSum (foldFirst (GoldilocksExt5.toModel roundAlphas[2]!) wt2)
        (polyTable ctx.m1 P₁) ∧
      GoldilocksExt5.toModel (oods1[0]!).2 = P₁.eval (GoldilocksExt5.toModel (oods1[0]!).1) ∧
      ∀ j : Fin ctx.rc0.numQueries,
        foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)) =
        P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne
      exact hNoShift ⟨P₁, hP₁L1, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  -- (ii) `r8BadQuerySet` + OOD uniqueness → `ctx.rc0.cert.thrLo ≤ 8 * G.card`
  let G : Finset (Fin (2 ^ ctx.logLeaves0)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
      (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
    P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)
  have hGcard : ctx.rc0.cert.thrLo ≤ 8 * G.card := by
    by_contra hlt
    push Not at hlt
    have hBeqG : r8BadQuerySet ctx D r7 = G :=
      r8BadQuerySet_eq_of_unique hP₁L1 hP1Match.2.1.symm
        (fun P hP hev => hOod1Uniq P hP P₁ hP₁L1 (hev.trans hP1Match.2.1)) hlt
    apply hNotAllInB; intro j
    rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1Match.2.2 j⟩
  -- (iii) 3-step folding reconstruction (`whir_three_fold_reconstruct`)
  have hP1Deg : P₁.degree < (ctx.rc0.cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hP₁L1).1
    have hdEq : ctx.rc0.cert.d / 8 = ctx.rc1.cert.d := by have := hctx.d0Div8; omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct hctx.dom0Eq hctx.dom0Le32 hctx.κ0Ge3
      hctx.sub1Ok hctx.sub2Ok hctx.sub3Ok w₀ α0M α1M (GoldilocksExt5.toModel roundAlphas[2]!)
      hP1Deg hGcard (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hFold3⟩
  · exact False.elim (hNoBad3 (Or.inl hL1))
  · exact False.elim (hNoBad4 (Or.inl hL2))
  · exact False.elim (hNoBad5 (Or.inl hL3))
  · have hP₀L0 : P₀ ∈ L₀ := by
      rw [mem_singleJohnsonList]
      refine ⟨hP₀Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hB₀Sub hx, hB₀Ag x hx⟩)⟩
    -- (iv) 3-step sumcheck peeling (`r = 5, 4, 3`)
    have hpt3 : polyTable ctx.m1 P₁ =
        foldFirst (GoldilocksExt5.toModel roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : r4.claim2 ctx = whirClaimSum wt2
        (foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P₀))) := by
      by_contra hne
      refine hNoBad5 (Or.inr ⟨P₀, hP₀L0, hne, ?_⟩)
      rw [← hpt3]; exact hP1Match.1
    have hCl1 : r3.claim1 ctx = whirClaimSum wt1
        (foldFirst α0M (polyTable (ctx.m1 + 3) P₀)) := by
      by_contra hne
      exact hNoBad4 (Or.inr ⟨P₀, hP₀L0, hne, hCl2⟩)
    have hCl0 : r2.claim0 ctx = whirClaimSum wt0 (polyTable (ctx.m1 + 3) P₀) := by
      by_contra hne
      exact hNoBad3 (Or.inr ⟨P₀, hP₀L0, hne, hCl1⟩)
    -- (v) `combRand` peeling (`r = 2`)
    have hP₀Deg2 : P₀.degree < (2 ^ ctx.m0 : ℕ) := by rwa [← hctx.d0Eq]
    have hwt0Exp := whirClaimSum_whirWeight0 ctx.evalPt (GoldilocksExt5.toModel combRand)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1) hP₀Deg2
    have hBatchedEq : r1.batchedClaim ctx =
        Multilinear.mleEval (polyTable ctx.m0 P₀) ctx.evalPt := by
      by_contra hne
      refine hNoCombBad ⟨P₀, hP₀L0, Or.inl hne, ?_⟩
      have hsub := sub_eq_zero.mpr (hCl0.trans hwt0Exp)
      dsimp only [R2State.claim0, r2] at hsub
      linear_combination hsub
    exact ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩

/-! ## 5. Genuine `run.hacc` Forgery-Implies-Bad Reductions (`Transparent` & `ZK`) -/

/-- **Genuine `run.hacc` Reduction (Transparent Mode):**
`WhirForgeTransparent ctx proofOf s → WhirDbBad ctx s.2`! -/
theorem whirForgeTransparent_implies_bad {W : Type*} {ctx : WhirQromCtx} (hctx : ctx.OK)
    (hmode : ctx.p.mode = .transparent)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    (s : COState (WhirQromX × W) WhirQromX WhirQromY)
    (hf : WhirForgeTransparent ctx proofOf s) :
    WhirDbBad ctx s.2 := by
  by_contra hNoBad
  obtain ⟨root0', hpr0, run, hNoOpen⟩ := hf
  have hNoCol : ¬ DbHasCollision whirObs s.2 := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, s.2 x = some y → ¬ whirKeyBadAt ctx s.2 x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  set D := s.2
  set H := whirOracleOfDb D
  -- (1) Unpack executable `verifyTransparentMultiWith_guards_full run.hacc`
  obtain ⟨_, _, hevalSz, htargSz, _, _, _, _, _,
    cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    hcur0, hr0Read, hgamma, hoods0, hcomb, hcl0Eq, hcore⟩ :=
    verifyTransparentMultiWith_guards_full run.hacc
  have hroot0Eq : root0 = root0' := by
    unfold proofRoot0 at hpr0; rw [← hcur0, hr0Read, Option.map_some] at hpr0
    exact Option.some.inj hpr0
  subst hroot0Eq
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromCtx.pAct; rw [hmode]
  have hq0p : ctx.p.queries[0]? = some ctx.rc0.numQueries := by rw [← hpActEq]; exact hctx.q0Eq
  -- (2) Unpack executable Round 0 via `verifyWhirCoreWith_round0_extract`
  obtain ⟨c1, c2, c3, c4, c5, t1, t3, t4, t5, t6, claim1, claimAfter0, roundAlphas,
    root1, oods1, queries0, payloads0, foldedQueries0, shiftRand0,
    hsc, hr1Read, hoods1, hpow, hqs, hopen, hfqSz, hfqProps, hshift, hclAfter⟩ :=
    verifyWhirCoreWith_round0_extract hctx.roundsGe2 hq0p hcore
  rw [hctx.ood2] at hoods0 hoods1
  rw [hctx.foldK3] at hsc hopen
  have hqpowNe : ctx.p.queryPowBits ≠ 0 := by
    have : ctx.p.queryPowBits = ctx.rc0.qpow := by rw [← hpActEq]; exact hctx.qpowEq
    have := hctx.qpowPos; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe hpow
  have hpowChk' : checkPowDigest ctx.rc0.qpow dPow = true := by
    rwa [show ctx.p.queryPowBits = ctx.rc0.qpow by rw [← hpActEq]; exact hctx.qpowEq] at hpowChk
  obtain ⟨halSz, cursSc, chsSc, sigmasSc, c0s, c2s, hcurSc0, _, hchSc0, hchScL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscExt : ∃ (curs : Fin 4 → TwoCursor) (chs : Fin 4 → V7Challenger) (sigmas : Fin 4 → GoldilocksExt5),
      curs 0 = cur2 ∧ chs 0 = ch4 ∧ chs (Fin.last 3) = t1 ∧
      sigmas 0 = claim0 ∧ sigmas (Fin.last 3) = claim1 ∧
      roundAlphas.size = 3 ∧
      ∀ j : Fin 3, ∃ cMid,
        (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
        cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
        sampleChallengeExt5With H
          (observeTaggedWith H (chs j.castSucc) .whirSumcheck (encodeSumcheckRound (c0s j) (c2s j))) =
            some (chs j.succ, roundAlphas[j.val]!) ∧
        sigmas j.succ = sumcheckEvalDeg2 (c0s j)
          (sumcheckRecoverC1 (sigmas j.castSucc) (c0s j) (c2s j)) (c2s j) roundAlphas[j.val]! := by
    refine ⟨cursSc, chsSc, sigmasSc, hcurSc0, hchSc0, hchScL, hsig0, hsigL, halSz, fun j => ?_⟩
    obtain ⟨cMid, h1, h2, h3, h4⟩ := hscStep j
    have haE : roundAlphas[j.val]'(by omega) = roundAlphas[j.val]! := (getElem!_pos roundAlphas j.val (by omega)).symm
    rw [haE] at h3 h4
    exact ⟨cMid, h1, h2, h3, h4⟩
  obtain ⟨_, hqsLt, _, openedRows0, siblings0, _, hrowProps, hvm⟩ :=
    readAndVerifyPrunedOpeningWith_extract hopen
  have hlogL0 : ctx.p.roundLeaves 0 = ctx.logLeaves0 := by unfold WhirQromCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.roundDomain 0 = ctx.logDom0 := by unfold WhirQromCtx.logDom0; rw [hpActEq]
  rw [hlogL0] at hqs hqsLt hopen hvm
  -- (3) Invoke `run.hDbAndR1` (all Round-0 keys in `D` + Round-1 entry claim)
  obtain ⟨hTrKeys, hMkKeys, hR1⟩ := run.hDbAndR1 cur1 cur2 ch2 ch3 ch4 claim0
    root0 batchGamma baseOods combRand c1 c2 c3 c4 c5 t1 t3 t4 t5 t6 claim1 claimAfter0
    roundAlphas root1 oods1 queries0 payloads0 foldedQueries0 shiftRand0 c0s c2s nonce tPow dPow
    openedRows0 siblings0 (by rw [← hcur0]; exact hr0Read) hgamma hoods0 hcomb hsc
    (by
      obtain ⟨curs, chs, sigmas, h1, h2, _, h4, _, _, h7⟩ := hscExt
      exact ⟨curs, chs, sigmas, h1, h2, h4, fun j => by
        obtain ⟨cMid, a, b, c, _⟩ := h7 j; exact ⟨cMid, a, b, c⟩⟩)
    hr1Read hoods1 hnonceRead hpowDig ht4Eq hqs
    (by simpa [whirRound0Cols] using hopen) hvm
    (fun i hi => by
      obtain ⟨lf, salt, a, b, c, d⟩ := hrowProps i hi
      exact ⟨lf, salt, a, b, by simpa [whirRound0Cols] using c, d⟩)
    hshift hclAfter
  -- (4) Round 1 causal alignment (`r = 1`: `batchGamma, ood0Pt0, ood0Pt1`)
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hm_r0 : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hA1S, hRestKeys⟩ := hTrKeys
  obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.mp hA1S
  have hst1Eq : H.hashBytes .whirAbsorb (absorbMsg 1 ch0.state (digest64Bytes root0)) = y1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le 1 _ _) hy1
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_1to6 hNoCol hm_r0
    (by rw [digest64Bytes_size]; decide) (by decide) (absorbMsg_digest64_size_le 1 _ _) hy1
  have hNoR1 : ¬ whirR1TransBad ctx D (digest64Bytes root0) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state, digest64Bytes root0, rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, Or.inl ⟨hmode, hb⟩⟩⟩)
  have hNoR1Body : ¬ (xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = none ∨
      xofHit1 (xofWords fun i : Fin 24 => y1 i.succ) fun γM =>
        colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
          (dbExtractTransCols D ctx.p root0) γM ∨
        colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
          (dbExtractTransCols D ctx.p root0) ctx.evalPt ctx.targets γM) := fun hb =>
    hNoR1 ⟨root0, decodeDigest64_digest64Bytes _, hb⟩
  obtain ⟨p1a, γ1, p1b, z00_1, p1c, z01_1, hsc1a, hsc1c, hsc1e, hsc1⟩ :=
    xofScanThreeExt5_of_ne_none (fun hn => hNoR1Body (Or.inl hn))
  obtain ⟨hγEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hgamma
  have hm1 : ChMeta ch2 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1b : chFlushWith H (chs0_1 0) = chs0_1 0 := by
    rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rw [hfl1b, h010]; exact hal1b) hsc1c hs00
  have hfl1c : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1b := sampleChallengeExt5With_meta (by rw [hfl1b, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1b.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1c]) hsc1e hs01).1
  let r1 : R1State := ⟨root0, none, none, batchGamma, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1OfSt ctx D (y1 0) = some r1 :=
    dbR1OfSt_eq_trans hmode (dbAbsorbInfo_of_noCol hNoCol hy1) (hγEq ▸ hz00Eq ▸ hz01Eq ▸ hsc1)
  have hNoColMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (dbExtractTransCols D ctx.p root0)
      (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1a, γ1, hsc1a, Or.inl (hγEq ▸ hb)⟩))
  have hNoColCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (dbExtractTransCols D ctx.p root0)
      ctx.evalPt ctx.targets (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1a, γ1, hsc1a, Or.inr (hγEq ▸ hb)⟩))
  -- (5) Align `claim0` and opened Round-0 folded queries with `dbRound0Word ctx D r1`
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaim ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have hbt : ∑ c : Fin ctx.targetsArr.size,
        GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val =
        r1.batchedClaim ctx := by
      unfold R1State.batchedClaim WhirQromCtx.targets arrayToFinExt5
      dsimp only [r1]
      have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero,
        pow_one, hbo0E, hbo1E]
    rw [hbt, ho0]; ring
  have hfqAlign : ∀ i : Fin queries0.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨queries0[i.val], hqsLt i.val i.isLt⟩
      let w₀ := dbRound0Word ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (foldedQueries0[i.val]'(by omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (foldedQueries0[i.val]'(by omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨cols, baseComb, xLeaf, foldedPtBase, foldedVal, hdec, hbc, hxLeaf, hfold, hfqEq⟩ :=
      hfqProps i.val i.isLt
    rw [hctx.foldK3] at hdec hbc
    rw [hlogD0, hlogL0] at hxLeaf
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hrowProps i.val i.isLt
    have hsalt0 : ctx.p.zkSaltBytes = 0 := zkSaltBytes_eq_zero_of_transparent hctx.shapeOk hmode
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hctx.numCols20, hsalt0]
      simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : queries0[i.val]? = some queries0[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := hMkKeys i.val queries0[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.p.mode.leafDomain ≠ .whirSqueeze := by rw [hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.p.mode.leafDomain root0 ctx.logLeaves0 queries0[i.val] =
        some (payloads0[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening hNoCol hLeafDomNe hvm hqiSome hor hlfSz
        hRecLf hRecNd
    have hcolsSz : cols.size = 20 := by
      have h1 := decodeBaseColsLeaf_size (by simpa [whirRound0Cols, hctx.numCols20] using hdec)
      exact h1
    have hextr : cols.extract 0 ctx.p.numCols = cols := by
      apply Array.ext
      · simp [hctx.numCols20, hcolsSz]
      · intro k hk1 hk2; simp [Array.getElem_extract]
    rw [hextr] at hbc
    have hbcRef := combineBaseColsLeaf_refines hcolsSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel baseComb[u.val]! =
          dbRound0Word ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨queries0[i.val], hqsLt i.val i.isLt⟩ u) := by
      intro u
      rw [hbcRef.2 u]
      unfold dbRound0Word; rw [hmode]; dsimp only [r1]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
      unfold dbExtractTransCols
      rw [hlogD0, hlogL0]
      exact (dbExtractBaseCol_at_leaf hctx.dom0Eq hctx.dom0Le32
        ⟨queries0[i.val], hqsLt i.val i.isLt⟩ u hleafDb
        (by simpa [whirRound0Cols] using hpSz) hsSz hdec c.val).symm
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 queries0[i.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.dom0Eq; omega) hctx.dom0Le32
        (show queries0[i.val] < 2 ^ ctx.logLeaves0 from hqsLt i.val i.isLt)
      rw [getElem!_pos queries0 i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : roundAlphas = #[roundAlphas[0]!, roundAlphas[1]!, roundAlphas[2]!] := by
      apply Array.ext
      · simp [halSz]
      · intro k hk1 hk2
        have hlt3 : k < 3 := by simp at hk2; exact hk2
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · simp [getElem!_pos roundAlphas 0 (by omega)]
        · simp [getElem!_pos roundAlphas 1 (by omega)]
        · simp [getElem!_pos roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf baseComb (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 queries0[i.val])
        #[roundAlphas[0]!, roundAlphas[1]!, roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 hctx.dom0Eq hctx.dom0Le32
      ⟨queries0[i.val], hqsLt i.val i.isLt⟩ (dbRound0Word ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (6) Apply shared Round-0 core reduction → `(P₀, B₀)`
  rw [hst1Eq] at hRestKeys
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ :=
    whirRound0Core_implies_batchedOpening hctx hNoBad hr1Db hm1 hoods0 rfl rfl hcomb hcl0'
      hscExt hoods1 hpowDig hpowChk' ht4Eq hqs hqsLt hshift hfqSz hfqAlign hclAfter
      hRestKeys hR1
  -- (7) Peel `batchGamma` (`¬ colMcaBad` + `¬ colClaimBad`) → `ExistsValidWhirOpeningTransparent`!
  have hB₀Ag' : ∀ x ∈ B₀,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        dbExtractTransCols D ctx.p root0 c x = P₀.eval x := fun x hx => by
    have h := hB₀Ag x hx; unfold dbRound0Word at h; rw [hmode] at h; exact h
  have hexV : ∃ v : Fin 20 → Fp5Model[X],
      (∀ c, (v c).degree < ctx.rc0.cert.d) ∧
      ∀ c, ∀ x ∈ B₀, dbExtractTransCols D ctx.p root0 c x = (v c).eval x := by
    by_contra hno
    exact hNoColMca ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card, hB₀Ag', hno⟩
  obtain ⟨v, hvDeg, hvAg⟩ := hexV
  have hvL : v ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (dbExtractTransCols D ctx.p root0) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hvDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hvAg c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_
      ((d0_le_thrLo hctx).trans hB₀Card) ?_
    · refine (degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _
      exact degree_C_mul_lt (hvDeg c)
    · intro x hx
      rw [← hB₀Ag' x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hvAg c x hx]
  have hSumMle : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * ctx.targets c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v) ctx.evalPt
    rw [← hP₀EqSum] at hlin
    rw [← hlin, ← hBatchedEq]
    unfold R1State.batchedClaim; dsimp only [r1]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hvEval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt = ctx.targets c := fun c => by
    by_contra hne
    exact hNoColCl ⟨v, hvL, ⟨c, hne⟩, hSumMle⟩
  -- Match `ctx.m0 = ctx.p.logNumRows` and contradict `hNoOpen`!
  have hm0Eq : ctx.m0 = ctx.p.logNumRows := hctx.m0_eq_trans hmode
  apply hNoOpen
  refine ⟨v, hvDeg, ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg⟩, fun c => ?_⟩
  have hc := hvEval c
  unfold WhirQromCtx.evalPt WhirQromCtx.targets arrayToFinExt5 at hc
  simp only [hmode] at hc
  rw [← hc]
  clear hc hSumMle hNoColCl hNoColMca hP₀EqSum hvL hvAg hvDeg hBatchedEq hB₀Ag' hB₀Ag hB₀Card hB₀Sub
  revert hm0Eq; generalize ctx.m0 = m0'; rintro rfl; rfl

/-- **Genuine `run.hacc` Reduction (ZK Mode):**
`WhirForgeZk ctx proofOf s → WhirDbBad ctx s.2`! -/
theorem whirForgeZk_implies_bad {W : Type*} {ctx : WhirQromCtx} (hctx : ctx.OK)
    (hmode : ctx.p.mode = .zk)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    (s : COState (WhirQromX × W) WhirQromX WhirQromY)
    (hf : WhirForgeZk ctx proofOf s) :
    WhirDbBad ctx s.2 := by
  by_contra hNoBad
  obtain ⟨root0', hpr0, run, hNoOpen⟩ := hf
  have hNoCol : ¬ DbHasCollision whirObs s.2 := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, s.2 x = some y → ¬ whirKeyBadAt ctx s.2 x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  set D := s.2
  set H := whirOracleOfDb D
  -- (1) Unpack executable `verifyZkMultiWith_guards_full run.hacc`
  obtain ⟨_, hsalt64, _, hevalSz, htargSz, _, _, _, _, _,
    cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho, batchGamma,
    baseOods, combRand, hcur0, hr0Read, hmtRead, hrho, hgamma, hoods0, hcomb, hcl0Eq, hcore⟩ :=
    verifyZkMultiWith_guards_full run.hacc
  have hroot0Eq : root0 = root0' := by
    unfold proofRoot0 at hpr0; rw [← hcur0, hr0Read, Option.map_some] at hpr0
    exact Option.some.inj hpr0
  subst hroot0Eq
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromCtx.pAct; rw [hmode]
  have hq0p : ctx.p.zkExtParams.queries[0]? = some ctx.rc0.numQueries := by
    rw [← hpActEq]; exact hctx.q0Eq
  have hroundsExt : 2 ≤ ctx.p.zkExtParams.numRounds := hctx.roundsGe2
  -- (2) Unpack executable Round 0 via `verifyWhirCoreWith_round0_extract`
  obtain ⟨c1, c2, c3, c4, c5, t1, t3, t4, t5, t6, claim1, claimAfter0, roundAlphas,
    root1, oods1, queries0, payloads0, foldedQueries0, shiftRand0,
    hsc, hr1Read, hoods1, hpow, hqs, hopen, hfqSz, hfqProps, hshift, hclAfter⟩ :=
    verifyWhirCoreWith_round0_extract hroundsExt hq0p hcore
  have hood2Ext : ctx.p.zkExtParams.oodSamples = 2 := hctx.ood2
  have hk3Ext : ctx.p.zkExtParams.foldingFactor = 3 := hctx.foldK3
  rw [hctx.ood2] at hoods0
  rw [hood2Ext] at hoods1
  rw [hk3Ext] at hsc hopen
  have hqpowNe : ctx.p.zkExtParams.queryPowBits ≠ 0 := by
    have : ctx.p.zkExtParams.queryPowBits = ctx.rc0.qpow := by rw [← hpActEq]; exact hctx.qpowEq
    have := hctx.qpowPos; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe hpow
  have hpowChk' : checkPowDigest ctx.rc0.qpow dPow = true := by
    rwa [show ctx.p.zkExtParams.queryPowBits = ctx.rc0.qpow by rw [← hpActEq]; exact hctx.qpowEq] at hpowChk
  obtain ⟨halSz, cursSc, chsSc, sigmasSc, c0s, c2s, hcurSc0, _, hchSc0, hchScL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscExt : ∃ (curs : Fin 4 → TwoCursor) (chs : Fin 4 → V7Challenger) (sigmas : Fin 4 → GoldilocksExt5),
      curs 0 = cur3 ∧ chs 0 = ch6 ∧ chs (Fin.last 3) = t1 ∧
      sigmas 0 = claim0 ∧ sigmas (Fin.last 3) = claim1 ∧
      roundAlphas.size = 3 ∧
      ∀ j : Fin 3, ∃ cMid,
        (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
        cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
        sampleChallengeExt5With H
          (observeTaggedWith H (chs j.castSucc) .whirSumcheck (encodeSumcheckRound (c0s j) (c2s j))) =
            some (chs j.succ, roundAlphas[j.val]!) ∧
        sigmas j.succ = sumcheckEvalDeg2 (c0s j)
          (sumcheckRecoverC1 (sigmas j.castSucc) (c0s j) (c2s j)) (c2s j) roundAlphas[j.val]! := by
    refine ⟨cursSc, chsSc, sigmasSc, hcurSc0, hchSc0, hchScL, hsig0, hsigL, halSz, fun j => ?_⟩
    obtain ⟨cMid, h1, h2, h3, h4⟩ := hscStep j
    have haE : roundAlphas[j.val]'(by omega) = roundAlphas[j.val]! := (getElem!_pos roundAlphas j.val (by omega)).symm
    rw [haE] at h3 h4
    exact ⟨cMid, h1, h2, h3, h4⟩
  obtain ⟨_, hqsLt, _, openedRows0, siblings0, _, hrowProps, hvm⟩ :=
    readAndVerifyPrunedOpeningWith_extract hopen
  have hlogL0 : ctx.p.zkExtParams.roundLeaves 0 = ctx.logLeaves0 := by
    unfold WhirQromCtx.logLeaves0; rw [hpActEq]
  have hlogD0 : ctx.p.zkExtParams.roundDomain 0 = ctx.logDom0 := by
    unfold WhirQromCtx.logDom0; rw [hpActEq]
  have hmodeExt : ctx.p.zkExtParams.mode = ctx.p.mode := rfl
  have hsaltExt : ctx.p.zkExtParams.zkSaltBytes = ctx.p.zkSaltBytes := rfl
  have hcolsExt : ctx.p.zkExtParams.numCols = ctx.p.numCols := rfl
  rw [hlogL0] at hqs hqsLt hopen hvm
  rw [hmodeExt] at hopen hvm
  rw [hsaltExt, hcolsExt] at hopen hrowProps
  -- (3) Invoke `run.hDbAndR1`
  obtain ⟨hTrKeys, hMkKeys, hR1⟩ := run.hDbAndR1 cur1 cur2 cur3 ch3 ch4 ch5 ch6 claim0
    root0 maskTarget zookRho batchGamma baseOods combRand c1 c2 c3 c4 c5 t1 t3 t4 t5 t6
    claim1 claimAfter0 roundAlphas root1 oods1 queries0 payloads0 foldedQueries0 shiftRand0
    c0s c2s nonce tPow dPow openedRows0 siblings0 (by rw [← hcur0]; exact hr0Read) hmtRead
    hrho hgamma hoods0 hcomb hsc
    (by
      obtain ⟨curs, chs, sigmas, h1, h2, _, h4, _, _, h7⟩ := hscExt
      exact ⟨curs, chs, sigmas, h1, h2, h4, fun j => by
        obtain ⟨cMid, a, b, c, _⟩ := h7 j; exact ⟨cMid, a, b, c⟩⟩)
    hr1Read hoods1 hnonceRead hpowDig ht4Eq hqs
    (by simpa [whirRound0Cols] using hopen) hvm
    (fun i hi => by
      obtain ⟨lf, salt, a, b, c, d⟩ := hrowProps i hi
      exact ⟨lf, salt, a, b, by simpa [whirRound0Cols] using c, d⟩)
    hshift hclAfter
  -- (4) Round 1 ZK causal alignment (`r = 1`: `maskTarget`, `zookRho, batchGamma, ood0Pt0, ood0Pt1`)
  set ch0 := initWhirChallengerMultiWith H ctx.p ctx.evalPointArr ctx.targetsArr
  have hm0 : ChMeta ch0 0 ch0.state ByteArray.empty := chInitWith_meta H _
  have hMaskS := hTrKeys.1
  have hA1S := hTrKeys.2.1
  obtain ⟨yMask, hyMask⟩ := Option.isSome_iff_exists.mp hMaskS
  have hdMask : H.hashBytes .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget) = yMask 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) hyMask
  have hPreMask := dbPreimageExt5_of_noCol hNoCol hyMask
  rw [hdMask] at hA1S
  obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.mp hA1S
  have hst1Eq : H.hashBytes .whirAbsorb (absorbMsg 1 ch0.state (digest64PairBytes root0 (yMask 0))) = y1 0 :=
    whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64Pair_size_le 1 _ _ _) hy1
  have hRestKeys : round0TranscriptRestKeysInDb D (y1 0) (baseOods[0]!).2 (baseOods[1]!).2
      c0s c2s root1 (oods1[0]!).2 (oods1[1]!).2 nonce :=
    round0TranscriptKeysInDb_zk_rest hTrKeys hdMask hst1Eq
  have hm_r0_2 : ChMeta (observeTaggedWith H (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget))
      0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    unfold observeTaggedWith; rw [hdMask]
    exact observeDigest64_meta_one (observeDigest64_meta_empty hm0 root0) (yMask 0)
  obtain ⟨hmFl1, hal1⟩ := chFlushWith_aligned_1to6 hNoCol hm_r0_2
    (by rw [digest64PairBytes_size]; decide) (by decide)
    (absorbMsg_digest64Pair_size_le 1 _ _ _) hy1
  have hNoR1 : ¬ whirR1ZkBad ctx D (digest64PairBytes root0 (yMask 0)) y1 := fun hb =>
    hNoKey _ y1 hy1 (Or.inl ⟨_, 1, ch0.state, digest64PairBytes root0 (yMask 0), rfl,
      by simp [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg],
      Or.inl ⟨rfl, Or.inr ⟨hmode, hb⟩⟩⟩)
  let uCols := dbExtractZkCols D ctx.p root0
  let uMask := dbExtractZkMaskCol D ctx.p root0
  let mtM := GoldilocksExt5.toModel maskTarget
  have hNoR1Body : ¬ (xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = none ∨
      xofHit2 (xofWords fun i : Fin 24 => y1 i.succ)
        (fun ρM =>
          colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
            ![uCols 0, uMask] ρM ∨
          colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
            ![uCols 0, uMask] ctx.evalPt ![ctx.targets 0, mtM] ρM)
        (fun ρM γM =>
          colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
            (zkShiftCols uCols uMask ρM) γM ∨
          colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
            (zkShiftCols uCols uMask ρM) ctx.evalPt (zkShiftTargets ctx.targets mtM ρM) γM)) :=
    fun hb => hNoR1 ⟨root0, yMask 0, maskTarget, decodeDigest64Pair_eq _ _, hPreMask, hb⟩
  obtain ⟨p1a, ρ1, p1b, γ1, p1c, z00_1, p1d, z01_1, hsc1a, hsc1c, hsc1e, hsc1g, hsc1Two, hsc1⟩ :=
    xofScanFourExt5_of_ne_none (fun hn => hNoR1Body (Or.inl hn))
  obtain ⟨hρEq, hal1b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1a hrho
  have hm1a : ChMeta ch3 1 (y1 0) ByteArray.empty := sampleChallengeExt5With_meta hmFl1 hrho
  have hfl1a : chFlushWith H ch3 = ch3 := by unfold chFlushWith; simp [hm1a.2.2.2.2]
  obtain ⟨hγEq, hal1c⟩ := sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1a]) hsc1c hgamma
  have hm1 : ChMeta ch4 1 (y1 0) ByteArray.empty :=
    sampleChallengeExt5With_meta (by rw [hfl1a]; exact hm1a) hgamma
  obtain ⟨hboSz, chs0_1, _, _, h010, _, _, _, _, h01st, _⟩ := readOodSamplesWith_extract hoods0
  have hbo0E : baseOods[0]! = baseOods[0]'(by omega) := getElem!_pos baseOods 0 (by omega)
  have hbo1E : baseOods[1]! = baseOods[1]'(by omega) := getElem!_pos baseOods 1 (by omega)
  have hfl1b : chFlushWith H (chs0_1 0) = chs0_1 0 := by
    rw [h010]; unfold chFlushWith; simp [hm1.2.2.2.2]
  have hs00 := h01st 0
  change sampleChallengeExt5With H (chs0_1 0) = some (chs0_1 1, (baseOods[0]'(by omega)).1) at hs00
  rw [← hbo0E] at hs00
  obtain ⟨hz00Eq, hal1d⟩ := sampleChallengeExt5With_eq_of_aligned_some
    (by rw [hfl1b, h010]; exact hal1c) hsc1e hs00
  have hfl1c : chFlushWith H (chs0_1 1) = chs0_1 1 := by
    have hm1b := sampleChallengeExt5With_meta (by rw [hfl1b, h010]; exact hm1) hs00
    unfold chFlushWith; simp [hm1b.2.2.2.2]
  have hs01 := h01st 1
  change sampleChallengeExt5With H (chs0_1 1) = some (chs0_1 (Fin.last 2), (baseOods[1]'(by omega)).1) at hs01
  rw [← hbo1E] at hs01
  have hz01Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl1c]) hsc1g hs01).1
  let r1 : R1State := ⟨root0, some maskTarget, some zookRho, batchGamma, (baseOods[0]!).1, (baseOods[1]!).1⟩
  have hr1Db : dbR1OfSt ctx D (y1 0) = some r1 :=
    dbR1OfSt_eq_zk hmode (dbAbsorbInfo_of_noCol hNoCol hy1) hPreMask
      (hρEq ▸ hγEq ▸ hz00Eq ▸ hz01Eq ▸ hsc1)
  have hNoRhoMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
      ![uCols 0, uMask] (GoldilocksExt5.toModel zookRho) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inl (Or.inl (hρEq ▸ hb))⟩))
  have hNoRhoCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 2
      ![uCols 0, uMask] ctx.evalPt ![ctx.targets 0, mtM] (GoldilocksExt5.toModel zookRho) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inl (Or.inr (hρEq ▸ hb))⟩))
  have hNoGamMca : ¬ colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inr (Or.inl (hρEq ▸ hγEq ▸ hb))⟩))
  have hNoGamCl : ¬ colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0) ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) ctx.evalPt
      (zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho))
      (GoldilocksExt5.toModel batchGamma) := fun hb =>
    hNoR1Body (Or.inr (Or.inr ⟨p1b, ρ1, γ1, hsc1Two, Or.inr (Or.inr (hρEq ▸ hγEq ▸ hb))⟩))
  -- (5) Align `claim0` and opened Round-0 folded queries with `dbRound0Word ctx D r1`
  have hcl0' : GoldilocksExt5.toModel claim0 =
      r1.batchedClaim ctx +
      GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
      (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
    rw [hcl0Eq]
    have hbt : (∑ c : Fin ctx.targetsArr.size,
        GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho =
        r1.batchedClaim ctx := by
      change _ + _ = (∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho
      have ht20 : ctx.targetsArr.size = 20 := htargSz.trans hctx.numCols20
      refine congrArg (· + GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) ?_
      unfold WhirQromCtx.targets arrayToFinExt5
      rw [← Equiv.sum_comp (finCongr ht20.symm)]
      refine Finset.sum_congr rfl fun c _ => by
        simp only [finCongr_apply, Fin.val_cast, getElem!_pos ctx.targetsArr c.val (by omega)]
    have ho0 : ∑ i : Fin baseOods.size,
        (GoldilocksExt5.toModel combRand) ^ (1 + i.val) * GoldilocksExt5.toModel baseOods[i.val].2 =
        GoldilocksExt5.toModel combRand * GoldilocksExt5.toModel (baseOods[0]!).2 +
        (GoldilocksExt5.toModel combRand) ^ 2 * GoldilocksExt5.toModel (baseOods[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hboSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero,
        pow_one, hbo0E, hbo1E]
    rw [hbt, ho0]; ring
  have hfqAlign : ∀ i : Fin queries0.size,
      let idx : Fin (2 ^ ctx.logLeaves0) := ⟨queries0[i.val], hqsLt i.val i.isLt⟩
      let w₀ := dbRound0Word ctx D r1
      let w₁ := foldWordStep (GoldilocksExt5.toModel roundAlphas[0]!) w₀
        (cosetRep1 ctx.logDom0 ctx.logLeaves0)
      let w₂ := foldWordStep (GoldilocksExt5.toModel roundAlphas[1]!) w₁
        (cosetRep2 ctx.logDom0 ctx.logLeaves0)
      let w₃ := foldWordStep (GoldilocksExt5.toModel roundAlphas[2]!) w₂
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
      GoldilocksExt5.toModel (foldedQueries0[i.val]'(by omega)).2 =
        w₃ (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) ∧
      GoldilocksExt5.toModel (foldedQueries0[i.val]'(by omega)).1 =
        cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx := by
    intro i
    obtain ⟨cols, baseComb, xLeaf, foldedPtBase, foldedVal, hdec, hbc, hxLeaf, hfold, hfqEq⟩ :=
      hfqProps i.val i.isLt
    rw [hk3Ext, hcolsExt] at hdec hbc
    rw [hlogD0, hlogL0] at hxLeaf
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hrowProps i.val i.isLt
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hctx.numCols20, hsalt64]
      simp only [whirMaxHashBytes, whirRound0Cols]; omega
    have hqiSome : queries0[i.val]? = some queries0[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := hMkKeys i.val queries0[i.val] lf hlfSz hqiSome hor
    have hLeafDomNe : ctx.p.mode.leafDomain ≠ .whirSqueeze := by rw [hmode]; decide
    have hleafDb : dbExtractMerkleLeaf D ctx.p.mode.leafDomain root0 ctx.logLeaves0 queries0[i.val] =
        some (payloads0[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening hNoCol hLeafDomNe hvm hqiSome hor hlfSz
        hRecLf hRecNd
    have hcolsSz : cols.size = 25 := by
      have h1 := decodeBaseColsLeaf_size (by simpa [whirRound0Cols, hctx.numCols20] using hdec)
      exact h1
    have hwitSz : (cols.extract 0 ctx.p.numCols).size = 20 := by
      rw [Array.size_extract, hcolsSz, hctx.numCols20]; omega
    have hbcRef := combineBaseColsLeaf_refines hwitSz hbc
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel ((whirRound0CombinedVals ctx.p.zkExtParams cols baseComb (some zookRho))[u.val]!) =
          dbRound0Word ctx D r1
            (cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨queries0[i.val], hqsLt i.val i.isLt⟩ u) := by
      intro u
      rw [whirRound0CombinedVals_zk_refines hk3Ext, hbcRef.2 u]
      unfold dbRound0Word; rw [hmode]; dsimp only [r1]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun c _ => ?_
        refine congrArg ((GoldilocksExt5.toModel batchGamma) ^ c.val * ·) ?_
        have hexC : (cols.extract 0 ctx.p.numCols)[c.val]! = cols[c.val]! := by
          have hltE : c.val < (cols.extract 0 ctx.p.numCols).size := by rw [hwitSz]; exact c.isLt
          rw [getElem!_pos _ c.val hltE, Array.getElem_extract]
          simp [getElem!_pos cols c.val (by omega)]
        rw [hexC]
        unfold dbExtractZkCols
        rw [hlogD0, hlogL0]
        exact (dbExtractBaseCol_at_leaf hctx.dom0Eq hctx.dom0Le32
          ⟨queries0[i.val], hqsLt i.val i.isLt⟩ u hleafDb
          (by change payloads0[i.val]!.size = (ctx.p.numCols + 5) * 8 * 8; exact hpSz) hsSz
          hdec c.val).symm
      · refine congrArg (GoldilocksExt5.toModel zookRho * ·) ?_
        rw [hcolsExt]
        have hmk := dbExtractZkMaskCol_at_leaf (p := ctx.p)
          (by rw [hlogD0, hlogL0]; exact hctx.dom0Eq)
          (by rw [hlogD0]; exact hctx.dom0Le32)
          ⟨queries0[i.val], by rw [hlogL0]; exact hqsLt i.val i.isLt⟩ u
          (hlogL0.symm ▸ hleafDb)
          hpSz hsSz
          hdec
        have hptEq : cosetDom0Pt ctx.logDom0 ctx.logLeaves0 ⟨queries0[i.val], hqsLt i.val i.isLt⟩ u =
            cosetDom0Pt (ctx.p.zkExtParams.roundDomain 0) (ctx.p.zkExtParams.roundLeaves 0)
              ⟨queries0[i.val], by rw [hlogL0]; exact hqsLt i.val i.isLt⟩ u := by
          unfold cosetDom0Pt cosetLeafBasePt
          simp only [hlogD0, hlogL0]
        rw [hptEq, hmk]
    have hxBase : xLeaf = cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 queries0[i.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.dom0Eq; omega) hctx.dom0Le32
        (show queries0[i.val] < 2 ^ ctx.logLeaves0 from hqsLt i.val i.isLt)
      rw [getElem!_pos queries0 i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : roundAlphas = #[roundAlphas[0]!, roundAlphas[1]!, roundAlphas[2]!] := by
      apply Array.ext
      · simp [halSz]
      · intro k hk1 hk2
        have hlt3 : k < 3 := by simp at hk2; exact hk2
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · simp [getElem!_pos roundAlphas 0 (by omega)]
        · simp [getElem!_pos roundAlphas 1 (by omega)]
        · simp [getElem!_pos roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf (whirRound0CombinedVals ctx.p.zkExtParams cols baseComb (some zookRho))
        (cosetLeafBasePt ctx.logDom0 ctx.logLeaves0 queries0[i.val])
        #[roundAlphas[0]!, roundAlphas[1]!, roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 hctx.dom0Eq hctx.dom0Le32
      ⟨queries0[i.val], hqsLt i.val i.isLt⟩ (dbRound0Word ctx D r1) hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- (6) Apply shared Round-0 core reduction → `(P₀, B₀)`
  obtain ⟨P₀, B₀, hP₀Deg, hB₀Sub, hB₀Card, hB₀Ag, hBatchedEq⟩ :=
    whirRound0Core_implies_batchedOpening hctx hNoBad hr1Db hm1 hoods0 rfl rfl hcomb hcl0'
      hscExt hoods1 hpowDig hpowChk' ht4Eq hqs hqsLt hshift hfqSz hfqAlign hclAfter
      hRestKeys hR1
  -- (7) 2-Stage ZOOK Peeling: first `batchGamma` (on `zkShiftCols`), then `zookRho` (on `![uCols 0, uMask]`)!
  have hShiftWord : ∀ x,
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x =
      dbRound0Word ctx D r1 x := fun x => by
    unfold dbRound0Word zkShiftCols; rw [hmode]; dsimp only [r1, uCols, uMask]
    exact zkShift_sum_eq (fun c => dbExtractZkCols D ctx.p root0 c x)
      (dbExtractZkMaskCol D ctx.p root0 x)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)
  have hShiftTarg :
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c =
      r1.batchedClaim ctx := by
    unfold R1State.batchedClaim zkShiftTargets; dsimp only [r1, mtM]
    rw [zkShift_sum_eq ctx.targets (GoldilocksExt5.toModel maskTarget)
      (GoldilocksExt5.toModel batchGamma) (GoldilocksExt5.toModel zookRho)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => mul_comm _ _) (mul_comm _ _)
  -- Stage 1: peel `batchGamma` → `v' : Fin 20 → Fp5Model[X]`
  have hexV' : ∃ v' : Fin 20 → Fp5Model[X],
      (∀ c, (v' c).degree < ctx.rc0.cert.d) ∧
      ∀ c, ∀ x ∈ B₀, zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho) c x = (v' c).eval x := by
    by_contra hno
    exact hNoGamMca ⟨P₀, hP₀Deg, B₀, hB₀Sub, hB₀Card,
      fun x hx => (hShiftWord x).trans (hB₀Ag x hx), hno⟩
  obtain ⟨v', hv'Deg, hv'Ag⟩ := hexV'
  have hv'L : v' ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
      (zkShiftCols uCols uMask (GoldilocksExt5.toModel zookRho)) := by
    rw [mem_tupleJohnsonList]
    refine ⟨hv'Deg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun c => hv'Ag c x hx⟩)⟩
  have hP₀EqSum : P₀ = ∑ c : Fin 20,
      Polynomial.C ((GoldilocksExt5.toModel batchGamma) ^ c.val) * v' c := by
    refine poly_eq_of_agree_on_finset hP₀Deg ?_
      ((d0_le_thrLo hctx).trans hB₀Card) ?_
    · refine (degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _; exact degree_C_mul_lt (hv'Deg c)
    · intro x hx
      rw [← hB₀Ag x hx, ← hShiftWord x, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [hv'Ag c x hx]
  have hSumMle1 : ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        Multilinear.mleEval (polyTable ctx.m0 (v' c)) ctx.evalPt =
      ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun c : Fin 20 => (GoldilocksExt5.toModel batchGamma) ^ c.val) v') ctx.evalPt
    rw [← hP₀EqSum] at hlin
    rw [← hlin, ← hBatchedEq, hShiftTarg]
  have hv'Eval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v' c)) ctx.evalPt =
        zkShiftTargets ctx.targets mtM (GoldilocksExt5.toModel zookRho) c := fun c => by
    by_contra hne
    exact hNoGamCl ⟨v', hv'L, ⟨c, hne⟩, hSumMle1⟩
  -- Stage 2: peel `zookRho` on `v' 0` → `u : Fin 2 → Fp5Model[X]`
  have hRhoWord : ∀ x ∈ B₀,
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![uCols 0, uMask] k x =
        (v' 0).eval x := fun x hx => by
    rw [Fin.sum_univ_two]
    have h0 := hv'Ag 0 x hx
    unfold zkShiftCols at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte] at h0 ⊢
    exact h0
  have hexU : ∃ u : Fin 2 → Fp5Model[X],
      (∀ k, (u k).degree < ctx.rc0.cert.d) ∧
      ∀ k, ∀ x ∈ B₀, ![uCols 0, uMask] k x = (u k).eval x := by
    by_contra hno
    exact hNoRhoMca ⟨v' 0, hv'Deg 0, B₀, hB₀Sub, hB₀Card, hRhoWord, hno⟩
  obtain ⟨u, huDeg, huAg⟩ := hexU
  have huL : u ∈ tupleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo 2 ![uCols 0, uMask] := by
    rw [mem_tupleJohnsonList]
    refine ⟨huDeg, hB₀Card.trans (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hB₀Sub hx, fun k => huAg k x hx⟩)⟩
  have hv'0EqSum : v' 0 = ∑ k : Fin 2,
      Polynomial.C ((GoldilocksExt5.toModel zookRho) ^ k.val) * u k := by
    refine poly_eq_of_agree_on_finset (hv'Deg 0) ?_
      ((d0_le_thrLo hctx).trans hB₀Card) ?_
    · refine (degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k _; exact degree_C_mul_lt (huDeg k)
    · intro x hx
      rw [← hRhoWord x hx, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [huAg k x hx]
  have hSumMle2 : ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val *
        Multilinear.mleEval (polyTable ctx.m0 (u k)) ctx.evalPt =
      ∑ k : Fin 2, (GoldilocksExt5.toModel zookRho) ^ k.val * ![ctx.targets 0, mtM] k := by
    have hlin := congrFun (polyTable_linear_comb (m := ctx.m0)
      (fun k : Fin 2 => (GoldilocksExt5.toModel zookRho) ^ k.val) u) ctx.evalPt
    rw [← hv'0EqSum] at hlin
    rw [← hlin, hv'Eval 0, Fin.sum_univ_two]
    unfold zkShiftTargets
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  have hu0Eval : Multilinear.mleEval (polyTable ctx.m0 (u 0)) ctx.evalPt = ctx.targets 0 := by
    by_contra hne
    exact hNoRhoCl ⟨u, huL, ⟨0, hne⟩, hSumMle2⟩
  -- Assemble final 20 witness polynomials `v c := if c = 0 then u 0 else v' c` and contradict `hNoOpen`!
  let v : Fin 20 → Fp5Model[X] := fun c => if c.val = 0 then u 0 else v' c
  have hvDeg : ∀ c : Fin 20, (v c).degree < ctx.rc0.cert.d := fun c => by
    dsimp only [v]; split_ifs
    · exact huDeg 0
    · exact hv'Deg c
  have hvAg : ∀ c : Fin 20, ∀ x ∈ B₀, dbExtractZkCols D ctx.p root0 c x = (v c).eval x := fun c x hx => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · rw [ite_eq_left hc0]
      have hc : c = 0 := Fin.ext hc0
      rw [hc]; exact huAg 0 x hx
    · rw [ite_eq_right hc0]
      have h := hv'Ag c x hx
      unfold zkShiftCols at h; rw [ite_eq_right hc0] at h; exact h
  have hvEval : ∀ c : Fin 20,
      Multilinear.mleEval (polyTable ctx.m0 (v c)) ctx.evalPt = ctx.targets c := fun c => by
    dsimp only [v]
    by_cases hc0 : c.val = 0
    · rw [ite_eq_left hc0]
      have hc : c = 0 := Fin.ext hc0
      rw [hc]; exact hu0Eval
    · rw [ite_eq_right hc0]
      have h := hv'Eval c
      unfold zkShiftTargets at h; rw [ite_eq_right hc0] at h; exact h
  have hm0Eq : ctx.m0 = ctx.p.logNumRows + 1 := hctx.m0_eq_zk hmode
  apply hNoOpen
  refine ⟨v, hvDeg, ⟨B₀, by rw [hlogD0, hlogL0]; exact hB₀Sub, hB₀Card, hvAg⟩, fun c => ?_⟩
  have hc := hvEval c
  unfold WhirQromCtx.evalPt WhirQromCtx.targets arrayToFinExt5 at hc
  simp only [hmode] at hc
  rw [← hc]
  exact mleEval_polyTable_cast_zk hm0Eq (v c) ctx.evalPointArr

/-! ## 6. Unconditional 128-bit PQ QROM-Q1 Soundness Theorems (All 4 Locked Presets) -/

theorem qrom_soundness_whir_v7_transparent_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  have hB := whir_qrom_db_bound_128 (v7JTransCtx_ok evalPointArr targetsArr) hV alg hO hN
  rw [Nat.cast_add] at hB
  exact (measProb_mono (fun s hf =>
    whirForgeTransparent_implies_bad (v7JTransCtx_ok evalPointArr targetsArr) rfl proofOf s hf) _).trans hB

theorem qrom_soundness_whir_v7_transparent_128_sub_one {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) < (1 : ℝ) := by
  classical
  exact lt_of_le_of_lt (measProb_mono (fun s hf =>
    whirForgeTransparent_implies_bad (v7JTransCtx_ok evalPointArr targetsArr) rfl proofOf s hf) _)
    (whir_qrom_db_bound_128_lt_one (v7JTransCtx_ok evalPointArr targetsArr) hV alg hO hN)

theorem qrom_soundness_whir_v7_transparent_128_decay {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  classical
  exact (measProb_mono (fun st hf =>
    whirForgeTransparent_implies_bad (v7JTransCtx_ok evalPointArr targetsArr) rfl proofOf st hf) _).trans
    (whir_qrom_db_bound_128_decay (v7JTransCtx_ok evalPointArr targetsArr) hV alg hO hs hN)

theorem qrom_soundness_whir_v7_zk_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeZk (v7JZkCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeZk (v7JZkCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  have hB := whir_qrom_db_bound_128 (v7JZkCtx_ok evalPointArr targetsArr) hV alg hO hN
  rw [Nat.cast_add] at hB
  exact (measProb_mono (fun s hf =>
    whirForgeZk_implies_bad (v7JZkCtx_ok evalPointArr targetsArr) rfl proofOf s hf) _).trans hB

theorem qrom_soundness_whir_v7_zk_128_sub_one {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeZk (v7JZkCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeZk (v7JZkCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) < (1 : ℝ) := by
  classical
  exact lt_of_le_of_lt (measProb_mono (fun s hf =>
    whirForgeZk_implies_bad (v7JZkCtx_ok evalPointArr targetsArr) rfl proofOf s hf) _)
    (whir_qrom_db_bound_128_lt_one (v7JZkCtx_ok evalPointArr targetsArr) hV alg hO hN)

theorem qrom_soundness_whir_cdhz25_transparent_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  have hB := whir_qrom_db_bound_128 (cdhz25TransCtx_ok evalPointArr targetsArr) hV alg hO hN
  rw [Nat.cast_add] at hB
  exact (measProb_mono (fun s hf =>
    whirForgeTransparent_implies_bad (cdhz25TransCtx_ok evalPointArr targetsArr) rfl proofOf s hf) _).trans hB

theorem qrom_soundness_whir_cdhz25_zk_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX × W) WhirQromX WhirQromY → ByteArray)
    [DecidablePred (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr) proofOf)] :
    measProb (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr) proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  have hB := whir_qrom_db_bound_128 (cdhz25ZkCtx_ok evalPointArr targetsArr) hV alg hO hN
  rw [Nat.cast_add] at hB
  exact (measProb_mono (fun s hf =>
    whirForgeZk_implies_bad (cdhz25ZkCtx_ok evalPointArr targetsArr) rfl proofOf s hf) _).trans hB

/-! ## 7. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_transparent_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_zk_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_zk_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_transparent_128

/--
info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_zk_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_cdhz25_zk_128

end Cryptix.CertiWHIR.Qrom
