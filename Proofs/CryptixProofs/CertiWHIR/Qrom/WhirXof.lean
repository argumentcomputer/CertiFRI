import CryptixProofs.CertiWHIR.Qrom.WhirOracle

/-!
# Exact `V7Challenger` XOF Word Stream & Constant-1 `FractionLE` Bounds (`P0-1.B`)

Proves constant-1 `FractionLE` bounds directly on `WhirQromY := Fin 25 → Digest64` matching
executable `V7Challenger` XOF rejection sampling (`sampleChallengeExt5With`, sequential
`(zookRho, batchGamma)`, and coupled `PoW + q_0 queries + shiftRand0`).
-/

namespace Cryptix.CertiWHIR.Qrom

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 4. Exact `V7Challenger` XOF Word Stream & Constant-1 `FractionLE` Bounds -/

/-- Irreducible `Fintype` on `Fin 192 → UInt64` and `Σ k : Fin 192, Fin k.val → UInt64`,
plus classical `DecidableEq` on `Fin n → UInt64` and subtypes of `Fin n`, so `Fin.foldr.loop`
is NEVER unfolded inside `simp`/`Finset.mem_filter` (`192 × 3 > 512`), without conflicting
with `Pi.instFintype` on small `Fin 8 → UInt64`. -/
@[irreducible] noncomputable instance (priority := high) instFintypeFin192U64 :
    Fintype (Fin 192 → UInt64) := Pi.instFintype

noncomputable instance (priority := high) instDecidableEqFinU64 (n : ℕ) :
    DecidableEq (Fin n → UInt64) := Classical.decEq _

@[irreducible] noncomputable instance (priority := high) instFintypeSubFin192U64
    (p : Fin 192 → Prop) [DecidablePred p] :
    Fintype ({ j : Fin 192 // p j } → UInt64) := Pi.instFintype

noncomputable instance (priority := high) instDecidableEqSubFin192U64
    (p : Fin 192 → Prop) :
    DecidableEq ({ j : Fin 192 // p j } → UInt64) := Classical.decEq _

@[irreducible] noncomputable instance (priority := high) instFintypeSigmaFin192U64 :
    Fintype (Σ k : Fin 192, Fin k.val → UInt64) := Sigma.instFintype

noncomputable instance (priority := high) instDecidableEqSigmaFin192U64 :
    DecidableEq (Σ k : Fin 192, Fin k.val → UInt64) := Classical.decEq _

theorem card_fin192_u64 :
    Fintype.card (Fin 192 → UInt64) = (Fintype.card UInt64) ^ 192 := by
  have h := @Fintype.card_congr _ _ instFintypeFin192U64 Pi.instFintype (Equiv.refl _)
  rw [h, Fintype.card_fun, Fintype.card_fin]

/-- Unpack 24 `Digest64` XOF blocks into 192 little-endian `UInt64` words. -/
def xofWords (f : Fin 24 → Digest64) : Fin 192 → UInt64 :=
  fun i => digest64EquivFun (f ⟨i.val / 8, by omega⟩) ⟨i.val % 8, by omega⟩

/-- Bijection between 24 `Digest64` blocks and 192 `UInt64` words. -/
def xofWordsEquiv : (Fin 24 → Digest64) ≃ (Fin 192 → UInt64) where
  toFun := xofWords
  invFun ws blk := digest64EquivFun.symm fun lane => ws ⟨blk.val * 8 + lane.val, by omega⟩
  left_inv f := by
    funext blk
    apply digest64EquivFun.injective
    funext lane
    simp only [Equiv.apply_symm_apply, xofWords]
    have hdiv : (blk.val * 8 + lane.val) / 8 = blk.val := by omega
    have hmod : (blk.val * 8 + lane.val) % 8 = lane.val := by omega
    simp [hdiv, hmod]
  right_inv ws := by
    funext i
    simp only [xofWords, Equiv.apply_symm_apply]
    congr 1; apply Fin.ext; dsimp only; omega

/-- Split `WhirQromY = Fin 25 → Digest64` into `(y 0, xofWords (y 1..24))` (used for `xPow`). -/
def whirQromYPowEquiv : WhirQromY ≃ Digest64 × (Fin 192 → UInt64) where
  toFun y := (y 0, xofWords fun i : Fin 24 => y i.succ)
  invFun p i := if h : i.val = 0 then p.1 else xofWordsEquiv.symm p.2 ⟨i.val - 1, by omega⟩
  left_inv y := by
    funext i
    dsimp only
    by_cases h : i.val = 0
    · rw [dite_eq_left h]; congr 1; exact Fin.ext h.symm
    · rw [dite_eq_right h]
      change xofWordsEquiv.symm (xofWordsEquiv fun j : Fin 24 => y j.succ) ⟨i.val - 1, _⟩ = y i
      rw [xofWordsEquiv.symm_apply_apply]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨d, ws⟩
    apply Prod.ext
    · rfl
    · funext i
      dsimp only
      have hsub : (fun k : Fin 24 => if h : k.succ.val = 0 then d else xofWordsEquiv.symm ws ⟨k.succ.val - 1, by omega⟩) =
          xofWordsEquiv.symm ws := by
        funext k; simp
      rw [hsub]
      exact congrFun (xofWordsEquiv.apply_symm_apply ws) i

/-- Split `WhirQromY = Fin 25 → Digest64` into `(xofWords (y 0..23), y 24)` (used for `.whirSqueeze`). -/
def whirQromYSqzEquiv : WhirQromY ≃ (Fin 192 → UInt64) × Digest64 where
  toFun y := (xofWords fun i : Fin 24 => y i.castSucc, y (Fin.last 24))
  invFun p i := if h : i.val < 24 then xofWordsEquiv.symm p.1 ⟨i.val, h⟩ else p.2
  left_inv y := by
    funext i
    dsimp only
    by_cases h : i.val < 24
    · rw [dite_eq_left h]
      change xofWordsEquiv.symm (xofWordsEquiv fun j : Fin 24 => y j.castSucc) ⟨i.val, h⟩ = y i
      rw [xofWordsEquiv.symm_apply_apply]; rfl
    · rw [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨ws, d⟩
    apply Prod.ext
    · funext i
      dsimp only
      have hsub : (fun k : Fin 24 => if h : k.castSucc.val < 24 then xofWordsEquiv.symm ws ⟨k.castSucc.val, h⟩ else d) =
          xofWordsEquiv.symm ws := by
        funext k; simp [k.isLt]
      rw [hsub]
      exact congrFun (xofWordsEquiv.apply_symm_apply ws) i
    · simp

/-- Exact stream-scanning equivalent of `chSampleBaseAuxWith` over `ws : Fin 192 → UInt64`. -/
def xofScanBase (ws : Fin 192 → UInt64) : (pos : ℕ) → (fuel : ℕ) → Option (ℕ × Goldilocks)
  | _, 0 => none
  | pos, fuel + 1 =>
    if h : pos < 192 then
      match Goldilocks.ofCanonical? (ws ⟨pos, h⟩) with
      | some x => some (pos + 1, x)
      | none => xofScanBase ws (pos + 1) fuel
    else none

/-- Exact stream-scanning equivalent of `sampleChallengeExt5With` (`sampleFuel = 64`). -/
def xofScanExt5 (ws : Fin 192 → UInt64) (pos : ℕ) : Option (ℕ × GoldilocksExt5) := do
  let (p1, c0) ← xofScanBase ws pos sampleFuel
  let (p2, c1) ← xofScanBase ws p1 sampleFuel
  let (p3, c2) ← xofScanBase ws p2 sampleFuel
  let (p4, c3) ← xofScanBase ws p3 sampleFuel
  let (p5, c4) ← xofScanBase ws p4 sampleFuel
  some (p5, ⟨c0, c1, c2, c3, c4⟩)

/-- Exact stream-scanning of two sequential `GoldilocksExt5` elements (`zookRho`, `batchGamma`). -/
def xofScanTwoExt5 (ws : Fin 192 → UInt64) (pos : ℕ) :
    Option (ℕ × GoldilocksExt5 × GoldilocksExt5) := do
  let (p1, a) ← xofScanExt5 ws pos
  let (p2, b) ← xofScanExt5 ws p1
  some (p2, a, b)

/-- Alignment predicate between a flushed `V7Challenger` and a 192-word XOF stream `ws` at
cursor position `pos ≤ 192`: every `chSqueezeBlockWith` call for `ctr < 24` returns `ws`'s
block `ctr`, and any buffered `outWords[outPos..7]` matches `ws[pos..]`. -/
def XofStreamAligned (H : WhirHashOracle) (ws : Fin 192 → UInt64) (c : V7Challenger) (pos : ℕ) :
    Prop :=
  c.pending.size = 0 ∧
  c.squeezeDomain = .whirSqueeze ∧
  pos ≤ 192 ∧
  (∀ ctr : ℕ, (hctr : ctr < 24) →
    digest64Words (H.hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr.toUInt64)) =
      Array.ofFn (fun lane : Fin 8 => ws ⟨ctr * 8 + lane.val, by omega⟩)) ∧
  ((c.outPos = 8 ∧ c.outWords.size ≤ 8 ∧ pos = c.squeezeCtr.toNat * 8) ∨
   (∃ (houtLt : c.outPos < 8) (hwsz : c.outWords.size = 8) (hctr1 : 1 ≤ c.squeezeCtr.toNat)
      (hctr24 : c.squeezeCtr.toNat ≤ 24)
      (hposEq : pos = (c.squeezeCtr.toNat - 1) * 8 + c.outPos),
      ∀ lane : Fin 8, c.outWords[lane.val]'(by omega) =
        ws ⟨(c.squeezeCtr.toNat - 1) * 8 + lane.val, by omega⟩))

theorem digest64Words_eq_ofFn (d : Digest64) :
    digest64Words d = Array.ofFn (fun lane : Fin 8 => digest64EquivFun d lane) := by
  apply Array.ext
  · simp [digest64Words]
  · intro i hi₁ hi₂
    have hi : i < 8 := by simp [digest64Words] at hi₁; exact hi₁
    interval_cases i <;> rfl

/-- A freshly flushed `V7Challenger` (`squeezeCtr = 0, outPos = 8, outWords = #[]`) aligns with
`xofWords (fun i => y i.castSucc)` at position `0` for non-coupled rounds when
`D (squeezeBaseKey c.round c.state) = some y`. -/
theorem xofStreamAligned_sqz_zero {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    {y : WhirQromY} (hemp : c.pending.size = 0) (hsq : c.squeezeDomain = .whirSqueeze)
    (hrPow : isWhirPowRound c.round = false) (hrAbs : isWhirAbsSqzRound c.round = false)
    (hctr0 : c.squeezeCtr = 0) (hout8 : c.outPos = 8) (hwsz : c.outWords.size ≤ 8)
    (hy : D (squeezeBaseKey c.round c.state) = some y) :
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => y i.castSucc) c 0 := by
  refine ⟨hemp, hsq, by omega, ?_, Or.inl ⟨hout8, hwsz, by simp [hctr0]⟩⟩
  intro ctr hctr
  have htoNat : ctr.toUInt64.toNat = ctr := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hq : (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr.toUInt64) =
      y ⟨ctr, by omega⟩ := by
    simpa [htoNat] using whirOracleOfDb_hashBytes_sqz_other hrPow hrAbs (by omega : ctr.toUInt64.toNat < 24) hy
  rw [hq, digest64Words_eq_ofFn]
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.getElem_ofFn, xofWords]
    have hi : i < 8 := by simpa using hi₁
    have hdiv : (ctr * 8 + i) / 8 = ctr := by omega
    have hmod : (ctr * 8 + i) % 8 = i := by omega
    simp [hdiv, hmod]

/-- A freshly flushed `isWhirAbsSqzRound` `V7Challenger` aligns with `xofWords (fun i => yAbs i.succ)`
at position `0` under `¬ DbHasCollision whirObs D`, reading directly from its `.whirAbsorb` parent! -/
theorem xofStreamAligned_abs_zero {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg c.round stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hemp : c.pending.size = 0) (hsq : c.squeezeDomain = .whirSqueeze)
    (hrAbs : isWhirAbsSqzRound c.round = true)
    (hctr0 : c.squeezeCtr = 0) (hout8 : c.outPos = 8) (hwsz : c.outWords.size ≤ 8)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg c.round stPrev pend) hsz)) =
      some yAbs)
    (hAbs0 : yAbs 0 = c.state) :
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => yAbs i.succ) c 0 := by
  have hap := absorbParentYOfDb_eq_of_noCol hNoCol hAbs hAbs0
  refine ⟨hemp, hsq, by omega, ?_, Or.inl ⟨hout8, hwsz, by simp [hctr0]⟩⟩
  intro ctr hctr
  have htoNat : ctr.toUInt64.toNat = ctr := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hq : (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr.toUInt64) =
      yAbs ⟨ctr + 1, by omega⟩ := by
    simpa [htoNat] using whirOracleOfDb_hashBytes_sqz_abs hrAbs (by omega : ctr.toUInt64.toNat < 24) hap
  rw [hq, digest64Words_eq_ofFn]
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.getElem_ofFn, xofWords]
    have hi : i < 8 := by simpa using hi₁
    have hdiv : (ctr * 8 + i) / 8 = ctr := by omega
    have hmod : (ctr * 8 + i) % 8 = i := by omega
    simp [hdiv, hmod]

/-- A freshly flushed `isWhirPowRound` (`r ∈ {8, 14, 20, 25}`) `V7Challenger` aligns with
`xofWords (fun i => yPow i.succ)` at position `0` under `¬ DbHasCollision whirObs D`. -/
theorem xofStreamAligned_pow_zero {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {stPrev dPow : Digest64} {nonce : UInt64} {yAbs yPow : WhirQromY}
    (hemp : c.pending.size = 0) (hsq : c.squeezeDomain = .whirSqueeze)
    (hrPow : isWhirPowRound c.round = true) (hctr0 : c.squeezeCtr = 0) (hout8 : c.outPos = 8)
    (hwsz : c.outWords.size ≤ 8)
    (hAbs : D (absorb1Key c.round stPrev dPow) = some yAbs) (hAbs0 : yAbs 0 = c.state)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => yPow i.succ) c 0 := by
  have hpp := powParentOfDb_eq_of_noCol hNoCol hAbs hAbs0 hPow hPow0
  refine ⟨hemp, hsq, by omega, ?_, Or.inl ⟨hout8, hwsz, by simp [hctr0]⟩⟩
  intro ctr hctr
  have htoNat : ctr.toUInt64.toNat = ctr := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hq : (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr.toUInt64) =
      yPow ⟨ctr + 1, by omega⟩ := by
    simpa [htoNat] using whirOracleOfDb_hashBytes_sqz_pow hrPow (by omega : ctr.toUInt64.toNat < 24) hpp
  rw [hq, digest64Words_eq_ofFn]
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.getElem_ofFn, xofWords]
    have hi : i < 8 := by simpa using hi₁
    have hdiv : (ctr * 8 + i) / 8 = ctr := by omega
    have hmod : (ctr * 8 + i) % 8 = i := by omega
    simp [hdiv, hmod]

/-- One `chSampleU64With` step advances `XofStreamAligned` by 1 and returns `ws ⟨pos, hpos⟩`! -/
theorem chSampleU64With_of_aligned {H : WhirHashOracle} {ws : Fin 192 → UInt64}
    {c : V7Challenger} {pos : ℕ} (hal : XofStreamAligned H ws c pos) (hpos : pos < 192) :
    let res := chSampleU64With H c
    res.2 = ws ⟨pos, hpos⟩ ∧ XofStreamAligned H ws res.1 (pos + 1) := by
  obtain ⟨hemp, hsq, _, hblk, hor⟩ := hal
  have hfl : chFlushWith H c = c := by
    unfold chFlushWith; simp [hemp]
  rcases hor with ⟨hout8, hwsz, hposEq⟩ | ⟨houtLt, hwsz, hctr1, hctr24, hposEq, hwords⟩
  · have hnotLt : ¬ c.outPos < c.outWords.size := by omega
    have hctrLt : c.squeezeCtr.toNat < 24 := by omega
    have hctrU : c.squeezeCtr.toNat.toUInt64 = c.squeezeCtr := by
      apply UInt64.toNat_inj.mp
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have hsqBlk := hblk c.squeezeCtr.toNat hctrLt
    rw [hctrU] at hsqBlk
    have hres : chSampleU64With H c =
        ({ c with
           squeezeCtr := c.squeezeCtr + 1
           outWords := Array.ofFn (fun lane : Fin 8 => ws ⟨c.squeezeCtr.toNat * 8 + lane.val, by omega⟩)
           outPos := 1 },
         ws ⟨pos, hpos⟩) := by
      unfold chSampleU64With
      simp only [hfl, dite_eq_right hnotLt, chSqueezeBlockWith, hsq]
      have hmsg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr =
          squeezeMsg c.round c.state c.squeezeCtr := rfl
      rw [hmsg, hsqBlk]
      refine Prod.ext (by rfl) ?_
      simp only [Array.getD, Array.size_ofFn, Nat.zero_lt_succ, ↓reduceDIte]
      exact congrArg ws (Fin.ext hposEq.symm)
    rw [hres]
    dsimp only [XofStreamAligned]
    have hctrPlus : (c.squeezeCtr + 1).toNat = c.squeezeCtr.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨rfl, hemp, hsq, by omega, hblk,
      Or.inr ⟨by omega, by simp, by omega, by omega, by omega, fun lane => ?_⟩⟩
    simp only [Array.getElem_ofFn, hctrPlus, Nat.add_sub_cancel]
  · have hlt : c.outPos < c.outWords.size := by omega
    have hres : chSampleU64With H c = ({ c with outPos := c.outPos + 1 }, ws ⟨pos, hpos⟩) := by
      unfold chSampleU64With
      simp only [hfl, dite_eq_left hlt]
      refine Prod.ext (by rfl) ?_
      have hw := hwords ⟨c.outPos, houtLt⟩
      rw [hw]; exact congrArg ws (Fin.ext hposEq.symm)
    rw [hres]
    dsimp only [XofStreamAligned]
    refine ⟨rfl, hemp, hsq, by omega, hblk, ?_⟩
    by_cases h7 : c.outPos + 1 = 8
    · exact Or.inl ⟨h7, by omega, by omega⟩
    · exact Or.inr ⟨by omega, hwsz, hctr1, hctr24, by omega, hwords⟩

theorem chSampleBaseAuxWith_of_aligned {H : WhirHashOracle} {ws : Fin 192 → UInt64} :
    ∀ (fuel : ℕ) (c : V7Challenger) (pos nextPos : ℕ) (x : Goldilocks),
      XofStreamAligned H ws c pos →
      xofScanBase ws pos fuel = some (nextPos, x) →
      ∃ c', chSampleBaseAuxWith H fuel c = (c', some x) ∧ XofStreamAligned H ws c' nextPos
  | 0, _, _, _, _, _, hscan => by simp [xofScanBase] at hscan
  | fuel + 1, c, pos, nextPos, x, hal, hscan => by
    unfold xofScanBase at hscan
    split_ifs at hscan with hpos
    · have hstep := chSampleU64With_of_aligned hal hpos
      unfold chSampleBaseAuxWith
      cases hch : chSampleU64With H c with
      | mk c' w =>
        simp only [hch] at hstep ⊢
        rw [hstep.1]
        cases hcan : Goldilocks.ofCanonical? (ws ⟨pos, hpos⟩) with
        | some v =>
          simp only [hcan, Option.some.injEq, Prod.mk.injEq] at hscan ⊢
          obtain ⟨hnp, rfl⟩ := hscan
          subst hnp
          exact ⟨c', ⟨rfl, rfl⟩, hstep.2⟩
        | none =>
          simp only [hcan] at hscan ⊢
          exact chSampleBaseAuxWith_of_aligned fuel c' (pos + 1) nextPos x hstep.2 hscan

theorem sampleChallengeExt5With_of_aligned {H : WhirHashOracle} {ws : Fin 192 → UInt64}
    {c : V7Challenger} {pos nextPos : ℕ} {x : GoldilocksExt5}
    (hal : XofStreamAligned H ws c pos)
    (hscan : xofScanExt5 ws pos = some (nextPos, x)) :
    ∃ c', sampleChallengeExt5With H c = some (c', x) ∧ XofStreamAligned H ws c' nextPos := by
  unfold xofScanExt5 at hscan
  rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p1, c0⟩, hs0, hscan⟩
  rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p2, c1⟩, hs1, hscan⟩
  rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p3, c2⟩, hs2, hscan⟩
  rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p4, c3⟩, hs3, hscan⟩
  rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p5, c4⟩, hs4, hscan⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hscan
  obtain ⟨rfl, rfl⟩ := hscan
  obtain ⟨t1, ht1, ha1⟩ := chSampleBaseAuxWith_of_aligned sampleFuel c pos p1 c0 hal hs0
  obtain ⟨t2, ht2, ha2⟩ := chSampleBaseAuxWith_of_aligned sampleFuel t1 p1 p2 c1 ha1 hs1
  obtain ⟨t3, ht3, ha3⟩ := chSampleBaseAuxWith_of_aligned sampleFuel t2 p2 p3 c2 ha2 hs2
  obtain ⟨t4, ht4, ha4⟩ := chSampleBaseAuxWith_of_aligned sampleFuel t3 p3 p4 c3 ha3 hs3
  obtain ⟨t5, ht5, ha5⟩ := chSampleBaseAuxWith_of_aligned sampleFuel t4 p4 p5 c4 ha4 hs4
  refine ⟨t5, ?_, ha5⟩
  simp only [sampleChallengeExt5With, chSampleExt5AuxWith, ht1, ht2, ht3, ht4, ht5]

/-- Exact alignment for `sampleQueryIndicesWith`: when `c` aligns with `ws` at `0` and
`count ≤ 192`, `sampleQueryIndicesWith H c logLeaves count` produces the exact masked words
`ws 0 .. ws (count - 1)` and leaves `ch'` aligned at position `count`! -/
theorem sampleQueryIndicesWith_of_aligned {H : WhirHashOracle} {ws : Fin 192 → UInt64}
    {c ch' : V7Challenger} {logLeaves count : ℕ} {queries : Array ℕ}
    (hal : XofStreamAligned H ws c 0) (hcnt : count ≤ 192)
    (h : sampleQueryIndicesWith H c logLeaves count = some (ch', queries)) :
    XofStreamAligned H ws ch' count ∧
    ∃ hsz : queries.size = count,
      ∀ j : Fin count,
        queries[j.val]'(by omega) =
          (ws ⟨j.val, by omega⟩ &&&
            (if logLeaves == 0 then (0 : UInt64) else ((1 : UInt64) <<< logLeaves.toUInt64) - 1)).toNat := by
  obtain ⟨_, hsz, chs, wArr, hc0, hcL, hsteps⟩ := sampleQueryIndicesWith_extract h
  have hall : ∀ k : Fin (count + 1), XofStreamAligned H ws (chs k) k.val := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simpa [hc0] using hal
    | succ k ih =>
      have hk' : k < count := by omega
      have halK := ih (by omega)
      have hst : chSampleU64With H (chs ⟨k, by omega⟩) = (chs ⟨k + 1, hk⟩, wArr ⟨k, hk'⟩) :=
        (hsteps ⟨k, hk'⟩).1
      have hstep := chSampleU64With_of_aligned halK (by omega : k < 192)
      dsimp only at hstep
      rw [hst] at hstep
      exact hstep.2
  have hlast : XofStreamAligned H ws ch' count := by
    rw [← hcL]; exact hall (Fin.last count)
  refine ⟨hlast, hsz, fun j => ?_⟩
  have halJ := hall j.castSucc
  have hst := hsteps j
  have hstep := chSampleU64With_of_aligned halJ (by omega : j.val < 192)
  dsimp only at hstep
  rw [hst.1] at hstep
  dsimp only at hstep
  rw [hst.2, hstep.1]
  rfl

/-! ### Constant-1 `FractionLE` Bounds for Rejection-Sampled XOF Streams -/

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

/-- Canonical predicate for `UInt64` (`w.toNat < Goldilocks.order`). -/
def isCanonicalU64 (w : UInt64) : Bool := w < (0xFFFFFFFF00000001 : UInt64)

theorem uint64_lt_goldilocksOrder_iff (w : UInt64) :
    w < (0xFFFFFFFF00000001 : UInt64) ↔ w.toNat < Goldilocks.order := by
  rw [UInt64.lt_iff_toNat_lt]; rfl

theorem ofCanonical?_isSome_iff (w : UInt64) :
    (Goldilocks.ofCanonical? w).isSome = true ↔ w.toNat < Goldilocks.order := by
  unfold Goldilocks.ofCanonical?
  by_cases h : w < (0xFFFFFFFF00000001 : UInt64)
  · have hlt : w.toNat < Goldilocks.order := (uint64_lt_goldilocksOrder_iff w).mp h
    simp [h, hlt]
  · have hge : ¬ w.toNat < Goldilocks.order := fun hc => h ((uint64_lt_goldilocksOrder_iff w).mpr hc)
    simp [h, hge]

/-- Bijection between `{ w : UInt64 // w.toNat < Goldilocks.order }` and `Fin Goldilocks.order`. -/
def canonU64EquivFin : { w : UInt64 // w.toNat < Goldilocks.order } ≃ Fin Goldilocks.order where
  toFun w := ⟨w.1.toNat, w.2⟩
  invFun n := ⟨UInt64.ofNat n.val, by
    have hp : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; omega
    have hlt : n.val < 2 ^ 64 := lt_trans n.isLt hp
    have hnat : (UInt64.ofNat n.val).toNat = n.val := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    rw [hnat]; exact n.isLt⟩
  left_inv w := by
    apply Subtype.ext; apply UInt64.toNat_inj.mp
    change (UInt64.ofNat w.1.toNat).toNat = w.1.toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt w.1.toNat_lt]
  right_inv n := by
    apply Fin.ext
    have hp : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; omega
    have hlt : n.val < 2 ^ 64 := lt_trans n.isLt hp
    change (UInt64.ofNat n.val).toNat = n.val
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

private theorem card_filter_not_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => ¬ p a).card = Fintype.card α - (Finset.univ.filter p).card := by
  have h := (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) p).trans
    Finset.card_univ
  omega

/-- Non-canonical `UInt64` fraction: `≤ 1 / 2 ^ 32`. -/
theorem card_nonCanonicalU64_le :
    ((Finset.univ.filter fun w : UInt64 => ¬ w.toNat < Goldilocks.order).card : ℝ) ≤
      (1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ) := by
  have hnc : (Finset.univ.filter fun w : UInt64 => ¬ w.toNat < Goldilocks.order).card =
      Fintype.card UInt64 - (Finset.univ.filter fun w : UInt64 => w.toNat < Goldilocks.order).card :=
    card_filter_not_eq (fun w : UInt64 => w.toNat < Goldilocks.order)
  have hcan : (Finset.univ.filter fun w : UInt64 => w.toNat < Goldilocks.order).card =
      Goldilocks.order := by
    rw [← Fintype.card_subtype, Fintype.card_congr canonU64EquivFin, Fintype.card_fin]
  rw [hnc, hcan, card_uint64]
  have hdiff : 2 ^ 64 - Goldilocks.order = 2 ^ 32 - 1 := by
    unfold Goldilocks.order; omega
  rw [hdiff]
  have h32pos : (0 : ℝ) < (2 : ℝ) ^ 32 := by positivity
  have h64eq : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hle : ((2 ^ 32 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 32 := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (2 ^ 32) 1)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h64eq]
  have hcancel : (1 / (2 : ℝ) ^ 32) * ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 32) = (2 : ℝ) ^ 32 := by
    generalize (2 : ℝ) ^ 32 = T at h32pos ⊢
    field_simp [h32pos.ne']
  rw [hcancel]
  exact hle

/-- One block of 12 consecutive non-canonical `UInt64`s has fraction `≤ 1 / 2 ^ 384`. -/
theorem fractionLE_block12_nonCanon (start : ℕ) (hstart : start + 12 ≤ 192) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        ∀ j : Fin 12, ¬ (ws ⟨start + j.val, by omega⟩).toNat < Goldilocks.order)
      (1 / (2 : ℝ) ^ 384) := by
  let badU : Finset UInt64 := Finset.univ.filter fun w : UInt64 => ¬ w.toNat < Goldilocks.order
  let inBlk (i : Fin 192) : Prop := start ≤ i.val ∧ i.val < start + 12
  have hcardIn : (Finset.univ.filter inBlk).card = 12 := by
    have heq : Finset.univ.filter inBlk =
        Finset.univ.image (fun j : Fin 12 => (⟨start + j.val, by omega⟩ : Fin 192)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, inBlk]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨i.val - start, by omega⟩, Fin.ext (by dsimp; omega)⟩,
             fun ⟨j, hj⟩ => by rw [← hj]; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
  have hcardOut : (Finset.univ.filter fun i : Fin 192 => ¬ inBlk i).card = 192 - 12 := by
    have hsum := (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 192))) (p := inBlk)).trans Finset.card_univ
    rw [hcardIn, Fintype.card_fin] at hsum; omega
  let S : Finset (Fin 192 → UInt64) :=
    Fintype.piFinset fun i : Fin 192 => if inBlk i then badU else Finset.univ
  have hScard : (S.card : ℝ) ≤ (1 / (2 : ℝ) ^ 384) * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
    rw [Fintype.card_piFinset, card_fin192_u64, Nat.cast_pow]
    have hprod : (∏ i : Fin 192, (if inBlk i then badU else Finset.univ).card : ℕ) =
        badU.card ^ 12 * (Fintype.card UInt64) ^ (192 - 12) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ inBlk]
      have hp1 : ∏ i ∈ Finset.univ.filter inBlk,
          (if inBlk i then badU else Finset.univ).card = badU.card ^ 12 := by
        calc ∏ i ∈ Finset.univ.filter inBlk, (if inBlk i then badU else Finset.univ).card
            = ∏ _i ∈ Finset.univ.filter inBlk, badU.card :=
              Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
          _ = badU.card ^ 12 := by rw [Finset.prod_const, hcardIn]
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ inBlk i),
          (if inBlk i then badU else Finset.univ).card = (Fintype.card UInt64) ^ (192 - 12) := by
        calc ∏ i ∈ Finset.univ.filter (fun i => ¬ inBlk i),
              (if inBlk i then badU else Finset.univ).card
            = ∏ _i ∈ Finset.univ.filter (fun i => ¬ inBlk i), (Finset.univ : Finset UInt64).card :=
              Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_filter.mp hi).2]
          _ = (Fintype.card UInt64) ^ (192 - 12) := by
              rw [Finset.prod_const, hcardOut, Finset.card_univ]
      rw [hp1, hp2]
    rw [hprod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have h12 : (badU.card : ℝ) ^ 12 ≤ ((1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) card_nonCanonicalU64_le 12
    have h384 : ((1 / (2 : ℝ) ^ 32) ^ 12) = 1 / (2 : ℝ) ^ 384 := by
      rw [div_pow, one_pow, ← pow_mul, show 32 * 12 = 384 by decide]
    calc (badU.card : ℝ) ^ 12 * (Fintype.card UInt64 : ℝ) ^ (192 - 12)
        ≤ ((1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ)) ^ 12 *
            (Fintype.card UInt64 : ℝ) ^ (192 - 12) :=
          mul_le_mul_of_nonneg_right h12 (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / (2 : ℝ) ^ 32) ^ 12 *
            ((Fintype.card UInt64 : ℝ) ^ 12 * (Fintype.card UInt64 : ℝ) ^ (192 - 12)) := by
          rw [mul_pow, mul_assoc]
      _ = (1 / (2 : ℝ) ^ 384) * (Fintype.card UInt64 : ℝ) ^ 192 := by
          rw [h384, ← pow_add, show 12 + (192 - 12) = 192 by decide]
  refine ⟨S, hScard, fun ws hws => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  by_cases hi : inBlk i
  · rw [ite_eq_left hi]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : i = ⟨start + (i.val - start), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq]
    exact hws ⟨i.val - start, by omega⟩
  · rw [ite_eq_right hi]
    exact Finset.mem_univ _

theorem fractionLE_fin_exists {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {p : Fin m → α → Prop} {e : ℝ} (hp : ∀ b : Fin m, FractionLE (p b) e) :
    FractionLE (fun a : α => ∃ b : Fin m, p b a) ((m : ℝ) * e) := by
  classical
  choose S hSc hSm using hp
  refine ⟨Finset.univ.biUnion S, ?_, fun a ⟨b, hb⟩ => Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hSm b a hb⟩⟩
  have hle : ((Finset.univ.biUnion S).card : ℝ) ≤ ∑ b : Fin m, ((S b).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  calc ((Finset.univ.biUnion S).card : ℝ)
      ≤ ∑ b : Fin m, ((S b).card : ℝ) := hle
    _ ≤ ∑ _b : Fin m, (e * (Fintype.card α : ℝ)) := Finset.sum_le_sum fun b _ => hSc b
    _ = ((m : ℝ) * e) * (Fintype.card α : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem xofScanExt5_of_steps {ws : Fin 192 → UInt64} {p0 p1 p2 p3 p4 p5 : ℕ}
    {c0 c1 c2 c3 c4 : Goldilocks}
    (h0 : xofScanBase ws p0 sampleFuel = some (p1, c0))
    (h1 : xofScanBase ws p1 sampleFuel = some (p2, c1))
    (h2 : xofScanBase ws p2 sampleFuel = some (p3, c2))
    (h3 : xofScanBase ws p3 sampleFuel = some (p4, c3))
    (h4 : xofScanBase ws p4 sampleFuel = some (p5, c4)) :
    xofScanExt5 ws p0 = some (p5, ⟨c0, c1, c2, c3, c4⟩) := by
  unfold xofScanExt5
  rw [h0]; simp only [opt_bind_some]
  rw [h1]; simp only [opt_bind_some]
  rw [h2]; simp only [opt_bind_some]
  rw [h3]; simp only [opt_bind_some]
  rw [h4]; rfl

theorem xofScanTwoExt5_of_steps {ws : Fin 192 → UInt64} {p0 p1 p2 : ℕ}
    {a b : GoldilocksExt5}
    (h1 : xofScanExt5 ws p0 = some (p1, a))
    (h2 : xofScanExt5 ws p1 = some (p2, b)) :
    xofScanTwoExt5 ws p0 = some (p2, a, b) := by
  unfold xofScanTwoExt5
  rw [h1]; simp only [opt_bind_some]
  rw [h2]; rfl

private theorem xofScanBase_of_exists_canon (ws : Fin 192 → UInt64) :
    ∀ (fuel pos k : ℕ) (_hk : k < fuel) (hlt : pos + k < 192),
      (ws ⟨pos + k, hlt⟩).toNat < Goldilocks.order →
      ∃ nextPos x, xofScanBase ws pos fuel = some (nextPos, x) ∧ pos < nextPos ∧ nextPos ≤ pos + k + 1
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | fuel + 1, pos, k, hk, hlt, hcan => by
    unfold xofScanBase
    have hp : pos < 192 := by omega
    rw [dite_eq_left hp]
    cases h0 : Goldilocks.ofCanonical? (ws ⟨pos, hp⟩) with
    | some v => exact ⟨pos + 1, v, rfl, by omega, by omega⟩
    | none =>
      cases k with
      | zero =>
        have hsome := (ofCanonical?_isSome_iff (ws ⟨pos, hp⟩)).mpr (by simpa using hcan)
        rw [h0] at hsome; cases hsome
      | succ k' =>
        obtain ⟨np, x, hrec, hgt, hle⟩ :=
          xofScanBase_of_exists_canon ws fuel (pos + 1) k' (by omega) (by omega)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hcan)
        exact ⟨np, x, hrec, by omega, by omega⟩

/-- **XOF Exhaustion Bound (`xofScanExt5 = none`):**
whenever `startPos + 60 ≤ 192`, `xofScanExt5 ws startPos = none` implies one of the 5 disjoint
12-word blocks in `[startPos, startPos + 60)` has ALL 12 words non-canonical, so
`FractionLE (fun ws => xofScanExt5 ws startPos = none) (5 / 2 ^ 384)`! -/
theorem fractionLE_xofScanExt5_none (startPos : ℕ) (hstart : startPos + 60 ≤ 192) :
    FractionLE (fun ws : Fin 192 → UInt64 => xofScanExt5 ws startPos = none)
      (5 / (2 : ℝ) ^ 384) := by
  have hunion : FractionLE (fun ws : Fin 192 → UInt64 =>
        ∃ b : Fin 5, ∀ j : Fin 12,
          ¬ (ws ⟨startPos + 12 * b.val + j.val, by omega⟩).toNat < Goldilocks.order)
      (5 / (2 : ℝ) ^ 384) := by
    have h := fractionLE_fin_exists (m := 5)
      (p := fun (b : Fin 5) (ws : Fin 192 → UInt64) => ∀ j : Fin 12,
        ¬ (ws ⟨startPos + 12 * b.val + j.val, by omega⟩).toNat < Goldilocks.order)
      (e := (1 / (2 : ℝ) ^ 384))
      (fun b => fractionLE_block12_nonCanon (startPos + 12 * b.val) (by omega))
    refine h.mono_right (by rw [mul_one_div, Nat.cast_ofNat])
  refine hunion.mono_left fun ws hnone => ?_
  by_contra hAllBlocks
  push Not at hAllBlocks
  have getB : ∀ (k : Fin 5) (p : ℕ), startPos ≤ p → p ≤ startPos + 12 * k.val →
      ∃ np x, xofScanBase ws p sampleFuel = some (np, x) ∧ startPos ≤ np ∧ np ≤ startPos + 12 * (k.val + 1) := by
    intro k p hlo hhi
    let b : Fin 5 := ⟨(p - startPos + 11) / 12, by omega⟩
    obtain ⟨j, hj⟩ := hAllBlocks b
    have hlt : p + (startPos + 12 * b.val + j.val - p) < 192 := by simp only [b]; omega
    have hcan : (ws ⟨p + (startPos + 12 * b.val + j.val - p), hlt⟩).toNat < Goldilocks.order := by
      have heq : (⟨p + (startPos + 12 * b.val + j.val - p), hlt⟩ : Fin 192) =
          ⟨startPos + 12 * b.val + j.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [heq]; exact hj
    obtain ⟨np, x, hs, hgt, hle⟩ := xofScanBase_of_exists_canon ws sampleFuel p
      (startPos + 12 * b.val + j.val - p) (by unfold sampleFuel; simp only [b]; omega) hlt hcan
    exact ⟨np, x, hs, by omega, by simp only [b] at hle; omega⟩
  obtain ⟨p1, c0, hs0, hl1, hp1⟩ := getB 0 startPos le_rfl (by omega)
  obtain ⟨p2, c1, hs1, hl2, hp2⟩ := getB 1 p1 hl1 (by simpa using hp1)
  obtain ⟨p3, c2, hs2, hl3, hp3⟩ := getB 2 p2 hl2 (by simpa using hp2)
  obtain ⟨p4, c3, hs3, hl4, hp4⟩ := getB 3 p3 hl3 (by simpa using hp3)
  obtain ⟨p5, c4, hs4, _, _⟩ := getB 4 p4 hl4 (by simpa using hp4)
  have hsome : xofScanExt5 ws startPos = some (p5, ⟨c0, c1, c2, c3, c4⟩) :=
    xofScanExt5_of_steps hs0 hs1 hs2 hs3 hs4
  rw [hsome] at hnone; cases hnone

/-- **XOF Two-Element Exhaustion Bound (`xofScanTwoExt5 ws 0 = none`):** `≤ 10 / 2 ^ 384`. -/
theorem fractionLE_xofScanTwoExt5_none :
    FractionLE (fun ws : Fin 192 → UInt64 => xofScanTwoExt5 ws 0 = none)
      (10 / (2 : ℝ) ^ 384) := by
  have hunion : FractionLE (fun ws : Fin 192 → UInt64 =>
        ∃ b : Fin 10, ∀ j : Fin 12,
          ¬ (ws ⟨12 * b.val + j.val, by omega⟩).toNat < Goldilocks.order)
      (10 / (2 : ℝ) ^ 384) := by
    have h := fractionLE_fin_exists (m := 10)
      (p := fun (b : Fin 10) (ws : Fin 192 → UInt64) => ∀ j : Fin 12,
        ¬ (ws ⟨12 * b.val + j.val, by omega⟩).toNat < Goldilocks.order)
      (e := (1 / (2 : ℝ) ^ 384))
      (fun b => fractionLE_block12_nonCanon (12 * b.val) (by omega))
    refine h.mono_right (by rw [mul_one_div, Nat.cast_ofNat])
  refine hunion.mono_left fun ws hnone => ?_
  by_contra hAllBlocks
  push Not at hAllBlocks
  have getB : ∀ (k : Fin 10) (p : ℕ), p ≤ 12 * k.val →
      ∃ np x, xofScanBase ws p sampleFuel = some (np, x) ∧ np ≤ 12 * (k.val + 1) := fun k p hp => by
    let b : Fin 10 := ⟨(p + 11) / 12, by omega⟩
    obtain ⟨j, hj⟩ := hAllBlocks b
    have hlt : p + (12 * b.val + j.val - p) < 192 := by simp only [b]; omega
    have hcan : (ws ⟨p + (12 * b.val + j.val - p), hlt⟩).toNat < Goldilocks.order := by
      have heq : (⟨p + (12 * b.val + j.val - p), hlt⟩ : Fin 192) =
          ⟨12 * b.val + j.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [heq]; exact hj
    obtain ⟨np, x, hs, _, hle⟩ := xofScanBase_of_exists_canon ws sampleFuel p
      (12 * b.val + j.val - p) (by unfold sampleFuel; simp only [b]; omega) hlt hcan
    exact ⟨np, x, hs, by simp only [b] at hle; omega⟩
  obtain ⟨p1, a0, ha0, hp1⟩ := getB 0 0 (by omega)
  obtain ⟨p2, a1, ha1, hp2⟩ := getB 1 p1 (by simpa using hp1)
  obtain ⟨p3, a2, ha2, hp3⟩ := getB 2 p2 (by simpa using hp2)
  obtain ⟨p4, a3, ha3, hp4⟩ := getB 3 p3 (by simpa using hp3)
  obtain ⟨p5, a4, ha4, hp5⟩ := getB 4 p4 (by simpa using hp4)
  obtain ⟨p6, b0, hb0, hp6⟩ := getB 5 p5 (by simpa using hp5)
  obtain ⟨p7, b1, hb1, hp7⟩ := getB 6 p6 (by simpa using hp6)
  obtain ⟨p8, b2, hb2, hp8⟩ := getB 7 p7 (by simpa using hp7)
  obtain ⟨p9, b3, hb3, hp9⟩ := getB 8 p8 (by simpa using hp8)
  obtain ⟨p10, b4, hb4, _⟩ := getB 9 p9 (by simpa using hp9)
  have h1 : xofScanExt5 ws 0 = some (p5, ⟨a0, a1, a2, a3, a4⟩) :=
    xofScanExt5_of_steps ha0 ha1 ha2 ha3 ha4
  have h2 : xofScanExt5 ws p5 = some (p10, ⟨b0, b1, b2, b3, b4⟩) :=
    xofScanExt5_of_steps hb0 hb1 hb2 hb3 hb4
  have hboth : xofScanTwoExt5 ws 0 = some (p10, ⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩) :=
    xofScanTwoExt5_of_steps h1 h2
  rw [hboth] at hnone; cases hnone

/-- Stopping index of `xofScanBase` (if `some (nextPos, x)`, the unique canonical index is `nextPos - 1`). -/
private theorem xofScanBase_spec (ws : Fin 192 → UInt64) :
    ∀ (fuel pos nextPos : ℕ) (x : Goldilocks),
      xofScanBase ws pos fuel = some (nextPos, x) →
      ∃ (h1 : pos < nextPos) (h2 : nextPos ≤ 192),
        nextPos - pos ≤ fuel ∧
        (∀ j : ℕ, pos ≤ j → (hj : j < nextPos - 1) → ¬ (ws ⟨j, by omega⟩).toNat < Goldilocks.order) ∧
        Goldilocks.ofCanonical? (ws ⟨nextPos - 1, by omega⟩) = some x
  | 0, _, _, _, h => by simp [xofScanBase] at h
  | fuel + 1, pos, nextPos, x, h => by
    unfold xofScanBase at h
    split_ifs at h with hp
    · cases h0 : Goldilocks.ofCanonical? (ws ⟨pos, hp⟩) with
      | some v =>
        simp only [h0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, by omega, by omega, fun j h1 h2 => by omega, h0⟩
      | none =>
        simp only [h0] at h
        have hnc : ¬ (ws ⟨pos, hp⟩).toNat < Goldilocks.order := by
          intro hc
          have hs := (ofCanonical?_isSome_iff (ws ⟨pos, hp⟩)).mpr hc
          rw [h0] at hs; cases hs
        obtain ⟨h1, h2, h3, h4, h5⟩ := xofScanBase_spec ws fuel (pos + 1) nextPos x h
        refine ⟨by omega, h2, by omega, fun j hj1 hj2 => ?_, h5⟩
        by_cases heq : j = pos
        · subst heq; exact hnc
        · exact h4 j (by omega) hj2

private theorem xofScanBase_eq_of_spec (ws : Fin 192 → UInt64) :
    ∀ (fuel pos idx : ℕ) (hlt : idx < 192) (x : Goldilocks),
      pos ≤ idx → idx - pos < fuel →
      (∀ j : ℕ, pos ≤ j → (hj : j < idx) → ¬ (ws ⟨j, by omega⟩).toNat < Goldilocks.order) →
      Goldilocks.ofCanonical? (ws ⟨idx, hlt⟩) = some x →
      xofScanBase ws pos fuel = some (idx + 1, x)
  | 0, _, _, _, _, _, hfuel, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, pos, idx, hlt, x, hle, hfuel, hnc, hcan => by
    unfold xofScanBase
    rw [dite_eq_left (by omega : pos < 192)]
    by_cases heq : pos = idx
    · subst heq; rw [hcan]
    · have hlt' : pos < idx := by omega
      have h0 : Goldilocks.ofCanonical? (ws ⟨pos, by omega⟩) = none := by
        cases hc : Goldilocks.ofCanonical? (ws ⟨pos, by omega⟩) with
        | none => rfl
        | some v =>
          have := (ofCanonical?_isSome_iff (ws ⟨pos, by omega⟩)).mp (by simp [hc])
          exact absurd this (hnc pos le_rfl hlt')
      rw [h0]
      exact xofScanBase_eq_of_spec ws fuel (pos + 1) idx hlt x (by omega) (by omega)
        (fun j hj1 hj2 => hnc j (by omega) hj2) hcan

/-- Bijection between 5 canonical `UInt64`s and `Fp5Model` via `GoldilocksExt5.toModel`. -/
noncomputable def fiveCanonEquivFp5 :
    (Fin 5 → { w : UInt64 // w.toNat < Goldilocks.order }) ≃ Fp5Model :=
  (Equiv.ofBijective
    (fun f : Fin 5 → { w : UInt64 // w.toNat < Goldilocks.order } =>
      GoldilocksExt5.toModel
        ⟨⟨(f 0).1, (uint64_lt_goldilocksOrder_iff _).mpr (f 0).2⟩,
         ⟨(f 1).1, (uint64_lt_goldilocksOrder_iff _).mpr (f 1).2⟩,
         ⟨(f 2).1, (uint64_lt_goldilocksOrder_iff _).mpr (f 2).2⟩,
         ⟨(f 3).1, (uint64_lt_goldilocksOrder_iff _).mpr (f 3).2⟩,
         ⟨(f 4).1, (uint64_lt_goldilocksOrder_iff _).mpr (f 4).2⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun f g h => by
        have hg := goldilocksExt5_toModel_injective h
        funext k
        fin_cases k <;> dsimp only
        · exact Subtype.ext (congrArg (fun x : GoldilocksExt5 => x.c0.val) hg)
        · exact Subtype.ext (congrArg (fun x : GoldilocksExt5 => x.c1.val) hg)
        · exact Subtype.ext (congrArg (fun x : GoldilocksExt5 => x.c2.val) hg)
        · exact Subtype.ext (congrArg (fun x : GoldilocksExt5 => x.c3.val) hg)
        · exact Subtype.ext (congrArg (fun x : GoldilocksExt5 => x.c4.val) hg),
      by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr canonU64EquivFin,
          Fintype.card_fin, Fp5Model.card_fp5Model]⟩))

/-- Opaque finset of 5 canonical `UInt64`s (prevents `whnf` from unfolding `Fintype.piFinset`). -/
@[irreducible] private noncomputable def canonVecs5 : Finset (Fin 5 → UInt64) :=
  Fintype.piFinset fun _ : Fin 5 =>
    Finset.univ.filter fun w : UInt64 => w.toNat < Goldilocks.order

private theorem mem_canonVecs5 {v : Fin 5 → UInt64} :
    v ∈ canonVecs5 ↔ ∀ k : Fin 5, (v k).toNat < Goldilocks.order := by
  unfold canonVecs5
  simp [Fintype.mem_piFinset]

private theorem card_canonVecs5 : canonVecs5.card = Fintype.card Fp5Model := by
  unfold canonVecs5
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Fintype.card_subtype, Fintype.card_congr canonU64EquivFin, Fintype.card_fin,
    Fp5Model.card_fp5Model]

set_option maxRecDepth 2000 in
/-- **Exact Constant-1 `FractionLE` for `xofScanExt5` (`some` event):**
for ANY `startPos ≤ 192` and ANY predicate `P : (Fin startPos → UInt64) → Fp5Model → Prop` with
`∀ pref, FractionLE (P pref) e`, the set of `ws : Fin 192 → UInt64` where
`xofScanExt5 ws startPos = some (_, x)` and `P pref (GoldilocksExt5.toModel x)` has exact
fraction **`≤ e`** (constant 1 — NO rejection blowup!). -/
theorem fractionLE_xofScanExt5_cond (startPos : ℕ) (hstart : startPos ≤ 192)
    (P : (Fin startPos → UInt64) → Fp5Model → Prop) {e : ℝ}
    (hP : ∀ pref : Fin startPos → UInt64, FractionLE (P pref) e) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        ∃ endPos x, xofScanExt5 ws startPos = some (endPos, x) ∧
          P (fun i : Fin startPos => ws ⟨i.val, by omega⟩) (GoldilocksExt5.toModel x)) e := by
  classical
  -- Wait: if `startPos ≥ 192`, `xofScanExt5` is always `none`.
  by_cases hst : startPos < 192
  swap
  · refine ⟨∅, by
      have he0 : 0 ≤ e := (hP (fun _ => 0)).nonneg
      simp; positivity, fun ws ⟨endPos, x, hscan, _⟩ => ?_⟩
    unfold xofScanExt5 at hscan
    rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p1, c0⟩, hs0, _⟩
    obtain ⟨h1, h2, _⟩ := xofScanBase_spec ws sampleFuel startPos p1 c0 hs0
    omega
  -- For `startPos < 192`, partition `{ ws | (xofScanExt5 ws startPos).isSome }` by the
  -- stopping 5-tuple `idxs : Fin 5 → Fin 192`!
  let validTuple (idxs : Fin 5 → Fin 192) : Prop :=
    startPos ≤ (idxs 0).val ∧
    StrictMono idxs ∧
    (idxs 0).val - startPos < sampleFuel ∧
    (idxs 1).val - ((idxs 0).val + 1) < sampleFuel ∧
    (idxs 2).val - ((idxs 1).val + 1) < sampleFuel ∧
    (idxs 3).val - ((idxs 2).val + 1) < sampleFuel ∧
    (idxs 4).val - ((idxs 3).val + 1) < sampleFuel
  let fiber (idxs : Fin 5 → Fin 192) : Finset (Fin 192 → UInt64) :=
    Finset.univ.filter fun ws =>
      (∀ k : Fin 5, (ws (idxs k)).toNat < Goldilocks.order) ∧
      (∀ j : Fin 192, startPos ≤ j.val → j.val < (idxs 4).val →
        (∀ k : Fin 5, j ≠ idxs k) → ¬ (ws j).toNat < Goldilocks.order)
  let hitSet : Finset (Fin 192 → UInt64) :=
    Finset.univ.filter fun ws =>
      ∃ endPos x, xofScanExt5 ws startPos = some (endPos, x) ∧
        P (fun i : Fin startPos => ws ⟨i.val, by omega⟩) (GoldilocksExt5.toModel x)
  -- For each valid tuple `idxs`, fiber membership implies `xofScanExt5` picks exactly `idxs`.
  have hfiber_eval : ∀ idxs, validTuple idxs → ∀ ws (hws : ws ∈ fiber idxs),
      ∃ x : GoldilocksExt5,
        xofScanExt5 ws startPos = some ((idxs 4).val + 1, x) ∧
        GoldilocksExt5.toModel x = fiveCanonEquivFp5 (fun k : Fin 5 =>
          ⟨ws (idxs k), (Finset.mem_filter.mp hws).2.1 k⟩) := by
    intro idxs hv ws hws
    obtain ⟨hcan, hnc⟩ := (Finset.mem_filter.mp hws).2
    obtain ⟨hv0, hMono, hf0, hf1, hf2, hf3, hf4⟩ := hv
    have h01 : (idxs 0).val < (idxs 1).val := hMono (by decide : (0 : Fin 5) < 1)
    have h12 : (idxs 1).val < (idxs 2).val := hMono (by decide : (1 : Fin 5) < 2)
    have h23 : (idxs 2).val < (idxs 3).val := hMono (by decide : (2 : Fin 5) < 3)
    have h34 : (idxs 3).val < (idxs 4).val := hMono (by decide : (3 : Fin 5) < 4)
    have hofC : ∀ k : Fin 5, Goldilocks.ofCanonical? (ws (idxs k)) =
        some ⟨ws (idxs k), (uint64_lt_goldilocksOrder_iff _).mpr (hcan k)⟩ := fun k => by
      have hk : ws (idxs k) < (0xFFFFFFFF00000001 : UInt64) :=
        (uint64_lt_goldilocksOrder_iff _).mpr (hcan k)
      simp [Goldilocks.ofCanonical?, hk]
    have hstep : ∀ (p : ℕ) (k : Fin 5), startPos ≤ p → p ≤ (idxs k).val → (idxs k).val - p < sampleFuel →
        (∀ k' : Fin 5, k'.val < k.val → (idxs k').val < p) →
        xofScanBase ws p sampleFuel =
          some ((idxs k).val + 1, ⟨ws (idxs k), (uint64_lt_goldilocksOrder_iff _).mpr (hcan k)⟩) := by
      intro p k hpge hple hpf hprev
      refine xofScanBase_eq_of_spec ws sampleFuel p (idxs k).val (idxs k).isLt _ hple hpf ?_ (hofC k)
      intro j hj1 hj2
      have hle4 : (idxs k).val ≤ (idxs 4).val := hMono.monotone (Fin.le_last k)
      refine hnc ⟨j, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) ?_
      intro k' heq
      have hval : j = (idxs k').val := congrArg Fin.val heq
      by_cases hlt : k'.val < k.val
      · have := hprev k' hlt; omega
      · have hge : (idxs k).val ≤ (idxs k').val := hMono.monotone (show k ≤ k' from Nat.le_of_not_lt hlt)
        omega
    have hs0 := hstep startPos 0 le_rfl hv0 hf0 (fun _ h => by omega)
    have hs1 := hstep ((idxs 0).val + 1) 1 (by omega) (by omega) hf1
      (fun k' h => by
        have hk0 : k' = 0 := Fin.ext (by change k'.val < 1 at h; omega)
        subst hk0; omega)
    have hs2 := hstep ((idxs 1).val + 1) 2 (by omega) (by omega) hf2
      (fun k' h => by
        have hle1 : k' ≤ 1 := by change k'.val ≤ 1; change k'.val < 2 at h; omega
        have := hMono.monotone hle1; exact Nat.lt_succ_of_le this)
    have hs3 := hstep ((idxs 2).val + 1) 3 (by omega) (by omega) hf3
      (fun k' h => by
        have hle2 : k' ≤ 2 := by change k'.val ≤ 2; change k'.val < 3 at h; omega
        have := hMono.monotone hle2; exact Nat.lt_succ_of_le this)
    have hs4 := hstep ((idxs 3).val + 1) 4 (by omega) (by omega) hf4
      (fun k' h => by
        have hle3 : k' ≤ 3 := by change k'.val ≤ 3; change k'.val < 4 at h; omega
        have := hMono.monotone hle3; exact Nat.lt_succ_of_le this)
    refine ⟨⟨⟨ws (idxs 0), (uint64_lt_goldilocksOrder_iff _).mpr (hcan 0)⟩,
      ⟨ws (idxs 1), (uint64_lt_goldilocksOrder_iff _).mpr (hcan 1)⟩,
      ⟨ws (idxs 2), (uint64_lt_goldilocksOrder_iff _).mpr (hcan 2)⟩,
      ⟨ws (idxs 3), (uint64_lt_goldilocksOrder_iff _).mpr (hcan 3)⟩,
      ⟨ws (idxs 4), (uint64_lt_goldilocksOrder_iff _).mpr (hcan 4)⟩⟩,
      xofScanExt5_of_steps hs0 hs1 hs2 hs3 hs4, rfl⟩
  -- Every `ws ∈ hitSet` lies in `fiber idxs` for a unique valid tuple `idxs`.
  have hcover : hitSet ⊆ (Finset.univ.filter validTuple).biUnion (fun idxs => hitSet ∩ fiber idxs) := by
    intro ws hws
    obtain ⟨endPos, x, hscan, _⟩ := (Finset.mem_filter.mp hws).2
    unfold xofScanExt5 at hscan
    rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p1, c0⟩, hs0, hscan⟩
    rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p2, c1⟩, hs1, hscan⟩
    rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p3, c2⟩, hs2, hscan⟩
    rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p4, c3⟩, hs3, hscan⟩
    rcases Option.bind_eq_some_iff.mp hscan with ⟨⟨p5, c4⟩, hs4, hscan⟩
    obtain ⟨sp0_1, sp0_2, sp0_3, sp0_4, sp0_5⟩ := xofScanBase_spec ws sampleFuel startPos p1 c0 hs0
    obtain ⟨sp1_1, sp1_2, sp1_3, sp1_4, sp1_5⟩ := xofScanBase_spec ws sampleFuel p1 p2 c1 hs1
    obtain ⟨sp2_1, sp2_2, sp2_3, sp2_4, sp2_5⟩ := xofScanBase_spec ws sampleFuel p2 p3 c2 hs2
    obtain ⟨sp3_1, sp3_2, sp3_3, sp3_4, sp3_5⟩ := xofScanBase_spec ws sampleFuel p3 p4 c3 hs3
    obtain ⟨sp4_1, sp4_2, sp4_3, sp4_4, sp4_5⟩ := xofScanBase_spec ws sampleFuel p4 p5 c4 hs4
    let idxs : Fin 5 → Fin 192 := ![⟨p1 - 1, by omega⟩, ⟨p2 - 1, by omega⟩,
      ⟨p3 - 1, by omega⟩, ⟨p4 - 1, by omega⟩, ⟨p5 - 1, by omega⟩]
    have hidxsMono : StrictMono idxs := fun i j hij => by
      have hi : i.val < j.val := hij
      have hval : ∀ k : Fin 5, (idxs k).val =
          if k.val = 0 then p1 - 1 else if k.val = 1 then p2 - 1
          else if k.val = 2 then p3 - 1 else if k.val = 3 then p4 - 1 else p5 - 1 := by
        intro k; fin_cases k <;> rfl
      change (idxs i).val < (idxs j).val
      rw [hval i, hval j]
      split_ifs <;> omega
    refine Finset.mem_biUnion.mpr ⟨idxs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_inter.mpr ⟨hws, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩⟩
    · refine ⟨by simp [idxs]; omega, hidxsMono, by simp [idxs]; omega,
        by simp [idxs]; omega, by simp [idxs]; omega, by simp [idxs]; omega, by simp [idxs]; omega⟩
    · intro k; fin_cases k
      · exact (ofCanonical?_isSome_iff _).mp (by simp [idxs, sp0_5])
      · exact (ofCanonical?_isSome_iff _).mp (by simp [idxs, sp1_5])
      · exact (ofCanonical?_isSome_iff _).mp (by simp [idxs, sp2_5])
      · exact (ofCanonical?_isSome_iff _).mp (by simp [idxs, sp3_5])
      · exact (ofCanonical?_isSome_iff _).mp (by simp [idxs, sp4_5])
    · intro j hj1 hj2 hne
      have hne0 : j.val ≠ p1 - 1 := fun h => hne 0 (Fin.ext h)
      have hne1 : j.val ≠ p2 - 1 := fun h => hne 1 (Fin.ext h)
      have hne2 : j.val ≠ p3 - 1 := fun h => hne 2 (Fin.ext h)
      have hne3 : j.val ≠ p4 - 1 := fun h => hne 3 (Fin.ext h)
      simp only [idxs, Matrix.cons_val_four] at hj2
      by_cases h0 : j.val < p1 - 1
      · exact sp0_4 j.val hj1 h0
      · by_cases h1 : j.val < p2 - 1
        · exact sp1_4 j.val (by omega) h1
        · by_cases h2 : j.val < p3 - 1
          · exact sp2_4 j.val (by omega) h2
          · by_cases h3 : j.val < p4 - 1
            · exact sp3_4 j.val (by omega) h3
            · exact sp4_4 j.val (by omega) hj2
  -- Valid fibers are pairwise disjoint!
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter validTuple) : Set (Fin 5 → Fin 192)) fiber := by
    intro a ha b hb hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ws hwa hwb
    obtain ⟨xa, hsa, _⟩ := hfiber_eval a (Finset.mem_filter.mp ha).2 ws hwa
    obtain ⟨xb, hsb, _⟩ := hfiber_eval b (Finset.mem_filter.mp hb).2 ws hwb
    -- Both `a` and `b` are the exact 5 canonical indices in `[startPos, (a 4)]`!
    obtain ⟨hca, hnca⟩ := (Finset.mem_filter.mp hwa).2
    obtain ⟨hcb, hncb⟩ := (Finset.mem_filter.mp hwb).2
    have hva := (Finset.mem_filter.mp ha).2
    have hvb := (Finset.mem_filter.mp hb).2
    have haMono : StrictMono a := hva.2.1
    have hbMono : StrictMono b := hvb.2.1
    have h4eq : (a 4).val = (b 4).val := by
      have := Option.some.inj (hsa.symm.trans hsb)
      have := congrArg Prod.fst this; omega
    -- Every `a k` is in `range b` and vice versa; since both are strictly increasing, `a = b`!
    have hmemAB : ∀ k : Fin 5, ∃ k' : Fin 5, a k = b k' := fun k => by
      by_cases hk4 : k = 4
      · exact ⟨4, Fin.ext (by rw [hk4, h4eq])⟩
      · have hlt : (a k).val < (b 4).val := by
          rw [← h4eq]; exact haMono (lt_of_le_of_ne (Fin.le_last k) hk4)
        have hge : startPos ≤ (a k).val := le_trans hva.1 (haMono.monotone (Fin.zero_le k))
        by_contra hall; push Not at hall
        exact hncb (a k) hge hlt hall (hca k)
    have hmemBA : ∀ k : Fin 5, ∃ k' : Fin 5, b k = a k' := fun k => by
      by_cases hk4 : k = 4
      · exact ⟨4, Fin.ext (by rw [hk4, h4eq])⟩
      · have hlt : (b k).val < (a 4).val := by
          rw [h4eq]; exact hbMono (lt_of_le_of_ne (Fin.le_last k) hk4)
        have hge : startPos ≤ (b k).val := le_trans hvb.1 (hbMono.monotone (Fin.zero_le k))
        by_contra hall; push Not at hall
        exact hnca (b k) hge hlt hall (hcb k)
    have heq : a = b := by
      have himg : Finset.univ.image a = Finset.univ.image b := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ => let ⟨k', hk'⟩ := hmemAB k; ⟨k', hk'.symm.trans hk⟩,
               fun ⟨k, hk⟩ => let ⟨k', hk'⟩ := hmemBA k; ⟨k', hk'.symm.trans hk⟩⟩
      funext k
      -- Order-preserving bijection between `Fin 5` and `Finset.univ.image a` is unique.
      have hltCard : ∀ (f : Fin 5 → Fin 192), StrictMono f → ∀ i : Fin 5,
          ((Finset.univ.image f).filter (· < f i)).card = i.val := fun f hf i => by
        have hsub : (Finset.univ.image f).filter (· < f i) =
            (Finset.univ.filter (· < i)).image f := by
          ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨j, hj⟩, hlt⟩ => ⟨j, hf.lt_iff_lt.mp (hj ▸ hlt), hj⟩,
                 fun ⟨j, hlt, hj⟩ => ⟨⟨j, hj⟩, hj ▸ hf hlt⟩⟩
        rw [hsub, Finset.card_image_of_injective _ hf.injective]
        have hfc : (Finset.univ.filter (· < i)).card = i.val := by
          have : Finset.univ.filter (· < i) = (Finset.range i.val).attach.map
              ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
               fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Fin.lt_def]
            exact ⟨fun h => ⟨⟨j.val, Finset.mem_range.mpr h⟩, Fin.ext rfl⟩,
                   fun ⟨⟨v, hv⟩, hjeq⟩ => by rw [← hjeq]; exact Finset.mem_range.mp hv⟩
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        exact hfc
      obtain ⟨k', hk'⟩ := hmemAB k
      have hkEq : k.val = k'.val := by
        rw [← hltCard a haMono k, ← hltCard b hbMono k', himg, hk']
      rw [hk', show k' = k from Fin.ext hkEq.symm]
    exact hne heq
  -- On each valid fiber `idxs`, `hitSet ∩ fiber idxs` has card `≤ e * (fiber idxs).card`!
  have hfiber_bound : ∀ idxs ∈ Finset.univ.filter validTuple,
      ((hitSet ∩ fiber idxs).card : ℝ) ≤ e * ((fiber idxs).card : ℝ) := by
    intro idxs hidxs
    have hv : validTuple idxs := (Finset.mem_filter.mp hidxs).2
    have hInj : Function.Injective idxs := hv.2.1.injective
    let inIdxs (j : Fin 192) : Prop := ∃ k : Fin 5, idxs k = j
    -- Split `Fin 192 → UInt64` into `(Fin 5 → UInt64)` on `idxs` and `Rest := {j // ¬ inIdxs j} → UInt64`!
    let Rest := { j : Fin 192 // ¬ inIdxs j } → UInt64
    let splitEquiv : (Fin 192 → UInt64) ≃ (Fin 5 → UInt64) × Rest :=
      { toFun := fun ws => (fun k => ws (idxs k), fun j => ws j.1)
        invFun := fun ⟨v, r⟩ j =>
          if h : inIdxs j then v h.choose else r ⟨j, h⟩
        left_inv := fun ws => by
          funext j
          dsimp only
          by_cases h : inIdxs j
          · rw [dite_eq_left h]; exact congrArg ws h.choose_spec
          · rw [dite_eq_right h]
        right_inv := fun ⟨v, r⟩ => by
          apply Prod.ext
          · funext k
            dsimp only
            have hk : inIdxs (idxs k) := ⟨k, rfl⟩
            rw [dite_eq_left hk]
            exact congrArg v (hInj hk.choose_spec)
          · funext k
            dsimp only
            rw [dite_eq_right k.2] }
    let goodRest : Finset Rest := Finset.univ.filter fun r =>
      ∀ j : { j : Fin 192 // ¬ inIdxs j },
        startPos ≤ j.1.val → j.1.val < (idxs 4).val → ¬ (r j).toNat < Goldilocks.order
    -- `fiber idxs` corresponds bijectively under `splitEquiv` to `canonVecs5 ×ˢ goodRest`!
    have hfibImg : (fiber idxs).map splitEquiv.toEmbedding = canonVecs5 ×ˢ goodRest := by
      ext ⟨v, r⟩
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product, mem_canonVecs5,
        goodRest, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ws, hws, heq⟩
        obtain ⟨hcan, hnc⟩ := (Finset.mem_filter.mp hws).2
        have hv' : v = fun k => ws (idxs k) := (congrArg Prod.fst heq).symm
        have hr' : r = fun j => ws j.1 := (congrArg Prod.snd heq).symm
        rw [hv', hr']
        exact ⟨hcan, fun j h1 h2 => hnc j.1 h1 h2 fun k hk => j.2 ⟨k, hk.symm⟩⟩
      · rintro ⟨hv', hr'⟩
        refine ⟨splitEquiv.symm (v, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          splitEquiv.apply_symm_apply (v, r)⟩
        · intro k
          have hk : splitEquiv.symm (v, r) (idxs k) = v k :=
            congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply (v, r))) k
          rw [hk]; exact hv' k
        · intro j h1 h2 hne
          have hni : ¬ inIdxs j := fun ⟨k, hk⟩ => hne k hk.symm
          have hj : splitEquiv.symm (v, r) j = r ⟨j, hni⟩ :=
            congrFun (congrArg Prod.snd (splitEquiv.apply_symm_apply (v, r))) ⟨j, hni⟩
          rw [hj]; exact hr' ⟨j, hni⟩ h1 h2
    have hfibCard : (fiber idxs).card = canonVecs5.card * goodRest.card := by
      rw [← Finset.card_map splitEquiv.toEmbedding, hfibImg, Finset.card_product]
    -- Every `i < startPos` is outside `inIdxs` (since `startPos ≤ idxs 0 < ... < idxs 4`),
    -- so `pref` depends ONLY on `r : Rest`!
    have hprefNotIn : ∀ i : Fin startPos, ¬ inIdxs ⟨i.val, by omega⟩ := by
      rintro i ⟨k, hk⟩
      have hval : (idxs k).val = i.val := congrArg Fin.val hk
      have hge : startPos ≤ (idxs k).val := le_trans hv.1 (hv.2.1.monotone (Fin.zero_le k))
      omega
    let prefOfRest (r : Rest) : Fin startPos → UInt64 :=
      fun i => r ⟨⟨i.val, by omega⟩, hprefNotIn i⟩
    -- Slice `hitSet ∩ fiber idxs` by `r ∈ goodRest`.
    have hsubSigma : ((hitSet ∩ fiber idxs).map splitEquiv.toEmbedding).card ≤
        ∑ r ∈ goodRest,
          (canonVecs5.filter fun v =>
            ∃ hv_can : ∀ k : Fin 5, (v k).toNat < Goldilocks.order,
              P (prefOfRest r) (fiveCanonEquivFp5 fun k => ⟨v k, hv_can k⟩)).card := by
      have hsub : (hitSet ∩ fiber idxs).map splitEquiv.toEmbedding ⊆
          goodRest.biUnion fun r =>
            (canonVecs5.filter fun v =>
              ∃ hv_can : ∀ k : Fin 5, (v k).toNat < Goldilocks.order,
                P (prefOfRest r) (fiveCanonEquivFp5 fun k => ⟨v k, hv_can k⟩)).map
              ⟨fun v => (v, r), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨ws, hws, rfl⟩
        rcases Finset.mem_inter.mp hws with ⟨hHit, hFib⟩
        have hmemProd : splitEquiv ws ∈ canonVecs5 ×ˢ goodRest := by
          rw [← hfibImg]; exact Finset.mem_map.mpr ⟨ws, hFib, rfl⟩
        have hvMem : (splitEquiv ws).1 ∈ canonVecs5 := (Finset.mem_product.mp hmemProd).1
        have hrMem : (splitEquiv ws).2 ∈ goodRest := (Finset.mem_product.mp hmemProd).2
        refine Finset.mem_biUnion.mpr ⟨(splitEquiv ws).2, hrMem, Finset.mem_map.mpr
          ⟨(splitEquiv ws).1, Finset.mem_filter.mpr ⟨hvMem, ?_⟩, rfl⟩⟩
        obtain ⟨endPos, x, hscan, hPws⟩ := (Finset.mem_filter.mp hHit).2
        obtain ⟨x', hscan', hmod'⟩ := hfiber_eval idxs hv ws hFib
        have hxEq : x = x' := congrArg Prod.snd (Option.some.inj (hscan.symm.trans hscan'))
        subst hxEq
        refine ⟨(Finset.mem_filter.mp hFib).2.1, ?_⟩
        have hprefEq : prefOfRest (splitEquiv ws).2 = fun i : Fin startPos => ws ⟨i.val, by omega⟩ := rfl
        change P (prefOfRest (splitEquiv ws).2)
          (fiveCanonEquivFp5 fun k => ⟨ws (idxs k), (Finset.mem_filter.mp hFib).2.1 k⟩)
        rw [hprefEq, ← hmod']
        exact hPws
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun r _ => by rw [Finset.card_map]
    -- For each `r ∈ goodRest`, the filtered `canonVecs5` card is `≤ e * Fintype.card Fp5Model`!
    have hslice : ∀ r ∈ goodRest,
        ((canonVecs5.filter fun v =>
          ∃ hv_can : ∀ k : Fin 5, (v k).toNat < Goldilocks.order,
            P (prefOfRest r) (fiveCanonEquivFp5 fun k => ⟨v k, hv_can k⟩)).card : ℝ) ≤
        e * (Fintype.card Fp5Model : ℝ) := by
      intro r _
      obtain ⟨Sp, hSpCard, hSpMem⟩ := hP (prefOfRest r)
      let embedCan : (Fin 5 → { w : UInt64 // w.toNat < Goldilocks.order }) ↪ (Fin 5 → UInt64) :=
        ⟨fun f k => (f k).1, fun f g h => by funext k; exact Subtype.ext (congrFun h k)⟩
      have hsubSp : (canonVecs5.filter fun v =>
          ∃ hv_can : ∀ k : Fin 5, (v k).toNat < Goldilocks.order,
            P (prefOfRest r) (fiveCanonEquivFp5 fun k => ⟨v k, hv_can k⟩)) ⊆
          (Sp.map fiveCanonEquivFp5.symm.toEmbedding).map embedCan := by
        intro v hv'
        have hvEx := (Finset.mem_filter.mp hv').2
        obtain ⟨hvCan, hPv⟩ := hvEx
        refine Finset.mem_map.mpr ⟨fun k => ⟨v k, hvCan k⟩,
          Finset.mem_map.mpr ⟨fiveCanonEquivFp5 fun k => ⟨v k, hvCan k⟩,
            hSpMem _ hPv, fiveCanonEquivFp5.symm_apply_apply _⟩, rfl⟩
      calc ((canonVecs5.filter _).card : ℝ)
          ≤ (((Sp.map fiveCanonEquivFp5.symm.toEmbedding).map embedCan).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsubSp
        _ = (Sp.card : ℝ) := by simp
        _ ≤ e * (Fintype.card Fp5Model : ℝ) := hSpCard
    calc ((hitSet ∩ fiber idxs).card : ℝ)
        = (((hitSet ∩ fiber idxs).map splitEquiv.toEmbedding).card : ℝ) := by simp
      _ ≤ (∑ r ∈ goodRest,
            (canonVecs5.filter fun v =>
              ∃ hv_can : ∀ k : Fin 5, (v k).toNat < Goldilocks.order,
                P (prefOfRest r) (fiveCanonEquivFp5 fun k => ⟨v k, hv_can k⟩)).card : ℕ) := by
          exact_mod_cast hsubSigma
      _ = ∑ r ∈ goodRest, ((canonVecs5.filter _).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _r ∈ goodRest, (e * (Fintype.card Fp5Model : ℝ)) := Finset.sum_le_sum hslice
      _ = e * ((Fintype.card Fp5Model : ℝ) * (goodRest.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = e * ((fiber idxs).card : ℝ) := by rw [hfibCard, card_canonVecs5, Nat.cast_mul]
  -- Sum over all pairwise-disjoint valid fibers!
  have he0 : 0 ≤ e := (hP (fun _ => 0)).nonneg
  refine ⟨hitSet, ?_, fun ws hws => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩⟩
  have hsumCard : (hitSet.card : ℝ) ≤
      ∑ idxs ∈ Finset.univ.filter validTuple, ((hitSet ∩ fiber idxs).card : ℝ) := by
    have hnat : hitSet.card ≤ ∑ idxs ∈ Finset.univ.filter validTuple, (hitSet ∩ fiber idxs).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hfibSum : (∑ idxs ∈ Finset.univ.filter validTuple, (fiber idxs).card) ≤
      Fintype.card (Fin 192 → UInt64) := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  calc (hitSet.card : ℝ)
      ≤ ∑ idxs ∈ Finset.univ.filter validTuple, ((hitSet ∩ fiber idxs).card : ℝ) := hsumCard
    _ ≤ ∑ idxs ∈ Finset.univ.filter validTuple, e * ((fiber idxs).card : ℝ) :=
        Finset.sum_le_sum hfiber_bound
    _ = e * (∑ idxs ∈ Finset.univ.filter validTuple, ((fiber idxs).card : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ e * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ he0
        exact_mod_cast hfibSum

/-- Combined constant-1 hit-or-exhaustion bound for `xofScanExt5` at `startPos + 60 ≤ 192`! -/
theorem fractionLE_xofScanExt5_hitOrNone (startPos : ℕ) (hstart : startPos + 60 ≤ 192)
    (P : (Fin startPos → UInt64) → Fp5Model → Prop) {e : ℝ}
    (hP : ∀ pref : Fin startPos → UInt64, FractionLE (P pref) e) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        match xofScanExt5 ws startPos with
        | none => True
        | some (_, x) => P (fun i : Fin startPos => ws ⟨i.val, by omega⟩) (GoldilocksExt5.toModel x))
      (e + 5 / (2 : ℝ) ^ 384) := by
  have h1 := fractionLE_xofScanExt5_cond startPos (by omega) P hP
  have h2 := fractionLE_xofScanExt5_none startPos hstart
  refine (h1.or h2).mono_left fun ws h => ?_
  cases hsc : xofScanExt5 ws startPos with
  | none => exact Or.inr rfl
  | some px =>
    simp only [hsc] at h
    exact Or.inl ⟨px.1, px.2, rfl, h⟩

/-- Unconditioned single `xofScanExt5` hit-or-exhaustion bound at `startPos = 0` on `WhirQromY`
using the coupled `.whirAbsorb` stream `y 1..24` (`whirQromYPowEquiv`). -/
theorem fractionLE_whirQromY_abs_ext5 {P : Fp5Model → Prop} {e : ℝ} (hP : FractionLE P e) :
    FractionLE (fun y : WhirQromY =>
        match xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 with
        | none => True
        | some (_, x) => P (GoldilocksExt5.toModel x))
      (e + 5 / (2 : ℝ) ^ 384) := by
  have h := fractionLE_xofScanExt5_hitOrNone 0 (by decide) (fun _ x => P x) (fun _ => hP)
  exact fractionLE_equiv whirQromYPowEquiv (fractionLE_proj_snd h)

/-- Unconditioned single `xofScanExt5` hit-or-exhaustion bound at `startPos = 0` on `WhirQromY`. -/
theorem fractionLE_whirQromY_sqz_ext5 {P : Fp5Model → Prop} {e : ℝ} (hP : FractionLE P e) :
    FractionLE (fun y : WhirQromY =>
        match xofScanExt5 (xofWords fun i : Fin 24 => y i.castSucc) 0 with
        | none => True
        | some (_, x) => P (GoldilocksExt5.toModel x))
      (e + 5 / (2 : ℝ) ^ 384) := by
  have h := fractionLE_xofScanExt5_hitOrNone 0 (by decide) (fun _ x => P x) (fun _ => hP)
  exact fractionLE_equiv whirQromYSqzEquiv (fractionLE_proj_fst h)

set_option maxRecDepth 2000 in
/-- **Exact Constant-1 `FractionLE` for Sequential Two-`Ext5` Sampling (`zookRho`, `batchGamma`):**
given `FractionLE P₁ e₁` (for `ρ`) and `∀ ρ, FractionLE (P₂ ρ) e₂` (for `γ`), the event
`xofScanTwoExt5 ws 0 = none ∨ (xofScanTwoExt5 ws 0 = some (_, ρ, γ) ∧ (P₁ ρ ∨ P₂ ρ γ))`
has fraction `≤ e₁ + e₂ + 10 / 2 ^ 384`! -/
theorem fractionLE_xofScanTwoExt5_hitOrNone
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop} {e₁ e₂ : ℝ}
    (hP₁ : FractionLE P₁ e₁) (hP₂ : ∀ ρ, FractionLE (P₂ ρ) e₂) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        match xofScanTwoExt5 ws 0 with
        | none => True
        | some (_, ρ, γ) => P₁ (GoldilocksExt5.toModel ρ) ∨
            P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ))
      (e₁ + e₂ + 10 / (2 : ℝ) ^ 384) := by
  -- Event 1: `P₁ ρ` on first `xofScanExt5 ws 0` (`≤ e₁`).
  have h1 : FractionLE (fun ws : Fin 192 → UInt64 =>
      ∃ p1 ρ, xofScanExt5 ws 0 = some (p1, ρ) ∧ P₁ (GoldilocksExt5.toModel ρ)) e₁ :=
    fractionLE_xofScanExt5_cond 0 (by omega) (fun _ => P₁) (fun _ => hP₁)
  -- Event 2: `P₂ ρ γ`: partition by `p1 ∈ [5, 192)` (determined purely by `ws[0..p1-1]`)!
  -- Actually even cleaner: for EACH `p1 : Fin 192`, on the subset where `xofScanExt5 ws 0 = some (p1, ρ)`,
  -- `(xofScanExt5 ws 0 = some (p1, ρ))` depends ONLY on `ws[0..p1-1]`!
  have h2 : FractionLE (fun ws : Fin 192 → UInt64 =>
      ∃ p1 p2 ρ γ, xofScanExt5 ws 0 = some (p1, ρ) ∧ xofScanExt5 ws p1 = some (p2, γ) ∧
        P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ)) e₂ := by
    classical
    -- Notice: for each `p1 : Fin 192`, `xofScanExt5 ws 0 = some (p1, ρ)` depends ONLY on
    -- `pref : Fin p1.val → UInt64`! Let's extract `rhoOfPref p1 pref`.
    let baseEqPref : ∀ (p1 : ℕ) (hp1 : p1 ≤ 192) (ws₁ ws₂ : Fin 192 → UInt64),
        (∀ i : ℕ, (hi : i < p1) → ws₁ ⟨i, by omega⟩ = ws₂ ⟨i, by omega⟩) →
        ∀ fuel pos np x, np ≤ p1 →
          xofScanBase ws₁ pos fuel = some (np, x) → xofScanBase ws₂ pos fuel = some (np, x) := by
      intro p1 hp1 ws₁ ws₂ heq fuel
      induction fuel with
      | zero => intro _ _ _ _ h; simp [xofScanBase] at h
      | succ fuel ih =>
        intro pos np x hle h
        obtain ⟨h1, h2, _⟩ := xofScanBase_spec ws₁ (fuel + 1) pos np x h
        unfold xofScanBase at h ⊢
        rw [dite_eq_left (by omega : pos < 192)] at h ⊢
        rw [← heq pos (by omega)]
        cases hc : Goldilocks.ofCanonical? (ws₁ ⟨pos, by omega⟩) with
        | some v => simp only [hc] at h ⊢; exact h
        | none => simp only [hc] at h ⊢; exact ih (pos + 1) np x hle h
    let ext5EqPref : ∀ (p1 : ℕ) (hp1 : p1 ≤ 192) (ws₁ ws₂ : Fin 192 → UInt64),
        (∀ i : Fin p1, ws₁ ⟨i.val, by omega⟩ = ws₂ ⟨i.val, by omega⟩) →
        ∀ ρ, xofScanExt5 ws₁ 0 = some (p1, ρ) → xofScanExt5 ws₂ 0 = some (p1, ρ) := by
      intro p1 hp1 ws₁ ws₂ heq ρ h
      unfold xofScanExt5 at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨q1, c0⟩, hs0, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨q2, c1⟩, hs1, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨q3, c2⟩, hs2, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨q4, c3⟩, hs3, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨q5, c4⟩, hs4, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨sp0_1, sp0_2, _⟩ := xofScanBase_spec ws₁ sampleFuel 0 q1 c0 hs0
      obtain ⟨sp1_1, sp1_2, _⟩ := xofScanBase_spec ws₁ sampleFuel q1 q2 c1 hs1
      obtain ⟨sp2_1, sp2_2, _⟩ := xofScanBase_spec ws₁ sampleFuel q2 q3 c2 hs2
      obtain ⟨sp3_1, sp3_2, _⟩ := xofScanBase_spec ws₁ sampleFuel q3 q4 c3 hs3
      obtain ⟨sp4_1, sp4_2, _⟩ := xofScanBase_spec ws₁ sampleFuel q4 q5 c4 hs4
      have heq' : ∀ i : ℕ, (hi : i < q5) → ws₁ ⟨i, by omega⟩ = ws₂ ⟨i, by omega⟩ :=
        fun i hi => heq ⟨i, hi⟩
      exact xofScanExt5_of_steps
        (baseEqPref q5 hp1 ws₁ ws₂ heq' sampleFuel 0 q1 c0 (by omega) hs0)
        (baseEqPref q5 hp1 ws₁ ws₂ heq' sampleFuel q1 q2 c1 (by omega) hs1)
        (baseEqPref q5 hp1 ws₁ ws₂ heq' sampleFuel q2 q3 c2 (by omega) hs2)
        (baseEqPref q5 hp1 ws₁ ws₂ heq' sampleFuel q3 q4 c3 (by omega) hs3)
        (baseEqPref q5 hp1 ws₁ ws₂ heq' sampleFuel q4 q5 c4 le_rfl hs4)
    -- Partition by `p1 : Fin 192` and `pref : Fin p1.val → UInt64`!
    -- Even better: for fixed `p1 : Fin 192`, define `G p1 := { ws | ∃ ρ, xofScanExt5 ws 0 = some (p1.val, ρ) }`
    -- and notice `G p1` are pairwise disjoint across `p1 : Fin 192`!
    -- On each `p1`, `pref : Fin p1.val → UInt64` fixes `ρ` uniquely, and the suffix `Fin (192 - p1.val) → UInt64`
    -- is uniform! Wait: reuse `fractionLE_xofScanExt5_cond p1.val`? Careful: `fractionLE_xofScanExt5_cond`
    -- bounds over ALL `ws` (card `2^{64*192}`), not just `G p1`. We want `|hit ∩ G p1| ≤ e₂ * |G p1|`!
    -- That follows in 20 lines by slicing `G p1` by `pref` (since `G p1` is a union of `pref`-cylinders!):
    -- For ANY fixed `p1 < 192` and ANY fixed `pref : Fin p1 → UInt64` with `ρ` determined by `pref`,
    -- apply `fractionLE_xofScanExt5_cond p1` to the indicator `fun pref' γ => pref' = pref ∧ P₂ ρ γ`!
    -- WAIT A SECOND!! CHECK THAT TRICK!!
    -- For ANY `p1 : ℕ` (`p1 < 192`), let `prefGood p1 := { pref : Fin p1 → UInt64 | ∃ ρ, ext5(pref) = some (p1, ρ) }`.
    -- For a fixed `pref ∈ prefGood p1`, let `S(pref) := { ws | ws|_{<p1} = pref ∧ ∃ p2 γ, xofScanExt5 ws p1 = some (p2, γ) ∧ P₂ ρ(pref) γ }`.
    -- Look: `S(pref)` has the EXACT SAME cardinality as a subset of `{ suf : Fin (192 - p1) → UInt64 }`
    -- times `1`! And the cylinder `Cyl(pref) := { ws | ws|_{<p1} = pref }` has card `(2^64)^(192 - p1)`!
    -- Now apply `fractionLE_xofScanExt5_cond p1` to `Q_pref (pref' : Fin p1 → UInt64) (γ : Fp5Model) := P₂ ρ(pref) γ`!
    -- Because `Q_pref` is INDEPENDENT of `pref'`, `S(pref)` has the SAME card for EVERY `pref'` (since
    -- `xofScanExt5 ws p1` depends ONLY on `ws[p1..191]`!), so
    -- `(2^64)^p1 * |S(pref)| = |{ ws | ∃ p2 γ, xofScanExt5 ws p1 = some (p2, γ) ∧ P₂ ρ(pref) γ }| ≤ e₂ * (2^64)^192`!
    -- DIVIDE BOTH SIDES BY `(2^64)^p1` → **`|S(pref)| ≤ e₂ * (2^64)^(192 - p1) = e₂ * |Cyl(pref)|`**!!
    -- THEN SUM OVER ALL `(p1, pref ∈ prefGood p1)` (WHICH ARE PAIRWISE DISJOINT CYLINDERS!!) →
    -- `|hit2| ≤ ∑ e₂ * |Cyl(pref)| = e₂ * |⋃ Cyl(pref)| ≤ e₂ * (2^64)^192`!!
    -- OH!! THAT DIVIDE-BY-`(2^64)^p1` TRICK IS 25 LINES AND REUSES `fractionLE_xofScanExt5_cond` DIRECTLY!!
    have hscan_suf : ∀ (p1 : ℕ) (ws₁ ws₂ : Fin 192 → UInt64),
        (∀ i : Fin 192, p1 ≤ i.val → ws₁ i = ws₂ i) →
        ∀ fuel pos, p1 ≤ pos → xofScanBase ws₁ pos fuel = xofScanBase ws₂ pos fuel := by
      intro p1 ws₁ ws₂ heq fuel
      induction fuel with
      | zero => intro _ _; rfl
      | succ fuel ih =>
        intro pos hge
        unfold xofScanBase
        split_ifs with hp
        · rw [heq ⟨pos, hp⟩ hge]
          cases Goldilocks.ofCanonical? (ws₂ ⟨pos, hp⟩) with
          | some _ => rfl
          | none => exact ih (pos + 1) (by omega)
        · rfl
    have hext5_suf : ∀ (p1 : ℕ) (ws₁ ws₂ : Fin 192 → UInt64),
        (∀ i : Fin 192, p1 ≤ i.val → ws₁ i = ws₂ i) →
        xofScanExt5 ws₁ p1 = xofScanExt5 ws₂ p1 := by
      intro p1 ws₁ ws₂ heq
      unfold xofScanExt5
      rw [hscan_suf p1 ws₁ ws₂ heq sampleFuel p1 le_rfl]
      cases h0 : xofScanBase ws₂ p1 sampleFuel with
      | none => rfl
      | some a0 =>
        obtain ⟨sp0_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel p1 a0.1 a0.2 h0
        simp only [opt_bind_some]
        rw [hscan_suf p1 ws₁ ws₂ heq sampleFuel a0.1 (by omega)]
        cases h1 : xofScanBase ws₂ a0.1 sampleFuel with
        | none => rfl
        | some a1 =>
          obtain ⟨sp1_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel a0.1 a1.1 a1.2 h1
          simp only [opt_bind_some]
          rw [hscan_suf p1 ws₁ ws₂ heq sampleFuel a1.1 (by omega)]
          cases h2 : xofScanBase ws₂ a1.1 sampleFuel with
          | none => rfl
          | some a2 =>
            obtain ⟨sp2_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel a1.1 a2.1 a2.2 h2
            simp only [opt_bind_some]
            rw [hscan_suf p1 ws₁ ws₂ heq sampleFuel a2.1 (by omega)]
            cases h3 : xofScanBase ws₂ a2.1 sampleFuel with
            | none => rfl
            | some a3 =>
              obtain ⟨sp3_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel a2.1 a3.1 a3.2 h3
              simp only [opt_bind_some]
              rw [hscan_suf p1 ws₁ ws₂ heq sampleFuel a3.1 (by omega)]
    -- Cylinder cardinality lemma via `fractionLE_xofScanExt5_cond`:
    have hcyl_bound : ∀ (p1 : Fin 192) (pref : Fin p1.val → UInt64) (ρ : Fp5Model),
        ((Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            (∀ i : Fin p1.val, ws ⟨i.val, by omega⟩ = pref i) ∧
            ∃ p2 γ, xofScanExt5 ws p1.val = some (p2, γ) ∧ P₂ ρ (GoldilocksExt5.toModel γ)).card : ℝ) ≤
        e₂ * ((Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            ∀ i : Fin p1.val, ws ⟨i.val, by omega⟩ = pref i).card : ℝ) := by
      intro p1 pref ρ
      let sufEqv : (Fin 192 → UInt64) ≃ (Fin p1.val → UInt64) × (Fin (192 - p1.val) → UInt64) :=
        { toFun := fun ws => (fun i => ws ⟨i.val, by omega⟩, fun j => ws ⟨p1.val + j.val, by omega⟩)
          invFun := fun ⟨pr, sf⟩ i =>
            if h : i.val < p1.val then pr ⟨i.val, h⟩ else sf ⟨i.val - p1.val, by omega⟩
          left_inv := fun ws => by
            funext i; dsimp only; split_ifs with h
            · rfl
            · congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun ⟨pr, sf⟩ => by
            apply Prod.ext
            · funext i; dsimp only; simp [i.isLt]
            · funext i; dsimp only; simp [show ¬ p1.val + i.val < p1.val by omega] }
      let badSuf : Finset (Fin (192 - p1.val) → UInt64) :=
        Finset.univ.filter fun sf =>
          ∃ p2 γ, xofScanExt5 (sufEqv.symm (pref, sf)) p1.val = some (p2, γ) ∧
            P₂ ρ (GoldilocksExt5.toModel γ)
      have hLHS_card : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            (∀ i : Fin p1.val, ws ⟨i.val, by omega⟩ = pref i) ∧
            ∃ p2 γ, xofScanExt5 ws p1.val = some (p2, γ) ∧ P₂ ρ (GoldilocksExt5.toModel γ)).card =
          badSuf.card := by
        have hmap : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            (∀ i : Fin p1.val, ws ⟨i.val, by omega⟩ = pref i) ∧
            ∃ p2 γ, xofScanExt5 ws p1.val = some (p2, γ) ∧ P₂ ρ (GoldilocksExt5.toModel γ)).map
            sufEqv.toEmbedding = ({pref} : Finset _) ×ˢ badSuf := by
          ext ⟨pr, sf⟩
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
            Finset.mem_singleton, badSuf, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ws, ⟨hpr, hsf⟩, heq⟩
            have h1 : pr = pref := (congrArg Prod.fst heq).symm.trans (funext hpr)
            refine ⟨h1, ?_⟩
            have hwsEq : ws = sufEqv.symm (pref, sf) := by
              rw [← h1, ← heq, sufEqv.symm_apply_apply]
            rwa [← hwsEq]
          · rintro ⟨rfl, hsf⟩
            refine ⟨sufEqv.symm (pr, sf), ⟨fun i => ?_, hsf⟩, sufEqv.apply_symm_apply _⟩
            exact congrFun (congrArg Prod.fst (sufEqv.apply_symm_apply (pr, sf))) i
        rw [← Finset.card_map sufEqv.toEmbedding, hmap, Finset.card_product, Finset.card_singleton, one_mul]
      have hCyl_card : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            ∀ i : Fin p1.val, ws ⟨i.val, by omega⟩ = pref i).card =
          Fintype.card (Fin (192 - p1.val) → UInt64) := by
        have hmap : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            ∀ i : Fin p1.val, ws ⟨i.val, by omega⟩ = pref i).map sufEqv.toEmbedding =
            ({pref} : Finset _) ×ˢ Finset.univ := by
          ext ⟨pr, sf⟩
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨ws, hpr, heq⟩; exact (congrArg Prod.fst heq).symm.trans (funext hpr)
          · rintro rfl
            refine ⟨sufEqv.symm (pr, sf), fun i => ?_, sufEqv.apply_symm_apply _⟩
            exact congrFun (congrArg Prod.fst (sufEqv.apply_symm_apply (pr, sf))) i
        rw [← Finset.card_map sufEqv.toEmbedding, hmap, Finset.card_product, Finset.card_singleton,
          one_mul, Finset.card_univ]
      have hGlob := fractionLE_xofScanExt5_cond p1.val (by omega) (fun _ => P₂ ρ) (fun _ => hP₂ ρ)
      have hGlobCard := hGlob.card_filter_le
      have hGlobEq : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            ∃ p2 γ, xofScanExt5 ws p1.val = some (p2, γ) ∧ P₂ ρ (GoldilocksExt5.toModel γ)).card =
          Fintype.card (Fin p1.val → UInt64) * badSuf.card := by
        have hmap : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
            ∃ p2 γ, xofScanExt5 ws p1.val = some (p2, γ) ∧ P₂ ρ (GoldilocksExt5.toModel γ)).map
            sufEqv.toEmbedding = Finset.univ ×ˢ badSuf := by
          ext ⟨pr, sf⟩
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
            Finset.mem_univ, true_and, badSuf, Finset.mem_filter]
          constructor
          · rintro ⟨ws, hws, heq⟩
            have hwsEq : ws = sufEqv.symm (pr, sf) := by rw [← heq, sufEqv.symm_apply_apply]
            have hsame : xofScanExt5 ws p1.val = xofScanExt5 (sufEqv.symm (pref, sf)) p1.val := by
              rw [hwsEq]
              exact hext5_suf p1.val _ _ fun i hi => by
                simp only [sufEqv, Equiv.coe_fn_symm_mk, show ¬ i.val < p1.val by omega, ↓reduceDIte]
            rwa [← hsame]
          · intro hsf
            refine ⟨sufEqv.symm (pr, sf), ?_, sufEqv.apply_symm_apply _⟩
            have hsame : xofScanExt5 (sufEqv.symm (pr, sf)) p1.val =
                xofScanExt5 (sufEqv.symm (pref, sf)) p1.val :=
              hext5_suf p1.val _ _ fun i hi => by
                simp only [sufEqv, Equiv.coe_fn_symm_mk, show ¬ i.val < p1.val by omega, ↓reduceDIte]
            rwa [hsame]
        rw [← Finset.card_map sufEqv.toEmbedding, hmap, Finset.card_product, Finset.card_univ]
      rw [hLHS_card, hCyl_card]
      rw [hGlobEq, Fintype.card_congr sufEqv, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at hGlobCard
      have hpos : (0 : ℝ) < Fintype.card (Fin p1.val → UInt64) := Nat.cast_pos.mpr Fintype.card_pos
      nlinarith
    -- Now sum `hcyl_bound` over all valid `(p1, pref)`!
    let Key := Σ p1 : Fin 192, Fin p1.val → UInt64
    let cyl (k : Key) : Finset (Fin 192 → UInt64) :=
      Finset.univ.filter fun ws => ∀ i : Fin k.1.val, ws ⟨i.val, by omega⟩ = k.2 i
    let hasRho (k : Key) : Prop :=
      ∃ ws ∈ cyl k, ∃ ρ, xofScanExt5 ws 0 = some (k.1.val, ρ)
    let hit2 : Finset (Fin 192 → UInt64) :=
      Finset.univ.filter fun ws =>
        ∃ p1 p2 ρ γ, xofScanExt5 ws 0 = some (p1, ρ) ∧ xofScanExt5 ws p1 = some (p2, γ) ∧
          P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ)
    have hdisjK : Set.PairwiseDisjoint (↑(Finset.univ.filter hasRho) : Set Key) cyl := by
      intro k1 hk1 k2 hk2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ws hw1 hw2
      obtain ⟨ws1, hws1, ρ1, h1⟩ := (Finset.mem_filter.mp hk1).2
      obtain ⟨ws2, hws2, ρ2, h2⟩ := (Finset.mem_filter.mp hk2).2
      have hw1' := ext5EqPref k1.1.val (by omega) ws1 ws
        (fun i => ((Finset.mem_filter.mp hws1).2 i).trans ((Finset.mem_filter.mp hw1).2 i).symm) ρ1 h1
      have hw2' := ext5EqPref k2.1.val (by omega) ws2 ws
        (fun i => ((Finset.mem_filter.mp hws2).2 i).trans ((Finset.mem_filter.mp hw2).2 i).symm) ρ2 h2
      have hp1eq : k1.1 = k2.1 := Fin.ext (congrArg Prod.fst (Option.some.inj (hw1'.symm.trans hw2')))
      rcases k1 with ⟨p1, pr1⟩; rcases k2 with ⟨p2, pr2⟩
      dsimp only at hp1eq; subst hp1eq
      apply hne; congr 1; funext i
      exact ((Finset.mem_filter.mp hw1).2 i).symm.trans ((Finset.mem_filter.mp hw2).2 i)
    have hcov2 : hit2 ⊆ (Finset.univ.filter hasRho).biUnion fun k => hit2 ∩ cyl k := by
      intro ws hws
      obtain ⟨p1, p2, ρ, γ, h1, h2, hP⟩ := (Finset.mem_filter.mp hws).2
      have hp1lt : p1 < 192 := by
        unfold xofScanExt5 at h2
        rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨q1, c0⟩, hs0, _⟩
        obtain ⟨sp1, sp2, _⟩ := xofScanBase_spec ws sampleFuel p1 q1 c0 hs0; omega
      let k : Key := ⟨⟨p1, hp1lt⟩, fun i => ws ⟨i.val, by omega⟩⟩
      have hmemC : ws ∈ cyl k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ws, hmemC, ρ, h1⟩⟩,
        Finset.mem_inter.mpr ⟨hws, hmemC⟩⟩
    have hEachK : ∀ k ∈ Finset.univ.filter hasRho,
        ((hit2 ∩ cyl k).card : ℝ) ≤ e₂ * ((cyl k).card : ℝ) := by
      intro k hk
      obtain ⟨ws0, hws0, ρ0, hρ0⟩ := (Finset.mem_filter.mp hk).2
      have hsub : hit2 ∩ cyl k ⊆ Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          (∀ i : Fin k.1.val, ws ⟨i.val, by omega⟩ = k.2 i) ∧
          ∃ p2 γ, xofScanExt5 ws k.1.val = some (p2, γ) ∧
            P₂ (GoldilocksExt5.toModel ρ0) (GoldilocksExt5.toModel γ) := by
        intro ws hws
        rcases Finset.mem_inter.mp hws with ⟨hH, hC⟩
        have hpr := (Finset.mem_filter.mp hC).2
        have hwsEq : xofScanExt5 ws 0 = some (k.1.val, ρ0) :=
          ext5EqPref k.1.val (by omega) ws0 ws
            (fun i => ((Finset.mem_filter.mp hws0).2 i).trans (hpr i).symm) ρ0 hρ0
        obtain ⟨p1, p2, ρ, γ, h1, h2, hP⟩ := (Finset.mem_filter.mp hH).2
        have hpair := Option.some.inj (h1.symm.trans hwsEq)
        have hp1e : p1 = k.1.val := congrArg Prod.fst hpair
        have hρe : ρ = ρ0 := congrArg Prod.snd hpair
        subst hp1e hρe
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, p2, γ, h2, hP⟩
      exact (show ((hit2 ∩ cyl k).card : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans
        (hcyl_bound k.1 k.2 (GoldilocksExt5.toModel ρ0))
    have he₂0 : 0 ≤ e₂ := (hP₂ 0).nonneg
    refine ⟨hit2, ?_, fun ws hws => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩⟩
    have hsum1 : (hit2.card : ℝ) ≤ ∑ k ∈ Finset.univ.filter hasRho, ((hit2 ∩ cyl k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hsum2 : (∑ k ∈ Finset.univ.filter hasRho, (cyl k).card) ≤
        Fintype.card (Fin 192 → UInt64) := by
      rw [← Finset.card_biUnion hdisjK]; exact Finset.card_le_univ _
    calc (hit2.card : ℝ)
        ≤ ∑ k ∈ Finset.univ.filter hasRho, ((hit2 ∩ cyl k).card : ℝ) := hsum1
      _ ≤ ∑ k ∈ Finset.univ.filter hasRho, e₂ * ((cyl k).card : ℝ) := Finset.sum_le_sum hEachK
      _ = e₂ * (∑ k ∈ Finset.univ.filter hasRho, ((cyl k).card : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ e₂ * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ he₂0; exact_mod_cast hsum2
  -- Combine `h1`, `h2`, and `fractionLE_xofScanTwoExt5_none`!
  refine ((h1.or h2).or fractionLE_xofScanTwoExt5_none).mono_left fun ws h => ?_
  cases hsc : xofScanTwoExt5 ws 0 with
  | none => exact Or.inr rfl
  | some t =>
    rcases t with ⟨p2, ρ, γ⟩
    simp only [hsc] at h
    unfold xofScanTwoExt5 at hsc
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p1, ρ'⟩, h1', hsc⟩
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p2', γ'⟩, h2', hsc⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl, rfl⟩ := hsc
    rcases h with hP1 | hP2
    · exact Or.inl (Or.inl ⟨p1, ρ', h1', hP1⟩)
    · exact Or.inl (Or.inr ⟨p1, p2', ρ', γ', h1', h2', hP2⟩)

theorem fractionLE_whirQromY_abs_twoExt5
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop} {e₁ e₂ : ℝ}
    (hP₁ : FractionLE P₁ e₁) (hP₂ : ∀ ρ, FractionLE (P₂ ρ) e₂) :
    FractionLE (fun y : WhirQromY =>
        match xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 with
        | none => True
        | some (_, ρ, γ) => P₁ (GoldilocksExt5.toModel ρ) ∨
            P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ))
      (e₁ + e₂ + 10 / (2 : ℝ) ^ 384) :=
  fractionLE_equiv whirQromYPowEquiv
    (fractionLE_proj_snd (fractionLE_xofScanTwoExt5_hitOrNone hP₁ hP₂))

theorem fractionLE_whirQromY_sqz_twoExt5
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop} {e₁ e₂ : ℝ}
    (hP₁ : FractionLE P₁ e₁) (hP₂ : ∀ ρ, FractionLE (P₂ ρ) e₂) :
    FractionLE (fun y : WhirQromY =>
        match xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.castSucc) 0 with
        | none => True
        | some (_, ρ, γ) => P₁ (GoldilocksExt5.toModel ρ) ∨
            P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ))
      (e₁ + e₂ + 10 / (2 : ℝ) ^ 384) :=
  fractionLE_equiv whirQromYSqzEquiv
    (fractionLE_proj_fst (fractionLE_xofScanTwoExt5_hitOrNone hP₁ hP₂))

/-- Masked low-`logLeaves`-bit index from a `UInt64` word. -/
def maskQueryWord (logLeaves : ℕ) (w : UInt64) : ℕ :=
  (w &&& (if logLeaves == 0 then (0 : UInt64) else ((1 : UInt64) <<< logLeaves.toUInt64) - 1)).toNat

theorem maskQueryWord_lt {logLeaves : ℕ} (hl : logLeaves < 64) (w : UInt64) :
    maskQueryWord logLeaves w < 2 ^ logLeaves := by
  unfold maskQueryWord
  by_cases h0 : logLeaves = 0
  · subst h0; simp
  · have hb : (logLeaves == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
    have hshift : ((1 : UInt64) <<< logLeaves.toUInt64).toNat = 2 ^ logLeaves := by
      have h1 : logLeaves.toUInt64.toNat = logLeaves := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, h1, Nat.mod_eq_of_lt hl,
        Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl)]
    have hsub : (((1 : UInt64) <<< logLeaves.toUInt64) - 1).toNat = 2 ^ logLeaves - 1 := by
      have hpos : 1 ≤ ((1 : UInt64) <<< logLeaves.toUInt64).toNat := by
        rw [hshift]; exact Nat.one_le_pow _ 2 two_pos
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hpos)),
        hshift, UInt64.toNat_one]
    rw [hsub, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem maskQueryWord_eq_mod {logLeaves : ℕ} (hl : logLeaves < 64) (w : UInt64) :
    maskQueryWord logLeaves w = w.toNat % 2 ^ logLeaves := by
  unfold maskQueryWord
  by_cases h0 : logLeaves = 0
  · subst h0; simp [Nat.mod_one]
  · have hb : (logLeaves == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
    have hshift : ((1 : UInt64) <<< logLeaves.toUInt64).toNat = 2 ^ logLeaves := by
      have h1 : logLeaves.toUInt64.toNat = logLeaves := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, h1, Nat.mod_eq_of_lt hl,
        Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl)]
    have hsub : (((1 : UInt64) <<< logLeaves.toUInt64) - 1).toNat = 2 ^ logLeaves - 1 := by
      have hpos : 1 ≤ ((1 : UInt64) <<< logLeaves.toUInt64).toNat := by
        rw [hshift]; exact Nat.one_le_pow _ 2 two_pos
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hpos)),
        hshift, UInt64.toNat_one]
    rw [hsub, Nat.and_two_pow_sub_one_eq_mod]

/-- Exact uniform fraction of a single `UInt64` word whose low `bits` bits land in `B ⊆ Fin (2^bits)`. -/
theorem fractionLE_u64_lowBits {bits : ℕ} (hb : bits < 64) (B : Finset (Fin (2 ^ bits))) :
    FractionLE (fun w : UInt64 => (⟨maskQueryWord bits w, maskQueryWord_lt hb w⟩ : Fin (2 ^ bits)) ∈ B)
      ((B.card : ℝ) / (2 ^ bits : ℝ)) := by
  let splitU64 : UInt64 ≃ Fin (2 ^ bits) × Fin (2 ^ (64 - bits)) :=
    { toFun := fun w =>
        (⟨w.toNat % 2 ^ bits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
         ⟨w.toNat / 2 ^ bits, by
           have hw := w.toNat_lt
           rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
             show 64 - bits + bits = 64 by omega]
           exact hw⟩)
      invFun := fun ⟨lo, hi⟩ => UInt64.ofNat (lo.val + hi.val * 2 ^ bits)
      left_inv := fun w => by
        apply UInt64.toNat_inj.mp
        have hlt : w.toNat % 2 ^ bits + w.toNat / 2 ^ bits * 2 ^ bits < 2 ^ 64 := by
          rw [mul_comm, Nat.mod_add_div]; exact w.toNat_lt
        change (UInt64.ofNat (w.toNat % 2 ^ bits + w.toNat / 2 ^ bits * 2 ^ bits)).toNat = w.toNat
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, mul_comm, Nat.mod_add_div]
      right_inv := fun ⟨lo, hi⟩ => by
        have hlt : lo.val + hi.val * 2 ^ bits < 2 ^ 64 := by
          have h1 : hi.val + 1 ≤ 2 ^ (64 - bits) := hi.isLt
          calc lo.val + hi.val * 2 ^ bits < 2 ^ bits + hi.val * 2 ^ bits :=
                Nat.add_lt_add_right lo.isLt _
            _ = (hi.val + 1) * 2 ^ bits := by ring
            _ ≤ 2 ^ (64 - bits) * 2 ^ bits := Nat.mul_le_mul_right _ h1
            _ = 2 ^ 64 := by rw [← pow_add, show 64 - bits + bits = 64 by omega]
        have hnat : (UInt64.ofNat (lo.val + hi.val * 2 ^ bits)).toNat = lo.val + hi.val * 2 ^ bits := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        apply Prod.ext
        · apply Fin.ext; dsimp only; rw [hnat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]
        · apply Fin.ext; dsimp only; rw [hnat, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt lo.isLt, zero_add] }
  have h1 : FractionLE (fun lo : Fin (2 ^ bits) => lo ∈ B) ((B.card : ℝ) / (2 ^ bits : ℝ)) := by
    simpa [Fintype.card_fin] using fractionLE_finset_mem B
  refine (fractionLE_equiv splitU64 (fractionLE_proj_fst h1)).mono_left fun w hw => ?_
  have heq : (splitU64 w).1 = ⟨maskQueryWord bits w, maskQueryWord_lt hb w⟩ :=
    Fin.ext (maskQueryWord_eq_mod hb w).symm
  rwa [heq]

/-- Exact `1 / 2 ^ bits` fraction for `checkPowDigest bits d = true` on `Digest64`. -/
theorem fractionLE_checkPowDigest {bits : ℕ} (hpos : 0 < bits) (hb : bits < 64) :
    FractionLE (fun d : Digest64 => checkPowDigest bits d = true) (1 / (2 : ℝ) ^ bits) := by
  have h1 := fractionLE_u64_lowBits hb ({⟨0, Nat.two_pow_pos _⟩} : Finset (Fin (2 ^ bits)))
  simp only [Finset.card_singleton, Nat.cast_one] at h1
  have h2 := fractionLE_equiv digest64EquivFun
    (fractionLE_pi_eval (α := fun _ : Fin 8 => UInt64) 0 h1)
  refine h2.mono_left fun d hd => ?_
  unfold checkPowDigest at hd
  have hb0 : (bits == 0) = false := beq_false_of_ne (by omega)
  have hb64 : ¬ bits ≥ 64 := by omega
  simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb64, beq_iff_eq] at hd
  rw [Finset.mem_singleton]
  apply Fin.ext
  change maskQueryWord bits d.w0 = 0
  unfold maskQueryWord
  simp only [hb0, Bool.false_eq_true, ↓reduceIte, hd, UInt64.toNat_zero]

set_option maxRecDepth 2000 in
/-- **Coupled `xPow` Bound (`PoW + q0 queries + shiftRand0` on `WhirQromY`):**
for `0 < powBits < 64`, `logLeaves < 64`, `q0 + 60 ≤ 192`, `B ⊆ Fin (2 ^ logLeaves)`,
and any shift-batching predicate `Pshift (queries : Fin q0 → UInt64) (shiftRand : Fp5Model)`
with `∀ qs, FractionLE (Pshift qs) e_shift`, the combined bad event on `y : WhirQromY` has
exact fraction `≤ (1 / 2 ^ powBits) * (|B| / 2 ^ logLeaves) ^ q0 + e_shift + 5 / 2 ^ 384`! -/
theorem fractionLE_whirQromY_powQueryAndShift
    {powBits logLeaves q0 : ℕ} (hpowPos : 0 < powBits) (hpowLt : powBits < 64)
    (hlogLt : logLeaves < 64) (hq0 : q0 + 60 ≤ 192)
    (B : Finset (Fin (2 ^ logLeaves)))
    (Pshift : (Fin q0 → UInt64) → Fp5Model → Prop) {e_shift : ℝ}
    (hShift : ∀ qs, FractionLE (Pshift qs) e_shift) :
    FractionLE (fun y : WhirQromY =>
        let ws := xofWords (fun i : Fin 24 => y i.succ)
        (checkPowDigest powBits (y 0) = true ∧
          ∀ j : Fin q0, (⟨maskQueryWord logLeaves (ws ⟨j.val, by omega⟩),
            maskQueryWord_lt hlogLt _⟩ : Fin (2 ^ logLeaves)) ∈ B) ∨
        match xofScanExt5 ws q0 with
        | none => True
        | some (_, sr) => Pshift (fun j : Fin q0 => ws ⟨j.val, by omega⟩) (GoldilocksExt5.toModel sr))
      ((1 / (2 : ℝ) ^ powBits) * ((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0 +
        (e_shift + 5 / (2 : ℝ) ^ 384)) := by
  -- Event A: `checkPowDigest powBits d = true ∧ ∀ j < q0, query j ∈ B` on `Digest64 × (Fin 192 → UInt64)`
  have hPow : FractionLE (fun d : Digest64 => checkPowDigest powBits d = true)
      (1 / (2 : ℝ) ^ powBits) := fractionLE_checkPowDigest hpowPos hpowLt
  have hQ : FractionLE (fun ws : Fin 192 → UInt64 =>
        ∀ j : Fin q0, (⟨maskQueryWord logLeaves (ws ⟨j.val, by omega⟩),
          maskQueryWord_lt hlogLt _⟩ : Fin (2 ^ logLeaves)) ∈ B)
      (((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0) := by
    classical
    let goodW : Finset UInt64 := Finset.univ.filter fun w =>
      (⟨maskQueryWord logLeaves w, maskQueryWord_lt hlogLt w⟩ : Fin (2 ^ logLeaves)) ∈ B
    have hgw : (goodW.card : ℝ) ≤ ((B.card : ℝ) / (2 ^ logLeaves : ℝ)) * (Fintype.card UInt64 : ℝ) :=
      (fractionLE_u64_lowBits hlogLt B).card_filter_le
    let S : Finset (Fin 192 → UInt64) :=
      Fintype.piFinset fun i : Fin 192 => if i.val < q0 then goodW else Finset.univ
    refine ⟨S, ?_, fun ws hws => ?_⟩
    · rw [Fintype.card_piFinset, card_fin192_u64, Nat.cast_pow]
      have hcardLt : (Finset.univ.filter fun i : Fin 192 => i.val < q0).card = q0 := by
        have : Finset.univ.filter (fun i : Fin 192 => i.val < q0) =
            Finset.univ.image (fun j : Fin q0 => (⟨j.val, by omega⟩ : Fin 192)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hcardGe : (Finset.univ.filter fun i : Fin 192 => ¬ i.val < q0).card = 192 - q0 := by
        have hsum := (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 192))) (p := fun i : Fin 192 => i.val < q0)).trans
          Finset.card_univ
        rw [hcardLt, Fintype.card_fin] at hsum; omega
      have hprod : (∏ i : Fin 192, (if i.val < q0 then goodW else Finset.univ).card : ℕ) =
          goodW.card ^ q0 * (Fintype.card UInt64) ^ (192 - q0) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 192 => i.val < q0)]
        have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 192 => i.val < q0),
            (if i.val < q0 then goodW else Finset.univ).card = goodW.card ^ q0 := by
          calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin 192 => i.val < q0), goodW.card :=
                Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
            _ = goodW.card ^ q0 := by rw [Finset.prod_const, hcardLt]
        have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 192 => ¬ i.val < q0),
            (if i.val < q0 then goodW else Finset.univ).card = (Fintype.card UInt64) ^ (192 - q0) := by
          calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin 192 => ¬ i.val < q0),
                (Finset.univ : Finset UInt64).card :=
                Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_filter.mp hi).2]
            _ = (Fintype.card UInt64) ^ (192 - q0) := by rw [Finset.prod_const, hcardGe, Finset.card_univ]
        rw [hp1, hp2]
      rw [hprod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have hpowG : (goodW.card : ℝ) ^ q0 ≤
          (((B.card : ℝ) / (2 ^ logLeaves : ℝ)) * (Fintype.card UInt64 : ℝ)) ^ q0 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hgw q0
      calc (goodW.card : ℝ) ^ q0 * (Fintype.card UInt64 : ℝ) ^ (192 - q0)
          ≤ (((B.card : ℝ) / (2 ^ logLeaves : ℝ)) * (Fintype.card UInt64 : ℝ)) ^ q0 *
              (Fintype.card UInt64 : ℝ) ^ (192 - q0) :=
            mul_le_mul_of_nonneg_right hpowG (by positivity)
        _ = ((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0 *
              ((Fintype.card UInt64 : ℝ) ^ q0 * (Fintype.card UInt64 : ℝ) ^ (192 - q0)) := by
            rw [mul_pow, mul_assoc]
        _ = ((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0 * (Fintype.card UInt64 : ℝ) ^ 192 := by
            rw [← pow_add, show q0 + (192 - q0) = 192 by omega]
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i.val < q0
      · simp only [hi, ↓reduceIte, goodW, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hws ⟨i.val, hi⟩
      · simp [hi]
  have hProd : FractionLE (fun p : Digest64 × (Fin 192 → UInt64) =>
        checkPowDigest powBits p.1 = true ∧
        ∀ j : Fin q0, (⟨maskQueryWord logLeaves (p.2 ⟨j.val, by omega⟩),
          maskQueryWord_lt hlogLt _⟩ : Fin (2 ^ logLeaves)) ∈ B)
      ((1 / (2 : ℝ) ^ powBits) * ((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0) := by
    obtain ⟨S1, hS1c, hS1m⟩ := hPow
    obtain ⟨S2, hS2c, hS2m⟩ := hQ
    refine ⟨S1 ×ˢ S2, ?_, fun p ⟨h1, h2⟩ => Finset.mem_product.mpr ⟨hS1m p.1 h1, hS2m p.2 h2⟩⟩
    rw [Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    calc (S1.card : ℝ) * (S2.card : ℝ)
        ≤ ((1 / (2 : ℝ) ^ powBits) * (Fintype.card Digest64 : ℝ)) *
            ((((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0) * (Fintype.card (Fin 192 → UInt64) : ℝ)) :=
          mul_le_mul hS1c hS2c (Nat.cast_nonneg _) (by positivity)
      _ = ((1 / (2 : ℝ) ^ powBits) * ((B.card : ℝ) / (2 ^ logLeaves : ℝ)) ^ q0) *
            ((Fintype.card Digest64 : ℝ) * (Fintype.card (Fin 192 → UInt64) : ℝ)) := by ring
  -- Event B: `shiftRand0` hit-or-none on `ws` starting at `q0`!
  have hSh := fractionLE_proj_snd (α := Digest64)
    (fractionLE_xofScanExt5_hitOrNone q0 hq0 Pshift hShift)
  exact fractionLE_equiv whirQromYPowEquiv (hProd.or hSh)

/-! ### Flush-Invariance & Deterministic Alignment Helpers -/

/-- `chFlushWith` is idempotent (`pending` becomes empty on first flush). -/
theorem chFlushWith_idem (H : WhirHashOracle) (c : V7Challenger) :
    chFlushWith H (chFlushWith H c) = chFlushWith H c := by
  unfold chFlushWith
  by_cases hemp : (c.pending.size == 0) = true
  · simp [hemp]
  · simp [hemp]

theorem chSampleU64With_eq_flush (H : WhirHashOracle) (c : V7Challenger) :
    chSampleU64With H c = chSampleU64With H (chFlushWith H c) := by
  unfold chSampleU64With
  rw [chFlushWith_idem]

theorem chSampleBaseAuxWith_succ_eq_flush (H : WhirHashOracle) (fuel : ℕ) (c : V7Challenger) :
    chSampleBaseAuxWith H (fuel + 1) c = chSampleBaseAuxWith H (fuel + 1) (chFlushWith H c) := by
  unfold chSampleBaseAuxWith
  rw [chSampleU64With_eq_flush]

theorem sampleChallengeExt5With_eq_flush (H : WhirHashOracle) (c : V7Challenger) :
    sampleChallengeExt5With H c = sampleChallengeExt5With H (chFlushWith H c) := by
  unfold sampleChallengeExt5With chSampleExt5AuxWith
  have hsf : sampleFuel = 63 + 1 := rfl
  rw [hsf, chSampleBaseAuxWith_succ_eq_flush]

theorem sampleQueryIndicesWith_eq_flush (H : WhirHashOracle) (c : V7Challenger)
    (logLeaves count : ℕ) (hcnt : 0 < count) :
    sampleQueryIndicesWith H c logLeaves count =
      sampleQueryIndicesWith H (chFlushWith H c) logLeaves count := by
  unfold sampleQueryIndicesWith
  by_cases hge : logLeaves >= 64
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    let mask : UInt64 := if logLeaves == 0 then 0 else ((1 : UInt64) <<< logLeaves.toUInt64) - 1
    let step : (V7Challenger × Array Nat) → Nat → (V7Challenger × Array Nat) :=
      fun s _ => let (next, w) := chSampleU64With H s.1; (next, s.2.push (w &&& mask).toNat)
    have hrun : ∀ ch0 : V7Challenger,
        (forIn (m := Id) [0:count] (ch0, Array.mkEmpty count)
          (fun _ s => pure (ForInStep.yield (step s 0)))).run =
        (List.range count).foldl step (ch0, Array.mkEmpty count) := fun ch0 => by
      rw [range_zero_forIn_eq_list]
      exact list_forIn_id_yield_eq_foldl _ _ _
    have hfold : (List.range count).foldl step (c, Array.mkEmpty count) =
        (List.range count).foldl step (chFlushWith H c, Array.mkEmpty count) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcnt)
      rw [List.range_eq_range', List.range'_succ, List.foldl_cons, List.foldl_cons]
      dsimp only [step]
      rw [chSampleU64With_eq_flush]
    change some ((forIn (m := Id) [0:count] (c, Array.mkEmpty count)
        (fun _ s => pure (ForInStep.yield (step s 0)))).run) =
      some ((forIn (m := Id) [0:count] (chFlushWith H c, Array.mkEmpty count)
        (fun _ s => pure (ForInStep.yield (step s 0)))).run)
    rw [hrun c, hrun (chFlushWith H c), hfold]

/-- Exact stream-scanning of 3 sequential `GoldilocksExt5` elements (`batchGamma, ood0_0, ood0_1`). -/
def xofScanThreeExt5 (ws : Fin 192 → UInt64) (pos : ℕ) :
    Option (ℕ × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := do
  let (p1, a) ← xofScanExt5 ws pos
  let (p2, b) ← xofScanExt5 ws p1
  let (p3, c) ← xofScanExt5 ws p2
  some (p3, a, b, c)

/-- Exact stream-scanning of 4 sequential `GoldilocksExt5` elements (`zookRho, batchGamma, ood0_0, ood0_1`). -/
def xofScanFourExt5 (ws : Fin 192 → UInt64) (pos : ℕ) :
    Option (ℕ × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := do
  let (p1, a) ← xofScanExt5 ws pos
  let (p2, b) ← xofScanExt5 ws p1
  let (p3, c) ← xofScanExt5 ws p2
  let (p4, d) ← xofScanExt5 ws p3
  some (p4, a, b, c, d)

/-- Exact stream-scanning of 5 sequential `GoldilocksExt5` elements
(`zookRho, batchGamma, betaMask, ood0_0, ood0_1`) for `verifyWhirZkWithWeightWith ... (some em)`. -/
def xofScanFiveExt5 (ws : Fin 192 → UInt64) (pos : ℕ) :
    Option (ℕ × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := do
  let (p1, a) ← xofScanExt5 ws pos
  let (p2, b) ← xofScanExt5 ws p1
  let (p3, c) ← xofScanExt5 ws p2
  let (p4, d) ← xofScanExt5 ws p3
  let (p5, e) ← xofScanExt5 ws p4
  some (p5, a, b, c, d, e)

/-- Two disjoint 6-word blocks in `Fin 192` both being all-non-canonical has fraction `≤ 1 / 2 ^ 384`. -/
theorem fractionLE_block6_pair_nonCanon (b1 b2 : Fin 32) (hne : b1 ≠ b2) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        (∀ j : Fin 6, ¬ (ws ⟨6 * b1.val + j.val, by omega⟩).toNat < Goldilocks.order) ∧
        (∀ j : Fin 6, ¬ (ws ⟨6 * b2.val + j.val, by omega⟩).toNat < Goldilocks.order))
      (1 / (2 : ℝ) ^ 384) := by
  let badU : Finset UInt64 := Finset.univ.filter fun w : UInt64 => ¬ w.toNat < Goldilocks.order
  let inB1 (i : Fin 192) : Prop := 6 * b1.val ≤ i.val ∧ i.val < 6 * b1.val + 6
  let inB2 (i : Fin 192) : Prop := 6 * b2.val ≤ i.val ∧ i.val < 6 * b2.val + 6
  let inBlk (i : Fin 192) : Prop := inB1 i ∨ inB2 i
  have hneVal : b1.val ≠ b2.val := fun h => hne (Fin.ext h)
  have hcardB : ∀ b : Fin 32,
      (Finset.univ.filter fun i : Fin 192 => 6 * b.val ≤ i.val ∧ i.val < 6 * b.val + 6).card = 6 := by
    intro b
    have heq : (Finset.univ.filter fun i : Fin 192 => 6 * b.val ≤ i.val ∧ i.val < 6 * b.val + 6) =
        Finset.univ.image (fun j : Fin 6 => (⟨6 * b.val + j.val, by omega⟩ : Fin 192)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨i.val - 6 * b.val, by omega⟩, Fin.ext (by dsimp; omega)⟩,
             fun ⟨j, hj⟩ => by rw [← hj]; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a c hac; exact Fin.ext (by have := congrArg Fin.val hac; dsimp at this; omega)
  have hcardIn : (Finset.univ.filter inBlk).card = 12 := by
    have hunion : Finset.univ.filter inBlk =
        Finset.univ.filter inB1 ∪ Finset.univ.filter inB2 := by
      ext i; simp [inBlk, inB1, inB2]
    have hdisj : Disjoint (Finset.univ.filter inB1) (Finset.univ.filter inB2) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      dsimp only [inB1, inB2] at hb1 hb2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB b1, hcardB b2]
  have hcardOut : (Finset.univ.filter fun i : Fin 192 => ¬ inBlk i).card = 192 - 12 := by
    have hsum := (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 192))) (p := inBlk)).trans Finset.card_univ
    rw [hcardIn, Fintype.card_fin] at hsum; omega
  let S : Finset (Fin 192 → UInt64) :=
    Fintype.piFinset fun i : Fin 192 => if inBlk i then badU else Finset.univ
  have hScard : (S.card : ℝ) ≤ (1 / (2 : ℝ) ^ 384) * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
    rw [Fintype.card_piFinset, card_fin192_u64, Nat.cast_pow]
    have hprod : (∏ i : Fin 192, (if inBlk i then badU else Finset.univ).card : ℕ) =
        badU.card ^ 12 * (Fintype.card UInt64) ^ (192 - 12) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ inBlk]
      have hp1 : ∏ i ∈ Finset.univ.filter inBlk,
          (if inBlk i then badU else Finset.univ).card = badU.card ^ 12 := by
        calc _ = ∏ _i ∈ Finset.univ.filter inBlk, badU.card :=
              Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
          _ = badU.card ^ 12 := by rw [Finset.prod_const, hcardIn]
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ inBlk i),
          (if inBlk i then badU else Finset.univ).card = (Fintype.card UInt64) ^ (192 - 12) := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i => ¬ inBlk i), (Finset.univ : Finset UInt64).card :=
              Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_filter.mp hi).2]
          _ = (Fintype.card UInt64) ^ (192 - 12) := by
              rw [Finset.prod_const, hcardOut, Finset.card_univ]
      rw [hp1, hp2]
    rw [hprod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have h12 : (badU.card : ℝ) ^ 12 ≤ ((1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) card_nonCanonicalU64_le 12
    have h384 : ((1 / (2 : ℝ) ^ 32) ^ 12) = 1 / (2 : ℝ) ^ 384 := by
      rw [div_pow, one_pow, ← pow_mul, show 32 * 12 = 384 by decide]
    calc (badU.card : ℝ) ^ 12 * (Fintype.card UInt64 : ℝ) ^ (192 - 12)
        ≤ ((1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ)) ^ 12 *
            (Fintype.card UInt64 : ℝ) ^ (192 - 12) :=
          mul_le_mul_of_nonneg_right h12 (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / (2 : ℝ) ^ 32) ^ 12 *
            ((Fintype.card UInt64 : ℝ) ^ 12 * (Fintype.card UInt64 : ℝ) ^ (192 - 12)) := by
          rw [mul_pow, mul_assoc]
      _ = (1 / (2 : ℝ) ^ 384) * (Fintype.card UInt64 : ℝ) ^ 192 := by
          rw [h384, ← pow_add, show 12 + (192 - 12) = 192 by decide]
  refine ⟨S, hScard, fun ws ⟨hw1, hw2⟩ => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  by_cases hi : inBlk i
  · rw [ite_eq_left hi]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hEq : i = ⟨6 * b1.val + (i.val - 6 * b1.val), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hEq]; exact hw1 ⟨i.val - 6 * b1.val, by omega⟩
    · have hEq : i = ⟨6 * b2.val + (i.val - 6 * b2.val), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hEq]; exact hw2 ⟨i.val - 6 * b2.val, by omega⟩
  · rw [ite_eq_right hi]; exact Finset.mem_univ _

/-- **Exhaustion bound for 5 sequential `GoldilocksExt5` draws (`≤ 1024 / 2 ^ 384 = 1 / 2 ^ 374`):**
partitioning `Fin 192` into `32` disjoint 6-word blocks, if at most one block is all-non-canonical
then at least `31 ≥ 25` blocks contain a canonical word and consecutive good blocks are at most
`16 < 64 = sampleFuel` words apart, so `xofScanFiveExt5 ws 0` MUST succeed! -/
theorem fractionLE_xofScanFiveExt5_none :
    FractionLE (fun ws : Fin 192 → UInt64 => xofScanFiveExt5 ws 0 = none)
      (1024 / (2 : ℝ) ^ 384) := by
  let blkBad (b : Fin 32) (ws : Fin 192 → UInt64) : Prop :=
    ∀ j : Fin 6, ¬ (ws ⟨6 * b.val + j.val, by omega⟩).toNat < Goldilocks.order
  let pairPred (idx : Fin 1024) (ws : Fin 192 → UInt64) : Prop :=
    let b1 : Fin 32 := ⟨idx.val / 32, by omega⟩
    let b2 : Fin 32 := ⟨idx.val % 32, by omega⟩
    b1 ≠ b2 ∧ blkBad b1 ws ∧ blkBad b2 ws
  have hEach : ∀ idx : Fin 1024, FractionLE (pairPred idx) (1 / (2 : ℝ) ^ 384) := by
    intro idx
    let b1 : Fin 32 := ⟨idx.val / 32, by omega⟩
    let b2 : Fin 32 := ⟨idx.val % 32, by omega⟩
    by_cases hne : b1 ≠ b2
    · exact (fractionLE_block6_pair_nonCanon b1 b2 hne).mono_left fun ws h => h.2
    · refine ⟨∅, by simp, fun ws h => absurd h.1 hne⟩
  have hunion : FractionLE (fun ws : Fin 192 → UInt64 => ∃ idx : Fin 1024, pairPred idx ws)
      (1024 / (2 : ℝ) ^ 384) := by
    have h := fractionLE_fin_exists (m := 1024) hEach
    refine h.mono_right (by rw [mul_one_div, Nat.cast_ofNat])
  refine hunion.mono_left fun ws hnone => ?_
  by_contra hNoPair
  push Not at hNoPair
  -- At most one block `bBad : Fin 32` is all-non-canonical!
  have hAtMostOne : ∃ bBad : Fin 32, ∀ b : Fin 32, b ≠ bBad →
      ∃ j : Fin 6, (ws ⟨6 * b.val + j.val, by omega⟩).toNat < Goldilocks.order := by
    by_cases hex : ∃ b0 : Fin 32, blkBad b0 ws
    · obtain ⟨b0, hb0⟩ := hex
      refine ⟨b0, fun b hne => ?_⟩
      by_contra hbad
      let idx : Fin 1024 := ⟨32 * b0.val + b.val, by omega⟩
      have hb1 : (⟨idx.val / 32, by omega⟩ : Fin 32) = b0 := Fin.ext (by dsimp [idx]; omega)
      have hb2 : (⟨idx.val % 32, by omega⟩ : Fin 32) = b := Fin.ext (by dsimp [idx]; omega)
      have hfail := hNoPair idx
      dsimp only [pairPred] at hfail
      rw [hb1, hb2] at hfail
      exact hfail ⟨hne.symm, hb0, fun j hj => hbad ⟨j, hj⟩⟩
    · push Not at hex
      refine ⟨0, fun b _ => ?_⟩
      have hb := hex b
      unfold blkBad at hb
      push Not at hb
      exact hb
  obtain ⟨bBad, hGood⟩ := hAtMostOne
  let goodBlk (k : ℕ) : ℕ := if k < bBad.val then k else k + 1
  have hgoodNe : ∀ k, goodBlk k ≠ bBad.val := fun k => by
    dsimp only [goodBlk]; split_ifs <;> omega
  have hgoodStep : ∀ k, goodBlk k + 1 ≤ goodBlk (k + 1) := fun k => by
    dsimp only [goodBlk]; split_ifs <;> omega
  have hgoodLt : ∀ k, k < 25 → goodBlk k < 32 := fun k hk => by
    dsimp only [goodBlk]; split_ifs <;> omega
  have getB : ∀ (k : ℕ), k < 25 → ∀ p : ℕ, p ≤ 6 * goodBlk k →
      ∃ np x, xofScanBase ws p sampleFuel = some (np, x) ∧ np ≤ 6 * goodBlk (k + 1) := by
    intro k hk p hp
    let b0 : ℕ := (p + 5) / 6
    let bNat : ℕ := if b0 = bBad.val then b0 + 1 else b0
    have hb0Le : b0 ≤ goodBlk k := by dsimp only [b0]; omega
    have hbLe : bNat ≤ goodBlk k := by
      have hne := hgoodNe k
      dsimp only [bNat]; split_ifs with h <;> omega
    have hbLt32 : bNat < 32 := lt_of_le_of_lt hbLe (hgoodLt k hk)
    let b : Fin 32 := ⟨bNat, hbLt32⟩
    have hbNe : b ≠ bBad := fun heq => by
      have hv : bNat = bBad.val := congrArg Fin.val heq
      dsimp only [bNat] at hv; split_ifs at hv <;> omega
    obtain ⟨j, hj⟩ := hGood b hbNe
    have hpLeB : p ≤ 6 * bNat := by dsimp only [bNat, b0]; split_ifs <;> omega
    have hdist : 6 * bNat + j.val - p < sampleFuel := by
      unfold sampleFuel; dsimp only [bNat, b0]; split_ifs <;> omega
    have hlt192 : p + (6 * bNat + j.val - p) < 192 := by omega
    have hcan : (ws ⟨p + (6 * bNat + j.val - p), hlt192⟩).toNat < Goldilocks.order := by
      have heq : (⟨p + (6 * bNat + j.val - p), hlt192⟩ : Fin 192) =
          ⟨6 * b.val + j.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [heq]; exact hj
    obtain ⟨np, x, hs, _, hle⟩ :=
      xofScanBase_of_exists_canon ws sampleFuel p (6 * bNat + j.val - p) hdist hlt192 hcan
    have hstep := hgoodStep k
    exact ⟨np, x, hs, by omega⟩
  have get5 : ∀ (q : Fin 5) (p : ℕ), p ≤ 6 * goodBlk (5 * q.val) →
      ∃ np x, xofScanExt5 ws p = some (np, x) ∧ np ≤ 6 * goodBlk (5 * (q.val + 1)) := by
    intro q p hp
    obtain ⟨p1, c0, h0, hp1⟩ := getB (5 * q.val) (by omega) p hp
    obtain ⟨p2, c1, h1, hp2⟩ := getB (5 * q.val + 1) (by omega) p1 hp1
    obtain ⟨p3, c2, h2, hp3⟩ := getB (5 * q.val + 2) (by omega) p2 hp2
    obtain ⟨p4, c3, h3, hp4⟩ := getB (5 * q.val + 3) (by omega) p3 hp3
    obtain ⟨p5, c4, h4, hp5⟩ := getB (5 * q.val + 4) (by omega) p4 hp4
    exact ⟨p5, ⟨c0, c1, c2, c3, c4⟩, xofScanExt5_of_steps h0 h1 h2 h3 h4, by
      simpa [Nat.mul_add] using hp5⟩
  obtain ⟨p1, a, ha, hp1⟩ := get5 0 0 (by omega)
  obtain ⟨p2, b, hb, hp2⟩ := get5 1 p1 (by simpa using hp1)
  obtain ⟨p3, c, hc, hp3⟩ := get5 2 p2 (by simpa using hp2)
  obtain ⟨p4, d, hd, hp4⟩ := get5 3 p3 (by simpa using hp3)
  obtain ⟨p5, e, he, _⟩ := get5 4 p4 (by simpa using hp4)
  have hsome : xofScanFiveExt5 ws 0 = some (p5, a, b, c, d, e) := by
    unfold xofScanFiveExt5
    rw [ha]; simp only [opt_bind_some]
    rw [hb]; simp only [opt_bind_some]
    rw [hc]; simp only [opt_bind_some]
    rw [hd]; simp only [opt_bind_some]
    rw [he]; rfl
  rw [hsome] at hnone; cases hnone

theorem fractionLE_whirQromY_abs_fiveExt5_none :
    FractionLE (fun y : WhirQromY =>
        xofScanFiveExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = none)
      (1024 / (2 : ℝ) ^ 384) :=
  fractionLE_equiv whirQromYPowEquiv (fractionLE_proj_snd fractionLE_xofScanFiveExt5_none)

set_option maxRecDepth 2000 in
/-- **Exact Constant-1 `FractionLE` for Sequential Five-`Ext5` Sampling
(`zookRho, batchGamma, betaMask, ood0_0, ood0_1`) with 3-Stage Predicate `(P₁ ρ, P₂ ρ γ, P₃ ρ γ β)`:**
bounds `xofScanFiveExt5 ws 0 = none ∨ P₁ ρ ∨ P₂ ρ γ ∨ P₃ ρ γ β` by
`e₁ + e₂ + e₃ + 1024 / 2 ^ 384` (`= e₁ + e₂ + e₃ + 1 / 2 ^ 374`)! -/
theorem fractionLE_xofScanFiveExt5_hitOrNone
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop}
    {P₃ : Fp5Model → Fp5Model → Fp5Model → Prop} {e₁ e₂ e₃ : ℝ}
    (hP₁ : FractionLE P₁ e₁)
    (hP₂ : ∀ ρ, FractionLE (P₂ ρ) e₂)
    (hP₃ : ∀ ρ γ, FractionLE (P₃ ρ γ) e₃) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        match xofScanFiveExt5 ws 0 with
        | none => True
        | some (_, ρ, γ, β, _, _) =>
          P₁ (GoldilocksExt5.toModel ρ) ∨
          P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) ∨
          P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β))
      (e₁ + e₂ + e₃ + 1024 / (2 : ℝ) ^ 384) := by
  classical
  have baseEqPref : ∀ (lim : ℕ) (hlim : lim ≤ 192) (ws₁ ws₂ : Fin 192 → UInt64),
      (∀ i : ℕ, (hi : i < lim) → ws₁ ⟨i, by omega⟩ = ws₂ ⟨i, by omega⟩) →
      ∀ fuel pos np x, np ≤ lim →
        xofScanBase ws₁ pos fuel = some (np, x) → xofScanBase ws₂ pos fuel = some (np, x) := by
    intro lim hlim ws₁ ws₂ heq fuel
    induction fuel with
    | zero => intro _ _ _ _ h; simp [xofScanBase] at h
    | succ fuel ih =>
      intro pos np x hle h
      obtain ⟨h1, h2, _⟩ := xofScanBase_spec ws₁ (fuel + 1) pos np x h
      unfold xofScanBase at h ⊢
      rw [dite_eq_left (by omega : pos < 192)] at h ⊢
      rw [← heq pos (by omega)]
      cases hc : Goldilocks.ofCanonical? (ws₁ ⟨pos, by omega⟩) with
      | some v => simp only [hc] at h ⊢; exact h
      | none => simp only [hc] at h ⊢; exact ih (pos + 1) np x hle h
  have ext5EqPref : ∀ (lim : ℕ) (hlim : lim ≤ 192) (ws₁ ws₂ : Fin 192 → UInt64),
      (∀ i : ℕ, (hi : i < lim) → ws₁ ⟨i, by omega⟩ = ws₂ ⟨i, by omega⟩) →
      ∀ start np x, np ≤ lim →
        xofScanExt5 ws₁ start = some (np, x) → xofScanExt5 ws₂ start = some (np, x) := by
    intro lim hlim ws₁ ws₂ heq start np x hle h
    unfold xofScanExt5 at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q1, c0⟩, hs0, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q2, c1⟩, hs1, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q3, c2⟩, hs2, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q4, c3⟩, hs3, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q5, c4⟩, hs4, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨sp0_1, _, _⟩ := xofScanBase_spec ws₁ sampleFuel start q1 c0 hs0
    obtain ⟨sp1_1, _, _⟩ := xofScanBase_spec ws₁ sampleFuel q1 q2 c1 hs1
    obtain ⟨sp2_1, _, _⟩ := xofScanBase_spec ws₁ sampleFuel q2 q3 c2 hs2
    obtain ⟨sp3_1, _, _⟩ := xofScanBase_spec ws₁ sampleFuel q3 q4 c3 hs3
    obtain ⟨sp4_1, _, _⟩ := xofScanBase_spec ws₁ sampleFuel q4 q5 c4 hs4
    exact xofScanExt5_of_steps
      (baseEqPref lim hlim ws₁ ws₂ heq sampleFuel start q1 c0 (by omega) hs0)
      (baseEqPref lim hlim ws₁ ws₂ heq sampleFuel q1 q2 c1 (by omega) hs1)
      (baseEqPref lim hlim ws₁ ws₂ heq sampleFuel q2 q3 c2 (by omega) hs2)
      (baseEqPref lim hlim ws₁ ws₂ heq sampleFuel q3 q4 c3 (by omega) hs3)
      (baseEqPref lim hlim ws₁ ws₂ heq sampleFuel q4 q5 c4 hle hs4)
  have twoExt5EqPref : ∀ (p2 : ℕ) (hp2 : p2 ≤ 192) (ws₁ ws₂ : Fin 192 → UInt64),
      (∀ i : Fin p2, ws₁ ⟨i.val, by omega⟩ = ws₂ ⟨i.val, by omega⟩) →
      ∀ ρ γ, xofScanTwoExt5 ws₁ 0 = some (p2, ρ, γ) → xofScanTwoExt5 ws₂ 0 = some (p2, ρ, γ) := by
    intro p2 hp2 ws₁ ws₂ heq ρ γ h
    unfold xofScanTwoExt5 at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q1, ρ'⟩, h1, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨q2, γ'⟩, h2, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hq1le : q1 ≤ q2 := by
      unfold xofScanExt5 at h2
      rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨a1, c0⟩, hs0, h2⟩
      rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨a2, c1⟩, hs1, h2⟩
      rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨a3, c2⟩, hs2, h2⟩
      rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨a4, c3⟩, hs3, h2⟩
      rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨a5, c4⟩, hs4, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      have := (xofScanBase_spec ws₁ sampleFuel q1 a1 c0 hs0).1
      have := (xofScanBase_spec ws₁ sampleFuel a1 a2 c1 hs1).1
      have := (xofScanBase_spec ws₁ sampleFuel a2 a3 c2 hs2).1
      have := (xofScanBase_spec ws₁ sampleFuel a3 a4 c3 hs3).1
      have := (xofScanBase_spec ws₁ sampleFuel a4 a5 c4 hs4).1
      omega
    have heq' : ∀ i : ℕ, (hi : i < q2) → ws₁ ⟨i, by omega⟩ = ws₂ ⟨i, by omega⟩ :=
      fun i hi => heq ⟨i, hi⟩
    exact xofScanTwoExt5_of_steps
      (ext5EqPref q2 hp2 ws₁ ws₂ heq' 0 q1 ρ' hq1le h1)
      (ext5EqPref q2 hp2 ws₁ ws₂ heq' q1 q2 γ' le_rfl h2)
  have hscan_suf : ∀ (p : ℕ) (ws₁ ws₂ : Fin 192 → UInt64),
      (∀ i : Fin 192, p ≤ i.val → ws₁ i = ws₂ i) →
      ∀ fuel pos, p ≤ pos → xofScanBase ws₁ pos fuel = xofScanBase ws₂ pos fuel := by
    intro p ws₁ ws₂ heq fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ fuel ih =>
      intro pos hge
      unfold xofScanBase
      split_ifs with hp
      · rw [heq ⟨pos, hp⟩ hge]
        cases Goldilocks.ofCanonical? (ws₂ ⟨pos, hp⟩) with
        | some _ => rfl
        | none => exact ih (pos + 1) (by omega)
      · rfl
  have hext5_suf : ∀ (p : ℕ) (ws₁ ws₂ : Fin 192 → UInt64),
      (∀ i : Fin 192, p ≤ i.val → ws₁ i = ws₂ i) →
      xofScanExt5 ws₁ p = xofScanExt5 ws₂ p := by
    intro p ws₁ ws₂ heq
    unfold xofScanExt5
    rw [hscan_suf p ws₁ ws₂ heq sampleFuel p le_rfl]
    cases h0 : xofScanBase ws₂ p sampleFuel with
    | none => rfl
    | some a0 =>
      obtain ⟨sp0_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel p a0.1 a0.2 h0
      simp only [opt_bind_some]
      rw [hscan_suf p ws₁ ws₂ heq sampleFuel a0.1 (by omega)]
      cases h1 : xofScanBase ws₂ a0.1 sampleFuel with
      | none => rfl
      | some a1 =>
        obtain ⟨sp1_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel a0.1 a1.1 a1.2 h1
        simp only [opt_bind_some]
        rw [hscan_suf p ws₁ ws₂ heq sampleFuel a1.1 (by omega)]
        cases h2 : xofScanBase ws₂ a1.1 sampleFuel with
        | none => rfl
        | some a2 =>
          obtain ⟨sp2_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel a1.1 a2.1 a2.2 h2
          simp only [opt_bind_some]
          rw [hscan_suf p ws₁ ws₂ heq sampleFuel a2.1 (by omega)]
          cases h3 : xofScanBase ws₂ a2.1 sampleFuel with
          | none => rfl
          | some a3 =>
            obtain ⟨sp3_1, _, _⟩ := xofScanBase_spec ws₂ sampleFuel a2.1 a3.1 a3.2 h3
            simp only [opt_bind_some]
            rw [hscan_suf p ws₁ ws₂ heq sampleFuel a3.1 (by omega)]
  have hcyl_bound : ∀ (p : Fin 192) (pref : Fin p.val → UInt64)
      (Q : Fp5Model → Prop) (eQ : ℝ), FractionLE Q eQ →
      ((Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          (∀ i : Fin p.val, ws ⟨i.val, by omega⟩ = pref i) ∧
          ∃ np x, xofScanExt5 ws p.val = some (np, x) ∧ Q (GoldilocksExt5.toModel x)).card : ℝ) ≤
      eQ * ((Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          ∀ i : Fin p.val, ws ⟨i.val, by omega⟩ = pref i).card : ℝ) := by
    intro p pref Q eQ hQ
    let sufEqv : (Fin 192 → UInt64) ≃ (Fin p.val → UInt64) × (Fin (192 - p.val) → UInt64) :=
      { toFun := fun ws => (fun i => ws ⟨i.val, by omega⟩, fun j => ws ⟨p.val + j.val, by omega⟩)
        invFun := fun ⟨pr, sf⟩ i =>
          if h : i.val < p.val then pr ⟨i.val, h⟩ else sf ⟨i.val - p.val, by omega⟩
        left_inv := fun ws => by
          funext i; dsimp only; split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun ⟨pr, sf⟩ => by
          apply Prod.ext
          · funext i; dsimp only; simp [i.isLt]
          · funext i; dsimp only; simp [show ¬ p.val + i.val < p.val by omega] }
    let badSuf : Finset (Fin (192 - p.val) → UInt64) :=
      Finset.univ.filter fun sf =>
        ∃ np x, xofScanExt5 (sufEqv.symm (pref, sf)) p.val = some (np, x) ∧
          Q (GoldilocksExt5.toModel x)
    have hLHS_card : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          (∀ i : Fin p.val, ws ⟨i.val, by omega⟩ = pref i) ∧
          ∃ np x, xofScanExt5 ws p.val = some (np, x) ∧ Q (GoldilocksExt5.toModel x)).card =
        badSuf.card := by
      have hmap : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          (∀ i : Fin p.val, ws ⟨i.val, by omega⟩ = pref i) ∧
          ∃ np x, xofScanExt5 ws p.val = some (np, x) ∧ Q (GoldilocksExt5.toModel x)).map
          sufEqv.toEmbedding = ({pref} : Finset _) ×ˢ badSuf := by
        ext ⟨pr, sf⟩
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
          Finset.mem_singleton, badSuf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ws, ⟨hpr, hsf⟩, heq⟩
          have h1 : pr = pref := (congrArg Prod.fst heq).symm.trans (funext hpr)
          refine ⟨h1, ?_⟩
          have hwsEq : ws = sufEqv.symm (pref, sf) := by rw [← h1, ← heq, sufEqv.symm_apply_apply]
          rwa [← hwsEq]
        · rintro ⟨rfl, hsf⟩
          refine ⟨sufEqv.symm (pr, sf), ⟨fun i => ?_, hsf⟩, sufEqv.apply_symm_apply _⟩
          exact congrFun (congrArg Prod.fst (sufEqv.apply_symm_apply (pr, sf))) i
      rw [← Finset.card_map sufEqv.toEmbedding, hmap, Finset.card_product, Finset.card_singleton, one_mul]
    have hCyl_card : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          ∀ i : Fin p.val, ws ⟨i.val, by omega⟩ = pref i).card =
        Fintype.card (Fin (192 - p.val) → UInt64) := by
      have hmap : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          ∀ i : Fin p.val, ws ⟨i.val, by omega⟩ = pref i).map sufEqv.toEmbedding =
          ({pref} : Finset _) ×ˢ Finset.univ := by
        ext ⟨pr, sf⟩
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨ws, hpr, heq⟩; exact (congrArg Prod.fst heq).symm.trans (funext hpr)
        · rintro rfl
          refine ⟨sufEqv.symm (pr, sf), fun i => ?_, sufEqv.apply_symm_apply _⟩
          exact congrFun (congrArg Prod.fst (sufEqv.apply_symm_apply (pr, sf))) i
      rw [← Finset.card_map sufEqv.toEmbedding, hmap, Finset.card_product, Finset.card_singleton,
        one_mul, Finset.card_univ]
    have hGlob := fractionLE_xofScanExt5_cond p.val (by omega) (fun _ => Q) (fun _ => hQ)
    have hGlobCard := hGlob.card_filter_le
    have hGlobEq : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          ∃ np x, xofScanExt5 ws p.val = some (np, x) ∧ Q (GoldilocksExt5.toModel x)).card =
        Fintype.card (Fin p.val → UInt64) * badSuf.card := by
      have hmap : (Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          ∃ np x, xofScanExt5 ws p.val = some (np, x) ∧ Q (GoldilocksExt5.toModel x)).map
          sufEqv.toEmbedding = Finset.univ ×ˢ badSuf := by
        ext ⟨pr, sf⟩
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_product,
          Finset.mem_univ, true_and, badSuf, Finset.mem_filter]
        constructor
        · rintro ⟨ws, hws, heq⟩
          have hwsEq : ws = sufEqv.symm (pr, sf) := by rw [← heq, sufEqv.symm_apply_apply]
          have hsame : xofScanExt5 ws p.val = xofScanExt5 (sufEqv.symm (pref, sf)) p.val := by
            rw [hwsEq]
            exact hext5_suf p.val _ _ fun i hi => by
              simp only [sufEqv, Equiv.coe_fn_symm_mk, show ¬ i.val < p.val by omega, ↓reduceDIte]
          rwa [← hsame]
        · intro hsf
          refine ⟨sufEqv.symm (pr, sf), ?_, sufEqv.apply_symm_apply _⟩
          have hsame : xofScanExt5 (sufEqv.symm (pr, sf)) p.val =
              xofScanExt5 (sufEqv.symm (pref, sf)) p.val :=
            hext5_suf p.val _ _ fun i hi => by
              simp only [sufEqv, Equiv.coe_fn_symm_mk, show ¬ i.val < p.val by omega, ↓reduceDIte]
          rwa [hsame]
      rw [← Finset.card_map sufEqv.toEmbedding, hmap, Finset.card_product, Finset.card_univ]
    rw [hLHS_card, hCyl_card]
    rw [hGlobEq, Fintype.card_congr sufEqv, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at hGlobCard
    have hpos : (0 : ℝ) < Fintype.card (Fin p.val → UInt64) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  -- Event 1: `P₁ ρ` (`≤ e₁`)
  have h1 : FractionLE (fun ws : Fin 192 → UInt64 =>
      ∃ p1 ρ, xofScanExt5 ws 0 = some (p1, ρ) ∧ P₁ (GoldilocksExt5.toModel ρ)) e₁ :=
    fractionLE_xofScanExt5_cond 0 (by omega) (fun _ => P₁) (fun _ => hP₁)
  -- Event 2: `P₂ ρ γ` (`≤ e₂`)
  have h2 : FractionLE (fun ws : Fin 192 → UInt64 =>
      ∃ p1 p2 ρ γ, xofScanExt5 ws 0 = some (p1, ρ) ∧ xofScanExt5 ws p1 = some (p2, γ) ∧
        P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ)) e₂ := by
    let Key := Σ p1 : Fin 192, Fin p1.val → UInt64
    let cyl (k : Key) : Finset (Fin 192 → UInt64) :=
      Finset.univ.filter fun ws => ∀ i : Fin k.1.val, ws ⟨i.val, by omega⟩ = k.2 i
    let hasRho (k : Key) : Prop :=
      ∃ ws ∈ cyl k, ∃ ρ, xofScanExt5 ws 0 = some (k.1.val, ρ)
    let hit2 : Finset (Fin 192 → UInt64) :=
      Finset.univ.filter fun ws =>
        ∃ p1 p2 ρ γ, xofScanExt5 ws 0 = some (p1, ρ) ∧ xofScanExt5 ws p1 = some (p2, γ) ∧
          P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ)
    have hdisjK : Set.PairwiseDisjoint (↑(Finset.univ.filter hasRho) : Set Key) cyl := by
      intro k1 hk1 k2 hk2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ws hw1 hw2
      obtain ⟨ws1, hws1, ρ1, h1'⟩ := (Finset.mem_filter.mp hk1).2
      obtain ⟨ws2, hws2, ρ2, h2'⟩ := (Finset.mem_filter.mp hk2).2
      have hw1' := ext5EqPref k1.1.val (by omega) ws1 ws
        (fun i hi => ((Finset.mem_filter.mp hws1).2 ⟨i, hi⟩).trans ((Finset.mem_filter.mp hw1).2 ⟨i, hi⟩).symm)
        0 k1.1.val ρ1 le_rfl h1'
      have hw2' := ext5EqPref k2.1.val (by omega) ws2 ws
        (fun i hi => ((Finset.mem_filter.mp hws2).2 ⟨i, hi⟩).trans ((Finset.mem_filter.mp hw2).2 ⟨i, hi⟩).symm)
        0 k2.1.val ρ2 le_rfl h2'
      have hp1eq : k1.1 = k2.1 := Fin.ext (congrArg Prod.fst (Option.some.inj (hw1'.symm.trans hw2')))
      rcases k1 with ⟨p1, pr1⟩; rcases k2 with ⟨p2, pr2⟩
      dsimp only at hp1eq; subst hp1eq
      apply hne; congr 1; funext i
      exact ((Finset.mem_filter.mp hw1).2 i).symm.trans ((Finset.mem_filter.mp hw2).2 i)
    have hcov2 : hit2 ⊆ (Finset.univ.filter hasRho).biUnion fun k => hit2 ∩ cyl k := by
      intro ws hws
      obtain ⟨p1, p2, ρ, γ, h1', h2', _⟩ := (Finset.mem_filter.mp hws).2
      have hp1lt : p1 < 192 := by
        unfold xofScanExt5 at h2'
        rcases Option.bind_eq_some_iff.mp h2' with ⟨⟨q1, c0⟩, hs0, _⟩
        obtain ⟨sp1, sp2, _⟩ := xofScanBase_spec ws sampleFuel p1 q1 c0 hs0; omega
      let k : Key := ⟨⟨p1, hp1lt⟩, fun i => ws ⟨i.val, by omega⟩⟩
      have hmemC : ws ∈ cyl k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ws, hmemC, ρ, h1'⟩⟩,
        Finset.mem_inter.mpr ⟨hws, hmemC⟩⟩
    have hEachK : ∀ k ∈ Finset.univ.filter hasRho,
        ((hit2 ∩ cyl k).card : ℝ) ≤ e₂ * ((cyl k).card : ℝ) := by
      intro k hk
      obtain ⟨ws0, hws0, ρ0, hρ0⟩ := (Finset.mem_filter.mp hk).2
      have hsub : hit2 ∩ cyl k ⊆ Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          (∀ i : Fin k.1.val, ws ⟨i.val, by omega⟩ = k.2 i) ∧
          ∃ p2 γ, xofScanExt5 ws k.1.val = some (p2, γ) ∧
            P₂ (GoldilocksExt5.toModel ρ0) (GoldilocksExt5.toModel γ) := by
        intro ws hws
        rcases Finset.mem_inter.mp hws with ⟨hH, hC⟩
        have hpr := (Finset.mem_filter.mp hC).2
        have hwsEq : xofScanExt5 ws 0 = some (k.1.val, ρ0) :=
          ext5EqPref k.1.val (by omega) ws0 ws
            (fun i hi => ((Finset.mem_filter.mp hws0).2 ⟨i, hi⟩).trans (hpr ⟨i, hi⟩).symm)
            0 k.1.val ρ0 le_rfl hρ0
        obtain ⟨p1, p2, ρ, γ, h1', h2', hP⟩ := (Finset.mem_filter.mp hH).2
        have hpair := Option.some.inj (h1'.symm.trans hwsEq)
        have hp1e : p1 = k.1.val := congrArg Prod.fst hpair
        have hρe : ρ = ρ0 := congrArg Prod.snd hpair
        subst hp1e hρe
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, p2, γ, h2', hP⟩
      exact (show ((hit2 ∩ cyl k).card : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans
        (hcyl_bound k.1 k.2 (P₂ (GoldilocksExt5.toModel ρ0)) e₂ (hP₂ _))
    have he₂0 : 0 ≤ e₂ := (hP₂ 0).nonneg
    refine ⟨hit2, ?_, fun ws hws => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩⟩
    have hsum1 : (hit2.card : ℝ) ≤ ∑ k ∈ Finset.univ.filter hasRho, ((hit2 ∩ cyl k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hsum2 : (∑ k ∈ Finset.univ.filter hasRho, (cyl k).card) ≤
        Fintype.card (Fin 192 → UInt64) := by
      rw [← Finset.card_biUnion hdisjK]; exact Finset.card_le_univ _
    calc (hit2.card : ℝ)
        ≤ ∑ k ∈ Finset.univ.filter hasRho, ((hit2 ∩ cyl k).card : ℝ) := hsum1
      _ ≤ ∑ k ∈ Finset.univ.filter hasRho, e₂ * ((cyl k).card : ℝ) := Finset.sum_le_sum hEachK
      _ = e₂ * (∑ k ∈ Finset.univ.filter hasRho, ((cyl k).card : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ e₂ * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ he₂0; exact_mod_cast hsum2
  -- Event 3: `P₃ ρ γ β` (`≤ e₃`)
  have h3 : FractionLE (fun ws : Fin 192 → UInt64 =>
      ∃ p2 p3 ρ γ β, xofScanTwoExt5 ws 0 = some (p2, ρ, γ) ∧ xofScanExt5 ws p2 = some (p3, β) ∧
        P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β)) e₃ := by
    let Key := Σ p2 : Fin 192, Fin p2.val → UInt64
    let cyl (k : Key) : Finset (Fin 192 → UInt64) :=
      Finset.univ.filter fun ws => ∀ i : Fin k.1.val, ws ⟨i.val, by omega⟩ = k.2 i
    let hasPair (k : Key) : Prop :=
      ∃ ws ∈ cyl k, ∃ ρ γ, xofScanTwoExt5 ws 0 = some (k.1.val, ρ, γ)
    let hit3 : Finset (Fin 192 → UInt64) :=
      Finset.univ.filter fun ws =>
        ∃ p2 p3 ρ γ β, xofScanTwoExt5 ws 0 = some (p2, ρ, γ) ∧ xofScanExt5 ws p2 = some (p3, β) ∧
          P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β)
    have hdisjK : Set.PairwiseDisjoint (↑(Finset.univ.filter hasPair) : Set Key) cyl := by
      intro k1 hk1 k2 hk2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ws hw1 hw2
      obtain ⟨ws1, hws1, ρ1, γ1, h1'⟩ := (Finset.mem_filter.mp hk1).2
      obtain ⟨ws2, hws2, ρ2, γ2, h2'⟩ := (Finset.mem_filter.mp hk2).2
      have hw1' := twoExt5EqPref k1.1.val (by omega) ws1 ws
        (fun i => ((Finset.mem_filter.mp hws1).2 i).trans ((Finset.mem_filter.mp hw1).2 i).symm) ρ1 γ1 h1'
      have hw2' := twoExt5EqPref k2.1.val (by omega) ws2 ws
        (fun i => ((Finset.mem_filter.mp hws2).2 i).trans ((Finset.mem_filter.mp hw2).2 i).symm) ρ2 γ2 h2'
      have hp2eq : k1.1 = k2.1 := Fin.ext (congrArg Prod.fst (Option.some.inj (hw1'.symm.trans hw2')))
      rcases k1 with ⟨p1, pr1⟩; rcases k2 with ⟨p2, pr2⟩
      dsimp only at hp2eq; subst hp2eq
      apply hne; congr 1; funext i
      exact ((Finset.mem_filter.mp hw1).2 i).symm.trans ((Finset.mem_filter.mp hw2).2 i)
    have hcov3 : hit3 ⊆ (Finset.univ.filter hasPair).biUnion fun k => hit3 ∩ cyl k := by
      intro ws hws
      obtain ⟨p2, p3, ρ, γ, β, h12, h3', _⟩ := (Finset.mem_filter.mp hws).2
      have hp2lt : p2 < 192 := by
        unfold xofScanExt5 at h3'
        rcases Option.bind_eq_some_iff.mp h3' with ⟨⟨q1, c0⟩, hs0, _⟩
        obtain ⟨sp1, sp2, _⟩ := xofScanBase_spec ws sampleFuel p2 q1 c0 hs0; omega
      let k : Key := ⟨⟨p2, hp2lt⟩, fun i => ws ⟨i.val, by omega⟩⟩
      have hmemC : ws ∈ cyl k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ws, hmemC, ρ, γ, h12⟩⟩,
        Finset.mem_inter.mpr ⟨hws, hmemC⟩⟩
    have hEachK : ∀ k ∈ Finset.univ.filter hasPair,
        ((hit3 ∩ cyl k).card : ℝ) ≤ e₃ * ((cyl k).card : ℝ) := by
      intro k hk
      obtain ⟨ws0, hws0, ρ0, γ0, hρ0⟩ := (Finset.mem_filter.mp hk).2
      have hsub : hit3 ∩ cyl k ⊆ Finset.univ.filter fun ws : Fin 192 → UInt64 =>
          (∀ i : Fin k.1.val, ws ⟨i.val, by omega⟩ = k.2 i) ∧
          ∃ p3 β, xofScanExt5 ws k.1.val = some (p3, β) ∧
            P₃ (GoldilocksExt5.toModel ρ0) (GoldilocksExt5.toModel γ0) (GoldilocksExt5.toModel β) := by
        intro ws hws
        rcases Finset.mem_inter.mp hws with ⟨hH, hC⟩
        have hpr := (Finset.mem_filter.mp hC).2
        have hwsEq : xofScanTwoExt5 ws 0 = some (k.1.val, ρ0, γ0) :=
          twoExt5EqPref k.1.val (by omega) ws0 ws
            (fun i => ((Finset.mem_filter.mp hws0).2 i).trans (hpr i).symm) ρ0 γ0 hρ0
        obtain ⟨p2, p3, ρ, γ, β, h12, h3', hP⟩ := (Finset.mem_filter.mp hH).2
        have htup := Option.some.inj (h12.symm.trans hwsEq)
        have hp2e : p2 = k.1.val := congrArg Prod.fst htup
        have hρe : ρ = ρ0 := congrArg (fun t => t.2.1) htup
        have hγe : γ = γ0 := congrArg (fun t => t.2.2) htup
        subst hp2e hρe hγe
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, p3, β, h3', hP⟩
      exact (show ((hit3 ∩ cyl k).card : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans
        (hcyl_bound k.1 k.2 (P₃ (GoldilocksExt5.toModel ρ0) (GoldilocksExt5.toModel γ0)) e₃ (hP₃ _ _))
    have he₃0 : 0 ≤ e₃ := (hP₃ 0 0).nonneg
    refine ⟨hit3, ?_, fun ws hws => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩⟩
    have hsum1 : (hit3.card : ℝ) ≤ ∑ k ∈ Finset.univ.filter hasPair, ((hit3 ∩ cyl k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov3).trans Finset.card_biUnion_le
    have hsum2 : (∑ k ∈ Finset.univ.filter hasPair, (cyl k).card) ≤
        Fintype.card (Fin 192 → UInt64) := by
      rw [← Finset.card_biUnion hdisjK]; exact Finset.card_le_univ _
    calc (hit3.card : ℝ)
        ≤ ∑ k ∈ Finset.univ.filter hasPair, ((hit3 ∩ cyl k).card : ℝ) := hsum1
      _ ≤ ∑ k ∈ Finset.univ.filter hasPair, e₃ * ((cyl k).card : ℝ) := Finset.sum_le_sum hEachK
      _ = e₃ * (∑ k ∈ Finset.univ.filter hasPair, ((cyl k).card : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ e₃ * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ he₃0; exact_mod_cast hsum2
  -- Combine `h1`, `h2`, `h3`, and `fractionLE_xofScanFiveExt5_none`!
  refine (((h1.or h2).or h3).or fractionLE_xofScanFiveExt5_none).mono_left fun ws h => ?_
  cases hsc : xofScanFiveExt5 ws 0 with
  | none => exact Or.inr rfl
  | some t =>
    rcases t with ⟨p5, ρ, γ, β, o0, o1⟩
    simp only [hsc] at h
    unfold xofScanFiveExt5 at hsc
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p1, ρ'⟩, h1', hsc⟩
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p2, γ'⟩, h2', hsc⟩
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p3, β'⟩, h3', hsc⟩
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p4, o0'⟩, _, hsc⟩
    rcases Option.bind_eq_some_iff.mp hsc with ⟨⟨p5', o1'⟩, _, hsc⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsc
    rcases h with hP1 | hP2 | hP3
    · exact Or.inl (Or.inl (Or.inl ⟨p1, ρ', h1', hP1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p1, p2, ρ', γ', h1', h2', hP2⟩))
    · exact Or.inl (Or.inr ⟨p2, p3, ρ', γ', β', xofScanTwoExt5_of_steps h1' h2', h3', hP3⟩)

theorem fractionLE_whirQromY_abs_fiveExt5
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop}
    {P₃ : Fp5Model → Fp5Model → Fp5Model → Prop} {e₁ e₂ e₃ : ℝ}
    (hP₁ : FractionLE P₁ e₁)
    (hP₂ : ∀ ρ, FractionLE (P₂ ρ) e₂)
    (hP₃ : ∀ ρ γ, FractionLE (P₃ ρ γ) e₃) :
    FractionLE (fun y : WhirQromY =>
        match xofScanFiveExt5 (xofWords fun i : Fin 24 => y i.succ) 0 with
        | none => True
        | some (_, ρ, γ, β, _, _) =>
          P₁ (GoldilocksExt5.toModel ρ) ∨
          P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) ∨
          P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β))
      (e₁ + e₂ + e₃ + 1024 / (2 : ℝ) ^ 384) :=
  fractionLE_equiv whirQromYPowEquiv
    (fractionLE_proj_snd (fractionLE_xofScanFiveExt5_hitOrNone hP₁ hP₂ hP₃))

theorem fractionLE_xofScanThreeExt5_hitOrNone
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop}
    {P₃ : Fp5Model → Fp5Model → Fp5Model → Prop} {e₁ e₂ e₃ : ℝ}
    (hP₁ : FractionLE P₁ e₁)
    (hP₂ : ∀ ρ, FractionLE (P₂ ρ) e₂)
    (hP₃ : ∀ ρ γ, FractionLE (P₃ ρ γ) e₃) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        match xofScanThreeExt5 ws 0 with
        | none => True
        | some (_, ρ, γ, β) =>
          P₁ (GoldilocksExt5.toModel ρ) ∨
          P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) ∨
          P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β))
      (e₁ + e₂ + e₃ + 1024 / (2 : ℝ) ^ 384) := by
  refine (fractionLE_xofScanFiveExt5_hitOrNone hP₁ hP₂ hP₃).mono_left fun ws h => ?_
  cases h3 : xofScanThreeExt5 ws 0 with
  | none =>
    have h5 : xofScanFiveExt5 ws 0 = none := by
      unfold xofScanFiveExt5
      unfold xofScanThreeExt5 at h3
      cases ha : xofScanExt5 ws 0 with
      | none => rfl
      | some a =>
        simp only [ha, opt_bind_some] at h3 ⊢
        cases hb : xofScanExt5 ws a.1 with
        | none => rfl
        | some b =>
          simp only [hb, opt_bind_some] at h3 ⊢
          cases hc : xofScanExt5 ws b.1 with
          | none => rfl
          | some c => simp [hc] at h3
    simp [h5]
  | some t3 =>
    rcases t3 with ⟨p3, ρ, γ, β⟩
    simp only [h3] at h
    cases h5 : xofScanFiveExt5 ws 0 with
    | none => simp
    | some t5 =>
      rcases t5 with ⟨p5, ρ', γ', β', o0, o1⟩
      unfold xofScanThreeExt5 at h3
      unfold xofScanFiveExt5 at h5
      rcases Option.bind_eq_some_iff.mp h3 with ⟨⟨q1, ρ1⟩, ha, h3⟩
      rcases Option.bind_eq_some_iff.mp h3 with ⟨⟨q2, γ1⟩, hb, h3⟩
      rcases Option.bind_eq_some_iff.mp h3 with ⟨⟨q3, β1⟩, hc, h3⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      rw [ha] at h5; simp only [opt_bind_some] at h5
      rw [hb] at h5; simp only [opt_bind_some] at h5
      rw [hc] at h5; simp only [opt_bind_some] at h5
      rcases Option.bind_eq_some_iff.mp h5 with ⟨⟨q4, o0'⟩, _, h5⟩
      rcases Option.bind_eq_some_iff.mp h5 with ⟨⟨q5, o1'⟩, _, h5⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h5
      exact h

/-- One block of 9 consecutive non-canonical `UInt64`s has fraction `≤ 1 / 2 ^ 288`. -/
theorem fractionLE_block9_nonCanon (start : ℕ) (hstart : start + 9 ≤ 192) :
    FractionLE (fun ws : Fin 192 → UInt64 =>
        ∀ j : Fin 9, ¬ (ws ⟨start + j.val, by omega⟩).toNat < Goldilocks.order)
      (1 / (2 : ℝ) ^ 288) := by
  let badU : Finset UInt64 := Finset.univ.filter fun w : UInt64 => ¬ w.toNat < Goldilocks.order
  let inBlk (i : Fin 192) : Prop := start ≤ i.val ∧ i.val < start + 9
  have hcardIn : (Finset.univ.filter inBlk).card = 9 := by
    have heq : Finset.univ.filter inBlk =
        Finset.univ.image (fun j : Fin 9 => (⟨start + j.val, by omega⟩ : Fin 192)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, inBlk]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨i.val - start, by omega⟩, Fin.ext (by dsimp; omega)⟩,
             fun ⟨j, hj⟩ => by rw [← hj]; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
  have hcardOut : (Finset.univ.filter fun i : Fin 192 => ¬ inBlk i).card = 192 - 9 := by
    have hsum := (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 192))) (p := inBlk)).trans Finset.card_univ
    rw [hcardIn, Fintype.card_fin] at hsum; omega
  let S : Finset (Fin 192 → UInt64) :=
    Fintype.piFinset fun i : Fin 192 => if inBlk i then badU else Finset.univ
  have hScard : (S.card : ℝ) ≤ (1 / (2 : ℝ) ^ 288) * (Fintype.card (Fin 192 → UInt64) : ℝ) := by
    rw [Fintype.card_piFinset, card_fin192_u64, Nat.cast_pow]
    have hprod : (∏ i : Fin 192, (if inBlk i then badU else Finset.univ).card : ℕ) =
        badU.card ^ 9 * (Fintype.card UInt64) ^ (192 - 9) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ inBlk]
      have hp1 : ∏ i ∈ Finset.univ.filter inBlk,
          (if inBlk i then badU else Finset.univ).card = badU.card ^ 9 := by
        calc _ = ∏ _i ∈ Finset.univ.filter inBlk, badU.card :=
              Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
          _ = badU.card ^ 9 := by rw [Finset.prod_const, hcardIn]
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ inBlk i),
          (if inBlk i then badU else Finset.univ).card = (Fintype.card UInt64) ^ (192 - 9) := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i => ¬ inBlk i), (Finset.univ : Finset UInt64).card :=
              Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_filter.mp hi).2]
          _ = (Fintype.card UInt64) ^ (192 - 9) := by rw [Finset.prod_const, hcardOut, Finset.card_univ]
      rw [hp1, hp2]
    rw [hprod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have h9 : (badU.card : ℝ) ^ 9 ≤ ((1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ)) ^ 9 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) card_nonCanonicalU64_le 9
    have h288 : ((1 / (2 : ℝ) ^ 32) ^ 9) = 1 / (2 : ℝ) ^ 288 := by
      rw [div_pow, one_pow, ← pow_mul, show 32 * 9 = 288 by decide]
    calc (badU.card : ℝ) ^ 9 * (Fintype.card UInt64 : ℝ) ^ (192 - 9)
        ≤ ((1 / (2 : ℝ) ^ 32) * (Fintype.card UInt64 : ℝ)) ^ 9 *
            (Fintype.card UInt64 : ℝ) ^ (192 - 9) :=
          mul_le_mul_of_nonneg_right h9 (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / (2 : ℝ) ^ 32) ^ 9 *
            ((Fintype.card UInt64 : ℝ) ^ 9 * (Fintype.card UInt64 : ℝ) ^ (192 - 9)) := by
          rw [mul_pow, mul_assoc]
      _ = (1 / (2 : ℝ) ^ 288) * (Fintype.card UInt64 : ℝ) ^ 192 := by
          rw [h288, ← pow_add, show 9 + (192 - 9) = 192 by decide]
  refine ⟨S, hScard, fun ws hws => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  by_cases hi : inBlk i
  · rw [ite_eq_left hi]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : i = ⟨start + (i.val - start), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq]; exact hws ⟨i.val - start, by omega⟩
  · rw [ite_eq_right hi]; exact Finset.mem_univ _

/-- Exhaustion bound for 4 sequential `GoldilocksExt5` draws (`≤ 20 / 2 ^ 288`). -/
theorem fractionLE_xofScanFourExt5_none :
    FractionLE (fun ws : Fin 192 → UInt64 => xofScanFourExt5 ws 0 = none)
      (20 / (2 : ℝ) ^ 288) := by
  have hunion : FractionLE (fun ws : Fin 192 → UInt64 =>
        ∃ b : Fin 20, ∀ j : Fin 9,
          ¬ (ws ⟨9 * b.val + j.val, by omega⟩).toNat < Goldilocks.order)
      (20 / (2 : ℝ) ^ 288) := by
    have h := fractionLE_fin_exists (m := 20)
      (p := fun (b : Fin 20) (ws : Fin 192 → UInt64) => ∀ j : Fin 9,
        ¬ (ws ⟨9 * b.val + j.val, by omega⟩).toNat < Goldilocks.order)
      (e := (1 / (2 : ℝ) ^ 288))
      (fun b => fractionLE_block9_nonCanon (9 * b.val) (by omega))
    refine h.mono_right (by rw [mul_one_div, Nat.cast_ofNat])
  refine hunion.mono_left fun ws hnone => ?_
  by_contra hAllBlocks
  push Not at hAllBlocks
  have getB : ∀ (k : Fin 20) (p : ℕ), p ≤ 9 * k.val →
      ∃ np x, xofScanBase ws p sampleFuel = some (np, x) ∧ np ≤ 9 * (k.val + 1) := fun k p hp => by
    let b : Fin 20 := ⟨(p + 8) / 9, by omega⟩
    obtain ⟨j, hj⟩ := hAllBlocks b
    have hlt : p + (9 * b.val + j.val - p) < 192 := by simp only [b]; omega
    have hcan : (ws ⟨p + (9 * b.val + j.val - p), hlt⟩).toNat < Goldilocks.order := by
      have heq : (⟨p + (9 * b.val + j.val - p), hlt⟩ : Fin 192) =
          ⟨9 * b.val + j.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [heq]; exact hj
    obtain ⟨np, x, hs, _, hle⟩ := xofScanBase_of_exists_canon ws sampleFuel p
      (9 * b.val + j.val - p) (by unfold sampleFuel; simp only [b]; omega) hlt hcan
    exact ⟨np, x, hs, by simp only [b] at hle; omega⟩
  have get5 : ∀ (q : Fin 4) (p : ℕ), p ≤ 45 * q.val →
      ∃ np x, xofScanExt5 ws p = some (np, x) ∧ np ≤ 45 * (q.val + 1) := fun q p hp => by
    obtain ⟨p1, c0, h0, hp1⟩ := getB ⟨5 * q.val, by omega⟩ p (by dsimp; omega)
    obtain ⟨p2, c1, h1, hp2⟩ := getB ⟨5 * q.val + 1, by omega⟩ p1 (by dsimp at hp1 ⊢; omega)
    obtain ⟨p3, c2, h2, hp3⟩ := getB ⟨5 * q.val + 2, by omega⟩ p2 (by dsimp at hp2 ⊢; omega)
    obtain ⟨p4, c3, h3, hp4⟩ := getB ⟨5 * q.val + 3, by omega⟩ p3 (by dsimp at hp3 ⊢; omega)
    obtain ⟨p5, c4, h4, hp5⟩ := getB ⟨5 * q.val + 4, by omega⟩ p4 (by dsimp at hp4 ⊢; omega)
    exact ⟨p5, ⟨c0, c1, c2, c3, c4⟩, xofScanExt5_of_steps h0 h1 h2 h3 h4, by dsimp at hp5; omega⟩
  obtain ⟨p1, a, ha, hp1⟩ := get5 0 0 (by omega)
  obtain ⟨p2, b, hb, hp2⟩ := get5 1 p1 (by simpa using hp1)
  obtain ⟨p3, c, hc, hp3⟩ := get5 2 p2 (by simpa using hp2)
  obtain ⟨p4, d, hd, _⟩ := get5 3 p3 (by simpa using hp3)
  have hsome : xofScanFourExt5 ws 0 = some (p4, a, b, c, d) := by
    unfold xofScanFourExt5
    rw [ha]; simp only [opt_bind_some]
    rw [hb]; simp only [opt_bind_some]
    rw [hc]; simp only [opt_bind_some]
    rw [hd]; rfl
  rw [hsome] at hnone; cases hnone

theorem fractionLE_xofScanThreeExt5_none :
    FractionLE (fun ws : Fin 192 → UInt64 => xofScanThreeExt5 ws 0 = none)
      (20 / (2 : ℝ) ^ 288) :=
  fractionLE_xofScanFourExt5_none.mono_left fun ws h3 => by
    unfold xofScanFourExt5
    unfold xofScanThreeExt5 at h3
    cases h1 : xofScanExt5 ws 0 with
    | none => rfl
    | some r1 =>
      simp only [h1, opt_bind_some] at h3 ⊢
      cases h2 : xofScanExt5 ws r1.1 with
      | none => rfl
      | some r2 =>
        simp only [h2, opt_bind_some] at h3 ⊢
        cases h3' : xofScanExt5 ws r2.1 with
        | none => rfl
        | some r3 => simp [h3'] at h3

theorem fractionLE_whirQromY_abs_threeExt5_none :
    FractionLE (fun y : WhirQromY =>
        xofScanThreeExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = none)
      (20 / (2 : ℝ) ^ 288) :=
  fractionLE_equiv whirQromYPowEquiv (fractionLE_proj_snd fractionLE_xofScanThreeExt5_none)

theorem fractionLE_whirQromY_abs_fourExt5_none :
    FractionLE (fun y : WhirQromY =>
        xofScanFourExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = none)
      (20 / (2 : ℝ) ^ 288) :=
  fractionLE_equiv whirQromYPowEquiv (fractionLE_proj_snd fractionLE_xofScanFourExt5_none)

/-- Deterministic challenge extraction: if `chFlushWith H c` aligns with `ws` at `pos`,
`xofScanExt5 ws pos = some (nextPos, x')`, and `sampleChallengeExt5With H c = some (c', x)`,
then `x = x'` AND `c'` aligns with `ws` at `nextPos`! -/
theorem sampleChallengeExt5With_eq_of_aligned_some {H : WhirHashOracle} {ws : Fin 192 → UInt64}
    {c c' : V7Challenger} {pos nextPos : ℕ} {x x' : GoldilocksExt5}
    (hal : XofStreamAligned H ws (chFlushWith H c) pos)
    (hscan : xofScanExt5 ws pos = some (nextPos, x'))
    (hsamp : sampleChallengeExt5With H c = some (c', x)) :
    x = x' ∧ XofStreamAligned H ws c' nextPos := by
  rw [sampleChallengeExt5With_eq_flush] at hsamp
  obtain ⟨c1, hc1, hal1⟩ := sampleChallengeExt5With_of_aligned hal hscan
  have heq := Option.some.inj (hsamp.symm.trans hc1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨rfl, hal1⟩

/-- Deterministic query extraction when `chFlushWith H c` aligns with `ws` at `0` (`0 < count ≤ 192`). -/
theorem sampleQueryIndicesWith_eq_of_aligned_flush {H : WhirHashOracle} {ws : Fin 192 → UInt64}
    {c ch' : V7Challenger} {logLeaves count : ℕ} {queries : Array ℕ}
    (hal : XofStreamAligned H ws (chFlushWith H c) 0) (hpos : 0 < count) (hcnt : count ≤ 192)
    (h : sampleQueryIndicesWith H c logLeaves count = some (ch', queries)) :
    XofStreamAligned H ws ch' count ∧
    ∃ hsz : queries.size = count,
      ∀ j : Fin count,
        queries[j.val]'(by omega) =
          (ws ⟨j.val, by omega⟩ &&&
            (if logLeaves == 0 then (0 : UInt64) else ((1 : UInt64) <<< logLeaves.toUInt64) - 1)).toNat := by
  rw [sampleQueryIndicesWith_eq_flush H c logLeaves count hpos] at h
  exact sampleQueryIndicesWith_of_aligned hal hcnt h

/-- `R`-round variant of `xofStreamAligned_abs_zero` for `whirOracleOfDbFor R D`. -/
theorem xofStreamAligned_abs_zero_for {R : ℕ} {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg c.round stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hemp : c.pending.size = 0) (hsq : c.squeezeDomain = .whirSqueeze)
    (hrAbs : isWhirAbsSqzRoundFor R c.round = true)
    (hctr0 : c.squeezeCtr = 0) (hout8 : c.outPos = 8) (hwsz : c.outWords.size ≤ 8)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg c.round stPrev pend) hsz)) =
      some yAbs)
    (hAbs0 : yAbs 0 = c.state) :
    XofStreamAligned (whirOracleOfDbFor R D) (xofWords fun i : Fin 24 => yAbs i.succ) c 0 := by
  have hap := absorbParentYOfDb_eq_of_noCol hNoCol hAbs hAbs0
  refine ⟨hemp, hsq, by omega, ?_, Or.inl ⟨hout8, hwsz, by simp [hctr0]⟩⟩
  intro ctr hctr
  have htoNat : ctr.toUInt64.toNat = ctr := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hq : (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr.toUInt64) =
      yAbs ⟨ctr + 1, by omega⟩ := by
    simpa [htoNat] using whirOracleOfDbFor_hashBytes_sqz_abs hrAbs
      (by omega : ctr.toUInt64.toNat < 24) hap
  rw [hq, digest64Words_eq_ofFn]
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.getElem_ofFn, xofWords]
    have hi : i < 8 := by simpa using hi₁
    have hdiv : (ctr * 8 + i) / 8 = ctr := by omega
    have hmod : (ctr * 8 + i) % 8 = i := by omega
    simp [hdiv, hmod]

/-- `R`-round variant of `xofStreamAligned_pow_zero` for `whirOracleOfDbFor R D`. -/
theorem xofStreamAligned_pow_zero_for {R : ℕ} {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {stPrev dPow : Digest64} {nonce : UInt64} {yAbs yPow : WhirQromY}
    (hemp : c.pending.size = 0) (hsq : c.squeezeDomain = .whirSqueeze)
    (hrPow : isWhirPowRoundFor R c.round = true) (hctr0 : c.squeezeCtr = 0) (hout8 : c.outPos = 8)
    (hwsz : c.outWords.size ≤ 8)
    (hAbs : D (absorb1Key c.round stPrev dPow) = some yAbs) (hAbs0 : yAbs 0 = c.state)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    XofStreamAligned (whirOracleOfDbFor R D) (xofWords fun i : Fin 24 => yPow i.succ) c 0 := by
  have hpp := powParentOfDb_eq_of_noCol hNoCol hAbs hAbs0 hPow hPow0
  refine ⟨hemp, hsq, by omega, ?_, Or.inl ⟨hout8, hwsz, by simp [hctr0]⟩⟩
  intro ctr hctr
  have htoNat : ctr.toUInt64.toNat = ctr := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hq : (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr.toUInt64) =
      yPow ⟨ctr + 1, by omega⟩ := by
    simpa [htoNat] using whirOracleOfDbFor_hashBytes_sqz_pow hrPow
      (by omega : ctr.toUInt64.toNat < 24) hpp
  rw [hq, digest64Words_eq_ofFn]
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.getElem_ofFn, xofWords]
    have hi : i < 8 := by simpa using hi₁
    have hdiv : (ctr * 8 + i) / 8 = ctr := by omega
    have hmod : (ctr * 8 + i) % 8 = i := by omega
    simp [hdiv, hmod]

end Cryptix.CertiWHIR.Qrom
