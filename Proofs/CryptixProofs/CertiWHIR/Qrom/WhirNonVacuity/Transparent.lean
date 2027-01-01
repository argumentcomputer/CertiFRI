import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.Common

/-!
# Transparent `nvDb` Non-Vacuity Witness (`whirForgeTransparent_nonvacuous`)

Constructs the concrete 35-entry collision-free QROM database `nvDb`
(`¬ DbHasCollision whirObs nvDb`), `(nvEvalPoint, nvTargets)`, and `19,940`-byte proof
`nvProof` at locked `v7JParams .transparent`, proves executable acceptance
(`verifyTransparentMultiWith nvH nvP nvEvalPoint nvTargets nvProof = true`), proves no valid
committed transparent opening exists in `nvDb`, and closes `whirForgeTransparent_nonvacuous`
with strict axiom fence `⊆ [propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Concrete Tags, 35-Entry Database `nvDb`, and Proof `nvProof` -/

def nvTargets : Array GoldilocksExt5 :=
  #[GoldilocksExt5.one, GoldilocksExt5.zero.sub GoldilocksExt5.one] ++
    Array.replicate 18 GoldilocksExt5.zero

/-- Injective tag digest with `w0 = 0` (satisfies `checkPowDigest qpow = true` for all `qpow < 64`). -/
def nvTag (n : UInt64) : Digest64 := ⟨0, n, 0, 0, 0, 0, 0, 0⟩

theorem nvTag_inj {a b : UInt64} (h : nvTag a = nvTag b) : a = b :=
  congrArg Digest64.w1 h

theorem nvTag_ne_zero {n : UInt64} (hn : n ≠ 0) : nvTag n ≠ V7Challenger.zeroDigest := fun h =>
  hn (congrArg Digest64.w1 h)

theorem checkPowDigest_nvTag (n : UInt64) : checkPowDigest 28 (nvTag n) = true := by
  unfold checkPowDigest nvTag; dsimp only; decide

def nvRoot0 : Digest64 := nvTag 45

def nvY (tag : UInt64) : WhirQromY :=
  fun i => if i = 0 then nvTag tag else V7Challenger.zeroDigest

/-- Round-1 answer in `nvDb`: `y 0 = nvTag 3`, `y 1 = ⟨1, 0, ..., 0⟩` (yielding `batchGamma = 1`,
`baseOods = #[(0, 0), (0, 0)]`), and `y 2..24 = zeroDigest`. -/
def nvY1 : WhirQromY :=
  fun i =>
    if i = 0 then nvTag 3
    else if i = 1 then ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    else V7Challenger.zeroDigest

def nvSeedPreimage : ByteArray :=
  let bs := nvP.encodeSeedHeader
  let bs := nvEvalPoint.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  nvTargets.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs

theorem nvSeedPreimage_size_le : nvSeedPreimage.size ≤ whirMaxHashBytes := by
  unfold nvSeedPreimage
  rw [foldl_pushBytes_size, foldl_pushBytes_size]
  have hhd : nvP.encodeSeedHeader.size = 116 := by decide
  have he : nvEvalPoint.size = 20 := by simp [nvEvalPoint]
  have ht : nvTargets.size = 20 := by simp [nvTargets]
  rw [hhd, he, ht]; unfold whirMaxHashBytes; omega

def nvSeedBytes : ByteArray := pushDigest64 ByteArray.empty (nvTag 1)

theorem nvAbs0_size_le :
    (absorbMsg 0 V7Challenger.zeroDigest nvSeedBytes).size ≤ whirMaxHashBytes := by
  rw [absorbMsg_size, nvSeedBytes, pushDigest64_size]
  have h0 : ByteArray.empty.size = 0 := rfl
  rw [h0]; unfold whirMaxHashBytes; omega

def nvLeaf0BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray nvLeaf0Bytes nvLeaf0Bytes_size_le

def nvSeedPreBB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray nvSeedPreimage nvSeedPreimage_size_le

def nvExt5ZeroBB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero)
    (ext5Bytes_size_le GoldilocksExt5.zero)

def nvScZeroBB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)
    (scRoundBytes_size_le GoldilocksExt5.zero GoldilocksExt5.zero)

def nvPow0BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (powMsg 0 (nvTag 11)) (powMsg_size_le 0 (nvTag 11))

def nvAbs0BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 0 V7Challenger.zeroDigest nvSeedBytes) nvAbs0_size_le

def nvAbs1BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 1 (nvTag 2) (digest64Bytes nvRoot0))
    (absorbMsg_digest64_size_le 1 (nvTag 2) nvRoot0)

def nvAbs2BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 2 (nvTag 3) (digest64PairBytes (nvTag 4) (nvTag 4)))
    (absorbMsg_digest64Pair_size_le 2 (nvTag 3) (nvTag 4) (nvTag 4))

def nvAbs3BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 3 (nvTag 5) (digest64Bytes (nvTag 6)))
    (absorbMsg_digest64_size_le 3 (nvTag 5) (nvTag 6))

def nvAbs4BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 4 (nvTag 7) (digest64Bytes (nvTag 6)))
    (absorbMsg_digest64_size_le 4 (nvTag 7) (nvTag 6))

def nvAbs5BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 5 (nvTag 8) (digest64Bytes (nvTag 6)))
    (absorbMsg_digest64_size_le 5 (nvTag 8) (nvTag 6))

def nvAbs6BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 6 (nvTag 9) (digest64Bytes V7Challenger.zeroDigest))
    (absorbMsg_digest64_size_le 6 (nvTag 9) V7Challenger.zeroDigest)

def nvAbs7BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 7 (nvTag 10) (digest64PairBytes (nvTag 4) (nvTag 4)))
    (absorbMsg_digest64Pair_size_le 7 (nvTag 10) (nvTag 4) (nvTag 4))

def nvAbs8BB : BoundedBytes whirMaxHashBytes :=
  BoundedBytes.ofByteArray (absorbMsg 8 (nvTag 11) (digest64Bytes (nvTag 12)))
    (absorbMsg_digest64_size_le 8 (nvTag 11) (nvTag 12))

/-- Explicit 35-entry collision-free QROM database `nvDb` for `v7JParams .transparent`. -/
def nvDb : WhirQromX → Option WhirQromY
  | .compress dom l r =>
    if dom == .whirNode && r == V7Challenger.zeroDigest &&
        l.w0 == 0 && l.w2 == 0 && l.w3 == 0 && l.w4 == 0 && l.w5 == 0 && l.w6 == 0 && l.w7 == 0 &&
        23 ≤ l.w1.toNat && l.w1.toNat ≤ 44 then
      some (nvY (l.w1 + 1))
    else none
  | .hash dom bb =>
    match dom with
    | .whirLeaf => if bb = nvLeaf0BB then some (nvY 23) else none
    | .whirTranscriptInit => if bb = nvSeedPreBB then some (nvY 1) else none
    | .whirOod => if bb = nvExt5ZeroBB then some (nvY 4) else none
    | .whirSumcheck => if bb = nvScZeroBB then some (nvY 6) else none
    | .whirPow => if bb = nvPow0BB then some (nvY 12) else none
    | .whirAbsorb =>
      if bb = nvAbs0BB then some (nvY 2)
      else if bb = nvAbs1BB then some nvY1
      else if bb = nvAbs2BB then some (nvY 5)
      else if bb = nvAbs3BB then some (nvY 7)
      else if bb = nvAbs4BB then some (nvY 8)
      else if bb = nvAbs5BB then some (nvY 9)
      else if bb = nvAbs6BB then some (nvY 10)
      else if bb = nvAbs7BB then some (nvY 11)
      else if bb = nvAbs8BB then some (nvY 13)
      else none
    | _ => none

noncomputable def nvH : WhirHashOracle := whirOracleOfDb nvDb

private theorem nvH_eq : nvH = whirOracleOfDb nvDb := rfl

/-- Concrete 19,940-byte proof:
* `[0..4)`: transparent header `[0xF9, 0x04, 0x00, 0x06]`
* `[4..68)`: `nvRoot0` (`64 B`)
* `[68..13668)`: `13,600` zero bytes (all front transcript reads `68..12452` + Round-3 siblings `12452..13668`)
* `[13668..13988)`: `nvLeaf3Bytes` (`320 B` = 8 copies of `nvFinVal`)
* `[13988..19940)`: `5,952` zero bytes (Rounds 2, 1, 0 back-cursor openings) -/
def nvProof : ByteArray :=
  (((transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0) ++
    nvZeroBytes (13668 - 68)) ++ nvLeaf3Bytes) ++ nvZeroBytes (19940 - 13988)

theorem nvProof_size : nvProof.size = 19940 := by
  unfold nvProof
  rw [byteArray_size_append_eq, byteArray_size_append_eq, byteArray_size_append_eq,
    byteArray_size_append_eq, pushDigest64_size, nvZeroBytes_size, nvLeaf3Bytes_size, nvZeroBytes_size]
  have h1 : transparentHeaderPrefix.size = 4 := rfl
  have h2 : ByteArray.empty.size = 0 := rfl
  rw [h1, h2]

/-! ## 2. Collision-Freedom of `nvDb` & Exact Oracle Lookup Lemmas -/

private theorem nvAbs_ne {r1 r2 : UInt64} {s1 s2 : Digest64} {p1 p2 : ByteArray}
    {h1 : (absorbMsg r1 s1 p1).size ≤ whirMaxHashBytes}
    {h2 : (absorbMsg r2 s2 p2).size ≤ whirMaxHashBytes}
    (hr : r1 ≠ r2) :
    BoundedBytes.ofByteArray (absorbMsg r1 s1 p1) h1 ≠
      BoundedBytes.ofByteArray (absorbMsg r2 s2 p2) h2 := fun heq => by
  have hbs := BoundedBytes.ofByteArray_injective h1 h2 heq
  exact hr (congrArg Prod.fst (@absorbMsg_injective (r1, s1, p1) (r2, s2, p2) hbs))

private theorem nvDb_y0_spec {x : WhirQromX} {y : WhirQromY} (h : nvDb x = some y) :
    ∃ k : UInt64, y 0 = nvTag k ∧ 1 ≤ k.toNat ∧ k.toNat ≤ 45 ∧
      (k = 1 → x = .hash .whirTranscriptInit nvSeedPreBB) ∧
      (k = 2 → x = .hash .whirAbsorb nvAbs0BB) ∧
      (k = 3 → x = .hash .whirAbsorb nvAbs1BB) ∧
      (k = 4 → x = .hash .whirOod nvExt5ZeroBB) ∧
      (k = 5 → x = .hash .whirAbsorb nvAbs2BB) ∧
      (k = 6 → x = .hash .whirSumcheck nvScZeroBB) ∧
      (k = 7 → x = .hash .whirAbsorb nvAbs3BB) ∧
      (k = 8 → x = .hash .whirAbsorb nvAbs4BB) ∧
      (k = 9 → x = .hash .whirAbsorb nvAbs5BB) ∧
      (k = 10 → x = .hash .whirAbsorb nvAbs6BB) ∧
      (k = 11 → x = .hash .whirAbsorb nvAbs7BB) ∧
      (k = 12 → x = .hash .whirPow nvPow0BB) ∧
      (k = 13 → x = .hash .whirAbsorb nvAbs8BB) ∧
      (k = 23 → x = .hash .whirLeaf nvLeaf0BB) ∧
      (24 ≤ k.toNat → x = .compress .whirNode (nvTag (k - 1)) V7Challenger.zeroDigest) ∧
      (k.toNat ≤ 13 ∨ k.toNat = 23 ∨ 24 ≤ k.toNat) := by
  cases x with
  | compress dom l r =>
    dsimp only [nvDb] at h
    split_ifs at h with hc
    injection h with hy; subst hy
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdom, hr⟩, hw0⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩, hlo⟩, hhi⟩ := hc
    have hlEq : l = nvTag l.w1 := by
      cases l; dsimp only at hw0 hw2 hw3 hw4 hw5 hw6 hw7; subst hw0 hw2 hw3 hw4 hw5 hw6 hw7; rfl
    have hkNat : (l.w1 + 1).toNat = l.w1.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega
    have hkSub : (l.w1 + 1) - 1 = l.w1 := by
      apply uint64_eq_of_toNat_eq
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [uint64_toNat_sub_of_le (by show (1 : UInt64).toNat ≤ (l.w1 + 1).toNat; omega), hkNat, h1]
      omega
    refine ⟨l.w1 + 1, rfl, by omega, by omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 1 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 2 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 3 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 4 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 5 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 6 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 7 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 8 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 9 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 10 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 11 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 12 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 13 at this; omega,
      fun hk => by exfalso; have := congrArg UInt64.toNat hk; change (l.w1 + 1).toNat = 23 at this; omega,
      fun _ => by subst hdom hr; rw [hkSub, ← hlEq], Or.inr (Or.inr (by omega))⟩
  | hash dom bb =>
    cases dom with
    | whirLeaf =>
      dsimp only [nvDb] at h
      split_ifs at h with hb; subst hb; injection h with hy; subst hy
      refine ⟨23, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun _ => rfl, fun hge => absurd hge (by decide), Or.inr (Or.inl rfl)⟩
      all_goals intro hk; cases hk
    | whirTranscriptInit =>
      dsimp only [nvDb] at h
      split_ifs at h with hb; subst hb; injection h with hy; subst hy
      refine ⟨1, rfl, by decide, by decide, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
      all_goals intro hk; cases hk
    | whirOod =>
      dsimp only [nvDb] at h
      split_ifs at h with hb; subst hb; injection h with hy; subst hy
      refine ⟨4, rfl, by decide, by decide, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
      all_goals intro hk; cases hk
    | whirSumcheck =>
      dsimp only [nvDb] at h
      split_ifs at h with hb; subst hb; injection h with hy; subst hy
      refine ⟨6, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
      all_goals intro hk; cases hk
    | whirPow =>
      dsimp only [nvDb] at h
      split_ifs at h with hb; subst hb; injection h with hy; subst hy
      refine ⟨12, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun _ => rfl, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
      all_goals intro hk; cases hk
    | whirAbsorb =>
      dsimp only [nvDb] at h
      split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 h8
      · subst h0; injection h with hy; subst hy
        refine ⟨2, rfl, by decide, by decide, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h1; injection h with hy; subst hy
        refine ⟨3, rfl, by decide, by decide, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h2; injection h with hy; subst hy
        refine ⟨5, rfl, by decide, by decide, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h3; injection h with hy; subst hy
        refine ⟨7, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h4; injection h with hy; subst hy
        refine ⟨8, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h5; injection h with hy; subst hy
        refine ⟨9, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h6; injection h with hy; subst hy
        refine ⟨10, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl,
          ?_, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h7; injection h with hy; subst hy
        refine ⟨11, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun _ => rfl, ?_, ?_, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
      · subst h8; injection h with hy; subst hy
        refine ⟨13, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun _ => rfl, ?_, fun hge => absurd hge (by decide), Or.inl (by decide)⟩
        all_goals intro hk; cases hk
    | _ => cases h

/-- **`nvDb` is strictly collision-free under `whirObs`!** -/
theorem nvDb_noCollision : ¬ DbHasCollision whirObs nvDb := by
  rintro ⟨x1, x2, hne, y1, y2, z, h1, h2, ho1, ho2⟩
  have hyEq : y1 0 = y2 0 := Option.some.inj (ho1.trans ho2.symm)
  obtain ⟨k1, hk1, hlo1, hhi1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a23, age1, hdom1⟩ :=
    nvDb_y0_spec h1
  obtain ⟨k2, hk2, _, _, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b23, bge2, _⟩ :=
    nvDb_y0_spec h2
  have hkEq : k1 = k2 := nvTag_inj (hk1.symm.trans (hyEq.trans hk2))
  subst hkEq
  apply hne
  rcases hdom1 with hle13 | h23 | hge24
  · interval_cases hk : k1.toNat
    · have h : k1 = 1 := uint64_eq_of_toNat_eq hk; exact (a1 h).trans (b1 h).symm
    · have h : k1 = 2 := uint64_eq_of_toNat_eq hk; exact (a2 h).trans (b2 h).symm
    · have h : k1 = 3 := uint64_eq_of_toNat_eq hk; exact (a3 h).trans (b3 h).symm
    · have h : k1 = 4 := uint64_eq_of_toNat_eq hk; exact (a4 h).trans (b4 h).symm
    · have h : k1 = 5 := uint64_eq_of_toNat_eq hk; exact (a5 h).trans (b5 h).symm
    · have h : k1 = 6 := uint64_eq_of_toNat_eq hk; exact (a6 h).trans (b6 h).symm
    · have h : k1 = 7 := uint64_eq_of_toNat_eq hk; exact (a7 h).trans (b7 h).symm
    · have h : k1 = 8 := uint64_eq_of_toNat_eq hk; exact (a8 h).trans (b8 h).symm
    · have h : k1 = 9 := uint64_eq_of_toNat_eq hk; exact (a9 h).trans (b9 h).symm
    · have h : k1 = 10 := uint64_eq_of_toNat_eq hk; exact (a10 h).trans (b10 h).symm
    · have h : k1 = 11 := uint64_eq_of_toNat_eq hk; exact (a11 h).trans (b11 h).symm
    · have h : k1 = 12 := uint64_eq_of_toNat_eq hk; exact (a12 h).trans (b12 h).symm
    · have h : k1 = 13 := uint64_eq_of_toNat_eq hk; exact (a13 h).trans (b13 h).symm
  · have hk23 : k1 = 23 := uint64_eq_of_toNat_eq h23
    subst hk23; exact (a23 rfl).trans (b23 rfl).symm
  · exact (age1 hge24).trans (bge2 hge24).symm

theorem nvDb_zeroDigest_preimage : dbPreimage nvDb V7Challenger.zeroDigest = none := by
  cases hp : dbPreimage nvDb V7Challenger.zeroDigest with
  | none => rfl
  | some x =>
    obtain ⟨y, hy, hy0⟩ := dbPreimage_eq_some_iff hp
    obtain ⟨k, hk, hlo, _⟩ := nvDb_y0_spec hy
    have h0 : k = 0 := congrArg Digest64.w1 (hk.symm.trans hy0)
    subst h0; simp at hlo

theorem nvDb_seed : nvDb (.hash .whirTranscriptInit nvSeedPreBB) = some (nvY 1) := by
  simp [nvDb]

theorem nvDb_abs0 : nvDb (.hash .whirAbsorb nvAbs0BB) = some (nvY 2) := by
  simp [nvDb]

theorem nvDb_abs1 : nvDb (.hash .whirAbsorb nvAbs1BB) = some nvY1 := by
  simp [nvDb, nvAbs1BB, nvAbs0BB, nvAbs_ne (by decide : (1 : UInt64) ≠ 0)]

theorem nvDb_ood0 : nvDb (.hash .whirOod nvExt5ZeroBB) = some (nvY 4) := by
  simp [nvDb]

theorem nvDb_abs2 : nvDb (.hash .whirAbsorb nvAbs2BB) = some (nvY 5) := by
  simp [nvDb, nvAbs2BB, nvAbs0BB, nvAbs1BB,
    nvAbs_ne (by decide : (2 : UInt64) ≠ 0), nvAbs_ne (by decide : (2 : UInt64) ≠ 1)]

theorem nvDb_sc0 : nvDb (.hash .whirSumcheck nvScZeroBB) = some (nvY 6) := by
  simp [nvDb]

theorem nvDb_abs3 : nvDb (.hash .whirAbsorb nvAbs3BB) = some (nvY 7) := by
  simp [nvDb, nvAbs3BB, nvAbs0BB, nvAbs1BB, nvAbs2BB,
    nvAbs_ne (by decide : (3 : UInt64) ≠ 0), nvAbs_ne (by decide : (3 : UInt64) ≠ 1),
    nvAbs_ne (by decide : (3 : UInt64) ≠ 2)]

theorem nvDb_abs4 : nvDb (.hash .whirAbsorb nvAbs4BB) = some (nvY 8) := by
  simp [nvDb, nvAbs4BB, nvAbs0BB, nvAbs1BB, nvAbs2BB, nvAbs3BB,
    nvAbs_ne (by decide : (4 : UInt64) ≠ 0), nvAbs_ne (by decide : (4 : UInt64) ≠ 1),
    nvAbs_ne (by decide : (4 : UInt64) ≠ 2), nvAbs_ne (by decide : (4 : UInt64) ≠ 3)]

theorem nvDb_abs5 : nvDb (.hash .whirAbsorb nvAbs5BB) = some (nvY 9) := by
  simp [nvDb, nvAbs5BB, nvAbs0BB, nvAbs1BB, nvAbs2BB, nvAbs3BB, nvAbs4BB,
    nvAbs_ne (by decide : (5 : UInt64) ≠ 0), nvAbs_ne (by decide : (5 : UInt64) ≠ 1),
    nvAbs_ne (by decide : (5 : UInt64) ≠ 2), nvAbs_ne (by decide : (5 : UInt64) ≠ 3),
    nvAbs_ne (by decide : (5 : UInt64) ≠ 4)]

theorem nvDb_abs6 : nvDb (.hash .whirAbsorb nvAbs6BB) = some (nvY 10) := by
  simp [nvDb, nvAbs6BB, nvAbs0BB, nvAbs1BB, nvAbs2BB, nvAbs3BB, nvAbs4BB, nvAbs5BB,
    nvAbs_ne (by decide : (6 : UInt64) ≠ 0), nvAbs_ne (by decide : (6 : UInt64) ≠ 1),
    nvAbs_ne (by decide : (6 : UInt64) ≠ 2), nvAbs_ne (by decide : (6 : UInt64) ≠ 3),
    nvAbs_ne (by decide : (6 : UInt64) ≠ 4), nvAbs_ne (by decide : (6 : UInt64) ≠ 5)]

theorem nvDb_abs7 : nvDb (.hash .whirAbsorb nvAbs7BB) = some (nvY 11) := by
  simp [nvDb, nvAbs7BB, nvAbs0BB, nvAbs1BB, nvAbs2BB, nvAbs3BB, nvAbs4BB, nvAbs5BB, nvAbs6BB,
    nvAbs_ne (by decide : (7 : UInt64) ≠ 0), nvAbs_ne (by decide : (7 : UInt64) ≠ 1),
    nvAbs_ne (by decide : (7 : UInt64) ≠ 2), nvAbs_ne (by decide : (7 : UInt64) ≠ 3),
    nvAbs_ne (by decide : (7 : UInt64) ≠ 4), nvAbs_ne (by decide : (7 : UInt64) ≠ 5),
    nvAbs_ne (by decide : (7 : UInt64) ≠ 6)]

theorem nvDb_pow0 : nvDb (.hash .whirPow nvPow0BB) = some (nvY 12) := by
  simp [nvDb]

theorem nvDb_abs8 : nvDb (.hash .whirAbsorb nvAbs8BB) = some (nvY 13) := by
  simp [nvDb, nvAbs8BB, nvAbs0BB, nvAbs1BB, nvAbs2BB, nvAbs3BB, nvAbs4BB, nvAbs5BB, nvAbs6BB,
    nvAbs7BB,
    nvAbs_ne (by decide : (8 : UInt64) ≠ 0), nvAbs_ne (by decide : (8 : UInt64) ≠ 1),
    nvAbs_ne (by decide : (8 : UInt64) ≠ 2), nvAbs_ne (by decide : (8 : UInt64) ≠ 3),
    nvAbs_ne (by decide : (8 : UInt64) ≠ 4), nvAbs_ne (by decide : (8 : UInt64) ≠ 5),
    nvAbs_ne (by decide : (8 : UInt64) ≠ 6), nvAbs_ne (by decide : (8 : UInt64) ≠ 7)]

theorem nvDb_leaf0 : nvDb (.hash .whirLeaf nvLeaf0BB) = some (nvY 23) := by
  simp [nvDb]

theorem nvDb_compress_tag {k : UInt64} (hlo : 23 ≤ k.toNat) (hhi : k.toNat ≤ 44) :
    nvDb (.compress .whirNode (nvTag k) V7Challenger.zeroDigest) = some (nvY (k + 1)) := by
  simp [nvDb, nvTag, hlo, hhi]

theorem nvDb_compress_zero :
    nvDb (.compress .whirNode V7Challenger.zeroDigest V7Challenger.zeroDigest) = none := by
  dsimp only [nvDb]; rfl

theorem nvDb_abs_ge9 {r : UInt64} (hr : 9 ≤ r.toNat) {st : Digest64} {pend : ByteArray}
    (hsz : (absorbMsg r st pend).size ≤ whirMaxHashBytes) :
    nvDb (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r st pend) hsz)) = none := by
  have hne : ∀ m : UInt64, m.toNat ≤ 8 → r ≠ m := fun m hm h => by subst h; omega
  simp [nvDb, nvAbs0BB, nvAbs1BB, nvAbs2BB, nvAbs3BB, nvAbs4BB, nvAbs5BB, nvAbs6BB, nvAbs7BB,
    nvAbs8BB,
    nvAbs_ne (hne 0 (by decide)), nvAbs_ne (hne 1 (by decide)), nvAbs_ne (hne 2 (by decide)),
    nvAbs_ne (hne 3 (by decide)), nvAbs_ne (hne 4 (by decide)), nvAbs_ne (hne 5 (by decide)),
    nvAbs_ne (hne 6 (by decide)), nvAbs_ne (hne 7 (by decide)), nvAbs_ne (hne 8 (by decide))]

theorem nvDb_pow_zero :
    nvDb (.hash .whirPow (BoundedBytes.ofByteArray (powMsg 0 V7Challenger.zeroDigest)
      (powMsg_size_le 0 V7Challenger.zeroDigest))) = none := by
  have hne : BoundedBytes.ofByteArray (powMsg 0 V7Challenger.zeroDigest)
      (powMsg_size_le 0 V7Challenger.zeroDigest) ≠ nvPow0BB := fun h => by
    have hbs := BoundedBytes.ofByteArray_injective _ _ h
    have hst := congrArg Prod.snd (@powMsg_injective (0, V7Challenger.zeroDigest) (0, nvTag 11) hbs)
    exact nvTag_ne_zero (by decide) hst.symm
  simp [nvDb, hne]

theorem nvDb_leaf_ne_size {bs : ByteArray} (hsz : bs.size ≤ whirMaxHashBytes)
    (hne : bs.size ≠ 1280) :
    nvDb (.hash .whirLeaf (BoundedBytes.ofByteArray bs hsz)) = none := by
  have hneBB : BoundedBytes.ofByteArray bs hsz ≠ nvLeaf0BB := fun h => by
    have hbs := BoundedBytes.ofByteArray_injective hsz nvLeaf0Bytes_size_le h
    exact hne (by rw [hbs, nvLeaf0Bytes, nvZeroBytes_size])
  simp [nvDb, hneBB]

theorem nvDb_sc_ne_size {bs : ByteArray} (hsz : bs.size ≤ whirMaxHashBytes)
    (hne : bs.size ≠ 80) :
    nvDb (.hash .whirSumcheck (BoundedBytes.ofByteArray bs hsz)) = none := by
  have hneBB : BoundedBytes.ofByteArray bs hsz ≠ nvScZeroBB := fun h => by
    have hbs := BoundedBytes.ofByteArray_injective hsz (scRoundBytes_size_le _ _) h
    exact hne (by rw [hbs, encodeSumcheckRound_size])
  simp [nvDb, hneBB]

private theorem nvDb_powParent_ge9 {r : UInt64} {st : Digest64} (hr : 9 ≤ r.toNat) :
    powParentOfDb nvDb r st = none := by
  classical
  unfold powParentOfDb
  rw [dite_eq_right]
  rintro ⟨⟨stPrev, dPow, nonce, yAbs, yPow⟩, hAbs, _⟩
  have hnone := nvDb_abs_ge9 hr (absorbMsg_digest64_size_le r stPrev dPow)
  change nvDb (absorb1Key r stPrev dPow) = some yAbs at hAbs
  unfold absorb1Key at hAbs
  rw [hnone] at hAbs; cases hAbs

private theorem nvDb_absorbParent_ge9 {r : UInt64} {st : Digest64} (hr : 9 ≤ r.toNat) :
    absorbParentYOfDb nvDb r st = none := by
  classical
  unfold absorbParentYOfDb
  rw [dite_eq_right]
  rintro ⟨⟨bb, yAbs⟩, hAbs, _, stPrev, pend, hdec⟩
  have hcheck : ∀ (r0 : UInt64) (s0 : Digest64) (p0 : ByteArray)
      (hsz0 : (absorbMsg r0 s0 p0).size ≤ whirMaxHashBytes),
      r0.toNat ≤ 8 → bb = BoundedBytes.ofByteArray (absorbMsg r0 s0 p0) hsz0 → False := by
    intro r0 s0 p0 hsz0 hr0 hbb
    change decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend) at hdec
    rw [hbb, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg] at hdec
    have hrEq : r0 = r := (Prod.mk.inj (Option.some.inj hdec)).1
    subst hrEq; omega
  dsimp only [nvDb] at hAbs
  by_cases h0 : bb = nvAbs0BB; · exact hcheck 0 _ _ _ (by decide) h0
  rw [ite_eq_right h0] at hAbs
  by_cases h1 : bb = nvAbs1BB; · exact hcheck 1 _ _ _ (by decide) h1
  rw [ite_eq_right h1] at hAbs
  by_cases h2 : bb = nvAbs2BB; · exact hcheck 2 _ _ _ (by decide) h2
  rw [ite_eq_right h2] at hAbs
  by_cases h3 : bb = nvAbs3BB; · exact hcheck 3 _ _ _ (by decide) h3
  rw [ite_eq_right h3] at hAbs
  by_cases h4 : bb = nvAbs4BB; · exact hcheck 4 _ _ _ (by decide) h4
  rw [ite_eq_right h4] at hAbs
  by_cases h5 : bb = nvAbs5BB; · exact hcheck 5 _ _ _ (by decide) h5
  rw [ite_eq_right h5] at hAbs
  by_cases h6 : bb = nvAbs6BB; · exact hcheck 6 _ _ _ (by decide) h6
  rw [ite_eq_right h6] at hAbs
  by_cases h7 : bb = nvAbs7BB; · exact hcheck 7 _ _ _ (by decide) h7
  rw [ite_eq_right h7] at hAbs
  by_cases h8 : bb = nvAbs8BB; · exact hcheck 8 _ _ _ (by decide) h8
  rw [ite_eq_right h8] at hAbs
  cases hAbs

private theorem whirOracleOfDb_sqz_ge9 {r ctr : UInt64} {st : Digest64} (hr : 9 ≤ r.toNat) :
    nvH.hashBytes .whirSqueeze (squeezeMsg r st ctr) = V7Challenger.zeroDigest := by
  unfold nvH whirOracleOfDb whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hnone : nvDb (squeezeBaseKey r st) = none := by simp [nvDb, squeezeBaseKey]
    split_ifs
    · rw [nvDb_powParent_ge9 hr, hnone]; rfl
    · rw [nvDb_absorbParent_ge9 hr, hnone]; rfl
    · rw [hnone]; rfl
  · rw [dite_eq_right hctr]; rfl

theorem nvH_hash_seed : nvH.hashBytes .whirTranscriptInit nvSeedPreimage = nvTag 1 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) nvSeedPreimage_size_le nvDb_seed

theorem nvH_hash_abs0 : nvH.hashBytes .whirAbsorb (absorbMsg 0 V7Challenger.zeroDigest nvSeedBytes) = nvTag 2 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) nvAbs0_size_le nvDb_abs0

theorem nvH_hash_abs1 : nvH.hashBytes .whirAbsorb (absorbMsg 1 (nvTag 2) (digest64Bytes nvRoot0)) = nvTag 3 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs1

theorem nvH_hash_ood0 : nvH.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) = nvTag 4 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) nvDb_ood0

theorem nvH_hash_abs2 : nvH.hashBytes .whirAbsorb (absorbMsg 2 (nvTag 3) (digest64PairBytes (nvTag 4) (nvTag 4))) = nvTag 5 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64Pair_size_le _ _ _ _) nvDb_abs2

theorem nvH_hash_sc0 : nvH.hashBytes .whirSumcheck (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero) = nvTag 6 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) nvDb_sc0

theorem nvH_hash_abs3 : nvH.hashBytes .whirAbsorb (absorbMsg 3 (nvTag 5) (digest64Bytes (nvTag 6))) = nvTag 7 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs3

theorem nvH_hash_abs4 : nvH.hashBytes .whirAbsorb (absorbMsg 4 (nvTag 7) (digest64Bytes (nvTag 6))) = nvTag 8 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs4

theorem nvH_hash_abs5 : nvH.hashBytes .whirAbsorb (absorbMsg 5 (nvTag 8) (digest64Bytes (nvTag 6))) = nvTag 9 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs5

theorem nvH_hash_abs6 : nvH.hashBytes .whirAbsorb (absorbMsg 6 (nvTag 9) (digest64Bytes V7Challenger.zeroDigest)) = nvTag 10 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs6

theorem nvH_hash_abs7 : nvH.hashBytes .whirAbsorb (absorbMsg 7 (nvTag 10) (digest64PairBytes (nvTag 4) (nvTag 4))) = nvTag 11 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64Pair_size_le _ _ _ _) nvDb_abs7

theorem nvH_hash_pow0 : nvH.hashBytes .whirPow (powMsg 0 (nvTag 11)) = nvTag 12 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) nvDb_pow0

theorem nvH_hash_abs8 : nvH.hashBytes .whirAbsorb (absorbMsg 8 (nvTag 11) (digest64Bytes (nvTag 12))) = nvTag 13 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs8

theorem nvH_hash_leaf0 : nvH.hashBytes .whirLeaf nvLeaf0Bytes = nvTag 23 :=
  whirOracleOfDb_hashBytes_ne_sqz (by decide) nvLeaf0Bytes_size_le nvDb_leaf0

theorem nvH_compress_tag {k : UInt64} (hlo : 23 ≤ k.toNat) (hhi : k.toNat ≤ 44) :
    nvH.compressPair .whirNode (nvTag k) V7Challenger.zeroDigest = nvTag (k + 1) :=
  whirOracleOfDb_compressPair_some (nvDb_compress_tag hlo hhi)

theorem nvH_compress_zero :
    nvH.compressPair .whirNode V7Challenger.zeroDigest V7Challenger.zeroDigest = V7Challenger.zeroDigest :=
  whirOracleOfDb_compressPair_none nvDb_compress_zero

attribute [irreducible] nvH

/-! ## 3. Symbolic `TwoCursor` Reads on `nvProof` -/

private theorem nvProof_prefix_sizes :
    (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).size = 68 ∧
    (((transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0) ++
      nvZeroBytes (13668 - 68)).size = 13668) ∧
    ((((transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0) ++
      nvZeroBytes (13668 - 68)) ++ nvLeaf3Bytes).size = 13988) := by
  have h1 : transparentHeaderPrefix.size = 4 := rfl
  have h2 : ByteArray.empty.size = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [byteArray_size_append_eq, pushDigest64_size, h1, h2]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, pushDigest64_size,
      nvZeroBytes_size, h1, h2]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, byteArray_size_append_eq,
      pushDigest64_size, nvZeroBytes_size, nvLeaf3Bytes_size, h1, h2]

private theorem nvProof_byte_zero {i : Nat}
    (hi : (68 ≤ i ∧ i < 13668) ∨ (13988 ≤ i ∧ i < 19940)) :
    nvProof.data[i]'(by rw [← ByteArray.size, nvProof_size]; omega) = 0 := by
  obtain ⟨hs1, hs2, hs3⟩ := nvProof_prefix_sizes
  set p1 := transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0
  set p2 := p1 ++ nvZeroBytes (13668 - 68)
  set p3 := p2 ++ nvLeaf3Bytes
  have hdata : nvProof.data = p3.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p3 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProof.data[i]'(by rw [← ByteArray.size, nvProof_size]; omega) =
      (p3.data ++ (nvZeroBytes (19940 - 13988)).data)[i]'(by rw [← hdata, ← ByteArray.size, nvProof_size]; omega) := by
    congr 1
  rw [hidx]
  rcases hi with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rw [Array.getElem_append_left (by change i < p3.size; omega)]
    have hdata3 : p3.data = p2.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hidx3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ nvLeaf3Bytes.data)[i]'(by rw [← hdata3]; change i < p3.size; omega) := by congr 1
    rw [hidx3, Array.getElem_append_left (by change i < p2.size; omega)]
    have hdata2 : p2.data = p1.data ++ (nvZeroBytes (13668 - 68)).data := ByteArray.data_append ..
    have hidx2 : p2.data[i]'(by change i < p2.size; omega) =
        (p1.data ++ (nvZeroBytes (13668 - 68)).data)[i]'(by rw [← hdata2]; change i < p2.size; omega) := by congr 1
    rw [hidx2, Array.getElem_append_right (by change p1.size ≤ i; omega)]
    simp [nvZeroBytes]
  · rw [Array.getElem_append_right (by change p3.size ≤ i; omega)]
    simp [nvZeroBytes]

theorem nvProof_extract_zero {lo hi : Nat}
    (hr : (68 ≤ lo ∧ hi ≤ 13668) ∨ (13988 ≤ lo ∧ hi ≤ 19940)) :
    nvProof.extract lo hi = nvZeroBytes (hi - lo) := by
  refine byteArray_extract_eq_of_getElem (by rw [nvProof_size]; omega) (by rw [nvZeroBytes_size]) ?_
  intro i hi1
  rw [nvZeroBytes_size] at hi1
  rw [nvProof_byte_zero (by omega)]
  simp [nvZeroBytes]

theorem nvProof_extract_leaf3 :
    nvProof.extract 13668 13988 = nvLeaf3Bytes := by
  obtain ⟨_, hs2, hs3⟩ := nvProof_prefix_sizes
  set p1 := transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0
  set p2 := p1 ++ nvZeroBytes (13668 - 68)
  set p3 := p2 ++ nvLeaf3Bytes
  refine byteArray_extract_eq_of_getElem (by rw [nvProof_size]; decide)
    (by rw [nvLeaf3Bytes_size]) ?_
  intro i hi2
  have hlt : i < 320 := by rw [nvLeaf3Bytes_size] at hi2; exact hi2
  have hdata : nvProof.data = p3.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p3 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProof.data[13668 + i]'(by rw [← ByteArray.size, nvProof_size]; omega) =
      (p3.data ++ (nvZeroBytes (19940 - 13988)).data)[13668 + i]'(by rw [← hdata, ← ByteArray.size, nvProof_size]; omega) := by
    congr 1
  rw [hidx, Array.getElem_append_left (by change 13668 + i < p3.size; omega)]
  have hdata3 : p3.data = p2.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
  have hidx3 : p3.data[13668 + i]'(by change 13668 + i < p3.size; omega) =
      (p2.data ++ nvLeaf3Bytes.data)[13668 + i]'(by rw [← hdata3]; change 13668 + i < p3.size; omega) := by
    congr 1
  rw [hidx3, Array.getElem_append_right (by change p2.size ≤ 13668 + i; omega)]
  have hk : 13668 + i - p2.data.size = i := by change 13668 + i - p2.size = i; omega
  simp only [hk]

private theorem nvProof_byte_lt68 {i : Nat} (hi : i < 68) :
    nvProof.data[i]'(by rw [← ByteArray.size, nvProof_size]; omega) =
      (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).data[i]'(by
        change i < (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).size
        rw [nvProof_prefix_sizes.1]; exact hi) := by
  obtain ⟨hs1, hs2, hs3⟩ := nvProof_prefix_sizes
  set p1 := transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0
  set p2 := p1 ++ nvZeroBytes (13668 - 68)
  set p3 := p2 ++ nvLeaf3Bytes
  have hdata : nvProof.data = p3.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p3 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProof.data[i]'(by rw [← ByteArray.size, nvProof_size]; omega) =
      (p3.data ++ (nvZeroBytes (19940 - 13988)).data)[i]'(by rw [← hdata, ← ByteArray.size, nvProof_size]; omega) := by congr 1
  rw [hidx, Array.getElem_append_left (by change i < p3.size; omega)]
  have hdata3 : p3.data = p2.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
  have hidx3 : p3.data[i]'(by change i < p3.size; omega) =
      (p2.data ++ nvLeaf3Bytes.data)[i]'(by rw [← hdata3]; change i < p3.size; omega) := by congr 1
  rw [hidx3, Array.getElem_append_left (by change i < p2.size; omega)]
  have hdata2 : p2.data = p1.data ++ (nvZeroBytes (13668 - 68)).data := ByteArray.data_append ..
  have hidx2 : p2.data[i]'(by change i < p2.size; omega) =
      (p1.data ++ (nvZeroBytes (13668 - 68)).data)[i]'(by rw [← hdata2]; change i < p2.size; omega) := by congr 1
  rw [hidx2, Array.getElem_append_left (by change i < p1.size; omega)]

theorem nvProof_init :
    TwoCursor.init nvProof = some (.transparent, ⟨nvProof, 4, 19940⟩) := by
  have hb : ∀ i (hi : i < 4), nvProof[i]! = transparentHeaderPrefix[i]! := fun i hi => by
    rw [getElem!_pos nvProof i (by rw [nvProof_size]; omega),
      getElem!_pos transparentHeaderPrefix i (by change i < 4; exact hi)]
    change nvProof.data[i]'(by rw [← ByteArray.size, nvProof_size]; omega) =
      transparentHeaderPrefix.data[i]'(by change i < 4; exact hi)
    rw [nvProof_byte_lt68 (by omega)]
    have hdata1 : (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).data =
        transparentHeaderPrefix.data ++ (pushDigest64 ByteArray.empty nvRoot0).data :=
      ByteArray.data_append ..
    have hidx1 : (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).data[i]'(by
          change i < (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).size
          rw [nvProof_prefix_sizes.1]; omega) =
        (transparentHeaderPrefix.data ++ (pushDigest64 ByteArray.empty nvRoot0).data)[i]'(by
          rw [← hdata1]
          change i < (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).size
          rw [nvProof_prefix_sizes.1]; omega) := by congr 1
    rw [hidx1, Array.getElem_append_left (by change i < transparentHeaderPrefix.size; exact hi)]
  unfold TwoCursor.init
  rw [nvProof_size, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  rfl

theorem nvProof_readRoot0 :
    (TwoCursor.mk nvProof 4 19940).readFrontDigest64 = some (⟨nvProof, 68, 19940⟩, nvRoot0) := by
  have hex : nvProof.extract 4 68 = pushDigest64 ByteArray.empty nvRoot0 := by
    refine byteArray_extract_eq_of_getElem (by rw [nvProof_size]; decide)
      (by rw [pushDigest64_size]; rfl) ?_
    intro i hi2
    have hlt : i < 64 := by rw [pushDigest64_size] at hi2; exact hi2
    rw [nvProof_byte_lt68 (by omega)]
    have hdata1 : (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).data =
        transparentHeaderPrefix.data ++ (pushDigest64 ByteArray.empty nvRoot0).data :=
      ByteArray.data_append ..
    have hidx1 : (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).data[4 + i]'(by
          change 4 + i < (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).size
          rw [nvProof_prefix_sizes.1]; omega) =
        (transparentHeaderPrefix.data ++ (pushDigest64 ByteArray.empty nvRoot0).data)[4 + i]'(by
          rw [← hdata1]
          change 4 + i < (transparentHeaderPrefix ++ pushDigest64 ByteArray.empty nvRoot0).size
          rw [nvProof_prefix_sizes.1]; omega) := by congr 1
    rw [hidx1, Array.getElem_append_right (by change transparentHeaderPrefix.size ≤ 4 + i; decide +revert)]
    have h4 : transparentHeaderPrefix.size = 4 := rfl
    have hk : 4 + i - transparentHeaderPrefix.data.size = i := by
      change 4 + i - transparentHeaderPrefix.size = i; omega
    simp only [hk]
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes
  simp only [nvProof_size, show (4 + 64 ≤ 19940 && 19940 ≤ 19940) = true by decide, ↓reduceIte,
    hex, Option.bind_eq_bind, Option.bind_some]
  have hdig : Digest64.ofBytes? (pushDigest64 ByteArray.empty nvRoot0) = some nvRoot0 := by decide
  rw [hdig]; rfl

attribute [irreducible] nvProof

theorem nvProof_readFrontExt5 {f b : Nat} (hlo : 68 ≤ f) (hfHi : f + 40 ≤ 13668)
    (hle : f + 40 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProof f b).readFrontExt5 = some (⟨nvProof, f + 40, b⟩, GoldilocksExt5.zero) := by
  unfold TwoCursor.readFrontExt5
  have hcond : (f + 40 ≤ b && b ≤ nvProof.size) = true := by
    rw [nvProof_size]; simp [hle, hb]
  rw [hcond, ite_eq_left rfl]
  have hzero : GoldilocksExt5.ofBytesAt? nvProof f = some GoldilocksExt5.zero := by
    unfold GoldilocksExt5.ofBytesAt?
    have hsz : f + 40 ≤ nvProof.size := by rw [nvProof_size]; omega
    rw [ite_eq_left hsz]
    have hb_zero : ∀ j < 40, nvProof.get! (f + j) = 0 := fun j hj => by
      rw [byteArray_get!_eq_data (by rw [nvProof_size]; omega)]
      exact nvProof_byte_zero (Or.inl ⟨by omega, by omega⟩)
    have hword : ∀ (off : Nat), off + 8 ≤ 40 →
        let b (j : Nat) : UInt64 := (nvProof.get! (f + off + j)).toUInt64
        b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
          (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56) = 0 := fun off hoff => by
      dsimp only
      have h0 := hb_zero (off + 0) (by omega)
      have h1 := hb_zero (off + 1) (by omega)
      have h2 := hb_zero (off + 2) (by omega)
      have h3 := hb_zero (off + 3) (by omega)
      have h4 := hb_zero (off + 4) (by omega)
      have h5 := hb_zero (off + 5) (by omega)
      have h6 := hb_zero (off + 6) (by omega)
      have h7 := hb_zero (off + 7) (by omega)
      simp only [Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]; decide
    have hw0 : (nvProof.get! (f + 0)).toUInt64 ||| ((nvProof.get! (f + 1)).toUInt64 <<< 8) |||
        ((nvProof.get! (f + 2)).toUInt64 <<< 16) ||| ((nvProof.get! (f + 3)).toUInt64 <<< 24) |||
        ((nvProof.get! (f + 4)).toUInt64 <<< 32) ||| ((nvProof.get! (f + 5)).toUInt64 <<< 40) |||
        ((nvProof.get! (f + 6)).toUInt64 <<< 48) ||| ((nvProof.get! (f + 7)).toUInt64 <<< 56) = 0 := by
      have h := hword 0 (by omega); simpa only [Nat.add_zero] using h
    have hw1 := hword 8 (by omega)
    have hw2 := hword 16 (by omega)
    have hw3 := hword 24 (by omega)
    have hw4 := hword 32 (by omega)
    dsimp only; rw [hw0, hw1, hw2, hw3, hw4]; decide
  rw [hzero]; rfl

theorem nvProof_readFrontBase {f b : Nat} (hlo : 68 ≤ f) (hfHi : f + 8 ≤ 13668)
    (hle : f + 8 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProof f b).readFrontBase = some (⟨nvProof, f + 8, b⟩, Goldilocks.zero) := by
  unfold TwoCursor.readFrontBase TwoCursor.readFrontU64 TwoCursor.getU64LE
  have hcond : (f + 8 ≤ b && b ≤ nvProof.size) = true := by
    rw [nvProof_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hw : LittleEndian.word64 nvProof f = 0 := by
    unfold LittleEndian.word64
    have hb_zero : ∀ j < 8, LittleEndian.byteOrZero nvProof (f + j) = 0 := fun j hj => by
      unfold LittleEndian.byteOrZero
      rw [dite_eq_left (by rw [nvProof_size]; omega)]
      exact nvProof_byte_zero (Or.inl ⟨by omega, by omega⟩)
    have h0 := hb_zero 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hb_zero 1 (by omega), hb_zero 2 (by omega), hb_zero 3 (by omega),
      hb_zero 4 (by omega), hb_zero 5 (by omega), hb_zero 6 (by omega), hb_zero 7 (by omega)]
    decide
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  rw [hw, hc0]; rfl

theorem nvProof_readFrontDigest64 {f b : Nat} (hlo : 68 ≤ f) (hfHi : f + 64 ≤ 13668)
    (hle : f + 64 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProof f b).readFrontDigest64 =
      some (⟨nvProof, f + 64, b⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes
  have hcond : (f + 64 ≤ b && b ≤ nvProof.size) = true := by
    rw [nvProof_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [nvProof_extract_zero (Or.inl ⟨hlo, hfHi⟩)]
  have hsz : f + 64 - f = 64 := by omega
  rw [hsz]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

theorem nvProof_readBackBytes_zero {f b n : Nat}
    (hr : (68 ≤ b - n ∧ b ≤ 13668) ∨ (13988 ≤ b - n ∧ b ≤ 19940)) (hle : f + n ≤ b) :
    (TwoCursor.mk nvProof f b).readBackBytes n = some (⟨nvProof, f, b - n⟩, nvZeroBytes n) := by
  have hb : b ≤ 19940 := by omega
  simp only [TwoCursor.readBackBytes, nvProof_size, hle, hb, decide_true, Bool.and_self, ↓reduceIte]
  rw [nvProof_extract_zero hr]
  have hsz : b - (b - n) = n := by omega
  rw [hsz]

theorem nvProof_readBackLeaf3 {f : Nat} (hf : f + 320 ≤ 13988) :
    (TwoCursor.mk nvProof f 13988).readBackBytes 320 = some (⟨nvProof, f, 13668⟩, nvLeaf3Bytes) := by
  simp only [TwoCursor.readBackBytes, nvProof_size, hf, show 13988 ≤ 19940 by decide,
    decide_true, Bool.and_self, ↓reduceIte, show 13988 - 320 = 13668 by rfl]
  rw [nvProof_extract_leaf3]

theorem nvProof_readBackDigest64 {f b : Nat}
    (hr : (68 ≤ b - 64 ∧ b ≤ 13668) ∨ (13988 ≤ b - 64 ∧ b ≤ 19940)) (hle : f + 64 ≤ b) :
    (TwoCursor.mk nvProof f b).readBackDigest64 =
      some (⟨nvProof, f, b - 64⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readBackDigest64
  rw [nvProof_readBackBytes_zero hr hle]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

/-! ## 4. `V7Challenger` Execution on `nvH` (Round 1 + Zero-Squeeze Invariant) -/

abbrev ZeroSqueezeCh (c : V7Challenger) : Prop := ZeroSqueezeChWith nvH c

private theorem nvY_succ (tag : UInt64) (i : Nat) (hi : i + 1 < 25) :
    nvY tag ⟨i + 1, hi⟩ = V7Challenger.zeroDigest := by
  unfold nvY; rw [ite_eq_right]; intro h; exact Nat.succ_ne_zero i (congrArg Fin.val h)

private theorem nv_hashBytes_sqz_ge24 {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} (hge : ¬ ctr.toNat < 24) :
    (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) = V7Challenger.zeroDigest := by
  unfold whirOracleOfDb whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only; rw [dite_eq_right hge]; rfl

private theorem nvH_sqz_r2to6 {r : UInt64} {stPrev : Digest64} {pend : ByteArray} {tag : UInt64}
    (hr16 : 1 ≤ r.toNat ∧ r.toNat ≤ 6) (hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes)
    (hDb : nvDb (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) =
      some (nvY tag)) (ctr : UInt64) :
    nvH.hashBytes .whirSqueeze (squeezeMsg r (nvTag tag) ctr) = V7Challenger.zeroDigest := by
  rw [nvH_eq]
  by_cases hctr : ctr.toNat < 24
  · have hap : absorbParentYOfDb nvDb r (nvTag tag) = some (nvY tag) :=
      absorbParentYOfDb_eq_of_noCol nvDb_noCollision hDb rfl
    have hrAbs : isWhirAbsSqzRound r = true := by
      unfold isWhirAbsSqzRound; simp [hr16.1, hr16.2]
    exact (whirOracleOfDb_hashBytes_sqz_abs hrAbs hctr hap).trans (nvY_succ tag ctr.toNat (by omega))
  · exact nv_hashBytes_sqz_ge24 hctr

private theorem nvH_sqz_r8 (ctr : UInt64) :
    nvH.hashBytes .whirSqueeze (squeezeMsg 8 (nvTag 13) ctr) = V7Challenger.zeroDigest := by
  rw [nvH_eq]
  by_cases hctr : ctr.toNat < 24
  · have hpp : powParentOfDb nvDb 8 (nvTag 13) = some (nvY 12) :=
      powParentOfDb_eq_of_noCol nvDb_noCollision (r := 8) (stPrev := nvTag 11) (dPow := nvTag 12)
        (nonce := 0) nvDb_abs8 rfl nvDb_pow0 rfl
    exact (whirOracleOfDb_hashBytes_sqz_pow (by decide) hctr hpp).trans (nvY_succ 12 ctr.toNat (by omega))
  · exact nv_hashBytes_sqz_ge24 hctr

/-- Helper for `ZeroSqueezeCh` on rounds `2..6` and `8`. -/
theorem zeroSqueezeCh_of_r2to6 {r : UInt64} {stPrev : Digest64} {pend : ByteArray} {tag : UInt64}
    (hr16 : 1 ≤ r.toNat ∧ r.toNat ≤ 6) (hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes)
    (hDb : nvDb (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) =
      some (nvY tag)) :
    ZeroSqueezeCh
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := nvTag tag, round := r, pending := ByteArray.empty, squeezeCtr := 0,
        outWords := #[], outPos := 8 } :=
  zeroSqueezeChWith_mk (H := nvH) (nvH_sqz_r2to6 hr16 hsz hDb)

theorem zeroSqueezeCh_of_r8 :
    ZeroSqueezeCh
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := nvTag 13, round := 8, pending := ByteArray.empty, squeezeCtr := 0,
        outWords := #[], outPos := 8 } :=
  zeroSqueezeChWith_mk (H := nvH) nvH_sqz_r8

theorem zeroSqueezeCh_of_ge9 {r : UInt64} (hr : 9 ≤ r.toNat) (st : Digest64) :
    ZeroSqueezeCh
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := st, round := r, pending := ByteArray.empty, squeezeCtr := 0,
        outWords := #[], outPos := 8 } :=
  zeroSqueezeChWith_mk (H := nvH) (fun _ => whirOracleOfDb_sqz_ge9 hr)

theorem chFlushWith_ge9 {c : V7Challenger} (hdom : c.absorbDomain = .whirAbsorb)
    (hsdom : c.squeezeDomain = .whirSqueeze) (hne : c.pending.size ≠ 0)
    (hr : 8 ≤ c.round.toNat) (hrHi : c.round.toNat < 64)
    (hsz : (absorbMsg (c.round + 1) c.state c.pending).size ≤ whirMaxHashBytes) :
    let cFl := chFlushWith nvH c
    cFl =
      { c with
        state := V7Challenger.zeroDigest, round := c.round + 1,
        pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } ∧
    ZeroSqueezeCh cFl := by
  have hr9 : 9 ≤ (c.round + 1).toNat := by
    rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega
  have hhash : nvH.hashBytes .whirAbsorb (absorbMsg (c.round + 1) c.state c.pending) =
      V7Challenger.zeroDigest := by
    rw [nvH_eq]
    exact whirOracleOfDb_hashBytes_none (by decide) hsz (nvDb_abs_ge9 hr9 hsz)
  have hfl := chFlushWith_of_hash_update hdom hne hhash
  refine ⟨hfl, ?_⟩
  rw [hfl]
  exact zeroSqueezeChWith_of_flush (H := nvH) hdom hsdom (fun _ => whirOracleOfDb_sqz_ge9 hr9)

/-- Exact initial challenger state `nvCh0` for `(nvP, nvEvalPoint, nvTargets)`. -/
def nvCh0 : V7Challenger :=
  { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
    state := nvTag 2, round := 0, pending := ByteArray.empty,
    squeezeCtr := 0, outWords := #[], outPos := 8 }

theorem initWhirChallengerMultiWith_nv :
    initWhirChallengerMultiWith nvH nvP nvEvalPoint nvTargets = nvCh0 :=
  initWhirChallengerMultiWith_of_hash nvH_hash_seed nvH_hash_abs0 rfl rfl

/-- Exact Round-1 challenge sequence (`batchGamma = 1`, `ood0Pt0 = 0`, `ood0Pt1 = 0`). -/
def nvCh2 : V7Challenger :=
  { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
    state := nvTag 3, round := 1, pending := ByteArray.empty,
    squeezeCtr := 1, outWords := #[1, 0, 0, 0, 0, 0, 0, 0], outPos := 5 }

def nvCh3 : V7Challenger :=
  { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
    state := nvTag 3, round := 1, pending := digest64PairBytes (nvTag 4) (nvTag 4),
    squeezeCtr := 2, outWords := #[] , outPos := 8 }

private theorem nvH_sqz_r1_0 :
    nvH.hashBytes .whirSqueeze (squeezeMsg 1 (nvTag 3) 0) = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have hap : absorbParentYOfDb nvDb 1 (nvTag 3) = some nvY1 :=
    absorbParentYOfDb_eq_of_noCol nvDb_noCollision (r := 1) (stPrev := nvTag 2)
      (pend := digest64Bytes nvRoot0) nvDb_abs1 rfl
  rw [nvH_eq, whirOracleOfDb_hashBytes_sqz_abs (by decide) (by decide) hap]; rfl

private theorem nvH_sqz_r1_1 :
    nvH.hashBytes .whirSqueeze (squeezeMsg 1 (nvTag 3) 1) = V7Challenger.zeroDigest := by
  have hap : absorbParentYOfDb nvDb 1 (nvTag 3) = some nvY1 :=
    absorbParentYOfDb_eq_of_noCol nvDb_noCollision (r := 1) (stPrev := nvTag 2)
      (pend := digest64Bytes nvRoot0) nvDb_abs1 rfl
  rw [nvH_eq, whirOracleOfDb_hashBytes_sqz_abs (by decide) (by decide) hap]; rfl

theorem nv_sample_batchGamma :
    sampleChallengeExt5With nvH (nvCh0.observeDigest64 nvRoot0) =
      some (nvCh2, GoldilocksExt5.one) := by
  have hobs : (nvCh0.observeDigest64 nvRoot0) =
      { nvCh0 with pending := digest64Bytes nvRoot0 } := by
    unfold V7Challenger.observeDigest64 V7Challenger.observeBytes nvCh0 digest64Bytes
    simp
  let ch1Fl : V7Challenger :=
    { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
      state := nvTag 3, round := 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }
  have hfl : chFlushWith nvH (nvCh0.observeDigest64 nvRoot0) = ch1Fl := by
    rw [hobs]
    exact chFlushWith_of_hash nvH_hash_abs1 rfl rfl rfl rfl rfl (by rw [digest64Bytes_size]; decide)
  have hsq : chSqueezeBlockWith nvH ch1Fl =
      ({ absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
         state := nvTag 3, round := 1, pending := ByteArray.empty,
         squeezeCtr := 1, outWords := #[1, 0, 0, 0, 0, 0, 0, 0], outPos := 0 },
       #[1, 0, 0, 0, 0, 0, 0, 0]) :=
    chSqueezeBlockWith_of_hash nvH_sqz_r1_0 rfl rfl rfl rfl rfl
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  have hc1 : Goldilocks.ofCanonical? 1 = some Goldilocks.one := by decide
  rw [sampleChallengeExt5With_eq_flush, hfl]
  have hs0 : chSampleU64With nvH ch1Fl = ({ nvCh2 with outPos := 1 }, 1) :=
    chSampleU64With_of_ge rfl (by decide) hsq
  have hs1 : chSampleU64With nvH { nvCh2 with outPos := 1 } = ({ nvCh2 with outPos := 2 }, 0) :=
    chSampleU64With_of_lt rfl (by decide) rfl
  have hs2 : chSampleU64With nvH { nvCh2 with outPos := 2 } = ({ nvCh2 with outPos := 3 }, 0) :=
    chSampleU64With_of_lt rfl (by decide) rfl
  have hs3 : chSampleU64With nvH { nvCh2 with outPos := 3 } = ({ nvCh2 with outPos := 4 }, 0) :=
    chSampleU64With_of_lt rfl (by decide) rfl
  have hs4 : chSampleU64With nvH { nvCh2 with outPos := 4 } = (nvCh2, 0) :=
    chSampleU64With_of_lt rfl (by decide) rfl
  exact sampleChallengeExt5With_of_five
    (chSampleBaseAuxWith_sampleFuel_of_some hs0 hc1)
    (chSampleBaseAuxWith_sampleFuel_of_some hs1 hc0)
    (chSampleBaseAuxWith_sampleFuel_of_some hs2 hc0)
    (chSampleBaseAuxWith_sampleFuel_of_some hs3 hc0)
    (chSampleBaseAuxWith_sampleFuel_of_some hs4 hc0)

theorem nv_readOod0 :
    readOodSamplesWith nvH ⟨nvProof, 68, 19940⟩ nvCh2 2 =
      some (⟨nvProof, 148, 19940⟩, nvCh3,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  let chB1 : V7Challenger :=
    { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
      state := nvTag 3, round := 1, pending := ByteArray.empty,
      squeezeCtr := 2, outWords := digest64Words V7Challenger.zeroDigest, outPos := 0 }
  have hsq1 : chSqueezeBlockWith nvH { nvCh2 with outPos := 8 } =
      (chB1, digest64Words V7Challenger.zeroDigest) :=
    chSqueezeBlockWith_of_hash nvH_sqz_r1_1 rfl rfl rfl rfl rfl
  have hs_pt0 : sampleChallengeExt5With nvH nvCh2 = some ({ chB1 with outPos := 2 }, GoldilocksExt5.zero) := by
    have hu0 : chSampleU64With nvH nvCh2 = ({ nvCh2 with outPos := 6 }, 0) :=
      chSampleU64With_of_lt rfl (by decide) rfl
    have hu1 : chSampleU64With nvH { nvCh2 with outPos := 6 } = ({ nvCh2 with outPos := 7 }, 0) :=
      chSampleU64With_of_lt rfl (by decide) rfl
    have hu2 : chSampleU64With nvH { nvCh2 with outPos := 7 } = ({ nvCh2 with outPos := 8 }, 0) :=
      chSampleU64With_of_lt rfl (by decide) rfl
    have hu3 : chSampleU64With nvH { nvCh2 with outPos := 8 } = ({ chB1 with outPos := 1 }, 0) :=
      chSampleU64With_of_ge rfl (by decide) hsq1
    have hu4 : chSampleU64With nvH { chB1 with outPos := 1 } = ({ chB1 with outPos := 2 }, 0) :=
      chSampleU64With_of_lt rfl (by decide) rfl
    exact sampleChallengeExt5With_of_five
      (chSampleBaseAuxWith_sampleFuel_of_some hu0 hc0)
      (chSampleBaseAuxWith_sampleFuel_of_some hu1 hc0)
      (chSampleBaseAuxWith_sampleFuel_of_some hu2 hc0)
      (chSampleBaseAuxWith_sampleFuel_of_some hu3 hc0)
      (chSampleBaseAuxWith_sampleFuel_of_some hu4 hc0)
  have hs_pt1 : sampleChallengeExt5With nvH { chB1 with outPos := 2 } =
      some ({ chB1 with outPos := 7 }, GoldilocksExt5.zero) := by
    have hu : ∀ k < 5, chSampleBaseAuxWith nvH sampleFuel { chB1 with outPos := 2 + k } =
        ({ chB1 with outPos := 2 + k + 1 }, some Goldilocks.zero) := fun k hk => by
      refine chSampleBaseAuxWith_sampleFuel_of_some ?_ hc0
      refine chSampleU64With_of_lt rfl (by change 2 + k < 8; omega) ?_
      interval_cases k <;> rfl
    exact sampleChallengeExt5With_of_five
      (hu 0 (by omega)) (hu 1 (by omega)) (hu 2 (by omega)) (hu 3 (by omega)) (hu 4 (by omega))
  have hobs1 : observeTaggedWith nvH { chB1 with outPos := 7 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { chB1 with pending := digest64Bytes (nvTag 4), outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [nvH_hash_ood0]; simp [chB1, digest64Bytes]
  have hobs2 : observeTaggedWith nvH
      { chB1 with pending := digest64Bytes (nvTag 4), outWords := #[], outPos := 8 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) = nvCh3 := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [nvH_hash_ood0]; rfl
  have hr0 := nvProof_readFrontExt5 (f := 68) (b := 19940) (by decide) (by decide) (by decide) (by decide)
  have hr1 := nvProof_readFrontExt5 (f := 108) (b := 19940) (by decide) (by decide) (by decide) (by decide)
  unfold readOodSamplesWith
  simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, hs_pt0, hs_pt1, hr0, hr1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
  rfl

/-! ## 5. Compositional Proof of `verifyTransparentMultiWith nvH nvP nvEvalPoint nvTargets nvProof = true` -/

theorem nv_batchedTarget_zero :
    (List.range nvTargets.size).foldl
      (fun (acc : GoldilocksExt5) c => acc.add ((powersExt5 GoldilocksExt5.one nvTargets.size)[c]!.mul nvTargets[c]!))
      GoldilocksExt5.zero = GoldilocksExt5.zero := by
  have hsz : nvTargets.size = 20 := by simp [nvTargets]
  rw [hsz, nv_powersExt5_one]
  have h1m : ∀ x : GoldilocksExt5, GoldilocksExt5.one.mul x = x := fun x => by
    apply goldilocksExt5_toModel_injective
    change GoldilocksExt5.toModel (1 * x) = GoldilocksExt5.toModel x
    rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_one, one_mul]
  have hstep : ∀ k (hk : k ≤ 18),
      (List.range k).foldl (fun (acc : GoldilocksExt5) i =>
        acc.add ((Array.replicate 20 GoldilocksExt5.one)[2 + i]!.mul nvTargets[2 + i]!))
        GoldilocksExt5.zero = GoldilocksExt5.zero := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      rw [getElem!_pos _ (2 + k) (by simp; omega), Array.getElem_replicate, h1m]
      have ht : nvTargets[2 + k]! = GoldilocksExt5.zero := by
        rw [getElem!_pos nvTargets (2 + k) (by simp [nvTargets]; omega)]
        simp [nvTargets, Array.getElem_append_right]
      rw [ht, nv_zero_add]
  have h01 : (GoldilocksExt5.zero.add (GoldilocksExt5.one.mul GoldilocksExt5.one)).add
      (GoldilocksExt5.one.mul (GoldilocksExt5.zero.sub GoldilocksExt5.one)) = GoldilocksExt5.zero := by
    decide
  have hsplit : List.range 20 = [0, 1] ++ (List.range 18).map (fun i => 2 + i) := by decide
  rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have hp0 : (Array.replicate 20 GoldilocksExt5.one)[0]! = GoldilocksExt5.one := rfl
  have hp1 : (Array.replicate 20 GoldilocksExt5.one)[1]! = GoldilocksExt5.one := rfl
  have ht0 : nvTargets[0]! = GoldilocksExt5.one := rfl
  have ht1 : nvTargets[1]! = GoldilocksExt5.zero.sub GoldilocksExt5.one := rfl
  rw [hp0, hp1, ht0, ht1, h01]
  exact hstep 18 le_rfl

theorem nv_readAndVerifyPrunedOpening {f b logLeaves qCount payloadBytes : Nat}
    (hq : 0 < qCount) (hl : 0 < logLeaves)
    (leaf : ByteArray)
    (hread : (TwoCursor.mk nvProof f b).readBackBytes payloadBytes = some (⟨nvProof, f, b - payloadBytes⟩, leaf))
    (hsibRange : (68 ≤ b - (payloadBytes + 64 * logLeaves) ∧ b - payloadBytes ≤ 13668) ∨
      (13988 ≤ b - (payloadBytes + 64 * logLeaves) ∧ b - payloadBytes ≤ 19940))
    (hle : f + (payloadBytes + 64 * logLeaves) ≤ b)
    (root : Digest64) (chain : Nat → Digest64)
    (h0 : chain 0 = nvH.hashBytes .whirLeaf leaf)
    (hstep : ∀ i < logLeaves, nvH.compressPair .whirNode (chain i) V7Challenger.zeroDigest = chain (i + 1))
    (hfin : chain logLeaves = root) :
    readAndVerifyPrunedOpeningWith nvH ⟨nvProof, f, b⟩ root logLeaves
      (Array.replicate qCount 0) payloadBytes 0 .whirLeaf =
      some (⟨nvProof, f, b - (payloadBytes + 64 * logLeaves)⟩,
        Array.replicate qCount leaf) := by
  unfold readAndVerifyPrunedOpeningWith
  have hemp : (Array.replicate qCount 0).isEmpty = false := by simp [Array.isEmpty]; omega
  have hall : (Array.replicate qCount 0).all (· < 2 ^ logLeaves) = true := by
    rw [Array.all_eq_true]; intro i hi
    simp [Array.getElem_replicate]
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true,
    nv_uniqueSortedIndices_zero hq, nv_countMissingSiblings_zero]
  have happ : leaf ++ ByteArray.empty = leaf := by
    apply ByteArray.ext; apply Array.ext <;> simp
  have hlu : lookupBytes [(0, leaf)] 0 = some leaf := rfl
  simp only [List.forIn_cons, List.forIn_nil, Nat.lt_irrefl, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, hread, happ, Option.pure_def,
    range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin (logLeaves + 1) => (TwoCursor.mk nvProof f (b - payloadBytes - 64 * i.val),
      Array.replicate i.val V7Challenger.zeroDigest))]
  · simp only [Fin.last, Option.bind_some]
    rw [← Array.forIn_toList, Array.toList_replicate,
      list_forIn_option_fin (fun i : Fin ((List.replicate qCount 0).length + 1) =>
        (Array.replicate i.val #[#[leaf]], Array.replicate i.val leaf))]
    · simp only [Fin.last, List.length_replicate, Option.bind_some]
      have hvm := prunedMmcs_verifyMultiBatch_allZero (whirMerkleHasherWith nvH .whirLeaf) hq
        leaf root chain (by simpa [whirMerkleHasherWith] using h0) hstep hfin
      rw [hvm, ite_eq_left rfl]
      congr 2; congr 1; omega
    · simp
    · intro i
      dsimp only
      have hget : (List.replicate qCount 0)[i.val]'i.isLt = 0 := List.getElem_replicate _
      rw [hget, hlu]
      simp only [Option.bind_some]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext (array_replicate_push i.val #[#[leaf]]) (array_replicate_push i.val leaf))
  · simp
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < logLeaves := i.isLt
    have hrg : (68 ≤ b - payloadBytes - 64 * i.val - 64 ∧ b - payloadBytes - 64 * i.val ≤ 13668) ∨
        (13988 ≤ b - payloadBytes - 64 * i.val - 64 ∧ b - payloadBytes - 64 * i.val ≤ 19940) := by
      rcases hsibRange with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have hrb := nvProof_readBackDigest64 (f := f) (b := b - payloadBytes - 64 * i.val) hrg (by omega)
    rw [hrb, Option.bind_some]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (congrArg (TwoCursor.mk nvProof f) (by omega))
        (array_replicate_push i.val V7Challenger.zeroDigest))

theorem nv_runSumcheck_ge9 :
    ∀ (k f b : Nat) (ch : V7Challenger),
      68 ≤ f → f + 80 * k ≤ 13668 → f + 80 * k ≤ b → b ≤ 19940 →
      ZeroSqueezeCh ch → 8 ≤ ch.round.toNat → ch.round.toNat + k ≤ 40 →
      ∃ ch',
        runSumcheckRoundsWith nvH ⟨nvProof, f, b⟩ ch GoldilocksExt5.zero k =
          some (⟨nvProof, f + 80 * k, b⟩, ch', GoldilocksExt5.zero,
            Array.replicate k GoldilocksExt5.zero) ∧
        ZeroSqueezeCh ch' ∧ ch'.round = ch.round + k.toUInt64 ∧
        (k = 0 ∨ ch'.state = V7Challenger.zeroDigest) := by
  have hchain : ∀ (k : Nat) (ch : V7Challenger),
      ZeroSqueezeCh ch → 8 ≤ ch.round.toNat → ch.round.toNat + k ≤ 40 →
      ∃ chs : Fin (k + 1) → V7Challenger,
        chs 0 = ch ∧
        (∀ i : Fin k, sampleChallengeExt5With nvH
          (observeTaggedWith nvH (chs i.castSucc) .whirSumcheck
            (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
          some (chs i.succ, GoldilocksExt5.zero)) ∧
        ZeroSqueezeCh (chs (Fin.last k)) ∧
        (chs (Fin.last k)).round = ch.round + k.toUInt64 ∧
        (k = 0 ∨ (chs (Fin.last k)).state = V7Challenger.zeroDigest) := by
    intro k
    induction k with
    | zero =>
      intro ch hz _ _
      exact ⟨fun _ => ch, rfl, fun i => Fin.elim0 i, hz, by simp, Or.inl rfl⟩
    | succ k ih =>
      intro ch hz hr8 hrHi
      obtain ⟨chs, h0, hsteps, hzL, hrL, _⟩ := ih ch hz hr8 (by omega)
      set chM := chs (Fin.last k)
      have hobsM : observeTaggedWith nvH chM .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero) =
          { chM with pending := digest64Bytes (nvTag 6), outWords := #[], outPos := 8 } := by
        unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
        rw [nvH_hash_sc0, hzL.1, byteArray_empty_append_nv]; rfl
      have hrM_nat : chM.round.toNat = ch.round.toNat + k := by
        rw [hrL, UInt64.toNat_add, nat_toUInt64_toNat_of_lt (by omega)]; omega
      have hflM := chFlushWith_ge9
        (c :=
          { chM with pending := digest64Bytes (nvTag 6), outWords := #[], outPos := 8 })
        hzL.2.1 hzL.2.2.1
        (by rw [digest64Bytes_size]; decide)
        (by change 8 ≤ chM.round.toNat; omega)
        (by change chM.round.toNat < 64; omega)
        (absorbMsg_digest64_size_le _ _ _)
      obtain ⟨chF, hsF, hzF, hrF, hstF⟩ := sampleChallengeExt5With_of_zeroSqueeze hflM.2
      have hstepF : sampleChallengeExt5With nvH
          (observeTaggedWith nvH chM .whirSumcheck
            (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
          some (chF, GoldilocksExt5.zero) := by
        rw [hobsM, sampleChallengeExt5With_eq_flush]; exact hsF
      let chs' : Fin (k + 2) → V7Challenger := Fin.snoc chs chF
      refine ⟨chs', ?_, ?_, ?_, ?_, Or.inr ?_⟩
      · simpa [chs', Fin.snoc] using h0
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [chs', chM, Fin.snoc_last, Fin.snoc_castSucc] using hstepF
        · intro j
          simp only [chs', Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hsteps j
      · simpa [chs', Fin.snoc_last] using hzF
      · simp only [chs', Fin.snoc_last]
        rw [hrF, hflM.1, hrL]
        apply uint64_eq_of_toNat_eq
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, nat_toUInt64_toNat_of_lt (by omega), nat_toUInt64_toNat_of_lt (by omega)]
        omega
      · simp only [chs', Fin.snoc_last]; rw [hstF, hflM.1]
  intro k f b ch hlo hfHi hle hb hz hr8 hrHi
  obtain ⟨chs, h0, hsteps, hzL, hrL, hstL⟩ := hchain k ch hz hr8 hrHi
  refine ⟨chs (Fin.last k), ?_, hzL, hrL, hstL⟩
  let curs : Fin (k + 1) → TwoCursor := fun i => ⟨nvProof, f + 80 * i.val, b⟩
  have hrun := runSumcheckRoundsWith_of_zero_steps k curs chs (fun i => by
    have hi : i.val < k := i.isLt
    refine ⟨⟨nvProof, f + 80 * i.val + 40, b⟩, ?_, ?_, hsteps i⟩
    · simpa [curs] using nvProof_readFrontExt5 (f := f + 80 * i.val) (b := b)
        (by omega) (by omega) (by omega) hb
    · have hadd : f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) := by omega
      simpa [curs, hadd] using
        nvProof_readFrontExt5 (f := f + 80 * i.val + 40) (b := b)
          (by omega) (by omega) (by omega) hb)
  simpa [curs, h0, Fin.last] using hrun

theorem nv_readOod_ge9 {f b : Nat} {ch : V7Challenger}
    (hlo : 68 ≤ f) (hfHi : f + 80 ≤ 13668) (hle : f + 80 ≤ b) (hb : b ≤ 19940) (hz : ZeroSqueezeCh ch) :
    ∃ ch',
      readOodSamplesWith nvH ⟨nvProof, f, b⟩ ch 2 =
        some (⟨nvProof, f + 80, b⟩, ch',
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      ch'.absorbDomain = .whirAbsorb ∧ ch'.squeezeDomain = .whirSqueeze ∧
      ch'.round = ch.round ∧ ch'.state = ch.state ∧
      ch'.pending = digest64PairBytes (nvTag 4) (nvTag 4) := by
  obtain ⟨c1, h1, hz1, hr1, hs1⟩ := sampleChallengeExt5With_of_zeroSqueeze hz
  obtain ⟨c2, h2, hz2, hr2, hs2⟩ := sampleChallengeExt5With_of_zeroSqueeze hz1
  have hobs1 : observeTaggedWith nvH c2 .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with pending := digest64Bytes (nvTag 4), outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [nvH_hash_ood0, hz2.1, byteArray_empty_append_nv]; rfl
  have hobs2 : observeTaggedWith nvH
      { c2 with pending := digest64Bytes (nvTag 4), outWords := #[], outPos := 8 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with pending := digest64PairBytes (nvTag 4) (nvTag 4), outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [nvH_hash_ood0]; rfl
  refine ⟨{ c2 with pending := digest64PairBytes (nvTag 4) (nvTag 4), outWords := #[], outPos := 8 },
    ?_, hz2.2.1, hz2.2.2.1, hr2.trans hr1, hs2.trans hs1, rfl⟩
  have hr0 := nvProof_readFrontExt5 (f := f) (b := b) hlo (by omega) (by omega) hb
  have hr1 := nvProof_readFrontExt5 (f := f + 40) (b := b) (by omega) (by omega) (by omega) hb
  unfold readOodSamplesWith
  simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, h1, h2, hr0, hr1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
  exact congrArg some (Prod.ext (congrArg (fun x => TwoCursor.mk nvProof x b) (by omega)) rfl)

/-- Exact Round-0 `combRand`, 3 sumcheck rounds, `root1 = 0`, `oods1`, PoW, and `queries0` on `nvH`! -/
theorem nv_round0_transcript_steps :
    ∃ (ch4 t1 t3 t4 t5 t6 : V7Challenger),
      sampleChallengeExt5With nvH nvCh3 = some (ch4, GoldilocksExt5.zero) ∧
      ZeroSqueezeCh ch4 ∧ ch4.round = 2 ∧ ch4.state = nvTag 5 ∧
      runSumcheckRoundsWith nvH ⟨nvProof, 148, 19940⟩ ch4 GoldilocksExt5.zero 3 =
        some (⟨nvProof, 388, 19940⟩, t1, GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeCh t1 ∧ t1.round = 5 ∧ t1.state = nvTag 9 ∧
      readOodSamplesWith nvH ⟨nvProof, 452, 19940⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
        some (⟨nvProof, 532, 19940⟩, t3,
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      t3.absorbDomain = .whirAbsorb ∧ t3.squeezeDomain = .whirSqueeze ∧
      t3.round = 6 ∧ t3.state = nvTag 10 ∧ t3.pending = digest64PairBytes (nvTag 4) (nvTag 4) ∧
      checkRoundPowWith nvH ⟨nvProof, 532, 19940⟩ t3 28 = some (⟨nvProof, 540, 19940⟩, t4) ∧
      sampleQueryIndicesWith nvH t4 22 100 = some (t5, Array.replicate 100 0) ∧
      sampleChallengeExt5With nvH t5 = some (t6, GoldilocksExt5.zero) ∧
      ZeroSqueezeCh t6 ∧ t6.round = 8 ∧ t6.state = nvTag 13 := by
  -- Helper: flush single/pair absorb in Round 0 (`r = 2..6`)
  let ch3Fl : V7Challenger :=
    { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
      state := nvTag 5, round := 2, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }
  have hfl_r2 : chFlushWith nvH nvCh3 = ch3Fl :=
    chFlushWith_of_hash nvH_hash_abs2 rfl rfl rfl rfl rfl (by rw [digest64PairBytes_size]; decide)
  have hz_r2 : ZeroSqueezeCh ch3Fl :=
    zeroSqueezeCh_of_r2to6 (by decide) (absorbMsg_digest64Pair_size_le _ _ _ _) nvDb_abs2
  obtain ⟨ch4, hcomb0, hz4, hr4, hs4⟩ := sampleChallengeExt5With_of_zeroSqueeze hz_r2
  have hcomb : sampleChallengeExt5With nvH nvCh3 = some (ch4, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush, hfl_r2]; exact hcomb0
  -- 3 Round-0 sumcheck rounds: r=2->3 (tag 7), r=3->4 (tag 8), r=4->5 (tag 9)
  have hscStep : ∀ (ch : V7Challenger) (r : UInt64) (stPrev : Digest64) (tag : UInt64),
      ZeroSqueezeCh ch → ch.round = r → ch.state = stPrev →
      (1 ≤ (r + 1).toNat ∧ (r + 1).toNat ≤ 6) →
      nvDb (.hash .whirAbsorb (BoundedBytes.ofByteArray
        (absorbMsg (r + 1) stPrev (digest64Bytes (nvTag 6))) (absorbMsg_digest64_size_le _ _ _))) =
        some (nvY tag) →
      ∃ ch', sampleChallengeExt5With nvH
        (observeTaggedWith nvH ch .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
        some (ch', GoldilocksExt5.zero) ∧
        ZeroSqueezeCh ch' ∧ ch'.round = r + 1 ∧ ch'.state = nvTag tag := by
    intro ch r stPrev tag hz hr hst hr16 hdb
    have hobs : observeTaggedWith nvH ch .whirSumcheck
        (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero) =
        { ch with pending := digest64Bytes (nvTag 6), outWords := #[], outPos := 8 } := by
      unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
      rw [nvH_hash_sc0, hz.1, byteArray_empty_append_nv]; rfl
    have hhash : nvH.hashBytes .whirAbsorb (absorbMsg (r + 1) stPrev (digest64Bytes (nvTag 6))) =
        nvTag tag := by
      rw [nvH_eq]; exact whirOracleOfDb_hashBytes_ne_sqz (by decide) (absorbMsg_digest64_size_le _ _ _) hdb
    have hfl : chFlushWith nvH
        { ch with
          pending := digest64Bytes (nvTag 6), outWords := #[], outPos := 8 } =
        { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
          state := nvTag tag, round := r + 1, pending := ByteArray.empty,
          squeezeCtr := 0, outWords := #[], outPos := 8 } :=
      chFlushWith_of_hash hhash hz.2.1 hz.2.2.1 (by rw [hr]) hst rfl
        (by rw [digest64Bytes_size]; decide)
    rw [hobs, sampleChallengeExt5With_eq_flush, hfl]
    obtain ⟨ch', hsc', hz', hr', hs'⟩ := sampleChallengeExt5With_of_zeroSqueeze
      (zeroSqueezeCh_of_r2to6 hr16 (absorbMsg_digest64_size_le _ _ _) hdb)
    exact ⟨ch', hsc', hz', hr', hs'⟩
  obtain ⟨s1, hs1, hzs1, hrs1, hsts1⟩ := hscStep ch4 2 (nvTag 5) 7 hz4 hr4 hs4 (by decide) nvDb_abs3
  obtain ⟨s2, hs2, hzs2, hrs2, hsts2⟩ := hscStep s1 3 (nvTag 7) 8 hzs1 hrs1 hsts1 (by decide) nvDb_abs4
  obtain ⟨t1, hs3, hzt1, hrt1, hstt1⟩ := hscStep s2 4 (nvTag 8) 9 hzs2 hrs2 hsts2 (by decide) nvDb_abs5
  have hrunSc : runSumcheckRoundsWith nvH ⟨nvProof, 148, 19940⟩ ch4 GoldilocksExt5.zero 3 =
      some (⟨nvProof, 388, 19940⟩, t1, GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) :=
    runSumcheckRoundsWith_3_of_steps
      (nvProof_readFrontExt5 (f := 148) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (nvProof_readFrontExt5 (f := 188) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (nvProof_readFrontExt5 (f := 228) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (nvProof_readFrontExt5 (f := 268) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (nvProof_readFrontExt5 (f := 308) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (nvProof_readFrontExt5 (f := 348) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      hs1 hs2 hs3
  -- Round 6: observe root1 = zeroDigest, flush -> tag 10, readOodSamplesWith -> t3
  let ch6Fl : V7Challenger :=
    { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
      state := nvTag 10, round := 6, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }
  have hfl6 : chFlushWith nvH (t1.observeDigest64 V7Challenger.zeroDigest) = ch6Fl := by
    have hobs6 : t1.observeDigest64 V7Challenger.zeroDigest =
        { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
      unfold V7Challenger.observeDigest64 V7Challenger.observeBytes
      rw [hzt1.1, byteArray_empty_append_nv]; rfl
    rw [hobs6]
    exact chFlushWith_of_hash nvH_hash_abs6 hzt1.2.1 hzt1.2.2.1 (by rw [hrt1]; rfl) hstt1 rfl
      (by rw [digest64Bytes_size]; decide)
  have hz6 : ZeroSqueezeCh ch6Fl :=
    zeroSqueezeCh_of_r2to6 (by decide) (absorbMsg_digest64_size_le _ _ _) nvDb_abs6
  obtain ⟨c6a, h6a0, hz6a, hr6a, hs6a⟩ := sampleChallengeExt5With_of_zeroSqueeze hz6
  have h6a : sampleChallengeExt5With nvH (t1.observeDigest64 V7Challenger.zeroDigest) =
      some (c6a, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush, hfl6]; exact h6a0
  obtain ⟨c6b, h6b, hz6b, hr6b, hs6b⟩ := sampleChallengeExt5With_of_zeroSqueeze hz6a
  let t3 : V7Challenger :=
    { c6b with pending := digest64PairBytes (nvTag 4) (nvTag 4), outWords := #[], outPos := 8 }
  have hoods1 : readOodSamplesWith nvH ⟨nvProof, 452, 19940⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
      some (⟨nvProof, 532, 19940⟩, t3,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
    have hobs1 : observeTaggedWith nvH c6b .whirOod
        (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
        { c6b with pending := digest64Bytes (nvTag 4), outWords := #[], outPos := 8 } := by
      unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
      rw [nvH_hash_ood0, hz6b.1, byteArray_empty_append_nv]; rfl
    have hobs2 : observeTaggedWith nvH
        { c6b with pending := digest64Bytes (nvTag 4), outWords := #[], outPos := 8 } .whirOod
        (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) = t3 := by
      unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
      rw [nvH_hash_ood0]; rfl
    have hr0 := nvProof_readFrontExt5 (f := 452) (b := 19940) (by decide) (by decide) (by decide) (by decide)
    have hr1 := nvProof_readFrontExt5 (f := 492) (b := 19940) (by decide) (by decide) (by decide) (by decide)
    unfold readOodSamplesWith
    simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
      List.forIn_cons, List.forIn_nil, h6a, h6b, hr0, hr1,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
    rfl
  have ht3r : t3.round = 6 := by change c6b.round = 6; rw [hr6b, hr6a]
  have ht3s : t3.state = nvTag 10 := by change c6b.state = nvTag 10; rw [hs6b, hs6a]
  -- Round 7 & 8: PoW -> dPow = tag 12, t4 -> flush -> tag 13, queries0, shiftRand0
  let ch7Fl : V7Challenger :=
    { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
      state := nvTag 11, round := 7, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }
  have hfl7 : chFlushWith nvH t3 = ch7Fl :=
    chFlushWith_of_hash nvH_hash_abs7 hz6b.2.1 hz6b.2.2.1 (by rw [ht3r]; rfl) ht3s rfl
      (by rw [digest64PairBytes_size]; decide)
  let t4 : V7Challenger := ch7Fl.observeDigest64 (nvTag 12)
  have hpow : checkRoundPowWith nvH ⟨nvProof, 532, 19940⟩ t3 28 = some (⟨nvProof, 540, 19940⟩, t4) :=
    checkRoundPowWith_of_step rfl
      (nvProof_readFrontBase (f := 532) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (powDigestWith_of_hash nvH_hash_pow0 hfl7 rfl rfl)
      (checkPowDigest_nvTag 12)
  let ch8Fl : V7Challenger :=
    { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
      state := nvTag 13, round := 8, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }
  have hfl8 : chFlushWith nvH t4 = ch8Fl := by
    have hobs8 : t4 =
        { ch7Fl with pending := digest64Bytes (nvTag 12), outWords := #[], outPos := 8 } := by
      unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
      change { ch7Fl with pending := ByteArray.empty ++ digest64Bytes (nvTag 12), outWords := #[], outPos := 8 } = _
      rw [byteArray_empty_append_nv]
    rw [hobs8]
    exact chFlushWith_of_hash nvH_hash_abs8 rfl rfl rfl rfl rfl (by rw [digest64Bytes_size]; decide)
  have hqs_eq : sampleQueryIndicesWith nvH t4 22 100 = sampleQueryIndicesWith nvH ch8Fl 22 100 := by
    rw [sampleQueryIndicesWith_eq_flush nvH t4 22 100 (by decide), hfl8]
  obtain ⟨t5, hqs5, hz5, hr5, hs5⟩ :=
    sampleQueryIndicesWith_of_zeroSqueeze zeroSqueezeCh_of_r8 (by decide : 22 < 64)
  rw [← hqs_eq] at hqs5
  obtain ⟨t6, hsh6, hz6', hr6', hs6'⟩ := sampleChallengeExt5With_of_zeroSqueeze hz5
  exact ⟨ch4, t1, t3, t4, t5, t6, hcomb, hz4, hr4, hs4, hrunSc, hzt1, hrt1, hstt1,
    hoods1, hz6b.2.1, hz6b.2.2.1, ht3r, ht3s, rfl, hpow, hqs5, hsh6, hz6',
    hr6'.trans hr5, hs6'.trans hs5⟩

private theorem nv_open0 :
    readAndVerifyPrunedOpeningWith nvH ⟨nvProof, 540, 19940⟩ nvRoot0 22
      (Array.replicate 100 0) 1280 0 .whirLeaf =
    some (⟨nvProof, 540, 17252⟩, Array.replicate 100 nvLeaf0Bytes) :=
  nv_readAndVerifyPrunedOpening (f := 540) (b := 19940) (logLeaves := 22)
    (qCount := 100) (payloadBytes := 1280) (by decide) (by decide) nvLeaf0Bytes
    (nvProof_readBackBytes_zero (Or.inr ⟨by decide, by decide⟩) (by decide))
    (Or.inr ⟨by decide, by decide⟩) (by decide)
    nvRoot0 (fun i => nvTag (23 + i.toUInt64))
    nvH_hash_leaf0.symm
    (fun i hi => by
      have h23 : (23 : UInt64).toNat = 23 := rfl
      have hlo : 23 ≤ (23 + i.toUInt64).toNat := by
        rw [UInt64.toNat_add, h23, nat_toUInt64_toNat_of_lt (by omega)]; omega
      have hhi : (23 + i.toUInt64).toNat ≤ 44 := by
        rw [UInt64.toNat_add, h23, nat_toUInt64_toNat_of_lt (by omega)]; omega
      rw [nvH_compress_tag hlo hhi]
      congr 1; apply uint64_eq_of_toNat_eq
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, h23,
        nat_toUInt64_toNat_of_lt (by omega), nat_toUInt64_toNat_of_lt (by omega)]
      have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega)
    (by decide)

-- Generic non-final Round `r ∈ {1, 2}` step on `ZeroSqueezeCh` (`round ≥ 8`)
private theorem nv_midRound : ∀ (f b qCount logD logL foldStart : Nat) (ch : V7Challenger)
    (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim),
    68 ≤ f → f + 392 ≤ 13668 → 13988 ≤ b - (320 + 64 * logL) → f + 392 + (320 + 64 * logL) ≤ b → b ≤ 19940 →
    0 < qCount → 0 < logL → logL ≤ logD → logD ≤ 32 →
    ZeroSqueezeCh ch → 8 ≤ ch.round.toNat → ch.round.toNat ≤ 25 →
    allFolds.size + 3 = foldStart →
    (∀ g ∈ glued.toList, g.foldStart ≤ 20) → foldStart ≤ 20 →
    ∃ (t1 t3 t4 t5 chNext : V7Challenger) (glA glNext : Array GluedClaim),
      ZeroSqueezeCh chNext ∧ chNext.round = ch.round + 6 ∧
      chNext.state = V7Challenger.zeroDigest ∧
      (∀ g ∈ glNext.toList, g.foldStart ≤ 20) ∧
      runSumcheckRoundsWith nvH ⟨nvProof, f, b⟩ ch GoldilocksExt5.zero 3 =
        some (⟨nvProof, f + 240, b⟩, t1, GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) ∧
      (TwoCursor.mk nvProof (f + 240) b).readFrontDigest64 =
        some (⟨nvProof, f + 304, b⟩, V7Challenger.zeroDigest) ∧
      readOodSamplesWith nvH ⟨nvProof, f + 304, b⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
        some (⟨nvProof, f + 384, b⟩, t3,
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      checkRoundPowWith nvH ⟨nvProof, f + 384, b⟩ t3 28 = some (⟨nvProof, f + 392, b⟩, t4) ∧
      sampleQueryIndicesWith nvH t4 logL qCount = some (t5, Array.replicate qCount 0) ∧
      readAndVerifyPrunedOpeningWith nvH ⟨nvProof, f + 392, b⟩ V7Challenger.zeroDigest
        logL (Array.replicate qCount 0) 320 0 .whirLeaf =
        some (⟨nvProof, f + 392, b - (320 + 64 * logL)⟩, Array.replicate qCount (nvZeroBytes 320)) ∧
      sampleChallengeExt5With nvH t5 = some (chNext, GoldilocksExt5.zero) ∧
      (List.range 2).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) i =>
        let (oodPt, oodVal) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
        let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + i]!
        (st.1.add (sc.mul oodVal),
         st.2.push {
           foldStart := (allFolds ++ Array.replicate 3 GoldilocksExt5.zero).size,
           scalar := sc, point := oodPt })) (GoldilocksExt5.zero, glued) =
        (GoldilocksExt5.zero, glA) ∧
      (List.range qCount).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
        let (pt, fv) := (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
        let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 2 + j]!
        (st.1.add (sc.mul fv),
         st.2.push {
           foldStart := (allFolds ++ Array.replicate 3 GoldilocksExt5.zero).size,
           scalar := sc, point := pt })) (GoldilocksExt5.zero, glA) =
        (GoldilocksExt5.zero, glNext) := by
    intro f b qCount logD logL foldStart ch allFolds glued hlo hfHi hbLo hle hb hq hl hld hd hz hr8 hrHi hfs hgl hfs20
    obtain ⟨t1, hsc, hzt1, hrt1, hst1⟩ := nv_runSumcheck_ge9 3 f b ch hlo (by omega) (by omega) hb hz hr8 (by omega)
    have hrt1_nat : t1.round.toNat = ch.round.toNat + 3 := by
      rw [hrt1, UInt64.toNat_add]; have : (3 : Nat).toUInt64.toNat = 3 := rfl; rw [this]; omega
    have hfl_r : chFlushWith nvH (t1.observeDigest64 V7Challenger.zeroDigest) =
        { t1 with
          state := V7Challenger.zeroDigest, round := t1.round + 1,
          pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } ∧
        ZeroSqueezeCh (chFlushWith nvH (t1.observeDigest64 V7Challenger.zeroDigest)) := by
      have hobs : t1.observeDigest64 V7Challenger.zeroDigest =
          { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
        unfold V7Challenger.observeDigest64 V7Challenger.observeBytes
        rw [hzt1.1, byteArray_empty_append_nv]; rfl
      rw [hobs]
      exact chFlushWith_ge9 hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
        (by change 8 ≤ t1.round.toNat; omega) (by change t1.round.toNat < 64; omega)
        (absorbMsg_digest64_size_le _ _ _)
    obtain ⟨t3, hoods, ht3a, ht3s, ht3r, ht3st, ht3p⟩ :=
      nv_readOod_ge9 (f := f + 304) (b := b) (by omega) (by omega) (by omega) hb hfl_r.2
    have hoods' : readOodSamplesWith nvH ⟨nvProof, f + 304, b⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
        some (⟨nvProof, f + 384, b⟩, t3,
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
      unfold readOodSamplesWith at hoods ⊢
      simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
        List.forIn_cons, List.forIn_nil] at hoods ⊢
      rwa [sampleChallengeExt5With_eq_flush]
    have ht3r_nat : t3.round.toNat = ch.round.toNat + 4 := by
      rw [ht3r, hfl_r.1]; dsimp only
      rw [UInt64.toNat_add, hrt1_nat]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega
    have hfl_p := chFlushWith_ge9 ht3a ht3s (by rw [ht3p, digest64PairBytes_size]; decide)
      (by omega) (by omega) (by rw [ht3p]; exact absorbMsg_digest64Pair_size_le _ _ _ _)
    let t4 := (chFlushWith nvH t3).observeDigest64 V7Challenger.zeroDigest
    have hpow : checkRoundPowWith nvH ⟨nvProof, f + 384, b⟩ t3 28 =
        some (⟨nvProof, f + 392, b⟩, t4) := by
      have hpow0 : nvH.hashBytes .whirPow (powMsg 0 V7Challenger.zeroDigest) =
          V7Challenger.zeroDigest := by
        rw [nvH_eq]
        exact whirOracleOfDb_hashBytes_none (by decide) (powMsg_size_le _ _) nvDb_pow_zero
      exact checkRoundPowWith_of_step rfl
        (nvProof_readFrontBase (f := f + 384) (b := b) (by omega) (by omega) (by omega) hb)
        (powDigestWith_of_hash hpow0 rfl rfl (by rw [hfl_p.1]))
        checkPowDigest_zero
    have hfl_q : chFlushWith nvH t4 =
        { chFlushWith nvH t3 with
          state := V7Challenger.zeroDigest,
          round := (chFlushWith nvH t3).round + 1,
          pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } ∧
        ZeroSqueezeCh (chFlushWith nvH t4) := by
      have hobs : t4 =
          { chFlushWith nvH t3 with
            pending := digest64Bytes V7Challenger.zeroDigest,
            outWords := #[], outPos := 8 } := by
        unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
        rw [hfl_p.2.1, byteArray_empty_append_nv]; rfl
      rw [hobs]
      exact chFlushWith_ge9 hfl_p.2.2.1 hfl_p.2.2.2.1 (by rw [digest64Bytes_size]; decide)
        (by rw [hfl_p.1]; dsimp only; rw [UInt64.toNat_add, ht3r_nat]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega)
        (by rw [hfl_p.1]; dsimp only; rw [UInt64.toNat_add, ht3r_nat]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega)
        (absorbMsg_digest64_size_le _ _ _)
    have hqs_fl : sampleQueryIndicesWith nvH t4 logL qCount =
        sampleQueryIndicesWith nvH (chFlushWith nvH t4) logL qCount :=
      sampleQueryIndicesWith_eq_flush nvH t4 logL qCount hq
    obtain ⟨t5, hqs5, hzt5, hrt5, hst5⟩ :=
      sampleQueryIndicesWith_of_zeroSqueeze hfl_q.2 (by omega : logL < 64)
    rw [← hqs_fl] at hqs5
    obtain ⟨t6, hsh6, hzt6', hrt6', hst6'⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5
    have hopen := nv_readAndVerifyPrunedOpening (f := f + 392) (b := b) (logLeaves := logL)
      (qCount := qCount) (payloadBytes := 320) hq hl (nvZeroBytes 320)
      (nvProof_readBackBytes_zero (Or.inr ⟨by omega, hb⟩) (by omega))
      (Or.inr ⟨hbLo, by omega⟩) (by omega)
      V7Challenger.zeroDigest (fun _ => V7Challenger.zeroDigest)
      (by rw [nvH_eq, whirOracleOfDb_hashBytes_none (by decide) (by rw [nvZeroBytes_size]; decide)
        (nvDb_leaf_ne_size _ (by rw [nvZeroBytes_size]; decide))])
      (fun _ _ => nvH_compress_zero) rfl
    have hfsEq : (allFolds ++ Array.replicate 3 GoldilocksExt5.zero).size = foldStart := by
      simp [hfs]
    have hsp0 : ∀ k, (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + k]! =
        if k < 2 + qCount then GoldilocksExt5.zero else default := fun k => by
      rw [nv_powersExt5_zero]
      by_cases hk : k < 2 + qCount
      · rw [ite_eq_left hk, getElem!_pos _ (1 + k) (by simp [hk]),
          Array.getElem_append_right (by simp)]
        simp
      · rw [ite_eq_right hk]; simp [getElem!_neg, hk]
    let glA := glued ++ Array.replicate 2 { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
    let glB := glA ++ Array.replicate qCount { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
    have hrd := nvProof_readFrontDigest64 (f := f + 240) (b := b) (by omega) (by omega) (by omega) hb
    have hsc' : runSumcheckRoundsWith nvH ⟨nvProof, f, b⟩ ch GoldilocksExt5.zero 3 =
        some (⟨nvProof, f + 240, b⟩, t1, GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) := by
      simpa only [show f + 80 * 3 = f + 240 by omega] using hsc
    have hrd' : (TwoCursor.mk nvProof (f + 240) b).readFrontDigest64 =
        some (⟨nvProof, f + 304, b⟩, V7Challenger.zeroDigest) := by
      simpa only [show f + 240 + 64 = f + 304 by omega] using hrd
    have hlA :
        (List.range 2).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) i =>
          let (oodPt, oodVal) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
          let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + i]!
          (st.1.add (sc.mul oodVal),
           st.2.push {
             foldStart := (allFolds ++ Array.replicate 3 GoldilocksExt5.zero).size,
             scalar := sc, point := oodPt })) (GoldilocksExt5.zero, glued) =
        (GoldilocksExt5.zero, glA) := by
      rw [hfsEq, show List.range 2 = [0, 1] from rfl]
      have hp0 : (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 0]! = GoldilocksExt5.zero := by
        rw [hsp0 0, ite_eq_left (by omega)]
      have hp1 : (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 1]! = GoldilocksExt5.zero := by
        rw [hsp0 1, ite_eq_left (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, hp0, hp1]
      have hglA_eq : ((glued.push
          { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }).push
          { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }) = glA := by
        have h1 := array_append_replicate_push glued 0
          { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
        have h2 := array_append_replicate_push glued 1
          { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
        simp only [Array.replicate_zero, Array.append_empty] at h1
        rw [h1, h2]
      exact congrArg (GoldilocksExt5.zero, ·) hglA_eq
    have hlB :
        (List.range qCount).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
          let (pt, fv) := (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
          let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 2 + j]!
          (st.1.add (sc.mul fv),
           st.2.push {
             foldStart := (allFolds ++ Array.replicate 3 GoldilocksExt5.zero).size,
             scalar := sc, point := pt })) (GoldilocksExt5.zero, glA) =
        (GoldilocksExt5.zero, glB) := by
      rw [hfsEq]
      have hgen : ∀ k ≤ qCount,
          (List.range k).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
            let (pt, fv) := (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
            let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 2 + j]!
            (st.1.add (sc.mul fv),
             st.2.push { foldStart := foldStart, scalar := sc, point := pt })) (GoldilocksExt5.zero, glA) =
          (GoldilocksExt5.zero, glA ++ Array.replicate k
            { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rw [List.range_succ, List.foldl_append, ihk (by omega), List.foldl_cons, List.foldl_nil]
          dsimp only
          rw [getElem!_pos _ k (by simp; omega), Array.getElem_replicate,
            show 1 + 2 + k = 1 + (2 + k) by omega, hsp0 (2 + k),
            ite_eq_left (by omega : 2 + k < 2 + qCount), nv_mul_zero, nv_zero_add]
          exact congrArg (GoldilocksExt5.zero, ·) (array_append_replicate_push glA k
            { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt })
      exact hgen qCount le_rfl
    refine ⟨t1, t3, t4, t5, t6, glA, glB, hzt6', ?_, ?_, ?_, hsc', hrd', hoods', hpow, hqs5, hopen, hsh6, hlA, hlB⟩
    · rw [hrt6', hrt5, hfl_q.1]; dsimp only; rw [hfl_p.1]; dsimp only
      apply uint64_eq_of_toNat_eq
      rw [UInt64.toNat_add, UInt64.toNat_add, ht3r_nat, UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h6 : (6 : UInt64).toNat = 6 := rfl
      rw [h1, h6]; omega
    · rw [hst6', hst5, hfl_q.1]
    · intro g hg
      have hg' : g ∈ glA.toList ∨ g ∈ (Array.replicate qCount
          { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }).toList := by
        simpa [glB] using hg
      rcases hg' with h1 | h2
      · have h1' : g ∈ glued.toList ∨ g ∈ (Array.replicate 2
            { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }).toList := by
          simpa [glA] using h1
        rcases h1' with ha | hb'
        · exact hgl g ha
        · rw [Array.toList_replicate] at hb'; rw [List.eq_of_mem_replicate hb']; exact hfs20
      · rw [Array.toList_replicate] at h2; rw [List.eq_of_mem_replicate h2]; exact hfs20

/-- Core round-by-round verifier acceptance for `nvProof` (`verifyWhirCoreWith`). -/
private theorem nv_verifyWhirCore_accepts
    {ch4 t1 t3 t4 t5 t6 : V7Challenger}
    (hsc0 : runSumcheckRoundsWith nvH ⟨nvProof, 148, 19940⟩ ch4 GoldilocksExt5.zero 3 =
      some (⟨nvProof, 388, 19940⟩, t1, GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero))
    (hoods1 : readOodSamplesWith nvH ⟨nvProof, 452, 19940⟩
      (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
      some (⟨nvProof, 532, 19940⟩, t3,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]))
    (hpow0 : checkRoundPowWith nvH ⟨nvProof, 532, 19940⟩ t3 28 = some (⟨nvProof, 540, 19940⟩, t4))
    (hqs0 : sampleQueryIndicesWith nvH t4 22 100 = some (t5, Array.replicate 100 0))
    (hsh0 : sampleChallengeExt5With nvH t5 = some (t6, GoldilocksExt5.zero))
    (hzt6 : ZeroSqueezeCh t6) (hrt6 : t6.round = 8) :
    verifyWhirCoreWith nvH nvP ⟨nvProof, 148, 19940⟩ ch4 nvEvalPoint
      GoldilocksExt5.zero nvRoot0 GoldilocksExt5.one
      #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]
      GoldilocksExt5.zero none = true := by
  unfold verifyWhirCoreWith
  rw [Option.isSome_iff_exists]
  refine ⟨(), ?_⟩
  dsimp only
  rw [range_zero_forIn_eq_list, show nvP.numRounds = 4 from rfl]
  -- Round 0 step (`r = 0`)
  have hopen0 := nv_open0
  have hr0_gl : ∃ (glA gl0 : Array GluedClaim), (∀ g ∈ gl0.toList, g.foldStart ≤ 20) ∧
      (List.range 2).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) i =>
        let (oodPt, oodVal) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
        let sc := (powersExt5 GoldilocksExt5.zero 103)[1 + i]!
        (st.1.add (sc.mul oodVal), st.2.push { foldStart := 3, scalar := sc, point := oodPt }))
        (GoldilocksExt5.zero, #[]) = (GoldilocksExt5.zero, glA) ∧
      (List.range 100).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
        let (pt, fv) := (Array.replicate 100 (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
        let sc := (powersExt5 GoldilocksExt5.zero 103)[1 + 2 + j]!
        (st.1.add (sc.mul fv), st.2.push { foldStart := 3, scalar := sc, point := pt }))
        (GoldilocksExt5.zero, glA) = (GoldilocksExt5.zero, gl0) := by
    have hsp0 : ∀ k < 102, (powersExt5 GoldilocksExt5.zero 103)[1 + k]! = GoldilocksExt5.zero := fun k hk => by
      rw [nv_powersExt5_zero, getElem!_pos _ (1 + k) (by simp; omega),
        Array.getElem_append_right (by simp)]; simp
    let glA : Array GluedClaim := Array.replicate 2 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
    let gl0 : Array GluedClaim := glA ++ Array.replicate 100 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
    refine ⟨glA, gl0, fun g hg => ?_, ?_, ?_⟩
    · have hg' : g ∈ glA.toList ∨ g ∈ (Array.replicate 100 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }).toList := by
        simpa [gl0] using hg
      rcases hg' with h1 | h2
      · rw [Array.toList_replicate] at h1; rw [List.eq_of_mem_replicate h1]; decide
      · rw [Array.toList_replicate] at h2; rw [List.eq_of_mem_replicate h2]; decide
    · rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, hsp0 0 (by omega), hsp0 1 (by omega),
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[0]! =
          (GoldilocksExt5.zero, GoldilocksExt5.zero) from rfl,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[1]! =
          (GoldilocksExt5.zero, GoldilocksExt5.zero) from rfl,
        nv_mul_zero, nv_zero_add]
      have h1 := array_append_replicate_push #[] 0
        ({ foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero } : GluedClaim)
      have h2 := array_append_replicate_push #[] 1
        ({ foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero } : GluedClaim)
      simp only [Array.replicate_zero, Array.append_empty, Array.empty_append] at h1 h2
      exact congrArg (GoldilocksExt5.zero, ·) (by rw [h1, h2])
    · have hgen : ∀ k ≤ 100,
          (List.range k).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
            let (pt, fv) := (Array.replicate 100 (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
            let sc := (powersExt5 GoldilocksExt5.zero 103)[1 + 2 + j]!
            (st.1.add (sc.mul fv), st.2.push { foldStart := 3, scalar := sc, point := pt }))
            (GoldilocksExt5.zero, glA) =
          (GoldilocksExt5.zero, glA ++ Array.replicate k { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rw [List.range_succ, List.foldl_append, ihk (by omega), List.foldl_cons, List.foldl_nil]
          dsimp only
          rw [getElem!_pos _ k (by simp; omega), Array.getElem_replicate,
            show 1 + 2 + k = 1 + (2 + k) by omega, hsp0 (2 + k) (by omega), nv_mul_zero, nv_zero_add]
          exact congrArg (GoldilocksExt5.zero, ·) (array_append_replicate_push glA k
            { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt })
      exact hgen 100 le_rfl
  obtain ⟨gl0A, gl0, hgl0, hgl0A, hgl0B⟩ := hr0_gl
  -- Round 1 (`r = 1`, `f = 540 -> 932`, `b = 17252 -> 15588`, `q = 70`, `logD = 24`, `logL = 21`)
  obtain ⟨t1R1, t3R1, t4R1, t5R1, chR1, gl1A, gl1, hzR1, hrR1, _, hgl1,
    hscR1, hrdR1, hoodsR1, hpowR1, hqsR1, hopenR1, hshR1, hgl1A, hgl1B⟩ :=
    nv_midRound 540 17252 70 24 21 6 t6 (Array.replicate 3 GoldilocksExt5.zero) gl0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hzt6 (by rw [hrt6]; decide) (by rw [hrt6]; decide) (by simp) hgl0 (by decide)
  -- Round 2 (`r = 2`, `f = 932 -> 1324`, `b = 15588 -> 13988`, `q = 54`, `logD = 23`, `logL = 20`)
  have hrR1_eq : chR1.round = 14 := by rw [hrR1, hrt6]; decide
  obtain ⟨t1R2, t3R2, t4R2, t5R2, chR2, gl2A, gl2, hzR2, hrR2, _, hgl2,
    hscR2, hrdR2, hoodsR2, hpowR2, hqsR2, hopenR2, hshR2, hgl2A, hgl2B⟩ :=
    nv_midRound 932 15588 54 23 20 9 chR1
      (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) gl1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hzR1 (by rw [hrR1_eq]; decide) (by rw [hrR1_eq]; decide) (by simp) hgl1 (by decide)
  have hrR2_eq : chR2.round = 20 := by rw [hrR2, hrR1_eq]; decide
  -- Round 3 (`r = 3`, `isFinal = true`, `f = 1324 -> 11812`, `b = 13988 -> 12452`, `q = 44`, `logD = 22`, `logL = 19`)
  obtain ⟨t1_3, hsc3, hzt1_3, hrt1_3, _⟩ :=
    nv_runSumcheck_ge9 3 1324 13988 chR2 (by omega) (by omega) (by omega) (by omega) hzR2
      (by rw [hrR2_eq]; decide) (by rw [hrR2_eq]; decide)
  have hrt1_3_eq : t1_3.round = 23 := by rw [hrt1_3, hrR2_eq]; decide
  let resBytes := (List.range 256).foldl
    (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty
  have hresSz : resBytes.size = 10240 := by
    have hgen : ∀ k, ((List.range k).foldl
        (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty).size = k * 40 := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          goldilocksExt5_pushBytes_size, ihk]; omega
    exact hgen 256
  have hobsRes : observeTaggedWith nvH t1_3 .whirSumcheck resBytes =
      { t1_3 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [nvH_eq, whirOracleOfDb_hashBytes_none (by decide) (by rw [hresSz]; unfold whirMaxHashBytes; omega)
      (nvDb_sc_ne_size _ (by rw [hresSz]; omega)), hzt1_3.1, byteArray_empty_append_nv]; rfl
  have hfl24 := chFlushWith_ge9
    (c :=
      { t1_3 with
        pending := digest64Bytes V7Challenger.zeroDigest,
        outWords := #[], outPos := 8 })
    hzt1_3.2.1 hzt1_3.2.2.1 (by rw [digest64Bytes_size]; decide)
    (by rw [hrt1_3_eq]; decide) (by rw [hrt1_3_eq]; decide) (absorbMsg_digest64_size_le _ _ _)
  let t4_3 := (chFlushWith nvH (observeTaggedWith nvH t1_3 .whirSumcheck resBytes)).observeDigest64 V7Challenger.zeroDigest
  have hpow3 : checkRoundPowWith nvH ⟨nvProof, 11804, 13988⟩
      (observeTaggedWith nvH t1_3 .whirSumcheck resBytes) 28 =
      some (⟨nvProof, 11812, 13988⟩, t4_3) := by
    have hpow0' : nvH.hashBytes .whirPow (powMsg 0 V7Challenger.zeroDigest) =
        V7Challenger.zeroDigest := by
      rw [nvH_eq]
      exact whirOracleOfDb_hashBytes_none (by decide) (powMsg_size_le _ _) nvDb_pow_zero
    exact checkRoundPowWith_of_step rfl
      (nvProof_readFrontBase (f := 11804) (b := 13988) (by decide) (by decide) (by decide) (by decide))
      (powDigestWith_of_hash hpow0' rfl rfl (by rw [hobsRes, hfl24.1]))
      checkPowDigest_zero
  have hfl25 : chFlushWith nvH t4_3 =
      { chFlushWith nvH (observeTaggedWith nvH t1_3 .whirSumcheck resBytes) with
        state := V7Challenger.zeroDigest,
        round := (chFlushWith nvH (observeTaggedWith nvH t1_3 .whirSumcheck resBytes)).round + 1,
        pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } ∧
      ZeroSqueezeCh (chFlushWith nvH t4_3) := by
    have hobs : t4_3 =
        { chFlushWith nvH (observeTaggedWith nvH t1_3 .whirSumcheck resBytes) with
          pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
      unfold t4_3 V7Challenger.observeDigest64 V7Challenger.observeBytes
      rw [hobsRes, hfl24.2.1, byteArray_empty_append_nv]; rfl
    rw [hobs]
    exact chFlushWith_ge9 (by rw [hobsRes]; exact hfl24.2.2.1) (by rw [hobsRes]; exact hfl24.2.2.2.1)
      (by rw [digest64Bytes_size]; decide)
      (by rw [hobsRes, hfl24.1]; dsimp only; rw [hrt1_3_eq]; decide)
      (by rw [hobsRes, hfl24.1]; dsimp only; rw [hrt1_3_eq]; decide)
      (absorbMsg_digest64_size_le _ _ _)
  have hqs3_fl : sampleQueryIndicesWith nvH t4_3 19 44 =
      sampleQueryIndicesWith nvH (chFlushWith nvH t4_3) 19 44 :=
    sampleQueryIndicesWith_eq_flush nvH t4_3 19 44 (by decide)
  obtain ⟨t5_3, hqs3, hzt5_3, hrt5_3, _⟩ :=
    sampleQueryIndicesWith_of_zeroSqueeze hfl25.2 (by decide : 19 < 64)
  rw [← hqs3_fl] at hqs3
  have hrt5_3_eq : t5_3.round = 25 := by
    rw [hrt5_3, hfl25.1]; dsimp only; rw [hobsRes, hfl24.1]; dsimp only; rw [hrt1_3_eq]; decide
  have hopen3 := nv_readAndVerifyPrunedOpening (f := 11812) (b := 13988) (logLeaves := 19)
    (qCount := 44) (payloadBytes := 320) (by decide) (by decide) nvLeaf3Bytes
    (nvProof_readBackLeaf3 (by decide))
    (Or.inl ⟨by decide, by decide⟩) (by decide)
    V7Challenger.zeroDigest (fun _ => V7Challenger.zeroDigest)
    (by rw [nvH_eq, whirOracleOfDb_hashBytes_none (by decide) (by rw [nvLeaf3Bytes_size]; decide)
      (nvDb_leaf_ne_size _ (by rw [nvLeaf3Bytes_size]; decide))])
    (fun _ _ => nvH_compress_zero) rfl
  -- Terminal 8 sumcheck rounds (`f = 11812 -> 12452 == b`)
  obtain ⟨tFin, hscFin, _, _, _⟩ :=
    nv_runSumcheck_ge9 8 11812 12452 t5_3 (by omega) (by omega) (by omega) (by omega) hzt5_3
      (by rw [hrt5_3_eq]; decide) (by rw [hrt5_3_eq]; decide)
  -- Step the 4 rounds directly via `list_range_forIn_option_fin`!
  let loopSt : Fin 5 →
      TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 := fun i =>
    match i.val with
    | 0 => (TwoCursor.mk nvProof 148 19940, ch4, GoldilocksExt5.zero, nvRoot0, #[], #[], #[])
    | 1 => (TwoCursor.mk nvProof 540 17252, t6, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 3 GoldilocksExt5.zero, gl0, #[])
    | 2 => (TwoCursor.mk nvProof 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[])
    | 3 => (TwoCursor.mk nvProof 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
          Array.replicate 3 GoldilocksExt5.zero, gl2, #[])
    | _ => (TwoCursor.mk nvProof 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero)
  rw [list_range_forIn_option_fin loopSt]
  · rw [show loopSt (Fin.last 4) =
      (TwoCursor.mk nvProof 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero) from rfl]
    rw [Option.bind_eq_bind, Option.bind_some]
    have hscFin' : runSumcheckRoundsWith nvH
        (TwoCursor.mk nvProof 11812 12452) t5_3 GoldilocksExt5.zero nvP.logFinalPolyLen =
        some (TwoCursor.mk nvProof 12452 12452, tFin, GoldilocksExt5.zero,
          Array.replicate 8 GoldilocksExt5.zero) := by
      have h12452 : 11812 + 80 * 8 = 12452 := by omega
      rw [h12452] at hscFin
      exact hscFin
    change (runSumcheckRoundsWith nvH (TwoCursor.mk nvProof 11812 12452) t5_3 GoldilocksExt5.zero
      nvP.logFinalPolyLen).bind _ = some ()
    rw [hscFin', Option.bind_some]
    have hfinT : (TwoCursor.mk nvProof 12452 12452).finish = true := by
      unfold TwoCursor.finish; simp
    change (if (!(TwoCursor.mk nvProof 12452 12452).finish) = true then _ else _) = some ()
    rw [hfinT, Bool.not_true, ite_eq_right Bool.false_ne_true]
    have hfpEq : Array.replicate 12 GoldilocksExt5.zero ++ Array.replicate 8 GoldilocksExt5.zero =
        nvEvalPoint := by
      apply Array.ext
      · simp [nvEvalPoint]
      · intro i hi1 hi2
        by_cases hi : i < 12
        · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate]
          simp [nvEvalPoint]
        · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate]
          simp [nvEvalPoint]
    rw [hfpEq]
    have heqSz : (nvEvalPoint.size != nvEvalPoint.size) = false := by simp
    rw [heqSz, ite_eq_right Bool.false_ne_true]
    have heqSome : ∃ bw, eqEval nvEvalPoint nvEvalPoint = some bw := by
      unfold eqEval; simp
    obtain ⟨bw, hbw⟩ := heqSome
    rw [Option.bind_eq_bind, hbw, Option.bind_some]
    have hbaseSome : ∃ bw',
        forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] bw (fun i a =>
          let (oodPt, _) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
          let wOod := univariateWeightEval oodPt nvEvalPoint
          pure (ForInStep.yield (a.add ((powersExt5 GoldilocksExt5.zero
            ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
              (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul wOod)))) =
        some bw' := by
      rw [option_forIn_range_yield_eq_foldl]; exact ⟨_, rfl⟩
    obtain ⟨bw', hbw'⟩ := hbaseSome
    rw [Option.bind_eq_bind, hbw', Option.bind_some]
    obtain ⟨tw, htw⟩ := nv_evalGluedWeight_some nvEvalPoint gl2 bw' (by simpa [nvEvalPoint] using hgl2)
    rw [htw, Option.bind_some, nv_mleEval_zero_256, Option.bind_some, nv_mul_zero]
    rw [show (GoldilocksExt5.zero != GoldilocksExt5.zero) = false from rfl,
      ite_eq_right Bool.false_ne_true]
  · rfl
  · rintro ⟨_ | _ | _ | _ | i, hi⟩
    · -- `r = 0`
      rw [show (⟨0, hi⟩ : Fin 4).val = 0 from rfl,
        show loopSt (Fin.castSucc ⟨0, hi⟩) =
          (TwoCursor.mk nvProof 148 19940, ch4, GoldilocksExt5.zero, nvRoot0, #[], #[], #[]) from rfl,
        show loopSt (Fin.succ ⟨0, hi⟩) =
          (TwoCursor.mk nvProof 540 17252, t6, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero, gl0, #[]) from rfl]
      have hrd0 := nvProof_readFrontDigest64 (f := 388) (b := 19940) (by decide) (by decide) (by decide) (by decide)
      rw [show nvP.queries[0]? = some 100 from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.foldingFactor = 3 from rfl, hsc0, Option.bind_eq_bind, Option.bind_some]
      rw [show ((0 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true]
      rw [hrd0, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.oodSamples = 2 from rfl, hoods1, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.queryPowBits = 28 from rfl, hpow0, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.roundLeaves 0 = 22 from rfl, hqs0, Option.bind_eq_bind, Option.bind_some]
      rw [show ((0 : Nat) == 0) = true from rfl, ite_eq_left rfl,
        show nvP.numCols * 2 ^ 3 * 8 = 1280 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopen0, Option.bind_eq_bind, Option.bind_some]
      rw [Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨0, hi⟩ : Fin 4).val = 0 from rfl,
          show ((0 : Nat) == 0) = true from rfl, show nvP.foldingFactor = 3 from rfl,
          show (2 ^ 3 : Nat) = 8 from rfl, show nvP.numCols = 20 from rfl,
          show nvP.roundDomain 0 = 25 from rfl, show nvP.roundLeaves 0 = 22 from rfl,
          ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rw [nv_hfq_r0 100 (Array.mkEmpty 100) le_rfl, Option.bind_some]
      rw [ite_eq_right Bool.false_ne_true, hsh0, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl,
        show 2 + 100 + 1 = 103 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl0A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl0A).1, (GoldilocksExt5.zero, gl0A).2) = (GoldilocksExt5.zero, gl0A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl0B, Option.bind_some]
      rfl
    · -- `r = 1`
      rw [show (⟨1, hi⟩ : Fin 4).val = 1 from rfl,
        show loopSt (Fin.castSucc ⟨1, hi⟩) =
          (TwoCursor.mk nvProof 540 17252, t6, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero, gl0, #[]) from rfl,
        show loopSt (Fin.succ ⟨1, hi⟩) =
          (TwoCursor.mk nvProof 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[]) from rfl]
      rw [show nvP.queries[1]? = some 70 from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.foldingFactor = 3 from rfl, hscR1, Option.bind_eq_bind, Option.bind_some]
      rw [show ((1 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true]
      rw [hrdR1, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.oodSamples = 2 from rfl, hoodsR1, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.queryPowBits = 28 from rfl, hpowR1, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.roundLeaves 1 = 21 from rfl, hqsR1, Option.bind_eq_bind, Option.bind_some]
      rw [show ((1 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 ^ 3 * 40 : Nat) = 320 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopenR1, Option.bind_eq_bind, Option.bind_some]
      rw [Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨1, hi⟩ : Fin 4).val = 1 from rfl,
          show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
          show nvP.roundDomain 1 = 24 from rfl, show nvP.roundLeaves 1 = 21 from rfl]
      rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8) 70 24 21 70
        (Array.mkEmpty 70) (by decide) (by decide) le_rfl, Option.bind_some]
      rw [ite_eq_right Bool.false_ne_true, hshR1, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl1A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl1A).1, (GoldilocksExt5.zero, gl1A).2) = (GoldilocksExt5.zero, gl1A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl1B, Option.bind_some,
        show (540 + 392 : Nat) = 932 by omega,
        show (17252 - (320 + 64 * 21) : Nat) = 15588 by omega]
      rfl
    · -- `r = 2`
      rw [show (⟨2, hi⟩ : Fin 4).val = 2 from rfl,
        show loopSt (Fin.castSucc ⟨2, hi⟩) =
          (TwoCursor.mk nvProof 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[]) from rfl,
        show loopSt (Fin.succ ⟨2, hi⟩) =
          (TwoCursor.mk nvProof 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero, gl2, #[]) from rfl]
      rw [show nvP.queries[2]? = some 54 from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.foldingFactor = 3 from rfl, hscR2, Option.bind_eq_bind, Option.bind_some]
      rw [show ((2 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true]
      rw [hrdR2, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.oodSamples = 2 from rfl, hoodsR2, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.queryPowBits = 28 from rfl, hpowR2, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.roundLeaves 2 = 20 from rfl, hqsR2, Option.bind_eq_bind, Option.bind_some]
      rw [show ((2 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 ^ 3 * 40 : Nat) = 320 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopenR2, Option.bind_eq_bind, Option.bind_some]
      rw [Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨2, hi⟩ : Fin 4).val = 2 from rfl,
          show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
          show nvP.roundDomain 2 = 23 from rfl, show nvP.roundLeaves 2 = 20 from rfl]
      rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8) 54 23 20 54
        (Array.mkEmpty 54) (by decide) (by decide) le_rfl, Option.bind_some]
      rw [ite_eq_right Bool.false_ne_true, hshR2, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl2A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl2A).1, (GoldilocksExt5.zero, gl2A).2) = (GoldilocksExt5.zero, gl2A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl2B, Option.bind_some,
        show (932 + 392 : Nat) = 1324 by omega,
        show (15588 - (320 + 64 * 20) : Nat) = 13988 by omega]
      rfl
    · -- `r = 3` (`isFinal = true`)
      rw [show (⟨3, hi⟩ : Fin 4).val = 3 from rfl,
        show loopSt (Fin.castSucc ⟨3, hi⟩) =
          (TwoCursor.mk nvProof 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero, gl2, #[]) from rfl,
        show loopSt (Fin.succ ⟨3, hi⟩) =
          (TwoCursor.mk nvProof 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero) from rfl]
      rw [show nvP.queries[3]? = some 44 from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [show nvP.foldingFactor = 3 from rfl, hsc3, Option.bind_eq_bind, Option.bind_some]
      rw [show ((3 : Nat) + 1 == 4) = true from rfl, ite_eq_left rfl]
      rw [show nvP.logFinalPolyLen = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl,
        show (1324 + 80 * 3 : Nat) = 1564 by omega, range_zero_forIn_eq_list, Option.bind_eq_bind]
      rw [list_range_forIn_option_fin
        (fun k : Fin 257 => (TwoCursor.mk nvProof (1564 + 40 * k.val) 13988,
          Array.replicate k.val GoldilocksExt5.zero,
          (List.range k.val).foldl (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty))]
      · rw [Option.bind_some]
        rw [show (Fin.last 256).val = 256 from rfl, show (1564 + 40 * 256 : Nat) = 11804 by omega,
          show nvP.queryPowBits = 28 from rfl, hpow3, Option.bind_eq_bind, Option.bind_some]
        rw [show nvP.roundLeaves 3 = 19 from rfl,
          hqs3, Option.bind_eq_bind, Option.bind_some]
        rw [show ((3 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
          show (2 ^ 3 * 40 : Nat) = 320 from rfl,
          show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
          hopen3, Option.bind_eq_bind, Option.bind_some]
        rw [Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
        conv_lhs =>
          arg 1
          simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
            show nvP.roundDomain 3 = 22 from rfl, show nvP.roundLeaves 3 = 19 from rfl]
        rw [nv_hfq_ext5 nvLeaf3Bytes nvFinVal nv_decodeExt5Leaf_leaf3 44 22 19 44
          (Array.mkEmpty 44) (by decide) (by decide) le_rfl, Option.bind_some]
        rw [Array.mkEmpty_eq, Array.empty_append, ite_eq_left rfl,
          ← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind]
        rw [list_forIn_option_fin (fun _ : Fin ((List.replicate 44 (GoldilocksExt5.embed nvFoldedPt, nvFinVal)).length + 1) => PUnit.unit)]
        · rw [Option.bind_some]
          have h12 : ((Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero) ++ Array.replicate 3 GoldilocksExt5.zero =
              Array.replicate 12 GoldilocksExt5.zero := by
            apply Array.ext <;> simp
          rw [show (13988 - (320 + 64 * 19) : Nat) = 12452 by omega, h12]; rfl
        · rfl
        · intro k
          simp only [List.getElem_replicate, nvFinVal_eq,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · simp [Array.mkEmpty_eq]
      · intro k
        have hrk := nvProof_readFrontExt5 (f := 1564 + 40 * k.val) (b := 13988)
          (by omega) (by omega) (by omega) (by omega)
        simp only [Fin.val_castSucc, Fin.val_succ, hrk, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq]
        exact ⟨by congr 1, array_replicate_push k.val GoldilocksExt5.zero, trivial⟩
    · omega

/-- **Executable `verifyTransparentMultiWith` Acceptance on `(nvDb, nvP, nvEvalPoint, nvTargets, nvProof)`!** -/
theorem nv_verify_accepts :
    Cryptix.CertiWHIR.verifyTransparentMultiWith nvH nvP nvEvalPoint nvTargets nvProof = true := by
  obtain ⟨ch4, t1, t3, t4, t5, t6, hcomb, _, _, _, hsc0, _, _, _,
    hoods1, _, _, _, _, _, hpow0, hqs0, hsh0, hzt6, hrt6, _⟩ :=
    nv_round0_transcript_steps
  have hcl0_fold :
      forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] GoldilocksExt5.zero (fun i acc =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero
          ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul
          (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!.2)))) = some GoldilocksExt5.zero := by
    rw [option_forIn_range_yield_eq_foldl]; decide
  have hbt_fold :
      forIn (m := Option) [0:nvTargets.size] GoldilocksExt5.zero (fun c acc =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.one nvTargets.size)[c]!.mul
          nvTargets[c]!)))) = some GoldilocksExt5.zero := by
    rw [option_forIn_range_yield_eq_foldl, nv_batchedTarget_zero]
  unfold verifyTransparentMultiWith
  rw [Option.isSome_iff_exists]
  refine ⟨(), ?_⟩
  have hg : (nvP.mode != .transparent || !nvP.shapeValid ||
      nvEvalPoint.size != nvP.logNumRows || nvTargets.size != nvP.numCols) = false := by
    have hsh : nvP.shapeValid = true := by decide
    have hsz1 : nvEvalPoint.size = 20 := by simp [nvEvalPoint]
    have hsz2 : nvTargets.size = 20 := by simp [nvTargets]
    rw [hsh, hsz1, hsz2]; rfl
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true]
  rw [Option.bind_eq_bind, nvProof_init, Option.bind_some]
  rw [show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true]
  rw [Option.bind_eq_bind, nvProof_readRoot0, Option.bind_some]
  rw [Option.bind_eq_bind, initWhirChallengerMultiWith_nv, nv_sample_batchGamma, Option.bind_some]
  rw [Option.bind_eq_bind, hbt_fold, Option.bind_some]
  rw [Option.bind_eq_bind, show nvP.oodSamples = 2 from rfl, nv_readOod0, Option.bind_some]
  rw [Option.bind_eq_bind, hcomb, Option.bind_some]
  rw [hcl0_fold, Option.bind_some]
  rw [nv_verifyWhirCore_accepts hsc0 hoods1 hpow0 hqs0 hsh0 hzt6 hrt6,
    Bool.not_true, ite_eq_right Bool.false_ne_true]

/-! ## 6. Non-Opening Proof & Headline `whirForgeTransparent_nonvacuous` -/

theorem nv_dbExtractTransCols_zero (x : Fp5Model) :
    dbExtractTransCols nvDb nvP nvRoot0 0 x = 0 := by
  have h45 : (45 : UInt64).toNat = 45 := rfl
  have hnd0_all : ∀ d ≤ 22, dbExtractMerkleNode nvDb nvRoot0 d 0 = some (nvTag (45 - d.toUInt64)) := by
    intro d; induction d with
    | zero => intro _; rw [dbExtractMerkleNode_zero]; rfl
    | succ d ih =>
      intro hd
      rw [dbExtractMerkleNode_succ, show (0 : Nat) / 2 = 0 from rfl, ih (by omega), Option.bind_some]
      unfold dbMerkleChild
      have hd1 : (d + 1).toUInt64.toNat = d + 1 := nat_toUInt64_toNat_of_lt (by omega)
      have hd0 : d.toUInt64.toNat = d := nat_toUInt64_toNat_of_lt (by omega)
      have hlo : 23 ≤ (45 - (d + 1).toUInt64).toNat := by
        rw [uint64_toNat_sub_of_le (by rw [hd1, h45]; omega), hd1, h45]; omega
      have hhi : (45 - (d + 1).toUInt64).toNat ≤ 44 := by
        rw [uint64_toNat_sub_of_le (by rw [hd1, h45]; omega), hd1, h45]; omega
      have hadd : (45 - (d + 1).toUInt64) + 1 = 45 - d.toUInt64 := by
        apply uint64_eq_of_toNat_eq
        rw [UInt64.toNat_add,
          uint64_toNat_sub_of_le (by rw [hd1, h45]; omega),
          uint64_toNat_sub_of_le (by rw [hd0, h45]; omega),
          hd1, hd0, h45]
        have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega
      have hcomp := nvDb_compress_tag hlo hhi
      rw [hadd] at hcomp
      have hpre := dbPreimage_of_eq nvDb_noCollision hcomp
      rw [show nvY (45 - d.toUInt64) 0 = nvTag (45 - d.toUInt64) from rfl] at hpre
      rw [hpre]; rfl
  unfold dbExtractTransCols
  refine dbExtractBaseCol_eq_zero_of_leaves x fun idx => ?_
  by_cases h0 : idx.val = 0
  · right
    refine ⟨nvLeaf0Bytes, ?_, Array.replicate 20 (Array.replicate 8 Goldilocks.zero), ?_, ?_⟩
    · unfold dbExtractMerkleLeaf
      rw [h0, hnd0_all (nvP.roundLeaves 0) (by decide), Option.bind_some,
        show nvP.mode.leafDomain = .whirLeaf from rfl,
        show (45 : UInt64) - (nvP.roundLeaves 0).toUInt64 = 23 from rfl]
      have hpre := dbPreimage_of_eq nvDb_noCollision nvDb_leaf0
      rw [show nvY 23 0 = nvTag 23 from rfl] at hpre
      rw [hpre]
      simp only [merkleLeafOfOpt, beq_self_eq_true, ↓reduceIte, nvLeaf0BB]
      exact congrArg some (BoundedBytes.toByteArray_ofByteArray _ _)
    · rw [show nvP.numCols = 20 from rfl, show nvP.zkSaltBytes = 0 from rfl]
      exact nv_decodeRound0LeafBytes_zero
    · intro u
      rw [getElem!_pos _ (0 : Fin 20).val (by simp), Array.getElem_replicate,
        getElem!_pos _ u.val (by simp), Array.getElem_replicate]
  · left
    -- For `idx.val > 0`, some ancestor step takes the right child (`zeroDigest`), whose preimage is `none`!
    have hnone : ∀ (d i : Nat), d ≤ 22 → 0 < i → i < 2 ^ d →
        dbExtractMerkleNode nvDb nvRoot0 d i = none ∨
        dbExtractMerkleNode nvDb nvRoot0 d i = some V7Challenger.zeroDigest := by
      intro d; induction d with
      | zero => intro i _ hpos hlt; omega
      | succ d ih =>
        intro i hd hpos hlt
        by_cases hdiv : i / 2 = 0
        · have hi1 : i = 1 := by omega
          subst hi1
          right
          rw [dbExtractMerkleNode_succ, show (1 : Nat) / 2 = 0 from rfl,
            hnd0_all d (by omega), Option.bind_some]
          unfold dbMerkleChild
          have hd1 : (d + 1).toUInt64.toNat = d + 1 := nat_toUInt64_toNat_of_lt (by omega)
          have hd0 : d.toUInt64.toNat = d := nat_toUInt64_toNat_of_lt (by omega)
          have hlo : 23 ≤ (45 - (d + 1).toUInt64).toNat := by
            rw [uint64_toNat_sub_of_le (by rw [hd1, h45]; omega), hd1, h45]; omega
          have hhi : (45 - (d + 1).toUInt64).toNat ≤ 44 := by
            rw [uint64_toNat_sub_of_le (by rw [hd1, h45]; omega), hd1, h45]; omega
          have hadd : (45 - (d + 1).toUInt64) + 1 = 45 - d.toUInt64 := by
            apply uint64_eq_of_toNat_eq
            rw [UInt64.toNat_add,
              uint64_toNat_sub_of_le (by rw [hd1, h45]; omega),
              uint64_toNat_sub_of_le (by rw [hd0, h45]; omega),
              hd1, hd0, h45]
            have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega
          have hcomp := nvDb_compress_tag hlo hhi
          rw [hadd] at hcomp
          have hpre := dbPreimage_of_eq nvDb_noCollision hcomp
          rw [show nvY (45 - d.toUInt64) 0 = nvTag (45 - d.toUInt64) from rfl] at hpre
          rw [hpre]; rfl
        · rw [dbExtractMerkleNode_succ]
          rcases ih (i / 2) (by omega) (by omega) (by omega) with hn | hz
          · rw [hn, Option.bind_none]; exact Or.inl rfl
          · rw [hz, Option.bind_some]; unfold dbMerkleChild
            rw [nvDb_zeroDigest_preimage]; exact Or.inl rfl
    unfold dbExtractMerkleLeaf
    rcases hnone (nvP.roundLeaves 0) idx.val (by decide) (by omega) idx.isLt with hn | hz
    · rw [hn, Option.bind_none]
    · rw [hz, Option.bind_some, nvDb_zeroDigest_preimage]; rfl

theorem nv_noValidOpening :
    ¬ ExistsValidWhirOpeningTransparent nvDb nvP v7JRound0 nvEvalPoint nvTargets nvRoot0 := by
  rintro ⟨v, hvDeg, ⟨B, hBsub, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < v7JRound0.cert.d := by
      have hd := hvDeg 0
      rw [Polynomial.degree_eq_natDegree hne] at hd
      exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, nv_dbExtractTransCols_zero x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hdle : v7JRound0.cert.d ≤ B.card := by
      have hDlt := v7JRound0_ok.1.D_lt
      have hpos : 0 < 2 ^ v7JRound0.cert.κ := Nat.two_pow_pos _
      unfold WhirMCA.WhirCert.D at hDlt
      unfold WhirMCA.WhirCert.d
      omega
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable nvP.logNumRows (0 : Fp5Model[X]))
      (arrayToFinExt5 nvP.logNumRows nvEvalPoint) = 0 := by
    unfold Multilinear.mleEval polyTable
    simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargets[0]! = (1 : Fp5Model) := by
    have : nvTargets[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

/-- **Constructive Non-Vacuity Theorem (`whirForgeTransparent_nonvacuous` — `P0-1`):**
Exhibits concrete `(evalPointArr, targetsArr, proof, D)` at locked `v7JParams .transparent`
satisfying BOTH `¬ DbHasCollision whirObs D` AND `WhirForgeTransparent` (executable
`verifyTransparentMultiWith (whirOracleOfDb D) = true` AND `¬ ExistsValidWhirOpeningTransparent`)! -/
theorem whirForgeTransparent_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) :=
  ⟨nvEvalPoint, nvTargets, nvProof, nvDb, nvDb_noCollision, fun _ =>
    ⟨nvRoot0, by unfold proofRoot0; rw [nvProof_size, nvProof_readRoot0]; rfl,
      by rw [← nvH_eq]; exact nv_verify_accepts, nv_noValidOpening⟩⟩

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparent_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparent_nonvacuous

end Cryptix.CertiWHIR.Qrom
