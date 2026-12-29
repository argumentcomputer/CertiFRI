import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# Constructive Non-Vacuity Witnesses for Direct `WhirForgeTransparent` (`P0-1`)

Closes the non-vacuity requirement of Carbon Pass-3 audit **`P0-1`** for the strengthened
direct `WhirForgeTransparent` predicate (with ZERO `round1EntryClaim`, ZERO `round0TranscriptKeysInDb`,
and ZERO `round0MerkleKeysInDb` wrapper assumptions):

1. **`whirForgeTransparent_nonvacuous`** (exact backwards-compatible signature):
   constructs a concrete collision-free database `nvDb : WhirQromX → Option WhirQromY`
   (`¬ DbHasCollision whirObs nvDb`), `(nvEvalPoint, nvTargets)`, and a `19,940`-byte proof
   `nvProof` at locked `v7JParams .transparent` accepted by executable
   `Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDb nvDb)` with NO valid committed
   transparent opening in `nvDb`.
2. **`whirForgeTransparent_round1_to_term_nonvacuous`** (`P0-1` Round `1..3`/terminal coverage witness):
   constructs a concrete collision-free database `emptyDB` (`¬ DbHasCollision whirObs emptyDB`),
   `(nvEvalPoint, nvTargetsR1)`, and a `19,940`-byte proof `nvProofR1` at locked `v7JParams .transparent`
   where:
   * Executable `verifyTransparentMultiWith (whirOracleOfDb emptyDB)` accepts (`= true`),
   * Round `0` exits with `claimAfter0 = 1 ≠ 0` (and Round `1` step `0` drops the claim `1 ↦ 0`),
   * Every `P₁ ∈ dbRound1JohnsonList emptyDB nvP v7JRound1 zeroDigest` satisfies
     `whirClaimSum wt (polyTable 17 P₁) = 0 ≠ 1` (proving the obsolete Pass-2 `round1EntryClaim`
     assumption is `False` on this run!), AND
   * `WhirForgeTransparent` HOLDS — proving Round `1..3` / terminal forgeries ARE genuinely
     in `WhirForgeTransparent` (not `False`)!

Strict axiom fences `⊆ [propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Concrete Locked Parameters, Tags, Database `nvDb`, and Proof `nvProof` -/

abbrev nvP : WhirParams := Cryptix.CertiWHIR.v7JParams .transparent

def nvEvalPoint : Array GoldilocksExt5 := Array.replicate 20 GoldilocksExt5.zero

def nvTargets : Array GoldilocksExt5 :=
  #[GoldilocksExt5.one, GoldilocksExt5.zero.sub GoldilocksExt5.one] ++
    Array.replicate 18 GoldilocksExt5.zero

/-- Injective tag digest with `w0 = 0` (satisfies `checkPowDigest qpow = true` for all `qpow < 64`). -/
def nvTag (n : UInt64) : Digest64 := ⟨0, n, 0, 0, 0, 0, 0, 0⟩

theorem nvTag_inj {a b : UInt64} (h : nvTag a = nvTag b) : a = b :=
  congrArg Digest64.w1 h

theorem nvTag_ne_zero {n : UInt64} (hn : n ≠ 0) : nvTag n ≠ V7Challenger.zeroDigest := fun h =>
  hn (congrArg Digest64.w1 h)

private theorem uint64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toNat_inj.mp h

private theorem uint64_toNat_sub_of_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem nat_toUInt64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64, UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem absorbMsg_def (r : UInt64) (st : Digest64) (pend : ByteArray) :
    pushDigest64 (pushU64LE ByteArray.empty r) st ++ pend = absorbMsg r st pend := rfl

private theorem list_eraseRepsBy_replicate {α : Type} (beq : α → α → Bool) (a : α)
    (hrefl : beq a a = true) :
    ∀ (m : Nat) (acc : List α),
      List.eraseRepsBy.loop beq a (List.replicate m a) acc = (a :: acc).reverse
  | 0, acc => rfl
  | m + 1, acc => by
    simp only [List.replicate_succ, List.eraseRepsBy.loop, hrefl]
    exact list_eraseRepsBy_replicate beq a hrefl m acc

private theorem byteArray_get!_eq_data {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    bs.get! i = bs.data[i]'hi := by
  cases bs with | mk data => exact getElem!_pos data i hi

private theorem array_append_replicate_push {α : Type} (acc : Array α) (k : Nat) (x : α) :
    (acc ++ Array.replicate k x).push x = acc ++ Array.replicate (k + 1) x := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_push]
    split_ifs with hlt
    · by_cases hi : i < acc.size
      · rw [Array.getElem_append_left hi, Array.getElem_append_left hi]
      · rw [Array.getElem_append_right (by omega), Array.getElem_append_right (by omega)]; simp
    · have hsz : (acc ++ Array.replicate k x).size = acc.size + k := by simp
      rw [Array.getElem_append_right (by omega)]; simp

private theorem array_push_append_replicate {α : Type} (acc : Array α) (k : Nat) (x : α) :
    acc.push x ++ Array.replicate k x = acc ++ Array.replicate (k + 1) x := by
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    by_cases hi : i < acc.size
    · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hi,
        Array.getElem_append_left hi]
    · by_cases heq : i = acc.size
      · subst heq
        rw [Array.getElem_append_left (by simp), Array.getElem_push_eq,
          Array.getElem_append_right (le_refl _)]; simp
      · rw [Array.getElem_append_right (by simp; omega),
          Array.getElem_append_right (by omega)]; simp

private theorem array_replicate_push {α : Type} (k : Nat) (x : α) :
    (Array.replicate k x).push x = Array.replicate (k + 1) x := by
  simpa using array_append_replicate_push #[] k x

private theorem list_forIn_option_fin {α β : Type} {f : α → β → Option (ForInStep β)}
    {l : List α} {init : β} (st : Fin (l.length + 1) → β) (hinit : init = st 0)
    (hstep : ∀ i : Fin l.length,
      f (l[i.val]'i.isLt) (st i.castSucc) = some (ForInStep.yield (st i.succ))) :
    forIn (m := Option) l init f = some (st (Fin.last l.length)) := by
  subst hinit
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have h0 : f a (st 0) = some (ForInStep.yield (st (0 : Fin (a :: tl).length).succ)) := hstep 0
    rw [List.forIn_cons, h0]
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact ih (fun j => st j.succ) (fun i => hstep i.succ)

private theorem list_range_forIn_option_fin {β : Type} {f : Nat → β → Option (ForInStep β)}
    {n : Nat} {init : β} (st : Fin (n + 1) → β) (hinit : init = st 0)
    (hstep : ∀ i : Fin n, f i.val (st i.castSucc) = some (ForInStep.yield (st i.succ))) :
    forIn (m := Option) (List.range n) init f = some (st (Fin.last n)) := by
  have hlen : (List.range n).length = n := List.length_range
  let st' : Fin ((List.range n).length + 1) → β := fun j => st ⟨j.val, by omega⟩
  have h := list_forIn_option_fin (f := f) (l := List.range n) (init := init) st' hinit (fun i => by
    have hi : i.val < n := by omega
    have hget : (List.range n)[i.val]'i.isLt = i.val := List.getElem_range i.isLt
    rw [hget]
    exact hstep ⟨i.val, hi⟩)
  simpa [st', Fin.last, hlen] using h

private theorem list_forIn_id_fin {α β : Type} {f : α → β → Id (ForInStep β)}
    {l : List α} {init : β} (st : Fin (l.length + 1) → β) (hinit : init = st 0)
    (hstep : ∀ i : Fin l.length,
      (f (l[i.val]'i.isLt) (st i.castSucc)).run = ForInStep.yield (st i.succ)) :
    (forIn (m := Id) l init f).run = st (Fin.last l.length) := by
  subst hinit
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have h0 : (f a (st 0)).run = ForInStep.yield (st (0 : Fin (a :: tl).length).succ) := hstep 0
    rw [List.forIn_cons]
    simp only [Id.run_bind, h0]
    exact ih (fun j => st j.succ) (fun i => hstep i.succ)

private theorem list_range_forIn_id_fin {β : Type} {f : Nat → β → Id (ForInStep β)}
    {n : Nat} {init : β} (st : Fin (n + 1) → β) (hinit : init = st 0)
    (hstep : ∀ i : Fin n, (f i.val (st i.castSucc)).run = ForInStep.yield (st i.succ)) :
    (forIn (m := Id) (List.range n) init f).run = st (Fin.last n) := by
  have hlen : (List.range n).length = n := List.length_range
  let st' : Fin ((List.range n).length + 1) → β := fun j => st ⟨j.val, by omega⟩
  have h := list_forIn_id_fin (f := f) (l := List.range n) (init := init) st' hinit (fun i => by
    have hi : i.val < n := by omega
    have hget : (List.range n)[i.val]'i.isLt = i.val := List.getElem_range i.isLt
    rw [hget]
    exact hstep ⟨i.val, hi⟩)
  simpa [st', Fin.last, hlen] using h

private theorem list_forIn_option_append_of_yield {α β : Type}
    (f : α → β → Option (ForInStep β))
    (hyield : ∀ a b r, f a b = some r → ∃ b', r = ForInStep.yield b') :
    ∀ (l1 l2 : List α) (init : β),
      forIn (m := Option) (l1 ++ l2) init f =
        (forIn (m := Option) l1 init f).bind (fun b => forIn (m := Option) l2 b f)
  | [], l2, init => by simp
  | a :: l1, l2, init => by
    simp only [List.cons_append, List.forIn_cons]
    cases hf : f a init with
    | none => rfl
    | some r =>
      obtain ⟨b', rfl⟩ := hyield a init r hf
      exact list_forIn_option_append_of_yield f hyield l1 l2 b'

theorem checkPowDigest_nvTag (n : UInt64) : checkPowDigest 28 (nvTag n) = true := by
  unfold checkPowDigest nvTag; dsimp only; decide

theorem checkPowDigest_zero : checkPowDigest 28 V7Challenger.zeroDigest = true := by
  decide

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

def nvZeroBytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

theorem nvZeroBytes_size (n : Nat) : (nvZeroBytes n).size = n := by
  simp [nvZeroBytes, ByteArray.size]

def nvLeaf0Bytes : ByteArray := nvZeroBytes 1280

theorem nvLeaf0Bytes_size_le : nvLeaf0Bytes.size ≤ whirMaxHashBytes := by
  rw [nvLeaf0Bytes, nvZeroBytes_size]; decide

def nvSeedPreimage : ByteArray :=
  let bs := nvP.encodeSeedHeader
  let bs := nvEvalPoint.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  nvTargets.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs

private theorem foldl_pushBytes_size (arr : Array GoldilocksExt5) (init : ByteArray) :
    (arr.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) init).size =
      init.size + arr.size * 40 := by
  rw [← Array.foldl_toList]
  have h : ∀ (l : List GoldilocksExt5) (b : ByteArray),
      (l.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) b).size = b.size + l.length * 40 := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons x tl ih =>
      intro b
      rw [List.foldl_cons, ih, goldilocksExt5_pushBytes_size]
      simp only [List.length_cons]; omega
  simpa using h arr.toList init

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

/-- Folded coset evaluation point at index `0` after 3 odd-characteristic folds (`7^8 mod p`). -/
def nvFoldedPt : Goldilocks :=
  let p0 := Goldilocks.generator
  let p2 := p0.mul p0
  let p4 := p2.mul p2
  p4.mul p4

/-- Exact `evalUnivariateHorner` value on the all-zero residual polynomial at `nvFoldedPt`
(kept completely abstract so Lean's kernel never unfolds `evalUnivariateHorner`!). -/
def nvFinVal : GoldilocksExt5 :=
  evalUnivariateHorner (Array.replicate 256 GoldilocksExt5.zero) (GoldilocksExt5.embed nvFoldedPt)

private theorem nvFinVal_eq :
    evalUnivariateHorner (Array.replicate 256 GoldilocksExt5.zero) (GoldilocksExt5.embed nvFoldedPt) =
      nvFinVal := rfl

attribute [irreducible] nvFinVal

def nvExt5Bytes (v : GoldilocksExt5) : ByteArray :=
  GoldilocksExt5.pushBytes ByteArray.empty v

theorem nvExt5Bytes_size (v : GoldilocksExt5) : (nvExt5Bytes v).size = 40 := by
  unfold nvExt5Bytes; rw [goldilocksExt5_pushBytes_size]; rfl

/-- Exact 320-byte Round-3 leaf payload: 8 copies of `nvFinVal` (`8 * 40 = 320 B`). -/
def nvLeaf3Bytes : ByteArray :=
  let b := nvExt5Bytes nvFinVal
  let b2 := b ++ b
  let b4 := b2 ++ b2
  b4 ++ b4

theorem nvLeaf3Bytes_size : nvLeaf3Bytes.size = 320 := by
  unfold nvLeaf3Bytes
  simp only [byteArray_size_append_eq, nvExt5Bytes_size]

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

private theorem whirOracleOfDb_hashBytes_none {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hsz : bs.size ≤ whirMaxHashBytes)
    (hnone : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = none) :
    (whirOracleOfDb D).hashBytes dom bs = V7Challenger.zeroDigest := by
  have hbeq : (dom == .whirSqueeze) = false := beq_false_of_ne hdom
  unfold whirOracleOfDb whirOracleOfPreds
  dsimp only
  rw [hbeq, ite_eq_right Bool.false_ne_true, dite_eq_left hsz, hnone]
  rfl

private theorem whirOracleOfDb_compressPair_none {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} (hnone : D (.compress dom l r) = none) :
    (whirOracleOfDb D).compressPair dom l r = V7Challenger.zeroDigest := by
  unfold whirOracleOfDb whirOracleOfPreds; dsimp only; rw [hnone]; rfl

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

/-! ## 3. Symbolic `TwoCursor` Reads on `nvProof` & Zero-Stream Challenger Helpers -/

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

private theorem byteArray_extract_data_getElem {bs : ByteArray} {lo hi i : Nat}
    (h : i < (bs.extract lo hi).data.size) (h2 : lo + i < bs.data.size) :
    (bs.extract lo hi).data[i]'h = bs.data[lo + i]'h2 :=
  ByteArray.getElem_extract (b := bs) (start := lo) (stop := hi) (i := i) h

private theorem byteArray_extract_eq_of_getElem {bs rhs : ByteArray} {lo hi : Nat}
    (hhi : hi ≤ bs.size) (hsz : hi - lo = rhs.size)
    (hget : ∀ i (hi1 : i < rhs.size),
      bs.data[lo + i]'(by change lo + i < bs.size; omega) = rhs.data[i]'hi1) :
    bs.extract lo hi = rhs := by
  apply ByteArray.ext; apply Array.ext
  · change (bs.extract lo hi).size = rhs.size
    rw [ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hlt : i < rhs.size := hi2
    rw [byteArray_extract_data_getElem hi1 (by change lo + i < bs.size; omega)]
    exact hget i hi2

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

/-- Exact challenger state with flushed empty pending buffer whose buffered and squeezed words
are all `0` under `H`. Parameterized by abstract `H` so kernel `isDefEq` on challenger record
projections NEVER unfolds `nvH = whirOracleOfDb nvDb`! -/
def ZeroSqueezeChWith (H : WhirHashOracle) (c : V7Challenger) : Prop :=
  c.pending = ByteArray.empty ∧
  c.absorbDomain = .whirAbsorb ∧
  c.squeezeDomain = .whirSqueeze ∧
  (∀ i (hi : i < c.outWords.size), c.outWords[i]'hi = 0) ∧
  (∀ ctr : UInt64, H.hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr) =
    V7Challenger.zeroDigest)

abbrev ZeroSqueezeCh (c : V7Challenger) : Prop := ZeroSqueezeChWith nvH c

private theorem zeroSqueezeChWith_mk {H : WhirHashOracle} {r : UInt64} {st : Digest64}
    (hsqz : ∀ ctr : UInt64, H.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      V7Challenger.zeroDigest) :
    ZeroSqueezeChWith H
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := st, round := r, pending := ByteArray.empty, squeezeCtr := 0,
        outWords := #[], outPos := 8 } :=
  ⟨rfl, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), hsqz⟩

private theorem zeroSqueezeChWith_of_flush {H : WhirHashOracle} {c : V7Challenger}
    {r : UInt64} {st : Digest64}
    (hdom : c.absorbDomain = .whirAbsorb) (hsdom : c.squeezeDomain = .whirSqueeze)
    (hsqz : ∀ ctr : UInt64, H.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      V7Challenger.zeroDigest) :
    ZeroSqueezeChWith H
      { c with
        state := st, round := r, pending := ByteArray.empty, squeezeCtr := 0,
        outWords := #[], outPos := 8 } :=
  ⟨rfl, hdom, hsdom, fun _ hi => absurd hi (Nat.not_lt_zero _), hsqz⟩

theorem chFlushWith_of_pending_empty {H : WhirHashOracle} {c : V7Challenger}
    (hp : c.pending = ByteArray.empty) : chFlushWith H c = c := by
  unfold chFlushWith; simp [hp]

private theorem chFlushWith_of_hash_update {H : WhirHashOracle} {c : V7Challenger}
    {stNext : Digest64} (hdom : c.absorbDomain = .whirAbsorb)
    (hne : c.pending.size ≠ 0)
    (hhash : H.hashBytes .whirAbsorb (absorbMsg (c.round + 1) c.state c.pending) = stNext) :
    chFlushWith H c =
      { c with
        state := stNext, round := c.round + 1,
        pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } := by
  have hbeq : (c.pending.size == 0) = false := beq_false_of_ne hne
  unfold chFlushWith
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hdom]
  rw [absorbMsg_def, hhash]

private theorem chFlushWith_of_hash {H : WhirHashOracle} {c : V7Challenger}
    {r : UInt64} {stPrev stNext : Digest64} {pend : ByteArray}
    (hhash : H.hashBytes .whirAbsorb (absorbMsg r stPrev pend) = stNext)
    (hdom : c.absorbDomain = .whirAbsorb) (hsdom : c.squeezeDomain = .whirSqueeze)
    (hr : c.round + 1 = r) (hst : c.state = stPrev) (hp : c.pending = pend)
    (hne : pend.size ≠ 0) :
    chFlushWith H c =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := stNext, round := r, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
  have h := chFlushWith_of_hash_update (stNext := stNext) hdom
    (by rw [hp]; exact hne) (by rw [hr, hst, hp]; exact hhash)
  rw [h]; cases c; simp only at hdom hsdom hr; simp only [hdom, hsdom, hr]

private theorem initWhirChallengerMultiWith_of_hash {H : WhirHashOracle} {p : WhirParams}
    {ep tg : Array GoldilocksExt5} {seedPre seedBytes : ByteArray} {dSeed st0 : Digest64}
    (hseed : H.hashBytes .whirTranscriptInit seedPre = dSeed)
    (habs : H.hashBytes .whirAbsorb (absorbMsg 0 V7Challenger.zeroDigest seedBytes) = st0)
    (hpre : tg.foldl (fun acc x => GoldilocksExt5.pushBytes acc x)
      (ep.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) p.encodeSeedHeader) = seedPre)
    (hsb : pushDigest64 ByteArray.empty dSeed = seedBytes) :
    initWhirChallengerMultiWith H p ep tg =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := st0, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
  unfold initWhirChallengerMultiWith chInitWith
  dsimp only
  rw [hpre, hseed, hsb, absorbMsg_def, habs]

private theorem checkRoundPowWith_of_step {H : WhirHashOracle} {cur cur1 : TwoCursor}
    {ch cFl : V7Challenger} {nonce : Goldilocks} {d : Digest64} {qpow : Nat}
    (hq : (qpow == 0) = false)
    (hrb : cur.readFrontBase = some (cur1, nonce))
    (hpd : powDigestWith H ch nonce = (cFl, d))
    (hchk : checkPowDigest qpow d = true) :
    checkRoundPowWith H cur ch qpow = some (cur1, cFl.observeDigest64 d) := by
  unfold checkRoundPowWith
  simp only [hq, Bool.false_eq_true, ↓reduceIte, hrb, Option.bind_eq_bind, Option.bind_some,
    hpd, hchk, Bool.not_true]

private theorem powDigestWith_of_hash {H : WhirHashOracle} {c cFl : V7Challenger}
    {nonce : Goldilocks} {nval : UInt64} {st d : Digest64}
    (hhash : H.hashBytes .whirPow (powMsg nval st) = d)
    (hfl : chFlushWith H c = cFl) (hval : nonce.val = nval) (hst : cFl.state = st) :
    powDigestWith H c nonce = (cFl, d) := by
  unfold powDigestWith; rw [hfl]; dsimp only
  change (cFl, H.hashBytes .whirPow (powMsg nonce.val cFl.state)) = _
  rw [hval, hst, hhash]

private theorem chSampleU64With_of_lt {H : WhirHashOracle} {c : V7Challenger} {w : UInt64}
    (hp : c.pending = ByteArray.empty) (hlt : c.outPos < c.outWords.size)
    (hw : c.outWords[c.outPos]'hlt = w) :
    chSampleU64With H c = ({ c with outPos := c.outPos + 1 }, w) := by
  unfold chSampleU64With
  rw [chFlushWith_of_pending_empty hp, dite_eq_left hlt, hw]

private theorem chSampleU64With_of_ge {H : WhirHashOracle} {c c1 : V7Challenger}
    {words : Array UInt64}
    (hp : c.pending = ByteArray.empty) (hge : ¬ c.outPos < c.outWords.size)
    (hsq : chSqueezeBlockWith H c = (c1, words)) :
    chSampleU64With H c = ({ c1 with outPos := 1 }, words.getD 0 0) := by
  unfold chSampleU64With
  rw [chFlushWith_of_pending_empty hp, dite_eq_right hge]
  dsimp only
  rw [hsq]

private theorem pushU64LE_pushDigest64_eq_squeezeMsg (r : UInt64) (st : Digest64) (ctr : UInt64) :
    pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r) st) ctr = squeezeMsg r st ctr := rfl

private theorem digest64Words_zeroDigest_get (i : Nat)
    (hi : i < (digest64Words V7Challenger.zeroDigest).size) :
    (digest64Words V7Challenger.zeroDigest)[i]'hi = 0 := by
  have h8 : i < 8 := hi
  match i, h8 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem chSampleU64With_of_zeroSqueeze_gen (H : WhirHashOracle) {c : V7Challenger}
    (hp : c.pending = ByteArray.empty) (hs : c.squeezeDomain = .whirSqueeze)
    (hw : ∀ i (hi : i < c.outWords.size), c.outWords[i]'hi = 0)
    (hsqz : ∀ ctr : UInt64, H.hashBytes .whirSqueeze (squeezeMsg c.round c.state ctr) =
      V7Challenger.zeroDigest) :
    ∃ c', chSampleU64With H c = (c', 0) ∧
      c'.pending = ByteArray.empty ∧ c'.absorbDomain = c.absorbDomain ∧
      c'.squeezeDomain = .whirSqueeze ∧
      (∀ i (hi : i < c'.outWords.size), c'.outWords[i]'hi = 0) ∧
      c'.round = c.round ∧ c'.state = c.state := by
  by_cases hlt : c.outPos < c.outWords.size
  · refine ⟨{ c with outPos := c.outPos + 1 }, ?_, hp, rfl, hs, hw, rfl, rfl⟩
    unfold chSampleU64With
    rw [chFlushWith_of_pending_empty hp, dite_eq_left hlt]
    exact Prod.ext rfl (hw c.outPos hlt)
  · refine ⟨{ c with
        squeezeCtr := c.squeezeCtr + 1
        outWords := digest64Words V7Challenger.zeroDigest
        outPos := 1 },
      ?_, hp, rfl, hs, digest64Words_zeroDigest_get, rfl, rfl⟩
    have hsq : chSqueezeBlockWith H c =
        ({ c with
           squeezeCtr := c.squeezeCtr + 1
           outWords := digest64Words V7Challenger.zeroDigest
           outPos := 0 },
         digest64Words V7Challenger.zeroDigest) := by
      unfold chSqueezeBlockWith
      rw [chFlushWith_of_pending_empty hp]
      dsimp only
      rw [hs, pushU64LE_pushDigest64_eq_squeezeMsg, hsqz c.squeezeCtr]
    unfold chSampleU64With
    rw [chFlushWith_of_pending_empty hp, dite_eq_right hlt]
    dsimp only
    rw [hsq]; rfl

theorem chSampleU64With_of_zeroSqueeze {H : WhirHashOracle} {c : V7Challenger}
    (hz : ZeroSqueezeChWith H c) :
    ∃ c', chSampleU64With H c = (c', 0) ∧ ZeroSqueezeChWith H c' ∧
      c'.round = c.round ∧ c'.state = c.state := by
  obtain ⟨hp, ha, hs, hw, hsqz⟩ := hz
  obtain ⟨c', h1, hp', ha', hs', hw', hr', hst'⟩ :=
    chSampleU64With_of_zeroSqueeze_gen H hp hs hw hsqz
  exact ⟨c', h1, ⟨hp', ha'.trans ha, hs', hw', by rw [hr', hst']; exact hsqz⟩, hr', hst'⟩

private theorem chSampleBaseAuxWith_succ (H : WhirHashOracle) (n : Nat) (c : V7Challenger) :
    chSampleBaseAuxWith H (n + 1) c =
      let (c', w) := chSampleU64With H c
      match Goldilocks.ofCanonical? w with
      | some x => (c', some x)
      | none => chSampleBaseAuxWith H n c' := rfl

private theorem chSampleBaseAuxWith_sampleFuel_of_some {H : WhirHashOracle} {c c' : V7Challenger}
    {w : UInt64} {x : Goldilocks}
    (h1 : chSampleU64With H c = (c', w)) (h2 : Goldilocks.ofCanonical? w = some x) :
    chSampleBaseAuxWith H sampleFuel c = (c', some x) := by
  rw [show sampleFuel = 63 + 1 from rfl, chSampleBaseAuxWith_succ, h1]
  dsimp only
  rw [h2]

theorem sampleBase_of_zeroSqueeze {H : WhirHashOracle} {c : V7Challenger}
    (hz : ZeroSqueezeChWith H c) :
    ∃ c', chSampleBaseAuxWith H sampleFuel c = (c', some Goldilocks.zero) ∧
      ZeroSqueezeChWith H c' ∧ c'.round = c.round ∧ c'.state = c.state := by
  obtain ⟨c', hc', hz', hr, hs⟩ := chSampleU64With_of_zeroSqueeze hz
  have h0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  exact ⟨c', chSampleBaseAuxWith_sampleFuel_of_some hc' h0, hz', hr, hs⟩

private theorem sampleChallengeExt5With_of_five {H : WhirHashOracle}
    {c c1 c2 c3 c4 c5 : V7Challenger} {x0 x1 x2 x3 x4 : Goldilocks}
    (h1 : chSampleBaseAuxWith H sampleFuel c = (c1, some x0))
    (h2 : chSampleBaseAuxWith H sampleFuel c1 = (c2, some x1))
    (h3 : chSampleBaseAuxWith H sampleFuel c2 = (c3, some x2))
    (h4 : chSampleBaseAuxWith H sampleFuel c3 = (c4, some x3))
    (h5 : chSampleBaseAuxWith H sampleFuel c4 = (c5, some x4)) :
    sampleChallengeExt5With H c = some (c5, ⟨x0, x1, x2, x3, x4⟩) := by
  unfold sampleChallengeExt5With chSampleExt5AuxWith
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [h3]; dsimp only
  rw [h4]; dsimp only
  rw [h5]

theorem sampleChallengeExt5With_of_zeroSqueeze {H : WhirHashOracle} {c : V7Challenger}
    (hz : ZeroSqueezeChWith H c) :
    ∃ c', sampleChallengeExt5With H c = some (c', GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith H c' ∧ c'.round = c.round ∧ c'.state = c.state := by
  obtain ⟨c1, h1, hz1, hr1, hs1⟩ := sampleBase_of_zeroSqueeze hz
  obtain ⟨c2, h2, hz2, hr2, hs2⟩ := sampleBase_of_zeroSqueeze hz1
  obtain ⟨c3, h3, hz3, hr3, hs3⟩ := sampleBase_of_zeroSqueeze hz2
  obtain ⟨c4, h4, hz4, hr4, hs4⟩ := sampleBase_of_zeroSqueeze hz3
  obtain ⟨c5, h5, hz5, hr5, hs5⟩ := sampleBase_of_zeroSqueeze hz4
  exact ⟨c5, sampleChallengeExt5With_of_five h1 h2 h3 h4 h5, hz5,
    by rw [hr5, hr4, hr3, hr2, hr1], by rw [hs5, hs4, hs3, hs2, hs1]⟩

private theorem foldl_zero_u64_push {α : Type} (step : α → α × UInt64) (P : α → Prop)
    (hstep : ∀ s, P s → ∃ s', step s = (s', 0) ∧ P s') (mask : UInt64) :
    ∀ (k : Nat) (acc : Array Nat) (s : α), P s →
      ∃ s',
        (List.range k).foldl (fun (st : α × Array Nat) _ =>
          let (next, w) := step st.1
          (next, st.2.push (w &&& mask).toNat)) (s, acc) =
          (s', acc ++ Array.replicate k 0) ∧ P s' := by
  have h0m : ((0 : UInt64) &&& mask).toNat = 0 := by rw [UInt64.zero_and]; rfl
  intro k
  induction k with
  | zero => intro acc s hs; exact ⟨s, by simp, hs⟩
  | succ k ih =>
    intro acc s hs
    obtain ⟨s1, hrec, hs1⟩ := ih acc s hs
    obtain ⟨s2, h2, hs2⟩ := hstep s1 hs1
    refine ⟨s2, ?_, hs2⟩
    rw [List.range_succ, List.foldl_append, hrec, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [h2]
    dsimp only
    rw [h0m]
    exact Prod.ext rfl (array_append_replicate_push acc k 0)

private theorem sampleQueryIndicesWith_loop_zero {H : WhirHashOracle}
    (k : Nat) (acc : Array Nat) (c : V7Challenger) (mask : UInt64)
    (hz : ZeroSqueezeChWith H c) :
    ∃ c',
      (List.range k).foldl (fun (st : V7Challenger × Array Nat) _ =>
        let (next, w) := chSampleU64With H st.1
        (next, st.2.push (w &&& mask).toNat)) (c, acc) =
        (c', acc ++ Array.replicate k 0) ∧
      ZeroSqueezeChWith H c' ∧ c'.round = c.round ∧ c'.state = c.state := by
  obtain ⟨c', h1, hz', hr', hs'⟩ :=
    foldl_zero_u64_push (chSampleU64With H)
      (fun s => ZeroSqueezeChWith H s ∧ s.round = c.round ∧ s.state = c.state)
      (fun s ⟨hzs, hrs, hss⟩ => by
        obtain ⟨s', h, hzs', hrs', hss'⟩ := chSampleU64With_of_zeroSqueeze hzs
        exact ⟨s', h, hzs', hrs'.trans hrs, hss'.trans hss⟩)
      mask k acc c ⟨hz, rfl, rfl⟩
  exact ⟨c', h1, hz', hr', hs'⟩

theorem sampleQueryIndicesWith_of_zeroSqueeze {H : WhirHashOracle} {c : V7Challenger}
    (hz : ZeroSqueezeChWith H c)
    {logLeaves count : Nat} (hl : logLeaves < 64) :
    ∃ c', sampleQueryIndicesWith H c logLeaves count = some (c', Array.replicate count 0) ∧
      ZeroSqueezeChWith H c' ∧ c'.round = c.round ∧ c'.state = c.state := by
  unfold sampleQueryIndicesWith
  have hge : ¬ (logLeaves ≥ 64) := by omega
  rw [ite_eq_right hge]
  set mask : UInt64 := if logLeaves == 0 then 0 else (1 <<< logLeaves.toUInt64) - 1
  obtain ⟨c', hloop, hz', hr', hs'⟩ :=
    sampleQueryIndicesWith_loop_zero count (Array.mkEmpty count) c mask hz
  refine ⟨c', ?_, hz', hr', hs'⟩
  have hfor : (Id.run do
      let mut cur := c
      let mut out := Array.mkEmpty count
      for _ in [0:count] do
        let (next, w) := chSampleU64With H cur
        cur := next
        out := out.push (w &&& mask).toNat
      return some (cur, out)) =
    some ((List.range count).foldl (fun (st : V7Challenger × Array Nat) _ =>
      let (next, w) := chSampleU64With H st.1
      (next, st.2.push (w &&& mask).toNat)) (c, Array.mkEmpty count)) := by
    change some ((forIn (m := Id) [0:count] (c, Array.mkEmpty count) (fun _ st =>
      let (next, w) := chSampleU64With H st.1
      pure (ForInStep.yield (next, st.2.push (w &&& mask).toNat)))).run) = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl]
  rw [hfor, hloop]
  simp [Array.mkEmpty_eq]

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

private theorem byteArray_empty_append_nv (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext; apply Array.ext <;> simp

private theorem chSqueezeBlockWith_of_hash {H : WhirHashOracle} {c : V7Challenger}
    {r ctr : UInt64} {st d : Digest64}
    (hd : H.hashBytes .whirSqueeze (squeezeMsg r st ctr) = d)
    (hp : c.pending = ByteArray.empty) (hs : c.squeezeDomain = .whirSqueeze)
    (hr : c.round = r) (hst : c.state = st) (hctr : c.squeezeCtr = ctr) :
    chSqueezeBlockWith H c =
      ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := digest64Words d, outPos := 0 },
        digest64Words d) := by
  unfold chSqueezeBlockWith
  rw [chFlushWith_of_pending_empty hp]
  dsimp only
  rw [hs, pushU64LE_pushDigest64_eq_squeezeMsg, hr, hst, hctr, hd]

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

theorem nv_powersExt5_one (n : Nat) :
    powersExt5 GoldilocksExt5.one n = Array.replicate n GoldilocksExt5.one := by
  unfold powersExt5
  have hmul : GoldilocksExt5.one.mul GoldilocksExt5.one = GoldilocksExt5.one := by decide
  have hfor : ∀ k (acc : Array GoldilocksExt5),
      (List.range k).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) _ =>
        (st.1.push st.2, st.2.mul GoldilocksExt5.one)) (acc, GoldilocksExt5.one) =
      (acc ++ Array.replicate k GoldilocksExt5.one, GoldilocksExt5.one) := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      dsimp only; rw [hmul]
      exact Prod.ext (array_append_replicate_push acc k GoldilocksExt5.one) rfl
  change ((forIn (m := Id) [0:n] (Array.mkEmpty n, GoldilocksExt5.one) (fun _ st =>
    pure (ForInStep.yield (st.1.push st.2, st.2.mul GoldilocksExt5.one)))).run).1 = _
  rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl, hfor]
  simp [Array.mkEmpty_eq]

theorem nv_powersExt5_zero (n : Nat) :
    powersExt5 GoldilocksExt5.zero (n + 1) =
      #[GoldilocksExt5.one] ++ Array.replicate n GoldilocksExt5.zero := by
  unfold powersExt5
  have hm10 : GoldilocksExt5.one.mul GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
  have hm00 : GoldilocksExt5.zero.mul GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
  have hforZ : ∀ k (acc : Array GoldilocksExt5),
      (List.range k).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) _ =>
        (st.1.push st.2, st.2.mul GoldilocksExt5.zero)) (acc, GoldilocksExt5.zero) =
      (acc ++ Array.replicate k GoldilocksExt5.zero, GoldilocksExt5.zero) := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      dsimp only; rw [hm00]
      exact Prod.ext (array_append_replicate_push acc k GoldilocksExt5.zero) rfl
  change ((forIn (m := Id) [0:n + 1] (Array.mkEmpty (n + 1), GoldilocksExt5.one) (fun _ st =>
    pure (ForInStep.yield (st.1.push st.2, st.2.mul GoldilocksExt5.zero)))).run).1 = _
  rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl, List.range_succ_eq_map,
    List.foldl_cons, List.foldl_map]
  dsimp only; rw [hm10, hforZ]
  simp [Array.mkEmpty_eq]

private theorem nv_zero_add : GoldilocksExt5.zero.add GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
private theorem nv_zero_mul (x : GoldilocksExt5) : GoldilocksExt5.zero.mul x = GoldilocksExt5.zero := by
  apply goldilocksExt5_toModel_injective
  change GoldilocksExt5.toModel (0 * x) = GoldilocksExt5.toModel 0
  rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_zero, zero_mul]
private theorem nv_mul_zero (x : GoldilocksExt5) : x.mul GoldilocksExt5.zero = GoldilocksExt5.zero := by
  apply goldilocksExt5_toModel_injective
  change GoldilocksExt5.toModel (x * 0) = GoldilocksExt5.toModel 0
  rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_zero, mul_zero]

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

theorem nv_decodeBaseColsLeaf_zero (c l : Nat) :
    decodeBaseColsLeaf (nvZeroBytes (c * l * 8)) c l =
      some (Array.replicate c (Array.replicate l Goldilocks.zero)) := by
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  have hw0 : ∀ off, off + 8 ≤ c * l * 8 → TwoCursor.getU64LE (nvZeroBytes (c * l * 8)) off = 0 := by
    intro off hoff
    unfold TwoCursor.getU64LE LittleEndian.word64
    have hb : ∀ j < 8, LittleEndian.byteOrZero (nvZeroBytes (c * l * 8)) (off + j) = 0 := fun j hj => by
      unfold LittleEndian.byteOrZero
      rw [dite_eq_left (by rw [nvZeroBytes_size]; omega)]
      change (Array.replicate (c * l * 8) 0)[off + j]'(by simp; omega) = 0
      exact Array.getElem_replicate _
    have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    decide
  unfold decodeBaseColsLeaf
  simp only [nvZeroBytes_size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin (c + 1) => (Array.replicate i.val (Array.replicate l Goldilocks.zero), i.val * (l * 8)))]
  · simp
  · simp
  · intro i
    dsimp only
    rw [list_range_forIn_option_fin
      (fun j : Fin (l + 1) => (i.val * (l * 8) + j.val * 8, Array.replicate j.val Goldilocks.zero))]
    · simp only [Fin.last, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext (array_replicate_push i.val (Array.replicate l Goldilocks.zero))
          (by change i.val * (l * 8) + l * 8 = (i.val + 1) * (l * 8); ring))
    · simp
    · intro j
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hoff : i.val * (l * 8) + j.val * 8 + 8 ≤ c * l * 8 := by
        have hi : i.val + 1 ≤ c := i.isLt
        have hj : j.val + 1 ≤ l := j.isLt
        nlinarith
      rw [hw0 _ hoff, hc0]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext (by omega) (array_replicate_push j.val Goldilocks.zero))

theorem nv_decodeExt5Leaf_zero (l : Nat) :
    decodeExt5Leaf (nvZeroBytes (l * 40)) l = some (Array.replicate l GoldilocksExt5.zero) := by
  have hof : ∀ off, off + 40 ≤ l * 40 →
      GoldilocksExt5.ofBytesAt? (nvZeroBytes (l * 40)) off = some GoldilocksExt5.zero := by
    intro off hoff
    unfold GoldilocksExt5.ofBytesAt?
    have hsz : off + 40 ≤ (nvZeroBytes (l * 40)).size := by rw [nvZeroBytes_size]; omega
    rw [ite_eq_left hsz]
    have hb_zero : ∀ j < 40, (nvZeroBytes (l * 40)).get! (off + j) = 0 := fun j hj => by
      rw [byteArray_get!_eq_data (by rw [nvZeroBytes_size]; omega)]
      simp [nvZeroBytes]
    have hword : ∀ (k : Nat), k + 8 ≤ 40 →
        let b (j : Nat) : UInt64 := ((nvZeroBytes (l * 40)).get! (off + k + j)).toUInt64
        b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
          (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56) = 0 := fun k hk => by
      dsimp only
      have h0 := hb_zero (k + 0) (by omega)
      have h1 := hb_zero (k + 1) (by omega)
      have h2 := hb_zero (k + 2) (by omega)
      have h3 := hb_zero (k + 3) (by omega)
      have h4 := hb_zero (k + 4) (by omega)
      have h5 := hb_zero (k + 5) (by omega)
      have h6 := hb_zero (k + 6) (by omega)
      have h7 := hb_zero (k + 7) (by omega)
      simp only [Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]; decide
    have hw0 : ((nvZeroBytes (l * 40)).get! (off + 0)).toUInt64 |||
        (((nvZeroBytes (l * 40)).get! (off + 1)).toUInt64 <<< 8) |||
        (((nvZeroBytes (l * 40)).get! (off + 2)).toUInt64 <<< 16) |||
        (((nvZeroBytes (l * 40)).get! (off + 3)).toUInt64 <<< 24) |||
        (((nvZeroBytes (l * 40)).get! (off + 4)).toUInt64 <<< 32) |||
        (((nvZeroBytes (l * 40)).get! (off + 5)).toUInt64 <<< 40) |||
        (((nvZeroBytes (l * 40)).get! (off + 6)).toUInt64 <<< 48) |||
        (((nvZeroBytes (l * 40)).get! (off + 7)).toUInt64 <<< 56) = 0 := by
      have h := hword 0 (by omega); simpa only [Nat.add_zero] using h
    have hw1 := hword 8 (by omega)
    have hw2 := hword 16 (by omega)
    have hw3 := hword 24 (by omega)
    have hw4 := hword 32 (by omega)
    dsimp only; rw [hw0, hw1, hw2, hw3, hw4]; decide
  unfold decodeExt5Leaf
  simp only [nvZeroBytes_size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin (l + 1) => (Array.replicate i.val GoldilocksExt5.zero, i.val * 40))]
  · simp
  · simp
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [hof (i.val * 40) (by have := i.isLt; omega)]
    simp only [Option.pure_def]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (array_replicate_push i.val GoldilocksExt5.zero) (by omega))

private theorem u64_of_le_bytes (w : UInt64) :
    let b0 := w.toUInt8.toUInt64
    let b1 := (w >>> 8).toUInt8.toUInt64
    let b2 := (w >>> 16).toUInt8.toUInt64
    let b3 := (w >>> 24).toUInt8.toUInt64
    let b4 := (w >>> 32).toUInt8.toUInt64
    let b5 := (w >>> 40).toUInt8.toUInt64
    let b6 := (w >>> 48).toUInt8.toUInt64
    let b7 := (w >>> 56).toUInt8.toUInt64
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
      (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getElem_or,
    BitVec.getElem_setWidth]
  have hdt : ∀ a b : Nat, a < b → decide (a < b) = true := fun _ _ h => decide_eq_true h
  have hdf : ∀ a b : Nat, b ≤ a → decide (a < b) = false := fun _ _ h => decide_eq_false (Nat.not_lt.mpr h)
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [hdt i 8 h, hdt i 16 (by omega), hdt i 24 (by omega), hdt i 32 (by omega),
      hdt i 40 (by omega), hdt i 48 (by omega), hdt i 56 (by omega), BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 h1, hdt (i - 8) 8 (by omega), hdt i 16 h2, hdt i 24 (by omega),
      hdt i 32 (by omega), hdt i 40 (by omega), hdt i 48 (by omega), hdt i 56 (by omega),
      show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 (by omega), hdf (i - 8) 8 (by omega), hdf i 16 h1, hdt (i - 16) 8 (by omega),
      hdt i 24 h2, hdt i 32 (by omega), hdt i 40 (by omega), hdt i 48 (by omega),
      hdt i 56 (by omega), show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 (by omega), hdf (i - 8) 8 (by omega), hdf i 16 (by omega), hdf (i - 16) 8 (by omega),
      hdf i 24 h1, hdt (i - 24) 8 (by omega), hdt i 32 h2, hdt i 40 (by omega),
      hdt i 48 (by omega), hdt i 56 (by omega), show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 (by omega), hdf (i - 8) 8 (by omega), hdf i 16 (by omega), hdf (i - 16) 8 (by omega),
      hdf i 24 (by omega), hdf (i - 24) 8 (by omega), hdf i 32 h1, hdt (i - 32) 8 (by omega),
      hdt i 40 h2, hdt i 48 (by omega), hdt i 56 (by omega), show 32 + (i - 32) = i by omega,
      BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 (by omega), hdf (i - 8) 8 (by omega), hdf i 16 (by omega), hdf (i - 16) 8 (by omega),
      hdf i 24 (by omega), hdf (i - 24) 8 (by omega), hdf i 32 (by omega), hdf (i - 32) 8 (by omega),
      hdf i 40 h1, hdt (i - 40) 8 (by omega), hdt i 48 h2, hdt i 56 (by omega),
      show 40 + (i - 40) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 (by omega), hdf (i - 8) 8 (by omega), hdf i 16 (by omega), hdf (i - 16) 8 (by omega),
      hdf i 24 (by omega), hdf (i - 24) 8 (by omega), hdf i 32 (by omega), hdf (i - 32) 8 (by omega),
      hdf i 40 (by omega), hdf (i - 40) 8 (by omega), hdf i 48 h1, hdt (i - 48) 8 (by omega),
      hdt i 56 h2, show 48 + (i - 48) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [hdf i 8 (by omega), hdf (i - 8) 8 (by omega), hdf i 16 (by omega), hdf (i - 16) 8 (by omega),
      hdf i 24 (by omega), hdf (i - 24) 8 (by omega), hdf i 32 (by omega), hdf (i - 32) 8 (by omega),
      hdf i 40 (by omega), hdf (i - 40) 8 (by omega), hdf i 48 (by omega), hdf (i - 48) 8 (by omega),
      hdf i 56 h1, hdt (i - 56) 8 (by omega), show 56 + (i - 56) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem goldilocks_pushBytes_get! (bs : ByteArray) (a : Goldilocks) :
    let out := a.pushBytes bs
    (∀ j < bs.size, out.get! j = bs.get! j) ∧
    out.get! (bs.size + 0) = a.val.toUInt8 ∧
    out.get! (bs.size + 1) = (a.val >>> 8).toUInt8 ∧
    out.get! (bs.size + 2) = (a.val >>> 16).toUInt8 ∧
    out.get! (bs.size + 3) = (a.val >>> 24).toUInt8 ∧
    out.get! (bs.size + 4) = (a.val >>> 32).toUInt8 ∧
    out.get! (bs.size + 5) = (a.val >>> 40).toUInt8 ∧
    out.get! (bs.size + 6) = (a.val >>> 48).toUInt8 ∧
    out.get! (bs.size + 7) = (a.val >>> 56).toUInt8 := by
  have hpush_lt : ∀ (b : ByteArray) (v : UInt8) (j : Nat), j < b.size → (b.push v).get! j = b.get! j := by
    intro b v j hj
    rw [byteArray_get!_eq_data (by simp [ByteArray.size_push]; omega),
      byteArray_get!_eq_data hj]
    exact Array.getElem_push_lt hj
  have hpush_eq : ∀ (b : ByteArray) (v : UInt8), (b.push v).get! b.size = v := by
    intro b v
    rw [byteArray_get!_eq_data (by simp [ByteArray.size_push])]
    exact Array.getElem_push_eq
  unfold Goldilocks.pushBytes
  dsimp only
  set p0 := bs.push a.val.toUInt8
  set p1 := p0.push (a.val >>> 8).toUInt8
  set p2 := p1.push (a.val >>> 16).toUInt8
  set p3 := p2.push (a.val >>> 24).toUInt8
  set p4 := p3.push (a.val >>> 32).toUInt8
  set p5 := p4.push (a.val >>> 40).toUInt8
  set p6 := p5.push (a.val >>> 48).toUInt8
  have hs0 : p0.size = bs.size + 1 := ByteArray.size_push ..
  have hs1 : p1.size = bs.size + 2 := by rw [ByteArray.size_push, hs0]
  have hs2 : p2.size = bs.size + 3 := by rw [ByteArray.size_push, hs1]
  have hs3 : p3.size = bs.size + 4 := by rw [ByteArray.size_push, hs2]
  have hs4 : p4.size = bs.size + 5 := by rw [ByteArray.size_push, hs3]
  have hs5 : p5.size = bs.size + 6 := by rw [ByteArray.size_push, hs4]
  have hs6 : p6.size = bs.size + 7 := by rw [ByteArray.size_push, hs5]
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpush_lt p6 _ j (by omega), hpush_lt p5 _ j (by omega), hpush_lt p4 _ j (by omega),
      hpush_lt p3 _ j (by omega), hpush_lt p2 _ j (by omega), hpush_lt p1 _ j (by omega),
      hpush_lt p0 _ j (by omega), hpush_lt bs _ j hj]
  · rw [hpush_lt p6 _ _ (by omega), hpush_lt p5 _ _ (by omega), hpush_lt p4 _ _ (by omega),
      hpush_lt p3 _ _ (by omega), hpush_lt p2 _ _ (by omega), hpush_lt p1 _ _ (by omega),
      hpush_lt p0 _ _ (by omega), Nat.add_zero]
    exact hpush_eq bs a.val.toUInt8
  · rw [hpush_lt p6 _ _ (by omega), hpush_lt p5 _ _ (by omega), hpush_lt p4 _ _ (by omega),
      hpush_lt p3 _ _ (by omega), hpush_lt p2 _ _ (by omega), hpush_lt p1 _ _ (by omega), ← hs0]
    exact hpush_eq p0 (a.val >>> 8).toUInt8
  · rw [hpush_lt p6 _ _ (by omega), hpush_lt p5 _ _ (by omega), hpush_lt p4 _ _ (by omega),
      hpush_lt p3 _ _ (by omega), hpush_lt p2 _ _ (by omega), ← hs1]
    exact hpush_eq p1 (a.val >>> 16).toUInt8
  · rw [hpush_lt p6 _ _ (by omega), hpush_lt p5 _ _ (by omega), hpush_lt p4 _ _ (by omega),
      hpush_lt p3 _ _ (by omega), ← hs2]
    exact hpush_eq p2 (a.val >>> 24).toUInt8
  · rw [hpush_lt p6 _ _ (by omega), hpush_lt p5 _ _ (by omega), hpush_lt p4 _ _ (by omega), ← hs3]
    exact hpush_eq p3 (a.val >>> 32).toUInt8
  · rw [hpush_lt p6 _ _ (by omega), hpush_lt p5 _ _ (by omega), ← hs4]
    exact hpush_eq p4 (a.val >>> 40).toUInt8
  · rw [hpush_lt p6 _ _ (by omega), ← hs5]
    exact hpush_eq p5 (a.val >>> 48).toUInt8
  · rw [← hs6]
    exact hpush_eq p6 (a.val >>> 56).toUInt8

private theorem goldilocksExt5_ofBytesAt?_of_slice (bs : ByteArray) (off : Nat) (v : GoldilocksExt5)
    (hle : off + 40 ≤ bs.size)
    (hslice : ∀ j < 40, bs.get! (off + j) = (nvExt5Bytes v).get! j) :
    GoldilocksExt5.ofBytesAt? bs off = some v := by
  have hword_at : ∀ (k : Nat) (a : Goldilocks) (pre : ByteArray),
      pre.size = 8 * k →
      (∀ j < 8, bs.get! (off + 8 * k + j) = (a.pushBytes pre).get! (8 * k + j)) →
      let base := off + 8 * k
      let b (j : Nat) : UInt64 := (bs.get! (base + j)).toUInt64
      b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
        (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56) = a.val := by
    intro k a pre hpre hget
    obtain ⟨_, g0, g1, g2, g3, g4, g5, g6, g7⟩ := goldilocks_pushBytes_get! pre a
    rw [hpre] at g0 g1 g2 g3 g4 g5 g6 g7
    dsimp only
    rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
      g0, g1, g2, g3, g4, g5, g6, g7]
    exact u64_of_le_bytes a.val
  have hsz_gl : ∀ (b : ByteArray) (a : Goldilocks), (a.pushBytes b).size = b.size + 8 := fun b a => by
    unfold Goldilocks.pushBytes; simp [ByteArray.size_push]
  set b0 := v.c0.pushBytes ByteArray.empty
  set b1 := v.c1.pushBytes b0
  set b2 := v.c2.pushBytes b1
  set b3 := v.c3.pushBytes b2
  set b4 := v.c4.pushBytes b3
  have hs0 : b0.size = 8 := by simp [b0, hsz_gl]
  have hs1 : b1.size = 16 := by simp [b1, hsz_gl, hs0]
  have hs2 : b2.size = 24 := by simp [b2, hsz_gl, hs1]
  have hs3 : b3.size = 32 := by simp [b3, hsz_gl, hs2]
  have h4eq : b4 = nvExt5Bytes v := rfl
  have hg4 := (goldilocks_pushBytes_get! b3 v.c4).1
  have hg3 := (goldilocks_pushBytes_get! b2 v.c3).1
  have hg2 := (goldilocks_pushBytes_get! b1 v.c2).1
  have hg1 := (goldilocks_pushBytes_get! b0 v.c1).1
  have hw0 :
      let b (j : Nat) : UInt64 := (bs.get! (off + j)).toUInt64
      b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
        (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56) = v.c0.val := by
    have h := hword_at 0 v.c0 ByteArray.empty rfl (fun j hj => by
      have h' := hslice (0 + j) (by omega)
      rw [← h4eq, hg4 _ (by omega), hg3 _ (by omega), hg2 _ (by omega), hg1 _ (by omega)] at h'
      simpa [Nat.add_assoc] using h')
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hw1 := hword_at 1 v.c1 b0 hs0 (fun j hj => by
    have h := hslice (8 + j) (by omega)
    rw [← h4eq, hg4 _ (by omega), hg3 _ (by omega), hg2 _ (by omega)] at h
    simpa [Nat.add_assoc] using h)
  have hw2 := hword_at 2 v.c2 b1 hs1 (fun j hj => by
    have h := hslice (16 + j) (by omega)
    rw [← h4eq, hg4 _ (by omega), hg3 _ (by omega)] at h
    simpa [Nat.add_assoc] using h)
  have hw3 := hword_at 3 v.c3 b2 hs2 (fun j hj => by
    have h := hslice (24 + j) (by omega)
    rw [← h4eq, hg4 _ (by omega)] at h
    simpa [Nat.add_assoc] using h)
  have hw4 := hword_at 4 v.c4 b3 hs3 (fun j hj => by
    have h := hslice (32 + j) (by omega)
    rw [← h4eq] at h
    simpa [Nat.add_assoc] using h)
  unfold GoldilocksExt5.ofBytesAt? GoldilocksExt5.ofCanonical?
  rw [ite_eq_left hle]
  dsimp only
  rw [hw0, hw1, hw2, hw3, hw4]
  have hcan : ∀ a : Goldilocks, Goldilocks.ofCanonical? a.val = some a := fun a => by
    unfold Goldilocks.ofCanonical?; rw [dite_eq_left a.canonical]
  rw [hcan v.c0, hcan v.c1, hcan v.c2, hcan v.c3, hcan v.c4]

private theorem byteArray_get!_append (a b : ByteArray) (i : Nat) (hi : i < a.size + b.size) :
    (a ++ b).get! i = if i < a.size then a.get! i else b.get! (i - a.size) := by
  rw [byteArray_get!_eq_data (by rw [byteArray_size_append_eq]; exact hi)]
  have hd : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  have h1 : (a ++ b).data[i]'(by rw [← ByteArray.size, byteArray_size_append_eq]; exact hi) =
      (a.data ++ b.data)[i]'(by rw [← hd, ← ByteArray.size, byteArray_size_append_eq]; exact hi) := by
    simp only [hd]
  rw [h1]
  split_ifs with hlt
  · rw [Array.getElem_append_left hlt, byteArray_get!_eq_data hlt]
  · rw [Array.getElem_append_right (by change a.size ≤ i; omega),
      byteArray_get!_eq_data (by omega)]
    rfl

private theorem byteArray_get!_rep8 (b : ByteArray) (hb : b.size = 40)
    (k : Nat) (hk : k < 8) (j : Nat) (hj : j < 40) :
    (((b ++ b) ++ (b ++ b)) ++ ((b ++ b) ++ (b ++ b))).get! (k * 40 + j) = b.get! j := by
  set b2 := b ++ b
  set b4 := b2 ++ b2
  have hsb2 : b2.size = 80 := by rw [byteArray_size_append_eq, hb]
  have hsb4 : b4.size = 160 := by rw [byteArray_size_append_eq, hsb2]
  rw [byteArray_get!_append b4 b4 (k * 40 + j) (by omega), hsb4]
  split_ifs with h4
  · rw [byteArray_get!_append b2 b2 _ (by omega), hsb2]
    split_ifs with h2
    · rw [byteArray_get!_append b b _ (by omega), hb]
      split_ifs <;> exact congrArg b.get! (by omega)
    · rw [byteArray_get!_append b b _ (by omega), hb]
      split_ifs <;> exact congrArg b.get! (by omega)
  · rw [byteArray_get!_append b2 b2 _ (by omega), hsb2]
    split_ifs with h2
    · rw [byteArray_get!_append b b _ (by omega), hb]
      split_ifs <;> exact congrArg b.get! (by omega)
    · rw [byteArray_get!_append b b _ (by omega), hb]
      split_ifs <;> exact congrArg b.get! (by omega)

theorem nv_decodeExt5Leaf_leaf3 :
    decodeExt5Leaf nvLeaf3Bytes 8 = some (Array.replicate 8 nvFinVal) := by
  have hof : ∀ k < 8, GoldilocksExt5.ofBytesAt? nvLeaf3Bytes (k * 40) = some nvFinVal := fun k hk =>
    goldilocksExt5_ofBytesAt?_of_slice nvLeaf3Bytes (k * 40) nvFinVal
      (by rw [nvLeaf3Bytes_size]; omega)
      (byteArray_get!_rep8 (nvExt5Bytes nvFinVal) (nvExt5Bytes_size nvFinVal) k hk)
  unfold decodeExt5Leaf
  simp only [nvLeaf3Bytes_size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin (fun i : Fin 9 => (Array.replicate i.val nvFinVal, i.val * 40))]
  · simp
  · simp
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [hof i.val i.isLt]
    simp only [Option.pure_def]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (array_replicate_push i.val nvFinVal) (by omega))

theorem nv_combineBaseColsLeaf_zero :
    combineBaseColsLeaf (Array.replicate 20 (Array.replicate 8 Goldilocks.zero))
      GoldilocksExt5.one 8 = some (Array.replicate 8 GoldilocksExt5.zero) := by
  have hemb0 : GoldilocksExt5.embed Goldilocks.zero = GoldilocksExt5.zero := by decide
  have hall : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).all (fun col => col.size == 8) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [Array.getElem_replicate]
  unfold combineBaseColsLeaf
  have hemp : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).isEmpty = false := by
    simp [Array.isEmpty]
  rw [hemp, ite_eq_right Bool.false_ne_true, hall]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_replicate, nv_powersExt5_one]
  congr 1
  have hinner : ∀ u < 8,
      (forIn (m := Id) (List.range 20) GoldilocksExt5.zero (fun (c : Nat) (acc : GoldilocksExt5) =>
        pure (ForInStep.yield (acc.add ((Array.replicate 20 GoldilocksExt5.one)[c]!.mul
          (GoldilocksExt5.embed (((Array.replicate 20 (Array.replicate 8 Goldilocks.zero))[c]!)[u]!))))))).run =
        GoldilocksExt5.zero := fun u hu => by
    exact list_range_forIn_id_fin (fun _ : Fin 21 => GoldilocksExt5.zero) rfl (fun i => by
      dsimp only [Pure.pure, Id.run]
      rw [getElem!_pos _ i.val (by simp), getElem!_pos _ i.val (by simp),
        Array.getElem_replicate, Array.getElem_replicate,
        getElem!_pos _ u (by simp; omega), Array.getElem_replicate, hemb0, nv_mul_zero, nv_zero_add])
  change (forIn (m := Id) [0:8] (Array.mkEmpty 8) _).run = _
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  exact list_range_forIn_id_fin (fun i : Fin 9 => Array.replicate i.val GoldilocksExt5.zero) rfl (fun i => by
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi := hinner i.val i.isLt
    change (do
      let __s_1 ← forIn (m := Id) (List.range 20) GoldilocksExt5.zero (fun (c : Nat) (acc : GoldilocksExt5) =>
        pure (ForInStep.yield (acc.add ((Array.replicate 20 GoldilocksExt5.one)[c]!.mul
          (GoldilocksExt5.embed (((Array.replicate 20 (Array.replicate 8 Goldilocks.zero))[c]!)[i.val]!))))))
      pure (ForInStep.yield ((Array.replicate i.val GoldilocksExt5.zero).push __s_1))).run = _
    rw [Id.run_bind, hi]
    exact congrArg ForInStep.yield (array_replicate_push i.val GoldilocksExt5.zero))

theorem nv_uniqueSortedIndices_zero {n : Nat} (hn : 0 < n) :
    uniqueSortedIndices (Array.replicate n 0) = [0] := by
  unfold uniqueSortedIndices
  have hlist : (Array.replicate n 0).toList = List.replicate n 0 := by simp
  rw [hlist]
  have hms : (List.replicate n 0).mergeSort (· ≤ ·) = List.replicate n 0 := by
    have hperm := List.mergeSort_perm (List.replicate n 0) (· ≤ ·)
    exact List.eq_replicate_iff.mpr ⟨hperm.length_eq.trans (List.length_replicate ..),
      fun x hx => List.eq_of_mem_replicate (hperm.subset hx)⟩
  rw [hms]
  cases n with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, List.eraseReps, List.eraseRepsBy]
    exact list_eraseRepsBy_replicate (· == ·) 0 rfl m []

theorem nv_countMissingSiblings_zero : ∀ h : Nat, countMissingSiblings h [0] = h
  | 0 => rfl
  | h + 1 => by simp [countMissingSiblings, countMissingLevel, nv_countMissingSiblings_zero h]; omega

/-- Generic all-zero-query pruned Merkle multi-opening verifier acceptance! -/
theorem prunedMmcs_verifyMultiBatch_allZero (H : MerkleHasher ByteArray Digest64)
    {logLeaves qCount : Nat} (hq : 0 < qCount) (leaf : ByteArray) (root : Digest64)
    (chain : Nat → Digest64)
    (h0 : chain 0 = H.hashRows #[leaf])
    (hstep : ∀ i < logLeaves, H.compress (chain i) V7Challenger.zeroDigest = chain (i + 1))
    (hfin : chain logLeaves = root) :
    (prunedMmcs H).verifyMultiBatch root #[{ width := 1, logHeight := logLeaves }]
      (Array.replicate qCount 0) (Array.replicate qCount #[#[leaf]])
      ⟨Array.replicate logLeaves V7Challenger.zeroDigest⟩ = true := by
  let dims : List Dimensions := [{ width := 1, logHeight := logLeaves }]
  have hmax : Merkle.maxLogHeight dims = logLeaves := by simp [dims, Merkle.maxLogHeight]
  have hgd : Merkle.groupDigest H dims [#[leaf]] logLeaves = chain 0 := by
    rw [h0]; simp [dims, Merkle.groupDigest, Merkle.groupRows]
  have hleaves : Pruned.leaves H dims logLeaves
      ((Array.replicate qCount 0).toList.zip
        ((Array.replicate qCount #[#[leaf]]).toList.map (·.toList))) =
      [{ index := 0, digest := chain 0, rows := [#[leaf]], below := [(0, [])] }] := by
    have hzip : ((Array.replicate qCount 0).toList.zip
        ((Array.replicate qCount #[#[leaf]]).toList.map (·.toList))) =
        List.replicate qCount (0, [#[leaf]]) := by
      simp
    unfold Pruned.leaves
    rw [hzip]
    have hms : (List.replicate qCount (0, [#[leaf]])).mergeSort (fun a b => a.1 ≤ b.1) =
        List.replicate qCount (0, [#[leaf]]) := by
      have hp := List.mergeSort_perm (List.replicate qCount (0, [#[leaf]])) (fun a b => a.1 ≤ b.1)
      exact List.eq_replicate_iff.mpr ⟨hp.length_eq.trans (List.length_replicate ..),
        fun x hx => List.eq_of_mem_replicate (hp.subset hx)⟩
    rw [hms]
    have her : (List.replicate qCount (0, [#[leaf]])).eraseRepsBy (fun a b => a.1 == b.1) =
        [(0, [#[leaf]])] := by
      cases qCount with
      | zero => omega
      | succ m =>
        simp only [List.replicate_succ, List.eraseRepsBy]
        exact list_eraseRepsBy_replicate (fun a b => a.1 == b.1) (0, [#[leaf]]) rfl m []
    dsimp only; rw [her]; simp [hgd]
  have hwalk : ∀ (rem : Nat) (hcur : rem ≤ logLeaves) (path : List Digest64),
      Pruned.walk H dims rem
        [{ index := 0, digest := chain (logLeaves - rem), rows := [#[leaf]], below := [(0, path)] }]
        (List.replicate rem V7Challenger.zeroDigest) =
      some ([
        { index := 0, digest := chain logLeaves, rows := [#[leaf]],
          below := [(0, List.replicate rem V7Challenger.zeroDigest ++ path)] }], []) := by
    intro rem
    induction rem with
    | zero => intro _ path; simp [Pruned.walk]
    | succ rem ih =>
      intro hle path
      unfold Pruned.walk
      simp only [List.replicate_succ, Pruned.ascend, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      have hhf : Merkle.hasHeight dims rem = false := by
        simp [dims, Merkle.hasHeight, Nat.ne_of_gt (by omega : rem < logLeaves)]
      have hpar : Pruned.Node.parent H dims rem
          { index := 0, digest := chain (logLeaves - (rem + 1)), rows := [#[leaf]], below := [(0, path)] }
          V7Challenger.zeroDigest [] =
          { index := 0, digest := chain (logLeaves - rem), rows := [#[leaf]],
            below := [(0, V7Challenger.zeroDigest :: path)] } := by
        unfold Pruned.Node.parent Merkle.inject Merkle.parent Pruned.addSibling
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, Nat.zero_div, Nat.zero_mod,
          List.map_cons, List.map_nil, List.append_nil]
        have hidx : logLeaves - (rem + 1) + 1 = logLeaves - rem := by omega
        rw [hstep (logLeaves - (rem + 1)) (by omega), hidx]
      rw [hpar, ih (by omega) (V7Challenger.zeroDigest :: path)]
      congr 2; congr 1; congr 1; congr 1; congr 1
      rw [show V7Challenger.zeroDigest :: path = [V7Challenger.zeroDigest] ++ path from rfl,
        ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
  have hrest : restorePaths H #[{ width := 1, logHeight := logLeaves }]
      (Array.replicate qCount 0) (Array.replicate qCount #[#[leaf]])
      ⟨Array.replicate logLeaves V7Challenger.zeroDigest⟩ =
      some (Array.replicate qCount (List.replicate logLeaves V7Challenger.zeroDigest)) := by
    unfold restorePaths
    simp only [Array.isEmpty, Array.size_replicate,
      show (#[{ width := 1, logHeight := logLeaves }] : Array Dimensions).size = 1 from rfl,
      show (decide (1 = 0) || false) = false from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [dims] at hmax hleaves hwalk
    have hw0 := hwalk logLeaves le_rfl []
    rw [Nat.sub_self] at hw0
    rw [hmax, hleaves, Array.toList_replicate, hw0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hl : Option.map List.reverse
        (List.lookup 0 [(0, List.replicate logLeaves V7Challenger.zeroDigest)]) =
        some (List.replicate logLeaves V7Challenger.zeroDigest) := by
      simp [List.lookup]
    have hlist : ∀ n : Nat, (List.replicate n 0).mapM (m := Option)
        (fun index => Option.map List.reverse
          (List.lookup index [(0, List.replicate logLeaves V7Challenger.zeroDigest)])) =
        some (List.replicate n (List.replicate logLeaves V7Challenger.zeroDigest)) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ (n := n), List.mapM_cons, hl, List.replicate_succ (n := n)]
        simp only [Option.bind_eq_bind, Option.bind_some, ih, Option.pure_def]
    rw [Array.mapM_eq_mapM_toList, Array.toList_replicate, hlist]
    simp
  have hclimb : ∀ (rem : Nat) (hle : rem ≤ logLeaves),
      Merkle.climb H dims [#[leaf]] rem 0 (chain (logLeaves - rem))
        (List.replicate rem V7Challenger.zeroDigest) = chain logLeaves := by
    intro rem
    induction rem with
    | zero => intro _; simp [Merkle.climb]
    | succ rem ih =>
      intro hle
      simp only [List.replicate_succ, Merkle.climb, Merkle.inject, Merkle.parent,
        Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.add_sub_cancel]
      have hhf : Merkle.hasHeight dims rem = false := by
        unfold Merkle.hasHeight; simp [dims]; omega
      simp only [hhf, Bool.false_eq_true, ↓reduceIte]
      have hidx : logLeaves - (rem + 1) + 1 = logLeaves - rem := by omega
      rw [hstep (logLeaves - (rem + 1)) (by omega), hidx, ih (by omega)]
  unfold prunedMmcs; dsimp only
  rw [hrest]
  unfold Merkle.verifyOpenings
  simp only [Array.size_replicate, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
  intro q hqLt
  rw [Array.getElem?_eq_getElem (by simp [hqLt]), Array.getElem?_eq_getElem (by simp [hqLt]),
    Array.getElem?_eq_getElem (by simp [hqLt]),
    Array.getElem_replicate, Array.getElem_replicate, Array.getElem_replicate]
  unfold Merkle.verifyOpening
  simp only [dims, Merkle.widthsMatch,
    show (#[leaf] : Array ByteArray).size = 1 from rfl,
    beq_self_eq_true, Bool.and_self, hmax, List.length_replicate, hgd]
  have hcl := hclimb logLeaves le_rfl
  rw [show logLeaves - logLeaves = 0 by omega] at hcl
  rw [hcl, hfin]
  simp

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

theorem nv_sumcheck_step_zero :
    sumcheckRecoverC1 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.zero ∧
    sumcheckCheckDeg2 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero = true ∧
    sumcheckEvalDeg2 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero =
      GoldilocksExt5.zero := by
  decide

private theorem runSumcheckRoundsWith_of_zero_steps {H : WhirHashOracle} (n : Nat)
    (curs : Fin (n + 1) → TwoCursor) (chs : Fin (n + 1) → V7Challenger)
    (hstep : ∀ i : Fin n, ∃ curM,
      (curs i.castSucc).readFrontExt5 = some (curM, GoldilocksExt5.zero) ∧
      curM.readFrontExt5 = some (curs i.succ, GoldilocksExt5.zero) ∧
      sampleChallengeExt5With H (observeTaggedWith H (chs i.castSucc) .whirSumcheck
        (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero)) :
    runSumcheckRoundsWith H (curs 0) (chs 0) GoldilocksExt5.zero n =
      some (curs (Fin.last n), chs (Fin.last n), GoldilocksExt5.zero,
        Array.replicate n GoldilocksExt5.zero) := by
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin (n + 1) => (curs i, chs i, GoldilocksExt5.zero, Array.replicate i.val GoldilocksExt5.zero))]
  · simp [Fin.last, Option.bind_eq_bind]
  · simp
  · intro i
    obtain ⟨curM, h1, h2, h3⟩ := hstep i
    dsimp only
    rw [Option.bind_eq_bind, h1, Option.bind_some, Option.bind_eq_bind, h2, Option.bind_some]
    dsimp only
    rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Option.bind_eq_bind, h3, Option.bind_some, nv_sumcheck_step_zero.2.2]
    simp only [Option.pure_def]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push i.val GoldilocksExt5.zero))))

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

private theorem runSumcheckRoundsWith_3_of_steps {H : WhirHashOracle}
    {cur0 cur0m cur1 cur1m cur2 cur2m cur3 : TwoCursor}
    {ch0 ch1 ch2 ch3 : V7Challenger}
    (hf0 : cur0.readFrontExt5 = some (cur0m, GoldilocksExt5.zero))
    (hf1 : cur0m.readFrontExt5 = some (cur1, GoldilocksExt5.zero))
    (hf2 : cur1.readFrontExt5 = some (cur1m, GoldilocksExt5.zero))
    (hf3 : cur1m.readFrontExt5 = some (cur2, GoldilocksExt5.zero))
    (hf4 : cur2.readFrontExt5 = some (cur2m, GoldilocksExt5.zero))
    (hf5 : cur2m.readFrontExt5 = some (cur3, GoldilocksExt5.zero))
    (hs1 : sampleChallengeExt5With H (observeTaggedWith H ch0 .whirSumcheck
      (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) = some (ch1, GoldilocksExt5.zero))
    (hs2 : sampleChallengeExt5With H (observeTaggedWith H ch1 .whirSumcheck
      (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) = some (ch2, GoldilocksExt5.zero))
    (hs3 : sampleChallengeExt5With H (observeTaggedWith H ch2 .whirSumcheck
      (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) = some (ch3, GoldilocksExt5.zero)) :
    runSumcheckRoundsWith H cur0 ch0 GoldilocksExt5.zero 3 =
      some (cur3, ch3, GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) := by
  let curs : Fin 4 → TwoCursor := ![cur0, cur1, cur2, cur3]
  let chs : Fin 4 → V7Challenger := ![ch0, ch1, ch2, ch3]
  exact runSumcheckRoundsWith_of_zero_steps 3 curs chs (fun i => by
    fin_cases i
    · exact ⟨cur0m, hf0, hf1, hs1⟩
    · exact ⟨cur1m, hf2, hf3, hs2⟩
    · exact ⟨cur2m, hf4, hf5, hs3⟩)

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

theorem nv_cosetLeafPoint_zero (d l : Nat) (hl : l ≤ d) (hd : d ≤ 32) :
    cosetLeafPoint d l 0 = some Goldilocks.generator := by
  unfold cosetLeafPoint
  have h1 : (l > d || d > TwoAdicOps.twoAdicity Goldilocks) = false := by
    have ht : TwoAdicOps.twoAdicity Goldilocks = 32 := rfl
    rw [ht]; simp [Nat.not_lt.mpr hl, Nat.not_lt.mpr hd]
  have h2 : ¬ (0 ≥ 2 ^ l) := by have := Nat.two_pow_pos l; omega
  rw [h1, ite_eq_right Bool.false_ne_true, ite_eq_right h2]
  have hbr : bitRev 0 l = 0 := by
    unfold bitRev
    have hgo : ∀ r, bitRev.go r 0 0 = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => exact ih
    exact hgo l
  rw [hbr]
  have hmul : Goldilocks.generator.mul (powBase (Goldilocks.twoAdicGenerator d) 0) =
      Goldilocks.generator := by
    have h0 : powBase (Goldilocks.twoAdicGenerator d) 0 = Goldilocks.one := by
      unfold powBase fieldPow
      change fieldPowBits (Goldilocks.twoAdicGenerator d) 1 0 = Goldilocks.one
      unfold fieldPowBits; dsimp only; unfold fieldPowBits
      simp only [Nat.zero_mod, ↓reduceIte]; decide
    rw [h0]; decide
  dsimp only; rw [hmul]

theorem nv_foldCosetLeaf_const (v : GoldilocksExt5) :
    foldCosetLeaf (Array.replicate 8 v) Goldilocks.generator
      (Array.replicate 3 GoldilocksExt5.zero) = some (v, nvFoldedPt) :=
  foldCosetLeaf_const_zero_alphas v Goldilocks.generator (by decide)

theorem nv_foldCosetLeaf_zero :
    foldCosetLeaf (Array.replicate 8 GoldilocksExt5.zero) Goldilocks.generator
      (Array.replicate 3 GoldilocksExt5.zero) = some (GoldilocksExt5.zero, nvFoldedPt) :=
  nv_foldCosetLeaf_const GoldilocksExt5.zero

theorem nv_mleEval_zero_256 :
    mleEval (Array.replicate 256 GoldilocksExt5.zero) (Array.replicate 8 GoldilocksExt5.zero) =
      some GoldilocksExt5.zero := by
  have hfp : foldPair GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero =
      GoldilocksExt5.zero := by decide
  have hstep : ∀ n : Nat,
      foldEvalStep (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero) GoldilocksExt5.zero =
        some (Array.replicate (n + 1) GoldilocksExt5.zero) := fun n => by
    unfold foldEvalStep
    have hc : ((Array.replicate (2 * (n + 1)) GoldilocksExt5.zero).size == 0 ||
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero).size % 2 != 0) = false := by
      simp [Array.size_replicate]
    rw [hc, ite_eq_right Bool.false_ne_true]
    simp only [Array.size_replicate, Nat.mul_div_right _ (by decide : 0 < 2)]
    congr 1
    have hfor : ∀ k (acc : Array GoldilocksExt5),
        k ≤ n + 1 →
        (List.range k).foldl (fun (out : Array GoldilocksExt5) i =>
          out.push (foldPair GoldilocksExt5.zero
            (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i]!
            (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i + 1]!)) acc =
        acc ++ Array.replicate k GoldilocksExt5.zero := by
      intro k
      induction k with
      | zero => intro acc _; simp
      | succ k ih =>
        intro acc hk
        rw [List.range_succ, List.foldl_append, ih acc (by omega), List.foldl_cons, List.foldl_nil]
        rw [getElem!_pos _ (2 * k) (by simp; omega), getElem!_pos _ (2 * k + 1) (by simp; omega),
          Array.getElem_replicate, Array.getElem_replicate, hfp]
        exact array_append_replicate_push acc k GoldilocksExt5.zero
    change (forIn (m := Id) [0:n + 1] (Array.mkEmpty (n + 1)) (fun i out =>
      pure (ForInStep.yield (out.push (foldPair GoldilocksExt5.zero
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i]!
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i + 1]!))))).run = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl, hfor (n + 1) _ le_rfl]
    simp [Array.mkEmpty_eq]
  unfold mleEval foldEvals
  simp only [Array.size_replicate, show (256 != 2 ^ 8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList, Array.toList_replicate,
    list_forIn_option_fin (fun i : Fin ((List.replicate 8 GoldilocksExt5.zero).length + 1) =>
      Array.replicate (2 ^ (8 - i.val)) GoldilocksExt5.zero)]
  · rfl
  · rfl
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < 8 := by simp
    have hget : (List.replicate 8 GoldilocksExt5.zero)[i.val]'i.isLt = GoldilocksExt5.zero :=
      List.getElem_replicate _
    rw [hget]
    have hpow : 2 ^ (8 - i.val) = 2 * ((2 ^ (8 - (i.val + 1)) - 1) + 1) := by
      have h1 : 8 - i.val = (8 - (i.val + 1)) + 1 := by omega
      have h2 := Nat.two_pow_pos (8 - (i.val + 1))
      rw [h1, Nat.pow_succ]; omega
    have hpow1 : (2 ^ (8 - (i.val + 1)) - 1) + 1 = 2 ^ (8 - (i.val + 1)) := by
      have h2 := Nat.two_pow_pos (8 - (i.val + 1)); omega
    rw [hpow, hstep (2 ^ (8 - (i.val + 1)) - 1), hpow1]
    rfl

theorem nv_evalGluedWeight_some (fullPoint : Array GoldilocksExt5) (glued : Array GluedClaim)
    (baseW : GoldilocksExt5) (hgl : ∀ g ∈ glued.toList, g.foldStart ≤ fullPoint.size) :
    ∃ w, evalGluedWeight fullPoint glued baseW = some w := by
  unfold evalGluedWeight
  dsimp only
  rw [← Array.forIn_toList]
  have hfor : ∀ (fb : GoldilocksExt5 → Option (ForInStep GoldilocksExt5))
      (gs : List GluedClaim) (acc : GoldilocksExt5),
      (∀ g ∈ gs, g.foldStart ≤ fullPoint.size) →
      ∃ w, forIn (m := Option) gs acc (fun g a =>
        if g.foldStart > fullPoint.size then fb a
        else
          let suffix := fullPoint.extract g.foldStart fullPoint.size
          let wv := univariateWeightEval g.point suffix
          pure (ForInStep.yield (a.add (g.scalar.mul wv)))) = some w := by
    intro fb gs
    induction gs with
    | nil => intro acc _; exact ⟨acc, rfl⟩
    | cons g tl ih =>
      intro acc hgs
      have hg : ¬ (g.foldStart > fullPoint.size) := Nat.not_lt.mpr (hgs g List.mem_cons_self)
      simp only [List.forIn_cons, hg, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      exact ih _ fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
  have hres := hfor (fun _ => none) glued.toList baseW hgl
  obtain ⟨w, hw⟩ := hres
  refine ⟨w, ?_⟩
  have heq : ∀ (gs : List GluedClaim) (acc : GoldilocksExt5),
      (∀ g ∈ gs, g.foldStart ≤ fullPoint.size) →
      forIn (m := Option) gs acc (fun g a => do
        if g.foldStart > fullPoint.size then failure
        let suffix := fullPoint.extract g.foldStart fullPoint.size
        let wv := univariateWeightEval g.point suffix
        pure (ForInStep.yield (a.add (g.scalar.mul wv)))) =
      forIn (m := Option) gs acc (fun g a =>
        if g.foldStart > fullPoint.size then none
        else
          let suffix := fullPoint.extract g.foldStart fullPoint.size
          let wv := univariateWeightEval g.point suffix
          pure (ForInStep.yield (a.add (g.scalar.mul wv)))) := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g tl ih =>
      intro acc hgs
      have hg : ¬ (g.foldStart > fullPoint.size) := Nat.not_lt.mpr (hgs g List.mem_cons_self)
      simp only [List.forIn_cons, hg, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      exact ih _ fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
  rw [heq glued.toList baseW hgl]
  simpa [Option.bind_eq_bind] using congrArg (Option.bind · some) hw

private theorem nv_glued_push_zero_loop (n foldStart : Nat) (pt : GoldilocksExt5)
    (pows : Array GoldilocksExt5) (hp : ∀ i < n, pows[1 + i]! = GoldilocksExt5.zero)
    (gl0 : Array GluedClaim) :
    (List.range n).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) i =>
      let sc := pows[1 + i]!
      (st.1.add (sc.mul GoldilocksExt5.zero),
       st.2.push { foldStart := foldStart, scalar := sc, point := pt }))
      (GoldilocksExt5.zero, gl0) =
    (GoldilocksExt5.zero, gl0 ++ Array.replicate n { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := pt }) := by
  have hgen : ∀ k ≤ n,
      (List.range k).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) i =>
        let sc := pows[1 + i]!
        (st.1.add (sc.mul GoldilocksExt5.zero),
         st.2.push { foldStart := foldStart, scalar := sc, point := pt }))
        (GoldilocksExt5.zero, gl0) =
      (GoldilocksExt5.zero, gl0 ++ Array.replicate k { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := pt }) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hp k (by omega), nv_mul_zero, nv_zero_add]
      exact Prod.ext rfl (array_append_replicate_push gl0 k
        { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := pt })
  exact hgen n le_rfl

private theorem nv_hfq_r0 : ∀ (n : Nat) (acc : Array (GoldilocksExt5 × GoldilocksExt5)),
    n ≤ 100 →
    forIn (m := Option) (List.range n) acc (fun i out =>
      (decodeBaseColsLeaf (Array.replicate 100 nvLeaf0Bytes)[i]! 20 8).bind fun cols =>
        (combineBaseColsLeaf (cols.extract 0 20) GoldilocksExt5.one 8).bind fun combinedVals =>
          (cosetLeafPoint 25 22 (Array.replicate 100 0)[i]!).bind fun xLeaf =>
            (foldCosetLeaf combinedVals xLeaf (Array.replicate 3 GoldilocksExt5.zero)).bind fun __x =>
              pure (ForInStep.yield (out.push (GoldilocksExt5.embed __x.2, __x.1)))) =
    some (acc ++ Array.replicate n (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  intro n
  induction n with
  | zero => intro acc _; simp
  | succ n ih =>
    intro acc hn
    rw [List.range_succ, list_forIn_option_append_of_yield _ (fun i out r hr => by
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        exact ⟨_, Option.some.inj hr.symm⟩),
      ih acc (by omega), Option.bind_some]
    simp only [List.forIn_cons, List.forIn_nil]
    rw [getElem!_pos _ n (by simp; omega), getElem!_pos _ n (by simp; omega),
      Array.getElem_replicate, Array.getElem_replicate]
    have hdec := nv_decodeBaseColsLeaf_zero 20 8
    change decodeBaseColsLeaf nvLeaf0Bytes 20 8 =
      some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)) at hdec
    have hextr : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
        Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
      apply Array.ext
      · simp
      · intro k hk1 hk2; simp
    rw [hdec]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hextr, nv_combineBaseColsLeaf_zero]; simp only [Option.bind_some]
    rw [nv_cosetLeafPoint_zero 25 22 (by decide) (by decide)]; simp only [Option.bind_some]
    rw [nv_foldCosetLeaf_zero]; simp only [Option.bind_some, Option.pure_def]
    exact congrArg some (array_append_replicate_push acc n (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))

private theorem nv_hfq_ext5 : ∀ (leaf : ByteArray) (v : GoldilocksExt5)
    (_hdec : decodeExt5Leaf leaf 8 = some (Array.replicate 8 v))
    (qCount logD logL n : Nat) (acc : Array (GoldilocksExt5 × GoldilocksExt5)),
    logL ≤ logD → logD ≤ 32 → n ≤ qCount →
    forIn (m := Option) (List.range n) acc (fun i out => do
      let qIdx := (Array.replicate qCount 0)[i]!
      let payload := (Array.replicate qCount leaf)[i]!
      let combinedVals ← decodeExt5Leaf payload 8
      let xLeaf ← cosetLeafPoint logD logL qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf (Array.replicate 3 GoldilocksExt5.zero)
      pure (ForInStep.yield (out.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) =
    some (acc ++ Array.replicate n (GoldilocksExt5.embed nvFoldedPt, v)) := by
  intro leaf v hdec qCount logD logL n
  induction n with
  | zero => intro acc _ _ _; simp
  | succ n ih =>
    intro acc hld hd hn
    rw [List.range_succ, list_forIn_option_append_of_yield _ (fun i out r hr => by
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        exact ⟨_, Option.some.inj hr.symm⟩),
      ih acc hld hd (by omega), Option.bind_some]
    simp only [List.forIn_cons, List.forIn_nil]
    rw [getElem!_pos _ n (by simp; omega), getElem!_pos _ n (by simp; omega),
      Array.getElem_replicate, Array.getElem_replicate]
    rw [hdec]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [nv_cosetLeafPoint_zero logD logL hld hd]; simp only [Option.bind_some]
    rw [nv_foldCosetLeaf_const v]; simp only [Option.bind_some, Option.pure_def]
    exact congrArg some (array_append_replicate_push acc n (GoldilocksExt5.embed nvFoldedPt, v))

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

private theorem dbExtractMerkleNode_zero (D : WhirQromX → Option WhirQromY) (root : Digest64)
    (i : Nat) : dbExtractMerkleNode D root 0 i = some root := rfl

private theorem dbExtractMerkleNode_succ (D : WhirQromX → Option WhirQromY) (root : Digest64)
    (d i : Nat) :
    dbExtractMerkleNode D root (d + 1) i =
      (dbExtractMerkleNode D root d (i / 2)).bind (fun par => dbMerkleChild D par i) := rfl

private theorem dbExtractMerkleNode_none_of_preimage_none {D : WhirQromX → Option WhirQromY}
    {root : Digest64} (hpre : dbPreimage D root = none) :
    ∀ d i, 0 < d → dbExtractMerkleNode D root d i = none := by
  intro d; induction d with
  | zero => intro _ h; omega
  | succ d ih =>
    intro i _
    rw [dbExtractMerkleNode_succ]
    cases d with
    | zero =>
      rw [dbExtractMerkleNode_zero, Option.bind_some]
      unfold dbMerkleChild
      rw [hpre]; rfl
    | succ d' =>
      rw [ih (i / 2) (by omega), Option.bind_none]

private theorem byteArray_extract_all (bs : ByteArray) : bs.extract 0 bs.size = bs := by
  apply ByteArray.ext; apply Array.ext
  · change (bs.extract 0 bs.size).size = bs.size
    rw [ByteArray.size_extract]; omega
  · intro i hi1 hi2
    simpa only [Nat.zero_add] using byteArray_extract_data_getElem hi1 (by omega)

private theorem nv_decodeRound0LeafBytes_zero :
    decodeRound0LeafBytes nvLeaf0Bytes 20 0 =
      some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)) := by
  unfold decodeRound0LeafBytes
  have hsz : nvLeaf0Bytes.size = 1280 := nvZeroBytes_size 1280
  have hextr : nvLeaf0Bytes.extract 0 1280 = nvLeaf0Bytes := by
    rw [← hsz]; exact byteArray_extract_all nvLeaf0Bytes
  simp only [hsz, beq_self_eq_true, ↓reduceIte, hextr]
  exact nv_decodeBaseColsLeaf_zero 20 8

private theorem dbExtractBaseCol_eq_zero_of_leaves
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} {root0 : Digest64}
    {logDom logLeaves numBaseCols saltBytes colIdx : ℕ} (x : Fp5Model)
    (hleaf : ∀ idx : Fin (2 ^ logLeaves),
      dbExtractMerkleLeaf D leafDom root0 logLeaves idx.val = none ∨
      ∃ lb, dbExtractMerkleLeaf D leafDom root0 logLeaves idx.val = some lb ∧
        ∃ cols, decodeRound0LeafBytes lb numBaseCols saltBytes = some cols ∧
          ∀ u : Fin 8, (cols[colIdx]!)[u.val]! = Goldilocks.zero) :
    dbExtractBaseCol D leafDom root0 logDom logLeaves numBaseCols saltBytes colIdx x = 0 := by
  classical
  unfold dbExtractBaseCol
  split_ifs with hx
  · rcases hleaf hx.choose.1 with hnone | ⟨lb, hsome, cols, hdec, hzero⟩
    · rw [hnone]
    · rw [hsome]
      dsimp only
      rw [hdec]
      dsimp only
      rw [hzero hx.choose.2, show Goldilocks.zero = 0 from rfl, Goldilocks.toZMod_zero, map_zero]
  · rfl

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

/-! ## 7. Round `1..3` / Terminal Forgery Non-Vacuity (`whirForgeTransparent_round1_to_term_nonvacuous`, `P0-1`)

Demonstrates constructively that the strengthened Pass-3 `WhirForgeTransparent` predicate
genuinely INCLUDES Round `1..3` / terminal forgeries (where the obsolete Pass-2 `round1EntryClaim`
wrapper is provably `False`):

* On `emptyDB` (`¬ DbHasCollision whirObs emptyDB`), `nvTargetsR1 = #[1, 0, ..., 0]`, and `nvProofR1`:
  - Round `0` enters with `claim0 = 1` and exits with `claimAfter0 = 1 ≠ 0` (`root1 = zeroDigest`),
  - Round `1` step `0` drops the sumcheck claim from `1 ↦ 0` (`c0 = 0, c2 = 0, α = 0`),
  - Rounds `1..3` and Terminal Sumcheck complete and accept (`verifyTransparentMultiWith = true`),
  - NO valid committed Round-0 opening exists in `emptyDB`, AND
  - NO polynomial `P₁ ∈ dbRound1JohnsonList emptyDB nvP v7JRound1 zeroDigest` matches `claimAfter0 = 1`
    for ANY multilinear weight `wt`! -/

noncomputable def emptyH : WhirHashOracle := whirOracleOfDb emptyDB

private theorem emptyH_eq : emptyH = whirOracleOfDb emptyDB := rfl

theorem emptyDB_noCollision : ¬ DbHasCollision whirObs emptyDB := by
  rintro ⟨_, _, _, _, _, _, h1, _⟩; cases h1

theorem emptyDB_preimage_none (d : Digest64) : dbPreimage emptyDB d = none := by
  cases hp : dbPreimage emptyDB d with
  | none => rfl
  | some x => obtain ⟨y, hy, _⟩ := dbPreimage_eq_some_iff hp; cases hy

private theorem emptyDB_powParent_none (r : UInt64) (st : Digest64) :
    powParentOfDb emptyDB r st = none := by
  classical
  unfold powParentOfDb; rw [dite_eq_right]; rintro ⟨_, h, _⟩; cases h

private theorem emptyDB_absorbParent_none (r : UInt64) (st : Digest64) :
    absorbParentYOfDb emptyDB r st = none := by
  classical
  unfold absorbParentYOfDb; rw [dite_eq_right]; rintro ⟨_, h, _⟩; cases h

theorem emptyH_compressPair (dom : Blake2bDomain) (l r : Digest64) :
    emptyH.compressPair dom l r = V7Challenger.zeroDigest := by
  unfold emptyH whirOracleOfDb; rfl

theorem emptyH_hashBytes (dom : Blake2bDomain) (bs : ByteArray) :
    emptyH.hashBytes dom bs = V7Challenger.zeroDigest := by
  unfold emptyH whirOracleOfDb whirOracleOfPreds; dsimp only
  by_cases hdom : (dom == .whirSqueeze) = true
  · rw [hdom, ite_eq_left rfl]
    cases hdec : decodeSqueezeMsg bs with
    | none => rfl
    | some t =>
      rcases t with ⟨r, st, ctr⟩; dsimp only
      by_cases hctr : ctr.toNat < 24
      · rw [dite_eq_left hctr]
        split_ifs
        · rw [emptyDB_powParent_none r st]; rfl
        · rw [emptyDB_absorbParent_none r st]; rfl
        · rfl
      · rw [dite_eq_right hctr]; rfl
  · rw [ite_eq_right hdom]
    by_cases hsz : bs.size ≤ whirMaxHashBytes
    · rw [dite_eq_left hsz]; rfl
    · rw [dite_eq_right hsz]; rfl

attribute [irreducible] emptyH

private theorem chFlushWith_emptyH {c : V7Challenger}
    (hdom : c.absorbDomain = .whirAbsorb) (hsdom : c.squeezeDomain = .whirSqueeze)
    (hne : c.pending.size ≠ 0) :
    let cFl := chFlushWith emptyH c
    cFl =
      { c with
        state := V7Challenger.zeroDigest, round := c.round + 1,
        pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } ∧
    ZeroSqueezeChWith emptyH cFl := by
  have hfl := chFlushWith_of_hash_update hdom hne (emptyH_hashBytes .whirAbsorb _)
  refine ⟨hfl, ?_⟩
  rw [hfl]
  exact zeroSqueezeChWith_of_flush (H := emptyH) hdom hsdom (fun _ => emptyH_hashBytes .whirSqueeze _)

def nvTargetsR1 : Array GoldilocksExt5 :=
  #[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero

def nvScOneZero : ByteArray := nvExt5Bytes GoldilocksExt5.one ++ nvZeroBytes 40

theorem nvScOneZero_size : nvScOneZero.size = 80 := by
  unfold nvScOneZero; rw [byteArray_size_append_eq, nvExt5Bytes_size, nvZeroBytes_size]

def nvScOneZero3 : ByteArray := (nvScOneZero ++ nvScOneZero) ++ nvScOneZero

theorem nvScOneZero3_size : nvScOneZero3.size = 240 := by
  unfold nvScOneZero3
  rw [byteArray_size_append_eq, byteArray_size_append_eq, nvScOneZero_size]

/-- Concrete 19,940-byte Round-1..Terminal forgery proof on `emptyDB`:
* `[0..4)`: transparent header `[0xF9, 0x04, 0x00, 0x06]`
* `[4..148)`: `144` zero bytes (`root0 = zeroDigest` + 2 zero OOD0 values)
* `[148..388)`: three `(c0 = 1, c2 = 0)` Round-0 sumcheck messages (`claimAfter0 = 1`)
* `[388..13668)`: `13,280` zero bytes (Round-1 step `0` reads `(0, 0)` dropping claim `1 ↦ 0`; rest all `0`)
* `[13668..13988)`: `nvLeaf3Bytes` (`320 B`)
* `[13988..19940)`: `5,952` zero bytes (Rounds `2, 1, 0` back-cursor openings) -/
def nvProofR1 : ByteArray :=
  ((((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3) ++
    nvZeroBytes (13668 - 388)) ++ nvLeaf3Bytes) ++ nvZeroBytes (19940 - 13988)

private theorem nvProofR1_prefix_sizes :
    (transparentHeaderPrefix ++ nvZeroBytes 144).size = 148 ∧
    ((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3).size = 388 ∧
    (((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3) ++
      nvZeroBytes (13668 - 388)).size = 13668 ∧
    ((((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3) ++
      nvZeroBytes (13668 - 388)) ++ nvLeaf3Bytes).size = 13988 := by
  have h1 : transparentHeaderPrefix.size = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [byteArray_size_append_eq, nvZeroBytes_size, h1]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, nvZeroBytes_size, nvScOneZero3_size, h1]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, byteArray_size_append_eq,
      nvZeroBytes_size, nvScOneZero3_size, nvZeroBytes_size, h1]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, byteArray_size_append_eq,
      byteArray_size_append_eq, nvZeroBytes_size, nvScOneZero3_size, nvZeroBytes_size,
      nvLeaf3Bytes_size, h1]

theorem nvProofR1_size : nvProofR1.size = 19940 := by
  unfold nvProofR1
  rw [byteArray_size_append_eq, nvProofR1_prefix_sizes.2.2.2, nvZeroBytes_size]

private theorem nvProofR1_byte_zero {i : Nat}
    (hi : (4 ≤ i ∧ i < 148) ∨ (388 ≤ i ∧ i < 13668) ∨ (13988 ≤ i ∧ i < 19940)) :
    nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) = 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  have hdata : nvProofR1.data = p4.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p4 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
      (p4.data ++ (nvZeroBytes (19940 - 13988)).data)[i]'(by rw [← hdata, ← ByteArray.size, nvProofR1_size]; omega) := by
    congr 1
  rw [hidx]
  rcases hi with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rw [Array.getElem_append_left (by change i < p4.size; omega)]
    have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hi4 : p4.data[i]'(by change i < p4.size; omega) =
        (p3.data ++ nvLeaf3Bytes.data)[i]'(by rw [← h4]; change i < p4.size; omega) := by congr 1
    rw [hi4, Array.getElem_append_left (by change i < p3.size; omega)]
    have h3 : p3.data = p2.data ++ (nvZeroBytes (13668 - 388)).data := ByteArray.data_append ..
    have hi3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ (nvZeroBytes (13668 - 388)).data)[i]'(by rw [← h3]; change i < p3.size; omega) := by congr 1
    rw [hi3, Array.getElem_append_left (by change i < p2.size; omega)]
    have h2 : p2.data = p1.data ++ nvScOneZero3.data := ByteArray.data_append ..
    have hi2 : p2.data[i]'(by change i < p2.size; omega) =
        (p1.data ++ nvScOneZero3.data)[i]'(by rw [← h2]; change i < p2.size; omega) := by congr 1
    rw [hi2, Array.getElem_append_left (by change i < p1.size; omega)]
    have h1 : p1.data = transparentHeaderPrefix.data ++ (nvZeroBytes 144).data := ByteArray.data_append ..
    have hi1 : p1.data[i]'(by change i < p1.size; omega) =
        (transparentHeaderPrefix.data ++ (nvZeroBytes 144).data)[i]'(by rw [← h1]; change i < p1.size; omega) := by congr 1
    rw [hi1, Array.getElem_append_right (by change transparentHeaderPrefix.size ≤ i; exact hlo)]
    simp [nvZeroBytes]
  · rw [Array.getElem_append_left (by change i < p4.size; omega)]
    have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hi4 : p4.data[i]'(by change i < p4.size; omega) =
        (p3.data ++ nvLeaf3Bytes.data)[i]'(by rw [← h4]; change i < p4.size; omega) := by congr 1
    rw [hi4, Array.getElem_append_left (by change i < p3.size; omega)]
    have h3 : p3.data = p2.data ++ (nvZeroBytes (13668 - 388)).data := ByteArray.data_append ..
    have hi3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ (nvZeroBytes (13668 - 388)).data)[i]'(by rw [← h3]; change i < p3.size; omega) := by congr 1
    rw [hi3, Array.getElem_append_right (by change p2.size ≤ i; omega)]
    simp [nvZeroBytes]
  · rw [Array.getElem_append_right (by change p4.size ≤ i; omega)]
    simp [nvZeroBytes]

private theorem nvProofR1_get!_scSlice (k : Nat) (hk : k < 3) (j : Nat) (hj : j < 80) :
    nvProofR1.get! (148 + 80 * k + j) = nvScOneZero.get! j := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  have hlt : 148 + 80 * k + j < 19940 := by omega
  rw [show nvProofR1 = p4 ++ nvZeroBytes (19940 - 13988) from rfl,
    byteArray_get!_append p4 _ _ (by rw [hs4, nvZeroBytes_size]; omega),
    ite_eq_left (by omega : 148 + 80 * k + j < p4.size),
    show p4 = p3 ++ nvLeaf3Bytes from rfl,
    byteArray_get!_append p3 _ _ (by rw [hs3, nvLeaf3Bytes_size]; omega),
    ite_eq_left (by omega : 148 + 80 * k + j < p3.size),
    show p3 = p2 ++ nvZeroBytes (13668 - 388) from rfl,
    byteArray_get!_append p2 _ _ (by rw [hs2, nvZeroBytes_size]; omega),
    ite_eq_left (by omega : 148 + 80 * k + j < p2.size),
    show p2 = p1 ++ nvScOneZero3 from rfl,
    byteArray_get!_append p1 _ _ (by rw [hs1, nvScOneZero3_size]; omega),
    ite_eq_right (by omega : ¬ 148 + 80 * k + j < p1.size),
    show 148 + 80 * k + j - p1.size = 80 * k + j by omega]
  unfold nvScOneZero3
  rw [byteArray_get!_append (nvScOneZero ++ nvScOneZero) nvScOneZero _
    (by rw [byteArray_size_append_eq, nvScOneZero_size]; omega)]
  have h2sz : (nvScOneZero ++ nvScOneZero).size = 160 := by
    rw [byteArray_size_append_eq, nvScOneZero_size]
  split_ifs with h160
  · rw [byteArray_get!_append nvScOneZero nvScOneZero _ (by rw [nvScOneZero_size]; omega),
      nvScOneZero_size]
    split_ifs <;> exact congrArg nvScOneZero.get! (by omega)
  · rw [h2sz]; exact congrArg nvScOneZero.get! (by omega)

theorem nvProofR1_extract_zero {lo hi : Nat}
    (hr : (4 ≤ lo ∧ hi ≤ 148) ∨ (388 ≤ lo ∧ hi ≤ 13668) ∨ (13988 ≤ lo ∧ hi ≤ 19940)) :
    nvProofR1.extract lo hi = nvZeroBytes (hi - lo) := by
  refine byteArray_extract_eq_of_getElem (by rw [nvProofR1_size]; omega) (by rw [nvZeroBytes_size]) ?_
  intro i hi1
  rw [nvZeroBytes_size] at hi1
  rw [nvProofR1_byte_zero (by omega)]
  simp [nvZeroBytes]

theorem nvProofR1_extract_leaf3 : nvProofR1.extract 13668 13988 = nvLeaf3Bytes := by
  obtain ⟨_, _, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  refine byteArray_extract_eq_of_getElem (by rw [nvProofR1_size]; decide) (by rw [nvLeaf3Bytes_size]) ?_
  intro i hi2
  have hlt : i < 320 := by rw [nvLeaf3Bytes_size] at hi2; exact hi2
  have hdata : nvProofR1.data = p4.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p4 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProofR1.data[13668 + i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
      (p4.data ++ (nvZeroBytes (19940 - 13988)).data)[13668 + i]'(by rw [← hdata, ← ByteArray.size, nvProofR1_size]; omega) := by
    congr 1
  rw [hidx, Array.getElem_append_left (by change 13668 + i < p4.size; omega)]
  have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
  have hi4 : p4.data[13668 + i]'(by change 13668 + i < p4.size; omega) =
      (p3.data ++ nvLeaf3Bytes.data)[13668 + i]'(by rw [← h4]; change 13668 + i < p4.size; omega) := by
    congr 1
  rw [hi4, Array.getElem_append_right (by change p3.size ≤ 13668 + i; omega)]
  have hk : 13668 + i - p3.data.size = i := by change 13668 + i - p3.size = i; omega
  simp only [hk]

theorem nvProofR1_init :
    TwoCursor.init nvProofR1 = some (.transparent, ⟨nvProofR1, 4, 19940⟩) := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  have hb : ∀ i (hi : i < 4), nvProofR1[i]! = transparentHeaderPrefix[i]! := fun i hi => by
    rw [getElem!_pos nvProofR1 i (by rw [nvProofR1_size]; omega),
      getElem!_pos transparentHeaderPrefix i (by change i < 4; exact hi)]
    change nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
      transparentHeaderPrefix.data[i]'(by change i < 4; exact hi)
    have hdata : nvProofR1.data = p4.data ++ (nvZeroBytes (19940 - 13988)).data := by
      change (p4 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
    have hidx : nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
        (p4.data ++ (nvZeroBytes (19940 - 13988)).data)[i]'(by rw [← hdata, ← ByteArray.size, nvProofR1_size]; omega) := by
      congr 1
    rw [hidx, Array.getElem_append_left (by change i < p4.size; omega)]
    have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hi4 : p4.data[i]'(by change i < p4.size; omega) =
        (p3.data ++ nvLeaf3Bytes.data)[i]'(by rw [← h4]; change i < p4.size; omega) := by congr 1
    rw [hi4, Array.getElem_append_left (by change i < p3.size; omega)]
    have h3 : p3.data = p2.data ++ (nvZeroBytes (13668 - 388)).data := ByteArray.data_append ..
    have hi3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ (nvZeroBytes (13668 - 388)).data)[i]'(by rw [← h3]; change i < p3.size; omega) := by congr 1
    rw [hi3, Array.getElem_append_left (by change i < p2.size; omega)]
    have h2 : p2.data = p1.data ++ nvScOneZero3.data := ByteArray.data_append ..
    have hi2 : p2.data[i]'(by change i < p2.size; omega) =
        (p1.data ++ nvScOneZero3.data)[i]'(by rw [← h2]; change i < p2.size; omega) := by congr 1
    rw [hi2, Array.getElem_append_left (by change i < p1.size; omega)]
    have h1 : p1.data = transparentHeaderPrefix.data ++ (nvZeroBytes 144).data := ByteArray.data_append ..
    have hi1 : p1.data[i]'(by change i < p1.size; omega) =
        (transparentHeaderPrefix.data ++ (nvZeroBytes 144).data)[i]'(by rw [← h1]; change i < p1.size; omega) := by congr 1
    rw [hi1, Array.getElem_append_left (by change i < transparentHeaderPrefix.size; exact hi)]
  unfold TwoCursor.init
  rw [nvProofR1_size, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  rfl

attribute [irreducible] nvProofR1

private theorem readFrontExt5_zero_of_get! {bs : ByteArray} {f b : Nat}
    (hle : f + 40 ≤ b) (hb : b ≤ bs.size) (hz : ∀ j < 40, bs.get! (f + j) = 0) :
    (TwoCursor.mk bs f b).readFrontExt5 = some (⟨bs, f + 40, b⟩, GoldilocksExt5.zero) := by
  unfold TwoCursor.readFrontExt5
  have hcond : (f + 40 ≤ b && b ≤ bs.size) = true := by simp [hle, hb]
  rw [hcond, ite_eq_left rfl]
  have hzero : GoldilocksExt5.ofBytesAt? bs f = some GoldilocksExt5.zero := by
    unfold GoldilocksExt5.ofBytesAt?
    rw [ite_eq_left (by omega : f + 40 ≤ bs.size)]
    have hword : ∀ (off : Nat), off + 8 ≤ 40 →
        let b (j : Nat) : UInt64 := (bs.get! (f + off + j)).toUInt64
        b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
          (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56) = 0 := fun off hoff => by
      dsimp only
      have h0 := hz (off + 0) (by omega); have h1 := hz (off + 1) (by omega)
      have h2 := hz (off + 2) (by omega); have h3 := hz (off + 3) (by omega)
      have h4 := hz (off + 4) (by omega); have h5 := hz (off + 5) (by omega)
      have h6 := hz (off + 6) (by omega); have h7 := hz (off + 7) (by omega)
      simp only [Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]; decide
    have hw0 : (bs.get! (f + 0)).toUInt64 ||| ((bs.get! (f + 1)).toUInt64 <<< 8) |||
        ((bs.get! (f + 2)).toUInt64 <<< 16) ||| ((bs.get! (f + 3)).toUInt64 <<< 24) |||
        ((bs.get! (f + 4)).toUInt64 <<< 32) ||| ((bs.get! (f + 5)).toUInt64 <<< 40) |||
        ((bs.get! (f + 6)).toUInt64 <<< 48) ||| ((bs.get! (f + 7)).toUInt64 <<< 56) = 0 := by
      have h := hword 0 (by omega); simpa only [Nat.add_zero] using h
    dsimp only
    rw [hw0, hword 8 (by omega), hword 16 (by omega), hword 24 (by omega), hword 32 (by omega)]
    decide
  rw [hzero]; rfl

theorem nvProofR1_readFrontExt5_zero {f b : Nat}
    (hr : (4 ≤ f ∧ f + 40 ≤ 148) ∨ (388 ≤ f ∧ f + 40 ≤ 13668))
    (hle : f + 40 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProofR1 f b).readFrontExt5 =
      some (⟨nvProofR1, f + 40, b⟩, GoldilocksExt5.zero) :=
  readFrontExt5_zero_of_get! hle (by rw [nvProofR1_size]; exact hb) fun j hj => by
    rw [byteArray_get!_eq_data (by rw [nvProofR1_size]; omega)]
    exact nvProofR1_byte_zero (by omega)

theorem nvProofR1_readFrontExt5_scOne (k : Nat) (hk : k < 3) :
    (TwoCursor.mk nvProofR1 (148 + 80 * k) 19940).readFrontExt5 =
      some (⟨nvProofR1, 148 + 80 * k + 40, 19940⟩, GoldilocksExt5.one) := by
  unfold TwoCursor.readFrontExt5
  have hcond : (148 + 80 * k + 40 ≤ 19940 && 19940 ≤ nvProofR1.size) = true := by
    rw [nvProofR1_size]; simp; omega
  rw [hcond, ite_eq_left rfl]
  have hof : GoldilocksExt5.ofBytesAt? nvProofR1 (148 + 80 * k) = some GoldilocksExt5.one :=
    goldilocksExt5_ofBytesAt?_of_slice nvProofR1 (148 + 80 * k) GoldilocksExt5.one
      (by rw [nvProofR1_size]; omega) fun j hj => by
        rw [nvProofR1_get!_scSlice k hk j (by omega)]
        unfold nvScOneZero
        rw [byteArray_get!_append _ _ j (by rw [nvExt5Bytes_size, nvZeroBytes_size]; omega),
          ite_eq_left (by rw [nvExt5Bytes_size]; exact hj)]
  rw [hof]; rfl

theorem nvProofR1_readFrontExt5_scZero (k : Nat) (hk : k < 3) :
    (TwoCursor.mk nvProofR1 (148 + 80 * k + 40) 19940).readFrontExt5 =
      some (⟨nvProofR1, 148 + 80 * (k + 1), 19940⟩, GoldilocksExt5.zero) := by
  have h := readFrontExt5_zero_of_get! (bs := nvProofR1) (f := 148 + 80 * k + 40) (b := 19940)
    (by omega) (by rw [nvProofR1_size]) fun j hj => by
      rw [show 148 + 80 * k + 40 + j = 148 + 80 * k + (40 + j) by omega,
        nvProofR1_get!_scSlice k hk (40 + j) (by omega)]
      unfold nvScOneZero
      rw [byteArray_get!_append _ _ (40 + j) (by rw [nvExt5Bytes_size, nvZeroBytes_size]; omega),
        ite_eq_right (by rw [nvExt5Bytes_size]; omega), nvExt5Bytes_size,
        show 40 + j - 40 = j by omega,
        byteArray_get!_eq_data (by rw [nvZeroBytes_size]; exact hj)]
      simp [nvZeroBytes]
  simpa only [show 148 + 80 * k + 40 + 40 = 148 + 80 * (k + 1) by omega] using h

theorem nvProofR1_readFrontBase {f b : Nat} (hlo : 388 ≤ f) (hfHi : f + 8 ≤ 13668)
    (hle : f + 8 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProofR1 f b).readFrontBase = some (⟨nvProofR1, f + 8, b⟩, Goldilocks.zero) := by
  unfold TwoCursor.readFrontBase TwoCursor.readFrontU64 TwoCursor.getU64LE
  have hcond : (f + 8 ≤ b && b ≤ nvProofR1.size) = true := by
    rw [nvProofR1_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hw : LittleEndian.word64 nvProofR1 f = 0 := by
    unfold LittleEndian.word64
    have hb_zero : ∀ j < 8, LittleEndian.byteOrZero nvProofR1 (f + j) = 0 := fun j hj => by
      unfold LittleEndian.byteOrZero
      rw [dite_eq_left (by rw [nvProofR1_size]; omega)]
      exact nvProofR1_byte_zero (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have h0 := hb_zero 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hb_zero 1 (by omega), hb_zero 2 (by omega), hb_zero 3 (by omega),
      hb_zero 4 (by omega), hb_zero 5 (by omega), hb_zero 6 (by omega), hb_zero 7 (by omega)]
    decide
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  rw [hw, hc0]; rfl

theorem nvProofR1_readFrontDigest64 {f b : Nat}
    (hr : (4 ≤ f ∧ f + 64 ≤ 148) ∨ (388 ≤ f ∧ f + 64 ≤ 13668))
    (hle : f + 64 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProofR1 f b).readFrontDigest64 =
      some (⟨nvProofR1, f + 64, b⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes
  have hcond : (f + 64 ≤ b && b ≤ nvProofR1.size) = true := by
    rw [nvProofR1_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [nvProofR1_extract_zero (by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩))]
  have hsz : f + 64 - f = 64 := by omega
  rw [hsz]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

theorem nvProofR1_readBackBytes_zero {f b n : Nat}
    (hr : (388 ≤ b - n ∧ b ≤ 13668) ∨ (13988 ≤ b - n ∧ b ≤ 19940)) (hle : f + n ≤ b) :
    (TwoCursor.mk nvProofR1 f b).readBackBytes n = some (⟨nvProofR1, f, b - n⟩, nvZeroBytes n) := by
  have hb : b ≤ 19940 := by omega
  simp only [TwoCursor.readBackBytes, nvProofR1_size, hle, hb, decide_true, Bool.and_self, ↓reduceIte]
  rw [nvProofR1_extract_zero (by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩); exact Or.inr (Or.inr ⟨h1, h2⟩))]
  have hsz : b - (b - n) = n := by omega
  rw [hsz]

theorem nvProofR1_readBackLeaf3 {f : Nat} (hf : f + 320 ≤ 13988) :
    (TwoCursor.mk nvProofR1 f 13988).readBackBytes 320 = some (⟨nvProofR1, f, 13668⟩, nvLeaf3Bytes) := by
  simp only [TwoCursor.readBackBytes, nvProofR1_size, hf, show 13988 ≤ 19940 by decide,
    decide_true, Bool.and_self, ↓reduceIte, show 13988 - 320 = 13668 by rfl]
  rw [nvProofR1_extract_leaf3]

theorem nvProofR1_readBackDigest64 {f b : Nat}
    (hr : (388 ≤ b - 64 ∧ b ≤ 13668) ∨ (13988 ≤ b - 64 ∧ b ≤ 19940)) (hle : f + 64 ≤ b) :
    (TwoCursor.mk nvProofR1 f b).readBackDigest64 =
      some (⟨nvProofR1, f, b - 64⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readBackDigest64
  rw [nvProofR1_readBackBytes_zero hr hle]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

private theorem nvR1_readAndVerifyPrunedOpening {f b logLeaves qCount payloadBytes : Nat}
    (hq : 0 < qCount) (hl : 0 < logLeaves) (leaf : ByteArray)
    (hread : (TwoCursor.mk nvProofR1 f b).readBackBytes payloadBytes =
      some (⟨nvProofR1, f, b - payloadBytes⟩, leaf))
    (hsibRange : (388 ≤ b - (payloadBytes + 64 * logLeaves) ∧ b - payloadBytes ≤ 13668) ∨
      (13988 ≤ b - (payloadBytes + 64 * logLeaves) ∧ b - payloadBytes ≤ 19940))
    (hle : f + (payloadBytes + 64 * logLeaves) ≤ b) :
    readAndVerifyPrunedOpeningWith emptyH ⟨nvProofR1, f, b⟩ V7Challenger.zeroDigest logLeaves
      (Array.replicate qCount 0) payloadBytes 0 .whirLeaf =
      some (⟨nvProofR1, f, b - (payloadBytes + 64 * logLeaves)⟩, Array.replicate qCount leaf) := by
  unfold readAndVerifyPrunedOpeningWith
  have hemp : (Array.replicate qCount 0).isEmpty = false := by simp [Array.isEmpty]; omega
  have hall : (Array.replicate qCount 0).all (· < 2 ^ logLeaves) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [Array.getElem_replicate]
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true,
    nv_uniqueSortedIndices_zero hq, nv_countMissingSiblings_zero]
  have happ : leaf ++ ByteArray.empty = leaf := by
    apply ByteArray.ext; apply Array.ext <;> simp
  have hlu : lookupBytes [(0, leaf)] 0 = some leaf := rfl
  simp only [List.forIn_cons, List.forIn_nil, Nat.lt_irrefl, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, hread, happ, Option.pure_def,
    range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin (logLeaves + 1) => (TwoCursor.mk nvProofR1 f (b - payloadBytes - 64 * i.val),
      Array.replicate i.val V7Challenger.zeroDigest))]
  · simp only [Fin.last, Option.bind_some]
    rw [← Array.forIn_toList, Array.toList_replicate,
      list_forIn_option_fin (fun i : Fin ((List.replicate qCount 0).length + 1) =>
        (Array.replicate i.val #[#[leaf]], Array.replicate i.val leaf))]
    · simp only [Fin.last, List.length_replicate, Option.bind_some]
      have hvm := prunedMmcs_verifyMultiBatch_allZero (whirMerkleHasherWith emptyH .whirLeaf)
        (logLeaves := logLeaves) hq leaf V7Challenger.zeroDigest (fun _ => V7Challenger.zeroDigest)
        (by simp [whirMerkleHasherWith, emptyH_hashBytes])
        (fun _ _ => emptyH_compressPair .whirNode _ _) rfl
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
    have hrg : (388 ≤ b - payloadBytes - 64 * i.val - 64 ∧ b - payloadBytes - 64 * i.val ≤ 13668) ∨
        (13988 ≤ b - payloadBytes - 64 * i.val - 64 ∧ b - payloadBytes - 64 * i.val ≤ 19940) := by
      rcases hsibRange with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have hrb := nvProofR1_readBackDigest64 (f := f) (b := b - payloadBytes - 64 * i.val) hrg (by omega)
    rw [hrb, Option.bind_some]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (congrArg (TwoCursor.mk nvProofR1 f) (by omega))
        (array_replicate_push i.val V7Challenger.zeroDigest))

private theorem nvR1_combineBaseColsLeaf_zero :
    combineBaseColsLeaf (Array.replicate 20 (Array.replicate 8 Goldilocks.zero))
      GoldilocksExt5.zero 8 = some (Array.replicate 8 GoldilocksExt5.zero) := by
  have hemb0 : GoldilocksExt5.embed Goldilocks.zero = GoldilocksExt5.zero := by decide
  have hall : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).all (fun col => col.size == 8) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [Array.getElem_replicate]
  unfold combineBaseColsLeaf
  have hemp : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).isEmpty = false := by
    simp [Array.isEmpty]
  rw [hemp, ite_eq_right Bool.false_ne_true, hall]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_replicate]
  congr 1
  have hinner : ∀ u < 8,
      (forIn (m := Id) (List.range 20) GoldilocksExt5.zero (fun (c : Nat) (acc : GoldilocksExt5) =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero 20)[c]!.mul
          (GoldilocksExt5.embed (((Array.replicate 20 (Array.replicate 8 Goldilocks.zero))[c]!)[u]!))))))).run =
        GoldilocksExt5.zero := fun u hu => by
    exact list_range_forIn_id_fin (fun _ : Fin 21 => GoldilocksExt5.zero) rfl (fun i => by
      dsimp only [Pure.pure, Id.run]
      rw [getElem!_pos (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)) i.val (by simp),
        Array.getElem_replicate, getElem!_pos _ u (by simp; omega), Array.getElem_replicate,
        hemb0, nv_mul_zero, nv_zero_add])
  change (forIn (m := Id) [0:8] (Array.mkEmpty 8) _).run = _
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  exact list_range_forIn_id_fin (fun i : Fin 9 => Array.replicate i.val GoldilocksExt5.zero) rfl (fun i => by
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi := hinner i.val i.isLt
    change (do
      let __s_1 ← forIn (m := Id) (List.range 20) GoldilocksExt5.zero (fun (c : Nat) (acc : GoldilocksExt5) =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero 20)[c]!.mul
          (GoldilocksExt5.embed (((Array.replicate 20 (Array.replicate 8 Goldilocks.zero))[c]!)[i.val]!))))))
      pure (ForInStep.yield ((Array.replicate i.val GoldilocksExt5.zero).push __s_1))).run = _
    rw [Id.run_bind, hi]
    exact congrArg ForInStep.yield (array_replicate_push i.val GoldilocksExt5.zero))

private theorem nvR1_hfq_r0 : ∀ (n : Nat) (acc : Array (GoldilocksExt5 × GoldilocksExt5)),
    n ≤ 100 →
    forIn (m := Option) (List.range n) acc (fun i out =>
      (decodeBaseColsLeaf (Array.replicate 100 nvLeaf0Bytes)[i]! 20 8).bind fun cols =>
        (combineBaseColsLeaf (cols.extract 0 20) GoldilocksExt5.zero 8).bind fun combinedVals =>
          (cosetLeafPoint 25 22 (Array.replicate 100 0)[i]!).bind fun xLeaf =>
            (foldCosetLeaf combinedVals xLeaf (Array.replicate 3 GoldilocksExt5.zero)).bind fun __x =>
              pure (ForInStep.yield (out.push (GoldilocksExt5.embed __x.2, __x.1)))) =
    some (acc ++ Array.replicate n (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  intro n; induction n with
  | zero => intro acc _; simp
  | succ n ih =>
    intro acc hn
    rw [List.range_succ, list_forIn_option_append_of_yield _ (fun i out r hr => by
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        exact ⟨_, Option.some.inj hr.symm⟩),
      ih acc (by omega), Option.bind_some]
    simp only [List.forIn_cons, List.forIn_nil]
    rw [getElem!_pos _ n (by simp; omega), getElem!_pos _ n (by simp; omega),
      Array.getElem_replicate, Array.getElem_replicate]
    have hdec := nv_decodeBaseColsLeaf_zero 20 8
    change decodeBaseColsLeaf nvLeaf0Bytes 20 8 =
      some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)) at hdec
    have hextr : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
        Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
      apply Array.ext; simp; intro k hk1 hk2; simp
    rw [hdec]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hextr, nvR1_combineBaseColsLeaf_zero]; simp only [Option.bind_some]
    rw [nv_cosetLeafPoint_zero 25 22 (by decide) (by decide)]; simp only [Option.bind_some]
    rw [nv_foldCosetLeaf_zero]; simp only [Option.bind_some, Option.pure_def]
    exact congrArg some (array_append_replicate_push acc n (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))

private theorem nvR1_scCh_step (ch : V7Challenger) (hz : ZeroSqueezeChWith emptyH ch)
    (c0 c2 : GoldilocksExt5) :
    ∃ ch', sampleChallengeExt5With emptyH
      (observeTaggedWith emptyH ch .whirSumcheck (encodeSumcheckRound c0 c2)) =
      some (ch', GoldilocksExt5.zero) ∧ ZeroSqueezeChWith emptyH ch' := by
  have hobs : observeTaggedWith emptyH ch .whirSumcheck (encodeSumcheckRound c0 c2) =
      { ch with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hz.1, byteArray_empty_append_nv]; rfl
  have hfl := chFlushWith_emptyH
    (c := { ch with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hz.2.1 hz.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨ch', hs, hz', _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl.2
  exact ⟨ch', by rw [hobs, sampleChallengeExt5With_eq_flush]; exact hs, hz'⟩

private theorem nvR1_runSumcheck_zero :
    ∀ (k f b : Nat) (ch : V7Challenger),
      388 ≤ f → f + 80 * k ≤ 13668 → f + 80 * k ≤ b → b ≤ 19940 →
      ZeroSqueezeChWith emptyH ch →
      ∃ ch',
        runSumcheckRoundsWith emptyH ⟨nvProofR1, f, b⟩ ch GoldilocksExt5.zero k =
          some (⟨nvProofR1, f + 80 * k, b⟩, ch', GoldilocksExt5.zero,
            Array.replicate k GoldilocksExt5.zero) ∧
        ZeroSqueezeChWith emptyH ch' := by
  have hchain : ∀ (k : Nat) (ch : V7Challenger), ZeroSqueezeChWith emptyH ch →
      ∃ chs : Fin (k + 1) → V7Challenger, chs 0 = ch ∧
        (∀ i : Fin k, sampleChallengeExt5With emptyH
          (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
            (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
          some (chs i.succ, GoldilocksExt5.zero)) ∧
        ZeroSqueezeChWith emptyH (chs (Fin.last k)) := by
    intro k; induction k with
    | zero => intro ch hz; exact ⟨fun _ => ch, rfl, fun i => Fin.elim0 i, hz⟩
    | succ k ih =>
      intro ch hz
      obtain ⟨chs, h0, hsteps, hzL⟩ := ih ch hz
      obtain ⟨chF, hstepF, hzF⟩ := nvR1_scCh_step (chs (Fin.last k)) hzL GoldilocksExt5.zero GoldilocksExt5.zero
      refine ⟨Fin.snoc chs chF, by simpa [Fin.snoc] using h0, fun i => ?_, by simpa [Fin.snoc_last] using hzF⟩
      refine Fin.lastCases (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hstepF) (fun j => ?_) i
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hsteps j
  intro k f b ch hlo hfHi hle hb hz
  obtain ⟨chs, h0, hsteps, hzL⟩ := hchain k ch hz
  refine ⟨chs (Fin.last k), ?_, hzL⟩
  let curs : Fin (k + 1) → TwoCursor := fun i => ⟨nvProofR1, f + 80 * i.val, b⟩
  have hrun := runSumcheckRoundsWith_of_zero_steps k curs chs (fun i => by
    have hi : i.val < k := i.isLt
    refine ⟨⟨nvProofR1, f + 80 * i.val + 40, b⟩, ?_, ?_, hsteps i⟩
    · simpa [curs] using nvProofR1_readFrontExt5_zero (f := f + 80 * i.val) (b := b)
        (Or.inr ⟨by omega, by omega⟩) (by omega) hb
    · have hadd : f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) := by omega
      simpa [curs, hadd] using nvProofR1_readFrontExt5_zero (f := f + 80 * i.val + 40) (b := b)
        (Or.inr ⟨by omega, by omega⟩) (by omega) hb)
  simpa [curs, h0, Fin.last] using hrun

private theorem nvR1_runSumcheck_oneStay (ch : V7Challenger) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      runSumcheckRoundsWith emptyH ⟨nvProofR1, 148, 19940⟩ ch GoldilocksExt5.one 3 =
        some (⟨nvProofR1, 388, 19940⟩, ch', GoldilocksExt5.one, Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith emptyH ch' := by
  have hstep1 :
      sumcheckCheckDeg2 GoldilocksExt5.one GoldilocksExt5.one
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.one GoldilocksExt5.zero)
        GoldilocksExt5.zero = true ∧
      sumcheckEvalDeg2 GoldilocksExt5.one
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.one GoldilocksExt5.zero)
        GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.one := by decide
  obtain ⟨c1, hs1, hz1⟩ := nvR1_scCh_step ch hz GoldilocksExt5.one GoldilocksExt5.zero
  obtain ⟨c2, hs2, hz2⟩ := nvR1_scCh_step c1 hz1 GoldilocksExt5.one GoldilocksExt5.zero
  obtain ⟨c3, hs3, hz3⟩ := nvR1_scCh_step c2 hz2 GoldilocksExt5.one GoldilocksExt5.zero
  let chs : Fin 4 → V7Challenger := ![ch, c1, c2, c3]
  refine ⟨c3, ?_, hz3⟩
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin 4 => (TwoCursor.mk nvProofR1 (148 + 80 * i.val) 19940, chs i,
      GoldilocksExt5.one, Array.replicate i.val GoldilocksExt5.zero))]
  · rfl
  · rfl
  · intro i
    have hi : i.val < 3 := i.isLt
    have hr1 := nvProofR1_readFrontExt5_scOne i.val hi
    have hr2 := nvProofR1_readFrontExt5_scZero i.val hi
    have hsc : sampleChallengeExt5With emptyH
        (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.one GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero) := by
      fin_cases i; exact hs1; exact hs2; exact hs3
    dsimp only
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Option.bind_eq_bind, hr1, Option.bind_some, Option.bind_eq_bind, hr2, Option.bind_some]
    dsimp only
    rw [hstep1.1, Bool.not_true, ite_eq_right Bool.false_ne_true,
      Option.bind_eq_bind, hsc, Option.bind_some, hstep1.2]
    simp only [Option.pure_def]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push i.val GoldilocksExt5.zero))))

private theorem nvR1_runSumcheck_oneDrop (ch : V7Challenger) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      runSumcheckRoundsWith emptyH ⟨nvProofR1, 540, 17252⟩ ch GoldilocksExt5.one 3 =
        some (⟨nvProofR1, 780, 17252⟩, ch', GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith emptyH ch' := by
  have hdrop :
      sumcheckCheckDeg2 GoldilocksExt5.one GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero = true ∧
      sumcheckEvalDeg2 GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
  obtain ⟨c1, hs1, hz1⟩ := nvR1_scCh_step ch hz GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c2, hs2, hz2⟩ := nvR1_scCh_step c1 hz1 GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c3, hs3, hz3⟩ := nvR1_scCh_step c2 hz2 GoldilocksExt5.zero GoldilocksExt5.zero
  let chs : Fin 4 → V7Challenger := ![ch, c1, c2, c3]
  refine ⟨c3, ?_, hz3⟩
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin 4 => (TwoCursor.mk nvProofR1 (540 + 80 * i.val) 17252, chs i,
      if i.val = 0 then GoldilocksExt5.one else GoldilocksExt5.zero,
      Array.replicate i.val GoldilocksExt5.zero))]
  · rfl
  · rfl
  · intro i
    have hr1 := nvProofR1_readFrontExt5_zero (f := 540 + 80 * i.val) (b := 17252)
      (Or.inr ⟨by omega, by omega⟩) (by omega) (by decide)
    have hr2 : (TwoCursor.mk nvProofR1 (540 + 80 * i.val + 40) 17252).readFrontExt5 =
        some (⟨nvProofR1, 540 + 80 * (i.val + 1), 17252⟩, GoldilocksExt5.zero) := by
      simpa only [show 540 + 80 * i.val + 40 + 40 = 540 + 80 * (i.val + 1) by omega] using
        nvProofR1_readFrontExt5_zero (f := 540 + 80 * i.val + 40) (b := 17252)
          (Or.inr ⟨by omega, by omega⟩) (by omega) (by decide)
    have hsc : sampleChallengeExt5With emptyH
        (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero) := by
      fin_cases i; exact hs1; exact hs2; exact hs3
    dsimp only
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Option.bind_eq_bind, hr1, Option.bind_some, Option.bind_eq_bind, hr2, Option.bind_some]
    dsimp only
    fin_cases i
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [hdrop.1, Bool.not_true, ite_eq_right Bool.false_ne_true,
        Option.bind_eq_bind, hsc, Option.bind_some, hdrop.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 0 GoldilocksExt5.zero))))
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 1 GoldilocksExt5.zero))))
    · simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 2 GoldilocksExt5.zero))))

private theorem nvR1_readOod {f b : Nat} {ch : V7Challenger}
    (hr : (4 ≤ f ∧ f + 80 ≤ 148) ∨ (388 ≤ f ∧ f + 80 ≤ 13668))
    (hle : f + 80 ≤ b) (hb : b ≤ 19940) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      readOodSamplesWith emptyH ⟨nvProofR1, f, b⟩ ch 2 =
        some (⟨nvProofR1, f + 80, b⟩, ch',
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      ch'.absorbDomain = .whirAbsorb ∧ ch'.squeezeDomain = .whirSqueeze ∧
      ch'.pending = digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest := by
  obtain ⟨c1, h1, hz1, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz
  obtain ⟨c2, h2, hz2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz1
  have hobs1 : observeTaggedWith emptyH c2 .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hz2.1, byteArray_empty_append_nv]; rfl
  have hobs2 : observeTaggedWith emptyH
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes]; rfl
  have hr0 := nvProofR1_readFrontExt5_zero (f := f) (b := b) (by omega) (by omega) hb
  have hr1 := nvProofR1_readFrontExt5_zero (f := f + 40) (b := b) (by omega) (by omega) hb
  refine ⟨{ c2 with
      pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
      outWords := #[], outPos := 8 }, ?_, hz2.2.1, hz2.2.2.1, rfl⟩
  unfold readOodSamplesWith
  simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, h1, h2, hr0, hr1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
  exact congrArg some (Prod.ext (congrArg (fun x => TwoCursor.mk nvProofR1 x b) (by omega)) rfl)

private theorem nvR1_postSc_mid {f b qCount logL : Nat} {t1 : V7Challenger}
    (hlo : 388 ≤ f) (hfHi : f + 152 ≤ 13668) (hbLo : 13988 ≤ b - (320 + 64 * logL))
    (hle : f + 152 + (320 + 64 * logL) ≤ b) (hb : b ≤ 19940) (hq : 0 < qCount) (hl : 0 < logL)
    (hl64 : logL < 64) (hzt1 : ZeroSqueezeChWith emptyH t1) :
    ∃ (t3 t4 t5 t6 : V7Challenger),
      ZeroSqueezeChWith emptyH t6 ∧
      (TwoCursor.mk nvProofR1 f b).readFrontDigest64 =
        some (⟨nvProofR1, f + 64, b⟩, V7Challenger.zeroDigest) ∧
      readOodSamplesWith emptyH ⟨nvProofR1, f + 64, b⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
        some (⟨nvProofR1, f + 144, b⟩, t3,
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      checkRoundPowWith emptyH ⟨nvProofR1, f + 144, b⟩ t3 28 = some (⟨nvProofR1, f + 152, b⟩, t4) ∧
      sampleQueryIndicesWith emptyH t4 logL qCount = some (t5, Array.replicate qCount 0) ∧
      readAndVerifyPrunedOpeningWith emptyH ⟨nvProofR1, f + 152, b⟩ V7Challenger.zeroDigest
        logL (Array.replicate qCount 0) 320 0 .whirLeaf =
        some (⟨nvProofR1, f + 152, b - (320 + 64 * logL)⟩, Array.replicate qCount (nvZeroBytes 320)) ∧
      sampleChallengeExt5With emptyH t5 = some (t6, GoldilocksExt5.zero) := by
  have hrd := nvProofR1_readFrontDigest64 (f := f) (b := b) (Or.inr ⟨hlo, by omega⟩) (by omega) hb
  have hobsR : t1.observeDigest64 V7Challenger.zeroDigest =
      { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [hzt1.1, byteArray_empty_append_nv]; rfl
  have hflR := chFlushWith_emptyH
    (c := { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t3, hoods, ht3a, ht3s, ht3p⟩ :=
    nvR1_readOod (f := f + 64) (b := b) (Or.inr ⟨by omega, by omega⟩) (by omega) hb hflR.2
  have hoods' : readOodSamplesWith emptyH ⟨nvProofR1, f + 64, b⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
      some (⟨nvProofR1, f + 144, b⟩, t3,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
    rw [show f + 64 + 80 = f + 144 by omega] at hoods
    unfold readOodSamplesWith at hoods ⊢
    simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
      List.forIn_cons, List.forIn_nil] at hoods ⊢
    rwa [sampleChallengeExt5With_eq_flush, hobsR]
  have hflP := chFlushWith_emptyH ht3a ht3s (by rw [ht3p, digest64PairBytes_size]; decide)
  let t4 := (chFlushWith emptyH t3).observeDigest64 V7Challenger.zeroDigest
  have hpow : checkRoundPowWith emptyH ⟨nvProofR1, f + 144, b⟩ t3 28 = some (⟨nvProofR1, f + 152, b⟩, t4) :=
    checkRoundPowWith_of_step rfl
      (nvProofR1_readFrontBase (f := f + 144) (b := b) (by omega) (by omega) (by omega) hb)
      (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hflP.1]))
      checkPowDigest_zero
  have hobsQ : t4 =
      { chFlushWith emptyH t3 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [hflP.2.1, byteArray_empty_append_nv]; rfl
  have hflQ := chFlushWith_emptyH
    (c :=
      { chFlushWith emptyH t3 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hflP.2.2.1 hflP.2.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t5, hqs5, hzt5, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hflQ.2 hl64
  rw [← hobsQ, ← sampleQueryIndicesWith_eq_flush emptyH t4 logL qCount hq] at hqs5
  obtain ⟨t6, hsh6, hzt6, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5
  have hopen := nvR1_readAndVerifyPrunedOpening (f := f + 152) (b := b) (logLeaves := logL)
    (qCount := qCount) (payloadBytes := 320) hq hl (nvZeroBytes 320)
    (nvProofR1_readBackBytes_zero (Or.inr ⟨by omega, hb⟩) (by omega))
    (Or.inr ⟨hbLo, by omega⟩) (by omega)
  exact ⟨t3, t4, t5, t6, hzt6, hrd, hoods', hpow, hqs5, hopen, hsh6⟩

private theorem nvR1_glued_const (claim : GoldilocksExt5) (qCount foldStart : Nat)
    (glued : Array GluedClaim) (hq : 0 < qCount) :
    let glA := glued ++ Array.replicate 2 { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
    let glB := glA ++ Array.replicate qCount { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
    (List.range 2).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) i =>
      let (oodPt, oodVal) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
      let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + i]!
      (st.1.add (sc.mul oodVal), st.2.push { foldStart := foldStart, scalar := sc, point := oodPt }))
      (claim, glued) = (claim, glA) ∧
    (List.range qCount).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
      let (pt, fv) := (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
      let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 2 + j]!
      (st.1.add (sc.mul fv), st.2.push { foldStart := foldStart, scalar := sc, point := pt }))
      (claim, glA) = (claim, glB) := by
  have hadd0 : claim.add GoldilocksExt5.zero = claim := by
    apply goldilocksExt5_toModel_injective
    change GoldilocksExt5.toModel (claim + 0) = GoldilocksExt5.toModel claim
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_zero, add_zero]
  have hsp0 : ∀ k < 2 + qCount, (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + k]! =
      GoldilocksExt5.zero := fun k hk => by
    rw [nv_powersExt5_zero, getElem!_pos _ (1 + k) (by simp; omega),
      Array.getElem_append_right (by simp)]; simp
  refine ⟨?_, ?_⟩
  · rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, hsp0 0 (by omega), hsp0 1 (by omega),
      show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)])[0]! = (GoldilocksExt5.zero, GoldilocksExt5.zero) from rfl,
      show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)])[1]! = (GoldilocksExt5.zero, GoldilocksExt5.zero) from rfl,
      nv_mul_zero, hadd0]
    have h1 := array_append_replicate_push glued 0
      ({ foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero } : GluedClaim)
    have h2 := array_append_replicate_push glued 1
      ({ foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero } : GluedClaim)
    simp only [Array.replicate_zero, Array.append_empty] at h1
    exact congrArg (claim, ·) (by rw [h1, h2])
  · have hgen : ∀ k ≤ qCount,
        (List.range k).foldl (fun (st : GoldilocksExt5 × Array GluedClaim) j =>
          let (pt, fv) := (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))[j]!
          let sc := (powersExt5 GoldilocksExt5.zero (2 + qCount + 1))[1 + 2 + j]!
          (st.1.add (sc.mul fv), st.2.push { foldStart := foldStart, scalar := sc, point := pt }))
          (claim, glued ++ Array.replicate 2 { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }) =
        (claim, (glued ++ Array.replicate 2 { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }) ++
          Array.replicate k { foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        rw [List.range_succ, List.foldl_append, ihk (by omega), List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [getElem!_pos _ k (by simp; omega), Array.getElem_replicate,
          show 1 + 2 + k = 1 + (2 + k) by omega, hsp0 (2 + k) (by omega), nv_mul_zero, hadd0]
        exact congrArg (claim, ·) (array_append_replicate_push _ k
          ({ foldStart := foldStart, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt } : GluedClaim))
    exact hgen qCount le_rfl

/-- **Executable Acceptance on `(emptyDB, nvP, nvEvalPoint, nvTargetsR1, nvProofR1)`:**
Round `0` exits with `claimAfter0 = 1`, Round `1` step `0` drops `1 ↦ 0`, and Rounds `1..3` +
Terminal Sumcheck accept! -/
theorem nvR1_verify_accepts :
    Cryptix.CertiWHIR.verifyTransparentMultiWith emptyH nvP nvEvalPoint nvTargetsR1 nvProofR1 = true := by
  have hch0 : initWhirChallengerMultiWith emptyH nvP nvEvalPoint nvTargetsR1 =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } :=
    initWhirChallengerMultiWith_of_hash (emptyH_hashBytes .whirTranscriptInit _)
      (emptyH_hashBytes .whirAbsorb _) rfl rfl
  have hobs0 : (initWhirChallengerMultiWith emptyH nvP nvEvalPoint nvTargetsR1).observeDigest64
      V7Challenger.zeroDigest =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
    rw [hch0]; unfold V7Challenger.observeDigest64 V7Challenger.observeBytes; simp [digest64Bytes]
  have hfl1 := chFlushWith_emptyH
    (c :=
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 })
    rfl rfl (by rw [digest64Bytes_size]; decide)
  obtain ⟨ch2, hbg0, hzch2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl1.2
  have hbg : sampleChallengeExt5With emptyH
      ((initWhirChallengerMultiWith emptyH nvP nvEvalPoint nvTargetsR1).observeDigest64
        V7Challenger.zeroDigest) = some (ch2, GoldilocksExt5.zero) := by
    rw [hobs0, sampleChallengeExt5With_eq_flush]; exact hbg0
  obtain ⟨ch3, hoods0, hch3a, hch3s, hch3p⟩ :=
    nvR1_readOod (f := 68) (b := 19940) (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide) hzch2
  have hfl2 := chFlushWith_emptyH hch3a hch3s (by rw [hch3p, digest64PairBytes_size]; decide)
  obtain ⟨ch4, hcomb0, hzch4, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl2.2
  have hcomb : sampleChallengeExt5With emptyH ch3 = some (ch4, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush]; exact hcomb0
  -- Batched target = 1, claim0 = 1
  have hbt_fold :
      forIn (m := Option) [0:nvTargetsR1.size] GoldilocksExt5.zero (fun c acc =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero nvTargetsR1.size)[c]!.mul
          nvTargetsR1[c]!)))) = some GoldilocksExt5.one := by
    rw [option_forIn_range_yield_eq_foldl]
    have hsz : nvTargetsR1.size = 20 := by simp [nvTargetsR1]
    rw [hsz, nv_powersExt5_zero]
    have hstep : ∀ k ≤ 19,
        (List.range k).foldl (fun (acc : GoldilocksExt5) i =>
          acc.add ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[1 + i]!.mul
            nvTargetsR1[1 + i]!)) GoldilocksExt5.one = GoldilocksExt5.one := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
        rw [getElem!_pos _ (1 + k) (by simp; omega), Array.getElem_append_right (by simp),
          Array.getElem_replicate, nv_zero_mul]
        decide
    have hsplit : List.range 20 = [0] ++ (List.range 19).map (fun i => 1 + i) := by decide
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    have h0 : GoldilocksExt5.zero.add
        ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[0]!.mul nvTargetsR1[0]!) =
        GoldilocksExt5.one := by decide
    rw [h0, hstep 19 le_rfl]
  have hcl0_fold :
      forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] GoldilocksExt5.one (fun i acc =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero
          ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul
          (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!.2)))) = some GoldilocksExt5.one := by
    rw [option_forIn_range_yield_eq_foldl]; decide
  -- Round 0 (`claim = 1 -> 1`)
  obtain ⟨t1R0, hsc0, hzt1R0⟩ := nvR1_runSumcheck_oneStay ch4 hzch4
  have hrd0 := nvProofR1_readFrontDigest64 (f := 388) (b := 19940) (Or.inr ⟨by decide, by decide⟩) (by decide) (by decide)
  have hobsR0 : t1R0.observeDigest64 V7Challenger.zeroDigest =
      { t1R0 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold V7Challenger.observeDigest64 V7Challenger.observeBytes; rw [hzt1R0.1, byteArray_empty_append_nv]; rfl
  have hflR0 := chFlushWith_emptyH
    (c := { t1R0 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hzt1R0.2.1 hzt1R0.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t3R0, hoods1_0, ht3R0a, ht3R0s, ht3R0p⟩ :=
    nvR1_readOod (f := 452) (b := 19940) (Or.inr ⟨by decide, by decide⟩) (by decide) (by decide) hflR0.2
  have hoods1 : readOodSamplesWith emptyH ⟨nvProofR1, 452, 19940⟩ (t1R0.observeDigest64 V7Challenger.zeroDigest) 2 =
      some (⟨nvProofR1, 532, 19940⟩, t3R0,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
    unfold readOodSamplesWith at hoods1_0 ⊢
    simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
      List.forIn_cons, List.forIn_nil] at hoods1_0 ⊢
    rwa [sampleChallengeExt5With_eq_flush, hobsR0]
  have hflP0 := chFlushWith_emptyH ht3R0a ht3R0s (by rw [ht3R0p, digest64PairBytes_size]; decide)
  let t4R0 := (chFlushWith emptyH t3R0).observeDigest64 V7Challenger.zeroDigest
  have hpow0 : checkRoundPowWith emptyH ⟨nvProofR1, 532, 19940⟩ t3R0 28 = some (⟨nvProofR1, 540, 19940⟩, t4R0) :=
    checkRoundPowWith_of_step rfl
      (nvProofR1_readFrontBase (f := 532) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hflP0.1]))
      checkPowDigest_zero
  have hobsQ0 : t4R0 =
      { chFlushWith emptyH t3R0 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold t4R0 V7Challenger.observeDigest64 V7Challenger.observeBytes; rw [hflP0.2.1, byteArray_empty_append_nv]; rfl
  have hflQ0 := chFlushWith_emptyH
    (c :=
      { chFlushWith emptyH t3R0 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hflP0.2.2.1 hflP0.2.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t5R0, hqs0, hzt5R0, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hflQ0.2 (by decide : 22 < 64)
  rw [← hobsQ0, ← sampleQueryIndicesWith_eq_flush emptyH t4R0 22 100 (by decide)] at hqs0
  obtain ⟨t6R0, hsh0, hzt6R0, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5R0
  have hopen0 := nvR1_readAndVerifyPrunedOpening (f := 540) (b := 19940) (logLeaves := 22)
    (qCount := 100) (payloadBytes := 1280) (by decide) (by decide) nvLeaf0Bytes
    (nvProofR1_readBackBytes_zero (Or.inr ⟨by decide, by decide⟩) (by decide))
    (Or.inr ⟨by decide, by decide⟩) (by decide)
  let gl0A : Array GluedClaim := #[] ++ Array.replicate 2 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
  let gl0 : Array GluedClaim := gl0A ++ Array.replicate 100 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
  obtain ⟨hgl0A, hgl0B⟩ := nvR1_glued_const GoldilocksExt5.one 100 3 #[] (by decide)
  -- Round 1 (`claim = 1 -> 0`!)
  obtain ⟨t1R1, hscR1, hzt1R1⟩ := nvR1_runSumcheck_oneDrop t6R0 hzt6R0
  obtain ⟨t3R1, t4R1, t5R1, chR1, hzR1, hrdR1, hoodsR1, hpowR1, hqsR1, hopenR1, hshR1⟩ :=
    nvR1_postSc_mid (f := 780) (b := 17252) (qCount := 70) (logL := 21)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hzt1R1
  let gl1A := gl0 ++ Array.replicate 2 { foldStart := 6, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
  let gl1 := gl1A ++ Array.replicate 70 { foldStart := 6, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
  obtain ⟨hgl1A, hgl1B⟩ := nvR1_glued_const GoldilocksExt5.zero 70 6 gl0 (by decide)
  -- Round 2 (`claim = 0 -> 0`)
  obtain ⟨t1R2, hscR2, hzt1R2⟩ := nvR1_runSumcheck_zero 3 932 15588 chR1
    (by decide) (by decide) (by decide) (by decide) hzR1
  obtain ⟨t3R2, t4R2, t5R2, chR2, hzR2, hrdR2, hoodsR2, hpowR2, hqsR2, hopenR2, hshR2⟩ :=
    nvR1_postSc_mid (f := 1172) (b := 15588) (qCount := 54) (logL := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hzt1R2
  let gl2A := gl1 ++ Array.replicate 2 { foldStart := 9, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
  let gl2 := gl2A ++ Array.replicate 54 { foldStart := 9, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
  obtain ⟨hgl2A, hgl2B⟩ := nvR1_glued_const GoldilocksExt5.zero 54 9 gl1 (by decide)
  have hgl2 : ∀ g ∈ gl2.toList, g.foldStart ≤ 20 := fun g hg => by
    have hmem : ∀ {a b : Array GluedClaim}, (∀ x ∈ a.toList, x.foldStart ≤ 20) →
        (∀ x ∈ b.toList, x.foldStart ≤ 20) → ∀ x ∈ (a ++ b).toList, x.foldStart ≤ 20 := by
      intro a b ha hb x hx
      rw [Array.toList_append, List.mem_append] at hx
      exact hx.elim (ha x) (hb x)
    have hrep : ∀ (n fs : Nat) (pt : GoldilocksExt5), fs ≤ 20 →
        ∀ x ∈ (Array.replicate n ({ foldStart := fs, scalar := GoldilocksExt5.zero, point := pt } : GluedClaim)).toList,
          x.foldStart ≤ 20 := fun n fs pt hfs x hx => by
      rw [Array.toList_replicate] at hx; rw [List.eq_of_mem_replicate hx]; exact hfs
    exact hmem (hmem (hmem (hmem (hmem (hmem (fun _ hx => by cases hx)
      (hrep 2 3 _ (by decide))) (hrep 100 3 _ (by decide)))
      (hrep 2 6 _ (by decide))) (hrep 70 6 _ (by decide)))
      (hrep 2 9 _ (by decide))) (hrep 54 9 _ (by decide)) g hg
  -- Round 3 (`isFinal = true`, `claim = 0 -> 0`)
  obtain ⟨t1_3, hsc3, hzt1_3⟩ := nvR1_runSumcheck_zero 3 1324 13988 chR2
    (by decide) (by decide) (by decide) (by decide) hzR2
  let resBytes := (List.range 256).foldl
    (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty
  have hobsRes : observeTaggedWith emptyH t1_3 .whirSumcheck resBytes =
      { t1_3 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hzt1_3.1, byteArray_empty_append_nv]; rfl
  have hfl24 := chFlushWith_emptyH
    (c := { t1_3 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hzt1_3.2.1 hzt1_3.2.2.1 (by rw [digest64Bytes_size]; decide)
  let t4_3 := (chFlushWith emptyH (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes)).observeDigest64
    V7Challenger.zeroDigest
  have hpow3 : checkRoundPowWith emptyH ⟨nvProofR1, 11804, 13988⟩
      (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes) 28 = some (⟨nvProofR1, 11812, 13988⟩, t4_3) :=
    checkRoundPowWith_of_step rfl
      (nvProofR1_readFrontBase (f := 11804) (b := 13988) (by decide) (by decide) (by decide) (by decide))
      (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hobsRes, hfl24.1]))
      checkPowDigest_zero
  have hobsQ3 : t4_3 =
      { chFlushWith emptyH (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes) with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold t4_3 V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [hobsRes, hfl24.2.1, byteArray_empty_append_nv]; rfl
  have hfl25 := chFlushWith_emptyH
    (c :=
      { chFlushWith emptyH (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes) with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    (by rw [hobsRes]; exact hfl24.2.2.1) (by rw [hobsRes]; exact hfl24.2.2.2.1)
    (by rw [digest64Bytes_size]; decide)
  obtain ⟨t5_3, hqs3, hzt5_3, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hfl25.2 (by decide : 19 < 64)
  rw [← hobsQ3, ← sampleQueryIndicesWith_eq_flush emptyH t4_3 19 44 (by decide)] at hqs3
  have hopen3 := nvR1_readAndVerifyPrunedOpening (f := 11812) (b := 13988) (logLeaves := 19)
    (qCount := 44) (payloadBytes := 320) (by decide) (by decide) nvLeaf3Bytes
    (nvProofR1_readBackLeaf3 (by decide)) (Or.inl ⟨by decide, by decide⟩) (by decide)
  obtain ⟨tFin, hscFin, _⟩ := nvR1_runSumcheck_zero 8 11812 12452 t5_3
    (by decide) (by decide) (by decide) (by decide) hzt5_3
  -- Assemble `verifyTransparentMultiWith` acceptance!
  unfold verifyTransparentMultiWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  have hg : (nvP.mode != .transparent || !nvP.shapeValid ||
      nvEvalPoint.size != nvP.logNumRows || nvTargetsR1.size != nvP.numCols) = false := by
    have hsh : nvP.shapeValid = true := by decide
    have hsz1 : nvEvalPoint.size = 20 := by simp [nvEvalPoint]
    have hsz2 : nvTargetsR1.size = 20 := by simp [nvTargetsR1]
    rw [hsh, hsz1, hsz2]; rfl
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, nvProofR1_init, Option.bind_some,
    show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, Option.bind_eq_bind,
    nvProofR1_readFrontDigest64 (f := 4) (b := 19940) (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide),
    Option.bind_some, Option.bind_eq_bind, hbg, Option.bind_some, Option.bind_eq_bind, hbt_fold,
    Option.bind_some, Option.bind_eq_bind, show nvP.oodSamples = 2 from rfl, hoods0, Option.bind_some,
    Option.bind_eq_bind, hcomb, Option.bind_some, hcl0_fold, Option.bind_some]
  suffices hcore : verifyWhirCoreWith emptyH nvP ⟨nvProofR1, 148, 19940⟩ ch4 nvEvalPoint
      GoldilocksExt5.one V7Challenger.zeroDigest GoldilocksExt5.zero
      #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]
      GoldilocksExt5.zero none = true by
    rw [hcore, Bool.not_true, ite_eq_right Bool.false_ne_true]
  unfold verifyWhirCoreWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩; dsimp only
  rw [range_zero_forIn_eq_list, show nvP.numRounds = 4 from rfl]
  let loopSt : Fin 5 →
      TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 := fun i =>
    match i.val with
    | 0 => (TwoCursor.mk nvProofR1 148 19940, ch4, GoldilocksExt5.one, V7Challenger.zeroDigest, #[], #[], #[])
    | 1 => (TwoCursor.mk nvProofR1 540 17252, t6R0, GoldilocksExt5.one, V7Challenger.zeroDigest,
        Array.replicate 3 GoldilocksExt5.zero, gl0, #[])
    | 2 => (TwoCursor.mk nvProofR1 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[])
    | 3 => (TwoCursor.mk nvProofR1 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
          Array.replicate 3 GoldilocksExt5.zero, gl2, #[])
    | _ => (TwoCursor.mk nvProofR1 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero)
  rw [list_range_forIn_option_fin loopSt]
  · rw [show loopSt (Fin.last 4) =
      (TwoCursor.mk nvProofR1 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero) from rfl,
      Option.bind_eq_bind, Option.bind_some]
    have hscFin' : runSumcheckRoundsWith emptyH
        (TwoCursor.mk nvProofR1 11812 12452) t5_3 GoldilocksExt5.zero nvP.logFinalPolyLen =
        some (TwoCursor.mk nvProofR1 12452 12452, tFin, GoldilocksExt5.zero,
          Array.replicate 8 GoldilocksExt5.zero) := by
      have h12452 : 11812 + 80 * 8 = 12452 := by omega
      rw [h12452] at hscFin; exact hscFin
    change (runSumcheckRoundsWith emptyH (TwoCursor.mk nvProofR1 11812 12452) t5_3
      GoldilocksExt5.zero nvP.logFinalPolyLen).bind _ = some ()
    rw [hscFin', Option.bind_some]
    have hfinT : (TwoCursor.mk nvProofR1 12452 12452).finish = true := by unfold TwoCursor.finish; simp
    change (if (!(TwoCursor.mk nvProofR1 12452 12452).finish) = true then _ else _) = some ()
    rw [hfinT, Bool.not_true, ite_eq_right Bool.false_ne_true]
    have hfpEq : Array.replicate 12 GoldilocksExt5.zero ++ Array.replicate 8 GoldilocksExt5.zero =
        nvEvalPoint := by
      apply Array.ext; simp [nvEvalPoint]
      intro i hi1 hi2
      by_cases hi : i < 12
      · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate]; simp [nvEvalPoint]
      · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate]; simp [nvEvalPoint]
    rw [hfpEq, show (nvEvalPoint.size != nvEvalPoint.size) = false by simp,
      ite_eq_right Bool.false_ne_true]
    obtain ⟨bw, hbw⟩ : ∃ bw, eqEval nvEvalPoint nvEvalPoint = some bw := by unfold eqEval; simp
    rw [Option.bind_eq_bind, hbw, Option.bind_some]
    obtain ⟨bw', hbw'⟩ : ∃ bw',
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
    rw [Option.bind_eq_bind, hbw', Option.bind_some]
    obtain ⟨tw, htw⟩ := nv_evalGluedWeight_some nvEvalPoint gl2 bw' (by simpa [nvEvalPoint] using hgl2)
    rw [htw, Option.bind_some, nv_mleEval_zero_256, Option.bind_some, nv_mul_zero,
      show (GoldilocksExt5.zero != GoldilocksExt5.zero) = false from rfl,
      ite_eq_right Bool.false_ne_true]
  · rfl
  · rintro ⟨_ | _ | _ | _ | i, hi⟩
    · -- `r = 0`: enters with `claim = 1`, exits with `claim = 1`!
      rw [show (⟨0, hi⟩ : Fin 4).val = 0 from rfl,
        show loopSt (Fin.castSucc ⟨0, hi⟩) =
          (TwoCursor.mk nvProofR1 148 19940, ch4, GoldilocksExt5.one, V7Challenger.zeroDigest, #[], #[], #[]) from rfl,
        show loopSt (Fin.succ ⟨0, hi⟩) =
          (TwoCursor.mk nvProofR1 540 17252, t6R0, GoldilocksExt5.one, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero, gl0, #[]) from rfl]
      rw [show nvP.queries[0]? = some 100 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hsc0, Option.bind_eq_bind, Option.bind_some,
        show ((0 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true,
        hrd0, Option.bind_eq_bind, Option.bind_some,
        show nvP.oodSamples = 2 from rfl, hoods1, Option.bind_eq_bind, Option.bind_some,
        show nvP.queryPowBits = 28 from rfl, hpow0, Option.bind_eq_bind, Option.bind_some,
        show nvP.roundLeaves 0 = 22 from rfl, hqs0, Option.bind_eq_bind, Option.bind_some,
        show ((0 : Nat) == 0) = true from rfl, ite_eq_left rfl,
        show nvP.numCols * 2 ^ 3 * 8 = 1280 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopen0, Option.bind_eq_bind, Option.bind_some,
        Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨0, hi⟩ : Fin 4).val = 0 from rfl,
          show ((0 : Nat) == 0) = true from rfl, show nvP.foldingFactor = 3 from rfl,
          show (2 ^ 3 : Nat) = 8 from rfl, show nvP.numCols = 20 from rfl,
          show nvP.roundDomain 0 = 25 from rfl, show nvP.roundLeaves 0 = 22 from rfl,
          ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rw [nvR1_hfq_r0 100 (Array.mkEmpty 100) le_rfl, Option.bind_some,
        ite_eq_right Bool.false_ne_true, hsh0, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl0A, Option.bind_some,
        show ((GoldilocksExt5.one, gl0A).1, (GoldilocksExt5.one, gl0A).2) = (GoldilocksExt5.one, gl0A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl0B, Option.bind_some]
      rfl
    · -- `r = 1`: enters with `claim = 1`, drops to `claim = 0` at step 0!
      rw [show (⟨1, hi⟩ : Fin 4).val = 1 from rfl,
        show loopSt (Fin.castSucc ⟨1, hi⟩) =
          (TwoCursor.mk nvProofR1 540 17252, t6R0, GoldilocksExt5.one, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero, gl0, #[]) from rfl,
        show loopSt (Fin.succ ⟨1, hi⟩) =
          (TwoCursor.mk nvProofR1 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[]) from rfl]
      rw [show nvP.queries[1]? = some 70 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hscR1, Option.bind_eq_bind, Option.bind_some,
        show ((1 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true,
        hrdR1, Option.bind_eq_bind, Option.bind_some,
        show nvP.oodSamples = 2 from rfl, hoodsR1, Option.bind_eq_bind, Option.bind_some,
        show nvP.queryPowBits = 28 from rfl, hpowR1, Option.bind_eq_bind, Option.bind_some,
        show nvP.roundLeaves 1 = 21 from rfl, hqsR1, Option.bind_eq_bind, Option.bind_some,
        show ((1 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 ^ 3 * 40 : Nat) = 320 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopenR1, Option.bind_eq_bind, Option.bind_some,
        Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨1, hi⟩ : Fin 4).val = 1 from rfl,
          show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
          show nvP.roundDomain 1 = 24 from rfl, show nvP.roundLeaves 1 = 21 from rfl]
      rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8) 70 24 21 70
        (Array.mkEmpty 70) (by decide) (by decide) le_rfl, Option.bind_some,
        ite_eq_right Bool.false_ne_true, hshR1, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate, Array.size_append,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl1A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl1A).1, (GoldilocksExt5.zero, gl1A).2) = (GoldilocksExt5.zero, gl1A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl1B, Option.bind_some]
      rfl
    · -- `r = 2`
      rw [show (⟨2, hi⟩ : Fin 4).val = 2 from rfl,
        show loopSt (Fin.castSucc ⟨2, hi⟩) =
          (TwoCursor.mk nvProofR1 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[]) from rfl,
        show loopSt (Fin.succ ⟨2, hi⟩) =
          (TwoCursor.mk nvProofR1 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero, gl2, #[]) from rfl]
      rw [show nvP.queries[2]? = some 54 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hscR2, Option.bind_eq_bind, Option.bind_some,
        show ((2 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true,
        hrdR2, Option.bind_eq_bind, Option.bind_some,
        show nvP.oodSamples = 2 from rfl, hoodsR2, Option.bind_eq_bind, Option.bind_some,
        show nvP.queryPowBits = 28 from rfl, hpowR2, Option.bind_eq_bind, Option.bind_some,
        show nvP.roundLeaves 2 = 20 from rfl, hqsR2, Option.bind_eq_bind, Option.bind_some,
        show ((2 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 ^ 3 * 40 : Nat) = 320 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopenR2, Option.bind_eq_bind, Option.bind_some,
        Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨2, hi⟩ : Fin 4).val = 2 from rfl,
          show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
          show nvP.roundDomain 2 = 23 from rfl, show nvP.roundLeaves 2 = 20 from rfl]
      rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8) 54 23 20 54
        (Array.mkEmpty 54) (by decide) (by decide) le_rfl, Option.bind_some,
        ite_eq_right Bool.false_ne_true, hshR2, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate, Array.size_append,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl2A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl2A).1, (GoldilocksExt5.zero, gl2A).2) = (GoldilocksExt5.zero, gl2A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl2B, Option.bind_some]
      rfl
    · -- `r = 3` (`isFinal = true`)
      rw [show (⟨3, hi⟩ : Fin 4).val = 3 from rfl,
        show loopSt (Fin.castSucc ⟨3, hi⟩) =
          (TwoCursor.mk nvProofR1 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero, gl2, #[]) from rfl,
        show loopSt (Fin.succ ⟨3, hi⟩) =
          (TwoCursor.mk nvProofR1 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero) from rfl]
      rw [show nvP.queries[3]? = some 44 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hsc3, Option.bind_eq_bind, Option.bind_some,
        show ((3 : Nat) + 1 == 4) = true from rfl, ite_eq_left rfl,
        show nvP.logFinalPolyLen = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl,
        show (1324 + 80 * 3 : Nat) = 1564 by omega, range_zero_forIn_eq_list, Option.bind_eq_bind]
      rw [list_range_forIn_option_fin
        (fun k : Fin 257 => (TwoCursor.mk nvProofR1 (1564 + 40 * k.val) 13988,
          Array.replicate k.val GoldilocksExt5.zero,
          (List.range k.val).foldl (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty))]
      · rw [Option.bind_some, show (Fin.last 256).val = 256 from rfl,
          show (1564 + 40 * 256 : Nat) = 11804 by omega,
          show nvP.queryPowBits = 28 from rfl, hpow3, Option.bind_eq_bind, Option.bind_some,
          show nvP.roundLeaves 3 = 19 from rfl, hqs3, Option.bind_eq_bind, Option.bind_some,
          show ((3 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
          show (2 ^ 3 * 40 : Nat) = 320 from rfl,
          show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
          hopen3, Option.bind_eq_bind, Option.bind_some,
          Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
        conv_lhs =>
          arg 1
          simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
            show nvP.roundDomain 3 = 22 from rfl, show nvP.roundLeaves 3 = 19 from rfl]
        rw [nv_hfq_ext5 nvLeaf3Bytes nvFinVal nv_decodeExt5Leaf_leaf3 44 22 19 44
          (Array.mkEmpty 44) (by decide) (by decide) le_rfl, Option.bind_some,
          Array.mkEmpty_eq, Array.empty_append, ite_eq_left rfl,
          ← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind]
        rw [list_forIn_option_fin (fun _ : Fin ((List.replicate 44 (GoldilocksExt5.embed nvFoldedPt, nvFinVal)).length + 1) => PUnit.unit)]
        · rw [Option.bind_some]
          have h12 : ((Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero) ++ Array.replicate 3 GoldilocksExt5.zero =
              Array.replicate 12 GoldilocksExt5.zero := by apply Array.ext <;> simp
          rw [show (13988 - (320 + 64 * 19) : Nat) = 12452 by omega, h12]; rfl
        · rfl
        · intro k
          simp only [List.getElem_replicate, nvFinVal_eq,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · simp [Array.mkEmpty_eq]
      · intro k
        have hrk := nvProofR1_readFrontExt5_zero (f := 1564 + 40 * k.val) (b := 13988)
          (Or.inr ⟨by omega, by omega⟩) (by omega) (by decide)
        simp only [Fin.val_castSucc, Fin.val_succ, hrk, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq]
        exact ⟨by congr 1, array_replicate_push k.val GoldilocksExt5.zero, trivial⟩
    · omega

theorem nvR1_noValidOpening :
    ¬ ExistsValidWhirOpeningTransparent emptyDB nvP v7JRound0 nvEvalPoint nvTargetsR1
        V7Challenger.zeroDigest := by
  have hw0 : ∀ x, dbExtractTransCols emptyDB nvP V7Challenger.zeroDigest 0 x = 0 := fun x =>
    dbExtractBaseCol_eq_zero_of_leaves x fun idx => Or.inl (by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none (emptyDB_preimage_none _)
        (nvP.roundLeaves 0) _ (by decide), Option.bind_none])
  rintro ⟨v, hvDeg, ⟨B, hBsub, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < v7JRound0.cert.d := by
      have hd := hvDeg 0; rw [Polynomial.degree_eq_natDegree hne] at hd; exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, hw0 x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hdle : v7JRound0.cert.d ≤ B.card := by
      have hDlt := v7JRound0_ok.1.D_lt
      have hpos : 0 < 2 ^ v7JRound0.cert.κ := Nat.two_pow_pos _
      unfold WhirMCA.WhirCert.D at hDlt; unfold WhirMCA.WhirCert.d; omega
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable nvP.logNumRows (0 : Fp5Model[X]))
      (arrayToFinExt5 nvP.logNumRows nvEvalPoint) = 0 := by
    unfold Multilinear.mleEval polyTable; simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargetsR1[0]! = (1 : Fp5Model) := by
    have : nvTargetsR1[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

private theorem noRound1Entry_of_word_zero {D : WhirQromX → Option WhirQromY}
    {p : WhirParams} {rc1 : WhirMCA.WhirRoundCert} {root1 : Digest64} {m : ℕ}
    (hrc : rc1.OK)
    (hw0 : ∀ x, dbExtractRoundWord D p 1 root1 x = 0)
    (wt : (Fin m → Bool) → Fp5Model) :
    ¬ ∃ P₁ ∈ dbRound1JohnsonList D p rc1 root1,
      GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable m P₁) := by
  rintro ⟨P₁, hP₁L, hcl⟩
  rw [dbRound1JohnsonList, dbRoundJohnsonList, mem_singleJohnsonList] at hP₁L
  obtain ⟨hdeg, hcard⟩ := hP₁L
  have hP₁0 : P₁ = 0 := by
    by_contra hne
    have hd : P₁.natDegree < rc1.cert.d := by
      rw [Polynomial.degree_eq_natDegree hne] at hdeg; exact_mod_cast hdeg
    have hsub : (cosetDom0 (p.roundDomain 1) (p.roundLeaves 1)).filter
        (fun x => dbExtractRoundWord D p 1 root1 x = P₁.eval x) ⊆
        P₁.roots.toFinset := fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, ← hx.2, hw0 x]
    have hle : rc1.cert.thrLo ≤ P₁.natDegree :=
      hcard.trans ((Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)))
    have hdle : rc1.cert.d ≤ rc1.cert.thrLo := by
      have hDlt := hrc.1.D_lt
      have hpos : 0 < 2 ^ rc1.cert.κ := Nat.two_pow_pos _
      unfold WhirMCA.WhirCert.D at hDlt; unfold WhirMCA.WhirCert.d; omega
    omega
  rw [hP₁0] at hcl
  have hz : whirClaimSum wt (polyTable m (0 : Fp5Model[X])) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [polyTable]
  have hone : GoldilocksExt5.toModel GoldilocksExt5.one = 1 := GoldilocksExt5.toModel_one
  rw [hz, hone] at hcl
  exact one_ne_zero hcl

private theorem dbExtractRoundWord_eq_zero_of_preimage_none {D : WhirQromX → Option WhirQromY}
    {p : WhirParams} {r : ℕ} {root : Digest64}
    (hpre : dbPreimage D root = none) (hpos : 0 < p.roundLeaves r) (x : Fp5Model) :
    dbExtractRoundWord D p r root x = 0 := by
  classical
  unfold dbExtractRoundWord; dsimp only
  split_ifs with hx
  · have hlf : dbExtractMerkleLeaf D p.mode.leafDomain root (p.roundLeaves r) hx.choose.1.val = none := by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none hpre (p.roundLeaves r) _ hpos, Option.bind_none]
    rw [hlf]
  · rfl

theorem nvR1_noRound1Entry (wt : (Fin 17 → Bool) → Fp5Model) :
    ¬ ∃ P₁ ∈ dbRound1JohnsonList emptyDB nvP v7JRound1 V7Challenger.zeroDigest,
      GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable 17 P₁) :=
  noRound1Entry_of_word_zero (D := emptyDB) (p := nvP) (rc1 := v7JRound1)
    (root1 := V7Challenger.zeroDigest) (m := 17) v7JRound1_ok
    (dbExtractRoundWord_eq_zero_of_preimage_none (emptyDB_preimage_none _) (by decide)) wt

/-- **Constructive Round `1..3` / Terminal Forgery Non-Vacuity Theorem (`P0-1`):**
Exhibits concrete collision-free `(evalPointArr, targetsArr, proof, D)` at locked
`v7JParams .transparent` where `WhirForgeTransparent` HOLDS while the obsolete Pass-2
`round1EntryClaim` (`∃ P₁ ∈ dbRound1JohnsonList, claimAfter0 = whirClaimSum wt (polyTable 17 P₁)`)
is provably `False` for EVERY weight `wt`! -/
theorem whirForgeTransparent_round1_to_term_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      (∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D)) ∧
      (∀ wt : (Fin 17 → Bool) → Fp5Model,
        ¬ ∃ P₁ ∈ dbRound1JohnsonList D nvP v7JRound1 V7Challenger.zeroDigest,
          GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable 17 P₁)) :=
  ⟨nvEvalPoint, nvTargetsR1, nvProofR1, emptyDB, emptyDB_noCollision,
    fun _ => ⟨V7Challenger.zeroDigest,
      by unfold proofRoot0
         rw [nvProofR1_size, nvProofR1_readFrontDigest64 (f := 4) (b := 19940)
           (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide)]; rfl,
      by rw [← emptyH_eq]; exact nvR1_verify_accepts, nvR1_noValidOpening⟩,
    nvR1_noRound1Entry⟩

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparent_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparent_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparent_round1_to_term_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparent_round1_to_term_nonvacuous

/-! ## 8. Generic `emptyDB` Non-Vacuity Engine & Constructive Option D2 / ZK / CDHZ25 Witnesses (`P1-2`)

Proves constructive collision-free non-vacuity (`¬ DbHasCollision whirObs emptyDB`) across:
1. **`whirForgeZk_nonvacuous`** (`v7JZkCtx`, `R = 4`, `F9 05`, MSB blinding, `64 B` salt),
2. **`whirForgeZkGen_hop4V7J_nonvacuous`** (`hop4V7JZkCtx`, `R = 5`, `F9 05`, `qpow = 32`,
   exercising `maskTarget → ρ → γ`, MSB blinding, `64 B` salt),
3. **`whirForgeZkGen_hop4Cdhz25_nonvacuous`** (`hop4Cdhz25ZkCtx`, `R = 5`, `F9 05`, `qpow = 34`,
   MSB blinding, `64 B` salt),
4. **`whirForgeTransparentGen_hop4V7J_nonvacuous`** (`hop4V7JTransCtx`, `R = 5`, `F9 04`, `qpow = 28`),
5. **`whirForgeTransparentGen_hop3V7J8Sh_nonvacuous`** (`hop3V7J8ShCtx`, `R = 6`, `F9 04`, `qpow = 28`).
-/

private theorem whirOracleOfDbFor_emptyDB_eq_emptyH (R : ℕ) :
    whirOracleOfDbFor R emptyDB = emptyH := by
  have hcp : (whirOracleOfDbFor R emptyDB).compressPair = emptyH.compressPair := by
    funext dom l r
    unfold whirOracleOfDbFor whirOracleOfPreds
    rw [emptyH_compressPair]; rfl
  have hhb : (whirOracleOfDbFor R emptyDB).hashBytes = emptyH.hashBytes := by
    funext dom bs
    rw [emptyH_hashBytes]
    unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
    by_cases hdom : (dom == .whirSqueeze) = true
    · rw [hdom, ite_eq_left rfl]
      cases hdec : decodeSqueezeMsg bs with
      | none => rfl
      | some t =>
        rcases t with ⟨r, st, ctr⟩; dsimp only
        by_cases hctr : ctr.toNat < 24
        · rw [dite_eq_left hctr]
          split_ifs
          · rw [emptyDB_powParent_none r st]; rfl
          · rw [emptyDB_absorbParent_none r st]; rfl
          · rfl
        · rw [dite_eq_right hctr]; rfl
    · rw [ite_eq_right hdom]
      by_cases hsz : bs.size ≤ whirMaxHashBytes
      · rw [dite_eq_left hsz]; rfl
      · rw [dite_eq_right hsz]; rfl
  cases h1 : whirOracleOfDbFor R emptyDB with
  | mk hb1 cp1 =>
    cases h2 : emptyH with
    | mk hb2 cp2 =>
      rw [h1, h2] at hcp hhb
      dsimp only at hcp hhb
      subst hcp; subst hhb; rfl

private theorem list_range_forIn_option_inv {β : Type} {f : Nat → β → Option (ForInStep β)}
    (P : Nat → β → Prop) (n : Nat) (init : β) (hinit : P 0 init)
    (hstep : ∀ i < n, ∀ b, P i b → ∃ b', f i b = some (ForInStep.yield b') ∧ P (i + 1) b') :
    ∃ res, forIn (m := Option) (List.range n) init f = some res ∧ P n res := by
  have hshift : ∀ (m : Nat) (start : Nat) (_hk : start + m ≤ n) (cur : β), P start cur →
      ∃ res, forIn (m := Option) ((List.range m).map (· + start)) cur f = some res ∧
        P (start + m) res := by
    intro m; induction m with
    | zero => intro start _ cur hc; exact ⟨cur, rfl, hc⟩
    | succ m ihm =>
      intro start hk cur hc
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.forIn_cons]
      obtain ⟨nxt, hnxt, hPnxt⟩ := hstep start (by omega) cur hc
      rw [show 0 + start = start by omega, hnxt]
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hmap : ((List.range m).map ((· + start) ∘ Nat.succ)) =
          (List.range m).map (· + (start + 1)) := by
        refine List.map_congr_left fun j _ => ?_; dsimp; omega
      rw [hmap]
      obtain ⟨res, hres, hPres⟩ := ihm (start + 1) (by omega) nxt hPnxt
      exact ⟨res, hres, by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hPres⟩
  obtain ⟨res, hres, hPres⟩ := hshift n 0 (by omega) init hinit
  have hmap0 : (List.range n).map (· + 0) = List.range n := by simp
  rw [hmap0] at hres
  exact ⟨res, hres, by simpa using hPres⟩

private theorem option_bind_forIn_range_inv {β γ : Type} {f : Nat → β → Option (ForInStep β)}
    {cont : β → Option γ} {resOut : γ} (P : Nat → β → Prop) (n : Nat) (init : β)
    (hinit : P 0 init)
    (hstep : ∀ i < n, ∀ b, P i b → ∃ b', f i b = some (ForInStep.yield b') ∧ P (i + 1) b')
    (hcont : ∀ b, P n b → cont b = some resOut) :
    (forIn (m := Option) (List.range n) init f).bind cont = some resOut := by
  obtain ⟨res, hloop, hP⟩ := list_range_forIn_option_inv P n init hinit hstep
  rw [hloop, Option.bind_some]
  exact hcont res hP

private theorem checkPowDigest_zero_any (qpow : Nat) (hq : qpow < 64) :
    checkPowDigest qpow V7Challenger.zeroDigest = true := by
  unfold checkPowDigest
  split_ifs with h0 h64
  · rfl
  · omega
  · dsimp only [V7Challenger.zeroDigest]
    rw [UInt64.zero_and]; rfl

private theorem evalUnivariateHorner_replicate_zero (n : Nat) (x : GoldilocksExt5) :
    evalUnivariateHorner (Array.replicate n GoldilocksExt5.zero) x = GoldilocksExt5.zero := by
  unfold evalUnivariateHorner
  have hgo : ∀ i ≤ n,
      evalUnivariateHorner.go (Array.replicate n GoldilocksExt5.zero) x i GoldilocksExt5.zero =
        GoldilocksExt5.zero := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      unfold evalUnivariateHorner.go
      rw [nv_zero_mul, getElem!_pos _ i (by simp; omega), Array.getElem_replicate, nv_zero_add]
      exact ih (by omega)
  rw [Array.size_replicate]
  exact hgo n le_rfl

private theorem nv_mleEval_zero (m : Nat) :
    mleEval (Array.replicate (2 ^ m) GoldilocksExt5.zero)
      (Array.replicate m GoldilocksExt5.zero) = some GoldilocksExt5.zero := by
  have hfp : foldPair GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero =
      GoldilocksExt5.zero := by decide
  have hstep : ∀ n : Nat,
      foldEvalStep (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero) GoldilocksExt5.zero =
        some (Array.replicate (n + 1) GoldilocksExt5.zero) := fun n => by
    unfold foldEvalStep
    have hc : ((Array.replicate (2 * (n + 1)) GoldilocksExt5.zero).size == 0 ||
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero).size % 2 != 0) = false := by
      simp [Array.size_replicate]
    rw [hc, ite_eq_right Bool.false_ne_true]
    simp only [Array.size_replicate, Nat.mul_div_right _ (by decide : 0 < 2)]
    congr 1
    have hfor : ∀ k (acc : Array GoldilocksExt5), k ≤ n + 1 →
        (List.range k).foldl (fun (out : Array GoldilocksExt5) i =>
          out.push (foldPair GoldilocksExt5.zero
            (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i]!
            (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i + 1]!)) acc =
        acc ++ Array.replicate k GoldilocksExt5.zero := by
      intro k; induction k with
      | zero => intro acc _; simp
      | succ k ih =>
        intro acc hk
        rw [List.range_succ, List.foldl_append, ih acc (by omega), List.foldl_cons, List.foldl_nil]
        rw [getElem!_pos _ (2 * k) (by simp; omega), getElem!_pos _ (2 * k + 1) (by simp; omega),
          Array.getElem_replicate, Array.getElem_replicate, hfp]
        exact array_append_replicate_push acc k GoldilocksExt5.zero
    change (forIn (m := Id) [0:n + 1] (Array.mkEmpty (n + 1)) (fun i out =>
      pure (ForInStep.yield (out.push (foldPair GoldilocksExt5.zero
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i]!
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i + 1]!))))).run = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl, hfor (n + 1) _ le_rfl]
    simp [Array.mkEmpty_eq]
  unfold mleEval foldEvals
  simp only [Array.size_replicate, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList, Array.toList_replicate,
    list_forIn_option_fin (fun i : Fin ((List.replicate m GoldilocksExt5.zero).length + 1) =>
      Array.replicate (2 ^ (m - i.val)) GoldilocksExt5.zero)]
  · simp only [Fin.last, List.length_replicate, Nat.sub_self, Nat.pow_zero, Option.bind_eq_bind,
      Option.bind_some]; rfl
  · rfl
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < m := by simpa using i.isLt
    have hget : (List.replicate m GoldilocksExt5.zero)[i.val]'i.isLt = GoldilocksExt5.zero :=
      List.getElem_replicate _
    rw [hget]
    have hpow : 2 ^ (m - i.val) = 2 * ((2 ^ (m - (i.val + 1)) - 1) + 1) := by
      have h1 : m - i.val = (m - (i.val + 1)) + 1 := by omega
      have h2 := Nat.two_pow_pos (m - (i.val + 1))
      rw [h1, Nat.pow_succ]; omega
    have hpow1 : (2 ^ (m - (i.val + 1)) - 1) + 1 = 2 ^ (m - (i.val + 1)) := by
      have h2 := Nat.two_pow_pos (m - (i.val + 1)); omega
    rw [hpow, hstep (2 ^ (m - (i.val + 1)) - 1), hpow1]
    rfl

/-- All-zero-body proof with exact `Ix 0.6.0` 4-byte mode header (`F9 04 00 06` or `F9 05 00 06`). -/
def zeroBodyProof (mode : WhirMode) (bodyLen : Nat) : ByteArray :=
  mode.headerPrefix ++ nvZeroBytes bodyLen

private theorem mode_headerPrefix_size (mode : WhirMode) : mode.headerPrefix.size = 4 := by
  cases mode <;> rfl

theorem zeroBodyProof_size (mode : WhirMode) (bodyLen : Nat) :
    (zeroBodyProof mode bodyLen).size = 4 + bodyLen := by
  unfold zeroBodyProof
  rw [byteArray_size_append_eq, mode_headerPrefix_size, nvZeroBytes_size]

private theorem zeroBodyProof_byte_zero (mode : WhirMode) (bodyLen : Nat) {i : Nat}
    (hlo : 4 ≤ i) (hhi : i < 4 + bodyLen) :
    (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) = 0 := by
  have hdata : (zeroBodyProof mode bodyLen).data =
      mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data := ByteArray.data_append ..
  have hidx : (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) =
      (mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data)[i]'(by
        rw [← hdata, ← ByteArray.size, zeroBodyProof_size]; omega) := by congr 1
  rw [hidx, Array.getElem_append_right (by change mode.headerPrefix.size ≤ i; rw [mode_headerPrefix_size]; omega)]
  simp [nvZeroBytes]

theorem zeroBodyProof_init (mode : WhirMode) (bodyLen : Nat) :
    TwoCursor.init (zeroBodyProof mode bodyLen) =
      some (mode, ⟨zeroBodyProof mode bodyLen, 4, 4 + bodyLen⟩) := by
  have hb : ∀ i (hi : i < 4), (zeroBodyProof mode bodyLen)[i]! = mode.headerPrefix[i]! := fun i hi => by
    rw [getElem!_pos (zeroBodyProof mode bodyLen) i (by rw [zeroBodyProof_size]; omega),
      getElem!_pos mode.headerPrefix i (by rw [mode_headerPrefix_size]; exact hi)]
    change (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) =
      mode.headerPrefix.data[i]'(by change i < mode.headerPrefix.size; rw [mode_headerPrefix_size]; exact hi)
    have hdata : (zeroBodyProof mode bodyLen).data =
        mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data := ByteArray.data_append ..
    have hidx : (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) =
        (mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data)[i]'(by
          rw [← hdata, ← ByteArray.size, zeroBodyProof_size]; omega) := by congr 1
    rw [hidx, Array.getElem_append_left (by change i < mode.headerPrefix.size; rw [mode_headerPrefix_size]; exact hi)]
  unfold TwoCursor.init
  rw [zeroBodyProof_size, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  cases mode
  · have hlt : ¬ (4 + bodyLen < 4) := by omega
    rw [ite_eq_right hlt]; rfl
  · have hlt : ¬ (4 + bodyLen < 4) := by omega
    rw [ite_eq_right hlt]; rfl

private theorem zeroBodyProof_extract_zero (mode : WhirMode) (bodyLen : Nat) {lo hi : Nat}
    (hlo : 4 ≤ lo) (hhi : hi ≤ 4 + bodyLen) :
    (zeroBodyProof mode bodyLen).extract lo hi = nvZeroBytes (hi - lo) := by
  refine byteArray_extract_eq_of_getElem (by rw [zeroBodyProof_size]; exact hhi) (by rw [nvZeroBytes_size]) ?_
  intro i hi1
  rw [nvZeroBytes_size] at hi1
  rw [zeroBodyProof_byte_zero mode bodyLen (by omega) (by omega)]
  simp [nvZeroBytes]

private theorem zeroBodyProof_readFrontExt5 (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 40 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readFrontExt5 =
      some (⟨zeroBodyProof mode bodyLen, f + 40, b⟩, GoldilocksExt5.zero) :=
  readFrontExt5_zero_of_get! hle (by rw [zeroBodyProof_size]; exact hb) fun j hj => by
    rw [byteArray_get!_eq_data (by rw [zeroBodyProof_size]; omega)]
    exact zeroBodyProof_byte_zero mode bodyLen (by omega) (by omega)

private theorem zeroBodyProof_readFrontBase (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 8 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readFrontBase =
      some (⟨zeroBodyProof mode bodyLen, f + 8, b⟩, Goldilocks.zero) := by
  unfold TwoCursor.readFrontBase TwoCursor.readFrontU64 TwoCursor.getU64LE
  have hcond : (f + 8 ≤ b && b ≤ (zeroBodyProof mode bodyLen).size) = true := by
    rw [zeroBodyProof_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hw : LittleEndian.word64 (zeroBodyProof mode bodyLen) f = 0 := by
    unfold LittleEndian.word64
    have hb_zero : ∀ j < 8, LittleEndian.byteOrZero (zeroBodyProof mode bodyLen) (f + j) = 0 := fun j hj => by
      unfold LittleEndian.byteOrZero
      rw [dite_eq_left (by rw [zeroBodyProof_size]; omega)]
      exact zeroBodyProof_byte_zero mode bodyLen (by omega) (by omega)
    have h0 := hb_zero 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hb_zero 1 (by omega), hb_zero 2 (by omega), hb_zero 3 (by omega),
      hb_zero 4 (by omega), hb_zero 5 (by omega), hb_zero 6 (by omega), hb_zero 7 (by omega)]
    decide
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  rw [hw, hc0]; rfl

private theorem zeroBodyProof_readFrontDigest64 (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 64 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readFrontDigest64 =
      some (⟨zeroBodyProof mode bodyLen, f + 64, b⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes
  have hcond : (f + 64 ≤ b && b ≤ (zeroBodyProof mode bodyLen).size) = true := by
    rw [zeroBodyProof_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [zeroBodyProof_extract_zero mode bodyLen hlo (by omega)]
  have hsz : f + 64 - f = 64 := by omega
  rw [hsz]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

private theorem zeroBodyProof_readBackBytes (mode : WhirMode) (bodyLen : Nat) {f b n : Nat}
    (hlo : 4 ≤ f) (hle : f + n ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readBackBytes n =
      some (⟨zeroBodyProof mode bodyLen, f, b - n⟩, nvZeroBytes n) := by
  simp only [TwoCursor.readBackBytes, zeroBodyProof_size, hle, hb, decide_true, Bool.and_self, ↓reduceIte]
  rw [zeroBodyProof_extract_zero mode bodyLen (by omega) hb]
  have hsz : b - (b - n) = n := by omega
  rw [hsz]

private theorem zeroBodyProof_readBackDigest64 (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 64 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readBackDigest64 =
      some (⟨zeroBodyProof mode bodyLen, f, b - 64⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readBackDigest64
  rw [zeroBodyProof_readBackBytes mode bodyLen hlo hle hb]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

private theorem zbp_readAndVerifyPrunedOpening (mode : WhirMode) (bodyLen : Nat)
    {f b logLeaves qCount payloadBytes saltBytes : Nat} (leafDom : Blake2bDomain)
    (hlo : 4 ≤ f) (hq : 0 < qCount) (hl : 0 < logLeaves)
    (hle : f + (saltBytes + payloadBytes + 64 * logLeaves) ≤ b) (hb : b ≤ 4 + bodyLen) :
    readAndVerifyPrunedOpeningWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩
      V7Challenger.zeroDigest logLeaves (Array.replicate qCount 0) payloadBytes saltBytes leafDom =
      some (⟨zeroBodyProof mode bodyLen, f, b - (saltBytes + payloadBytes + 64 * logLeaves)⟩,
        Array.replicate qCount (nvZeroBytes payloadBytes)) := by
  unfold readAndVerifyPrunedOpeningWith
  have hemp : (Array.replicate qCount 0).isEmpty = false := by simp [Array.isEmpty]; omega
  have hall : (Array.replicate qCount 0).all (· < 2 ^ logLeaves) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [Array.getElem_replicate]
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true,
    nv_uniqueSortedIndices_zero hq, nv_countMissingSiblings_zero]
  set saltBuf : ByteArray := if saltBytes > 0 then nvZeroBytes saltBytes else ByteArray.empty
  set leafBytes : ByteArray := nvZeroBytes payloadBytes ++ saltBuf
  have hloop1 :
      forIn (m := Option) [0]
        (TwoCursor.mk (zeroBodyProof mode bodyLen) f b,
          ([] : List (Nat × ByteArray)), ([] : List (Nat × ByteArray)))
        (fun idx r => do
          let mut cur := r.1
          let salt ←
            if saltBytes > 0 then
              let __x ← cur.readBackBytes saltBytes
              cur := __x.1
              some __x.2
            else
              some ByteArray.empty
          let __x ← cur.readBackBytes payloadBytes
          pure (ForInStep.yield (__x.1, (idx, __x.2 ++ salt) :: r.2.1, (idx, __x.2) :: r.2.2))) =
      some (⟨zeroBodyProof mode bodyLen, f, b - saltBytes - payloadBytes⟩,
        [(0, leafBytes)], [(0, nvZeroBytes payloadBytes)]) := by
    simp only [List.forIn_cons, List.forIn_nil]
    by_cases hs : saltBytes > 0
    · have hrs := zeroBodyProof_readBackBytes mode bodyLen (f := f) (b := b) (n := saltBytes)
        hlo (by omega) hb
      have hrp := zeroBodyProof_readBackBytes mode bodyLen (f := f) (b := b - saltBytes) (n := payloadBytes)
        hlo (by omega) (by omega)
      simp only [hs, ↓reduceIte, hrs, hrp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        leafBytes, saltBuf]
    · have hs0 : saltBytes = 0 := by omega
      have hrp := zeroBodyProof_readBackBytes mode bodyLen (f := f) (b := b) (n := payloadBytes)
        hlo (by omega) hb
      simp only [hs, ↓reduceIte, hrp, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, leafBytes, saltBuf]
      rw [hs0, Nat.sub_zero]
  rw [Option.bind_eq_bind, hloop1, Option.bind_some, range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [Option.bind_eq_bind, list_range_forIn_option_fin
    (fun i : Fin (logLeaves + 1) =>
      (TwoCursor.mk (zeroBodyProof mode bodyLen) f (b - saltBytes - payloadBytes - 64 * i.val),
        Array.replicate i.val V7Challenger.zeroDigest))]
  · simp only [Fin.last, Option.bind_some]
    rw [← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind,
      list_forIn_option_fin (fun i : Fin ((List.replicate qCount 0).length + 1) =>
        (Array.replicate i.val #[#[leafBytes]], Array.replicate i.val (nvZeroBytes payloadBytes)))]
    · simp only [Fin.last, List.length_replicate, Option.bind_some]
      have hvm := prunedMmcs_verifyMultiBatch_allZero (whirMerkleHasherWith emptyH leafDom)
        (logLeaves := logLeaves) hq leafBytes V7Challenger.zeroDigest (fun _ => V7Challenger.zeroDigest)
        (by simp [whirMerkleHasherWith, emptyH_hashBytes])
        (fun _ _ => emptyH_compressPair .whirNode _ _) rfl
      rw [hvm, ite_eq_left rfl]
      congr 2; congr 1; omega
    · simp
    · intro i
      dsimp only
      have hget : (List.replicate qCount 0)[i.val]'i.isLt = 0 := List.getElem_replicate _
      have hlu1 : lookupBytes [(0, leafBytes)] 0 = some leafBytes := rfl
      have hlu2 : lookupBytes [(0, nvZeroBytes payloadBytes)] 0 = some (nvZeroBytes payloadBytes) := rfl
      rw [hget, hlu1, hlu2]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext (array_replicate_push i.val #[#[leafBytes]])
          (array_replicate_push i.val (nvZeroBytes payloadBytes)))
  · simp
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < logLeaves := i.isLt
    have hrb := zeroBodyProof_readBackDigest64 mode bodyLen (f := f)
      (b := b - saltBytes - payloadBytes - 64 * i.val) hlo (by omega) (by omega)
    rw [Option.bind_eq_bind, hrb, Option.bind_some]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (congrArg (TwoCursor.mk (zeroBodyProof mode bodyLen) f) (by omega))
        (array_replicate_push i.val V7Challenger.zeroDigest))

private theorem zbp_runSumcheck_zero (mode : WhirMode) (bodyLen : Nat) :
    ∀ (k f b : Nat) (ch : V7Challenger),
      4 ≤ f → f + 80 * k ≤ b → b ≤ 4 + bodyLen → ZeroSqueezeChWith emptyH ch →
      ∃ ch',
        runSumcheckRoundsWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩ ch GoldilocksExt5.zero k =
          some (⟨zeroBodyProof mode bodyLen, f + 80 * k, b⟩, ch', GoldilocksExt5.zero,
            Array.replicate k GoldilocksExt5.zero) ∧
        ZeroSqueezeChWith emptyH ch' := by
  have hchain : ∀ (k : Nat) (ch : V7Challenger), ZeroSqueezeChWith emptyH ch →
      ∃ chs : Fin (k + 1) → V7Challenger, chs 0 = ch ∧
        (∀ i : Fin k, sampleChallengeExt5With emptyH
          (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
            (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
          some (chs i.succ, GoldilocksExt5.zero)) ∧
        ZeroSqueezeChWith emptyH (chs (Fin.last k)) := by
    intro k; induction k with
    | zero => intro ch hz; exact ⟨fun _ => ch, rfl, fun i => Fin.elim0 i, hz⟩
    | succ k ih =>
      intro ch hz
      obtain ⟨chs, h0, hsteps, hzL⟩ := ih ch hz
      obtain ⟨chF, hstepF, hzF⟩ := nvR1_scCh_step (chs (Fin.last k)) hzL GoldilocksExt5.zero GoldilocksExt5.zero
      refine ⟨Fin.snoc chs chF, by simpa [Fin.snoc] using h0, fun i => ?_, by simpa [Fin.snoc_last] using hzF⟩
      refine Fin.lastCases (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hstepF) (fun j => ?_) i
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hsteps j
  intro k f b ch hlo hle hb hz
  obtain ⟨chs, h0, hsteps, hzL⟩ := hchain k ch hz
  refine ⟨chs (Fin.last k), ?_, hzL⟩
  let curs : Fin (k + 1) → TwoCursor := fun i => ⟨zeroBodyProof mode bodyLen, f + 80 * i.val, b⟩
  have hrun := runSumcheckRoundsWith_of_zero_steps k curs chs (fun i => by
    have hi : i.val < k := i.isLt
    refine ⟨⟨zeroBodyProof mode bodyLen, f + 80 * i.val + 40, b⟩, ?_, ?_, hsteps i⟩
    · simpa [curs] using zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val) (b := b)
        (by omega) (by omega) hb
    · have hadd : f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) := by omega
      simpa [curs, hadd] using zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val + 40) (b := b)
        (by omega) (by omega) hb)
  simpa [curs, h0, Fin.last] using hrun

private theorem zbp_runSumcheck_oneDrop (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (ch : V7Challenger) (hlo : 4 ≤ f) (hle : f + 240 ≤ b) (hb : b ≤ 4 + bodyLen)
    (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      runSumcheckRoundsWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩ ch GoldilocksExt5.one 3 =
        some (⟨zeroBodyProof mode bodyLen, f + 240, b⟩, ch', GoldilocksExt5.zero,
          Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith emptyH ch' := by
  have hdrop :
      sumcheckCheckDeg2 GoldilocksExt5.one GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero = true ∧
      sumcheckEvalDeg2 GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
  obtain ⟨c1, hs1, hz1⟩ := nvR1_scCh_step ch hz GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c2, hs2, hz2⟩ := nvR1_scCh_step c1 hz1 GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c3, hs3, hz3⟩ := nvR1_scCh_step c2 hz2 GoldilocksExt5.zero GoldilocksExt5.zero
  let chs : Fin 4 → V7Challenger := ![ch, c1, c2, c3]
  refine ⟨c3, ?_, hz3⟩
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin 4 => (TwoCursor.mk (zeroBodyProof mode bodyLen) (f + 80 * i.val) b, chs i,
      if i.val = 0 then GoldilocksExt5.one else GoldilocksExt5.zero,
      Array.replicate i.val GoldilocksExt5.zero))]
  · simp only [Fin.last, show f + 80 * 3 = f + 240 by omega, Option.bind_eq_bind, Option.bind_some]; rfl
  · rfl
  · intro i
    have hr1 := zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val) (b := b)
      (by omega) (by omega) hb
    have hr2 : (TwoCursor.mk (zeroBodyProof mode bodyLen) (f + 80 * i.val + 40) b).readFrontExt5 =
        some (⟨zeroBodyProof mode bodyLen, f + 80 * (i.val + 1), b⟩, GoldilocksExt5.zero) := by
      simpa only [show f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) by omega] using
        zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val + 40) (b := b)
          (by omega) (by omega) hb
    have hsc : sampleChallengeExt5With emptyH
        (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero) := by
      fin_cases i; exact hs1; exact hs2; exact hs3
    dsimp only; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Option.bind_eq_bind, hr1, Option.bind_some, Option.bind_eq_bind, hr2, Option.bind_some]
    dsimp only
    fin_cases i
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [hdrop.1, Bool.not_true, ite_eq_right Bool.false_ne_true,
        Option.bind_eq_bind, hsc, Option.bind_some, hdrop.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 0 GoldilocksExt5.zero))))
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 1 GoldilocksExt5.zero))))
    · simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 2 GoldilocksExt5.zero))))

private theorem zbp_readOod (mode : WhirMode) (bodyLen : Nat) {f b : Nat} {ch : V7Challenger}
    (hlo : 4 ≤ f) (hle : f + 80 ≤ b) (hb : b ≤ 4 + bodyLen) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      readOodSamplesWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩ ch 2 =
        some (⟨zeroBodyProof mode bodyLen, f + 80, b⟩, ch',
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      ch'.absorbDomain = .whirAbsorb ∧ ch'.squeezeDomain = .whirSqueeze ∧
      ch'.pending = digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest := by
  obtain ⟨c1, h1, hz1, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz
  obtain ⟨c2, h2, hz2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz1
  have hobs1 : observeTaggedWith emptyH c2 .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hz2.1, byteArray_empty_append_nv]; rfl
  have hobs2 : observeTaggedWith emptyH
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes]; rfl
  have hr0 := zeroBodyProof_readFrontExt5 mode bodyLen (f := f) (b := b) hlo (by omega) hb
  have hr1 := zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 40) (b := b) (by omega) (by omega) hb
  refine ⟨{ c2 with
      pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
      outWords := #[], outPos := 8 }, ?_, hz2.2.1, hz2.2.2.1, rfl⟩
  unfold readOodSamplesWith
  simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, h1, h2, hr0, hr1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
  exact congrArg some (Prod.ext (congrArg (fun x => TwoCursor.mk (zeroBodyProof mode bodyLen) x b) (by omega)) rfl)

private theorem zbp_hfq_r0_trans (leaf : ByteArray)
    (hdec : decodeBaseColsLeaf leaf 20 8 = some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)))
    (qCount logD logL : Nat) (hl : logL ≤ logD) (hd : logD ≤ 32) :
    forIn (m := Option) (List.range qCount) (Array.mkEmpty qCount) (fun i out => do
      let qIdx := (Array.replicate qCount 0)[i]!
      let payload := (Array.replicate qCount leaf)[i]!
      let cols ← decodeBaseColsLeaf payload 20 8
      let witnessCols := cols.extract 0 20
      let baseComb ← combineBaseColsLeaf witnessCols GoldilocksExt5.zero 8
      let xLeaf ← cosetLeafPoint logD logL qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf baseComb xLeaf (Array.replicate 3 GoldilocksExt5.zero)
      pure (ForInStep.yield (out.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) =
    some (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  have hextr : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
      Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
    apply Array.ext; simp; intro k hk1 hk2; simp
  rw [Array.mkEmpty_eq]
  exact list_range_forIn_option_fin
    (fun k : Fin (qCount + 1) => Array.replicate k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))
    rfl (fun k => by
      dsimp only
      rw [getElem!_pos _ k.val (by simp), getElem!_pos _ k.val (by simp),
        Array.getElem_replicate, Array.getElem_replicate,
        Option.bind_eq_bind, hdec, Option.bind_some,
        hextr, Option.bind_eq_bind, nvR1_combineBaseColsLeaf_zero, Option.bind_some,
        Option.bind_eq_bind, nv_cosetLeafPoint_zero logD logL hl hd, Option.bind_some,
        Option.bind_eq_bind, nv_foldCosetLeaf_zero, Option.bind_some, Option.pure_def]
      exact congrArg (fun a => some (ForInStep.yield a))
        (array_replicate_push k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)))

private theorem zbp_zk_mask_loop (cols : Array (Array Goldilocks)) :
    (forIn (m := Option) [:8] (Array.mkEmpty 8) (fun u (outV : Array GoldilocksExt5) =>
        let maskVal : GoldilocksExt5 :=
          ⟨(cols[20]!)[u]!, (cols[21]!)[u]!, (cols[22]!)[u]!, (cols[23]!)[u]!, (cols[24]!)[u]!⟩
        pure (ForInStep.yield (outV.push ((Array.replicate 8 GoldilocksExt5.zero)[u]!.add
          (GoldilocksExt5.zero.mul maskVal)))))) =
    some (Array.replicate 8 GoldilocksExt5.zero) := by
  rw [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  exact list_range_forIn_option_fin (fun u : Fin 9 => Array.replicate u.val GoldilocksExt5.zero) rfl
    (fun u => by
      dsimp only; rw [nv_zero_mul, getElem!_pos _ u.val (by simp), Array.getElem_replicate, nv_zero_add]
      exact congrArg (fun a => some (ForInStep.yield a)) (array_replicate_push u.val GoldilocksExt5.zero))

private theorem zbp_hfq_r0_zk (leaf : ByteArray)
    (hdec : decodeBaseColsLeaf leaf 25 8 = some (Array.replicate 25 (Array.replicate 8 Goldilocks.zero)))
    (qCount logD logL : Nat) (hl : logL ≤ logD) (hd : logD ≤ 32) :
    forIn (m := Option) (List.range qCount) (Array.mkEmpty qCount) (fun i out => do
      let qIdx := (Array.replicate qCount 0)[i]!
      let payload := (Array.replicate qCount leaf)[i]!
      let cols ← decodeBaseColsLeaf payload 25 8
      let witnessCols := cols.extract 0 20
      let baseComb ← combineBaseColsLeaf witnessCols GoldilocksExt5.zero 8
      let combinedVals ← do
        let mut outV := Array.mkEmpty 8
        for u in [0:8] do
          let maskVal : GoldilocksExt5 :=
            ⟨(cols[20]!)[u]!, (cols[21]!)[u]!, (cols[22]!)[u]!, (cols[23]!)[u]!, (cols[24]!)[u]!⟩
          outV := outV.push (baseComb[u]!.add (GoldilocksExt5.zero.mul maskVal))
        some outV
      let xLeaf ← cosetLeafPoint logD logL qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf (Array.replicate 3 GoldilocksExt5.zero)
      pure (ForInStep.yield (out.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) =
    some (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  have hextr : (Array.replicate 25 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
      Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
    apply Array.ext; simp; intro k hk1 hk2; simp
  rw [Array.mkEmpty_eq]
  exact list_range_forIn_option_fin
    (fun k : Fin (qCount + 1) => Array.replicate k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))
    rfl (fun k => by
      dsimp only
      rw [getElem!_pos _ k.val (by simp), getElem!_pos _ k.val (by simp),
        Array.getElem_replicate, Array.getElem_replicate,
        Option.bind_eq_bind, hdec, Option.bind_some,
        hextr, Option.bind_eq_bind, nvR1_combineBaseColsLeaf_zero, Option.bind_some,
        Option.bind_eq_bind, zbp_zk_mask_loop, Option.bind_some, Option.bind_some,
        Option.bind_eq_bind, nv_cosetLeafPoint_zero logD logL hl hd, Option.bind_some,
        nv_foldCosetLeaf_zero, Option.bind_some, Option.pure_def]
      exact congrArg (fun a => some (ForInStep.yield a))
        (array_replicate_push k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)))

private def zbpBackRoundBytes (pAct : WhirParams) (isZk : Bool) (r : Nat) : Nat :=
  pAct.zkSaltBytes + (if r == 0 then (if isZk then 25 else 20) * 64 else 320) +
    64 * pAct.roundLeaves r

private def zbpBackSum (pAct : WhirParams) (isZk : Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => zbpBackSum pAct isZk k + zbpBackRoundBytes pAct isZk k

private theorem zbpBackSum_mono (pAct : WhirParams) (isZk : Bool) {a b : Nat} (h : a ≤ b) :
    zbpBackSum pAct isZk a ≤ zbpBackSum pAct isZk b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

private def zbpFrontAt (frontInit R fln r : Nat) : Nat :=
  if r < R then frontInit + 392 * r
  else frontInit + 392 * (R - 1) + 248 + 40 * 2 ^ fln

/-- Exact total zero-body byte length for `p` under `emptyDB` (satisfies `cFin.finish = true`). -/
def zbpBodyLen (p : WhirParams) : Nat :=
  let isZk := p.mode == .zk
  let pAct := p.activeParams
  let setupFront := if isZk then 184 else 144
  let R := p.numRounds
  let fln := pAct.logFinalPolyLen
  setupFront + 392 * (R - 1) + 248 + 40 * 2 ^ fln + 80 * fln + zbpBackSum pAct isZk R

private theorem zbp_verifyWhirCoreWith_emptyH
    (p : WhirParams) (chInit : V7Challenger) (hzInit : ZeroSqueezeChWith emptyH chInit)
    (hCols : p.numCols = 20) (hK3 : p.foldingFactor = 3) (hOod2 : p.oodSamples = 2)
    (hR2 : 2 ≤ p.numRounds) (hShape : p.shapeValid = true)
    (hQpowPos : 0 < p.queryPowBits) :
    let isZk := p.mode == .zk
    let pAct := p.activeParams
    let frontInit := if isZk then 188 else 148
    let proof := zeroBodyProof p.mode (zbpBodyLen p)
    let evalPt := Array.replicate pAct.logNumRows GoldilocksExt5.zero
    let zookRhoOpt := if isZk then some GoldilocksExt5.zero else none
    verifyWhirCoreWith emptyH pAct ⟨proof, frontInit, 4 + zbpBodyLen p⟩ chInit evalPt
      GoldilocksExt5.one V7Challenger.zeroDigest GoldilocksExt5.zero
      #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]
      GoldilocksExt5.zero zookRhoOpt = true := by
  intro isZk pAct frontInit proof evalPt zookRhoOpt
  -- Extract structural bounds on `pAct` from `hShape`
  have hpActCols : pAct.numCols = 20 := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> exact hCols
  have hpActK3 : pAct.foldingFactor = 3 := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> exact hK3
  have hpActOod2 : pAct.oodSamples = 2 := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> exact hOod2
  have hpActR : pAct.numRounds = p.numRounds := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams WhirParams.numRounds; cases p.mode <;> rfl
  have hpActQ : pAct.queries = p.queries := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> rfl
  have hpActQpow : pAct.queryPowBits = p.queryPowBits := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> rfl
  have hpActMode : pAct.mode = p.mode := by
    cases hm : p.mode <;> simp [pAct, WhirParams.activeParams, WhirParams.zkExtParams, hm]
  have hShapeUnp :
      p.logNumRows = p.logFinalPolyLen + p.numRounds * p.foldingFactor ∧
      p.queryPowBits < 64 ∧
      (∀ q ∈ p.queries, 0 < q) ∧
      pAct.roundDomain 0 ≤ 32 ∧
      (∀ r < pAct.numRounds, 0 < pAct.roundLeaves r ∧ pAct.roundLeaves r < 63) := by
    have hs := hShape
    unfold WhirParams.shapeValid at hs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs
    exact ⟨hs.1.1.1.1.1.2, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩
  obtain ⟨hLogEq, hQpowLt, hQsPos, hDom0Le32, hLeavesRange⟩ := hShapeUnp
  have hpActLogEq : pAct.logNumRows = pAct.logFinalPolyLen + pAct.numRounds * 3 := by
    rw [hpActR]
    rw [hK3] at hLogEq
    cases hm : p.mode <;> simp only [pAct, WhirParams.activeParams, WhirParams.zkExtParams, hm] <;> omega
  have hDomLe32 : ∀ r, pAct.roundDomain r ≤ 32 := fun r => by
    have : pAct.roundDomain r ≤ pAct.roundDomain 0 := by
      unfold WhirParams.roundDomain; omega
    omega
  have hLeavesLeDom : ∀ r, pAct.roundLeaves r ≤ pAct.roundDomain r := fun r => by
    unfold WhirParams.roundLeaves; omega
  have hFrontInitEq : frontInit = 4 + (if isZk then 184 else 144) := by
    dsimp only [frontInit]; cases isZk <;> rfl
  have hTotalEq : 4 + zbpBodyLen p =
      frontInit + 392 * (p.numRounds - 1) + 248 + 40 * 2 ^ pAct.logFinalPolyLen +
        80 * pAct.logFinalPolyLen + zbpBackSum pAct isZk p.numRounds := by
    unfold zbpBodyLen
    change 4 + ((if isZk then 184 else 144) + 392 * (p.numRounds - 1) + 248 +
      40 * 2 ^ pAct.logFinalPolyLen + 80 * pAct.logFinalPolyLen +
      zbpBackSum pAct isZk p.numRounds) = _
    rw [hFrontInitEq]; omega
  set R := p.numRounds
  set fln := pAct.logFinalPolyLen
  set bodyLen := zbpBodyLen p
  set backAt : Nat → Nat := fun r => 4 + bodyLen - zbpBackSum pAct isZk r
  set frontAt : Nat → Nat := fun r => zbpFrontAt frontInit R fln r
  -- Loop invariant over `r ∈ [0..R]`
  let Inv : Nat →
      TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 → Prop :=
    fun r st =>
      st.1 = ⟨proof, frontAt r, backAt r⟩ ∧
      ZeroSqueezeChWith emptyH st.2.1 ∧
      st.2.2.1 = (if r == 0 then GoldilocksExt5.one else GoldilocksExt5.zero) ∧
      st.2.2.2.1 = V7Challenger.zeroDigest ∧
      st.2.2.2.2.1 = Array.replicate (3 * r) GoldilocksExt5.zero ∧
      (∀ g ∈ st.2.2.2.2.2.1.toList, g.foldStart ≤ pAct.logNumRows) ∧
      (r = R → st.2.2.2.2.2.2 = Array.replicate (2 ^ fln) GoldilocksExt5.zero)
  unfold verifyWhirCoreWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  dsimp only
  rw [range_zero_forIn_eq_list, hpActR]
  have hInv0 : Inv 0 (⟨proof, frontInit, 4 + bodyLen⟩, chInit, GoldilocksExt5.one,
      V7Challenger.zeroDigest, #[], #[], #[]) := by
    refine ⟨?_, hzInit, rfl, rfl, rfl, fun _ h => by simp at h, fun h => by omega⟩
    dsimp only [frontAt, backAt, zbpFrontAt, zbpBackSum]
    rw [ite_eq_left (by omega : 0 < R)]; simp
  rw [Option.bind_eq_bind]
  refine option_bind_forIn_range_inv Inv R _ hInv0 (fun r hr st hst => by
      obtain ⟨hcur, hzch, hcl, hroot, hfolds, hgl, _⟩ := hst
      rcases st with ⟨cur, ch, claim, currentRoot, allFolds, glued, residual⟩
      dsimp only at hcur hzch hcl hroot hfolds hgl
      subst hcur; subst hcl; subst hroot; subst hfolds
      have hqLen : r < pAct.queries.length := by rw [← WhirParams.numRounds, hpActR]; exact hr
      set qCount := pAct.queries[r]'hqLen
      have hqGet : pAct.queries[r]? = some qCount := List.getElem?_eq_getElem hqLen
      have hqPos : 0 < qCount := hQsPos qCount (by rw [← hpActQ]; exact List.getElem_mem hqLen)
      have hlr := hLeavesRange r (by rw [hpActR]; exact hr)
      have hflAt : frontAt r = frontInit + 392 * r := by
        dsimp only [frontAt, zbpFrontAt]; rw [ite_eq_left hr]
      have h4leF : 4 ≤ frontAt r := by rw [hflAt, hFrontInitEq]; omega
      have hBackStep : zbpBackSum pAct isZk (r + 1) =
          zbpBackSum pAct isZk r + zbpBackRoundBytes pAct isZk r := rfl
      have hBackMono : zbpBackSum pAct isZk (r + 1) ≤ zbpBackSum pAct isZk R :=
        zbpBackSum_mono pAct isZk (by omega)
      have hBackSub : backAt r - zbpBackRoundBytes pAct isZk r = backAt (r + 1) := by
        dsimp only [backAt]; omega
      have hBackLe : backAt r ≤ 4 + bodyLen := Nat.sub_le _ _
      -- Step 1: 3 sumcheck rounds (drops `1 ↦ 0` at `r = 0`, stays `0` at `r > 0`)
      have hFscLeB : frontAt r + 240 ≤ backAt r := by
        dsimp only [backAt]; rw [hflAt]
        have : 392 * r ≤ 392 * (R - 1) := Nat.mul_le_mul_left 392 (by omega)
        have : zbpBackSum pAct isZk r ≤ zbpBackSum pAct isZk R := zbpBackSum_mono pAct isZk (by omega)
        omega
      have hsc : ∃ t1,
          runSumcheckRoundsWith emptyH ⟨proof, frontAt r, backAt r⟩ ch
            (if (r == 0) = true then GoldilocksExt5.one else GoldilocksExt5.zero) 3 =
            some (⟨proof, frontAt r + 240, backAt r⟩, t1, GoldilocksExt5.zero,
              Array.replicate 3 GoldilocksExt5.zero) ∧
          ZeroSqueezeChWith emptyH t1 := by
        by_cases hr0 : r = 0
        · subst hr0; simp only [beq_self_eq_true, ↓reduceIte]
          exact zbp_runSumcheck_oneDrop p.mode bodyLen ch h4leF hFscLeB hBackLe hzch
        · have hne : (r == 0) = false := beq_false_of_ne hr0
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simpa only [show 80 * 3 = 240 from rfl] using
            zbp_runSumcheck_zero p.mode bodyLen 3 (frontAt r) (backAt r) ch h4leF hFscLeB hBackLe hzch
      obtain ⟨t1, hscEq, hzt1⟩ := hsc
      have hAllFoldsPush :
          Array.replicate (3 * r) GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero =
            Array.replicate (3 * (r + 1)) GoldilocksExt5.zero := by
        apply Array.ext; simp; omega
        intro i hi1 hi2
        by_cases hi : i < 3 * r
        · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate, Array.getElem_replicate]
        · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate, Array.getElem_replicate]
      -- Common helper for leaf opening + folding at round `r`
      set payBytes := if r == 0 then (if isZk then 25 else 20) * 64 else 320
      have hBackRoundEq : pAct.zkSaltBytes + payBytes + 64 * pAct.roundLeaves r =
          zbpBackRoundBytes pAct isZk r := rfl
      -- Split on `isFinal : r + 1 == R`
      by_cases hfin : r + 1 = R
      · -- Final round (`r = R - 1`, so `r ≠ 0` since `2 ≤ R`)
        have hrNe0 : r ≠ 0 := by omega
        have hrBeq0 : (r == 0) = false := beq_false_of_ne hrNe0
        have hpay320 : payBytes = 320 := by simp [payBytes, hrBeq0]
        have hFrontFin : frontAt (r + 1) = frontAt r + 240 + 40 * 2 ^ fln + 8 := by
          dsimp only [frontAt, zbpFrontAt]
          rw [ite_eq_right (by omega : ¬ r + 1 < R), ite_eq_left hr]; omega
        have hSpaceFin : frontAt r + 240 + 40 * 2 ^ fln + 8 + zbpBackRoundBytes pAct isZk r ≤ backAt r := by
          dsimp only [backAt]; rw [hflAt]; omega
        -- Read `2 ^ fln` residual zeros
        let resBytes := (List.range (2 ^ fln)).foldl
          (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty
        have hResLoop :
            forIn (m := Option) (List.range (2 ^ fln))
              (TwoCursor.mk proof (frontAt r + 240) (backAt r), Array.mkEmpty (2 ^ fln), ByteArray.empty)
              (fun _ stR => do
                let __x ← stR.1.readFrontExt5
                pure (ForInStep.yield (__x.1, stR.2.1.push __x.2, GoldilocksExt5.pushBytes stR.2.2 __x.2))) =
            some (⟨proof, frontAt r + 240 + 40 * 2 ^ fln, backAt r⟩,
              Array.replicate (2 ^ fln) GoldilocksExt5.zero, resBytes) := by
          rw [list_range_forIn_option_fin
            (fun k : Fin (2 ^ fln + 1) =>
              (TwoCursor.mk proof (frontAt r + 240 + 40 * k.val) (backAt r),
               Array.replicate k.val GoldilocksExt5.zero,
               (List.range k.val).foldl (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty))]
          · rfl
          · simp [Array.mkEmpty_eq]
          · intro k
            have hrk := zeroBodyProof_readFrontExt5 p.mode bodyLen
              (f := frontAt r + 240 + 40 * k.val) (b := backAt r) (by omega)
              (by have := k.isLt; omega) hBackLe
            dsimp only
            simp only [Fin.val_castSucc, Fin.val_succ]
            rw [Option.bind_eq_bind, hrk, Option.bind_some]
            simp only [Option.pure_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact congrArg (fun p => some (ForInStep.yield p))
              (Prod.ext (congrArg (fun f => TwoCursor.mk proof f (backAt r)) (by omega))
                (Prod.ext (array_replicate_push k.val GoldilocksExt5.zero) rfl))
        -- Observe residual + PoW + query indices
        have hobsRes : observeTaggedWith emptyH t1 .whirSumcheck resBytes =
            { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [emptyH_hashBytes, hzt1.1, byteArray_empty_append_nv]; rfl
        have hflRes := chFlushWith_emptyH
          (c := { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
        let t4 := (chFlushWith emptyH (observeTaggedWith emptyH t1 .whirSumcheck resBytes)).observeDigest64
          V7Challenger.zeroDigest
        have hpow : checkRoundPowWith emptyH
            ⟨proof, frontAt r + 240 + 40 * 2 ^ fln, backAt r⟩
            (observeTaggedWith emptyH t1 .whirSumcheck resBytes) pAct.queryPowBits =
            some (⟨proof, frontAt r + 240 + 40 * 2 ^ fln + 8, backAt r⟩, t4) :=
          checkRoundPowWith_of_step (by rw [hpActQpow]; exact beq_false_of_ne (by omega))
            (zeroBodyProof_readFrontBase p.mode bodyLen (by omega) (by omega) hBackLe)
            (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hobsRes, hflRes.1]))
            (checkPowDigest_zero_any _ (by rw [hpActQpow]; exact hQpowLt))
        have hobsQ : t4 =
            { chFlushWith emptyH (observeTaggedWith emptyH t1 .whirSumcheck resBytes) with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [hobsRes, hflRes.2.1, byteArray_empty_append_nv]; rfl
        have hflQ := chFlushWith_emptyH
          (c :=
            { chFlushWith emptyH (observeTaggedWith emptyH t1 .whirSumcheck resBytes) with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          (by rw [hobsRes]; exact hflRes.2.2.1) (by rw [hobsRes]; exact hflRes.2.2.2.1)
          (by rw [digest64Bytes_size]; decide)
        obtain ⟨t5, hqs5, hzt5, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hflQ.2 (by omega : pAct.roundLeaves r < 64)
        rw [← hobsQ, ← sampleQueryIndicesWith_eq_flush emptyH t4 (pAct.roundLeaves r) qCount hqPos] at hqs5
        have hopen := zbp_readAndVerifyPrunedOpening p.mode bodyLen pAct.mode.leafDomain
          (f := frontAt r + 240 + 40 * 2 ^ fln + 8) (b := backAt r)
          (logLeaves := pAct.roundLeaves r) (qCount := qCount)
          (payloadBytes := 320) (saltBytes := pAct.zkSaltBytes)
          (by omega) hqPos hlr.1 (by rw [← hpay320, hBackRoundEq]; exact hSpaceFin) hBackLe
        have hopenSub : backAt r - (pAct.zkSaltBytes + 320 + 64 * pAct.roundLeaves r) = backAt (r + 1) := by
          rw [← hpay320, hBackRoundEq, hBackSub]
        rw [hopenSub] at hopen
        -- Assemble final round step
        refine ⟨(⟨proof, frontAt (r + 1), backAt (r + 1)⟩, t5, GoldilocksExt5.zero,
          V7Challenger.zeroDigest, Array.replicate (3 * (r + 1)) GoldilocksExt5.zero, glued,
          Array.replicate (2 ^ fln) GoldilocksExt5.zero), ?_,
          ⟨rfl, hzt5, by simp [beq_false_of_ne (Nat.succ_ne_zero r)], rfl, rfl, hgl, fun _ => rfl⟩⟩
        rw [Option.bind_eq_bind, hqGet, Option.bind_some, hpActK3,
          Option.bind_eq_bind, hscEq, Option.bind_some, hAllFoldsPush,
          show ((r + 1 == R) = true) from beq_iff_eq.mpr hfin,
          ite_eq_left rfl, range_zero_forIn_eq_list, Option.bind_eq_bind]
        change (forIn (m := Option) (List.range (2 ^ fln))
          (TwoCursor.mk proof (frontAt r + 240) (backAt r), Array.mkEmpty (2 ^ fln), ByteArray.empty) _).bind _ = _
        rw [hResLoop, Option.bind_some, Option.bind_eq_bind, hpow, Option.bind_some,
          Option.bind_eq_bind, hqs5, Option.bind_some]
        dsimp only
        simp only [hrBeq0, Bool.false_eq_true, ↓reduceIte, show (2 ^ 3 * 40 : Nat) = 320 from rfl]
        rw [Option.bind_eq_bind, hopen, Option.bind_some,
          Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
        conv_lhs =>
          arg 1
          simp only [show (2 ^ 3 : Nat) = 8 from rfl]
        rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8)
            qCount (pAct.roundDomain r) (pAct.roundLeaves r) qCount (Array.mkEmpty qCount)
            (hLeavesLeDom r) (hDomLe32 r) le_rfl,
          Option.bind_some, Array.mkEmpty_eq, Array.empty_append,
          ← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind]
        rw [list_forIn_option_fin
          (fun _ : Fin ((List.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)).length + 1) =>
            PUnit.unit)]
        · rw [Option.bind_some, hFrontFin]; rfl
        · rfl
        · intro k
          simp only [List.getElem_replicate, evalUnivariateHorner_replicate_zero,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · -- Non-final round (`r + 1 < R`)
        have hNotFin : (r + 1 == R) = false := beq_false_of_ne hfin
        have hFrontNext : frontAt (r + 1) = frontAt r + 392 := by
          dsimp only [frontAt, zbpFrontAt]
          rw [ite_eq_left (by omega : r + 1 < R), ite_eq_left hr]; omega
        have hSpaceMid : frontAt r + 392 + zbpBackRoundBytes pAct isZk r ≤ backAt r := by
          dsimp only [backAt]; rw [hflAt]
          have : 392 * (r + 1) ≤ 392 * (R - 1) := Nat.mul_le_mul_left 392 (by omega)
          omega
        -- Read `nextRoot`, `2` OODs, PoW, `queries`, pruned opening, `shiftRand`
        have hrd := zeroBodyProof_readFrontDigest64 p.mode bodyLen
          (f := frontAt r + 240) (b := backAt r) (by omega) (by omega) hBackLe
        have hobsR : t1.observeDigest64 V7Challenger.zeroDigest =
            { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [hzt1.1, byteArray_empty_append_nv]; rfl
        have hflR := chFlushWith_emptyH
          (c := { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
        obtain ⟨t3, hoods0, ht3a, ht3s, ht3p⟩ :=
          zbp_readOod p.mode bodyLen (f := frontAt r + 240 + 64) (b := backAt r)
            (by omega) (by omega) hBackLe hflR.2
        have hoods : readOodSamplesWith emptyH ⟨proof, frontAt r + 240 + 64, backAt r⟩
            (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
            some (⟨proof, frontAt r + 240 + 64 + 80, backAt r⟩, t3,
              #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
          unfold readOodSamplesWith at hoods0 ⊢
          simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
            List.forIn_cons, List.forIn_nil] at hoods0 ⊢
          rwa [sampleChallengeExt5With_eq_flush, hobsR]
        have hflP := chFlushWith_emptyH ht3a ht3s (by rw [ht3p, digest64PairBytes_size]; decide)
        let t4 := (chFlushWith emptyH t3).observeDigest64 V7Challenger.zeroDigest
        have hpow : checkRoundPowWith emptyH ⟨proof, frontAt r + 240 + 64 + 80, backAt r⟩ t3
            pAct.queryPowBits = some (⟨proof, frontAt r + 392, backAt r⟩, t4) := by
          simpa only [show frontAt r + 240 + 64 + 80 + 8 = frontAt r + 392 by omega] using
            checkRoundPowWith_of_step (by rw [hpActQpow]; exact beq_false_of_ne (by omega))
              (zeroBodyProof_readFrontBase p.mode bodyLen (f := frontAt r + 240 + 64 + 80) (b := backAt r)
                (by omega) (by omega) hBackLe)
              (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hflP.1]))
              (checkPowDigest_zero_any _ (by rw [hpActQpow]; exact hQpowLt))
        have hobsQ : t4 =
            { chFlushWith emptyH t3 with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [hflP.2.1, byteArray_empty_append_nv]; rfl
        have hflQ := chFlushWith_emptyH
          (c :=
            { chFlushWith emptyH t3 with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          hflP.2.2.1 hflP.2.2.2.1 (by rw [digest64Bytes_size]; decide)
        obtain ⟨t5, hqs5, hzt5, _, _⟩ :=
          sampleQueryIndicesWith_of_zeroSqueeze hflQ.2 (by omega : pAct.roundLeaves r < 64)
        rw [← hobsQ, ← sampleQueryIndicesWith_eq_flush emptyH t4 (pAct.roundLeaves r) qCount hqPos] at hqs5
        obtain ⟨t6, hsh6, hzt6, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5
        have hopen := zbp_readAndVerifyPrunedOpening p.mode bodyLen pAct.mode.leafDomain
          (f := frontAt r + 392) (b := backAt r) (logLeaves := pAct.roundLeaves r)
          (qCount := qCount) (payloadBytes := payBytes) (saltBytes := pAct.zkSaltBytes)
          (by omega) hqPos hlr.1 (by rw [hBackRoundEq]; exact hSpaceMid) hBackLe
        rw [hBackRoundEq, hBackSub] at hopen
        -- Leaf folding (handles `r = 0` transparent, `r = 0` ZK, and `r > 0`)
        let glA := glued ++ Array.replicate 2
          { foldStart := 3 * (r + 1), scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
        let glB := glA ++ Array.replicate qCount
          { foldStart := 3 * (r + 1), scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
        obtain ⟨hglA, hglB⟩ := nvR1_glued_const GoldilocksExt5.zero qCount (3 * (r + 1)) glued hqPos
        have hglB_le : ∀ g ∈ glB.toList, g.foldStart ≤ pAct.logNumRows := fun g hg => by
          have hfs : 3 * (r + 1) ≤ pAct.logNumRows := by rw [hpActLogEq, hpActR]; omega
          rw [Array.toList_append, List.mem_append] at hg
          rcases hg with hgA | hgQ
          · rw [Array.toList_append, List.mem_append] at hgA
            rcases hgA with hgOld | hgO
            · exact hgl g hgOld
            · rw [Array.toList_replicate] at hgO; rw [List.eq_of_mem_replicate hgO]; exact hfs
          · rw [Array.toList_replicate] at hgQ; rw [List.eq_of_mem_replicate hgQ]; exact hfs
        refine ⟨(⟨proof, frontAt (r + 1), backAt (r + 1)⟩, t6, GoldilocksExt5.zero,
          V7Challenger.zeroDigest, Array.replicate (3 * (r + 1)) GoldilocksExt5.zero, glB, residual), ?_,
          ⟨rfl, hzt6, by simp [beq_false_of_ne (Nat.succ_ne_zero r)], rfl, rfl, hglB_le, fun h => by omega⟩⟩
        rw [Option.bind_eq_bind, hqGet, Option.bind_some, hpActK3,
          Option.bind_eq_bind, hscEq, Option.bind_some, hAllFoldsPush,
          hNotFin, ite_eq_right Bool.false_ne_true,
          Option.bind_eq_bind, hrd, Option.bind_some,
          hpActOod2, Option.bind_eq_bind, hoods, Option.bind_some,
          Option.bind_eq_bind, hpow, Option.bind_some,
          Option.bind_eq_bind, hqs5, Option.bind_some]
        dsimp only
        rw [Option.bind_eq_bind]
        refine Eq.trans (congrArg (fun x => Option.bind x _) (a₂ := some
          (⟨proof, frontAt r + 392, backAt (r + 1)⟩, Array.replicate qCount (nvZeroBytes payBytes))) ?_) ?_
        · dsimp only [zookRhoOpt]
          by_cases hr0 : r = 0
          · subst hr0
            cases hzk : isZk
            · have hp : payBytes = 1280 := by simp [payBytes, hzk]
              simpa [hzk, hpActCols, hp] using hopen
            · have hp : payBytes = 1600 := by simp [payBytes, hzk]
              simpa [hzk, hpActCols, hp] using hopen
          · have hrBeq0 : (r == 0) = false := beq_false_of_ne hr0
            have hp : payBytes = 320 := by simp [payBytes, hrBeq0]
            simpa [hrBeq0, hp] using hopen
        · rw [Option.bind_some, Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
          refine Eq.trans (congrArg (fun x => Option.bind x _) (a₂ := some
            (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))) ?_) ?_
          · by_cases hr0 : r = 0
            · subst hr0
              simp only [beq_self_eq_true, ↓reduceIte, show (2 ^ 3 : Nat) = 8 from rfl, hpActCols]
              cases hzk : isZk
              · have hp1280 : payBytes = 1280 := by simp [payBytes, hzk]
                dsimp only [zookRhoOpt]; simp only [hzk, Bool.false_eq_true, ↓reduceIte, hp1280,
                  Option.bind_eq_bind, Option.bind_some]
                exact zbp_hfq_r0_trans (nvZeroBytes 1280)
                  (by rw [show (1280 : Nat) = 20 * 8 * 8 from rfl]; exact nv_decodeBaseColsLeaf_zero 20 8)
                  qCount (pAct.roundDomain 0) (pAct.roundLeaves 0) (hLeavesLeDom 0) (hDomLe32 0)
              · have hp1600 : payBytes = 1600 := by simp [payBytes, hzk]
                dsimp only [zookRhoOpt]; simp only [hzk, ↓reduceIte, hp1600]
                exact zbp_hfq_r0_zk (nvZeroBytes 1600)
                  (by rw [show (1600 : Nat) = 25 * 8 * 8 from rfl]; exact nv_decodeBaseColsLeaf_zero 25 8)
                  qCount (pAct.roundDomain 0) (pAct.roundLeaves 0) (hLeavesLeDom 0) (hDomLe32 0)
            · have hrBeq0 : (r == 0) = false := beq_false_of_ne hr0
              have hp320 : payBytes = 320 := by simp [payBytes, hrBeq0]
              simp only [hrBeq0, Bool.false_eq_true, ↓reduceIte, show (2 ^ 3 : Nat) = 8 from rfl, hp320]
              simpa only [Array.mkEmpty_eq, Array.empty_append] using
                nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8)
                  qCount (pAct.roundDomain r) (pAct.roundLeaves r) qCount (Array.mkEmpty qCount)
                  (hLeavesLeDom r) (hDomLe32 r) le_rfl
          · rw [Option.bind_some, ite_eq_right Bool.false_ne_true,
              Option.bind_eq_bind, hsh6, Option.bind_some]
            simp only [Array.size_replicate,
              show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
                (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
            rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hglA, Option.bind_some,
              option_forIn_range_yield_eq_foldl, hglB, Option.bind_some, hFrontNext]
            rfl) (fun res hInvEnd => by
  rcases res with ⟨curE, chE, clE, rootE, foldsE, glE, resE⟩
  obtain ⟨hcurE, hzE, hclE, _, hfoldsE, hglE, hresE⟩ := hInvEnd
  dsimp only at hcurE hzE hclE hfoldsE hglE hresE
  have hclE0 : clE = GoldilocksExt5.zero := by
    rw [hclE, beq_false_of_ne (by omega : R ≠ 0)]; rfl
  have hresE0 : resE = Array.replicate (2 ^ fln) GoldilocksExt5.zero := hresE rfl
  subst hcurE; subst hclE0; subst hfoldsE; subst hresE0
  -- Terminal sumcheck (`fln` rounds) + exact `finish` + weight/residual check!
  have hFrontEnd : frontAt R = frontInit + 392 * (R - 1) + 248 + 40 * 2 ^ fln := by
    dsimp only [frontAt, zbpFrontAt]; rw [ite_eq_right (Nat.lt_irrefl R)]
  have hFinMeet : frontAt R + 80 * fln = backAt R := by
    dsimp only [backAt]; rw [hFrontEnd]; omega
  obtain ⟨tFin, hscFin, _⟩ := zbp_runSumcheck_zero p.mode bodyLen fln (frontAt R) (backAt R) chE
    (by rw [hFrontEnd, hFrontInitEq]; omega) (by omega) (Nat.sub_le _ _) hzE
  change (runSumcheckRoundsWith emptyH ⟨proof, frontAt R, backAt R⟩ chE GoldilocksExt5.zero fln).bind _ = some ()
  rw [hscFin, Option.bind_some, hFinMeet]
  have hfinT : (TwoCursor.mk proof (backAt R) (backAt R)).finish = true := by
    unfold TwoCursor.finish; simp
  change (if (!(TwoCursor.mk proof (backAt R) (backAt R)).finish) = true then _ else _) = some ()
  rw [hfinT, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hfpEq : Array.replicate (3 * R) GoldilocksExt5.zero ++ Array.replicate fln GoldilocksExt5.zero =
      evalPt := by
    apply Array.ext
    · simp only [Array.size_append, Array.size_replicate, evalPt]; rw [hpActLogEq, hpActR]; omega
    · intro i hi1 hi2
      by_cases hi : i < 3 * R
      · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate]; simp [evalPt]
      · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate]; simp [evalPt]
  rw [hfpEq, show (evalPt.size != evalPt.size) = false by simp, ite_eq_right Bool.false_ne_true]
  obtain ⟨bw, hbw⟩ : ∃ bw, eqEval evalPt evalPt = some bw := by unfold eqEval; simp
  rw [Option.bind_eq_bind, hbw, Option.bind_some]
  obtain ⟨bw', hbw'⟩ : ∃ bw',
      forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] bw (fun i a =>
        let (oodPt, _) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
        let wOod := univariateWeightEval oodPt evalPt
        pure (ForInStep.yield (a.add ((powersExt5 GoldilocksExt5.zero
          ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul wOod)))) =
      some bw' := by
    rw [option_forIn_range_yield_eq_foldl]; exact ⟨_, rfl⟩
  rw [Option.bind_eq_bind, hbw', Option.bind_some]
  obtain ⟨tw, htw⟩ := nv_evalGluedWeight_some evalPt glE bw' (by simpa [evalPt] using hglE)
  rw [htw, Option.bind_some, nv_mleEval_zero fln, Option.bind_some, nv_mul_zero,
    show (GoldilocksExt5.zero != GoldilocksExt5.zero) = false from rfl,
    ite_eq_right Bool.false_ne_true])

private theorem zbp_batchedTarget_one :
    forIn (m := Option) [0:nvTargetsR1.size] GoldilocksExt5.zero (fun c acc =>
      pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero nvTargetsR1.size)[c]!.mul
        nvTargetsR1[c]!)))) = some GoldilocksExt5.one := by
  rw [option_forIn_range_yield_eq_foldl]
  have hsz : nvTargetsR1.size = 20 := by simp [nvTargetsR1]
  rw [hsz, nv_powersExt5_zero]
  have hstep : ∀ k ≤ 19,
      (List.range k).foldl (fun (acc : GoldilocksExt5) i =>
        acc.add ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[1 + i]!.mul
          nvTargetsR1[1 + i]!)) GoldilocksExt5.one = GoldilocksExt5.one := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      rw [getElem!_pos _ (1 + k) (by simp; omega), Array.getElem_append_right (by simp),
        Array.getElem_replicate, nv_zero_mul]
      decide
  have hsplit : List.range 20 = [0] ++ (List.range 19).map (fun i => 1 + i) := by decide
  rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have h0 : GoldilocksExt5.zero.add
      ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[0]!.mul nvTargetsR1[0]!) =
      GoldilocksExt5.one := by decide
  rw [h0, hstep 19 le_rfl]

private theorem zbp_claim0_one :
    forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] GoldilocksExt5.one (fun i acc =>
      pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero
        ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul
        (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!.2)))) = some GoldilocksExt5.one := by
  rw [option_forIn_range_yield_eq_foldl]; decide

private theorem zbp_verifyTransparentMultiWith_emptyH (p : WhirParams)
    (hMode : p.mode = .transparent) (hCols : p.numCols = 20) (hK3 : p.foldingFactor = 3)
    (hOod2 : p.oodSamples = 2) (hR2 : 2 ≤ p.numRounds) (hShape : p.shapeValid = true)
    (hQpowPos : 0 < p.queryPowBits) :
    let evalPt := Array.replicate p.logNumRows GoldilocksExt5.zero
    let proof := zeroBodyProof .transparent (zbpBodyLen p)
    proofRoot0 proof = some V7Challenger.zeroDigest ∧
    verifyTransparentMultiWith emptyH p evalPt nvTargetsR1 proof = true := by
  intro evalPt proof
  set bodyLen := zbpBodyLen p
  have hBodyGe : 144 ≤ bodyLen := by
    unfold bodyLen zbpBodyLen; simp [hMode]; omega
  have hrRoot := zeroBodyProof_readFrontDigest64 .transparent bodyLen
    (f := 4) (b := 4 + bodyLen) (by omega) (by omega) le_rfl
  refine ⟨by unfold proofRoot0; rw [zeroBodyProof_size, hrRoot]; rfl, ?_⟩
  have hch0 : initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1 =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } :=
    initWhirChallengerMultiWith_of_hash (emptyH_hashBytes .whirTranscriptInit _)
      (emptyH_hashBytes .whirAbsorb _) rfl rfl
  have hobs0 : (initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
      V7Challenger.zeroDigest =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
    rw [hch0]; unfold V7Challenger.observeDigest64 V7Challenger.observeBytes; simp [digest64Bytes]
  have hfl1 := chFlushWith_emptyH
    (c :=
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 })
    rfl rfl (by rw [digest64Bytes_size]; decide)
  obtain ⟨ch2, hbg0, hzch2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl1.2
  have hbg : sampleChallengeExt5With emptyH
      ((initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
        V7Challenger.zeroDigest) = some (ch2, GoldilocksExt5.zero) := by
    rw [hobs0, sampleChallengeExt5With_eq_flush]; exact hbg0
  obtain ⟨ch3, hoods0, hch3a, hch3s, hch3p⟩ :=
    zbp_readOod .transparent bodyLen (f := 68) (b := 4 + bodyLen) (by decide) (by omega) le_rfl hzch2
  have hfl2 := chFlushWith_emptyH hch3a hch3s (by rw [hch3p, digest64PairBytes_size]; decide)
  obtain ⟨ch4, hcomb0, hzch4, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl2.2
  have hcomb : sampleChallengeExt5With emptyH ch3 = some (ch4, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush]; exact hcomb0
  have hcore := zbp_verifyWhirCoreWith_emptyH p ch4 hzch4 hCols hK3 hOod2 hR2 hShape hQpowPos
  simp only [hMode, WhirParams.activeParams, show (WhirMode.transparent == .zk) = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at hcore
  unfold verifyTransparentMultiWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  have hg : (p.mode != .transparent || !p.shapeValid ||
      evalPt.size != p.logNumRows || nvTargetsR1.size != p.numCols) = false := by
    simp [hMode, hShape, evalPt, nvTargetsR1, hCols]
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, zeroBodyProof_init, Option.bind_some,
    show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hrRoot, Option.bind_some,
    Option.bind_eq_bind, hbg, Option.bind_some, Option.bind_eq_bind, zbp_batchedTarget_one,
    Option.bind_some, Option.bind_eq_bind, hOod2, hoods0, Option.bind_some,
    Option.bind_eq_bind, hcomb, Option.bind_some, zbp_claim0_one, Option.bind_some,
    hcore, Bool.not_true, ite_eq_right Bool.false_ne_true]

private theorem zbp_verifyZkMultiWith_emptyH (p : WhirParams)
    (hMode : p.mode = .zk) (hSalt : p.zkSaltBytes = 64) (hCols : p.numCols = 20)
    (hK3 : p.foldingFactor = 3) (hOod2 : p.oodSamples = 2) (hR2 : 2 ≤ p.numRounds)
    (hShape : p.shapeValid = true) (hQpowPos : 0 < p.queryPowBits) :
    let evalPt := Array.replicate p.logNumRows GoldilocksExt5.zero
    let proof := zeroBodyProof .zk (zbpBodyLen p)
    proofRoot0 proof = some V7Challenger.zeroDigest ∧
    verifyZkMultiWith emptyH p evalPt nvTargetsR1 proof = true := by
  intro evalPt proof
  set bodyLen := zbpBodyLen p
  have hBodyGe : 184 ≤ bodyLen := by
    unfold bodyLen zbpBodyLen; simp [hMode]; omega
  have hrRoot := zeroBodyProof_readFrontDigest64 .zk bodyLen
    (f := 4) (b := 4 + bodyLen) (by omega) (by omega) le_rfl
  have hrMask := zeroBodyProof_readFrontExt5 .zk bodyLen
    (f := 68) (b := 4 + bodyLen) (by omega) (by omega) le_rfl
  refine ⟨by unfold proofRoot0; rw [zeroBodyProof_size, hrRoot]; rfl, ?_⟩
  have hch0 : initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1 =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } :=
    initWhirChallengerMultiWith_of_hash (emptyH_hashBytes .whirTranscriptInit _)
      (emptyH_hashBytes .whirAbsorb _) rfl rfl
  have hobs2 : observeTaggedWith emptyH
      ((initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
        V7Challenger.zeroDigest)
      .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
    rw [hch0]
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes]; simp [digest64PairBytes]
  have hfl1 := chFlushWith_emptyH
    (c :=
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 })
    rfl rfl (by rw [digest64PairBytes_size]; decide)
  obtain ⟨ch3, hrho0, hzch3, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl1.2
  have hrho : sampleChallengeExt5With emptyH
      (observeTaggedWith emptyH
        ((initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
          V7Challenger.zeroDigest)
        .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero)) =
      some (ch3, GoldilocksExt5.zero) := by
    rw [hobs2, sampleChallengeExt5With_eq_flush]; exact hrho0
  obtain ⟨ch4, hgam, hzch4, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzch3
  obtain ⟨ch5, hoods0, hch5a, hch5s, hch5p⟩ :=
    zbp_readOod .zk bodyLen (f := 108) (b := 4 + bodyLen) (by decide) (by omega) le_rfl hzch4
  have hfl2 := chFlushWith_emptyH hch5a hch5s (by rw [hch5p, digest64PairBytes_size]; decide)
  obtain ⟨ch6, hcomb0, hzch6, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl2.2
  have hcomb : sampleChallengeExt5With emptyH ch5 = some (ch6, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush]; exact hcomb0
  have hcore := zbp_verifyWhirCoreWith_emptyH p ch6 hzch6 hCols hK3 hOod2 hR2 hShape hQpowPos
  simp only [hMode, WhirParams.activeParams, beq_self_eq_true, ↓reduceIte] at hcore
  have hExtPt : evalPt.push GoldilocksExt5.zero =
      Array.replicate p.zkExtParams.logNumRows GoldilocksExt5.zero := by
    simpa [evalPt, WhirParams.zkExtParams] using array_replicate_push p.logNumRows GoldilocksExt5.zero
  have hBlind1 : GoldilocksExt5.one.add (GoldilocksExt5.zero.mul GoldilocksExt5.zero) =
      GoldilocksExt5.one := by decide
  unfold verifyZkMultiWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  have hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPt.size != p.logNumRows || nvTargetsR1.size != p.numCols) = false := by
    simp [hMode, hSalt, hShape, evalPt, nvTargetsR1, hCols]
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, zeroBodyProof_init, Option.bind_some,
    show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hrRoot, Option.bind_some,
    Option.bind_eq_bind, hrMask, Option.bind_some,
    Option.bind_eq_bind, hrho, Option.bind_some, Option.bind_eq_bind, hgam, Option.bind_some,
    Option.bind_eq_bind, zbp_batchedTarget_one, Option.bind_some, hBlind1,
    Option.bind_eq_bind, hOod2, hoods0, Option.bind_some]
  dsimp only
  rw [hcomb, Option.bind_some, zbp_claim0_one, Option.bind_some,
    hExtPt, hcore, Bool.not_true, ite_eq_right Bool.false_ne_true]

private theorem emptyDB_noValidOpeningTransparent (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (hl0 : 0 < p.roundLeaves 0) (hdle : rc0.cert.d ≤ rc0.cert.thrLo) :
    ¬ ExistsValidWhirOpeningTransparent emptyDB p rc0
        (Array.replicate p.logNumRows GoldilocksExt5.zero) nvTargetsR1 V7Challenger.zeroDigest := by
  have hw0 : ∀ x, dbExtractTransCols emptyDB p V7Challenger.zeroDigest 0 x = 0 := fun x =>
    dbExtractBaseCol_eq_zero_of_leaves x fun idx => Or.inl (by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none (emptyDB_preimage_none _)
        (p.roundLeaves 0) _ hl0, Option.bind_none])
  rintro ⟨v, hvDeg, ⟨B, _, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < rc0.cert.d := by
      have hd := hvDeg 0; rw [Polynomial.degree_eq_natDegree hne] at hd; exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, hw0 x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable p.logNumRows (0 : Fp5Model[X]))
      (arrayToFinExt5 p.logNumRows (Array.replicate p.logNumRows GoldilocksExt5.zero)) = 0 := by
    unfold Multilinear.mleEval polyTable; simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargetsR1[0]! = (1 : Fp5Model) := by
    have : nvTargetsR1[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

private theorem emptyDB_noValidOpeningZk (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (hl0 : 0 < p.zkExtParams.roundLeaves 0) (hdle : rc0.cert.d ≤ rc0.cert.thrLo) :
    ¬ ExistsValidWhirOpeningZk emptyDB p rc0
        (Array.replicate p.logNumRows GoldilocksExt5.zero) nvTargetsR1 V7Challenger.zeroDigest := by
  have hw0 : ∀ x, dbExtractZkCols emptyDB p V7Challenger.zeroDigest 0 x = 0 := fun x =>
    dbExtractBaseCol_eq_zero_of_leaves x fun idx => Or.inl (by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none (emptyDB_preimage_none _)
        (p.zkExtParams.roundLeaves 0) _ hl0, Option.bind_none])
  rintro ⟨v, hvDeg, ⟨B, _, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < rc0.cert.d := by
      have hd := hvDeg 0; rw [Polynomial.degree_eq_natDegree hne] at hd; exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, hw0 x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable (p.logNumRows + 1) (0 : Fp5Model[X]))
      (fun i : Fin (p.logNumRows + 1) =>
        if i.val < p.logNumRows then
          GoldilocksExt5.toModel (Array.replicate p.logNumRows GoldilocksExt5.zero)[i.val]!
        else 0) = 0 := by
    unfold Multilinear.mleEval polyTable; simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargetsR1[0]! = (1 : Fp5Model) := by
    have : nvTargetsR1[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

/-- **Constructive ZK Non-Vacuity Witness (`whirForgeZk_nonvacuous`, `v7JZkCtx`, `R = 4`, `F9 05`):**
Exhibits concrete collision-free `(evalPointArr, targetsArr, proof, D)` at locked MSB-blinded
`v7JParams .zk` (`F9 05 00 06`, `maskTarget → ρ → γ`, `64 B` leaf salts, `qpow = 28`) satisfying
`¬ DbHasCollision whirObs D ∧ WhirForgeZk`. -/
theorem whirForgeZk_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeZk (v7JZkCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyZkMultiWith_emptyH (Cryptix.CertiWHIR.v7JParams .zk)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningZk (Cryptix.CertiWHIR.v7JParams .zk) v7JZkRound0
    (by decide) (by decide)
  exact ⟨Array.replicate 20 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .zk (zbpBodyLen (Cryptix.CertiWHIR.v7JParams .zk)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1, by rw [← emptyH_eq]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `v7-J` ZK Non-Vacuity Witness
(`whirForgeZkGen_hop4V7J_nonvacuous`, `hop4V7JZkCtx`, `R = 5`, `F9 05`, `qpow = 32`):**
Exercises the full `verifyZkMultiWith (whirOracleOfDbFor 5 D)` pipeline (`F9 05 00 06`,
`maskTarget → ρ → γ`, MSB blinding `m_ext = 23, fln_ext = 8`, `64 B` leaf salts across all 5 rounds)
on collision-free `D = emptyDB` with `¬ ExistsValidWhirOpeningZk`. -/
theorem whirForgeZkGen_hop4V7J_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeZkGen (hop4V7JZkCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyZkMultiWith_emptyH (Cryptix.CertiWHIR.hop4V7JParams .zk)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningZk (Cryptix.CertiWHIR.hop4V7JParams .zk)
    ((hop4V7JZkCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 22 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .zk (zbpBodyLen (Cryptix.CertiWHIR.hop4V7JParams .zk)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `CDHZ25` ZK Non-Vacuity Witness
(`whirForgeZkGen_hop4Cdhz25_nonvacuous`, `hop4Cdhz25ZkCtx`, `R = 5`, `F9 05`, `qpow = 34`):**
Exercises the full `verifyZkMultiWith (whirOracleOfDbFor 5 D)` pipeline at locked `qpow = 34`
(`maskTarget → ρ → γ`, MSB blinding `m_ext = 23, fln_ext = 8`, `64 B` leaf salts) on collision-free
`D = emptyDB` with `¬ ExistsValidWhirOpeningZk`. -/
theorem whirForgeZkGen_hop4Cdhz25_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeZkGen (hop4Cdhz25ZkCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyZkMultiWith_emptyH (Cryptix.CertiWHIR.hop4Cdhz25Params .zk)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningZk (Cryptix.CertiWHIR.hop4Cdhz25Params .zk)
    ((hop4Cdhz25ZkCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 22 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .zk (zbpBodyLen (Cryptix.CertiWHIR.hop4Cdhz25Params .zk)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `v7-J` Transparent Non-Vacuity Witness
(`whirForgeTransparentGen_hop4V7J_nonvacuous`, `hop4V7JTransCtx`, `R = 5`, `F9 04`):**
Exercises `verifyTransparentMultiWith (whirOracleOfDbFor 5 D)` at locked `Hop 4` transparent
(`R = 5`, `m = 22, fln = 7, qpow = 28`) on collision-free `D = emptyDB` with
`¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparentGen_hop4V7J_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparentGen (hop4V7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyTransparentMultiWith_emptyH (Cryptix.CertiWHIR.hop4V7JParams .transparent)
    rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningTransparent (Cryptix.CertiWHIR.hop4V7JParams .transparent)
    ((hop4V7JTransCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 22 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .transparent (zbpBodyLen (Cryptix.CertiWHIR.hop4V7JParams .transparent)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 3` `v7-J` `S ≤ 8` Transparent Non-Vacuity Witness
(`whirForgeTransparentGen_hop3V7J8Sh_nonvacuous`, `hop3V7J8ShCtx`, `R = 6`, `F9 04`):**
Exercises `verifyTransparentMultiWith (whirOracleOfDbFor 6 D)` at locked `Hop 3` general tier
(`R = 6`, `m = 27, fln = 9, d0 = 32, qpow = 28`) on collision-free `D = emptyDB` with
`¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparentGen_hop3V7J8Sh_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparentGen (hop3V7J8ShCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyTransparentMultiWith_emptyH Cryptix.CertiWHIR.hop3V7J8ShParams
    rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningTransparent Cryptix.CertiWHIR.hop3V7J8ShParams
    ((hop3V7J8ShCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 27 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .transparent (zbpBodyLen Cryptix.CertiWHIR.hop3V7J8ShParams),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `v7-J` `m = 24` Transparent Non-Vacuity Witness
(`whirForgeTransparentGen_hop4V7JM24_nonvacuous`, `hop4V7JM24TransCtx`, `R = 5`, `F9 04`, `qpow = 32`):**
Exercises `verifyTransparentMultiWith (whirOracleOfDbFor 5 D)` at locked Path I `m = 24, b0 = 8,
fln = 9, d0 = 32, qpow = 32` on collision-free `D = emptyDB` with
`¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparentGen_hop4V7JM24_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparentGen (hop4V7JM24TransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyTransparentMultiWith_emptyH Cryptix.CertiWHIR.hop4V7JM24TransParams
    rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningTransparent Cryptix.CertiWHIR.hop4V7JM24TransParams
    ((hop4V7JM24TransCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 24 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .transparent (zbpBodyLen Cryptix.CertiWHIR.hop4V7JM24TransParams),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZk_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZk_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4V7J_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4V7J_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4Cdhz25_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4Cdhz25_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7J_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7J_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop3V7J8Sh_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop3V7J8Sh_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7JM24_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7JM24_nonvacuous

end Cryptix.CertiWHIR.Qrom
