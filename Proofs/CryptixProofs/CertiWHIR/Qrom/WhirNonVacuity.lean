import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# Constructive Non-Vacuity Witness for Unified Hash-Only `WhirForgeTransparent` (`P0-1.B`)

Closes the non-vacuity requirement of Carbon Pass-2 audit **`P0-1.B`**:
constructs a concrete collision-free database `nvDb : WhirQromX → Option WhirQromY`
(`¬ DbHasCollision whirObs nvDb`), concrete `(nvEvalPoint, nvTargets)`, and a concrete
`19,940`-byte proof `nvProof` at locked `v7JParams .transparent` such that:

1. Executable `Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDb nvDb)` accepts (`= true`),
2. Every Round-0 transcript `.hash` query (`r = 1..8`, `.whirOod`, `.whirSumcheck`, `.whirPow`)
   and every Round-0 Merkle `.hash` / `.compress` query executed by `verifyTransparentMultiWith`
   is recorded in `nvDb`,
3. Round-1 entry claim holds for `0 ∈ dbRound1JohnsonList nvDb`,
4. NO valid committed transparent opening exists in `nvDb` for `(nvEvalPoint, nvTargets, nvRoot0)`,
5. Therefore **`whirForgeTransparent_nonvacuous`** proves `WhirForgeTransparent` is genuinely
   non-vacuous on collision-free databases (with strict axiom fence `[propext, Classical.choice, Quot.sound]`).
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
  unfold whirOracleOfDb
  dsimp only
  rw [hbeq, ite_eq_right Bool.false_ne_true, dite_eq_left hsz, hnone]
  rfl

private theorem whirOracleOfDb_compressPair_none {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} (hnone : D (.compress dom l r) = none) :
    (whirOracleOfDb D).compressPair dom l r = V7Challenger.zeroDigest := by
  unfold whirOracleOfDb; dsimp only; rw [hnone]; rfl

private theorem whirOracleOfDb_sqz_ge9 {r ctr : UInt64} {st : Digest64} (hr : 9 ≤ r.toNat) :
    nvH.hashBytes .whirSqueeze (squeezeMsg r st ctr) = V7Challenger.zeroDigest := by
  have hr8 : r ≠ 8 := fun h => by subst h; simp at hr
  have hr8b : (r == 8) = false := beq_false_of_ne hr8
  have hr16 : ¬ (1 ≤ r.toNat ∧ r.toNat ≤ 6) := by omega
  unfold nvH whirOracleOfDb; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr, hr8b, ite_eq_right Bool.false_ne_true, ite_eq_right hr16]
    have hnone : nvDb (squeezeBaseKey r st) = none := by simp [nvDb, squeezeBaseKey]
    rw [hnone]; rfl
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

theorem chSampleU64With_of_zeroSqueeze {c : V7Challenger} (hz : ZeroSqueezeCh c) :
    ∃ c', chSampleU64With nvH c = (c', 0) ∧ ZeroSqueezeCh c' ∧
      c'.round = c.round ∧ c'.state = c.state := by
  obtain ⟨hp, ha, hs, hw, hsqz⟩ := hz
  obtain ⟨c', h1, hp', ha', hs', hw', hr', hst'⟩ :=
    chSampleU64With_of_zeroSqueeze_gen nvH hp hs hw hsqz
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

theorem sampleBase_of_zeroSqueeze {c : V7Challenger} (hz : ZeroSqueezeCh c) :
    ∃ c', chSampleBaseAuxWith nvH sampleFuel c = (c', some Goldilocks.zero) ∧
      ZeroSqueezeCh c' ∧ c'.round = c.round ∧ c'.state = c.state := by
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

theorem sampleChallengeExt5With_of_zeroSqueeze {c : V7Challenger} (hz : ZeroSqueezeCh c) :
    ∃ c', sampleChallengeExt5With nvH c = some (c', GoldilocksExt5.zero) ∧
      ZeroSqueezeCh c' ∧ c'.round = c.round ∧ c'.state = c.state := by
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

private theorem sampleQueryIndicesWith_loop_zero
    (k : Nat) (acc : Array Nat) (c : V7Challenger) (mask : UInt64) (hz : ZeroSqueezeCh c) :
    ∃ c',
      (List.range k).foldl (fun (st : V7Challenger × Array Nat) _ =>
        let (next, w) := chSampleU64With nvH st.1
        (next, st.2.push (w &&& mask).toNat)) (c, acc) =
        (c', acc ++ Array.replicate k 0) ∧
      ZeroSqueezeCh c' ∧ c'.round = c.round ∧ c'.state = c.state := by
  obtain ⟨c', h1, hz', hr', hs'⟩ :=
    foldl_zero_u64_push (chSampleU64With nvH)
      (fun s => ZeroSqueezeCh s ∧ s.round = c.round ∧ s.state = c.state)
      (fun s ⟨hzs, hrs, hss⟩ => by
        obtain ⟨s', h, hzs', hrs', hss'⟩ := chSampleU64With_of_zeroSqueeze hzs
        exact ⟨s', h, hzs', hrs'.trans hrs, hss'.trans hss⟩)
      mask k acc c ⟨hz, rfl, rfl⟩
  exact ⟨c', h1, hz', hr', hs'⟩

theorem sampleQueryIndicesWith_of_zeroSqueeze {c : V7Challenger} (hz : ZeroSqueezeCh c)
    {logLeaves count : Nat} (hl : logLeaves < 64) :
    ∃ c', sampleQueryIndicesWith nvH c logLeaves count = some (c', Array.replicate count 0) ∧
      ZeroSqueezeCh c' ∧ c'.round = c.round ∧ c'.state = c.state := by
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
        let (next, w) := chSampleU64With nvH cur
        cur := next
        out := out.push (w &&& mask).toNat
      return some (cur, out)) =
    some ((List.range count).foldl (fun (st : V7Challenger × Array Nat) _ =>
      let (next, w) := chSampleU64With nvH st.1
      (next, st.2.push (w &&& mask).toNat)) (c, Array.mkEmpty count)) := by
    change some ((forIn (m := Id) [0:count] (c, Array.mkEmpty count) (fun _ st =>
      let (next, w) := chSampleU64With nvH st.1
      pure (ForInStep.yield (next, st.2.push (w &&& mask).toNat)))).run) = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl]
  rw [hfor, hloop]
  simp [Array.mkEmpty_eq]

private theorem nvY_succ (tag : UInt64) (i : Nat) (hi : i + 1 < 25) :
    nvY tag ⟨i + 1, hi⟩ = V7Challenger.zeroDigest := by
  unfold nvY; rw [ite_eq_right]; intro h; exact Nat.succ_ne_zero i (congrArg Fin.val h)

private theorem whirOracleOfDb_hashBytes_sqz_ge24 {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} (hge : ¬ ctr.toNat < 24) :
    (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) = V7Challenger.zeroDigest := by
  unfold whirOracleOfDb; dsimp only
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
    exact (whirOracleOfDb_hashBytes_sqz_1to6 hr16 hctr hap).trans (nvY_succ tag ctr.toNat (by omega))
  · exact whirOracleOfDb_hashBytes_sqz_ge24 hctr

private theorem nvH_sqz_r8 (ctr : UInt64) :
    nvH.hashBytes .whirSqueeze (squeezeMsg 8 (nvTag 13) ctr) = V7Challenger.zeroDigest := by
  rw [nvH_eq]
  by_cases hctr : ctr.toNat < 24
  · have hpp : powParentOfDb nvDb (nvTag 13) = some (nvY 12) :=
      powParentOfDb_eq_of_noCol nvDb_noCollision (stPrev := nvTag 11) (dPow := nvTag 12)
        (nonce := 0) nvDb_abs8 rfl nvDb_pow0 rfl
    exact (whirOracleOfDb_hashBytes_sqz_8 hctr hpp).trans (nvY_succ 12 ctr.toNat (by omega))
  · exact whirOracleOfDb_hashBytes_sqz_ge24 hctr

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
  rw [nvH_eq, whirOracleOfDb_hashBytes_sqz_1to6 (by decide) (by decide) hap]; rfl

private theorem nvH_sqz_r1_1 :
    nvH.hashBytes .whirSqueeze (squeezeMsg 1 (nvTag 3) 1) = V7Challenger.zeroDigest := by
  have hap : absorbParentYOfDb nvDb 1 (nvTag 3) = some nvY1 :=
    absorbParentYOfDb_eq_of_noCol nvDb_noCollision (r := 1) (stPrev := nvTag 2)
      (pend := digest64Bytes nvRoot0) nvDb_abs1 rfl
  rw [nvH_eq, whirOracleOfDb_hashBytes_sqz_1to6 (by decide) (by decide) hap]; rfl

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

/-! ## 6. `WhirCommittedRunTransparent`, `¬ ExistsValidWhirOpeningTransparent`, & `whirForgeTransparent_nonvacuous` -/

/-- Backward induction: ANY `whirClimbFold nvH 0 d path = nvTag k` (`23 + path.length ≤ k ≤ 45`)
forces EVERY pair in `whirClimbPairs` to hit a recorded `.compress .whirNode` entry in `nvDb`! -/
theorem nv_climb_pairs_in_db :
    ∀ (path : List Digest64) (d : Digest64) (k : UInt64),
      23 + path.length ≤ k.toNat → k.toNat ≤ 45 →
      whirClimbFold nvH 0 d path = nvTag k →
      d = nvTag (k - path.length.toUInt64) ∧
      ∀ p ∈ whirClimbPairs nvH 0 d path, (nvDb (.compress .whirNode p.1 p.2)).isSome := by
  intro path
  induction path with
  | nil =>
    intro d k _ _ hcl
    simp only [whirClimbFold, List.length_nil, show (0 : Nat).toUInt64 = 0 from rfl, sub_zero] at hcl ⊢
    exact ⟨hcl, fun _ hp => by cases hp⟩
  | cons sib rest ih =>
    intro d k hlo hhi hcl
    simp only [whirClimbFold, Nat.zero_mod, ↓reduceIte, Nat.zero_div] at hcl
    obtain ⟨hdNext, hrestPairs⟩ := ih (nvH.compressPair .whirNode d sib) k
      (by simp at hlo; omega) hhi hcl
    have hrestNat : rest.length.toUInt64.toNat = rest.length :=
      nat_toUInt64_toNat_of_lt (by simp at hlo; omega)
    have hge24 : 24 ≤ (k - rest.length.toUInt64).toNat := by
      rw [uint64_toNat_sub_of_le (by rw [hrestNat]; simp at hlo; omega), hrestNat]
      simp at hlo; omega
    have hle45 : (k - rest.length.toUInt64).toNat ≤ 45 := by
      rw [uint64_toNat_sub_of_le (by rw [hrestNat]; simp at hlo; omega), hrestNat]
      omega
    have hdbSome : ∃ y, nvDb (.compress .whirNode d sib) = some y ∧ y 0 = nvTag (k - rest.length.toUInt64) := by
      rw [nvH_eq] at hdNext
      cases hq : nvDb (.compress .whirNode d sib) with
      | none =>
        exfalso
        have hz := whirOracleOfDb_compressPair_none hq
        rw [hz] at hdNext
        exact nvTag_ne_zero (by intro h0; rw [h0] at hge24; simp at hge24) hdNext.symm
      | some y =>
        exact ⟨y, rfl, (whirOracleOfDb_compressPair_some hq).symm.trans hdNext⟩
    obtain ⟨y, hy, hy0⟩ := hdbSome
    obtain ⟨k', hk', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hge, _⟩ := nvDb_y0_spec hy
    have hkEq : k' = k - rest.length.toUInt64 := nvTag_inj (hk'.symm.trans hy0)
    subst hkEq
    have hxEq := hge hge24
    injection hxEq with _ hdEq _
    have hsubEq : k - rest.length.toUInt64 - 1 = k - (sib :: rest).length.toUInt64 := by
      have hlen : (sib :: rest).length = rest.length + 1 := rfl
      rw [hlen] at hlo ⊢
      apply uint64_eq_of_toNat_eq
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrL : rest.length.toUInt64.toNat = rest.length := nat_toUInt64_toNat_of_lt (by omega)
      have hsL : (rest.length + 1).toUInt64.toNat = rest.length + 1 := nat_toUInt64_toNat_of_lt (by omega)
      rw [uint64_toNat_sub_of_le (by show (1 : UInt64).toNat ≤ _; omega),
        uint64_toNat_sub_of_le (by show rest.length.toUInt64.toNat ≤ k.toNat; omega),
        uint64_toNat_sub_of_le (by show (rest.length + 1).toUInt64.toNat ≤ k.toNat; omega),
        h1, hrL, hsL]
      omega
    refine ⟨by rw [hdEq, hsubEq], fun p hp => ?_⟩
    simp only [whirClimbPairs, Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rw [hy]; rfl
    · exact hrestPairs p hp'

/-- All Round-0 Merkle queries for ANY accepted `prunedMmcs` opening under `nvRoot0` at `queries = 0^100`
are recorded in `nvDb`! -/
theorem nv_round0Merkle_recorded
    {openedRows0 : Array (Array (Array ByteArray))} {siblings0 : Array Digest64}
    (hvm : (prunedMmcs (whirMerkleHasherWith nvH .whirLeaf)).verifyMultiBatch nvRoot0
      #[{ width := 1, logHeight := 22 }] (Array.replicate 100 0) openedRows0 ⟨siblings0⟩ = true)
    (hrow : ∀ i (_hi : i < 100), ∃ lf salt,
      openedRows0[i]? = some #[#[lf]] ∧ lf = nvLeaf0Bytes ++ salt ∧ salt.size = 0) :
    round0MerkleKeysInDb nvDb .whirLeaf 22 (Array.replicate 100 0) openedRows0 siblings0 := by
  intro q idx leaf hsz hqi hor
  have hqLt : q < 100 := by
    have := (Array.getElem?_eq_some_iff.mp hqi).1; simpa using this
  have hidx0 : idx = 0 := by
    rw [Array.getElem?_eq_getElem (by simp [hqLt]), Array.getElem_replicate] at hqi
    exact (Option.some.inj hqi).symm
  subst hidx0
  obtain ⟨lf, salt, hor', hlfEq, hs0⟩ := hrow q hqLt
  have hleafEq : leaf = nvLeaf0Bytes := by
    have h1 := Option.some.inj (hor.symm.trans hor')
    have h2 : leaf = lf := by
      have h1' := congrArg (fun a => a[0]!) h1
      exact congrArg (fun a => a[0]!) h1'
    have hsEmp : salt = ByteArray.empty := by
      apply ByteArray.ext; apply Array.ext
      · exact hs0
      · intro i hi _; exfalso; change i < salt.size at hi; omega
    rw [h2, hlfEq, hsEmp]
    apply ByteArray.ext; apply Array.ext <;> simp
  refine ⟨?_, ?_⟩
  · have hbb : BoundedBytes.ofByteArray leaf hsz = nvLeaf0BB := by
      subst hleafEq; rfl
    rw [hbb, nvDb_leaf0]; rfl
  · intro paths path hrest hpath
    rw [← nvH_eq] at hrest ⊢
    obtain ⟨paths', hrest', hver⟩ := prunedMmcs_accepts hvm
    have hpEq : paths = paths' := Option.some.inj (hrest.symm.trans hrest')
    subst hpEq
    simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hver
    have hop := hver.2 q (by simpa using hqLt)
    rw [hqi, hor, hpath] at hop
    obtain ⟨_, hlen, hroot⟩ := Merkle.verifyOpening_eq_true hop
    have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := 22 }] = 22 := rfl
    have hgd : Merkle.groupDigest (whirMerkleHasherWith nvH .whirLeaf)
        [{ width := 1, logHeight := 22 }] [#[leaf]] 22 = nvH.hashBytes .whirLeaf leaf := by
      simp [Merkle.groupDigest, Merkle.groupRows, whirMerkleHasherWith]
    have hlenEq : path.length = 22 := by simpa [hmax] using hlen
    have hclimbAux : ∀ (p : List Digest64) (h idx' : Nat) (dig : Digest64),
        p.length ≤ h → h ≤ 22 →
        Merkle.climb (whirMerkleHasherWith nvH .whirLeaf)
          [{ width := 1, logHeight := 22 }] [#[leaf]] h idx' dig p =
        whirClimbFold nvH idx' dig p := by
      intro p; induction p with
      | nil => intros; rfl
      | cons sib rest ih =>
        intro h idx' dig hpl hle
        have hlt : h - 1 < 22 := by simp at hpl; omega
        have hhf : Merkle.hasHeight [{ width := 1, logHeight := 22 }] (h - 1) = false := by
          simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
        simp only [Merkle.climb, Merkle.inject, hhf, Bool.false_eq_true, ↓reduceIte,
          Merkle.parent, whirMerkleHasherWith, whirClimbFold]
        split_ifs
        · exact ih (h - 1) (idx' / 2) _ (by simp at hpl; omega) (by omega)
        · exact ih (h - 1) (idx' / 2) _ (by simp at hpl; omega) (by omega)
    have hcl : whirClimbFold nvH 0 (nvH.hashBytes .whirLeaf leaf) path = nvRoot0 := by
      have h1 : Merkle.climb (whirMerkleHasherWith nvH .whirLeaf)
          [{ width := 1, logHeight := 22 }] [#[leaf]] 22 0
          (nvH.hashBytes .whirLeaf leaf) path = nvRoot0 := by
        simpa [hmax, hgd] using hroot
      rwa [hclimbAux path 22 0 _ hlenEq.le le_rfl] at h1
    exact (nv_climb_pairs_in_db path (nvH.hashBytes .whirLeaf leaf) 45
      (by rw [hlenEq]; decide) (by decide) hcl).2

private theorem isSome_of_key_eq {D : WhirQromX → Option WhirQromY} {k1 k2 : WhirQromX} {y : WhirQromY}
    (h : D k2 = some y) (hk : k1 = k2) : (D k1).isSome = true := by
  rw [hk, h]; rfl

private theorem round0TranscriptRestKeys_of_eq
    {D : WhirQromX → Option WhirQromY} {H : WhirHashOracle} (hH : H = whirOracleOfDb D)
    {st1 : Digest64} {ood0v0 ood0v1 : GoldilocksExt5} {c0s c2s : Fin 3 → GoldilocksExt5}
    {root1 : Digest64} {ood1v0 ood1v1 : GoldilocksExt5} {nonce : Goldilocks} {nval : UInt64}
    (hnval : nonce.val = nval)
    {dO00 dO01 st2 dS0 st3 dS1 st4 dS2 st5 st6 dO10 dO11 st7 dPow : Digest64}
    (hdO00R : dO00 = H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood0v0))
    (hdO01R : dO01 = H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood0v1))
    (hst2R : st2 = H.hashBytes .whirAbsorb (absorbMsg 2 st1 (digest64PairBytes dO00 dO01)))
    (hdS0R : dS0 = H.hashBytes .whirSumcheck (encodeSumcheckRound (c0s 0) (c2s 0)))
    (hst3R : st3 = H.hashBytes .whirAbsorb (absorbMsg 3 st2 (digest64Bytes dS0)))
    (hdS1R : dS1 = H.hashBytes .whirSumcheck (encodeSumcheckRound (c0s 1) (c2s 1)))
    (hst4R : st4 = H.hashBytes .whirAbsorb (absorbMsg 4 st3 (digest64Bytes dS1)))
    (hdS2R : dS2 = H.hashBytes .whirSumcheck (encodeSumcheckRound (c0s 2) (c2s 2)))
    (hst5R : st5 = H.hashBytes .whirAbsorb (absorbMsg 5 st4 (digest64Bytes dS2)))
    (hst6R : st6 = H.hashBytes .whirAbsorb (absorbMsg 6 st5 (digest64Bytes root1)))
    (hdO10R : dO10 = H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood1v0))
    (hdO11R : dO11 = H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty ood1v1))
    (hst7R : st7 = H.hashBytes .whirAbsorb (absorbMsg 7 st6 (digest64PairBytes dO10 dO11)))
    (hdPowR : dPow = H.hashBytes .whirPow (powMsg nval st7))
    (hO00S : (D (ext5HashKey .whirOod ood0v0)).isSome)
    (hO01S : (D (ext5HashKey .whirOod ood0v1)).isSome)
    (hA2S : (D (absorb2Key 2 st1 dO00 dO01)).isSome)
    (hS0S : (D (scHashKey (c0s 0) (c2s 0))).isSome)
    (hA3S : (D (absorb1Key 3 st2 dS0)).isSome)
    (hS1S : (D (scHashKey (c0s 1) (c2s 1))).isSome)
    (hA4S : (D (absorb1Key 4 st3 dS1)).isSome)
    (hS2S : (D (scHashKey (c0s 2) (c2s 2))).isSome)
    (hA5S : (D (absorb1Key 5 st4 dS2)).isSome)
    (hA6S : (D (absorb1Key 6 st5 root1)).isSome)
    (hO10S : (D (ext5HashKey .whirOod ood1v0)).isSome)
    (hO11S : (D (ext5HashKey .whirOod ood1v1)).isSome)
    (hA7S : (D (absorb2Key 7 st6 dO10 dO11)).isSome)
    (hPowS : (D (powKey nval st7)).isSome)
    (hA8S : (D (absorb1Key 8 st7 dPow)).isSome) :
    round0TranscriptRestKeysInDb D st1 ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce := by
  subst hH
  have h : ∀ (w : Round0RestDigests),
      w.dO00 = dO00 → w.dO01 = dO01 → w.st2 = st2 → w.dS0 = dS0 → w.st3 = st3 →
      w.dS1 = dS1 → w.st4 = st4 → w.dS2 = dS2 → w.st5 = st5 → w.st6 = st6 →
      w.dO10 = dO10 → w.dO11 = dO11 → w.st7 = st7 → w.dPow = dPow →
      Round0TranscriptRestKeys D st1 ood0v0 ood0v1 c0s c2s root1 ood1v0 ood1v1 nonce w := by
    intro w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    exact
      { hdO00R := by rw [h1]; exact hdO00R
        hdO01R := by rw [h2]; exact hdO01R
        hst2R := by rw [h1, h2, h3]; exact hst2R
        hdS0R := by rw [h4]; exact hdS0R
        hst3R := by rw [h3, h4, h5]; exact hst3R
        hdS1R := by rw [h6]; exact hdS1R
        hst4R := by rw [h5, h6, h7]; exact hst4R
        hdS2R := by rw [h8]; exact hdS2R
        hst5R := by rw [h7, h8, h9]; exact hst5R
        hst6R := by rw [h9, h10]; exact hst6R
        hdO10R := by rw [h11]; exact hdO10R
        hdO11R := by rw [h12]; exact hdO11R
        hst7R := by rw [h10, h11, h12, h13]; exact hst7R
        hdPowR := by rw [h13, h14, hnval]; exact hdPowR
        hO00S := hO00S
        hO01S := hO01S
        hA2S := by rw [h1, h2]; exact hA2S
        hS0S := hS0S
        hA3S := by rw [h3, h4]; exact hA3S
        hS1S := hS1S
        hA4S := by rw [h5, h6]; exact hA4S
        hS2S := hS2S
        hA5S := by rw [h7, h8]; exact hA5S
        hA6S := by rw [h9]; exact hA6S
        hO10S := hO10S
        hO11S := hO11S
        hA7S := by rw [h10, h11, h12]; exact hA7S
        hPowS := by rw [h13, hnval]; exact hPowS
        hA8S := by rw [h13, h14]; exact hA8S }
  exact ⟨⟨dO00, dO01, st2, dS0, st3, dS1, st4, dS2, st5, st6, dO10, dO11, st7, dPow⟩,
    h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

private theorem nv_round0TranscriptKeysInDb
    {c0s c2s : Fin 3 → GoldilocksExt5}
    (hc0c2 : ∀ j : Fin 3, c0s j = GoldilocksExt5.zero ∧ c2s j = GoldilocksExt5.zero) :
    round0TranscriptKeysInDb nvDb nvCh0.state nvRoot0 none
      GoldilocksExt5.zero GoldilocksExt5.zero c0s c2s V7Challenger.zeroDigest
      GoldilocksExt5.zero GoldilocksExt5.zero Goldilocks.zero := by
  unfold round0TranscriptKeysInDb; dsimp only
  rw [← nvH_eq, show nvCh0.state = nvTag 2 from rfl]
  refine ⟨isSome_of_key_eq nvDb_abs1 rfl, ?_⟩
  rw [nvH_hash_abs1]
  exact round0TranscriptRestKeys_of_eq nvH_eq (nval := 0) rfl
    nvH_hash_ood0.symm nvH_hash_ood0.symm nvH_hash_abs2.symm
    (by rw [(hc0c2 0).1, (hc0c2 0).2]; exact nvH_hash_sc0.symm)
    nvH_hash_abs3.symm
    (by rw [(hc0c2 1).1, (hc0c2 1).2]; exact nvH_hash_sc0.symm)
    nvH_hash_abs4.symm
    (by rw [(hc0c2 2).1, (hc0c2 2).2]; exact nvH_hash_sc0.symm)
    nvH_hash_abs5.symm nvH_hash_abs6.symm nvH_hash_ood0.symm nvH_hash_ood0.symm
    nvH_hash_abs7.symm nvH_hash_pow0.symm
    (isSome_of_key_eq nvDb_ood0 rfl) (isSome_of_key_eq nvDb_ood0 rfl)
    (isSome_of_key_eq nvDb_abs2 rfl)
    (by rw [(hc0c2 0).1, (hc0c2 0).2]; exact isSome_of_key_eq nvDb_sc0 rfl)
    (isSome_of_key_eq nvDb_abs3 rfl)
    (by rw [(hc0c2 1).1, (hc0c2 1).2]; exact isSome_of_key_eq nvDb_sc0 rfl)
    (isSome_of_key_eq nvDb_abs4 rfl)
    (by rw [(hc0c2 2).1, (hc0c2 2).2]; exact isSome_of_key_eq nvDb_sc0 rfl)
    (isSome_of_key_eq nvDb_abs5 rfl) (isSome_of_key_eq nvDb_abs6 rfl)
    (isSome_of_key_eq nvDb_ood0 rfl) (isSome_of_key_eq nvDb_ood0 rfl)
    (isSome_of_key_eq nvDb_abs7 rfl) (isSome_of_key_eq nvDb_pow0 rfl)
    (isSome_of_key_eq nvDb_abs8 rfl)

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

private theorem nv_dbExtractRound1Word_zero (x : Fp5Model) :
    dbExtractRound1Word nvDb nvP V7Challenger.zeroDigest x = 0 := by
  classical
  unfold dbExtractRound1Word; dsimp only
  split_ifs with hx
  · have hlf : dbExtractMerkleLeaf nvDb nvP.mode.leafDomain V7Challenger.zeroDigest
        (nvP.roundLeaves 1) hx.choose.1.val = none := by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none nvDb_zeroDigest_preimage
        (nvP.roundLeaves 1) _ (by decide), Option.bind_none]
    rw [hlf]
  · rfl

private theorem round1EntryClaim_of_zero {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {p : WhirParams} {rc1 : WhirMCA.WhirRoundCert}
    {combRand ood0Pt0 ood0Pt1 α0 α1 α2 : GoldilocksExt5}
    {root1 : Digest64} {ood1Pt0 ood1Pt1 : GoldilocksExt5}
    {foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)}
    {shiftRand0 claimAfter0 : GoldilocksExt5}
    (hp : ctx.pAct = p) (hrc : ctx.rc1 = rc1)
    (hw0 : ∀ x, dbExtractRound1Word D p root1 x = 0)
    (hdom : p.roundDomain 1 = p.roundLeaves 1 + 3)
    (h32 : p.roundDomain 1 ≤ 32)
    (hthr : rc1.cert.thrLo ≤ 2 ^ (p.roundDomain 1))
    (hcl : GoldilocksExt5.toModel claimAfter0 = 0) :
    round1EntryClaim ctx D combRand ood0Pt0 ood0Pt1 α0 α1 α2 root1 ood1Pt0 ood1Pt1
      foldedQueries shiftRand0 claimAfter0 := by
  unfold round1EntryClaim
  rw [hp, hrc]
  refine ⟨0, ?_, ?_⟩
  · rw [dbRound1JohnsonList, mem_singleJohnsonList]
    refine ⟨by simp, ?_⟩
    rw [Finset.filter_true_of_mem (fun x _ => by rw [hw0 x, Polynomial.eval_zero]),
      cosetDom0_card hdom h32]
    exact hthr
  · have hcs : ∀ {m : Nat} (w : (Fin m → Bool) → Fp5Model),
        whirClaimSum w (polyTable m (0 : Fp5Model[X])) = 0 := fun w => by
      unfold whirClaimSum polyTable; simp
    rw [hcl, hcs]
    simp only [Polynomial.eval_zero, mul_zero, Finset.sum_const_zero, add_zero]

private theorem nv_round1EntryClaim_of_zero
    {combRand ood0Pt0 ood0Pt1 α0 α1 α2 ood1Pt0 ood1Pt1 shiftRand0 claimAfter0 : GoldilocksExt5}
    {foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hcl : GoldilocksExt5.toModel claimAfter0 = 0) :
    round1EntryClaim
      { p := nvP, rc0 := v7JRound0, rc1 := v7JRound1,
        evalPointArr := nvEvalPoint, targetsArr := nvTargets }
      nvDb combRand ood0Pt0 ood0Pt1 α0 α1 α2 V7Challenger.zeroDigest
      ood1Pt0 ood1Pt1 foldedQueries shiftRand0 claimAfter0 :=
  round1EntryClaim_of_zero (p := nvP) (rc1 := v7JRound1) rfl rfl
    nv_dbExtractRound1Word_zero (by decide) (by decide)
    (by rw [show nvP.roundDomain 1 = v7JRound1.cert.κ + v7JRound1.cert.R from rfl]; exact v7JRound1_ok.1.thrLo_le_n)
    hcl

/-- **`nvDb` satisfies `WhirCommittedRunTransparent (v7JTransCtx nvEvalPoint nvTargets) nvDb nvProof`!** -/
theorem nv_committedRun :
    WhirCommittedRunTransparent (v7JTransCtx nvEvalPoint nvTargets) nvDb nvProof := by
  refine ⟨by rw [← nvH_eq]; exact nv_verify_accepts, ?_⟩
  dsimp only [v7JTransCtx]
  rw [← nvH_eq]
  intro cur1 cur2 ch2 ch3 ch4 claim0 r0 bg baseOods combRand
    c1 c2 c3 c4 c5 t1 t3 t4 t5 t6 claim1 claimAfter0 roundAlphas root1 oods1
    queries0 payloads0 foldedQueries0 shiftRand0 c0s c2s nonce tPow dPow openedRows0 siblings0
    hr0 hbg hoods0 hcomb hsc hscW hr1 hoods1 hnonce hpowDig ht4 hqs hopen hvm hrow hshift hclA
  -- Collapse every deterministic Round-0 value to our concrete witness
  obtain ⟨ch4', t1', t3', t4', t5', t6', hcomb', _, _, _, hsc0', _, _, _,
    hoods1', _, _, _, _, _, hpow0', hqs0', hsh0', _, _, _⟩ := nv_round0_transcript_steps
  have hch0 : initWhirChallengerMultiWith nvH nvP nvEvalPoint nvTargets = nvCh0 :=
    initWhirChallengerMultiWith_nv
  rw [nvProof_size] at hr0
  rcases Prod.mk.inj (Option.some.inj (hr0.symm.trans nvProof_readRoot0)) with ⟨rfl, rfl⟩
  rw [hch0] at hbg
  rcases Prod.mk.inj (Option.some.inj (hbg.symm.trans nv_sample_batchGamma)) with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Option.some.inj (hoods0.symm.trans nv_readOod0)) with ⟨rfl, h1⟩
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Option.some.inj (hcomb.symm.trans hcomb')) with ⟨rfl, rfl⟩
  obtain ⟨curs, chs, sigmas, hcurs0, _, _, hscSteps⟩ := hscW
  have hc0c2 : ∀ j : Fin 3, c0s j = GoldilocksExt5.zero ∧ c2s j = GoldilocksExt5.zero := by
    have hcurStep : ∀ j : Fin 3,
        curs j.castSucc = ⟨nvProof, 148 + 80 * j.val, 19940⟩ →
        c0s j = GoldilocksExt5.zero ∧ c2s j = GoldilocksExt5.zero ∧
        curs j.succ = ⟨nvProof, 148 + 80 * (j.val + 1), 19940⟩ := fun j hj => by
      obtain ⟨cMid, h1, h2, _⟩ := hscSteps j
      rw [hj] at h1
      have hr1' := nvProof_readFrontExt5 (f := 148 + 80 * j.val) (b := 19940) (by omega) (by omega) (by omega) (by omega)
      rcases Prod.mk.inj (Option.some.inj (h1.symm.trans hr1')) with ⟨rfl, hc0⟩
      have hr2' := nvProof_readFrontExt5 (f := 148 + 80 * j.val + 40) (b := 19940) (by omega) (by omega) (by omega) (by omega)
      rcases Prod.mk.inj (Option.some.inj (h2.symm.trans hr2')) with ⟨hcs, hc2⟩
      exact ⟨hc0, hc2, by rw [hcs]; exact congrArg (fun x => TwoCursor.mk nvProof x 19940) (by omega)⟩
    have hs0 := hcurStep 0 hcurs0
    have hs1 := hcurStep 1 hs0.2.2
    have hs2 := hcurStep 2 hs1.2.2
    intro j; fin_cases j
    · exact ⟨hs0.1, hs0.2.1⟩
    · exact ⟨hs1.1, hs1.2.1⟩
    · exact ⟨hs2.1, hs2.2.1⟩
  -- Extract `c1, t1, roundAlphas` from `runSumcheckRoundsWith_extract hsc`
  obtain ⟨halSz, curs', chs', sigmas', c0s', c2s', hcur0', hcurL', hch0', hchL', _, hsigL', hstep'⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hc1Eq : c1 = ⟨nvProof, 388, 19940⟩ := by
    have hcurS : ∀ j : Fin 3, curs' j.castSucc = ⟨nvProof, 148 + 80 * j.val, 19940⟩ →
        curs' j.succ = ⟨nvProof, 148 + 80 * (j.val + 1), 19940⟩ := fun j hj => by
      obtain ⟨cMid, h1, h2, _, _⟩ := hstep' j
      rw [hj] at h1
      rcases Prod.mk.inj (Option.some.inj (h1.symm.trans
        (nvProof_readFrontExt5 (by omega) (by omega) (by omega) (by omega)))) with ⟨rfl, _⟩
      rcases Prod.mk.inj (Option.some.inj (h2.symm.trans
        (nvProof_readFrontExt5 (by omega) (by omega) (by omega) (by omega)))) with ⟨hcs, _⟩
      rw [hcs]; exact congrArg (fun x => TwoCursor.mk nvProof x 19940) (by omega)
    have h3 := hcurS 2 (hcurS 1 (hcurS 0 hcur0'))
    rw [← hcurL']; exact h3
  subst hc1Eq
  rcases Prod.mk.inj (Option.some.inj (hr1.symm.trans
    (nvProof_readFrontDigest64 (by omega) (by omega) (by omega) (by omega)))) with ⟨rfl, rfl⟩
  -- `c0s', c2s'` are all zero, so `t1 = t1'` and `roundAlphas = #[0, 0, 0]`!
  have ht1Eq : t1 = t1' := by
    obtain ⟨_, curs0, chs0, _, c0s0, c2s0, hcur00, _, hch00, hchL0, _, _, hstep0⟩ :=
      runSumcheckRoundsWith_extract hsc0'
    have hall : ∀ j : Fin 4, curs' j = curs0 j ∧ chs' j = chs0 j := by
      intro j; induction j using Fin.induction with
      | zero => exact ⟨hcur0'.trans hcur00.symm, hch0'.trans hch00.symm⟩
      | succ j ih =>
        obtain ⟨cm1, a1, b1, c1', _⟩ := hstep' j
        obtain ⟨cm0, a0, b0, c0', _⟩ := hstep0 j
        rw [ih.1] at a1; rcases Prod.mk.inj (Option.some.inj (a1.symm.trans a0)) with ⟨rfl, hc0Eq⟩
        rcases Prod.mk.inj (Option.some.inj (b1.symm.trans b0)) with ⟨hcEq, hc2Eq⟩
        rw [ih.2, hc0Eq, hc2Eq] at c1'
        rcases Prod.mk.inj (Option.some.inj (c1'.symm.trans c0')) with ⟨htEq, _⟩
        exact ⟨hcEq, htEq⟩
    exact hchL'.symm.trans ((hall (Fin.last 3)).2.trans hchL0)
  subst ht1Eq
  rcases Prod.mk.inj (Option.some.inj (hoods1.symm.trans hoods1')) with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Option.some.inj (hnonce.symm.trans
    (nvProof_readFrontBase (by omega) (by omega) (by omega) (by omega)))) with ⟨rfl, rfl⟩
  obtain ⟨nonce', tPow', dPow', hnr', hpd', _, ht4'⟩ :=
    checkRoundPowWith_extract (by decide : (28 : Nat) ≠ 0) hpow0'
  rcases Prod.mk.inj (Option.some.inj (hnr'.symm.trans
    (nvProof_readFrontBase (by omega) (by omega) (by omega) (by omega)))) with ⟨_, rfl⟩
  rcases Prod.mk.inj (hpowDig.symm.trans hpd') with ⟨rfl, rfl⟩
  have ht4Eq : t4 = t4' := ht4.trans ht4'.symm
  subst ht4Eq
  rcases Prod.mk.inj (Option.some.inj (hqs.symm.trans hqs0')) with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Option.some.inj (hshift.symm.trans hsh0')) with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Option.some.inj (hopen.symm.trans nv_open0)) with ⟨_, rfl⟩
  -- Check `claim1 = 0` directly from step 2 (`c0s' 2 = 0` and `roundAlphas[2]! = 0`)!
  have halEq : roundAlphas = Array.replicate 3 GoldilocksExt5.zero := by
    obtain ⟨halSz0, curs0, chs0, _, c0s0, c2s0, hcur00, _, hch00, _, _, _, hstep0⟩ :=
      runSumcheckRoundsWith_extract hsc0'
    have hall : ∀ j : Fin 4, curs' j = curs0 j ∧ chs' j = chs0 j := by
      intro j; induction j using Fin.induction with
      | zero => exact ⟨hcur0'.trans hcur00.symm, hch0'.trans hch00.symm⟩
      | succ j ih =>
        obtain ⟨cm1, a1, b1, c1', _⟩ := hstep' j
        obtain ⟨cm0, a0, b0, c0', _⟩ := hstep0 j
        rw [ih.1] at a1; rcases Prod.mk.inj (Option.some.inj (a1.symm.trans a0)) with ⟨rfl, hc0Eq⟩
        rcases Prod.mk.inj (Option.some.inj (b1.symm.trans b0)) with ⟨hcEq, hc2Eq⟩
        rw [ih.2, hc0Eq, hc2Eq] at c1'
        rcases Prod.mk.inj (Option.some.inj (c1'.symm.trans c0')) with ⟨htEq, _⟩
        exact ⟨hcEq, htEq⟩
    apply Array.ext
    · simp [halSz]
    · intro k hk1 hk2
      have hk3 : k < 3 := by simpa using hk2
      let j : Fin 3 := ⟨k, hk3⟩
      obtain ⟨cm1, a1, b1, c1', _⟩ := hstep' j
      obtain ⟨cm0, a0, b0, c0', _⟩ := hstep0 j
      rw [(hall j.castSucc).1] at a1
      rcases Prod.mk.inj (Option.some.inj (a1.symm.trans a0)) with ⟨rfl, hc0Eq⟩
      rcases Prod.mk.inj (Option.some.inj (b1.symm.trans b0)) with ⟨_, hc2Eq⟩
      rw [(hall j.castSucc).2, hc0Eq, hc2Eq] at c1'
      rcases Prod.mk.inj (Option.some.inj (c1'.symm.trans c0')) with ⟨_, haEq⟩
      simpa [j] using haEq
  have hcl1Zero : GoldilocksExt5.toModel claim1 = 0 := by
    obtain ⟨cm2, a2, _, _, hev2⟩ := hstep' 2
    have hcur2 : curs' (2 : Fin 3).castSucc = ⟨nvProof, 308, 19940⟩ := by
      have hcurS : ∀ j : Fin 3, curs' j.castSucc = ⟨nvProof, 148 + 80 * j.val, 19940⟩ →
          curs' j.succ = ⟨nvProof, 148 + 80 * (j.val + 1), 19940⟩ := fun j hj => by
        obtain ⟨cMid, h1, h2, _, _⟩ := hstep' j
        rw [hj] at h1
        rcases Prod.mk.inj (Option.some.inj (h1.symm.trans
          (nvProof_readFrontExt5 (by omega) (by omega) (by omega) (by omega)))) with ⟨rfl, _⟩
        rcases Prod.mk.inj (Option.some.inj (h2.symm.trans
          (nvProof_readFrontExt5 (by omega) (by omega) (by omega) (by omega)))) with ⟨hcs, _⟩
        rw [hcs]; congr 1
      exact hcurS 1 (hcurS 0 hcur0')
    rw [hcur2] at a2
    rcases Prod.mk.inj (Option.some.inj (a2.symm.trans
      (nvProof_readFrontExt5 (by omega) (by omega) (by omega) (by omega)))) with ⟨_, hc0_2⟩
    have ha2 : roundAlphas[(2 : Fin 3).val]'(by omega) = GoldilocksExt5.zero := by
      simp [halEq]
    rw [← hsigL']
    change GoldilocksExt5.toModel (sigmas' (2 : Fin 3).succ) = 0
    rw [hev2, hc0_2, ha2]
    unfold sumcheckEvalDeg2
    rw [nv_zero_mul, nv_zero_add]
    exact GoldilocksExt5.toModel_zero
  have hclAZero : GoldilocksExt5.toModel claimAfter0 = 0 := by
    have hz0 : GoldilocksExt5.zero.toModel = 0 := GoldilocksExt5.toModel_zero
    rw [hclA, hcl1Zero, zero_add]
    have hs1 : ∑ i : Fin 2, (GoldilocksExt5.toModel GoldilocksExt5.zero) ^ (1 + i.val) *
        GoldilocksExt5.toModel (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i.val].2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hz0, zero_pow (by omega), zero_mul]
    have hs2 : ∑ j : Fin foldedQueries0.size,
        (GoldilocksExt5.toModel GoldilocksExt5.zero) ^ (1 + 2 + j.val) *
          GoldilocksExt5.toModel foldedQueries0[j.val].2 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hz0, zero_pow (by omega), zero_mul]
    simpa [hs1, hs2]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `round0TranscriptKeysInDb`
    rw [hch0,
      show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)])[0]!.2 = GoldilocksExt5.zero from rfl,
      show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)])[1]!.2 = GoldilocksExt5.zero from rfl]
    exact nv_round0TranscriptKeysInDb hc0c2
  · -- (2) `round0MerkleKeysInDb`
    exact nv_round0Merkle_recorded hvm (fun i hi => by
      obtain ⟨lf, salt, a, b, _, d⟩ := hrow i (by simpa using hi)
      rw [getElem!_pos _ i (by simp [hi]), Array.getElem_replicate] at b
      exact ⟨lf, salt, a, b, d⟩)
  · -- (3) `round1EntryClaim` with `P₁ = 0`!
    exact nv_round1EntryClaim_of_zero hclAZero

/-! ## 7. Non-Opening Proof & Headline `whirForgeTransparent_nonvacuous` -/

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

/-- **Constructive Non-Vacuity Theorem (`whirForgeTransparent_nonvacuous` — `P0-1.B`):**
Exhibits concrete `(evalPointArr, targetsArr, proof, D)` at locked `v7JParams .transparent`
satisfying BOTH `¬ DbHasCollision whirObs D` AND `WhirForgeTransparent` (executable
`verifyTransparentMultiWith (whirOracleOfDb D) = true` + all Round-0 `.hash`/`.compress` keys
recorded in `D` + Round-1 entry claim + `¬ ExistsValidWhirOpeningTransparent`)! -/
theorem whirForgeTransparent_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) :=
  ⟨nvEvalPoint, nvTargets, nvProof, nvDb, nvDb_noCollision, fun _ =>
    ⟨nvRoot0, by unfold proofRoot0; rw [nvProof_size, nvProof_readRoot0]; rfl,
      nv_committedRun, nv_noValidOpening⟩⟩

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparent_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparent_nonvacuous

end Cryptix.CertiWHIR.Qrom
