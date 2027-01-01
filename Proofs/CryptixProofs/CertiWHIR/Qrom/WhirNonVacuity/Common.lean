import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# Shared WHIR Non-Vacuity Foundations & `emptyDB` Primitives

Shared constants, array/list/`ByteArray` lemmas, `ZeroSqueezeChWith` challenger invariants,
generic leaf-decoding / pruned-MMCS / sumcheck / coset-folding / DB-extraction helpers, and
the `emptyDB` / `emptyH` zero-oracle foundation shared across the parallel non-vacuity
witness modules:
* `WhirNonVacuity.Transparent` — 35-entry `nvDb` transparent witness (`whirForgeTransparent_nonvacuous`).
* `WhirNonVacuity.Round1ToTerm` — Round `1..3` / terminal `emptyDB` witness
  (`whirForgeTransparent_round1_to_term_nonvacuous`).
* `WhirNonVacuity.GenericEmptyDb` — generic `emptyDB` engine & ZK / CDHZ25 / Option D2 witnesses.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Shared Locked Parameters, Array/List/`ByteArray` Helpers, and `nvFinVal` -/

abbrev nvP : WhirParams := Cryptix.CertiWHIR.v7JParams .transparent

def nvEvalPoint : Array GoldilocksExt5 := Array.replicate 20 GoldilocksExt5.zero

theorem uint64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toNat_inj.mp h

theorem uint64_toNat_sub_of_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem nat_toUInt64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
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

theorem byteArray_get!_eq_data {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    bs.get! i = bs.data[i]'hi := by
  cases bs with | mk data => exact getElem!_pos data i hi

theorem array_append_replicate_push {α : Type} (acc : Array α) (k : Nat) (x : α) :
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

theorem array_replicate_push {α : Type} (k : Nat) (x : α) :
    (Array.replicate k x).push x = Array.replicate (k + 1) x := by
  simpa using array_append_replicate_push #[] k x

theorem list_forIn_option_fin {α β : Type} {f : α → β → Option (ForInStep β)}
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

theorem list_range_forIn_option_fin {β : Type} {f : Nat → β → Option (ForInStep β)}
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

theorem list_forIn_option_append_of_yield {α β : Type}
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

theorem checkPowDigest_zero : checkPowDigest 28 V7Challenger.zeroDigest = true := by
  decide

def nvZeroBytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

theorem nvZeroBytes_size (n : Nat) : (nvZeroBytes n).size = n := by
  simp [nvZeroBytes, ByteArray.size]

def nvLeaf0Bytes : ByteArray := nvZeroBytes 1280

theorem nvLeaf0Bytes_size_le : nvLeaf0Bytes.size ≤ whirMaxHashBytes := by
  rw [nvLeaf0Bytes, nvZeroBytes_size]; decide

theorem foldl_pushBytes_size (arr : Array GoldilocksExt5) (init : ByteArray) :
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

theorem nvFinVal_eq :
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

/-! ## 2. Generic `whirOracleOfDb` & `ByteArray.extract` Helpers -/

theorem whirOracleOfDb_hashBytes_none {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hsz : bs.size ≤ whirMaxHashBytes)
    (hnone : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = none) :
    (whirOracleOfDb D).hashBytes dom bs = V7Challenger.zeroDigest := by
  have hbeq : (dom == .whirSqueeze) = false := beq_false_of_ne hdom
  unfold whirOracleOfDb whirOracleOfPreds
  dsimp only
  rw [hbeq, ite_eq_right Bool.false_ne_true, dite_eq_left hsz, hnone]
  rfl

theorem whirOracleOfDb_compressPair_none {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} (hnone : D (.compress dom l r) = none) :
    (whirOracleOfDb D).compressPair dom l r = V7Challenger.zeroDigest := by
  unfold whirOracleOfDb whirOracleOfPreds; dsimp only; rw [hnone]; rfl

private theorem byteArray_extract_data_getElem {bs : ByteArray} {lo hi i : Nat}
    (h : i < (bs.extract lo hi).data.size) (h2 : lo + i < bs.data.size) :
    (bs.extract lo hi).data[i]'h = bs.data[lo + i]'h2 :=
  ByteArray.getElem_extract (b := bs) (start := lo) (stop := hi) (i := i) h

theorem byteArray_extract_eq_of_getElem {bs rhs : ByteArray} {lo hi : Nat}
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

/-! ## 3. Generic `ZeroSqueezeChWith` & `V7Challenger` Helpers -/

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

theorem zeroSqueezeChWith_mk {H : WhirHashOracle} {r : UInt64} {st : Digest64}
    (hsqz : ∀ ctr : UInt64, H.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      V7Challenger.zeroDigest) :
    ZeroSqueezeChWith H
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := st, round := r, pending := ByteArray.empty, squeezeCtr := 0,
        outWords := #[], outPos := 8 } :=
  ⟨rfl, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), hsqz⟩

theorem zeroSqueezeChWith_of_flush {H : WhirHashOracle} {c : V7Challenger}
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

theorem chFlushWith_of_hash_update {H : WhirHashOracle} {c : V7Challenger}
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

theorem chFlushWith_of_hash {H : WhirHashOracle} {c : V7Challenger}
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

theorem initWhirChallengerMultiWith_of_hash {H : WhirHashOracle} {p : WhirParams}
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

theorem checkRoundPowWith_of_step {H : WhirHashOracle} {cur cur1 : TwoCursor}
    {ch cFl : V7Challenger} {nonce : Goldilocks} {d : Digest64} {qpow : Nat}
    (hq : (qpow == 0) = false)
    (hrb : cur.readFrontBase = some (cur1, nonce))
    (hpd : powDigestWith H ch nonce = (cFl, d))
    (hchk : checkPowDigest qpow d = true) :
    checkRoundPowWith H cur ch qpow = some (cur1, cFl.observeDigest64 d) := by
  unfold checkRoundPowWith
  simp only [hq, Bool.false_eq_true, ↓reduceIte, hrb, Option.bind_eq_bind, Option.bind_some,
    hpd, hchk, Bool.not_true]

theorem powDigestWith_of_hash {H : WhirHashOracle} {c cFl : V7Challenger}
    {nonce : Goldilocks} {nval : UInt64} {st d : Digest64}
    (hhash : H.hashBytes .whirPow (powMsg nval st) = d)
    (hfl : chFlushWith H c = cFl) (hval : nonce.val = nval) (hst : cFl.state = st) :
    powDigestWith H c nonce = (cFl, d) := by
  unfold powDigestWith; rw [hfl]; dsimp only
  change (cFl, H.hashBytes .whirPow (powMsg nonce.val cFl.state)) = _
  rw [hval, hst, hhash]

theorem chSampleU64With_of_lt {H : WhirHashOracle} {c : V7Challenger} {w : UInt64}
    (hp : c.pending = ByteArray.empty) (hlt : c.outPos < c.outWords.size)
    (hw : c.outWords[c.outPos]'hlt = w) :
    chSampleU64With H c = ({ c with outPos := c.outPos + 1 }, w) := by
  unfold chSampleU64With
  rw [chFlushWith_of_pending_empty hp, dite_eq_left hlt, hw]

theorem chSampleU64With_of_ge {H : WhirHashOracle} {c c1 : V7Challenger}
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

theorem chSampleBaseAuxWith_sampleFuel_of_some {H : WhirHashOracle} {c c' : V7Challenger}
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

theorem sampleChallengeExt5With_of_five {H : WhirHashOracle}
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

theorem byteArray_empty_append_nv (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext; apply Array.ext <;> simp

theorem chSqueezeBlockWith_of_hash {H : WhirHashOracle} {c : V7Challenger}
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

/-! ## 4. Generic Leaf-Decoding, Pruned-MMCS, Sumcheck, Folding & DB-Extraction Helpers -/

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

theorem nv_zero_add : GoldilocksExt5.zero.add GoldilocksExt5.zero = GoldilocksExt5.zero := by decide

theorem nv_zero_mul (x : GoldilocksExt5) : GoldilocksExt5.zero.mul x = GoldilocksExt5.zero := by
  apply goldilocksExt5_toModel_injective
  change GoldilocksExt5.toModel (0 * x) = GoldilocksExt5.toModel 0
  rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_zero, zero_mul]

theorem nv_mul_zero (x : GoldilocksExt5) : x.mul GoldilocksExt5.zero = GoldilocksExt5.zero := by
  apply goldilocksExt5_toModel_injective
  change GoldilocksExt5.toModel (x * 0) = GoldilocksExt5.toModel 0
  rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_zero, mul_zero]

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

theorem goldilocksExt5_ofBytesAt?_of_slice (bs : ByteArray) (off : Nat) (v : GoldilocksExt5)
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

theorem byteArray_get!_append (a b : ByteArray) (i : Nat) (hi : i < a.size + b.size) :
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

theorem nv_sumcheck_step_zero :
    sumcheckRecoverC1 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.zero ∧
    sumcheckCheckDeg2 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero = true ∧
    sumcheckEvalDeg2 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero =
      GoldilocksExt5.zero := by
  decide

theorem runSumcheckRoundsWith_of_zero_steps {H : WhirHashOracle} (n : Nat)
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

theorem runSumcheckRoundsWith_3_of_steps {H : WhirHashOracle}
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

theorem nv_hfq_r0 : ∀ (n : Nat) (acc : Array (GoldilocksExt5 × GoldilocksExt5)),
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

theorem nv_hfq_ext5 : ∀ (leaf : ByteArray) (v : GoldilocksExt5)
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

theorem dbExtractMerkleNode_zero (D : WhirQromX → Option WhirQromY) (root : Digest64)
    (i : Nat) : dbExtractMerkleNode D root 0 i = some root := rfl

theorem dbExtractMerkleNode_succ (D : WhirQromX → Option WhirQromY) (root : Digest64)
    (d i : Nat) :
    dbExtractMerkleNode D root (d + 1) i =
      (dbExtractMerkleNode D root d (i / 2)).bind (fun par => dbMerkleChild D par i) := rfl

theorem dbExtractMerkleNode_none_of_preimage_none {D : WhirQromX → Option WhirQromY}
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

theorem nv_decodeRound0LeafBytes_zero :
    decodeRound0LeafBytes nvLeaf0Bytes 20 0 =
      some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)) := by
  unfold decodeRound0LeafBytes
  have hsz : nvLeaf0Bytes.size = 1280 := nvZeroBytes_size 1280
  have hextr : nvLeaf0Bytes.extract 0 1280 = nvLeaf0Bytes := by
    rw [← hsz]; exact byteArray_extract_all nvLeaf0Bytes
  simp only [hsz, beq_self_eq_true, ↓reduceIte, hextr]
  exact nv_decodeBaseColsLeaf_zero 20 8

theorem dbExtractBaseCol_eq_zero_of_leaves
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

/-! ## 5. Shared `emptyDB` / `emptyH` Zero-Oracle Foundation -/

noncomputable def emptyH : WhirHashOracle := whirOracleOfDb emptyDB

theorem emptyH_eq : emptyH = whirOracleOfDb emptyDB := rfl

theorem emptyDB_noCollision : ¬ DbHasCollision whirObs emptyDB := by
  rintro ⟨_, _, _, _, _, _, h1, _⟩; cases h1

theorem emptyDB_preimage_none (d : Digest64) : dbPreimage emptyDB d = none := by
  cases hp : dbPreimage emptyDB d with
  | none => rfl
  | some x => obtain ⟨y, hy, _⟩ := dbPreimage_eq_some_iff hp; cases hy

theorem emptyDB_powParent_none (r : UInt64) (st : Digest64) :
    powParentOfDb emptyDB r st = none := by
  classical
  unfold powParentOfDb; rw [dite_eq_right]; rintro ⟨_, h, _⟩; cases h

theorem emptyDB_absorbParent_none (r : UInt64) (st : Digest64) :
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

theorem chFlushWith_emptyH {c : V7Challenger}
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

theorem readFrontExt5_zero_of_get! {bs : ByteArray} {f b : Nat}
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

theorem nvR1_combineBaseColsLeaf_zero :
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

theorem nvR1_scCh_step (ch : V7Challenger) (hz : ZeroSqueezeChWith emptyH ch)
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

theorem nvR1_glued_const (claim : GoldilocksExt5) (qCount foldStart : Nat)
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

end Cryptix.CertiWHIR.Qrom
