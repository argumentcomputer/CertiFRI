import CertiFriProofs.P3.ByteLinkHybrid

/-!
# A transcript simulator of the byte-level oracle

This file defines the stateful simulator of the byte-level oracle (keyed BLAKE3) by the coordinate
oracle of the field-level oracle (`P3/IdealCoords.lean`, numbers of `width = 64` bits), and proves
the parts of `ByteLinkHybrid.TranscriptSimulator` that do not depend on the verifier: every fresh
byte-level query gets an exactly uniform digest (`uniform_step`), from a bounded number of
coordinate queries (`queryBound_step`).

## The simulator

The simulator is parametrized by a *grammar* (`Grammar`): the bytes absorbed before the first
hash (`initBytes`), a parser of the bytes a hash absorbs after a round of the transcript given the
messages of the earlier rounds (`parse`), and the kinds of the samples of a round (`sched`: an
extension element, three rejection-sampled base words, or a word of bits). Its state
(`St`) holds the coordinate log, the digests it has answered on the transcript with the round
they belong to, and, per round, how many requested base words and numbers its digests have
supplied.

* A transcript hash of `initBytes ++ rest`, or of `d ++ rest` for the last digest `d` of a round
  (`terminal`), whose `rest` parses as the message `m` of the next round: the simulator runs the
  sponge steps of `splitToSponge m` (one coordinate query for each state), takes the squeeze query
  of the round, and answers with a digest built from the coordinates of its answer
  (`genDigest`).
* A transcript hash of a digest `d` of a round that is not its last: the next digest of the round
  (`genDigest` again, from where the round stands).
* A Merkle hash: the coordinate of the field-level Merkle query of the same row or pair.
* Anything else: a fresh spare coordinate.

A digest is four words (`W`, the bijection of a digest with the four words the challenger samples
from it). A word for a base coordinate is a fresh 64-bit spare number `u` when `u ≥ p`, and
otherwise the coordinate of the squeeze answer, which is uniform on `[0, p)`; a word for a number
is the number. When a requested coordinate is not fresh, or out of range, a spare coordinate of
the same type takes its place. Each word is therefore uniform given everything before it
(`uniform_wordStep`), and a digest is uniform (`uniform_genDigest`).

Spare coordinates are coordinates of the sponge queries `.chal n default (.absorb [])`, which no
sponge step of a message makes (`splitToSponge` absorbs a nonempty chunk), at the first `n`
fresh in the coordinate log (`freshN`).
-/

namespace CertiFri.P3.TranscriptSim

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark CertiFri.Stark Encoding
open ByteOracle IdealCoords

/-- A list of observations. -/
abbrev RawMsg := List (Observation Goldilocks GoldilocksExt3 Digest)

/-- A sponge step of the field-level oracle. -/
abbrev SMsg := SpongeStarkMsg Goldilocks GoldilocksExt3 Digest

/-- **The grammar of a transcript.** `parse hist bytes` reads the bytes a hash absorbs as the
message of the round after the rounds `hist`; `sched (hist ++ [m])` lists the samples of the round
with message `m`: `true` for an extension element, `false` for a word of bits. -/
structure Grammar where
  /-- The input buffer before the first hash. -/
  initBytes : ByteArray
  /-- The parser of the message of a round. -/
  parse : List RawMsg → ByteArray → Option RawMsg
  /-- The samples of a round. -/
  sched : List RawMsg → List Bool
  /-- The largest number of digests in a message. -/
  maxDigests : ℕ

/-- A word requested from the answer of a round: base coordinate `c` of field challenge `k`, or
number `t`. -/
inductive Req
  | base (k : ℕ) (c : Fin 3)
  | bits (t : ℕ)
  deriving DecidableEq

/-- The words a list of samples requests, the field challenges and numbers counted separately. -/
def reqsAux : ℕ → ℕ → List Bool → List Req
  | _, _, [] => []
  | nf, nb, true :: r => .base nf 0 :: .base nf 1 :: .base nf 2 :: reqsAux (nf + 1) nb r
  | nf, nb, false :: r => .bits nb :: reqsAux nf (nb + 1) r

/-- The words a list of samples requests. -/
def reqsOf (s : List Bool) : List Req :=
  reqsAux 0 0 s

/-- A sponge query `(step, previous state, message)`. -/
abbrev Sq := ℕ × Digest × SMsg

/-- A round of the transcript as the simulator answered it. -/
structure RoundRec where
  /-- The messages of the rounds, this round's last. -/
  hist : List RawMsg
  /-- The number of sponge steps after the round. -/
  stepAfter : ℕ
  /-- The squeeze query of the round. -/
  sq : Sq
  /-- The sponge state after the round. -/
  state : Digest
  /-- The words the samples of the round request. -/
  reqs : List Req

/-- A digest of a transcript hash: its round, and whether the round's samples end in it. -/
structure DigInfo where
  rr : RoundRec
  terminal : Bool

variable (fslots slots : ℕ)

/-- The coordinate oracle with numbers of 64 bits. -/
abbrev CA := CoordAns fslots slots 64

/-- A log of the coordinate oracle. -/
abbrev CLog := Log (CA fslots slots)

/-- The state of the simulator. -/
structure St where
  /-- The coordinate log. -/
  clog : CLog fslots slots
  /-- The digests of transcript hashes and their rounds. -/
  digs : List (Digest × DigInfo)
  /-- For each squeeze query, the number of requested words supplied. -/
  front : List (Sq × ℕ)

variable {fslots slots}

/-- The coordinate query of the named coordinate `j` of the sponge query `q`. -/
noncomputable def coordQ (q : Sq) (j : ChalIdx fslots slots) :
    Σ x : IdealQ, Fin (idealN fslots slots x) :=
  chalCoord fslots slots q.1 q.2.1 q.2.2 j

/-- The spare sponge query number `n`. -/
def spareSq (n : ℕ) : Sq := (n, default, .absorb [])

theorem coordQ_injective_left (j : ChalIdx fslots slots) {q q' : Sq}
    (h : coordQ q j = coordQ q' j) : q = q' := by
  have := congrArg Sigma.fst h
  simp only [coordQ, chalCoord, SpongeQuery.chal.injEq] at this
  obtain ⟨h1, h2, h3⟩ := this
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem exists_fresh (cl : CLog fslots slots) (j : ChalIdx fslots slots) :
    ∃ n, cl.dlookup (coordQ (spareSq n) j) = none := by
  classical
  by_contra h
  simp only [not_exists] at h
  have hinj : Function.Injective fun n => coordQ (fslots := fslots) (slots := slots) (spareSq n) j :=
    fun a b hab => by
      have := coordQ_injective_left j hab
      simpa [spareSq] using congrArg Prod.fst this
  have hsub : ∀ n, coordQ (fslots := fslots) (slots := slots) (spareSq n) j ∈ cl.keys := fun n => by
    rw [← List.dlookup_isSome]
    rw [Option.isSome_iff_ne_none]
    exact h n
  have := Finite.of_injective (β := cl.keys.toFinset) (fun n => ⟨_, List.mem_toFinset.mpr (hsub n)⟩)
    fun a b hab => hinj (congrArg Subtype.val hab)
  exact not_finite ℕ

/-- The first spare query whose coordinate `j` is fresh in the log. -/
noncomputable def freshN (cl : CLog fslots slots) (j : ChalIdx fslots slots) : ℕ :=
  Nat.find (exists_fresh cl j)

theorem freshN_spec (cl : CLog fslots slots) (j : ChalIdx fslots slots) :
    cl.dlookup (coordQ (spareSq (freshN cl j)) j) = none :=
  Nat.find_spec (exists_fresh cl j)

/-- Query the coordinate `j` of `q`, keeping the coordinate log. -/
noncomputable def qryC (cl : CLog fslots slots) (q : Sq) (j : ChalIdx fslots slots) :
    OracleComp (CA fslots slots) (ChalB 64 j × CLog fslots slots) :=
  (query (coordQ q j)).bind fun a => .pure (readCoord (i := q.1) (prev := q.2.1) (m := q.2.2) j a,
    if cl.dlookup (coordQ q j) = none then cl ++ [⟨coordQ q j, a⟩] else cl)

/-- Query a fresh spare coordinate `j`. -/
noncomputable def spareC (cl : CLog fslots slots) (j : ChalIdx fslots slots) :
    OracleComp (CA fslots slots) (ChalB 64 j × CLog fslots slots) :=
  qryC cl (spareSq (freshN cl j)) j

/-- The coordinate of field challenge `k`, base coordinate `c`. -/
def fieldJ (k : Fin fslots) (c : Fin 3) : ChalIdx fslots slots := .inr (.inl (k, c))

/-- The coordinate of number `t`. -/
def bitsJ (t : Fin slots) : ChalIdx fslots slots := .inr (.inr t)

/-- The coordinate of the next state. -/
def stateJ : ChalIdx fslots slots := .inl ()

/-- The order of the Goldilocks field as a machine word. -/
def P64 : UInt64 := 0xFFFFFFFF00000001

/-- A field coordinate as a word. -/
def fieldWord (x : GoldilocksField) : UInt64 := UInt64.ofNat x.val

/-- How many requested words of the squeeze query `q` the digests of its round have supplied. -/
def frontOf (st : St fslots slots) (q : Sq) : ℕ :=
  (st.front.lookup q).getD 0

/-- Record that the round of `q` has supplied `n` requested words. -/
def setFront (st : St fslots slots) (q : Sq) (n : ℕ) : St fslots slots :=
  { st with front := (q, n) :: st.front }

/-- Query a field coordinate. -/
noncomputable def qryF (cl : CLog fslots slots) (q : Sq) (k : Fin fslots) (c : Fin 3) :
    OracleComp (CA fslots slots) (GoldilocksField × CLog fslots slots) :=
  qryC cl q (fieldJ k c)

/-- Query a number coordinate. -/
noncomputable def qryB (cl : CLog fslots slots) (q : Sq) (t : Fin slots) :
    OracleComp (CA fslots slots) (Fin (2 ^ 64) × CLog fslots slots) :=
  qryC cl q (bitsJ t)

variable [NeZero fslots] [NeZero slots]

/-- A spare 64-bit word. -/
noncomputable def spareWord (cl : CLog fslots slots) :
    OracleComp (CA fslots slots) (UInt64 × CLog fslots slots) :=
  (qryB cl (spareSq (freshN cl (bitsJ (0 : Fin slots)))) 0).bind fun p =>
    .pure (uint64EquivFin.symm p.1, p.2)

/-- A field coordinate for the request `(k, c)` of the round of `q`: the coordinate of the answer
to `q` if it is fresh, a spare one otherwise. -/
noncomputable def fieldCoord (cl : CLog fslots slots) (q : Sq) (k : ℕ) (c : Fin 3) :
    OracleComp (CA fslots slots) (GoldilocksField × CLog fslots slots) :=
  if hk : k < fslots then
    if cl.dlookup (coordQ q (fieldJ ⟨k, hk⟩ c)) = none then qryF cl q ⟨k, hk⟩ c
    else qryF cl (spareSq (freshN cl (fieldJ (0 : Fin fslots) 0))) 0 0
  else qryF cl (spareSq (freshN cl (fieldJ (0 : Fin fslots) 0))) 0 0

/-- A number for the request `t` of the round of `q`. -/
noncomputable def bitsCoord (cl : CLog fslots slots) (q : Sq) (t : ℕ) :
    OracleComp (CA fslots slots) (UInt64 × CLog fslots slots) :=
  if ht : t < slots then
    if cl.dlookup (coordQ q (bitsJ ⟨t, ht⟩)) = none then
      (qryB cl q ⟨t, ht⟩).bind fun p => .pure (uint64EquivFin.symm p.1, p.2)
    else spareWord cl
  else spareWord cl

/-- **One word of a digest of the round `rr`.** -/
noncomputable def wordStep (rr : RoundRec) (st : St fslots slots) :
    OracleComp (CA fslots slots) (UInt64 × St fslots slots) :=
  match rr.reqs[frontOf st rr.sq]? with
  | some (.base k c) =>
    (spareWord st.clog).bind fun p =>
      if p.1 < P64 then
        (fieldCoord p.2 rr.sq k c).bind fun r =>
          .pure (fieldWord r.1, setFront { st with clog := r.2 } rr.sq (frontOf st rr.sq + 1))
      else .pure (p.1, { st with clog := p.2 })
  | some (.bits t) =>
    (bitsCoord st.clog rr.sq t).bind fun r =>
      .pure (r.1, setFront { st with clog := r.2 } rr.sq (frontOf st rr.sq + 1))
  | none => (spareWord st.clog).bind fun p => .pure (p.1, { st with clog := p.2 })

/-- `n` words of a digest of the round `rr`. -/
noncomputable def genWords (rr : RoundRec) :
    (n : ℕ) → St fslots slots → OracleComp (CA fslots slots) ((Fin n → UInt64) × St fslots slots)
  | 0, st => .pure (Fin.elim0, st)
  | n + 1, st => (wordStep rr st).bind fun p =>
      (genWords rr n p.2).bind fun r => .pure (Fin.cons p.1 r.1, r.2)

variable (W : Digest ≃ (Fin 4 → UInt64))

/-- **A digest of the round `rr`**, registered with its round. -/
noncomputable def genDigest (rr : RoundRec) (st : St fslots slots) :
    OracleComp (CA fslots slots) (Digest × St fslots slots) :=
  (genWords rr 4 st).bind fun r =>
    .pure (W.symm r.1, { r.2 with digs := r.2.digs ++
      [(W.symm r.1, ⟨rr, decide (rr.reqs.length ≤ frontOf r.2 rr.sq)⟩)] })

/-- A digest from a fresh spare coordinate. -/
noncomputable def junkDigest (st : St fslots slots) :
    OracleComp (CA fslots slots) (Digest × St fslots slots) :=
  (spareC st.clog stateJ).bind fun p => .pure (p.1, { st with clog := p.2 })

/-! ## The coordinate log follows the log -/

omit [NeZero fslots] [NeZero slots] in
theorem qryC_outcome {cl : CLog fslots slots} {q : Sq} {j : ChalIdx fslots slots}
    {l l' : CLog fslots slots} {p : ChalB 64 j × CLog fslots slots}
    (h : Outcome (qryC cl q j) l p l') (hs : cl = l) : p.2 = l' := by
  subst hs
  unfold qryC at h
  obtain ⟨a, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  rcases outcome_query.mp h₁ with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
  · simp [hx]
  · simp [hx]

omit [NeZero fslots] [NeZero slots] in
theorem qryC_uniform {cl : CLog fslots slots} {q : Sq} {j : ChalIdx fslots slots}
    {l : CLog fslots slots} (hq : l.dlookup (coordQ q j) = none) (H : ChalB 64 j → ℝ) :
    expect (fun p _ => H p.1) (qryC cl q j) l = (∑ v, H v) / Fintype.card (ChalB 64 j) := by
  unfold qryC
  rw [query_bind, expect_queryBind_of_fresh hq]
  simp only [expect_pure]
  let e : CA fslots slots (coordQ q j) ≃ ChalB 64 j :=
    Equiv.cast (congrArg (ChalB 64) ((chalPos fslots slots).symm_apply_apply j))
  rw [Fintype.card_congr e]
  congr 1
  rw [← Equiv.sum_comp e H]
  rfl

theorem sum_fin_uint64 (H : UInt64 → ℝ) :
    ∑ v : Fin (2 ^ 64), H (uint64EquivFin.symm v) = ∑ w, H w :=
  Equiv.sum_comp uint64EquivFin.symm H

theorem card_goldilocksField : Fintype.card GoldilocksField = Goldilocks.order :=
  ZMod.card _

omit [NeZero fslots] [NeZero slots] in
theorem qryB_uniform {cl : CLog fslots slots} {q : Sq} {t : Fin slots} {l : CLog fslots slots}
    (hq : l.dlookup (coordQ q (bitsJ t)) = none) (H : UInt64 → ℝ) :
    expect (fun p _ => H (uint64EquivFin.symm p.1)) (qryB cl q t) l = (∑ w, H w) / 2 ^ 64 := by
  unfold qryB
  refine (qryC_uniform (j := bitsJ t) hq fun v : Fin (2 ^ 64) => H (uint64EquivFin.symm v)).trans ?_
  change (∑ v : Fin (2 ^ 64), H (uint64EquivFin.symm v)) / Fintype.card (Fin (2 ^ 64)) = _
  rw [sum_fin_uint64, Fintype.card_fin]
  norm_num

omit [NeZero fslots] [NeZero slots] in
theorem qryF_uniform {cl : CLog fslots slots} {q : Sq} {k : Fin fslots} {c : Fin 3}
    {l : CLog fslots slots} (hq : l.dlookup (coordQ q (fieldJ k c)) = none)
    (H : GoldilocksField → ℝ) :
    expect (fun p _ => H p.1) (qryF cl q k c) l = (∑ x, H x) / Goldilocks.order := by
  unfold qryF
  refine (qryC_uniform (j := fieldJ k c) hq H).trans ?_
  change (∑ v : GoldilocksField, H v) / (Fintype.card GoldilocksField : ℝ) = _
  rw [card_goldilocksField]

omit [NeZero fslots] [NeZero slots] in
theorem spareC_outcome {cl : CLog fslots slots} {j : ChalIdx fslots slots}
    {l l' : CLog fslots slots} {p : ChalB 64 j × CLog fslots slots}
    (h : Outcome (spareC cl j) l p l') (hs : cl = l) : p.2 = l' :=
  qryC_outcome h hs

omit [NeZero fslots] [NeZero slots] in
theorem spareC_uniform {cl : CLog fslots slots} {j : ChalIdx fslots slots}
    {l : CLog fslots slots} (hs : cl = l) (H : ChalB 64 j → ℝ) :
    expect (fun p _ => H p.1) (spareC cl j) l = (∑ v, H v) / Fintype.card (ChalB 64 j) :=
  qryC_uniform (hs ▸ freshN_spec cl j) H

omit [NeZero fslots] in
theorem spareWord_outcome {cl : CLog fslots slots} {l l' : CLog fslots slots}
    {p : UInt64 × CLog fslots slots} (h : Outcome (spareWord cl) l p l') (hs : cl = l) :
    p.2 = l' := by
  unfold spareWord at h
  obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  exact spareC_outcome h₁ hs

omit [NeZero fslots] in
theorem spareWord_uniform {cl : CLog fslots slots} {l : CLog fslots slots} (hs : cl = l)
    (H : UInt64 → ℝ) :
    expect (fun p _ => H p.1) (spareWord cl) l = (∑ w, H w) / 2 ^ 64 := by
  unfold spareWord
  rw [expect_bind]
  simp only [expect_pure]
  exact qryB_uniform (hs ▸ freshN_spec cl _) H

/-! ## Uniform words -/

theorem val_lt_size (x : GoldilocksField) : x.val < UInt64.size :=
  Nat.lt_of_lt_of_le (ZMod.val_lt x) (by decide)

theorem fieldWord_lt (x : GoldilocksField) : fieldWord x < P64 := by
  rw [fieldWord, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (val_lt_size x)]
  exact ZMod.val_lt x

/-- A field coordinate as a word below the order. -/
def fieldWordEquiv : GoldilocksField ≃ {w : UInt64 // w < P64} where
  toFun x := ⟨fieldWord x, fieldWord_lt x⟩
  invFun w := (w.1.toNat : GoldilocksField)
  left_inv x := by
    simp only [fieldWord, UInt64.toNat_ofNat_of_lt' (val_lt_size x)]
    exact ZMod.natCast_zmod_val x
  right_inv w := by
    have hw : w.1.toNat < Goldilocks.order := by
      have := w.2
      rw [UInt64.lt_iff_toNat_lt] at this
      exact this
    apply Subtype.ext
    simp only [fieldWord, ZMod.val_natCast_of_lt hw, UInt64.ofNat_toNat]

/-- **The coupling of a base word**: a uniform word `u`, replaced by a uniform field element when
`u` is below the order, is a uniform word. -/
theorem sum_fieldWord (H : UInt64 → ℝ) :
    (∑ u : UInt64, if u < P64 then (∑ x : GoldilocksField, H (fieldWord x)) / Goldilocks.order
      else H u) = ∑ w, H w := by
  classical
  have hsub : (∑ x : GoldilocksField, H (fieldWord x)) =
      ∑ w ∈ Finset.univ.filter (· < P64), H w := by
    rw [Finset.sum_subtype (Finset.univ.filter (· < P64)) (p := fun w => w < P64)
      (fun w => by simp)]
    exact Equiv.sum_comp fieldWordEquiv fun w => H w.1
  have hcard : ((Finset.univ.filter fun u : UInt64 => u < P64).card : ℝ) = Goldilocks.order := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr fieldWordEquiv, card_goldilocksField]
  have hp : (Goldilocks.order : ℝ) ≠ 0 := by unfold Goldilocks.order; norm_num
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ hp, hsub,
    Finset.sum_filter_add_sum_filter_not]

omit [NeZero fslots] [NeZero slots] in
theorem card_chalB_field (k : Fin fslots) (c : Fin 3) :
    Fintype.card (ChalB (fslots := fslots) (slots := slots) 64 (fieldJ k c)) = Goldilocks.order :=
  (Fintype.card_congr (Equiv.refl GoldilocksField)).trans card_goldilocksField

omit [NeZero slots] in
theorem fieldCoord_outcome {cl : CLog fslots slots} {q : Sq} {k : ℕ} {c : Fin 3}
    {l l' : CLog fslots slots} {p : GoldilocksField × CLog fslots slots}
    (h : Outcome (fieldCoord cl q k c) l p l') (hs : cl = l) : p.2 = l' := by
  unfold fieldCoord at h
  by_cases hk : k < fslots
  · simp only [hk, ↓reduceDIte] at h
    by_cases hf : cl.dlookup (coordQ q (fieldJ ⟨k, hk⟩ c)) = none
    · simp only [hf, ↓reduceIte] at h
      exact qryC_outcome h hs
    · simp only [hf, ↓reduceIte] at h
      exact qryC_outcome h hs
  · simp only [hk, ↓reduceDIte] at h
    exact qryC_outcome h hs

omit [NeZero slots] in
theorem fieldCoord_uniform {cl : CLog fslots slots} {q : Sq} {k : ℕ} {c : Fin 3}
    {l : CLog fslots slots} (hs : cl = l) (H : GoldilocksField → ℝ) :
    expect (fun p _ => H p.1) (fieldCoord cl q k c) l =
      (∑ x, H x) / Goldilocks.order := by
  unfold fieldCoord
  by_cases hk : k < fslots
  · simp only [hk, ↓reduceDIte]
    by_cases hf : cl.dlookup (coordQ q (fieldJ ⟨k, hk⟩ c)) = none
    · simp only [hf, ↓reduceIte]
      exact qryF_uniform (hs ▸ hf) H
    · simp only [hf, ↓reduceIte]
      exact qryF_uniform (hs ▸ freshN_spec cl _) H
  · simp only [hk, ↓reduceDIte]
    exact qryF_uniform (hs ▸ freshN_spec cl _) H

omit [NeZero fslots] in
theorem bitsCoord_outcome {cl : CLog fslots slots} {q : Sq} {t : ℕ}
    {l l' : CLog fslots slots} {p : UInt64 × CLog fslots slots}
    (h : Outcome (bitsCoord cl q t) l p l') (hs : cl = l) : p.2 = l' := by
  unfold bitsCoord at h
  by_cases ht : t < slots
  · simp only [ht, ↓reduceDIte] at h
    by_cases hf : cl.dlookup (coordQ q (bitsJ ⟨t, ht⟩)) = none
    · simp only [hf, ↓reduceIte] at h
      obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
      exact qryC_outcome h₁ hs
    · simp only [hf, ↓reduceIte] at h
      exact spareWord_outcome h hs
  · simp only [ht, ↓reduceDIte] at h
    exact spareWord_outcome h hs

omit [NeZero fslots] in
theorem bitsCoord_uniform {cl : CLog fslots slots} {q : Sq} {t : ℕ}
    {l : CLog fslots slots} (hs : cl = l) (H : UInt64 → ℝ) :
    expect (fun p _ => H p.1) (bitsCoord cl q t) l = (∑ w, H w) / 2 ^ 64 := by
  unfold bitsCoord
  by_cases ht : t < slots
  · simp only [ht, ↓reduceDIte]
    by_cases hf : cl.dlookup (coordQ q (bitsJ ⟨t, ht⟩)) = none
    · simp only [hf, ↓reduceIte]
      rw [expect_bind]
      simp only [expect_pure]
      exact qryB_uniform (hs ▸ hf) H
    · simp only [hf, ↓reduceIte]
      exact spareWord_uniform hs H
  · simp only [ht, ↓reduceDIte]
    exact spareWord_uniform hs H

theorem wordStep_outcome {rr : RoundRec} {st : St fslots slots} {l l' : CLog fslots slots}
    {p : UInt64 × St fslots slots} (h : Outcome (wordStep rr st) l p l') (hs : st.clog = l) :
    p.2.clog = l' := by
  unfold wordStep at h
  split at h
  · obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    have hr := spareWord_outcome h₁ hs
    split_ifs at h₂
    · obtain ⟨r', l₂, h₃, h₄⟩ := outcome_bind.mp h₂
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
      exact fieldCoord_outcome h₃ hr
    · obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
      exact hr
  · obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
    exact bitsCoord_outcome h₁ hs
  · obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
    exact spareWord_outcome h₁ hs

/-- **Each word of a digest is uniform**, whatever came before. -/
theorem wordStep_uniform (rr : RoundRec) {st : St fslots slots} {l : CLog fslots slots}
    (hs : st.clog = l) (H : UInt64 → ℝ) :
    expect (fun p _ => H p.1) (wordStep rr st) l = (∑ w, H w) / 2 ^ 64 := by
  unfold wordStep
  split
  · rw [expect_bind]
    rw [expect_congr_of_outcome (g := fun p _ => if p.1 < P64 then
        (∑ x : GoldilocksField, H (fieldWord x)) / Goldilocks.order else H p.1)
      fun p l' hp => ?_]
    · exact (spareWord_uniform hs fun u => if u < P64 then
        (∑ x : GoldilocksField, H (fieldWord x)) / Goldilocks.order else H u).trans
        (by rw [sum_fieldWord])
    · have hr := spareWord_outcome hp hs
      split_ifs
      · rw [expect_bind]
        simp only [expect_pure]
        exact fieldCoord_uniform hr fun x => H (fieldWord x)
      · rfl
  · rw [expect_bind]
    simp only [expect_pure]
    exact bitsCoord_uniform hs H
  · rw [expect_bind]
    simp only [expect_pure]
    exact spareWord_uniform hs H

theorem genWords_outcome (rr : RoundRec) :
    ∀ (n : ℕ) {st : St fslots slots} {l l' : CLog fslots slots}
      {p : (Fin n → UInt64) × St fslots slots},
      Outcome (genWords rr n st) l p l' → st.clog = l → p.2.clog = l'
  | 0, st, l, l', p, h, hs => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact hs
  | n + 1, st, l, l', p, h, hs => by
    obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨r', l₂, h₃, h₄⟩ := outcome_bind.mp h₂
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
    exact genWords_outcome rr n h₃ (wordStep_outcome h₁ hs)

/-- **The words of a digest are uniform.** -/
theorem genWords_uniform (rr : RoundRec) :
    ∀ (n : ℕ) {st : St fslots slots} {l : CLog fslots slots}, st.clog = l →
      ∀ H : (Fin n → UInt64) → ℝ,
        expect (fun p _ => H p.1) (genWords rr n st) l =
          (∑ v, H v) / Fintype.card (Fin n → UInt64)
  | 0, st, l, _, H => by
    simp only [genWords, expect_pure, Finset.univ_unique, Finset.sum_singleton,
      Fintype.card_unique, Nat.cast_one, div_one]
    exact congrArg H (Subsingleton.elim _ _)
  | n + 1, st, l, hs, H => by
    unfold genWords
    rw [expect_bind]
    rw [expect_congr_of_outcome (g := fun p _ =>
        (∑ v : Fin n → UInt64, H (Fin.cons p.1 v)) / Fintype.card (Fin n → UInt64))
      fun p l' hp => ?_]
    · refine (wordStep_uniform rr hs fun w =>
        (∑ v : Fin n → UInt64, H (Fin.cons w v)) / Fintype.card (Fin n → UInt64)).trans ?_
      let e := Fin.consEquiv fun _ : Fin (n + 1) => UInt64
      have hcard : Fintype.card (Fin (n + 1) → UInt64) =
          Fintype.card UInt64 * Fintype.card (Fin n → UInt64) := by
        rw [← Fintype.card_prod]
        exact (Fintype.card_congr e).symm
      have hnum : (∑ w : UInt64, ∑ v : Fin n → UInt64, H (Fin.cons w v)) = ∑ v, H v := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rfl
      rw [hcard, Nat.cast_mul, card_uint64, ← Finset.sum_div, hnum, div_div, Nat.cast_pow,
        Nat.cast_ofNat, mul_comm]
    · rw [expect_bind]
      simp only [expect_pure]
      exact genWords_uniform rr n (wordStep_outcome hp hs) fun v => H (Fin.cons p.1 v)

/-- **A digest of a round is uniform.** -/
theorem genDigest_uniform (rr : RoundRec) {st : St fslots slots} {l : CLog fslots slots}
    (hs : st.clog = l) (H : Digest → ℝ) :
    expect (fun p _ => H p.1) (genDigest W rr st) l = (∑ d, H d) / Fintype.card Digest := by
  unfold genDigest
  rw [expect_bind]
  simp only [expect_pure]
  refine (genWords_uniform rr 4 hs fun v => H (W.symm v)).trans ?_
  have h1 : (∑ v : Fin 4 → UInt64, H (W.symm v)) = ∑ d, H d := Equiv.sum_comp W.symm H
  have h2 : Fintype.card (Fin 4 → UInt64) = Fintype.card Digest := (Fintype.card_congr W).symm
  rw [h1, h2]

theorem genDigest_outcome (rr : RoundRec) {st : St fslots slots} {l l' : CLog fslots slots}
    {p : Digest × St fslots slots} (h : Outcome (genDigest W rr st) l p l') (hs : st.clog = l) :
    p.2.clog = l' := by
  unfold genDigest at h
  obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  exact genWords_outcome rr 4 h₁ hs

omit [NeZero fslots] [NeZero slots] in
theorem junkDigest_uniform {st : St fslots slots} {l : CLog fslots slots}
    (hs : st.clog = l) (H : Digest → ℝ) :
    expect (fun p _ => H p.1) (junkDigest st) l = (∑ d, H d) / Fintype.card Digest := by
  unfold junkDigest
  rw [expect_bind]
  simp only [expect_pure]
  exact spareC_uniform hs (j := stateJ) H

omit [NeZero fslots] [NeZero slots] in
theorem junkDigest_outcome {st : St fslots slots} {l l' : CLog fslots slots}
    {p : Digest × St fslots slots} (h : Outcome (junkDigest st) l p l') (hs : st.clog = l) :
    p.2.clog = l' := by
  unfold junkDigest at h
  obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  exact spareC_outcome h₁ hs
