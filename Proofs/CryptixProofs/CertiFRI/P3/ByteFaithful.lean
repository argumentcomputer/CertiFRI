import CryptixProofs.CertiFRI.P3.ByteLinkPinned
import CryptixProofs.CertiFRI.P3.ByteFailClosed

/-!
# Accepting runs of the pinned byte-level check are answered by their log

`P3/ByteLinkPinned.lean` computes the pinned byte-level check
`Profile.pinnedBatchCheckOf` by an oracle computation with at most
`pinnedBatchQueries q S` queries (`pinnedQueryCount`). This file gives a computation with the
same bound whose accepting runs say more: a run from a log `l` that accepts without a new query
makes the verifier accept with the *log-strict* challenger `strictLog sep l`
(`exists_faithful`, `StrictAccepts`).

## The log-strict challenger

`strictLog sep l` is the byte challenger in which every transcript hash is read from the log:
`hashL sep l input` is the answer of the log to the transcript hash of `input`, if it has one.
`sampleByteL`, `sampleBytesL`, `sampleWordL`, `sampleBaseWithL` and `sampleExt3L` are the
operations of `Cryptix/CertiFRI/P3/Challenger.lean` with that hash; they return `none` when a hash they
need is not in the log, and `sampleBaseWithL` also when the rejection fuel runs out or the state
is exhausted, as `sampleBaseWith` does. Against every oracle `G` agreeing with the log, a value
they return is the value of the byte challenger (`sampleByteL_agree`, ..., `sampleExt3L_agree`).
As in `strictChallenger` (`P3/ByteFailClosed.lean`), the state is an `Option ChallengerState`,
a failure leads to `none`, which every operation keeps, `ok none = false`, and `sampleBits`
then returns `poison = 2 ^ 64`, which no index check and no proof-of-work check accepts.

## Runs without new queries

`FQC V n P` strengthens `QueryComputable V n` by a postcondition `P` on the runs of the
computation from a log `l` back to `l`: the runs whose every query the log answers. Such a run
of `c.bind k` splits into two runs of the same kind (`outcome_bind_self`), because logs only
grow. Along the transcript the postcondition is that the log-strict operation, from the state
`toStrict s` (`some s`, or `none` if `s` is exhausted), returns the same value and the state
`toStrict` of the same state. So the log-strict run follows the byte-challenger run, with the
relation `Sim` of `P3/ByteFailClosed.lean` given by `toStrict`, and the verdicts agree
(`fqc_verifyBatchPinned`); the Merkle checks are answered by the oracle on both sides.

## Fail-closed

`NoneAbsorbing C`: the challenger `C` keeps `none`, samples `poison` from it and is not `ok` in
it; `strictLog sep l` is one (`noneAbsorbing_strictLog`). For such a challenger, a `none` after
`z₀` or after the lookup challenges makes the pinned verifier reject
(`NoneAbsorbing.verifyBatchPinned_of_z0_none`, `NoneAbsorbing.verifyBatchPinned_of_lookup_none`);
so does a `none` after the out-of-domain point of a shard
(`NoneAbsorbing.checkAfterChallengesPinned_of_none`), at the start of an opening proof
(`NoneAbsorbing.verifyFromTensor_none`) or in a folding round
(`NoneAbsorbing.tailAfterSchedule_of_none`), and a `poison` query index for trees of height
below 64 (`NoneAbsorbing.verifyWithTensor_of_poison`).
-/

namespace Cryptix.CertiFRI.P3.ByteFaithful

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Encoding ByteOracle ByteQueries Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-! ## Runs without new queries -/

section Outcome

variable {α β : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}

/-- `G` gives every answer the log `l` records. -/
def Agrees (l : Log ByteAns) (G : DomainSep.KeyedInput → Digest) : Prop :=
  ∀ x y, l.dlookup x = some y → G x = y

theorem exists_agrees (l : Log ByteAns) : ∃ G, Agrees l G :=
  ⟨Log.toFun l fun _ => default, fun _ _ h => Log.toFun_of_dlookup _ h⟩

theorem outcome_query_self {x : DomainSep.KeyedInput} {y : Digest}
    (h : Outcome (query x : OracleComp ByteAns (ByteAns x)) l y l) : l.dlookup x = some y := by
  rcases outcome_query.mp h with ⟨hx, -⟩ | ⟨-, hl⟩
  · exact hx
  · have := congrArg List.length hl
    simp at this

theorem outcome_bind_self {g : α → OracleComp ByteAns β} {b : β}
    (h : Outcome (c.bind g) l b l) : ∃ a, Outcome c l a l ∧ Outcome (g a) l b l := by
  obtain ⟨a, l', h₁, h₂⟩ := outcome_bind.mp h
  have hp₁ := h₁.prefix
  have hp₂ := h₂.prefix
  have : l = l' := hp₁.eq_of_length (le_antisymm hp₁.length_le hp₂.length_le)
  subst this
  exact ⟨a, h₁, h₂⟩

end Outcome

/-! ## Query bounds with a postcondition on runs without new queries -/

section FQC

/-- The function `V` of the oracle is computed by an oracle computation with at most `n`
queries on every path, every run of which from a log `l` back to `l` with result `v` satisfies
`P l v`. -/
def FQC {α : Type} (V : (DomainSep.KeyedInput → Digest) → α) (n : ℕ)
    (P : Log ByteAns → α → Prop) : Prop :=
  ∃ c : OracleComp ByteAns α, c.QueryBound n ∧ (∀ G, c.run G = V G) ∧
    ∀ l v, Outcome c l v l → P l v

namespace FQC

variable {α β γ : Type} {V V' : (DomainSep.KeyedInput → Digest) → α} {n m k : ℕ}
  {P Q : Log ByteAns → α → Prop}

theorem toBQC (h : FQC V n P) : BQC V n :=
  let ⟨c, hc, hr, _⟩ := h
  ⟨c, hc, hr⟩

theorem const (a : α) : FQC (fun _ => a) 0 (fun _ v => a = v) :=
  ⟨.pure a, trivial, fun _ => rfl, fun _ _ h => (outcome_pure.mp h).1.symm⟩

theorem query (x : DomainSep.KeyedInput) :
    FQC (fun G => G x) 1 (fun l v => l.dlookup x = some v) :=
  ⟨OracleComp.query x, queryBound_query x, fun _ => rfl, fun _ _ h => outcome_query_self h⟩

theorem imp (h : FQC V n P) (hPQ : ∀ l v, P l v → Q l v) : FQC V n Q :=
  let ⟨c, hc, hr, hp⟩ := h
  ⟨c, hc, hr, fun l v ho => hPQ l v (hp l v ho)⟩

theorem mono (h : FQC V n P) (hnm : n ≤ m) : FQC V m P :=
  let ⟨c, hc, hr, hp⟩ := h
  ⟨c, hc.mono hnm, hr, hp⟩

theorem congr (h : FQC V n P) (e : ∀ G, V G = V' G) : FQC V' n P :=
  let ⟨c, hc, hr, hp⟩ := h
  ⟨c, hc, fun G => (hr G).trans (e G), hp⟩

/-- The runs without new queries determine the value against every oracle agreeing with the
log. -/
theorem withRun (h : FQC V n P) : FQC V n (fun l v => P l v ∧ ∀ G, Agrees l G → V G = v) :=
  let ⟨c, hc, hr, hp⟩ := h
  ⟨c, hc, hr, fun l v ho => ⟨hp l v ho, fun G hG => (hr G).symm.trans (ho.run_eq hG)⟩⟩

theorem ofBQC (h : BQC V n) : FQC V n (fun l v => ∀ G, Agrees l G → V G = v) :=
  let ⟨c, hc, hr⟩ := h
  (FQC.withRun ⟨c, hc, hr, fun _ _ _ => trivial⟩).imp fun _ _ h => h.2

/-- Sequential composition: compute `U`, then `W` of its value. -/
theorem bind {U : (DomainSep.KeyedInput → Digest) → β} {W : β → (DomainSep.KeyedInput → Digest) → α}
    {PU : Log ByteAns → β → Prop} {PW : β → Log ByteAns → α → Prop}
    (hU : FQC U n PU) (hW : ∀ b, FQC (W b) m (PW b)) :
    FQC (fun G => W (U G) G) (n + m) (fun l v => ∃ b, PU l b ∧ PW b l v) := by
  obtain ⟨c, hc, hrun, hpost⟩ := hU
  choose k hk hkrun hkpost using hW
  refine ⟨c.bind k, hc.bind hk, fun G => ?_, fun l v ho => ?_⟩
  · rw [run_bind, hrun, hkrun]
  · obtain ⟨b, h₁, h₂⟩ := outcome_bind_self ho
    exact ⟨b, hpost l b h₁, hkpost b l v h₂⟩

/-- `bind` with the composite given up to pointwise equality. -/
theorem bind' {U : (DomainSep.KeyedInput → Digest) → β}
    {W : β → (DomainSep.KeyedInput → Digest) → α}
    {PU : Log ByteAns → β → Prop} {PW : β → Log ByteAns → α → Prop}
    (hU : FQC U n PU) (hW : ∀ b, FQC (W b) m (PW b)) (e : ∀ G, W (U G) G = V G)
    (hk : n + m ≤ k) : FQC V k (fun l v => ∃ b, PU l b ∧ PW b l v) :=
  ((hU.bind hW).congr e).mono hk

/-- `bind'` with the postcondition of the composite given. -/
theorem bindQ {U : (DomainSep.KeyedInput → Digest) → β}
    {W : β → (DomainSep.KeyedInput → Digest) → α}
    {PU : Log ByteAns → β → Prop} {PW : β → Log ByteAns → α → Prop}
    (hU : FQC U n PU) (hW : ∀ b, FQC (W b) m (PW b)) (e : ∀ G, W (U G) G = V G)
    (hk : n + m ≤ k) (hQ : ∀ l b v, PU l b → PW b l v → Q l v) : FQC V k Q :=
  (hU.bind' hW e hk).imp fun l v ⟨b, h₁, h₂⟩ => hQ l b v h₁ h₂

theorem map {U : (DomainSep.KeyedInput → Digest) → β} {PU : Log ByteAns → β → Prop}
    (hU : FQC U n PU) (g : β → α) :
    FQC (fun G => g (U G)) n (fun l v => ∃ b, PU l b ∧ v = g b) :=
  ((hU.bind (W := fun b _ => g b) (m := 0) fun b => const (g b)).imp
    fun _ _ ⟨b, h₁, h₂⟩ => ⟨b, h₁, h₂.symm⟩).mono (by omega)

/-- Compose with a function of the oracle returning an option, failing at `none`. -/
theorem optBind {U : (DomainSep.KeyedInput → Digest) → Option β}
    {W : β → (DomainSep.KeyedInput → Digest) → Option γ}
    {LU : Log ByteAns → Option β} {LW : β → Log ByteAns → Option γ}
    (hU : FQC U n fun l v => LU l = v) (hW : ∀ b, FQC (W b) m fun l v => LW b l = v) :
    FQC (fun G => match U G with
        | none => none
        | some b => W b G) (n + m)
      (fun l v => (match LU l with
        | none => none
        | some b => LW b l) = v) := by
  refine (hU.bind (W := fun o G => match o with
      | none => none
      | some b => W b G)
    (PW := fun o l v => (match o with
      | none => none
      | some b => LW b l) = v) fun o => ?_).imp ?_
  · rcases o with _ | b
    · exact ((const none).congr fun _ => rfl).mono (Nat.zero_le _)
    · exact hW b
  · rintro l v ⟨o, rfl, h⟩
    exact h

/-- A conjunction over a list, each conjunct with at most `m` queries and with its value given
by `q` against the oracles agreeing with the log. -/
theorem listAll (p : (DomainSep.KeyedInput → Digest) → γ → Bool)
    (q : Log ByteAns → (DomainSep.KeyedInput → Digest) → γ → Bool) :
    ∀ (xs : List γ), (∀ a ∈ xs, FQC (fun G => p G a) m fun l b => ∀ G, Agrees l G → q l G a = b) →
      FQC (fun G => xs.all (p G)) (xs.length * m)
        (fun l v => ∀ G, Agrees l G → xs.all (q l G) = v)
  | [], _ => by
    simpa using (const (α := Bool) true).imp fun _ _ h _ _ => h.symm
  | a :: xs, h => by
    have h₁ := h a List.mem_cons_self
    have h₂ := listAll p q xs fun b hb => h b (List.mem_cons_of_mem a hb)
    refine ((h₁.bind (W := fun b G => b && xs.all (p G)) fun b => h₂.map (b && ·)).imp
      ?_).congr (fun G => by simp [List.all_cons]) |>.mono ?_
    · rintro l v ⟨b, hb, w, hw, rfl⟩ G hG
      rw [List.all_cons, hb G hG, hw G hG]
    · rw [List.length_cons, Nat.succ_mul]; omega

end FQC

end FQC

/-! ## The log-strict transcript -/

section Transcript

variable (sep : DomainSep) (l : Log ByteAns)

/-- The transcript hash of `input` as answered by the log, if it is. -/
def hashL (input : ByteArray) : Option Digest := l.dlookup ((HashCall.transcript input).input sep)

/-- `ChallengerState.sampleByte` with the transcript hash read from the log. -/
def sampleByteL (s : ChallengerState) : Option (UInt8 × ChallengerState) :=
  match s.output with
  | byte :: output => some (byte, { s with output := output })
  | [] =>
    match hashL sep l s.input with
    | none => none
    | some d =>
      let digest := d.toBytes
      match digest.toList.reverse with
      | byte :: output => some (byte, { input := digest, output := output })
      | [] => some (0, { input := digest, output := [] })

/-- `ChallengerState.sampleBytes` with the transcript hash read from the log. -/
def sampleBytesL :
    (count : Nat) → (shift acc : UInt64) → ChallengerState → Option (UInt64 × ChallengerState)
  | 0, _, acc, s => some (acc, s)
  | count + 1, shift, acc, s =>
    match sampleByteL sep l s with
    | none => none
    | some sampled =>
      sampleBytesL count (shift + 8) (acc ||| (sampled.1.toUInt64 <<< shift)) sampled.2

/-- `ChallengerState.sampleWord` with the transcript hash read from the log. -/
def sampleWordL (s : ChallengerState) : Option (UInt64 × ChallengerState) :=
  sampleBytesL sep l 8 0 0 s

/-- `ChallengerState.sampleBaseWith` with the transcript hash read from the log. -/
def sampleBaseWithL : (fuel : Nat) → ChallengerState → Option (Goldilocks × ChallengerState)
  | 0, _ => none
  | fuel + 1, s =>
    if s.exhausted then none
    else
      match sampleWordL sep l s with
      | none => none
      | some sampled =>
        match Goldilocks.ofCanonical? sampled.1 with
        | some a => some (a, sampled.2)
        | none => sampleBaseWithL fuel sampled.2

/-- `ChallengerState.sampleExt3?` with the transcript hash read from the log. -/
def sampleExt3L (s : ChallengerState) : Option (GoldilocksExt3 × ChallengerState) :=
  match sampleBaseWithL sep l ChallengerState.rejectionFuel s with
  | none => none
  | some (c0, s1) =>
    match sampleBaseWithL sep l ChallengerState.rejectionFuel s1 with
    | none => none
    | some (c1, s2) =>
      match sampleBaseWithL sep l ChallengerState.rejectionFuel s2 with
      | none => none
      | some (c2, s3) => some (⟨c0, c1, c2⟩, s3)

/-- The value a failed `sampleBits` returns: no index or proof-of-work check accepts it. -/
def poison : ℕ := 2 ^ 64

/-- The log-strict challenger. -/
def strictLog : Challenger (Option ChallengerState) Goldilocks GoldilocksExt3 Digest where
  observe s o := s.map fun s => s.observe3 o
  sampleExt s := match s with
    | none => (0, none)
    | some s => match sampleExt3L sep l s with
      | some r => (r.1, some r.2)
      | none => (0, none)
  sampleBits s bits := match s with
    | none => (poison, none)
    | some s => match sampleWordL sep l s with
      | some r => (r.1.toNat % 2 ^ bits, some r.2)
      | none => (poison, none)
  ok s := s.isSome

@[simp] theorem strictLog_none_observe (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (strictLog sep l).observe none o = none := rfl

@[simp] theorem strictLog_none_sampleExt : ((strictLog sep l).sampleExt none).2 = none := rfl

@[simp] theorem strictLog_none_sampleBits (bits : ℕ) :
    (strictLog sep l).sampleBits none bits = (poison, none) := rfl

@[simp] theorem strictLog_ok_none : (strictLog sep l).ok none = false := rfl

theorem strictLog_ok (s : Option ChallengerState) : (strictLog sep l).ok s = s.isSome := rfl

/-! ### Agreement with the byte challenger -/

variable {sep l}

theorem sampleByteL_of_output_nil {s : ChallengerState} (hs : s.output = []) {d : Digest}
    (hd : hashL sep l s.input = some d) : sampleByteL sep l s = some (afterHash d.toBytes) := by
  unfold sampleByteL afterHash
  rw [hs]
  dsimp only
  rw [hd]
  dsimp only
  rcases d.toBytes.toList.reverse with _ | ⟨b, o⟩ <;> rfl

theorem sampleByteL_of_output_cons {s : ChallengerState} {b : UInt8} {rest : List UInt8}
    (hs : s.output = b :: rest) : sampleByteL sep l s = some (b, { s with output := rest }) := by
  unfold sampleByteL
  rw [hs]

variable {G : DomainSep.KeyedInput → Digest}

theorem sampleByteL_agree (hG : Agrees l G) {s : ChallengerState} {r : UInt8 × ChallengerState}
    (h : sampleByteL sep l s = some r) : ChallengerState.sampleByte (transcriptOf sep G) s = r := by
  rcases ho : s.output with _ | ⟨b, rest⟩
  · cases hd : hashL sep l s.input with
    | none =>
      unfold sampleByteL at h
      rw [ho] at h
      dsimp only at h
      rw [hd] at h
      cases h
    | some d =>
      rw [sampleByteL_of_output_nil ho hd] at h
      rw [sampleByte_of_output_nil sep G ho, hG _ _ hd]
      exact Option.some.inj h
  · rw [sampleByteL_of_output_cons ho] at h
    unfold ChallengerState.sampleByte
    rw [ho]
    exact Option.some.inj h

theorem sampleBytesL_agree (hG : Agrees l G) :
    ∀ (count : ℕ) (shift acc : UInt64) {s : ChallengerState} {r : UInt64 × ChallengerState},
      sampleBytesL sep l count shift acc s = some r →
        ChallengerState.sampleBytes (transcriptOf sep G) count shift acc s = r
  | 0, _, _, _, _, h => Option.some.inj h
  | count + 1, shift, acc, s, r, h => by
    unfold sampleBytesL at h
    rw [ChallengerState.sampleBytes]
    cases hb : sampleByteL sep l s with
    | none => rw [hb] at h; cases h
    | some p =>
      rw [hb] at h
      rw [sampleByteL_agree hG hb]
      exact sampleBytesL_agree hG count _ _ h

theorem sampleWordL_agree (hG : Agrees l G) {s : ChallengerState} {r : UInt64 × ChallengerState}
    (h : sampleWordL sep l s = some r) : ChallengerState.sampleWord (transcriptOf sep G) s = r :=
  sampleBytesL_agree hG 8 0 0 h

theorem sampleBaseWithL_agree (hG : Agrees l G) :
    ∀ (n : ℕ) {s : ChallengerState} {r : Goldilocks × ChallengerState},
      sampleBaseWithL sep l n s = some r →
        ChallengerState.sampleBaseWith (transcriptOf sep G) n s = some r
  | 0, _, _, h => by cases h
  | n + 1, s, r, h => by
    unfold sampleBaseWithL at h
    rw [ChallengerState.sampleBaseWith]
    by_cases hs : s.exhausted = true
    · simp [hs] at h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hw : sampleWordL sep l s with
      | none => rw [hw] at h; cases h
      | some w =>
        rw [hw] at h
        rw [sampleWordL_agree hG hw]
        dsimp only at h ⊢
        cases ha : Goldilocks.ofCanonical? w.1 with
        | none =>
          rw [ha] at h
          exact sampleBaseWithL_agree hG n h
        | some a =>
          rw [ha] at h
          exact h

theorem sampleExt3L_agree (hG : Agrees l G) {s : ChallengerState}
    {r : GoldilocksExt3 × ChallengerState} (h : sampleExt3L sep l s = some r) :
    ChallengerState.sampleExt3? (transcriptOf sep G) s = some r := by
  unfold sampleExt3L at h
  unfold ChallengerState.sampleExt3? ChallengerState.sampleBase
  rcases h₁ : sampleBaseWithL sep l ChallengerState.rejectionFuel s with _ | ⟨c0, s1⟩
  · rw [h₁] at h; cases h
  rw [h₁] at h
  rw [sampleBaseWithL_agree hG _ h₁]
  dsimp only at h ⊢
  rcases h₂ : sampleBaseWithL sep l ChallengerState.rejectionFuel s1 with _ | ⟨c1, s2⟩
  · rw [h₂] at h; cases h
  rw [h₂] at h
  rw [sampleBaseWithL_agree hG _ h₂]
  dsimp only at h ⊢
  rcases h₃ : sampleBaseWithL sep l ChallengerState.rejectionFuel s2 with _ | ⟨c2, s3⟩
  · rw [h₃] at h; cases h
  rw [h₃] at h
  rw [sampleBaseWithL_agree hG _ h₃]
  exact h

theorem sampleWordL_exhausted {s : ChallengerState} {r : UInt64 × ChallengerState}
    (h : sampleWordL sep l s = some r) (hs : s.exhausted = false) : r.2.exhausted = false := by
  obtain ⟨G, hG⟩ := exists_agrees l
  rw [← sampleWordL_agree hG h]
  exact ChallengerUniform.sampleWord_exhausted _ hs

theorem sampleExt3L_exhausted {s : ChallengerState} {r : GoldilocksExt3 × ChallengerState}
    (h : sampleExt3L sep l s = some r) : r.2.exhausted = false := by
  obtain ⟨G, hG⟩ := exists_agrees l
  exact FailClosed.sampleExt3?_exhausted (transcriptOf sep G) (sampleExt3L_agree hG h)

theorem sampleExt3L_of_exhausted {s : ChallengerState} (hs : s.exhausted = true) :
    sampleExt3L sep l s = none := by
  unfold sampleExt3L
  rw [show ChallengerState.rejectionFuel = 255 + 1 from rfl, sampleBaseWithL]
  simp [hs]

/-! ### The states of the two challengers -/

/-- The state of the log-strict challenger that corresponds to a state of the byte challenger:
`none` if it is exhausted. -/
def toStrict (s : ChallengerState) : Option ChallengerState :=
  if s.exhausted then none else some s

theorem toStrict_of_not_exhausted {s : ChallengerState} (hs : s.exhausted = false) :
    toStrict s = some s := by
  simp [toStrict, hs]

theorem toStrict_of_exhausted {s : ChallengerState} (hs : s.exhausted = true) :
    toStrict s = none := by
  simp [toStrict, hs]

theorem isSome_toStrict (s : ChallengerState) : (toStrict s).isSome = !s.exhausted := by
  cases h : s.exhausted <;> simp [toStrict, h]

theorem observe3_exhausted (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (s.observe3 o).exhausted = s.exhausted := by
  cases o <;> rfl

theorem foldl_observe3_exhausted :
    ∀ (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) (s : ChallengerState),
      (obs.foldl ChallengerState.observe3 s).exhausted = s.exhausted
  | [], _ => rfl
  | o :: obs, s => (foldl_observe3_exhausted obs (s.observe3 o)).trans (observe3_exhausted s o)

variable (sep l)

theorem strictLog_observe_toStrict (s : ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (strictLog sep l).observe (toStrict s) o = toStrict (s.observe3 o) := by
  cases h : s.exhausted
  · rw [toStrict_of_not_exhausted h, toStrict_of_not_exhausted ((observe3_exhausted s o).trans h)]
    rfl
  · rw [toStrict_of_exhausted h, toStrict_of_exhausted ((observe3_exhausted s o).trans h)]
    rfl

theorem strictLog_observeAll_toStrict :
    ∀ (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) (s : ChallengerState),
      (strictLog sep l).observeAll (toStrict s) obs =
        toStrict (obs.foldl ChallengerState.observe3 s)
  | [], _ => rfl
  | o :: obs, s => by
    show (strictLog sep l).observeAll ((strictLog sep l).observe (toStrict s) o) obs = _
    rw [strictLog_observe_toStrict]
    exact strictLog_observeAll_toStrict obs (s.observe3 o)

@[simp] theorem strictLog_observe_some (s : ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (strictLog sep l).observe (some s) o = some (s.observe3 o) := rfl

theorem strictLog_sampleExt_of_some {s : ChallengerState} {r : GoldilocksExt3 × ChallengerState}
    (h : sampleExt3L sep l s = some r) : (strictLog sep l).sampleExt (some s) = (r.1, some r.2) := by
  show (match sampleExt3L sep l s with
    | some r => (r.1, some r.2)
    | none => (0, none)) = _
  rw [h]

theorem strictLog_sampleExt_of_none {s : ChallengerState} (h : sampleExt3L sep l s = none) :
    (strictLog sep l).sampleExt (some s) = (0, none) := by
  show (match sampleExt3L sep l s with
    | some r => (r.1, some r.2)
    | none => (0, none)) = _
  rw [h]

theorem strictLog_sampleBits_of_some {s : ChallengerState} {r : UInt64 × ChallengerState}
    (h : sampleWordL sep l s = some r) (bits : ℕ) :
    (strictLog sep l).sampleBits (some s) bits = (r.1.toNat % 2 ^ bits, some r.2) := by
  show (match sampleWordL sep l s with
    | some r => (r.1.toNat % 2 ^ bits, some r.2)
    | none => (poison, none)) = _
  rw [h]

/-- A passed witness check of the log-strict challenger leaves a state that is not `none`. -/
theorem strictLog_checkWitness_isSome {s : Option ChallengerState} {bits : ℕ} {w : Goldilocks}
    (h : ((strictLog sep l).checkWitness s bits w).1 = true) :
    ((strictLog sep l).checkWitness s bits w).2.isSome = true := by
  unfold Challenger.checkWitness at h ⊢
  split_ifs at h ⊢ with h₁ h₂
  · cases s with
    | none => simp [strictLog_ok] at h₁
    | some => rfl
  · exact (Bool.and_eq_true_iff.mp h).1

end Transcript

/-! ## The transcript, query by query -/

section TranscriptWalk

variable (sep : DomainSep)

theorem fqc_sampleBytes :
    ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState), count ≤ 32 →
      FQC (fun G => ChallengerState.sampleBytes (transcriptOf sep G) count shift acc s)
        (if count ≤ s.output.length then 0 else 1)
        (fun l v => sampleBytesL sep l count shift acc s = some v)
  | 0, _, acc, s, _ =>
    (((FQC.const (acc, s)).congr fun _ => rfl).imp fun _ _ h => by
      rw [← h]; rfl).mono (Nat.zero_le _)
  | count + 1, shift, acc, s, hc => by
    rcases ho : s.output with _ | ⟨b, rest⟩
    · have hW : ∀ d : Digest, FQC (fun G => ChallengerState.sampleBytes (transcriptOf sep G) count
          (shift + 8) (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift))
          (afterHash d.toBytes).2) 0
          (fun l v => sampleBytesL sep l count (shift + 8)
            (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2 =
              some v) := fun d => by
        have := fqc_sampleBytes count (shift + 8)
          (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2
          (by omega)
        rw [afterHash_output_length] at this
        simp only [show count ≤ 31 from by omega, ↓reduceIte] at this
        exact this
      refine (FQC.bind' (FQC.query ((HashCall.transcript s.input).input sep)) hW (fun G => ?_)
        (by simp)).imp ?_
      · show _ = ChallengerState.sampleBytes _ (count + 1) shift acc s
        rw [ChallengerState.sampleBytes, sampleByte_of_output_nil sep G ho]
      · rintro l v ⟨d, hd, h⟩
        rw [sampleBytesL, sampleByteL_of_output_nil ho hd]
        exact h
    · have h := fqc_sampleBytes count (shift + 8) (acc ||| (b.toUInt64 <<< shift))
        { s with output := rest } (by omega)
      refine ((h.congr fun G => ?_).imp fun l v hv => ?_).mono ?_
      · rw [ChallengerState.sampleBytes]
        unfold ChallengerState.sampleByte
        rw [ho]
      · rw [sampleBytesL, sampleByteL_of_output_cons ho]
        exact hv
      · simp only [List.length_cons]
        split_ifs <;> omega

theorem fqc_sampleWord (s : ChallengerState) :
    FQC (fun G => ChallengerState.sampleWord (transcriptOf sep G) s) 1
      (fun l v => sampleWordL sep l s = some v) :=
  (fqc_sampleBytes sep 8 0 0 s (by omega)).mono (by split_ifs <;> omega)

theorem fqc_sampleBaseWith :
    ∀ (n : ℕ) (s : ChallengerState),
      FQC (fun G => ChallengerState.sampleBaseWith (transcriptOf sep G) n s) n
        (fun l v => sampleBaseWithL sep l n s = v)
  | 0, s => ((FQC.const none).congr fun _ => rfl).imp fun _ _ h => by
    rw [sampleBaseWithL]; exact h
  | n + 1, s => by
    by_cases hs : s.exhausted = true
    · refine (((FQC.const none).congr fun G => ?_).imp fun l v h => ?_).mono (Nat.zero_le _)
      · rw [ChallengerState.sampleBaseWith]
        simp only [hs, ↓reduceIte]
      · rw [sampleBaseWithL]
        simp only [hs, ↓reduceIte]
        exact h
    · refine (FQC.bind' (fqc_sampleWord sep s) (m := n)
        (W := fun p G => match Goldilocks.ofCanonical? p.1 with
          | some a => some (a, p.2)
          | none => ChallengerState.sampleBaseWith (transcriptOf sep G) n p.2)
        (PW := fun p l v => (match Goldilocks.ofCanonical? p.1 with
          | some a => some (a, p.2)
          | none => sampleBaseWithL sep l n p.2) = v)
        (fun p => ?_) (fun G => ?_) (by omega)).imp ?_
      · rcases Goldilocks.ofCanonical? p.1 with _ | a
        · exact fqc_sampleBaseWith n p.2
        · exact ((FQC.const _).congr fun _ => rfl).mono (Nat.zero_le _)
      · rw [ChallengerState.sampleBaseWith]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl
      · rintro l v ⟨p, hp, h⟩
        rw [sampleBaseWithL]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [hp]
        exact h

theorem fqc_sampleExt3? (s : ChallengerState) :
    FQC (fun G => ChallengerState.sampleExt3? (transcriptOf sep G) s) extSampleQueries
      (fun l v => sampleExt3L sep l s = v) := by
  have h := FQC.optBind (fqc_sampleBaseWith sep ChallengerState.rejectionFuel s) fun p =>
    FQC.optBind (fqc_sampleBaseWith sep ChallengerState.rejectionFuel p.2) fun q =>
      FQC.optBind (fqc_sampleBaseWith sep ChallengerState.rejectionFuel q.2) fun r =>
        FQC.const (some ((⟨p.1, q.1, r.1⟩ : GoldilocksExt3), r.2))
  refine ((h.congr fun G => ?_).imp fun l v hv => ?_).mono (by unfold extSampleQueries; omega)
  · unfold ChallengerState.sampleExt3? ChallengerState.sampleBase
    rcases ChallengerState.sampleBaseWith (transcriptOf sep G) ChallengerState.rejectionFuel s with _ | ⟨c0, s1⟩
    · rfl
    · dsimp only
      rcases ChallengerState.sampleBaseWith (transcriptOf sep G) ChallengerState.rejectionFuel s1 with _ | ⟨c1, s2⟩
      · rfl
      · dsimp only
        rcases ChallengerState.sampleBaseWith (transcriptOf sep G) ChallengerState.rejectionFuel s2 with _ | ⟨c2, s3⟩
        · rfl
        · rfl
  · rw [← hv]
    unfold sampleExt3L
    rcases sampleBaseWithL sep l ChallengerState.rejectionFuel s with _ | ⟨c0, s1⟩
    · rfl
    · dsimp only
      rcases sampleBaseWithL sep l ChallengerState.rejectionFuel s1 with _ | ⟨c1, s2⟩
      · rfl
      · dsimp only
        rcases sampleBaseWithL sep l ChallengerState.rejectionFuel s2 with _ | ⟨c2, s3⟩
        · rfl
        · rfl

theorem fqc_sampleExt (s : ChallengerState) :
    FQC (fun G => (challengerOf sep G).sampleExt s) extSampleQueries
      (fun l v => (strictLog sep l).sampleExt (toStrict s) = (v.1, toStrict v.2)) := by
  refine (((fqc_sampleExt3? sep s).map fun o => match o with
    | some res => res
    | none => (0, { s with output := [], exhausted := true })).congr fun G => ?_).imp ?_
  · show _ = ChallengerState.sampleExt3 _ s
    unfold ChallengerState.sampleExt3
    rcases ChallengerState.sampleExt3? (transcriptOf sep G) s with _ | _ <;> rfl
  · rintro l v ⟨o, rfl, rfl⟩
    cases hs : s.exhausted
    · rw [toStrict_of_not_exhausted hs]
      rcases he : sampleExt3L sep l s with _ | ⟨e, s'⟩
      · rw [strictLog_sampleExt_of_none sep l he]
        simp [toStrict]
      · rw [strictLog_sampleExt_of_some sep l he]
        rw [toStrict_of_not_exhausted (sampleExt3L_exhausted he)]
    · rw [toStrict_of_exhausted hs, sampleExt3L_of_exhausted hs]
      simp [toStrict]
      rfl

theorem fqc_sampleBits (s : ChallengerState) (bits : ℕ) :
    FQC (fun G => (challengerOf sep G).sampleBits s bits) 1
      (fun l v => s.exhausted = false → v.2.exhausted = false ∧
        (strictLog sep l).sampleBits (some s) bits = (v.1, some v.2)) :=
  (((fqc_sampleWord sep s).map fun p => (p.1.toNat % 2 ^ bits, p.2)).congr fun _ => rfl).imp
    fun l _ ⟨_, hw, hv⟩ hs => by
      subst hv
      exact ⟨sampleWordL_exhausted hw hs, strictLog_sampleBits_of_some sep l hw bits⟩

theorem fqc_checkWitness (s : ChallengerState) (bits : ℕ) (w : Goldilocks) :
    FQC (fun G => (challengerOf sep G).checkWitness s bits w) 1
      (fun l v => (strictLog sep l).checkWitness (toStrict s) bits w = (v.1, toStrict v.2)) := by
  by_cases h₁ : s.exhausted = true
  · refine (((FQC.const (false, s)).congr fun G => ?_).imp fun l v hv => ?_).mono (Nat.zero_le _)
    · simp [Challenger.checkWitness, challengerOf, challenger3With, h₁]
    · subst hv
      rw [toStrict_of_exhausted h₁]
      rfl
  · have h₁' : s.exhausted = false := by simpa using h₁
    by_cases h₂ : bits = 0
    · refine (((FQC.const (true, s)).congr fun G => ?_).imp fun l v hv => ?_).mono (Nat.zero_le _)
      · simp [Challenger.checkWitness, challengerOf, challenger3With, h₁, h₂]
      · subst hv
        rw [toStrict_of_not_exhausted h₁']
        simp [Challenger.checkWitness, strictLog_ok, h₂]
    · refine (((fqc_sampleBits sep (s.observe3 (.base w)) bits).map fun p =>
        ((!p.2.exhausted) && (p.1 == 0), p.2)).congr fun G => ?_).imp ?_
      · simp only [Challenger.checkWitness, challengerOf, challenger3With, h₁', h₂,
          Bool.not_false, ↓reduceIte]
        rfl
      · rintro l v ⟨p, hp, rfl⟩
        obtain ⟨hp₁, hp₂⟩ := hp ((observe3_exhausted s _).trans h₁')
        rw [toStrict_of_not_exhausted h₁']
        simp only [Challenger.checkWitness, strictLog_ok, Option.isSome_some, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, h₂, strictLog_observe_some, hp₂, hp₁,
          toStrict_of_not_exhausted hp₁, Bool.not_false, Bool.true_and]

theorem fqc_sampleIndices (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState),
      FQC (fun G => (challengerOf sep G).sampleIndices bits count s) count
        (fun l v => s.exhausted = false →
          (strictLog sep l).sampleIndices bits count (some s) = v)
  | 0, _ => ((FQC.const []).congr fun _ => rfl).imp fun _ _ h _ => h
  | count + 1, s =>
    FQC.bindQ (fqc_sampleBits sep s bits)
      (W := fun p G => p.1 :: (challengerOf sep G).sampleIndices bits count p.2)
      (fun p => (fqc_sampleIndices bits count p.2).map (List.cons p.1)) (fun _ => rfl)
      (by omega) fun l p _ hp ⟨_, hrest, hv⟩ hs => by
        obtain ⟨hp₁, hp₂⟩ := hp hs
        subst hv
        rw [Challenger.sampleIndices, hp₂]
        exact congrArg (List.cons p.1) (hrest hp₁)

theorem fqc_sampleExtMany :
    ∀ (k : ℕ) (s : ChallengerState),
      FQC (fun G => Fri.sampleExtMany (challengerOf sep G) k s) (k * extSampleQueries)
        (fun l v => Fri.sampleExtMany (strictLog sep l) k (toStrict s) = (v.1, toStrict v.2))
  | 0, _ => ((FQC.const ([], _)).congr fun _ => rfl).imp fun _ _ h => by subst h; rfl
  | k + 1, s =>
    FQC.bindQ (fqc_sampleExt sep s)
      (W := fun p G =>
        ((p.1 :: (Fri.sampleExtMany (challengerOf sep G) k p.2).1),
          (Fri.sampleExtMany (challengerOf sep G) k p.2).2))
      (fun p => (fqc_sampleExtMany k p.2).map fun q => (p.1 :: q.1, q.2)) (fun _ => rfl)
      (by rw [Nat.succ_mul]; omega) fun l p _ hp ⟨q, hq, hv⟩ => by
        subst hv
        simp only [FailClosed.sampleExtMany_succ, hp, hq]

theorem fqc_commitPhase (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks) :
    ∀ (rounds : ℕ) (s : ChallengerState),
      FQC (fun G => Fri.commitPhase (challengerOf sep G) bits commits wits rounds s)
        (rounds * (1 + extSampleQueries))
        (fun l v => Fri.commitPhase (strictLog sep l) bits commits wits rounds (toStrict s) =
          (v.1, v.2.1, toStrict v.2.2))
  | 0, s => (((FQC.const (#[], true, s)).congr fun _ => rfl).imp fun _ _ h => by
      subst h; rfl).mono (by simp)
  | i + 1, s =>
    FQC.bindQ (fqc_commitPhase bits commits wits i s) (m := 1 + extSampleQueries)
      (W := fun prev G =>
        let pow := (challengerOf sep G).checkWitness
          (prev.2.2.observe3 (.digest (commits.getD i default))) bits (wits.getD i 0)
        let beta := (challengerOf sep G).sampleExt pow.2
        (prev.1.push beta.1, prev.2.1 && pow.1, beta.2))
      (fun prev => FQC.bind'
        (fqc_checkWitness sep (prev.2.2.observe3 (.digest (commits.getD i default))) bits
          (wits.getD i 0))
        (W := fun pow G =>
          let beta := (challengerOf sep G).sampleExt pow.2
          (prev.1.push beta.1, prev.2.1 && pow.1, beta.2))
        (fun pow => (fqc_sampleExt sep pow.2).map fun beta =>
          (prev.1.push beta.1, prev.2.1 && pow.1, beta.2))
        (fun _ => rfl) le_rfl)
      (fun _ => rfl) (by rw [Nat.succ_mul])
      fun l prev _ hprev h => by
        obtain ⟨pow, hpow, beta, hbeta, hv⟩ := h
        subst hv
        rw [Fri.commitPhase]
        simp only [hprev, strictLog_observe_toStrict, hpow, hbeta]

theorem fqc_tensorScheduleSample (s : ChallengerState) (mw mo : ℕ) :
    FQC (fun G => TensorSchedule.sample (challengerOf sep G) s mw mo)
      ((tensorNumChallenges mw + tensorNumChallenges mo) * extSampleQueries)
      (fun l v => TensorSchedule.sample (strictLog sep l) (toStrict s) mw mo =
        (v.1, toStrict v.2)) :=
  FQC.bindQ (fqc_sampleExtMany sep (tensorNumChallenges mw) s)
    (m := tensorNumChallenges mo * extSampleQueries)
    (W := fun p G =>
      let q := Fri.sampleExtMany (challengerOf sep G) (tensorNumChallenges mo) p.2
      (({ colChallenges := p.1.toArray
          openChallenges := q.1.toArray
          colWeights := tensorWeights p.1.toArray mw
          openWeights := tensorWeights q.1.toArray mo } : TensorSchedule GoldilocksExt3),
        q.2))
    (fun p => (fqc_sampleExtMany sep _ p.2).map fun q =>
      (({ colChallenges := p.1.toArray
          openChallenges := q.1.toArray
          colWeights := tensorWeights p.1.toArray mw
          openWeights := tensorWeights q.1.toArray mo } : TensorSchedule GoldilocksExt3),
        q.2))
    (fun _ => rfl) (by rw [Nat.add_mul]) fun l p _ hp ⟨q, hq, hv⟩ => by
      subst hv
      simp only [FailClosed.tensorScheduleSample_eq, hp, hq]

variable {InputProof CommitProof : Type}

theorem fqc_tailAfterSchedule (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × ChallengerState) :
    FQC (fun G => tailAfterSchedule (challengerOf sep G) params shape proof rounds finalMsg sched)
      (rounds * (1 + extSampleQueries) + 1 + params.numQueries)
      (fun l v => FailClosed.ChalAgree v
        (tailAfterSchedule (strictLog sep l) params shape proof rounds finalMsg
          (sched.1, toStrict sched.2))) := by
  refine FQC.bindQ
    (fqc_commitPhase sep params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
      rounds sched.2)
    (W := fun commit G =>
      let pow := (challengerOf sep G).checkWitness
        ((challengerOf sep G).observeAll commit.2.2 finalMsg) params.queryPowBits
        proof.queryPowWitness
      ({ schedule := sched.1
         betas := commit.1
         powOk := commit.2.1 && pow.1
         indices := ((challengerOf sep G).sampleIndices (logMaxHeight params.logBlowup shape)
           params.numQueries pow.2).toArray } : TensorChallenges GoldilocksExt3))
    (fun commit => FQC.bind'
      (fqc_checkWitness sep (finalMsg.foldl ChallengerState.observe3 commit.2.2)
        params.queryPowBits proof.queryPowWitness)
      (W := fun pow G =>
        ({ schedule := sched.1
           betas := commit.1
           powOk := commit.2.1 && pow.1
           indices := ((challengerOf sep G).sampleIndices (logMaxHeight params.logBlowup shape)
             params.numQueries pow.2).toArray } : TensorChallenges GoldilocksExt3))
      (fun pow => (fqc_sampleIndices sep (logMaxHeight params.logBlowup shape) params.numQueries
        pow.2).map fun idx =>
          ({ schedule := sched.1
             betas := commit.1
             powOk := commit.2.1 && pow.1
             indices := idx.toArray } : TensorChallenges GoldilocksExt3))
      (fun _ => rfl) le_rfl)
    (fun _ => rfl) (m := 1 + params.numQueries) (by omega) ?_
  rintro l commit _ hc ⟨pow, hp, idx, hidx, rfl⟩
  have ht : tailAfterSchedule (strictLog sep l) params shape proof rounds finalMsg
      (sched.1, toStrict sched.2) =
      { schedule := sched.1
        betas := commit.1
        powOk := commit.2.1 && pow.1
        indices := ((strictLog sep l).sampleIndices (logMaxHeight params.logBlowup shape)
          params.numQueries (toStrict pow.2)).toArray } := by
    simp only [tailAfterSchedule, hc, strictLog_observeAll_toStrict, hp]
  rw [ht]
  refine ⟨rfl, fun hok => ?_⟩
  have hpow : pow.1 = true := (Bool.and_eq_true_iff.mp hok).2
  have h₁ := strictLog_checkWitness_isSome sep l (s := toStrict (finalMsg.foldl
    ChallengerState.observe3 commit.2.2)) (bits := params.queryPowBits)
    (w := proof.queryPowWitness) (by rw [hp]; exact hpow)
  rw [hp, isSome_toStrict] at h₁
  have hx : pow.2.exhausted = false := by simpa using h₁
  rw [toStrict_of_not_exhausted hx, hidx hx]

theorem fqc_transcriptTailTensor (s : ChallengerState) (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    FQC (fun G => transcriptTailTensor (challengerOf sep G) s params shape proof)
      (tailQueries (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
        (numRounds params shape) params.numQueries)
      (fun l v => FailClosed.ChalAgree v
        (transcriptTailTensor (strictLog sep l) (toStrict s) params shape proof)) :=
  FQC.bindQ (fqc_tensorScheduleSample sep s _ _)
    (W := fun sched G => tailAfterSchedule (challengerOf sep G) params shape proof
      (numRounds params shape) (finalMessage (numRounds params shape) proof.finalPoly) sched)
    (fun sched => fqc_tailAfterSchedule sep params shape proof _ _ sched)
    (fun _ => rfl) le_rfl fun l _ _ hs hv => by
      rw [transcriptTailTensor_eq, hs]
      exact hv

theorem fqc_transcriptTailTensorMulti (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    FQC (fun G => transcriptTailTensorMulti (challengerOf sep G) s params shape arities proof)
      (tailQueries (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
        arities.length params.numQueries)
      (fun l v => FailClosed.ChalAgree v
        (transcriptTailTensorMulti (strictLog sep l) (toStrict s) params shape arities proof)) :=
  FQC.bindQ (fqc_tensorScheduleSample sep s _ _)
    (W := fun sched G => tailAfterSchedule (challengerOf sep G) params shape proof
      arities.length (finalMessageMulti arities proof.finalPoly) sched)
    (fun sched => fqc_tailAfterSchedule sep params shape proof _ _ sched)
    (fun _ => rfl) le_rfl fun l _ _ hs hv => by
      rw [transcriptTailTensorMulti_eq, hs]
      exact hv

end TranscriptWalk

/-! ## The verifier, query by query -/

section Verifier

variable (sep : DomainSep)

theorem fqc_verifyFromTensor (s : ChallengerState) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    FQC (fun G => verifyFromTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) s params shape commitments points
        values proof)
      (friByteQueries params.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyFromTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict s) params shape commitments
        points values proof = v) := by
  by_cases hs : shapeOk (F := Goldilocks) params shape commitments points values proof = true
  · have hn := logMaxHeight_le_of_shapeOk hs
    refine FQC.bindQ (fqc_transcriptTailTensor sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape proof)
      (W := fun ch G => shapeOk (F := Goldilocks) params shape commitments points values proof &&
        verifyWithTensor (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
          params shape commitments points values proof ch)
      (fun ch => (FQC.ofBQC (qc_verifyWithTensor sep params shape commitments points values proof
        ch)).map fun b => shapeOk (F := Goldilocks) params shape commitments points values proof && b)
      (fun _ => rfl) ?_ fun l ch v hch h G hG => ?_
    · exact bound_le_friByteQueries hk ((Nat.sub_le _ _).trans hn) hlen hn
    · obtain ⟨b, hb, rfl⟩ := h
      unfold verifyFromTensor transcriptFromTensor
      have e := FailClosed.ChalAgree.verifyWithTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) hch params shape commitments points values proof
      rw [strictLog_observeAll_toStrict]
      exact congrArg (_ && ·) (e.symm.trans (hb G hG))
  · have hs' : shapeOk (F := Goldilocks) params shape commitments points values proof = false := by
      simpa using hs
    refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
    · show false = (shapeOk (F := Goldilocks) params shape commitments points values proof && _)
      rw [hs', Bool.false_and]
    · subst hv
      unfold verifyFromTensor
      exact (congrArg (· && _) hs').trans (Bool.false_and _)

theorem fqc_verifyFromTensorMultiArity (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    FQC (fun G => verifyFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) s params shape commitments points
        values proof)
      (friByteQueries params.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict s) params shape commitments
        points values proof = v) := by
  by_cases hs : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
      commitments points values proof = true
  · obtain ⟨hn, hr⟩ := logMaxHeight_le_of_shapeOkMultiArity hs
    refine FQC.bindQ (fqc_transcriptTailTensorMulti sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape
      (scheduleOfShape params shape) proof)
      (W := fun ch G => shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params
        shape commitments points values proof &&
        verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
          params shape (scheduleOfShape params shape) commitments points values proof ch)
      (fun ch => (FQC.ofBQC (qc_verifyWithTensorMulti sep params shape
        (scheduleOfShape params shape) commitments points values proof ch)).map fun b =>
          shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
            commitments points values proof && b)
      (fun _ => rfl) ?_ fun l ch v hch h G hG => ?_
    · exact bound_le_friByteQueries hk (hr.trans hn) hlen hn
    · obtain ⟨b, hb, rfl⟩ := h
      unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule transcriptFromTensorMulti
      have e := FailClosed.ChalAgree.verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) hch params shape (scheduleOfShape params shape)
        commitments points values proof
      rw [strictLog_observeAll_toStrict]
      exact congrArg (_ && ·) (e.symm.trans (hb G hG))
  · have hs' : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
        commitments points values proof = false := by
      simpa using hs
    refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
    · show false = (shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
        commitments points values proof && _)
      rw [hs', Bool.false_and]
    · subst hv
      unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule
      exact (congrArg (· && _) hs').trans (Bool.false_and _)

theorem fqc_mainChallenges (s : ChallengerState) (proof : PProof) :
    FQC (fun G => mainChallenges (challengerOf sep G) s proof) (2 * extSampleQueries)
      (fun l v => mainChallenges (strictLog sep l) (toStrict s) proof =
        { alpha := v.alpha, zeta := v.zeta, state := toStrict v.state }) :=
  FQC.bindQ
    (fqc_sampleExt sep ((secondMessage (F := Goldilocks) proof).foldl ChallengerState.observe3 s))
    (m := extSampleQueries)
    (W := fun alpha G =>
      let zeta := (challengerOf sep G).sampleExt (alpha.2.observe3 (.digest proof.quotientCommit))
      ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
        Challenges ChallengerState GoldilocksExt3))
    (fun alpha => (fqc_sampleExt sep (alpha.2.observe3 (.digest proof.quotientCommit))).map
      fun zeta => ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
        Challenges ChallengerState GoldilocksExt3))
    (fun _ => rfl) (by omega) fun l alpha v ha h => by
      obtain ⟨zeta, hz, rfl⟩ := h
      simp only [mainChallenges, strictLog_observeAll_toStrict, ha, strictLog_observe_toStrict, hz]

theorem fqc_lookupChallenges (s : ChallengerState) :
    FQC (fun G => lookupChallenges (challengerOf sep G) s) (2 * extSampleQueries)
      (fun l v => lookupChallenges (strictLog sep l) (toStrict s) = (v.1, v.2.1, toStrict v.2.2)) :=
  FQC.bindQ (fqc_sampleExt sep s) (m := extSampleQueries)
    (W := fun beta G =>
      let gamma := (challengerOf sep G).sampleExt (beta.2.observe3 (.ext beta.1))
      (beta.1, gamma.1, gamma.2.observe3 (.ext gamma.1)))
    (fun beta => (fqc_sampleExt sep (beta.2.observe3 (.ext beta.1))).map fun gamma =>
      (beta.1, gamma.1, gamma.2.observe3 (.ext gamma.1)))
    (fun _ => rfl) (by omega) fun l beta v hb h => by
      obtain ⟨gamma, hg, rfl⟩ := h
      simp only [lookupChallenges, hb, strictLog_observe_toStrict, hg]

theorem fqc_checkAfterChallengesPinned (multiArity : Bool) (sys : System Goldilocks Digest)
    (proof : PProof) (s : ChallengerState) (beta gamma acc z0 : GoldilocksExt3)
    (pins : Array (Array GoldilocksExt3)) :
    FQC (fun G => checkAfterChallengesPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc z0 pins)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → checkAfterChallengesPinned multiArity
        (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys
        proof (toStrict s) beta gamma acc z0 pins = v) := by
  refine FQC.bindQ (fqc_mainChallenges sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
          && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
        && (if multiArity then
              verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
                (openingClaimsPinned sys proof ch.zeta z0 pins) proof.openingProof
            else
              verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
                (openingClaimsPinned sys proof ch.zeta z0 pins) proof.openingProof)
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta)
    (PW := fun ch l v => ∀ G, Agrees l G →
      ((zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
          && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
        && (if multiArity then
              verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict ch.state) sys.fri
                (openingClaimsPinned sys proof ch.zeta z0 pins) proof.openingProof
            else
              verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict ch.state) sys.fri
                (openingClaimsPinned sys proof ch.zeta z0 pins) proof.openingProof)
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta) = v)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesPinned; rfl) le_rfl ?_
  · by_cases hz : (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
        && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))) = true
    · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
      have hlen := length_claimShape_openingClaimsPinned sys proof ch.zeta z0 pins
      cases multiArity
      · have hv := (fqc_verifyFromTensor sep ch.state sys.fri
          (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))
          ((openingClaimsPinned sys proof ch.zeta z0 pins).map (·.commitment))
          (claimPoints (openingClaimsPinned sys proof ch.zeta z0 pins))
          (claimValues (openingClaimsPinned sys proof ch.zeta z0 pins)) proof.openingProof hk
          hlen).map fun v =>
            (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
              && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
            && (widthsUniform (openingClaimsPinned sys proof ch.zeta z0 pins) && v)
            && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
        refine FQC.imp (FQC.congr hv fun _ => rfl) fun l v h G hG => ?_
        obtain ⟨b, hb, rfl⟩ := h
        simp only [Bool.false_eq_true, ↓reduceIte, verifyClaimsFromTensor, hb G hG]
      · have hv := (fqc_verifyFromTensorMultiArity sep ch.state sys.fri
          (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))
          ((openingClaimsPinned sys proof ch.zeta z0 pins).map (·.commitment))
          (claimPoints (openingClaimsPinned sys proof ch.zeta z0 pins))
          (claimValues (openingClaimsPinned sys proof ch.zeta z0 pins)) proof.openingProof hk
          hlen).map fun v =>
            (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
              && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
            && (widthsUniform (openingClaimsPinned sys proof ch.zeta z0 pins) && v)
            && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
        refine FQC.imp (FQC.congr hv fun _ => rfl) fun l v h G hG => ?_
        obtain ⟨b, hb, rfl⟩ := h
        simp only [↓reduceIte, verifyClaimsFromTensorMultiArity, hb G hG]
    · have hz' : (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
          && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))) =
          false := by
        simpa using hz
      refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
      · rw [hz', Bool.false_and, Bool.false_and]
      · subst hv
        rw [hz', Bool.false_and, Bool.false_and]
  · intro l ch v hch h G hG
    unfold checkAfterChallengesPinned
    erw [hch]
    exact h G hG

theorem fqc_shardOkPinnedWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (multiArity : Bool) (sys : System Goldilocks Digest)
    (s : ChallengerState) (beta gamma z0 : GoldilocksExt3) (shard : ℕ)
    (header : ShardHeader Goldilocks Digest) (pins : Array (Array GoldilocksExt3))
    (proof : PProof) :
    FQC (fun G => shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma z0 shard header
        pins proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict s) beta gamma z0 shard
        header pins proof = v) :=
  ((fqc_checkAfterChallengesPinned sep multiArity sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2 z0 pins).map fun v =>
      shapeOkWith qlog sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr (fun _ => rfl)
    |>.imp fun l v h G hG => by
      obtain ⟨b, hb, rfl⟩ := h
      simp only [shardOkPinnedWith, strictLog_observe_toStrict, hb G hG]
      rfl

theorem fqc_shardOkPinned (multiArity : Bool) (sys : System Goldilocks Digest)
    (s : ChallengerState) (beta gamma z0 : GoldilocksExt3) (shard : ℕ)
    (header : ShardHeader Goldilocks Digest) (pins : Array (Array GoldilocksExt3))
    (proof : PProof) :
    FQC (fun G => shardOkPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma z0 shard header
        pins proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict s) beta gamma z0 shard
        header pins proof = v) :=
  fqc_shardOkPinnedWith (qlog := Stark.quotientLog) (multiArity := multiArity) (sys := sys) (s := s)
    (beta := beta) (gamma := gamma) (z0 := z0) (shard := shard) (header := header) (pins := pins)
    (proof := proof) ..

/-- `fqc_verifyBatchPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem fqc_verifyBatchPinnedWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (multiArity : Bool) (init : ChallengerState)
    (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    FQC (fun G => verifyBatchPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys pb)
      (3 * extSampleQueries +
        pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys pb = v) := by
  refine FQC.bindQ (fqc_sampleExt sep
      ((batchFirstMessage sys pb.batch.preamble).foldl ChallengerState.observe3 init))
    (m := 2 * extSampleQueries +
      pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun z0 G =>
      ((pb.batch.preamble.headers.size != 0
          && pb.batch.preamble.headers.size == pb.batch.proofs.size)
          && pinsOk sys pb.batch.preamble pb.pinned) &&
        ((messagesAccumulator
            (lookupChallenges (challengerOf sep G)
              ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).1
            (lookupChallenges (challengerOf sep G)
              ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.1
            (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
            shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
              (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.2
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).1
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.1
              z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
          && pb.batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).1
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
            == 0))
    (PW := fun z0 l v => ∃ lc : GoldilocksExt3 × GoldilocksExt3 × ChallengerState,
      lookupChallenges (strictLog sep l)
          (toStrict ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)) =
        (lc.1, lc.2.1, toStrict lc.2.2) ∧
      ∀ G, Agrees l G →
        (((pb.batch.preamble.headers.size != 0
            && pb.batch.preamble.headers.size == pb.batch.proofs.size)
            && pinsOk sys pb.batch.preamble pb.pinned) &&
          ((messagesAccumulator lc.1 lc.2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
              shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict lc.2.2) lc.1
                lc.2.1 z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator lc.1 lc.2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)) = v)
    (fun z0 => ?_) (fun G => by unfold verifyBatchPinnedWith; rfl) (by omega) ?_
  · refine FQC.bindQ (fqc_lookupChallenges sep
        ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2))
      (m := pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (W := fun lc G =>
        ((pb.batch.preamble.headers.size != 0
            && pb.batch.preamble.headers.size == pb.batch.proofs.size)
            && pinsOk sys pb.batch.preamble pb.pinned) &&
          ((messagesAccumulator lc.1 lc.2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
              shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1
                z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator lc.1 lc.2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0))
      (PW := fun lc l v => ∀ G, Agrees l G →
        (((pb.batch.preamble.headers.size != 0
            && pb.batch.preamble.headers.size == pb.batch.proofs.size)
            && pinsOk sys pb.batch.preamble pb.pinned) &&
          ((messagesAccumulator lc.1 lc.2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
              shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict lc.2.2) lc.1
                lc.2.1 z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator lc.1 lc.2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)) = v)
      (fun lc => ?_) (fun G => by dsimp only) le_rfl fun l lc v hlc h => by exact ⟨lc, hlc, h⟩
    have hl := FQC.listAll (m := byteShardQueries sys.fri.numQueries)
      (fun G (x : (ShardHeader Goldilocks Digest × PProof) × ℕ) =>
        shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 z0.1 x.2
          x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
      (fun l G x =>
        shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1
          z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
      ((pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx)
      (fun x _ => (fqc_shardOkPinnedWith (qlog := qlog)) sep multiArity sys lc.2.2 lc.1 lc.2.1 z0.1 x.2 x.1.1
        (pb.pinned.getD x.2 #[]) x.1.2)
    refine FQC.imp (((hl.map fun v =>
        ((pb.batch.preamble.headers.size != 0
            && pb.batch.preamble.headers.size == pb.batch.proofs.size)
            && pinsOk sys pb.batch.preamble pb.pinned) &&
          ((messagesAccumulator lc.1 lc.2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 && v
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator lc.1 lc.2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)).congr fun _ => rfl).mono ?_) fun l v h G hG => ?_
    · rw [List.length_zipIdx, List.length_zip, Array.length_toList, Array.length_toList]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)
    · obtain ⟨b, hb, rfl⟩ := h
      rw [hb G hG]
  · intro l z0 v hz0 h G hG
    obtain ⟨lc, hlc, hv⟩ := h
    rw [← hv G hG]
    simp only [verifyBatchPinnedWith, strictLog_observeAll_toStrict, hz0, hlc]
    rfl

/-- **The pinned verifier, query by query**: every run from a log back to itself gives the
verdict of the verifier with the log-strict challenger, from the state `toStrict init`, against
every oracle agreeing with the log. -/
theorem fqc_verifyBatchPinned (multiArity : Bool) (init : ChallengerState)
    (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    FQC (fun G => verifyBatchPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys pb)
      (3 * extSampleQueries +
        pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys pb = v) :=
  fqc_verifyBatchPinnedWith (qlog := Stark.quotientLog) (multiArity := multiArity) (init := init)
    (sys := sys) (pb := pb) ..

end Verifier

/-! ## The pinned byte-level check -/

section Check

/-- `StrictAccepts`, with the shape check `shapeOkWith qlog`. -/
def StrictAcceptsWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ)
    (P : Stark.Profile) (key : Wire.Key) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (pb : Wire.PinnedBatch) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.pinnedPreambleChecks sys pb.batch &&
      Stark.verifyBatchPinnedWith qlog P.multiArity (prunedMmcs (baseHasherOf .v6Batch G))
        (prunedMmcs (ext3HasherOf .v6Batch G)) (strictLog .v6Batch l) (some (v6BatchInit key)) sys
        pb)
      = true

/-- Acceptance of the pinned byte-level check with the log-strict challenger, against every oracle
agreeing with the log for the Merkle hashes. -/
def StrictAccepts (P : Stark.Profile) (key : Wire.Key) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (pb : Wire.PinnedBatch) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.pinnedPreambleChecks sys pb.batch &&
      Stark.verifyBatchPinned P.multiArity (prunedMmcs (baseHasherOf .v6Batch G))
        (prunedMmcs (ext3HasherOf .v6Batch G)) (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb)
      = true

theorem v6BatchInit_exhausted (key : Key) : (v6BatchInit key).exhausted = false := by
  show ([observeNat 3, observeNat 2, .digest key.vkDigest].foldl ChallengerState.observe3
    (ChallengerState.new (v6Seed key.params))).exhausted = false
  rw [foldl_observe3_exhausted]
  rfl

theorem fqc_pinnedBatchCheckOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (pb : PinnedBatch) :
    FQC (fun G => P.pinnedBatchCheckOfWith qlog key sys G pb)
      (pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun l v => v = true → StrictAcceptsWith qlog P key sys l pb) := by
  by_cases h : P.pinnedPreambleChecks sys pb.batch = true
  · have hpre := h
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
    have hS : pb.batch.preamble.headers.size ≤ P.bounds.shards :=
      (Admissible.batchCoveredOk_sound hpre.1.1).shards
    refine ((((fqc_verifyBatchPinnedWith (qlog := qlog) .v6Batch P.multiArity (v6BatchInit key) sys pb).map
      fun v => P.pinnedPreambleChecks sys pb.batch && v).congr fun G => rfl).imp ?_).mono ?_
    · rintro l v ⟨b, hb, rfl⟩ hv G hG
      rw [toStrict_of_not_exhausted (v6BatchInit_exhausted key)] at hb
      rw [hb G hG]
      exact hv
    · unfold pinnedBatchQueries
      gcongr
  · refine (((FQC.const false).congr fun G => ?_).imp fun l v hv hv' => ?_).mono (Nat.zero_le _)
    · simp [Profile.pinnedBatchCheckOfWith, h]
    · subst hv
      cases hv'

theorem fqc_pinnedBatchCheckOf (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (pb : PinnedBatch) :
    FQC (fun G => P.pinnedBatchCheckOf key sys G pb)
      (pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun l v => v = true → StrictAccepts P key sys l pb) :=
  fqc_pinnedBatchCheckOfWith (qlog := Stark.quotientLog) (P := P) (key := key) (sys := sys)
    (pb := pb) ..

/-- `exists_faithful`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem exists_faithfulWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ∃ verifyM : PinnedBatch → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ pb l, Outcome (verifyM pb) l true l → StrictAcceptsWith qlog P key sys l pb := by
  choose c hc hrun hpost using fun pb => (fqc_pinnedBatchCheckOfWith (qlog := qlog)) P key sys pb
  exact ⟨c, ⟨fun pb G => hrun pb G, hc⟩, fun pb l h => hpost pb l true h rfl⟩

/-- **The faithful computation of the pinned byte-level check.** A computation of
`Profile.pinnedBatchCheckOf` with at most `pinnedBatchQueries q S` queries, every accepting run of
which from a log `l` back to `l` makes the verifier accept with the log-strict challenger
`strictLog .v6Batch l` against every oracle agreeing with `l`. -/
theorem exists_faithful (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ∃ verifyM : PinnedBatch → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ pb l, Outcome (verifyM pb) l true l → StrictAccepts P key sys l pb :=
  exists_faithfulWith (qlog := Stark.quotientLog) (P := P) (key := key) (sys := sys) ..

end Check

/-! ## Fail-closed -/

section FailClosed

variable {σ : Type}

/-- The challenger keeps the state `none`, samples `poison` from it and is not `ok` in it. -/
structure NoneAbsorbing (C : Challenger (Option σ) Goldilocks GoldilocksExt3 Digest) : Prop where
  observe_none : ∀ o, C.observe none o = none
  sampleExt_none : (C.sampleExt none).2 = none
  sampleBits_none : ∀ bits, C.sampleBits none bits = (poison, none)
  ok_none : C.ok none = false

theorem noneAbsorbing_strictLog (sep : DomainSep) (l : Log ByteAns) :
    NoneAbsorbing (strictLog sep l) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, rfl⟩

namespace NoneAbsorbing

variable {C : Challenger (Option σ) Goldilocks GoldilocksExt3 Digest} (hC : NoneAbsorbing C)
include hC

theorem observeAll_none :
    ∀ obs : List (Observation Goldilocks GoldilocksExt3 Digest), C.observeAll none obs = none
  | [] => rfl
  | o :: obs => by
    show C.observeAll (C.observe none o) obs = none
    rw [hC.observe_none]
    exact observeAll_none obs

theorem checkWitness_none (bits : ℕ) (w : Goldilocks) : C.checkWitness none bits w = (false, none) := by
  simp [Challenger.checkWitness, hC.ok_none]

theorem sampleExtMany_none : ∀ k : ℕ, (sampleExtMany C k none).2 = none
  | 0 => rfl
  | k + 1 => by
    rw [FailClosed.sampleExtMany_succ, hC.sampleExt_none]
    exact sampleExtMany_none k

/-- A `none` in a folding round is carried to the end of the commit phase. -/
theorem commitPhase_of_none (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks)
    (s : Option σ) {i : ℕ} (hi : (commitPhase C bits commits wits i s).2.2 = none) :
    ∀ j, i ≤ j → (commitPhase C bits commits wits j s).2.2 = none := by
  intro j hj
  induction hj with
  | refl => exact hi
  | step _ ih =>
    rw [Fri.commitPhase]
    simp only [ih, hC.observe_none, hC.checkWitness_none, hC.sampleExt_none]

theorem commitPhase_none (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks)
    (rounds : ℕ) : (commitPhase C bits commits wits rounds none).2.2 = none :=
  hC.commitPhase_of_none bits commits wits none rfl rounds (Nat.zero_le _)

/-- A `none` after round `i ≤ rounds` of the commit phase makes the proof-of-work checks of the
opening proof fail. -/
theorem tailAfterSchedule_of_none (params : FriParams) (shape : ClaimShape)
    {InputProof CommitProof : Type}
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × Option σ) {i : ℕ} (hi : i ≤ rounds)
    (hfail : (commitPhase C params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses i sched.2).2.2 = none) :
    (tailAfterSchedule C params shape proof rounds finalMsg sched).powOk = false := by
  have h := hC.commitPhase_of_none _ _ _ _ hfail rounds hi
  simp only [tailAfterSchedule, h, hC.observeAll_none, hC.checkWitness_none, Bool.and_false]

omit hC in
/-- A query index `poison` makes the opening proof reject, for trees of height below 64. -/
theorem verifyWithTensor_of_poison (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {ch : TensorChallenges GoldilocksExt3} {t : ℕ} (ht : t < params.numQueries)
    (hp : ch.indices.getD t 0 = poison) (hn : logMaxHeight params.logBlowup shape < 64) :
    verifyWithTensor iM fM params shape commitments points values proof ch = false := by
  have hall : (List.range params.numQueries).all
      (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)) =
        false := by
    rw [Bool.eq_false_iff]
    intro h
    have h₁ := List.all_eq_true.mp h t (List.mem_range.mpr ht)
    rw [hp, decide_eq_true_eq] at h₁
    have h₂ : 2 ^ logMaxHeight params.logBlowup shape ≤ poison :=
      Nat.pow_le_pow_right (by norm_num) hn.le
    exact absurd h₁ (not_lt.mpr h₂)
  unfold verifyWithTensor
  simp only [hall, Bool.and_false, Bool.false_and]

omit hC in
theorem verifyWithTensorMulti_of_poison (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {ch : TensorChallenges GoldilocksExt3} {t : ℕ} (ht : t < params.numQueries)
    (hp : ch.indices.getD t 0 = poison) (hn : logMaxHeight params.logBlowup shape < 64) :
    verifyWithTensorMulti iM fM params shape arities commitments points values proof ch =
      false := by
  have hall : (List.range params.numQueries).all
      (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)) =
        false := by
    rw [Bool.eq_false_iff]
    intro h
    have h₁ := List.all_eq_true.mp h t (List.mem_range.mpr ht)
    rw [hp, decide_eq_true_eq] at h₁
    have h₂ : 2 ^ logMaxHeight params.logBlowup shape ≤ poison :=
      Nat.pow_le_pow_right (by norm_num) hn.le
    exact absurd h₁ (not_lt.mpr h₂)
  unfold verifyWithTensorMulti
  simp only [hall, Bool.and_false, Bool.false_and]

/-- The opening proof is rejected from the state `none`. -/
theorem verifyFromTensor_none (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyFromTensor iM fM C none params shape commitments points values proof = false := by
  unfold verifyFromTensor transcriptFromTensor
  rw [transcriptTailTensor_eq, hC.observeAll_none, FailClosed.verifyWithTensor_of_powOk_false]
  · exact Bool.and_false _
  simp only [tailAfterSchedule, FailClosed.tensorScheduleSample_eq, hC.sampleExtMany_none,
    hC.commitPhase_none, hC.observeAll_none, hC.checkWitness_none, Bool.and_false]

theorem verifyFromTensorMultiArity_none (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) :
    verifyFromTensorMultiArity iM fM C none params shape commitments points values proof =
      false := by
  unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule transcriptFromTensorMulti
  rw [transcriptTailTensorMulti_eq, hC.observeAll_none,
    FailClosed.verifyWithTensorMulti_of_powOk_false]
  · exact Bool.and_false _
  simp only [tailAfterSchedule, FailClosed.tensorScheduleSample_eq, hC.sampleExtMany_none,
    hC.commitPhase_none, hC.observeAll_none, hC.checkWitness_none, Bool.and_false]

theorem mainChallenges_none {InputProof CommitProof : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    (mainChallenges C none proof).state = none := by
  simp only [mainChallenges, hC.observeAll_none, hC.sampleExt_none, hC.observe_none]

theorem lookupChallenges_none : (lookupChallenges C none).2.2 = none := by
  simp only [lookupChallenges, hC.sampleExt_none, hC.observe_none]

/-- A `none` after the out-of-domain point of a shard makes the shard reject. -/
theorem checkAfterChallengesPinned_of_none (m : Bool) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (sys : System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (s : Option σ) (beta gamma acc z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3))
    (hfail : (mainChallenges C s proof).state = none) :
    checkAfterChallengesPinned m iM fM C sys proof s beta gamma acc z0 pins = false := by
  unfold checkAfterChallengesPinned
  dsimp only
  rw [hfail]
  cases m
  · simp [verifyClaimsFromTensor, hC.verifyFromTensor_none]
  · simp [verifyClaimsFromTensorMultiArity, hC.verifyFromTensorMultiArity_none]

/-- `verifyBatchPinned_of_lookup_none`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchPinned_of_lookup_noneWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (m : Bool) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll
      (C.sampleExt (C.observeAll init (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned))).2.2 = none) :
    verifyBatchPinnedWith qlog m iM fM C init sys pb = false := by
  have hshard : ∀ (beta gamma z0 : GoldilocksExt3) (shard : ℕ)
      (header : ShardHeader Goldilocks Digest) (pins : Array (Array GoldilocksExt3))
      (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof),
      shardOkPinnedWith qlog m iM fM C sys none beta gamma z0 shard header pins proof = false := by
    intro beta gamma z0 shard header pins proof
    unfold shardOkPinnedWith
    dsimp only
    rw [hC.observe_none, hC.checkAfterChallengesPinned_of_none m iM fM sys proof _ _ _ _ _ _
      (hC.mainChallenges_none proof)]
    simp
  unfold verifyBatchPinnedWith
  dsimp only
  rw [hfail]
  simp only [hshard]
  cases hh : pb.batch.preamble.headers.size with
  | zero => simp
  | succ n =>
    cases hp : pb.batch.proofs.size with
    | zero => simp
    | succ k =>
      have hl : (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx ≠ [] := by
        rw [Ne, ← List.length_eq_zero_iff, List.length_zipIdx, List.length_zip,
          Array.length_toList, Array.length_toList, hh, hp]
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl
      rw [hx]
      simp

/-- **A `none` after the lookup challenges makes the pinned verifier reject.** -/
theorem verifyBatchPinned_of_lookup_none (m : Bool) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll
      (C.sampleExt (C.observeAll init (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned))).2.2 = none) :
    verifyBatchPinned m iM fM C init sys pb = false :=
  verifyBatchPinned_of_lookup_noneWith (qlog := Stark.quotientLog) (hC := hC) (m := m) (iM := iM) (fM := fM)
    (init := init) (sys := sys) (pb := pb) (hfail := hfail) ..

/-- `verifyBatchPinned_of_z0_none`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchPinned_of_z0_noneWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (m : Bool) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (C.sampleExt (C.observeAll init (batchFirstMessage sys pb.batch.preamble))).2 =
      none) :
    verifyBatchPinnedWith qlog m iM fM C init sys pb = false :=
  hC.verifyBatchPinned_of_lookup_noneWith (qlog := qlog) m iM fM init sys pb (by
    rw [hfail, hC.observeAll_none]
    exact hC.lookupChallenges_none)

/-- **A `none` after `z₀` makes the pinned verifier reject.** -/
theorem verifyBatchPinned_of_z0_none (m : Bool) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (C.sampleExt (C.observeAll init (batchFirstMessage sys pb.batch.preamble))).2 =
      none) :
    verifyBatchPinned m iM fM C init sys pb = false :=
  verifyBatchPinned_of_z0_noneWith (qlog := Stark.quotientLog) (hC := hC) (m := m) (iM := iM) (fM := fM)
    (init := init) (sys := sys) (pb := pb) (hfail := hfail) ..

end NoneAbsorbing

end FailClosed

end Cryptix.CertiFRI.P3.ByteFaithful
