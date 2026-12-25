import CryptixProofs.CertiFRI.P3.ChainCoupling

/-!
# One step of the log-strict challenger against the ideal challenger

The log-strict challenger `strictLog sep l` (`P3/ByteFaithful.lean`) reads every transcript hash
from the byte-level log `l`; the ideal challenger `uChallengerTensor (spongeToFS s₀ f)`
(`Exec/Stark/FreeTensor.lean`) answers every round from the field-level oracle `f`. This file
relates their states along a fixed chain of messages `ms` (round `i` absorbs `ms i`), for a grammar
`G` whose rounds the log carries (`CouplingFacts`), and shows that each operation of the verifier
keeps the relation and gives the same value on both sides, unless the log-strict state becomes
`none`.

## The relation

* `RA i cur s t`: in round `i`, while absorbing; `cur` is what the round has absorbed so far.
  The byte state is `absorbing (b ++ obs3ListBytes cur)`, `b` the input buffer the round starts
  from (`byteBase`), and the ideal state is at round `i` with the current message `cur`.
* `RS i p s t`: in round `i`, after its message `ms i`, with the samples `p` drawn (a prefix of
  the schedule of the round). The byte state is the one `reqRun` reaches after the words `p`
  requests (`reqsOf p`), and the ideal state has drawn `p.count true` field elements and
  `p.count false` numbers.

Both carry `ParseOK` for the closed rounds; `RS` also the parse of its own round (`RoundOK`).

## Steps

* `RA.observe`, `RA.observeAll`: an observation while absorbing.
* `RA.start`: the message of the round is complete.
* `RS.close`: an observation after a round whose schedule is exhausted starts the next round.
* `RS.sampleExt`, `RS.sampleBits`: a sample gives the same value on both sides, if the log-strict
  state stays `some`. The words of an extension element are three requested base words; the
  field-level value is `Function.surjInv` of the oracle's field element, and the byte element
  with these canonical coordinates is it (`ext_eq_surjInv`).
-/

namespace Cryptix.CertiFRI.P3.PinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open Cryptix.CertiFRI.Exec.Transcript (answer)

/-! ## Requested words -/

theorem reqsAux_append (p : List Bool) :
    ∀ (nf nb : ℕ) (q : List Bool), reqsAux nf nb (p ++ q) =
      reqsAux nf nb p ++ reqsAux (nf + p.count true) (nb + p.count false) q := by
  induction p with
  | nil => intro nf nb q; simp [reqsAux]
  | cons a p ih =>
    intro nf nb q
    cases a
    · have e1 : (false :: p).count true = p.count true := by simp
      have e2 : (false :: p).count false = p.count false + 1 := by simp
      rw [e1, e2, List.cons_append, reqsAux, reqsAux, ih, List.cons_append,
        show nb + 1 + p.count false = nb + (p.count false + 1) by omega]
    · have e1 : (true :: p).count true = p.count true + 1 := by simp
      have e2 : (true :: p).count false = p.count false := by simp
      rw [e1, e2, List.cons_append, reqsAux, reqsAux, ih, List.cons_append, List.cons_append,
        List.cons_append, show nf + 1 + p.count true = nf + (p.count true + 1) by omega]

theorem reqsOf_append (p q : List Bool) :
    reqsOf (p ++ q) = reqsOf p ++ reqsAux (p.count true) (p.count false) q := by
  rw [reqsOf, reqsAux_append, reqsOf, Nat.zero_add, Nat.zero_add]

theorem reqsOf_snoc_true (p : List Bool) :
    reqsOf (p ++ [true]) =
      reqsOf p ++ [.base (p.count true) 0, .base (p.count true) 1, .base (p.count true) 2] := by
  rw [reqsOf_append]
  rfl

theorem reqsOf_snoc_false (p : List Bool) :
    reqsOf (p ++ [false]) = reqsOf p ++ [.bits (p.count false)] := by
  rw [reqsOf_append]
  rfl

theorem reqsOf_prefix {p q : List Bool} (h : p <+: q) : reqsOf p <+: reqsOf q := by
  obtain ⟨r, rfl⟩ := h
  rw [reqsOf_append]
  exact List.prefix_append _ _

/-! ## Runs of requested words -/

section Run

variable (sep : DomainSep) (l : Log ByteAns)

theorem reqRun_append (s : ChallengerState) (a b : List Req) :
    reqRun sep l s (a ++ b) =
      match reqRun sep l s a with
      | none => none
      | some (ws, s') => (reqRun sep l s' b).map fun p => (ws ++ p.1, p.2) := by
  induction a generalizing s with
  | nil =>
    simp only [List.nil_append, reqRun]
    cases reqRun sep l s b <;> rfl
  | cons r a ih =>
    simp only [List.cons_append, reqRun]
    cases hr : reqStep sep l s r with
    | none => rfl
    | some ws =>
      obtain ⟨w, s'⟩ := ws
      dsimp only
      rw [ih]
      cases reqRun sep l s' a with
      | none => rfl
      | some p =>
        obtain ⟨ws, s''⟩ := p
        simp only [Option.map_some]
        cases reqRun sep l s'' b <;> simp

theorem reqRun_append_some {s s' s'' : ChallengerState} {a b : List Req} {ws ws' : List UInt64}
    (h₁ : reqRun sep l s a = some (ws, s')) (h₂ : reqRun sep l s' b = some (ws', s'')) :
    reqRun sep l s (a ++ b) = some (ws ++ ws', s'') := by
  rw [reqRun_append, h₁]
  dsimp only
  rw [h₂]
  rfl

theorem reqRun_length :
    ∀ (rs : List Req) {s s' : ChallengerState} {ws : List UInt64},
      reqRun sep l s rs = some (ws, s') → ws.length = rs.length
  | [], _, _, _, h => by
    simp only [reqRun, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | r :: rs, s, s', ws, h => by
    simp only [reqRun] at h
    cases hr : reqStep sep l s r with
    | none => rw [hr] at h; cases h
    | some p =>
      obtain ⟨w, s₁⟩ := p
      rw [hr] at h
      dsimp only at h
      cases hrs : reqRun sep l s₁ rs with
      | none => rw [hrs] at h; cases h
      | some q =>
        rw [hrs] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, reqRun_length rs hrs]
        rfl

theorem reqStep_exhausted {s s' : ChallengerState} {r : Req} {w : UInt64}
    (hs : s.exhausted = false) (h : reqStep sep l s r = some (w, s')) : s'.exhausted = false := by
  obtain ⟨G, hG⟩ := exists_agrees l
  cases r with
  | base k c =>
    simp only [reqStep] at h
    cases hb : sampleBaseWithL sep l ChallengerState.rejectionFuel s with
    | none => rw [hb] at h; cases h
    | some q =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact FailClosed.sampleBaseWith_exhausted _ _ (sampleBaseWithL_agree hG _ hb)
  | bits t => exact sampleWordL_exhausted h hs

theorem reqRun_exhausted :
    ∀ (rs : List Req) {s s' : ChallengerState} {ws : List UInt64},
      s.exhausted = false → reqRun sep l s rs = some (ws, s') → s'.exhausted = false
  | [], _, _, _, hs, h => by
    simp only [reqRun, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hs
  | r :: rs, s, s', ws, hs, h => by
    simp only [reqRun] at h
    cases hr : reqStep sep l s r with
    | none => rw [hr] at h; cases h
    | some p =>
      obtain ⟨w, s₁⟩ := p
      rw [hr] at h
      dsimp only at h
      cases hrs : reqRun sep l s₁ rs with
      | none => rw [hrs] at h; cases h
      | some q =>
        rw [hrs] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact reqRun_exhausted rs (reqStep_exhausted sep l hs hr) hrs

/-- The three base words of an extension element sampled by the log-strict challenger. -/
theorem reqRun_ext3 {s s' : ChallengerState} {e : GoldilocksExt3}
    (h : sampleExt3L sep l s = some (e, s')) (k : ℕ) :
    reqRun sep l s [.base k 0, .base k 1, .base k 2] =
      some ([e.c0.val, e.c1.val, e.c2.val], s') := by
  unfold sampleExt3L at h
  rcases h₁ : sampleBaseWithL sep l ChallengerState.rejectionFuel s with _ | ⟨c0, s1⟩
  · rw [h₁] at h; cases h
  rw [h₁] at h
  dsimp only at h
  rcases h₂ : sampleBaseWithL sep l ChallengerState.rejectionFuel s1 with _ | ⟨c1, s2⟩
  · rw [h₂] at h; cases h
  rw [h₂] at h
  dsimp only at h
  rcases h₃ : sampleBaseWithL sep l ChallengerState.rejectionFuel s2 with _ | ⟨c2, s3⟩
  · rw [h₃] at h; cases h
  rw [h₃] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [reqRun, reqStep, h₁, h₂, h₃, Option.map_some]

theorem reqRun_bits {s s' : ChallengerState} {w : UInt64} (h : sampleWordL sep l s = some (w, s'))
    (t : ℕ) : reqRun sep l s [.bits t] = some ([w], s') := by
  simp only [reqRun, reqStep, h, Option.map_some]

/-! ## The input buffer of a round -/

theorem baseAfter_snoc (G : Grammar) :
    ∀ (ms : List RawMsg) (b : ByteArray) (pre : List RawMsg) (m : RawMsg),
      baseAfter sep l G b pre (ms ++ [m]) =
        (baseAfter sep l G b pre ms).bind fun b' =>
          (reqRun sep l (absorbing (b' ++ obs3ListBytes m)) (roundReqs G (pre ++ ms) m)).map
            fun p => p.2.input
  | [], b, pre, m => by
    simp only [List.nil_append, baseAfter, List.append_nil, Option.bind_some]
    cases reqRun sep l (absorbing (b ++ obs3ListBytes m)) (roundReqs G pre m) <;> rfl
  | m' :: ms, b, pre, m => by
    simp only [List.cons_append, baseAfter]
    cases reqRun sep l (absorbing (b ++ obs3ListBytes m')) (roundReqs G pre m') with
    | none => rfl
    | some p =>
      dsimp only
      rw [baseAfter_snoc G ms, List.append_assoc]
      rfl

theorem byteBase_snoc (G : Grammar) (hist : List RawMsg) (m : RawMsg) :
    byteBase sep l G (hist ++ [m]) =
      (byteBase sep l G hist).bind fun b =>
        (reqRun sep l (absorbing (b ++ obs3ListBytes m)) (roundReqs G hist m)).map
          fun p => p.2.input := by
  unfold byteBase
  rw [baseAfter_snoc, List.nil_append]

end Run

/-! ## Parsed rounds -/

theorem parseOK_snoc {G : Grammar} {hs : List RawMsg} {m : RawMsg} (h : ParseOK G hs)
    (hp : G.parse hs (obs3ListBytes m) = some m)
    (hd : (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests) (hsch : G.sched (hs ++ [m]) ≠ []) :
    ParseOK G (hs ++ [m]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · obtain ⟨h₁, h₂, h₃⟩ := h j hj
    rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le,
      List.take_append_of_le_length hj]
    exact ⟨h₁, h₂, h₃⟩
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, List.take_length_add_append,
      List.take_left']
    rw [List.take_of_length_le (by simp)]
    exact ⟨hp, hd, hsch⟩

theorem ParseOK.take {G : Grammar} {hs : List RawMsg} (h : ParseOK G hs) (n : ℕ) :
    ParseOK G (hs.take n) := by
  intro j hj
  have hj' : j < hs.length := by
    rw [List.length_take] at hj
    omega
  obtain ⟨h₁, h₂, h₃⟩ := h j hj'
  have hjn : j < n := by
    rw [List.length_take] at hj
    omega
  rw [List.getElem_take, List.take_take, List.take_take, Nat.min_eq_left hjn.le,
    Nat.min_eq_left hjn]
  exact ⟨h₁, h₂, h₃⟩

/-! ## The chain of a run -/

/-- The messages of the first `i` rounds of the chain `ms`. -/
def histOf (ms : ℕ → RawMsg) (i : ℕ) : List RawMsg := (List.range i).map ms

theorem histOf_succ (ms : ℕ → RawMsg) (i : ℕ) : histOf ms (i + 1) = histOf ms i ++ [ms i] := by
  rw [histOf, histOf, List.range_succ, List.map_append, List.map_singleton]

theorem length_histOf (ms : ℕ → RawMsg) (i : ℕ) : (histOf ms i).length = i := by
  rw [histOf, List.length_map, List.length_range]

theorem histOf_congr {ms ms' : ℕ → RawMsg} {i : ℕ} (h : ∀ j < i, ms j = ms' j) :
    histOf ms i = histOf ms' i := by
  unfold histOf
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- The ideal challenger of the field-level oracle `f` from the sponge state `s₀`. -/
noncomputable abbrev idealChal {fslots slots : ℕ} (s₀ : Digest)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) :
    Challenger (UStateTensor Goldilocks GoldilocksExt3 Digest) Goldilocks GoldilocksExt3 Digest :=
  uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel

theorem answer_spongeToFS {fslots slots : ℕ} (s₀ : Digest)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) (ms : ℕ → RawMsg) (i : ℕ) :
    answer (spongeToFS s₀ f) ms i = idealAnswer f s₀ (histOf ms i) (ms i) := by
  unfold answer idealAnswer
  show (let p := spongeRunMsgs f s₀ (fsTranscript (spongeToFS s₀ f) ms i).msgs;
    (spongeRunMsg f p.1 p.2 (ms i)).2.2) = _
  rw [fsTranscript_msgs]
  rfl

/-! ## Extension elements from their coordinates -/

theorem goldilocksExt3_toModel_injective : Function.Injective GoldilocksExt3.toModel := by
  have hb : ∀ a b : Goldilocks, Goldilocks.toZMod a = Goldilocks.toZMod b → a = b := by
    intro a b h
    have hpa : a.val.toNat < Goldilocks.order := by
      have := a.canonical; unfold Goldilocks.order; exact this
    have hpb : b.val.toNat < Goldilocks.order := by
      have := b.canonical; unfold Goldilocks.order; exact this
    unfold Goldilocks.toZMod at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hpa, Nat.mod_eq_of_lt hpb] at h
    obtain ⟨va, ca⟩ := a
    obtain ⟨vb, cb⟩ := b
    have : va = vb := UInt64.toNat_inj.mp h
    subst this
    rfl
  intro a b h
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [GoldilocksExt3.toModel, Fp3Model.mk.injEq] at h
  rw [hb _ _ h.1, hb _ _ h.2.1, hb _ _ h.2.2]

/-- **An extension element is the field-level value with its coordinates.** -/
theorem ext_eq_surjInv {e : GoldilocksExt3} {y : Fp3Model}
    (h0 : e.c0.val.toNat = (fp3Equiv y 0).val) (h1 : e.c1.val.toNat = (fp3Equiv y 1).val)
    (h2 : e.c2.val.toNat = (fp3Equiv y 2).val) :
    e = Function.surjInv GoldilocksExt3.starkModel.toFieldModel.surj y := by
  apply goldilocksExt3_toModel_injective
  have hs := Function.surjInv_eq GoldilocksExt3.starkModel.toFieldModel.surj y
  change GoldilocksExt3.toModel _ = y at hs
  rw [hs]
  ext
  · show (e.c0.val.toNat : ZMod Goldilocks.order) = y.c0
    rw [h0]; exact ZMod.natCast_zmod_val _
  · show (e.c1.val.toNat : ZMod Goldilocks.order) = y.c1
    rw [h1]; exact ZMod.natCast_zmod_val _
  · show (e.c2.val.toNat : ZMod Goldilocks.order) = y.c2
    rw [h2]; exact ZMod.natCast_zmod_val _

/-! ## The relation -/

section Relation

variable (sep : DomainSep) (l : Log ByteAns) (G : Grammar) (ms : ℕ → RawMsg)

/-- The grammar parses the message of round `i`, which has at most `G.maxDigests` digests. -/
def RoundOK (i : ℕ) : Prop :=
  G.parse (histOf ms i) (obs3ListBytes (ms i)) = some (ms i) ∧
    (Cryptix.CertiFRI.Exec.digestsIn (ms i)).length ≤ G.maxDigests

/-- **Absorbing in round `i`**, `cur` absorbed so far. -/
structure RA (i : ℕ) (cur : RawMsg) (s : ChallengerState)
    (t : UStateTensor Goldilocks GoldilocksExt3 Digest) : Prop where
  parse : ParseOK G (histOf ms i)
  base : ∃ b, byteBase sep l G (histOf ms i) = some b ∧ s = absorbing (b ++ obs3ListBytes cur)
  ideal : UAtTensor ms t i cur false 0 0

/-- **Sampling in round `i`**, after its message, with the samples `p` drawn. -/
structure RS (i : ℕ) (p : List Bool) (s : ChallengerState)
    (t : UStateTensor Goldilocks GoldilocksExt3 Digest) : Prop where
  parse : ParseOK G (histOf ms i)
  round : RoundOK G ms i
  pre : p <+: G.sched (histOf ms (i + 1))
  run : ∃ b ws, byteBase sep l G (histOf ms i) = some b ∧
    reqRun sep l (absorbing (b ++ obs3ListBytes (ms i))) (reqsOf p) = some (ws, s)
  ideal : UAtTensor ms t i (ms i) (!p.isEmpty) (p.count true) (p.count false)

variable {sep l G ms}

theorem RS.parse_succ {i : ℕ} {p : List Bool} {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest} (h : RS sep l G ms i p s t) (hp : p ≠ []) :
    ParseOK G (histOf ms (i + 1)) := by
  rw [histOf_succ]
  refine parseOK_snoc h.parse h.round.1 h.round.2 ?_
  rw [← histOf_succ]
  intro h0
  have hpre := h.pre
  rw [h0] at hpre
  exact hp (List.prefix_nil.mp hpre)

theorem absorbing_observe3 (b : ByteArray) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (absorbing b).observe3 o = absorbing (b ++ obs3ListBytes [o]) := by
  rw [observe3_eq]
  simp only [absorbing, ChallengerState.observeBytes, obs3ListBytes, ByteArray.append_empty]

theorem obs3ListBytes_snoc (cur : RawMsg) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    obs3ListBytes (cur ++ [o]) = obs3ListBytes cur ++ obs3ListBytes [o] :=
  ByteTranscript.obs3ListBytes_append cur [o]

variable {fslots slots : ℕ} (s₀ : Digest) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

theorem strictLog_observeAll_some (s : ChallengerState) :
    ∀ os : List (Observation Goldilocks GoldilocksExt3 Digest),
      (strictLog sep l).observeAll (some s) os = some (os.foldl ChallengerState.observe3 s)
  | [] => rfl
  | o :: os => strictLog_observeAll_some (s.observe3 o) os

theorem RA.observe {i : ℕ} {cur : RawMsg} {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest} (h : RA sep l G ms i cur s t)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    RA sep l G ms i (cur ++ [o]) (s.observe3 o) ((idealChal s₀ f).observe t o) := by
  obtain ⟨hp, ⟨b, hb, rfl⟩, ht⟩ := h
  refine ⟨hp, ⟨b, hb, ?_⟩, ht.observe _ _ o⟩
  rw [absorbing_observe3, obs3ListBytes_snoc, ByteArray.append_assoc]

theorem RA.observeAll {i : ℕ} :
    ∀ (os : List (Observation Goldilocks GoldilocksExt3 Digest)) {cur : RawMsg}
      {s : ChallengerState}
      {t : UStateTensor Goldilocks GoldilocksExt3 Digest}, RA sep l G ms i cur s t →
      RA sep l G ms i (cur ++ os) (os.foldl ChallengerState.observe3 s)
        ((idealChal s₀ f).observeAll t os)
  | [], cur, s, t, h => by rw [List.append_nil]; exact h
  | o :: os, cur, s, t, h => by
    have h' := RA.observeAll os (h.observe s₀ f o)
    rw [List.append_assoc, List.singleton_append] at h'
    exact h'

theorem RA.start {i : ℕ} {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (h : RA sep l G ms i (ms i) s t) (hr : RoundOK G ms i) : RS sep l G ms i [] s t := by
  obtain ⟨hp, ⟨b, hb, rfl⟩, ht⟩ := h
  exact ⟨hp, hr, List.nil_prefix, ⟨b, [], hb, rfl⟩, ht⟩

theorem RS.close {i : ℕ} {p : List Bool} {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest} (h : RS sep l G ms i p s t)
    (hfull : p = G.sched (histOf ms (i + 1))) (hp : p ≠ [])
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    RA sep l G ms (i + 1) [o] (s.observe3 o) ((idealChal s₀ f).observe t o) := by
  have hpar := h.parse_succ hp
  obtain ⟨-, -, -, ⟨b, ws, hb, hrun⟩, ht⟩ := h
  have hsq : (!p.isEmpty) = true := by
    cases p with
    | nil => exact absurd rfl hp
    | cons => rfl
  rw [hsq] at ht
  have hex := reqRun_exhausted sep l _
    (rfl : (absorbing (b ++ obs3ListBytes (ms i))).exhausted = false) hrun
  refine ⟨hpar, ⟨s.input, ?_, ?_⟩, ht.observe_next _ _ o⟩
  · rw [histOf_succ, byteBase_snoc, hb, Option.bind_some, roundReqs, ← histOf_succ, ← hfull, hrun]
    rfl
  · rw [observe3_eq]
    obtain ⟨inp, out, ex⟩ := s
    simp only at hex
    subst hex
    simp only [ChallengerState.observeBytes, absorbing, obs3ListBytes, ByteArray.append_empty]

theorem RS.parse_of_prefix {i : ℕ} {p q : List Bool} {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest} (h : RS sep l G ms i p s t)
    (hq : q <+: G.sched (histOf ms (i + 1))) (hne : q ≠ []) : ParseOK G (histOf ms (i + 1)) := by
  rw [histOf_succ]
  refine parseOK_snoc h.parse h.round.1 h.round.2 ?_
  rw [← histOf_succ]
  intro h0
  rw [h0] at hq
  exact hne (List.prefix_nil.mp hq)

theorem prefix_getElem? {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {j : ℕ} {x : α}
    (hx : l₁[j]? = some x) : l₂[j]? = some x := by
  obtain ⟨r, rfl⟩ := h
  have hj : j < l₁.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.getElem?_append_left hj, hx]

/-- The coupling of a round, read at the words `reqsOf q` of a prefix `q` of its schedule. -/
theorem coupled (hc : CouplingFacts sep l G s₀ f) {i : ℕ} {b : ByteArray}
    (hb : byteBase sep l G (histOf ms i) = some b) (hP : ParseOK G (histOf ms (i + 1)))
    {q : List Bool} (hq : q <+: G.sched (histOf ms (i + 1))) {ws : List UInt64}
    {s' : ChallengerState}
    (hrun : reqRun sep l (absorbing (b ++ obs3ListBytes (ms i))) (reqsOf q) = some (ws, s'))
    {j : ℕ} {r : Req} {w : UInt64} (hr : (reqsOf q)[j]? = some r) (hw : ws[j]? = some w) :
    ReqMatches (answer (spongeToFS s₀ f) ms i) r w := by
  rw [answer_spongeToFS]
  have hpre := reqsOf_prefix hq
  rw [histOf_succ] at hpre hP
  refine hc (histOf ms i) (ms i) b hb hP (reqsOf q).length ws s' ?_ j r w ?_ hw
  · rw [roundReqs, ← List.prefix_iff_eq_take.mp hpre]
    exact hrun
  · rw [roundReqs]
    exact prefix_getElem? hpre hr

theorem count_snoc_true (p : List Bool) :
    (p ++ [true]).count true = p.count true + 1 ∧ (p ++ [true]).count false = p.count false := by
  simp [List.count_append]

theorem count_snoc_false (p : List Bool) :
    (p ++ [false]).count true = p.count true ∧ (p ++ [false]).count false = p.count false + 1 := by
  simp [List.count_append]

theorem isEmpty_snoc (p : List Bool) (x : Bool) : (!(p ++ [x]).isEmpty) = true := by
  cases p <;> rfl

/-- **An extension sample**: the same value on both sides, if the log-strict state stays `some`. -/
theorem RS.sampleExt (hc : CouplingFacts sep l G s₀ f) {i : ℕ} {p : List Bool}
    {s s' : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (h : RS sep l G ms i p s t) (hpre : p ++ [true] <+: G.sched (histOf ms (i + 1)))
    (hk : p.count true < fslots) (hs : ((strictLog sep l).sampleExt (some s)).2 = some s') :
    ((strictLog sep l).sampleExt (some s)).1 = ((idealChal s₀ f).sampleExt t).1 ∧
      RS sep l G ms i (p ++ [true]) s' ((idealChal s₀ f).sampleExt t).2 := by
  have hP := h.parse_of_prefix hpre (by simp)
  obtain ⟨hpar, hround, -, ⟨b, ws, hb, hrun⟩, ht⟩ := h
  cases he : sampleExt3L sep l s with
  | none => rw [strictLog_sampleExt_of_none sep l he] at hs; cases hs
  | some r =>
    obtain ⟨e, s3⟩ := r
    rw [strictLog_sampleExt_of_some sep l he] at hs ⊢
    cases hs
    have hrun' := reqRun_append_some sep l hrun (reqRun_ext3 sep l he (p.count true))
    rw [← reqsOf_snoc_true] at hrun'
    have hlen := reqRun_length sep l _ hrun
    have hcoord : ∀ c : Fin 3, ∀ w : UInt64,
        (ws ++ [e.c0.val, e.c1.val, e.c2.val])[ws.length + c.val]? = some w →
        w.toNat = (fp3Equiv ((answer (spongeToFS s₀ f) ms i).1 ⟨p.count true, hk⟩) c).val := by
      intro c w hw
      have hm := coupled s₀ f hc hb hP hpre hrun' (j := ws.length + c.val)
        (r := .base (p.count true) c)
        (by
          rw [reqsOf_snoc_true, List.getElem?_append_right (by omega), hlen,
            Nat.add_sub_cancel_left]
          fin_cases c <;> rfl) hw
      exact hm hk
    have h0 := hcoord 0 e.c0.val (by simp)
    have h1 := hcoord 1 e.c1.val (by simp)
    have h2 := hcoord 2 e.c2.val (by simp)
    obtain ⟨hv, ht'⟩ := ht.sampleExt (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel
    refine ⟨?_, hpar, hround, hpre, ⟨b, _, hb, hrun'⟩, ?_⟩
    · show e = _
      rw [hv, UTensorAns.fieldAt_of_lt _ hk]
      exact ext_eq_surjInv h0 h1 h2
    · rw [isEmpty_snoc, (count_snoc_true p).1, (count_snoc_true p).2]
      exact ht'

/-- **A sample of bits**: the same value on both sides, if the log-strict state stays `some`. -/
theorem RS.sampleBits (hc : CouplingFacts sep l G s₀ f) {i : ℕ} {p : List Bool}
    {s s' : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (h : RS sep l G ms i p s t) (hpre : p ++ [false] <+: G.sched (histOf ms (i + 1)))
    (hk : p.count false < slots) (bits : ℕ)
    (hs : ((strictLog sep l).sampleBits (some s) bits).2 = some s') :
    ((strictLog sep l).sampleBits (some s) bits).1 = ((idealChal s₀ f).sampleBits t bits).1 ∧
      RS sep l G ms i (p ++ [false]) s' ((idealChal s₀ f).sampleBits t bits).2 := by
  have hP := h.parse_of_prefix hpre (by simp)
  obtain ⟨hpar, hround, -, ⟨b, ws, hb, hrun⟩, ht⟩ := h
  cases hw : sampleWordL sep l s with
  | none =>
    have : (strictLog sep l).sampleBits (some s) bits = (poison, none) := by
      show (match sampleWordL sep l s with
        | some r => (r.1.toNat % 2 ^ bits, some r.2)
        | none => (poison, none)) = _
      rw [hw]
    rw [this] at hs; cases hs
  | some r =>
    obtain ⟨w, s1⟩ := r
    rw [strictLog_sampleBits_of_some sep l hw] at hs ⊢
    cases hs
    have hrun' := reqRun_append_some sep l hrun (reqRun_bits sep l hw (p.count false))
    rw [← reqsOf_snoc_false] at hrun'
    have hlen := reqRun_length sep l _ hrun
    have hm := coupled s₀ f hc hb hP hpre hrun' (j := ws.length) (r := .bits (p.count false))
      (by rw [reqsOf_snoc_false, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl)
      (w := w) (by simp)
    obtain ⟨hv, ht'⟩ := ht.sampleBits (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel bits
    refine ⟨?_, hpar, hround, hpre, ⟨b, _, hb, hrun'⟩, ?_⟩
    · show w.toNat % 2 ^ bits = _
      rw [hv, UTensorAns.bits_of_lt _ hk, hm hk]
    · rw [isEmpty_snoc, (count_snoc_false p).1, (count_snoc_false p).2]
      exact ht'

theorem strictLog_sampleBits_some_of_lt {s : ChallengerState} {bits : ℕ}
    (h : ((strictLog sep l).sampleBits (some s) bits).1 < 2 ^ 64) :
    ∃ s', ((strictLog sep l).sampleBits (some s) bits).2 = some s' := by
  cases hw : sampleWordL sep l s with
  | none =>
    have : (strictLog sep l).sampleBits (some s) bits = (poison, none) := by
      show (match sampleWordL sep l s with
        | some r => (r.1.toNat % 2 ^ bits, some r.2)
        | none => (poison, none)) = _
      rw [hw]
    rw [this] at h
    exact absurd h (lt_irrefl _)
  | some r => exact ⟨r.2, by rw [strictLog_sampleBits_of_some sep l hw]⟩

theorem idealChal_ok (t : UStateTensor Goldilocks GoldilocksExt3 Digest) :
    (idealChal s₀ f).ok t = true := rfl

/-- **A proof-of-work check** in round `i`, whose message is `cur` followed by the witness when
the check has bits. -/
theorem RA.checkWitness (hc : CouplingFacts sep l G s₀ f) (hslots : 0 < slots) {i : ℕ}
    {cur : RawMsg} {s s' : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (h : RA sep l G ms i cur s t) (bits : ℕ) (w : Goldilocks)
    (hms : ms i = cur ++ if bits = 0 then [] else [.base w]) (hr : RoundOK G ms i)
    (hpre : bits ≠ 0 → [false] <+: G.sched (histOf ms (i + 1)))
    (hs : ((strictLog sep l).checkWitness (some s) bits w).2 = some s') :
    ((strictLog sep l).checkWitness (some s) bits w).1 =
        ((idealChal s₀ f).checkWitness t bits w).1 ∧
      RS sep l G ms i (if bits = 0 then [] else [false]) s'
        ((idealChal s₀ f).checkWitness t bits w).2 := by
  by_cases hb : bits = 0
  · subst hb
    simp only [↓reduceIte, List.append_nil] at hms
    have hS : (strictLog sep l).checkWitness (some s) 0 w = (true, some s) := rfl
    have hI : (idealChal s₀ f).checkWitness t 0 w = (true, t) := rfl
    rw [hS] at hs ⊢
    cases hs
    rw [hI]
    exact ⟨rfl, (hms ▸ h).start hr⟩
  · simp only [hb, ↓reduceIte] at hms
    have h1 := (h.observe s₀ f (.base w))
    rw [← hms] at h1
    have h2 := h1.start hr
    have hS : (strictLog sep l).checkWitness (some s) bits w =
        ((strictLog sep l).ok ((strictLog sep l).sampleBits (some (s.observe3 (.base w))) bits).2
          && ((strictLog sep l).sampleBits (some (s.observe3 (.base w))) bits).1 == 0,
          ((strictLog sep l).sampleBits (some (s.observe3 (.base w))) bits).2) := by
      simp only [Challenger.checkWitness, hb, ↓reduceIte]
      rfl
    have hI : (idealChal s₀ f).checkWitness t bits w =
        (((idealChal s₀ f).sampleBits ((idealChal s₀ f).observe t (.base w)) bits).1 == 0,
          ((idealChal s₀ f).sampleBits ((idealChal s₀ f).observe t (.base w)) bits).2) := by
      simp only [Challenger.checkWitness, hb, ↓reduceIte]
      rfl
    rw [hS] at hs ⊢
    rw [hI]; simp only [hb, ↓reduceIte]
    obtain ⟨hv, h3⟩ := h2.sampleBits s₀ f hc (hpre hb) hslots bits hs
    rw [hs, hv]
    exact ⟨rfl, h3⟩

theorem RS.sampleExtMany (hc : CouplingFacts sep l G s₀ f) {i : ℕ} :
    ∀ (c : ℕ) {p : List Bool} {s s' : ChallengerState}
      {t : UStateTensor Goldilocks GoldilocksExt3 Digest}, RS sep l G ms i p s t →
      p ++ List.replicate c true <+: G.sched (histOf ms (i + 1)) → p.count true + c ≤ fslots →
      (sampleExtMany (strictLog sep l) c (some s)).2 = some s' →
      (sampleExtMany (strictLog sep l) c (some s)).1 = (sampleExtMany (idealChal s₀ f) c t).1 ∧
        RS sep l G ms i (p ++ List.replicate c true) s' (sampleExtMany (idealChal s₀ f) c t).2
  | 0, p, s, s', t, h, _, _, hs => by
    cases hs
    rw [List.replicate_zero, List.append_nil]
    exact ⟨rfl, h⟩
  | c + 1, p, s, s', t, h, hpre, hk, hs => by
    rw [FailClosed.sampleExtMany_succ] at hs ⊢
    rw [FailClosed.sampleExtMany_succ]
    have hrep : p ++ List.replicate (c + 1) true = (p ++ [true]) ++ List.replicate c true := by
      rw [List.replicate_succ, List.append_assoc, List.singleton_append]
    cases h1 : ((strictLog sep l).sampleExt (some s)).2 with
    | none =>
      rw [h1, (noneAbsorbing_strictLog sep l).sampleExtMany_none] at hs
      cases hs
    | some s1 =>
      rw [h1] at hs
      obtain ⟨hv, h2⟩ := h.sampleExt s₀ f hc
        (List.IsPrefix.trans (by rw [hrep]; exact List.prefix_append _ _) hpre) (by omega) h1
      rw [hrep] at hpre ⊢
      obtain ⟨hv', h3⟩ := RS.sampleExtMany hc c h2 hpre
        (by rw [(count_snoc_true p).1]; omega) hs
      rw [hv, hv']
      exact ⟨rfl, h3⟩

theorem RS.sampleIndices (hc : CouplingFacts sep l G s₀ f) {i : ℕ} (bits : ℕ) :
    ∀ (c : ℕ) {p : List Bool} {s : ChallengerState}
      {t : UStateTensor Goldilocks GoldilocksExt3 Digest}, RS sep l G ms i p s t →
      p ++ List.replicate c false <+: G.sched (histOf ms (i + 1)) → p.count false + c ≤ slots →
      (∀ x ∈ (strictLog sep l).sampleIndices bits c (some s), x < 2 ^ 64) →
      (strictLog sep l).sampleIndices bits c (some s) = (idealChal s₀ f).sampleIndices bits c t
  | 0, _, _, _, _, _, _, _ => rfl
  | c + 1, p, s, t, h, hpre, hk, hall => by
    have hrep : p ++ List.replicate (c + 1) false = (p ++ [false]) ++ List.replicate c false := by
      rw [List.replicate_succ, List.append_assoc, List.singleton_append]
    simp only [Challenger.sampleIndices] at hall ⊢
    obtain ⟨s1, h1⟩ := strictLog_sampleBits_some_of_lt (hall _ List.mem_cons_self)
    obtain ⟨hv, h2⟩ := h.sampleBits s₀ f hc
      (List.IsPrefix.trans (by rw [hrep]; exact List.prefix_append _ _) hpre) (by omega) bits h1
    rw [h1] at hall ⊢
    rw [hrep] at hpre
    rw [hv, RS.sampleIndices hc bits c h2 hpre (by rw [(count_snoc_false p).2]; omega)
      fun x hx => hall x (List.mem_cons_of_mem _ hx)]

end Relation

end Cryptix.CertiFRI.P3.PinnedWalk
