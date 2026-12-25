import CryptixProofs.CertiFRI.P3.ByteZkSingle
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsFri
import CryptixProofs.CertiFRI.Theory.Oracle.QueryCount

/-!
# The byte-level zero-knowledge obligations, over an abstract algebraic HVZK

`P3/ByteZk.lean` and `P3/ByteZkSingle.lean` reduce byte-level zero knowledge of the hiding STARK
to two obligations on the byte-level prover and simulator: honest-verifier zero knowledge from
the bad-challenge bound (`HidingByteHvzkFromBadGen`) and the unpredictability of the programmed
queries (`HidingByteUnpredictableGen`). This file proves both, for an abstract algebraic view.

## The abstract algebraic HVZK

The byte-level prover sends uniform digests in rounds `i < k` and, in round `k`, a view
`real c w r : Vw` of the witness `w` and the randomness `r : Rnd` at the challenge vector `c` of
the first `k` rounds. The simulator sends `sim c core` for a uniform `core : Core c`.
`AlgHvzk real sim Honest Good` says that for every honest witness and every good challenge vector
the two views have the same distribution; `Zk.Hiding.hiding_hvzk` and
`Zk.HidingHeights.hiding_hvzk_heights_fri` are instances.

* `byteProveA`, `byteSimCodeA`, `byteSimA`: the byte-level prover, the simulator code and the
  simulator of `P3/ByteZkSingle.lean`, at an abstract view.
* `lazyHvzk_byteProveA` (proved): `AlgHvzk` and the bad-challenge bound `BadA` give `LazyHvzk`.
  The first `k` rounds do not depend on the view (`byteFsProve_hNext_prefix`), so the honest and
  simulated runs are a common prefix followed by the view message; on good challenges the two
  view messages have the same distribution, and `abs_avg_bind_sub_le_prob` concludes.
* `proverUnpredictable_byteProveA`, `simUnpredictable_byteSimA` (proved): every fixed query is a
  key of the final (resp. programmed) log with probability at most `keyUnpred nT`, for a
  challenge procedure that is `StepSafe` and runs of at most `nT` queries.

## Unpredictability

The challenger only appends to its input buffer, and a hash sets the input buffer to the digest
it returns. So the payload of every transcript query of a run starts with the bytes `pre` the
challenger holds before its first hash (the initial input and the first commitment `h₀`), or
with the answer of an entry of the log (`Chained`, `GoodLog`). `StepSafe c` says that `c`
preserves this; `stepSafe_shippedSampWith` and `stepSafe_singleSamp` prove it for the shipped
challenge procedures. A fixed query is thus a key only if `h₀` takes a fixed value
(`avg_hitInd_le`, probability `1 / 2^256`) or one of at most `nT` lazily sampled answers does
(`prob_hasBad_le_on`, probability `nT / 2^256`).

## Instances

* `hidingByteHvzkFromBadGen_holds`, `hidingByteUnpredictableGen_of`: the generic obligations of
  `P3/ByteZkSingle.lean` for the single-circuit model `Zk.Hiding`.
* `hidingByteHvzkFromBad_holds`, `hidingByteUnpredictable_of_safe`: the batch obligations of
  `P3/ByteZk.lean`.
* `hidingByteUnpredictableGen_single`, `hidingByteUnpredictable_shipped`: unpredictability at the
  shipped single-proof and batch challenge procedures.
* `lazyHvzk_heights`, `lazyHvzk_heightsFri`, `unpredictable_heights`: the obligations for circuits
  of several heights (`Zk.HidingHeights`), whose view `HeightsView` pairs the challenge vector with
  the view at its decoding; `algHvzk_heights` is `hiding_hvzk_heights` under the roll-in
  simulation property, and `heightsGood_of_fri` discharges that property for the multi-arity FRI
  view under the conditions `FriGood` of `hiding_hvzk_heights_fri`.
-/

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open ByteOracle
open scoped Polynomial
open Cryptix.CertiFRI.Zk (unifMass unifMass_comp_eq_of_eq')
open Cryptix.CertiFRI.Zk.Hiding (avg_eval avg_comp_eq_of_unifMass)

/-! ## Bytes -/

attribute [local irreducible] Digest.toBytes

/-- The bytes of a byte array, as a list. -/
@[irreducible] def bl (b : ByteArray) : List UInt8 := b.data.toList

theorem bl_append (a b : ByteArray) : bl (a ++ b) = bl a ++ bl b := by
  simp only [bl, ByteArray.data_append, Array.toList_append]

theorem bl_injective {a b : ByteArray} (h : bl a = bl b) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  simp only [bl] at h
  rw [Array.toList_inj] at h
  rw [h]

theorem bl_digest_length (d : Digest) : (bl d.toBytes).length = 32 := by
  rw [bl, Array.length_toList]
  exact Encoding.digest_toBytes_size d

/-- Two digests whose bytes follow the same `A` in a prefix of `L` are equal. -/
theorem digest_eq_of_prefix {A L : List UInt8} {d d' : Digest} (h : A ++ bl d.toBytes <+: L)
    (h' : A ++ bl d'.toBytes <+: L) : d = d' := by
  have hl : (A ++ bl d.toBytes).length = (A ++ bl d'.toBytes).length := by
    simp only [List.length_append, bl_digest_length]
  have heq : A ++ bl d.toBytes = A ++ bl d'.toBytes :=
    (List.prefix_of_prefix_length_le h h' hl.le).eq_of_length hl
  exact DomainSep.digest_toBytes_injective (bl_injective (List.append_cancel_left heq))

theorem digest_eq_of_prefix' {L : List UInt8} {d d' : Digest} (h : bl d.toBytes <+: L)
    (h' : bl d'.toBytes <+: L) : d = d' :=
  digest_eq_of_prefix (A := []) (L := L) (d := d) (d' := d') (by rwa [List.nil_append])
    (by rwa [List.nil_append])

theorem observeBytes_input (s : ChallengerState) (b : ByteArray) :
    (s.observeBytes b).input = s.input ++ b := rfl

theorem encMsg_inl {V0 : Type} (encView : V0 → ByteArray) (h : Digest) :
    encMsg encView (.inl h) = h.toBytes := rfl

/-! ## Chained transcript inputs -/

/-- The bytes `b` start with `pre`, or with the answer of an entry of the log `l`. -/
def Chained (pre : List UInt8) (l : Log ByteAns) (b : ByteArray) : Prop :=
  pre <+: bl b ∨ ∃ e ∈ l, bl (Digest.toBytes e.2) <+: bl b

/-- The payload of every query of the log `l` is chained. -/
def GoodLog (pre : List UInt8) (l : Log ByteAns) : Prop :=
  ∀ e ∈ l, Chained pre l e.1.payload

theorem Chained.mono {pre : List UInt8} {l l' : Log ByteAns} {b : ByteArray} (hl : l <+: l')
    (h : Chained pre l b) : Chained pre l' b := by
  rcases h with h | ⟨e, he, h⟩
  · exact .inl h
  · exact .inr ⟨e, hl.subset he, h⟩

theorem Chained.extend {pre : List UInt8} {l : Log ByteAns} {b b' : ByteArray}
    (hb : bl b <+: bl b') (h : Chained pre l b) : Chained pre l b' := by
  rcases h with h | ⟨e, he, h⟩
  · exact .inl (h.trans hb)
  · exact .inr ⟨e, he, h.trans hb⟩

theorem goodLog_nil (pre : List UInt8) : GoodLog pre [] := fun _ h => absurd h List.not_mem_nil

theorem GoodLog.snoc {pre : List UInt8} {l : Log ByteAns} (hg : GoodLog pre l)
    {x : DomainSep.KeyedInput} (y : Digest) (hx : Chained pre l x.payload) :
    GoodLog pre (l ++ [⟨x, y⟩]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact (hg e he).mono (List.prefix_append l _)
  · rw [List.mem_singleton] at he
    subst he
    exact hx.mono (List.prefix_append l _)

/-- **A challenger step that keeps the inputs chained**: from a state whose input is chained and
a good log, every outcome ends in a state whose input is chained and a good log. -/
def StepSafe {β : Type} (c : ChallengerState → OracleComp ByteAns (β × ChallengerState)) :
    Prop :=
  ∀ (pre : List UInt8) (s : ChallengerState) (l : Log ByteAns), Chained pre l s.input →
    GoodLog pre l → ∀ (p : β × ChallengerState) (l' : Log ByteAns), Outcome (c s) l p l' →
      Chained pre l' p.2.input ∧ GoodLog pre l'

theorem StepSafe.bind_outcome {β γ : Type}
    {c : ChallengerState → OracleComp ByteAns (β × ChallengerState)}
    {g : β → ChallengerState → OracleComp ByteAns (γ × ChallengerState)} (hc : StepSafe c)
    (hg : ∀ b, StepSafe (g b)) {pre : List UInt8} {s : ChallengerState} {l : Log ByteAns}
    (hs : Chained pre l s.input) (hl : GoodLog pre l) {p : γ × ChallengerState}
    {l' : Log ByteAns} (h : Outcome ((c s).bind fun q => g q.1 q.2) l p l') :
    Chained pre l' p.2.input ∧ GoodLog pre l' := by
  obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨hs₁, hl₁⟩ := hc pre s l hs hl q l₁ h₁
  exact hg q.1 pre q.2 l₁ hs₁ hl₁ p l' h₂

theorem StepSafe.bind {β γ : Type} {c : ChallengerState → OracleComp ByteAns (β × ChallengerState)}
    {g : β → ChallengerState → OracleComp ByteAns (γ × ChallengerState)} (hc : StepSafe c)
    (hg : ∀ b, StepSafe (g b)) : StepSafe fun s => (c s).bind fun q => g q.1 q.2 :=
  fun _ _ _ hs hl _ _ h => hc.bind_outcome hg hs hl h

theorem stepSafe_pure {β : Type} (f : ChallengerState → β) :
    StepSafe fun s => (.pure (f s, s) : OracleComp ByteAns (β × ChallengerState)) := by
  intro pre s l hs hl p l' h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, hl⟩

theorem StepSafe.map {β γ : Type} {c : ChallengerState → OracleComp ByteAns (β × ChallengerState)}
    (hc : StepSafe c) (f : β → γ) :
    StepSafe fun s => (c s).bind fun q => (.pure (f q.1, q.2) : OracleComp ByteAns _) :=
  hc.bind fun b => stepSafe_pure (fun _ => f b)

/-! ## The challenger keeps the inputs chained -/

section Safe

theorem sampleByte_input_of_nil (h : ByteArray → ByteArray) {s : ChallengerState}
    (hs : s.output = []) : (ChallengerState.sampleByte h s).2.input = h s.input := by
  obtain ⟨input, output, ex⟩ := s
  subst hs
  simp only [ChallengerState.sampleByte]
  split <;> rfl

theorem stepSafe_sampleByteO (sep : DomainSep) : StepSafe (sampleByteO sep) := by
  intro pre s l hs hl p l' h
  obtain ⟨input, output, ex⟩ := s
  cases output with
  | cons b o =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, hl⟩
  | nil =>
    simp only [sampleByteO] at h
    cases hx : l.dlookup (sep.transcriptInput input) with
    | some y =>
      rw [outcome_queryBind_of_lookup hx] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.inr ⟨⟨_, y⟩, List.of_mem_dlookup hx, ?_⟩, hl⟩
      rw [sampleByte_input_of_nil _ rfl]
    | none =>
      rw [outcome_queryBind_of_fresh hx] at h
      obtain ⟨y, rfl, rfl⟩ := h
      refine ⟨.inr ⟨⟨_, y⟩, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩,
        hl.snoc y hs⟩
      rw [sampleByte_input_of_nil _ rfl]

theorem stepSafe_sampleBytesO (sep : DomainSep) (count : ℕ) :
    ∀ shift acc : UInt64, StepSafe (sampleBytesO sep count shift acc) := by
  induction count with
  | zero =>
    intro shift acc pre s l hs hl p l' h
    simp only [sampleBytesO, outcome_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, hl⟩
  | succ count ih =>
    intro shift acc pre s l hs hl p l' h
    simp only [sampleBytesO] at h
    exact (stepSafe_sampleByteO sep).bind_outcome
      (g := fun b s => sampleBytesO sep count (shift + 8) (acc ||| (b.toUInt64 <<< shift)) s)
      (fun b => ih (shift + 8) (acc ||| (b.toUInt64 <<< shift))) hs hl h

theorem stepSafe_sampleBitsO (sep : DomainSep) (bits : ℕ) :
    StepSafe fun s => sampleBitsO sep s bits :=
  (stepSafe_sampleBytesO sep 8 0 0).map fun w => w.toNat % 2 ^ bits

/-- `sampleBaseWithO` keeps the log good and, when it succeeds, the input chained. -/
theorem safe_sampleBaseWithO (sep : DomainSep) :
    ∀ (fuel : ℕ) (pre : List UInt8) (s : ChallengerState) (l : Log ByteAns),
      Chained pre l s.input → GoodLog pre l →
      ∀ r l', Outcome (sampleBaseWithO sep fuel s) l r l' →
        GoodLog pre l' ∧ ∀ a s', r = some (a, s') → Chained pre l' s'.input
  | 0, pre, s, l, _, hl, r, l', h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hl, fun _ _ h => absurd h (by simp)⟩
  | fuel + 1, pre, s, l, hs, hl, r, l', h => by
    simp only [sampleBaseWithO] at h
    split_ifs at h
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨hl, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
      obtain ⟨hs₁, hl₁⟩ := stepSafe_sampleBytesO sep 8 0 0 pre s l hs hl q l₁ h₁
      split at h₂
      · obtain ⟨rfl, rfl⟩ := h₂
        refine ⟨hl₁, fun a s' h => ?_⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hs₁
      · exact safe_sampleBaseWithO sep fuel pre q.2 l₁ hs₁ hl₁ r l' h₂

theorem stepSafe_sampleExt3O (sep : DomainSep) : StepSafe (sampleExt3O sep) := by
  intro pre s l hs hl p l' h
  have hpre := h.prefix
  simp only [sampleExt3O] at h
  obtain ⟨r₀, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨hl₁, hs₁⟩ := safe_sampleBaseWithO sep _ pre s l hs hl r₀ l₁ h₁
  rcases r₀ with _ | ⟨c₀, s₁⟩
  · obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨hs.mono hpre, hl₁⟩
  obtain ⟨r₁, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  obtain ⟨hl₂, hs₂⟩ := safe_sampleBaseWithO sep _ pre s₁ l₁ (hs₁ c₀ s₁ rfl) hl₁ r₁ l₂ h₃
  rcases r₁ with _ | ⟨c₁, s₂⟩
  · obtain ⟨rfl, rfl⟩ := h₄
    exact ⟨hs.mono hpre, hl₂⟩
  obtain ⟨r₂, l₃, h₅, h₆⟩ := outcome_bind.mp h₄
  obtain ⟨hl₃, hs₃⟩ := safe_sampleBaseWithO sep _ pre s₂ l₂ (hs₂ c₁ s₂ rfl) hl₂ r₂ l₃ h₅
  rcases r₂ with _ | ⟨c₂, s₃⟩
  · obtain ⟨rfl, rfl⟩ := h₆
    exact ⟨hs.mono hpre, hl₃⟩
  · obtain ⟨rfl, rfl⟩ := h₆
    exact ⟨hs₃ c₂ s₃ rfl, hl₃⟩

theorem bl_observe3 (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    bl s.input <+: bl (s.observe3 o).input := by
  cases o <;>
    simp only [ChallengerState.observe3, ChallengerState.observeBytes, bl_append,
      List.prefix_append]

theorem stepSafe_grindO (sep : DomainSep) (bits : ℕ) :
    ∀ (fuel w : ℕ), StepSafe (grindO sep bits fuel w)
  | 0, _ => by
    intro pre s l hs hl p l' h
    simp only [grindO, outcome_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, hl⟩
  | fuel + 1, w => by
    intro pre s l hs hl p l' h
    simp only [grindO] at h
    obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨hs₁, hl₁⟩ := stepSafe_sampleBitsO sep bits pre _ l
      (hs.extend (bl_observe3 s _)) hl q l₁ h₁
    split_ifs at h₂
    · obtain ⟨rfl, rfl⟩ := h₂
      exact ⟨hs₁, hl₁⟩
    · exact stepSafe_grindO sep bits fuel (w + 1) pre s l₁ (hs.mono h₁.prefix) hl₁ p l' h₂

theorem stepSafe_powO (sep : DomainSep) (bits fuel : ℕ) : StepSafe (powO sep bits fuel) := by
  intro pre s l hs hl p l' h
  simp only [powO] at h
  split_ifs at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, hl⟩
  · exact stepSafe_grindO sep bits fuel 0 pre s l hs hl p l' h

theorem stepSafe_sampleKindO (sep : DomainSep) (grindFuel : ℕ) (κ : SampleKind) :
    StepSafe (sampleKindO sep grindFuel κ) := by
  cases κ with
  | ext3 => exact (stepSafe_sampleExt3O sep).map Sample.ext3
  | bits b => exact (stepSafe_sampleBitsO sep b).map Sample.bits
  | grind b => exact (stepSafe_powO sep b grindFuel).map Sample.witness

theorem stepSafe_schedO (sep : DomainSep) (grindFuel : ℕ) :
    ∀ κs : List SampleKind, StepSafe (schedO sep grindFuel κs)
  | [] => by
    intro pre s l hs hl p l' h
    simp only [schedO, outcome_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, hl⟩
  | κ :: κs => by
    intro pre s l hs hl p l' h
    simp only [schedO] at h
    exact (stepSafe_sampleKindO sep grindFuel κ).bind_outcome
      (g := fun a s => (schedO sep grindFuel κs s).bind fun q =>
        (.pure (a :: q.1, q.2) : OracleComp ByteAns _))
      (fun a => (stepSafe_schedO sep grindFuel κs).map (List.cons a)) hs hl h

theorem stepSafe_shippedSampWith (sep : DomainSep) {Ch : ℕ → Type}
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel i : ℕ) :
    StepSafe (shippedSampWith sep sched read grindFuel i) :=
  (stepSafe_schedO sep grindFuel (sched i)).map (read i)

theorem bl_observeAll (s : ChallengerState)
    (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    bl s.input <+: bl (challenger3V6ZkSingle.observeAll s obs).input := by
  induction obs generalizing s with
  | nil => exact List.prefix_refl _
  | cons o obs ih => exact (bl_observe3 s o).trans (ih (s.observe3 o))

theorem stepSafe_singleSamp {Ch : ℕ → Type} (sched : ℕ → List SampleKind)
    (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ) (logDegrees : Array ℕ)
    (claims : Claims) (i : ℕ) : StepSafe (singleSamp sched read grindFuel logDegrees claims i) := by
  intro pre s l hs hl p l' h
  refine stepSafe_shippedSampWith .v6ZkSingle sched read grindFuel i pre _ l ?_ hl p l' h
  split_ifs
  · exact hs.extend (bl_observeAll s _)
  · exact hs

end Safe

/-! ## The runs of the byte-level prover keep the inputs chained -/

section Runs

variable {Msg : Type} {Ch : ℕ → Type}

theorem byteFsProve_zero (enc : Msg → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (next : (i : ℕ) → Transcript Msg Ch i → Msg) (s : ChallengerState) :
    byteFsProve enc samp next 0 s = .pure (.nil, s) := rfl

theorem byteFsProve_succ (enc : Msg → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (next : (i : ℕ) → Transcript Msg Ch i → Msg) (i : ℕ) (s : ChallengerState) :
    byteFsProve enc samp next (i + 1) s = (byteFsProve enc samp next i s).bind fun p =>
      (samp i (p.2.observeBytes (enc (next i p.1)))).bind fun q =>
        .pure (p.1.snoc (next i p.1) q.1, q.2) := rfl

/-- After the first round, the input is chained to the bytes `pre` the challenger holds after
the first message, and the log is good. -/
theorem byteFsProve_chained (enc : Msg → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (hsamp : ∀ i, StepSafe (samp i)) (next : (i : ℕ) → Transcript Msg Ch i → Msg)
    (init : ChallengerState) :
    ∀ (n : ℕ) (p : Transcript Msg Ch (n + 1) × ChallengerState) (l' : Log ByteAns),
      Outcome (byteFsProve enc samp next (n + 1) init) [] p l' →
        Chained (bl (init.observeBytes (enc (next 0 .nil))).input) l' p.2.input ∧
          GoodLog (bl (init.observeBytes (enc (next 0 .nil))).input) l'
  | 0, p, l', h => by
    rw [byteFsProve_succ, byteFsProve_zero, pure_bind] at h
    exact (hsamp 0).bind_outcome
      (g := fun c s => .pure (Transcript.nil.snoc (next 0 .nil) c, s))
      (fun c => stepSafe_pure fun _ => Transcript.nil.snoc (next 0 .nil) c)
      (.inl (List.prefix_refl _)) (goodLog_nil _) h
  | n + 1, p, l', h => by
    rw [byteFsProve_succ] at h
    obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨hs₁, hl₁⟩ := byteFsProve_chained enc samp hsamp next init n q l₁ h₁
    have hext : bl q.2.input <+: bl (q.2.observeBytes (enc (next (n + 1) q.1))).input := by
      rw [observeBytes_input, bl_append]
      exact List.prefix_append _ _
    exact (hsamp (n + 1)).bind_outcome
      (g := fun c s => .pure (q.1.snoc (next (n + 1) q.1) c, s))
      (fun c => stepSafe_pure fun _ => q.1.snoc (next (n + 1) q.1) c)
      (hs₁.extend hext) hl₁ h₂

theorem fractionLE_prefix (L : List UInt8) :
    FractionLE (fun y : Digest => bl y.toBytes <+: L) (1 / 2 ^ 256) := by
  classical
  have hle : (1 : ℝ) ≤ 1 / 2 ^ 256 * (Fintype.card Digest : ℝ) := by
    rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by positivity)]
  by_cases h : ∃ y : Digest, bl y.toBytes <+: L
  · refine ⟨{Classical.choose h}, ?_, fun y hy => ?_⟩
    · rw [Finset.card_singleton]
      exact_mod_cast hle
    · rw [Finset.mem_singleton]
      exact digest_eq_of_prefix' hy (Classical.choose_spec h)
  · refine ⟨∅, ?_, fun y hy => absurd ⟨y, hy⟩ h⟩
    rw [Finset.card_empty, Nat.cast_zero]
    linarith

open Classical in
/-- The indicator that the bytes `pre` start the payload of `x₀`. -/
noncomputable def hitIndL (pre : List UInt8) (x₀ : DomainSep.KeyedInput) : ℝ :=
  if pre <+: bl x₀.payload then 1 else 0

/-- **A fixed query is a key of a run** only if the bytes `pre` the challenger holds after the
first message start its payload, or one of the at most `nT` lazily sampled answers starts it. -/
theorem prob_keys_byteFsProve_le (enc : Msg → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (hsamp : ∀ i, StepSafe (samp i)) (next : (i : ℕ) → Transcript Msg Ch i → Msg)
    (init : ChallengerState) {n nT : ℕ}
    (hQ : (byteFsProve enc samp next (n + 1) init).QueryBound nT) (x₀ : DomainSep.KeyedInput) :
    prob (fun _ P => x₀ ∈ P.keys) (byteFsProve enc samp next (n + 1) init) [] ≤
      hitIndL (bl (init.observeBytes (enc (next 0 .nil))).input) x₀ + nT * (1 / 2 ^ 256) := by
  classical
  set pre := bl (init.observeBytes (enc (next 0 .nil))).input
  have hb : prob (fun _ P => HasBad (fun _ _ (y : Digest) => bl y.toBytes <+: bl x₀.payload) P)
      (byteFsProve enc samp next (n + 1) init) [] ≤ nT * (1 / 2 ^ 256) :=
    prob_hasBad_le_on (P := fun _ => True) (by positivity) (fun _ _ _ h => absurd trivial h)
      (fun _ _ _ _ => fractionLE_prefix _) hQ.queryBoundOn
  unfold hitIndL
  by_cases hp : pre <+: bl x₀.payload
  · rw [ite_eq_left hp]
    exact (prob_le_one _ _ _).trans (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right hp, zero_add]
    refine le_trans (prob_mono_of_outcome fun p P hout hx => ?_) hb
    obtain ⟨-, hg⟩ := byteFsProve_chained enc samp hsamp next init n p P hout
    obtain ⟨d, hd⟩ := List.mem_keys.mp hx
    rcases hg _ hd with h | ⟨e, he, hpre⟩
    · exact absurd h hp
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem he
      exact ⟨s, e, t, rfl, Nat.zero_le _, hpre⟩

end Runs

/-! ## The abstract byte-level prover and simulator -/

section Abstract

variable {Ch : ℕ → Type} {k : ℕ} {Wt Vw Rnd : Type} {Core : (∀ j : Fin k, Ch j) → Type}

/-- **The byte-level prover at an abstract view**: uniform digests in rounds `i < k`, the view
`real c w r` at the challenge vector `c` of the first `k` rounds in round `k`, and the output
`out τ` of the transcript `τ`. -/
def byteProveA {S : Type} (real : (∀ j : Fin k, Ch j) → Wt → Rnd → Vw)
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (s : S) (w : Wt) (ρ : (Fin k → Digest) × Rnd) :
    OracleComp ByteAns ByteArray :=
  (byteFsProve (encMsg encView) (samp s) (Zk.Hiding.hNext k ρ.1 fun c => real c w ρ.2) (k + 1)
      (init s)).bind fun p => .pure (out p.1)

/-- The witness-free code of the simulator at an abstract view: `sim c (core c)` in round `k`. -/
def byteSimCodeA {S : Type} (sim : ∀ c, Core c → Vw)
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (s : S) (ρ : (Fin k → Digest) × ∀ c, Core c) :
    OracleComp ByteAns ByteArray :=
  (byteFsProve (encMsg encView) (samp s) (Zk.Hiding.hNext k ρ.1 fun c => sim c (ρ.2 c)) (k + 1)
      (init s)).bind fun p => .pure (out p.1)

/-- The simulator at an abstract view: `progSim` of `byteSimCodeA` with `B` digests. -/
noncomputable def byteSimA {S : Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sim : ∀ c, Core c → Vw)
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (B : ℕ) :
    S → ((Fin k → Digest) × ∀ c, Core c) × (Fin B → Digest) → ByteArray × Log ByteAns :=
  progSim (byteSimCodeA sim samp encView out init) B

/-- **Algebraic honest-verifier zero knowledge**: for every good challenge vector and every
honest witness, the real view and the simulated view have the same distribution. -/
def AlgHvzk [Fintype Rnd] [∀ c, Fintype (Core c)] (real : (∀ j : Fin k, Ch j) → Wt → Rnd → Vw)
    (sim : ∀ c, Core c → Vw) (Honest : Wt → Prop) (Good : (∀ j : Fin k, Ch j) → Prop) : Prop :=
  ∀ c, Good c → ∀ w, Honest w → ∀ y, unifMass (real c w) y = unifMass (sim c) y

/-- **Bad challenges at an abstract view.** For every choice of the commitments and of the view,
the run of the first `k` rounds ends with a challenge vector that is not good with probability at
most `ε`. -/
def BadA (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (init : ChallengerState) (Good : (∀ j : Fin k, Ch j) → Prop)
    (ε : ℝ) : Prop :=
  ∀ (hs : Fin k → Digest) (V : (∀ j : Fin k, Ch j) → Vw),
    prob (fun p _ => ¬ Good (Zk.Hiding.chals p.1))
      (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) k init) [] ≤ ε

theorem hNext_self {H V0 : Type} (hs : Fin k → H) (V : (∀ j : Fin k, Ch j) → V0)
    (t : Transcript (H ⊕ V0) Ch k) :
    Zk.Hiding.hNext k hs V k t = .inr (V (Zk.Hiding.chals t)) := by
  unfold Zk.Hiding.hNext
  rw [dite_eq_right (lt_irrefl k)]
  rfl

theorem hNext_zero {H V0 : Type} (hk : 0 < k) (hs : Fin k → H) (V : (∀ j : Fin k, Ch j) → V0)
    (t : Transcript (H ⊕ V0) Ch 0) : Zk.Hiding.hNext k hs V 0 t = .inl (hs ⟨0, hk⟩) := by
  unfold Zk.Hiding.hNext
  rw [dite_eq_left hk]

/-- The run of `k + 1` rounds is the run of the first `k` rounds, at any view, followed by the
view message. -/
theorem byteFsProve_hNext_bind {V0 β : Type} (enc : Digest ⊕ V0 → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (hs : Fin k → Digest) (V V₀ : (∀ j : Fin k, Ch j) → V0) (init : ChallengerState)
    (g : Transcript (Digest ⊕ V0) Ch (k + 1) × ChallengerState → OracleComp ByteAns β) :
    (byteFsProve enc samp (Zk.Hiding.hNext k hs V) (k + 1) init).bind g =
      (byteFsProve enc samp (Zk.Hiding.hNext k hs V₀) k init).bind fun p =>
        ((samp k (p.2.observeBytes (enc (.inr (V (Zk.Hiding.chals p.1)))))).bind fun q =>
          .pure (p.1.snoc (.inr (V (Zk.Hiding.chals p.1))) q.1, q.2)).bind g := by
  rw [byteFsProve_succ, bind_assoc, byteFsProve_hNext_prefix enc samp hs V V₀ k le_rfl init]
  refine congrArg _ (funext fun p => ?_)
  rw [hNext_self]

/-- Round `k` and the output: absorb the message `m`, sample the last challenge, output the
transcript's bytes. -/
def roundK {Vw : Type}
    (sampK : ChallengerState → OracleComp ByteAns (Ch k × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (p : Transcript (Digest ⊕ Vw) Ch k × ChallengerState) (m : Digest ⊕ Vw) :
    OracleComp ByteAns ByteArray :=
  ((sampK (p.2.observeBytes (encMsg encView m))).bind fun q =>
    .pure (p.1.snoc m q.1, q.2)).bind fun p => .pure (out p.1)

/-- **Byte-level HVZK from the bad-challenge bound, at an abstract view.** -/
theorem lazyHvzk_byteProveA {S : Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    [Fintype Rnd] [Nonempty Rnd] [∀ c, Fintype (Core c)] [∀ c, Nonempty (Core c)]
    (real : (∀ j : Fin k, Ch j) → Wt → Rnd → Vw) (sim : ∀ c, Core c → Vw)
    {Honest : Wt → Prop} {Good : (∀ j : Fin k, Ch j) → Prop}
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (hA : AlgHvzk real sim Honest Good) {ε : ℝ}
    (hbad : ∀ s, BadA (samp s) encView (init s) Good ε) (Q2 : ℕ) :
    LazyHvzk (fun (_ : S) w => Honest w) (byteProveA real samp encView out init)
      (byteSimCodeA sim samp encView out init) Q2 ε := by
  intro s w hw Dst _
  have hF0 : ∀ (a : ByteArray) (l : Log ByteAns), 0 ≤ expect accept (Dst a) l :=
    fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hF1 : ∀ (a : ByteArray) (l : Log ByteAns), expect accept (Dst a) l ≤ 1 :=
    fun _ _ => expect_le_one_of accept_le_one _ _
  have key : ∀ hs : Fin k → Digest,
      |avg (fun r : Rnd => expect (fun π P => expect accept (Dst π) P)
          (byteProveA real samp encView out init s w (hs, r)) []) -
        avg (fun core : (∀ c, Core c) => expect (fun π P => expect accept (Dst π) P)
          (byteSimCodeA sim samp encView out init s (hs, core)) [])| ≤ ε := by
    intro hs
    have hR : ∀ r, byteProveA real samp encView out init s w (hs, r) =
        (byteFsProve (encMsg encView) (samp s)
          (Zk.Hiding.hNext k hs fun c => sim c (Classical.arbitrary _)) k (init s)).bind
          fun b => roundK (samp s k) encView out b (.inr (real (Zk.Hiding.chals b.1) w r)) :=
      fun r => byteFsProve_hNext_bind (encMsg encView) (samp s) hs (fun c => real c w r)
        (fun c => sim c (Classical.arbitrary _)) (init s) (fun p => .pure (out p.1))
    have hS : ∀ core : ∀ c, Core c, byteSimCodeA sim samp encView out init s (hs, core) =
        (byteFsProve (encMsg encView) (samp s)
          (Zk.Hiding.hNext k hs fun c => sim c (Classical.arbitrary _)) k (init s)).bind
          fun b => roundK (samp s k) encView out b
            (.inr (sim (Zk.Hiding.chals b.1) (core (Zk.Hiding.chals b.1)))) :=
      fun core => byteFsProve_hNext_bind (encMsg encView) (samp s) hs (fun c => sim c (core c))
        (fun c => sim c (Classical.arbitrary _)) (init s) (fun p => .pure (out p.1))
    have hgood : ∀ b : Transcript (Digest ⊕ Vw) Ch k × ChallengerState,
        Good (Zk.Hiding.chals b.1) → ∀ φ : Digest ⊕ Vw → ℝ,
          avg (fun r : Rnd => φ (.inr (real (Zk.Hiding.chals b.1) w r))) =
            avg (fun core : (∀ c, Core c) =>
              φ (.inr (sim (Zk.Hiding.chals b.1) (core (Zk.Hiding.chals b.1))))) := by
      intro b hb φ
      rw [avg_eval (β := Core) (Zk.Hiding.chals b.1)
        (fun x => φ (.inr (sim (Zk.Hiding.chals b.1) x)))]
      exact avg_comp_eq_of_unifMass (hA _ hb w hw) (fun v => φ (.inr v))
    have hmain := abs_avg_bind_sub_le_prob (R := Rnd) (R₂ := ∀ c, Core c)
      (F := fun π P => expect accept (Dst π) P)
      (byteFsProve (encMsg encView) (samp s)
        (Zk.Hiding.hNext k hs fun c => sim c (Classical.arbitrary _)) k (init s))
      (roundK (samp s k) encView out)
      (fun b r => .inr (real (Zk.Hiding.chals b.1) w r))
      (fun b core => .inr (sim (Zk.Hiding.chals b.1) (core (Zk.Hiding.chals b.1))))
      (fun b => Good (Zk.Hiding.chals b.1)) hgood hF0 hF1 []
    have hR' : (fun r : Rnd => expect (fun π P => expect accept (Dst π) P)
        (byteProveA real samp encView out init s w (hs, r)) []) = _ :=
      funext fun r => congrArg (fun c => expect (fun π P => expect accept (Dst π) P) c []) (hR r)
    have hS' : (fun core : (∀ c, Core c) => expect (fun π P => expect accept (Dst π) P)
        (byteSimCodeA sim samp encView out init s (hs, core)) []) = _ :=
      funext fun core =>
        congrArg (fun c => expect (fun π P => expect accept (Dst π) P) c []) (hS core)
    rw [hR', hS']
    exact hmain.trans (hbad s hs _)
  rw [avg_prod, avg_prod]
  calc _ ≤ avg (fun hs : Fin k → Digest =>
          |avg (fun r : Rnd => expect (fun π P => expect accept (Dst π) P)
            (byteProveA real samp encView out init s w (hs, r)) []) -
          avg (fun core : (∀ c, Core c) => expect (fun π P => expect accept (Dst π) P)
            (byteSimCodeA sim samp encView out init s (hs, core)) [])|) :=
        abs_avg_sub_le_avg _ _
    _ ≤ avg (fun _ : Fin k → Digest => ε) := avg_mono key
    _ = ε := avg_const ε

/-- The indicator that the bytes `A`, then the bytes of the digest `h`, start the payload of
`x₀`. -/
noncomputable def hitInd (A : List UInt8) (x₀ : DomainSep.KeyedInput) (h : Digest) : ℝ :=
  hitIndL (A ++ bl h.toBytes) x₀

theorem avg_hitInd_le (hk : 0 < k) (A : List UInt8) (x₀ : DomainSep.KeyedInput) :
    avg (fun hs : Fin k → Digest => hitInd A x₀ (hs ⟨0, hk⟩)) ≤ 1 / 2 ^ 256 := by
  classical
  rw [avg_eval (β := fun _ : Fin k => Digest) ⟨0, hk⟩ (hitInd A x₀)]
  by_cases h : ∃ d : Digest, A ++ bl d.toBytes <+: bl x₀.payload
  · obtain ⟨d₀, hd₀⟩ := h
    have hpt : ∀ d, hitInd A x₀ d ≤ if d = d₀ then 1 else 0 := fun d => by
      unfold hitInd hitIndL
      by_cases hd : A ++ bl d.toBytes <+: bl x₀.payload
      · rw [ite_eq_left hd, ite_eq_left (digest_eq_of_prefix hd hd₀)]
      · rw [ite_eq_right hd]
        split_ifs <;> norm_num
    refine (avg_mono hpt).trans (le_of_eq ?_)
    rw [avg_indicator, Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton,
      card_digest, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  · have h0 : ∀ d, hitInd A x₀ d = 0 := fun d => by
      unfold hitInd hitIndL
      exact ite_eq_right fun hd => h ⟨d, hd⟩
    rw [show hitInd A x₀ = fun _ => 0 from funext h0, avg_zero]
    positivity

/-- **One run with fixed commitments**: a fixed query is a key with probability at most the
indicator that the first commitment starts its payload after the initial input, plus
`nT / 2^256`. -/
theorem prob_keys_hNext_le {β : Type} (hk : 0 < k) (encView : Vw → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (hsamp : ∀ i, StepSafe (samp i)) (hs : Fin k → Digest) (V : (∀ j : Fin k, Ch j) → Vw)
    (init : ChallengerState) {nT : ℕ}
    (hQ : (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) (k + 1) init).QueryBound
      nT)
    (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → β) (x₀ : DomainSep.KeyedInput) :
    prob (fun _ P => x₀ ∈ P.keys)
        ((byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) (k + 1) init).bind
          fun p => .pure (out p.1)) [] ≤
      hitInd (bl init.input) x₀ (hs ⟨0, hk⟩) + nT * (1 / 2 ^ 256) := by
  have hb : prob (fun _ P => x₀ ∈ P.keys)
      ((byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) (k + 1) init).bind
        fun p => .pure (out p.1)) [] =
      prob (fun _ P => x₀ ∈ P.keys)
        (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) (k + 1) init) [] := by
    simp only [prob, expect_bind, expect_pure]
  have hpre : bl (init.observeBytes (encMsg encView (Zk.Hiding.hNext k hs V 0 .nil))).input =
      bl init.input ++ bl (hs ⟨0, hk⟩).toBytes := by
    rw [hNext_zero hk, observeBytes_input, encMsg_inl, bl_append]
  have h := prob_keys_byteFsProve_le (encMsg encView) samp hsamp (Zk.Hiding.hNext k hs V) init
    hQ x₀
  rw [hpre] at h
  rw [hb]
  exact h

/-- **Unpredictability of the honest prover's queries, at an abstract view.** -/
theorem proverUnpredictable_byteProveA {S : Type} [Fintype Rnd] [Nonempty Rnd]
    (Rel : S → Wt → Prop) (real : (∀ j : Fin k, Ch j) → Wt → Rnd → Vw)
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (hk : 0 < k) (hsamp : ∀ s i, StepSafe (samp s i)) {nT : ℕ}
    (hQ : ∀ s hs V, (byteFsProve (encMsg encView) (samp s) (Zk.Hiding.hNext k hs V) (k + 1)
      (init s)).QueryBound nT) :
    ProverUnpredictable Rel (byteProveA real samp encView out init) (keyUnpred nT) := by
  intro s w _ x
  rw [avg_prod]
  calc avg (fun hs => avg fun r => prob (fun _ P => x ∈ P.keys)
          (byteProveA real samp encView out init s w (hs, r)) [])
      ≤ avg (fun hs : Fin k → Digest =>
          hitInd (bl (init s).input) x (hs ⟨0, hk⟩) + nT * (1 / 2 ^ 256)) :=
        avg_mono fun hs => (avg_mono fun r => prob_keys_hNext_le hk encView (samp s) (hsamp s) hs
          _ (init s) (hQ s hs _) out x).trans (le_of_eq (avg_const _))
    _ ≤ 1 / 2 ^ 256 + nT * (1 / 2 ^ 256) := by
        rw [avg_add, avg_const]
        linarith [avg_hitInd_le hk (bl (init s).input) x]
    _ = keyUnpred nT := by unfold keyUnpred; ring

/-- The probability that a fixed query is a key of the lazily sampled log is the fraction of
programmed answers for which it is a key of the programmed log. -/
theorem prob_keys_eq_avg_progRun {α : Type} (c : OracleComp ByteAns α) {n B : ℕ}
    (hc : c.QueryBound n) (hnB : n ≤ B) (x : DomainSep.KeyedInput) :
    prob (fun _ P => x ∈ P.keys) c [] =
      avg (fun ω : Fin B → Digest =>
        if x ∈ (progRun c [] (List.ofFn ω)).2.keys then (1 : ℝ) else 0) := by
  unfold prob
  rw [expect_eq_avg_progRun _ c n B hc hnB []]
  congr 1
  funext ω
  split_ifs <;> rfl

/-- **Unpredictability of the simulator's programmed queries, at an abstract view.** -/
theorem simUnpredictable_byteSimA {S : Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    [∀ c, Fintype (Core c)] [∀ c, Nonempty (Core c)]
    (Rel : S → Wt → Prop) (sim : ∀ c, Core c → Vw)
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (out : Transcript (Digest ⊕ Vw) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (hk : 0 < k) (hsamp : ∀ s i, StepSafe (samp s i)) {nT B : ℕ}
    (hQ : ∀ s hs V, (byteFsProve (encMsg encView) (samp s) (Zk.Hiding.hNext k hs V) (k + 1)
      (init s)).QueryBound nT) (hB : nT ≤ B) :
    SimUnpredictable Rel (byteSimA sim samp encView out init B) (keyUnpred nT) := by
  intro s w _ x
  have hc : ∀ ρ, (byteSimCodeA sim samp encView out init s ρ).QueryBound nT := fun ρ => by
    have h := (hQ s ρ.1 fun c => sim c (ρ.2 c)).bind
      (g := fun p => (.pure (out p.1) : OracleComp ByteAns ByteArray)) (m := 0) fun _ => trivial
    exact h.mono (Nat.add_zero nT).le
  have h1 : ((Finset.univ.filter fun r' =>
        x ∈ (byteSimA sim samp encView out init B s r').2.keys).card : ℝ) /
        Fintype.card (((Fin k → Digest) × ∀ c, Core c) × (Fin B → Digest)) =
      avg (fun r' : ((Fin k → Digest) × ∀ c, Core c) × (Fin B → Digest) =>
        if x ∈ (byteSimA sim samp encView out init B s r').2.keys then (1 : ℝ) else 0) :=
    (avg_indicator _).symm
  rw [h1, avg_prod]
  have h2 : ∀ ρ : (Fin k → Digest) × ∀ c, Core c,
      avg (fun ω : Fin B → Digest =>
        if x ∈ (byteSimA sim samp encView out init B s (ρ, ω)).2.keys then (1 : ℝ) else 0) =
      prob (fun _ P => x ∈ P.keys) (byteSimCodeA sim samp encView out init s ρ) [] := fun ρ =>
    (prob_keys_eq_avg_progRun _ (hc ρ) hB x).symm
  simp only [h2]
  rw [avg_prod]
  calc avg (fun hs => avg fun core => prob (fun _ P => x ∈ P.keys)
          (byteSimCodeA sim samp encView out init s (hs, core)) [])
      ≤ avg (fun hs : Fin k → Digest =>
          hitInd (bl (init s).input) x (hs ⟨0, hk⟩) + nT * (1 / 2 ^ 256)) :=
        avg_mono fun hs => (avg_mono fun core => prob_keys_hNext_le hk encView (samp s)
          (hsamp s) hs _ (init s) (hQ s hs _) out x).trans (le_of_eq (avg_const _))
    _ ≤ 1 / 2 ^ 256 + nT * (1 / 2 ^ 256) := by
        rw [avg_add, avg_const]
        linarith [avg_hitInd_le hk (bl (init s).input) x]
    _ = keyUnpred nT := by unfold keyUnpred; ring

end Abstract

/-! ## The single-circuit model -/

section Hiding

variable {d WR m k : ℕ}

/-- **`HidingByteHvzkFromBadGen` holds**: `lazyHvzk_byteProveA` at the views of `Zk.Hiding`, whose
algebraic HVZK is `hiding_hvzk`. -/
theorem hidingByteHvzkFromBadGen_holds {S : Type}
    (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) : HidingByteHvzkFromBadGen C samp dec encView out init :=
  fun hC _ hbad Q2 =>
    lazyHvzk_byteProveA (Core := fun c => Zk.Hiding.Core C (dec c))
      (Honest := fun t => Zk.Hiding.Honest C t) (Good := fun c => Zk.Hiding.Good C (dec c))
      (fun c t r => Zk.Hiding.realView C (dec c) t r) (fun c => Zk.Hiding.assemble (dec c))
      samp encView out init (by intro c hg t hw y; exact Zk.Hiding.hiding_hvzk hC hg hw y) hbad Q2

/-- **`HidingByteUnpredictableGen` from the shape of the challenge procedure**: at least one
commitment round, a `StepSafe` challenge procedure, at most `nT` queries in a run, and `nT ≤ B`
programmed digests. -/
theorem hidingByteUnpredictableGen_of {S : Type}
    (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) {B nT : ℕ} (hk : 0 < k) (hsamp : ∀ s i, StepSafe (samp s i))
    (hQ : ∀ s hs V, (byteFsProve (encMsg encView) (samp s) (Zk.Hiding.hNext k hs V) (k + 1)
      (init s)).QueryBound nT) (hB : nT ≤ B) :
    HidingByteUnpredictableGen C samp dec encView out init B nT :=
  ⟨proverUnpredictable_byteProveA _ (fun c t r => Zk.Hiding.realView C (dec c) t r) samp encView
      out init hk hsamp hQ,
    simUnpredictable_byteSimA (Core := fun c => Zk.Hiding.Core C (dec c)) _
      (fun c => Zk.Hiding.assemble (dec c)) samp encView out init hk hsamp hQ hB⟩

/-- **The batch HVZK obligation of `P3/ByteZk.lean` holds.** -/
theorem hidingByteHvzkFromBad_holds (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) : HidingByteHvzkFromBad C samp dec encView toBatch init :=
  hidingByteHvzkFromBad_of_gen C samp dec encView toBatch init
    (hidingByteHvzkFromBadGen_holds C _ dec encView _ _)

/-- **The batch unpredictability obligation of `P3/ByteZk.lean`**, from the shape of the
challenge procedure. -/
theorem hidingByteUnpredictable_of_safe (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) {B nT : ℕ} (hk : 0 < k) (hsamp : ∀ i, StepSafe (samp i))
    (hQ : ∀ hs V, (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) (k + 1)
      init).QueryBound nT) (hB : nT ≤ B) :
    HidingByteUnpredictable C samp dec encView toBatch init B nT :=
  hidingByteUnpredictable_of_gen C samp dec encView toBatch init B nT
    (hidingByteUnpredictableGen_of C _ dec encView _ _ hk (fun _ => hsamp) (fun _ => hQ) hB)

/-- **Unpredictability at the shipped batch challenger.** -/
theorem hidingByteUnpredictable_shipped (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (key : Wire.ZkKey) {B nT : ℕ} (hk : 0 < k)
    (hQ : ∀ hs V, (byteFsProve (encMsg encView) (shippedSamp sched read grindFuel)
      (Zk.Hiding.hNext k hs V) (k + 1) (v6ZkBatchInit key)).QueryBound nT) (hB : nT ≤ B) :
    HidingByteUnpredictable C (shippedSamp sched read grindFuel) dec encView toBatch
      (v6ZkBatchInit key) B nT :=
  hidingByteUnpredictable_of_safe C _ dec encView toBatch _ hk
    (stepSafe_shippedSampWith .v6ZkBatch sched read grindFuel) hQ hB

/-- **Unpredictability at the single-proof challenger.** -/
theorem hidingByteUnpredictableGen_single (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toProof : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkShardProof)
    (pub : SinglePublic) {B nT : ℕ} (hk : 0 < k)
    (hQ : ∀ claims hs V, (byteFsProve (encMsg encView)
      (singleSamp sched read grindFuel pub.logDegrees claims) (Zk.Hiding.hNext k hs V) (k + 1)
      (singleInit pub)).QueryBound nT) (hB : nT ≤ B) :
    HidingByteUnpredictableGen C (singleSamp sched read grindFuel pub.logDegrees) dec encView
      (fun τ => Wire.encodeZkSingle (toProof τ)) (fun _ => singleInit pub) B nT :=
  hidingByteUnpredictableGen_of C _ dec encView _ _ hk
    (fun claims => stepSafe_singleSamp sched read grindFuel pub.logDegrees claims) hQ hB

end Hiding

/-! ## Circuits of several heights -/

section Heights

open Cryptix.CertiFRI.Zk Cryptix.CertiFRI.Zk.HidingHeights Module

variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [Fintype F] [Fintype K]
  {d n w S P R WR : ℕ} {Ch : ℕ → Type} {k : ℕ}

/-- A core sample of the simulator for several heights exists. -/
instance instNonemptyHCore {C : HCircuit F K d n w S P R} (ch : HChal C WR) :
    Nonempty (HCore ch) :=
  ⟨(((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
    fun _ _ _ => (0, fun _ => 0)), (fun _ => 0, fun _ _ => 0), fun _ => 0)⟩

/-- The prover's randomness for several heights is inhabited. -/
instance instNonemptyRandH {C : HCircuit F K d n w S P R} : Nonempty (Rand C WR) :=
  ⟨(((fun _ _ _ => 0, fun _ _ _ => 0), fun _ _ _ _ => 0), fun _ _ => 0)⟩

/-- The view for several heights: the challenge vector of the first `k` rounds, and the view of
`Zk.HidingHeights` at its decoding, with an FRI part of type `β c`. -/
abbrev HeightsView (C : HCircuit F K d n w S P R) (dec : (∀ j : Fin k, Ch j) → HChal C WR)
    (β : (∀ j : Fin k, Ch j) → Type) : Type :=
  Σ c : (∀ j : Fin k, Ch j), HView (dec c) (β c)

/-- The witness for several heights: the traces and the initial accumulators. -/
abbrev HeightsWitness (n w P : ℕ) (F K : Type) [Field F] : Type :=
  (Fin n → Fin w → F[X]) × (Fin P → K)

/-- The real view for several heights, with the FRI view map `V c`. -/
noncomputable def heightsReal (C : HCircuit F K d n w S P R)
    (dec : (∀ j : Fin k, Ch j) → HChal C WR) {β : (∀ j : Fin k, Ch j) → Type}
    (V : ∀ c, K[X] → (Fin R → K[X]) → β c) (c : ∀ j : Fin k, Ch j)
    (wt : HeightsWitness n w P F K) (r : Rand C WR) : HeightsView C dec β :=
  ⟨c, realView C (dec c) (V c) wt.1 wt.2 r⟩

/-- The simulated view for several heights. -/
noncomputable def heightsSim (C : HCircuit F K d n w S P R)
    (dec : (∀ j : Fin k, Ch j) → HChal C WR) {β : (∀ j : Fin k, Ch j) → Type}
    (V : ∀ c, K[X] → (Fin R → K[X]) → β c) (c : ∀ j : Fin k, Ch j) (core : HCore (dec c)) :
    HeightsView C dec β :=
  ⟨c, assemble (dec c) (V c) core⟩

/-- Good challenges for several heights: `HGood`, and the roll-in simulation property of the FRI
view map. -/
def HeightsGood (C : HCircuit F K d n w S P R) (dec : (∀ j : Fin k, Ch j) → HChal C WR)
    {β : (∀ j : Fin k, Ch j) → Type} (V : ∀ c, K[X] → (Fin R → K[X]) → β c)
    (c : ∀ j : Fin k, Ch j) : Prop :=
  HGood C (dec c) ∧ RollSim (V c) (rollPts (dec c)) (rollDeg C)
    (maskQuot (dec c).ζ ((dec c).xs 0)) (2 * C.N 0 - (finrank F K + (dec c).mq 0))

/-- **Algebraic HVZK for several heights** (`hiding_hvzk_heights`). -/
theorem algHvzk_heights (C : HCircuit F K d n w S P R) (hC : HShapeOk C)
    (dec : (∀ j : Fin k, Ch j) → HChal C WR) {β : (∀ j : Fin k, Ch j) → Type}
    (V : ∀ c, K[X] → (Fin R → K[X]) → β c) :
    AlgHvzk (Core := fun c => HCore (dec c)) (heightsReal C dec V) (heightsSim C dec V)
      (fun wt : HeightsWitness n w P F K => HHonest C wt.1 wt.2) (HeightsGood C dec V) := by
  intro c hg wt hw y
  exact unifMass_comp_eq_of_eq' (fun z => hiding_hvzk_heights hC hg.1 hw hg.2 z)
    (fun v => (⟨c, v⟩ : HeightsView C dec β)) y

theorem AlgHvzk.mono_good {Wt Vw Rnd : Type} {Core : (∀ j : Fin k, Ch j) → Type} [Fintype Rnd]
    [∀ c, Fintype (Core c)] {real : (∀ j : Fin k, Ch j) → Wt → Rnd → Vw}
    {sim : ∀ c, Core c → Vw} {Honest : Wt → Prop} {Good Good' : (∀ j : Fin k, Ch j) → Prop}
    (h : AlgHvzk real sim Honest Good) (hG : ∀ c, Good' c → Good c) :
    AlgHvzk real sim Honest Good' := by
  intro c hg
  exact h c (hG c hg)

/-- **Byte-level HVZK from the bad-challenge bound, for several heights.** -/
theorem lazyHvzk_heights {Sx : Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (C : HCircuit F K d n w S P R) (hC : HShapeOk C) (dec : (∀ j : Fin k, Ch j) → HChal C WR)
    {β : (∀ j : Fin k, Ch j) → Type} (V : ∀ c, K[X] → (Fin R → K[X]) → β c)
    (samp : Sx → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : HeightsView C dec β → ByteArray)
    (out : Transcript (Digest ⊕ HeightsView C dec β) Ch (k + 1) → ByteArray)
    (init : Sx → ChallengerState) {ε : ℝ}
    (hbad : ∀ s, BadA (samp s) encView (init s) (HeightsGood C dec V) ε) (Q2 : ℕ) :
    LazyHvzk (fun (_ : Sx) (wt : HeightsWitness n w P F K) => HHonest C wt.1 wt.2)
      (byteProveA (heightsReal C dec V) samp encView out init)
      (byteSimCodeA (Core := fun c => HCore (dec c)) (heightsSim C dec V) samp encView out init)
      Q2 ε :=
  lazyHvzk_byteProveA _ _ samp encView out init (algHvzk_heights C hC dec V) hbad Q2

/-- The conditions of `hiding_hvzk_heights_fri` on the challenges and the folding schedule. -/
structure FriGood (C : HCircuit F K d n w S P R) (ch : HChal C WR) (rs : List (ℕ × K))
    (Q : ℕ → Set K) (Pq : ℕ → Finset K) (s : Fin R → K) : Prop where
  hlen : rs.length = R
  hrs : ∀ p ∈ rs, 0 < p.1
  hA : 2 ≤ mrArity rs 0
  hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ Pq i
  hxQ : ∀ k, algebraMap F K (ch.xs 0 k) ∈ Q 0
  hβ : (conjQuot F ch.ζ).eval (mrChal rs 0) ≠ 0
  hinj : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot F ch.ζ).roots}
  hdisj : ∀ ρ ∈ (conjQuot F ch.ζ).roots, ρ ^ mrArity rs 0 ∉ Pq 1
  hD : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0
  hEdeg : mrArity rs 0 * (finrank F K - 1 + (Pq 1).card) + 1 < 2 * C.N 0 - 1
  hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1), s k * y ∈ rollPts ch k
  hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < 2 * C.N 0 - 1

/-- The FRI part of the view of multi-arity folding with roll-ins, at the folding schedule
`rs c`, the folding weights `cw c`, the query sets `Q c`, `Pq c` and the rescalings `s c` of the
challenge vector `c`. -/
abbrev FriPart (rs : (∀ j : Fin k, Ch j) → List (ℕ × K)) (Q : (∀ j : Fin k, Ch j) → ℕ → Set K)
    (Pq : (∀ j : Fin k, Ch j) → ℕ → Finset K) (c : ∀ j : Fin k, Ch j) : Type :=
  ((j : Fin (rs c).length) → Q c j → K) × ((i : Fin (rs c).length) → Pq c ((i : ℕ) + 1) → K) ×
    K[X]

/-- The FRI view map of multi-arity folding with roll-ins at the challenge vector `c`. -/
noncomputable def friView (rs : (∀ j : Fin k, Ch j) → List (ℕ × K))
    (cw : (∀ j : Fin k, Ch j) → ℕ → K) (Q : (∀ j : Fin k, Ch j) → ℕ → Set K)
    (Pq : (∀ j : Fin k, Ch j) → ℕ → Finset K) (s : (∀ j : Fin k, Ch j) → Fin R → K)
    (c : ∀ j : Fin k, Ch j) : K[X] → (Fin R → K[X]) → FriPart rs Q Pq c :=
  fun G Wf => multiRollView (rs c) (cw c) (Q c) (Pq c) (mrRescale (s c) Wf) G

/-- Good challenges for several heights with the multi-arity FRI view. -/
def HeightsFriGood (C : HCircuit F K d n w S P R) (dec : (∀ j : Fin k, Ch j) → HChal C WR)
    (rs : (∀ j : Fin k, Ch j) → List (ℕ × K)) (Q : (∀ j : Fin k, Ch j) → ℕ → Set K)
    (Pq : (∀ j : Fin k, Ch j) → ℕ → Finset K) (s : (∀ j : Fin k, Ch j) → Fin R → K)
    (c : ∀ j : Fin k, Ch j) : Prop :=
  HGood C (dec c) ∧ FriGood C (dec c) (rs c) (Q c) (Pq c) (s c)

omit [Fintype F] in
theorem heightsGood_of_fri (C : HCircuit F K d n w S P R) (hC : HShapeOk C) (hR : 0 < R)
    (dec : (∀ j : Fin k, Ch j) → HChal C WR) (rs : (∀ j : Fin k, Ch j) → List (ℕ × K))
    (cw : (∀ j : Fin k, Ch j) → ℕ → K) (Q : (∀ j : Fin k, Ch j) → ℕ → Set K)
    (Pq : (∀ j : Fin k, Ch j) → ℕ → Finset K) (s : (∀ j : Fin k, Ch j) → Fin R → K)
    (c : ∀ j : Fin k, Ch j) (h : HeightsFriGood C dec rs Q Pq s c) :
    HeightsGood C dec (friView rs cw Q Pq s) c :=
  ⟨h.1, multiRoll_rollSim (h.1.xs_inj 0) (natDegree_minpoly_of_prime hC.prime h.1.ζ_out)
    hC.two_le h.2.hlen hR h.2.hrs h.2.hA (cw c) (Q c) (Pq c) h.2.hQP h.2.hxQ h.2.hβ h.2.hinj
    h.2.hdisj h.2.hD h.2.hEdeg (s c) (rollPts (dec c)) (rollDeg C) h.2.hPt h.2.hnW⟩

/-- **Byte-level HVZK from the bad-challenge bound, for several heights with the multi-arity FRI
view** (`hiding_hvzk_heights_fri`). -/
theorem lazyHvzk_heightsFri {Sx : Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (C : HCircuit F K d n w S P R) (hC : HShapeOk C) (hR : 0 < R)
    (dec : (∀ j : Fin k, Ch j) → HChal C WR) (rs : (∀ j : Fin k, Ch j) → List (ℕ × K))
    (cw : (∀ j : Fin k, Ch j) → ℕ → K) (Q : (∀ j : Fin k, Ch j) → ℕ → Set K)
    (Pq : (∀ j : Fin k, Ch j) → ℕ → Finset K) (s : (∀ j : Fin k, Ch j) → Fin R → K)
    (samp : Sx → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : HeightsView C dec (FriPart rs Q Pq) → ByteArray)
    (out : Transcript (Digest ⊕ HeightsView C dec (FriPart rs Q Pq)) Ch (k + 1) → ByteArray)
    (init : Sx → ChallengerState) {ε : ℝ}
    (hbad : ∀ s', BadA (samp s') encView (init s') (HeightsFriGood C dec rs Q Pq s) ε)
    (Q2 : ℕ) :
    LazyHvzk (fun (_ : Sx) (wt : HeightsWitness n w P F K) => HHonest C wt.1 wt.2)
      (byteProveA (heightsReal C dec (friView rs cw Q Pq s)) samp encView out init)
      (byteSimCodeA (Core := fun c => HCore (dec c)) (heightsSim C dec (friView rs cw Q Pq s))
        samp encView out init) Q2 ε :=
  lazyHvzk_byteProveA _ _ samp encView out init
    ((algHvzk_heights C hC dec _).mono_good (heightsGood_of_fri C hC hR dec rs cw Q Pq s))
    hbad Q2

/-- **Unpredictability for several heights**: the prover and the simulator, from the shape of
the challenge procedure. -/
theorem unpredictable_heights {Sx : Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (C : HCircuit F K d n w S P R) (dec : (∀ j : Fin k, Ch j) → HChal C WR)
    {β : (∀ j : Fin k, Ch j) → Type} (V : ∀ c, K[X] → (Fin R → K[X]) → β c)
    (samp : Sx → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : HeightsView C dec β → ByteArray)
    (out : Transcript (Digest ⊕ HeightsView C dec β) Ch (k + 1) → ByteArray)
    (init : Sx → ChallengerState) {B nT : ℕ} (hk : 0 < k) (hsamp : ∀ s i, StepSafe (samp s i))
    (hQ : ∀ s hs V', (byteFsProve (encMsg encView) (samp s) (Zk.Hiding.hNext k hs V') (k + 1)
      (init s)).QueryBound nT) (hB : nT ≤ B) :
    ProverUnpredictable (fun (_ : Sx) (wt : HeightsWitness n w P F K) => HHonest C wt.1 wt.2)
        (byteProveA (heightsReal C dec V) samp encView out init) (keyUnpred nT) ∧
      SimUnpredictable (fun (_ : Sx) (wt : HeightsWitness n w P F K) => HHonest C wt.1 wt.2)
        (byteSimA (Core := fun c => HCore (dec c)) (heightsSim C dec V) samp encView out init B)
        (keyUnpred nT) :=
  ⟨proverUnpredictable_byteProveA _ _ samp encView out init hk hsamp hQ,
    simUnpredictable_byteSimA _ _ samp encView out init hk hsamp hQ hB⟩

end Heights

end Cryptix.CertiFRI.P3.ByteZk
