import CertiFriProofs.P3.ByteTranscript
import CertiFriProofs.Theory.Oracle.Simulate

/-!
# The transcript hybrid: a byte-level experiment bounded by a field-level one

The links `ByteLinkObligation`, `ByteLinkObligationMultiArity` (`P3/ByteLink.lean`) and
`ByteLinkObligationPinned` (`P3/ByteLinkPinned.lean`) all bound an event of the byte-level
experiment (a byte-level adversary, then a byte-level verifier against the same oracle) by an
event of a field-level experiment (a field-level adversary, then the ideal verifier). This file
proves that bound once, for every byte-level verifier `V` and field-level verifier `accepts`,
from a *transcript simulator* (`TranscriptSimulator`): a stateful simulation of the byte-level
oracle by the field-level one.

## The simulator

A transcript simulator answers each fresh byte-level query with a computation against the
field-level oracle (Merkle queries by their relabelling, transcript queries by sponge steps and
spare queries) that keeps an invariant `Inv` between the byte-level log, its state and the
field-level log. It must

* cost at most `c` field-level queries per byte-level query (`queryBound`);
* answer every fresh query with a uniform digest, whatever its state (`uniform`), and extend the
  invariant (`fresh`);
* be *sound* (`sound`): when the byte-level log has no bad entry (`TranscriptBad`), the
  field-level log has no bad entry (`IdealBad`), and the byte-level verifier accepts an attempt
  against every oracle that agrees with the byte-level log, the field-level verifier accepts it
  against every oracle that agrees with the field-level log.

Repeated queries are answered from the byte-level log the simulation keeps (`OracleComp.memo`).

## The bad event of the byte-level log

`TranscriptBad l`: some answer of `l` is the digest of an earlier entry with another query (a
collision of digests), or is the 32-byte prefix of the payload of an earlier query (a transcript
query placed on a digest before that digest was an answer). Each fresh answer is bad with
probability at most `2 · |l| / 2 ^ 256`, so a computation with at most `n` queries leaves a bad
log with probability at most `n (n - 1) / 2 ^ 256` (`prob_transcriptBad_le`).

`spongeNextCollision`: two sponge entries of a field-level log with distinct queries and the same
next state. A computation with at most `n` field-level queries leaves one with probability at most
`n (n - 1) / 2 ^ 257` (`prob_spongeNextCollision_le`).

## The bound

`prob_byteExperiment_le_of_simulator`: for an adversary with at most `Q` queries and a verifier
computation with at most `N`, the simulated adversary `TranscriptSimulator.adversary` makes at
most `c · (Q + N)` field-level queries, and

```
P[byte-level verifier accepts ∧ E (attempt)]
  ≤ P[field-level verifier accepts ∧ E' (attempt)] + (Q + N)(Q + N - 1) / 2 ^ 256 + δ (c · (Q + N))
```

for every continuation that keeps the adversary's output, every `E'` implied by `E` and
acceptance by `V`, and `δ` a bound on `IdealBad`. The simulation is exact
(`OracleComp.prob_le_of_simulation`): the two additive terms are the bad events of the two logs,
and nothing is lost to sampling.
-/

namespace CertiFri.P3.ByteLinkHybrid

open CertiFri.Oracle CertiFri.Oracle.OracleComp Encoding ByteOracle ByteLink ByteTranscript

/-! ## The bad event of the byte-level log -/

/-- The digest `y` is the first 32 bytes of the payload of the query `x`. -/
def PrecedesAnswer (x : DomainSep.KeyedInput) (y : Digest) : Prop :=
  ∃ rest : ByteArray, x.payload = y.toBytes ++ rest

/-- A fresh answer `y` to `x` is bad with respect to the log `l`: it is the digest of an entry of
`l` with another query, or the 32-byte prefix of the payload of a query of `l`. -/
def TranscriptBadEntry (l : Log ByteAns) (x : DomainSep.KeyedInput) (y : ByteAns x) : Prop :=
  HitsDigest (fun _ (d : Digest) => some d) l x y ∨ ∃ e ∈ l, PrecedesAnswer e.1 y

/-- **The bad event of a byte-level log**: some entry is bad with respect to the entries before
it (`TranscriptBadEntry`). -/
def TranscriptBad (l : Log ByteAns) : Prop :=
  HasBad TranscriptBadEntry l

/-- A log without a bad entry has no collision of digests. -/
theorem not_digestCollision_of_not_transcriptBad {l : Log ByteAns} (h : ¬ TranscriptBad l) :
    ¬ DigestCollision l := by
  intro hc
  apply h
  obtain ⟨l₁, e, l₂, rfl, he⟩ := hasBad_iff.mp ((logCollision_iff_hasBad).mp hc)
  exact hasBad_iff.mpr ⟨l₁, e, l₂, rfl, .inl he⟩

/-- In a log without a bad entry, no query has as prefix of its payload the answer of an entry
that comes after it. -/
theorem not_precedesAnswer_of_not_transcriptBad {l₁ l₂ l₃ : Log ByteAns} {e e' : Sigma ByteAns}
    (h : ¬ TranscriptBad (l₁ ++ e :: l₂ ++ e' :: l₃)) : ¬ PrecedesAnswer e.1 e'.2 := by
  intro hp
  apply h
  refine hasBad_iff.mpr ⟨l₁ ++ e :: l₂, e', l₃, by simp, .inr ⟨e, by simp, hp⟩⟩

theorem fractionLE_precedesAnswer (x : DomainSep.KeyedInput) :
    FractionLE (fun y : Digest => PrecedesAnswer x y) (1 / 2 ^ 256) := by
  by_cases h : ∃ y₀, PrecedesAnswer x y₀
  · obtain ⟨y₀, r₀, h₀⟩ := h
    have hfr := FractionLE.eq y₀
    rw [card_digest, Nat.cast_pow, Nat.cast_ofNat] at hfr
    refine hfr.mono_left fun y ⟨r, hr⟩ => ?_
    rw [h₀] at hr
    exact DomainSep.digest_toBytes_injective
      (byteArray_append_inj hr.symm (by rw [digest_toBytes_size, digest_toBytes_size])).1
  · exact (FractionLE.false.mono_left fun y hy => h ⟨y, hy⟩).mono_right (by positivity)

theorem fractionLE_transcriptBadEntry (l : Log ByteAns) (x : DomainSep.KeyedInput) :
    FractionLE (TranscriptBadEntry l x) (2 * (l.length : ℝ) / 2 ^ 256) := by
  have h₁ := fractionLE_hitsDigest (obs := fun _ (d : Digest) => some d) (κ := 1 / 2 ^ 256)
    (by positivity) (fun x z => fractionLE_digest x z) l x
  have h₂ := FractionLE.exists_mem_list (p := fun (e : Sigma ByteAns) (y : Digest) =>
    PrecedesAnswer e.1 y) l fun e _ => fractionLE_precedesAnswer e.1
  exact (h₁.or h₂).mono_right (le_of_eq (by ring))

private theorem sum_range_two_mul (Q : ℕ) :
    ∑ i ∈ Finset.range Q, 2 * ((i : ℕ) : ℝ) / 2 ^ 256 = (Q : ℝ) * (Q - 1) / 2 ^ 256 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The byte-level log is bad with probability at most `n (n - 1) / 2 ^ 256`** after a
computation with at most `n` queries. -/
theorem prob_transcriptBad_le {α : Type} {c : OracleComp ByteAns α} {n : ℕ}
    (hc : c.QueryBound n) :
    prob (fun _ l => TranscriptBad l) c [] ≤ (n : ℝ) * (n - 1) / 2 ^ 256 := by
  refine (prob_hasBad_le (ε := fun i => 2 * (i : ℝ) / 2 ^ 256) (fun i => by positivity)
    (fun l x _ => fractionLE_transcriptBadEntry l x) hc).trans (le_of_eq ?_)
  exact sum_range_two_mul n

/-! ## Collisions of sponge states -/

section Sponge

variable {Msg : Type} {Chal : ℕ → Type} {T D : Type}

/-- The next sponge state of a sponge entry; nothing for a Merkle entry. -/
def spongeNextObs : (x : SpongeQuery Msg D (HashQuery T D)) → SpongeMerkleAnswer Msg Chal T D x →
    Option D
  | .chal _ _ _, y => some y.1
  | .other _, _ => none

/-- **A collision of sponge states**: two sponge entries with distinct queries and the same next
state. -/
def spongeNextCollision (l : Log (SpongeMerkleAnswer Msg Chal T D)) : Prop :=
  LogCollision spongeNextObs l

variable [Fintype D] [Nonempty D] [∀ i, Fintype (Chal i)] [∀ i, Nonempty (Chal i)]

omit [∀ i, Nonempty (Chal i)] in
theorem fractionLE_spongeNextObs (x : SpongeQuery Msg D (HashQuery T D)) (z : D) :
    FractionLE (fun y : SpongeMerkleAnswer Msg Chal T D x => spongeNextObs x y = some z)
      (1 / Fintype.card D) := by
  classical
  cases x with
  | chal i prev m =>
    change FractionLE (fun y : D × Chal i => some y.1 = some z) (1 / Fintype.card D)
    rw [fractionLE_iff_card_filter]
    have hfilter : (Finset.univ.filter fun y : D × Chal i => some y.1 = some z) =
        ({z} : Finset D) ×ˢ (Finset.univ : Finset (Chal i)) := by
      ext y
      simp [Prod.ext_iff, eq_comm]
    rw [hfilter, Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_prod,
      Nat.cast_mul, Finset.card_univ]
    have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, one_div_mul_cancel hD, one_mul]
  | other q =>
    exact (FractionLE.false.mono_left fun y hy => by simp [spongeNextObs] at hy).mono_right
      (by positivity)

variable [DecidableEq Msg] [DecidableEq D] [DecidableEq T]

/-- **Collisions of sponge states.** A computation with at most `n` queries to a sponge oracle
leaves a collision of sponge states with probability at most `n (n - 1) / (2 · |D|)`. -/
theorem prob_spongeNextCollision_le {α : Type} {c : OracleComp (SpongeMerkleAnswer Msg Chal T D) α}
    {n : ℕ} (hc : c.QueryBound n) :
    prob (fun _ l => spongeNextCollision l) c [] ≤ 1 / Fintype.card D * n * (n - 1) / 2 :=
  prob_logCollision_le (obs := spongeNextObs) (by positivity) fractionLE_spongeNextObs hc

end Sponge

/-! ## Transcript simulators -/

section Simulator

variable {X' : Type} (Y' : X' → Type) [DecidableEq X'] [∀ x', Fintype (Y' x')]
  [∀ x', Nonempty (Y' x')]

/-- **A transcript simulator** for the byte-level verifier `V` and the field-level verifier
`accepts`, with field-level bad event `IdealBad` and at most `c` field-level queries per fresh
byte-level query. See the module documentation. -/
structure TranscriptSimulator {Att : Type} (V : (DomainSep.KeyedInput → Digest) → Att → Bool)
    (accepts : (∀ x', Y' x') → Att → Bool) (IdealBad : Log Y' → Prop) (c : ℕ) : Type 1 where
  /-- The state of the simulator. -/
  σ : Type
  /-- The initial state. -/
  init : σ
  /-- The answer to a fresh byte-level query `x`, from the state and the byte-level log. -/
  step : σ → Log ByteAns → (x : DomainSep.KeyedInput) → OracleComp Y' (Digest × σ)
  /-- The invariant between the byte-level log, the state and the field-level log. -/
  Inv : Log ByteAns → σ → Log Y' → Prop
  inv_init : Inv [] init []
  /-- A fresh query costs at most `c` field-level queries. -/
  queryBound : ∀ s l x, (step s l x).QueryBound c
  /-- A fresh query extends the invariant by its answer. -/
  fresh : ∀ l s l' x, Inv l s l' → l.dlookup x = none →
    ∀ q l'', Outcome (step s l x) l' q l'' → Inv (l ++ [⟨x, q.1⟩]) q.2 l''
  /-- A fresh query gets a uniform digest. -/
  uniform : ∀ l s l' x, Inv l s l' → l.dlookup x = none → ∀ h : Digest → ℝ,
    expect (fun q _ => h q.1) (step s l x) l' = (∑ y, h y) / Fintype.card Digest
  /-- Acceptance by the byte-level verifier on a good byte-level log is acceptance by the
  field-level verifier on a good related field-level log. -/
  sound : ∀ l s l' a, Inv l s l' → ¬ TranscriptBad l → ¬ IdealBad l' →
    (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      V G a = true) →
    ∀ f : ∀ x', Y' x', (∀ x y, l'.dlookup x = some y → f x = y) → accepts f a = true

variable {Y'} {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
  {accepts : (∀ x', Y' x') → Att → Bool} {IdealBad : Log Y' → Prop} {c : ℕ}

/-- The field-level adversary of a transcript simulator: the byte-level experiment, simulated,
returning the byte-level adversary's output. -/
def TranscriptSimulator.adversary (S : TranscriptSimulator Y' V accepts IdealBad c) {A : Type}
    (verifyM : Att → OracleComp ByteAns Bool) (adv : OracleComp ByteAns A) (attempt : A → Att) :
    OracleComp Y' A :=
  (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, [])).bind
    fun p => .pure p.1.1

omit [∀ x', Nonempty (Y' x')] in
theorem TranscriptSimulator.simInv (S : TranscriptSimulator Y' V accepts IdealBad c) :
    SimInv (memo S.step) fun l p l' => p.2 = l ∧ S.Inv l p.1 l' :=
  simInv_memo S.fresh S.uniform

omit [∀ x', Nonempty (Y' x')] in
theorem TranscriptSimulator.queryBound_adversary (S : TranscriptSimulator Y' V accepts IdealBad c)
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ}
    (hv : ∀ a, (verifyM a).QueryBound N) {adv : OracleComp ByteAns A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → Att) :
    (S.adversary verifyM adv attempt).QueryBound (c * (Q + N)) := by
  have h := queryBound_simulate (queryBound_memo S.queryBound) _ _ (S.init, [])
    (queryBound_byteExperiment hv hadv attempt)
  exact (h.bind fun _ => queryBound_pure _ 0).mono (by rw [Nat.add_zero, Nat.mul_comm])

/-- **The transcript hybrid.** For a byte-level adversary with at most `Q` queries and a
computation of the byte-level verifier with at most `N`, the event that the byte-level verifier
accepts an attempt with property `E` has at most the probability that, after the simulated
adversary, a continuation `cont` that keeps the adversary's output ends with a log that some
oracle agreeing with it makes the field-level verifier accept the attempt, with property `E'`;
plus `(Q + N)(Q + N - 1) / 2 ^ 256` and `δ (c · (Q + N))`. `E'` must follow from `E` and
acceptance by `V`, and `δ` bounds `IdealBad` for computations of a given number of queries. -/
theorem prob_byteExperiment_le_of_simulator (S : TranscriptSimulator Y' V accepts IdealBad c)
    {δ : ℕ → ℝ}
    (hIdeal : ∀ {β : Type} (comp : OracleComp Y' β) (n : ℕ), comp.QueryBound n →
      prob (fun _ l => IdealBad l) comp [] ≤ δ n)
    {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) (E E' : Att → Prop) (hE : ∀ G a, V G a = true → E a → E' a)
    (cont : A → OracleComp Y' (A × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out l => (∃ f : ∀ x', Y' x', (∀ x y, l.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1) = true) ∧ E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] +
        (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) / 2 ^ 256 + δ (c * (Q + N))) := by
  classical
  have hsim := prob_le_of_simulation S.simInv (S.init, []) ⟨rfl, S.inv_init⟩
    (byteExperiment verifyM adv attempt) (fun out => cont out.1)
    (fun out => out.2 = true ∧ E (attempt out.1))
    (fun out l => (∃ f : ∀ x', Y' x', (∀ x y, l.dlookup x = some y → f x = y) ∧
      accepts f (attempt out.1) = true) ∧ E' (attempt out.1))
    TranscriptBad IdealBad (fun p => p.2) (fun l p l' h => h.1) ?_
  · have hexp : (S.adversary verifyM adv attempt).bind cont =
        (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, [])).bind
          fun p => cont p.1.1 := by
      rw [TranscriptSimulator.adversary, bind_assoc]
      rfl
    rw [hexp]
    refine hsim.trans (add_le_add le_rfl (add_le_add ?_ ?_))
    · exact prob_transcriptBad_le (queryBound_byteExperiment hv.queryBound hadv attempt)
    · have hq := queryBound_simulate (queryBound_memo S.queryBound) _ _ (S.init, [])
        (queryBound_byteExperiment hv.queryBound hadv attempt)
      rw [Nat.mul_comm] at hq
      exact hIdeal _ _ hq
  · rintro out l ⟨s, r⟩ l' hout ⟨-, hinv⟩ ⟨hacc, hEa⟩ hbad hbad' b l'' hb
    have hb1 := hcont _ _ _ _ hb
    rw [hb1]
    have hV : ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
        V G (attempt out.1) = true := fun G hG => by
      rw [← byteExperiment_accepts hv adv attempt hout G hG]
      exact hacc
    refine ⟨⟨l''.toFun fun _ => Classical.ofNonempty, fun x y hxy => Log.toFun_of_dlookup _ hxy,
      S.sound l s l' (attempt out.1) hinv hbad hbad' hV _ fun x y hxy => ?_⟩, ?_⟩
    · exact Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hb.prefix)
    · exact hE (l.toFun keyedDigest) _ (hV _ fun x y hxy => Log.toFun_of_dlookup _ hxy) hEa

end Simulator

end CertiFri.P3.ByteLinkHybrid
