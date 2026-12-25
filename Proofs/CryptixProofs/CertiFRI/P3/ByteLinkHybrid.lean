import CryptixProofs.CertiFRI.P3.ByteTranscript
import CryptixProofs.CertiFRI.Theory.Oracle.Simulate
import CryptixProofs.CertiFRI.P3.IdealCoords

/-!
# The transcript hybrid: a byte-level experiment bounded by a field-level one

The links `ByteLinkObligation`, `ByteLinkObligationMultiArity` (`P3/ByteLink.lean`) and
`ByteLinkObligationPinned` (`P3/ByteLinkPinned.lean`) all bound an event of the byte-level
experiment (a byte-level adversary, then a byte-level verifier against the same oracle) by an
event of a field-level experiment (a field-level adversary, then the ideal verifier). This file
proves that bound once, for every byte-level verifier and field-level verifier `accepts`, from a
*transcript simulator* (`TranscriptSimulator`): a stateful simulation of the byte-level oracle
by the coordinate oracle of the field-level one.

## The coordinate oracle

A field-level answer is a family of independent coordinates (`e : Y' x ≃ ∀ i, B x i`; for the
field-level oracle of the model, the next sponge state, each base coordinate of each field
challenge and each number, `P3/IdealCoords.lean`). The simulator queries coordinates one at a
time (`SplitAns B`); the simulated adversary runs on the field-level oracle by `merge`, which
asks the whole answer of a query for the first of its coordinates and loses nothing
(`prob_merge`, `Theory/Oracle/Split.lean`). Coordinates are what makes an exact simulation
possible: a byte-level digest can then be built from coordinates of a field-level answer that no
earlier byte-level answer depends on, even when the answer itself was asked for earlier.

## The simulator

A transcript simulator answers each fresh byte-level query with a computation against the
coordinate oracle that keeps an invariant `Inv` between the byte-level log, its state and the
coordinate log. It must

* cost at most `c` coordinate queries per byte-level query (`queryBound`);
* answer every fresh query with a uniform digest, whatever its state (`uniform`), and extend the
  invariant (`fresh`);
* be *sound* (`sound`): when the byte-level log has no bad entry (`ByteBad`), a field-level log
  `L` from which the coordinate log is read off has no bad entry (`IdealBad`), and the byte-level
  check accepts an attempt on the byte-level log (`Accepts`), the field-level verifier accepts
  it against every oracle that agrees with `L`.

`Accepts` is a property of the final byte-level log that the accepting runs of the verifier
computation have when rerun from that log (`hfaith`); `VerifierAccepts V` (acceptance against
every oracle agreeing with the log) is always one. Repeated queries are answered from the
byte-level log the simulation keeps (`OracleComp.memo`).

## The bad events

`TranscriptBad l`: some answer of `l` is the digest of an earlier entry with another query (a
collision of digests), or is the 32-byte prefix of the payload of an earlier query (a transcript
query placed on a digest before that digest was an answer). Each fresh answer is bad with
probability at most `2 · |l| / 2 ^ 256`, so a computation with at most `n` queries leaves a bad
log with probability at most `n (n - 1) / 2 ^ 256` (`prob_transcriptBad_le`). `HybridBad z₀`
adds that some answer is the fixed digest `z₀` (at most `n / 2 ^ 256`, `prob_answerIs_le`).

`SpongeBad s₀ l`, the bad event of a field-level log: two entries with distinct queries introduce
the same digest (the next state of a sponge entry, the answer of a Merkle entry), or an entry
introduces the initial sponge state `s₀`. A computation with at most `n` field-level queries
leaves a bad log with probability at most `n (n + 1) / (2 · |D|)` (`prob_spongeBad_le`).

## The bound

`prob_byteExperiment_le_of_simulator`: for an adversary with at most `Q` queries and a verifier
computation with at most `N`, the simulated adversary `TranscriptSimulator.adversary` makes at
most `c · (Q + N)` field-level queries, and

```
P[byte-level verifier accepts ∧ E (attempt)]
  ≤ P[field-level verifier accepts ∧ E' (attempt)] + β (Q + N) + δ (c · (Q + N))
```

for `β`, `δ` bounds on `ByteBad` and `IdealBad`. The simulation is exact
(`OracleComp.prob_simulate`, `prob_merge`): the two additive terms are the bad events of the two
logs, and nothing is lost to sampling. At 32-byte digests with `HybridBad z₀` and `SpongeBad s₀`
the loss is `hybridLoss c N Q = ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
`M = c · (Q + N)`.

## The links

`TranscriptSimulation`, `TranscriptSimulationMultiArity` (and `PinnedTranscriptSimulation`,
`P3/ByteLinkPinned.lean`) say that a computation of the byte-level verifier with the proved
query count, a property `Accepts` of its accepting runs, and an `IdealSimulator` for them exist.
They give the links with `Q' = hybridQueries c N` and `ε = hybridLoss c N`.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkHybrid

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLink ByteTranscript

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

/-! ## The bad event of a field-level log -/

section Sponge

variable {Msg : Type} {Chal : ℕ → Type} {T D : Type}

/-- The digest an entry of the log of a sponge oracle introduces: the next state of a sponge
entry, the answer of a Merkle entry. -/
def spongeDigestObs : (x : SpongeQuery Msg D (HashQuery T D)) →
    SpongeMerkleAnswer Msg Chal T D x → Option D
  | .chal _ _ _, y => some y.1
  | .other _, y => some y

/-- A fresh answer `y` to `x` is bad with respect to the log `l`: its digest is that of an entry
of `l` with another query, or the initial sponge state `s₀`. -/
def SpongeBadEntry (s₀ : D) (l : Log (SpongeMerkleAnswer Msg Chal T D))
    (x : SpongeQuery Msg D (HashQuery T D)) (y : SpongeMerkleAnswer Msg Chal T D x) : Prop :=
  HitsDigest spongeDigestObs l x y ∨ spongeDigestObs x y = some s₀

/-- **The bad event of a field-level log**: two entries with distinct queries introduce the same
digest, or an entry introduces the initial sponge state `s₀`. -/
def SpongeBad (s₀ : D) (l : Log (SpongeMerkleAnswer Msg Chal T D)) : Prop :=
  HasBad (SpongeBadEntry s₀) l

variable [Fintype D] [Nonempty D] [∀ i, Fintype (Chal i)]

theorem fractionLE_spongeDigestObs (x : SpongeQuery Msg D (HashQuery T D)) (z : D) :
    FractionLE (fun y : SpongeMerkleAnswer Msg Chal T D x => spongeDigestObs x y = some z)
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
    change FractionLE (fun y : D => some y = some z) (1 / Fintype.card D)
    exact (FractionLE.eq z).mono_left fun y h => Option.some.inj h

theorem fractionLE_spongeBadEntry (s₀ : D) (l : Log (SpongeMerkleAnswer Msg Chal T D))
    (x : SpongeQuery Msg D (HashQuery T D)) :
    FractionLE (SpongeBadEntry s₀ l x) (1 / Fintype.card D * ((l.length : ℝ) + 1)) := by
  have h₁ := fractionLE_hitsDigest (obs := spongeDigestObs) (κ := 1 / Fintype.card D)
    (by positivity) (fun x z => fractionLE_spongeDigestObs x z) l x
  exact (h₁.or (fractionLE_spongeDigestObs x s₀)).mono_right (le_of_eq (by ring))

private theorem sum_range_succ_mul (κ : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, κ * ((i : ℝ) + 1) = κ * n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

variable [DecidableEq Msg] [DecidableEq D] [DecidableEq T] [∀ i, Nonempty (Chal i)]

/-- **The field-level log is bad with probability at most `n (n + 1) / (2 · |D|)`** after a
computation with at most `n` queries to a sponge oracle. -/
theorem prob_spongeBad_le (s₀ : D) {α : Type}
    {c : OracleComp (SpongeMerkleAnswer Msg Chal T D) α} {n : ℕ} (hc : c.QueryBound n) :
    prob (fun _ l => SpongeBad s₀ l) c [] ≤ 1 / Fintype.card D * n * (n + 1) / 2 := by
  refine (prob_hasBad_le (ε := fun i => 1 / Fintype.card D * ((i : ℝ) + 1))
    (fun i => by positivity) (fun l x _ => fractionLE_spongeBadEntry s₀ l x) hc).trans
    (le_of_eq ?_)
  exact sum_range_succ_mul _ n

end Sponge


/-! ## A fixed answer -/

/-- Some answer of the log is the digest `z`. -/
def AnswerIs (z : Digest) (l : Log ByteAns) : Prop :=
  ∃ e ∈ l, e.2 = z

set_option maxRecDepth 4000 in
/-- **Some answer is a fixed digest with probability at most `n / 2 ^ 256`** after a computation
with at most `n` queries. -/
theorem prob_answerIs_le (z : Digest) {α : Type} {c : OracleComp ByteAns α} {n : ℕ}
    (hc : c.QueryBound n) : prob (fun _ l => AnswerIs z l) c [] ≤ (n : ℝ) / 2 ^ 256 := by
  have hfr : FractionLE (fun y : Digest => y = z) (1 / 2 ^ 256) := by
    have := FractionLE.eq (β := Digest) z
    rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this
  have h := prob_hasBad_le (bad := fun _ (_ : DomainSep.KeyedInput) (y : Digest) => y = z)
    (ε := fun _ => 1 / 2 ^ 256) (fun _ => by positivity) (fun _ _ _ => hfr) hc
  refine (prob_mono (fun _ l hl => hasBad_const_iff.mpr hl) _ _).trans (h.trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **The bad event of the byte-level log of the hybrid**: `TranscriptBad`, or some answer is the
digest `z₀`. -/
def HybridBad (z₀ : Digest) (l : Log ByteAns) : Prop :=
  TranscriptBad l ∨ AnswerIs z₀ l

theorem prob_hybridBad_le (z₀ : Digest) {α : Type} {c : OracleComp ByteAns α} {n : ℕ}
    (hc : c.QueryBound n) :
    prob (fun _ l => HybridBad z₀ l) c [] ≤ ((n : ℝ) * (n - 1) + n) / 2 ^ 256 := by
  refine (prob_or_le _ _ c []).trans ?_
  rw [add_div]
  exact add_le_add (prob_transcriptBad_le hc) (prob_answerIs_le z₀ hc)

/-! ## Transcript simulators -/

/-- A computation started from a log only extends it: rerun from its final log, it makes no
query and gives the same result. -/
theorem outcome_of_final {X : Type} {Y : X → Type} [DecidableEq X] {α : Type} :
    ∀ (c : OracleComp Y α) {l₁ l : Log Y} {a : α}, Outcome c l₁ a l → Outcome c l a l
  | .pure _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨rfl, rfl⟩
  | .queryBind x k, l₁, l, a, h => by
    cases hx : l₁.dlookup x with
    | some y =>
      rw [outcome_queryBind_of_lookup hx] at h
      rw [outcome_queryBind_of_lookup (dlookup_of_prefix hx h.prefix)]
      exact outcome_of_final (k y) h
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l).mp h
      have hy' : (l₁ ++ [(⟨x, y⟩ : Sigma Y)]).dlookup x = some y := by
        rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
      rw [outcome_queryBind_of_lookup (dlookup_of_prefix hy' hy.prefix)]
      exact outcome_of_final (k y) hy

/-- In the byte-level experiment, the verifier computation rerun from the final log makes no
query and gives the verdict of the experiment. -/
theorem byteExperiment_verify_outcome {A Att : Type} {verifyM : Att → OracleComp ByteAns Bool}
    {adv : OracleComp ByteAns A} {attempt : A → Att} {l : Log ByteAns} {out : A × Bool}
    (h : Outcome (byteExperiment verifyM adv attempt) [] out l) :
    Outcome (verifyM (attempt out.1)) l out.2 l := by
  unfold byteExperiment at h
  obtain ⟨a, l₁, _, h₂⟩ := outcome_bind.mp h
  obtain ⟨b, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
  exact outcome_of_final _ h₃

/-- Acceptance by the byte-level verifier `V` against every oracle that agrees with the log. -/
def VerifierAccepts {Att : Type} (V : (DomainSep.KeyedInput → Digest) → Att → Bool)
    (l : Log ByteAns) (a : Att) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) → V G a = true

theorem verifierAccepts_of_outcome {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {N : ℕ} {verifyM : Att → OracleComp ByteAns Bool} (hv : ComputesByteVerifier V N verifyM)
    (a : Att) (l : Log ByteAns) (h : Outcome (verifyM a) l true l) : VerifierAccepts V l a :=
  fun G hG => by rw [← hv.run_eq]; exact h.run_eq hG

section Simulator

variable {X' : Type} [DecidableEq X'] {Y' : X' → Type} [∀ x, Fintype (Y' x)]
  [∀ x, Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [∀ x i, Fintype (B x i)] [∀ x i, Nonempty (B x i)]

/-- **A transcript simulator** for the field-level verifier `accepts` with oracle `Y'`, whose
answers are the families of their coordinates under `e`. It answers each fresh byte-level query
with at most `c` queries of the coordinate oracle `SplitAns B`, keeping an invariant `Inv`
between the byte-level log, its state and the coordinate log, and it must

* answer every fresh query with a uniform digest, whatever its state (`uniform`), and extend
  the invariant (`fresh`);
* be *sound* (`sound`): when the byte-level log has no `ByteBad` entry, a log `L` of the
  field-level oracle from which every coordinate answer of the coordinate log is read off has no
  `IdealBad` entry, and the byte-level check accepts an attempt on the byte-level log
  (`Accepts`), the field-level verifier accepts it against every oracle that agrees with `L`. -/
structure TranscriptSimulator (e : ∀ x, Y' x ≃ ∀ i, B x i) {Att : Type}
    (accepts : (∀ x, Y' x) → Att → Bool) (Accepts : Log ByteAns → Att → Prop)
    (ByteBad : Log ByteAns → Prop) (IdealBad : Log Y' → Prop) (c : ℕ) : Type 1 where
  /-- The state of the simulator. -/
  σ : Type
  /-- The initial state. -/
  init : σ
  /-- The answer to a fresh byte-level query `x`, from the state and the byte-level log. -/
  step : σ → Log ByteAns → (x : DomainSep.KeyedInput) → OracleComp (SplitAns B) (Digest × σ)
  /-- The invariant between the byte-level log, the state and the coordinate log. -/
  Inv : Log ByteAns → σ → Log (SplitAns B) → Prop
  inv_init : Inv [] init []
  /-- A fresh query costs at most `c` coordinate queries. -/
  queryBound : ∀ s l x, (step s l x).QueryBound c
  /-- A fresh query extends the invariant by its answer. -/
  fresh : ∀ l s l' x, Inv l s l' → l.dlookup x = none →
    ∀ q l'', Outcome (step s l x) l' q l'' → Inv (l ++ [⟨x, q.1⟩]) q.2 l''
  /-- A fresh query gets a uniform digest. -/
  uniform : ∀ l s l' x, Inv l s l' → l.dlookup x = none → ∀ h : Digest → ℝ,
    expect (fun q _ => h q.1) (step s l x) l' = (∑ y, h y) / Fintype.card Digest
  /-- Acceptance on a good byte-level log is acceptance by the field-level verifier against
  every oracle that agrees with a good field-level log carrying the coordinate log. -/
  sound : ∀ l s l' L a, Inv l s l' → CoordsOf e L l' → ¬ ByteBad l → ¬ IdealBad L →
    Accepts l a → ∀ f : ∀ x, Y' x, (∀ x y, L.dlookup x = some y → f x = y) → accepts f a = true

variable {e : ∀ x, Y' x ≃ ∀ i, B x i} {Att : Type} {accepts : (∀ x, Y' x) → Att → Bool}
  {Accepts : Log ByteAns → Att → Prop} {ByteBad : Log ByteAns → Prop} {IdealBad : Log Y' → Prop}
  {c : ℕ}

/-- The field-level adversary of a transcript simulator: the byte-level experiment, simulated on
the coordinate oracle and run on the field-level oracle (`merge`), returning the byte-level
adversary's output. -/
def TranscriptSimulator.adversary (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {A : Type} (verifyM : Att → OracleComp ByteAns Bool) (adv : OracleComp ByteAns A)
    (attempt : A → Att) : OracleComp Y' A :=
  (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))).bind
    fun p => .pure p.1.1

omit [∀ x, Nonempty (Y' x)] [∀ x, Fintype (Y' x)] [∀ x i, Nonempty (B x i)] in
theorem TranscriptSimulator.simInv (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c) :
    SimInv (memo S.step) fun l p l' => p.2 = l ∧ S.Inv l p.1 l' :=
  simInv_memo S.fresh S.uniform

omit [∀ x, Nonempty (Y' x)] [∀ x, Fintype (Y' x)] [∀ x i, Nonempty (B x i)] in
theorem TranscriptSimulator.queryBound_adversary
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c)
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ}
    (hv : ∀ a, (verifyM a).QueryBound N) {adv : OracleComp ByteAns A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → Att) :
    (S.adversary verifyM adv attempt).QueryBound (c * (Q + N)) := by
  have h := queryBound_simulate (queryBound_memo S.queryBound) _ _ (S.init, [])
    (queryBound_byteExperiment hv hadv attempt)
  rw [Nat.mul_comm] at h
  exact ((queryBound_merge e _ _ h).bind fun _ => queryBound_pure _ 0).mono (by rw [Nat.add_zero])

/-- **The transcript hybrid.** For a byte-level adversary with at most `Q` queries and a
computation `verifyM` of the byte-level verifier `V` with at most `N`, whose accepting runs from
a log without new queries satisfy `Accepts` (`hfaith`), the event that the byte-level verifier
accepts an attempt with property `E` has at most the probability that, after the simulated
adversary, a continuation `cont` that keeps the adversary's output ends with a log that some
oracle agreeing with it makes the field-level verifier accept the attempt, with property `E'`;
plus `β (Q + N)` and `δ (c · (Q + N))`, bounds on `ByteBad` and `IdealBad`. `E'` must follow
from `E` and acceptance by `V`. -/
theorem prob_byteExperiment_le_of_simulator
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {δ β : ℕ → ℝ}
    (hIdeal : ∀ {γ : Type} (comp : OracleComp Y' γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => IdealBad l) comp [] ≤ δ m)
    (hByte : ∀ {γ : Type} (comp : OracleComp ByteAns γ) (m : ℕ), comp.QueryBound m →
      prob (fun _ l => ByteBad l) comp [] ≤ β m)
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool} {verifyM : Att → OracleComp ByteAns Bool}
    {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) (E E' : Att → Prop) (hE : ∀ G a, V G a = true → E a → E' a)
    (cont : A → OracleComp Y' (A × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out L => (∃ f : ∀ x, Y' x, (∀ x y, L.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1) = true) ∧ E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] +
        (β (Q + N) + δ (c * (Q + N))) := by
  classical
  have hexpQ := queryBound_byteExperiment hv.queryBound hadv attempt
  have hS := S.simInv
  have hsimQ : (simulate (memo S.step) (byteExperiment verifyM adv attempt)
      (S.init, [])).QueryBound (c * (Q + N)) := by
    have := queryBound_simulate (queryBound_memo S.queryBound) _ _ (S.init, []) hexpQ
    rwa [Nat.mul_comm] at this
  have hMQ := queryBound_merge e _ _ hsimQ
  have h1 := prob_le_prob_and_not_add (fun out (_ : Log ByteAns) => out.2 = true ∧
    E (attempt out.1)) (fun _ l => ByteBad l) (byteExperiment verifyM adv attempt) []
  have h2 : prob (fun out l => (out.2 = true ∧ E (attempt out.1)) ∧ ¬ ByteBad l)
      (byteExperiment verifyM adv attempt) [] =
      prob (fun p _ => (p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
        (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, [])) [] :=
    (prob_simulate hS _ _ (fun a l s l' h => by rw [h.1]) _ [] (S.init, []) []
      ⟨rfl, S.inv_init⟩).symm
  have h3 := prob_merge e (fun p => (p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
    (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))
  have h4 := prob_le_prob_and_not_add
    (fun p (_ : Log Y') => (p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2)
    (fun _ L => IdealBad L)
    (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))) []
  have h5 : prob (fun p L => ((p.1.2 = true ∧ E (attempt p.1.1)) ∧ ¬ ByteBad p.2.2) ∧
        ¬ IdealBad L)
      (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt) (S.init, []))) [] ≤
      prob (fun out L => (∃ f : ∀ x, Y' x, (∀ x y, L.dlookup x = some y → f x = y) ∧
            accepts f (attempt out.1) = true) ∧ E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] := by
    have hexp : (S.adversary verifyM adv attempt).bind cont =
        (merge e (simulate (memo S.step) (byteExperiment verifyM adv attempt)
          (S.init, []))).bind fun p => cont p.1.1 := by
      unfold TranscriptSimulator.adversary
      rw [bind_assoc]
      rfl
    rw [hexp, prob_bind]
    refine expect_mono_of_outcome fun p L hp => ?_
    split_ifs with hG
    · obtain ⟨⟨hEv, hbB⟩, hbI⟩ := hG
      obtain ⟨l2, hl2, hco⟩ := Outcome.of_merge e _ [] [] p L (coordsOf_nil e) hp
      obtain ⟨l, hl, hl', hinv⟩ := Outcome.of_simulate hS _ [] (S.init, []) [] p.1 p.2 l2
        ⟨rfl, S.inv_init⟩ hl2
      rw [hl'] at hbB
      have hver := byteExperiment_verify_outcome hl
      rw [hEv.1] at hver
      have hacc := hfaith _ _ hver
      have hV : V (l.toFun keyedDigest) (attempt p.1.1) = true := by
        rw [← byteExperiment_accepts hv adv attempt hl _ fun x y hxy =>
          Log.toFun_of_dlookup _ hxy]
        exact hEv.1
      refine (prob_eq_one_of_outcome fun b L'' hb => ?_).ge
      rw [hcont _ _ _ _ hb]
      refine ⟨⟨L''.toFun fun _ => Classical.ofNonempty, fun x y hxy => Log.toFun_of_dlookup _ hxy,
        S.sound l p.2.1 l2 L (attempt p.1.1) hinv hco hbB hbI hacc _ fun x y hxy => ?_⟩,
        hE _ _ hV hEv.2⟩
      exact Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hb.prefix)
    · exact prob_nonneg _ _ _
  have h6 := hIdeal _ _ hMQ
  have h7 := hByte _ _ hexpQ
  rw [h2, ← h3] at h1
  linarith

end Simulator

/-! ## The links from transcript simulators -/

section Links

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark ByteQueries GoldilocksExt3 IdealCoords

theorem outcome_bind_pure_fst {X : Type} {Y : X → Type} [DecidableEq X] {A B : Type}
    {c : OracleComp Y B} {a : A} {l l'' : Log Y} {out : A × B}
    (h : Outcome (c.bind fun b => .pure (a, b)) l out l'') : out.1 = a := by
  obtain ⟨b, l₁, -, h₂⟩ := outcome_bind.mp h
  rw [(outcome_pure.mp h₂).1]

/-- The field-level queries of the simulated adversary: `c` per query of the byte-level
experiment, which makes at most `Q + N`. -/
def hybridQueries (c N Q : ℕ) : ℕ :=
  c * (Q + N)

/-- The loss of the transcript hybrid with 32-byte digests: a bad byte-level log
(`HybridBad`), at most `((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256`, and a bad field-level log
after the `M = hybridQueries c N Q` field-level queries, at most `M (M + 1) / 2 ^ 257`. -/
noncomputable def hybridLoss (c N Q : ℕ) : ℝ :=
  (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
    1 / 2 ^ 256 * (hybridQueries c N Q : ℝ) * ((hybridQueries c N Q : ℝ) + 1) / 2

theorem hybridLoss_nonneg (c N Q : ℕ) : 0 ≤ hybridLoss c N Q := by
  unfold hybridLoss
  have h₁ : ∀ n : ℕ, 0 ≤ (n : ℝ) * ((n : ℝ) - 1) + n := fun n => by
    rcases n with _ | n
    · simp
    · push_cast
      nlinarith
  exact add_nonneg (div_nonneg (h₁ _) (by positivity)) (by positivity)

variable {fslots slots width : ℕ}

/-- The field-level oracle over `GoldilocksExt3` with 32-byte digests. -/
abbrev IdealAns (fslots slots width : ℕ) :=
  IdealCoords.IdealAns fslots slots width

theorem prob_spongeBad_le_digest32 (s₀ : Digest) {β : Type}
    (comp : OracleComp (IdealAns fslots slots width) β) (n : ℕ) (hc : comp.QueryBound n) :
    prob (fun _ l => SpongeBad s₀ l) comp [] ≤ 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2 := by
  have h := prob_spongeBad_le s₀ hc
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- A transcript simulator for the field-level oracle over `GoldilocksExt3`: coordinates by
`idealCoords`, byte-level bad event `HybridBad z₀`, field-level bad event `SpongeBad s₀`. -/
abbrev IdealSimulator (fslots slots width : ℕ) (s₀ z₀ : Digest) {Att : Type}
    (accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool)
    (Accepts : Log ByteAns → Att → Prop) (c : ℕ) : Type 1 :=
  TranscriptSimulator (idealCoords fslots slots width) accepts Accepts (HybridBad z₀)
    (SpongeBad s₀) c

/-- The transcript hybrid at 32-byte digests, with the loss `hybridLoss`. -/
theorem prob_byteExperiment_le_hybridLoss {Att : Type} {s₀ z₀ : Digest}
    {accepts : (∀ x, IdealAns fslots slots width x) → Att → Bool}
    {Accepts : Log ByteAns → Att → Prop} {c : ℕ}
    (S : IdealSimulator fslots slots width s₀ z₀ accepts Accepts c)
    {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ} (hv : ComputesByteVerifier V N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Att) (E E' : Att → Prop) (hE : ∀ G a, V G a = true → E a → E' a)
    (cont : A → OracleComp (IdealAns fslots slots width) (A × Bool))
    (hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a) :
    prob (fun out _ => out.2 = true ∧ E (attempt out.1)) (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out l => (∃ f : ∀ x, IdealAns fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧ accepts f (attempt out.1) = true) ∧
            E' (attempt out.1))
          ((S.adversary verifyM adv attempt).bind cont) [] + hybridLoss c N Q := by
  have h := prob_byteExperiment_le_of_simulator S
    (δ := fun n => 1 / 2 ^ 256 * (n : ℝ) * (n + 1) / 2)
    (β := fun n => ((n : ℝ) * (n - 1) + n) / 2 ^ 256)
    (fun comp n hc => prob_spongeBad_le_digest32 s₀ comp n hc)
    (fun comp n hc => prob_hybridBad_le z₀ hc) hv hfaith adv hadv attempt E E' hE cont hcont
  exact h

variable (sep : DomainSep) (init : ChallengerState) (s₀ : Digest) (sys : System Goldilocks Digest)
  (B : Bounds) (fslots slots width : ℕ) (c : ℕ)

/-- **The transcript simulator of the binary byte-level verifier**: a computation of
`verifyBatchBoundedOf` with the proved query count, a predicate on logs that its accepting runs
from a log without new queries satisfy, and an `IdealSimulator` for that predicate and
`batchTensorPrunedSpongeAccepts`, with at most `c` coordinate queries per byte-level query. -/
def TranscriptSimulation : Prop :=
  ∃ (verifyM : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest) → OracleComp ByteAns Bool)
    (Accepts : Log ByteAns → Stark.BatchProof Goldilocks GoldilocksExt3 Digest
      (PrunedPaths Digest) (PrunedPaths Digest) → Prop) (z₀ : Digest),
    ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
      (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    Nonempty (IdealSimulator fslots slots width s₀ z₀
      (fun f a => batchTensorPrunedSpongeAccepts s₀ starkModel sys f a) Accepts c)

/-- **The transcript simulator of the multi-arity byte-level verifier.** -/
def TranscriptSimulationMultiArity : Prop :=
  ∃ (verifyM : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest) → OracleComp ByteAns Bool)
    (Accepts : Log ByteAns → Stark.BatchProof Goldilocks GoldilocksExt3 Digest
      (PrunedPaths Digest) (PrunedPaths Digest) → Prop) (z₀ : Digest),
    ComputesByteVerifier (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
      (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    Nonempty (IdealSimulator fslots slots width s₀ z₀
      (fun f a => batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a) Accepts c)

variable {sep init s₀ sys B fslots slots width c}

/-- **`ByteLinkObligation` from a transcript simulator**, with
`Q' = hybridQueries c N` and `ε = hybridLoss c N` for `N = byteBatchQueries q S`. -/
theorem byteLinkObligation_of_simulation
    (h : TranscriptSimulation sep init s₀ sys B fslots slots width c) :
    ByteLinkObligation sep init s₀ sys B fslots slots width
      (hybridQueries c (byteBatchQueries sys.fri.numQueries B.shards))
      (hybridLoss c (byteBatchQueries sys.fri.numQueries B.shards)) := by
  obtain ⟨verifyM, _, _, hv, hfaith, ⟨S⟩⟩ := h
  refine ⟨verifyM, hv, fun A adv Q hadv attempt E =>
    ⟨S.adversary verifyM adv attempt, S.queryBound_adversary hv.queryBound hadv attempt, ?_⟩⟩
  exact prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt E E
    (fun _ _ _ h => h) _ fun _ _ _ _ h => outcome_bind_pure_fst h

/-- **`ByteLinkObligationMultiArity` from a transcript simulator.** -/
theorem byteLinkObligationMultiArity_of_simulation (hcap : 0 < sys.fri.maxLogArity)
    (h : TranscriptSimulationMultiArity sep init s₀ sys B fslots slots width c) :
    ByteLinkObligationMultiArity sep init s₀ sys hcap B fslots slots width
      (hybridQueries c (byteBatchQueries sys.fri.numQueries B.shards))
      (hybridLoss c (byteBatchQueries sys.fri.numQueries B.shards)) := by
  obtain ⟨verifyM, _, _, hv, hfaith, ⟨S⟩⟩ := h
  refine ⟨verifyM, hv, fun A adv Q hadv attempt E =>
    ⟨S.adversary verifyM adv attempt, S.queryBound_adversary hv.queryBound hadv attempt, ?_⟩⟩
  exact prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt E E
    (fun _ _ _ h => h) _ fun _ _ _ _ h => outcome_bind_pure_fst h

end Links

end Cryptix.CertiFRI.P3.ByteLinkHybrid
