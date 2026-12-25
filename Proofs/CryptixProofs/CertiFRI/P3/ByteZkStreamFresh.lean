import CryptixProofs.CertiFRI.P3.ByteZkStreamPrefix
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshBound

/-!
# Freshness of the phase starts, and the challenges of the memoized prover

## Salted commitments add no transcript keys

`OnlyKeys P c`: every query of `c` satisfies `P`. A salted commitment (`saltedCommitO`, and its
memoized form `saltedCommitTO`) only queries leaf and node inputs, never a transcript input
(`DomainSep.leafInput_ne_transcriptInput`, `nodeInput_ne_transcriptInput`): `OnlyKeys (NonT sep)`.
An outcome of such a computation appends to the log only entries whose keys satisfy `P`
(`OnlyKeys.outcome`).

## The challenges of the memoized prover

`PSim c' c π`: for every log and stream, the programmed run of `c'` leaves the log and the unused
stream of the programmed run of `c`, and its result maps to that of `c` by `π`. The memoized
pieces simulate the plain ones: `nodeFromTO` (keeping nodes), `powCheckMO` (the found witness's
check replays logged queries, `progRun_of_outcome`), the folding phase, the FRI part and the
STARK part. Hence the challenge prefix of the memoized prover is that of the plain prover on the
same log (`runChalOf_memo`), and `streamChalMO = streamChal` (`streamChalMO_eq`).

## Anchored states and the bad event

`Anch sep s l`: the input of `s` starts with bytes `A` that start the payload of no transcript
query of `l`; then every transcript query whose payload extends `s`'s input is fresh. Observing
keeps it, and so do salted commitments. A fresh transcript answer `y` is bad (`badT`) when its
bytes start the payload of a transcript query of the log; for a log of at most `M` entries this
has probability at most `(M + 1) / 2^256` (`fractionLE_badTM`), since a payload starts with at
most one digest.

`Det sep c l Q`: unless some answer is bad, the run of `c` from `l` makes only fresh queries and
ends in `Q`. The byte samples, the extension draws, the schedule, the lookup challenges, the query
indices and the memoized proof-of-work search (`det_grindCheckMO`, for distinct candidate
encodings) are `Det` with an anchored end state. Hence (`prob_not_det_le`, `nfP_le_of_det`) for
`N` queries from a log of `m` entries, both the counted non-freshness `nfP` and the failure of `Q`
have probability at most `N (m + N + 1) / 2^256`: `nfP_sampleExt3O_le` (`N = extQ`),
`nfP_lookupChallengesO_le`, `nfP_scheduleO_le`, `nfP_powCheckMO_le`, `nfP_sampleIndicesO_le`.

## The phase starts

A draw from a state that hashes next with a fresh query ends anchored and not exhausted except
with probability `epsD m` (`prob_draw_bad_le`: a bad answer, or exhaustion,
`3 · rejectProb 256 + N₃ (m + N₃) / 2^256`). Composing along the prefix with a query budget
(`prob_bind_le_budget`):

* `freshZ_holds`: `FreshZ (goodZ Mz) (epsD Mz + epsD (Mz + extQ) + epsD Mz)` (`β`, `γ`, `α`);
* `freshS_holds`: `FreshS (goodZ Mz) (goodS MS) (epsD Mz)` for `Mz + extQ ≤ MS`;
* `freshP_holds`: `FreshP (goodS MS) (goodP MP) (epsP kOpen MS C1)` for
  `MS + (C1 + kOpen) extQ + Qc ≤ MP`;
* `prefixAlgLaw_fresh`, `streamAlgLaw_memo`: the laws of the prefix and of the memoized prover's
  stream challenges with these errors.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Cryptix.CertiFRI.P3.DigestWords

attribute [local irreducible] Digest.toBytes

/-! ## Computations that query only some keys -/

section Keys

/-- Every query of `c` satisfies `P`. -/
def OnlyKeys (P : DomainSep.KeyedInput → Prop) {α : Type} : OracleComp ByteAns α → Prop
  | .pure _ => True
  | .queryBind x k => P x ∧ ∀ y, OnlyKeys P (k y)

variable {P : DomainSep.KeyedInput → Prop}

theorem onlyKeys_pure {α : Type} (a : α) : OnlyKeys P (OracleComp.pure a : OracleComp ByteAns α) :=
  trivial

theorem OnlyKeys.bind {α β : Type} {c : OracleComp ByteAns α} {g : α → OracleComp ByteAns β}
    (hc : OnlyKeys P c) (hg : ∀ a, OnlyKeys P (g a)) : OnlyKeys P (c.bind g) := by
  induction c with
  | pure a => exact hg a
  | queryBind x k ih => exact ⟨hc.1, fun y => ih y (hc.2 y)⟩

theorem onlyKeys_query {x : DomainSep.KeyedInput} (hx : P x) :
    OnlyKeys P (OracleComp.query (Y := ByteAns) x) :=
  ⟨hx, fun _ => trivial⟩

/-- An outcome of a computation that queries only keys in `P` appends only such keys. -/
theorem OnlyKeys.outcome {α : Type} {c : OracleComp ByteAns α} (hc : OnlyKeys P c) :
    ∀ {l l' : Log ByteAns} {a : α}, Outcome c l a l' → ∃ t, l' = l ++ t ∧ ∀ e ∈ t, P e.1 := by
  induction c with
  | pure b =>
    intro l l' a h
    exact ⟨[], by rw [h.2, List.append_nil], fun e he => absurd he List.not_mem_nil⟩
  | queryBind x k ih =>
    intro l l' a h
    cases hx : l.dlookup x with
    | some y => exact ih y (hc.2 y) ((outcome_queryBind_of_lookup hx k a l').mp h)
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l').mp h
      obtain ⟨t, rfl, ht⟩ := ih y (hc.2 y) hy
      refine ⟨⟨x, y⟩ :: t, by simp, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hc.1
      · exact ht e he

/-- Not a transcript input of `sep`. -/
def NonT (sep : DomainSep) (x : DomainSep.KeyedInput) : Prop :=
  ∀ input, x ≠ sep.transcriptInput input

/-- A transcript input is not a key appended by a computation that queries no transcript input. -/
theorem dlookup_transcript_of_onlyKeys {α : Type} {sep : DomainSep} {c : OracleComp ByteAns α}
    (hc : OnlyKeys (NonT sep) c) {l l' : Log ByteAns} {a : α} (h : Outcome c l a l')
    (input : ByteArray) :
    l'.dlookup (sep.transcriptInput input) = l.dlookup (sep.transcriptInput input) := by
  obtain ⟨t, rfl, ht⟩ := hc.outcome h
  rw [List.dlookup_append]
  cases hl : l.dlookup (sep.transcriptInput input) with
  | some y => rfl
  | none =>
    rw [Option.none_or]
    refine List.dlookup_eq_none.mpr fun hm => ?_
    obtain ⟨e, he, hk⟩ := List.mem_map.mp hm
    exact ht e he input hk

variable (sep : DomainSep) {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))

theorem onlyKeys_hashRowsO (row : Array R) : OnlyKeys (NonT sep) (hashRowsO sep enc row) :=
  onlyKeys_query fun input => sep.leafInput_ne_transcriptInput _ input

theorem onlyKeys_compressO (a b : Digest) : OnlyKeys (NonT sep) (compressO sep a b) :=
  onlyKeys_query fun input => sep.nodeInput_ne_transcriptInput a b input

theorem onlyKeys_injectAtO (h j : ℕ) (d : Digest) :
    OnlyKeys (NonT sep) (injectAtO sep enc ms h j d) := by
  unfold injectAtO
  split
  · exact (onlyKeys_hashRowsO sep enc _).bind fun r => onlyKeys_compressO sep d r
  · exact onlyKeys_pure d

theorem onlyKeys_nodeFromO : ∀ dist h j, OnlyKeys (NonT sep) (nodeFromO sep enc ms dist h j)
  | 0, _, _ => onlyKeys_hashRowsO sep enc _
  | dist + 1, h, j =>
    (onlyKeys_nodeFromO dist (h + 1) (2 * j)).bind fun a =>
      (onlyKeys_nodeFromO dist (h + 1) (2 * j + 1)).bind fun b =>
        (onlyKeys_compressO sep a b).bind fun c => onlyKeys_injectAtO sep enc ms h j c

theorem onlyKeys_nodeFromTO : ∀ dist h j, OnlyKeys (NonT sep) (nodeFromTO sep enc ms dist h j)
  | 0, _, _ => (onlyKeys_hashRowsO sep enc _).bind fun _ => onlyKeys_pure _
  | dist + 1, h, j =>
    (onlyKeys_nodeFromTO dist (h + 1) (2 * j)).bind fun a =>
      (onlyKeys_nodeFromTO dist (h + 1) (2 * j + 1)).bind fun b =>
        (onlyKeys_compressO sep a.1 b.1).bind fun c =>
          (onlyKeys_injectAtO sep enc ms h j c).bind fun _ => onlyKeys_pure _

/-- **A salted commitment queries no transcript input.** -/
theorem onlyKeys_saltedCommitO {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) :
    OnlyKeys (NonT sep) (saltedCommitO sep enc ms salt) :=
  onlyKeys_nodeFromO sep enc _ _ 0 0

theorem onlyKeys_saltedCommitTO {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) :
    OnlyKeys (NonT sep) (saltedCommitTO sep enc ms salt) :=
  onlyKeys_nodeFromTO sep enc _ _ 0 0

end Keys

/-! ## Programmed runs that leave the same log -/

section Sim

/-- The answers a programmed run leaves unused. -/
def progRest {α : Type} : OracleComp ByteAns α → Log ByteAns → List Digest → List Digest
  | .pure _, _, ω => ω
  | .queryBind x k, l, ω =>
    match l.dlookup x with
    | some y => progRest (k y) l ω
    | none => progRest (k (ω.headD default)) (l ++ [⟨x, ω.headD default⟩]) ω.tail

theorem progRest_pure {α : Type} (a : α) (l : Log ByteAns) (ω : List Digest) :
    progRest (.pure a) l ω = ω := rfl

theorem progRest_queryBind_of_lookup {α : Type} {x : DomainSep.KeyedInput} {y : Digest}
    {l : Log ByteAns} (h : l.dlookup x = some y) (k : Digest → OracleComp ByteAns α)
    (ω : List Digest) : progRest (.queryBind x k) l ω = progRest (k y) l ω := by
  simp only [progRest, h]

theorem progRest_queryBind_fresh {α : Type} {x : DomainSep.KeyedInput} {l : Log ByteAns}
    (h : l.dlookup x = none) (k : Digest → OracleComp ByteAns α) (ω : List Digest) :
    progRest (.queryBind x k) l ω =
      progRest (k (ω.headD default)) (l ++ [⟨x, ω.headD default⟩]) ω.tail := by
  simp only [progRest, h]

/-- **A programmed run of `c.bind g`** is that of `c`, then that of `g` from the log and the
unused answers `c` leaves. -/
theorem progRun_bind' {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β) :
    ∀ (l : Log ByteAns) (ω : List Digest),
      progRun (c.bind g) l ω =
          progRun (g (progRun c l ω).1) (progRun c l ω).2 (progRest c l ω) ∧
        progRest (c.bind g) l ω =
          progRest (g (progRun c l ω).1) (progRun c l ω).2 (progRest c l ω) := by
  induction c with
  | pure a => exact fun _ _ => ⟨rfl, rfl⟩
  | queryBind x k ih =>
    intro l ω
    rw [OracleComp.queryBind_bind]
    cases hx : l.dlookup x with
    | some y =>
      simp only [progRun_queryBind_of_lookup hx, progRest_queryBind_of_lookup hx]
      exact ih y l ω
    | none =>
      simp only [progRun_queryBind_fresh' hx, progRest_queryBind_fresh hx]
      exact ih _ _ _

/-- **Replay.** A computation whose outcome from `l₀` left a log `l₁`, run from a log extending
`l₁`, finds every query in the log: it returns the same result, leaves the log and uses no
answer. -/
theorem progRun_of_outcome {α : Type} {c : OracleComp ByteAns α} :
    ∀ {l₀ l₁ l : Log ByteAns} {a : α}, Outcome c l₀ a l₁ → l₁ <+: l → ∀ ω : List Digest,
      progRun c l ω = (a, l) ∧ progRest c l ω = ω := by
  induction c with
  | pure b =>
    intro l₀ l₁ l a h _ ω
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl⟩
  | queryBind x k ih =>
    intro l₀ l₁ l a h hp ω
    cases hx : l₀.dlookup x with
    | some y =>
      rw [outcome_queryBind_of_lookup hx] at h
      have hl : l.dlookup x = some y := dlookup_of_prefix hx (h.prefix.trans hp)
      rw [progRun_queryBind_of_lookup hl, progRest_queryBind_of_lookup hl]
      exact ih y h hp ω
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l₁).mp h
      have hy' : (l₀ ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup x = some y := by
        rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
      have hl : l.dlookup x = some y := dlookup_of_prefix hy' (hy.prefix.trans hp)
      rw [progRun_queryBind_of_lookup hl, progRest_queryBind_of_lookup hl]
      exact ih y hy hp ω

/-- The programmed run of `c'` leaves the log and the unused answers of that of `c`, and its
result maps to that of `c` by `π`, from every log and stream. -/
def PSim {α β : Type} (c' : OracleComp ByteAns β) (c : OracleComp ByteAns α) (π : β → α) :
    Prop :=
  ∀ (l : Log ByteAns) (ω : List Digest), π (progRun c' l ω).1 = (progRun c l ω).1 ∧
    (progRun c' l ω).2 = (progRun c l ω).2 ∧ progRest c' l ω = progRest c l ω

theorem PSim.refl {α : Type} (c : OracleComp ByteAns α) : PSim c c id :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem psim_pure {α β : Type} {π : β → α} {b : β} {a : α} (h : π b = a) :
    PSim (OracleComp.pure b) (OracleComp.pure a) π :=
  fun _ _ => ⟨h, rfl, rfl⟩

theorem PSim.bind {α β γ δ : Type} {A' : OracleComp ByteAns β} {A : OracleComp ByteAns α}
    {π : β → α} {B' : β → OracleComp ByteAns δ} {B : α → OracleComp ByteAns γ} {π' : δ → γ}
    (hA : PSim A' A π) (hB : ∀ b, PSim (B' b) (B (π b)) π') :
    PSim (A'.bind B') (A.bind B) π' := by
  intro l ω
  obtain ⟨h1, h2, h3⟩ := hA l ω
  rw [(progRun_bind' A' B' l ω).1, (progRun_bind' A' B' l ω).2, (progRun_bind' A B l ω).1,
    (progRun_bind' A B l ω).2, ← h1, ← h2, ← h3]
  exact hB _ _ _

theorem PSim.unbind {α β : Type} {c' : OracleComp ByteAns β} {c : OracleComp ByteAns α}
    {π : β → α} (h : PSim c' (c.bind OracleComp.pure) π) : PSim c' c π := by
  rw [OracleComp.bind_pure] at h
  exact h

theorem progRun_bind₂ {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β)
    (l : Log ByteAns) (ω : List Digest) :
    progRun (c.bind g) l ω = progRun (g (progRun c l ω).1) (progRun c l ω).2 (progRest c l ω) :=
  (progRun_bind' c g l ω).1

theorem progRest_bind₂ {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β)
    (l : Log ByteAns) (ω : List Digest) :
    progRest (c.bind g) l ω = progRest (g (progRun c l ω).1) (progRun c l ω).2 (progRest c l ω) :=
  (progRun_bind' c g l ω).2

/-- The log of a programmed run of a computation that starts with `A`, then `B`, extends that of
the run of `A` then `B` alone. -/
theorem progRun_prefix_of_eq {β γ δ : Type} (c : OracleComp ByteAns δ) (A : OracleComp ByteAns β)
    (B : β → OracleComp ByteAns γ) {Rest : β → γ → OracleComp ByteAns δ}
    (hc : c = A.bind fun b => (B b).bind fun g => Rest b g) (l : Log ByteAns)
    (ω : List Digest) :
    (progRun (A.bind fun b => (B b).bind fun g => .pure (b, g)) l ω).2 <+: (progRun c l ω).2 := by
  have hc' : c = (A.bind fun b => (B b).bind fun g =>
      (.pure (b, g) : OracleComp ByteAns (β × γ))).bind fun p => Rest p.1 p.2 := by
    rw [hc, OracleComp.bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    rw [OracleComp.bind_assoc]
    rfl
  rw [hc', progRun_bind₂ (A.bind fun b => (B b).bind fun g => OracleComp.pure (b, g))
    (fun p => Rest p.1 p.2)]
  apply prefix_progRun

end Sim

/-! ## The memoized prover simulates the plain one -/

section Memo

theorem psim_nodeFromTO (sep : DomainSep) {R : Type} (enc : Array R → ByteArray)
    (ms : List (Matrix R)) :
    ∀ dist h j, PSim (nodeFromTO sep enc ms dist h j) (nodeFromO sep enc ms dist h j) Prod.fst
  | 0, _, _ => PSim.unbind ((PSim.refl _).bind fun _ => psim_pure rfl)
  | dist + 1, h, j => by
    refine (psim_nodeFromTO sep enc ms dist (h + 1) (2 * j)).bind fun a =>
      (psim_nodeFromTO sep enc ms dist (h + 1) (2 * j + 1)).bind fun b =>
        (PSim.refl (compressO sep a.1 b.1)).bind fun c => ?_
    exact PSim.unbind ((PSim.refl (injectAtO sep enc ms h j c)).bind fun _ => psim_pure rfl)

theorem psim_saltedCommitTO (sep : DomainSep) {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) :
    PSim (saltedCommitTO sep enc ms salt) (saltedCommitO sep enc ms salt) Prod.fst := by
  have h := psim_nodeFromTO sep enc (saltedMats ms salt)
    (Merkle.maxLogHeight (dimsOf (saltedMats ms salt)).toList) 0 0
  show PSim _ (nodeFromO sep enc (saltedMats ms salt)
    (Merkle.maxLogHeight (dimsOf (saltedMats ms salt)).toList - 0) 0 0) _
  rw [Nat.sub_zero]
  exact h

section Pow

variable (sep : DomainSep) (bits : ℕ) (s : ChallengerState)

/-- The check of a found witness, as `powCheckO` makes it. -/
def checkK (w : Goldilocks × ChallengerState) :
    OracleComp ByteAns (Goldilocks × Bool × ChallengerState) :=
  (checkWitnessO sep s bits w.1).bind fun c => .pure (w.1, c.1, c.2)

theorem checkK_eq (hex : s.exhausted = false) (hb : bits ≠ 0) (w : Goldilocks × ChallengerState) :
    checkK sep bits s w = (sampleBitsO sep (s.observe3 (.base w.1)) bits).bind fun p =>
      .pure (w.1, !p.2.exhausted && (p.1 == 0), p.2) := by
  simp only [checkK, checkWitnessO, hex, hb, Bool.false_eq_true, ↓reduceIte,
    OracleComp.bind_assoc, OracleComp.pure_bind]

/-- **The search with its check, memoized**: the check of the found witness replays the query the
search made for it. -/
theorem grindCheckMO_sim (hex : s.exhausted = false) (hb : bits ≠ 0) :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns) (ω : List Digest),
      (first = none → w = 0) →
      (∀ q, first = some q → ∃ l₀ l₁,
        Outcome (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits) l₀ q l₁ ∧
          l₁ <+: l) →
      progRun (grindCheckMO sep bits fuel w first s) l ω =
          progRun ((grindO sep bits fuel w s).bind (checkK sep bits s)) l ω ∧
        progRest (grindCheckMO sep bits fuel w first s) l ω =
          progRest ((grindO sep bits fuel w s).bind (checkK sep bits s)) l ω
  | 0, w, none, l, ω, _, _ => by
    have e : (grindO sep bits 0 w s).bind (checkK sep bits s) =
        grindCheckMO sep bits 0 w none s := by
      rw [show grindO sep bits 0 w s = .pure (Goldilocks.ofNat 0, s) from rfl, OracleComp.pure_bind,
        checkK_eq sep bits s hex hb]
      rfl
    rw [e]
    exact ⟨rfl, rfl⟩
  | 0, w, some q, l, ω, _, hq => by
    obtain ⟨l₀, l₁, ho, hp⟩ := hq q rfl
    have r := progRun_of_outcome ho hp ω
    rw [show grindO sep bits 0 w s = .pure (Goldilocks.ofNat 0, s) from rfl, OracleComp.pure_bind,
      checkK_eq sep bits s hex hb, progRun_bind₂, progRest_bind₂, r.1, r.2]
    exact ⟨rfl, rfl⟩
  | fuel + 1, w, first, l, ω, h0, hq => by
    have eL : grindCheckMO sep bits (fuel + 1) w first s =
        (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
          if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
          else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s := rfl
    have eR : (grindO sep bits (fuel + 1) w s).bind (checkK sep bits s) =
        (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
          (if p.1 = 0 then .pure (Goldilocks.ofNat w, p.2) else grindO sep bits fuel (w + 1) s).bind
            (checkK sep bits s) := by
      rw [show grindO sep bits (fuel + 1) w s =
        (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
          if p.1 = 0 then .pure (Goldilocks.ofNat w, p.2) else grindO sep bits fuel (w + 1) s
        from rfl, OracleComp.bind_assoc]
    rw [eL, eR]
    simp only [progRun_bind₂, progRest_bind₂]
    have ho := outcome_progRun (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits) l ω
    have hpre := prefix_progRun (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits) l ω
    generalize progRun (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits) l ω = P
      at ho hpre ⊢
    generalize progRest (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits) l ω = ω₁
    obtain ⟨⟨pv, ps⟩, l₁⟩ := P
    dsimp only at ho hpre ⊢
    by_cases hp : pv = 0
    · subst hp
      simp only [↓reduceIte, progRun_pure, progRest_pure]
      rw [checkK_eq sep bits s hex hb]
      dsimp only
      have r := progRun_of_outcome ho List.prefix_rfl ω₁
      rw [progRun_bind₂, progRest_bind₂, r.1, r.2]
      exact ⟨rfl, rfl⟩
    · simp only [hp, ↓reduceIte]
      have hq₁ : ∀ q, first.or (some (pv, ps)) = some q → ∃ l₀ l₂,
          Outcome (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits) l₀ q l₂ ∧
            l₂ <+: l₁ := by
        intro q hq'
        cases first with
        | none =>
          obtain rfl : (pv, ps) = q := Option.some.inj hq'
          obtain rfl := h0 rfl
          exact ⟨l, l₁, ho, List.prefix_rfl⟩
        | some q0 =>
          obtain rfl : q0 = q := Option.some.inj hq'
          obtain ⟨l₀, l₂, h₁, h₂⟩ := hq q0 rfl
          exact ⟨l₀, l₂, h₁, h₂.trans hpre⟩
      have ih := grindCheckMO_sim hex hb fuel (w + 1) (first.or (some (pv, ps))) l₁ ω₁
        (fun h => by cases first <;> cases h) hq₁
      rw [progRun_bind₂, progRest_bind₂] at ih
      exact ih

/-- **The memoized proof-of-work check simulates `powCheckO`.** -/
theorem psim_powCheckMO (fuel : ℕ) :
    PSim (powCheckMO sep bits fuel s) (powCheckO sep bits fuel s) id := by
  by_cases hex : s.exhausted = true
  · have e : powCheckO sep bits fuel s = powCheckMO sep bits fuel s := by
      simp [powCheckO, powCheckMO, powO, checkWitnessO, hex]
    rw [e]
    exact PSim.refl _
  · have hex' : s.exhausted = false := by simpa using hex
    by_cases hb : bits = 0
    · have e : powCheckO sep bits fuel s = powCheckMO sep bits fuel s := by
        simp [powCheckO, powCheckMO, powO, checkWitnessO, hex', hb]
      rw [e]
      exact PSim.refl _
    · have eL : powCheckMO sep bits fuel s = grindCheckMO sep bits fuel 0 none s := by
        simp [powCheckMO, hex', hb]
      have eR : powCheckO sep bits fuel s =
          (grindO sep bits fuel 0 s).bind (checkK sep bits s) := by
        simp only [powCheckO, powO, hex', hb, Bool.false_eq_true, or_self, ↓reduceIte]
        rfl
      intro l ω
      obtain ⟨h1, h2⟩ := grindCheckMO_sim sep bits s hex' hb fuel 0 none l ω (fun _ => rfl)
        (fun q hq => by cases hq)
      rw [eL, eR, h1, h2]
      exact ⟨rfl, rfl, rfl⟩

end Pow

variable (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)

theorem psim_friStepMO (sched : Fri.TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    PSim (friStepMO alg salts ch sched bits fuel i r) (friStepO alg salts ch sched bits fuel i r)
      Prod.fst :=
  (psim_saltedCommitTO _ _ _ _).bind fun _ =>
    (psim_powCheckMO _ _ _ _).bind fun _ => (PSim.refl _).bind fun _ => psim_pure rfl

theorem psim_friRunMO (sched : Fri.TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) :
    ∀ i, PSim (friRunMO alg salts ch sched bits fuel s i) (friRunO alg salts ch sched bits fuel s i)
      Prod.fst
  | 0 => psim_pure rfl
  | i + 1 => (psim_friRunMO sched bits fuel s i).bind fun rl =>
      PSim.unbind ((psim_friStepMO alg salts ch sched bits fuel i rl.1).bind fun _ => psim_pure rfl)

theorem psim_friOutMO (params : FriParams) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    PSim (friOutMO params alg salts ch fuel claims s) (friOutO params alg salts ch fuel claims s)
      Prod.fst :=
  (PSim.refl _).bind fun _ => (psim_friRunMO alg salts ch _ _ _ _ _).bind fun _ =>
    (psim_powCheckMO _ _ _ _).bind fun _ => (PSim.refl _).bind fun _ => psim_pure rfl

theorem psim_starkRunMO (pk : ProvingKey) (claims : ByteZk.Claims) :
    PSim (starkRunMO pk alg salts claims) (starkRunO pk alg salts claims) fun st => st.1 :=
  (psim_saltedCommitTO _ _ _ _).bind fun _ => (PSim.refl _).bind fun _ =>
    (psim_saltedCommitTO _ _ _ _).bind fun _ => (PSim.refl _).bind fun _ =>
      (psim_saltedCommitTO _ _ _ _).bind fun _ => (PSim.refl _).bind fun _ => psim_pure rfl

/-- The challenge prefix of the memoized prover: its STARK part, then its FRI part. -/
def chalPrefixMO (pk : ProvingKey) (cl : ByteZk.Claims) (fuel : ℕ) :
    OracleComp ByteAns ((StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))) :=
  (starkRunMO pk alg salts cl).bind fun st =>
    (friOutMO pk.pub.sys.fri alg salts st.1.ch fuel (claimsOfRun pk.pub st.1 (alg.opened st.1.ch))
      st.1.state).bind fun fo => .pure (st, fo)

theorem psim_chalPrefixMO (pk : ProvingKey) (cl : ByteZk.Claims) (fuel : ℕ) :
    PSim (chalPrefixMO alg salts pk cl fuel) (chalPrefixO pk alg salts cl fuel)
      fun p => (p.1.1, p.2.1) := by
  unfold chalPrefixMO chalPrefixO
  refine (psim_starkRunMO alg salts pk cl).bind fun st => ?_
  exact (psim_friOutMO alg salts st.1.ch pk.pub.sys.fri fuel
    (claimsOfRun pk.pub st.1 (alg.opened st.1.ch)) st.1.state).bind fun _ => psim_pure rfl

/-- **The memoized prover reads the challenges of the plain prover**: from every log and stream,
the challenges its programmed run's log gives are those of the plain prover's. -/
theorem runChalOf_memo (pk : ProvingKey) (cl : ByteZk.Claims) (fuel : ℕ) (fx : NodeTable)
    (l : Log ByteAns) (ω : List Digest) :
    runChalOf (logOracle (progRun (hidingSingleProofMOWith pk alg salts cl fuel fx) l ω).2)
        pk alg salts cl fuel =
      runChalOf (logOracle (progRun (hidingSingleProofO pk alg salts cl fuel) l ω).2)
        pk alg salts cl fuel := by
  rw [runChalOf_eq_run, runChalOf_eq_run]
  have hO := progRun_prefix_of_eq (hidingSingleProofO pk alg salts cl fuel)
    (starkRunO pk alg salts cl) (fun sr => friOutO pk.pub.sys.fri alg salts sr.ch fuel
      (claimsOfRun pk.pub sr (alg.opened sr.ch)) sr.state) rfl l ω
  have hM := progRun_prefix_of_eq (hidingSingleProofMOWith pk alg salts cl fuel fx)
    (starkRunMO pk alg salts cl) (fun st => friOutMO pk.pub.sys.fri alg salts st.1.ch fuel
      (claimsOfRun pk.pub st.1 (alg.opened st.1.ch)) st.1.state) rfl l ω
  change (progRun (chalPrefixO pk alg salts cl fuel) l ω).2 <+: _ at hO
  change (progRun (chalPrefixMO alg salts pk cl fuel) l ω).2 <+: _ at hM
  obtain ⟨-, hlog, -⟩ := psim_chalPrefixMO alg salts pk cl fuel l ω
  rw [hlog] at hM
  have ho := outcome_progRun (chalPrefixO pk alg salts cl fuel) l ω
  rw [ho.run_eq (f := logOracle (progRun (hidingSingleProofMOWith pk alg salts cl fuel fx) l ω).2)
      fun x y hxy => Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hM),
    ho.run_eq (f := logOracle (progRun (hidingSingleProofO pk alg salts cl fuel) l ω).2)
      fun x y hxy => Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hO)]

/-- The challenges of the stream run of the memoized prover on the algebraic part `alg`. -/
def streamChalMO (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (cl : ByteZk.Claims)
    {nF H L : ℕ} (σ : SaltRnd nF H L) {B : ℕ} (ω : Fin B → Digest) : RunChal :=
  runChalOf (logOracle (progRun (hidingSingleProofMO pk alg (saltsOf σ) cl fuel) []
    (List.ofFn ω)).2) pk alg (saltsOf σ) cl fuel

/-- **The memoized prover's stream challenges are `streamChal`.** -/
theorem streamChalMO_eq (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (cl : ByteZk.Claims)
    {nF H L : ℕ} (σ : SaltRnd nF H L) {B : ℕ} (ω : Fin B → Digest) :
    streamChalMO pk fuel alg cl σ ω = streamChal pk fuel alg cl σ ω :=
  runChalOf_memo alg (saltsOf σ) pk cl fuel [] [] (List.ofFn ω)

end Memo

/-! ## Anchored states -/

section Anchor

variable (sep : DomainSep)

/-- No transcript query of the log has a payload that starts with `A`. -/
def Unc (A : List UInt8) (l : Log ByteAns) : Prop :=
  ∀ e ∈ l, ∀ P, e.1 = sep.transcriptInput P → ¬ A <+: bl P

/-- The input of `s` starts with bytes that start no transcript query of the log. -/
def Anch (s : ChallengerState) (l : Log ByteAns) : Prop :=
  ∃ A, A <+: bl s.input ∧ Unc sep A l

/-- `s` is anchored, or hashes next with a fresh transcript query. -/
def Hs (s : ChallengerState) (l : Log ByteAns) : Prop :=
  Anch sep s l ∨ (s.output = [] ∧ l.dlookup (sep.transcriptInput s.input) = none)

/-- Anchored or exhausted. -/
def AE (s : ChallengerState) (l : Log ByteAns) : Prop := Anch sep s l ∨ s.exhausted = true

/-- `Hs` or exhausted. -/
def HE (s : ChallengerState) (l : Log ByteAns) : Prop := Hs sep s l ∨ s.exhausted = true

variable {sep}

theorem Unc.fresh {A : List UInt8} {l : Log ByteAns} (h : Unc sep A l) {P : ByteArray}
    (hP : A <+: bl P) : l.dlookup (sep.transcriptInput P) = none := by
  cases hl : l.dlookup (sep.transcriptInput P) with
  | none => rfl
  | some y => exact absurd hP (h _ (List.of_mem_dlookup (Option.mem_def.mpr hl)) P rfl)

theorem Anch.fresh {s : ChallengerState} {l : Log ByteAns} (h : Anch sep s l) :
    l.dlookup (sep.transcriptInput s.input) = none :=
  let ⟨_, hA, hu⟩ := h
  hu.fresh hA

theorem Hs.fresh {s : ChallengerState} {l : Log ByteAns} (h : Hs sep s l) :
    l.dlookup (sep.transcriptInput s.input) = none :=
  Or.elim h Anch.fresh And.right

theorem Anch.observeBytes {s : ChallengerState} {l : Log ByteAns} (h : Anch sep s l)
    (b : ByteArray) : Anch sep (s.observeBytes b) l := by
  obtain ⟨A, hA, hu⟩ := h
  refine ⟨A, ?_, hu⟩
  rw [observeBytes_input, bl_append]
  exact hA.trans (List.prefix_append _ _)

theorem Anch.observe3 {s : ChallengerState} {l : Log ByteAns} (h : Anch sep s l)
    (o : Observation Goldilocks GoldilocksExt3 Digest) : Anch sep (s.observe3 o) l := by
  cases o <;> exact h.observeBytes _

theorem Anch.obs3 {l : Log ByteAns} :
    ∀ (os : List (Observation Goldilocks Ext Digest)) {s : ChallengerState}, Anch sep s l →
      Anch sep (obs3 s os) l
  | [], _, h => h
  | o :: os, _, h => Anch.obs3 os (h.observe3 o)


theorem obs3_output_of_nil : ∀ (os : List (Observation Goldilocks Ext Digest))
    (s : ChallengerState), s.output = [] → (obs3 s os).output = []
  | [], _, h => h
  | o :: os, s, _ => obs3_output_of_nil os (s.observe3 o) (observe3_output s o)

theorem obs3_output_ne_nil {os : List (Observation Goldilocks Ext Digest)} (hos : os ≠ [])
    (s : ChallengerState) : (obs3 s os).output = [] := by
  cases os with
  | nil => exact absurd rfl hos
  | cons o os => exact obs3_output_of_nil os (s.observe3 o) (observe3_output s o)

theorem Unc.of_onlyKeys {α : Type} {A : List UInt8} {l l' : Log ByteAns}
    {c : OracleComp ByteAns α} {a : α} (hc : OnlyKeys (NonT sep) c) (h : Outcome c l a l')
    (hu : Unc sep A l) : Unc sep A l' := by
  obtain ⟨t, rfl, ht⟩ := hc.outcome h
  intro e he P hP
  rcases List.mem_append.mp he with he | he
  · exact hu e he P hP
  · exact absurd hP (ht e he P)

theorem unc_of_onlyKeys_nil {α : Type} {l' : Log ByteAns} {c : OracleComp ByteAns α} {a : α}
    (hc : OnlyKeys (NonT sep) c) (h : Outcome c [] a l') (A : List UInt8) : Unc sep A l' :=
  Unc.of_onlyKeys hc h fun _ he => absurd he List.not_mem_nil

theorem Anch.of_onlyKeys {α : Type} {s : ChallengerState} {l l' : Log ByteAns}
    {c : OracleComp ByteAns α} {a : α} (h : Anch sep s l) (hc : OnlyKeys (NonT sep) c)
    (ho : Outcome c l a l') : Anch sep s l' :=
  let ⟨A, hA, hu⟩ := h
  ⟨A, hA, hu.of_onlyKeys hc ho⟩

theorem AE.he {s : ChallengerState} {l : Log ByteAns} (h : AE sep s l) : HE sep s l :=
  Or.imp Or.inl id h

theorem AE.observe3 {s : ChallengerState} {l : Log ByteAns} (h : AE sep s l)
    (o : Observation Goldilocks GoldilocksExt3 Digest) : AE sep (s.observe3 o) l :=
  Or.imp (·.observe3 o) (fun e => (observe3_exhausted s o).trans e) h

end Anchor

/-! ## The bad event: an answer that starts a logged transcript payload -/

section Bad

variable (sep : DomainSep)

/-- A transcript query whose answer starts the payload of a transcript query of the log (the
query itself included). -/
def badT (l : Log ByteAns) (x : DomainSep.KeyedInput) (y : Digest) : Prop :=
  (∃ P, x = sep.transcriptInput P) ∧ ¬ Unc sep (bl y.toBytes) (l ++ [⟨x, y⟩])

/-- `badT` at a log of at most `M` entries. -/
def badTM (M : ℕ) (l : Log ByteAns) (x : DomainSep.KeyedInput) (y : Digest) : Prop :=
  l.length ≤ M ∧ badT sep l x y

open Classical in
/-- The digest whose bytes start the payload of `k`, if any. -/
noncomputable def headDigest (k : DomainSep.KeyedInput) : Digest :=
  if h : ∃ d : Digest, bl d.toBytes <+: bl k.payload then h.choose else default

theorem headDigest_eq {k : DomainSep.KeyedInput} {d : Digest} (h : bl d.toBytes <+: bl k.payload) :
    headDigest k = d := by
  unfold headDigest
  split
  · rename_i hex
    exact digest_eq_of_prefix' hex.choose_spec h
  · rename_i hn
    exact absurd ⟨d, h⟩ hn

/-- **A fresh answer is bad with probability at most `(M + 1) / 2^256`**: it must be the digest
that starts the payload of one of the at most `M + 1` queries of the log. -/
theorem fractionLE_badTM (M : ℕ) (l : Log ByteAns) (x : DomainSep.KeyedInput) :
    FractionLE (badTM sep M l x) ((M + 1 : ℕ) / 2 ^ 256) := by
  classical
  by_cases hM : l.length ≤ M
  · refine ⟨((l.map Sigma.fst ++ [x]).map headDigest).toFinset, ?_, ?_⟩
    · have h1 := List.toFinset_card_le ((l.map Sigma.fst ++ [x]).map headDigest)
      simp only [List.length_map, List.length_append, List.length_singleton] at h1
      have h2 : ((((l.map Sigma.fst ++ [x]).map headDigest).toFinset.card : ℕ) : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans (by omega)
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity)]
      exact h2
    · rintro y ⟨-, -, hU⟩
      simp only [Unc, not_forall, not_not] at hU
      obtain ⟨e, he, P, hP, hpre⟩ := hU
      have hy : headDigest e.1 = y := headDigest_eq (by rw [hP]; exact hpre)
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨e.1, ?_, hy⟩
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      · rw [List.mem_singleton] at he
        subst he
        exact List.mem_append_right _ (List.mem_singleton_self _)
  · refine ⟨∅, ?_, fun y hy => absurd hy.1 hM⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Some fresh transcript answer is bad** with probability at most `N (M + 1) / 2^256` for a
computation of at most `N` queries. -/
theorem prob_hasBadTM_le {α : Type} (c : OracleComp ByteAns α) {N : ℕ} (hN : c.QueryBound N)
    (M : ℕ) (l : Log ByteAns) :
    prob (fun _ l' => HasBadFrom (badTM sep M) l.length l') c l ≤ N * ((M + 1 : ℕ) / 2 ^ 256) :=
  prob_hasBadFrom_le_on (P := fun x => ∃ P, x = sep.transcriptInput P) (by positivity)
    (fun _ _ _ hP hb => hP hb.2.1) (fun l x _ _ => fractionLE_badTM sep M l x) hN.queryBoundOn l

variable {sep}

theorem HasBadFrom.mono_index {bad : Log ByteAns → (x : DomainSep.KeyedInput) → Digest → Prop}
    {n m : ℕ} {l : Log ByteAns} (h : HasBadFrom bad n l) (hmn : m ≤ n) : HasBadFrom bad m l :=
  let ⟨l₁, e, l₂, hl, hn, hb⟩ := h
  ⟨l₁, e, l₂, hl, hmn.trans hn, hb⟩

theorem hasBadTM_of_hasBadT {M k : ℕ} {l' : Log ByteAns} (h : HasBadFrom (badT sep) k l')
    (hl : l'.length ≤ M + 1) : HasBadFrom (badTM sep M) k l' := by
  obtain ⟨l₁, e, l₂, rfl, hn, hb⟩ := h
  refine ⟨l₁, e, l₂, rfl, hn, ?_, hb⟩
  simp only [List.length_append, List.length_cons] at hl
  omega

theorem unc_of_not_badT {l : Log ByteAns} {P : ByteArray} {y : Digest}
    (h : ¬ badT sep l (sep.transcriptInput P) y) :
    Unc sep (bl y.toBytes) (l ++ [⟨sep.transcriptInput P, y⟩]) := by
  by_contra hu
  exact h ⟨⟨P, rfl⟩, hu⟩

end Bad

/-! ## Runs that stay fresh and anchored unless a transcript answer is bad -/

section Det

variable (sep : DomainSep)

/-- Unless some fresh transcript answer is bad, the run of `c` from `l` makes only fresh queries
(its log grows by its number of queries) and ends in `Q`. -/
def Det {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns)
    (Q : α → Log ByteAns → Prop) : Prop :=
  ∀ r n l', Outcome (withCount c) l (r, n) l' → ¬ HasBadFrom (badT sep) l.length l' →
    l'.length = l.length + n ∧ Q r l'

variable {sep}

theorem Det.pure' {α : Type} {a : α} {l : Log ByteAns} {Q : α → Log ByteAns → Prop}
    (h : Q a l) : Det sep (OracleComp.pure a) l Q := by
  intro r n l' ho _
  have ho' : (r, n) = (a, 0) ∧ l' = l := ho
  obtain ⟨hr, rfl⟩ := ho'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
  exact ⟨rfl, h⟩

theorem Det.mono {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {Q Q' : α → Log ByteAns → Prop} (h : Det sep c l Q) (hQ : ∀ r l', Q r l' → Q' r l') :
    Det sep c l Q' :=
  fun r n l' ho hnb => (h r n l' ho hnb).imp_right (hQ r l')

theorem Det.bind {α β : Type} {c : OracleComp ByteAns α} {g : α → OracleComp ByteAns β}
    {l : Log ByteAns} {Q : α → Log ByteAns → Prop} {R : β → Log ByteAns → Prop}
    (hc : Det sep c l Q) (hg : ∀ a l₁, l <+: l₁ → Q a l₁ → Det sep (g a) l₁ R) :
    Det sep (c.bind g) l R := by
  intro r n l' ho hnb
  rw [withCount_bind] at ho
  obtain ⟨⟨a, m⟩, l₁, h₁, h₂⟩ := outcome_bind.mp ho
  obtain ⟨⟨b, k⟩, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  have h₄' : (r, n) = (b, m + k) ∧ l' = l₂ := h₄
  obtain ⟨hr, hl'⟩ := h₄'
  rw [Prod.mk.injEq] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hp1 : l <+: l₁ := h₁.prefix
  have hp2 : l₁ <+: l₂ := h₃.prefix
  obtain ⟨e1, hQ⟩ := hc a m l₁ h₁ fun hb => hnb (by rw [hl']; exact hb.of_prefix hp2)
  obtain ⟨e2, hR⟩ := hg a l₁ hp1 hQ b k l₂ h₃ fun hb =>
    hnb (by rw [hl']; exact HasBadFrom.mono_index hb (by omega))
  subst hr1 hr2 hl'
  exact ⟨by omega, hR⟩

/-- A fresh transcript query, then a run that is `Det` from every answer that is not bad. -/
theorem det_query_fresh {α : Type} {P : ByteArray} {k : Digest → OracleComp ByteAns α}
    {l : Log ByteAns} {Q : α → Log ByteAns → Prop}
    (hx : l.dlookup (sep.transcriptInput P) = none)
    (hk : ∀ y, ¬ badT sep l (sep.transcriptInput P) y →
      Det sep (k y) (l ++ [⟨sep.transcriptInput P, y⟩]) Q) :
    Det sep (.queryBind (sep.transcriptInput P) k) l Q := by
  intro r n l' ho hnb
  have ho' : Outcome (.queryBind (sep.transcriptInput P) fun y =>
      (withCount (k y)).bind fun p => .pure (p.1, p.2 + 1)) l (r, n) l' := ho
  rw [outcome_queryBind_of_fresh hx] at ho'
  obtain ⟨y, hy⟩ := ho'
  obtain ⟨⟨r', m⟩, l₁, h₁, h₂⟩ := outcome_bind.mp hy
  have h₂' : (r, n) = (r', m + 1) ∧ l' = l₁ := h₂
  obtain ⟨hr, hl'⟩ := h₂'
  rw [Prod.mk.injEq] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hnby : ¬ badT sep l (sep.transcriptInput P) y := fun hb =>
    hnb (by rw [hl']; exact (hasBadFrom_concat.mpr (Or.inr ⟨le_rfl, hb⟩)).of_prefix h₁.prefix)
  obtain ⟨e, hq⟩ := hk y hnby r' m l₁ h₁ fun hb =>
    hnb (by rw [hl']; exact HasBadFrom.mono_index hb (by simp))
  subst hr1 hr2 hl'
  refine ⟨?_, hq⟩
  rw [e]
  simp only [List.length_append, List.length_singleton]
  omega

theorem det_sampleByteO {s : ChallengerState} {l : Log ByteAns} (hs : Hs sep s l) :
    Det sep (sampleByteO sep s) l fun r l' => Anch sep r.2 l' := by
  obtain ⟨input, output, ex⟩ := s
  cases output with
  | cons b o =>
    have hA : Anch sep ⟨input, b :: o, ex⟩ l :=
      Or.resolve_right hs fun h => List.cons_ne_nil _ _ h.1
    exact Det.pure' (show Anch sep ⟨input, o, ex⟩ l from hA)
  | nil =>
    refine det_query_fresh hs.fresh fun y hy => Det.pure' ?_
    refine ⟨bl y.toBytes, ?_, unc_of_not_badT hy⟩
    rw [sampleByte_input_of_nil (fun _ => y.toBytes) rfl]

theorem det_sampleBytesO : ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState)
    (l : Log ByteAns), Anch sep s l →
      Det sep (sampleBytesO sep count shift acc s) l fun r l' => Anch sep r.2 l'
  | 0, _, _, _, _, h => Det.pure' h
  | count + 1, _, _, _, _, h =>
    (det_sampleByteO (Or.inl h)).bind fun p l₁ _ hp => det_sampleBytesO count _ _ p.2 l₁ hp

theorem det_sampleBytesO_succ (count : ℕ) (shift acc : UInt64) {s : ChallengerState}
    {l : Log ByteAns} (h : Hs sep s l) :
    Det sep (sampleBytesO sep (count + 1) shift acc s) l fun r l' => Anch sep r.2 l' :=
  (det_sampleByteO h).bind fun p l₁ _ hp => det_sampleBytesO count _ _ p.2 l₁ hp

theorem det_sampleBitsO (bits : ℕ) {s : ChallengerState} {l : Log ByteAns} (h : Hs sep s l) :
    Det sep (sampleBitsO sep s bits) l fun r l' => Anch sep r.2 l' :=
  (det_sampleBytesO_succ 7 0 0 h).bind fun _ _ _ hp => Det.pure' hp

theorem det_sampleBaseWithO : ∀ (n : ℕ) (s : ChallengerState) (l : Log ByteAns), Hs sep s l →
    Det sep (sampleBaseWithO sep n s) l fun r l' => ∀ a s', r = some (a, s') → Anch sep s' l'
  | 0, _, _, _ => Det.pure' fun _ _ h => by cases h
  | n + 1, s, l, h => by
    cases hex : s.exhausted
    · have e : sampleBaseWithO sep (n + 1) s = (sampleBytesO sep 8 0 0 s).bind fun p =>
          match Goldilocks.ofCanonical? p.1 with
          | some a => .pure (some (a, p.2))
          | none => sampleBaseWithO sep n p.2 := by
        simp only [sampleBaseWithO, hex, Bool.false_eq_true, ↓reduceIte]
        try rfl
      rw [e]
      refine (det_sampleBytesO_succ 7 0 0 h).bind fun p l₁ _ hp => ?_
      split
      · exact Det.pure' fun a' s' he => by cases he; exact hp
      · exact det_sampleBaseWithO n p.2 l₁ (Or.inl hp)
    · have e : sampleBaseWithO sep (n + 1) s = .pure none := by
        simp only [sampleBaseWithO, hex, ↓reduceIte]
      rw [e]
      exact Det.pure' fun _ _ h => by cases h

theorem det_sampleExt3O {s : ChallengerState} {l : Log ByteAns} (h : HE sep s l) :
    Det sep (sampleExt3O sep s) l fun r l' => AE sep r.2 l' := by
  cases hex : s.exhausted
  · have hs : Hs sep s l := Or.resolve_right h (by simp [hex])
    unfold sampleExt3O
    refine (det_sampleBaseWithO _ s l hs).bind fun r₀ l₀ _ h₀ => ?_
    rcases r₀ with _ | ⟨c0, s₁⟩
    · exact Det.pure' (Or.inr rfl)
    · refine (det_sampleBaseWithO _ s₁ l₀ (Or.inl (h₀ c0 s₁ rfl))).bind fun r₁ l₁ _ h₁ => ?_
      rcases r₁ with _ | ⟨c1, s₂⟩
      · exact Det.pure' (Or.inr rfl)
      · refine (det_sampleBaseWithO _ s₂ l₁ (Or.inl (h₁ c1 s₂ rfl))).bind fun r₂ l₂ _ h₂ => ?_
        rcases r₂ with _ | ⟨c2, s₃⟩
        · exact Det.pure' (Or.inr rfl)
        · exact Det.pure' (Or.inl (h₂ c2 s₃ rfl))
  · rw [sampleExt3O_of_exhausted sep hex]
    exact Det.pure' (Or.inr rfl)

theorem det_sampleExtManyO : ∀ (k : ℕ) (s : ChallengerState) (l : Log ByteAns), AE sep s l →
    Det sep (sampleExtManyO sep k s) l fun r l' => AE sep r.2 l'
  | 0, _, _, h => Det.pure' h
  | k + 1, _, _, h => (det_sampleExt3O h.he).bind fun p l₁ _ hp =>
      (det_sampleExtManyO k p.2 l₁ hp).bind fun _ _ _ hq => Det.pure' hq

theorem det_sampleExtManyO_succ (k : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (h : HE sep s l) :
    Det sep (sampleExtManyO sep (k + 1) s) l fun r l' => AE sep r.2 l' :=
  (det_sampleExt3O h).bind fun p l₁ _ hp =>
    (det_sampleExtManyO k p.2 l₁ hp).bind fun _ _ _ hq => Det.pure' hq

theorem det_scheduleO {s : ChallengerState} {l : Log ByteAns} {mw : ℕ} (mo : ℕ)
    (hk : 1 ≤ Fri.tensorNumChallenges mw) (h : HE sep s l) :
    Det sep (scheduleO sep s mw mo) l fun r l' => AE sep r.2 l' := by
  obtain ⟨k, hk'⟩ : ∃ k, Fri.tensorNumChallenges mw = k + 1 :=
    ⟨Fri.tensorNumChallenges mw - 1, by omega⟩
  unfold scheduleO
  rw [hk']
  exact (det_sampleExtManyO_succ k h).bind fun p l₁ _ hp =>
    (det_sampleExtManyO _ p.2 l₁ hp).bind fun _ _ _ hq => Det.pure' hq

theorem det_lookupChallengesO {s : ChallengerState} {l : Log ByteAns} (h : HE sep s l) :
    Det sep (lookupChallengesO sep s) l fun r l' => AE sep r.2.2 l' :=
  (det_sampleExt3O h).bind fun _ _ _ hb => (det_sampleExt3O (hb.observe3 _).he).bind
    fun _ _ _ hg => Det.pure' (hg.observe3 _)

theorem det_sampleIndicesO (bits : ℕ) : ∀ (count : ℕ) (s : ChallengerState) (l : Log ByteAns),
    Hs sep s l → Det sep (sampleIndicesO sep bits count s) l fun _ _ => True
  | 0, _, _, _ => Det.pure' trivial
  | count + 1, _, _, h => (det_sampleBitsO bits h).bind fun p l₁ _ hp =>
      (det_sampleIndicesO bits count p.2 l₁ (Or.inl hp)).bind fun _ _ _ _ => Det.pure' trivial

/-! ### The proof-of-work search -/

theorem sampleBitsO_nil {s : ChallengerState} (hs : s.output = []) (bits : ℕ) :
    sampleBitsO sep s bits = .queryBind (sep.transcriptInput s.input) fun d =>
      .pure ((readWords d 0).toNat % 2 ^ bits, wordsState d 1) := by
  unfold sampleBitsO
  rw [sampleBytesO_eight_of_nil sep hs]
  rfl

theorem bl_observe3_base (s : ChallengerState) (a : Goldilocks) :
    bl (s.observe3 (.base a)).input = bl s.input ++ bl (a.pushBytes ByteArray.empty) :=
  bl_append _ _

/-- Every transcript query of the log whose payload starts with `A` is the query of a
candidate `v < w` of the search from `s`. -/
def GrindInv (sep : DomainSep) (s : ChallengerState) (A : List UInt8) (w : ℕ)
    (l : Log ByteAns) : Prop :=
  ∀ e ∈ l, ∀ P, e.1 = sep.transcriptInput P → A <+: bl P →
    ∃ v < w, P = (s.observe3 (.base (Goldilocks.ofNat v))).input

/-- The state kept for a failed search is anchored by bytes no longer than `s`'s input that do
not start it. -/
def FirstInv (sep : DomainSep) (s : ChallengerState) (first : Option (ℕ × ChallengerState))
    (l : Log ByteAns) : Prop :=
  ∀ q, first = some q → ∃ A', A' <+: bl q.2.input ∧ Unc sep A' l ∧ ¬ A' <+: bl s.input ∧
    A'.length ≤ (bl s.input).length

theorem cand_fresh {s : ChallengerState} {A : List UInt8} {w F : ℕ} {l : Log ByteAns}
    (hg : GrindInv sep s A w l) (hA : A <+: bl s.input) (hwF : w ≤ F)
    (hdist : ∀ v v', v ≤ F → v' ≤ F → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    l.dlookup (sep.transcriptInput (s.observe3 (.base (Goldilocks.ofNat w))).input) = none := by
  cases hl : l.dlookup (sep.transcriptInput (s.observe3 (.base (Goldilocks.ofNat w))).input) with
  | none => rfl
  | some y =>
    have hm := List.of_mem_dlookup (Option.mem_def.mpr hl)
    obtain ⟨v, hv, hP⟩ := hg _ hm _ rfl
      (by rw [bl_observe3_base]; exact hA.trans (List.prefix_append _ _))
    have hb := congrArg bl hP
    rw [bl_observe3_base, bl_observe3_base] at hb
    have := hdist w v hwF (by omega) (bl_injective (List.append_cancel_left hb))
    omega

/-- **The memoized search stays fresh and anchored** unless a transcript answer is bad, for
distinct candidate encodings and an input of at least `32` bytes. -/
theorem det_grindCheckMO {bits : ℕ} {s : ChallengerState} {A : List UInt8}
    (hA : A <+: bl s.input) (h32 : 32 ≤ (bl s.input).length) {F : ℕ}
    (hdist : ∀ v v', v ≤ F → v' ≤ F → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns), w + fuel ≤ F →
      (first = none → w = 0) → GrindInv sep s A w l → FirstInv sep s first l →
      Det sep (grindCheckMO sep bits fuel w first s) l fun r l' => Anch sep r.2.2 l'
  | 0, w, none, l, hw, h0, hg, _ => by
    obtain rfl := h0 rfl
    show Det sep ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).bind fun p =>
      .pure (Goldilocks.ofNat 0, !p.2.exhausted && (p.1 == 0), p.2)) l _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind]
    refine det_query_fresh (cand_fresh hg hA (by omega) hdist) fun d hd => ?_
    exact Det.pure' ⟨bl d.toBytes, List.prefix_rfl, unc_of_not_badT hd⟩
  | 0, _, some q, _, _, _, _, hf => by
    obtain ⟨A', h1, h2, -, -⟩ := hf q rfl
    exact Det.pure' ⟨A', h1, h2⟩
  | fuel + 1, w, first, l, hw, h0, hg, hf => by
    show Det sep ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
      else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s) l _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind]
    refine det_query_fresh (cand_fresh hg hA (by omega) hdist) fun d hd => ?_
    have hu := unc_of_not_badT hd
    simp only [OracleComp.pure_bind]
    split_ifs with hp
    · exact Det.pure' ⟨bl d.toBytes, List.prefix_rfl, hu⟩
    · have hKw : ∀ e ∈ l ++ [(⟨sep.transcriptInput (s.observe3 (.base (Goldilocks.ofNat w))).input,
          d⟩ : Sigma ByteAns)], e ∉ l → ∀ P, e.1 = sep.transcriptInput P →
            P = (s.observe3 (.base (Goldilocks.ofNat w))).input := by
        intro e he hnl P hP
        rcases List.mem_append.mp he with he | he
        · exact absurd he hnl
        · rw [List.mem_singleton] at he
          subst he
          exact (congrArg DomainSep.KeyedInput.payload hP).symm
      refine det_grindCheckMO hA h32 hdist fuel (w + 1) _ _ (by omega)
        (fun h => by cases first <;> cases h) ?_ ?_
      · intro e he P hP hAP
        by_cases hnl : e ∈ l
        · obtain ⟨v, hv, hPv⟩ := hg e hnl P hP hAP
          exact ⟨v, by omega, hPv⟩
        · exact ⟨w, by omega, hKw e he hnl P hP⟩
      · intro q hq
        cases first with
        | none =>
          obtain rfl := Option.some.inj hq
          refine ⟨bl d.toBytes, List.prefix_rfl, hu, fun hpre => ?_, ?_⟩
          · exact hu _ (List.mem_append_right _ (List.mem_singleton_self _)) _ rfl
              (hpre.trans (by rw [bl_observe3_base]; exact List.prefix_append _ _))
          · rw [ByteZk.bl_digest_length]
            exact h32
        | some q0 =>
          obtain rfl := Option.some.inj hq
          obtain ⟨A', h1, h2, h3, h4⟩ := hf q0 rfl
          refine ⟨A', h1, fun e he P hP hAP => ?_, h3, h4⟩
          by_cases hnl : e ∈ l
          · exact h2 e hnl P hP hAP
          · rw [hKw e he hnl P hP, bl_observe3_base] at hAP
            exact h3 (List.prefix_of_prefix_length_le hAP (List.prefix_append _ _) h4)

/-- **The memoized proof-of-work check stays fresh and anchored** unless a transcript answer is
bad. -/
theorem det_powCheckMO (bits fuel : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (h : AE sep s l) (h32 : 32 ≤ (bl s.input).length)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    Det sep (powCheckMO sep bits fuel s) l fun r l' => AE sep r.2.2 l' := by
  unfold powCheckMO
  by_cases hex : s.exhausted = true
  · simp only [hex, ↓reduceIte]
    exact Det.pure' (Or.inr hex)
  · simp only [hex, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hb
    · exact Det.pure' h
    · obtain ⟨A, hA, hu⟩ := Or.resolve_right h hex
      exact (det_grindCheckMO hA h32 hdist fuel 0 none l (by omega) (fun _ => rfl)
        (fun e he P hP hAP => absurd hAP (hu e he P hP)) (fun q hq => by cases hq)).mono
        fun _ _ h => Or.inl h

theorem qb_grindCheckMO_fresh (sep : DomainSep) (bits : ℕ) (s : ChallengerState) :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)),
      (grindCheckMO sep bits fuel w first s).QueryBound (8 * fuel + 8)
  | 0, _, none => qb_bind_le (qb_sampleBitsO sep _ bits) (fun _ => queryBound_pure _ 0) (by omega)
  | 0, _, some _ => queryBound_pure _ _
  | fuel + 1, w, first => qb_bind_le (qb_sampleBitsO sep _ bits) (m := 8 * fuel + 8)
      (fun p => by
        split
        · exact queryBound_pure _ _
        · exact qb_grindCheckMO_fresh sep bits s fuel (w + 1) _) (by omega)

theorem qb_powCheckMO_fresh (sep : DomainSep) (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckMO sep bits fuel s).QueryBound (8 * fuel + 8) := by
  unfold powCheckMO
  split_ifs
  · exact queryBound_pure _ _
  · exact queryBound_pure _ _
  · exact qb_grindCheckMO_fresh sep bits s fuel 0 none

end Det

/-! ## Probabilities -/

section Prob

variable {sep : DomainSep}

theorem withCount_map_fst {α : Type} (c : OracleComp ByteAns α) :
    (withCount c).bind (fun p => OracleComp.pure p.1) = c := by
  induction c with
  | pure a => rfl
  | queryBind x k ih =>
    show OracleComp.queryBind x (fun y => ((withCount (k y)).bind fun p =>
      OracleComp.pure (p.1, p.2 + 1)).bind fun p => OracleComp.pure p.1) = _
    congr 1
    funext y
    rw [OracleComp.bind_assoc]
    simp only [OracleComp.pure_bind]
    exact ih y

/-- **A `Det` run is fresh and ends in `Q`**, except with probability `N (m + N + 1) / 2^256`
for a computation of at most `N` queries from a log of `m` entries. -/
theorem prob_not_det_le {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {Q : α → Log ByteAns → Prop} (hd : Det sep c l Q) {N : ℕ} (hN : c.QueryBound N) :
    prob (fun r l' => l'.length ≠ l.length + r.2 ∨ ¬ Q r.1 l') (withCount c) l ≤
      (N : ℝ) * (((l.length + N + 1 : ℕ) : ℝ) / 2 ^ 256) := by
  have hN' := queryBound_withCount c hN
  refine (prob_mono_of_outcome fun r l' ho hE => ?_).trans
    (prob_hasBadTM_le sep (withCount c) hN' (l.length + N) l)
  by_contra hnb
  obtain ⟨a, n⟩ := r
  have hlen := ho.length_le hN'
  obtain ⟨e, hq⟩ := hd a n l' ho fun hb => hnb (hasBadTM_of_hasBadT hb (by omega))
  exact hE.elim (fun h => h e) fun h => h hq

/-- **Counted freshness of a `Det` run.** -/
theorem nfP_le_of_det {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {Q : α → Log ByteAns → Prop} (hd : Det sep c l Q) {N : ℕ} (hN : c.QueryBound N) :
    nfP c l ≤ (N : ℝ) * (((l.length + N + 1 : ℕ) : ℝ) / 2 ^ 256) :=
  (prob_mono (fun _ _ h => Or.inl h) _ _).trans (prob_not_det_le hd hN)

/-- **A `Det` run ends in `Q`**, except with probability `N (m + N + 1) / 2^256`. -/
theorem prob_not_Q_le {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {Q : α → Log ByteAns → Prop} (hd : Det sep c l Q) {N : ℕ} (hN : c.QueryBound N) :
    prob (fun r l' => ¬ Q r l') c l ≤ (N : ℝ) * (((l.length + N + 1 : ℕ) : ℝ) / 2 ^ 256) := by
  conv_lhs => rw [← withCount_map_fst c]
  rw [prob_bind_pure]
  exact (prob_mono (fun _ _ h => Or.inr h) _ _).trans (prob_not_det_le hd hN)

/-! ### Counted freshness of the transcript samples -/

theorem nfP_sampleExt3O_le {s : ChallengerState} {l : Log ByteAns} (h : HE sep s l) :
    nfP (sampleExt3O sep s) l ≤ (extQ : ℝ) * (((l.length + extQ + 1 : ℕ) : ℝ) / 2 ^ 256) :=
  nfP_le_of_det (det_sampleExt3O h) (qb_sampleExt3O sep s)

theorem nfP_lookupChallengesO_le {s : ChallengerState} {l : Log ByteAns} (h : HE sep s l) :
    nfP (lookupChallengesO sep s) l ≤
      ((2 * extQ : ℕ) : ℝ) * (((l.length + 2 * extQ + 1 : ℕ) : ℝ) / 2 ^ 256) :=
  nfP_le_of_det (det_lookupChallengesO h) (qb_lookupChallengesO sep s)

theorem det_sampleExtManyO_he (k : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (h : HE sep s l) : Det sep (sampleExtManyO sep k s) l fun r l' => HE sep r.2 l' := by
  cases k with
  | zero => exact Det.pure' h
  | succ k => exact (det_sampleExtManyO_succ k h).mono fun _ _ h => h.he

theorem nfP_scheduleO_le {s : ChallengerState} {l : Log ByteAns} (mw mo : ℕ) (h : HE sep s l) :
    nfP (scheduleO sep s mw mo) l ≤
      (((Fri.tensorNumChallenges mw + Fri.tensorNumChallenges mo) * extQ : ℕ) : ℝ) *
        (((l.length + (Fri.tensorNumChallenges mw + Fri.tensorNumChallenges mo) * extQ + 1 : ℕ) :
          ℝ) / 2 ^ 256) := by
  refine nfP_le_of_det (sep := sep) (Q := fun _ _ => True) ?_ (qb_scheduleO sep s mw mo)
  unfold scheduleO
  exact (det_sampleExtManyO_he _ h).bind fun p _ _ hp =>
    (det_sampleExtManyO_he _ hp).bind fun _ _ _ _ => Det.pure' trivial

theorem nfP_powCheckMO_le (bits fuel : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (h : AE sep s l) (h32 : 32 ≤ (bl s.input).length)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    nfP (powCheckMO sep bits fuel s) l ≤
      ((8 * fuel + 8 : ℕ) : ℝ) * (((l.length + (8 * fuel + 8) + 1 : ℕ) : ℝ) / 2 ^ 256) :=
  nfP_le_of_det (det_powCheckMO bits fuel h h32 hdist) (qb_powCheckMO_fresh sep bits fuel s)

theorem nfP_sampleIndicesO_le (bits count : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (h : Hs sep s l) :
    nfP (sampleIndicesO sep bits count s) l ≤
      ((8 * count : ℕ) : ℝ) * (((l.length + 8 * count + 1 : ℕ) : ℝ) / 2 ^ 256) :=
  nfP_le_of_det (det_sampleIndicesO bits count s l h) (qb_sampleIndicesO sep bits count s)

/-! ### Composition along `bind` -/

theorem prob_bind_le_good {α β : Type} {c : OracleComp ByteAns α} {k : α → OracleComp ByteAns β}
    {E : β → Log ByteAns → Prop} (G : α → Log ByteAns → Prop) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    {l : Log ByteAns} (hG : prob (fun a l' => ¬ G a l') c l ≤ ε₁)
    (hk : ∀ a l', Outcome c l a l' → G a l' → prob E (k a) l' ≤ ε₂) :
    prob E (c.bind k) l ≤ ε₁ + ε₂ := by
  rw [prob_bind]
  have h := expect_le_of_good c l (fun a l' => prob E (k a) l') (fun a l' => prob_le_one _ _ _)
    (fun _ => 0) (fun _ => le_rfl) G hε₂ (fun a l' ho hg => by rw [zero_add]; exact hk a l' ho hg)
    (le_of_eq (expect_const 0 c l)) hG
  linarith

theorem QueryBound.rest {α β : Type} {c : OracleComp ByteAns α} {k : α → OracleComp ByteAns β} :
    ∀ {n : ℕ}, (c.bind k).QueryBound n → ∀ {l l' : Log ByteAns} {a : α}, Outcome c l a l' →
      (k a).QueryBound (n - (l'.length - l.length)) ∧ l'.length ≤ l.length + n := by
  induction c with
  | pure b =>
    intro n h l l' a ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨by simpa using h, by omega⟩
  | queryBind x k' ih =>
    intro n h l l' a ho
    cases n with
    | zero => exact absurd h (queryBound_queryBind_zero (Y := ByteAns) x _)
    | succ m =>
      cases hx : l.dlookup x with
      | some y =>
        rw [outcome_queryBind_of_lookup hx] at ho
        obtain ⟨h1, h2⟩ := ih y (h y) ho
        exact ⟨h1.mono (by omega), by omega⟩
      | none =>
        rw [outcome_queryBind_of_fresh hx] at ho
        obtain ⟨y, hy⟩ := ho
        obtain ⟨h1, h2⟩ := ih y (h y) hy
        have hp := hy.prefix.length_le
        simp only [List.length_append, List.length_singleton] at h1 h2 hp
        exact ⟨h1.mono (by omega), by omega⟩

/-- **Composition with a query budget**: the continuation from each outcome inherits the rest of
a budget of `M` log entries. -/
theorem prob_bind_le_budget {α β : Type} {c : OracleComp ByteAns α}
    {k : α → OracleComp ByteAns β} {E : β → Log ByteAns → Prop} (G : α → Log ByteAns → Prop)
    {M : ℕ} {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {l : Log ByteAns}
    (hB : (c.bind k).QueryBound (M - l.length)) (hl : l.length ≤ M)
    (hG : prob (fun a l' => ¬ G a l') c l ≤ ε₁)
    (hk : ∀ a l', Outcome c l a l' → G a l' → (k a).QueryBound (M - l'.length) →
      l'.length ≤ M → prob E (k a) l' ≤ ε₂) :
    prob E (c.bind k) l ≤ ε₁ + ε₂ := by
  refine prob_bind_le_good G hε₂ hG fun a l' ho hg => ?_
  obtain ⟨h1, h2⟩ := QueryBound.rest hB ho
  have hp := ho.prefix.length_le
  exact hk a l' ho hg (h1.mono (by omega)) (by omega)

end Prob

/-! ## The draws of the prefix -/

section Draws

open ChallengerUniform DecodeZk

/-- The error of a draw from a log of `m` entries: a bad answer, or exhaustion. -/
noncomputable def epsD (m : ℕ) : ℝ :=
  (extQ : ℝ) * (((m + extQ + 1 : ℕ) : ℝ) / 2 ^ 256) +
    (3 * rejectProb ChallengerState.rejectionFuel + (N3 : ℝ) * (m + N3) / 2 ^ 256)

theorem epsD_nonneg (m : ℕ) : 0 ≤ epsD m := by
  unfold epsD
  have := rejectProb_nonneg ChallengerState.rejectionFuel
  have h1 : (0 : ℝ) ≤ (extQ : ℝ) * (((m + extQ + 1 : ℕ) : ℝ) / 2 ^ 256) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have h2 : (0 : ℝ) ≤ (N3 : ℝ) * (m + N3) / 2 ^ 256 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  linarith

theorem epsD_mono {m m' : ℕ} (h : m ≤ m') : epsD m ≤ epsD m' := by
  unfold epsD
  have h1 : ((m + extQ + 1 : ℕ) : ℝ) ≤ ((m' + extQ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h2 : (m : ℝ) ≤ m' := by exact_mod_cast h
  have h3 : (extQ : ℝ) * (((m + extQ + 1 : ℕ) : ℝ) / 2 ^ 256) ≤
      (extQ : ℝ) * (((m' + extQ + 1 : ℕ) : ℝ) / 2 ^ 256) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) (Nat.cast_nonneg _)
  have h4 : (N3 : ℝ) * (m + N3) / 2 ^ 256 ≤ (N3 : ℝ) * (m' + N3) / 2 ^ 256 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      (by norm_num)
  linarith

variable (sep : DomainSep)

/-- **A draw exhausts** with probability at most `3 · rejectProb 256 + N₃ (m + N₃) / 2^256` from a
state that hashes next with a fresh query. -/
theorem prob_ext3_exhausted_le {s : ChallengerState} {l : Log ByteAns} (hout : s.output = [])
    (hex : s.exhausted = false) (hK : l.dlookup (sep.transcriptInput s.input) = none) :
    prob (fun r _ => r.2.exhausted = true) (sampleExt3O sep s) l ≤
      3 * rejectProb ChallengerState.rejectionFuel + (N3 : ℝ) * (l.length + N3) / 2 ^ 256 := by
  let g : Option GoldilocksExt3 → ℝ := fun r => match r with
    | none => 1 | some _ => 0
  have hg0 : ∀ y, 0 ≤ g y := fun y => by rcases y with _ | e <;> norm_num [g]
  have hg1 : ∀ y, g y ≤ 1 := fun y => by rcases y with _ | e <;> norm_num [g]
  have hd := ext3DrawClose sep s l hout hex hK g hg0 hg1
  have he := expect_ext3M_le GoldilocksExt3.toModel PinnedWalk.goldilocksExt3_toModel_injective
    card_fp3Model_real (fun _ => 0) (fun _ => le_rfl) (fun r => g (r.map Prod.fst))
    (fun _ _ => rfl) le_rfl ChallengerState.rejectionFuel 0 [] (fun _ _ => rfl)
  have hp : prob (fun r _ => r.2.exhausted = true) (sampleExt3O sep s) l ≤
      expect (fun r _ => if r.2.exhausted then g none else g (some r.1)) (sampleExt3O sep s) l := by
    unfold prob
    refine expect_mono (fun r _ => ?_) _ _
    by_cases h : r.2.exhausted = true <;> simp [h, g]
  rw [avg_const] at he
  beta_reduce at hd he
  linarith

set_option maxRecDepth 4000 in
/-- **A good draw**: from a state that hashes next with a fresh query and is not exhausted, the
drawn state is anchored and not exhausted, except with probability `epsD m`. -/
theorem prob_draw_bad_le {s : ChallengerState} {l : Log ByteAns} (hout : s.output = [])
    (hex : s.exhausted = false) (hK : l.dlookup (sep.transcriptInput s.input) = none) :
    prob (fun r l' => ¬ (Anch sep r.2 l' ∧ r.2.exhausted = false)) (sampleExt3O sep s) l ≤
      epsD l.length := by
  refine (prob_le_add_of_outcome (E₁ := fun r l' => ¬ AE sep r.2 l')
    (E₂ := fun r _ => r.2.exhausted = true) fun r l' _ hn => ?_).trans
    (add_le_add (prob_not_Q_le (det_sampleExt3O (Or.inl (Or.inr ⟨hout, hK⟩)))
      (qb_sampleExt3O sep s)) (prob_ext3_exhausted_le sep hout hex hK))
  by_cases hx : r.2.exhausted = true
  · exact Or.inr hx
  · refine Or.inl fun hA => hn ⟨Or.resolve_right hA hx, by simpa using hx⟩

/-- **The lookup challenges are good**: both draws, except with probability
`epsD m + epsD (m + extQ)`. -/
theorem prob_lookup_bad_le {s : ChallengerState} {l : Log ByteAns} (hout : s.output = [])
    (hex : s.exhausted = false) (hK : l.dlookup (sep.transcriptInput s.input) = none) :
    prob (fun lc l' => ¬ (Anch sep lc.2.2 l' ∧ lc.2.2.exhausted = false))
      (lookupChallengesO sep s) l ≤ epsD l.length + epsD (l.length + extQ) := by
  unfold lookupChallengesO
  refine prob_bind_le_good (fun b l' => Anch sep b.2 l' ∧ b.2.exhausted = false ∧
    l'.length ≤ l.length + extQ) (epsD_nonneg _) ?_ fun b l' _ hg => ?_
  · refine (prob_mono_of_outcome fun b l' ho hn => ?_).trans (prob_draw_bad_le sep hout hex hK)
    exact fun h => hn ⟨h.1, h.2, ho.length_le (qb_sampleExt3O sep s)⟩
  · obtain ⟨hA, hx, hlen⟩ := hg
    rw [prob_bind_pure]
    refine (prob_mono (fun g l'' hn h => hn ⟨h.1.observe3 _, ?_⟩) _ _).trans
      ((prob_draw_bad_le sep (observe3_output _ _) (by rw [observe3_exhausted]; exact hx)
        (hA.observe3 _).fresh).trans (epsD_mono hlen))
    exact (observe3_exhausted _ _).trans h.2

end Draws

/-! ## The freshness of the phase starts -/

section Fresh

open ChallengerUniform DecodeZk

variable (pk : ProvingKey) (alg : HidingAlg)

theorem v6ZkSingleInit_exhausted (k : Wire.ZkKey) : (v6ZkSingleInit k).exhausted = false := rfl

/-- **`FreshZ`**: the `ζ` draw starts well except with probability
`epsD Mz + epsD (Mz + extQ) + epsD Mz` (the draws of `β`, `γ` and `α`), for an STARK part before
`ζ` of at most `Mz` queries. -/
theorem freshZ_holds (Mz : ℕ) (hM : ∀ salts cl, (preZO pk alg salts cl).QueryBound Mz) :
    FreshZ pk alg (goodZ Mz) (epsD Mz + epsD (Mz + extQ) + epsD Mz) := by
  intro salts cl
  have hB0 : (preZO pk alg salts cl).QueryBound (Mz - ([] : Log ByteAns).length) := hM salts cl
  unfold preZO at hB0 ⊢
  refine (prob_bind_le_budget (fun c1 l1 => Anch .v6ZkSingle
      (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1 cl)) l1) (ε₁ := 0)
      (ε₂ := epsD Mz + epsD (Mz + extQ) + epsD Mz)
      (add_nonneg (add_nonneg (epsD_nonneg _) (epsD_nonneg _)) (epsD_nonneg _)) hB0
      (Nat.zero_le _) ?_ ?_).trans (le_of_eq (zero_add _))
  · exact (prob_eq_zero_of_outcome fun c1 l1 ho hn => hn ⟨_, List.prefix_rfl,
      unc_of_onlyKeys_nil (onlyKeys_saltedCommitO _ _ _ _) ho _⟩).le
  intro c1 l1 _ hA1 hB1 hl1
  refine (prob_bind_le_budget (fun lc l2 => Anch .v6ZkSingle lc.2.2 l2 ∧
      lc.2.2.exhausted = false) (ε₁ := epsD l1.length + epsD (l1.length + extQ))
      (ε₂ := epsD Mz) (epsD_nonneg _) hB1 hl1 ?_ ?_).trans ?_
  · exact prob_lookup_bad_le _ (obs3_output_ne_nil (by simp [firstMsg]) _)
      (by rw [obs3_exhausted]; exact v6ZkSingleInit_exhausted _) hA1.fresh
  · intro lc l2 _ hg2 hB2 hl2
    obtain ⟨hA2, hx2⟩ := hg2
    refine (prob_bind_le_budget (fun c2 l3 => Anch .v6ZkSingle
        (obs3 lc.2.2 (.digest c2 :: (alg.accs lc.1 lc.2.1).toList.map .ext)) l3) (ε₁ := 0)
        (ε₂ := epsD Mz) (epsD_nonneg _) hB2 hl2 ?_ ?_).trans (le_of_eq (zero_add _))
    · exact (prob_eq_zero_of_outcome fun c2 l3 ho hn =>
        hn ((hA2.of_onlyKeys (onlyKeys_saltedCommitO _ _ _ _) ho).obs3 _)).le
    intro c2 l3 _ hA3 hB3 hl3
    refine (prob_bind_le_budget (fun alpha l4 => Anch .v6ZkSingle alpha.2 l4 ∧
        alpha.2.exhausted = false) (ε₁ := epsD l3.length) (ε₂ := 0) le_rfl hB3 hl3 ?_ ?_).trans
      (by linarith [epsD_mono hl3])
    · exact prob_draw_bad_le _ (obs3_output_ne_nil (List.cons_ne_nil _ _) _)
        (by rw [obs3_exhausted]; exact hx2) hA3.fresh
    intro alpha l4 _ hg4 hB4 hl4
    obtain ⟨hA4, hx4⟩ := hg4
    refine (prob_eq_zero_of_outcome fun x l5 ho hn => hn ?_).le
    have hlen := ho.length_le hB4
    obtain ⟨c3, l5', ho', hp⟩ := outcome_bind.mp ho
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨(observe3_exhausted _ _).trans hx4,
      ((hA4.of_onlyKeys (onlyKeys_saltedCommitO _ _ _ _) ho').observe3 _).fresh, by omega⟩
  · have h1 := epsD_mono hl1
    have h2 := epsD_mono (show l1.length + extQ ≤ Mz + extQ by omega)
    linarith

/-- **`FreshS`**: after a good start of `ζ` from a log of at most `Mz` entries, the schedule
starts well except with probability `epsD Mz`, for claims of a fixed shape. -/
theorem freshS_holds (kOpen Mz MS C1 : ℕ) (hMS : Mz + extQ ≤ MS)
    (hshape : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk alg x z) ∧
      Fri.tensorNumChallenges (mwOf pk alg x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk alg x z) = kOpen ∧
      (Fri.claimValues (clOf pk alg x z)).toList ≠ []) :
    FreshS pk alg (goodZ Mz) (goodS pk alg kOpen MS C1) (epsD Mz) := by
  intro salts cl x l _ hg
  obtain ⟨hex, hK, hl⟩ := hg
  refine le_trans (prob_mono_of_outcome fun z l' ho hn => ?_)
    ((prob_draw_bad_le _ (observe3_output _ _) hex hK).trans (epsD_mono hl))
  rintro ⟨hA, hx⟩
  obtain ⟨h2, hC, hk, hne⟩ := hshape x z
  have hlen := ho.length_le (qb_sampleExt3O _ _)
  exact hn ⟨obs3_output_ne_nil (by simpa using hne) _, (obs3_exhausted _ _).trans hx,
    (hA.obs3 _).fresh, by omega, h2, hC, hk⟩

/-- The error of `FreshP`: a bad answer in the schedule, or its exhaustion. -/
noncomputable def epsP (kOpen MS C1 : ℕ) : ℝ :=
  (((C1 + kOpen) * extQ : ℕ) : ℝ) * (((MS + (C1 + kOpen) * extQ + 1 : ℕ) : ℝ) / 2 ^ 256) +
    deltaS kOpen MS C1

theorem epsP_nonneg (kOpen MS C1 : ℕ) : 0 ≤ epsP kOpen MS C1 :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    (deltaS_nonneg kOpen MS C1)

/-- **The schedule exhausts** with probability at most `deltaS`, from a good start. -/
theorem prob_sched_exhausted_le (kOpen MS C1 : ℕ) (salts : HidingSalts) (cl : ByteZk.Claims)
    (x : PreZ) (z : Ext × ChallengerState) (l : Log ByteAns)
    (hg : goodS pk alg kOpen MS C1 salts cl x z l) :
    prob (fun sched _ => sched.2.exhausted = true)
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤
      deltaS kOpen MS C1 := by
  obtain ⟨hout, hex, hx, hlen, hc1, hC1, hc2⟩ := hg
  obtain ⟨k, hk⟩ : ∃ k, Fri.tensorNumChallenges (mwOf pk alg x z) = k + 2 :=
    ⟨Fri.tensorNumChallenges (mwOf pk alg x z) - 2, by omega⟩
  let ψ : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) → ℝ := fun _ => 0
  have hp : prob (fun sched _ => sched.2.exhausted = true)
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤
      expect (fun sched _ => if sched.2.exhausted then 1 else ψ (schedSample kOpen sched.1))
        (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l := by
    unfold prob
    refine expect_mono (fun r _ => ?_) _ _
    by_cases h : r.2.exhausted = true <;> simp [h, ψ]
  refine hp.trans ?_
  rw [expect_scheduleO_test kOpen _ hex, hk, hc2]
  have hH0 : ∀ r : Option (List GoldilocksExt3 × List GoldilocksExt3),
      0 ≤ (match r with | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2)) := fun r => by
    rcases r with _ | p
    · exact zero_le_one
    · exact le_rfl
  have hH1 : ∀ r : Option (List GoldilocksExt3 × List GoldilocksExt3),
      (match r with | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2)) ≤ (1 : ℝ) :=
    fun r => by
      rcases r with _ | p
      · exact le_rfl
      · exact zero_le_one
  have hR : (schedW ChallengerState.rejectionFuel (k + 2) kOpen).Reads ((C1 + kOpen) * N3) :=
    (schedW_reads ChallengerState.rejectionFuel (k + 2) kOpen).mono
      (by unfold N3 ChallengerState.rejectionFuel; omega)
  have hc := (run_close .v6ZkSingle _ hH0 hH1 _ _ hR).1 _ l hout hx
  have hi := ideal_schedW_le ChallengerState.rejectionFuel k kOpen ψ (fun _ => le_rfl)
    (fun _ => zero_le_one)
  have hz : avg ψ = 0 := avg_const 0
  have hm : (((C1 + kOpen) * N3 : ℕ) : ℝ) * (l.length + (((C1 + kOpen) * N3 : ℕ) : ℝ)) /
      2 ^ 256 ≤ (((C1 + kOpen) * N3 : ℕ) : ℝ) * (MS + (((C1 + kOpen) * N3 : ℕ) : ℝ)) /
        2 ^ 256 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h1 : (l.length : ℝ) ≤ MS := by exact_mod_cast hlen
    have h2 : (0 : ℝ) ≤ (((C1 + kOpen) * N3 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (add_le_add_left h1 _) h2
  have hRj := rejectProb_nonneg ChallengerState.rejectionFuel
  have hk2 : ((k : ℝ) + 2) ≤ (C1 : ℝ) := by exact_mod_cast (show k + 2 ≤ C1 by omega)
  have hRm : 3 * ((k : ℝ) + 2 + kOpen) * rejectProb ChallengerState.rejectionFuel ≤
      3 * ((C1 + kOpen : ℕ) : ℝ) * rejectProb ChallengerState.rejectionFuel := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hk2]) hRj
  refine hc.trans ((add_le_add hi hm).trans ?_)
  rw [hz]
  unfold deltaS
  linarith

/-- **`FreshP`**: after a good start of the schedule from a log of at most `MS` entries, the
folding phase starts well except with probability `epsP kOpen MS C1`, when the round-`0`
commitment makes at most `Qc` queries and the schedule has a round. -/
theorem freshP_holds (fuel kOpen MS MP C1 Qc : ℕ) (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk alg x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes [alg.friRound (mkSR alg x z).ch t #[] 0]
        (salts.fri 0)).QueryBound Qc) :
    FreshP pk alg (goodS pk alg kOpen MS C1) (goodP pk fuel alg MP) (epsP kOpen MS C1) := by
  intro salts cl x z l hg
  have hg' := hg
  obtain ⟨hout, hex, hK, hl, h2, hC, hk⟩ := hg
  have hQ : (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z)
      (moOf pk alg x z)).QueryBound ((C1 + kOpen) * extQ) :=
    (qb_scheduleO _ _ _ _).mono (Nat.mul_le_mul_right _ (by omega))
  have hdet := det_scheduleO (sep := .v6ZkSingle) (s := sStart pk alg x z)
    (mw := mwOf pk alg x z) (l := l) (moOf pk alg x z) (by omega) (Or.inl (Or.inr ⟨hout, hK⟩))
  have hprob := prob_not_Q_le hdet hQ
  have hbound : prob (fun sched l' => ¬ AE .v6ZkSingle sched.2 l')
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤
      (((C1 + kOpen) * extQ : ℕ) : ℝ) * (((MS + (C1 + kOpen) * extQ + 1 : ℕ) : ℝ) / 2 ^ 256) := by
    refine hprob.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num))
      (Nat.cast_nonneg _))
    exact_mod_cast (by omega : l.length + (C1 + kOpen) * extQ + 1 ≤ MS + (C1 + kOpen) * extQ + 1)
  have hexh := prob_sched_exhausted_le pk alg kOpen MS C1 salts cl x z l hg'
  have hfin : prob (fun sched l' => ¬ AE .v6ZkSingle sched.2 l')
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l +
    prob (fun sched _ => sched.2.exhausted = true)
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤
    epsP kOpen MS C1 := add_le_add hbound hexh
  have hcov : prob (fun sched l' => ¬ goodP pk fuel alg MP salts cl x z sched l')
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤
    prob (fun sched l' => ¬ AE .v6ZkSingle sched.2 l')
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l +
    prob (fun sched _ => sched.2.exhausted = true)
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l := by
    have hstep : ∀ {α : Type} {c : OracleComp ByteAns α} {E E₁ E₂ : α → Log ByteAns → Prop},
        (∀ r l', Outcome c l r l' → E r l' → E₁ r l' ∨ E₂ r l') →
        prob E c l ≤ prob E₁ c l + prob E₂ c l := fun h => prob_le_add_of_outcome h
    refine hstep fun sched l' ho hn => ?_
    by_cases hx : sched.2.exhausted = true
    · exact Or.inr hx
    · refine Or.inl fun hAE => hn ?_
      have hA := Or.resolve_right hAE hx
      have hlen := ho.length_le hQ
      refine ⟨by simpa using hx, hround x z, fun c l'' hc => ?_⟩
      have hA' := hA.of_onlyKeys (onlyKeys_saltedCommitO _ _ _ _) hc
      have hlen' := hc.length_le (hQc salts x z sched.1)
      exact ⟨by omega, fun _ => (hA'.observe3 _).fresh,
        fun _ _ _ => ((hA'.observe3 _).observe3 _).fresh⟩
  exact hcov.trans hfin

/-! ## The law of the prefix and of the stream, with the freshness proved -/

/-- **The law of the challenge prefix** from the proved freshness, for the hypotheses on the
shapes and query counts of the honest run. -/
theorem prefixAlgLaw_fresh (fuel kOpen Mz MS MP C1 Qc : ℕ) (hfuel : fuel < Goldilocks.order)
    {nF H L : ℕ} {Cf : Type} (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (hM : ∀ salts cl, (preZO pk alg salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshape : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk alg x z) ∧
      Fri.tensorNumChallenges (mwOf pk alg x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk alg x z) = kOpen ∧
      (Fri.claimValues (clOf pk alg x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk alg x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes [alg.friRound (mkSR alg x z).ch t #[] 0]
        (salts.fri 0)).QueryBound Qc) :
    PrefixAlgLaw pk fuel alg toC toAlg nF H L
      (deltaZ Mz + (deltaS kOpen MS C1 + deltaP fuel MP + epsP kOpen MS C1) + epsD Mz +
        (epsD Mz + epsD (Mz + extQ) + epsD Mz)) :=
  prefixAlgLaw_of_phases pk fuel alg kOpen toC toAlg htoAlg _ _ _ (deltaZ_nonneg Mz)
    (deltaS_nonneg kOpen MS C1) (deltaP_nonneg fuel MP) (epsD_nonneg Mz)
    (epsP_nonneg kOpen MS C1) (lawZ Mz) (lawS pk alg kOpen MS C1) (lawP pk fuel alg MP hfuel)
    (freshZ_holds pk alg Mz hM) (freshS_holds pk alg kOpen Mz MS C1 hMS hshape)
    (freshP_holds pk alg fuel kOpen MS MP C1 Qc hMP hround hQc)

/-- **The law of the memoized prover's stream challenges**, for a prover with at most `N ≤ B`
queries. -/
theorem streamAlgLaw_memo (fuel kOpen Mz MS MP C1 Qc : ℕ) (hfuel : fuel < Goldilocks.order)
    {nF H L N B : ℕ} {Cf : Type} (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk alg (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (hM : ∀ salts cl, (preZO pk alg salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshape : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk alg x z) ∧
      Fri.tensorNumChallenges (mwOf pk alg x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk alg x z) = kOpen ∧
      (Fri.claimValues (clOf pk alg x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk alg x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes [alg.friRound (mkSR alg x z).ch t #[] 0]
        (salts.fri 0)).QueryBound Qc)
    (cl : ByteZk.Claims) (f : DecodeZk.AlgSample kOpen → ℝ) (hf0 : ∀ a, 0 ≤ f a)
    (hf1 : ∀ a, f a ≤ 1) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        f (toAlg (toC (streamChalMO pk fuel alg cl σω.1 σω.2)))) ≤
      avg f + (deltaZ Mz + (deltaS kOpen MS C1 + deltaP fuel MP + epsP kOpen MS C1) + epsD Mz +
        (epsD Mz + epsD (Mz + extQ) + epsD Mz)) := by
  simp only [streamChalMO_eq]
  exact streamAlgLaw_of_prefixLaw pk fuel alg toC toAlg hQ hNB
    (prefixAlgLaw_fresh pk alg fuel kOpen Mz MS MP C1 Qc hfuel toC toAlg htoAlg hM hMS hMP hshape
      hround hQc) cl f hf0 hf1

end Fresh

end Cryptix.CertiFRI.Zk.WholeProof
