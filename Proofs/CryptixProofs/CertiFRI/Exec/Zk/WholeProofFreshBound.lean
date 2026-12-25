import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFresh
import CryptixProofs.CertiFRI.Exec.Zk.HidingProverKeyed
import CryptixProofs.CertiFRI.Theory.Oracle.SaltedMmcsZk

/-!
# Counted freshness of the memoized prover, by phases

`nfP c l` is the lazily sampled probability that the run of `c` from `l` repeats a query: its log
does not grow by its number of queries (`LazyCountFresh c l ε ↔ nfP c l ≤ ε`).

## Composition

* `withCount_bind`: the count of `c.bind g` is the count of `c` plus that of `g`.
* `nfP_bind_le`: **a run repeats a query only if its first part does, or its second part does from
  the log the first part leaves**: `nfP (c.bind g) l ≤ nfP c l + 𝔼[nfP (g a) l₁]`, the expectation
  over the counted outcomes `((a, n), l₁)` of `c`.
* `nfP_pure`, `nfP_bind_pure_le`, `nfP_eq_zero_of_queryBound_zero`.

## The memoized prover

`nfP_hidingSingleProveMOWith_le`: the run of the memoized prover on a generated key from `l₀`
repeats a query with probability at most the probability for its STARK part, plus the expected
probability for its FRI part after it, plus bounds `ε₃`, `ε₄` for its input and round openings
after them. `avg_nfP_hidingSingleProveMOWith_le`: averaged over uniform salts, at most
`ε₁ + ε₂ + ε₃ + ε₄` from the per-phase statements `StarkPhaseFresh … ε₁`,
`FriPhaseFresh … ε₂`, `InputsPhaseFresh … ε₃`, `RoundsPhaseFresh … ε₄`.

The openings read every node digest from the tables of their trees and make no query when the
tables hold every sibling position (`queryBound_zero_nodeMO`, `queryBound_zero_mapO`), so
`ε₃ = ε₄ = 0` there (`nfP_eq_zero_of_queryBound_zero`).

## Salted leaves

`leafInput_saltedMats_ne`: two leaves of a salted tree with different salts have different leaf
inputs, the salt being the last sixteen bytes of the input (`saltedEntriesBytes_snoc`).
`fixedLeafInputs_ne`: under `FixedSaltsDistinct`, distinct leaf positions of the fixed tree have
distinct leaf inputs.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed
open Cryptix.CertiFRI.P3.ZkFreshChecks (saltPositions fixedSalts)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Composition of counted freshness -/

section Compose

/-- The count of `c.bind g` is the count of `c` plus that of `g`. -/
theorem withCount_bind {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β) :
    withCount (c.bind g) = (withCount c).bind fun p =>
      (withCount (g p.1)).bind fun q => .pure (q.1, p.2 + q.2) := by
  induction c with
  | pure a =>
    show withCount (g a) = (withCount (g a)).bind fun q => .pure (q.1, 0 + q.2)
    simp only [Nat.zero_add]
    exact (OracleComp.bind_pure _).symm
  | queryBind x k ih =>
    show OracleComp.queryBind x (fun y => (withCount ((k y).bind g)).bind
        fun p => .pure (p.1, p.2 + 1)) =
      OracleComp.queryBind x (fun y => ((withCount (k y)).bind fun p => .pure (p.1, p.2 + 1)).bind
        fun p => (withCount (g p.1)).bind fun q => .pure (q.1, p.2 + q.2))
    congr 1
    funext y
    rw [ih y]
    simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
    congr 1
    funext p
    congr 1
    funext q
    rw [Nat.add_right_comm]

/-- The lazily sampled probability that the run of `c` from `l` repeats a query. -/
noncomputable def nfP {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) : ℝ :=
  prob (fun r l' => l'.length ≠ l.length + r.2) (withCount c) l

theorem lazyCountFresh_iff {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) (ε : ℝ) :
    LazyCountFresh c l ε ↔ nfP c l ≤ ε :=
  Iff.rfl

theorem nfP_nonneg {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) : 0 ≤ nfP c l :=
  prob_nonneg _ _ _

theorem nfP_pure {α : Type} (a : α) (l : Log ByteAns) : nfP (OracleComp.pure a) l = 0 :=
  prob_eq_zero_of_outcome fun _ l' h hE => by
    obtain ⟨rfl, rfl⟩ := h
    exact hE rfl

/-- **Counted freshness along `bind`.** -/
theorem nfP_bind_le {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β)
    (l : Log ByteAns) :
    nfP (c.bind g) l ≤ nfP c l + expect (fun p l₁ => nfP (g p.1) l₁) (withCount c) l := by
  unfold nfP
  rw [withCount_bind, prob_bind]
  have hc : prob (fun r l' => l'.length ≠ l.length + r.2) (withCount c) l =
      expect (fun p l₁ => prob (fun r l' => l'.length ≠ l.length + r.2) (OracleComp.pure p) l₁)
        (withCount c) l := by
    rw [← prob_bind, OracleComp.bind_pure]
  rw [hc, ← expect_add]
  refine expect_mono_of_outcome fun p l₁ _ => ?_
  rw [prob_bind_pure]
  by_cases hf : l₁.length = l.length + p.2
  · have h0 : prob (fun r l' => l'.length ≠ l.length + r.2) (OracleComp.pure p) l₁ = 0 :=
      prob_eq_zero_of_outcome fun _ l' h hE => by
        obtain ⟨rfl, rfl⟩ := h
        exact hE hf
    rw [h0, zero_add]
    exact prob_mono (fun q l₂ h => by omega) _ _
  · have h1 : prob (fun r l' => l'.length ≠ l.length + r.2) (OracleComp.pure p) l₁ = 1 :=
      prob_eq_one_of_outcome fun _ l' h => by
        obtain ⟨rfl, rfl⟩ := h
        exact hf
    rw [h1]
    have := prob_le_one (fun q l₂ => l₂.length ≠ l.length + (p.2 + q.2))
      (withCount (g p.1)) l₁
    have := prob_nonneg (fun r l' => l'.length ≠ l₁.length + r.2) (withCount (g p.1)) l₁
    linarith

theorem nfP_bind_pure_le {α β : Type} (c : OracleComp ByteAns α) (f : α → β)
    (l : Log ByteAns) : nfP (c.bind fun a => OracleComp.pure (f a)) l ≤ nfP c l := by
  refine (nfP_bind_le c _ l).trans (le_of_eq ?_)
  simp only [nfP_pure, expect_const, add_zero]

theorem nfP_eq_zero_of_queryBound_zero {α : Type} {c : OracleComp ByteAns α}
    (hc : c.QueryBound 0) (l : Log ByteAns) : nfP c l = 0 := by
  cases c with
  | pure a => exact nfP_pure a l
  | queryBind x k => exact absurd hc (queryBound_queryBind_zero x k)

/-- A node found in the table is read without a query. -/
theorem queryBound_zero_nodeMO (sep : DomainSep) {R : Type} (enc : Array R → ByteArray)
    (ms : List (Matrix R)) (t : NodeTable) (h j : ℕ) (hf : (findNode t (h, j)).isSome = true) :
    (nodeMO sep enc ms t h j).QueryBound 0 := by
  unfold nodeMO
  split
  · exact queryBound_pure _ _
  · rename_i hn
    rw [hn] at hf
    cases hf

theorem queryBound_zero_mapO {α β : Type} (f : α → OracleComp ByteAns β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).QueryBound 0) → (mapO f l).QueryBound 0
  | [], _ => queryBound_pure _ _
  | a :: as, hf => by
    simp only [mapO]
    exact ((hf a List.mem_cons_self).bind fun _ =>
      (queryBound_zero_mapO f as fun x hx => hf x (List.mem_cons_of_mem _ hx)).bind
        fun _ => queryBound_pure _ 0)

end Compose

/-! ## The memoized prover by phases -/

section Prover

/-- The FRI part after the STARK part `st`. -/
def phaseFri (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (fuel : ℕ)
    (st : StarkRun × NodeTable × NodeTable × NodeTable) :
    OracleComp ByteAns (FriRun ×
      List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) :=
  friOutMO pk.pub.sys.fri alg salts st.1.ch fuel (claimsOfRun pk.pub st.1 (alg.opened st.1.ch))
    st.1.state

/-- The input openings after the STARK part `st` and the FRI part `fo`. -/
def phaseInputs (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (fx : NodeTable)
    (st : StarkRun × NodeTable × NodeTable × NodeTable)
    (fo : FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) :
    OracleComp ByteAns (List (BatchOpening Goldilocks Wire.HidingPaths)) :=
  mapO (fun e => inputOpeningMO pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub st.1 (alg.opened st.1.ch))) fo.1.indices e.1 e.2)
    (inputPairs pk alg salts st.1.ch st.2.1 st.2.2.1 st.2.2.2 fx)

/-- The round openings after the STARK part `st` and the FRI part `fo`. -/
def phaseRounds (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (st : StarkRun × NodeTable × NodeTable × NodeTable)
    (fo : FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) :
    OracleComp ByteAns (List (CommitPhaseStep Ext Wire.HidingPaths)) :=
  mapO (fun i => roundOpeningMO pk.pub.sys.fri.numQueries
      (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub st.1 (alg.opened st.1.ch))))
      salts fo.1.indices
      (alg.friRound st.1.ch fo.1.sched (nthD fo.2 i (fo.1.rounds, [])).1.betas i) i
      (nthD fo.2 i (fo.1.rounds, [])).2)
    (List.range (scheduleOfShape pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub st.1 (alg.opened st.1.ch)))).length)

/-- **The memoized prover repeats a query only in one of its phases.** -/
theorem nfP_hidingSingleProveMOWith_le (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (l₀ : Log ByteAns) {ε₃ ε₄ : ℝ}
    (h3 : ∀ p l₁, Outcome (withCount (starkRunMO pk alg salts claims)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (phaseFri pk alg salts fuel p.1)) l₁ q l₂ →
        ∀ l₃, nfP (phaseInputs pk alg salts fx p.1 q.1) l₃ ≤ ε₃)
    (h4 : ∀ p l₁, Outcome (withCount (starkRunMO pk alg salts claims)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (phaseFri pk alg salts fuel p.1)) l₁ q l₂ →
        ∀ l₃, nfP (phaseRounds pk alg salts p.1 q.1) l₃ ≤ ε₄) :
    nfP (hidingSingleProveMOWith pk alg salts claims fuel fx) l₀ ≤
      nfP (starkRunMO pk alg salts claims) l₀ +
        expect (fun p l₁ => nfP (phaseFri pk alg salts fuel p.1) l₁)
          (withCount (starkRunMO pk alg salts claims)) l₀ + (ε₃ + ε₄) := by
  refine (nfP_bind_pure_le _ _ l₀).trans ?_
  refine (nfP_bind_le (starkRunMO pk alg salts claims) _ l₀).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← expect_const (ε₃ + ε₄) (withCount (starkRunMO pk alg salts claims)) l₀, ← expect_add]
  refine expect_mono_of_outcome fun p l₁ hp => ?_
  refine (nfP_bind_le (phaseFri pk alg salts fuel p.1) _ l₁).trans (add_le_add le_rfl ?_)
  refine expect_le_of_outcome fun q l₂ hq => ?_
  refine (nfP_bind_le (phaseInputs pk alg salts fx p.1 q.1) _ l₂).trans
    (add_le_add (h3 p l₁ hp q l₂ hq l₂) ?_)
  refine expect_le_of_outcome fun r l₃ _ => ?_
  exact (nfP_bind_pure_le (phaseRounds pk alg salts p.1 q.1) _ l₃).trans (h4 p l₁ hp q l₂ hq l₃)

variable {nF H L : ℕ}

/-- **The STARK part is fresh**: averaged over uniform salts, its run from `l₀` repeats a query
with probability at most `ε`. Expected: the three salted commitments (`avg_prob_notFresh_mmcs`,
each salted leaf input carrying a uniform salt no earlier query read) and the transcript samples
(each transcript input starting with an answer digest fresh when it was sampled). -/
def StarkPhaseFresh (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (l₀ : Log ByteAns)
    (ε : ℝ) : Prop :=
  avg (fun σ : SaltRnd nF H L => nfP (starkRunMO pk alg (saltsOf σ) claims) l₀) ≤ ε

/-- **The FRI part is fresh after the STARK part**: averaged over uniform salts and over the
lazily sampled STARK part, the FRI part repeats a query with probability at most `ε`. Expected:
the folding-round commitments, whose salt tapes the STARK part does not read
(`avg_expect_mix_le`), and the transcript samples and proof-of-work candidates, each starting with
a fresh answer digest. -/
def FriPhaseFresh (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)
    (l₀ : Log ByteAns) (ε : ℝ) : Prop :=
  avg (fun σ : SaltRnd nF H L =>
    expect (fun p l₁ => nfP (phaseFri pk alg (saltsOf σ) fuel p.1) l₁)
      (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀) ≤ ε

/-- **The input openings are fresh** after the STARK and FRI parts, for every salt table: at
most `ε` (`0` when the tables hold every sibling position, `nfP_eq_zero_of_queryBound_zero`). -/
def InputsPhaseFresh (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)
    (fx : NodeTable) (l₀ : Log ByteAns) (ε : ℝ) : Prop :=
  ∀ σ : SaltRnd nF H L, ∀ p l₁, Outcome (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀ p l₁ →
    ∀ q l₂, Outcome (withCount (phaseFri pk alg (saltsOf σ) fuel p.1)) l₁ q l₂ →
      ∀ l₃, nfP (phaseInputs pk alg (saltsOf σ) fx p.1 q.1) l₃ ≤ ε

/-- **The round openings are fresh** after the STARK and FRI parts, for every salt table. -/
def RoundsPhaseFresh (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)
    (l₀ : Log ByteAns) (ε : ℝ) : Prop :=
  ∀ σ : SaltRnd nF H L, ∀ p l₁, Outcome (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀ p l₁ →
    ∀ q l₂, Outcome (withCount (phaseFri pk alg (saltsOf σ) fuel p.1)) l₁ q l₂ →
      ∀ l₃, nfP (phaseRounds pk alg (saltsOf σ) p.1 q.1) l₃ ≤ ε

/-- **Counted freshness of the memoized prover from its phases**, averaged over uniform salts. -/
theorem avg_nfP_hidingSingleProveMOWith_le (pk : ProvingKey) (alg : HidingAlg)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (l₀ : Log ByteAns) {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (h1 : StarkPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims l₀ ε₁)
    (h2 : FriPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel l₀ ε₂)
    (h3 : InputsPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel fx l₀ ε₃)
    (h4 : RoundsPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel l₀ ε₄) :
    avg (fun σ : SaltRnd nF H L =>
      nfP (hidingSingleProveMOWith pk alg (saltsOf σ) claims fuel fx) l₀) ≤
        ε₁ + ε₂ + (ε₃ + ε₄) := by
  refine (avg_mono fun σ => nfP_hidingSingleProveMOWith_le pk alg (saltsOf σ) claims fuel fx l₀
    (h3 σ) (h4 σ)).trans ?_
  rw [avg_add, avg_add, avg_const]
  exact add_le_add (add_le_add h1 h2) le_rfl

end Prover

/-! ## Salted leaf inputs -/

section Leaves

/-- The bytes of a salted row ending with a salt end with the bytes of the salt. -/
theorem saltedEntriesBytes_snoc (xs : List (Goldilocks ⊕ Wire.Salt)) (s : Wire.Salt) :
    saltedEntriesBytes (xs ++ [Sum.inr s]).toArray =
      saltedEntriesBytes xs.toArray ++ s.toBytes := by
  unfold saltedEntriesBytes
  simp only [← Array.foldl_toList, List.foldl_append]
  rfl

/-- **Leaves with different salts have different leaf inputs**: the salt is the last sixteen
bytes of the input. -/
theorem leafInput_saltedMats_ne (sep : DomainSep) (ms : List (Matrix Goldilocks))
    (salt : SaltTape) {h j h' j' : ℕ}
    (hh : (ms.any fun M => M.logHeight = h) = true)
    (hle : h ≤ Merkle.maxLogHeight (dimsOf ms).toList)
    (hh' : (ms.any fun M => M.logHeight = h') = true)
    (hle' : h' ≤ Merkle.maxLogHeight (dimsOf ms).toList) (hs : salt h j ≠ salt h' j') :
    sep.leafInput (saltedEntriesBytes (Merkle.Tree.groupAt (saltedMats ms salt) h j).toArray) ≠
      sep.leafInput
        (saltedEntriesBytes (Merkle.Tree.groupAt (saltedMats ms salt) h' j').toArray) := by
  intro heq
  have e1 : Merkle.Tree.groupAt (saltedMats ms salt) h j =
      (Merkle.Tree.groupAt ms h j).map Sum.inl ++ [Sum.inr (salt h j)] :=
    groupAt_saltedMs ms salt hh hle j
  have e2 : Merkle.Tree.groupAt (saltedMats ms salt) h' j' =
      (Merkle.Tree.groupAt ms h' j').map Sum.inl ++ [Sum.inr (salt h' j')] :=
    groupAt_saltedMs ms salt hh' hle' j'
  rw [e1, e2, saltedEntriesBytes_snoc, saltedEntriesBytes_snoc] at heq
  have hp : (saltedEntriesBytes ((Merkle.Tree.groupAt ms h j).map Sum.inl).toArray ++
        (salt h j).toBytes).data.toList =
      (saltedEntriesBytes ((Merkle.Tree.groupAt ms h' j').map Sum.inl).toArray ++
        (salt h' j').toBytes).data.toList :=
    congrArg (fun k : DomainSep.KeyedInput => k.payload.data.toList) heq
  simp only [ByteArray.data_append, Array.toList_append] at hp
  have hsuf := (List.append_inj' hp (by
    rw [DomainSep.salt_toBytes_length, DomainSep.salt_toBytes_length])).2
  exact hs (DomainSep.salt_toBytes_injective (ByteArray.ext (Array.toList_inj.mp hsuf)))

/-- **Distinct fixed leaves have distinct leaf inputs** when the public salts are pairwise
distinct over the leaves of the height groups `hs`. -/
theorem fixedLeafInputs_ne {hs : List ℕ} (hd : FixedSaltsDistinct hs) (sep : DomainSep)
    (ms : List (Matrix Goldilocks)) {h j h' j' : ℕ} (hmem : h ∈ hs) (hj : j < 2 ^ h)
    (hmem' : h' ∈ hs) (hj' : j' < 2 ^ h') (hne : (h, j) ≠ (h', j'))
    (hh : (ms.any fun M => M.logHeight = h) = true)
    (hle : h ≤ Merkle.maxLogHeight (dimsOf ms).toList)
    (hh' : (ms.any fun M => M.logHeight = h') = true)
    (hle' : h' ≤ Merkle.maxLogHeight (dimsOf ms).toList) :
    sep.leafInput (saltedEntriesBytes
        (Merkle.Tree.groupAt (saltedMats ms KeygenZk.preprocessedSalt) h j).toArray) ≠
      sep.leafInput (saltedEntriesBytes
        (Merkle.Tree.groupAt (saltedMats ms KeygenZk.preprocessedSalt) h' j').toArray) := by
  refine leafInput_saltedMats_ne sep ms _ hh hle hh' hle' fun hsalt => hne ?_
  have m1 : (h, j) ∈ saltPositions hs :=
    List.mem_flatMap.mpr ⟨h, hmem, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  have m2 : (h', j') ∈ saltPositions hs :=
    List.mem_flatMap.mpr ⟨h', hmem', List.mem_map.mpr ⟨j', List.mem_range.mpr hj', rfl⟩⟩
  exact List.inj_on_of_nodup_map hd m1 m2 hsalt

end Leaves

end Cryptix.CertiFRI.Zk.WholeProof
