import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonLogup
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSq
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The one-shard tensor verifier for a key generated from fixed traces: family and experiment

The single-shard Johnson state function of the tensor batch verifier (`sdoomedTensorJ1L`,
`Exec/Stark/StateTensorJohnsonLogup.lean`) is defined for one system. For a key generated from
fixed traces `T` the system is `sys.withFixedCommit d`, `d` the root of the tree of the
low-degree extensions of `T` under the oracle. This file bounds the bad-log probability of all
these systems at once, charging the round error to the squeeze queries, and defines the
experiment of the verifier with the computation of the root.

## Main results

* `sdoomedTensorJ1Fam`, `keyedFamily_sdoomedTensorJ1L`: the state functions of the systems
  `sys.withFixedCommit d` form a family keyed by the digest that the first message carries
  (`fixedKeyOf`): a first message decoded under `sys.withFixedCommit d` carries `d`.
* `prob_not_goodLogTensorJ1Fam_le_sq`: for a computation with at most `N` queries, at most `Ns`
  of them squeeze queries, a log that is bad for the conjunction of the family has probability
  at most `Ns * εmax + 3 * N ^ 2 / (2 |D|)`.
* `tensorFixedAccepts`, `batchExperimentTensorFixed`: the verifier and the experiment for an
  attempt `(d, a)`: the root check of `d` and the tensor batch verifier for
  `sys.withFixedCommit d`.
* `queryBound_batchExperimentTensorFixed`, `queryBoundOn_batchExperimentTensorFixed`: the queries
  of the experiment; the root computation makes no squeeze query.
* `exists_witness_of_accepts`: in a log that is good for the member of the digest of an accepted
  attempt within the bounds with one shard, the shard has one tuple of the pullback Johnson ball
  that satisfies every constraint and is balanced in the field (`SingleShardSoundJ`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The keyed family -/

section Family

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds) (N : ℕ)

/-- **The single-shard Johnson state functions of the systems `sys.withFixedCommit d`.** -/
def sdoomedTensorJ1Fam (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorJ1L M (sys.withFixedCommit d) (batchVariant (sys.withFixedCommit d) B N) θ B
    msgs chals

/-- `sdoomedTensorJ1Fam` with the shape check `shapeOkWith qlog`. -/
def sdoomedTensorJ1FamWith (qlog : Stark.Circuit F → ℕ) (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorJ1LWith (qlog := qlog) M (sys.withFixedCommit d) (batchVariant (sys.withFixedCommit d) B N) θ B
    msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- `keyedFamily_sdoomedTensorJ1L`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem keyedFamily_sdoomedTensorJ1LWith {qlog : Stark.Circuit F → ℕ} :
    KeyedFamily (sdoomedTensorJ1FamWith (qlog := qlog) (fslots := fslots) (slots := slots) (width := width)
      M sys θ B N) (fixedKeyOf (EF := EF) sys) where
  nil := fixedKeyOf_nil sys
  vacuous _ _ _ hk := fun _ hdec _ => absurd (fixedKeyOf_of_dec0 sys B N hdec) hk

omit [DecidableEq F] [DecidableEq EF] in
/-- **The single-shard state functions of a family of fixed-trace commitments are keyed by
`fixedKeyOf`.** Each member constrains only transcripts whose first message decodes under its
system, and such a message carries its digest. -/
theorem keyedFamily_sdoomedTensorJ1L :
    KeyedFamily (sdoomedTensorJ1Fam (fslots := fslots) (slots := slots) (width := width)
      M sys θ B N) (fixedKeyOf (EF := EF) sys) :=
  keyedFamily_sdoomedTensorJ1LWith (qlog := Stark.quotientLog) (M := M) (sys := sys) (θ := θ) (B := B) (N := N)

/-- `prob_not_goodLogTensorJ1Fam_le_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem prob_not_goodLogTensorJ1Fam_le_sqWith {qlog : Stark.Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D] (s₀ : D) (r : ℕ)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedTensorJ1FamWith (qlog := qlog) M sys θ B N)) s₀ r l) c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll ((keyedFamily_sdoomedTensorJ1LWith (qlog := qlog)) M sys θ B N) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorJ1LWith (qlog := qlog) (sys := sys.withFixedCommit d) hheightOk htwo hεpcs hθ0 hθ1
          hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m hd).mono_right
          (hε msgs.length))
    hc hcs

/-- **Bad logs of the family, charging the squeeze queries.** With the hypotheses of
`prob_not_goodLogTensorSpongeJ1_le` for every system `sys.withFixedCommit d`, a computation with
at most `Nq` queries, at most `Ns` of them squeeze queries, fails `GoodLogSponge` for the
conjunction of the family with probability at most `Ns * εmax + 3 * Nq ^ 2 / (2 |D|)`. -/
theorem prob_not_goodLogTensorJ1Fam_le_sq [Fintype K] [Fintype D] [Nonempty D] (s₀ : D) (r : ℕ)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedTensorJ1Fam M sys θ B N)) s₀ r l) c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogTensorJ1Fam_le_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (r := r) (hheightOk := hheightOk) (htwo := htwo) (hεpcs := hεpcs) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hc := hc) (hcs := hcs) (M := M) (sys := sys) (θ := θ) (B := B) (N := N)

end Family

/-! ## The verifier and the experiment -/

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The tensor batch verifier for a key generated from the fixed traces `T`**, against an
incremental sponge oracle `f`: an attempt `(d, a)` is accepted when `d` is the root of the tree
of the low-degree extensions of `T` under the hasher of the verifier, and the tensor batch
verifier for `sys.withFixedCommit d` accepts the batch `a`. -/
noncomputable def tensorFixedAccepts (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : D × BAttemptPruned F EF D) : Bool :=
  (Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T)
      == a.1) &&
    batchTensorPrunedSpongeAccepts s₀ M (sys.withFixedCommit a.1) f a.2

/-- `tensorFixedAccepts` with the shape check `shapeOkWith qlog`. -/
noncomputable def tensorFixedAcceptsWith (qlog : Stark.Circuit F → ℕ) (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : D × BAttemptPruned F EF D) : Bool :=
  (Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T)
      == a.1) &&
    batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ M (sys.withFixedCommit a.1) f a.2

/-- **The experiment of the tensor batch verifier for a key generated from `T`**: the adversary,
whose attempt names a digest `d` and a batch; the computation of the root of the tree of the
fixed traces by oracle queries; the verification of the shards of the batch within the bounds,
for `sys.withFixedCommit d`. -/
noncomputable def batchExperimentTensorFixed (B : Bounds) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → D × BAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (merkleRootComp spongeIface (fixedMats M sys T)).bind fun _ =>
      (shardsCompTensorPrunedSponge s₀ M (sys.withFixedCommit (attempt a).1) B
        (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.preamble)
        ((attempt a).2.proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

end Defs

/-! ## Query bounds of the experiment -/

section Queries

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsTensorFixed {A : Type}
    (attempt : A → D × BAttemptPruned F EF D) (a : A) :
    (shardsCompTensorPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M (sys.withFixedCommit (attempt a).1) B
      (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.preamble)
      ((attempt a).2.proofs.toList.take B.shards) 0).QueryBound
        (B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  (queryBound_shardsCompTensorPrunedSponge_sq s₀ M (sys.withFixedCommit (attempt a).1) B _ _
    0).mono (Nat.mul_le_mul_right _ (List.length_take_le _ _))

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of the experiment**: those of the adversary, those of the root computation and
at most `B.shards * shardQueriesPrunedSponge` for the verifier. -/
theorem queryBound_batchExperimentTensorFixed {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → D × BAttemptPruned F EF D) :
    (batchExperimentTensorFixed s₀ M sys T B adv attempt).QueryBound
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
        fixedRootQueries M sys T) := by
  refine (hadv.bind fun a => (queryBound_merkleRootComp spongeIface (fixedMats M sys T)).bind
    fun _ => (queryBound_shardsTensorFixed s₀ M sys B attempt a).bind fun _ =>
      queryBound_pure _ 0).mono ?_
  unfold fixedRootQueries
  omega

omit [DecidableEq F] [DecidableEq EF] in
/-- **The squeeze queries of the experiment**: those of the adversary, and at most
`B.shards * shardQueriesPrunedSponge` for the verifier; the root computation makes none. -/
theorem queryBoundOn_batchExperimentTensorFixed {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn IsSqueezeQ Qs) (attempt : A → D × BAttemptPruned F EF D) :
    (batchExperimentTensorFixed s₀ M sys T B adv attempt).QueryBoundOn IsSqueezeQ
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  have hroot : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D)
      (Chal := UTensorChal K fslots slots width)) (fixedMats M sys T)).QueryBoundOn
        IsSqueezeQ 0 :=
    queryBoundOn_nodeFromComp _ (fun _ h => h) (fun _ _ h => h) _ _ 0 0
  exact (hadv.bind fun a => hroot.bind fun _ =>
    (queryBound_shardsTensorFixed s₀ M sys B attempt a).queryBoundOn.bind fun _ =>
      queryBoundOn_pure _ 0).mono (by omega)

end Queries

/-! ## What acceptance gives -/

section Accepts

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- An array of size one with first element `x` is `#[x]`. -/
theorem array_eq_singleton_of_size_one' {α : Type} {arr : Array α} {x : α}
    (hsz : arr.size = 1) (h0 : arr[0]? = some x) : arr = #[x] := by
  cases arr with
  | mk l =>
    cases l with
    | nil => cases hsz
    | cons a t =>
      cases t with
      | nil =>
        have hax : a = x := Option.some.inj h0
        subst hax; rfl
      | cons _ _ => cases hsz

variable {M : StarkModel F EF K} {sys : System F D}

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- `heights_of_shapeOk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_shapeOkWith {qlog : Stark.Circuit F → ℕ} {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (hshape : Stark.shapeOkWith qlog sys proof = true)
    {hdr : ShardHeader F D} (hactive : hdr.active = proof.active)
    (hlogs : hdr.logDegrees = proof.logDegrees) :
    ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  rintro ⟨ci, pos⟩ hq
  rw [hactive] at hq
  rw [hlogs]
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  exact (hshape.2 _ hq).1.1.1.1.2

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- A proof that passes the shape check gives every active circuit with a fixed trace the height
of its fixed trace. -/
theorem heights_of_shapeOk {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (hshape : Stark.shapeOk sys proof = true)
    {hdr : ShardHeader F D} (hactive : hdr.active = proof.active)
    (hlogs : hdr.logDegrees = proof.logDegrees) :
    ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight :=
  heights_of_shapeOkWith (qlog := Stark.quotientLog) (hshape := hshape) (hactive := hactive) (hlogs := hlogs)

end Accepts

/-! ## The witness of a good log -/

section Witness

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- `exists_witness_of_accepts`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem exists_witness_of_acceptsWith {qlog : Stark.Circuit F → ℕ} (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {d : D}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1FamWith (qlog := qlog) M sys θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M (sys.withFixedCommit d) B
      (batchFirstMessage (sys.withFixedCommit d) a.preamble) (a.proofs.toList.take B.shards) 0)
      l₀ b l)
    (hacc : batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ M (sys.withFixedCommit d) f a = true)
    (hcov : BatchCoveredPruned B a) :
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers = #[hdr] ∧ PreOk (sys.withFixedCommit d) B a.preamble ∧
      Stark.shapeOkWith qlog (sys.withFixedCommit d) proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees ∧
      ∃ β γ acc0 : K, ∃ accs : Array K,
        SingleShardSoundJ M (sys.withFixedCommit d) θ (M.baseRows (spongeCommittedRow l))
          a.preamble hdr proof.stage2Commit proof.quotientCommit β γ acc0 accs := by
  have hj := (verifyBatchTensorPrunedSpongeJ1_goodWith (qlog := qlog)) s₀ M (sys.withFixedCommit d) θ B hplain h2
    hfixed hheightOk htwo hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood hf
    a hout hacc hcov
  obtain ⟨hsz, hall⟩ := (shardOkTensor_of_batchTensorPrunedAcceptsWith (qlog := qlog)) M (sys.withFixedCommit d) hacc
  have hne : a.preamble.headers.size ≠ 0 := by
    have h := hacc
    simp only [batchTensorPrunedSpongeAcceptsWith, batchTensorPrunedAcceptsWith, Stark.verifyBatchTensorWith,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1
  have hsz1 : a.preamble.headers.size = 1 := by
    have := hcov.shards
    omega
  have h0h : 0 < a.preamble.headers.size := by omega
  have h0p : 0 < a.proofs.size := by omega
  refine ⟨a.preamble.headers[0], a.proofs[0], array_eq_singleton_of_size_one' hsz1
    (Array.getElem?_eq_getElem h0h), ?_⟩
  have hhdr : a.preamble.headers[0]? = some a.preamble.headers[0] := Array.getElem?_eq_getElem h0h
  have hproof : a.proofs[0]? = some a.proofs[0] := Array.getElem?_eq_getElem h0p
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 _ _ hhdr hproof
  have hpre : PreOk (sys.withFixedCommit d) B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact (headerOk_of_shardOkSWith (qlog := qlog)) (sys.withFixedCommit d) B hshape' hactive' hlogs'
      (hcov.claims h hh).1 (hcov.claims h hh).2
  set lu := batchLookupOfTensorPruned M (sys.withFixedCommit d) (spongeToFS s₀ f) a
  refine ⟨hpre, hshape, hactive, hlogs, M.ext.toModel lu.1, M.ext.toModel lu.2,
    M.ext.toModel (claimsAccumulator lu.1 lu.2 a.preamble.headers[0].claims).2,
    a.proofs[0].intermediateAccumulators.map M.ext.toModel, ?_⟩
  by_contra hn
  exact hj ⟨_, _, hhdr, hproof, hn⟩

/-- **The witness of an accepted one-shard batch in a good log.** Let the log be good for the
member of the family at the digest `d`, and let the verifier of `sys.withFixedCommit d` accept a
batch within the bounds of one shard. Then the batch has one header `hdr` and one proof, which
passes the shape check and agrees with `hdr`, and there are lookup challenges and accumulators
at which one tuple of the pullback Johnson ball of the shard satisfies every constraint of every
active circuit and has lookup messages balanced in the field (`SingleShardSoundJ`). -/
theorem exists_witness_of_accepts (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {d : D}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1Fam M sys θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M (sys.withFixedCommit d) B
      (batchFirstMessage (sys.withFixedCommit d) a.preamble) (a.proofs.toList.take B.shards) 0)
      l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M (sys.withFixedCommit d) f a = true)
    (hcov : BatchCoveredPruned B a) :
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers = #[hdr] ∧ PreOk (sys.withFixedCommit d) B a.preamble ∧
      Stark.shapeOk (sys.withFixedCommit d) proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees ∧
      ∃ β γ acc0 : K, ∃ accs : Array K,
        SingleShardSoundJ M (sys.withFixedCommit d) θ (M.baseRows (spongeCommittedRow l))
          a.preamble hdr proof.stage2Commit proof.quotientCommit β γ acc0 accs :=
  exists_witness_of_acceptsWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards1 := hshards1) (hN := hN) (hcast := hcast) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (a := a) (hout := hout) (hacc := hacc) (hcov := hcov) (s₀ := s₀) (M := M) (sys := sys) (θ := θ) (B := B)

end Witness

end Cryptix.CertiFRI.Exec.Stark
