import CryptixProofs.CertiFRI.P3.UnpinnedWalkZkWalk
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedSq

/-!
# Random-oracle soundness of the hiding byte-level verifier

`Profile.verifyBytesZk` (`Cryptix/CertiFRI/P3/VerifyBytesZk.lean`) with keyed BLAKE3 answered by a random
oracle `G` (`Profile.verifyBytesZkOf`), for hiding profiles that fold with variable arity
(`P.multiArity = true`, among them `Profile.ultraCompact400KBZk`), reduced to the ideal model of
the hiding verifier (`Exec/Stark/HidingSponge.lean`) with the salt embedding
`TranscriptSimZk.saltEmbed : Salt → Vector Fp3Model saltLen` (injective).

## The reduction

* `batchTranscriptSimulationZk`: the transcript simulator of the hiding batch check: a
  computation of `Profile.batchCheckZkOf` with at most `N = byteBatchQueries q S` byte-level
  queries (`ByteFaithful.exists_faithfulBatchZk`), and a simulator answering each byte-level query
  with at most `c = S + 11` coordinate queries of the ideal oracle, at most `5` of them squeeze
  coordinates, sound for the ideal hiding verifier
  `batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams saltEmbed`:
  - the transcript is answered as for the ordinary verifier; the coupling of its rounds
    (`TranscriptSimZk.couplingFacts_of_reachZ`) and the walk of the hiding verifier
    (`UnpinnedWalkZk.zk_walk`) move acceptance from the log-strict to the ideal challenger;
  - a salted leaf `leafInput (rowBytes row ++ salt)` is answered by the ideal query
    `.rows (row ++ (saltEmbed salt).toArray)` (`TranscriptSimZk.merkleQZ`); the byte-level salted schemes
    of the merged oracle are the ideal salted schemes
    (`TranscriptSimZk.zkInputMmcsOf_mergedOracleZ`, `zkFriMmcsOf_mergedOracleZ`), since the salted
    scheme reads its hasher only on salted leaves (`HidingMmcsCongr.hidingMmcs_prunedMmcs_congr`).
* `prob_byteExperimentZk_le`: the byte-level experiment against the hiding batch check is
  bounded by the ideal experiment of the simulated adversary plus the loss of the hybrid,
  `hybridLoss c N Q = ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
  `M = c (Q + N)`.
* `verifyBytesZk_soundness_of_ideal`: **the byte-level statement for any event on the decoded
  batch, from an ideal-model bound `ε Q` for that event** (`hideal`, needed only when the key has
  the FRI parameters of the profile).

## Main results

The instances at `ultraCompact400KBZk` (constraints for any number of shards; constraints and
lookup balance for one shard), with their security table, are in `P3/VerifyBytesZkEp1.lean`.
The linear factor `c = S + 11` is the number of coordinate queries per simulated byte-level
query: the ideal theorems of the hiding verifier charge every ideal query. With an ideal theorem
charging squeeze queries only, `prob_byteExperimentZk_le` gives the factor `5` in its place
(the simulator asks at most `5` squeeze coordinates per byte-level query).
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful ChainCoupling UnpinnedWalkZk

/-! ## Replacing equal commitment schemes -/

theorem verifyBatchTensorMultiArityZk_congr {σ : Type} (hp : HidingParams)
    {I₁ I₂ : Mmcs Goldilocks Digest} {F₁ F₂ : Mmcs GoldilocksExt3 Digest} (hI : I₁ = I₂)
    (hF : F₁ = F₂) (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest)
    (b₁ : BatchProof Goldilocks GoldilocksExt3 Digest I₁.MultiProof F₁.MultiProof)
    (b₂ : BatchProof Goldilocks GoldilocksExt3 Digest I₂.MultiProof F₂.MultiProof)
    (hb : HEq b₁ b₂) :
    verifyBatchTensorMultiArityZk hp I₁ F₁ C init sys b₁ =
      verifyBatchTensorMultiArityZk hp I₂ F₂ C init sys b₂ := by
  subst hI hF
  rw [eq_of_heq hb]

/-- The hiding batch verifier with the byte-level salted schemes of an oracle `G` is the verifier
with any salted pruned schemes equal to them, on every decoded hiding batch. -/
theorem verifyBatchTensorMultiArityZk_zkMmcsOf {σ : Type} (hp : HidingParams)
    {G : DomainSep.KeyedInput → Digest}
    {H₁ : MerkleHasher (Goldilocks ⊕ DomainSep.Salt) Digest}
    {H₂ : MerkleHasher (GoldilocksExt3 ⊕ DomainSep.Salt) Digest}
    (e₁ : zkInputMmcsOf .v6ZkBatch G = hidingMmcs (prunedMmcs H₁))
    (e₂ : zkFriMmcsOf .v6ZkBatch G = hidingMmcs (prunedMmcs H₂))
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) (b : ZkBatch) :
    verifyBatchTensorMultiArityZk hp (zkInputMmcsOf .v6ZkBatch G) (zkFriMmcsOf .v6ZkBatch G) C
        init sys b =
      verifyBatchTensorMultiArityZk hp (hidingMmcs (prunedMmcs H₁)) (hidingMmcs (prunedMmcs H₂))
        C init sys b :=
  verifyBatchTensorMultiArityZk_congr hp e₁ e₂ C init sys b b HEq.rfl

/-! ## The transcript simulator -/

/-- **The transcript simulator of the hiding batch check, with a count of squeeze queries.** -/
def BatchTranscriptSimulationZk (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots N c csq : ℕ) : Prop :=
  ∃ (verifyM : ZkBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → ZkBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ S : IdealSimulator fslots slots 64 s₀ z₀
      (fun f b => batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
        saltEmbed f b) Accepts c,
      ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq

/-- **The transcript simulator of the hiding batch check of a variable-arity profile**: at most
`S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries, per byte-level
query. -/
theorem batchTranscriptSimulationZk {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulationZk P key sys s₀ fslots slots
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11)
      5 := by
  obtain ⟨h₁, h₂, h₃⟩ := zkGrammar_props P key sys
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatchZk hma key sys
  refine ⟨verifyM, StrictAcceptsBatchZk P key sys, prefixDigest (zkGrammar P key sys).initBytes,
    hv, hfaith, simulatorZ DigestWords.digestWords .v6ZkBatch (zkGrammar P key sys) s₀
      (prefixDigest (zkGrammar P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStepZ DigestWords.digestWords .v6ZkBatch _ s₀ s x⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hc : CouplingFacts .v6ZkBatch l (zkGrammar P key sys) s₀ f :=
    couplingFacts_of_reachZ .v6ZkBatch (zkGrammar P key sys) s₀ h₁ h₂ h₃ hr hco hb hb' hf
  have e₁ : zkInputMmcsOf .v6ZkBatch (mergedOracleZ .v6ZkBatch l f) =
      hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkInputMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have e₂ : zkFriMmcsOf .v6ZkBatch (mergedOracleZ .v6ZkBatch l f) =
      hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkFriMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have hs : (P.preambleChecksZk sys b &&
      verifyBatchTensorMultiArityZk key.hidingParams
        (zkInputMmcsOf .v6ZkBatch (mergedOracleZ .v6ZkBatch l f))
        (zkFriMmcsOf .v6ZkBatch (mergedOracleZ .v6ZkBatch l f)) (strictLog .v6ZkBatch l)
        (some (v6ZkBatchInit key)) sys b) = true :=
    hacc (mergedOracleZ .v6ZkBatch l f) (mergedOracleZ_agrees l f)
  generalize mergedOracleZ .v6ZkBatch l f = G at e₁ e₂ hs
  have hs' : P.preambleChecksZk sys b = true ∧
      verifyBatchTensorMultiArityZk key.hidingParams (zkInputMmcsOf .v6ZkBatch G)
        (zkFriMmcsOf .v6ZkBatch G) (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys b =
        true :=
    Bool.and_eq_true_iff.mp hs
  have hpre : (Admissible.batchCoveredOk P.bounds b &&
      ((!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys b.preamble)
        && P.powWitnessesCanonicalZk b)) = true :=
    hs'.1
  have hcov : Admissible.batchCoveredOk P.bounds b = true := (Bool.and_eq_true_iff.mp hpre).1
  have hstrict : verifyBatchTensorMultiArityZk key.hidingParams
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys b = true :=
    Eq.trans (verifyBatchTensorMultiArityZk_zkMmcsOf key.hidingParams e₁ e₂
      (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys b).symm hs'.2
  have hw : verifyBatchTensorMultiArityZk key.hidingParams
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys b = true :=
    zk_walk (P := P) (key := key) (sys := sys) (fslots := fslots) (slots := slots) (l := l)
      (f := f) hNp hfslots hslots s₀ hc
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      b hcov hstrict
  show batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams saltEmbed f
    b = true
  unfold batchTensorMultiArityPrunedSpongeAcceptsZk batchTensorMultiArityPrunedAcceptsZk
  exact hw

/-! ## The byte-level experiment -/

/-- **The byte-level experiment against the hiding batch check, from an ideal bound.** For an
event `E` on decoded hiding batches implied by an ideal event `Viol` (for every ideal log and
oracle), the probability that the byte-level experiment accepts a batch with `E` is at most an
ideal bound `ε` at the `c (Q + N)` queries of the simulated adversary, plus `hybridLoss c N Q`. -/
theorem prob_byteExperimentZk_le {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest}
    {s₀ z₀ : Digest} {fslots slots N c csq : ℕ} (hcap : 0 < sys.fri.maxLogArity)
    {verifyM : ZkBatch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → ZkBatch → Prop}
    (hv : ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots 64 s₀ z₀
      (fun f b => batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
        saltEmbed f b) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    (Viol : Log (IdealAns fslots slots 64) → (∀ x, IdealAns fslots slots 64 x) → ZkBatch → Prop)
    (ε : ℕ → ℕ → ℝ)
    (hideal : ∀ {A : Type} {adv : OracleComp (IdealAns fslots slots 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → ZkBatch,
        prob (fun out l => ∃ f : ∀ x, IdealAns fslots slots 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
                saltEmbed f (attempt out.1) = true ∧
              BatchCoveredZk P.bounds.toBounds (attempt out.1) ∧ Viol l f (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys key.hidingParams
            saltEmbed hcap P.bounds.toBounds adv attempt) [] ≤ ε Q Qs)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → ZkBatch) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (IdealAns fslots slots 64)) (f : ∀ x, IdealAns fslots slots 64 x),
          Viol l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ε (c * (Q + N)) (csq * (Q + N)) + hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt
      (fun a => ∀ (l : Log (IdealAns fslots slots 64)) (f : ∀ x, IdealAns fslots slots 64 x),
        Viol l f a)
      (fun a => BatchCoveredZk P.bounds.toBounds a ∧
        ∀ (l : Log (IdealAns fslots slots 64)) (f : ∀ x, IdealAns fslots slots 64 x), Viol l f a)
      (fun _ _ hacc hbad => ⟨batchCoveredZk_of_batchCheckZkOf hacc, hbad⟩)
      (fun a => batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys key.hidingParams
        saltEmbed hcap P.bounds.toBounds (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hid := hideal (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  refine hlink.trans (add_le_add (le_trans (prob_mono ?hm _ _) hid) le_rfl)
  intro out l hE
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-! ## The byte-level verifier -/

/-- What acceptance by `Profile.verifyBytesZkOf P G` gives for the batch check. -/
theorem verifyBytesZkOf_batchCheck {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys)
    (h : P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    sys.fri = P.fri ∧ ∃ b, decodeZkBatch proofBytes = some b ∧ P.batchCheckZkOf G key sys b = true := by
  obtain ⟨-, -, key', sys', -, -, b, hk', hs', hf, -, -, hb, hchk, -⟩ :=
    Profile.verifyBytesZkOf_eq_true h
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  exact ⟨hf, b, hb, hchk⟩

/-- The decoded hiding batch of the proof bytes (the default batch if they do not decode). -/
def zkBatchOf (proofBytes : ByteArray) : ZkBatch :=
  (decodeZkBatch proofBytes).getD { preamble := ⟨#[], #[]⟩, proofs := #[] }

/-- **Random-oracle soundness of `Profile.verifyBytesZk`, from an ideal-model bound.** For a
hiding profile that folds with variable arity and a key decoding to a system `sys` with
`0 < maxLogArity` and bounds below the characteristic: for every ideal event `Viol` on decoded
hiding batches with an ideal bound `ε Q Qs` (`Q` queries, `Qs` of them squeeze queries) for
the ideal hiding verifier with the salt embedding `saltEmbed`, an adversary in the byte-level
experiment with at most `Q` queries outputs claims, messages and a proof that
`Profile.verifyBytesZkOf P G` accepts, for an oracle `G` that agrees with the final log, while the
decoded batch has `Viol` for every ideal log and oracle, with probability at most
`ε (c (Q + N)) (5 (Q + N)) + hybridLoss c N Q`, `N = byteBatchQueries q S`, `c = S + 11`. -/
theorem verifyBytesZk_soundness_of_ideal {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = true) (hcap : 0 < sys.fri.maxLogArity)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest)
    (Viol : Log (IdealAns 32 (sys.fri.numQueries + 1) 64) →
      (∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x) → ZkBatch → Prop)
    (ε : ℕ → ℕ → ℝ) (hε : ∀ a b, 0 ≤ ε a b)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → ZkBatch,
        prob (fun out l => ∃ f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
                saltEmbed f (attempt out.1) = true ∧
              BatchCoveredZk P.bounds.toBounds (attempt out.1) ∧ Viol l f (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys key.hidingParams
            saltEmbed hcap P.bounds.toBounds adv attempt) [] ≤ ε Q Qs) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                Viol l' f (zkBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ε (c * (Q + N)) (5 * (Q + N)) + hybridLoss c N Q := by
  intro N c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    batchTranscriptSimulationZk (key := key) (fslots := 32) (slots := sys.fri.numQueries + 1)
      hma hNp le_rfl le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      exact hf (verifyBytesZkOf_batchCheck hk hs hacc).1
    · rw [prob_false]
      exact add_nonneg (hε _ _) (hybridLoss_nonneg c N Q)
  have hmain := prob_byteExperimentZk_le hcap hv hfaith S hsq Viol ε (hideal hf) adv hadv
    fun a => zkBatchOf (output a).2.2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans hmain
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  obtain ⟨-, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck hk hs hacc
  have hbo : zkBatchOf (output out.1).2.2 = b := by simp [zkBatchOf, hb]
  refine ⟨?_, hbad⟩
  rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
  exact hchk

end Cryptix.CertiFRI.P3.VerifyBytesZkSound
