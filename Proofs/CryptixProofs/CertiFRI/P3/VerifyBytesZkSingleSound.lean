import CryptixProofs.CertiFRI.P3.UnpinnedWalkZkSingle
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedSq
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonZkSingle
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

/-!
# Random-oracle soundness of the hiding byte-level single-proof verifier

`Profile.verifyBytesZkSingle` (`Cryptix/CertiFRI/P3/VerifyBytesZkSingle.lean`) with keyed BLAKE3 answered
by a random oracle `G` (`Profile.verifyBytesZkSingleOf`), for hiding profiles that fold with
variable arity, reduced to the ideal model of the hiding single-proof verifier
(`Exec/Stark/SoundnessSingleZk.lean`) with the salt embedding `TranscriptSimZk.saltEmbed`. The
counterpart of `P3/VerifyBytesZkSound.lean` and `P3/VerifyBytesZkEp1.lean`; the grammar and the
walk differ only in the first message and round `2` (`P3/UnpinnedWalkZkSingle.lean`).

## The reduction

* `singleTranscriptSimulationZk`: the transcript simulator of the hiding single check: a
  computation of `Profile.singleCheckZkOf` with at most `N = byteBatchQueries q 1` byte-level
  queries (`ByteFaithful.exists_faithfulSingleZk`), and a simulator answering each byte-level
  query with at most `12` coordinate queries of the ideal oracle (a message has at most two
  digests), at most `5` of them squeeze coordinates, sound for the ideal hiding single-proof
  verifier `verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
  saltEmbed`. The transcript is answered in the domain `multi-stark/v6-zk/transcript/single`; the
  salted leaves and nodes as for the batch (`TranscriptSimZk.merkleQZ`, the leaf and node keys of
  the two domains are the same).
* `prob_byteExperimentZkSingle_le`: the byte-level experiment against the hiding single check is
  bounded by the ideal experiment of the simulated adversary plus `hybridLoss 12 N Q`.
* `verifyBytesZkSingle_soundness_of_ideal`: the byte-level statement for any event on the decoded
  proof and claims, from an ideal-model bound for that event.

## Main results

* `verifyBytesZkSingle_soundness_v6zk`: constraints, any number of circuits and active circuits;
* `verifyBytesZkSingle_soundness_v6zk_lookups`: constraints and lookup balance;

both at `FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`), for an adversary of `Q`
byte-level queries, with the bound

`(12 (Q + N) + SQ) · (3/4) / 2 ^ 128 + 3 (12 (Q + N) + SQ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q`,

`N = byteBatchQueries 55 1 = 436432`, `SQ = shardQueriesPrunedSponge sys B 32`: the bound of the
batch theorems at one shard (`≈ 84.8` bits at `Q = 2 ^ 40`, `≈ 64.8` at `2 ^ 60`).
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful ChainCoupling UnpinnedWalkZkSingle

/-! ## Replacing equal commitment schemes -/

theorem verifyTensorMultiArityZk_congr {σ : Type} (hp : HidingParams)
    {I₁ I₂ : Mmcs Goldilocks Digest} {F₁ F₂ : Mmcs GoldilocksExt3 Digest} (hI : I₁ = I₂)
    (hF : F₁ = F₂) (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p₁ : Proof Goldilocks GoldilocksExt3 Digest I₁.MultiProof F₁.MultiProof)
    (p₂ : Proof Goldilocks GoldilocksExt3 Digest I₂.MultiProof F₂.MultiProof)
    (hpp : HEq p₁ p₂) :
    verifyTensorMultiArityZk hp I₁ F₁ C init sys claims p₁ =
      verifyTensorMultiArityZk hp I₂ F₂ C init sys claims p₂ := by
  subst hI hF
  rw [eq_of_heq hpp]

/-- The hiding single-proof verifier with the byte-level salted schemes of an oracle `G` is the
verifier with any salted pruned schemes equal to them. -/
theorem verifyTensorMultiArityZk_zkMmcsOf {σ : Type} (hp : HidingParams)
    {G : DomainSep.KeyedInput → Digest}
    {H₁ : MerkleHasher (Goldilocks ⊕ DomainSep.Salt) Digest}
    {H₂ : MerkleHasher (GoldilocksExt3 ⊕ DomainSep.Salt) Digest}
    (e₁ : zkInputMmcsOf .v6ZkSingle G = hidingMmcs (prunedMmcs H₁))
    (e₂ : zkFriMmcsOf .v6ZkSingle G = hidingMmcs (prunedMmcs H₂))
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ZkShardProof) :
    verifyTensorMultiArityZk hp (zkInputMmcsOf .v6ZkSingle G) (zkFriMmcsOf .v6ZkSingle G) C
        init sys claims p =
      verifyTensorMultiArityZk hp (hidingMmcs (prunedMmcs H₁)) (hidingMmcs (prunedMmcs H₂))
        C init sys claims p :=
  verifyTensorMultiArityZk_congr hp e₁ e₂ C init sys claims p p HEq.rfl

/-! ## The transcript simulator -/

/-- **The transcript simulator of the hiding single check, with a count of squeeze queries.** -/
def SingleTranscriptSimulationZk (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots N c csq : ℕ) : Prop :=
  ∃ (verifyM : ZkSingleAttempt → OracleComp ByteAns Bool)
    (Accepts : Log ByteAns → ZkSingleAttempt → Prop) (z₀ : Digest),
    ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ S : IdealSimulator fslots slots 64 s₀ z₀
      (fun f a => verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
        saltEmbed f a) Accepts c,
      ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq

/-- **The transcript simulator of the hiding single check of a variable-arity profile**: at most
`12` coordinate queries, at most `5` of them coordinates of squeeze queries, per byte-level
query. -/
theorem singleTranscriptSimulationZk {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    SingleTranscriptSimulationZk P key sys s₀ fslots slots
      (ByteQueries.byteBatchQueries sys.fri.numQueries 1) 12 5 := by
  obtain ⟨h₁, h₂, h₃⟩ := zkSingleGrammar_props P key sys
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulSingleZk hma key sys
  refine ⟨verifyM, StrictAcceptsSingleZk P key sys,
    prefixDigest (zkSingleGrammar P key sys).initBytes, hv, hfaith,
    simulatorZ DigestWords.digestWords .v6ZkSingle (zkSingleGrammar P key sys) s₀
      (prefixDigest (zkSingleGrammar P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStepZ DigestWords.digestWords .v6ZkSingle _ s₀ s x⟩
  intro l st l' L a hr hco hb hb' hacc f hf
  have hc : CouplingFacts .v6ZkSingle l (zkSingleGrammar P key sys) s₀ f :=
    couplingFacts_of_reachZ .v6ZkSingle (zkSingleGrammar P key sys) s₀ h₁ h₂ h₃ hr hco hb hb' hf
  have e₁ : zkInputMmcsOf .v6ZkSingle (mergedOracleZ .v6ZkSingle l f) =
      hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkInputMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have e₂ : zkFriMmcsOf .v6ZkSingle (mergedOracleZ .v6ZkSingle l f) =
      hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkFriMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have hs : (P.singleChecksZk sys a.claims a.proof &&
      verifyTensorMultiArityZk key.hidingParams
        (zkInputMmcsOf .v6ZkSingle (mergedOracleZ .v6ZkSingle l f))
        (zkFriMmcsOf .v6ZkSingle (mergedOracleZ .v6ZkSingle l f)) (strictLog .v6ZkSingle l)
        (some (v6ZkSingleInit key)) sys a.claims a.proof) = true :=
    hacc (mergedOracleZ .v6ZkSingle l f) (mergedOracleZ_agrees l f)
  generalize mergedOracleZ .v6ZkSingle l f = G at e₁ e₂ hs
  have hs' : P.singleChecksZk sys a.claims a.proof = true ∧
      verifyTensorMultiArityZk key.hidingParams (zkInputMmcsOf .v6ZkSingle G)
        (zkFriMmcsOf .v6ZkSingle G) (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys
        a.claims a.proof = true :=
    Bool.and_eq_true_iff.mp hs
  have hpre : (Admissible.preambleCoveredOk P.bounds (zkSinglePreamble a.proof a.claims) &&
      ((!P.rejectInactivePreprocessed ||
        Admissible.fixedActiveOk sys (zkSinglePreamble a.proof a.claims))
        && P.powWitnessCanonicalZk a.proof)) = true :=
    hs'.1
  have hcov : Admissible.preambleCoveredOk P.bounds (zkSinglePreamble a.proof a.claims) = true :=
    (Bool.and_eq_true_iff.mp hpre).1
  have hstrict : verifyTensorMultiArityZk key.hidingParams
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys a.claims a.proof = true :=
    Eq.trans (verifyTensorMultiArityZk_zkMmcsOf key.hidingParams e₁ e₂
      (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys a.claims a.proof).symm hs'.2
  have hw : verifyTensorMultiArityZk key.hidingParams
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys a.claims a.proof = true :=
    zk_walk_single (P := P) (key := key) (sys := sys) (fslots := fslots) (slots := slots)
      (l := l) (f := f) hNp hfslots hslots s₀ hc
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      a.claims a.proof hcov hstrict
  show verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams saltEmbed f
    a = true
  unfold verifyTensorMultiArityPrunedSpongeAcceptsZk verifyTensorMultiArityPrunedAcceptsZk
  exact hw

/-! ## The byte-level experiment -/

/-- **The byte-level experiment against the hiding single check, from an ideal bound.** For an
event `E` on decoded single proofs implied by an ideal event `Viol` (for every ideal log and
oracle), the probability that the byte-level experiment accepts a proof with `E` is at most an
ideal bound `ε` at the `c (Q + N)` queries of the simulated adversary, plus `hybridLoss c N Q`. -/
theorem prob_byteExperimentZkSingle_le {P : Profile} {key : ZkKey}
    {sys : System Goldilocks Digest} {s₀ z₀ : Digest} {fslots slots N c csq : ℕ}
    (hcap : 0 < sys.fri.maxLogArity)
    {verifyM : ZkSingleAttempt → OracleComp ByteAns Bool}
    {Accepts : Log ByteAns → ZkSingleAttempt → Prop}
    (hv : ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
      verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots 64 s₀ z₀
      (fun f a => verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
        saltEmbed f a) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    (Viol : Log (IdealAns fslots slots 64) → (∀ x, IdealAns fslots slots 64 x) →
      ZkSingleAttempt → Prop)
    (ε : ℕ → ℕ → ℝ)
    (hideal : ∀ {A : Type} {adv : OracleComp (IdealAns fslots slots 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → ZkSingleAttempt,
        prob (fun out l => ∃ f : ∀ x, IdealAns fslots slots 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
                saltEmbed f (attempt out.1) = true ∧
              SingleCoveredZk P.bounds.toBounds (attempt out.1) ∧ Viol l f (attempt out.1))
          (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys key.hidingParams
            saltEmbed hcap P.bounds.toBounds adv attempt) [] ≤ ε Q Qs)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → ZkSingleAttempt) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (IdealAns fslots slots 64)) (f : ∀ x, IdealAns fslots slots 64 x),
          Viol l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ε (c * (Q + N)) (csq * (Q + N)) + hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt
      (fun a => ∀ (l : Log (IdealAns fslots slots 64)) (f : ∀ x, IdealAns fslots slots 64 x),
        Viol l f a)
      (fun a => SingleCoveredZk P.bounds.toBounds a ∧
        ∀ (l : Log (IdealAns fslots slots 64)) (f : ∀ x, IdealAns fslots slots 64 x), Viol l f a)
      (fun _ _ hacc hbad => ⟨singleCoveredZk_of_singleCheckZkOf hacc, hbad⟩)
      (fun a => experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys key.hidingParams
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

/-- An empty hiding proof: the proof of a decoded single attempt whose bytes do not decode. -/
def emptyZkShardProof : ZkShardProof where
  active := #[]
  stage1Commit := default
  stage2Commit := default
  quotientCommit := default
  intermediateAccumulators := #[]
  logDegrees := #[]
  quotientOpened := #[]
  preprocessedOpened := #[]
  stage1Opened := #[]
  stage2Opened := #[]
  openingProof := ⟨#[], #[], #[], #[], #[], 0⟩

/-- The decoded claims and hiding single proof of the claims and proof bytes (no claims and the
empty proof if they do not decode). -/
def zkSingleOf (claimsBytes proofBytes : ByteArray) : ZkSingleAttempt :=
  match decodeClaims claimsBytes, decodeZkSingle proofBytes with
  | some claims, some p => ⟨claims, p⟩
  | _, _ => ⟨#[], emptyZkShardProof⟩

/-- What acceptance by `Profile.verifyBytesZkSingleOf P G` gives for the single check. -/
theorem verifyBytesZkSingleOf_singleCheck {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes proofBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys)
    (h : P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = true) :
    sys.fri = P.fri ∧ P.singleCheckZkOf G key sys (zkSingleOf claimsBytes proofBytes).claims
      (zkSingleOf claimsBytes proofBytes).proof = true := by
  obtain ⟨-, -, key', sys', claims, p, hk', hs', hf, hc, hp, hchk, -⟩ :=
    Profile.verifyBytesZkSingleOf_eq_true h
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have ho : zkSingleOf claimsBytes proofBytes = ⟨claims, p⟩ := by
    simp only [zkSingleOf, hc, hp]
  rw [ho]
  exact ⟨hf, hchk⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle`, from an ideal-model bound.** For
a hiding profile that folds with variable arity and a key decoding to a system `sys` with
`0 < maxLogArity` and bounds below the characteristic: for every ideal event `Viol` on decoded
single proofs with an ideal bound `ε Q Qs` (`Q` queries, `Qs` of them squeeze queries) for the
ideal hiding single-proof verifier with the salt embedding `saltEmbed`, an adversary in the
byte-level experiment with at most `Q` queries outputs claims and a proof that
`Profile.verifyBytesZkSingleOf P G` accepts, for an oracle `G` that agrees with the final log,
while the decoded proof and claims have `Viol` for every ideal log and oracle, with probability
at most `ε (12 (Q + N)) (5 (Q + N)) + hybridLoss 12 N Q`, `N = byteBatchQueries q 1`. -/
theorem verifyBytesZkSingle_soundness_of_ideal {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = true) (hcap : 0 < sys.fri.maxLogArity)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest)
    (Viol : Log (IdealAns 32 (sys.fri.numQueries + 1) 64) →
      (∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x) → ZkSingleAttempt → Prop)
    (ε : ℕ → ℕ → ℝ) (hε : ∀ a b, 0 ≤ ε a b)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → ZkSingleAttempt,
        prob (fun out l => ∃ f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
                saltEmbed f (attempt out.1) = true ∧
              SingleCoveredZk P.bounds.toBounds (attempt out.1) ∧ Viol l f (attempt out.1))
          (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys key.hidingParams
            saltEmbed hcap P.bounds.toBounds adv attempt) [] ≤ ε Q Qs) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                Viol l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ε (12 * (Q + N)) (5 * (Q + N)) + hybridLoss 12 N Q := by
  intro N
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    singleTranscriptSimulationZk (key := key) (fslots := 32) (slots := sys.fri.numQueries + 1)
      hma hNp le_rfl le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      exact hf (verifyBytesZkSingleOf_singleCheck hk hs hacc).1
    · rw [prob_false]
      exact add_nonneg (hε _ _) (hybridLoss_nonneg 12 N Q)
  have hmain := prob_byteExperimentZkSingle_le hcap hv hfaith S hsq Viol ε (hideal hf) adv hadv
    fun a => zkSingleOf (output a).1 (output a).2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans hmain
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨?_, hbad⟩
  rw [byteExperiment_accepts hv adv _ hout G hG]
  exact (verifyBytesZkSingleOf_singleCheck hk hs hacc).2

/-! ## At `ultraCompact400KBZk` -/

/-- The ideal bounds at `ultraCompact400KBZk` are nonnegative. Stated for variables, so that
the bound passed to `verifyBytesZkSingle_soundness_of_ideal` is not unfolded at the counts of a
system. -/
theorem idealBound128_nonneg (SQ a b : ℕ) :
    (0 : ℝ) ≤ ((b + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((a + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
  positivity

/-- **Random-oracle constraint soundness of `Profile.verifyBytesZkSingle` at
`ultraCompact400KBZk`**, any number of circuits and active circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams (37 / 128) DomainSep.saltLen
                  l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((12 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys key.hidingParams
      (37 / 128) DomainSep.saltLen l f a)
    (fun Q _ => ((Q + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a _ => idealBound128_nonneg SQ a a)
    (fun hf {A} {adv} {Q} {_} hadv _ attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hC hZ le_rfl hslots (by norm_num) hcap
        hadv attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk`,
constraints and lookup balance**, any number of circuits and active circuits. -/
theorem verifyBytesZkSingle_soundness_v6zk_lookups {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ∀ (l' : Log (IdealAns 32 (sys.fri.numQueries + 1) 64))
                (f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
                  key.hidingParams (37 / 128) DomainSep.saltLen l' f (zkSingleOf (output out.1).1 (output out.1).2))
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((12 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  exact verifyBytesZkSingle_soundness_of_ideal hk hs hma hcap hNp s₀
    (fun l f a => SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys
      key.hidingParams (37 / 128) DomainSep.saltLen l f a)
    (fun Q _ => ((Q + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257) (fun a _ => idealBound128_nonneg SQ a a)
    (fun hf {A} {adv} {Q} {_} hadv _ attempt => by
      have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
      have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
      have hI := soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed
        P.bounds.toBounds s₀ sys hfri key.hidingParams saltEmbed hplain hfixed hheightOk htwo
        (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ le_rfl hslots
        (by norm_num) hadv attempt
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hI
      exact hI)

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
