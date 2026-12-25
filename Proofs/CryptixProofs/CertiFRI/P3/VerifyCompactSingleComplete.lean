import CryptixProofs.CertiFRI.Exec.Stark.CompletenessSingle
import CryptixProofs.CertiFRI.P3.CompleteCompact

/-!
# Completeness of the byte-level verifier of compact single proofs

`Profile.verifyCompactSingleBytes` (`Cryptix/CertiFRI/P3/Compact.lean`) checks compact bytes as one proof
under multi-stark's single-proof transcript, the protocol of the proofs Ix ships.
`verifyCompactSingleBytesOf_complete` proves that its oracle form `Profile.verifyCompactSingleBytesOf`
(`P3/CompactOracle.lean`), with keyed BLAKE3 answered by `G`, accepts the compact encoding of the
honest single proof (`honestCompactSingle`) with the encoded claims of the witness;
`verifyCompactSingleBytes_complete` is the same for the executable verifier.

The honest single proof is that of `Exec/Stark/CompletenessSingle.lean` (`honestSingleProof`)
with the honest polynomials of `Exec/Stark/HonestColumns.lean`, the Merkle commitment of the `v6`
trees, the challenger of the `v6` single-proof domain from the key's initial single-proof state
(`v6SingleInit`), and the honest tensor-batched opening prover (`tensorPcsProve`) with Plonky3's
pruned Merkle proofs, folding with variable arity. It is a mathematical function: no prover
program is certified.

## Hypotheses

* On the key: it decodes to a system without pinning (`Key.toSystem`) with the profile's FRI
  parameters, generated from the fixed traces `T` (its commitment is the Merkle root under `G` of
  their low-degree extensions); `rankOk`, `fixedTraceOk`, the sizes within the two-adicity, and
  `FixedOk`, plain zeros and lookups, one extension element per lookup group.
* On the profile: not hiding, not pinned, folding by more than two (`Profile.multiArity`).
* On the witness `w`: as in `verifyBytesOf_complete` (`P3/VerifyBytesComplete.lean`) for the batch
  of one shard `⟨#[w], #[]⟩` without messages: shape checks (`shardWitnessOk`, `pcsShapeOkU`),
  degree check, zeros hold on the rows, all messages balanced.
* Runnable checks: the compact layout (`compactWitnessOk`), the header fields fit the wire
  (`shardWitnessWireOk`), the claims fit the wire (`claimsWireOkB`), the profile's preamble checks
  on the witness (`witnessPreambleChecks`), the statement checks on the claims with no messages,
  and the witness search returns `0` at difficulty zero (canonical grinding witnesses).
* Failure events, at the challenges of the honest run under `G`: no vanishing lookup denominator
  (`hden`), a good out-of-domain point (`hgood`); and the witness search succeeds (`hgrind`).

`verifyCompactSingleBytesOf_complete_except` separates the failure events (`ChallengesGoodU` of
the batch of one shard) and bounds their density over ideal challenges.
-/

namespace Cryptix.CertiFRI.P3.CompleteSingle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestCompact GoldilocksExt3

/-! ## The honest compact single proof -/

/-- **The honest single proof under `G`**, for the profile `P`, the key `key` with system `sys`,
the fixed traces `T`, the shard witness `w` and the witness search `grind`: the honest single
proof of the `v6` single-proof transcript from `v6SingleInit key`. -/
noncomputable def honestCompactSingle (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (w : ShardWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks) : ShardProof :=
  honestSingleProof starkModel sys T (Merkle.root (baseHasherOf .v6Single G))
    (challengerOf .v6Single G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Single G))
      (HonestMmcs.pruned (ext3HasherOf .v6Single G)) (challengerOf .v6Single G) grind)
    w (honestShardPolys starkModel sys T w) (v6SingleInit key)

/-- The lookup challenges of the honest single-proof run under `G`, with the state after them. -/
noncomputable def honestSingleLookupG (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks) :
    GoldilocksExt3 × GoldilocksExt3 × ChallengerState :=
  honestSingleLookup starkModel sys (Merkle.root (baseHasherOf .v6Single G))
    (challengerOf .v6Single G) w (honestShardPolys starkModel sys T w) (v6SingleInit key)

/-- The out-of-domain point of the honest single-proof run under `G`. -/
noncomputable def honestSingleZetaG (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (w : ShardWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks) : GoldilocksExt3 :=
  honestSingleZeta starkModel sys T (Merkle.root (baseHasherOf .v6Single G))
    (challengerOf .v6Single G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Single G))
      (HonestMmcs.pruned (ext3HasherOf .v6Single G)) (challengerOf .v6Single G) grind)
    w (honestShardPolys starkModel sys T w) (v6SingleInit key)

/-! ## The layout and the decoder -/

/-- **The honest compact single proof fits the compact layout of the key.** -/
theorem compactFits_honestCompactSingle (P : Profile) (hma : P.multiArity = true)
    (G : DomainSep.KeyedInput → Digest) {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) (hrank : rankOk sys = true) (T : FixedTrace Goldilocks)
    (hT : fixedTraceOk sys T = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hwire : shardWitnessWireOk w = true) (grind : ChallengerState → ℕ → Goldilocks) :
    CompactFits key.compactShape (honestCompactSingle P G key sys T w grind) := by
  unfold honestCompactSingle honestSingleProof
  rw [hma]
  exact compactFits_honestShardProofUnpinned hs hrank T hT hiff hw hpcs hcomp hwire _ _ _ _ _ _ _
    _ _

/-- **The compact decoder reads back the honest compact single proof.** -/
theorem decodeCompactV6_honestCompactSingle (P : Profile) (hma : P.multiArity = true)
    (G : DomainSep.KeyedInput → Digest) {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) (hrank : rankOk sys = true) (T : FixedTrace Goldilocks)
    (hT : fixedTraceOk sys T = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hwire : shardWitnessWireOk w = true) (grind : ChallengerState → ℕ → Goldilocks) :
    decodeCompactV6 key.compactShape (encodeCompactV6 (honestCompactSingle P G key sys T w grind))
      = some (honestCompactSingle P G key sys T w grind) :=
  decodeCompactV6_encodeCompactV6
    (compactFits_honestCompactSingle P hma G hs hrank T hT hiff w hw hpcs hcomp hwire grind)

/-! ## The profile's checks on the preamble -/

/-- **The profile's checks on the batch of one shard of the honest single proof**, from the
checks on the witness and on the witness search alone. -/
theorem preambleChecks_honestCompactSingle (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (w : ShardWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)
    (hfri : sys.fri = P.fri)
    (h : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hg : ∀ s, grind s 0 = 0) :
    P.preambleChecks sys (oneShardBatch w.claims (honestCompactSingle P G key sys T w grind)) =
      true := by
  refine preambleChecks_of P sys _ ?_ h (powWitnessesCanonical_of fun q hq => ?_)
  · simp only [preambleView, witnessPreamble, oneShardBatch, List.map_toArray, List.map_cons,
      List.map_nil]
    rfl
  · simp only [oneShardBatch, Array.mem_singleton] at hq
    subst hq
    rw [← hfri]
    exact tensorPcsProve_pow _ _ _ _ grind hg _ _ _ _

/-! ## The theorem -/

/-- **Completeness of the byte-level verifier of compact single proofs under an oracle `G`.** For
a key that decodes to a system without pinning with the profile's FRI parameters and is generated
from the fixed traces `T`, and a shard witness that satisfies the statement as a batch of one
shard without messages (shape and degree checks, zeros on every row, balanced messages), the
verifier with keyed BLAKE3 answered by `G` accepts the compact encoding of the honest single proof
with the encoded claims of the witness, unless a failure event happens at the challenges of the
honest run (`hden`, `hgood`), given that the witness search succeeds (`hgrind`). -/
theorem verifyCompactSingleBytesOf_complete (P : Profile) (G : DomainSep.KeyedInput → Digest)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    (hma : P.multiArity = true)
    (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Single G) (fixedMatsF starkModel sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) w =
      true)
    (hfit : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (hcomp : compactWitnessOk sys w = true) (hwire : shardWitnessWireOk w = true)
    (hcw : claimsWireOkB w.claims = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hg : ∀ s, grind s 0 = 0)
    (hadm : P.statementAdmitted sys w.claims #[] = true)
    (hden : BatchDenominatorsOk starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)
      (starkModel.ext.toModel (honestSingleLookupG G key sys T w).1)
      (starkModel.ext.toModel (honestSingleLookupG G key sys T w).2.1))
    (hgood : ShardPointsGoodU starkModel sys w
      (starkModel.ext.toModel (honestSingleZetaG P G key sys T w grind)))
    (hgrind : ∀ s bits,
      ((challengerOf .v6Single G).checkWitness s bits (grind s bits)).1 = true) :
    P.verifyCompactSingleBytesOf G vkBytes (encodeClaims w.claims)
      (encodeCompactV6 (honestCompactSingle P G key sys T w grind)) = true := by
  have hiff := isNone_iff_of_commit starkModel sys T _ hcommit
  have hdec := decodeCompactV6_honestCompactSingle P hma G hs hrank T hT hiff w hw hpcs hcomp hwire
    grind
  have hchk := preambleChecks_honestCompactSingle P G key sys T w grind hfri hpre hg
  have hacc : P.verifySingleOf G (v6SingleInit key) sys w.claims
      (honestCompactSingle P G key sys T w grind) = true :=
    verifyTensorOf_complete starkModel sys T P.multiArity
      (prunedMmcs (baseHasherOf .v6Single G)) (prunedMmcs (ext3HasherOf .v6Single G))
      (challengerOf .v6Single G) (HonestMmcs.pruned (baseHasherOf .v6Single G)).commit
      (tensorPcsProver starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Single G))
        (HonestMmcs.pruned (ext3HasherOf .v6Single G)) (challengerOf .v6Single G) grind
        PinnedWalk.goldilocksExt3_toModel_injective (challengerOf_sampleBits_lt _ _) hgrind)
      indepOver_fp3 hfixed hrank hT hcommit htwo hplain hwidth w (v6SingleInit key) hw hpcs hfit
      hzeros hbal hden hgood
  unfold Profile.verifyCompactSingleBytesOf
  simp only [hzk, hpin, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hk, hs, hfri, ne_eq,
    not_true_eq_false, decodeClaims_encodeClaims _ (claimsWireOk_of_claimsWireOkB hcw), hdec,
    Profile.singleCheckOf, Bool.and_eq_true]
  exact ⟨⟨hchk, hacc⟩, hadm⟩

/-- **Completeness of the executable byte-level verifier of compact single proofs**
`Profile.verifyCompactSingleBytes`: `verifyCompactSingleBytesOf_complete` at the oracle
`keyedDigest`, keyed BLAKE3 itself. -/
theorem verifyCompactSingleBytes_complete (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    (hma : P.multiArity = true)
    (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Single Encoding.keyedDigest)
        (fixedMatsF starkModel sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) w =
      true)
    (hfit : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (hcomp : compactWitnessOk sys w = true) (hwire : shardWitnessWireOk w = true)
    (hcw : claimsWireOkB w.claims = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hg : ∀ s, grind s 0 = 0)
    (hadm : P.statementAdmitted sys w.claims #[] = true)
    (hden : BatchDenominatorsOk starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)
      (starkModel.ext.toModel (honestSingleLookupG Encoding.keyedDigest key sys T w).1)
      (starkModel.ext.toModel (honestSingleLookupG Encoding.keyedDigest key sys T w).2.1))
    (hgood : ShardPointsGoodU starkModel sys w
      (starkModel.ext.toModel (honestSingleZetaG P Encoding.keyedDigest key sys T w grind)))
    (hgrind : ∀ s bits,
      ((challengerOf .v6Single Encoding.keyedDigest).checkWitness s bits (grind s bits)).1 =
        true) :
    P.verifyCompactSingleBytes vkBytes (encodeClaims w.claims)
      (encodeCompactV6 (honestCompactSingle P Encoding.keyedDigest key sys T w grind)) = true := by
  rw [← Profile.verifyCompactSingleBytesOf_keyedDigest]
  exact verifyCompactSingleBytesOf_complete P Encoding.keyedDigest hk hs hfri hzk hpin hma T w
    grind hfixed hrank hT hcommit htwo hplain hwidth hw hpcs hfit hzeros hbal hcomp hwire hcw hpre
    hg hadm hden hgood hgrind

/-! ## The failure events and their probability -/

/-- **The challenges of the honest single-proof run under `G`** that completeness depends on, as
a challenge tuple of the batch of one shard: the lookup challenges and the out-of-domain point, in
the model. The pinning point of the tuple, unused without pinning, is zero. -/
noncomputable def honestChallengeTupleSingle (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (w : ShardWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks) :
    CompletenessChallenges Fp3Model (⟨#[w], #[]⟩ : BatchWitness Goldilocks).shards.size where
  z0 := 0
  beta := starkModel.ext.toModel (honestSingleLookupG G key sys T w).1
  gamma := starkModel.ext.toModel (honestSingleLookupG G key sys T w).2.1
  zeta _ := starkModel.ext.toModel (honestSingleZetaG P G key sys T w grind)

/-- **Completeness of compact single proofs except on failure events, with their probability.**
Under the hypotheses of `verifyCompactSingleBytesOf_complete` other than the failure events and
those that read `G`, (1) for every oracle `G` that commits to the fixed traces as the key does,
whose witness search succeeds and whose honest run has good challenges (`ChallengesGoodU` of the
batch of one shard), the verifier accepts the compact encoding of the honest single proof, and
(2) among challenge tuples drawn uniformly at random, the fraction that are not good is at most
`(|items| + pointBadCount lb ks) / p ^ 3`. -/
theorem verifyCompactSingleBytesOf_complete_except (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    (hma : P.multiArity = true)
    (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) w =
      true)
    (hfit : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (hcomp : compactWitnessOk sys w = true) (hwire : shardWitnessWireOk w = true)
    (hcw : claimsWireOkB w.claims = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hg : ∀ s, grind s 0 = 0)
    (hadm : P.statementAdmitted sys w.claims #[] = true) :
    (∀ G : DomainSep.KeyedInput → Digest,
      sys.preprocessedCommit = (if fixedCircuits sys = [] then none
        else some (Merkle.root (baseHasherOf .v6Single G) (fixedMatsF starkModel sys T))) →
      (∀ s bits, ((challengerOf .v6Single G).checkWitness s bits (grind s bits)).1 = true) →
      ChallengesGoodU starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)
        (honestChallengeTupleSingle P G key sys T w grind) →
      P.verifyCompactSingleBytesOf G vkBytes (encodeClaims w.claims)
        (encodeCompactV6 (honestCompactSingle P G key sys T w grind)) = true) ∧
    Oracle.FractionLE (fun c : CompletenessChallenges Fp3Model
          (⟨#[w], #[]⟩ : BatchWitness Goldilocks).shards.size =>
        ¬ ChallengesGoodU starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks) c)
      ((((honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)).map
            Prod.snd).length
          + ∑ h : Fin (⟨#[w], #[]⟩ : BatchWitness Goldilocks).shards.size,
              pointBadCount sys.fri.logBlowup
                (shardKsU sys ((⟨#[w], #[]⟩ : BatchWitness Goldilocks).shardAt h)
                  starkModel.extData.d) : ℕ) / Fintype.card Fp3Model) := by
  refine ⟨fun G hcommit hgrind hgood =>
    verifyCompactSingleBytesOf_complete P G hk hs hfri hzk hpin hma T w grind hfixed hrank hT
      hcommit htwo hplain hwidth hw hpcs hfit hzeros hbal hcomp hwire hcw hpre hg hadm hgood.1
      (hgood.2 ⟨0, by simp⟩) hgrind, ?_⟩
  refine fractionLE_not_challengesGoodU starkModel sys T _ fun h hh => ?_
  have hh0 : h = 0 := by simpa using hh
  subst hh0
  have hp := hpcs
  simp only [pcsShapeOkU, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.2

end Cryptix.CertiFRI.P3.CompleteSingle
