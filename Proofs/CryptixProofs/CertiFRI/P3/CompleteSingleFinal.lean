import CryptixProofs.CertiFRI.P3.VerifyCompactSingleComplete
import CryptixProofs.CertiFRI.P3.HonestRunSingle
import CryptixProofs.CertiFRI.P3.OracleRename

/-!
# Completeness of compact single proofs, end to end

`Profile.verifyCompactSingleBytes` (`Cryptix/CertiFRI/P3/Compact.lean`) checks a compact proof under
multi-stark's single-proof transcript, the protocol of the proofs Ix ships. This file proves its
completeness end to end, with the proof-of-work search `grindList` over the candidates
`0, …, W - 1` and every hypothesis on the key, the profile and the witness a runnable check, the
definition of a satisfying witness, or the commitment of the key to its fixed traces.

## The single domain as the batch domain

The `v6` single-proof domain differs from the batch domain only in the key of its transcript
hashes (`P3/OracleRename.lean`). Against the split oracle `mixS GM GT` (Merkle hashes by `GM`,
single-domain transcript hashes by `GT`) the single verifier hashes Merkle data with `GM` and
draws its challenges from the batch-domain challenger of the oracle
`Gb = mix GM (mix (GM ∘ keySwap) (GT ∘ keySwap))` (`hasher_v6Single_mixS`,
`challengerOf_v6Single_mixS'`). So the honest single proof under `mixS GM GT`
(`honestCompactSingle`) is the batch-domain honest single proof under `Gb`
(`honestCompactSingle_eq_batch`), and the single verifier is the batch-domain single-proof
verifier under `Gb` (`verifySingleOf_eq_batch'`).

## The honest run

The honest single run (`honestRunSingle`) is the generic unpinned honest run with proof of work
`honestRunPowUCWith` (`P3/HonestRunSingle.lean`) on the batch of one shard `⟨#[w], #[]⟩`, started
from the state after the first message of the header (`singleStartState`) and with no fork tag,
with every query renamed by `keySwap`. Against `mixS GM GT` it is the generic run against
`mix (GM ∘ keySwap) (GT ∘ keySwap)`, whose good outcome gives the failure events and the proof of
work of the honest single proof under `Gb`: its lookup challenges are those sampled from the start
state (`lookupStateOf_singleStartState`) and its out-of-domain point is that of the run.

## Main results

* `verifyCompactSingleBytesOf_complete_pow`: completeness under any oracle whose single-domain
  hashers and challenger are those of a batch-domain oracle `Gb`, with the proof of work as the
  condition of the opening prover (`ShardPreAt` for `powProver`).
* `verifyCompactSingleBytes_complete_final`: for every profile without pinning, not hiding, folding
  by more than two and without commit proof of work, and every Merkle oracle `GM` with the key's
  commitment to the fixed traces, the honest single run makes at most
  `runQueries 1 + powQueriesU` queries, returns `false` with probability at most
  `idealUnpinned + (friSamples · 3 · rejE + powFail W queryPowBits) + collisionBound (…)`, and on
  every `GT` on which it returns `true` the verifier under `mixS GM GT` accepts the compact
  encoding of the honest single proof with the encoded claims of the witness.
* `verifyCompactSingleBytes_complete_final_ep1Balanced` (`powFail W 28`),
  `verifyCompactSingleBytes_complete_final_ep1UltraZk` (`powFail W 30`),
  `verifyCompactSingleBytes_complete_final_ep1Fast` (`powFail W 24`): at
  `FriParams.compact400KBBalanced`, `ultraCompact400KBZk`, `compact400KBFast`.
-/

namespace Cryptix.CertiFRI.P3.CompleteSingle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestCompact Cryptix.CertiFRI.P3.HonestRunPow
  Cryptix.CertiFRI.P3.OracleRename Cryptix.CertiFRI.P3.CompleteFinal Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound HonestRunIdeal GoldilocksExt3
  PowSearch PowProgram

/-! ## The honest single proof in the batch domain -/

/-- **The honest single proof with the batch-domain hashers and challenger of `G`**: the honest
single proof from `v6SingleInit key`, committing with the `v6` Merkle trees under `G` and drawing
its challenges from the batch-domain challenger of `G`. -/
noncomputable def honestSingleBatch (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) : ShardProof :=
  honestSingleProof starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
    (challengerOf .v6Batch G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
    w (honestShardPolys starkModel sys T w) (v6SingleInit key)

/-- The honest single proof under `G` is the batch-domain honest single proof under `Gb` when the
single-domain hashers and challenger of `G` are the batch-domain ones of `Gb`. -/
theorem honestCompactSingle_eq_batch (P : Profile) {G Gb : DomainSep.KeyedInput → Digest}
    (h1 : baseHasherOf .v6Single G = baseHasherOf .v6Batch Gb)
    (h2 : ext3HasherOf .v6Single G = ext3HasherOf .v6Batch Gb)
    (h3 : challengerOf .v6Single G = challengerOf .v6Batch Gb) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) :
    honestCompactSingle P G key sys T w grind = honestSingleBatch P Gb key sys T w grind := by
  unfold honestCompactSingle honestSingleBatch
  rw [h1, h2, h3]

/-- The single verifier under `G` is the batch-domain single-proof verifier under `Gb` when the
single-domain hashers and challenger of `G` are the batch-domain ones of `Gb`. -/
theorem verifySingleOf_eq_batch' (P : Profile) {G Gb : DomainSep.KeyedInput → Digest}
    (h1 : baseHasherOf .v6Single G = baseHasherOf .v6Batch Gb)
    (h2 : ext3HasherOf .v6Single G = ext3HasherOf .v6Batch Gb)
    (h3 : challengerOf .v6Single G = challengerOf .v6Batch Gb) (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    P.verifySingleOf G init sys claims p =
      verifyTensorOf P.multiArity (prunedMmcs (baseHasherOf .v6Batch Gb))
        (prunedMmcs (ext3HasherOf .v6Batch Gb)) (challengerOf .v6Batch Gb) init sys claims p := by
  unfold Profile.verifySingleOf verifyTensorOf
  rw [h1, h2, h3]

/-- The Merkle hashers of the single domain under `mixS GM GT` are those of the batch domain under
`mix GM X`, for every `X`: both hash with `GM`. -/
theorem hasher_v6Single_mixS (GM GT X : DomainSep.KeyedInput → Digest) :
    baseHasherOf .v6Single (mixS GM GT) = baseHasherOf .v6Batch (mix GM X) ∧
      ext3HasherOf .v6Single (mixS GM GT) = ext3HasherOf .v6Batch (mix GM X) := by
  refine ⟨?_, ?_⟩
  · rw [baseHasherOf_v6Single, baseHasherOf_mixS, baseHasherOf_mix]
  · rw [ext3HasherOf_v6Single, ext3HasherOf_mixS, ext3HasherOf_mix]

/-- The challenger of the single domain under `mixS GM GT` is that of the batch domain under
`mix GM (mix (GM ∘ keySwap) (GT ∘ keySwap))`. -/
theorem challengerOf_v6Single_mixS' (GM GT : DomainSep.KeyedInput → Digest) :
    challengerOf .v6Single (mixS GM GT) =
      challengerOf .v6Batch (mix GM (mix (GM ∘ keySwap) (GT ∘ keySwap))) := by
  rw [challengerOf_v6Single_mixS, challengerOf_mix, challengerOf_mix]

/-! ## Completeness with the proof of work as an event -/

theorem compactFits_honestSingleBatch (P : Profile) (hma : P.multiArity = true)
    (G : DomainSep.KeyedInput → Digest) {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) (hrank : rankOk sys = true) (T : FixedTrace Goldilocks)
    (hT : fixedTraceOk sys T = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hwire : shardWitnessWireOk w = true) (grind : ChallengerState → ℕ → Goldilocks) :
    CompactFits key.compactShape (honestSingleBatch P G key sys T w grind) := by
  unfold honestSingleBatch honestSingleProof
  rw [hma]
  exact compactFits_honestShardProofUnpinned hs hrank T hT hiff hw hpcs hcomp hwire _ _ _ _ _ _ _
    _ _

theorem preambleChecks_honestSingleBatch (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (w : ShardWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)
    (hfri : sys.fri = P.fri)
    (h : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hg : ∀ s, grind s 0 = 0) :
    P.preambleChecks sys (oneShardBatch w.claims (honestSingleBatch P G key sys T w grind)) =
      true := by
  refine preambleChecks_of P sys _ ?_ h (powWitnessesCanonical_of fun q hq => ?_)
  · simp only [preambleView, witnessPreamble, oneShardBatch, List.map_toArray, List.map_cons,
      List.map_nil]
    rfl
  · simp only [oneShardBatch, Array.mem_singleton] at hq
    subst hq
    rw [← hfri]
    exact tensorPcsProve_pow _ _ _ _ grind hg _ _ _ _

/-- **Completeness of compact single proofs with the proof of work as an event.** For an oracle
`G` whose single-domain hashers and challenger are the batch-domain ones of `Gb`, the verifier
under `G` accepts the compact encoding of the batch-domain honest single proof under `Gb` with the
encoded claims of the witness, under the hypotheses of `verifyCompactSingleBytesOf_complete` with
the condition of the opening prover with proof of work (`hpow`) in place of a search that passes
in every state. -/
theorem verifyCompactSingleBytesOf_complete_pow (P : Profile)
    {G Gb : DomainSep.KeyedInput → Digest}
    (h1 : baseHasherOf .v6Single G = baseHasherOf .v6Batch Gb)
    (h2 : ext3HasherOf .v6Single G = ext3HasherOf .v6Batch Gb)
    (h3 : challengerOf .v6Single G = challengerOf .v6Batch Gb)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    (hma : P.multiArity = true)
    (T : FixedTrace Goldilocks) (w : ShardWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch Gb) (fixedMatsF starkModel sys T)))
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
      (starkModel.ext.toModel (honestSingleLookup starkModel sys
        (Merkle.root (baseHasherOf .v6Batch Gb)) (challengerOf .v6Batch Gb) w
        (honestShardPolys starkModel sys T w) (v6SingleInit key)).1)
      (starkModel.ext.toModel (honestSingleLookup starkModel sys
        (Merkle.root (baseHasherOf .v6Batch Gb)) (challengerOf .v6Batch Gb) w
        (honestShardPolys starkModel sys T w) (v6SingleInit key)).2.1))
    (hgood : ShardPointsGoodU starkModel sys w
      (starkModel.ext.toModel (honestSingleZeta starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch Gb)) (challengerOf .v6Batch Gb)
        (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch Gb))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch Gb)) (challengerOf .v6Batch Gb) grind)
        w (honestShardPolys starkModel sys T w) (v6SingleInit key))))
    (hpow : ShardPreAt starkModel sys T (HonestMmcs.pruned (baseHasherOf .v6Batch Gb)).commit
      (challengerOf .v6Batch Gb) (powProver P Gb grind) w (honestShardPolys starkModel sys T w)
      (honestSingleLookup starkModel sys (Merkle.root (baseHasherOf .v6Batch Gb))
        (challengerOf .v6Batch Gb) w (honestShardPolys starkModel sys T w) (v6SingleInit key)).2.2
      (honestSingleLookup starkModel sys (Merkle.root (baseHasherOf .v6Batch Gb))
        (challengerOf .v6Batch Gb) w (honestShardPolys starkModel sys T w) (v6SingleInit key)).1
      (honestSingleLookup starkModel sys (Merkle.root (baseHasherOf .v6Batch Gb))
        (challengerOf .v6Batch Gb) w (honestShardPolys starkModel sys T w)
        (v6SingleInit key)).2.1) :
    P.verifyCompactSingleBytesOf G vkBytes (encodeClaims w.claims)
      (encodeCompactV6 (honestSingleBatch P Gb key sys T w grind)) = true := by
  have hiff := isNone_iff_of_commit starkModel sys T _ hcommit
  have hdec := decodeCompactV6_encodeCompactV6
    (compactFits_honestSingleBatch P hma Gb hs hrank T hT hiff w hw hpcs hcomp hwire grind)
  have hchk := preambleChecks_honestSingleBatch P Gb key sys T w grind hfri hpre hg
  have hacc : P.verifySingleOf G (v6SingleInit key) sys w.claims
      (honestSingleBatch P Gb key sys T w grind) = true := by
    rw [verifySingleOf_eq_batch' P h1 h2 h3]
    exact verifyTensorOf_complete starkModel sys T P.multiArity
      (prunedMmcs (baseHasherOf .v6Batch Gb)) (prunedMmcs (ext3HasherOf .v6Batch Gb))
      (challengerOf .v6Batch Gb) (HonestMmcs.pruned (baseHasherOf .v6Batch Gb)).commit
      (powProver P Gb grind) indepOver_fp3 hfixed hrank hT hcommit htwo hplain hwidth w
      (v6SingleInit key) hw hpcs hfit hzeros hbal hden hgood hpow
  unfold Profile.verifyCompactSingleBytesOf
  simp only [hzk, hpin, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hk, hs, hfri, ne_eq,
    not_true_eq_false, decodeClaims_encodeClaims _ (claimsWireOk_of_claimsWireOkB hcw), hdec,
    Profile.singleCheckOf, Bool.and_eq_true]
  exact ⟨⟨hchk, hacc⟩, hadm⟩

/-! ## The honest single run -/

/-- **The start state of the honest single run** under the Merkle oracle `GM`: the key's initial
single-proof state after the first message of the honest header. Observing does not hash, so it
is the state from which the single verifier samples `β` under every oracle whose Merkle hashes are
those of `GM`. -/
noncomputable def singleStartState (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (key : Key) (w : ShardWitness Goldilocks) (GM : DomainSep.KeyedInput → Digest) :
    ChallengerState :=
  observeAll3 (v6SingleInit key)
    (headerFirstMessage (EF := GoldilocksExt3) sys
      (honestHeader starkModel sys (cmOf GM) w (honestShardPolys starkModel sys T w)))

/-- **The honest single run with its proof of work** over the transcript oracle: the generic
unpinned honest run on the batch of one shard `⟨#[w], #[]⟩` from `singleStartState`, with no
fork tag and the candidates `0, …, W - 1`, with every transcript query moved to the single domain
by `keySwap`. -/
noncomputable def honestRunSingle (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (key : Key) (w : ShardWitness Goldilocks) (P : Profile) (W : ℕ)
    (GM : DomainSep.KeyedInput → Digest) : OracleComp ByteAns Bool :=
  rename keySwap (honestRunPowUCWith sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks) P (candsOf W)
    GM (fun _ => []) (singleStartState sys T key w GM))

theorem v6SingleInit_exhausted (key : Key) : (v6SingleInit key).exhausted = false := by
  show (observeAll3 (ChallengerState.new (v6Seed key.params))
    [observeNat 3, observeNat 2, .digest key.vkDigest]).exhausted = false
  rw [observeAll3_exhausted]
  rfl

theorem v6SingleInit_output (key : Key) : (v6SingleInit key).output = [] :=
  observeAll3_output_cons _ _ _

/-- The lookup challenges sampled from the start state are those of the honest single run under
every batch-domain oracle `mix GM X`. -/
theorem lookupStateOf_singleStartState (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (key : Key) (w : ShardWitness Goldilocks) (GM X : DomainSep.KeyedInput → Digest) :
    lookupStateOf (challengerOf .v6Batch (mix GM X)) (singleStartState sys T key w GM) =
      honestSingleLookup starkModel sys (Merkle.root (baseHasherOf .v6Batch (mix GM X)))
        (challengerOf .v6Batch (mix GM X)) w (honestShardPolys starkModel sys T w)
        (v6SingleInit key) := by
  rw [baseHasherOf_mix]
  rfl

/-! ## The final theorems -/

/-- **Completeness of compact single proofs, end to end.** Every hypothesis is the decoded key
and its system, a runnable check on the key, the profile, the fixed traces or the one-shard
witness `w`, the definition of a satisfying witness (`ZerosHold`, `Balanced` messages of the batch
of one shard without messages), the commitment of the key to the fixed traces under `GM`, or
`1 ≤ W ≤ p`. The profile is not hiding and not pinned, folds by more than two and has no commit
proof of work. For every `GM`, the honest single run makes at most `runQueries 1 + powQueriesU`
transcript queries and returns `false` with probability at most
`idealUnpinned + (friSamples · 3 · rejE + powFail W queryPowBits) + collisionBound (…)`; on every
transcript oracle `GT` on which it returns `true`, the verifier under `mixS GM GT` accepts the
compact encoding of the honest single proof, made with the search over `W` candidates, with the
encoded claims of the witness. -/
theorem verifyCompactSingleBytes_complete_final {P : Profile}
    (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    (hma : 1 < P.fri.maxLogArity) (hcp : P.fri.commitPowBits = 0)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = P.fri) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hadm : P.statementAdmitted sys w.claims #[] = true)
    (hwire : shardWitnessWireOk w = true) (hcw : claimsWireOkB w.claims = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunSingle sys T key w P W GM).QueryBound
        (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      prob (fun b _ => b = false) (honestRunSingle sys T key w P W GM) [] ≤
        idealUnpinned sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks) +
          ((friSamples true P.fri (starkShape sys 3 w.active w.logDegrees) : ℝ) * (3 * rejE) +
            powFail W P.fri.queryPowBits) +
          collisionBound
            (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunSingle sys T key w P W GM).run (mixS GM GT) = true →
        P.verifyCompactSingleBytesOf (mixS GM GT) vkBytes (encodeClaims w.claims)
          (encodeCompactV6 (honestCompactSingle P (mixS GM GT) key sys T w
            (fun s b => grindList (challengerOf .v6Single (mixS GM GT)) (candsOf W) 0 s b))) =
            true := by
  set bw : BatchWitness Goldilocks := ⟨#[w], #[]⟩ with hbw
  have hfri' : sys.fri = P.fri := of_decide_eq_true hfri
  have hma' : P.multiArity = true := by simp [Profile.multiArity, hma]
  have hone : ∀ h < bw.shards.size, h = 0 := fun h hh => by
    have : h < 1 := hh
    omega
  have hw1 : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true := fun h hh => by
    rw [hone h hh]; exact hw
  have hpcs1 : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true := fun h hh => by
    rw [hone h hh]; exact hpcs
  have hs₀ : (singleStartState sys T key w GM).exhausted = false := by
    unfold singleStartState
    rw [observeAll3_exhausted]
    exact v6SingleInit_exhausted key
  have hs₀o : (singleStartState sys T key w GM).output = [] :=
    observeAll3_output_nil _ _ (v6SingleInit_output key)
  obtain ⟨hQ, hprob, hend⟩ := honestRunPowUCWith_end sys T bw P W hW GM (fun _ => [])
    (singleStartState sys T key w GM) hs₀ hs₀o (tagSep_le_one _ (le_refl 1)) hrank hT hcommit hw1
    hpcs1
  rw [hma'] at hQ hprob
  refine ⟨QueryBound.rename keySwap hQ, ?_, fun GT hrun => ?_⟩
  · rw [show prob (fun b _ => b = false) (honestRunSingle sys T key w P W GM) [] =
        prob (fun b _ => b = false) (honestRunPowUCWith sys T bw P (candsOf W) GM (fun _ => [])
          (singleStartState sys T key w GM)) [] from prob_rename_keySwap (fun b => b = false) _]
    refine le_of_le_of_eq hprob ?_
    have hcost : powCostU sys bw W true =
        (friSamples true P.fri (starkShape sys 3 w.active w.logDegrees) : ℝ) * (3 * rejE) +
          powFail W P.fri.queryPowBits := by
      unfold powCostU
      rw [Fin.sum_univ_eq_sum_range (fun i => friCost W true sys.fri
        (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
          (bw.shardAt i).active (bw.shardAt i).logDegrees)) bw.shards.size,
        show bw.shards.size = 1 from rfl, Finset.sum_range_one, hfri',
        friCost_of_commitPowBits _ hcp]
      rfl
    rw [hcost]
    rfl
  · have hrun' : (honestRunPowUCWith sys T bw P (candsOf W) GM (fun _ => [])
        (singleStartState sys T key w GM)).run (mix (GM ∘ keySwap) (GT ∘ keySwap)) = true := by
      rw [← run_rename_keySwap_mixS]
      exact hrun
    obtain ⟨hgoodR, hpowR⟩ := hend _ hrun'
    set Gb := mix GM (mix (GM ∘ keySwap) (GT ∘ keySwap)) with hGb
    have h12 := hasher_v6Single_mixS GM GT (mix (GM ∘ keySwap) (GT ∘ keySwap))
    have h3 := challengerOf_v6Single_mixS' GM GT
    rw [honestCompactSingle_eq_batch P h12.1 h12.2 h3, h3]
    have hlk := lookupStateOf_singleStartState sys T key w GM (mix (GM ∘ keySwap) (GT ∘ keySwap))
    have hden : BatchDenominatorsOk starkModel sys T bw
        (starkModel.ext.toModel
          (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).1)
        (starkModel.ext.toModel
          (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).2.1) :=
      hgoodR.1
    have hz : (zetasOf sys T bw (challengerOf .v6Batch Gb)
          (HonestMmcs.pruned (baseHasherOf .v6Batch Gb)).commit (fun _ => [])
          (singleStartState sys T key w GM)).getD 0 0 =
        (zetaOf sys (challengerOf .v6Batch Gb) (HonestMmcs.pruned (baseHasherOf .v6Batch Gb)).commit
          w (honestShardPolys starkModel sys T w)
          (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).2.2
          (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).1
          (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).2.1).1 :=
      rfl
    have hgood : ShardPointsGoodU starkModel sys w
        (starkModel.ext.toModel ((zetasOf sys T bw (challengerOf .v6Batch Gb)
          (HonestMmcs.pruned (baseHasherOf .v6Batch Gb)).commit (fun _ => [])
          (singleStartState sys T key w GM)).getD 0 0)) :=
      hgoodR.2 ⟨0, Nat.zero_lt_one⟩
    have hpow : ShardPowOkAt sys T bw P Gb
        (fun s b => grindList (challengerOf .v6Batch Gb) (candsOf W) 0 s b)
        (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).2.2
        (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).1
        (lookupStateOf (challengerOf .v6Batch Gb) (singleStartState sys T key w GM)).2.1 0 :=
      hpowR 0 Nat.zero_lt_one
    rw [hz, hlk] at hgood
    rw [hlk] at hden hpow
    have hcommitB : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
        else some (Merkle.root (baseHasherOf .v6Batch Gb) (fixedMatsF starkModel sys T))) := by
      rw [hGb, baseHasherOf_mix]
      exact hcommit
    exact verifyCompactSingleBytesOf_complete_pow P h12.1 h12.2 h3 hk hs hfri' hzk hpin hma' T w
      _ (Stark.Admissible.fixedOk_spec hfixed) hrank hT hcommitB (maxLogDegree_le_of_toSystem hs)
      (fun c hc => ⟨lookupsPlain_of_check hplainL c hc, zerosPlain_of_check hplainZ c hc⟩)
      (stage2Width_of_check hwidth) hw hpcs
      (quotientFitsOk_of_decodeKey_unpinned hk hs bw hw1 0 Nat.zero_lt_one) hzeros hbal hcomp
      hwire hcw hpre (fun s => grindCands_zero hW1 Gb s) hadm hden hgood hpow

/-- **Completeness of compact single proofs at `FriParams.compact400KBBalanced`**, for every
profile at those parameters, not hiding and without pinning: the cost of the searches is
`friSamples · 3 · rejE + powFail W 28`. -/
theorem verifyCompactSingleBytes_complete_final_ep1Balanced {P : Profile}
    (hfriP : P.fri = FriParams.compact400KBBalanced) (hzk : P.zk = false)
    (hpin : P.stage1Pinning = false)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.compact400KBBalanced) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hadm : P.statementAdmitted sys w.claims #[] = true)
    (hwire : shardWitnessWireOk w = true) (hcw : claimsWireOkB w.claims = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunSingle sys T key w P W GM).QueryBound
        (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      prob (fun b _ => b = false) (honestRunSingle sys T key w P W GM) [] ≤
        idealUnpinned sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks) +
          ((friSamples true FriParams.compact400KBBalanced
            (starkShape sys 3 w.active w.logDegrees) : ℝ) * (3 * rejE) + powFail W 28) +
          collisionBound
            (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunSingle sys T key w P W GM).run (mixS GM GT) = true →
        P.verifyCompactSingleBytesOf (mixS GM GT) vkBytes (encodeClaims w.claims)
          (encodeCompactV6 (honestCompactSingle P (mixS GM GT) key sys T w
            (fun s b => grindList (challengerOf .v6Single (mixS GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyCompactSingleBytes_complete_final hzk hpin (by rw [hfriP]; decide)
    (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank hplainL hplainZ hwidth T
    hT w hw hpcs hcomp hpre hadm hwire hcw hzeros hbal W hW1 hW GM hcommit
  rw [hfriP] at h
  exact h

/-- **Completeness of compact single proofs at `FriParams.ultraCompact400KBZk`** (non-hiding
shape), for every profile at those parameters, not hiding and without pinning: the cost of the
searches is `friSamples · 3 · rejE + powFail W 30`. -/
theorem verifyCompactSingleBytes_complete_final_ep1UltraZk {P : Profile}
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hzk : P.zk = false)
    (hpin : P.stage1Pinning = false)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.ultraCompact400KBZk) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hadm : P.statementAdmitted sys w.claims #[] = true)
    (hwire : shardWitnessWireOk w = true) (hcw : claimsWireOkB w.claims = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunSingle sys T key w P W GM).QueryBound
        (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      prob (fun b _ => b = false) (honestRunSingle sys T key w P W GM) [] ≤
        idealUnpinned sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks) +
          ((friSamples true FriParams.ultraCompact400KBZk
            (starkShape sys 3 w.active w.logDegrees) : ℝ) * (3 * rejE) + powFail W 30) +
          collisionBound
            (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunSingle sys T key w P W GM).run (mixS GM GT) = true →
        P.verifyCompactSingleBytesOf (mixS GM GT) vkBytes (encodeClaims w.claims)
          (encodeCompactV6 (honestCompactSingle P (mixS GM GT) key sys T w
            (fun s b => grindList (challengerOf .v6Single (mixS GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyCompactSingleBytes_complete_final hzk hpin (by rw [hfriP]; decide)
    (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank hplainL hplainZ hwidth T
    hT w hw hpcs hcomp hpre hadm hwire hcw hzeros hbal W hW1 hW GM hcommit
  rw [hfriP] at h
  exact h

/-- **Completeness of compact single proofs at `FriParams.compact400KBFast`**, for every profile
at those parameters, not hiding and without pinning: the cost of the searches is
`friSamples · 3 · rejE + powFail W 24`. -/
theorem verifyCompactSingleBytes_complete_final_ep1Fast {P : Profile}
    (hfriP : P.fri = FriParams.compact400KBFast) (hzk : P.zk = false)
    (hpin : P.stage1Pinning = false)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.compact400KBFast) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (w : ShardWitness Goldilocks) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hcomp : compactWitnessOk sys w = true)
    (hpre : witnessPreambleChecks P sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) = true)
    (hadm : P.statementAdmitted sys w.claims #[] = true)
    (hwire : shardWitnessWireOk w = true) (hcw : claimsWireOkB w.claims = true)
    (hzeros : ZerosHold starkModel sys T w)
    (hbal : Balanced (honestBatchItems starkModel sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks)))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunSingle sys T key w P W GM).QueryBound
        (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      prob (fun b _ => b = false) (honestRunSingle sys T key w P W GM) [] ≤
        idealUnpinned sys T (⟨#[w], #[]⟩ : BatchWitness Goldilocks) +
          ((friSamples true FriParams.compact400KBFast
            (starkShape sys 3 w.active w.logDegrees) : ℝ) * (3 * rejE) + powFail W 24) +
          collisionBound
            (runQueries 1 + powQueriesU sys (⟨#[w], #[]⟩ : BatchWitness Goldilocks) W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunSingle sys T key w P W GM).run (mixS GM GT) = true →
        P.verifyCompactSingleBytesOf (mixS GM GT) vkBytes (encodeClaims w.claims)
          (encodeCompactV6 (honestCompactSingle P (mixS GM GT) key sys T w
            (fun s b => grindList (challengerOf .v6Single (mixS GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyCompactSingleBytes_complete_final hzk hpin (by rw [hfriP]; decide)
    (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank hplainL hplainZ hwidth T
    hT w hw hpcs hcomp hpre hadm hwire hcw hzeros hbal W hW1 hW GM hcommit
  rw [hfriP] at h
  exact h

end Cryptix.CertiFRI.P3.CompleteSingle
