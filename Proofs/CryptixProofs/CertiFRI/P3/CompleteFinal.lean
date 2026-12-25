import CryptixProofs.CertiFRI.P3.CompleteEndPow
import CryptixProofs.CertiFRI.P3.HonestBytesChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesCompleteChecked

/-!
# Completeness of the byte-level verifiers, with every hypothesis runnable or definitional

`verifyBytesPinned_complete_end_pow` and `verifyBytes_complete_end_pow` (`P3/CompleteEndPow.lean`)
bound the failure of the honest run with its proof-of-work search, but still take, on every
transcript oracle, checks on the honest bytes; `P3/HonestBytesChecks.lean` replaces those by
checks on the witness that read no oracle. Here the two are combined, and every remaining
hypothesis on the key is stated as a `Bool` check:

* the key decodes (`decodeKey vkBytes = some key`) and describes the system `sys`;
* `Bool` checks on the key and the profile: the profile's FRI parameters
  (`decide (sys.fri = P.fri)`), `P.zk = false`, the pinning flag, `Admissible.fixedOk`,
  `rankOk`, `Admissible.lookupsPlainOk`, `Admissible.constraintsPlainOk`, `stage2WidthOk 3`;
  `maxLogDegree ≤ twoAdicity` and the quotient-fit check of every active circuit follow from the
  decoded key (`Key.check`);
* `Bool` checks on the fixed traces (`fixedTraceOk`) and on the witness: a shard at least, the
  shape of every shard (`allShardsOk`, `allPcsShapeOk`/`allPcsShapeOkU`), at most `p` shards
  (`shardCountOk`), the messages on the wire (`messagesWireOkB`), the preamble checks of the
  profile on the witness, the statement checks on its claims and messages, and the wire bounds
  of the honest proof (`honestWireOk`) and of the claims (`claimsWireOkB`);
* the witness satisfies the statement: `ZerosHold` on every shard and `Balanced` messages;
* the commitment of the key to the fixed traces is their Merkle root under `GM` (key
  generation);
* the number `W` of candidates of the witness search satisfies `1 ≤ W ≤ p`. The first candidate
  is `0`, so the search returns `0` at difficulty zero (`grindList_zero`), as the canonical
  witnesses require.

The conclusion, for every Merkle oracle `GM`: the honest run makes at most
`runQueries S + powQueries` transcript queries, returns `false` with probability at most
`idealPinned + powCost + collisionBound (runQueries S + powQueries)` (without pinning:
`idealUnpinned`, `powCostU`, `powQueriesU`), and on every transcript oracle `GT` on which it
returns `true` the verifier under `mix GM GT` accepts the encoded claims of the witness, its
encoded messages and the encoded honest proof.
-/

namespace Cryptix.CertiFRI.P3.CompleteFinal

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunPow Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound GoldilocksExt3 PowSearch
  PowProgram

/-! ## Runnable checks on the witness -/

/-- Every shard of the witness passes the shape check `shardWitnessOk`. -/
def allShardsOk (sys : System Goldilocks Digest) (bw : BatchWitness Goldilocks) : Bool :=
  bw.shards.all (shardWitnessOk sys)

/-- The opening proof under pinning accepts the shape of the claims of every shard. -/
def allPcsShapeOk (sys : System Goldilocks Digest) (bw : BatchWitness Goldilocks) : Bool :=
  bw.shards.all (pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)))

/-- The opening proof without pinning accepts the shape of the claims of every shard. -/
def allPcsShapeOkU (sys : System Goldilocks Digest) (bw : BatchWitness Goldilocks) : Bool :=
  bw.shards.all (pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)))

/-- The batch messages fit the wire format, as a runnable check. -/
def messagesWireOkB (ms : Array (BatchMessage Goldilocks)) : Bool :=
  decide (ms.size < 18446744073709551616) &&
    ms.all fun m => decide (m.args.size < 18446744073709551616)

theorem messagesWireOk_of_messagesWireOkB {ms : Array (BatchMessage Goldilocks)}
    (h : messagesWireOkB ms = true) : MessagesWireOk ms := by
  simp only [messagesWireOkB, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem] at h
  exact h

theorem forall_shardAt_of_all {f : ShardWitness Goldilocks → Bool} {bw : BatchWitness Goldilocks}
    (h : bw.shards.all f = true) : ∀ i < bw.shards.size, f (bw.shardAt i) = true := by
  intro i hi
  rw [shardAt_eq_getElem bw hi]
  exact Array.all_eq_true_iff_forall_mem.mp h _ (Array.getElem_mem hi)

/-! ## Facts of a decoded key -/

theorem twoAdicity_goldilocks : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl

/-- The system of a key with pinning has trace heights within the two-adicity of the field. -/
theorem maxLogDegree_le_of_toPinnedSystem {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toPinnedSystem = some sys) :
    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  have hb : key.buildSystem (twoAdicity - key.params.logBlowup) = some sys := by
    unfold Key.toPinnedSystem at hs
    split at hs
    · exact hs
    · cases hs
  have hmax : sys.maxLogDegree = twoAdicity - key.params.logBlowup := by
    unfold Key.buildSystem at hb
    split_ifs at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨_, -, rfl⟩ := hb
    rfl
  rw [hmax, twoAdicity_goldilocks]
  show 32 - _ ≤ 32
  omega

/-- The system of a key without pinning has trace heights within the two-adicity of the
field. -/
theorem maxLogDegree_le_of_toSystem {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) :
    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  rw [Key.toSystem_maxLogDegree hs, twoAdicity_goldilocks]
  show 31 - _ ≤ 32
  omega

/-! ## The witness search -/

theorem fieldOfNat_zero_goldilocks : (fieldOfNat 0 : Goldilocks) = 0 := by decide

/-- For `1 ≤ W` the first candidate of the search is `0`. -/
theorem candsOf_eq_cons {W : ℕ} (hW : 1 ≤ W) : ∃ cs, candsOf W = 0 :: cs := by
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
  refine ⟨(List.range V).map fun i => (fieldOfNat (i + 1) : Goldilocks), ?_⟩
  rw [candsOf, List.range_succ_eq_map, List.map_cons, List.map_map, fieldOfNat_zero_goldilocks]
  rfl

/-- **The search over `candsOf W` returns `0` at difficulty zero**, for `1 ≤ W`. -/
theorem grindCands_zero {W : ℕ} (hW : 1 ≤ W) (G : DomainSep.KeyedInput → Digest)
    (s : ChallengerState) :
    grindList (challengerOf .v6Batch G) (candsOf W) 0 s 0 = 0 := by
  obtain ⟨cs, hc⟩ := candsOf_eq_cons hW
  rw [hc]
  exact grindList_zero _ cs s

/-! ## The final theorems -/

/-- **Completeness of the pinned byte-level verifier, end to end.** Every hypothesis is the
decoded key and its system, a runnable check on the key, the profile, the fixed traces or the
witness, the definition of a satisfying witness (`ZerosHold`, `Balanced`), the commitment of the
key to the fixed traces under `GM`, or `1 ≤ W ≤ p`. For every `GM`, the honest run with the
search over `W` candidates fails with probability at most
`idealPinned + powCost + collisionBound (runQueries S + powQueries)`, and on every `GT` on which it
succeeds the verifier under `mix GM GT` accepts the honest proof of the witness's claims and
messages. -/
theorem verifyBytesPinned_complete_final (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : decide (sys.fri = P.fri) = true) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOk sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPinnedPreambleChecks P sys bw = true)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunPowC sys T key bw P (candsOf W) GM).QueryBound
        (runQueries bw.shards.size + powQueries sys bw W P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowC sys T key bw P (candsOf W) GM) [] ≤
        idealPinned sys T bw + powCost sys bw W P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueries sys bw W P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowC sys T key bw P (candsOf W) GM).run GT = true →
        P.verifyBytesPinnedOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hfri' : sys.fri = P.fri := of_decide_eq_true hfri
  have hw' := forall_shardAt_of_all hw
  obtain ⟨hQ, hprob, hend⟩ := verifyBytesPinned_complete_end_pow P hk hs hfri' hzk hpin T bw W hW
    (Stark.Admissible.fixedOk_spec hfixed) hrank hT (maxLogDegree_le_of_toPinnedSystem hs)
    (fun c hc => ⟨lookupsPlain_of_check hplainL c hc, zerosPlain_of_check hplainZ c hc⟩)
    (stage2Width_of_check hwidth) (by simpa using hS) hw' (forall_shardAt_of_all hpcs)
    (quotientFitsOk_of_decodeKey hk hs bw hw') hzeros hbal
    (messagesWireOk_of_messagesWireOkB hmw) hcount GM hcommit
  refine ⟨hQ, hprob, fun GT hrun => ?_⟩
  have hg : ∀ s, (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)
      s 0 = 0 := fun s => grindCands_zero hW1 _ s
  have h := hend GT hrun
    (pinnedPreambleChecks_honest P key sys T bw _ _ hfri' hpre hg)
    (statementAdmitted_honest P key sys T bw _ _ hadm)
    (wireOk_honestBytesBatch P _ key T bw _ hwire)
    (claimsWireOk_honest P key sys T bw _ _ hcw)
  rwa [batchClaims_honestBytesBatch] at h

/-- **Completeness of the byte-level verifier without pinning, end to end**, the counterpart of
`verifyBytesPinned_complete_final`: the failure probability is at most
`idealUnpinned + powCostU + collisionBound (runQueries S + powQueriesU)`. -/
theorem verifyBytes_complete_final (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = P.fri) = true) (hzk : P.zk = false)
    (hpin : P.stage1Pinning = false)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks P sys bw = true)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunPowUC sys T key bw P (candsOf W) GM).QueryBound
        (runQueries bw.shards.size + powQueriesU sys bw W P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowUC sys T key bw P (candsOf W) GM) [] ≤
        idealUnpinned sys T bw + powCostU sys bw W P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueriesU sys bw W P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw P (candsOf W) GM).run GT = true →
        P.verifyBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hfri' : sys.fri = P.fri := of_decide_eq_true hfri
  have hw' := forall_shardAt_of_all hw
  obtain ⟨hQ, hprob, hend⟩ := verifyBytes_complete_end_pow P hk hs hfri' hzk T bw W hW
    (Stark.Admissible.fixedOk_spec hfixed) hrank hT (maxLogDegree_le_of_toSystem hs)
    (fun c hc => ⟨lookupsPlain_of_check hplainL c hc, zerosPlain_of_check hplainZ c hc⟩)
    (stage2Width_of_check hwidth) (by simpa using hS) hw' (forall_shardAt_of_all hpcs)
    (quotientFitsOk_of_decodeKey_unpinned hk hs bw hw') hzeros hbal
    (messagesWireOk_of_messagesWireOkB hmw) hcount GM hcommit
  refine ⟨hQ, hprob, fun GT hrun => ?_⟩
  have hg : ∀ s, (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)
      s 0 = 0 := fun s => grindCands_zero hW1 _ s
  have h := hend GT hrun
    (preambleOk_honest P key sys T bw _ _ hfri' hpre hpin hg)
    (statementAdmitted_honestU P key sys T bw _ _ hadm)
    (wireOk_honestBytesBatchU P _ key T bw _ hwire)
    (claimsWireOk_honestU P key sys T bw _ _ hcw)
  rwa [batchClaims_honestBytesBatchU] at h

end Cryptix.CertiFRI.P3.CompleteFinal
