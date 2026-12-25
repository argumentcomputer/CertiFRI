import CryptixProofs.CertiFRI.P3.CompleteFinalProfiles
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# The final completeness theorem at the fast `EP1` profile

`verifyBytes_complete_final_ep1Fast`: `verifyBytes_complete_final_oneShard` at
`FriParams.compact400KBFast` (`logBlowup 4`, `62` queries, query proof of work `24`, arity up to
`8`), the parameters of `verifyBytes_oneShard_soundness_ep1Fast_keyed`, with the cost of the
searches `friSamples · 3 · rejE + powFail W 24`.
-/

namespace Cryptix.CertiFRI.P3.CompleteFinal

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunPow Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound GoldilocksExt3 PowSearch
  PowProgram HonestRunIdeal

/-- The fast `EP1` profile of one shard: `FriParams.compact400KBFast`, `L = 8`. -/
def ep1FastProfile (B : BatchBounds) (reject : Bool) : Profile :=
  oneShardProfile FriParams.compact400KBFast 8 B reject

/-- **Completeness at the fast `EP1` profile of one shard**, with the cost of the searches
`friSamples · 3 · rejE + powFail W 24`. -/
theorem verifyBytes_complete_final_ep1Fast (B : BatchBounds) (reject : Bool)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.compact400KBFast) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks (ep1FastProfile B reject) sys bw = true)
    (hadm : Model.statementOk sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false)
          (honestRunPowUC sys T key bw (ep1FastProfile B reject) (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true FriParams.compact400KBFast (starkShape sys 3
            (bw.shardAt 0).active (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) +
            powFail W 24) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw (ep1FastProfile B reject) (candsOf W) GM).run GT =
          true →
        (ep1FastProfile B reject).verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU (ep1FastProfile B reject) (mix GM GT) key sys T
            bw (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true :=
  verifyBytes_complete_final_oneShard FriParams.compact400KBFast 8 B reject (by decide) rfl
    hk hs hfri hfixed hrank hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire
    hcw hzeros hbal W hW1 hW GM hcommit

end Cryptix.CertiFRI.P3.CompleteFinal
