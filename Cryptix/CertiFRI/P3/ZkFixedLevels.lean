import Cryptix.CertiFRI.P3.ZkConcreteChecks

/-!
# Runnable checks of the levels and the weights of the fixed batch

Matrix `j` of the fixed batch of a hiding key has the log degree `k + 1`, `k` the log trace
height of its circuit when the circuit is active, `log₂` of its fixed height otherwise. The model
rolls layer `h` in at round `h` and nothing past the last layer `R`. `fixAtLayersB` checks that
every matrix of the fixed batch has the log degree of a layer plus one, as the traces of the
active circuits do; with the layers at rounds, no fixed matrix is then opened past round `R`.

The verifier weighs column `col` of the `o`-th opening group of a level by the opening weight `o`
times the column weight `col`; a record of `mo` opening weights and `mw` column weights holds the
weight when `o < mo` and `col < mw`. `coverB sel` checks this for every opening group of a batch
selected by `sel` on the levels `cumLogArity sch j`, `j ≤ |sch|`, of a claim shape; `fixCoverB`
is `coverB` on the fixed batch, `3`.

The soundness of the checks is in `Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfFixWithin.lean`.
Nothing is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkFixedLevels

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks

/-- **Every matrix of the fixed batch has the log degree of a layer plus one.** -/
def fixAtLayersB (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat) :
    Bool :=
  ((logDegs sys active ld).getD 3 []).all fun d => (layers active ld).any fun l => l + 1 == d

/-- **Every opening group of a batch selected by `sel`, on the levels of the schedule `sch` of a
first domain of log size `lg`, has its opening index below `mo` and at most `mw` columns.** -/
def coverB (sel : Nat → Bool) (lb lg : Nat) (sch : List Nat) (sh : ClaimShape) (mw mo : Nat) :
    Bool :=
  (List.range (sch.length + 1)).all fun j =>
    (levelOpenings lb sh lg (cumLogArity sch j)).zipIdx.all fun oo =>
      !sel oo.1.batch || (decide (oo.2 < mo) && decide (oo.1.width ≤ mw))

/-- **`coverB` on the fixed batch.** -/
def fixCoverB (lb lg : Nat) (sch : List Nat) (sh : ClaimShape) (mw mo : Nat) : Bool :=
  coverB (· == 3) lb lg sch sh mw mo

end Cryptix.CertiFRI.P3.ZkFixedLevels
