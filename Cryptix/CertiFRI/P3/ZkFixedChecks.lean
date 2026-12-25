import Cryptix.CertiFRI.P3.ZkConcreteChecks
import Cryptix.CertiFRI.P3.FixedKeygen

/-!
# Runnable checks of the fixed batch of a hiding key

The fixed commitment of a hiding key holds one matrix per circuit with a fixed trace, in the
order of the circuits (`preSlots`). The verifier reads the opened fixed trace of circuit `ci` at
the slot `preprocessedIndices[ci]` of the proof's opened values; the honest prover puts it at the
rank of `ci` among the circuits with a fixed trace. `slotsB` checks that the slots are these
ranks.

Matrix `j` of the fixed batch is the extension of the interpolants of the columns of the fixed
trace of circuit `ci = preSlots[j]`, on the trace domain of `2 ^ k` rows: `k` the log trace height
of `ci` when it is active, `log₂` of its fixed height otherwise (`fixK`). Row `rr` holds their
values at the point `s · ω ^ rev(rr)` of the coset of the matrix's height in the first domain,
the point `cosetShift * domainPoint N (N - h) rr` at which the verifier reads row `rr` of a
matrix of log height `h` (`fixRow`, by the Lagrange formula). `fixLayB` checks the matrices `ms`
row by row against `fixRow`, and their heights against the log degrees of the claims.

Nothing is proved here; the soundness of the checks is in
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfKeyOk3.lean`.
-/

namespace Cryptix.CertiFRI.P3.ZkFixedChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks
open Cryptix.CertiFRI.P3.FixedKeygen

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The circuits with a fixed trace, in order. -/
def preSlots : List Nat :=
  (List.range sys.circuits.size).filter fun ci => (sys.preprocessedIndices.getD ci none).isSome

/-- **The slot of every circuit with a fixed trace is its rank among them.** -/
def slotsB : Bool :=
  (preSlots sys).zipIdx.all fun p => sys.preprocessedIndices.getD p.1 none == some p.2

/-- Circuit `ci` is active. -/
def isAct (ci : Nat) : Bool :=
  decide ((activeIndices active).idxOf ci < nAct active) && active.getD ci false

/-- The log size of the trace domain of the fixed trace of circuit `ci`. -/
def fixK (ci : Nat) : Nat :=
  if isAct active ci then ld.getD ((activeIndices active).idxOf ci) 0
  else Nat.log2 (sys.circuits.getD ci default).preprocessedHeight

/-- Row `rr` of the extension of the fixed trace `T` of circuit `ci` on a matrix of log height
`h`: the values of the interpolants of its columns at the point of row `rr`. -/
def fixRow (T : FixedTrace Goldilocks) (ci h rr : Nat) : Array Goldilocks :=
  let k := fixK sys active ld ci
  let N := logMax sys active ld
  Array.ofFn (n := (sys.circuits.getD ci default).preprocessedWidth) fun col =>
    lagrangeEval (2 ^ k) (tracePoint k) (fun r => ((fixedRows T ci).getD r #[]).getD col.val 0)
      (TwoAdicOps.cosetShift * domainPoint (F := Goldilocks) N (N - h) rr)

/-- The empty matrix. -/
def noMat : RowsMatrix Goldilocks := ⟨0, 0, fun _ => #[]⟩

/-- **The matrices `ms` are the fixed batch of the extensions of `T`**: one per matrix of the
fixed claims, at the log height of the claims, every row that of `fixRow`. -/
def fixLayB (T : FixedTrace Goldilocks) (ms : List (RowsMatrix Goldilocks)) : Bool :=
  let ds := (logDegs sys active ld).getD 3 []
  ms.length == ds.length && (List.range ds.length).all fun j =>
    let m := ms.getD j noMat
    m.logHeight == hgt sys active ld 3 j &&
      (List.range (2 ^ m.logHeight)).all fun rr =>
        m.row rr == fixRow sys active ld T ((preSlots sys).getD j 0) m.logHeight rr

end Cryptix.CertiFRI.P3.ZkFixedChecks
