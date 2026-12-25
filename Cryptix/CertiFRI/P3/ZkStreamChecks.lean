import Cryptix.CertiFRI.P3.ZkConcreteChecks

/-!
# Runnable conditions on the FRI query structure of a hiding key

The good-record condition of the per-circuit concrete theorem
(`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofStreamKeyTPer.lean`) reads the key's layers `k_h`
(largest first), its folding schedule `a_0, a_1, …` and its number of queries `q` through:

* `q ≥ 2`;
* the floor at every layer, `q · 2 ^ max a_0 1 + 2 · 3 ≤ 2 ^ k_h`, with the first log arity;
* the degree of every roll-in, `(2 · 2 ^ k_{k+1} - 2) · 2 ^ (a_0 + ⋯ + a_k) < 2 · 2 ^ k_0 - 1`
  for the layers `k + 1` past the first: the reduced opening of layer `k + 1`, folded back to
  the first layer, stays below the degree of the first layer's codeword.

`streamKeyB` is their conjunction, and `streamKeyBytes` runs it on a hiding key and a single
proof. Nothing is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkConcreteChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The floor at every layer, with the first log arity. -/
def floorB : Bool :=
  (List.range ((layers active ld).length - 1 + 1)).all fun h =>
    decide (sys.fri.numQueries * 2 ^ max ((sched sys active ld).getD 0 1) 1 + 2 * 3 ≤
      2 ^ (layers active ld).getD h 0)

/-- The degree of the roll-in of every layer past the first, at the first layer. -/
def rollDegB : Bool :=
  (List.range ((layers active ld).length - 1)).all fun k =>
    decide ((2 * 2 ^ (layers active ld).getD (k + 1) 0 - 1 - 1) *
        2 ^ cumLogArity (sched sys active ld) (k + 1) <
      2 * 2 ^ (layers active ld).getD 0 0 - 1)

/-- **The runnable conditions on the query structure.** -/
def streamKeyB : Bool :=
  decide (2 ≤ sys.fri.numQueries) && (floorB sys active ld && rollDegB sys active ld)

/-- `streamKeyB` on a hiding key and a single proof, if both decode. -/
def streamKeyBytes (vk proof : ByteArray) : Bool :=
  match decodeZkKey vk, decodeZkSingle proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => streamKeyB sys p.active p.logDegrees
    | none => false
  | _, _ => false

end Cryptix.CertiFRI.P3.ZkConcreteChecks
