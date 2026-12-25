import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.Stark.ConstraintsPlain
import Cryptix.CertiFRI.Schedule
import Cryptix.CertiFRI.MultiArity
import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.P3.WireZkSingle

/-!
# Runnable key conditions of the concrete zero-knowledge theorem

`keyOkB sys active logDegrees S P fuel nF` checks, on a hiding system, the activation bitmap and
the log trace heights of a single proof, the conditions of `KeyOk` (in
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofZkConcreteMain.lean`) that read only these and the
numbers `S` (quotient slices), `P` (published sums), `fuel` and `nF` (salted FRI rounds), for the
batch, column layout and fixed traces built from the key (`WholeProofZkKeyData.lean`):

* the shape of the layers: at least two layers, every layer height between `2` and `32`;
* the levels of the layout: every matrix of a circuit at the level of its layer, the mask matrix
  at the level of the last layer, the randomizer at the level of the first;
* the first domain at most `2 ^ 32`, the schedule's arities positive, summing to at most the
  first domain, at least one and at most `nF` rounds, three input batches;
* `P + 1` active circuits, `1 ≤ S`, `fuel < p`;
* for every active circuit: plain zeros and lookups (`circuitZerosPlainOk`,
  `circuitLookupsPlainOk`), room for one extension element per lookup group in the lookup trace,
  and the degree bound of the numerators in `S + 1` trace heights.

The log degrees of the opening claims are those of `openingClaimsZk` on a shard proof with the
key's bitmap and log trace heights and nothing else (`refShard`); they do not depend on the rest.
`keyOkBytes` decodes a key and a proof first. The soundness of the check is
`keyOk_of_keyOkB` in `Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofZkKeyOkB.lean`. Nothing is proved
here.
-/

namespace Cryptix.CertiFRI.P3.ZkConcreteChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- A shard proof with the bitmap and the log trace heights, and nothing else. -/
def refShard : ZkShardProof where
  active := active
  stage1Commit := default
  stage2Commit := default
  quotientCommit := default
  intermediateAccumulators := #[]
  logDegrees := ld
  quotientOpened := #[]
  preprocessedOpened := #[]
  stage1Opened := #[]
  stage2Opened := #[]
  openingProof := ⟨#[], #[], #[], #[], #[], 0⟩

/-- The log degrees of the opening claims, batch by batch. -/
def logDegs : List (List Nat) :=
  (openingClaimsZk sys (refShard active ld) GoldilocksExt3.zero).toList.map fun c =>
    c.matrices.toList.map (·.logDegree)

/-- The log height of the first domain. -/
def logMax : Nat :=
  ((logDegs sys active ld).flatten.map (· + sys.fri.logBlowup)).foldr max 0

/-- The folding schedule. -/
def sched : List Nat :=
  foldSchedule
    (((logDegs sys active ld).flatten.map (· + sys.fri.logBlowup)).foldr insertDesc [])
    sys.fri.logFinalHeight sys.fri.maxLogArity

/-- The number of active circuits. -/
def nAct : Nat := (activeIndices active).length

/-- The layers: the distinct log trace heights of the active circuits, largest first. -/
def layers : List Nat :=
  ((List.range (nAct active)).map fun c => ld.getD c 0).foldr insertDesc []

/-- The log height of matrix `j` of input batch `b`. -/
def hgt (b j : Nat) : Nat := ((logDegs sys active ld).getD b []).getD j 0 + sys.fri.logBlowup

/-- The level of layer `h`. -/
def lvlAt (h : Nat) : Nat :=
  logMax sys active ld - ((layers active ld).getD h 0 + 1 + sys.fri.logBlowup)

/-- The layer of circuit `c`. -/
def layOf (c : Nat) : Nat :=
  min ((layers active ld).idxOf (ld.getD c 0)) ((layers active ld).length - 1)

/-- Every layer height is between `2` and `32`, and there is a layer. -/
def shapeB : Bool :=
  !(layers active ld).isEmpty && (layers active ld).all fun k => decide (2 ≤ k) && decide (k ≤ 32)

/-- Every matrix sits at the level of its layer. -/
def levelsB : Bool :=
  (List.finRange (nAct active)).all (fun c =>
      lvlAt sys active ld (layOf active ld c) == logMax sys active ld - hgt sys active ld 0 c &&
      lvlAt sys active ld (layOf active ld c) == logMax sys active ld - hgt sys active ld 1 c &&
      lvlAt sys active ld (layOf active ld c) == logMax sys active ld - hgt sys active ld 2 c) &&
    (!decide (nAct active < ((logDegs sys active ld).getD 1 []).length) ||
      lvlAt sys active ld ((layers active ld).length - 1) ==
        logMax sys active ld - hgt sys active ld 1 (nAct active)) &&
    lvlAt sys active ld 0 == logMax sys active ld - hgt sys active ld 2 (nAct active)

/-- The circuit of the `c`-th active circuit. -/
def circAt (c : Nat) : Circuit Goldilocks :=
  sys.circuits.getD ((activeIndices active).getD c 0) default

/-- The conditions on circuit `c`, of log trace height `k`, with `S` quotient slices. -/
def circB (S c : Nat) : Bool :=
  let ci := circAt sys active c
  let k := ld.getD c 0
  let km := (layers active ld).getD ((layers active ld).length - 1) 0
  Admissible.circuitZerosPlainOk ci && Admissible.circuitLookupsPlainOk ci &&
    decide (lookupGroups ci.graph.lookups.size ci.lookupGroupSize * 3 ≤ ci.stage2Width) &&
    decide ((max ci.lookupGroupSize 1 + 1) *
      max (Admissible.maxNodeDeg (2 * 2 ^ k - 1) (2 ^ k - 1) ci.graph.nodes)
        (max (2 * 2 ^ k - 1) (2 ^ k - 1 + (2 * 2 ^ km - 1))) < (S + 1) * 2 ^ k)

/-- **The runnable key conditions.** -/
def keyOkB (S P fuel nF : Nat) : Bool :=
  shapeB active ld &&
    (levelsB sys active ld &&
    (decide (0 < (layers active ld).length - 1) &&
    (decide (1 ≤ S) &&
    (decide (P + 1 = nAct active) &&
    (decide (logMax sys active ld ≤ 32) &&
    (decide ((sched sys active ld).sum ≤ logMax sys active ld) &&
    ((sched sys active ld).all (fun a => decide (0 < a)) &&
    (decide (1 ≤ (sched sys active ld).length) &&
    (decide ((sched sys active ld).length ≤ nF) &&
    (!((logDegs sys active ld).getD 0 []).isEmpty &&
    (!((logDegs sys active ld).getD 1 []).isEmpty &&
    (!((logDegs sys active ld).getD 2 []).isEmpty &&
    (decide (fuel < Goldilocks.order) &&
    (List.range (nAct active)).all (circB sys active ld S))))))))))))))

/-- `keyOkB` on a hiding key and a single proof, if both decode. -/
def keyOkBytes (vk proof : ByteArray) (S P fuel nF : Nat) : Bool :=
  match decodeZkKey vk, decodeZkSingle proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => keyOkB sys p.active p.logDegrees S P fuel nF
    | none => false
  | _, _ => false


/-- The conditions on every circuit of the system that do not read the trace heights: plain
zeros and lookups, and room for the lookup groups in the lookup trace. -/
def circuitsB : Bool :=
  sys.circuits.all fun ci =>
    Admissible.circuitZerosPlainOk ci && Admissible.circuitLookupsPlainOk ci &&
      decide (lookupGroups ci.graph.lookups.size ci.lookupGroupSize * 3 ≤ ci.stage2Width)

end Cryptix.CertiFRI.P3.ZkConcreteChecks
