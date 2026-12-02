import CertiFriTest.Stark.V6Bytes
import CertiFri.Stark.ConstraintsPlain
import CertiFriP3.FixedKeygen

/-!
# The hypotheses of the keyed pinned soundness theorem on a real batch

`verifyBytesPinned_soundness_v6_569_keyed_checked`
(`Proofs/CertiFriProofs/P3/VerifyBytesPinnedKeyedChecked.lean`) bounds the probability that the
pinned byte-level verifier accepts, for the key `keyWith k₀ d` generated from fixed traces `T`,
a batch whose statement does not hold. Every hypothesis of the theorem on the key, the fixed
traces and the profile is a `Bool` check or a decidable proposition. This file evaluates each of
them on the honest fixture `pinned_three_shard` (`CertiFriTest/Stark/V6Bytes.lean`): two circuits,
the second with a fixed table of four rows `(i, i ^ 2)`, `i = 1, …, 4`, proved in three shards.

* `k₀` is the decoded key of the fixture. `keyWith k₀ d` replaces its commitment by the single
  root `d`; the fixture's key has a single root, so `keyWith k₀ d₀ = k₀` for its own root `d₀`.
* The profile is `profileOf multiCircuitFri pinnedThreeShard true` with the statement checks on.
* The claims and messages of the statement are the fixture's own.

The shape check of fixed traces, `fixedTraceOk`, is defined in the proofs package
(`Proofs/CertiFriProofs/Exec/Stark/FixedKey.lean`), which this package cannot import:
`fixedTraceOkExec` below is a copy of its definition, specialised to Goldilocks.

The commitment of the key is also recomputed from `T` (`FixedKeygen.fixedRoot`), and the zeros of
every circuit are checked to be plain (`Admissible.constraintsPlainOk`).
-/

namespace CertiFriTest.Stark.StatementHypotheses

open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire
open CertiFriTest.Stark.V6Bytes

/-! ## Copies of the definitions of the proofs package -/

/-- `ByteLinkPinnedFixed.keyWith`: the key template `k₀` with the commitment `d`. -/
def keyWith (k₀ : Key) (d : Digest) : Key :=
  { k₀ with preprocessedCommit := some #[d] }

/-- The rows of the fixed trace of circuit `ci` (`Exec.Stark.fixedRows`). -/
def fixedRowsExec (T : Array (Array (Array Goldilocks))) (ci : Nat) : Array (Array Goldilocks) :=
  T.getD ci #[]

/-- `Exec.Stark.fixedTraceOk` at Goldilocks: one fixed trace per circuit; a circuit has a
non-empty one exactly when it has a position under the commitment, and then it has
`preprocessedHeight` rows, a power of two whose coset, blown up, exists in the field, each of
`preprocessedWidth` entries. -/
def fixedTraceOkExec {D : Type} (sys : System Goldilocks D)
    (T : Array (Array (Array Goldilocks))) : Bool :=
  T.size == sys.circuits.size
    && decide (sys.preprocessedIndices.size ≤ sys.circuits.size)
    && (List.range sys.circuits.size).all fun ci =>
      if (sys.preprocessedIndices.getD ci none).isSome then
        (sys.circuits.getD ci default).preprocessedHeight ==
            2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight
          && decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight +
              sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
          && (fixedRowsExec T ci).size == (sys.circuits.getD ci default).preprocessedHeight
          && (fixedRowsExec T ci).all fun row =>
            row.size == (sys.circuits.getD ci default).preprocessedWidth
      else (fixedRowsExec T ci).isEmpty

/-! ## The fixture -/

/-- The profile: that of the fixture, with the statement checks on. -/
def profile : Profile :=
  { profileOf multiCircuitFri pinnedThreeShard true with statementChecks := true }

/-- The decoded key of the fixture. -/
def k₀ : Key := (decodeKey pinnedThreeShard.system).get!

/-- The pinned system of the template with the default commitment. -/
def sys : System Goldilocks Digest :=
  ((keyWith k₀ default).toPinnedSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := multiCircuitFri, maxLogDegree := 0 }

/-- A Goldilocks element. -/
def g (n : Nat) : Goldilocks := Goldilocks.ofNat n

/-- Fixed traces with no trace for the first circuit and the rows `rows` for the second. -/
def table (rows : List (Nat × Nat)) : Array (Array (Array Goldilocks)) :=
  #[#[], (rows.map fun r => #[g r.1, g r.2]).toArray]

/-- The fixed traces: none for the first circuit, the table `(i, i ^ 2)` for the second. -/
def T : Array (Array (Array Goldilocks)) :=
  table [(1, 1), (2, 4), (3, 9), (4, 16)]

/-- The claims of the fixture. -/
def claims : Array (Array Goldilocks) := (decodeClaims pinnedThreeShard.claims).get!

/-- The messages of the fixture. -/
def messages : Array (BatchMessage Goldilocks) :=
  (decodeMessages (messagesOf pinnedThreeShard)).get!

/-- The root the fixture's key commits to. -/
def keyRoot : Option Digest :=
  k₀.preprocessedCommit.bind fun cap => cap[0]?

/-- Every hypothesis of the keyed theorem, with its value on the fixture. -/
def hypotheses : List (String × Bool) :=
  [ ("k₀.wireOk", k₀.wireOk),
    ("(keyWith k₀ default).check", (keyWith k₀ default).check),
    ("(keyWith k₀ default).toPinnedSystem = some sys",
      ((keyWith k₀ default).toPinnedSystem).isSome),
    ("fixedTraceOk sys T", fixedTraceOkExec sys T),
    ("sys.admissible", sys.admissible),
    ("Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys",
      Admissible.pinningOk Goldilocks.order 3 5 profile.bounds sys),
    ("Admissible.mainWidthOk sys", Admissible.mainWidthOk sys),
    ("balanceKeyOk Goldilocks.order P.bounds sys",
      Model.balanceKeyOk Goldilocks.order profile.bounds sys),
    ("Model.statementOk sys claims messages", Model.statementOk sys claims messages),
    ("P.multiArity = false", profile.multiArity == false),
    ("P.fri.logBlowup = 2", profile.fri.logBlowup == 2),
    ("128 ≤ P.fri.numQueries", decide (128 ≤ profile.fri.numQueries)),
    ("P.fri.queryPowBits = 20", profile.fri.queryPowBits == 20),
    ("P.fri.commitPowBits ≤ 64", decide (profile.fri.commitPowBits ≤ 64)),
    ("P.statementChecks", profile.statementChecks),
    ("P.verifyBytesPinned accepts the fixture",
      profile.verifyBytesPinned pinnedThreeShard.system pinnedThreeShard.claims
        (messagesOf pinnedThreeShard) pinnedThreeShard.proof),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk sys),
    ("FixedKeygen.fixedRoot sys T = key root",
      keyRoot == some (FixedKeygen.fixedRoot sys T)) ]

/-! ## The checks -/

-- The decodings succeed, so the definitions above read real values; in particular
-- `(keyWith k₀ default).toPinnedSystem = some sys`, `sys` being defined as its value.
#guard (decodeKey pinnedThreeShard.system).isSome
#guard ((keyWith k₀ default).toPinnedSystem).isSome
#guard (decodeClaims pinnedThreeShard.claims).isSome
#guard (decodeMessages (messagesOf pinnedThreeShard)).isSome

-- The key has a single root, so it is `keyWith k₀ d₀` for its own root `d₀`, and the bytes the
-- verifier reads are those of the generated key.
#guard keyRoot.isSome
#guard keyRoot.map (fun d => (encodeKey (keyWith k₀ d)).data == pinnedThreeShard.system.data) ==
  some true

#guard k₀.wireOk
#guard (keyWith k₀ default).check
#guard fixedTraceOkExec sys T
#guard sys.admissible
#guard Admissible.pinningOk Goldilocks.order 3 5 profile.bounds sys
#guard Admissible.mainWidthOk sys
#guard Model.balanceKeyOk Goldilocks.order profile.bounds sys
#guard Model.statementOk sys claims messages
#guard profile.multiArity == false
#guard profile.fri.logBlowup == 2
#guard 128 ≤ profile.fri.numQueries
#guard profile.fri.queryPowBits == 20
#guard profile.fri.commitPowBits ≤ 64
#guard profile.statementChecks
#guard profile.verifyBytesPinned pinnedThreeShard.system pinnedThreeShard.claims
  (messagesOf pinnedThreeShard) pinnedThreeShard.proof
#guard Admissible.constraintsPlainOk sys
#guard keyRoot == some (FixedKeygen.fixedRoot sys T)

#guard hypotheses.all (·.2)

-- The key has a circuit with a fixed trace: it is covered by the keyed theorem, not by the theorem
-- for keys without fixed traces (`VerifyBytesPinnedNoFixed`).
#guard !sys.preprocessedIndices.all Option.isNone

-- Other fixed traces fail: the wrong table, a missing row, a wrong width, a trace for the first
-- circuit.
#guard keyRoot != some (FixedKeygen.fixedRoot sys (table [(1, 1), (2, 4), (3, 9), (4, 17)]))
#guard !fixedTraceOkExec sys (table [(1, 1), (2, 4), (3, 9)])
#guard !fixedTraceOkExec sys #[#[], #[#[g 1], #[g 2], #[g 3], #[g 4]]]
#guard !fixedTraceOkExec sys #[#[#[g 0]], (table [(1, 1), (2, 4), (3, 9), (4, 16)])[1]!]

#eval hypotheses

end CertiFriTest.Stark.StatementHypotheses
