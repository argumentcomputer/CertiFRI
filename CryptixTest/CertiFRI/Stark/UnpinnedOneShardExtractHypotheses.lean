import CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses

/-!
# The hypotheses of the unpinned one-shard knowledge theorems on real proofs

The byte-level knowledge theorems of the verifier without stage-1 pinning for one shard
(`Proofs/CryptixProofs/CertiFRI/P3/VerifyBytesUnpinnedExtract{,Multi,MultiFast,NoFixed,Plain}.lean`) take
the hypotheses of the corresponding soundness theorems; the extractor adds none. This file
evaluates, for each headline knowledge theorem, every one of its hypotheses on the fixtures of
`CryptixTest/CertiFRI/Stark/UnpinnedOneShardHypotheses.lean`:

* `unpinned_one_shard` (binary, key generated from fixed traces):
  `verifyBytes_oneShard_knowledge_v6_569_keyed_field`, `…_keyed_plain_field`,
  `…_keyed_unique`, `…_keyed`;
* `ep1_ultra_one_shard` (`FriParams.ultraCompact400KBZk`, no fixed columns):
  `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field`, `…_noFixed_plain_field`.

The field-level instances they are proved from take, in addition, the height conditions of the
ideal theorems (`sys.maxLogDegree + 2 ≤ 31`, `sys.maxLogDegree + 4 ≤ 31`); the system of an
unpinned key satisfies them (`Key.toSystem_maxLogDegree`), and they are evaluated as well.
-/

namespace CryptixTest.CertiFRI.Stark.UnpinnedOneShardExtractHypotheses

open CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses

/-- The value of the hypothesis named `n` of the binary fixture. -/
def bin (n : String) : Bool := ((binHypotheses ++ binHeights).lookup n).getD false

/-- The value of the hypothesis named `n` of the `EP1` fixture. -/
def ultra (n : String) : Bool := ((ultraHypotheses ++ ultraHeights).lookup n).getD false

/-- The hypotheses of `verifyBytes_oneShard_knowledge_v6_569_keyed_field`. -/
def v6KeyedField : List String :=
  [ "k₀.wireOk", "(keyWith k₀ default).check", "(keyWith k₀ default).toSystem = some sys",
    "fixedTraceOk sys T", "P.bounds.shards = 1", "P.multiArity = false", "P.fri.logBlowup = 2",
    "128 ≤ P.fri.numQueries", "P.fri.queryPowBits = 20", "P.fri.commitPowBits ≤ 64",
    "sys.admissible", "Admissible.numericOk Goldilocks.order 3 5 P.bounds sys" ]

/-- The hypotheses of `verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field`. -/
def v6KeyedPlainField : List String :=
  v6KeyedField ++ ["Admissible.constraintsPlainOk sys (plain forms)"]

/-- The hypotheses of `verifyBytes_oneShard_knowledge_v6_569_keyed_unique` and `…_keyed`. -/
def v6KeyedInt : List String :=
  v6KeyedField ++
    [ "oneShardBalanceKeyOk Goldilocks.order P.bounds sys (integer form)",
      "P.statementChecks (integer form)" ]

/-- The hypotheses of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field`. -/
def ultraNoFixedField : List String :=
  [ "k.wireOk", "k.check", "k.toSystem = some sys", "sys.preprocessedIndices.all Option.isNone",
    "P.bounds.shards = 1", "P.fri = FriParams.ultraCompact400KBZk", "sys.admissible",
    "Admissible.numericOk Goldilocks.order 3 10 P.bounds sys" ]

/-- The hypotheses of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field`. -/
def ultraNoFixedPlainField : List String :=
  ultraNoFixedField ++ ["Admissible.constraintsPlainOk sys (plain form)"]

#guard v6KeyedField.all bin
#guard v6KeyedPlainField.all bin
#guard v6KeyedInt.all bin
#guard ultraNoFixedField.all ultra
#guard ultraNoFixedPlainField.all ultra

-- The height conditions of the field-level instances.
#guard bin "sys.maxLogDegree + 2 ≤ 31"
#guard ultra "sys.maxLogDegree + 4 ≤ 31"

-- The statement checks on the claims and messages, for the integer forms.
#guard bin "Model.statementOk sys claims messages (integer form)"

-- The verifier accepts both fixtures, so each knowledge theorem applies to an accepting run.
#guard bin "P.verifyBytes accepts the fixture"
#guard bin "P.verifyBytes accepts the fixture (statement checks on)"
#guard ultra "P.verifyBytes accepts the fixture"

-- Every listed name is a hypothesis of the fixture file (a misspelled name would read `false`).
#guard (v6KeyedInt ++ v6KeyedPlainField).all fun n => ((binHypotheses ++ binHeights).lookup n).isSome
#guard ultraNoFixedPlainField.all fun n => ((ultraHypotheses ++ ultraHeights).lookup n).isSome

end CryptixTest.CertiFRI.Stark.UnpinnedOneShardExtractHypotheses
