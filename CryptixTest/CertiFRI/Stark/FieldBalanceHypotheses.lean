import CryptixTest.CertiFRI.Stark.StatementHypotheses
import Cryptix.CertiFRI.Stark.BalanceField
import Cryptix.CertiFRI.Stark.PrefixChannels
import Cryptix.CertiFRI.Stark.StatementExact

/-!
# The hypotheses of the field-balance soundness theorems on a real batch

`verifyBytesPinned_soundness_v6_569_keyed_checked_field` and its plain form
(`Proofs/CryptixProofs/CertiFRI/P3/VerifyBytesPinnedKeyedField.lean`) have the hypotheses of the keyed
theorems without the channel check `balanceKeyOk` and without `P.statementChecks`. Their counting
corollaries (`FieldWitness.tableBalanceFp`, `FieldWitness.intBalancedTrim`) add the weight check
`balanceKeyOk'` and `messagesUnitOk` of the batch messages. This file evaluates each of them on
the honest fixture `pinned_three_shard`, with the definitions of
`CryptixTest/CertiFRI/Stark/StatementHypotheses.lean`, and the prefix-channel checks of
`Cryptix/CertiFRI/Stark/PrefixChannels.lean`.
-/

namespace CryptixTest.CertiFRI.Stark.FieldBalanceHypotheses

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6Bytes CryptixTest.CertiFRI.Stark.StatementHypotheses
open Cryptix.CertiFRI.Stark.KeyChecks (keyWith fixedTraceOk)

/-- The profile of the field-balance theorems: that of the fixture, statement checks off. -/
def profileField : Profile := profileOf multiCircuitFri pinnedThreeShard true

/-- Every hypothesis of the keyed field-balance theorems (checked and plain), with its value on
the fixture, under the profile with the statement checks off. -/
def hypotheses : List (String × Bool) :=
  [ ("k₀.wireOk", k₀.wireOk),
    ("(keyWith k₀ default).check", (keyWith k₀ default).check),
    ("(keyWith k₀ default).toPinnedSystem = some sys",
      ((keyWith k₀ default).toPinnedSystem).isSome),
    ("fixedTraceOk sys T", fixedTraceOk sys T),
    ("sys.admissible", sys.admissible),
    ("Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys",
      Admissible.pinningOk Goldilocks.order 3 5 profileField.bounds sys),
    ("Admissible.mainWidthOk sys", Admissible.mainWidthOk sys),
    ("P.multiArity = false", profileField.multiArity == false),
    ("P.fri.logBlowup = 2", profileField.fri.logBlowup == 2),
    ("128 ≤ P.fri.numQueries", decide (128 ≤ profileField.fri.numQueries)),
    ("P.fri.queryPowBits = 20", profileField.fri.queryPowBits == 20),
    ("P.fri.commitPowBits ≤ 64", decide (profileField.fri.commitPowBits ≤ 64)),
    ("Admissible.constraintsPlainOk sys (plain form)", Admissible.constraintsPlainOk sys),
    ("P.verifyBytesPinned accepts the fixture",
      profileField.verifyBytesPinned pinnedThreeShard.system pinnedThreeShard.claims
        (messagesOf pinnedThreeShard) pinnedThreeShard.proof) ]

/-- The hypotheses of the counting corollaries. -/
def countHypotheses : List (String × Bool) :=
  [ ("balanceKeyOk' Goldilocks.order P.bounds sys",
      Model.balanceKeyOk' Goldilocks.order profileField.bounds sys),
    ("messagesUnitOk messages", Model.messagesUnitOk messages) ]

#guard profileField.statementChecks == false
#guard hypotheses.all (·.2)
#guard countHypotheses.all (·.2)

-- The field theorems need neither check below; on this fixture they hold as well, so the integer
-- theorems apply too and `BatchStatementHoldsField.toInt` relates the two conclusions.
#guard Model.balanceKeyOk Goldilocks.order profile.bounds sys
#guard Model.statementOk sys claims messages

-- `balanceKeyOk` is the channel check and the weight check.
#guard Model.balanceKeyOk Goldilocks.order profile.bounds sys ==
  (Model.systemArityOk (Model.keyChans sys) sys &&
    Model.balanceKeyOk' Goldilocks.order profile.bounds sys)

-- A message of multiplicity `2` fails `messagesUnitOk`.
#guard !Model.messagesUnitOk
  (messages.push { multiplicity := g 2, args := #[g 1] })

-- Prefix channels of length one are the channels of `keyChans`; the fixture's key passes both.
#guard Model.prefixChansOk 1 sys
#guard (Model.prefixChans 1 sys).length == (Model.keyChans sys).length
#guard Model.dynamicLookups 1 sys == 0

-- The exact-signature checks: every lookup, claim and message of the fixture is separated from
-- the signatures of other arities, so `FieldWitness.tableBalanceExact` gives exact table balance.
#guard Model.exactKeyOk sys
#guard Model.statementExactOk sys claims messages
-- A message of the same tag and another arity, ending in a zero, is not separated from the key.
#guard !Model.statementExactOk sys claims
  (messages.push { multiplicity := g 1, args := Array.push (claims.getD 0 #[]) (g 0) : BatchMessage Goldilocks })

#eval hypotheses ++ countHypotheses

end CryptixTest.CertiFRI.Stark.FieldBalanceHypotheses
