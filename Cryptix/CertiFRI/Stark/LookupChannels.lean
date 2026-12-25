import Cryptix.CertiFRI.Stark.Statement

/-!
# Table channels and sender-only channels of a key

The lookups of a key are senders, whose multiplicity the weight analysis bounds by
`keyWeight`, or table receivers, whose multiplicity it does not bound: a receiver's
multiplicity is chosen by the prover, and lookup balance fixes only the sum of the
multiplicities of the receivers of a message, in the field.

What integer balance of a batch means therefore depends on the channel:

* on a channel that no receiver of the key sends on (`senderOnlyChan`), every message has
  integer multiplicities that cancel among the senders: the messages pushed on the channel are,
  as a multiset, the messages pulled from it;
* on a channel some receiver sends on (`chanHasReceiver`), the senders' net count of a message
  can be anything a table row accounts for: every message with a nonzero net count is the
  message of some row of some table, and nothing more is fixed.

The channel of a lookup is `lookupChan`: its constant first argument, with the number of its
arguments. Under `balanceKeyOk` every lookup has one, and so does every claim and message of a
batch that passes `statementOk`.

## Contents

* `lookupIsTable`: the lookup is a table receiver of the key: the analysis gives no bound on its
  multiplicity, or a bound above `keyWeight`. It is the classification of the integer balance
  theorems (`keyRecv`, `Proofs/CryptixProofs/CertiFRI/Exec/Stark/BalancePinnedBatch.lean`).
* `chanMatch`: an optional channel is the channel `ch`.
* `chanHasReceiver`, `senderOnlyChan`: some table receiver of the key sends on `ch`; none does.
* `tableChans`, `senderOnlyChans`: the channels of the key (`keyChans`) of each kind.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

variable {F D : Type} [FieldOps F]

/-- **The lookup is a table receiver of the key**: the weight analysis, with the constants of
`unitWeight` and the columns the zeros of the circuit force boolean, gives no bound on its
multiplicity, or a bound above `keyWeight`. -/
def lookupIsTable (sys : System F D) (c : Circuit F) (l : Lookup) : Bool :=
  match (sweepWeight unitWeight (boolZeroCols (· == 1) c.graph) c.graph.nodes).getD
      l.multiplicity none with
  | some x => !decide (x ≤ keyWeight sys)
  | none => true

/-- The optional channel `lc` is the channel `ch`: same tag and same arity. -/
def chanMatch (lc : Option (F × Nat)) (ch : F × Nat) : Bool :=
  match lc with
  | some c => (c.1 == ch.1) && (c.2 == ch.2)
  | none => false

/-- **Some table receiver of the key sends on the channel `ch`**: a lookup of a circuit of the
key that is a table receiver (`lookupIsTable`) and whose channel (`lookupChan`) is `ch`. -/
def chanHasReceiver (sys : System F D) (ch : F × Nat) : Bool :=
  sys.circuits.any fun c =>
    c.graph.lookups.any fun l => lookupIsTable sys c l && chanMatch (lookupChan c.graph.nodes l) ch

/-- **No table receiver of the key sends on the channel `ch`**: the messages on `ch` have
multiplicities bounded by the analysis (lookups) or `±1` (claims and batch messages). -/
def senderOnlyChan (sys : System F D) (ch : F × Nat) : Bool :=
  !chanHasReceiver sys ch

/-- The channels of the key on which some table receiver sends. -/
def tableChans (sys : System F D) : List (F × Nat) :=
  (keyChans sys).filter (chanHasReceiver sys)

/-- The channels of the key on which no table receiver sends. -/
def senderOnlyChans (sys : System F D) : List (F × Nat) :=
  (keyChans sys).filter (senderOnlyChan sys)

end Cryptix.CertiFRI.Stark.Model
