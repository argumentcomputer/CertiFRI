import Cryptix.CertiFRI.Stark.Statement

/-!
# Checks for lookup balance that hold on every key

`balanceKeyOk` (`Cryptix/CertiFRI/Stark/Statement.lean`) asks every lookup of a key to send on a channel
given by a constant first argument, with one arity per channel. Keys whose circuits are grouped
select the tag and the function index of a lookup by columns, and use one tag at many arities:
they fail it, although their lookups balance. The checks of this file make no demand on the
channels.

* `messagesUnitOk`: every message of the batch is pushed (`1`) or pulled (`-1`) once. It is the
  part of `statementOk` that does not read the channels of the key.
* `balanceKeyOk'`: the weight part of `balanceKeyOk`: the senders of a batch within the bounds
  carry a total weight below the characteristic.

What they give, proved in `Proofs/CryptixProofs/CertiFRI/Exec/Stark/StatementField.lean`: balance in the
field becomes, for every fingerprint polynomial, cancellation of the integer net count of the
senders against the sum, in the field, of the multiplicities of the table receivers; equivalently,
the same for the messages up to trailing zeros.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

variable {F D : Type} [FieldOps F]

/-- **Every message of the batch has multiplicity `1` or `-1`.** -/
def messagesUnitOk (messages : Array (BatchMessage F)) : Bool :=
  messages.all fun m => m.multiplicity == 1 || m.multiplicity == -1

/-- **The weight check on a key**, for size bounds `B` and a characteristic `p`: at most
`B.shards * B.claims` claims of weight one, at most `B.lookupRows` lookup messages of the
traces, each of weight at most `keyWeight`, and at most `B.messages` messages of weight one,
carry a total weight below `p`. It is `balanceKeyOk` without its channel part
(`balanceKeyOk_eq`). -/
def balanceKeyOk' (p : Nat) (B : BatchBounds) (sys : System F D) : Bool :=
  decide (B.shards * B.claims + B.lookupRows * keyWeight sys + B.messages < p)

/-- `balanceKeyOk` is the channel check and the weight check. -/
theorem balanceKeyOk_eq (p : Nat) (B : BatchBounds) (sys : System F D) :
    balanceKeyOk p B sys = (systemArityOk (keyChans sys) sys && balanceKeyOk' p B sys) := rfl

/-- `statementOk` is the channel check of the claims and messages and `messagesUnitOk`. -/
theorem messagesUnitOk_of_statementOk {sys : System F D} {claims : Array (Array F)}
    {messages : Array (BatchMessage F)} (h : statementOk sys claims messages = true) :
    messagesUnitOk messages = true := by
  unfold statementOk at h
  rw [Bool.and_eq_true] at h
  unfold messagesUnitOk
  exact Array.all_eq_true_iff_forall_mem.mpr fun m hm =>
    ((Bool.and_eq_true _ _).mp (Array.all_eq_true_iff_forall_mem.mp h.2 m hm)).2

end Cryptix.CertiFRI.Stark.Model
