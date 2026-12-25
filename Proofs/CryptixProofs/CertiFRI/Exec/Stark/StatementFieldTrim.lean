import CryptixProofs.CertiFRI.Exec.Stark.StatementField
import CryptixProofs.CertiFRI.Exec.Stark.TrailingZeros

/-!
# Integer balance of the lookup messages of a batch, up to trailing zeros

The fingerprint polynomial of a message identifies it up to trailing zeros
(`hornerPoly_eq_iff_trimZeros_eq`). Counting by fingerprint polynomial
(`FieldWitness.tableBalanceFp`) is therefore counting the messages with their trailing zeros
dropped (`trimZeros`). This file states it in that form, for every key: under the weight check
`balanceKeyOk'` and unit batch messages (`messagesUnitOk`), with no check on the channels,

* the senders have an integer lift `S` within `balanceWeight B sys`;
* every trimmed message the senders send with a nonzero net count is the trimmed message of a
  table receiver, and the receivers of one trimmed message have multiplicities summing to minus
  the image of its net count (`TableBalanceBy trimZeros`);
* there are integers `R` for the receivers, summing over the receivers of each trimmed message
  to the sum of their multiplicities, such that the trimmed senders followed by `R` are balanced
  message by message over the integers: the multiset of the trimmed messages sent is the
  multiset of the trimmed messages received, counted through `R`. Only the sum of `R` over the
  receivers of one trimmed message is fixed, and only its image in the field: a table entry on
  several rows may split its count between them in any way.

A message and the same message followed by zeros are one message here. Keys whose grouped
circuits pad the call of a short function with zeros up to the arity of the group rely on it.

## Contents

* `FieldWitness.intBalancedTrim`, `FieldWitnessPlain.intBalancedTrim`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

/-- **Integer balance up to trailing zeros, for every key.** For a field witness, with the weight
check and unit batch messages: the senders have an integer lift `S` within `balanceWeight B sys`,
table balance holds for the trimmed messages, and there are integers `R` for the receivers with
which the trimmed messages sent and received are equal multisets. -/
theorem FieldWitness.intBalancedTrim {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hW : balanceKeyOk' char B sys = true)
    (hu : messagesUnitOk pre.messages = true) :
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy trimZeros S
        (receiversOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p))) ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).map (fun t => trimZeros t.2) ∧
      (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).filter fun t => trimZeros t.2 = m).map Prod.fst).sum) ∧
      IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
      sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
        receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) := by
  obtain ⟨S, hS, hWS, htab⟩ := h.tableBalanceFp hW hu
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced_trim
  exact ⟨S, R, hS, hWS, htab.trimZeros_of_hornerPoly, hR, hsum, hint, hsent⟩

/-- **Integer balance up to trailing zeros, plain statement.** As
`FieldWitness.intBalancedTrim`. -/
theorem FieldWitnessPlain.intBalancedTrim {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} {w : Selection (K := K) sys}
    (h : FieldWitnessPlain M sys T B pre w) (hW : balanceKeyOk' char B sys = true)
    (hu : messagesUnitOk pre.messages = true) :
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre w) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy trimZeros S (receiversOf (batchItemsJT M sys (keyRecv sys) pre w)) ∧
      R.map Prod.snd =
        (receiversOf (batchItemsJT M sys (keyRecv sys) pre w)).map (fun t => trimZeros t.2) ∧
      (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
        w)).filter fun t => trimZeros t.2 = m).map Prod.fst).sum) ∧
      IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
      sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
        receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) := by
  obtain ⟨S, hS, hWS, htab⟩ := h.tableBalanceFp hW hu
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced_trim
  exact ⟨S, R, hS, hWS, htab.trimZeros_of_hornerPoly, hR, hsum, hint, hsent⟩

end Cryptix.CertiFRI.Exec.Stark
