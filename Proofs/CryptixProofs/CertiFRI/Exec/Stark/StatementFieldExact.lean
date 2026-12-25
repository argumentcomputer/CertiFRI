import CryptixProofs.CertiFRI.Exec.Stark.BalanceExact

/-!
# Exact table balance from the field witness

`FieldWitness.tableBalanceFp` counts by fingerprint polynomial, that is by message up to trailing
zeros. When the signatures of the key and of the statement are pairwise separated
(`statementExactOk`, `Cryptix/CertiFRI/Stark/StatementExact.lean`), no two messages of the batch with
different lengths share a fingerprint, and the count is by message: table balance by `id`, the
conclusion of `tableBalance_batchItemsJ_of_checks` under the weight check `balanceKeyOk'` and
`messagesUnitOk` in place of `balanceKeyOk` and `statementOk`.

For a key where only some lookups are separated, `FieldWitness.exactLookup` gives the same per
message of one such lookup.

## Contents

* `FieldWitness.tableBalanceExact`, `FieldWitness.exactLookup`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

omit [DecidableEq K] in
/-- **Exact table balance by message for separated signatures.** -/
theorem FieldWitness.tableBalanceExact {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hW : balanceKeyOk' char B sys = true)
    (hu : messagesUnitOk pre.messages = true)
    (hex : statementExactOk sys (preambleClaims pre) pre.messages = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy id S
        (receiversOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p))) := by
  obtain ⟨S, hS, hWS, htab⟩ := h.tableBalanceFp hW hu
  exact ⟨S, hS, hWS, tableBalanceBy_id_batchItemsJT hex _ _ hS htab⟩

/-- **Exact counts for the messages of a separated lookup.** For a lookup whose signature is
separated from every signature of the key and the statement, a message `m` of that lookup's
shape has the net sender count of its fingerprint, is received if that count is nonzero, and its
receivers' multiplicities sum to minus the image of that count. -/
theorem FieldWitness.exactLookup {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hW : balanceKeyOk' char B sys = true)
    (hu : messagesUnitOk pre.messages = true) {nodes : Array (Node F)} {l : Lookup}
    (hex : exactLookupOk (statementSigs sys (preambleClaims pre) pre.messages) nodes l = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      ∀ m, MatchesSig M.base.toModel (lookupSig nodes l) m →
        netBy id S m = netBy hornerPoly S (hornerPoly m) ∧
        (netBy id S m ≠ 0 → ∃ t ∈ receiversOf (batchItemsJT M sys (keyRecv sys) pre
          fun h p => projTuple1 _ (w h p)), t.2 = m) ∧
        (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
          fun h p => projTuple1 _ (w h p))).filter fun t => t.2 = m).map Prod.fst).sum =
            -((netBy id S m : ℤ) : K) := by
  obtain ⟨S, hS, hWS, htab⟩ := h.tableBalanceFp hW hu
  exact ⟨S, hS, hWS, fun m hm => exact_lookup_of_tableBalanceFp _ _ hS htab hex hm⟩

end Cryptix.CertiFRI.Exec.Stark
