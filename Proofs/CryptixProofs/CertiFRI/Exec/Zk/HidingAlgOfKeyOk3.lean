import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixSplit
import CryptixProofs.CertiFRI.P3.FixedKeygenEq
import Cryptix.CertiFRI.P3.ZkFixedChecks

/-!
# The fixed batch of the claims

The fixed batch of the claims has one matrix per circuit with a fixed trace, in the order of the
circuits (`preSlots`): matrix `j` is that of circuit `ci = preSlots[j]`, opened at `ζ` and
`g ζ` (`g` the generator of the trace domain) when `ci` is active, at `ζ` alone otherwise, with
the rows of the opened fixed trace at slot `preprocessedIndices[ci]` (`claims_three`).

* `fixedMO`: the opening of the fixed trace of circuit `ci`;
* `claims_three`: **the fixed batch of the claims** as the openings of `preSlots`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The fixed batch of the claims -/

section Claims

theorem filterMap_ite_none {α β : Type} (p : α → Bool) (g : α → β) :
    ∀ l : List α, l.filterMap (fun a => if p a then none else some (g a)) =
      (l.filter fun a => !p a).map g
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [h, filterMap_ite_none p g l]

/-- The opening of the fixed trace of circuit `ci` in the claims of the run `sr` with the opened
values `op`. -/
def fixedMO (pk : ProvingKey) (sr : StarkRun) (op : Opened) (ci : ℕ) : MatrixOpening Ext :=
  let rows := preprocessedRows pk.pub.sys (shardWith pk.pub sr op emptyFri) ci
  match (activeIndices pk.pub.active).idxOf? ci with
  | some pos =>
    matrixOpening (pk.pub.logDegrees.getD pos 0 + 1)
      [sr.ch.zeta, nextPoint (F := Goldilocks) (pk.pub.logDegrees.getD pos 0) sr.ch.zeta] rows
  | none =>
    matrixOpening (Nat.log2 (pk.pub.sys.circuits.getD ci default).preprocessedHeight + 1)
      [sr.ch.zeta] rows

/-- **The fixed batch of the claims**: one opening per circuit with a fixed trace, in order. -/
theorem claims_three (pk : ProvingKey) (sr : StarkRun) (op : Opened) {cm : Digest}
    (hcm : pk.pub.sys.preprocessedCommit = some cm) :
    (claimsOfRun pk.pub sr op)[3]? =
      some ⟨cm, ((ZkFixedChecks.preSlots pk.pub.sys).map (fixedMO pk sr op)).toArray⟩ := by
  simp only [claimsOfRun, openingClaimsZk, hcm]
  rw [Array.getElem?_append_right (by simp)]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
    List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq, CommitmentOpening.mk.injEq,
    true_and]
  congr 1
  refine Eq.trans (List.filterMap_congr rfl fun x _ => ?_)
    ((filterMap_ite_none (fun ci => (pk.pub.sys.preprocessedIndices.getD ci none).isNone)
      (fixedMO pk sr op) _).trans ?_)
  · split
    · rfl
    · simp only [fixedMO, shardWith]
      split <;> rename_i h <;> simp only [h]
  · unfold ZkFixedChecks.preSlots
    congr 2
    funext ci
    cases pk.pub.sys.preprocessedIndices.getD ci none <;> rfl

end Claims

end Cryptix.CertiFRI.Zk.WholeProof
