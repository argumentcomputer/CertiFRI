import CryptixProofs.CertiAkita.QuadSuccessorTracking

/-!
# Allowing the register to depend on every other domain

A coherent partition of the same oracle isolates the range domain.
The measured header remains adaptive. The pre-range interpretation
can see roots, lanes and the rest of the oracle. The bound counts
queries of the original adversary only once.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open scoped Classical

open Qrom (Prover probability xor)
open Nibble (Tracked View Mark Clear value sample)

def outside (H : Hash) : Hash := fun z =>
  if LinkCoin.tagCode z = 274 then Digest64.zero else H z

private def merge (H G : Hash) : Hash := fun z =>
  if LinkCoin.tagCode z = 274 then H z else G z

private def send (z : Space) : Space ⊕ Space :=
  if LinkCoin.tagCode z = 274 then .inl z else .inr z

private theorem undo : Function.LeftInverse (Sum.elim id id) send := by
  intro z
  unfold send
  split <;> rfl

private def route : Space ↪ Space ⊕ Space := ⟨send,undo.injective⟩

private theorem routed (H G : Hash) : Sum.elim H G ∘ route = merge H G := by
  funext z
  change Sum.elim H G (send z) = _
  by_cases hit : LinkCoin.tagCode z = 274 <;> simp [send,merge,hit]

private theorem outside_merge (H G : Hash) : outside (merge H G) = outside G := by
  funext z
  by_cases hit : LinkCoin.tagCode z = 274 <;> simp [outside,merge,hit]

private theorem oracle_merge (H G : Hash) (h : Header) : oracle (merge H G) h = oracle H h := by
  funext xs
  have hit : LinkCoin.tagCode (label h xs) = 274 := by
    unfold label
    split <;> exact address_code ..
  rw [oracle,merge,ite_eq_left hit]
  rfl

theorem joint_bound {W : Type} [Fintype W] (ledger : Hash → Register) (choose : W → Header)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H => FalseZero (ledger (outside H)) (choose w) H) ≤
      Nibble.Probes.price Q := by
  let D := Qrom.InputEmbed.simulator route C
  let base := QuadLane.addr default 0
  let S := Qrom.JointSingle.simulator D base base
  let P := fun w H => FalseZero (ledger (outside H)) (choose w) H
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (H G : Hash) => P u.2.2 (Sum.elim H G ∘ route)
  have first := Qrom.InputEmbed.probability_eq route C xor Q P
  have second := Qrom.JointSingle.probability_eq D xor base base Q
    (fun w T => P w (T ∘ route))
  have bound : S.probability₂ xor Q event ≤ Nibble.Probes.price Q := by
    apply Qrom.Joint.left_bound
    intro G
    have hit := fixed_bound (ledger (outside G)) (fun u => choose u.2.2.2.2) (S.left xor G) Q
    simp only [event,P,FalseZero,routed,outside_merge,oracle_merge]
    exact hit
  exact first.trans_le (second.trans_le bound)

end Cryptix.CertiAkita.QuadSuccessor.Radix16
