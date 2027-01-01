import CryptixProofs.CertiAkita.DirectTraceQrom

/-!
# Local events in one physical BLAKE2b oracle

Each event chooses a set of addresses inside the same finite space.
All responses outside this set can determine a registry and the
verifier's starting state. The measured prover can query the whole
space coherently. No extra independent verifier oracle is postulated.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.OracleSplit

open LinkDigest (Space)
open TraceLine (Hash)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)
open scoped Classical

variable (inside : Space → Prop)

def hide (H : Hash) : Hash := fun z => if inside z then Digest64.zero else H z

def join (H G : Hash) : Hash := fun z => if inside z then H z else G z

def Based (f : Hash → Prop) := ∀ H G, f (join inside H G) = f H

private def send (z : Space) : Space ⊕ Space :=
  if inside z then .inl z else .inr z

private theorem undo : Function.LeftInverse (Sum.elim id id) (send inside) := by
  intro z
  unfold send
  split <;> rfl

private def route : Space ↪ Space ⊕ Space := ⟨send inside,(undo inside).injective⟩

private theorem routed (H G : Hash) : Sum.elim H G ∘ route inside = join inside H G := by
  funext z
  change Sum.elim H G (send inside z) = _
  by_cases hit : inside z <;> simp [send,join,hit]

theorem fixed_view (H G : Hash) : hide inside (join inside H G) = hide inside G := by
  funext z
  by_cases hit : inside z <;> simp [hide,join,hit]

theorem outside {z : Space} (absent : ¬inside z) (H : Hash) : hide inside H z = H z :=
  ite_eq_right absent

private def blank : Space := ⟨"IX.Akita.PLine01".toUTF8,.empty,rfl,by decide⟩

theorem lift {R T : Type} (event : R → T → Hash → Prop)
    (locality : ∀ r t, Based inside (event r t)) (Q : ℕ) (cost : ℝ)
    (fixed : ∀ {W : Type} [Fintype W] (r : R) (select : W → T)
      (A : Prover Space Digest64 W),
      probability A xor Q (fun w => event r (select w)) ≤ cost)
    {W : Type} [Fintype W] (registry : Hash → R) (select : Hash → W → T)
    (A : Prover Space Digest64 W) :
    probability A xor Q (fun w H =>
      event (registry (hide inside H)) (select (hide inside H) w) H) ≤ cost := by
  let D := Qrom.InputEmbed.simulator (route inside) A
  let S := Qrom.JointSingle.simulator D blank blank
  let P := fun w H => event (registry (hide inside H)) (select (hide inside H) w) H
  let test := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (H G : Hash) => P u.2.2 (Sum.elim H G ∘ route inside)
  have first := Qrom.InputEmbed.probability_eq (route inside) A xor Q P
  have second := Qrom.JointSingle.probability_eq D xor blank blank Q
    (fun w T => P w (T ∘ route inside))
  have bound : S.probability₂ xor Q test ≤ cost := by
    apply Qrom.Joint.left_bound
    intro G
    have hit := fixed (registry (hide inside G)) (fun u => select (hide inside G) (u.2.2).2.2)
      (S.left xor G)
    have onlyInside (r : R) (t : T) (H G : Hash) :
        event r t (join inside H G) = event r t H := locality r t H G
    simp only [test,P,routed,fixed_view,onlyInside]
    exact hit
  exact first.trans_le (second.trans_le bound)

end Cryptix.CertiAkita.Direct.OracleSplit
