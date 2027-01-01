import CryptixProofs.CertiAkita.DirectTraceBinding
import CryptixProofs.CertiAkita.InputEmbed
import CryptixProofs.CertiAkita.JointSingle
import CryptixProofs.CertiAkita.JointBounds
import CryptixProofs.CertiAkita.Digest

/-!
# Direct trace switch in one physical QROM

The measured prover can choose the full statement and polynomial.
The registry and prior replay can depend on every answer outside
PLine01. A fresh challenge is indexed by the complete physical
query. Authentication of the packed evaluation and production of
the registered array remain separate from this transition cost.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

open LinkDigest (Space)
open Qrom (Prover probability xor)
open scoped Classical
set_option exponentiation.threshold 512

def price (Q : ℕ) := 16 * ((Q+2 : ℕ) : ℝ)^2 * (24/2^280) + 2/2^512

theorem price_le (Q : ℕ) :
    price Q ≤ (1/2^15) * (((Q+2 : ℕ) : ℝ)/2^128)^2 := by
  have lower : (1 : ℝ) ≤ ((Q+2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+2 by omega)
  have one : (1 : ℝ) ≤ ((Q+2 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [price,div_pow]
  linarith only [one]

def view (H : Hash) : Hash := fun z => if z.personal = tag then Digest64.zero else H z

private def join (H G : Hash) : Hash := fun z => if z.personal = tag then H z else G z

private def send (z : Space) : Space ⊕ Space :=
  if z.personal = tag then .inl z else .inr z

private theorem undo : Function.LeftInverse (Sum.elim id id) send := by
  intro z
  unfold send
  split <;> rfl

private def route : Space ↪ Space ⊕ Space := ⟨send,undo.injective⟩

private theorem routed (H G : Hash) : Sum.elim H G ∘ route = join H G := by
  funext z
  change Sum.elim H G (send z) = _
  by_cases hit : z.personal = tag <;> simp [send,join,hit]

private theorem fixed_view (H G : Hash) : view (join H G) = view G := by
  funext z
  by_cases hit : z.personal = tag <;> simp [view,join,hit]

private def dummy : Space := ⟨tag,.empty,rfl,by decide⟩

def place : Option Ticket → Space
  | none => dummy
  | some z => z.addr

theorem personal (x : Option Ticket) : (place x).personal = tag := by cases x <;> rfl

def Marked (V : Register) (x : Option Ticket) (H : Hash) :=
  mark V (place x) (H (place x))

private theorem fixed_mark (v : Register) (x : Option Ticket) (H G : Hash) :
    Marked v x (join H G) = Marked v x H := by
  unfold Marked join
  rw [ite_eq_left (personal x)]

variable {W : Type} [Fintype W]

theorem fixed (V : Register) (select : W → Option Ticket)
    (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w => Marked V (select w)) ≤ price Q := by
  have bound := Qrom.single_query (fun w => place (select w)) (mark V) (mark_rate V)
    (by positivity) A xor dummy Digest64.zero Qrom.xor_blank Q
  rw [Qrom.digest_card] at bound
  rw [Nat.cast_pow,Nat.cast_ofNat] at bound
  exact bound

/-- The same quantum oracle supplies this draw and all other domains. -/
theorem joint (book : Hash → Register) (select : Hash → W → Option Ticket)
    (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w H => Marked (book (view H)) (select (view H) w) H) ≤ price Q := by
  let D := Qrom.InputEmbed.simulator route A
  let S := Qrom.JointSingle.simulator D dummy dummy
  let P := fun w H => Marked (book (view H)) (select (view H) w) H
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (H G : Hash) => P u.2.2 (Sum.elim H G ∘ route)
  have first := Qrom.InputEmbed.probability_eq route A xor Q P
  have second := Qrom.JointSingle.probability_eq D xor dummy dummy Q
    (fun w T => P w (T ∘ route))
  have bound : S.probability₂ xor Q event ≤ price Q := by
    apply Qrom.Joint.left_bound
    intro G
    have hit := fixed (book (view G)) (fun u => select (view G) u.2.2.2.2) (S.left xor G) Q
    simp only [event,P,routed,fixed_view,fixed_mark]
    exact hit
  exact first.trans_le (second.trans_le bound)

/-- The only unpriced term here is a false packed evaluation. -/
theorem transition (book : Hash → Register) (select : Hash → W → Option Ticket)
    (later : W → Hash → Claim → Prop)
    (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w H => ∃ z out,
      select (view H) w = some z ∧ z.replay H = some out ∧ later w H out ∧
      ¬Original (book (view H) z.prev.cm) z.prev) ≤
    probability A xor Q (fun w H => ∃ z out,
      select (view H) w = some z ∧ z.replay H = some out ∧ later w H out ∧
      ¬Correct (book (view H) z.prev.cm) out) +
      (1/2^15) * (((Q+2 : ℕ) : ℝ)/2^128)^2 := by
  refine (Qrom.probability_split A xor Q _ _
    (fun w H => Marked (book (view H)) (select (view H) w) H) ?_).trans
    (add_le_add le_rfl ((joint book select A Q).trans (price_le Q)))
  rintro w H ⟨z,out,selected,ok,accept,wrong⟩
  by_cases packed : Correct (book (view H) z.prev.cm) out
  · right
    rw [selected]
    exact ⟨z,rfl,wrong,out,ok,packed⟩
  · exact .inl ⟨z,out,selected,ok,accept,packed⟩

end Cryptix.CertiAkita.Direct.TraceLine
