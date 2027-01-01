import CryptixProofs.CertiAkita.QuadSuccessorSumSplit

/-!
# The two sum-checks in the same oracle experiment

The program is empty if the original request or any range draw
fails. In the other branch the exact request, including its range
point, is determined by the complementary oracle. Conditioning uses
a coherent simulation of the prover before measurement.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

def runOption (o : Option Request) (wire : ByteArray) : Program Claims :=
  match o with
  | none => .pure none
  | some r => verification r wire

theorem option_cost (o : Option Request) (wire : ByteArray) : (runOption o wire).QueryBound 56 := by
  cases o with
  | none => trivial
  | some r => exact cost_verification ..

def Miss (R : Register) (o : Option Request) (wire : ByteArray) (H : Hash) :=
  ∃ r, o = some r ∧ Failure R r wire H

set_option exponentiation.threshold 512

theorem option_bound {W : Type} [Fintype W] (R : Register) (r : W → Option Request)
    (wire : W → ByteArray) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w => Miss R (r w) (wire w)) ≤ price Q := by
  have witness (w : W) (H : Hash) (wrong : Miss R (r w) (wire w) H) :
      ∃ z d, (z,d) ∈ OracleReplay.trace H (runOption (r w) (wire w)) ∧ bad R z d := by
    obtain ⟨x,eq,fail⟩ := wrong
    rw [eq,runOption]
    exact locate fail
  have bound := Qrom.trace_bound (fun w => runOption (r w) (wire w)) (bad R) (rate R)
    (by positivity) C xor (QuadLane.addr default 0) Digest64.zero Qrom.xor_blank Q 56 _
    (fun _ => option_cost ..) witness
  rw [Qrom.digest_card] at bound
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*56 = 112 by norm_num] using bound

private def send (z : Space) : Space ⊕ Space :=
  if LinkCoin.tagCode z = 283 then .inl z else .inr z

private theorem undo : Function.LeftInverse (Sum.elim id id) send := by
  intro z
  unfold send
  split <;> rfl

private def route : Space ↪ Space ⊕ Space := ⟨send,undo.injective⟩

private theorem routed (H G : Hash) : Sum.elim H G ∘ route = join H G := by
  funext z
  change Sum.elim H G (send z) = _
  by_cases hit : LinkCoin.tagCode z = 283 <;> simp [send,join,hit]

def lost (ledger : Hash → Register) (x : WideAir.Public) (b : Bundle)
    (wire : ByteArray) (H : Hash) : Prop :=
  Miss (ledger (hide (outside H))) (b.run x H) wire H

theorem joint {W : Type} [Fintype W] (ledger : Hash → Register) (x : WideAir.Public)
    (select : W → Bundle) (wire : W → ByteArray) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w => lost ledger x (select w) (wire w)) ≤ price Q := by
  let D := Qrom.InputEmbed.simulator route C
  let base := QuadLane.addr default 0
  let S := Qrom.JointSingle.simulator D base base
  let P := fun w => lost ledger x (select w) (wire w)
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (H G : Hash) => P u.2.2 (Sum.elim H G ∘ route)
  have first := Qrom.InputEmbed.probability_eq route C xor Q P
  have second := Qrom.JointSingle.probability_eq D xor base base Q
    (fun w T => P w (T ∘ route))
  have bound : S.probability₂ xor Q event ≤ price Q := by
    apply Qrom.Joint.left_bound
    intro G
    have hit := option_bound (ledger (hide (outside G))) (fun u => (select u.2.2.2.2).run x G)
      (fun u => wire u.2.2.2.2) (S.left xor G) Q
    simp only [event,P,lost,routed,fixed_view,prior,Miss,Failure,active]
    exact hit
  exact first.trans_le (second.trans_le bound)

theorem price_le (Q : ℕ) : price Q ≤ (1/2^15) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  have mono : (3*((Q+57 : ℕ) : ℝ))^2 ≤ (5*((Q+36 : ℕ) : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 3*(Q+57) ≤ 5*(Q+36) by omega)) _
  have lower : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+36 by omega)
  have one : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [price,div_pow]
  rw [mul_pow,mul_pow] at mono
  linarith only [mono,one]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
