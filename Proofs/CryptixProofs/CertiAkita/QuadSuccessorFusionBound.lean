import CryptixProofs.CertiAkita.QuadSuccessorFusionProgram

/-!
# One-oracle price for the extra product argument

A directory of prior packets is fixed by all answers outside the
fusion domain. The adversary can measure an arbitrary typed ticket.
No independence of the ticket and oracle is assumed.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space payload put put_size put_inj)
open Fp128 (le le_size)
open Qrom (Prover probability xor)
open RangeSum (PacketData)
open scoped Classical

open QuadRound (Wrong Target Cursor Hit beginAt step)
open OracleReplay (trace)
open RangeSum (Program)

def run (D : Directory) (p : Ticket) : Program (E × Cursor) :=
  match D p.prior with
  | none => .pure none
  | some t => play p t

def FalsePass (D : Directory) (p : Ticket) (H : Hash) : Prop :=
  ∃ t, D p.prior = some t ∧ t.problem.profile = p.prior.profile ∧
    t.vector.size ≤ t.problem.Width ∧ Pass p t H ∧ ¬t.problem.Holds t.vector

theorem cost (D : Directory) (p : Ticket) : (run D p).QueryBound 30 := by
  rw [run]
  split
  · trivial
  · exact cost_play p _

theorem locate {D : Directory} {p : Ticket} {H : Hash} (wrong : FalsePass D p H) :
    ∃ z d, (z,d) ∈ trace H (run D p) ∧ marked D z d := by
  obtain ⟨t,entry,shape,fit,yes,bad⟩ := wrong
  rw [run,entry]
  by_contra none
  exact bad (clean_pass entry shape fit (fun z d mem hit => none ⟨z,d,mem,hit⟩) yes)

set_option exponentiation.threshold 512

def price (Q : ℕ) := 16 * ((Q+31 : ℕ) : ℝ)^2 * (1893/2^280) + 60/2^512

theorem price_le (Q : ℕ) :
    price Q ≤ (1/512) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  have mono : ((Q+31 : ℕ) : ℝ)^2 ≤ ((Q+36 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  have lower : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+36 by omega)
  have one : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [price,div_pow]
  linarith only [mono,one]

theorem fixed {W : Type} [Fintype W] (D : Directory) (select : W → Ticket)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w => FalsePass D (select w)) ≤ price Q := by
  have bound := Qrom.trace_bound (fun w => run D (select w)) (marked D) (rate D)
    (by positivity) C xor (QuadLane.addr default 0) Digest64.zero Qrom.xor_blank Q 30 _
    (fun _ => cost ..) (fun _ _ => locate)
  rw [Qrom.digest_card] at bound
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*30 = 60 by norm_num] using bound

def priorView (H : Hash) : Hash := fun z =>
  if LinkCoin.tagCode z = 257 then Digest64.zero else H z

private def join (H G : Hash) : Hash := fun z =>
  if LinkCoin.tagCode z = 257 then H z else G z

private def send (z : Space) : Space ⊕ Space :=
  if LinkCoin.tagCode z = 257 then .inl z else .inr z

private theorem undo : Function.LeftInverse (Sum.elim id id) send := by
  intro z
  unfold send
  split <;> rfl

private def route : Space ↪ Space ⊕ Space := ⟨send,undo.injective⟩

private theorem routed (H G : Hash) : Sum.elim H G ∘ route = join H G := by
  funext z
  change Sum.elim H G (send z) = _
  by_cases hit : LinkCoin.tagCode z = 257 <;> simp [send,join,hit]

private theorem fixed_view (H G : Hash) : priorView (join H G) = priorView G := by
  funext z
  by_cases hit : LinkCoin.tagCode z = 257 <;> simp [priorView,join,hit]

private theorem call_run {α : Type} (H G : Hash) (z : KeyData) (k : E → Program α)
    (same : ∀ x, (k x).run (join H G) = (k x).run H) :
    (call z k).run (join H G) = (call z k).run H := by
  have hit : join H G (addr z) = H (addr z) := by rw [join,ite_eq_left (tag_code _)]
  rw [call,OracleComp.run_queryBind,OracleComp.run_queryBind,hit]
  cases QuadDraw.draw? (H (addr z)) with
  | none => rfl
  | some x => exact same x

private theorem walk_run (p : Prior) (H G : Hash) (x : E) (rs : List Step) (c : Cursor) :
    (walk p x rs c).run (join H G) = (walk p x rs c).run H := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rw [walk]
    split
    · exact call_run H G _ _ (fun _ => ih _)
    · rfl

private theorem play_run (p : Ticket) (t : Trial) (H G : Hash) :
    (play p t).run (join H G) = (play p t).run H := by
  unfold play
  apply call_run
  intro x
  rw [OracleComp.run_bind,OracleComp.run_bind,walk_run]
  rfl

theorem joint {W : Type} [Fintype W] (book : Hash → Directory) (select : W → Ticket)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H => FalsePass (book (priorView H)) (select w) H) ≤ price Q := by
  let D := Qrom.InputEmbed.simulator route C
  let base := QuadLane.addr default 0
  let S := Qrom.JointSingle.simulator D base base
  let P := fun w H => FalsePass (book (priorView H)) (select w) H
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (H G : Hash) => P u.2.2 (Sum.elim H G ∘ route)
  have first := Qrom.InputEmbed.probability_eq route C xor Q P
  have second := Qrom.JointSingle.probability_eq D xor base base Q
    (fun w T => P w (T ∘ route))
  have bound : S.probability₂ xor Q event ≤ price Q := by
    apply Qrom.Joint.left_bound
    intro G
    have hit := fixed (book (priorView G)) (fun u => select u.2.2.2.2) (S.left xor G) Q
    simp only [event,P,routed,fixed_view,FalsePass,Pass,play_run]
    exact hit
  exact first.trans_le (second.trans_le bound)

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
