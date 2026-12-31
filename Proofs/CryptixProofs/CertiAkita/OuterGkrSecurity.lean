import CryptixProofs.CertiAkita.OuterGkr
import CryptixProofs.CertiAkita.OuterSecurity

/-!
# One weighted GKR layer in the sum-check query game

The reference point and child table are fixed per anchor before sampling
the chain oracle. The actual layer packet and incoming state may depend
on the prover's queries. Charge any disagreement with that reference
point or any false child tuple explicitly. Only the chain oracle varies
in this game. Binding the anchor, sampling the mixing and folding coins,
combining layers and authenticating the final leaf remain separate.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterGkr

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

/-- An untrusted incoming state and one layer's exact bytes. -/
structure Frame where
  current : State
  packet : ByteArray

/-- Reference data for a layer with `n` parent bits. Only addresses
below the scheduled child count enter the Boolean extensions. -/
structure Reference (n : ℕ) where
  point : Vector Ext n
  table : ℕ → Node

variable (fan : Fan) (n : ℕ)

private def coin (anchor : Digest64) := (draw? anchor).getD 0

/-- A total chain input. Malformed packets and rejected mix draws are
excluded by `finish`, independently of these default values. -/
def chain (a : Frame) : OuterRound.Claim :=
  let proof := ((parseLayer? fan n a.packet).map Prod.fst).getD .empty
  claim fan a.current (coin (mixLink fan a.current)) proof

def finish (a : Frame) (out : OuterRound.Result) : Bool :=
  decide (n < 256 ∧ a.current.point.length = n) &&
    (parseLayer? fan n a.packet).any (fun layer =>
      (draw? (mixLink fan a.current)).any (fun lam =>
        decide (out.point.length = n ∧
          equality a.current.point out.point * layer.2.gate lam = out.value) &&
        (descend? out layer.2).isSome))

private theorem finish_iff (a : Frame) (out : OuterRound.Result) :
    finish fan n a out = true ↔
      n < 256 ∧ a.current.point.length = n ∧ ∃ proof c lam next,
        parseLayer? fan n a.packet = some (proof,c) ∧
        draw? (mixLink fan a.current) = some lam ∧
        out.point.length = n ∧ equality a.current.point out.point * c.gate lam = out.value ∧
        descend? out c = some next := by
  simp only [finish, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨hn,hs⟩,⟨proof,c⟩,hp,lam,hl,⟨hu,hg⟩,next,hd⟩
    exact ⟨hn,hs,proof,c,lam,next,hp,hl,hu,hg,hd⟩
  · rintro ⟨hn,hs,proof,c,lam,next,hp,hl,hu,hg,hd⟩
    exact ⟨⟨hn,hs⟩,(proof,c),hp,lam,hl,⟨hu,hg⟩,next,hd⟩

private theorem selected {a : Frame} {proof : ByteArray} {c : Children} {lam : Ext}
    (hp : parseLayer? fan n a.packet = some (proof,c))
    (hl : draw? (mixLink fan a.current) = some lam) :
    chain fan n a = claim fan a.current lam proof := by
  simp only [chain, hp, Option.map_some, Option.getD_some, coin, hl]

abbrev Oracle := OuterRound.Key fan.stage n → Digest64

def accepts (a : Frame) (H : Oracle fan n) : Prop :=
  (chain fan n a).verifyWith H (finish fan n a) = true

/-- The challenge game specializes to precisely the executable layer's
success predicate on arbitrary inputs, including malformed frames. -/
theorem accepts_blake (a : Frame) :
    accepts fan n a OuterRound.Key.blake ↔
      (layer? fan n a.current a.packet).isSome = true := by
  rw [accepts, OuterRound.Claim.verify_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨out,run,h⟩
    obtain ⟨hn,hs,proof,c,lam,next,hp,hl,hu,hg,hd⟩ := (finish_iff ..).mp h
    rw [selected fan n hp hl] at run
    obtain ⟨sz,hc,he⟩ := (parseLayer_iff ..).mp hp
    exact ⟨next,(layer_iff ..).mpr ⟨hn,hs,proof,c,lam,out,sz,hc,he,hl,run,hu,hg,hd⟩⟩
  · rintro ⟨next,h⟩
    obtain ⟨hn,hs,proof,c,lam,out,sz,hc,he,hl,run,hu,hg,hd⟩ := (layer_iff ..).mp h
    have hp := (parseLayer_iff fan n a.packet proof c).mpr ⟨sz,hc,he⟩
    refine ⟨out, ?_, (finish_iff ..).mpr ⟨hn,hs,proof,c,lam,next,hp,hl,hu,hg,hd⟩⟩
    rw [selected fan n hp hl]
    exact run

variable (ref : Digest64 → Reference n)

private def functions : OuterRound.Tables := fun anchor =>
  summand fan (ref anchor).point.toList (coin anchor) (ref anchor).table

private theorem functions_degree (anchor : Digest64) :
    OuterRound.LowDegree fan.stage n (functions fan n ref anchor) := by
  have h := lowDegree fan (ref anchor).point.toList (coin anchor) (ref anchor).table
  rw [Vector.length_toList] at h
  exact h

/-- The discrepancy is on the mixed claim, after choosing lambda. -/
def wrongParent (a : Frame) : Prop :=
  let anchor := mixLink fan a.current
  let data := ref anchor
  mix (coin anchor) a.current.node ≠
    mix (coin anchor) (evaluate data.point.toList (parent fan data.table))

private theorem wrong_iff (a : Frame) :
    wrongParent fan n ref a ↔
      (chain fan n a).initial ≠
        OuterRound.cube (functions fan n ref (chain fan n a).anchor) n [] := by
  have h := summand_sum fan (ref (mixLink fan a.current)).point.toList
    (coin (mixLink fan a.current)) (ref (mixLink fan a.current)).table
  rw [Vector.length_toList] at h
  simp only [chain, claim, functions, wrongParent, h]

/-- An accepted gate can be using the wrong incoming point for its
anchor or an incorrect vector of child evaluations. This term needs
its own application-level bound. -/
def falseChildren (a : Frame) (H : Oracle fan n) : Prop :=
  let data := ref (mixLink fan a.current)
  ∃ out proof c,
    (chain fan n a).replayWith H = some out ∧ finish fan n a out = true ∧
    parseLayer? fan n a.packet = some (proof,c) ∧
    (a.current.point ≠ data.point.toList ∨ c ≠ atChildren fan out.point data.table)

private theorem false_children_of_gate (a : Frame) (H : Oracle fan n)
    (h : (chain fan n a).falseEvaluation (functions fan n ref) H (finish fan n a)) :
    falseChildren fan n ref a H := by
  obtain ⟨out,run,pass,wrong⟩ := h
  obtain ⟨_,_,proof,c,lam,_,hp,hl,_,gate,_⟩ := (finish_iff ..).mp pass
  refine ⟨out, proof, c, run, pass, hp, ?_⟩
  by_cases eq : a.current.point = (ref (mixLink fan a.current)).point.toList
  · right
    intro hchild
    apply wrong
    simp only [functions, chain, claim, summand, ← eq, ← hchild, coin, hl, Option.getD_some, gate]
  · exact Or.inl eq

/-- One sum-check loss, including every chain query and nonce check.
The two public reference functions can be chosen freely before the
chain oracle, with no truth assumption on the supplied children. -/
theorem layer_reduction {W : Type} [Fintype W] (input : W → Frame)
    (A : Qrom.Prover (OuterRound.Key fan.stage n) Digest64 W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q
      (fun w H => wrongParent fan n ref (input w) ∧ accepts fan n (input w) H) ≤
    Qrom.probability A Qrom.xor Q (fun w H => falseChildren fan n ref (input w) H) +
      (((Q+1+n : ℕ) : ℝ) / 2^128)^2 / 32 := by
  have h := OuterRound.verify_reduction (functions fan n ref) (functions_degree fan n ref)
    (fun w => chain fan n (input w)) A Q (fun w _ => finish fan n (input w))
  simp only [wrong_iff, accepts]
  refine h.trans (add_le_add ?_ le_rfl)
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  apply Cryptix.CertiFRI.Qrom.measProb_mono
  exact fun a => false_children_of_gate fan n ref (input a.2.2) H

end Cryptix.CertiAkita.OuterGkr
