import CryptixProofs.CertiAkita.DirectExtractRepeatDirect

/-!
# Adaptive selected parents and the price of active fibers

A successful measurement selects one parent before its neighbor
trials. Sum over these disjoint anchors. The support charge averages
only the active parent-coordinate pairs. A public admission rule that
is invariant under each of its own lane substitutions gives a
checkable upper bound on this charge.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb measProb_nonneg measProb_le_one)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open DigitCheck (Edge)
open Qrom (Prover probability)
open scoped Classical

open Cryptix.CertiFRI.Qrom (sqNorm proj)
open Shallow.ShellTicket (avg_scale)

variable {W J : Type} [Fintype W] [Fintype J] (A : Prover Space Digest64 W) (Q : ℕ)
  (sites : J → Site) (pick : W → Hash → Option J)

def accepted (w : W) (H : Hash) := (pick w H).isSome = true

def indexed (j : J) (w : W) (H : Hash) := pick w H = some j

def charge := ∑ j, occupied A Q (sites j) (indexed pick j)

def collected (R : ℕ) := ∑ j, neighbors A Q (sites j) (indexed pick j) R

theorem accepted_eq :
    probability A Qrom.xor Q (accepted pick) =
      ∑ j, probability A Qrom.xor Q (indexed pick j) := by
  unfold probability
  rw [←Finset.mul_sum,Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun H _ => ?_)
  unfold measProb sqNorm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases eq : pick z.2.2 H with
  | none =>
    simp only [accepted,indexed,proj,eq,Option.isSome_none,Bool.false_eq_true,
      reduceCtorEq,ite_false,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]
  | some i =>
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [accepted,indexed,proj,eq,Option.isSome_some,ite_true]
    · intro j _ ne
      have diff : ¬indexed pick j z.2.2 H := fun h => ne (Option.some.inj (h.symm.trans eq))
      simp only [proj,ite_eq_right diff,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem charge_le : charge A Q sites pick ≤ ∑ j, ((sites j).width:ℝ) :=
  Finset.sum_le_sum fun _ _ => upper ..

variable (allowed : J → Hash → Prop)
  (included : ∀ j w H, indexed pick j w H → allowed j H)
  (stable : ∀ j H (i : Fin (sites j).width) d,
    allowed j (Function.update H ((sites j).addr i) d) → allowed j H)

omit [Fintype J] in
include included stable in
theorem charged_only (j : J) (H : Hash) (i : Fin (sites j).width) :
    occupation (acceptAt A Q (indexed pick j)) ((sites j).addr i) H ≤
      if allowed j H then 1 else 0 := by
  split
  · unfold occupation
    split <;> norm_num
  · next absent =>
    refine le_of_eq (inactive ?_)
    intro d
    let G := Function.update H ((sites j).addr i) d
    have impossible (w : W) : ¬indexed pick j w G :=
      fun h => absent (stable j H i d (included j w G h))
    change acceptAt A Q (indexed pick j) G = 0
    simp only [acceptAt,measProb,sqNorm,proj,ite_eq_right (impossible _),norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]

include included stable in
theorem adaptive_cap {k : ℕ}
    (cap : ∀ H, (∑ j, if allowed j H then (sites j).width else 0) ≤ k) :
    charge A Q sites pick ≤ k := by
  unfold charge occupied exposure
  simp_rw [← exchange_sum]
  refine (avg_mono ?_).trans (avg_const (k:ℝ)).le
  intro H
  have h := Finset.sum_le_sum (s := Finset.univ) fun j : J => fun _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => charged_only A Q sites pick allowed
      included stable j H i
  refine h.trans ?_
  have ht : (∑ j, if allowed j H then ((sites j).width:ℝ) else 0) ≤ k := by
    exact_mod_cast cap H
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_ite,mul_one,mul_zero] using ht

attribute [local irreducible] loss charge collected

/-- The aggregate success guarantee uses a shared cap per anchor.
No bound on the number of eligible parents is implicit here. -/
theorem selected (R : ℕ) (positive : 0 < R) :
    probability A Qrom.xor Q (accepted pick) ≤ collected A Q sites pick R +
      (loss + 1/(R:ℝ))*charge A Q sites pick := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j : J => fun _ =>
    finite A Q (sites j) (indexed pick j) R positive
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←accepted_eq] at h
  unfold charge collected
  exact h

theorem calibrated {d k : ℕ} (dk : 0 < d) (kp : 0 < k)
    (cost : charge A Q sites pick ≤ k)
    (promise : 1/(d:ℝ) ≤ probability A Qrom.xor Q (accepted pick) - k*loss) :
    (probability A Qrom.xor Q (accepted pick) - k*loss) / 2 ≤
      collected A Q sites pick (2*d*k) := by
  have cap := selected A Q sites pick (2*d*k) (by positivity)
  have hδ := loss_pos
  have h := cap.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left cost (by positivity)))
  have save : (loss + 1/((2*d*k:ℕ):ℝ)) * k = k*loss + 1/(d:ℝ)/2 := by
    push_cast
    field_simp
  rw [save] at h
  linarith only [h,promise]

end Cryptix.CertiAkita.Direct.Extract
