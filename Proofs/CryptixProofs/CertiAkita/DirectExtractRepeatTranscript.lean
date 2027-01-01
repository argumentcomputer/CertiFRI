import CryptixProofs.CertiAkita.DirectExtractRepeatSelected
import CryptixProofs.CertiAkita.DirectExtractRepeatClient

/-!
# Concrete p275 neighbor transcripts

The joint mass below is on accepted work-register measurements.
A nonzero summand fixes every off-axis digest at the anchor and
contains one successful, different signed-shell draw per coordinate.
Changing a coordinate does not require later proof messages to agree.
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

abbrev Draw (W : Type) := Digest64 × W
abbrev Replies (W : Type) (v : Site) := Fin v.width → Draw W

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
  (v : Site) (P : W → Hash → Prop) (H : Hash)

def anchor (w : W) : ℝ :=
  ∑ x : Space, ∑ y : Digest64,
    ‖proj (fun a => P a.2.2 H)
      (A.step Q (Qrom.Reprogram.before A Qrom.xor H Q)) (x,y,w)‖^2

theorem anchor_sum : (∑ w, anchor A Q P H w) = acceptAt A Q P H := by
  unfold anchor acceptAt measProb sqNorm
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem anchor_ok (w : W) (nz : anchor A Q P H w ≠ 0) : P w H := by
  by_contra no
  apply nz
  simp only [anchor,proj,ite_eq_right no,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_const_zero]

def fresh (i : Fin v.width) (z : Draw W) :=
  if QuadShell.draw z.1 = QuadShell.draw (H (v.addr i)) then 0
  else anchor A Q P (Function.update H (v.addr i) z.1) z.2 / Fintype.card Digest64

theorem fresh_sum (i : Fin v.width) :
    (∑ z, fresh A Q v P H i z) = chance A Q v P H i := by
  rw [Fintype.sum_prod_type,chance,avg,Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [fresh]
  split
  · simp only [Finset.sum_const_zero,zero_div]
  · rw [←Finset.sum_div,anchor_sum]

variable {R : ℕ} (d : Delays v.width R) (w : W) (zs : Replies W v)

def weight :=
  if count d ≤ R then anchor A Q P H w *
    ∏ i, ((1-chance A Q v P H i)^(d i).val * fresh A Q v P H i (zs i))
  else 0

theorem anchor_nn : 0 ≤ anchor A Q P H w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_nn : 0 ≤ weight A Q v P H d w zs := by
  unfold weight
  split
  · refine mul_nonneg (anchor_nn ..) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (chance_bounds A Q v P H i).2) _) ?_)
    unfold fresh
    split
    · exact le_rfl
    · exact div_nonneg (anchor_nn ..) (Nat.cast_nonneg _)
  · exact le_rfl

theorem support (nz : weight A Q v P H d w zs ≠ 0) :
    count d ≤ R ∧ P w H ∧ ∀ i,
      let G := Function.update H (v.addr i) (zs i).1
      P (zs i).2 G ∧ QuadShell.draw (G (v.addr i)) ≠ QuadShell.draw (H (v.addr i)) ∧
        ∀ j, j ≠ i → G (v.addr j) = H (v.addr j) := by
  unfold weight at nz
  split at nz
  · next fit =>
    refine ⟨fit,anchor_ok A Q P H w (left_ne_zero_of_mul nz),fun i => ?_⟩
    have success := right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul nz) i (Finset.mem_univ i))
    unfold fresh at success
    split at success
    · exact (success rfl).elim
    · next ne =>
      have accepted := anchor_ok A Q P (Function.update H (v.addr i) (zs i).1)
        (zs i).2 (fun h => success (by rw [h,zero_div]))
      exact ⟨accepted,by rwa [Function.update_self],
        fun j diff => untouched v H i j diff (zs i).1⟩
  · exact (nz rfl).elim

theorem law (R : ℕ) : neighbors A Q v P R =
    avg fun G => ∑ d : Delays v.width R, ∑ w, ∑ zs, weight A Q v P G d w zs := by
  unfold neighbors within
  refine congrArg avg (funext fun G => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : count a ≤ R
  · simp only [weight,ite_eq_left h]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,anchor_sum]
    unfold timeMass waitMass
    have eq (i : Fin v.width) :
        (1-chance A Q v P G i)^(a i).val * chance A Q v P G i =
          ∑ z, (1-chance A Q v P G i)^(a i).val * fresh A Q v P G i z := by
      rw [←Finset.mul_sum,fresh_sum]
    simp_rw [eq]
    exact congrArg (acceptAt A Q P G * ·)
      (Fintype.prod_sum (κ := fun _ : Fin v.width => Draw W)
        (fun i z => (1-chance A Q v P G i)^(a i).val * fresh A Q v P G i z))
  · simp only [weight,ite_eq_right h,Finset.sum_const_zero,mul_zero]

/-- Charge a public maximum per complete run of the prover and verifier.
Each cost may depend on its realized history. The extra width is one
cached read per original digest. -/
theorem work {limit first : ℕ} (used : Fin v.width → ℕ)
    (actual : ∀ i, Fin (used i) → ℕ) (fits : ∑ i, used i ≤ R)
    (initial : first ≤ limit) (cap : ∀ i j, actual i j ≤ limit) :
    first + v.width + (∑ i, ∑ j, actual i j) ≤ (1+R)*limit + v.width := by
  have cost : (∑ i, ∑ j, actual i j) ≤ R*limit := by
    refine le_trans ?_ (Nat.mul_le_mul_right limit fits)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have each := Finset.sum_le_sum (s := Finset.univ) fun j _ => cap i j
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using each
  rw [add_mul,one_mul]
  omega

end Cryptix.CertiAkita.Direct.Extract
