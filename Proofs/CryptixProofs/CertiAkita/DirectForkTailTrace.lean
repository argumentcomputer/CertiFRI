import CryptixProofs.CertiAkita.DirectForkTailBudget

/-!
# Accepted work outcomes for the packed-tail family

The anchor and the retained neighbor at each live coordinate are
actual work-register measurements. Failed attempts are integrated
out at each fixed initial oracle. A retained reply contains the
replacement digest and the measured work word of that attempt.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

open Extract (anchor anchor_ok anchor_nn anchor_sum acceptAt)

variable {W : Type}

def Supported (a : Profile) (d : Digest64) (P : W → Hash → Prop)
    (H : Hash) (w : W) (zs : Replies W a) : Prop :=
  P w H ∧ ∀ i : Index a,
    let G := replace H d i (zs i).1
    P (zs i).2 G ∧ QuadShell.draw (G (addr d i)) ≠ QuadShell.draw (H (addr d i)) ∧
      ∀ j, j ≠ i → G (addr d j) = H (addr d j)

theorem Supported.tape {h : Direct.Tail.Header} {d : Digest64} {P : W → Hash → Prop}
    {H : Hash} {w : W} {zs : Replies W h.a} (ok : Supported h.a d P H w zs)
    (seed : Direct.Tail.seedFrom H h = d) (i : Index h.a) :
    let G := replace H d i (zs i).1
    Direct.Tail.seedFrom G h = d ∧ P (zs i).2 G ∧
      Direct.Tail.tape G h i.val ≠ Direct.Tail.tape H h i.val ∧
      ∀ j : Index h.a, j ≠ i → Direct.Tail.tape G h j.val = Direct.Tail.tape H h j.val := by
  refine ⟨(seed_preserved ..).trans seed,(ok.2 i).1,?_,
    fun j diff => untouched_tape H d h seed i j diff _⟩
  rw [Direct.Tail.tape,Direct.Tail.tape,seed_preserved,seed]
  exact (ok.2 i).2.1

variable [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop) (H : Hash)

def fresh (i : Index a) (z : Digest64 × W) :=
  if QuadShell.draw z.1 = QuadShell.draw (H (addr d i)) then 0
  else anchor A Q P (replace H d i z.1) z.2 / Fintype.card Digest64

theorem fresh_sum (i : Index a) :
    (∑ z, fresh A Q a d P H i z) = chance A Q a d P H i := by
  rw [Fintype.sum_prod_type,chance,avg,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [fresh]
  split
  · simp only [Finset.sum_const_zero,zero_div]
  · rw [← Finset.sum_div,anchor_sum]

variable {R : ℕ} (delay : Delays a R) (w : W) (zs : Replies W a)

def weight : ℝ :=
  if count delay ≤ R then anchor A Q P H w *
    ∏ i, ((1-chance A Q a d P H i)^(delay i).val * fresh A Q a d P H i (zs i))
  else 0

theorem weight_nn : 0 ≤ weight A Q a d P H delay w zs := by
  unfold weight
  split
  · refine mul_nonneg (anchor_nn ..) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (chance_bounds A Q a d P H i).2) _) ?_)
    unfold fresh
    split
    · exact le_rfl
    · exact div_nonneg (anchor_nn ..) (Nat.cast_nonneg _)
  · exact le_rfl

theorem support (nz : weight A Q a d P H delay w zs ≠ 0) :
    count delay ≤ R ∧ Supported a d P H w zs := by
  unfold weight at nz
  split at nz
  · next fit =>
    refine ⟨fit,anchor_ok A Q P H w (left_ne_zero_of_mul nz),fun i => ?_⟩
    have success := right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul nz) i (Finset.mem_univ i))
    unfold fresh at success
    split at success
    · exact False.elim (success rfl)
    · next ne =>
      have accepted := anchor_ok A Q P (replace H d i (zs i).1) (zs i).2
        (fun miss => success (by rw [miss,zero_div]))
      exact ⟨accepted,by rwa [replace_at],fun j diff => untouched H d i j diff (zs i).1⟩
  · exact False.elim (nz rfl)

theorem law (R : ℕ) :
    neighbors A Q a d P R =
      avg fun G => ∑ t : Delays a R, ∑ x, ∑ z, weight A Q a d P G t x z := by
  unfold neighbors within
  refine congrArg avg (funext fun G => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases fit : count t ≤ R
  · simp only [weight,ite_eq_left fit]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,anchor_sum]
    unfold timeMass waitMass
    have step (i : Index a) :
        (1-chance A Q a d P G i)^(t i).val * chance A Q a d P G i =
          ∑ z, (1-chance A Q a d P G i)^(t i).val * fresh A Q a d P G i z := by
      rw [← Finset.mul_sum,fresh_sum]
    simp_rw [step]
    exact congrArg (acceptAt A Q P G * ·)
      (Fintype.prod_sum (κ := fun _ : Index a => Digest64 × W)
        (fun i z => (1-chance A Q a d P G i)^(t i).val * fresh A Q a d P G i z))
  · simp only [weight,ite_eq_right fit,Finset.sum_const_zero,mul_zero]

end Cryptix.CertiAkita.Direct.Fork.Tail
