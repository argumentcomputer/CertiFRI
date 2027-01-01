import CryptixProofs.CertiAkita.DirectForkTailMass

/-!
# Support on genuine measured words

The work mass sums squared amplitudes over the two unobserved
registers of the measured prover. Every retained word must have
positive mass on its own table. Conversely, every compatible choice
of positive-mass accepted words has positive weight at every delay
schedule within budget. A failed retry always has positive probability
because a fresh digest can equal the old digest.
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

open Cryptix.CertiFRI.Qrom (proj)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)

def observed (H : Hash) (w : W) : ℝ :=
  ∑ x : Space, ∑ y : Digest64,
    ‖A.step Q (Qrom.Reprogram.before A xor H Q) (x,y,w)‖^2

theorem observed_nn (H : Hash) (w : W) : 0 ≤ observed A Q H w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem observed_anchor {P : W → Hash → Prop} {H : Hash} {w : W} (ok : P w H) :
    Extract.anchor A Q P H w = observed A Q H w := by
  simp only [Extract.anchor,observed,proj,ite_eq_left ok]

private theorem below {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → ℝ)
    (all : ∀ y, f y ≤ 1) (y : Y) (old : f y < 1) : avg f < 1 := by
  have strict : avg f < avg (fun _ : Y => (1:ℝ)) := by
    unfold avg
    exact div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun j _ => all j) ⟨y,Finset.mem_univ _,old⟩) (by positivity)
  rwa [avg_const] at strict

attribute [local irreducible] chance avg

variable (a : Profile) (d : Digest64) (P : W → Hash → Prop) (H : Hash)

/-- The unchanged digest is one distinguished failure. -/
theorem chance_lt_one (i : Index a) : chance A Q a d P H i < 1 := by
  let f := fun y : Digest64 =>
    if QuadShell.draw y = QuadShell.draw (H (addr d i)) then (0:ℝ)
    else Extract.acceptAt A Q P (replace H d i y)
  have all (y : Digest64) : f y ≤ 1 := by
    unfold f
    split
    · exact zero_le_one
    · exact (Extract.bounds ..).2
  have old : f (H (addr d i)) < 1 := by
    rw [show f (H (addr d i)) = 0 from ite_eq_left rfl]
    exact zero_lt_one
  rw [chance]
  exact below f all _ old

variable {R : ℕ} (t : Delays a R) (w : W) (zs : Replies W a)

def Measured :=
  0 < observed A Q H w ∧ ∀ i, 0 < observed A Q (replace H d i (zs i).1) (zs i).2

theorem weight_formula (fit : count t ≤ R) (ok : Supported a d P H w zs) :
    weight A Q a d P H t w zs =
      observed A Q H w *
        ∏ i, ((1-chance A Q a d P H i)^(t i).val *
          (observed A Q (replace H d i (zs i).1) (zs i).2 / Fintype.card Digest64)) := by
  rw [weight,ite_eq_left fit,observed_anchor A Q ok.1]
  refine congrArg (observed A Q H w * ·) (Finset.prod_congr rfl fun i _ => ?_)
  have ne := (ok.2 i).2.1
  rw [replace_at] at ne
  rw [fresh,ite_eq_right ne,observed_anchor A Q (ok.2 i).1]

theorem weight_positive :
    0 < weight A Q a d P H t w zs ↔
      count t ≤ R ∧ Supported a d P H w zs ∧ Measured A Q a d H w zs := by
  constructor
  · intro pos
    obtain ⟨fit,ok⟩ := support A Q a d P H t w zs pos.ne'
    rw [weight_formula A Q a d P H t w zs fit ok] at pos
    refine ⟨fit,ok,lt_of_le_of_ne (observed_nn ..) (left_ne_zero_of_mul pos.ne').symm,?_⟩
    intro i
    have nz := right_ne_zero_of_mul
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul pos.ne') i (Finset.mem_univ _))
    exact lt_of_le_of_ne (observed_nn ..) fun eq => nz (by rw [← eq,zero_div])
  · rintro ⟨fit,ok,anchor,others⟩
    rw [weight_formula A Q a d P H t w zs fit ok]
    refine mul_pos anchor (Finset.prod_pos fun i _ => ?_)
    exact mul_pos (pow_pos (sub_pos.mpr (chance_lt_one A Q a d P H i)) _)
      (div_pos (others i) (by positivity))

end Cryptix.CertiAkita.Direct.Fork.Tail
