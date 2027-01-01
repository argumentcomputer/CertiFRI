import CryptixProofs.CertiAkita.DirectForkBudgetRealize

/-!
# Resolving every failed preparation in the PLane03 waiting law

Each failed attempt records the sampled digest and measured work.
Marginalizing over those histories gives exactly the shared-budget
family weight. The prover is prepared anew on every attempt.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail.Budget

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (xor)
open ExtractMeter (Strategy keyWidth refreshTicks Refresh)
open Meter (Step Cost)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind trace_length_le)
open Shallow.ShellAdvantage.Shared (count)
open scoped Classical

open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)

variable {W : Type} [Fintype W] (C : Strategy W) {a : Profile} (d : Digest64)
    (P : W → Hash → Prop) (H : Hash)

def accepted (i : Index a) (z : Digest64 × W) :=
  changed H d i z.1 = true ∧ P z.2 (replace H d i z.1)

def atom (i : Index a) (z : Digest64 × W) :=
  (∑ x : Space, ∑ y : Digest64, ‖corrected H d i z.1 C (x,y,z.2)‖^2) /
    Fintype.card Digest64

theorem atom_eq (i : Index a) (z : Digest64 × W) :
    atom C d H i z =
      Extract.anchor C.prover C.calls (fun _ _ => True) (replace H d i z.1) z.2 /
        Fintype.card Digest64 := by
  rw [atom,corrected_mass,observed_anchor _ _ trivial]

theorem atom_sum (i : Index a) : (∑ z, atom C d H i z) = 1 := by
  have unit (G : Hash) : Extract.acceptAt C.prover C.calls (fun _ _ => True) G = 1 := by
    simp only [Extract.acceptAt,measProb,sqNorm,proj,ite_true]
    exact Qrom.Reprogram.before_unit C.prover xor G C.calls
  rw [Fintype.sum_prod_type]
  simp only [atom_eq,← Finset.sum_div,Extract.anchor_sum,unit,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem fresh_atom (i : Index a) (z : Digest64 × W) :
    fresh C.prover C.calls a d P H i z =
      if accepted d P H i z then atom C d H i z else 0 := by
  rw [accepted,changed_iff,fresh,atom_eq]
  by_cases same : QuadShell.draw z.1 = QuadShell.draw (H (addr d i))
  · rw [ite_eq_left same,ite_eq_right (fun h => h.1 same)]
  rw [ite_eq_right same]
  by_cases ok : P z.2 (replace H d i z.1)
  · rw [ite_eq_left ⟨same,ok⟩,observed_anchor _ _ ok,observed_anchor _ _ trivial]
  · have empty : Extract.anchor C.prover C.calls P (replace H d i z.1) z.2 = 0 := by
      by_contra nz
      exact ok (Extract.anchor_ok _ _ _ _ _ nz)
    rw [ite_eq_right (fun h => ok h.2),empty,zero_div]

def failed (i : Index a) (z : Digest64 × W) :=
  if accepted d P H i z then 0 else atom C d H i z

theorem failed_sum (i : Index a) :
    (∑ z, failed C d P H i z) = 1 - chance C.prover C.calls a d P H i := by
  rw [eq_sub_iff_add_eq,← fresh_sum,← Finset.sum_add_distrib,← atom_sum C d H i]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [failed,fresh_atom]
  split <;> first | exact zero_add _ | exact add_zero _

abbrev Misses (W : Type) {a : Profile} {R : ℕ} (t : Delays a R) :=
  ∀ i : Index a, Fin (t i).val → Digest64 × W

variable {R : ℕ} (t : Delays a R) (w : W) (zs : Replies W a)

def paths (earlier : Misses W t) :=
  if count t ≤ R then Extract.anchor C.prover C.calls P H w *
    ∏ i, ((∏ j, failed C d P H i (earlier i j)) * fresh C.prover C.calls a d P H i (zs i))
  else 0

theorem marginal :
    (∑ earlier, paths C d P H t w zs earlier) = weight C.prover C.calls a d P H t w zs := by
  unfold paths weight
  by_cases fit : count t ≤ R
  · simp only [ite_eq_left fit,← Finset.mul_sum]
    have row (i : Index a) :
        (1-chance C.prover C.calls a d P H i)^(t i).val *
            fresh C.prover C.calls a d P H i (zs i) =
          ∑ f : Fin (t i).val → Digest64 × W, (∏ j, failed C d P H i (f j)) *
            fresh C.prover C.calls a d P H i (zs i) := by
      rw [← Finset.sum_mul,← Fintype.prod_sum (κ := fun _ : Fin (t i).val => Digest64 × W)
        (fun _ z => failed C d P H i z)]
      simp only [failed_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    simp_rw [row]
    rw [Fintype.prod_sum]
  · simp only [ite_eq_right fit,Finset.sum_const_zero]

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget
