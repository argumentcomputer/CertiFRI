import CryptixProofs.CertiAkita.QuadWeightTables

/-!
# Quadratic final contraction

The first loop pairs all 25 components and includes the reduction
factor for X^5 = 3. The descending fold on the 704 probes makes
probe zero the coefficient of w and probe 703 the coefficient of w^704.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (Fp5Model)
open QuadField (E L model embed model_embed model_add model_mul model_zero)
open QuadKernel (powers weight)
open LinkLift (factor slot)

def term (s : E) (l h : QuadKernel.Marginal) (i j : ℕ) : E :=
  let c := if 5 ≤ i+j then embed 3 else embed 1
  c * (l.limbs.getD i 0 * h.limbs.getD j 0) * (powers s 4).getD ((i+j)%5) 0

def moment (s : E) (l h : QuadKernel.Marginal) : E :=
  (List.range 5).foldl (fun x i =>
    (List.range 5).foldl (fun y j => y + term s l h i j) x) 0

private theorem embedded (n : ℕ) :
    model (embed (Fin.ofNat QuadField.p n)) = (n : L) := by
  rw [model_embed,QuadField.scalar_nat,map_natCast]

theorem term_model (s : E) (l h : QuadKernel.Marginal) (i j : Fin 5) :
    model (term s l h i.val j.val) =
      (factor i j : L) * (model (l.limbs.getD i.val 0) * model (h.limbs.getD j.val 0)) *
        model s ^ (slot i j).val := by
  have coeff : model (if 5 ≤ i.val+j.val then embed 3 else embed 1) = (factor i j : L) := by
    unfold factor
    split
    · rw [Int.cast_ofNat]
      exact (embedded 3).trans (by norm_num)
    · rw [Int.cast_one]
      exact QuadField.model_one
  rw [term,model_mul,model_mul,model_mul,coeff,
    (powers_spec s 4).2 ((i.val+j.val)%5) (by omega)]
  rfl

theorem moment_model (s : E) (l h : QuadKernel.Marginal) :
    model (moment s l h) =
      ∑ i : Fin 5, ∑ j : Fin 5, (factor i j : L) *
        (model (l.limbs.getD i.val 0) * model (h.limbs.getD j.val 0)) *
        model s ^ (slot i j).val := by
  let step := fun (x : E) (i : ℕ) =>
    (List.range 5).foldl (fun y j => y + term s l h i j) x
  let cell := fun i => ∑ j : Fin 5, model (term s l h i j.val)
  have row (x : E) (i : ℕ) (_ : i < 5) : model (step x i) = model x + cell i :=
    fold_sum 5 (fun y j => y + term s l h i j)
      (fun j => model (term s l h i j)) x (fun _ _ _ => model_add ..)
  refine (fold_sum 5 step cell 0 row).trans ?_
  rw [model_zero,zero_add]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term_model s l h i j

def ordered (n : ℕ) (w : E) (f : ℕ → E) :=
  (List.range n).foldr (fun j y => (f j + y)*w) 0

theorem ordered_model (n : ℕ) (w : E) (f : ℕ → E) :
    model (ordered n w f) = ∑ j : Fin n, model w^(j.val+1) * model (f j.val) := by
  induction n generalizing f with
  | zero => simp [ordered]
  | succ n ih =>
    have step : ordered (n+1) w f = (f 0 + ordered n w (fun i => f (i+1)))*w := by
      rw [ordered,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
      rfl
    rw [step,model_mul,model_add,ih,Fin.sum_univ_succ,add_mul,Finset.sum_mul,
      Fin.val_zero,Nat.zero_add,pow_one,mul_comm (model (f 0))]
    apply congrArg (model w * model (f 0) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ (model w) (i.val+1)]
    ac_rfl

variable {I J : Type} [Fintype I] [Fintype J]

theorem weight_model (s w : E) {r : L} {l h : QuadKernel.Marginal}
    {u : I → L} {v : J → L} {A : I → Fp5Model} {B : J → Fp5Model}
    {d : I → Fin 704 → Bool} {e : J → Fin 704 → Bool}
    (lo : Marginal l u A d r) (hi : Marginal h v B e r) :
    model (weight s w l h) = contract u v A B d e r (model s) (model w) := by
  have four : model (embed 4) = 4 := (embedded 4).trans (by norm_num)
  change model (embed 4 * moment s l h + ordered 704 w
    (fun j => l.signs.getD j 0 * h.signs.getD j 0)) = _
  rw [model_add,model_mul,four,moment_model,ordered_model,contract]
  simp only [model_mul,lo.limbs,hi.limbs,lo.signs,hi.signs]

end Cryptix.CertiAkita.QuadWeight
