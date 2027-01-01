import CryptixProofs.CertiAkita.QuadPartialResponse
import CryptixProofs.CertiAkita.QuadShellValid

/-!
# Coefficient height under a stride-four signed challenge

Only one residue class modulo four contributes to a fixed output
coefficient. Exactly 64 carrier coefficients have nonzero magnitude.
Their signs and the negacyclic wrap do not affect the bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadField (p F K scalar)
open QuadShell (Challenge Valid isUnit)
open QuadTrace (convolution convolutionTerm)
open QuadProduct (lift)

theorem center_sum {I : Type} [Fintype I] (f : I → K) :
    (∑ i, f i).valMinAbs.natAbs ≤ ∑ i, (f i).valMinAbs.natAbs := by
  classical
  suffices ∀ s : Finset I, (∑ i ∈ s, f i).valMinAbs.natAbs ≤
      ∑ i ∈ s, (f i).valMinAbs.natAbs from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh]
    exact (ZMod.natAbs_valMinAbs_add_le ..).trans
      ((Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _))

private def cost (x : F) : ℕ := if isUnit x then 1 else 0

private theorem cost_list (xs : List F) :
    (xs.map cost).sum = (xs.filter isUnit).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases h : isUnit x <;> simp [cost,h,Nat.add_comm]

private theorem cost_vector {n : ℕ} (v : Vector F n) :
    (∑ i : Fin n, cost (v.get i)) = (v.toList.filter isUnit).length := by
  have list : List.ofFn v.get = v.toList := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn,Vector.getElem_toList]
    rfl
  rw [← List.sum_ofFn]
  change (List.ofFn (cost ∘ v.get)).sum = _
  rw [← List.map_ofFn,list,cost_list]

private theorem cost_sum {v : Challenge} (valid : Valid v) :
    (∑ i : Fin 256, cost (v.get i)) = 64 :=
  (cost_vector v).trans valid.1

private theorem product_height {v : Challenge} (valid : Valid v) (i : Fin 256)
    {x : K} {r : ℕ} (small : x.valMinAbs.natAbs ≤ r) :
    (x * scalar (v.get i)).valMinAbs.natAbs ≤ cost (v.get i) * r := by
  rcases valid.coeff i with eq | eq | eq
  · rw [eq,QuadField.scalar_zero,mul_zero,ZMod.valMinAbs_zero]
    exact Nat.zero_le _
  · rw [eq,QuadField.scalar_one,mul_one,show cost 1 = 1 by decide,one_mul]
    exact small
  · rw [eq,QuadField.scalar_neg,QuadField.scalar_one,mul_neg,mul_one,
      ZMod.natAbs_valMinAbs_neg,show cost (-1) = 1 by decide,one_mul]
    exact small

private theorem lifted_comm {d : ℕ} (x y : Poly p d) :
    convolution (lift x) (lift y) = convolution (lift y) (lift x) := by
  rw [← QuadProduct.mul_convolution,← QuadProduct.mul_convolution,Poly.mul_comm]

theorem convolution_comm {d : ℕ} (x y : Fin d → K) :
    convolution x y = convolution y x :=
  lifted_comm (d := d) (fun i => x i) (fun i => y i)

theorem shell_height {v : Challenge} (valid : Valid v) (x : Fin 256 → K) {r : ℕ}
    (small : ∀ j, (x j).valMinAbs.natAbs ≤ r) (k : Fin 256) :
    (convolution (lift v.get) x k).valMinAbs.natAbs ≤ 64*r := by
  rw [convolution_comm,convolution]
  refine (center_sum _).trans ?_
  calc
    _ ≤ ∑ i : Fin 256, cost (v.get i)*r := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [convolutionTerm]
      split
      · exact product_height valid i (small _)
      · rw [ZMod.natAbs_valMinAbs_neg]
        exact product_height valid i (small _)
    _ = 64*r := by rw [← Finset.sum_mul,cost_sum valid]

theorem stride_height {v : Challenge} (valid : Valid v) (x : Fin 1024 → K) {r : ℕ}
    (small : ∀ j, (x j).valMinAbs.natAbs ≤ r) (k : Fin 1024) :
    (convolution (iota (lift v.get)) x k).valMinAbs.natAbs ≤ 64*r := by
  obtain ⟨⟨j,u⟩,rfl⟩ := coefficients.surjective k
  change (convolution (iota (lift v.get)) x (coefficient j u)).valMinAbs.natAbs ≤ 64*r
  rw [carrier_mul]
  exact shell_height valid _ (fun i => small (coefficient i u)) j

end Cryptix.CertiAkita.QuadPartial
