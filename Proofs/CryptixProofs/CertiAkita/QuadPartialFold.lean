import CryptixProofs.CertiAkita.QuadPartialCarrier

/-!
# Direct packing commutes with the carrier fold

One challenge polynomial per block acts on all positions by X ↦ X⁴
on the source side. Its coefficients are embedded into the quadratic
field on the partial side. The contraction equality is an identity
of all 256 coefficients for arbitrary challenges and source blocks.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (F K L scalar)
open QuadCube (basis)
open QuadTrace (convolution convolutionTerm)

abbrev Source (a : Profile) := Fin a.width → Fin 1024 → K
abbrev Challenges (a : Profile) := Fin a.width → Fin 256 → K

def block (a : Profile) (cells : Array F) (b : Fin a.width) : Source a :=
  fun pos k => scalar (cells.getD ((b.val*a.width+pos.val)*1024+k.val) 0)

def weight (a : Profile) (point : List L) (x : Fin a.width × Fin 4) : L :=
  basis (point.take 2) x.2.val * basis ((point.drop 10).take a.width.log2) x.1.val

def contract (a : Profile) (point : List L) (f : Source a) (j : Fin 256) : L :=
  ∑ x : Fin a.width × Fin 4, weight a point x *
    algebraMap K L (f x.1 (coefficient j x.2))

def liftCarrier (c : Fin 256 → K) : Fin 256 → L :=
  fun j => algebraMap K L (c j)

def mulSource (a : Profile) (c : Fin 256 → K) (f : Source a) : Source a :=
  fun pos => convolution (iota c) (f pos)

def folded (a : Profile) (cells : Array F) (c : Challenges a) : Source a :=
  fun pos k => ∑ b : Fin a.width, mulSource a (c b) (block a cells b) pos k

theorem contract_block (a : Profile) (cells : Array F) (point : List L) (b : Fin a.width) :
    contract a point (block a cells b) = e a cells point b := by
  funext j
  rw [contract,Fintype.sum_prod_type]
  rfl

variable {I : Type} [Fintype I]

theorem contract_sum (a : Profile) (point : List L) (f : I → Source a) (j : Fin 256) :
    contract a point (fun pos k => ∑ i, f i pos k) j =
      ∑ i, contract a point (f i) j := by
  simp only [contract,map_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem convolution_sum (c : Fin 256 → L) (f : I → Fin 256 → L) (j : Fin 256) :
    convolution c (fun k => ∑ i, f i k) j = ∑ i, convolution c (f i) j := by
  simp only [convolution]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases small : r.val ≤ j.val
  · simp only [convolutionTerm,dite_eq_left small,Finset.mul_sum]
  · simp only [convolutionTerm,dite_eq_right small,Finset.mul_sum,Finset.sum_neg_distrib]

theorem weighted_convolution (c f : Fin 256 → K) (w : L) (j : Fin 256) :
    w * algebraMap K L (convolution c f j) =
      convolution (liftCarrier c) (fun r => w * algebraMap K L (f r)) j := by
  rw [convolution,map_sum,Finset.mul_sum,convolution]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases small : r.val ≤ j.val
  · simp only [convolutionTerm,dite_eq_left small,liftCarrier,map_mul]
    exact mul_left_comm ..
  · simp only [convolutionTerm,dite_eq_right small,liftCarrier,map_neg,map_mul,mul_neg]
    exact congrArg Neg.neg (mul_left_comm ..)

attribute [local irreducible] convolution weight

/-- The direct contraction is linear over the carrier ring. -/
theorem contract_mul (a : Profile) (point : List L) (c : Fin 256 → K) (f : Source a) :
    contract a point (mulSource a c f) =
      convolution (liftCarrier c) (contract a point f) := by
  funext j
  have sum := convolution_sum (liftCarrier c) (fun x : Fin a.width × Fin 4 =>
    fun r => weight a point x * algebraMap K L (f x.1 (coefficient r x.2))) j
  refine Eq.trans ?_ sum.symm
  rw [contract]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulSource,carrier_mul]
  exact weighted_convolution c (fun r => f x.1 (coefficient r x.2)) (weight a point x) j

/-- The same block challenges give both sides of the folded consistency equation. -/
theorem fold_eq (a : Profile) (cells : Array F) (point : List L) (c : Challenges a) :
    contract a point (folded a cells c) =
      fun j => ∑ b : Fin a.width, convolution (liftCarrier (c b)) (e a cells point b) j := by
  funext j
  have sum := contract_sum a point (fun b => mulSource a (c b) (block a cells b)) j
  refine sum.trans ?_
  exact Finset.sum_congr rfl fun b _ => by rw [contract_mul,contract_block]

end Cryptix.CertiAkita.QuadPartial
