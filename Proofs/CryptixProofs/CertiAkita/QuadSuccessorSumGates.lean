import CryptixProofs.CertiAkita.QuadSuccessorSumCube

/-!
# Five lanes and their exact algebraic targets

Lane zero contains only the binary tail. The other four lanes are
adjacent entries at each main address. The square-product table is
formed at Boolean entries before any multilinear interpolation.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

def q8 {R : Type} [CommRing R] (s : R) :=
  ∏ i : Fin 8, (s - (i.val : R)*((i.val : R)+1))

def gate {R : Type} [CommRing R] (phase : Phase) (j : Fin 5) (x : R) :=
  match phase with
  | .range => if j = 0 then x else q8 x
  | .square => x*(x+1)

theorem map_gate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (phase : Phase) (j : Fin 5) (x : R) : f (gate phase j x) = gate phase j (f x) := by
  cases phase <;> simp [gate,q8,apply_ite f]

theorem model_q8 (x : E) : model (paired x) = q8 (model x) := by
  have num (n : ℕ) : model (QuadField.embed (Fin.ofNat QuadField.p n)) = (n : L) := by
    rw [QuadField.model_embed,QuadField.scalar_nat,map_natCast]
  have atNum (n : ℕ) : model (x - QuadField.embed (Fin.ofNat QuadField.p n)) =
      model x - (n : L) := by rw [QuadField.model_sub,num]
  simp only [paired,QuadField.model_mul]
  erw [atNum 2,atNum 6,atNum 12,atNum 20,atNum 30,atNum 42,atNum 56]
  norm_num [q8,Fin.prod_univ_succ]
  ring

theorem model_gate (p : Phase) (v : Values) (j : Fin 5) :
    model (applyGate p v j) = gate p j (model (v j)) := by
  cases p <;> simp [applyGate,gate,apply_ite model,model_q8]

def combine (b : L) (v : Fin 5 → L) := ∑ j, b^j.val * v j

theorem model_mix (b : E) (v : Values) :
    model (mix b v) = combine (model b) (fun j => model (v j)) := by
  simp only [mix,QuadField.model_mul,QuadField.model_add,combine,Fin.sum_univ_succ]
  change _ = (model b)^0*model (v 0) + ((model b)^1*model (v 1) +
    ((model b)^2*model (v 2) + ((model b)^3*model (v 3) + ((model b)^4*model (v 4) + 0))))
  ring

def lanes (a : Profile) (u : Array F) : Table (dimension a) :=
  fun i => if hi : i.val < binaryStart a then Fin.cases 0 (aux a u ⟨i.val,hi⟩)
    else Fin.cases (scalar ((compact a u).getD i.val 0)) (fun _ => 0)

def applyTable {n : ℕ} (p : Phase) (t : Table n) : Table n := fun i j => gate p j (t i j)

def squares (a : Profile) (u : Array F) := applyTable .square (lanes a u)

def targets (a : Profile) (u : Array F) := applyTable .range (squares a u)

theorem q8_zero : q8 (0 : K) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 8))
  simp

theorem error_at (a : Profile) (u : Array F) (i : Fin (2^dimension a)) (j : Fin 5) :
    errors a u i j = targets a u i j + (if j = 0 then 0 else targets a u i 0) := by
  have projected (h : i.val < binaryStart a) :
      scalar ((compact a u).getD i.val 0) = Nibble.project (aux a u ⟨i.val,h⟩) := by
    rw [compact_at _ _ (h.trans (Nibble.main_lt a)),ite_eq_left h,scalar_project]
    rfl
  by_cases h : i.val < binaryStart a
  · cases j using Fin.cases with
    | zero =>
      simp only [errors,Nibble.residual,dite_eq_left h,Fin.cases_zero,projected h,
        sub_self,targets,applyTable,squares,gate,lanes,ite_true,zero_mul,add_zero]
    | succ j =>
      simp only [errors,Nibble.residual,h,dite_true,Fin.cases_succ,targets,applyTable,squares,
        gate,lanes,Fin.succ_ne_zero,↓reduceIte,Fin.cases_zero,
        zero_mul,add_zero]
      rfl
  · cases j using Fin.cases <;>
      simp [errors,Nibble.residual,h,targets,applyTable,squares,gate,lanes,q8_zero,Nibble.pair]

theorem zero_test (a : Profile) (u : Array F) (xs : List E)
    (h : ∀ j, value (targets a u) j (xs.map model) = 0) : ZeroTest a u xs := by
  intro j
  have eq := h j
  have zero := h 0
  unfold value at eq zero ⊢
  by_cases hj : j = 0
  · subst j
    simp only [error_at,ite_true,add_zero]
    exact zero
  · simp only [error_at,ite_eq_right hj,map_add,mul_add,Finset.sum_add_distrib,eq,zero,add_zero]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
