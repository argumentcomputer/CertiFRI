import CryptixProofs.CertiAkita.DirectFoldResponseRows

/-!
# Both response projections act linearly on one tensor

The row label chooses an image coefficient or a contraction
coefficient. The two compression paths and the evaluation row
ignore this tensor altogether.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open QuadTrace (convolution convolutionTerm)

theorem response₁_zero (h : Header) (setup : Array F) (low high : Array E)
    (k : ℕ) (small : k < 609) :
    response₁ (spike k) h setup low high = 0 := by
  unfold response₁
  exact response_else _ _ _ _ _ _ _ _ _ (.inl small)

theorem response₂_zero (h : Second.Header) (setup : Array F) (xs : List E)
    (k : ℕ) (small : k < 609) :
    response₂ (spike k) h setup xs = 0 := by
  unfold response₂
  exact response_else _ _ _ _ _ _ _ _ _ (.inl small)

abbrev ResponseTensor (m : ℕ) := Fin m → Fin 1024 → L

def imageMap (setup : Array F) (m : ℕ) (j : Fin 1024) : ResponseTensor m →ₗ[L] L where
  toFun z := responseImage setup z j
  map_add' z z' := by
    simp only [responseImage,convolution,Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    unfold convolutionTerm
    split <;> simp only [Pi.add_apply] <;> ring
  map_smul' c z := by
    simp only [responseImage,convolution,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    unfold convolutionTerm
    split <;> simp [mul_assoc]

def contractMap (m : ℕ) (factor : ℕ → E) (source : Array E) (j : Fin 256) :
    ResponseTensor m →ₗ[L] L where
  toFun z := responseContract factor source z j
  map_add' z z' := by
    simp only [responseContract,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [responseContract,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring

def responseMap (setup : Array F) (m : ℕ) (factor : ℕ → E) (source : Array E) :
    Row → ResponseTensor m →ₗ[L] L :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (imageMap setup m) (contractMap m factor source))))

theorem response_at (r : Row) (setup : Array F) (m limbs : ℕ) (factor : ℕ → E)
    (source radix low high : Array E) :
    responseRow (selectRow r) setup 1024 m limbs factor source radix low high =
      responseMap setup m factor source r (responseZ m limbs radix low high) := by
  unfold selectRow
  rcases r with j|j|j|j|j
  · rw [first_order]
    exact response_else _ _ _ _ _ _ _ _ _ (.inl (by omega))
  · rw [second_order]
    exact response_else _ _ _ _ _ _ _ _ _ (.inl (by omega))
  · rw [evaluation_order]
    exact response_else _ _ _ _ _ _ _ _ _ (.inl (by decide))
  · rw [image_order]
    exact response_image _ _ _ _ _ _ _ _ j
  · rw [contraction_order]
    exact response_contraction _ _ _ _ _ _ _ _ j

def responseMap₁ (h : Header) (setup : Array F) :=
  let xs := h.q.point
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let pos := eqTable ((xs.drop 10).take h.x.profile.width.log2)
  responseMap setup (8*h.x.profile.width) (fun i => pos[i/8]! * rad[i%8]!) (eqTable (xs.take 2))

def responseMap₂ (h : Second.Header) (setup : Array F) :=
  let p := h.previous.point
  let pos := eqTable ((p.drop 10).take 10)
  responseMap setup 1024 (fun i => pos[i]!) (eqTable (p.take 2))

def responseZ₁ (h : Header) (low high : Array E) :=
  responseZ (8*h.x.profile.width) 3 (powers (Reduction.Projection.scalar 65536) 8) low high

def responseZ₂ (xs : List E) :=
  responseZ 1024 5 (powers (Reduction.Projection.scalar 16) 32) (eqTable (xs.take 10))
    (eqTable (xs.drop 10))

theorem response₁_at (r : Row) (h : Header) (setup : Array F) (low high : Array E) :
    response₁ (selectRow r) h setup low high = responseMap₁ h setup r (responseZ₁ h low high) := by
  unfold response₁
  exact response_at r _ _ _ _ _ _ _ _

theorem response₂_at (r : Row) (h : Second.Header) (setup : Array F) (xs : List E) :
    response₂ (selectRow r) h setup xs = responseMap₂ h setup r (responseZ₂ xs) := by
  unfold response₂
  exact response_at r _ _ _ _ _ _ _ _

end Cryptix.CertiAkita.Direct.Product.Fold
