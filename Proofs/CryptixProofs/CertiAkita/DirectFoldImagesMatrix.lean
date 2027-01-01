import CryptixProofs.CertiAkita.DirectFoldImagesPaths
import CryptixProofs.CertiAkita.DirectFoldPanel

/-!
# Applying a setup matrix to the two digit panels

Each row uses a negacyclic convolution with a single 256-coefficient
block from the same setup. The transpose identity evaluates this
linear map on a grid, so the linear combination over the cube agrees
with the action on the physical panel, including its translation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

open QuadTrace (convolution convolutionTerm)
open QuadSuccessor.Radix16.Fusion (transpose_dot)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape)

private def convRow {d : ℕ} (x : Fin d → L) (i : Fin d) : (Fin d → L) →ₗ[L] L where
  toFun y := convolution y x i
  map_add' y z := by
    rw [convolution,convolution,convolution,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold convolutionTerm
    split <;> simp only [Pi.add_apply,add_mul,neg_add]
  map_smul' a y := by
    rw [convolution,convolution,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold convolutionTerm
    split <;> simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_neg]

def setupBlock (s : Array F) (j : ℕ) (k : Fin 256) : L :=
  model (QuadField.embed s[256*j+k.val]!)

def pathAction (s : Array F) (start count : ℕ) (i : Fin 256) : Panel →ₗ[L] L where
  toFun x := ∑ j : Fin count, convRow (setupBlock s j.val) i (x (start+j.val))
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]

theorem pathAction_apply (s : Array F) (start count : ℕ) (i : Fin 256) (x : Panel) :
    pathAction s start count i x =
      ∑ j : Fin count, convolution (x (start+j.val)) (setupBlock s j.val) i := rfl

private theorem conv_grid (s : Array F) (j : ℕ) (g : Grid) (i : Fin 256) :
    convRow (setupBlock s j) i (fun k => model g.lo[k.val]!) =
      dot (spike i.val) 0 256 s (256*j) (fun k => g.lo[k]!) := by
  unfold dot twist
  rw [← transpose_dot]
  simp only [spike,Fin.val_inj,Nat.zero_add,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rfl

theorem pathAction_grid (s : Array F) (start count : ℕ) (g : Grid) (i : Fin 256) :
    pathAction s start count i (panel g) = pathDot s start count g i := by
  change (∑ j : Fin count, convRow (setupBlock s j.val) i (panel g (start+j.val))) = _
  unfold pathDot
  refine Finset.sum_congr rfl fun j _ => ?_
  have row : panel g (start+j.val) =
      model g.hi[start+j.val]! • (fun k : Fin 256 => model g.lo[k.val]!) := by
    funext k
    exact mul_comm _ _
  rw [row,map_smul,smul_eq_mul,conv_grid]

theorem pathAction_compact (s : Array F) (start count : ℕ) (i : Fin 256)
    (t : Shape) (a : Profile) (u : Array F) :
    pathAction s start count i (compactPanel t a u) =
      against t u (fun xs => model (nibble xs) * pathDot s start count (grid (xs.drop 2)) i) +
        model (scalar 2184) * pathDot s start count (ones a) i := by
  simp only [compactPanel,map_add,map_sum,map_smul,smul_eq_mul,pathAction_grid,against]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

theorem pathAction_plain (s : Array F) (start count : ℕ) (i : Fin 256)
    (t : Shape) (u : Array F) :
    pathAction s start count i (plainPanel t u) =
      against t u (fun xs => pathDot s start count (grid xs) i) := by
  simp only [plainPanel,map_sum,map_smul,smul_eq_mul,pathAction_grid,against]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Cryptix.CertiAkita.Direct.Product.Fold
