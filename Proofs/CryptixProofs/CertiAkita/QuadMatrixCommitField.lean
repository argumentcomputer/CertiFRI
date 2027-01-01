import CryptixProofs.CertiAkita.QuadMatrixCommitRows
import CryptixProofs.CertiAkita.QuadProductRing

/-!
# Matrix equations over the p275 field

Each digit term is an ordinary signed negacyclic convolution. The
setup coefficient is indexed by the summation variable in the
convolution, so the digit polynomial is the first argument. The
outer expression is indexed by block, native subcolumn and plane.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (p F K scalar)
open QuadProduct (lift)

variable {d w n : ℕ}

private theorem scalar_sum (n : ℕ) (f : ℕ → F) :
    scalar (Poly.sum n f) = ∑ i : Fin n, scalar (f i.val) := by
  induction n with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty,QuadField.scalar_zero]
  | succ n ih =>
    rw [Poly.sum,QuadField.scalar_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem action_field (a : RingMatrix p d 1 w) (x : Fin w → Poly p d) (k : Fin d) :
    scalar (Poly.action a x 0 k) =
      ∑ j : Fin w, QuadTrace.convolution (lift (x j)) (lift (a 0 j)) k := by
  rw [Poly.action,Poly.addRows,scalar_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Poly.column,j.isLt,↓reduceDIte]
  exact congrFun (QuadProduct.mul_convolution (x j) (a 0 j)) k

def term (setup : Array F) (j : ℕ) (i : Fin 8) (v : Fin d → F) (k : Fin d) : K :=
  QuadTrace.convolution (fun r => (signed (v r) i : K))
    (fun r => scalar (setup.getD ((8*j+i.val)*d+r.val) 0)) k

attribute [local irreducible] QuadTrace.convolution Poly.Packed.row

theorem row_formula (setup v : Array F) (w start : ℕ) (k : Fin d) :
    scalar (row setup v d w start)[k.val] =
      ∑ j : Fin w, ∑ i : Fin 8, term setup j.val i
        (fun r => v.getD ((start+j.val)*d+r.val) 0) k := by
  rw [row_eq,action_field,← Equiv.sum_comp (slots w),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have col : lift (digits v d w start (slot j i)) =
      fun r : Fin d => (signed (v.getD ((start+j.val)*d+r.val) 0) i : K) := by
    funext r
    rw [QuadProduct.lift,digits_eq,signed_cast]
  change QuadTrace.convolution (lift (digits v d w start (slot j i)))
    (lift (matrix setup d w 0 (slot j i))) k = _
  rw [col]
  rfl

def innerValue (setup cells : Array F) (m block : ℕ) (k : Fin 1024) : K :=
  ∑ j : Fin m, ∑ i : Fin 8, term setup j.val i
    (fun r => cells.getD ((block*m+j.val)*1024+r.val) 0) k

def outerValue (setup : Array F) (T : Fin n → Fin 1024 → F) (k : Fin 256) : K :=
  ∑ b : Fin n, ∑ s : Fin 4, ∑ i : Fin 8, term setup (4*b.val+s.val) i
    (fun r => T b (within s r)) k

def table (setup cells : Array F) (m n : ℕ) : Fin n → Fin 1024 → F :=
  fun b k => (inner setup cells m b.val)[k.val]

theorem inner_formula (setup cells : Array F) (m block : ℕ) (k : Fin 1024) :
    scalar (inner setup cells m block)[k.val] = innerValue setup cells m block k :=
  row_formula setup cells m (block*m) k

theorem outer_formula (setup cells : Array F) (m n : ℕ) (k : Fin 256) :
    scalar (outer setup (images setup cells m n) n)[k.val] =
      outerValue setup (table setup cells m n) k := by
  rw [outer,row_formula,← Equiv.sum_comp (natives n),Fintype.sum_prod_type,outerValue]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have sub : (fun r : Fin 256 => (images setup cells m n).getD
      ((0+(native b s).val)*256+r.val) 0) =
      fun r => table setup cells m n b (within s r) := by
    funext r
    have eq : (0+(native b s).val)*256+r.val = b.val*1024+(within s r).val := by
      dsimp [native,within]
      omega
    rw [eq,Array.getD_eq_getD_getElem?,images_at,Option.getD_some]
    rfl
  change term setup (native b s).val i (fun r : Fin 256 =>
    (images setup cells m n).getD ((0+(native b s).val)*256+r.val) 0) k = _
  rw [sub]
  rfl

end Cryptix.CertiAkita.QuadMatrixCommit
