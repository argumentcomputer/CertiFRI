import CryptixProofs.CertiAkita.DirectFoldBinaryPaths
import CryptixProofs.CertiAkita.QuadPartialBoundRing
import CryptixProofs.CertiAkita.QuadSuccessorRows

/-!
# Binary equations on the registered array

Each path takes its own two blocks from the physical suffix. Their
signed digit recompositions and both matrix images are the operations
used by the successor path equations over the base field. Extension
to the quadratic field is applied only to the resulting scalars.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (F K L scalar)
open QuadSuccessor (load decodeBits Columns)
open QuadSuccessor.Radix16.Fusion (PathIndex)
open QuadTrace (convolution convolutionTerm)
open DigitCheck (Shape)

variable {n d m : ℕ}

theorem binaryDecode_cells (shape : n*d = 128*m) (u : Array F) (base off : ℕ) (j : Fin m) :
    binaryDecode off (fun i => cell u (base+i)) j =
      algebraMap K L (decodeBits shape (load u (base+off)) j) := by
  rw [binaryDecode,decodeBits,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,map_ofNat,cell,load,Nat.add_assoc (base+off),
    QuadCompress.position_val,Nat.add_assoc]

private theorem array_default (v : Array F) (i : ℕ) :
    v[i]! = v.getD i 0 := by
  by_cases valid : i < v.size
  · rw [getElem!_pos v i valid,Array.getElem_eq_getD 0]
  · rw [getElem!_neg v i valid,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega)]
    rfl

private theorem map_convolution (x y : Fin d → K) (j : Fin d) :
    algebraMap K L (convolution x y j) =
      convolution (fun i => algebraMap K L (y i)) (fun i => algebraMap K L (x i)) j := by
  rw [QuadPartial.convolution_comm,convolution,convolution,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold convolutionTerm
  split <;> simp only [map_neg,map_mul]

theorem binaryAction_cells (setup u : Array F) (n base off : ℕ) (j : Fin d) :
    binaryAction setup n off (fun i => cell u (base+i)) j =
      algebraMap K L (scalar (Poly.action (QuadCompress.matrix setup d n)
        (load u (base+off)) 0 j)) := by
  rw [binaryAction,QuadMatrixCommit.action_field,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_convolution]
  have left (k : Fin d) : setup[d*i.val+k.val]! = QuadCompress.matrix setup d n 0 i k := by
    rw [Nat.mul_comm d,QuadCompress.matrix_eq,array_default]
  have right (k : Fin d) : cell u (base+(off+(d*i.val+k.val))) =
      algebraMap K L (scalar (load u (base+off) (n:=n) i k)) := by
    rw [cell,load,Nat.mul_comm i.val,Nat.add_assoc (base+off),Nat.add_assoc]
  simp only [left,right,QuadProduct.lift,QuadField.model_embed]

def binaryCells (s : Shape) (u setup : Array F) (first second : ℕ) : PathIndex → L :=
  let x : Columns 32 1024 := load u (4*s.rows+first)
  let y : Columns 16 256 := load u (4*s.rows+second)
  Sum.elim (fun j => algebraMap K L (decodeBits (by decide) x j))
    (Sum.elim (fun j => algebraMap K L (decodeBits (by decide) y j -
      scalar (Poly.action (QuadCompress.matrix setup 32 1024) x 0 j)))
      (fun j => algebraMap K L (scalar (Poly.action (QuadCompress.matrix setup 16 256) y 0 j))))

theorem binaryPath_cells (s : Shape) (u setup : Array F) (first second : ℕ) (j : PathIndex) :
    binaryPath setup first second (fun i => cell u (4*s.rows+i)) j =
      binaryCells s u setup first second j := by
  rcases j with j|j|j <;> simp only [binaryPath,binaryCells,Sum.elim_inl,Sum.elim_inr]
  · exact binaryDecode_cells (by decide : 1024*32 = 128*256) u _ _ j
  · rw [map_sub,binaryAction_cells,binaryDecode_cells (by decide : 256*16 = 128*32)]
  · exact binaryAction_cells setup u _ _ _ j

end Cryptix.CertiAkita.Direct.Product.Fold
