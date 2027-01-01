import CryptixProofs.CertiAkita.DirectTailRows
import CryptixProofs.CertiAkita.DirectFoldPhysical

/-!
# The two paths loaded from a packed-tail array

The earlier commitment uses 32 radix-16 planes for each of four
quarters. The opening uses eight radix-65536 planes for each of two
extension coordinates. Both paths have 256 input equations followed
by 32 compression equations and 16 output coefficients. No range
hypothesis is needed for these field equations.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L scalar model)
open Product (bank cell)
open Product.Fold (Row Pick outerImage pick_outerTerms wantPath rowAction
  binaryPath binaryDecode_cells binaryAction_cells)
open QuadSuccessor (Path load decodeBits)
open QuadSuccessor.Radix16.Fusion (PathIndex row_iff rowError)
open Reduction.Projection (Grid)

def pathWeight (w : ℕ → L) (a : Profile) (s : Array F) (g : Grid) :=
  outerImage w s 256 (1024+16*blocks a) 1024 (128*blocks a) (16*blocks a) g.lo g.hi

theorem pick_paths (w : ℕ → L) (a : Profile) (s : Array F) (g : Grid) :
    Pick w 0 (fun x => paths a s (bank x) g) (pathWeight w a s g) :=
  pick_outerTerms w s (le_refl 256) _ _ _ _ g.lo g.hi

def loadedPath (a : Profile) (u : Array F) (width start first second : ℕ) : Path width :=
  ⟨load u (start*256),load u (offset a+first),load u (offset a+second)⟩

def pathF (a : Profile) (u : Array F) :=
  loadedPath a u (16*blocks a) (1024+16*blocks a) 0 65536

def pathH (a : Profile) (u : Array F) :=
  loadedPath a u (2*blocks a) 1024 32768 69632

def pathValue (s : Array F) {w : ℕ} (p : Path w) : PathIndex → L :=
  Sum.elim (fun j => algebraMap K L (decodeBits (by decide) p.first j -
      scalar (Poly.action (QuadMatrixCommit.matrix s 256 w) p.main 0 j)))
    (Sum.elim (fun j => algebraMap K L (decodeBits (by decide) p.second j -
      scalar (Poly.action (QuadCompress.matrix s 32 1024) p.first 0 j)))
      (fun j => algebraMap K L (scalar (Poly.action (QuadCompress.matrix s 16 256) p.second 0 j))))

def pathSide (a : Profile) (s u : Array F) : Row → L :=
  Sum.elim (pathValue s (pathF a u)) (Sum.elim (pathValue s (pathH a u)) (fun _ => 0))

theorem pathValue_iff (s : Array F) {w : ℕ} (p : Path w) (img : Image) :
    (∀ j, pathValue s p j = wantPath img j) ↔ p.Equations s img := by
  rw [← row_iff]
  refine forall_congr' fun j => ?_
  rcases j with j|j|j <;> simp only [pathValue,wantPath,rowError,Sum.elim_inl,Sum.elim_inr]
  rw [map_sub,sub_eq_zero,QuadField.model_embed,getElem!_pos img j.val j.isLt]
  rfl

theorem path_loaded (a : Profile) (s u : Array F) (w start first second : ℕ) (j : PathIndex) :
    binaryPath s first second (fun i => cell u (offset a+i)) j -
      Sum.elim (rowAction s u start (8*w)) (fun _ => 0) j =
      pathValue s (loadedPath a u w start first second) j := by
  rcases j with j|j|j <;>
    simp only [binaryPath,pathValue,loadedPath,Sum.elim_inl,Sum.elim_inr,sub_zero]
  · rw [binaryDecode_cells (by decide : 1024*32 = 128*256),map_sub,rowAction,
      QuadMatrixCommit.matrix_eq]
    rfl
  · rw [binaryDecode_cells (by decide : 256*16 = 128*32),binaryAction_cells,map_sub]
  · exact binaryAction_cells s u _ _ _ j

end Cryptix.CertiAkita.Direct.Tail.Rows
