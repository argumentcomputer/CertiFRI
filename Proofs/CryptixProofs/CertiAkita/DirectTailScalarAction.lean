import CryptixProofs.CertiAkita.DirectTailScalarContract
import CryptixProofs.CertiAkita.DirectSignedResponseAction

/-!
# The setup action on the live packed tail

The predecessor vector has one signed input per position and uses
the first 256 columns of the setup. Multiplying the honest response
by that matrix equals folding the live predecessor products.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open QuadField (p scalar)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (planes outer)
open DigitCheck (shape)
open Product.Fold (carrierCells carrierFold signedAction)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)

def liveBlock (v : Array F) (b : ℕ) : Columns 1024 256 :=
  fun i k => v.getD ((b*256+i.val)*1024+k.val) 0

def blockProduct (s v : Array F) (b : ℕ) (j : Fin 1024) : F :=
  Poly.action (QuadCompress.matrix s 1024 256) (liveBlock v b) 0 j

def liveImages (a : Profile) (s v : Array F) : Array F :=
  (Vector.ofFn fun b : Fin (blocks a) =>
    Poly.Packed.row (QuadCompress.matrix s 1024 256 0) (liveBlock v b.val)).flatten.toArray

def liveCommit (a : Profile) (s v : Array F) : Image :=
  QuadCompress.compress s (outer s (liveImages a s v) (blocks a))

theorem liveImages_size (a : Profile) (s v : Array F) :
    (liveImages a s v).size = blocks a * 1024 := Vector.size_toArray _

theorem liveImages_at (a : Profile) (s v : Array F) (b : Fin (blocks a)) (j : Fin 1024) :
    (liveImages a s v).getD (b.val*1024+j.val) 0 = blockProduct s v b.val j := by
  have lt : b.val*1024+j.val < (liveImages a s v).size := by rw [liveImages_size];omega
  rw [← Array.getElem_eq_getD (h:=lt)]
  simp only [liveImages,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (b.val*1024+j.val)/1024 = b.val by omega,
    show (b.val*1024+j.val)%1024 = j.val by omega]
  exact Poly.Packed.row_correct _ _ 0 j

theorem registry_product (a : Profile) (s v : Array F)
    (b : Fin (ExtractRegistry.blocks (shape .second a))) (j : Fin 1024) :
    (ExtractRegistry.images (shape .second a) s v).getD (b.val*1024+j.val) 0 =
    blockProduct s v b.val j :=
  ExtractRegistry.images_at (shape .second a) s v b j

theorem action_block (s v : Array F) (b : ℕ) :
    signedAction s (carrierCells 256 v b) = fun j => scalar (blockProduct s v b j) := by
  funext j
  rw [blockProduct,QuadMatrixCommit.action_field]
  rfl

theorem honest_action (a : Profile) (s v : Array F) (ch : Fin (blocks a) → Fin 256 → K)
    (j : Fin 1024) :
    signedAction s (carrierFold 256 v ch) j =
      ∑ b : Fin (blocks a), convolution (iota (ch b))
        (fun k => scalar (blockProduct s v b.val k)) j := by
  unfold carrierFold
  rw [Product.Fold.signedAction_distributes]
  simp only [action_block]

end Cryptix.CertiAkita.Direct.Tail
