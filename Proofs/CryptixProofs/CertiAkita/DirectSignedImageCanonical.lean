import CryptixProofs.CertiAkita.DirectSignedImageDigits
import CryptixProofs.CertiAkita.DirectFoldDisputes

/-!
# Canonical image paths recover the actual predecessor products

Equality of the main path digits to the canonical path suffices
for all 1024 output coefficients in each block. The carried block
uses the first registry layout and a single signed digit at each
of its 1024 positions. The two path equalities are explicit inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (F K L scalar)
open DigitCheck (shape)
open QuadMatrixCommit (native within)
open ExtractRegistry (images blocks)

theorem imageWithin_slice (j : Fin 1024) : within (imageSlice j) (imageWithin j) = j :=
  Fin.ext (imageAddress j)

theorem decodedT₁_digit (a : Profile) (s cells u : Array F)
    (same : sourceF a u = initialF a s cells) (b : Fin a.width) (j : Fin 1024) (k : Fin 8) :
    signed u ((112*a.width+4*8*b.val+8*(imageSlice j).val+k.val)*256+(imageWithin j).val) =
      algebraMap K L (scalar (QuadMatrixCommit.digit
        (QuadMatrixCommit.inner s cells a.width b.val)[j.val] k.val)) := by
  have bound := imagePrefix₁ a b j (r:=112*a.width+4*8*b.val+8*(imageSlice j).val+k.val)
    (by omega)
  rw [signed_eq (shape .first a) u bound,cell]
  let addr := QuadMatrixCommit.slot (native b (imageSlice j)) k
  have read := congrFun (congrFun (congrArg QuadSuccessor.Path.main same) addr) (imageWithin j)
  change (packedWords (shape .first a) u).getD
    (112*a.width*256+addr.val*256+(imageWithin j).val) 0 =
      QuadMatrixCommit.digits (QuadMatrixCommit.images s cells a.width a.width) 256
        (4*a.width) 0 (QuadMatrixCommit.slot (native b (imageSlice j)) k) (imageWithin j) at read
  have eq : 112*a.width*256+addr.val*256+(imageWithin j).val =
      (112*a.width+4*8*b.val+8*(imageSlice j).val+k.val)*256+(imageWithin j).val := by
    dsimp only [addr,QuadMatrixCommit.slot,native]
    omega
  have atCoeff := congrArg
    (fun x : Fin 1024 => (QuadMatrixCommit.inner s cells a.width b.val)[x.val])
    (imageWithin_slice j)
  rw [eq,QuadMatrixCommit.outer_digit,atCoeff] at read
  rw [read]

theorem decodedT₁_eq (a : Profile) (s cells u : Array F)
    (same : sourceF a u = initialF a s cells) (b : Fin a.width) (j : Fin 1024) :
    decodedT₁ a u b j =
      algebraMap K L (scalar (QuadMatrixCommit.inner s cells a.width b.val)[j.val]) := by
  rw [decodedT₁,assembleT_apply,← QuadPartial.radix]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [power_at _ k.isLt,decodedT₁_digit a s cells u same b j k,Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat,Nat.cast_ofNat,map_ofNat]

def carriedProduct (s u : Array F) (b : ℕ) (j : Fin 1024) : F :=
  Poly.action (Poly.setupMatrix (fun i => s.getD i 0) 1024 1 1024)
    (fun i k => u.getD ((b*1024+i.val)*1024+k.val) 0) 0 j

theorem carriedProduct_at (a : Profile) (s u : Array F)
    (b : Fin (blocks (shape .first a))) (j : Fin 1024) :
    (images (shape .first a) s u).getD (b.val*1024+j.val) 0 = carriedProduct s u b.val j :=
  ExtractRegistry.images_at _ _ _ _ _

private theorem imageIndex {n : ℕ} (b : Fin n) (j : Fin 1024) :
    (native b (imageSlice j)).val*256+(imageWithin j).val = b.val*1024+j.val := by
  dsimp only [native]
  rw [Nat.add_mul,Nat.add_assoc,imageAddress,Nat.mul_comm 4 b.val,Nat.mul_assoc]

theorem decodedT₂_digit (a : Profile) (s u v : Array F)
    (same : childF a v = previousF a s u) (b : Fin (Second.blocks a))
    (j : Fin 1024) (k : Fin 32) :
    cell v ((5*1024*4+64*Second.blocks a+4*32*b.val+32*(imageSlice j).val+k.val)*256+
      (imageWithin j).val) =
    algebraMap K L (scalar (Gadget.balanced 8 32 (carriedProduct s u b.val j) k.val)) := by
  have width := child_width a
  let c : Fin (blocks (shape .first a)) := ⟨b.val,by omega⟩
  let addr := QuadSuccessor.Radix16.slot (native c (imageSlice j)) k
  have read := congrFun (congrFun (congrArg QuadSuccessor.Path.main same) addr) (imageWithin j)
  change v.getD ((5*1024*4+64*Second.blocks a)*256+addr.val*256+(imageWithin j).val) 0 =
    QuadSuccessor.Radix16.planes (images (shape .first a) s u) (blocks (shape .first a))
      (QuadSuccessor.Radix16.slot (native c (imageSlice j)) k) (imageWithin j) at read
  have eq : (5*1024*4+64*Second.blocks a)*256+addr.val*256+(imageWithin j).val =
      (5*1024*4+64*Second.blocks a+4*32*b.val+32*(imageSlice j).val+k.val)*256+
      (imageWithin j).val := by
    dsimp only [addr,QuadSuccessor.Radix16.slot,native,c]
    omega
  rw [eq,QuadSuccessor.Radix16.plane_at,imageIndex,carriedProduct_at] at read
  rw [cell,read]

theorem decodedT₂_eq (a : Profile) (s u v : Array F)
    (same : childF a v = previousF a s u) (b : Fin (Second.blocks a)) (j : Fin 1024) :
    decodedT₂ a v b j = algebraMap K L (scalar
      (Poly.action (Poly.setupMatrix (fun i => s.getD i 0) 1024 1 1024)
        (fun i k => u.getD ((b.val*1024+i.val)*1024+k.val) 0) 0 j)) := by
  change _ = algebraMap K L (scalar (carriedProduct s u b.val j))
  rw [decodedT₂,assembleT_apply,← radix₁₆]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [power_at _ k.isLt,decodedT₂_digit a s u v same b j k,Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat,Nat.cast_ofNat,map_ofNat]

end Cryptix.CertiAkita.Direct.Product.Fold
