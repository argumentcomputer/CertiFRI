import CryptixProofs.CertiAkita.DirectFoldCanonical

/-!
# Recomposition of the canonical image inside the registered vector

Equality of carried paths gives equality of the recovered field
coordinates on both planes. All offsets here are computed from
the profile selected by the byte reader.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open QuadSuccessor (Columns balanced negativeBit decodeBits load Each)
open QuadSuccessor.Radix16 (part project scalar_project small small_iff)
open QuadField (scalar)

open QuadPartial (plane)
open QuadSuccessor (Path)
open QuadSuccessor.Radix16 (slot plane_at)

def firstStart (a : Profile) (b : Fin a.width) (t : Fin 2) :=
  96*a.width + 2*8*b.val + 8*t.val

theorem first_digit (s : Array F) (h : Header) (cells u : Array F)
    (same : sourceH h.x.profile u = canonical₁ s h cells)
    (b : Fin h.x.profile.width) (t : Fin 2) (j : Fin 256) (k : Fin 8) :
    signed u ((firstStart h.x.profile b t+k.val)*256+j.val) =
    algebraMap K L (scalar (QuadMatrixCommit.digit
      (plane (MLE.planes h.x.profile cells (h.q.point.map model) b j) t) k.val)) := by
  let a := h.x.profile
  have fit : firstStart a b t+k.val < 96*a.width+2*8*(b.val+1) := by
    unfold firstStart
    omega
  have bound := prefix₁ a b j fit
  rw [signed_eq (shape .first a) u bound,cell]
  let pos := QuadPartial.planeSlot b t
  let addr := QuadMatrixCommit.slot pos k
  have read := congrFun (congrFun (congrArg QuadSuccessor.Path.main same) addr) j
  change (packedWords (shape .first a) u).getD (96*a.width*256+addr.val*256+j.val) 0 =
    QuadMatrixCommit.digits (ref₁ h cells) 256 (2*a.width) 0 (QuadMatrixCommit.slot pos k) j at read
  have index : 96*a.width*256+addr.val*256+j.val = (firstStart a b t+k.val)*256+j.val := by
    dsimp only [addr,pos,QuadMatrixCommit.slot,QuadPartial.planeSlot,firstStart]
    omega
  rw [index,QuadMatrixCommit.digits_eq,Nat.zero_add] at read
  unfold pos ref₁ at read
  rw [QuadPartial.planeSlot,serial_at] at read
  rw [read]

theorem first_component (s : Array F) (h : Header) (cells u : Array F)
    (same : sourceH h.x.profile u = canonical₁ s h cells)
    (b : Fin h.x.profile.width) (t : Fin 2) (j : Fin 256) :
    component 8 (powers (Reduction.Projection.scalar 65536) 8)
      (fun r l => signed u (r*256+l.val)) (firstStart h.x.profile b t) j =
    algebraMap K L (scalar (plane (MLE.planes h.x.profile cells (h.q.point.map model) b j) t)) := by
  rw [← QuadPartial.radix]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [power_at _ k.isLt,first_digit s h cells u same b t j k,Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat,Nat.cast_ofNat,map_ofNat]

theorem explains₁ (s : Array F) (h : Header) (cells u : Array F)
    (same : sourceH h.x.profile u = canonical₁ s h cells) : Explains₁ h cells u := by
  funext b j
  let z := MLE.planes h.x.profile cells (h.q.point.map model) b j
  exact (congrArg₂ (· + ·) (first_component s h cells u same b 0 j)
    (congrArg (model QuadField.u * ·) (first_component s h cells u same b 1 j))).trans
      (coordinates z)

def secondStart (a : Profile) (b : Fin (Second.blocks a)) (t : Fin 2) :=
  5*1024*4 + 2*32*b.val + 32*t.val

theorem half_count (a : Profile) : 2*Second.blocks a = 4*(Second.blocks a/2) := by
  cases a <;> decide +kernel

theorem second_digit (s : Array F) (h : Second.Header) (u v : Array F)
    (same : childH h.a v = canonical₂ s h u)
    (b : Fin (Second.blocks h.a)) (t : Fin 2) (j : Fin 256) (k : Fin 32) :
    cell v ((secondStart h.a b t+k.val)*256+j.val) =
    algebraMap K L (scalar (Gadget.balanced 8 32
      (plane (previousPlanes h.a u (h.previous.point.map model) b j) t) k.val)) := by
  have fit := half_count h.a
  let pos : Fin (4*(Second.blocks h.a/2)) := ⟨2*b.val+t.val,by omega⟩
  let addr := slot pos k
  have read := congrFun (congrFun (congrArg QuadSuccessor.Path.main same) addr) j
  change v.getD (5*1024*4*256+addr.val*256+j.val) 0 =
    QuadSuccessor.Radix16.planes (ref₂ h u) (Second.blocks h.a/2) (slot pos k) j at read
  have index : 5*1024*4*256+addr.val*256+j.val = (secondStart h.a b t+k.val)*256+j.val := by
    dsimp only [addr,pos,slot,secondStart]
    omega
  rw [index,plane_at] at read
  dsimp only [pos,ref₂] at read
  rw [serial_at] at read
  rw [cell,read]

theorem second_component (s : Array F) (h : Second.Header) (u v : Array F)
    (same : childH h.a v = canonical₂ s h u)
    (b : Fin (Second.blocks h.a)) (t : Fin 2) (j : Fin 256) :
    component 32 (powers (Reduction.Projection.scalar 16) 32)
      (fun r l => cell v (r*256+l.val)) (secondStart h.a b t) j =
    algebraMap K L (scalar (plane (previousPlanes h.a u (h.previous.point.map model) b j) t)) := by
  rw [← radix₁₆]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [power_at _ k.isLt,second_digit s h u v same b t j k,Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat,Nat.cast_ofNat,map_ofNat]

theorem explains₂ (s : Array F) (h : Second.Header) (u v : Array F)
    (same : childH h.a v = canonical₂ s h u) : Explains₂ h u v := by
  funext b j
  let z := previousPlanes h.a u (h.previous.point.map model) b j
  exact (congrArg₂ (· + ·) (second_component s h u v same b 0 j)
    (congrArg (model QuadField.u * ·) (second_component s h u v same b 1 j))).trans
      (coordinates z)

end Cryptix.CertiAkita.Direct.Product.Fold
