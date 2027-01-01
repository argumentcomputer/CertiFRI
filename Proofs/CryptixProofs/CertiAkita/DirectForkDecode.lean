import Cryptix.CertiAkita.DirectForkDecode
import CryptixProofs.CertiAkita.DirectSignedResponseBound
import CryptixProofs.CertiAkita.DirectOpeningCodec

/-!
# Exact response coefficients and parent reassembly

The executable reads just the requested coefficients. Its base-field
results agree with the two signed response models, including the
first projection's affine shift. Reassembly is a left inverse on the
live prefix of either layout, independently of how full the last
block is.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F K p scalar)
open QuadSuccessor (Columns sum3)
open Product.Fold (signedZ₁ signedZ₂ sum5 packed_at signedZ₁_address)

theorem scalar_decode (b : F) (n : ℕ) (f : ℕ → F) :
    scalar (Gadget.decode b n f) = ∑ i : Fin n, scalar b ^ i.val * scalar (f i.val) := by
  induction n generalizing f with
  | zero => rw [Gadget.decode,QuadField.scalar_zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [Gadget.decode,QuadField.scalar_add,QuadField.scalar_mul,ih,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.val_succ,pow_succ',mul_assoc]

theorem response₁_eq (a : Profile) (u : Array F) (i : Fin (8*a.width)) (k : Fin 1024) :
    scalar (response₁ a u i k) = signedZ₁ a u i k := by
  rw [response₁,scalar_decode,QuadField.scalar_nat,Nat.cast_ofNat,signedZ₁,sum3]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [packed_at _ _ (signedZ₁_address a i j k)]

theorem response₂_eq (u : Array F) (i k : Fin 1024) :
    scalar (response₂ u i k) = signedZ₂ u i k := by
  rw [response₂,scalar_decode,QuadField.scalar_nat,Nat.cast_ofNat,signedZ₂,sum5]

theorem joinPlanes_digits (m : ℕ) (cells : Array F) (start : ℕ) (j : Fin m) (k : Fin 1024) :
    joinPlanes (QuadMatrixCommit.digits cells 1024 m start) j k =
      cells.getD ((start+j.val)*1024+k.val) 0 := by
  apply QuadField.scalar_injective
  rw [joinPlanes,scalar_decode,QuadField.scalar_nat,Nat.cast_ofNat,
    ← QuadMatrixCommit.digits_recompose cells start j k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left i.isLt]
  rfl

theorem flatAt_source {n m : ℕ} (cells : Array F) (t : Fin (n*m*1024)) :
    flatAt (n:=n) (m:=m) (fun b i k =>
      cells.getD ((b.val*m+i.val)*1024+k.val) 0) t = cells.getD t.val 0 := by
  unfold flatAt
  dsimp only
  rw [Nat.mul_comm (t.val/1024/m) m,Nat.div_add_mod,Nat.mul_comm _ 1024,Nat.div_add_mod]

theorem flatten_size (n m len : ℕ) (xs : Fin n → Columns 1024 m) (fit : len ≤ n*m*1024) :
    (flatten n m len xs).size = len := by
  rw [flatten,dite_eq_left fit,Array.size_ofFn]

theorem flatten_overflow (n m len : ℕ) (xs : Fin n → Columns 1024 m) (bad : n*m*1024 < len) :
    flatten n m len xs = #[] := by
  rw [flatten,dite_eq_right (Nat.not_le_of_gt bad)]

theorem flatten_eq (n m len : ℕ) (cells : Array F)
    (size : cells.size = len) (fit : len ≤ n*m*1024) :
    flatten n m len (fun b i k => cells.getD ((b.val*m+i.val)*1024+k.val) 0) = cells := by
  rw [flatten,dite_eq_left fit]
  apply Array.ext (by rw [Array.size_ofFn,size])
  intro i _ hi
  rw [Array.getElem_ofFn,flatAt_source]
  exact (Array.getElem_eq_getD (h:=hi) 0).symm

theorem reassemble_eq (a : Profile) (live : ℕ) (cells : Array F)
    (size : cells.size = live) (fit : live ≤ 2^a.nv) :
    reassemble a live (fun b => QuadMatrixCommit.digits cells 1024 a.width
      (b.val*a.width)) = cells := by
  have exactPlanes : (fun b : Fin a.width => joinPlanes
      (QuadMatrixCommit.digits cells 1024 a.width (b.val*a.width))) =
      (fun b i k => cells.getD ((b.val*a.width+i.val)*1024+k.val) 0) :=
    funext fun b => funext fun j => funext fun k => joinPlanes_digits _ _ _ j k
  rw [reassemble,exactPlanes]
  exact flatten_eq _ _ _ _ size (by rw [(geometry a).1];exact fit)

end Cryptix.CertiAkita.Direct.Fork
