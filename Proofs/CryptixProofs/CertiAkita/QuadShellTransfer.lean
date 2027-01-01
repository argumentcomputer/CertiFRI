import Cryptix.CertiAkita.QuadShell
import CryptixProofs.CertiAkita.QuadField
import CryptixProofs.CertiAkita.ShellProfile
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Validity and recovery of the p275 shell

The inverse transfer is needed only on the three permitted source
coefficients. It preserves the unit count and recovers the original
colex vector before applying the verified ranking algorithm.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell

open Cryptix.CertiBlake2b (Digest64)
open QuadField (F scalar)
open Cryptix.CertiFRI.Oracle (Balanced FractionLE)
set_option exponentiation.threshold 512


attribute [local irreducible] Fp128.Sparse.choose Fp128.UnitShell.decode
  Fp128.UnitShell.encode

theorem convert_unit {x : Fp128.F} (h : Fp128.UnitShell.allowed x = true) :
    allowed (convert x) = true ∧ isUnit (convert x) = Fp128.Sparse.isUnit x ∧
    original (convert x) = x := by
  simp only [Fp128.UnitShell.allowed,Fp128.Sparse.isUnit,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem convert_list (xs : List Fp128.F) (ok : xs.all Fp128.UnitShell.allowed = true) :
    ((xs.map convert).filter isUnit).length = (xs.filter Fp128.Sparse.isUnit).length ∧
    (xs.map convert).all allowed = true ∧ (xs.map convert).map original = xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨permit,unit,back⟩ := convert_unit ok.1
    obtain ⟨weight,all,tail⟩ := ih ok.2
    cases flag : Fp128.Sparse.isUnit x <;>
      simp only [List.map_cons,List.filter_cons,unit,flag,Bool.false_eq_true,
        ↓reduceIte,List.length_cons,weight,List.all_cons,permit,all,Bool.true_and,
        back,tail,and_self]

theorem transfer (a : Fp128.UnitShell.Profile) (x : Fin (2^a.k)) :
    let ys := (Fp128.UnitShell.decode a.d a.w a.k x).map convert
    (ys.toList.filter isUnit).length = a.w ∧ ys.toList.all allowed = true ∧
    ys.map original = Fp128.UnitShell.decode a.d a.w a.k x := by
  obtain ⟨weight,ok⟩ := Fp128.UnitShell.decode_valid a.d a.w a.k a.bounds.1 x
  obtain ⟨count,valid,back⟩ := convert_list _ ok
  dsimp only
  rw [Vector.toList_map]
  refine ⟨count.trans weight,valid,Vector.toList_inj.mp ?_⟩
  rw [Vector.toList_map,Vector.toList_map]
  exact back

theorem transfer_encode (a : Fp128.UnitShell.Profile) (x : Fin (2^a.k)) :
    Fp128.UnitShell.encode a.w (Fp128.UnitShell.decode a.d a.w a.k x) = x.val :=
  Fp128.UnitShell.encode_decode a.d a.w a.k a.bounds.1 x

theorem capacity (a : Fp128.UnitShell.Profile) :
    2^a.k ≤ Fp128.UnitShell.capacity a.d a.w := by
  rw [Fp128.UnitShell.capacity_eq]
  exact a.bounds.1

end Cryptix.CertiAkita.QuadShell
