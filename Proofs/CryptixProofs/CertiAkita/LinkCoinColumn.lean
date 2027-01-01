import CryptixProofs.CertiAkita.LinkPathPolicy
import CryptixProofs.CertiAkita.LinkLiftMixer

/-!
# The fixed column values before the mixer draw

For the chosen source, commitment root, dimension and AIR opening,
the matrix coordinates are the remainder and quotient of the public
column-major address. This definition mentions neither the linked
transcript nor the challenge draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiFRI.P3 (Digest64 Fp5Model)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (eqPointBitWeight)
open LinkPath (Source)
open LinkWire (Transcript)

def cellIndex (o : OuterAirTransparentResult) (c : Fin 20) (n : LinkAxis.Row o) : ℕ :=
  n.val + 2^o.zWhir.size * c.val

def sourceCell (X : Source) (root : Digest64) (nv : ℕ) (o : OuterAirTransparentResult)
    (c : Fin 20) (n : LinkAxis.Row o) : BookSum.K :=
  X root (cellIndex o c n % 2^(nv/2)) (cellIndex o c n / 2^(nv/2))

def values (X : Source) (root : Digest64) (nv : ℕ) (o : OuterAirTransparentResult) :
    Fin 20 → Fp5Model :=
  fun c => ∑ n : LinkAxis.Row o,
    LinkLift.gold (sourceCell X root nv o c n) * eqPointBitWeight o.zWhir n.val

variable {t t' : Transcript} {o : OuterAirTransparentResult}

theorem cell_indices (h : LinkAxis.Domain t o) (c : Fin 20) (n : LinkAxis.Row o) :
    cellIndex o c n % 2^(t.nv/2) = (LinkAxis.address h c n).1.val ∧
    cellIndex o c n / 2^(t.nv/2) = (LinkAxis.address h c n).2.val := by
  have lo := (LinkAxis.address h c n).1.isLt
  rw [cellIndex,← LinkAxis.column_address h c n,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lo,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt lo,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem cell_bound (h : LinkAxis.Domain t o) (c : Fin 20) (n : LinkAxis.Row o) :
    cellIndex o c n < 2^t.nv := by
  have even : t.nv/2 + t.nv/2 = t.nv := by
    have := h.modes
    omega
  have hi := Nat.mul_le_mul_left (2^(t.nv/2)) (LinkAxis.address h c n).2.isLt
  rw [Nat.mul_succ,← Nat.pow_add,even] at hi
  rw [cellIndex,← LinkAxis.column_address h c n,Nat.add_comm]
  exact (Nat.add_lt_add_left (LinkAxis.address h c n).1.isLt _).trans_le hi

theorem sourceCell_eq (X : Source) (root : Digest64) (h : LinkAxis.Domain t o)
    (c : Fin 20) (n : LinkAxis.Row o) :
    sourceCell X root t.nv o c n = LinkAxis.column h (LinkPath.matrix X root t) c n := by
  rw [sourceCell,(cell_indices h c n).1,(cell_indices h c n).2]
  rfl

theorem values_eq (X : Source) (root : Digest64) (h : LinkAxis.Domain t o) :
    values X root t.nv o = LinkAxis.columnValue h (LinkPath.matrix X root t) := by
  funext c
  simp only [values,LinkAxis.columnValue,sourceCell_eq X root h]

theorem values_fixed (X : Source) (root : Digest64)
    (h : LinkAxis.Domain t o) (h' : LinkAxis.Domain t' o) (same : t.nv = t'.nv) :
    LinkAxis.columnValue h (LinkPath.matrix X root t) =
      LinkAxis.columnValue h' (LinkPath.matrix X root t') := by
  rw [← values_eq X root h,← values_eq X root h',same]

end Cryptix.CertiAkita.LinkCoin
