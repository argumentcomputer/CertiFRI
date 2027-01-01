import CryptixProofs.CertiAkita.QuadSuccessorRows

/-!
# Binding alternatives for arbitrary carried paths

The conflicting inputs are the two rows actually used, with an
explicit centered bound for each coefficient of their difference.
All three matrices read from the same setup array.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

variable {w d n : ℕ} {s : Array F} {out : Row}

structure RowConflict (matrix : RingMatrix p d 1 n) (u v : Columns d n) (radius : ℕ) : Prop where
  different : u ≠ v
  same : Poly.action matrix u 0 = Poly.action matrix v 0
  short : ∀ j k, (scalar (u j k) - scalar (v j k)).valMinAbs.natAbs ≤ radius

theorem main_difference {u v : Columns d n} (hu : Each balanced u) (hv : Each balanced v)
    (j : Fin n) (k : Fin d) :
    (scalar (u j k) - scalar (v j k)).valMinAbs.natAbs ≤ 65535 := by
  have l := (balanced_iff _).mp (hu j k)
  have r := (balanced_iff _).mp (hv j k)
  apply diff_le (by decide +kernel)
  omega

theorem bit_difference {u v : Columns d n} (hu : Each negativeBit u) (hv : Each negativeBit v)
    (j : Fin n) (k : Fin d) :
    (scalar (u j k) - scalar (v j k)).valMinAbs.natAbs ≤ 1 := by
  rcases (negativeBit_iff _).mp (hu j k) with l|l <;>
    rcases (negativeBit_iff _).mp (hv j k) with r|r <;> rw [l,r] <;> decide +kernel

namespace Path

def Conflict (s : Array F) (u v : Path w) : Prop :=
  RowConflict (QuadMatrixCommit.matrix s 256 w) u.main v.main 65535 ∨
  RowConflict (QuadCompress.matrix s 32 1024) u.first v.first 1 ∨
  RowConflict (QuadCompress.matrix s 16 256) u.second v.second 1

attribute [local irreducible] Poly.action decodeBits

theorem binding {u v : Path w} (hu : u.Ranged) (hv : v.Ranged)
    (eu : u.Equations s out) (ev : v.Equations s out) :
    u = v ∨ Conflict s u v := by
  by_cases last : u.second = v.second
  · by_cases mid : u.first = v.first
    · by_cases first : u.main = v.main
      · left
        cases u
        cases v
        simp only [Path.mk.injEq]
        exact ⟨first,mid,last⟩
      · right
        refine .inl ⟨first,?_,main_difference hu.main hv.main⟩
        funext j
        apply QuadField.scalar_injective
        rw [← eu.first,← ev.first,mid]
    · right
      refine .inr (.inl ⟨mid,?_,bit_difference hu.first hv.first⟩)
      funext j
      apply QuadField.scalar_injective
      rw [← eu.second,← ev.second,last]
  · right
    refine .inr (.inr ⟨last,?_,bit_difference hu.second hv.second⟩)
    funext j
    rw [eu.payload,ev.payload]

end Path
end Cryptix.CertiAkita.QuadSuccessor
