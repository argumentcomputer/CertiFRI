import Cryptix.CertiAkita.ShellMessageMatrix
import CryptixProofs.CertiAkita.ShellRecover
import CryptixProofs.CertiAkita.ShellRow
import CryptixProofs.CertiAkita.ShellLink

/-!
# A whole-table discrepancy reduces to one coefficient strand

The distinguishing column and strand depend only on the two tables
in the preceding message. The reduction needs no union over columns,
fold arity or stride. All lanes at this address are shared by all
strands of the two tables.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageMatrix

open Fp128 Fp128.UnitShell
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {u : Profile} {h m n : ℕ}

def strand (xs : Vector (Recover.Columns u h n) m) (j : Fin n) (v : Fin h) :=
  fun i => Poly.select v (Recover.read (xs.get i) j)

theorem strand_eq (positive : 0 < h)
    (xs ys : Vector (Recover.Columns u h n) m)
    (same : ∀ j v, strand xs j v = strand ys j v) : xs = ys := by
  apply Vector.ext
  intro i hi
  let a : Fin m := ⟨i,hi⟩
  apply Recover.read_injective
  funext j k
  let v : Fin h := ⟨k.val % h,Nat.mod_lt _ positive⟩
  let t : Fin u.d := ⟨k.val / h,(Nat.div_lt_iff_lt_mul positive).mpr (by
    exact Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm h u.d))⟩
  have pos : (⟨h*t.val+v.val,Poly.index_lt t.isLt v.isLt⟩ : Fin (h*u.d)) = k :=
    Fin.ext (Nat.div_add_mod _ _)
  have e := congrFun (congrFun (same j v) a) t
  unfold strand Poly.select at e
  rw [pos] at e
  exact e

attribute [local irreducible] Recover.fold ShellRow.fold

theorem projected (xs : Vector (Recover.Columns u h n) m) (ds : Recover.Digests m)
    (j : Fin n) (v : Fin h) :
    Poly.select v (Recover.read (Recover.fold u h ds xs) j) =
      (ShellRow.fold u ds.get (strand xs j v)).get := by
  funext k
  rw [Recover.read_fold,ShellRow.fold_eq,ShellRow.pack_correct,
    Recover.combine,Poly.select,Poly.action,Poly.addRows,Poly.addRows]
  apply Poly.sum_congr
  intro i hi
  simp only [Poly.column,hi,↓reduceDIte,Recover.read_challenge,ShellRow.coefficients,strand]
  exact congrFun (Poly.select_mul_embed v (draw u (ds.get ⟨i,hi⟩)).get
    (Recover.read (xs.get ⟨i,hi⟩) j)) k

def Batch.mark (b : Batch u) (answers : Stream) :=
  b.compare (Vector.ofFn (answers ∘ Fin.castLE b.fits)) = true

theorem Batch.rate (b : Batch u) : FractionLE b.mark (1/2^265) := by
  by_cases same : b.lhs = b.rhs
  · refine (FractionLE.false.mono_left (fun ds h => ?_)).mono_right (by positivity)
    exact ((b.compare_iff _).mp h).1 same
  have h : ¬ ∀ j v, strand b.lhs j v = strand b.rhs j v :=
    fun e => same (strand_eq b.positive _ _ e)
  push Not at h
  obtain ⟨j,v,ne⟩ := h
  refine (ShellRow.test u b.fits (strand b.lhs j v) (strand b.rhs j v)).rate.mono_left
    fun values yes => (ShellRow.holds_iff ..).mpr ⟨?_,ne⟩
  let ds := Vector.ofFn (values ∘ Fin.castLE b.fits)
  have e := ((b.compare_iff ds).mp yes).2
  have read : ds.get = values ∘ Fin.castLE b.fits := funext (get_ofFn _)
  apply Vector.ext
  intro i hi
  let k : Fin u.d := ⟨i,hi⟩
  have line := congrFun ((projected b.lhs ds j v).symm.trans
    ((congrArg (fun z => Poly.select v (Recover.read z j)) e).trans (projected b.rhs ds j v))) k
  rw [read] at line
  exact line

end Cryptix.CertiAkita.Shallow.ShellMessageMatrix
