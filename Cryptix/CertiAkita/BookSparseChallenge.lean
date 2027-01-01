import Cryptix.CertiAkita.BookSparseSlot
import Cryptix.CertiAkita.BookSparseMixed

/-!
# Signed sparse representation in Rust order

The dense row is the authoritative polynomial. The position list
visits the unit support first and the double support second, with
increasing indices within each group. In the mixed shell, doubles
have already been mapped into the complement by Sparse.expand.
-/

namespace Cryptix.CertiAkita.BookSparse

open Fp128

structure Challenge where
  private mk ::
  row : Array F
  deriving DecidableEq, Repr

namespace Challenge

private def positionsOf (v : Array F) (test : F → Bool) :=
  (List.range v.size).filter fun i => test (v[i]?.getD 0)

def positions (c : Challenge) : Array Nat :=
  (positionsOf c.row Sparse.isUnit ++ positionsOf c.row Sparse.isDouble).toArray

def signed (x : F) : Int :=
  if x = 1 then 1 else if x = -1 then -1 else
    if x = 2 then 2 else if x = -2 then -2 else 0

def coeffs (c : Challenge) : Array Int :=
  c.positions.map fun i => signed (c.row[i]?.getD 0)

/-- A dimension mismatch gives the empty array. Both supported
dimensions are nonzero. -/
def dense (c : Challenge) (d : Nat) : Array F :=
  if c.row.size = d then c.row else #[]

def Valid (c : Challenge) (g : Geometry) :=
  c.row.size = g.dimension ∧
    (c.row.toList.filter Sparse.isUnit).length = g.units ∧
    (c.row.toList.filter Sparse.isDouble).length = g.doubles ∧
    c.row.toList.all Sparse.allowed = true

def check (c : Challenge) (g : Geometry) : Bool :=
  c.row.size == g.dimension &&
    (c.row.toList.filter Sparse.isUnit).length == g.units &&
    (c.row.toList.filter Sparse.isDouble).length == g.doubles &&
    c.row.toList.all Sparse.allowed

theorem check_iff (c : Challenge) (g : Geometry) : c.check g = true ↔ c.Valid g := by
  simp only [check,Valid,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem size_coeffs (c : Challenge) : c.coeffs.size = c.positions.size := by
  rw [coeffs,Array.size_map]

theorem dense_eq {c : Challenge} {g : Geometry} (h : c.Valid g) :
    c.dense g.dimension = c.row := by rw [dense,ite_eq_left h.1]

end Challenge

private theorem units_only (xs : List F) (h : xs.all UnitShell.allowed = true) :
    (xs.filter Sparse.isDouble).length = 0 ∧ xs.all Sparse.allowed = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := ih h.2
    have allow := h.1
    simp only [UnitShell.allowed,Sparse.isUnit,Bool.or_eq_true,beq_iff_eq] at allow
    have good : Sparse.isDouble x = false ∧ Sparse.allowed x = true := by
      rcases allow with e | e | e <;> subst x <;> decide
    simp [good.1,good.2,a,b]

def candidate28 (bs : ByteArray) (i : Nat) : Challenge :=
  ⟨(Mixed.row 10 (slot28 bs i)).toArray⟩
def candidate30 (bs : ByteArray) (i : Nat) : Challenge := ⟨(row30 bs i).toArray⟩

theorem candidate28_row (bs : ByteArray) (i : Nat) :
    (candidate28 bs i).row = (row28 bs i).toArray := by
  simp only [candidate28,Mixed.row10_eq,row28]

theorem candidate28_valid (bs : ByteArray) (i : Nat) : (candidate28 bs i).Valid nv28 := by
  rw [Challenge.Valid,candidate28_row]
  exact ⟨(row28 bs i).size_toArray,row28_valid bs i⟩

theorem candidate30_valid (bs : ByteArray) (i : Nat) : (candidate30 bs i).Valid nv30 := by
  obtain ⟨weight,ok⟩ := row30_valid bs i
  exact ⟨(row30 bs i).size_toArray,weight,units_only _ ok⟩

/-- The nv32 root has twice as many slots in the same D128 shell. -/
theorem candidate32_valid (bs : ByteArray) (i : Nat) : (candidate30 bs i).Valid nv32 :=
  candidate30_valid bs i

/-- Single candidate from the selective-L2 family, before operator-norm filtering. -/
def selective : Geometry := ⟨64,1,31,11,89⟩

def candidate131 (x : Nat) : Challenge := ⟨(Mixed.entries 11 x).toArray⟩

theorem candidate131_valid (x : Nat) (hx : x / 2^42 < Mixed.rankSpace 11) :
    (candidate131 x).Valid selective := by
  simp only [Challenge.Valid,candidate131,List.size_toArray,List.toList_toArray]
  exact ⟨Mixed.entries_length 11 x,Mixed.entries_valid 11 x hx⟩

end Cryptix.CertiAkita.BookSparse
