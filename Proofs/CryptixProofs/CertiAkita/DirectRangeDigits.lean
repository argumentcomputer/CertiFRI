import CryptixProofs.CertiAkita.DirectRangeReplay
import CryptixProofs.CertiAkita.QuadSuccessorSumHit

/-!
# The direct packed alphabet on both successor grids

The generic low-degree lemmas for the two range gates work at any
dimension. Here their input is the actual committed array, addressed
in groups of four adjacent digits followed by single binary entries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadField (p F K L E scalar model)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)
open LinkDigest (Space blake)
open Reduction (RangeContext Stage Cursor Phase Claims)
open scoped Classical

open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (rangePoint sumDraw sumRounds stage? reduce? sumSize span stride
  weight mix applyGate values? update)
open OracleReplay (trace trace_bind)
open TraceLine (Hash)

open QuadSuccessor.Radix16
open QuadSuccessor.Nibble (Table value Live Clear)
open QuadSuccessor (negativeBit)

def lanes (s : Shape) (u : Array F) : Table s.n := fun i =>
  if i.val < s.rows then
    Fin.cases 0 (fun j => scalar (u.getD (4*i.val+j.val) 0))
  else Fin.cases (scalar (u.getD (3*s.rows+i.val) 0)) (fun _ => 0)

def squares (s : Shape) (u : Array F) :=
  RangeSum.applyTable .square (lanes s u)

def errors (s : Shape) (u : Array F) :=
  RangeSum.applyTable .range (squares s u)

def Small (x : F) := ∃ j : Fin 16, scalar x = (j.val : K)-8

def Ranged (s : Shape) (u : Array F) :=
  (∀ k, k < 4*s.rows → Small (u.getD k 0)) ∧
  (∀ i, i < 73728 → negativeBit (u.getD (4*s.rows+i) 0) = true)

def Opened (s : Shape) (u : Array F) (c : Claims) :=
  RangeSum.Matching c.values (lanes s u) c.point

theorem lane_zero (s : Shape) (u : Array F) (i : Fin (2^s.n)) :
    errors s u i 0 =
      if i.val < s.rows then 0 else QuadSuccessor.Nibble.pair
        (scalar (u.getD (3*s.rows+i.val) 0)) := by
  by_cases h : i.val < s.rows <;>
    simp [errors,squares,RangeSum.applyTable,RangeSum.gate,lanes,h,QuadSuccessor.Nibble.pair]

theorem lane_digit (s : Shape) (u : Array F) (i : Fin (2^s.n)) (j : Fin 4) :
    errors s u i j.succ =
      if i.val < s.rows then QuadSuccessor.Nibble.predicate
        (QuadSuccessor.Nibble.pair (scalar (u.getD (4*i.val+j.val) 0))) else 0 := by
  by_cases h : i.val < s.rows
  · simp [errors,squares,RangeSum.applyTable,RangeSum.gate,lanes,h]
    rfl
  · simp [errors,squares,RangeSum.applyTable,RangeSum.gate,lanes,h,RangeSum.q8_zero]

theorem clear_iff {s : Shape} {u : Array F} (len : u.size = s.active) :
    Clear (errors s u) ↔ Ranged s u := by
  have room := s.fits.1
  constructor
  · intro clear
    constructor
    · intro k hk
      have h := clear ⟨k/4,by omega⟩ (Fin.succ ⟨k%4,by omega⟩)
      rw [lane_digit,ite_eq_left (by dsimp;omega)] at h
      simp only [Nat.div_add_mod] at h
      exact (QuadSuccessor.Nibble.roots _).mp h
    · intro k hk
      have h := clear ⟨s.rows+k,by omega⟩ 0
      rw [lane_zero,ite_eq_right (by dsimp;omega)] at h
      dsimp only at h
      rw [show 3*s.rows+(s.rows+k)=4*s.rows+k by omega] at h
      exact (QuadSuccessor.Nibble.binary _).mp h
  · rintro ⟨main,tail⟩ i j
    cases j using Fin.cases with
    | zero =>
      rw [lane_zero]
      split
      · rfl
      · next past =>
        by_cases live : i.val < s.rows+73728
        · have ok := tail (i.val-s.rows) (by omega)
          rw [show 4*s.rows+(i.val-s.rows)=3*s.rows+i.val by omega] at ok
          exact (QuadSuccessor.Nibble.binary _).mpr ok
        · unfold Shape.active at len
          rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]
          rfl
    | succ j =>
      rw [lane_digit]
      split
      · next hi =>
        exact (QuadSuccessor.Nibble.roots _).mpr (main _ (by omega))
      · rfl

def phase : Phase → RangeSum.Phase
  | .range => .range
  | .square => .square

def grid (s : Shape) (u : Array F) : Phase → Table s.n
  | .range => squares s u
  | .square => lanes s u

def spec (a : Stage) : RangeSum.Stage := ⟨phase a.phase,a.target,a.initial⟩
def state (c : Cursor) : RangeSum.Cursor := ⟨c.point,c.claim⟩

theorem same_degree (a : Phase) : (phase a).degree = a.degree := by cases a <;> rfl

theorem same_horner (r : E) (xs : List E) : Reduction.horner r xs = RangeSum.horner r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Reduction.horner,RangeSum.horner,ih]

theorem same_update (c : Cursor) (a : E) (hi : List E) (r : E) :
    state (advance c a hi r) = RangeSum.advance (state c) a hi r := by
  simp only [advance,state,update,same_horner]
  rfl

theorem same_weight (ts xs : List E) : weight ts xs = RangeSum.weight ts xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> rfl
  | cons t ts ih =>
    cases xs with
    | nil => rfl
    | cons x xs => rw [weight,RangeSum.weight,ih]

theorem same_gate (a : Phase) (v : Reduction.Values) :
    applyGate a v = RangeSum.applyGate (phase a) v := by cases a <;> rfl

end Cryptix.CertiAkita.Direct.DigitCheck
