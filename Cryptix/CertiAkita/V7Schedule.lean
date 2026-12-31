import Cryptix.CertiWHIR.Hop3Air

/-!
# The three branches of the transparent v7 verifier's FRI floor

The decoder permits more queries than the preset minimum. The special
136-query branch fixes arity eight. The height bound below is a
separate condition on the actual instance for the algebraic proof.
It is not part of the decoder's floor check.
-/

namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI Cryptix.CertiWHIR.Hop3Air

inductive Schedule where
  | inner
  | wide
  | ep1
  deriving Repr, DecidableEq

namespace Schedule

def lb : Schedule → Nat
  | .inner => 3
  | .wide | .ep1 => 4

def minimum : Schedule → Nat
  | .inner => 187
  | .wide => 142
  | .ep1 => 136

def height : Schedule → Nat
  | .inner | .wide => 32
  | .ep1 => 31

def maximum (s : Schedule) := s.height - s.lb

def Admits (s : Schedule) (p : FriParams) : Prop :=
  p.logBlowup = s.lb ∧ p.logFinalPolyLen = 8 ∧ p.commitPowBits = 0 ∧ p.queryPowBits = 28 ∧
  match s with
  | .ep1 => p.maxLogArity = 3 ∧ p.numQueries = 136
  | .inner | .wide => (p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ s.minimum ≤ p.numQueries

def select (p : FriParams) : Schedule :=
  if p.logBlowup = 3 then .inner else if p.numQueries = 136 then .ep1 else .wide

theorem admits_iff (p : FriParams) :
    meetsCdhz25FloorHop3 0 p = true ↔ (select p).Admits p := by
  simp only [meetsCdhz25FloorHop3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,ge_iff_le,select]
  split
  · simp only [Admits,lb,minimum,true_and];omega
  · split <;> simp only [Admits,lb,minimum,true_and] <;> omega

variable {p : FriParams} {s : Schedule}

theorem Admits.selected (a : s.Admits p) : select p = s := by
  unfold select
  cases s <;> simp only [Admits,lb,minimum] at a
  · rw [ite_eq_left a.1]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem Admits.queries (a : s.Admits p) : s.minimum ≤ p.numQueries := by
  cases s <;> simp only [Admits,lb,minimum] at * <;> omega

theorem Admits.arity (a : s.Admits p) : p.maxLogArity = 3 ∨ p.maxLogArity = 4 := by
  cases s <;> simp only [Admits] at * <;> omega

theorem Admits.multi (a : s.Admits p) : 1 < p.maxLogArity := by
  have := a.arity
  omega

theorem Admits.excludes130 (a : s.Admits p) : p.numQueries ≠ 130 := by
  have := a.queries
  cases s <;> simp only [minimum] at * <;> omega

theorem height_le (s : Schedule) : s.height ≤ 32 := by cases s <;> decide

theorem maximum_eq (s : Schedule) : s.maximum + s.lb = s.height := by cases s <;> decide

theorem decoded_degree (s : Schedule) :
    32 - s.lb = s.maximum + (if s = .ep1 then 1 else 0) := by cases s <;> decide

end Schedule

end Cryptix.CertiAkita.V7
