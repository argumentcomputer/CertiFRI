import Cryptix.CertiAkita.BookWireSchedule
import Cryptix.CertiAkita.BookSum

/-!
# Direct Stage 2 relation and scalar-opening claims

These are the two middle summands of `replay_stage2` at Akita 3bb2915.
The caller supplies the current commitment and opening, the H₂ message,
and the ring-switch challenges. The separate range-image and physical L2
terms are supplied by Stage 1.

Each scheduled level has one group, one polynomial and extension degree
one. There is no extension reduction and the evaluation-batch coefficient
is one. Both packing and evaluation-trace semantics use the trailing
scalar row. The public point is needed for their final weight checks.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookRhs

open BookWire (Profile)
open Fp128 (F)

/-- In compressed mode the B rank is one per slice and D has rank one.
Raw levels always have A rank four, one slice, D rank one and ring
dimension 64. Only the B rank varies. -/
inductive Layout where
  | compressed (innerRank slices : Nat)
  | rawOne
  | rawTwo
  deriving Repr, DecidableEq

/-- Nonterminal levels in the public fold order. -/
def layouts : Profile → Array Layout
  | .nv32 => #[.compressed 1 4, .compressed 1 8, .compressed 6 1,
      .compressed 5 1, .compressed 5 1, .rawTwo, .rawOne]
  | .nv30 => #[.compressed 1 4, .compressed 3 4, .compressed 6 1,
      .compressed 5 1, .compressed 5 1, .rawTwo, .rawOne]
  | .nv28 => #[.compressed 1 8, .compressed 3 2, .compressed 6 1,
      .rawOne, .rawTwo, .rawOne]

/-- The RHS is zero through consistency and A. In compressed mode B, D
and both first-map rows also vanish. The remaining rows are F₂,H₂ or
the actual B rows followed by D, in that order. -/
def Layout.first : Layout → Nat
  | .compressed a slices => 1 + a + slices + 1 + 2
  | .rawOne | .rawTwo => 1 + 4

def Layout.width : Layout → Nat
  | .compressed .. => 16
  | .rawOne | .rawTwo => 64

def Layout.cmRows : Layout → Nat
  | .rawTwo => 2
  | _ => 1

def Layout.scalarRow (l : Layout) := l.first + l.cmRows + 1

def Layout.rowBits : Layout → Nat
  | .rawOne => 3
  | _ => 4

/-- Equality polynomial on the Boolean row address, low bit first. -/
def weight (tau1 : Array F) (row : Nat) : F :=
  tau1.toList.zipIdx.foldl (fun w x =>
    w * (if row.testBit x.2 then x.1 else 1 - x.1)) 1

/-- Keep the two rank-two commitment rings separate. The alpha powers
restart at zero for every row, including the second B row. -/
def Layout.rows (l : Layout) (cm h₂ : Array F) : List (List F) :=
  match l with
  | .rawTwo => [cm.toList.take 64, cm.toList.drop 64, h₂.toList]
  | _ => [cm.toList, h₂.toList]

def relation (alpha : F) (tau1 : Array F) : Nat → List (List F) → F
  | _, [] => 0
  | i, row :: rows =>
    weight tau1 i * BookSum.eval alpha row + relation alpha tau1 (i+1) rows

structure Claims where
  relation : F
  opening : F
  deriving DecidableEq

def compute (l : Layout) (cm h₂ : Array F) (opening alpha : F) (tau1 : Array F) : Claims :=
  ⟨relation alpha tau1 l.first (l.rows cm h₂), weight tau1 l.scalarRow * opening⟩

def level? (p : Profile) (level : Nat) (cm h₂ : Array F)
    (opening alpha : F) (tau1 : Array F) : Option Claims := do
  let l ← (layouts p)[level]?
  if cm.size = l.cmRows * l.width ∧ h₂.size = l.width ∧ tau1.size = l.rowBits then
    some (compute l cm h₂ opening alpha tau1)
  else none

def root? (p : Profile) (cm h₂ : Array F) (opening alpha : F)
    (tau1 : Array F) : Option Claims :=
  level? p 0 cm h₂ opening alpha tau1

theorem level?_iff (p : Profile) (level : Nat) (cm h₂ : Array F)
    (opening alpha : F) (tau1 : Array F) (out : Claims) :
    level? p level cm h₂ opening alpha tau1 = some out ↔
      ∃ l : Layout, (layouts p)[level]? = some l ∧ cm.size = l.cmRows * l.width ∧
        h₂.size = l.width ∧ tau1.size = l.rowBits ∧ out = compute l cm h₂ opening alpha tau1 := by
  rw [level?,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  split
  · next h =>
    obtain ⟨a,b,c⟩ := h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨a,b,c,e.symm⟩,fun e => e.2.2.2.symm⟩
  · next h =>
    exact iff_of_false (by simp) (fun x => h ⟨x.1,x.2.1,x.2.2.1⟩)

end Cryptix.CertiAkita.BookRhs
