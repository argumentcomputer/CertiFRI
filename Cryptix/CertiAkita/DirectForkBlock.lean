import Cryptix.CertiAkita.DirectForkInverse
import Cryptix.CertiAkita.QuadSuccessor

/-!
# Private recovery from two signed responses

The two sampled tapes must agree off the specified position.
Only the changed position is divided out. One checked inverse
is reused across all 1,024-coefficient rows of that block.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F p)
open QuadShell (Challenge)
open QuadSuccessor (Columns)

variable {n m : Nat}

structure Sample (n m : Nat) where
  lanes : Fin n → Challenge
  output : Columns 1024 m

def stride (c : Challenge) : Poly p 1024 := fun i =>
  if i.val % 4 = 0 then c.get ⟨i.val/4,by omega⟩ else 0

abbrev Block (m : Nat) := Vector (Vector F 1024) m

def divideRow (k : Challenge) (z w : Poly p 1024) : Vector F 1024 :=
  if (List.finRange 1024).all (fun i => z i == w i) then Vector.replicate 1024 0
  else QuadProduct.multiply (stride k) (fun i => z i - w i)

def divideBlock (k : Challenge) (z w : Columns 1024 m) : Block m :=
  Vector.ofFn fun j : Fin m => divideRow k (z j) (w j)

def view (v : Block m) : Columns 1024 m := fun j => (v.get j).get

/-- The executable recovery materializes this vector before indexing. -/
def divide (k : Challenge) (z w : Columns 1024 m) : Columns 1024 m :=
  view (divideBlock k z w)

def Adjacent (i : Fin n) (x y : Sample n m) :=
  x.lanes i ≠ y.lanes i ∧ ∀ j : Fin n, j ≠ i → x.lanes j = y.lanes j

instance (i : Fin n) (x y : Sample n m) : Decidable (Adjacent i x y) := by
  unfold Adjacent
  infer_instance

def solve {α β : Type} (p : Prop) [Decidable p] (inv : Unit → Option α)
    (combine : α → β) : Option β := if p then (inv ()).map combine else none

theorem solve_iff {α β : Type} (p : Prop) [Decidable p] (inv : Unit → Option α)
    (combine : α → β) (z : β) :
    solve p inv combine = some z ↔ p ∧ ∃ k, inv () = some k ∧ combine k = z := by
  by_cases h : p <;> simp [solve,h,Option.map_eq_some_iff]

theorem map_solve {α β γ : Type} (p : Prop) [Decidable p] (inv : Unit → Option α)
    (f : α → β) (g : β → γ) (z : γ) :
    (solve p inv f).map g = some z ↔ p ∧ ∃ k, inv () = some k ∧ g (f k) = z := by
  by_cases h : p
  · rw [solve,ite_eq_left h,Option.map_map,Option.map_eq_some_iff,and_iff_right h]
    rfl
  · simp [solve,h]

def recoverBlock? (i : Fin n) (x y : Sample n m) : Option (Block m) :=
  solve (Adjacent i x y) (fun _ => inverse? (x.lanes i) (y.lanes i))
    (fun k => divideBlock k x.output y.output)

def recover? (i : Fin n) (x y : Sample n m) : Option (Columns 1024 m) :=
  (recoverBlock? i x y).map view

theorem recover_iff {i : Fin n} {x y : Sample n m} {z : Columns 1024 m} :
    recover? i x y = some z ↔ Adjacent i x y ∧
      ∃ k, inverse? (x.lanes i) (y.lanes i) = some k ∧ divide k x.output y.output = z :=
  map_solve (Adjacent i x y) (fun _ => inverse? (x.lanes i) (y.lanes i))
    (fun k => divideBlock k x.output y.output) view z

def gather {α : Type} (f : Fin n → Option α) : Option (Fin n → α) :=
  let results := Vector.ofFn f
  if ok : ∀ i, (results.get i).isSome then
    some fun i => (results.get i).get (ok i)
  else none

theorem gather_iff {α : Type} (f : Fin n → Option α) (z : Fin n → α) :
    gather f = some z ↔ ∀ i, f i = some (z i) := by
  let r := Vector.ofFn f
  have atCell (i : Fin n) : r.get i = f i := Vector.getElem_ofFn i.isLt
  change (if h : ∀ i, (r.get i).isSome then
    some (fun i => (r.get i).get (h i)) else none) = _ ↔ _
  split
  · next ok =>
    rw [Option.some.injEq,funext_iff]
    exact forall_congr' fun i => by
      rw [← atCell]
      exact ⟨fun e => by rw [← e,Option.some_get],
        fun e => Option.some.inj ((Option.some_get (ok i)).trans e)⟩
  · next no =>
    constructor
    · intro eq;cases eq
    · intro all
      exact False.elim (no (fun i => by rw [atCell,all];rfl))

def collect? (x : Sample n m) (y : Fin n → Sample n m) : Option (Fin n → Columns 1024 m) :=
  gather fun i => recover? i x (y i)

theorem collect_iff {x : Sample n m} {y : Fin n → Sample n m}
    {z : Fin n → Columns 1024 m} :
    collect? x y = some z ↔ ∀ i, recover? i x (y i) = some (z i) :=
  gather_iff (fun i => recover? i x (y i)) z

end Cryptix.CertiAkita.Direct.Fork
