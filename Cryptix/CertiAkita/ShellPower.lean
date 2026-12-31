import Cryptix.CertiAkita.ShellProfile
import Cryptix.CertiAkita.Coordinate

/-!
# Packed binary powering for the signed unit shells

For a positive exponent the leading one initializes the accumulator
with the base. Each remaining bit costs one packed square and each
remaining set bit costs an additional packed product. The loop scans
downwards in tail position. The counts below are ring operations, not
field operations or execution times.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Power

open Cryptix.CertiBlake2b (Digest64)
open Coordinate (product)

structure Result (n : Nat) where
  value : Vector F n
  squares : Nat
  multiplies : Nat

variable {n : Nat}

def step (x : Vector F n) (bit : Bool) (r : Result n) : Result n :=
  let z := product r.value r.value
  if bit then ⟨product z x,r.squares+1,r.multiplies+1⟩
  else ⟨z,r.squares+1,r.multiplies⟩

def loop (x : Vector F n) (e : Nat) : Nat → Result n → Result n
  | 0, r => r
  | k+1, r => loop x e k (step x (e.testBit k) r)

def execute (x : Vector F n) (e : Nat) : Result n :=
  if e = 0 then ⟨Vector.ofFn (Poly.one : Poly q n),0,0⟩
  else loop x e e.log2 ⟨x,0,0⟩

def power (x : Vector F n) (e : Nat) := (execute x e).value

def exponent (p : Profile) := q^(p.d/16) - 2

def bits (p : Profile) := (exponent p).log2 + 1

def inverse (p : Profile) (x : Vector F p.d) := power x (exponent p)

def delta (p : Profile) (d e : Digest64) := Coordinate.sub (draw p d) (draw p e)

/-- Number of ones among the low k bits. -/
def tally (e : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally e k + (e.testBit k).toNat

theorem loop_cost (x : Vector F n) (e k : Nat) (r : Result n) :
    (loop x e k r).squares = r.squares + k ∧
    (loop x e k r).multiplies = r.multiplies + tally e k := by
  induction k generalizing r with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [loop,tally]
    obtain ⟨sq,extra⟩ := ih (step x (e.testBit k) r)
    rw [sq,extra]
    cases e.testBit k <;> simp only [step,Bool.false_eq_true,↓reduceIte,
      Bool.toNat_false,Bool.toNat_true] <;> omega

theorem execute_cost (x : Vector F n) (e : Nat) :
    (execute x e).squares = e.log2 ∧
    (execute x e).multiplies = tally e e.log2 := by
  unfold execute
  split
  · next eq => subst e;exact ⟨rfl,rfl⟩
  · simpa only [Nat.zero_add] using loop_cost x e e.log2 ⟨x,0,0⟩

def budget (p : Profile) : Nat × Nat :=
  let e := exponent p
  (e.log2,tally e e.log2)

theorem inverse_cost (p : Profile) (x : Vector F p.d) :
    let r := execute x (exponent p)
    r.value = inverse p x ∧ (r.squares,r.multiplies) = budget p := by
  obtain ⟨a,b⟩ := execute_cost x (exponent p)
  exact ⟨rfl,Prod.ext a b⟩

theorem bit_length (p : Profile) : bits p = 128 * (p.d / 16) := by
  cases p <;> decide +kernel

theorem profile_budget (p : Profile) :
    budget p = match p with
      | .d256 => (2047,1087)
      | .d512 => (4095,2077)
      | .d1024 => (8191,4151)
      | .d2048 => (16383,8288) := by
  cases p <;> decide +kernel

end Cryptix.CertiAkita.Fp128.UnitShell.Power
