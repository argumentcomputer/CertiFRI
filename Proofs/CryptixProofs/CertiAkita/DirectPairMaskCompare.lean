import CryptixProofs.CertiAkita.DirectPairMaskWindows

/-!
# A clean reversible XOR for a fixed byte pattern

The input register is read-only. Each ladder step uses one query
wire and two distinct adjacent scratch wires. Target bits fix the
polarities of the query controls. The endpoint CNOT toggles the
supplied answer bit. Both seed flips and both traversals of the
ladder count toward the running time.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Meter (Word)
open ExtractMeter (keyWidth)

namespace Pattern

variable {n : ℕ}

abbrev Register (n : ℕ) := Bool × Word (n+1)

inductive Pulse (n : ℕ) where
  | seed
  | compare (i : Fin n)
  | copy

def flip (s : Word (n+1)) := Function.update s 0 (!(s 0))

theorem flip_twice (s : Word (n+1)) : flip (flip s) = s := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [flip]
  · simp [flip,h]

theorem flip_blank (n : ℕ) : flip (fun _ : Fin (n+1) => false) = ExtractMeter.Compare.blank n := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [flip,ExtractMeter.Compare.blank]
  · simp [flip,ExtractMeter.Compare.blank,h]

def step (input target : Word n) (s : Register n) : Pulse n → Register n
  | .seed => (s.1,flip s.2)
  | .compare i => (s.1,ExtractMeter.Compare.gate input target i s.2)
  | .copy => (s.1 ^^ s.2 (Fin.last n),s.2)

theorem step_twice (input target : Word n) (g : Pulse n) (s : Register n) :
    step input target (step input target s g) g = s := by
  cases g with
  | seed => simp only [step,flip_twice]
  | compare i => exact Prod.ext rfl (ExtractMeter.Compare.involutive input target i s.2)
  | copy => simp [step]

def execute (input target : Word n) (l : List (Pulse n)) (s : Register n) :=
  l.foldl (step input target) s

theorem append (input target : Word n) (a b : List (Pulse n)) (s : Register n) :
    execute input target (a++b) s = execute input target b (execute input target a s) := List.foldl_append

theorem execute_forward (input target : Word n) (l : List (Fin n))
    (b : Bool) (s : Word (n+1)) :
    execute input target (l.map Pulse.compare) (b,s) =
      (b,ExtractMeter.Compare.forward input target l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact ih (ExtractMeter.Compare.gate input target i s)

theorem execute_backward (input target : Word n) (l : List (Fin n))
    (b : Bool) (s : Word (n+1)) :
    execute input target (l.reverse.map Pulse.compare) (b,s) =
      (b,ExtractMeter.Compare.backward input target l s) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,List.map_append,append,ih]
    rfl

def pulses (n : ℕ) : List (Pulse n) :=
  [.seed] ++ (ExtractMeter.Compare.ladder n).map Pulse.compare ++ [.copy] ++
    (ExtractMeter.Compare.ladder n).reverse.map Pulse.compare ++ [.seed]

theorem pulse_count (n : ℕ) : (pulses n).length = 2*n+3 := by
  simp only [pulses,List.length_append,List.length_cons,List.length_nil,List.length_map,
    List.length_reverse,ExtractMeter.Compare.length]
  omega

def endpoint (input target : Word n) (s : Word (n+1)) : Bool :=
  ExtractMeter.Compare.forward input target (ExtractMeter.Compare.ladder n)
    (flip s) (Fin.last n)

theorem execute_exact (input target : Word n) (b : Bool) (s : Word (n+1)) :
    execute input target (pulses n) (b,s) = (b ^^ endpoint input target s,s) := by
  have seed (r : Register n) : execute input target [.seed] r = (r.1,flip r.2) := rfl
  have copy (r : Register n) : execute input target [.copy] r = (r.1 ^^ r.2 (Fin.last n),r.2) := rfl
  rw [pulses,append,append,append,append,seed,
    execute_forward _ _ (ExtractMeter.Compare.ladder n),copy,execute_backward,seed]
  dsimp only
  rw [ExtractMeter.Compare.restore,flip_twice]
  rfl

def matchBit (p : Pattern n) (x : Word keyWidth) := endpoint (p.input x) p.target (fun _ => false)

theorem match_iff (p : Pattern n) (x : Word keyWidth) : p.matchBit x = true ↔ p.Hit x := by
  rw [matchBit,endpoint,flip_blank]
  exact ExtractMeter.Compare.test _ _

end Pattern
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
