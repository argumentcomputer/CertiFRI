import CryptixProofs.CertiAkita.DirectPairMaskCompare

/-!
# Sequential comparisons on shared scratch

Each stage borrows a prefix of one scratch register. The unused
suffix is untouched. The endpoint XOR and restoration hold on every
basis state, so replay is an inverse on the full register. Starting
from zero scratch gives the parity of the matching patterns.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair.Mask

open Meter (Word)
open ExtractMeter (keyWidth)

structure Stage (width : ℕ) where
  n : ℕ
  room : n+1 ≤ width
  spec : Pattern n

abbrev State (width : ℕ) := Bool × Word width

variable {width : ℕ}

namespace Stage

def take (g : Stage width) (w : Word width) : Word (g.n+1) := fun i => w (i.castLE g.room)

def put (g : Stage width) (w : Word width) (v : Word (g.n+1)) : Word width :=
  fun i => if h : i.val < g.n+1 then v ⟨i.val,h⟩ else w i

theorem put_take (g : Stage width) (w : Word width) : g.put w (g.take w) = w := by
  funext i
  unfold put take
  split <;> rfl

def run (g : Stage width) (x : Word keyWidth) (s : State width) : State width :=
  let r := Pattern.execute (g.spec.input x) g.spec.target (Pattern.pulses g.n)
    (s.1,g.take s.2)
  (r.1,g.put s.2 r.2)

def control (g : Stage width) (x : Word keyWidth) (w : Word width) :=
  Pattern.endpoint (g.spec.input x) g.spec.target (g.take w)

theorem run_eq (g : Stage width) (x : Word keyWidth) (b : Bool) (w : Word width) :
    g.run x (b,w) = (b ^^ g.control x w,w) := by
  simp only [run,Pattern.execute_exact,put_take,control]

def ticks (g : Stage width) := (Pattern.pulses g.n).length

theorem ticks_eq (g : Stage width) : g.ticks = 2*g.n+3 := Pattern.pulse_count _

end Stage

abbrev Program (width : ℕ) := List (Stage width)

namespace Program

def ticks (l : Program width) := (l.map Stage.ticks).sum

def run (l : Program width) (x : Word keyWidth) (s : State width) :=
  l.foldl (fun t g => g.run x t) s

def control (x : Word keyWidth) (w : Word width) : Program width → Bool
  | [] => false
  | g :: l => g.control x w ^^ control x w l

theorem run_eq (l : Program width) (x : Word keyWidth) (b : Bool) (w : Word width) :
    run l x (b,w) = (b ^^ control x w l,w) := by
  induction l generalizing b with
  | nil => simp [run,control]
  | cons g l ih =>
    change run l x (g.run x (b,w)) = _
    rw [Stage.run_eq,ih,control,Bool.xor_assoc]

theorem reversible (l : Program width) (x : Word keyWidth) :
    Function.Involutive (run l x) := by
  rintro ⟨b,w⟩
  rw [run_eq,run_eq]
  simp

def bit (x : Word keyWidth) : Program width → Bool
  | [] => false
  | g :: l => g.spec.matchBit x ^^ bit x l

theorem clean (l : Program width) (x : Word keyWidth) (b : Bool) :
    run l x (b,fun _ => false) = (b ^^ bit x l,fun _ => false) := by
  have eq : control x (fun _ => false) l = bit x l := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      rw [control,ih,bit]
      rfl
  rw [run_eq,eq]

end Program
end Cryptix.CertiAkita.Direct.Product.Physical.Pair.Mask
