import CryptixProofs.CertiAkita.DirectPairMaskTests

/-!
# Reversible selectors for the four pair experiments

A selector describes one XOR into a supplied bit. Its scratch count
excludes that bit and the query register. Each implementation supplies
the physical program on exactly that much scratch. The length counts
every gate, including initialization and cleanup.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open LinkDigest (Space)
open DigitCheck (Edge)
open ExtractMeter (encode keyWidth)
open Meter (Word)

variable {mask : Space → Prop}

structure Selector.Implementation (s : Selector mask) where
  program : Mask.Program s.scratch
  exact_ticks : Mask.Program.ticks program = s.ticks
  clean : ∀ (z : Space) (b : Bool), Mask.Program.run program (encode z) (b,fun _ => false) =
    (b ^^ s.flag z,fun _ => false)

theorem Selector.Implementation.reversible {s : Selector mask} (c : s.Implementation)
    (x : Word keyWidth) : Function.Involutive (Mask.Program.run c.program x) :=
  Mask.Program.reversible _ _

def Selector.Models (s : Selector mask) := Nonempty s.Implementation

/-- Use the byte windows directly when evaluating an address on
the CPU. The circuit proof below checks the resulting control
against the charged reversible program at every address. -/
def digitSelector (e : Edge) : Selector (digitTest e) where
  flag z := decide ((z.personal = Product.tag ∧ z.message.extract 16 32 = e.tag) ∨
    ((z.personal = Mask.rangeTag ∨ z.personal = Mask.sumTag) ∧ z.message.extract 8 24 = e.tag) ∨
    z.personal = TraceLine.tag)
  correct _ := decide_eq_true_iff
  ticks := 2028
  scratch := 289

def laneSelector (e : Edge) : Selector (SignedMask.lanes e) where
  flag z := decide (z.personal = Extract.label e)
  correct _ := decide_eq_true_iff
  ticks := 291
  scratch := 145

theorem digit_agree (e : Edge) (z : Space) :
    Mask.Program.bit (encode z) (Mask.digits e) = (digitSelector e).flag z :=
  Bool.eq_iff_iff.mpr ((Mask.digits_correct e z).trans ((digitSelector e).correct z).symm)

theorem lane_agree (e : Edge) (z : Space) :
    Mask.Program.bit (encode z) (Mask.lanes e) = (laneSelector e).flag z :=
  Bool.eq_iff_iff.mpr ((Mask.lanes_correct e z).trans ((laneSelector e).correct z).symm)

def digitCircuit (e : Edge) : (digitSelector e).Implementation where
  program := Mask.digits e
  exact_ticks := Mask.digits_steps e
  clean z b := by
    have h := Mask.Program.clean (Mask.digits e) (encode z) b
    rw [digit_agree] at h
    exact h

def laneCircuit (e : Edge) : (laneSelector e).Implementation where
  program := Mask.lanes e
  exact_ticks := Mask.lanes_steps e
  clean z b := by
    have h := Mask.Program.clean (Mask.lanes e) (encode z) b
    rw [lane_agree] at h
    exact h

theorem digit_models (e : Edge) : (digitSelector e).Models := ⟨digitCircuit e⟩
theorem lane_models (e : Edge) : (laneSelector e).Models := ⟨laneCircuit e⟩

theorem digit_ticks (e : Edge) : (digitSelector e).ticks = 2028 := rfl
theorem digit_scratch (e : Edge) : (digitSelector e).scratch = 289 := rfl
theorem lane_ticks (e : Edge) : (laneSelector e).ticks = 291 := rfl
theorem lane_scratch (e : Edge) : (laneSelector e).scratch = 145 := rfl

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
