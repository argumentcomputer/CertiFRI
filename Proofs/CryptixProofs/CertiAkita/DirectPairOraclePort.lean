import CryptixProofs.CertiAkita.DirectPairMask
import CryptixProofs.CertiAkita.DirectExtractMeterTrial

/-!
# A clean one-bit address extension for the two fresh runs

The physical query address is a bit followed by the original address.
The bit selects the old or the fresh half of a single oracle. The
selector XOR is used before and after the ordinary quantum query.
The original two-level gates run on the zero-control subspace.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate Cost)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Tape Strategy keyWidth)
open OracleSplit (join)
open scoped Classical

variable {W : Type} {mask : Space → Prop}

abbrev Port (W : Type) := (Bool × Space) × Digest64 × W

def joint (H J : Hash) (p : Bool × Space) := if p.1 then J p.2 else H p.2

def attach (a : Reg W) : Port W := ((false,a.1),a.2)

theorem attach_injective : Function.Injective (attach (W:=W)) := by
  intro a b e
  exact congrArg (fun p : Port W => (p.1.2,p.2)) e

def clean (ψ : QState (Reg W)) : QState (Port W) :=
  fun p => if p.1.1 then 0 else ψ (p.1.2,p.2)

theorem clean_at (ψ : QState (Reg W)) (a : Reg W) : clean ψ (attach a) = ψ a := rfl

theorem clean_zero (ψ : QState (Reg W)) (z : Space) (d : Digest64) (w : W) :
    clean ψ ((true,z),d,w) = 0 := rfl

def toggle (flag : Space → Bool) : Equiv.Perm (Port W) where
  toFun p := ((p.1.1 ^^ flag p.1.2,p.1.2),p.2)
  invFun p := ((p.1.1 ^^ flag p.1.2,p.1.2),p.2)
  left_inv p := by simp
  right_inv p := by simp

def chosen (flag : Space → Bool) (H J : Hash) : Hash := fun z => joint H J (flag z,z)

theorem chosen_eq (R : Selector mask) (H J : Hash) :
    chosen R.flag H J = OracleSplit.join mask J H := by
  funext z
  simp only [chosen,joint,R.correct,OracleSplit.join]

theorem basis_query (flag : Space → Bool) (H J : Hash) (a : Reg W) :
    toggle flag (stdOraclePerm Qrom.xor (joint H J) (toggle flag (attach a))) =
      attach (stdOraclePerm Qrom.xor (chosen flag H J) a) := by
  simp [toggle,attach,stdOraclePerm,chosen]

theorem clean_query (flag : Space → Bool) (H J : Hash) (ψ : QState (Reg W)) :
    permUnitary (toggle flag)
      (permUnitary (stdOraclePerm Qrom.xor (joint H J)) (permUnitary (toggle flag) (clean ψ))) =
    clean (permUnitary (stdOraclePerm Qrom.xor (chosen flag H J)) ψ) := by
  funext ⟨⟨b,z⟩,d,w⟩
  cases b <;> simp [permUnitary,toggle,clean,stdOraclePerm,chosen]

theorem clean_plain (H J : Hash) (ψ : QState (Reg W)) :
    permUnitary (stdOraclePerm Qrom.xor (joint H J)) (clean ψ) =
    clean (permUnitary (stdOraclePerm Qrom.xor H) ψ) := by
  funext ⟨⟨b,z⟩,d,w⟩
  cases b <;> rfl

def wireGate : Gate (Reg W) → Gate (Port W)
  | .swap a b => .swap (attach a) (attach b)
  | .phase a d => .phase (attach a) d
  | .mix a b ne => .mix (attach a) (attach b) (fun eq => ne (attach_injective eq))

theorem clean_gate (g : Gate (Reg W)) (ψ : QState (Reg W)) :
    (wireGate g).run (clean ψ) = clean (g.run ψ) := by
  funext ⟨⟨b,z⟩,d,w⟩
  cases g <;> cases b <;>
    simp [wireGate,Gate.run,Gate.hadamard,Equiv.symm_swap,permUnitary,Equiv.swap_apply_def,
      clean,attach,Prod.ext_iff]
  split_ifs <;> first | contradiction | rfl

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
