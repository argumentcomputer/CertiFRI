import CryptixProofs.CertiAkita.DirectControlState
import CryptixProofs.CertiAkita.DirectControlGatesSwap

/-!
# Retaining all measured branches across a circuit boundary

The first stage uses the physical query registers and a U word.
The second stores that entire basis label and uses a fresh V word.
The transition is a permutation even on inputs outside the initialized
subspace. No work register is erased.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical

namespace Serial

variable {U V : Type}

abbrev Work (U V : Type) := Reg U × V

def first : Reg (Work U V) ≃ Reg V × Reg U where
  toFun i := ((i.2.2.1.1,i.2.2.1.2.1,i.2.2.2),i.1,i.2.1,i.2.2.1.2.2)
  invFun i := (i.2.1,i.2.2.1,(i.1.1,i.1.2.1,i.2.2.2),i.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def second : Reg (Work U V) ≃ Reg U × Reg V where
  toFun i := (i.2.2.1,i.1,i.2.1,i.2.2.2)
  invFun i := (i.2.1,i.2.2.1,i.1,i.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : Strategy U) (B : U → Strategy V)

def blank := (B A.initial.2.2).initial

def seed (i : Reg U) : Equiv.Perm (Reg V) := Equiv.swap (blank A B) (B i.2.2).initial

def switch : Equiv.Perm (Reg (Work U V)) where
  toFun i := second.symm ((first i).2,seed A B (first i).2 (first i).1)
  invFun i := first.symm ((seed A B (second i).1).symm (second i).2,(second i).1)
  left_inv i := by simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv i := by simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]

def start : Reg (Work U V) := first.symm (blank A B,A.initial)

theorem switched (ψ : QState (Reg (Work U V))) (φ : QState (Reg U))
    (clean : ∀ b i, ψ (first.symm (b,i)) = if b = blank A B then φ i else 0)
    (i : Reg U) (j : Reg V) :
    permUnitary (switch A B) ψ (second.symm (i,j)) = φ i * (B i.2.2).init j := by
  change ψ (first.symm ((seed A B i).symm j,i)) = _
  simp only [clean,Equiv.symm_apply_eq,seed,Equiv.swap_apply_left,Circuit.init,
    mul_ite,mul_one,mul_zero]

end Serial

end Cryptix.CertiAkita.Direct.Control
