import CryptixProofs.CertiAkita.DirectControlGates
import CryptixProofs.CertiAkita.DirectControlState

/-!
# Correcting a single oracle address with explicit swaps

At one address the answer register first undoes the specified old
XOR, then applies the replacement XOR. Every swap in that permutation
is placed on the selected address only. The work label is unchanged,
and the correction on a superposition is pointwise exact when the
old digest agrees with the physical oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Draw

open Cryptix.CertiFRI.Qrom (QState permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg)
open Qrom (xor)
open Meter (Gate)

variable {W : Type}

def adjust (old fresh : Digest64) : Equiv.Perm (Digest64 × W) :=
  Equiv.prodCongr ((xor old).symm.trans (xor fresh)) (Equiv.refl W)

theorem adjust_inverse (old fresh y : Digest64) (w : W) :
    (adjust old fresh).symm (y,w) = (xor old ((xor fresh).symm y),w) := rfl

variable [Fintype W]

def correction (z : Space) (old fresh : Digest64) : List (Gate (Reg W)) :=
  (permutation (adjust (W:=W) old fresh)).map (gateAt (Equiv.refl (Reg W)) z)

theorem correction_length (z : Space) (old fresh : Digest64) :
    (correction (W:=W) z old fresh).length ≤ Fintype.card Digest64 * Fintype.card W := by
  rw [correction,List.length_map,← Fintype.card_prod]
  exact permutation_length _

theorem correction_hit (z : Space) (old fresh : Digest64) (ψ : QState (Reg W))
    (y : Digest64) (w : W) :
    Meter.Block.run (correction z old fresh) ψ (z,y,w) =
      ψ (z,xor old ((xor fresh).symm y),w) := by
  have eq := blockAt_run (Equiv.refl (Reg W)) z
    (permutation (adjust (W:=W) old fresh)) ψ (y,w)
  rw [permutation_run] at eq
  exact eq

theorem correction_off {x z : Space} (diff : x ≠ z) (old fresh : Digest64)
    (ψ : QState (Reg W)) (y : Digest64) (w : W) :
    Meter.Block.run (correction z old fresh) ψ (x,y,w) = ψ (x,y,w) :=
  blockAt_off (Equiv.refl (Reg W)) diff
    (permutation (adjust (W:=W) old fresh)) ψ (y,w)

theorem correction_run (z : Space) (fresh : Digest64) (H : Hash) (ψ : QState (Reg W)) :
    Meter.Block.run (correction z (H z) fresh) (permUnitary (stdOraclePerm xor H) ψ) =
      permUnitary (stdOraclePerm xor (Function.update H z fresh)) ψ := by
  funext ⟨x,y,w⟩
  by_cases hit : x = z
  · subst x
    rw [correction_hit]
    change ψ (z,(xor (H z)).symm (xor (H z) ((xor fresh).symm y)),w) =
      ψ (z,(xor (Function.update H z fresh z)).symm y,w)
    rw [Equiv.symm_apply_apply,Function.update_self]
  · rw [correction_off hit]
    change ψ (x,(xor (H x)).symm y,w) = ψ (x,(xor (Function.update H z fresh x)).symm y,w)
    rw [Function.update_of_ne hit]

end Cryptix.CertiAkita.Direct.Control.Draw
