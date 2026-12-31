import CryptixProofs.CertiAkita.MeterRealization
import CryptixProofs.CertiAkita.MatrixWitnessStandard

/-!
# Metered standard experiment for the pinned matrix term

The limit quantifies over actual instruction sequences at a fixed
public format. Their success event reads the returned bits. It has
no external packet decoder or witness selection function. The matrix
relation is the experiment's scoring predicate.

Applying a computational bound still requires both a correct bit
implementation of the packet and extraction script within its budget,
and a bound for the specified class of machines. Neither premise follows
from the verified 100-call bound. The extra unit in the information
estimate accounts for a final unitary, not another physical oracle call.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Matrix

open OuterAir OuterAir.Paired.Pinned MatrixWitness
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {W : Type} [Fintype W]

abbrev Ports (W : Type) [Fintype W] := Format Domain Digest64 W (Option Witness)
abbrev Prefix (W : Type) := Circuit Domain Digest64 W

section General
variable {X : Type} [Fintype X]

def Within {F : Format X Digest64 W (Option Witness)} (A : Circuit X Digest64 W)
    (p : Plan F) (cap : Cost) : Prop :=
  ∃ N, ∀ w H, ∃ t, p.run w H = some t ∧ t.log.length ≤ N ∧
    ((A.portCost F).seq (p.actual N t)).Fits cap

def Limit [DecidableEq X] (F : Format X Digest64 W (Option Witness)) (s : FirstFold.Setup)
    (cap : Cost) (ε : ℝ) : Prop :=
  ∀ (A : Circuit X Digest64 W) (p : Plan F), Within A p cap →
    A.probability Qrom.xor (p.success (Success s)) ≤ ε

variable {F : Format X Digest64 W (Option Witness)} {packet : W → ByteArray}
  {process : Script X Digest64 (Option Witness)} {N : ℕ}
  (M : Realization F packet process N) (A : Circuit X Digest64 W)

theorem within {cap : Cost} (fits : (M.cost A).Fits cap) : Within A M.plan cap := by
  refine ⟨N,fun w H => ?_⟩
  obtain ⟨t,run,log,_,_,_,cost⟩ := M.charged A w H
  refine ⟨t,run,?_,cost.trans fits⟩
  rw [log]
  exact OracleReplay.trace_length_le H _ (M.bounded (packet w))

theorem script_bound [DecidableEq X] {s : FirstFold.Setup} {cap : Cost} {ε : ℝ}
    (fits : (M.cost A).Fits cap) (paid : Limit F s cap ε) :
    Qrom.probability A.prover Qrom.xor A.calls
      (fun w H => Success s ((process (packet w)).run H)) ≤ ε :=
  (M.probability_eq A Qrom.xor (Success s)).symm.le.trans (paid A M.plan (within M A fits))

end General

variable {F : Ports W} {packet : W → ByteArray} {s : FirstFold.Setup}
  (M : Realization F packet (extract s) 100) (A : Prefix W)

def realize (p : Plan F)
    (emit : ∀ w, Packet.Emits p.packet (p.materialize w) (packet w))
    (compute : ∀ w H, ∃ t, p.run w H = some t ∧
      t.log = OracleReplay.trace H (extract s (packet w)) ∧
      p.returns t ((extract s (packet w)).run H)) :
    Realization F packet (extract s) 100 :=
  ⟨p,extract_cost s,emit,compute⟩

theorem resources :
    (M.cost A).time = (A.portCost F).time + (M.plan.reserve 100).time ∧
    (M.cost A).width = max (A.portCost F).width (M.plan.reserve 100).width ∧
    (M.cost A).calls = A.calls + 100 :=
  ⟨rfl,rfl,M.cost_calls A⟩

theorem success :
    A.probability Qrom.xor (M.plan.success (Success s)) =
      Qrom.probability A.prover Qrom.xor A.calls (event packet s) :=
  M.probability_eq A Qrom.xor (Success s)

theorem binding_eq (pin : Example.pin? = some s) :
    Qrom.probability A.prover Qrom.xor A.calls (binding packet s) =
      A.probability Qrom.xor (M.plan.success (Success s)) :=
  (MatrixWitness.probability_eq packet A.prover A.calls pin).trans (success M A).symm

theorem reduction (pin : Example.pin? = some s) :
    A.probability Qrom.xor (bad packet s) ≤
      A.probability Qrom.xor (M.plan.success (Success s)) + 21/256 * target A.calls := by
  rw [success]
  exact MatrixWitness.standard_reduction packet A.prover A.calls pin

theorem bound {cap : Cost} {ε : ℝ} (pin : Example.pin? = some s)
    (fits : (M.cost A).Fits cap) (paid : Limit F s cap ε) :
    A.probability Qrom.xor (bad packet s) ≤ ε + 21/256 * target A.calls :=
  (reduction M A pin).trans (add_le_add (paid A M.plan (within M A fits)) le_rfl)

theorem conditional {cap : Cost} (pin : Example.pin? = some s)
    (fits : (M.cost A).Fits cap) (limit : A.calls + 101 ≤ 2^64)
    (paid : Limit F s cap (235/256 * target A.calls)) :
    A.probability Qrom.xor (bad packet s) ≤ target A.calls ∧ target A.calls ≤ 1/2^128 :=
  MatrixWitness.standard_conditional packet A.prover A.calls pin limit
    ((success M A).symm.le.trans (paid A M.plan (within M A fits)))

end Cryptix.CertiAkita.Meter.Matrix
