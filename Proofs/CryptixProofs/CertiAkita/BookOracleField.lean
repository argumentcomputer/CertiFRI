import Cryptix.CertiAkita.BookOracle
import CryptixProofs.CertiAkita.BookOracleCompression
import Mathlib.Tactic.Ring

/-!
# Algebraic endpoint of the Stage 2 cubic sumcheck

Writing v for the supplied witness evaluation, the expected output
is v times a linear weight plus v(v+1) times a range weight. The two
unresolved evaluations are explicit parameters of the equation.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookOracle.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_zero scalar_one scalar_add scalar_mul scalar_injective)
open BookRhs (basis scalar_weight)

def traceWeight (p : Plan) (e : Book.Equation) : K :=
  if p.level.packing then 0 else
    basis e.stage.prepared.tau1 p.rhs.scalarRow *
      opening e.input.point e.body.challenges p.shape.positionBits
        p.shape.blocks p.shape.depth p.shape.openDigits p.level.basis

def physicalWeight (p : Plan) (e : Book.Equation) : K :=
  match e.stage.tree.direct with
  | none => 0
  | some d => response e.stage.endpoint.point e.body.challenges (scalar d.eta)
      (2^p.shape.positionBits) p.shape.depth p.level.basis

def linear (p : Plan) (e : Book.Equation) (s : Setup) (w : Weights) : K :=
  scalar w.relation + scalar (w.packing.getD 0) +
    (p.spans.map (row p s (scalar e.stage.prepared.alpha)
      e.stage.prepared.tau1 e.body.challenges)).sum +
    traceWeight p e + physicalWeight p e

def rangeWeight (p : Plan) (e : Book.Equation) : K :=
  let u := e.stage.endpoint.point
  let r := e.body.challenges
  scalar e.stage.mix * overlap u r +
    scalar e.stage.binary * (p.spans.map fun span => support u r span.start span.len).sum

def expected (p : Plan) (e : Book.Equation) (s : Setup) (w : Weights) : K :=
  let v := scalar e.witness
  v * linear p e s w + v * (v+1) * rangeWeight p e

theorem scalar_traceTerm (p : Plan) (e : Book.Equation) (s : Setup) :
    scalar (pieces p e s).traceTerm = scalar e.witness * traceWeight p e := by
  simp only [pieces,traceWeight]
  split
  · rw [scalar_zero,mul_zero]
  · rw [scalar_mul,scalar_mul,scalar_weight,scalar_trace]
    ring

theorem scalar_physicalTerm (p : Plan) (e : Book.Equation) (s : Setup) :
    scalar (pieces p e s).physicalTerm = scalar e.witness * physicalWeight p e := by
  simp only [pieces,physicalWeight]
  cases e.stage.tree.direct with
  | none => exact scalar_zero.trans (mul_zero _).symm
  | some d => rw [scalar_mul,scalar_physical]

theorem total_eq (p : Plan) (e : Book.Equation) (s : Setup) (w : Weights) :
    scalar ((pieces p e s).total e w) = expected p e s w := by
  simp only [Components.total,scalar_add,scalar_mul,scalar_traceTerm,scalar_physicalTerm]
  simp only [pieces,expected,rangeWeight,linear,scalar_add,scalar_mul,scalar_eq,scalar_one,
    scalar_compressionWeight,scalar_binaryWeight]
  ring

theorem finish_iff (p : Plan) (e : Book.Equation) (s : Setup) (w : Weights) (y : F) :
    finish? p e s w = some y ↔
      w.packing.isSome = p.level.packing ∧ expected p e s w = scalar y := by
  rw [← total_eq,scalar_injective.eq_iff,finish?]
  split
  · next h => simp [h]
  · next h => simp [h]

end Cryptix.CertiAkita.BookOracle.Model
