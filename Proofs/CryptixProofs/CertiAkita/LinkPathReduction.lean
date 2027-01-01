import CryptixProofs.CertiAkita.LinkPathVerifier

/-!
# Pointwise failure accounting for the two linked profiles

The residual events retain the same candidate table, bytes, oracle
and measured output as acceptance. In particular no post-selected
strategy is charged the price for a fixed interactive strategy.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Full)
open LinkWire (Transcript)
open LinkCheck (Packet)
open WideAir (Public Obligations)
open LinkCombined (Matches Strategy Fault sample)
open LinkAxis (Axes mixer)
open Fp128.Ext (scalar)

def Correct (X : Source) (o : Obligations) (t : Transcript) :=
  let T := matrix X o.pcs.root t
  (∀ i j, LinkSign.Small (4 * T i j)) ∧
    ∃ h : LinkAxis.Domain t o.air,
      ∀ k, LinkAxis.targets o.air k = LinkAxis.columnValue h T k

/-- Matching reports chosen on one actual path, for identifying the
residual pointwise event only. -/
def observed (t : Transcript) (a : Axes) : Strategy t :=
  fun _ => ⟨fun _ => LinkAxis.view t a.a,fun _ => LinkAxis.view t a.b,
    fun _ => LinkLift.unflatten t.moments,fun _ => LinkKernel.reports t⟩

theorem observed_matches (t : Transcript) (a : Axes) :
    Matches t a (observed t a (mixer t)) := ⟨rfl,rfl,rfl,rfl⟩

def OpeningError (X : Source) (o : Obligations) (t : Transcript) :=
  scalar o.pcs.value ≠ LinkCombined.mle t (matrix X o.pcs.root t)

def SampleError (X : Source) (o : Obligations) (t : Transcript) :=
  ∃ a, LinkAxis.axes? t o.air = some a ∧ ∃ d : LinkAxis.Domain t o.air,
    Fault d (matrix X o.pcs.root t) (observed t a) (mixer t,sample t)

def Failure (X : Source) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Full) :=
  ∃ o t c, verify H A x b = some (o,t,c) ∧ ¬Correct X o t

def Residual (X : Source) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Full) :=
  ∃ o t c, verify H A x b = some (o,t,c) ∧ (OpeningError X o t ∨ SampleError X o t)

def SumError (X : Source) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Full) :=
  ∃ o t c, verify H A x b = some (o,t,c) ∧ ∃ a, LinkAxis.axes? t o.air = some a ∧
    LinkCombined.SumcheckMiss t (matrix X o.pcs.root t) (weight t a)

variable {X : Source} {H : Full} {A : WhirHashOracle} {x : Public} {b : Packet}

theorem split_failure (bad : Failure X A x b H) :
    Residual X A x b H ∨ SumError X A x b H := by
  obtain ⟨o,t,c,ok,falseClaim⟩ := bad
  obtain ⟨a,h⟩ := accepted ok
  have axes := LinkAxis.axes_receipt h.axes
  rcases LinkShapeCheck.outcome h.parsed axes h.checked (matrix X o.pcs.root t)
      (observed t a) (observed_matches ..) with opening | miss | fault | truth
  · exact .inl ⟨o,t,c,ok,.inl opening⟩
  · exact .inr ⟨o,t,c,ok,a,h.axes,miss⟩
  · exact .inl ⟨o,t,c,ok,.inr ⟨a,h.axes,axes.domain,fault⟩⟩
  · exact False.elim (falseClaim ⟨truth.1,axes.domain,truth.2⟩)

theorem sum_marked (bad : SumError X A x b H) :
    Marked (policy X A x) (pick A x b) H := by
  obtain ⟨o,t,c,ok,a,axes,miss⟩ := bad
  obtain ⟨_,h⟩ := accepted ok
  rw [h.chosen]
  exact marks X h.prepared h.parsed axes miss

end Cryptix.CertiAkita.LinkPath
