import CryptixProofs.CertiAkita.LinkWeight

/-!
# From a linked packet to the twenty column claims

For any fixed interpretation of the committed polynomial the executable
checker either encounters an opening error, a sumcheck error, a bad
algebraic sample, or all twenty column evaluations agree. Only the third
case is priced here. The price is for the uniform interactive experiment.
A strategy is fixed before the experiment. Agreement on the observed path
does not give a uniform distribution for the concrete hash outputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkWire (Transcript)
open LinkSign (K)
open LinkAxis (Axes Index targets columnValue combine mixer)
open Fp128.Ext (scalar)

abbrev Strategy (t : Transcript) := Fp5Model → Claims (Index t) (Index t) K
abbrev Trial (t : Transcript) := Fp5Model × Sample (Index t) (Index t) K

variable {t : Transcript} {o : OuterAirTransparentResult}

def Wrong (h : LinkAxis.Domain t o) (X : Matrix t) :=
  ∃ c, targets o c ≠ columnValue h X c

def Collision (h : LinkAxis.Domain t o) (X : Matrix t) (z : Fp5Model) :=
  Wrong h X ∧ combine (targets o) z = combine (columnValue h X) z

def Fault (h : LinkAxis.Domain t o) (X : Matrix t) (c : Strategy t) (x : Trial t) :=
  Collision h X x.1 ∨ (Test X (c x.1) x.2 ∧ Invalid X (c x.1) x.2.1)

def price : ℝ :=
  19 / (Fintype.card Fp5Model : ℝ) + (1 / 2^290 + 834 / (Fp128.q : ℝ))

theorem fault_rate (h : LinkAxis.Domain t o) (X : Matrix t) (c : Strategy t) :
    FractionLE (Fault h X c) price := by
  have small : FractionLE (Collision h X) (19 / (Fintype.card Fp5Model : ℝ)) := by
    by_cases wrong : Wrong h X
    · exact (LinkAxis.mixer_rate h X wrong).mono_left fun _ hit => hit.2
    · exact (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤
        19 / (Fintype.card Fp5Model : ℝ))).mono_left fun _ hit => wrong hit.1
  refine LinkLift.pair_rate _ _ (by positivity) small ?_
  intro z clean
  exact (joint_rate X (c z) h.cells).mono_left fun _ hit => hit.resolve_left clean

variable {nv : ℕ} {ctx root air wire : ByteArray} {axes : Axes} {value : Fp128.F}

def Outcome (a : LinkAxis.Receipt t o axes) (value : Fp128.F) (X : Matrix t) (c : Strategy t) :=
  scalar value ≠ mle t X ∨
  SumcheckMiss t X (atWeight t axes (sampleSigns t)) ∨
  Fault a.domain X c (mixer t,sample t) ∨
  ((∀ i j, LinkSign.Small (4 * X i j)) ∧
    ∀ k, targets o k = columnValue a.domain X k)

theorem outcome (h : LinkWire.Receipt nv ctx root air wire t) (a : LinkAxis.Receipt t o axes)
    (checked : LinkKernel.check t axes value = true) (X : Matrix t) (c : Strategy t)
    (agrees : Matches t axes (c (mixer t))) : Outcome a value X c := by
  by_cases opened : scalar value = mle t X
  · right
    rcases checked_target_or_failure h a (agrees.fixed h) X checked opened
        (weight_exact h a) with miss | bad | ⟨small,same⟩
    · exact .inl miss
    · exact .inr (.inl (.inr bad))
    · right
      by_cases wrong : Wrong a.domain X
      · left
        left
        refine ⟨wrong,?_⟩
        rw [LinkAxis.combine_mixer,← LinkAxis.weighted_at,LinkAxis.highAt_mixer]
        exact same
      · exact .inr ⟨small,fun k => not_ne_iff.mp fun ne => wrong ⟨k,ne⟩⟩
  · exact .inl opened

end Cryptix.CertiAkita.LinkCombined
