import CryptixProofs.CertiAkita.DirectFoldQrom

/-!
# Reading both hidden arrays on the same trial

A conditional sample from a matched commitment can disagree with
the modal register. That charge remains separate from the cost of
recovering the original live cells and both partial images. Every
failure is intersected with continuation on the pinned input.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open Readout (book samples conflicts recordBoth)
open ExtractRegistry.Observation (Plan forget)

variable {W : Type} [Fintype W] (T : Trial W)
    (pin : Sequential.Public) (front : Front) (decode : W → Array F)

def Miss (ω : World W) :=
  let w := ω.2.2.2
  pin.input = some (T.input w).x ∧ ∃ r, T.takes ω r ∧
    (¬T.held .first ω ∨ ¬T.held .second ω ∨
      Gap front (T.input w) ω.1 r (decode w) (T.read .first ω) (T.read .second ω))

theorem mismatch (ω : World W) (checked : T.verifier = pipeline front)
    (bad : Residual pin front T.input T.later (book T) (fun w _ => decode w) ω.2.2.2 ω.1)
    (pass : ¬Miss T pin front decode ω) :
    born T.prover T.queries ω ≤ (samples T .first).charge ω + (samples T .second).charge ω := by
  obtain ⟨fixed,r,run,later,gap⟩ := bad
  have taken : T.takes ω r := ⟨by rw [checked];exact run,later⟩
  obtain ⟨l,d⟩ := Readout.image_choice T taken
  have held (e : Edge) : T.held e ω := by
    cases e
    · exact Classical.byContradiction fun no => pass ⟨fixed,r,taken,.inl no⟩
    · exact Classical.byContradiction fun no => pass ⟨fixed,r,taken,.inr (.inl no)⟩
  have other : ¬∀ e, T.read e ω = (samples T e).mode ((samples T e).key ω) := by
    intro ok
    apply pass
    refine ⟨fixed,r,taken,.inr (.inr ?_)⟩
    rw [ok .first,ok .second,← Readout.lookup,← Readout.lookup,l,d]
    exact gap
  obtain ⟨e,ne⟩ := not_forall.mp other
  have eq : (samples T e).charge ω = born T.prover T.queries ω := by
    rw [Samples.charge_ne _ _ ne]
    exact ite_eq_left (held e)
  cases e with
  | first =>
    rw [eq]
    exact le_add_of_nonneg_right ((samples T .second).charge_nonneg ω)
  | second =>
    rw [eq]
    exact le_add_of_nonneg_left ((samples T .first).charge_nonneg ω)

theorem measured_residual (checked : T.verifier = pipeline front)
    (room : 2*(2*T.radius) < QuadField.p) :
    probability T.prover xor T.queries (Residual pin front T.input T.later (book T)
      (fun w _ => decode w)) ≤
    mass T.prover T.queries (Miss T pin front decode) + conflicts T .first + conflicts T .second := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (Readout.loss_bound T .first room))
    (Readout.loss_bound T .second room))
  rw [marginal]
  unfold mass Samples.loss
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have l := (samples T .first).charge_nonneg ω
  have r := (samples T .second).charge_nonneg ω
  have p := born_nonneg T.prover T.queries ω
  split
  · next hit =>
    split
    · exact (le_add_of_nonneg_right l).trans (le_add_of_nonneg_right r)
    · next ok =>
      rw [zero_add]
      exact mismatch T pin front decode ω checked hit ok
  · split <;> linarith only [l,r,p]

def cost :=
  mass T.prover T.queries (Miss T pin front decode) + conflicts T .first + conflicts T .second +
    budget T.queries

theorem measured_unexplained {x : Input} (valid : pin.input = some x)
    (checked : T.verifier = pipeline front) (room : 2*(2*T.radius) < QuadField.p) :
    probability T.prover xor T.queries (Unexplained pin front T.input T.later) ≤
      cost T pin front decode :=
  (native_reduction pin front T.input T.later valid (book T) (fun w _ => decode w) T.prover
    T.queries).trans (add_le_add (measured_residual T pin front decode checked room) le_rfl)

end Cryptix.CertiAkita.Direct.Product.Fold
