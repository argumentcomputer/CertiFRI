import CryptixProofs.CertiAkita.DirectControlState

/-!
# Transfer of retained families through a projection of the work word

At a fixed oracle the packed record still contains the anchor label
and every measured reply. Different families thus have disjoint
preimages, even when many full work words decode to one record.
The controller needs no access to the property being transferred.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open QuadField (F)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy)
open Direct.Tail.Replay (Route)
open Cryptix.CertiAkita.Direct.Sequential (Public)
open Direct.Tail.Sign (atSeed)
open Qrom (Prover probability xor)
open Fork.Tail (Output Replies pack Accepted controllerMass selectedMass SelectedEvent
  observed observed_nn observed_anchor by_label)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg_mono)
open Extract (anchor anchor_ok anchor_sum average_accept)
open Fork.Tail (completed disputed missing reportEvent report_hit)

private theorem disjoint_sum {I Z Y : Type} [Fintype I] [Fintype Z] [DecidableEq Y]
    (mass : Z → ℝ) (nn : ∀ z, 0 ≤ mass z) (value : I → ℝ)
    (label : I → Y) (unique : Function.Injective label) (decode : Z → Y)
    (test : I → Prop) (win : Y → Prop)
    (cover : ∀ i, value i ≤ ∑ z, mass z * (if decode z = label i then 1 else 0))
    (send : ∀ i, test i → win (label i)) :
    (∑ i, if test i then value i else 0) ≤ ∑ z, if win (decode z) then mass z else 0 := by
  calc
    _ ≤ ∑ i, ∑ z, if test i ∧ decode z = label i then mass z else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hit : test i
      · simpa only [hit,true_and,ite_true,mul_ite,mul_one,mul_zero] using cover i
      · simp [hit]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hit : ∃ i, test i ∧ decode z = label i
      · obtain ⟨i,ok,eq⟩ := hit
        have yes : win (decode z) := eq.symm ▸ send i ok
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left ⟨ok,eq⟩,
          ite_eq_left yes]
        intro j _ ne
        exact ite_eq_right (fun other => ne (unique (other.2.symm.trans eq)))
      · rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (fun ok => hit ⟨i,ok⟩))]
        exact ite_nonneg (nn z) le_rfl

variable {W Z : Type} [Fintype W] [Fintype Z]

def Covers (r : Route W) (x : Input) (s : Array F) (C : Strategy W) (R : ℕ)
    (B : Strategy Z) (projection : Z → Output W x.profile) : Prop :=
  ∀ H w zs, controllerMass C.prover C.calls x.profile (atSeed r) (Accepted r x s) R H w zs ≤
    expect B H (fun z => if projection z = pack x.profile (atSeed r w H) H w zs then 1 else 0)

private theorem anchor_indicator (B : Strategy Z) (P : Z → Hash → Prop) (H : Hash) (z : Z) :
    anchor B.prover B.calls P H z =
      if P z H then observed B.prover B.calls H z else 0 := by
  by_cases yes : P z H
  · rw [ite_eq_left yes]
    exact observed_anchor _ _ yes
  · rw [ite_eq_right yes]
    by_contra nonzero
    exact yes (anchor_ok B.prover B.calls P H z nonzero)

variable (r : Route W) (x : Input) (s : Array F) (C : Strategy W) (R : ℕ)
    (B : Strategy Z) (projection : Z → Output W x.profile)

theorem projected_controlled (law : Covers r x s C R B projection)
    (test : SelectedEvent W x.profile) (event : Output W x.profile → Hash → Prop)
    (send : ∀ d H w zs, test d H w zs → event (pack x.profile d H w zs) H) :
    selectedMass C.prover C.calls x.profile (atSeed r) (Accepted r x s) R test ≤
      probability B.prover xor B.calls (fun z H => event (projection z) H) := by
  rw [by_label,← average_accept]
  refine avg_mono fun H => ?_
  rw [← anchor_sum]
  simp only [anchor_indicator]
  let label : W × Replies W x.profile → Output W x.profile :=
    fun a => pack x.profile (atSeed r a.1 H) H a.1 a.2
  have injective : Function.Injective label := by
    intro a b eq
    exact Prod.ext (congrArg (fun y => y.1) eq) (congrArg (fun y => y.2.1) eq)
  let value := fun a : W × Replies W x.profile =>
    controllerMass C.prover C.calls x.profile (atSeed r) (Accepted r x s) R H a.1 a.2
  have pay (a : W × Replies W x.profile) :
      value a ≤ ∑ z, observed B.prover B.calls H z *
        (if projection z = label a then 1 else 0) := by
    rw [← expect_eq]
    exact law H a.1 a.2
  have upper := disjoint_sum (observed B.prover B.calls H) (observed_nn B.prover B.calls H)
    value label injective projection (fun a => test (atSeed r a.1 H) H a.1 a.2)
    (fun y => event y H) pay (fun a => send (atSeed r a.1 H) H a.1 a.2)
  rw [Fintype.sum_prod_type] at upper
  exact upper

theorem projected_reports (read cells left : W → Array F) {pin : Public}
    (valid : pin.input = some x) (law : Covers r x s C R B projection) :
    missing r x s read cells left C R pin ≤
      probability B.prover xor B.calls (fun z H => reportEvent r x s read cells left pin
        (projection z) H) :=
  projected_controlled r x s C R B projection law
    (completed r x s read cells left (disputed r pin)) _
    (report_hit r x s read cells left valid)

end Cryptix.CertiAkita.Direct.Control
