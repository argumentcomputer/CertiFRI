import CryptixProofs.CertiAkita.DirectControlBoundaryMass
import CryptixProofs.CertiAkita.DirectControlController

/-!
# Measuring complete records before fallback projection

A report is counted only when the optional decoder returns the
anchor label, all retained replies and the actual cached digests
for the selected seed. A failed branch is never counted through
the default value of the total projection. Distinct families have
disjoint sets of work labels, including on non-injective decoders.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count Delays within)
open Fork.Tail (width Index Replies Selector Output Accepted pack atSeed chance chance_bounds fresh
  controllerMass selectedMass SelectedEvent by_label)
open Qrom (xor Prover probability)
open Cryptix.CertiFRI.Oracle.Program (avg avg_mono)
open scoped Classical

open QuadField (F)
open Direct.Tail.Replay (Route)
open ExtractMeter (Strategy)
open Fork.Tail (observed)

private theorem redecide {p : Prop} (x y : Decidable p) {a b : ℝ} :
    @ite ℝ p x a b = @ite ℝ p y a b := by rw [Subsingleton.elim x y]

private theorem indicator_sum {I Y Z : Type} [Fintype I] [Fintype Z]
    (weight : Z → ℝ) (decode : Z → Y) (label : I → Y)
    (inj : Function.Injective label) (test : I → Prop) :
    (∑ z, if ∃ i, test i ∧ decode z = label i then weight z else 0) =
      ∑ i, if test i then ∑ z, weight z * indicator (label i) (decode z) else 0 := by
  have split (i : I) :
      (if test i then ∑ z, weight z * indicator (label i) (decode z) else 0) =
      ∑ z, if test i ∧ decode z = label i then weight z else 0 := by
    by_cases ok : test i <;> simp [ok,indicator]
  simp only [split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hit : ∃ i, test i ∧ decode z = label i
  · rw [ite_eq_left hit]
    obtain ⟨i,ok,eq⟩ := hit
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left ⟨ok,eq⟩]
    intro j _ ne
    exact ite_eq_right (fun other => ne (inj (other.2.symm.trans eq)))
  · rw [ite_eq_right hit]
    exact (Finset.sum_eq_zero fun j _ => ite_eq_right (fun ok => hit ⟨j,ok⟩)).symm

private theorem word_mass {Z : Type} [Fintype Z] (B : Strategy Z)
    (P : Z → Hash → Prop) (H : Hash) (z : Z) :
    Extract.anchor B.prover B.calls P H z = if P z H then observed B.prover B.calls H z else 0 := by
  by_cases yes : P z H
  · rw [ite_eq_left yes]
    exact Fork.Tail.observed_anchor _ _ yes
  · rw [ite_eq_right yes]
    by_contra nonzero
    exact yes (Extract.anchor_ok B.prover B.calls P H z nonzero)

namespace Controller

variable {W : Type} [Fintype W] {r : Route W} {x : Input} {s : Array F}
    {C : Strategy W} {R L : ℕ} (M : Controller r x s C R L)

def Reports (test : SelectedEvent W x.profile) (z : M.Z) (H : Hash) :=
  ∃ w zs, test (Direct.Tail.Sign.atSeed r w H) H w zs ∧
    M.decode z = some (pack x.profile (Direct.Tail.Sign.atSeed r w H) H w zs)

def Produced (z : M.Z) (H : Hash) :=
  ∃ w zs, M.decode z = some (pack x.profile (Direct.Tail.Sign.atSeed r w H) H w zs)

theorem reports_at (test : SelectedEvent W x.profile) (H : Hash) :
    Extract.acceptAt M.strategy.prover M.strategy.calls (M.Reports test) H =
    ∑ w, ∑ zs, if test (Direct.Tail.Sign.atSeed r w H) H w zs then
      controllerMass C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
        (Accepted r x s) R H w zs else 0 := by
  let seed := Direct.Tail.Sign.atSeed r
  let label := fun a : W × Replies W x.profile =>
    some (pack x.profile (seed a.1 H) H a.1 a.2)
  have inj : Function.Injective label := by
    intro a b eq
    have h := Option.some.inj eq
    exact Prod.ext (congrArg (fun v => v.1) h) (congrArg (fun v => v.2.1) h)
  have sum := indicator_sum (observed M.strategy.prover M.strategy.calls H) M.decode label inj
    (fun a => test (seed a.1 H) H a.1 a.2)
  rw [Fintype.sum_prod_type] at sum
  simp only [Prod.exists] at sum
  rw [← Extract.anchor_sum]
  simp only [word_mass,Reports,← M.law H,expect_eq,Function.comp_apply]
  refine Eq.trans ?_ sum
  exact Finset.sum_congr rfl fun _ _ => redecide _ _

theorem reports_law (test : SelectedEvent W x.profile) :
    probability M.strategy.prover xor M.strategy.calls (M.Reports test) =
      selectedMass C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R test := by
  rw [← Extract.average_accept,by_label]
  exact congrArg avg (funext (M.reports_at test))

theorem produced_at (H : Hash) :
    Extract.acceptAt M.strategy.prover M.strategy.calls M.Produced H =
    ∑ w, ∑ zs, controllerMass C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
      (Accepted r x s) R H w zs := by
  have eq : M.Produced = M.Reports (fun _ _ _ _ => True) := by simp [funext_iff,Produced,Reports]
  rw [eq,M.reports_at]
  simp only [ite_true]

end Controller
end Cryptix.CertiAkita.Direct.Control
