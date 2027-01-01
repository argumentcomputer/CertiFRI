import CryptixProofs.CertiAkita.DirectProductJoint
import CryptixProofs.CertiAkita.DirectExtractRegistryNative

/-!
# Conditional measured conflicts for the two product registries

The masked key excludes all the edge's range and product queries
as well as the trace draw. For each visible key the disagreement
charge compares two conditional samples with the same commitment
and setup. We retain the normalization at each key, including rare
ones. This does not presume efficient conditional sampling.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Readout

open QuadField (E F L)
open DigitCheck (Edge Shape Ready Ticket Register)
open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Record Book Ran)
open ExtractRegistry (World Trial Samples Matches Conflict born mass marginal born_nonneg)
open TraceLine (Hash)
open Qrom (Prover probability xor)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {W : Type} [Fintype W] (T : Trial W)

def visible (e : Edge) (ω : World W) :=
  (omitProduct e (Sequential.omitEdge e (TraceLine.view ω.1)),T.image e ω)

def samples (e : Edge) : Samples (World W) (Hash × Image) (Array F) where
  mass ω := if T.held e ω then born T.prover T.queries ω else 0
  nonneg ω := by split <;> first | exact born_nonneg .. | exact le_rfl
  key := visible T e
  read := T.read e

def book : Book := fun e H cm => (samples T e).mode (H,cm)

theorem lookup (e : Edge) (ω : World W) :
    register (book T) e ω.1 (T.image e ω) = (samples T e).mode ((samples T e).key ω) := rfl

def disputed (e : Edge) (ω τ : World W) :=
  T.held e ω ∧ T.held e τ ∧
    Conflict ⟨e,T.wide⟩ T.setup T.radius (T.read e τ) (T.read e ω)

def atKey (e : Edge) (k : Hash × Image) :=
  let S := samples T e
  ∑ ω ∈ S.fiber k, ∑ τ ∈ S.fiber k,
    if disputed T e ω τ then born T.prover T.queries ω * born T.prover T.queries τ else 0

def conflicts (e : Edge) :=
  let S := samples T e
  ∑ k ∈ S.keys, atKey T e k / S.total k

theorem conflict_at (e : Edge) (room : 2*(2*T.radius) < QuadField.p)
    (k : Hash × Image) :
    (samples T e).disagree k ≤ atKey T e k := by
  let S := samples T e
  unfold Samples.disagree atKey
  refine Finset.sum_le_sum fun ω hw => ?_
  rw [Samples.miss,Finset.mul_sum]
  refine Finset.sum_le_sum fun τ ht => ?_
  have left : S.key ω = k := by simpa only [Samples.fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  have right : S.key τ = k := by simpa only [Samples.fiber,Finset.mem_filter,Finset.mem_univ,true_and] using ht
  have same : T.image e τ = T.image e ω := (Prod.mk.inj (right.trans left.symm)).2
  have nn : (0:ℝ) ≤ (if disputed T e ω τ then
      born T.prover T.queries ω * born T.prover T.queries τ else 0) := by
    split
    · exact mul_nonneg (born_nonneg ..) (born_nonneg ..)
    · exact le_rfl
  split
  · next ne =>
    change (if T.held e ω then born T.prover T.queries ω else 0) *
      (if T.held e τ then born T.prover T.queries τ else 0) ≤ _
    split
    · next hx =>
      split
      · next hy =>
        have a : Matches ⟨e,T.wide⟩ T.setup T.radius (T.image e ω) (T.read e τ) := by
          rw [← same]
          exact hy
        have hit : disputed T e ω τ := ⟨hx,hy,ExtractRegistry.binding room a hx ne⟩
        rw [ite_eq_left hit]
      · rw [mul_zero]
        exact nn
    · rw [zero_mul]
      exact nn
  · rw [mul_zero]
    exact nn

theorem loss_bound (e : Edge) (room : 2*(2*T.radius) < QuadField.p) :
    (samples T e).loss ≤ conflicts T e := by
  apply (samples T e).loss_le.trans
  refine Finset.sum_le_sum fun k _ => ?_
  exact div_le_div_of_nonneg_right (conflict_at T e room k) ((samples T e).total_nonneg k)

end Cryptix.CertiAkita.Direct.Product.Readout
