import CryptixProofs.CertiAkita.QuadBatchRoots

/-!
# Joint soundness of the p275 post-report evaluation

The two tables and two vectors are fixed before the three digests.
A single work test, on the first digest, pays for the three
conditional degree bounds. The true probe vector may be any
base-field vector represented by its centered integers.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadBatch

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p K E L model)
open QuadDraw (Limited)
open LinkLift (Diagonals evalAt row)
open scoped Classical


private theorem outside {T : Type} [Fintype T] {P : T → Prop} {n : ℕ}
    (bound : Limited P n) (room : n < Fintype.card T) : ∃ x, ¬ P x := by
  obtain ⟨s,size,hit⟩ := bound
  by_contra! all
  have cover : Finset.univ ⊆ s := fun x _ => hit x (all x)
  exact (Nat.not_le_of_lt room) (Finset.card_univ.symm.trans_le ((Finset.card_le_card cover).trans size))

private theorem room {n : ℕ} (small : n ≤ 704) : n < Fintype.card L := by
  rw [QuadField.card]
  exact small.trans_lt (by decide +kernel)

variable {d d' : Diagonals} {v v' : Reports}

theorem eval_eq (hd : LinkLift.Bounded d) (hd' : LinkLift.Bounded d')
    (hv : Bounded v) (hv' : Bounded v') :
    (∀ r s w, eval d v r s w = eval d' v' r s w) ↔ d = d' ∧ v = v' := by
  constructor
  · intro same
    by_contra wrong
    have bad : d ≠ d' ∨ v ≠ v' := not_and_or.mp wrong
    obtain ⟨r,hr⟩ := outside (row_limit hd hd') (room (by decide))
    obtain ⟨s,hs⟩ := outside (moment_limit d d' r hr) (room (by decide))
    obtain ⟨w,hw⟩ := outside (report_limit hv hv' bad r s hs) (room (by decide))
    exact hw (same r s w)
  · rintro ⟨rfl,rfl⟩ _ _ _
    rfl

theorem post_rate (hd : LinkLift.Bounded d) (hd' : LinkLift.Bounded d')
    (hv : Bounded v) (hv' : Bounded v') (bad : d ≠ d' ∨ v ≠ v') :
    FractionLE (fun z : Fin 3 → Digest64 => ∃ r s w, QuadDraw.post? z = some (r,s,w) ∧
      eval d v (model r) (model s) (model w) = eval d' v' (model r) (model s) (model w))
      (834/2^280) := by
  have h := QuadDraw.post_rate (RowsAgree d d') (MomentsAgree d d') (Collision d d' v v')
    (row_limit hd hd') (moment_limit d d') (fun r s _ => report_limit hv hv' bad r s)
  apply h.mono_left
  rintro z ⟨r,s,w,read,equal⟩
  exact ⟨r,s,w,read,.inr (.inr equal)⟩

theorem centered_post_rate (hd : LinkLift.Bounded d) (hd' : LinkLift.Bounded d')
    (hv : Bounded v) (z : Fin 704 → K) (bad : d ≠ d' ∨ v ≠ centered z) :
    FractionLE (fun u : Fin 3 → Digest64 => ∃ r s w, QuadDraw.post? u = some (r,s,w) ∧
      eval d v (model r) (model s) (model w) =
        LinkSign.mix (evalAt d' (model r) (model s)) (fun i => algebraMap K L (z i)) (model w))
      (834/2^280) := by
  simpa only [eval_centered] using post_rate hd hd' hv (centered_bounded z) bad

theorem field_post_rate (hd : LinkLift.Bounded d) (hd' : LinkLift.Bounded d')
    (hv : Bounded v) (z : Fin 704 → K) (bad : d ≠ d' ∨ ∃ i, (v i : K) ≠ z i) :
    FractionLE (fun u : Fin 3 → Digest64 => ∃ r s w, QuadDraw.post? u = some (r,s,w) ∧
      eval d v (model r) (model s) (model w) =
        LinkSign.mix (evalAt d' (model r) (model s)) (fun i => algebraMap K L (z i)) (model w))
      (834/2^280) := by
  apply centered_post_rate hd hd' hv z
  rcases bad with diff | ⟨i,diff⟩
  · exact .inl diff
  · right
    intro same
    apply diff
    rw [same,centered,ZMod.coe_valMinAbs]

end Cryptix.CertiAkita.QuadBatch
