import CryptixProofs.CertiAkita.LinkLiftColumns

/-!
# Fixed-column bound for the two-stage link test

The matrix and targets are fixed before the uniform quintic mixer.
The reported table can be any function of that mixer. Two independent
uniform fp128 points then check the fixed table. The bound does not
cover sampler bias, adaptive transcript queries, the sign probes or
authentication of the final opening.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (eqPointBitWeight)
open LinkWire (Transcript)
open LinkLift (K Diagonals Bounded unflatten weighted separated)

def targets (o : OuterAirTransparentResult) (c : Fin 20) : Fp5Model :=
  (o.targets.getD c.val GoldilocksExt5.zero).toModel

def combine (v : Fin 20 → Fp5Model) (z : Fp5Model) : Fp5Model :=
  ∑ i, v i * z^i.val

def highAt (t : Transcript) (o : OuterAirTransparentResult) (z : Fp5Model)
    (j : Index t) : Fp5Model :=
  let col := j.val / span t o
  if col < 20 then
    eqPointBitWeight (o.zWhir.extract (t.nv/2) o.zWhir.size) (j.val % span t o) *
      z ^ col
  else 0

variable {t : Transcript} {o : OuterAirTransparentResult} {axes : Axes}

theorem highAt_mixer (t : Transcript) (o : OuterAirTransparentResult) :
    highAt t o (mixer t) = high t o := rfl

theorem combine_mixer (t : Transcript) (o : OuterAirTransparentResult) :
    combine (targets o) (mixer t) = mixedTarget t o := rfl

theorem weighted_at (h : Domain t o) (X : Index t → Index t → K) (z : Fp5Model) :
    weighted X (low t o) (highAt t o z) = combine (columnValue h X) z := by
  refine weighted_by h X (highAt t o z) z ?_ ?_
  · intro c u
    have pos : 0 < span t o := Nat.two_pow_pos _
    have div : (c.val * span t o + u.val) / span t o = c.val := by
      rw [Nat.add_comm,Nat.mul_comm c.val,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt u.isLt,Nat.zero_add]
    have rem : (c.val * span t o + u.val) % span t o = u.val := by
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt u.isLt]
    simp only [highAt,column_index,div,rem,ite_eq_left c.isLt]
  · intro j past
    have ge : 20 ≤ j.val / span t o := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr past
    simp only [highAt,ite_eq_right (Nat.not_lt_of_ge ge)]

theorem mixer_rate (h : Domain t o) (X : Index t → Index t → K)
    (wrong : ∃ c, targets o c ≠ columnValue h X c) :
    FractionLE (fun z => combine (targets o) z = combine (columnValue h X) z)
      (19 / (Fintype.card Fp5Model : ℝ)) := by
  simpa only [combine,Nat.cast_ofNat] using
    LinkLift.univariate_rate (n := 19) (targets o) (columnValue h X) wrong

def Event (t : Transcript) (o : OuterAirTransparentResult) (X : Index t → Index t → K)
    (report : Fp5Model → Diagonals) (draw : Fp5Model × K × K) : Prop :=
  Bounded (report draw.1) ∧
  LinkLift.reduce (report draw.1) = combine (targets o) draw.1 ∧
  LinkLift.eval (report draw.1) draw.2.1 draw.2.2 =
    4 * separated X (low t o) (highAt t o draw.1) draw.2.1 draw.2.2

theorem Receipt.event (h : Receipt t o axes) (X : Index t → Index t → K)
    (report : Fp5Model → Diagonals) (sent : report (mixer t) = unflatten t.moments)
    (r s : K) (checked : LinkLift.eval (unflatten t.moments) r s =
      4 * separated X (view t axes.a) (view t axes.b) r s) :
    Event t o X report (mixer t,r,s) := by
  simp only [Event,sent,combine_mixer,highAt_mixer]
  rw [h.left,h.right] at checked
  exact ⟨h.domain.bounded,h.target,checked⟩

theorem false_column_rate (h : Domain t o) (X : Index t → Index t → K)
    (small : ∀ i j, LinkSign.Small (4 * X i j))
    (wrong : ∃ c, targets o c ≠ columnValue h X c)
    (report : Fp5Model → Diagonals) :
    FractionLE (Event t o X report)
      (19 / (Fintype.card Fp5Model : ℝ) + 130 / (Fp128.q : ℝ)) := by
  refine LinkLift.pair_rate _ _ (by positivity) (mixer_rate h X wrong) ?_
  intro z miss
  by_cases ok : Bounded (report z) ∧
      LinkLift.reduce (report z) = combine (targets o) z
  · have mismatch : LinkLift.reduce (report z) ≠ weighted X (low t o) (highAt t o z) := by
      rw [ok.2,weighted_at h]
      exact miss
    exact (LinkLift.false_opening_rate X _ _ h.cells small ok.1 mismatch).mono_left
      fun _ hit => hit.2.2
  · refine (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 130 / (Fp128.q : ℝ))).mono_left ?_
    exact fun _ hit => ok ⟨hit.1,hit.2.1⟩

end Cryptix.CertiAkita.LinkAxis
