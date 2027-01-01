import CryptixProofs.CertiAkita.LinkCoinPostRate

/-!
# Moment and power-batch faults after fixing the signs

A fixed wrong moment table disagrees in some row. The first
coordinate can hide that row at up to 126 roots. Otherwise the
second coordinate has at most four roots. Power batching is counted
after fixing both coordinates, so even reports depending on them are
covered if fixed before the third stream.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle
open Fp128 (F le)
open Fp128.Ext (scalar)
open LinkDigest (Row toDigest)
open LinkSign (K Signs Wrong)
open LinkCombined (Claims Test Invalid SignMiss MomentMiss)


variable {I J : Type} [Fintype I] [Fintype J]

def MomentFault (X : I → J → K) (c : Claims I J K) (signs : Signs I J) (r s : K) :=
  MomentMiss X c (signs,r,s)

def BatchFault (X : I → J → K) (c : Claims I J K) (signs : Signs I J) (r s w : K) : Prop :=
  Wrong X signs (c.reports (signs,r,s)) ∧
    LinkCombined.Equality (RingHom.id K) X c (signs,r,s) w

theorem moment_stream_rate (X : I → J → K) (c : Claims I J K) (signs : Signs I J)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (SeenTwo (MomentFault X c signs)) (16*130/2^128) := by
  let d := c.moments signs
  let e := LinkCombined.actual X c signs
  by_cases fault : ¬LinkSign.Bad X ∧ LinkLift.Bounded d ∧ d ≠ e
  · obtain ⟨small,valid,wrong⟩ := fault
    have real : LinkLift.Bounded e :=
      LinkLift.table_bounded (c.a signs) (c.b signs) cells (LinkCombined.small_cells small)
    obtain ⟨k,t,bad⟩ := LinkLift.cast_difference (RingHom.id K) valid real wrong
    let E := fun r : K => LinkLift.row d r k = LinkLift.row e r k
    let P := fun r s : K => LinkLift.evalAt d r s = LinkLift.evalAt e r s
    have first : FractionLE E (((126 : ℕ) : ℝ)/Fintype.card K) := by
      simpa only [E,LinkLift.row] using
        LinkLift.univariate_rate (n := 126) (fun j => (d k j : K)) (fun j => (e k j : K))
          ⟨t,bad⟩
    have second (r : K) (miss : ¬ E r) :
        FractionLE (P r) (((4 : ℕ) : ℝ)/Fintype.card K) := by
      simpa only [P,LinkLift.eval_rows] using
        LinkLift.univariate_rate (n := 4) (LinkLift.row d r) (LinkLift.row e r) ⟨k,miss⟩
    have total : 16*((126 : ℕ) : ℝ)/2^128 + 16*((4 : ℕ) : ℝ)/2^128 =
        16*130/2^128 := by norm_num
    apply ((seen_pair P E 126 4 first second).mono_right total.le).mono_left
    rintro v ⟨r,s,hr,hs,collision⟩
    exact ⟨r,s,hr,hs,collision.2.2.2⟩
  · refine (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 16*130/2^128)).mono_left ?_
    rintro _ ⟨_,_,_,_,collision⟩
    exact fault ⟨collision.1,collision.2.1,collision.2.2.1⟩

theorem batch_stream_rate (X : I → J → K) (c : Claims I J K) (signs : Signs I J) :
    FractionLE (SeenThree (BatchFault X c signs)) (16*704/2^128) := by
  have each (r s : K) : FractionLE (BatchFault X c signs r s)
      (((704 : ℕ) : ℝ) / Fintype.card K) := by
    by_cases wrong : Wrong X signs (c.reports (signs,r,s))
    · have rate := LinkSign.power_rate
        (LinkLift.evalAt (c.moments signs) r s)
        (LinkLift.evalAt (LinkCombined.actual X c signs) r s)
        (LinkSign.claimed (c.reports (signs,r,s))) (LinkSign.observed X signs) wrong
      exact rate.mono_left fun _ h => h.2
    · refine (FractionLE.false.mono_right (by positivity :
        (0 : ℝ) ≤ ((704 : ℕ) : ℝ)/Fintype.card K)).mono_left ?_
      exact fun _ h => wrong h.1
  simpa only [Nat.cast_ofNat] using seen_last (BatchFault X c signs) 704 each

end Cryptix.CertiAkita.LinkCoin
