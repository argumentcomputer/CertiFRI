import CryptixProofs.CertiAkita.LinkCoinKernel
import CryptixProofs.CertiAkita.LinkCoinPostTest
import CryptixProofs.CertiAkita.LinkShapeCheck

/-!
# Splitting an incorrect linked opening after the endpoint check

The sign stream here is arbitrary. The same signs are used in the
endpoint, the public table and the challenge sample. After excluding
an opening error and a false sum-check, an invalid table or sign claim
witnesses the algebraic test fault. Otherwise any wrong column forces
a collision at the observed mixer.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Fp128.Ext (scalar)
open LinkAxis (Axes mixer)
open LinkWire (Transcript)
open LinkCombined (Matrix Draws SumcheckMiss atWeight Test Invalid Collision)
open LinkPath (Source matrix observed)

variable {H : LinkDigest.Full} {coins : LinkGame.Fields} {nv : ℕ}
  {ctx air wire : ByteArray} {root : P3.Digest64} {t : Transcript}
  {o : WideAir.Obligations} {a : Axes}

attribute [local irreducible] LinkKernel.final? probes LinkCombined.mle

private theorem exact_sum (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (S : Digest64 → SignRow) (endpoint : check S t a o.pcs.value)
    (X : Source) (opened : ¬ LinkPath.OpeningError X o t)
    (noMistake : ¬ SumcheckMiss t (matrix X o.pcs.root t) (atWeight t a (probes S t))) :
    LinkKernel.claim t = LinkCombined.dot (matrix X o.pcs.root t) (atWeight t a (probes S t)) := by
  obtain ⟨y,read,eq⟩ := endpoint
  have value : scalar o.pcs.value = LinkCombined.mle t (matrix X o.pcs.root t) :=
    not_ne_iff.mp opened
  have history := (LinkShapeCheck.final_iff h).mp read
  rw [← h.nv_eq] at history
  rw [value] at eq
  exact not_ne_iff.mp fun ne => noMistake ⟨ne,y,history,eq⟩

private theorem observed_test (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (Z : Matrix t) (d : Draws t) (a : Axes)
    (eq : LinkKernel.claim t = LinkCombined.dot Z (atWeight t a d)) :
    Test Z (observed t a (mixer t)) ((d,scalar t.r,scalar t.s),scalar t.w) := by
  rw [LinkKernel.claim,LinkCombined.dot,atWeight,LinkCombined.public_sum] at eq
  exact ⟨LinkShapeCheck.moments_bounded h,LinkShapeCheck.report_bound h,eq⟩

theorem discrepancy (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (ha : LinkAxis.Receipt t o.air a) (S : Digest64 → SignRow)
    (endpoint : check S t a o.pcs.value) (X : Source) (opened : ¬ LinkPath.OpeningError X o t)
    (noMistake : ¬ SumcheckMiss t (matrix X o.pcs.root t) (atWeight t a (probes S t)))
    (failed : ¬ LinkPath.Correct X o t) :
    let Z := matrix X o.pcs.root t
    let d := probes S t
    let c := observed t a (mixer t)
    let u := (d,scalar t.r,scalar t.s)
    Collision ha.domain Z (mixer t) ∨ (Test Z c (u,scalar t.w) ∧ Invalid Z c u) := by
  intro Z d c u
  have passed := observed_test h Z d a (exact_sum h S endpoint X opened noMistake)
  by_cases good : LinkCombined.Correct Z c u
  · have same : LinkLift.reduce (LinkLift.unflatten t.moments) =
        LinkLift.weighted Z (LinkAxis.view t a.a) (LinkAxis.view t a.b) := good.reduce
    rw [ha.target,ha.left,ha.right] at same
    left
    refine ⟨?_,?_⟩
    · by_contra clean
      exact failed ⟨good.1,ha.domain,fun k => not_ne_iff.mp fun ne => clean ⟨k,ne⟩⟩
    · rw [LinkAxis.combine_mixer,← LinkAxis.weighted_at,LinkAxis.highAt_mixer]
      exact same
  · exact .inr ⟨passed,(LinkCombined.invalid_iff ..).mpr good⟩

end Cryptix.CertiAkita.LinkCoin
