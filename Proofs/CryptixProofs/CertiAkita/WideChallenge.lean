import CryptixProofs.CertiAkita.WideBalance
import CryptixProofs.CertiAkita.WeightedRecorderLinkProgress

/-!
# The two LogUp challenges in the first absorb answer

The first digest holds the updated transcript state. The following
24 digests hold 192 words. The scan uses the actual stopping point
of the first extension-field draw for the second one. Exhaustion
of this window is charged as a separate bad outcome.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideBalance

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open BlindedHop.Weighted

def words (y : WhirQromY) := xofWords fun i : Fin 24 => y i.succ

def miss (xs : Bus Fp5Model) (y : WhirQromY) :=
  match xofScanTwoExt5 (words y) 0 with
  | none => True
  | some (_,α,β) => first xs α.toModel ∨ second xs α.toModel β.toModel

set_option exponentiation.threshold 384 in
theorem miss_rate {xs : Bus Fp5Model} (fit : Fits xs) :
    FractionLE (miss xs) (1 / 2^277) := by
  have g := rates fit
  refine (fractionLE_whirQromY_abs_twoExt5 g.1 g.2).mono_right ?_
  norm_num [price]

attribute [local irreducible] xofScanExt5 sampleChallengeExt5With

theorem clean {xs : Bus Fp5Model} {y : WhirQromY} {H : WhirHashOracle}
    {c t u : V7Challenger} {α β : GoldilocksExt5}
    (aligned : XofStreamAligned H (words y) (chFlushWith H c) 0)
    (ra : sampleChallengeExt5With H c = some (t,α))
    (rb : sampleChallengeExt5With H t = some (u,β)) (ok : ¬miss xs y) :
    ¬ first xs α.toModel ∧ ¬ second xs α.toModel β.toModel := by
  unfold miss xofScanTwoExt5 at ok
  cases ha : xofScanExt5 (words y) 0 with
  | none => simp [ha] at ok
  | some pair =>
    obtain ⟨p,x⟩ := pair
    obtain ⟨rfl,ht⟩ := sampleChallengeExt5With_eq_of_aligned_some aligned ha ra
    cases hb : xofScanExt5 (words y) p with
    | none => simp [ha,hb] at ok
    | some pair =>
      obtain ⟨q,z⟩ := pair
      obtain ⟨v,hv,_⟩ := sampleChallengeExt5With_of_aligned ht hb
      obtain ⟨_,eq⟩ := Prod.mk.inj (Option.some.inj (rb.symm.trans hv))
      subst z
      simpa [ha,hb,not_or] using ok

/-- A fixed interpretation for each commitment. If the extractor
does not provide this interpretation, its mismatch is a separate
event in the final statement. -/
structure Policy where
  items : Digest64 → Bus Fp5Model
  fits : ∀ root, Fits (items root)

def mark (p : Policy) : Test := fun _ k y =>
  ∃ state root, k = absorb1Key 1 state root ∧ miss (p.items root) y

theorem stable (p : Policy) : Stable (mark p) := by
  intro _ _ _ _ _ _ _ _ _
  rfl

theorem rate (p : Policy) (D : Table) (k : WhirQromX) :
    FractionLE (mark p D k) (1 / 2^277) := by
  by_cases matchKey : ∃ state root, k = absorb1Key 1 state root
  · obtain ⟨s,r,h⟩ := matchKey
    refine (miss_rate (p.fits r)).mono_left ?_
    rintro _ ⟨s',r',eq,hit⟩
    rwa [(absorb1Key_injective (eq.symm.trans h)).2.2] at hit
  · refine (FractionLE.false.mono_right (by positivity)).mono_left ?_
    rintro _ ⟨s,r,h,_⟩
    exact matchKey ⟨s,r,h⟩

end Cryptix.CertiAkita.WideBalance
