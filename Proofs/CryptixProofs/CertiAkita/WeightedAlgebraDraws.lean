import CryptixProofs.CertiAkita.WeightedAlgebraCoupling

/-!
# The weighted draws selected by the executable verifier

The two alignment hypotheses refer to the concrete buffers after each
absorption. Between ρ, γ, β and the two OOD points the same aligned
cursor is propagated through each rejection scan.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open Cryptix.CertiFRI.Qrom
open scoped Classical


namespace Instance

variable (s : Instance)
    {H : WhirHashOracle} {y : WhirQromY} {ch t₃ t₄ t₅ t₆ t₇ : V7Challenger}
    {cur cur' : TwoCursor} {ρ γ β ξ : GoldilocksExt5}
    {oods : Array (GoldilocksExt5 × GoldilocksExt5)}

private theorem aligned_step {w : Stream} {i j : ℕ} {x z : GoldilocksExt5}
    (h : XofStreamAligned H w ch i)
    (scan : xofScanExt5 w i = some (j,x))
    (run : sampleChallengeExt5With H ch = some (t₃,z)) :
    x = z ∧ XofStreamAligned H w t₃ j := by
  obtain ⟨_,e,a⟩ := sampleChallengeExt5With_of_aligned h scan
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans run))
  exact ⟨rfl,a⟩

theorem first_clean (hal : XofStreamAligned H (wordsOf y) (chFlushWith H ch) 0)
    (hr : sampleChallengeExt5With H ch = some (t₃,ρ))
    (hg : sampleChallengeExt5With H t₃ = some (t₄,γ))
    (hb : sampleChallengeExt5With H t₄ = some (t₅,β))
    (ho : readOodSamplesWith H cur t₅ 2 = some (cur',t₆,oods))
    (clean : ¬ s.badFirst y) :
    (∃ n, scanFive (wordsOf y) = some (n,ρ,γ,β,(oods[0]!).1,(oods[1]!).1)) ∧
      ¬s.badRho ρ.toModel ∧ ¬s.badGamma ρ.toModel γ.toModel ∧
      ¬s.badBeta ρ.toModel γ.toModel β.toModel := by
  unfold badFirst at clean
  cases e : scanFive (wordsOf y) with
  | none => rw [e] at clean; exact False.elim (clean trivial)
  | some v =>
    rw [e] at clean
    have run := e
    unfold scanFive at run
    obtain ⟨⟨_,_⟩,first,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,second,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,third,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,fourth,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨n,_⟩,fifth,run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    rw [sampleChallengeExt5With_eq_flush] at hr
    obtain ⟨rfl,a⟩ := aligned_step hal first hr
    obtain ⟨rfl,a⟩ := aligned_step a second hg
    obtain ⟨rfl,a⟩ := aligned_step a third hb
    obtain ⟨sz,chs,_,_,start,_,_,_,_,draw,_⟩ := readOodSamplesWith_extract ho
    have p : sampleChallengeExt5With H t₅ = some (chs 1,(oods[0]!).1) := by
      rw [← start,getElem!_pos _ _ (by omega)]
      exact draw 0
    have q : sampleChallengeExt5With H (chs 1) = some (chs 2,(oods[1]!).1) := by
      rw [getElem!_pos _ _ (by omega)]
      exact draw 1
    obtain ⟨h₀,a⟩ := aligned_step a fourth p
    obtain ⟨h₁,_⟩ := aligned_step a fifth q
    refine ⟨⟨n,?_⟩,fun h => clean (.inl h),fun h => clean (.inr (.inl h)),
      fun h => clean (.inr (.inr h))⟩
    rw [←h₀,←h₁]

theorem second_clean {r g b z₀ y₀ z₁ y₁ : Fp5Model}
    (hal : XofStreamAligned H (wordsOf y) (chFlushWith H ch) 0)
    (hξ : sampleChallengeExt5With H ch = some (t₇,ξ))
    (clean : ¬s.badSecond r g b z₀ y₀ z₁ y₁ y) :
    ¬s.badXi r g b z₀ y₀ z₁ y₁ ξ.toModel := by
  unfold badSecond at clean
  cases e : xofScanExt5 (wordsOf y) 0 with
  | none => rw [e] at clean; exact False.elim (clean trivial)
  | some v =>
    rw [e] at clean
    have eq := (sampleChallengeExt5With_eq_of_aligned_some hal e hξ).1
    rw [eq]
    exact clean

end Instance
end Cryptix.CertiAkita.BlindedHop.Weighted
