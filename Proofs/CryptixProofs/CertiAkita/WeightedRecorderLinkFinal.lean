import CryptixProofs.CertiAkita.WeightedRecorderLinkReady
import CryptixProofs.CertiAkita.WeightedRecorderLinkAlignment

/-!
# Algebraic readiness from the observed weighted setup keys

The final-database predicates are evaluated at the exact WHIR keys.
This proof needs both the assignment of public inputs to init states
and the absence of marked keys in the final database. These conditions
are kept separate from the proved query-recording bound.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

attribute [local irreducible] AllQueriesInDb dbExtractZkCols dbExtractZkMaskCol fromDb

def Hit (scope : Scope) (D : Table) := ∃ x y, D x = some y ∧ mark scope D x y

variable {scope : Scope} {H : Answers} {D : Table} {point targets : Array EF}
  {em : ExtraMaskOpening} {proof : ByteArray} {root : Digest64} {mask : EF}

theorem clean_first {init : Digest64} {p : Pending} {y : WhirQromY} {a : Instance}
    (clean : ¬Hit scope D) (key : D (p.key init) = some y)
    (read : readFirst scope D init p.bytes = some a) : ¬a.badFirst y := by
  intro bad
  apply clean
  refine ⟨p.key init,y,key,?_⟩
  have decode : absorbKeyInfoOfOpt (some (p.key init)) = some (1,init,p.bytes) := by
    simp only [Pending.key, absorbKeyInfoOfOpt, beq_self_eq_true, ite_true,
      BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]
  unfold mark
  rw [decode]
  dsimp only
  rw [ite_eq_left rfl]
  exact ⟨a,read,bad⟩

theorem clean_second {s d e : Digest64} {y : WhirQromY} {a : Second}
    (clean : ¬Hit scope D) (key : D (absorb2Key 2 s d e) = some y)
    (read : readSecond scope D s (digest64PairBytes d e) = some a) : ¬a.bad y := by
  intro bad
  apply clean
  refine ⟨absorb2Key 2 s d e,y,key,?_⟩
  have decode : absorbKeyInfoOfOpt (some (absorb2Key 2 s d e)) =
      some (2,s,digest64PairBytes d e) := by
    simp only [absorb2Key, absorbKeyInfoOfOpt, beq_self_eq_true, ite_true,
      BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]
  unfold mark
  rw [decode]
  dsimp only
  rw [ite_eq_right (by decide : (2:UInt64) ≠ 1), ite_eq_left rfl]
  exact ⟨a,read,bad⟩

theorem ready_of_recorded (nc : ¬ DbHasCollision whirObs D)
    (fixed : Aligned scope D point targets em) (clean : ¬Hit scope D)
    (rec : Recorded H D point targets em proof root mask) :
    Ready H D point targets em proof root mask := by
  obtain ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,claim,oods,p,
    _,rd,_,tags,hr,hg,hb,ho,hc,setup,cl,first,_⟩ := rec
  obtain ⟨y₁,o₀,o₁,y₂,k₁,k₀a,k₁a,k₂,hm₇⟩ := setup
  obtain ⟨hm,aligned₁⟩ := first_aligned (point := point) (targets := targets) nc tags k₁
  have read₁ := readFirst_eq (scope := scope) (init := (initial D point targets).state)
    nc fixed tags
  have ok₁ := clean_first clean k₁ read₁
  let s := fromDb D root point targets em mask
  obtain ⟨⟨n,scan⟩,rho,gamma,beta⟩ :=
    s.first_clean (ch := observe (whirOracleOfDbFor 5 D) cert.params point targets em root mask)
      (y := y₁) aligned₁ hr hg hb ho ok₁
  have read₂ := readSecond_eq nc k₁ k₀a k₁a read₁ scan
  have ok₂ := clean_second clean k₂ read₂
  have aligned₂ := second_aligned (y₁ := y₁) nc hm hr hg hb ho k₀a k₁a k₂
  have xi := s.second_clean (y := y₂) (r := ρ.toModel) (g := γ.toModel) (b := β.toModel)
    (z₀ := (oods[0]!).1.toModel) (y₀ := (oods[0]!).2.toModel)
    (z₁ := (oods[1]!).1.toModel) (y₁ := (oods[1]!).2.toModel) aligned₂ hc ok₂
  obtain ⟨len,_⟩ := readOodSamplesWith_extract ho
  exact ⟨c₃,t₇,ρ,γ,β,ξ,claim,oods,by rw [proofRoot0,rd]; rfl,
    by rw [hm₇.2.2.2.1]; exact hm₇,first,len,cl,rho,gamma,beta,xi⟩

end Cryptix.CertiAkita.BlindedHop.Weighted
