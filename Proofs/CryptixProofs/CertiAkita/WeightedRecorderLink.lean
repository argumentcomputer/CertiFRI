import CryptixProofs.CertiAkita.WeightedRecorderSound
import CryptixProofs.CertiAkita.WeightedAlgebraCoupling

/-!
# Reading the weighted setup from the WHIR database

A fixed map assigns the evaluation point, ordinary targets and sparse
weights to each initial challenger state. This accounts explicitly for
the sparse weights, which the weighted WHIR body does not absorb. The
other inputs to the first two predicates come from the current query
key and the recorded database. A pointwise answer rate alone says
nothing about how the predicate changes as the database evolves.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

attribute [local irreducible] dbExtractZkCols dbExtractZkMaskCol dbPreimageRes dbPreimageExt5 dbAbsorbInfo fromDb scanFive

structure Parameters where
  point : Array EF
  targets : Array EF
  weights : Array EF

abbrev Scope := Digest64 → Parameters

def Aligned (scope : Scope) (D : Table) (point targets : Array EF) (em : ExtraMaskOpening) :=
  let init := initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets
  scope init.state = ⟨point,targets,em.msbWeights⟩

def readFirst (scope : Scope) (D : Table) (init : Digest64) (bytes : ByteArray) :
    Option Instance := do
  let p ← Pending.read bytes
  let mask ← dbPreimageExt5 D .whirSumcheck p.mask
  let coord ← dbPreimageExt5 D .whirSumcheck p.coord
  let dots ← dbPreimageRes D 20 p.dots
  let value ← dbPreimageExt5 D .whirSumcheck p.value
  let a := scope init
  return fromDb D p.root a.point a.targets ⟨coord,a.weights,dots,value⟩ mask

structure Second where
  active : Instance
  rho : EF
  gamma : EF
  beta : EF
  z₀ : EF
  y₀ : EF
  z₁ : EF
  y₁ : EF

def Second.bad (s : Second) := s.active.badSecond s.rho.toModel s.gamma.toModel s.beta.toModel
  s.z₀.toModel s.y₀.toModel s.z₁.toModel s.y₁.toModel

/-- At the second absorb, the state already names the first answer.
Read both OOD values from the new key. No use of the second answer is
made in determining the predicate for that answer. -/
def readSecond (scope : Scope) (D : Table) (s : Digest64) (bytes : ByteArray) :
    Option Second := do
  let (r,init,first,y) ← dbAbsorbInfo D s
  if r != 1 then failure
  let a ← readFirst scope D init first
  let (_,ρ,γ,β,z₀,z₁) ← scanFive (wordsOf y)
  let (d₀,d₁) ← decodeDigest64Pair bytes
  let v₀ ← dbPreimageExt5 D .whirOod d₀
  let v₁ ← dbPreimageExt5 D .whirOod d₁
  return ⟨a,ρ,γ,β,z₀,v₀,z₁,v₁⟩

def mark (scope : Scope) (D : Table) (x : WhirQromX) (y : WhirQromY) : Prop :=
  match absorbKeyInfoOfOpt (some x) with
  | none => False
  | some (round,st,bytes) =>
    if round = 1 then ∃ a, readFirst scope D st bytes = some a ∧ a.badFirst y
    else if round = 2 then ∃ a, readSecond scope D st bytes = some a ∧ a.bad y
    else False

private theorem partial_rate {α : Type} (read : Option α) (bad : α → WhirQromY → Prop)
    {rate : ℝ} (nonneg : 0 ≤ rate) (ok : ∀ a, FractionLE (bad a) rate) :
    FractionLE (fun y => ∃ a, read = some a ∧ bad a y) rate := by
  cases read with
  | none =>
    exact ⟨∅, by rw [Finset.card_empty,Nat.cast_zero]; exact mul_nonneg (by positivity) (Nat.cast_nonneg _), by rintro _ ⟨_,h,_⟩; cases h⟩
  | some a =>
    exact (ok a).mono_left (by rintro y ⟨b,h,hb⟩; cases h; exact hb)

theorem mark_rate (scope : Scope) (D : Table) (x : WhirQromX) :
    FractionLE (mark scope D x) (((3:ℝ)/4)/2^259) := by
  unfold mark
  cases absorbKeyInfoOfOpt (some x) with
  | none => exact ⟨∅, by rw [Finset.card_empty,Nat.cast_zero]; exact mul_nonneg (by positivity) (Nat.cast_nonneg _), fun _ h => False.elim h⟩
  | some info =>
    obtain ⟨r,s,b⟩ := info
    dsimp only
    by_cases r₁ : r = 1
    · simp only [r₁,ite_true]
      exact partial_rate _ Instance.badFirst (by positivity) Instance.first_rate
    simp only [ite_eq_right r₁]
    by_cases r₂ : r = 2
    · simp only [r₂,ite_true]
      refine partial_rate _ Second.bad (by positivity) fun a => ?_
      apply (a.active.second_rate a.rho.toModel a.gamma.toModel a.beta.toModel
        a.z₀.toModel a.y₀.toModel a.z₁.toModel a.y₁.toModel).mono_right
      rw [show (2:ℝ)^313 = 2^54 * 2^259 by rw [←pow_add],← div_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    simp only [ite_eq_right r₂]
    exact ⟨∅, by rw [Finset.card_empty,Nat.cast_zero]; exact mul_nonneg (by positivity) (Nat.cast_nonneg _), fun _ h => False.elim h⟩

variable {scope : Scope} {D : Table} {root init : Digest64} {p : Pending}
  {point targets : Array EF} {mask : EF} {em : ExtraMaskOpening}

private theorem some_do {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl

theorem readFirst_eq (nc : ¬ DbHasCollision whirObs D)
    (context : scope init = ⟨point,targets,em.msbWeights⟩)
    (tags : Tags D p root mask em) :
    readFirst scope D init p.bytes = some (fromDb D root point targets em mask) := by
  obtain ⟨sz,y₁,y₂,y₃,y₄,k₁,k₂,k₃,k₄,rfl⟩ := tags
  rw [readFirst, Pending.read_bytes, some_do]
  have e₁ := dbPreimageExt5_of_noCol nc k₁
  have e₂ := dbPreimageExt5_of_noCol nc k₂
  have e₃ := dbPreimageRes_of_noCol nc sz k₃
  have e₄ := dbPreimageExt5_of_noCol nc k₄
  dsimp only
  rw [e₁,some_do,e₂,some_do,e₃,some_do,e₄,some_do,context]
  rfl

theorem readSecond_eq (nc : ¬ DbHasCollision whirObs D) {a : Instance}
    {o₀ o₁ y : WhirQromY} {n : ℕ} {ρ γ β z₀ z₁ v₀ v₁ : EF}
    (key : D (p.key init) = some y)
    (k₀ : D (ext5HashKey .whirOod v₀) = some o₀)
    (k₁ : D (ext5HashKey .whirOod v₁) = some o₁)
    (first : readFirst scope D init p.bytes = some a)
    (scan : scanFive (wordsOf y) = some (n,ρ,γ,β,z₀,z₁)) :
    readSecond scope D (y 0) (digest64PairBytes (o₀ 0) (o₁ 0)) =
      some ⟨a,ρ,γ,β,z₀,v₀,z₁,v₁⟩ := by
  unfold Pending.key at key
  rw [readSecond,dbAbsorbInfo_of_noCol nc key,some_do]
  dsimp only
  rw [ite_eq_right (by decide : ¬ ((1 : UInt64) != 1) = true),first,some_do,scan,some_do]
  dsimp only
  rw [decodeDigest64Pair_eq,some_do]
  dsimp only
  rw [dbPreimageExt5_of_noCol nc k₀,some_do,dbPreimageExt5_of_noCol nc k₁,some_do]
  rfl

end Cryptix.CertiAkita.BlindedHop.Weighted
