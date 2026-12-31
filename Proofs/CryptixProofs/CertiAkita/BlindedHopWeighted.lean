import CryptixProofs.CertiAkita.BlindedHop

/-!
# The weighted WHIR statement at the first sum-check

For an accepting call with a real extra mask, recover the exact root
and canonical mask target read from the proof. Follow the extra transcript
absorptions and derive the initial scalar actually used by round zero.
This is a deterministic refinement of the weighted verifier.
-/

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom

/-- The combined target always starts with a ρ-scaled mask value.
The same γ is used for the ordinary and high-half targets. -/
def combine (γ ρ mask : GoldilocksExt5) (xs : Array GoldilocksExt5) : GoldilocksExt5 :=
  (List.range xs.size).foldl
    (fun acc i => acc.add ((powersExt5 γ xs.size)[i]!.mul xs[i]!)) (ρ.mul mask)

noncomputable def combined (γ ρ mask : GoldilocksExt5)
    (xs : Array GoldilocksExt5) : Fp5Model :=
  ρ.toModel * mask.toModel + ∑ i : Fin xs.size, xs[i.val].toModel * γ.toModel ^ i.val

private theorem combine_shift (l : List Nat) (f : Nat → GoldilocksExt5)
    (x y : GoldilocksExt5) :
    ((l.foldl (fun acc i => acc.add (f i)) x).toModel -
      (l.foldl (fun acc i => acc.add (f i)) y).toModel) = x.toModel - y.toModel := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, ih]
    change (x + f i).toModel - (y + f i).toModel = _
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_add, add_sub_add_right_eq_sub]

theorem combine_eq (γ ρ mask : GoldilocksExt5) (xs : Array GoldilocksExt5) :
    (combine γ ρ mask xs).toModel = combined γ ρ mask xs := by
  have shift := combine_shift (List.range xs.size)
    (fun i => (powersExt5 γ xs.size)[i]!.mul xs[i]!) (ρ.mul mask) GoldilocksExt5.zero
  rw [show GoldilocksExt5.zero.toModel = 0 from GoldilocksExt5.toModel_zero, sub_zero, sub_eq_iff_eq_add] at shift
  unfold combine combined
  rw [shift, batchedTarget_fold_refines]
  change (ρ * mask).toModel + _ = _
  rw [GoldilocksExt5.toModel_mul]

def observe (H : WhirHashOracle) (p : WhirParams) (point targets : Array GoldilocksExt5)
    (em : ExtraMaskOpening) (root : Digest64) (mask : GoldilocksExt5) : V7Challenger :=
  let base := (initWhirChallengerMultiWith H p point targets).observeDigest64 root
  let mt := observeTaggedWith H base .whirSumcheck (GoldilocksExt5.pushBytes .empty mask)
  let coord := observeTaggedWith H mt .whirSumcheck (GoldilocksExt5.pushBytes .empty em.msbCoord)
  let dots := observeTaggedWith H coord .whirSumcheck
    (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
  observeTaggedWith H dots .whirSumcheck (GoldilocksExt5.pushBytes .empty em.maskEval)

/-- Starts from the parsed root and mask target, retaining the first
sum-check call, including the two contributions of the extra mask. -/
def Started (H : WhirHashOracle) (p : WhirParams) (point targets : Array GoldilocksExt5)
    (em : ExtraMaskOpening) (proof : ByteArray) (root : Digest64) (mask : GoldilocksExt5) : Prop :=
  ∃ (c₁ c₂ c₃ : TwoCursor) (t₃ t₄ t₅ t₆ t₇ : V7Challenger)
      (ρ γ β ξ claim : GoldilocksExt5) (oods : Array (GoldilocksExt5 × GoldilocksExt5)),
    (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (c₁,root) ∧
    c₁.readFrontExt5 = some (c₂,mask) ∧
    sampleChallengeExt5With H (observe H p point targets em root mask) = some (t₃,ρ) ∧
    sampleChallengeExt5With H t₃ = some (t₄,γ) ∧
    sampleChallengeExt5With H t₄ = some (t₅,β) ∧
    readOodSamplesWith H c₂ t₅ p.zkExtParams.oodSamples = some (c₃,t₆,oods) ∧
    sampleChallengeExt5With H t₆ = some (t₇,ξ) ∧
    claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel ∧
    (runSumcheckRoundsWith H c₃ t₇ claim p.zkExtParams.foldingFactor).isSome = true

private theorem start_scalar (ρ γ β ξ mask : GoldilocksExt5) (targets : Array GoldilocksExt5)
    (em : ExtraMaskOpening) (oods : Array (GoldilocksExt5 × GoldilocksExt5))
    (sz : em.rDots.size = targets.size) :
    let gammas := powersExt5 γ targets.size
    let base := combine γ ρ mask targets
    let extra := (List.range em.rDots.size).foldl (fun acc i => acc.add (gammas[i]!.mul em.rDots[i]!))
      (ρ.mul em.maskEval)
    let comb := powersExt5 ξ (oods.size + 1)
    let claim := (List.range oods.size).foldl
      (fun acc i => acc.add (comb[1+i]!.mul oods[i]!.2)) (base.add (β.mul extra))
    claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel := by
  intro gammas base extra comb claim
  have hex : extra = combine γ ρ em.maskEval em.rDots := by
    unfold combine
    dsimp only [extra,gammas]
    rw [sz]
  dsimp only [claim,comb]
  rw [claim0_fold_refines, hex]
  change (base + β * combine γ ρ em.maskEval em.rDots).toModel + _ = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, combine_eq]
  rw [combine_eq]

private theorem bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem first_iteration {X : Type} {n : Nat} {init final : X}
    {f : Nat → X → Option (ForInStep X)} (hn : 0 < n)
    (run : forIn [0:n] init f = some final) : ∃ r, f 0 init = some r := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [range_zero_forIn_eq_list, List.range_eq_range', List.range'_succ, List.forIn_cons] at run
    obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp run
    exact ⟨r,hr⟩

theorem started {H : WhirHashOracle} {p : WhirParams} {point targets : Array GoldilocksExt5}
    {em : ExtraMaskOpening} {proof : ByteArray} {root : Digest64} {mask : GoldilocksExt5}
    (rounds : 0 < p.zkExtParams.numRounds)
    (run : verifyWhirZkWithWeightWith H p point targets (some em) proof = some (root,mask)) :
    Started H p point targets em proof root mask := by
  unfold verifyWhirZkWithWeightWith at run
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      point.size != p.logNumRows || targets.size != p.numCols) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at run; cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at run
  dsimp only at run
  obtain ⟨⟨mode,c₀⟩,hdr,run⟩ := Option.bind_eq_some_iff.mp run
  by_cases hm : (mode != .zk) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at run; cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at run
  dsimp only at run
  obtain ⟨⟨c₁,r⟩,read₁,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨c₂,m⟩,read₂,run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  by_cases he : (em.rDots.size != p.numCols || decide (em.msbWeights.size > 2 ^ p.logNumRows)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he)] at run; cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false he)] at run
  obtain ⟨coord,read,run⟩ := Option.bind_eq_some_iff.mp run
  injection read with ecoord
  subst coord
  obtain ⟨⟨t₃,ρ⟩,hr,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨t₄,γ⟩,hγ,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨t₅,β⟩,hβ,run⟩ := Option.bind_eq_some_iff.mp run
  rw [option_forIn_range_yield_eq_foldl,bind_some] at run
  rw [option_forIn_range_yield_eq_foldl,bind_some] at run
  dsimp only at run
  obtain ⟨⟨c₃,t₆,oods⟩,hood,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨t₇,ξ⟩,hξ,run⟩ := Option.bind_eq_some_iff.mp run
  rw [option_forIn_range_yield_eq_foldl,bind_some] at run
  dsimp only at run
  obtain ⟨⟨claim,c,t,rEnd,folds,glued,res⟩,body,run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  obtain ⟨⟨last,tEnd,claimEnd,tail⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
  by_cases done : (!last.finish) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true done)] at run; cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false done)] at run
  by_cases hs : ((folds ++ tail).size != (point.push em.msbCoord).size) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at run; cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  rw [option_forIn_range_yield_eq_foldl,bind_some] at run
  obtain ⟨term,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ev,_,run⟩ := Option.bind_eq_some_iff.mp run
  by_cases good : (claimEnd != term.mul ev) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true good)] at run; cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false good)] at run
  injection run with pair
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have modezk : mode = .zk := by simpa using hm
  subst mode
  have hdr₀ := (twoCursor_init_zk_iff _ _).mp hdr
  have hc₀ := hdr₀.2.2.2.2.2
  rw [hc₀] at read₁
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hg he
  have sz : em.rDots.size = targets.size := he.1.trans hg.2.symm
  obtain ⟨step,first⟩ := first_iteration rounds body
  obtain ⟨_,_,first⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨out,sc,_⟩ := Option.bind_eq_some_iff.mp first
  exact ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,_,oods,read₁,read₂,hr,hγ,hβ,hood,hξ,
    start_scalar ρ γ β ξ m targets em oods sz,Option.isSome_iff_exists.mpr ⟨out,sc⟩⟩

end Cryptix.CertiAkita.BlindedHop.Weighted
