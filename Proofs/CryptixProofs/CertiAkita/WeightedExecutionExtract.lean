import CryptixProofs.CertiAkita.WeightedExecutionLoop
import CryptixProofs.CertiAkita.BlindedHopWeighted

/-!
# Extract the accepted weighted execution from the given byte string

The supplied prefix fixes the two cursor reads and the complete ordered
challenge sequence. The proof reorders the loop state to use the common
WHIR extraction lemmas. It preserves the extra sparse term through the
terminal sum-check and the cursor meeting check.
-/

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Execution

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines

local notation "E" => GoldilocksExt5

def Prefix (H : WhirHashOracle) (p : WhirParams) (point targets : Array E)
    (em : ExtraMaskOpening) (proof : ByteArray) (root : Digest64) (mask : E)
    (cur : TwoCursor) (ch : V7Challenger) (ρ γ β ξ : E) (oods : Array (E × E)) :=
  ∃ (c₁ c₂ : TwoCursor) (t₃ t₄ t₅ t₆ : V7Challenger),
    (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (c₁,root) ∧
    c₁.readFrontExt5 = some (c₂,mask) ∧
    sampleChallengeExt5With H (observe H p point targets em root mask) = some (t₃,ρ) ∧
    sampleChallengeExt5With H t₃ = some (t₄,γ) ∧ sampleChallengeExt5With H t₄ = some (t₅,β) ∧
    readOodSamplesWith H c₂ t₅ p.zkExtParams.oodSamples = some (cur,t₆,oods) ∧
    sampleChallengeExt5With H t₆ = some (ch,ξ)

def initialClaim (targets : Array E) (em : ExtraMaskOpening) (mask ρ γ β ξ : E)
    (oods : Array (E × E)) : E :=
  let g := powersExt5 γ targets.size
  let high := (List.range em.rDots.size).foldl (fun acc i => acc.add (g[i]!.mul em.rDots[i]!))
    (ρ.mul em.maskEval)
  let comb := powersExt5 ξ (oods.size+1)
  (List.range oods.size).foldl (fun acc i => acc.add (comb[1+i]!.mul oods[i]!.2))
    ((combine γ ρ mask targets).add (β.mul high))

theorem initial_eq (targets : Array E) (em : ExtraMaskOpening) (mask ρ γ β ξ : E)
    (oods : Array (E × E)) (size : em.rDots.size = targets.size) :
    (initialClaim targets em mask ρ γ β ξ oods).toModel =
      combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel := by
  unfold initialClaim
  rw [claim0_fold_refines,←size]
  change (combine γ ρ mask targets + β * combine γ ρ em.maskEval em.rDots).toModel + _ = _
  rw [GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_mul,combine_eq,combine_eq]

private theorem pass {α : Type} {bad : Bool} {next : Option α} {a : α}
    (h : (if bad then failure else next) = some a) : bad ≠ true ∧ next = some a := by
  split at h
  · cases h
  · exact ⟨by assumption,h⟩

private theorem continueWith {A B : Type} {o : Option A} {x : A} {f : A → Option B} {b : B}
    (e : o = some x) (h : (o >>= f) = some b) : f x = some b := by
  rw [e] at h
  exact h

private theorem pure_bind_eq {A B : Type} (x : A) (f : A → Option B) :
    (some x >>= f) = f x := rfl

theorem extract {H : WhirHashOracle} {p : WhirParams} {point targets : Array E}
    {em : ExtraMaskOpening} {proof : ByteArray} {root : Digest64} {mask : E}
    {c : TwoCursor} {t : V7Challenger} {ρ γ β ξ : E} {oods : Array (E × E)} {qAt : ℕ → ℕ}
    (hge : 2 ≤ p.zkExtParams.numRounds)
    (hq : ∀ r < p.zkExtParams.numRounds, p.zkExtParams.queries[r]? = some (qAt r))
    (run : verifyWhirZkWithWeightWith H p point targets (some em) proof = some (root,mask))
    (init : Prefix H p point targets em proof root mask c t ρ γ β ξ oods) :
    Nonempty (Full H p.zkExtParams c t point (initialClaim targets em mask ρ γ β ξ oods)
      root γ oods ξ ρ em β qAt) := by
  obtain ⟨c₁,c₂,t₃,t₄,t₅,t₆,r₁,r₂,hr,hg,hb,ho,hc⟩ := init
  unfold verifyWhirZkWithWeightWith at run
  obtain ⟨_,run⟩ := pass run
  obtain ⟨⟨mode,cur⟩,hdr,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hm,run⟩ := pass run
  have hv : mode = .zk := by simpa using hm
  subst mode
  have cur0 := ((twoCursor_init_zk_iff _ _).mp hdr).2.2.2.2.2
  subst cur
  have run := continueWith r₁ run
  have run := continueWith r₂ run
  dsimp only at run
  obtain ⟨_,run⟩ := pass run
  obtain ⟨coord,he,run⟩ := Option.bind_eq_some_iff.mp run
  injection he with eq
  subst coord
  have run := continueWith hr run
  have run := continueWith hg run
  have run := continueWith hb run
  rw [option_forIn_range_yield_eq_foldl,pure_bind_eq] at run
  rw [option_forIn_range_yield_eq_foldl,pure_bind_eq] at run
  have run := continueWith ho run
  have run := continueWith hc run
  rw [option_forIn_range_yield_eq_foldl,pure_bind_eq] at run
  obtain ⟨st,hfor,last⟩ := Option.bind_eq_some_iff.mp run
  rw [range_zero_forIn_eq_list,range_eq (by omega)] at hfor
  have loop := translate hfor
  obtain ⟨cm,tm,vm,rm,folds,glued,⟨chain⟩,rd,done⟩ := whirCore_forIn_peel
    (H := H) (p := p.zkExtParams) (batchGamma := γ) (zookRhoOpt := some ρ) (qAt := qAt)
    (by
      intro r cur ch v s a g z out ne lt hstep
      refine whirCore_interRound_step_extract (beq_false_of_ne ne) (hq r lt) ?_
      simp only [translated,toWeighted,map_bind,map_branch,map_return,reorder,toOrdinary] at hstep
      exact hstep)
    (by
      intro cur ch v s a g z out hstep
      refine whirCore_finalRound_step_extract (residual := z) (batchGamma := γ) (zookRhoOpt := some ρ)
        (beq_false_of_ne (by omega : p.zkExtParams.numRounds - 1 ≠ 0))
        (beq_iff_eq.mpr (by omega)) (hq _ (by omega)) ?_
      simp only [translated,toWeighted,map_bind,map_branch,map_return,reorder,toOrdinary] at hstep
      exact hstep)
    (p.zkExtParams.numRounds-1) 0 c t (initialClaim targets em mask ρ γ β ξ oods) root
    #[] #[] #[] (by omega) loop
  have eq : st = (rd.claimOut,rd.c5,rd.t5,rm,folds ++ rd.roundAlphas,glued,rd.residual) :=
    congrArg toWeighted done
  subst st
  obtain ⟨⟨cFin,tFin,claimFin,tail⟩,hsc,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨hfin,last⟩ := pass last
  obtain ⟨hfull,last⟩ := pass last
  obtain ⟨eqBase,eqW,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨sparse,sp,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨baseW,hbase,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨termW,ht,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨resEval,hr,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨hclaim,_⟩ := pass last
  refine ⟨⟨cm,tm,vm,rm,folds,glued,chain,rd,⟨cFin,tFin,claimFin,tail,eqBase,sparse,baseW,termW,
    resEval,hsc,?_,?_,eqW,sp,?_,ht,hr,?_⟩⟩⟩
  · simpa using hfin
  · exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfull)
  · rw [option_forIn_range_yield_eq_foldl,Option.some.injEq] at hbase
    rw [← hbase,baseW_fold_refines]
    have changeW : (eqBase.add (β.mul sparse)).toModel =
        eqBase.toModel + β.toModel * sparse.toModel :=
      (GoldilocksExt5.toModel_add _ _).trans (congrArg (eqBase.toModel + ·)
        (GoldilocksExt5.toModel_mul _ _))
    rw [changeW]
  · exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hclaim)

end Cryptix.CertiAkita.BlindedHop.Weighted.Execution
