import CryptixProofs.CertiAkita.WeightedExecutionComplete

/-!
# The executed terminal uses the original weighted functional

Evaluate the 23-variable initial weight at the fifteen intermediate
fold coordinates followed by the eight terminal coordinates. The
equality contribution uses the actual MSB coordinate. The sparse
upper-half contribution uses β, separately from the two OOD terms.
Finally add exactly the glued claims from the executed round chain.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Execution

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Multilinear

private theorem equality {x y : Array EF} {v : EF}
    (exec : eqEval x y = some v) {m : ℕ} (hx : x.size = m) :
    v.toModel = eqPoly (Qrom.arrayToFinExt5 m x) (Qrom.arrayToFinExt5 m y) := by
  subst m
  obtain ⟨sz,eq⟩ := eqEval_refines exec
  rw [eq]
  unfold eqPoly
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Qrom.arrayToFinExt5, getElem!_pos x j.val j.isLt,
    getElem!_pos y j.val (by omega)]

private theorem univariate (z : EF) (point : Array EF) {m : ℕ} (sz : point.size = m) :
    (univariateWeightEval z point).toModel =
      ∏ j : Fin m, (1 - Qrom.arrayToFinExt5 m point j +
        Qrom.arrayToFinExt5 m point j * z.toModel ^ 2 ^ j.val) := by
  subst m
  rw [univariateWeightEval_refines]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Qrom.arrayToFinExt5,getElem!_pos point j.val j.isLt]

private theorem ood_weight (ξ : EF) (oods : Array (EF × EF)) (len : oods.size = 2)
    (z : Array EF) :
    (∑ i : Fin oods.size,
      ξ.toModel ^ (1 + i.val) * (univariateWeightEval oods[i.val].1 z).toModel) =
      ξ.toModel * (univariateWeightEval (oods[0]!).1 z).toModel +
      ξ.toModel ^ 2 * (univariateWeightEval (oods[1]!).1 z).toModel := by
  rw [← Equiv.sum_comp (finCongr len.symm),Fin.sum_univ_two]
  simp only [finCongr_apply,Fin.val_cast,Fin.val_zero,Fin.val_one,add_zero,pow_one,
    getElem!_pos oods 0 (by omega),getElem!_pos oods 1 (by omega)]

private theorem residual {coeffs tail : Array EF} {v : EF}
    (exec : Cryptix.CertiWHIR.mleEval coeffs tail = some v) {m : ℕ} (sz : tail.size = m) :
    v.toModel = Multilinear.mleEval (polyTable m (polyOfArrayExt5 coeffs))
      (Qrom.arrayToFinExt5 m tail) := by
  subst m
  obtain ⟨_,he⟩ := mleEval_refines exec
  rw [he]
  refine congrArg (Multilinear.mleEval _) ?_
  funext i
  rw [Qrom.arrayToFinExt5,getElem!_pos tail i.val i.isLt]

def weight (point : Array EF) (em : ExtraMaskOpening) (β ξ : EF) (oods : Array (EF × EF)) :=
  initialWeight (m := 22) (Qrom.arrayToFinExt5 23 (point.push em.msbCoord)) em.msbWeights
    β.toModel ξ.toModel (oods[0]!).1.toModel (oods[1]!).1.toModel

def gluedValue (z : Array EF) (g : GluedClaim) :=
  g.scalar.toModel * (univariateWeightEval g.point (z.extract g.foldStart z.size)).toModel

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : M22 D point targets em c t claim root ρ γ β ξ oods)

def fullPoint : Array EF := (f.foldsMid ++ f.rdFin.roundAlphas) ++ f.td.tail

theorem sizes (size : point.size = 22) :
    (fullPoint f).size = 23 ∧ f.td.tail.size = 8 ∧
    (f.foldsMid ++ f.rdFin.roundAlphas).size = 15 ∧ f.rdFin.residual.size = 256 := by
  have fsz : (fullPoint f).size = 23 := f.td.hfullSz.trans (by rw [Array.size_push,size])
  have tsz : f.td.tail.size = 8 := (runSumcheckRoundsWith_extract f.td.hsc).choose
  refine ⟨fsz,tsz,?_,f.rdFin.hresSz⟩
  rw [fullPoint,Array.size_append,tsz] at fsz
  omega

theorem base_value (size : point.size = 22) (len : oods.size = 2) :
    f.td.baseW.toModel =
      Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) := by
  have full : (fullPoint f).size = 22 + 1 := (sizes f size).1
  have ext : (point.push em.msbCoord).size = 23 := by rw [Array.size_push,size]
  rw [weight,initial_endpoint _ _ _ (by decide) full _ f.td.hsparse]
  rw [f.td.hbaseW,equality f.td.heq ext,ood_weight ξ oods len]
  unfold fullPoint at full ⊢
  rw [univariate _ _ full, univariate _ _ full, ←add_assoc]

theorem terminal_weight (size : point.size = 22) (len : oods.size = 2) :
    (∀ i : Fin f.gluedMid.size, f.gluedMid[i.val].foldStart ≤ 23) ∧
    f.td.termW.toModel =
      Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) +
      ∑ i : Fin f.gluedMid.size, gluedValue (fullPoint f) f.gluedMid[i.val] := by
  obtain ⟨bounds,eq⟩ := evalGluedWeight_refines f.td.htermW
  refine ⟨fun i => (bounds i).trans (sizes f size).1.le,?_⟩
  rw [eq,base_value f size len]
  rfl

theorem terminal_identity (size : point.size = 22) (len : oods.size = 2) :
    f.td.claimFin.toModel =
      (Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) +
      ∑ i : Fin f.gluedMid.size, gluedValue (fullPoint f) f.gluedMid[i.val]) *
      Multilinear.mleEval (polyTable 8 (polyOfArrayExt5 f.rdFin.residual))
        (Qrom.arrayToFinExt5 8 f.td.tail) := by
  rw [f.td.hcheck]
  change (f.td.termW * f.td.resEval).toModel = _
  rw [GoldilocksExt5.toModel_mul,(terminal_weight f size len).2,
    residual f.td.hresEval (sizes f size).2.1]

end Cryptix.CertiAkita.BlindedHop.Weighted.Execution
