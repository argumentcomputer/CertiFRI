import CryptixProofs.CertiAkita.WeightedQueryAlign
import CryptixProofs.CertiAkita.WeightedExecutionRecorded
import CryptixProofs.CertiAkita.WeightedExecutionWeight

/-!
# Evaluating the shifted weight at an executed suffix

Each non-final round appends two out-of-domain terms and one term
per query. All refer to the suffix beginning immediately after that
round's folds. These identities use the actual scalar powers, points
and offsets stored by the executable.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

def suffix (full : Array EF) (off m : ℕ) : Fin m → Fp5Model :=
  fun i => full[off+i.val]!.toModel


def gluedSum (full : Array EF) (gs : Array GluedClaim) :=
  ∑ i : Fin gs.size, Execution.gluedValue full gs[i.val]

theorem glued_append (full : Array EF) (gs hs : Array GluedClaim) :
    gluedSum full (gs ++ hs) = gluedSum full gs + gluedSum full hs := by
  unfold gluedSum
  rw [← Equiv.sum_comp (finCongr Array.size_append.symm),Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [finCongr_apply,Fin.val_cast,Fin.val_castAdd,Array.getElem_append_left i.isLt]
  · simp only [finCongr_apply,Fin.val_cast,Fin.val_natAdd,
      Array.getElem_append_right (Nat.le_add_right gs.size j.val),Nat.add_sub_cancel_left]

theorem glued_result {full : Array EF} {gs : Array GluedClaim} {base term : EF}
    (run : evalGluedWeight full gs base = some term) :
    term.toModel = base.toModel + gluedSum full gs :=
  (evalGluedWeight_refines run).2

def kernel {m : ℕ} (pt : Fin m → Fp5Model) (z : Fp5Model) :=
  ∏ i, (1 - pt i + pt i * z ^ (2^i.val))

private theorem kernel_eq {off m : ℕ} {full : Array EF} (size : off + m = full.size)
    (z : EF) :
    (univariateWeightEval z (full.extract off full.size)).toModel =
      kernel (suffix full off m) z.toModel := by
  rw [univariateWeightEval_refines,kernel]
  have n : (full.extract off full.size).size = m := by rw [Array.size_extract]; omega
  rw [← Equiv.prod_comp (finCongr n.symm)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [finCongr_apply,Fin.val_cast,suffix,Array.getElem_extract,
    getElem!_pos full (off+i.val) (by omega)]

theorem suffix_cons {m : ℕ} (full : Array EF) (o : ℕ) :
    Fin.cons full[o]!.toModel
      (Fin.cons full[o+1]!.toModel (Fin.cons full[o+2]!.toModel (suffix full (o+3) m))) =
      suffix full o (m+3) := by
  funext i
  refine Fin.cases (by simp [suffix]) (fun j => ?_) i
  refine Fin.cases (by simp [suffix]) (fun k => ?_) j
  refine Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, suffix, Fin.val_succ, Fin.val_zero]) (fun l => ?_) k
  simp only [Fin.cons_succ,suffix,Fin.val_succ]
  rw [show o + 3 + l.val = o + (l.val+1+1+1) by omega]

theorem suffix_fold {m : ℕ} (full : Array EF) (o : ℕ)
    (w : (Fin (m+3) → Bool) → Fp5Model) :
    mleEval (foldFirst full[o+2]!.toModel (foldFirst full[o+1]!.toModel
      (foldFirst full[o]!.toModel w))) (suffix full (o+3) m) =
      mleEval w (suffix full o (m+3)) := by
  rw [mleEval_foldFirst,mleEval_foldFirst,mleEval_foldFirst,suffix_cons]

variable {H : WhirHashOracle} {p : WhirParams} {r : ℕ}
  {c : TwoCursor} {t : V7Challenger} {v : EF} {root : Digest64}
  {γ : EF} {mask : Option EF} {n off m : ℕ}
  (rd : WhirInterRoundData H p r c t v root γ mask n off)
  (full : Array EF) (size : off + m = full.size)
  (ho : rd.nextOod.size = 2) (hq : rd.foldedQueries.size = n)

include size ho in
private theorem ood_term (j : Fin 2) :
    Execution.gluedValue full (rd.gluedAdded[j.val]'(by rw [rd.hglSz,ho]; omega)) =
      rd.shiftRand.toModel^(1+j.val) * kernel (suffix full off m) (rd.nextOod[j.val]!).1.toModel := by
  have powers := powersExt5_refines rd.shiftRand (rd.nextOod.size+rd.foldedQueries.size+1)
  have bound : 1+j.val < (powersExt5 rd.shiftRand (rd.nextOod.size+rd.foldedQueries.size+1)).size :=
    by rw [powers.1];omega
  rw [rd.hglOod j.val (by omega)]
  simp only [Execution.gluedValue,kernel_eq size,
    getElem!_pos (powersExt5 rd.shiftRand _) (1+j.val) bound,powers.2,
    getElem!_pos rd.nextOod j.val (by omega)]

include size ho hq in
private theorem query_term (j : Fin n) :
    Execution.gluedValue full (rd.gluedAdded[2+j.val]'(by rw [rd.hglSz,ho,hq]; omega)) =
      rd.shiftRand.toModel^(3+j.val) *
        kernel (suffix full off m) (rd.foldedQueries[j.val]!).1.toModel := by
  have powers := powersExt5_refines rd.shiftRand (rd.nextOod.size+rd.foldedQueries.size+1)
  have bound : 1+rd.nextOod.size+j.val <
      (powersExt5 rd.shiftRand (rd.nextOod.size+rd.foldedQueries.size+1)).size :=
    by rw [powers.1];omega
  have ix : rd.gluedAdded[2+j.val]'(by rw [rd.hglSz,ho,hq]; omega) =
      rd.gluedAdded[rd.nextOod.size+j.val]'(by rw [rd.hglSz,hq]; omega) := by congr 1;omega
  rw [ix,rd.hglQ j.val (by omega)]
  simp only [Execution.gluedValue,kernel_eq size,
    getElem!_pos (powersExt5 rd.shiftRand _) (1+rd.nextOod.size+j.val) bound,powers.2,
    getElem!_pos rd.foldedQueries j.val (by omega)]
  rw [ho]

include size ho hq in
theorem shift_eval (w : (Fin m → Bool) → Fp5Model) (qPts : Fin n → Fp5Model)
    (alignment : ∀ i, qPts i = (rd.foldedQueries[i.val]!).1.toModel) :
    mleEval (whirWeightShift w rd.shiftRand.toModel
      (rd.nextOod[0]!).1.toModel (rd.nextOod[1]!).1.toModel qPts) (suffix full off m) =
      mleEval w (suffix full off m) + gluedSum full rd.gluedAdded := by
  have gl : rd.gluedAdded.size = 2+n := by rw [rd.hglSz,ho,hq]
  have h₀ := ood_term rd full size ho hq 0
  have h₁ := ood_term rd full size ho hq 1
  simp only [Fin.val_zero,Fin.val_one,add_zero,pow_one] at h₀ h₁
  rw [mleEval_whirWeightShift,gluedSum,← Equiv.sum_comp (finCongr gl.symm),
    Fin.sum_univ_add,Fin.sum_univ_two]
  simp only [finCongr_apply, Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Fin.val_one]
  rw [h₀,h₁,←add_assoc,←add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rfl
  · rw [query_term rd full size ho hq i,alignment i]
    rfl

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
