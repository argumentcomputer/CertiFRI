import CryptixProofs.CertiAkita.WeightedQueryAlignStream
import CryptixProofs.CertiAkita.WeightedPeelShift
import CryptixProofs.CertiAkita.WeightedAlgebraStart

/-!
# Weighted M22 query positions and shifted scalar

The actual round uses 123 consecutive masked query words, followed by
the shift scan. Both observations come from the work answer. Translate
the two OOD values and 123 checked leaves to the claim at the next root.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

variable {D : Table} {c : TwoCursor} {t : V7Challenger} {v : EF}
  {root : Digest64} {γ ρ : EF}

structure Alignment (rd : Round D c t v root γ ρ) (keys : Keys rd) : Prop where
  len : rd.nextOod.size = 2
  scan : ∃ n, xofScanTwoExt5 (wordsOf keys.yRoot) 0 =
    some (n,(rd.nextOod[0]!).1,(rd.nextOod[1]!).1)
  unique : ¬ Peel.oodBad (Peel.nextList D rd.nextRoot) (rd.nextOod[0]!).1.toModel
  pow : checkPowDigest 28 (keys.yPow 0) = true
  size : rd.queries.size = 123
  query : ∀ i : Fin 123, rd.queries[i.val]! = (indices keys.yPow i).val
  shift : ∀ n α, xofScanExt5 (wordsOf keys.yPow) 123 = some (n,α) → α = rd.shiftRand

attribute [local irreducible] Peel.nextList

theorem align (nc : ¬ DbHasCollision whirObs D)
    (rd : Round D c t v root γ ρ) (keys : Keys rd)
    (hm : ChMeta rd.t1 5 rd.t1.state .empty)
    (clean : ¬Peel.oodAnswer (Peel.nextList D rd.nextRoot) keys.yRoot) :
    Alignment rd keys := by
  obtain ⟨len,correct,metaOod⟩ := root_stream nc rd keys hm
  obtain ⟨_,_,n,_,_,_,scan,_,_⟩ := xofHit2_not_elim clean
  obtain ⟨rfl,rfl⟩ := correct _ _ _ scan
  obtain ⟨pow,size,query,shift⟩ := query_stream nc rd keys metaOod
  exact ⟨len,⟨n,scan⟩,Peel.ood_clean _ scan clean,pow,size,query,shift⟩

variable (rd : Round D c t v root γ ρ) (keys : Keys rd) (h : Alignment rd keys)

include h

theorem claim_out :
    rd.claimOut.toModel = rd.claim1.toModel +
      rd.shiftRand.toModel * (rd.nextOod[0]!).2.toModel +
      rd.shiftRand.toModel^2 * (rd.nextOod[1]!).2.toModel +
      ∑ j : Fin 123, rd.shiftRand.toModel^(3+j.val) * (rd.foldedQueries[j.val]!).2.toModel := by
  have size := rd.hfqSz.trans h.size
  rw [rd.hclOut,ood_sum rd.shiftRand rd.nextOod h.len,←add_assoc]
  rw [add_right_inj]
  rw [← Equiv.sum_comp (finCongr size.symm)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h.len,finCongr_apply,Fin.val_cast,getElem!_pos rd.foldedQueries i.val (by omega)]

theorem folded_points (nc : ¬DbHasCollision whirObs D) (u : Updates)
    (same : rd.roundAlphas = u.alphas) (point targets : Array EF) (em : ExtraMaskOpening)
    (mask : EF) (j : Fin 123) :
    let q := Peel.pts (indices keys.yPow) j
    let f := Peel.folded (fromDb D root point targets em mask) ρ.toModel γ.toModel u
    (rd.foldedQueries[j.val]!).1.toModel = q ∧ (rd.foldedQueries[j.val]!).2.toModel = f q := by
  have n := h.size
  have hj : j.val < rd.queries.size := by omega
  have eq : (⟨rd.queries[j.val],keys.hOpenExt.2.1 _ hj⟩ : Index) = indices keys.yPow j := by
    apply Fin.ext
    exact (getElem!_pos rd.queries j.val hj).symm.trans (h.query j)
  have size := rd.hfqSz.trans n
  have facts := folded_leaf nc rd keys u same point targets em mask ⟨j.val,hj⟩
  dsimp only at facts ⊢
  rw [getElem!_pos _ _ (by omega)]
  rw [eq] at facts
  exact facts

theorem shifted (nc : ¬DbHasCollision whirObs D) (u : Updates)
    (same : rd.roundAlphas = u.alphas) (point targets : Array EF) (em : ExtraMaskOpening)
    (mask : EF) :
    rd.claimOut.toModel =
      Peel.shiftedClaim (Peel.folded (fromDb D root point targets em mask) ρ.toModel γ.toModel u)
        rd.claim1.toModel (rd.nextOod[0]!).2.toModel (rd.nextOod[1]!).2.toModel
        (indices keys.yPow) rd.shiftRand.toModel := by
  rw [claim_out rd keys h,Peel.shiftedClaim]
  rw [add_right_inj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(folded_points rd keys h nc u same point targets em mask j).2]

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
