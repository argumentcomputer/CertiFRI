import CryptixProofs.CertiAkita.WeightedQueryGlue

/-!
# The first 125 glued claims in the M22 weighted verification

The suffix is extracted from the actual 23-coordinate terminal input.
At offset three its initial weight has both the MSB evaluation and
the sparse term. The first shift adds the two next-root points and the
123 points selected by the recorded work answer.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

theorem chain_suffix {H : WhirHashOracle} {p : WhirParams}
    {γ : EF} {ρ : Option EF} {q : ℕ → ℕ} {r n : ℕ}
    {c c' : TwoCursor} {t t' : V7Challenger} {v v' : EF} {root root' : Digest64}
    {xs ys : Array EF} {gs hs : Array GluedClaim}
    (run : WhirInterChain H p γ ρ q r n c t v root xs gs c' t' v' root' ys hs) :
    ∃ rest later, ys = xs ++ rest ∧ hs = gs ++ later := by
  induction run with
  | nil => exact ⟨#[],#[],by simp,by simp⟩
  | cons step _ ih =>
    obtain ⟨rest,later,hx,hg⟩ := ih
    exact ⟨step.roundAlphas ++ rest, step.gluedAdded ++ later,
      by rw [hx,Array.append_assoc],by rw [hg,Array.append_assoc]⟩

private theorem at_front {full a : Array EF} {u : Updates}
    (eq : full = u.alphas ++ a) (j : Fin 3) : full[j.val]! = u.alpha j := by
  have len : j.val < u.alphas.size := by rw [u.len];exact j.isLt
  rw [eq,getElem!_pos (u.alphas ++ a) j.val (by rw [Array.size_append];omega),
    Array.getElem_append_left len]
  rfl

private theorem suffix_zero (full : Array EF) (n : ℕ) :
    suffix full 0 n = Qrom.arrayToFinExt5 n full := by
  funext i; simp only [suffix,Qrom.arrayToFinExt5, Nat.zero_add]

attribute [local irreducible] Multilinear.mleEval

theorem fold_weight (full : Array EF) (u : Updates) (w : (Fin 23 → Bool) → Fp5Model)
    (starts : ∃ a, full = u.alphas ++ a) :
    Multilinear.mleEval (u.afterThree w).weight (suffix full 3 20) =
      Multilinear.mleEval w (Qrom.arrayToFinExt5 23 full) := by
  obtain ⟨a,eq⟩ := starts
  have a₀ : full[0]! = u.alpha 0 := at_front eq 0
  have a₁ : full[1]! = u.alpha 1 := at_front eq 1
  have a₂ : full[2]! = u.alpha 2 := at_front eq 2
  have e := suffix_fold (m := 20) full 0 w
  simp only [Nat.zero_add,a₀,a₁,a₂,suffix_zero] at e
  exact e

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : Execution.M22 D point targets em c t claim root ρ γ β ξ oods)
  (rd : Round D c t claim root γ ρ)

abbrev Later :=
  WhirInterChain (whirOracleOfDbFor 5 D) (context point targets).pAct γ (some ρ)
    (fun k => ((context point targets).rcAt k).numQueries) 1 3
    rd.c5 rd.t6 rd.claimOut rd.nextRoot (#[] ++ rd.roundAlphas) (#[] ++ rd.gluedAdded)
    f.curMid f.chMid f.claimMid f.rootMid f.foldsMid f.gluedMid

/-- Input to round one as a weight table on the remaining 20 variables. -/
def entryWeight (keys : Keys rd) (u : Updates) :=
  let w := Execution.weight point em β ξ oods
  Peel.shiftedWeight (u.afterThree w).weight (rd.nextOod[0]!).1.toModel
    (rd.nextOod[1]!).1.toModel (indices keys.yPow) rd.shiftRand.toModel

variable (keys : Keys rd) (h : Alignment rd keys) (nc : ¬DbHasCollision whirObs D)
  (u : Updates) (same : rd.roundAlphas = u.alphas)
  (rest : Later f rd) (size : point.size = 22) (len : oods.size = 2)

include h nc same rest size len

theorem first_weight :
    rd.gluedAdded.size = 125 ∧
    Multilinear.mleEval (entryWeight (point := point) (em := em) (β := β) (ξ := ξ)
      (oods := oods) rd keys u) (suffix (Execution.fullPoint f) 3 20) =
      f.td.baseW.toModel + gluedSum (Execution.fullPoint f) rd.gluedAdded := by
  obtain ⟨xs,_,start,_⟩ := chain_suffix rest
  rw [Array.empty_append,same] at start
  have pref : ∃ a, Execution.fullPoint f = u.alphas ++ a :=
    ⟨(xs ++ f.rdFin.roundAlphas) ++ f.td.tail,by simp only [Execution.fullPoint,start,Array.append_assoc]⟩
  have full : 3 + 20 = (Execution.fullPoint f).size := (Execution.sizes f size).1.symm
  have points : ∀ j, Peel.pts (indices keys.yPow) j = (rd.foldedQueries[j.val]!).1.toModel :=
    fun j => (folded_points rd keys h nc u same point targets em GoldilocksExt5.zero j).1.symm
  refine ⟨by rw [rd.hglSz,h.len,rd.hfqSz,h.size],?_⟩
  unfold entryWeight
  dsimp only
  rw [Peel.shiftedWeight, shift_eval rd _ full h.len (rd.hfqSz.trans h.size) _ _ points,
    fold_weight _ u _ pref, Execution.base_value f size len]

/-- Split the actual terminal weight at the first shift. Later rounds
only need to account for the remaining recorded entries. -/
theorem terminal_remainder :
    ∃ later, f.gluedMid = rd.gluedAdded ++ later ∧
      f.td.termW.toModel =
        Multilinear.mleEval (entryWeight (point := point) (em := em) (β := β) (ξ := ξ)
          (oods := oods) rd keys u) (suffix (Execution.fullPoint f) 3 20) +
        gluedSum (Execution.fullPoint f) later := by
  obtain ⟨_,gs,_,g⟩ := chain_suffix rest
  rw [Array.empty_append] at g
  refine ⟨gs,g,?_⟩
  have term : f.td.termW.toModel = f.td.baseW.toModel +
      gluedSum (Execution.fullPoint f) f.gluedMid := glued_result f.td.htermW
  rw [term,congrArg (gluedSum (Execution.fullPoint f)) g,glued_append,←add_assoc,
    (first_weight f rd keys h nc u same rest size len).2]

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
