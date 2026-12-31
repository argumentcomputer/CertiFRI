import CryptixProofs.CertiAkita.WeightedQueryGlueFirst

/-!
# Transport the weighted evaluation through all intermediate rounds

The input arity is the remaining output arity plus three variables
for each intermediate round. The recursion uses the actual challenge
triples and the decoded query points. The invariant at the current
offset is the base weight plus the sum of all glue entries so far.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

abbrev Weight (m : ℕ) := (Fin m → Bool) → Fp5Model

def threeFolds {m : ℕ} (xs : Array EF) (w : Weight (m+3)) : Weight m :=
  foldFirst xs[2]!.toModel (foldFirst xs[1]!.toModel (foldFirst xs[0]!.toModel w))

variable {H : WhirHashOracle} {p : WhirParams} {γ : EF} {ρ : Option EF} {q : ℕ → ℕ}
  {r n m : ℕ} {c c' : TwoCursor} {t t' : V7Challenger} {v v' : EF} {root root' : Digest64}
  {xs ys : Array EF} {gs hs : Array GluedClaim}

def shiftRound {k off : ℕ}
    (rd : WhirInterRoundData H p r c t v root γ ρ k off) (w : Weight (m+3)) : Weight m :=
  whirWeightShift (threeFolds rd.roundAlphas w) rd.shiftRand.toModel
    (rd.nextOod[0]!).1.toModel (rd.nextOod[1]!).1.toModel
    (fun i : Fin k => (rd.foldedQueries[i.val]!).1.toModel)

def carry {m : ℕ} : {r n : ℕ} → {c c' : TwoCursor} → {t t' : V7Challenger} →
    {v v' : EF} → {root root' : Digest64} → {xs ys : Array EF} → {gs hs : Array GluedClaim} →
    WhirInterChain H p γ ρ q r n c t v root xs gs c' t' v' root' ys hs →
    Weight (m+3*n) → Weight m
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, w => w
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .cons step rest, w =>
    carry rest (shiftRound step w)

private theorem coord_at (xs a rest : Array EF) (j : ℕ) (hj : j < a.size) :
    ((xs ++ a) ++ rest)[xs.size+j]! = a[j]! := by
  have left : xs.size + j < (xs ++ a).size := by rw [Array.size_append];omega
  rw [getElem!_pos ((xs ++ a) ++ rest) (xs.size+j) (by rw [Array.size_append];omega),
    Array.getElem_append_left left,Array.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left,getElem!_pos a j hj]

attribute [local irreducible] Multilinear.mleEval

theorem three_eval (xs a rest : Array EF) (size : a.size = 3) (w : Weight (m+3)) :
    let full := (xs ++ a) ++ rest
    Multilinear.mleEval (threeFolds a w) (suffix full (xs.size+3) m) =
      Multilinear.mleEval w (suffix full xs.size (m+3)) := by
  have h₀ := coord_at xs a rest 0 (by omega)
  have h₁ := coord_at xs a rest 1 (by omega)
  have h₂ := coord_at xs a rest 2 (by omega)
  rw [add_zero] at h₀
  have eq := suffix_fold (m := m) ((xs ++ a) ++ rest) xs.size w
  rw [h₀,h₁,h₂] at eq
  exact eq

theorem round_eval {k : ℕ} (hk : p.foldingFactor = 3) (ho : p.oodSamples = 2)
    (xs : Array EF) (rd : WhirInterRoundData H p r c t v root γ ρ k (xs.size+p.foldingFactor))
    (full : Array EF) (len : xs.size + (m+3) = full.size)
    (pref : ∃ rest, full = (xs ++ rd.roundAlphas) ++ rest)
    (w : Weight (m+3)) :
    Multilinear.mleEval (shiftRound rd w) (suffix full (xs ++ rd.roundAlphas).size m) =
      Multilinear.mleEval w (suffix full xs.size (m+3)) + gluedSum full rd.gluedAdded := by
  have size : rd.roundAlphas.size = 3 :=
    (runSumcheckRoundsWith_extract rd.hsc).choose.trans hk
  have hq := rd.hfqSz.trans (sampleQueryIndicesWith_extract rd.hqs).2.choose
  have hd := (readOodSamplesWith_extract rd.hoods).choose.trans ho
  have n : xs.size+p.foldingFactor+m = full.size := by omega
  have e : (xs ++ rd.roundAlphas).size = xs.size+p.foldingFactor := by rw [Array.size_append,size,hk]
  rw [shiftRound,e,shift_eval rd full n hd hq _ _ (fun _ => rfl)]
  apply congrArg (· + gluedSum full rd.gluedAdded)
  obtain ⟨rest,eq⟩ := pref
  rw [congrArg (fun i => suffix full (xs.size+i) m) hk,eq]
  exact three_eval xs _ rest size w

theorem propagate (hk : p.foldingFactor = 3) (ho : p.oodSamples = 2)
    (chain : WhirInterChain H p γ ρ q r n c t v root xs gs c' t' v' root' ys hs)
    (full : Array EF) (len : xs.size + (m+3*n) = full.size)
    (extendsPt : ∃ extra, full = ys ++ extra) (w : Weight (m+3*n)) :
    Multilinear.mleEval (carry (m := m) chain w) (suffix full ys.size m) =
      Multilinear.mleEval w (suffix full xs.size (m+3*n)) +
        (gluedSum full hs - gluedSum full gs) := by
  induction chain with
  | nil => simp [carry]
  | @cons r n c t v root xs gs c' t' v' root' ys hs step rest ih =>
    have size : step.roundAlphas.size = 3 :=
      (runSumcheckRoundsWith_extract step.hsc).choose.trans hk
    have pref : ∃ extra, full = (xs ++ step.roundAlphas) ++ extra := by
      obtain ⟨later,_,hf,_⟩ := chain_suffix rest
      obtain ⟨extra,endEq⟩ := extendsPt
      exact ⟨later ++ extra,by rw [endEq,hf,Array.append_assoc]⟩
    have width : (xs ++ step.roundAlphas).size + (m+3*n) = full.size := by
      rw [Array.size_append];omega
    have one := round_eval (m := m+3*n) hk ho xs step full (by omega) pref w
    rw [carry,ih width extendsPt,one,glued_append]
    have rearrange (a b c d : Fp5Model) : a+b+(c-(d+b)) = a+(c-d) := by ring
    exact rearrange _ _ _ _

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
