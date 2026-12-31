import CryptixProofs.CertiAkita.WeightedPeel

/-!
# Round-zero leaves for the weighted M22 opening

The weighted target modifies the initial sum-check weight. The
authenticated leaf itself still contains 20 data columns and the
five base components of the masking polynomial. Relate every
observed folded query to the database word on that same Merkle path.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear

abbrev active := cert.params.zkExtParams

abbrev Round (D : Table) (c : TwoCursor) (t : V7Challenger)
    (v : EF) (root : Digest64) (γ ρ : EF) :=
  WhirInterRoundData (whirOracleOfDbFor 5 D) active 0 c t v root γ (some ρ) 123 3

variable {D : Table} {c : TwoCursor} {t : V7Challenger} {v : EF}
  {root : Digest64} {γ ρ : EF}

abbrev Keys (rd : Round D c t v root γ ρ) :=
  InterRoundKeysInDbGen 5 D active 0 2 c t v root γ (some ρ) 123 3 rd

private theorem combined_leaf {payload salt : ByteArray} {cols : Array (Array Goldilocks)}
    {ys : Array EF} (i : Peel.Leaf)
    (leaf : dbExtractMerkleLeaf D cert.params.mode.leafDomain root 24 i.val = some (payload ++ salt))
    (sz : payload.size = 25 * 8 * 8) (saltLen : salt.size = 64)
    (decode : decodeBaseColsLeaf payload 25 8 = some cols)
    (combine : combineBaseColsLeaf (cols.extract 0 20) γ 8 = some ys)
    (point targets : Array EF) (em : ExtraMaskOpening) (mask : EF) (u : Fin 8) :
    (whirRound0CombinedVals active cols ys (some ρ))[u.val]!.toModel =
      (fromDb D root point targets em mask).word ρ.toModel γ.toModel
        (cosetDom0Pt 27 24 i u) := by
  have n := decodeBaseColsLeaf_size decode
  have len : (cols.extract 0 20).size = 20 := by rw [Array.size_extract,n]; decide
  rw [whirRound0CombinedVals_zk_refines (show active.foldingFactor = 3 from rfl),
    (combineBaseColsLeaf_refines len combine).2 u]
  unfold Instance.word
  dsimp only [fromDb]
  refine congrArg₂ (· + ·) ?_ (congrArg (ρ.toModel * ·) ?_)
  · refine Finset.sum_congr rfl fun j _ => congrArg (γ.toModel ^ j.val * ·) ?_
    have sub : (cols.extract 0 20)[j.val]! = cols[j.val]! := by
      rw [getElem!_pos _ j.val (by omega),Array.getElem_extract]
      simp only [Nat.zero_add,getElem!_pos cols j.val (by omega)]
    rw [sub]
    exact (dbExtractBaseCol_at_leaf (logDom := 27) rfl (by decide) i u
      leaf sz saltLen decode j.val).symm
  · exact (dbExtractZkMaskCol_at_leaf (p := cert.params) rfl (by decide +kernel)
      i u leaf sz saltLen decode).symm

private theorem coordinates {xs : Array EF} (u : Updates) (he : xs = u.alphas) :
    xs = #[u.alpha 0,u.alpha 1,u.alpha 2] := by
  subst xs
  apply Array.ext
  · simp [u.len]
  intro i hi hj
  have lt : i < 3 := by simpa using hj
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl


/-- Authentication at a query index pins both coordinates. This does
not assert agreement at any unqueried index. -/
theorem folded_leaf (nc : ¬DbHasCollision whirObs D)
    (rd : Round D c t v root γ ρ) (keys : Keys rd) (u : Updates)
    (same : rd.roundAlphas = u.alphas)
    (point targets : Array EF) (em : ExtraMaskOpening) (mask : EF)
    (j : Fin rd.queries.size) :
    let i : Peel.Leaf := ⟨rd.queries[j.val],keys.hOpenExt.2.1 _ j.isLt⟩
    let z := cosetDom3Pt 27 24 i
    let f := Peel.folded (fromDb D root point targets em mask) ρ.toModel γ.toModel u
    (rd.foldedQueries[j.val]'(by have := rd.hfqSz;omega)).1.toModel = z ∧
    (rd.foldedQueries[j.val]'(by have := rd.hfqSz;omega)).2.toModel = f z := by
  intro i z f
  obtain ⟨vals,x,base,out,decode,atLeaf,fold,entry⟩ := rd.hfqProps _ j.isLt
  rw [ite_eq_left (by decide)] at decode
  obtain ⟨cols,ys,dec,combine,eq⟩ := decode
  obtain ⟨lf,salt,read,body,payloadSize,saltSize⟩ := keys.hOpenExt.2.2.1 _ j.isLt
  have len : rd.payloads[j.val]!.size = 25 * 8 * 8 := payloadSize
  have sl : salt.size = 64 := saltSize
  have fits : lf.size ≤ whirMaxHashBytes := by
    rw [body, ByteArray.size_append, len, sl]
    decide +kernel
  have iq := Array.getElem?_eq_getElem (xs := rd.queries) j.isLt
  obtain ⟨leaves,nodes⟩ := keys.hMkDb j.val _ lf fits iq read
  have db : dbExtractMerkleLeaf D cert.params.mode.leafDomain root 24 i.val =
      some (rd.payloads[j.val]! ++ salt) := by
    rw [← body]
    exact dbExtractMerkleLeaf_of_prunedOpening_for (R := 5) nc (by decide +kernel)
      keys.hOpenExt.2.2.2 iq read fits leaves nodes
  have xeq : x = cosetLeafBasePt 27 24 i.val := by
    rw [getElem!_pos rd.queries _ j.isLt] at atLeaf
    exact Option.some.inj (atLeaf.symm.trans
      (cosetLeafPoint_eq_some (logDom := 27) (logLeaves := 24) (by decide) (by decide) i.isLt))
  rw [xeq,eq,coordinates u same] at fold
  have h := foldCosetLeaf_eq_foldWord3 (logDom := 27) rfl (by decide) i _
    (combined_leaf (ρ := ρ) i db len sl dec combine point targets em mask) fold
  rw [entry]
  exact ⟨by rw [goldilocksExt5_toModel_embed];exact h.2,h.1⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
