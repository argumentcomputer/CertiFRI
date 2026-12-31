import CryptixProofs.CertiAkita.WeightedTransition

/-!
# Authenticated extension leaves

For every later round the opened row is an array of eight extension
values followed by its salt. The intermediate rounds use the two
coordinates of the result separately. The last round additionally
checks evaluation of the residual at that same point.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

open Cryptix.CertiWHIR.WhirMCA

variable {D : Table} {k m off : ℕ} {c : TwoCursor} {t : V7Challenger}
  {v γ ρ : EF} {root : Digest64}

private theorem triple {xs : Array EF} (len : xs.size = 3) :
    xs = #[xs[0]!, xs[1]!, xs[2]!] := by
  apply Array.ext
  · simp [len]
  intro i hi _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp [getElem!_pos xs (0 : ℕ) (by omega),getElem!_pos xs (1 : ℕ) (by omega),getElem!_pos xs (2 : ℕ) (by omega)]

theorem leaf {t' : V7Challenger} {v' : EF} {xs : Array EF} (p : Path D k t v t' v' xs)
    (e : RoundEntryState (m+3)) (hr : e.root = root) (nc : ¬DbHasCollision whirObs D)
    (hi : k < 5) (len : xs.size = 3)
    {qs : Array ℕ} {rows : Array (Array (Array ByteArray))} {siblings : Array Digest64}
    (verify : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor 5 D)
      Inter.ctx.pAct.mode.leafDomain)).verifyMultiBatch root
      #[{ width := 1, logHeight := Inter.leaves k }] qs rows ⟨siblings⟩ = true)
    (mk : merkleOpeningKeysInDbFor 5 D Inter.ctx.pAct.mode.leafDomain (Inter.leaves k)
      qs rows siblings)
    {i : ℕ} (q : Inter.Leaf k) (idx : qs[i]? = some q.val)
    {lf payload salt : ByteArray} (read : rows[i]? = some #[#[lf]])
    (body : lf = payload ++ salt) (size : payload.size = 8 * 40) (sl : salt.size = 64)
    {vals : Array EF} {x base : Goldilocks} {a : EF}
    (decode : decodeExt5Leaf payload 8 = some vals)
    (point : cosetLeafPoint (Inter.logSize k) (Inter.leaves k) q.val = some x)
    (fold : foldCosetLeaf vals x xs = some (a,base)) :
    (GoldilocksExt5.embed base).toModel = Inter.point k q ∧
    a.toModel = Inter.thirdWord k D (p.out e) (Inter.point k q) := by
  have fits : lf.size ≤ whirMaxHashBytes := by
    rw [body,ByteArray.size_append,size,sl]
    decide +kernel
  obtain ⟨leaves,nodes⟩ := mk i _ lf fits idx read
  have db : dbExtractMerkleLeaf D Inter.ctx.pAct.mode.leafDomain e.root (Inter.leaves k) q.val =
      some (payload ++ salt) := by
    rw [hr,←body]
    exact dbExtractMerkleLeaf_of_prunedOpening_for (R := 5) nc (by decide +kernel)
      verify idx read fits leaves nodes
  obtain ⟨shape,small,_⟩ := Inter.shape hi
  have agrees (u : Fin 8) : vals[u.val]!.toModel =
      Inter.word k D e.root (cosetDom0Pt (Inter.logSize k) (Inter.leaves k) q u) :=
    (dbExtractRoundWord_at_leaf (pAct := Inter.ctx.pAct) (r := k) shape small q u
      db size sl decode).symm
  have eq : x = cosetLeafBasePt (Inter.logSize k) (Inter.leaves k) q.val :=
    Option.some.inj (point.symm.trans (cosetLeafPoint_eq_some (by omega) small q.isLt))
  rw [eq,triple len] at fold
  have h := foldCosetLeaf_eq_foldWord3 shape small q _ agrees fold
  exact ⟨by rw [goldilocksExt5_toModel_embed]; exact h.2,h.1⟩

def Draws (qs : Array ℕ) (q : Inter.Queries k) :=
  qs.size = Inter.count k ∧ ∀ j, qs[j.val]! = (q j).val

theorem folded (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
    (e : RoundEntryState (m+3)) (hr : e.root = root) (nc : ¬DbHasCollision whirObs D)
    (lo : 1 ≤ k) (hi : k < 5) {q : Inter.Queries k} (draws : Draws rd.queries q)
    (j : Fin (Inter.count k)) :
    (rd.foldedQueries[j.val]!).1.toModel = Inter.point k (q j) ∧
    (rd.foldedQueries[j.val]!).2.toModel =
      Inter.thirdWord k D ((mid rd keys).out e) (Inter.point k (q j)) := by
  have h := j.isLt.trans_eq draws.1.symm
  obtain ⟨vals,x,base,a,decode,point,fold,entry⟩ := rd.hfqProps j.val h
  obtain ⟨lf,salt,read,body,size,sl⟩ := keys.hOpenExt.2.2.1 _ h
  have ne : (k == 0) = false := beq_false_of_ne (by omega)
  rw [ne,ite_eq_right Bool.false_ne_true] at decode size
  have idx := Array.getElem?_eq_getElem (xs := rd.queries) h
  rw [←getElem!_pos rd.queries _ h, draws.2 j] at idx
  rw [draws.2 j] at point
  rw [getElem!_pos rd.foldedQueries j.val (h.trans_eq rd.hfqSz.symm),entry]
  exact leaf (mid rd keys) e hr nc hi keys.hScLen keys.hOpenExt.2.2.2 keys.hMkDb
    (q j) idx read body size sl decode point fold

theorem agreement (rd : Last D c t v root) (keys : LastKeys rd)
    (e : RoundEntryState 11) (hr : e.root = root) (nc : ¬DbHasCollision whirObs D)
    {q : Inter.Queries 4} (draws : Draws rd.queries q) (j : Fin (Inter.count 4)) :
    Inter.thirdWord 4 D ((finalPath rd keys).out e) (Inter.point 4 (q j)) =
      (polyOfArrayExt5 rd.residual).eval (Inter.point 4 (q j)) := by
  have h := j.isLt.trans_eq draws.1.symm
  obtain ⟨vals,x,base,a,decode,point,fold,_,evalEq⟩ := rd.hfqProps j.val h
  obtain ⟨lf,salt,read,body,size,sl⟩ := keys.hOpenExt.2.2.1 _ h
  have idx := Array.getElem?_eq_getElem (xs := rd.queries) h
  rw [←getElem!_pos rd.queries _ h, draws.2 j] at idx
  rw [draws.2 j] at point
  obtain ⟨hp,hv⟩ := leaf (finalPath rd keys) e hr nc (by decide) keys.hScLen keys.hOpenExt.2.2.2
    keys.hMkDb (q j) idx read body size sl decode point fold
  rw [← hv,evalEq,evalUnivariateHorner_refines,hp]

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
