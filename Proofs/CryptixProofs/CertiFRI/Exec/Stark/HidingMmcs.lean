import Cryptix.CertiFRI.P3.Pruned
import CryptixProofs.CertiFRI.Exec.Stark.ShapeZk

/-!
# Binding of the salted commitment scheme

`hidingMmcs inner` (`Cryptix/CertiFRI/Stark/VerifierZk.lean`) commits the matrices of `dims` with one salt
per leaf: it is `inner`, over rows of `T ⊕ S`, opened on `dims` followed by one virtual matrix of
width one per height group, each query's rows mapped by `Sum.inl` and followed by its salts. The
virtual salt matrices are no taller than the tallest matrix, so the tree has the height of the
tree of `dims`, and the real matrices keep their positions.

* `hidingMmcs_prunedMmcs_binding`: **binding of the salted pruned scheme.** Two openings that
  `hidingMmcs (prunedMmcs H)` accepts under one root, at queries that address the same row of a
  matrix of `dims`, open the same row of it, or `H` collides. This is
  `Merkle.verifyOpenings_binding` for the tree over `T ⊕ S` with the salt matrices appended, and
  the injectivity of `Sum.inl`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

section HidingBinding

variable {T S D : Type}

private theorem maxLogHeight_append (l l' : List Dimensions) :
    Merkle.maxLogHeight (l ++ l') = max (Merkle.maxLogHeight l) (Merkle.maxLogHeight l') := by
  induction l with
  | nil => simp [Merkle.maxLogHeight]
  | cons d l ih =>
    simp only [List.cons_append, Merkle.maxLogHeight, ih]
    omega

private theorem maxLogHeight_le_of_forall {l : List Dimensions} {N : ℕ}
    (h : ∀ d ∈ l, d.logHeight ≤ N) : Merkle.maxLogHeight l ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons d l ih =>
    simp only [Merkle.maxLogHeight]
    exact Nat.max_le.mpr ⟨h d List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem d he)⟩

/-- The salt matrices of a hiding tree are no taller than its tallest matrix: the tree with the
salt matrices appended, of any width `w`, has the height of the tree of `dims`. -/
theorem maxLogHeight_append_saltDims (w : ℕ) (dims : Array Dimensions) :
    Merkle.maxLogHeight (dims ++ ((saltGroups dims.toList).map fun h =>
      ({ width := w, logHeight := h } : Dimensions)).toArray).toList =
      Merkle.maxLogHeight dims.toList := by
  rw [Array.toList_append, List.toList_toArray, maxLogHeight_append]
  refine Nat.max_eq_left (maxLogHeight_le_of_forall fun d hd => ?_)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hd
  simp only [saltGroups, List.mem_filter, List.mem_reverse, List.mem_range] at hh
  exact Nat.lt_succ_iff.mp hh.1

private theorem getElem?_of_mapM_eq_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ext : List β}, l.mapM f = some ext → ∀ {q : ℕ} {a : α}, l[q]? = some a →
      ∃ b, f a = some b ∧ ext[q]? = some b
  | [], _, _, _, _, hq => by simp at hq
  | x :: l, ext, h, q, a, hq => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        simp only [hx, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq
          exact ⟨b, hx, rfl⟩
        | succ q =>
          simp only [List.getElem?_cons_succ] at hq ⊢
          exact getElem?_of_mapM_eq_some hl hq

/-- **What the salted scheme opens at a query.** An opening that `hidingMmcs (prunedMmcs H)`
accepts is an opening of the tree over `T ⊕ S` on `dims` followed by the salt matrices, under
restored paths, whose row at each query is the opened rows mapped by `Sum.inl`, followed by
salts. -/
theorem hidingMmcs_prunedMmcs_opens [DecidableEq D] {H : MerkleHasher (T ⊕ S) D} {root : D}
    {dims : Array Dimensions} {indices : Array ℕ} {openedRows : Array (Array (Array T))}
    {proof : (hidingMmcs (prunedMmcs H)).MultiProof}
    (h : (hidingMmcs (prunedMmcs H)).verifyMultiBatch root dims indices openedRows proof = true) :
    ∃ extended paths, Merkle.verifyOpenings H root
        (dims ++ ((saltGroups dims.toList).map fun h =>
          ({ width := 1, logHeight := h } : Dimensions)).toArray) indices extended paths = true ∧
      ∀ {query index : ℕ} {rows : Array (Array T)}, indices[query]? = some index →
        openedRows[query]? = some rows →
        ∃ salts : Array (Array (T ⊕ S)),
          extended[query]? = some ((rows.map (·.map Sum.inl)) ++ salts) := by
  obtain ⟨-, -, ext, hmap, hinner⟩ := hidingMmcs_accepts h
  obtain ⟨paths, -, hver⟩ := prunedMmcs_accepts hinner
  refine ⟨ext.toArray, paths, hver, fun {query index rows} hindex hrows => ?_⟩
  have hz : (indices.toList.zip openedRows.toList)[query]? = some (index, rows) :=
    (List.getElem?_zip_eq_some (z := (index, rows))).mpr
      ⟨by rw [Array.getElem?_toList]; exact hindex, by rw [Array.getElem?_toList]; exact hrows⟩
  obtain ⟨b, hb, hext⟩ := getElem?_of_mapM_eq_some hmap hz
  obtain ⟨salts, -, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨salts.toArray, by rw [List.getElem?_toArray]; exact hext⟩

/-- **Binding of the salted pruned scheme.** Two openings that `hidingMmcs (prunedMmcs H)`
accepts under one root and one list of matrices, at queries that address the same row of matrix
`m` of `dims`, open the same row of it, or the hash functions collide. -/
theorem hidingMmcs_prunedMmcs_binding [DecidableEq D] [DecidableEq T] [DecidableEq S]
    {H : MerkleHasher (T ⊕ S) D} {root : D} {dims : Array Dimensions}
    {indices indices' : Array ℕ} {openedRows openedRows' : Array (Array (Array T))}
    {proof proof' : (hidingMmcs (prunedMmcs H)).MultiProof}
    (h : (hidingMmcs (prunedMmcs H)).verifyMultiBatch root dims indices openedRows proof = true)
    (h' : (hidingMmcs (prunedMmcs H)).verifyMultiBatch root dims indices' openedRows' proof' =
      true)
    {query query' index index' : ℕ} {rows rows' : Array (Array T)}
    (hindex : indices[query]? = some index) (hrows : openedRows[query]? = some rows)
    (hindex' : indices'[query']? = some index') (hrows' : openedRows'[query']? = some rows')
    {m : ℕ} {d : Dimensions} (hd : dims[m]? = some d)
    (hrow : index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)
      = index' >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) :
    rows[m]? = rows'[m]? ∨ H.Collides := by
  obtain ⟨ext, paths, hver, hext⟩ := hidingMmcs_prunedMmcs_opens h
  obtain ⟨ext', paths', hver', hext'⟩ := hidingMmcs_prunedMmcs_opens h'
  obtain ⟨salts, hq⟩ := hext hindex hrows
  obtain ⟨salts', hq'⟩ := hext' hindex' hrows'
  have hm : m < dims.size := (Array.getElem?_eq_some_iff.mp hd).1
  have hd' : (dims ++ ((saltGroups dims.toList).map fun h =>
      ({ width := 1, logHeight := h } : Dimensions)).toArray)[m]? = some d := by
    rw [Array.getElem?_append_left hm]; exact hd
  rw [← maxLogHeight_append_saltDims 1] at hrow
  rcases Merkle.verifyOpenings_binding hver hver' hindex hq hindex' hq' hd' hrow with heq | hcol
  · left
    obtain ⟨-, hsz, -⟩ := hidingMmcs_accepts h
    obtain ⟨-, hsz', -⟩ := hidingMmcs_accepts h'
    have hm1 : m < rows.size := by rw [hsz rows (Array.mem_of_getElem? hrows)]; exact hm
    have hm2 : m < rows'.size := by rw [hsz' rows' (Array.mem_of_getElem? hrows')]; exact hm
    rw [Array.getElem?_append_left (by rw [Array.size_map]; exact hm1),
      Array.getElem?_append_left (by rw [Array.size_map]; exact hm2),
      Array.getElem?_map, Array.getElem?_map, Array.getElem?_eq_getElem hm1,
      Array.getElem?_eq_getElem hm2] at heq
    rw [Array.getElem?_eq_getElem hm1, Array.getElem?_eq_getElem hm2]
    simp only [Option.map_some, Option.some.injEq] at heq ⊢
    apply Array.toList_inj.mp
    have h2 := congrArg Array.toList heq
    simp only [Array.toList_map] at h2
    exact (List.map_injective_iff.mpr Sum.inl_injective) h2
  · exact .inr hcol

end HidingBinding

end Cryptix.CertiFRI.Exec.Stark
