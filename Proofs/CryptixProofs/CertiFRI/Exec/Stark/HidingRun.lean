import CryptixProofs.CertiFRI.Exec.Stark.HidingSponge

/-!
# Salted openings as plain openings over `K`

An opening that the salted pruned scheme `hidingMmcs (prunedMmcs H₁)` accepts, for the ideal salted
hashers of `HidingSponge.lean`, is a plain opening over `K` of the tree of `dimsZk sw dims` whose rows
are the opened rows, read in `K`, followed by the salt rows `saltsK ι …`; its paths are restored
by `restorePaths` for the hasher `H` of the oracle at those dimensions (a salt
read as `sw` values).

## Main results

* `RowTransport`-based transport of the Merkle check (`climb_transport`,
  `verifyOpenings_transport`), with `restorePaths_transport` its counterpart for the restoration.
* `extRows_of_hidingMmcs`: the rows the salted scheme checks are the opened rows followed by the
  salt rows of `saltValsAt`.
* `hidingMmcs_prunedMmcs_map`: **an input opening the salted pruned scheme accepts for the hasher
  `⟨fun xs => H.hashRows (xs.flatMap (Sum.elim (fun a => #[g a]) (ι · |>.toArray))), H.compress⟩`**
  (`inputHasherZk` for `g = m.base.toModel`) restores, for `H` at `dimsZk sw dims`, paths under
  which the plain Merkle check of `extRowsMap g ι …` passes.
* `hidingMmcs_prunedMmcs_flatMap`: the same for the hasher of the folding rounds
  (`friHasherZk`, every value hashed as `w` coordinates), at `dimsZk sw (dims.map (scaleWidth w))`
  with the rows `extRowsFlat g ι …`; the input case is its instance at `w = 1`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

/-! ## Transport of the Merkle check -/

section Transport

variable {T U D : Type} {φ : Array T → Array U} {H₁ : MerkleHasher T D} {H₂ : MerkleHasher U D}

/-- The climb to the root under a transport of the rows. -/
theorem climb_transport {dims₁ dims₂ : List Dimensions} (ht : RowTransport φ H₁ H₂ dims₁ dims₂)
    (rows : List (Array T)) :
    ∀ (path : List D) (h index : ℕ) (digest : D),
      Merkle.climb H₁ dims₁ rows h index digest path =
        Merkle.climb H₂ dims₂ (rows.map φ) h index digest path
  | [], _, _, _ => rfl
  | sibling :: path, h, index, digest => by
    simp only [Merkle.climb, Merkle.inject, Merkle.parent, ht.hasHeight, ht.groupDigest,
      ht.compress]
    exact climb_transport ht rows path _ _ _

/-- **The Merkle check of one opening under a transport of the rows**, when the transported rows
have the widths of `dims₂`. -/
theorem verifyOpening_transport [DecidableEq D] {dims₁ dims₂ : Array Dimensions}
    (ht : RowTransport φ H₁ H₂ dims₁.toList dims₂.toList) (hsize : dims₂.size = dims₁.size)
    (hmax : Merkle.maxLogHeight dims₂.toList = Merkle.maxLogHeight dims₁.toList)
    {root : D} {index : ℕ} {rows : Array (Array T)} {path : List D}
    (h : Merkle.verifyOpening H₁ root dims₁ index rows path = true)
    (hw : Merkle.widthsMatch dims₂.toList (rows.toList.map φ) = true) :
    Merkle.verifyOpening H₂ root dims₂ index (rows.map φ) path = true := by
  simp only [Merkle.verifyOpening, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩ := h
  rw [hsize, hmax, Array.toList_map, ← ht.groupDigest, ← climb_transport ht]
  exact ⟨⟨⟨⟨h1, hw⟩, h3⟩, h4⟩, h5⟩

/-- **The Merkle check of several openings under a transport of the rows.** -/
theorem verifyOpenings_transport [DecidableEq D] {dims₁ dims₂ : Array Dimensions}
    (ht : RowTransport φ H₁ H₂ dims₁.toList dims₂.toList) (hsize : dims₂.size = dims₁.size)
    (hmax : Merkle.maxLogHeight dims₂.toList = Merkle.maxLogHeight dims₁.toList)
    {root : D} {indices : Array ℕ} {rows : Array (Array (Array T))} {paths : Array (List D)}
    (h : Merkle.verifyOpenings H₁ root dims₁ indices rows paths = true)
    (hw : ∀ (q : ℕ) (r : Array (Array T)), rows[q]? = some r →
      Merkle.widthsMatch dims₂.toList (r.toList.map φ) = true) :
    Merkle.verifyOpenings H₂ root dims₂ indices (rows.map fun r => r.map φ) paths = true := by
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.size_map, Array.getElem?_map] at h ⊢
  refine ⟨h.1, fun q hq => ?_⟩
  have hq' := h.2 q hq
  cases hi : indices[q]? <;> cases hr : rows[q]? <;> cases hp : paths[q]? <;>
    simp only [hi, hr, hp, Option.map_some, Option.map_none] at hq' ⊢
  all_goals first
    | exact absurd hq' Bool.false_ne_true
    | exact verifyOpening_transport ht hsize hmax hq' (hw q _ hr)

/-- Widths of concatenated matrices and rows. -/
theorem widthsMatch_append :
    ∀ {l₁ : List Dimensions} {r₁ : List (Array T)} (l₂ : List Dimensions) (r₂ : List (Array T)),
      l₁.length = r₁.length →
      Merkle.widthsMatch (l₁ ++ l₂) (r₁ ++ r₂) =
        (Merkle.widthsMatch l₁ r₁ && Merkle.widthsMatch l₂ r₂)
  | [], [], _, _, _ => by simp [Merkle.widthsMatch]
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, l₂, r₂, h => by
    simp only [List.cons_append, Merkle.widthsMatch,
      widthsMatch_append l₂ r₂ (by simpa using h), Bool.and_assoc]

/-- A map of the rows that keeps their sizes keeps the widths. -/
theorem widthsMatch_map_of_size {ψ : Array T → Array U} :
    ∀ (l : List Dimensions) (rs : List (Array T)), (∀ r ∈ rs, (ψ r).size = r.size) →
      Merkle.widthsMatch l (rs.map ψ) = Merkle.widthsMatch l rs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: l, r :: rs, h => by
    simp only [List.map_cons, Merkle.widthsMatch, h r List.mem_cons_self,
      widthsMatch_map_of_size l rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')]

end Transport

/-! ## Dimensions of the same heights -/

section Heights

variable {T U : Type}

theorem hasHeight_of_heights {l₁ l₂ : List Dimensions}
    (h : l₂.map (·.logHeight) = l₁.map (·.logHeight)) (g : ℕ) :
    Merkle.hasHeight l₂ g = Merkle.hasHeight l₁ g := by
  unfold Merkle.hasHeight
  have e : ∀ l : List Dimensions, l.any (fun d => decide (d.logHeight = g)) =
      (l.map (·.logHeight)).any (fun x => decide (x = g)) := fun l => by rw [List.any_map]; rfl
  rw [e, e, h]

theorem maxLogHeight_of_heights :
    ∀ {l₁ l₂ : List Dimensions}, l₂.map (·.logHeight) = l₁.map (·.logHeight) →
      Merkle.maxLogHeight l₂ = Merkle.maxLogHeight l₁
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | d₁ :: l₁, d₂ :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [Merkle.maxLogHeight, h.1, maxLogHeight_of_heights h.2]

/-- The rows of one height of rows expanded entry by entry, under dimensions of the same
heights. -/
theorem groupRows_flatMap_of_heights (G : T → Array U) :
    ∀ (l₁ l₂ : List Dimensions) (rows : List (Array T)) (g : ℕ),
      l₂.map (·.logHeight) = l₁.map (·.logHeight) →
      Merkle.groupRows l₂ (rows.map fun r => r.flatMap G) g =
        (Merkle.groupRows l₁ rows g).flatMap fun x => (G x).toList
  | [], [], _, _, _ => by simp [Merkle.groupRows]
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, [], _, _ => by simp [Merkle.groupRows]
  | d₁ :: l₁, d₂ :: l₂, r :: rows, g, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, Merkle.groupRows, h.1]
    split
    · rw [List.flatMap_append, groupRows_flatMap_of_heights G l₁ l₂ rows g h.2,
        Array.toList_flatMap]
    · exact groupRows_flatMap_of_heights G l₁ l₂ rows g h.2

variable {D : Type}

/-- The hasher that hashes a row as the concatenation of the images of its entries is the hasher
`H` on the expanded rows, under dimensions of the same heights. -/
theorem rowTransport_flatMap (G : T → Array U) (H : MerkleHasher U D)
    {l₁ l₂ : List Dimensions} (h : l₂.map (·.logHeight) = l₁.map (·.logHeight)) :
    RowTransport (fun r => r.flatMap G) ⟨fun xs => H.hashRows (xs.flatMap G), H.compress⟩ H
      l₁ l₂ where
  groupDigest rows g := by
    simp only [Merkle.groupDigest, groupRows_flatMap_of_heights G l₁ l₂ rows g h]
    congr 1
    apply Array.toList_inj.mp
    simp
  hasHeight := hasHeight_of_heights h
  compress := rfl

/-- Scaling the widths keeps the salt matrices. -/
theorem saltDims_map_scaleWidth (sw w : ℕ) (dims : Array Dimensions) :
    saltDims sw (dims.map (scaleWidth w)) = saltDims sw dims := by
  have hh : Merkle.hasHeight (dims.toList.map (scaleWidth w)) = Merkle.hasHeight dims.toList :=
    funext fun h => Exec.Checks.hasHeight_scaleWidth _ h
  simp only [saltDims, saltGroups, Array.toList_map, Exec.Checks.maxLogHeight_scaleWidth, hh]

end Heights

/-! ## The rows a salted opening checks -/

section ExtRows

variable {T S U : Type}

private theorem mapM_some_getElem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (cs : List β), l.mapM f = some cs →
      cs.length = l.length ∧ ∀ q (hq : q < l.length) (hc : q < cs.length), f l[q] = some cs[q]
  | [], cs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun q hq => absurd hq (by simp)⟩
  | a :: l, cs, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := mapM_some_getElem f l bs hl
        refine ⟨by simp [hlen], fun q hq hc => ?_⟩
        cases q with
        | zero => simpa using ha
        | succ q => simpa using hget q (by simpa using hq) (by simpa using hc)

/-- **The rows the salted scheme checks**: the extended rows of an accepted salted opening are,
at every query, the opened rows mapped by `Sum.inl` followed by one row `#[Sum.inr s]` per salt of
`saltValsAt`. -/
theorem extRows_of_hidingMmcs {dims : Array Dimensions} {salts : Array (Array S)}
    {indices : Array ℕ} {rows : Array (Array (Array T))} (hsz : rows.size = indices.size)
    {ext : List (Array (Array (T ⊕ S)))}
    (h : (indices.toList.zip rows.toList).mapM (fun (index, rows) =>
          (saltRowsAt dims.toList salts indices index).map fun ss =>
            (rows.map (·.map Sum.inl)) ++ ss.toArray) = some ext) :
    ext.length = rows.size ∧ ∀ q (hq : q < rows.size), ∃ vs,
      saltValsAt dims.toList salts indices (indices.getD q 0) = some vs ∧
      ext[q]? = some (rows[q].map (·.map Sum.inl) ++ (vs.map fun s => #[Sum.inr s]).toArray) := by
  obtain ⟨hlen, hget⟩ := mapM_some_getElem _ _ ext h
  have hzl : (indices.toList.zip rows.toList).length = rows.size := by simp [hsz]
  refine ⟨hlen.trans hzl, fun q hq => ?_⟩
  have hq1 : q < (indices.toList.zip rows.toList).length := hzl ▸ hq
  have hq2 : q < ext.length := hlen ▸ hq1
  have hf := hget q hq1 hq2
  rw [List.getElem_zip] at hf
  simp only [Array.getElem_toList] at hf
  rw [saltRowsAt_eq] at hf
  cases hv : saltValsAt dims.toList salts indices indices[q] with
  | none => simp [hv] at hf
  | some vs =>
    simp only [hv, Option.map_some, Option.some.injEq] at hf
    refine ⟨vs, ?_, ?_⟩
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hsz ▸ hq), Option.getD_some]
      exact hv
    · rw [List.getElem?_eq_getElem hq2, ← hf]

/-- The rows of a salted input opening, in `U`: the opened rows mapped by `g`, followed by the salt
rows. -/
def extRowsMap (g : T → U) {sw : ℕ} (ι : S → Vector U sw) (dims : Array Dimensions)
    (salts : Array (Array S)) (indices : Array ℕ) (rows : Array (Array (Array T))) :
    Array (Array (Array U)) :=
  rows.mapIdx fun q r => r.map (·.map g) ++ saltsK ι dims salts indices (indices.getD q 0)

/-- The rows of a salted opening of a folding round, in `U`: every entry of the opened rows
expanded by `g`, followed by the salt rows. -/
def extRowsFlat (g : T → Array U) {sw : ℕ} (ι : S → Vector U sw) (dims : Array Dimensions)
    (salts : Array (Array S)) (indices : Array ℕ) (rows : Array (Array (Array T))) :
    Array (Array (Array U)) :=
  rows.mapIdx fun q r => r.map (·.flatMap g) ++ saltsK ι dims salts indices (indices.getD q 0)

/-- The image of the extended rows under a map of rows that sends an opened row to `χ` of it and
a salt row `#[Sum.inr s]` to the values `ι s`. -/
theorem image_extRows {dims : Array Dimensions} {salts : Array (Array S)}
    {indices : Array ℕ} {rows : Array (Array (Array T))} (hsz : rows.size = indices.size)
    {ext : List (Array (Array (T ⊕ S)))}
    (h : (indices.toList.zip rows.toList).mapM (fun (index, rows) =>
          (saltRowsAt dims.toList salts indices index).map fun ss =>
            (rows.map (·.map Sum.inl)) ++ ss.toArray) = some ext)
    (ψ : Array (T ⊕ S) → Array U) (χ : Array T → Array U) {sw : ℕ} (ι : S → Vector U sw)
    (hχ : ∀ r, ψ (r.map Sum.inl) = χ r) (hι : ∀ s, ψ #[Sum.inr s] = (ι s).toArray) :
    ext.toArray.map (fun r => r.map ψ) =
      rows.mapIdx fun q r => r.map χ ++ saltsK ι dims salts indices (indices.getD q 0) := by
  obtain ⟨hlen, hget⟩ := extRows_of_hidingMmcs hsz h
  refine Array.ext (by simp [hlen]) fun q h1 h2 => ?_
  have hq : q < rows.size := by simpa using h2
  obtain ⟨vs, hv, hq'⟩ := hget q hq
  have he : ext.toArray[q]'(by simpa [hlen] using hq) =
      rows[q].map (·.map Sum.inl) ++ (vs.map fun s => #[Sum.inr s]).toArray := by
    rw [List.getElem_toArray]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hq')
  simp only [Array.getElem_map, Array.getElem_mapIdx, he, Array.map_append, Array.map_map,
    Function.comp_def, hχ, saltsK, hv, Option.getD_some]
  congr 1
  apply Array.toList_inj.mp
  simp [hι]

end ExtRows

/-! ## Salted pruned openings as plain openings over `U` -/

section Pruned

variable {T S U D : Type} [DecidableEq D]

/-- Rows of the widths of the matrices, as many as the matrices. -/
theorem widthsMatch_of_const {w : ℕ} :
    ∀ (l : List Dimensions) (rs : List (Array U)), (∀ d ∈ l, d.width = w) →
      (∀ r ∈ rs, r.size = w) → l.length = rs.length → Merkle.widthsMatch l rs = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | d :: l, r :: rs, hl, hr, h => by
    simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq]
    exact ⟨(hr r List.mem_cons_self).trans (hl d List.mem_cons_self).symm,
      widthsMatch_of_const l rs (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd'))
        (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')) (by simpa using h)⟩

/-- Rows whose widths match the matrices are as many as the matrices. -/
theorem length_eq_of_widthsMatch {T : Type} :
    ∀ {l : List Dimensions} {rs : List (Array T)}, Merkle.widthsMatch l rs = true →
      l.length = rs.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp [Merkle.widthsMatch])
  | _ :: _, [], h => absurd h (by simp [Merkle.widthsMatch])
  | _ :: _, _ :: _, h => by
    simp only [Merkle.widthsMatch, Bool.and_eq_true] at h
    simp [length_eq_of_widthsMatch h.2]

/-- **An opening of a salted pruned scheme whose hasher hashes every value of a row as `w > 0`
entries and a salt `s` as the `sw` values `ι s`** has one row per matrix at every query, and its
pruned paths restore, for `H` at the salted dimensions with the widths multiplied by `w`, to paths
under which the plain Merkle check of the expanded rows, followed by the salt rows, passes. -/
theorem hidingMmcs_prunedMmcs_flatMap {w : ℕ} (g : T → Array U) (hg : ∀ x, (g x).size = w)
    (hw : 0 < w) {sw : ℕ} (ι : S → Vector U sw) (H : MerkleHasher U D) {root : D}
    {dims : Array Dimensions} {indices : Array ℕ} {rows : Array (Array (Array T))}
    {proof : HidingMultiProof S (PrunedPaths D)}
    (h : (hidingMmcs (prunedMmcs
      ⟨fun xs => H.hashRows (xs.flatMap (Sum.elim g fun s => (ι s).toArray)), H.compress⟩)
      ).verifyMultiBatch root dims indices rows proof = true) :
    rows.size = indices.size ∧ (∀ r ∈ rows, r.size = dims.size) ∧ ∃ paths,
      restorePaths H (dimsZk sw (dims.map (scaleWidth w))) indices
          (extRowsFlat g ι dims proof.salts indices rows) proof.pruned = some paths ∧
        Merkle.verifyOpenings H root (dimsZk sw (dims.map (scaleWidth w))) indices
          (extRowsFlat g ι dims proof.salts indices rows) paths = true := by
  obtain ⟨hsz, hrows, ext, hmap, hinner⟩ := hidingMmcs_accepts h
  obtain ⟨paths, hrest, hver⟩ := prunedMmcs_accepts hinner
  change restorePaths _ (dims ++ saltDims 1 dims) _ _ _ = _ at hrest
  change Merkle.verifyOpenings _ _ (dims ++ saltDims 1 dims) _ _ _ = _ at hver
  have himg := image_extRows hsz hmap (fun r => r.flatMap (Sum.elim g fun s => (ι s).toArray))
    (fun r => r.flatMap g) ι
    (fun r => by
      apply Array.toList_inj.mp
      simp [List.flatMap_map])
    (fun s => by
      apply Array.toList_inj.mp
      simp)
  have hdz : dimsZk sw (dims.map (scaleWidth w)) = dims.map (scaleWidth w) ++ saltDims sw dims := by
    rw [dimsZk, saltDims_map_scaleWidth]
  have hheights : (dimsZk sw (dims.map (scaleWidth w))).toList.map (·.logHeight) =
      (dims ++ saltDims 1 dims).toList.map (·.logHeight) := by
    rw [hdz]; simp [Function.comp_def, scaleWidth, saltDims]
  have ht := rowTransport_flatMap (Sum.elim g fun s => (ι s).toArray) H hheights
  have hsize : (dimsZk sw (dims.map (scaleWidth w))).size = (dims ++ saltDims 1 dims).size := by
    rw [hdz]; simp [saltDims]
  have hmax : Merkle.maxLogHeight (dimsZk sw (dims.map (scaleWidth w))).toList =
      Merkle.maxLogHeight (dims ++ saltDims 1 dims).toList := maxLogHeight_of_heights hheights
  have hempty : (dimsZk sw (dims.map (scaleWidth w))).isEmpty =
      (dims ++ saltDims 1 dims).isEmpty := by
    simp only [Array.isEmpty, hsize]
  refine ⟨hsz, hrows, paths, ?_, ?_⟩
  · rw [restorePaths_transport ht hempty hmax] at hrest
    unfold extRowsFlat
    rw [← himg]
    exact hrest
  · obtain ⟨hlen, hget⟩ := extRows_of_hidingMmcs hsz hmap
    have hv := verifyOpenings_transport ht hsize hmax hver (fun q r hr => by
      have hq : q < rows.size := by
        have := (Array.getElem?_eq_some_iff.mp hr).1
        simpa [hlen] using this
      obtain ⟨vs, -, hq'⟩ := hget q hq
      rw [List.getElem?_toArray, hq'] at hr
      try obtain rfl := Option.some.inj hr
      have hwo : Merkle.widthsMatch (dims ++ saltDims 1 dims).toList
          (rows[q].map (fun x => x.map (@Sum.inl T S)) ++
            (vs.map fun s => #[(Sum.inr s : T ⊕ S)]).toArray).toList = true := by
        have hq'' := hver
        simp only [Merkle.verifyOpenings, Bool.and_eq_true, List.all_eq_true,
          List.mem_range] at hq''
        have hqi : q < indices.size := hsz ▸ hq
        have hx := hq''.2 q hqi
        rw [Array.getElem?_eq_getElem hqi, List.getElem?_toArray, hq'] at hx
        cases hp : paths[q]? with
        | none => simp [hp] at hx
        | some p =>
          simp only [hp] at hx
          exact (Merkle.verifyOpening_eq_true hx).1
      have hrs : (rows[q].map (fun x => x.map (@Sum.inl T S))).toList.length =
          dims.toList.length := by
        simp [hrows _ (Array.getElem_mem hq)]
      rw [hdz, Array.toList_append, Array.toList_append, List.map_append,
        widthsMatch_append _ _ (by simpa using hrs.symm)]
      rw [Array.toList_append, Array.toList_append,
        widthsMatch_append _ _ hrs.symm] at hwo
      simp only [Bool.and_eq_true] at hwo ⊢
      refine ⟨?_, ?_⟩
      · have e1 : (rows[q].map (fun x => x.map (@Sum.inl T S))).toList.map
              (fun r => r.flatMap (Sum.elim g fun s => (ι s).toArray)) =
            rows[q].toList.map fun r => r.flatMap g := by
          simp only [Array.toList_map, List.map_map]
          refine List.map_congr_left fun r _ => ?_
          apply Array.toList_inj.mp
          simp [List.flatMap_map]
        rw [e1, Array.toList_map, Exec.Checks.widthsMatch_flatMap hg hw]
        have := hwo.1
        rwa [Array.toList_map, Exec.Checks.widthsMatch_map] at this
      · have hl := length_eq_of_widthsMatch hwo.2
        refine widthsMatch_of_const (w := sw) _ _ ?_ ?_ ?_
        · intro d hd
          simp only [saltDims, List.toList_toArray, List.mem_map] at hd
          obtain ⟨_, -, rfl⟩ := hd
          rfl
        · intro r hr
          simp only [List.map_map, List.mem_map] at hr
          obtain ⟨s, -, rfl⟩ := hr
          simp
        · simpa [saltDims] using hl)
    unfold extRowsFlat
    rw [← himg]
    exact hv

/-- No entry is expanded: the dimensions at width scale one. -/
theorem map_scaleWidth_one (dims : Array Dimensions) : dims.map (scaleWidth 1) = dims := by
  apply Array.ext (by simp) fun i h1 h2 => ?_
  simp [scaleWidth]

/-- **An input opening the salted pruned scheme accepts, for the hasher that hashes a row as the
images of its values under `g` followed by the `sw` values `ι s` of its salt**, has one row per
matrix at every query, and its pruned paths restore, for `H` at the salted dimensions, to paths
under which the plain Merkle check of the opened rows mapped by `g`, followed by the salt rows,
passes. -/
theorem hidingMmcs_prunedMmcs_map (g : T → U) {sw : ℕ} (ι : S → Vector U sw)
    (H : MerkleHasher U D) {root : D}
    {dims : Array Dimensions} {indices : Array ℕ} {rows : Array (Array (Array T))}
    {proof : HidingMultiProof S (PrunedPaths D)}
    (h : (hidingMmcs (prunedMmcs
      ⟨fun xs => H.hashRows (xs.flatMap (Sum.elim (fun a => #[g a]) fun s => (ι s).toArray)),
        H.compress⟩)).verifyMultiBatch root dims indices rows proof = true) :
    rows.size = indices.size ∧ (∀ r ∈ rows, r.size = dims.size) ∧ ∃ paths,
      restorePaths H (dimsZk sw dims) indices (extRowsMap g ι dims proof.salts indices rows)
          proof.pruned = some paths ∧
        Merkle.verifyOpenings H root (dimsZk sw dims) indices
          (extRowsMap g ι dims proof.salts indices rows) paths = true := by
  have hflat := hidingMmcs_prunedMmcs_flatMap (w := 1) (fun a => #[g a]) (fun _ => rfl)
    Nat.one_pos ι H h
  have hrows : extRowsFlat (fun a => #[g a]) ι dims proof.salts indices rows =
      extRowsMap g ι dims proof.salts indices rows := by
    unfold extRowsFlat extRowsMap
    congr 1
    funext q r
    congr 1
    refine Array.ext (by simp) fun i h1 h2 => ?_
    apply Array.toList_inj.mp
    have key : ∀ l : List T, l.flatMap (fun a => [g a]) = l.map g := fun l => by
      induction l <;> simp_all
    simp [key]
  rw [map_scaleWidth_one, hrows] at hflat
  exact hflat

end Pruned

end Cryptix.CertiFRI.Exec.Stark
