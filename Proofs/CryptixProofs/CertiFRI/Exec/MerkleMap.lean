import Mathlib.Data.Nat.Notation
import Cryptix.CertiFRI.Merkle

/-!
# The Merkle check under a map of the entries

A Merkle hasher over entries `T'` gives one over entries `T` for every map
`g : T → T'`: hash the image of the row. The opening check for that hasher on
rows over `T` is the opening check for the original hasher on the images of the
rows (`verifyOpenings_map`).

This is how a commitment scheme over an executable field is read as one over
the field it implements: the hasher of the executable scheme is the hasher of
the model applied to the modelled values of a row.

The steps of the check (`widthsMatch`, `groupRows`, `groupDigest`, `inject`,
`parent`, `climb`, `verifyOpening`) each have their statement in
`Cryptix.CertiFRI.Exec.Checks`.

Nothing is assumed about `g` or about the hash functions. Binding of the mapped
scheme is not covered here.
-/

namespace Cryptix.CertiFRI.Exec

namespace Checks

variable {T T' D : Type}

/-- Mapping the entries keeps the widths of the rows. -/
theorem widthsMatch_map (g : T → T') :
    ∀ (dims : List Dimensions) (rows : List (Array T)),
      Merkle.widthsMatch dims (rows.map fun row => row.map g) = Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: dims, _ :: rows => by
    simp only [List.map_cons, Merkle.widthsMatch, Array.size_map, widthsMatch_map g dims rows]

/-- The rows of one height, concatenated, of the mapped rows are the image of
those of the rows. -/
theorem groupRows_map (g : T → T') :
    ∀ (dims : List Dimensions) (rows : List (Array T)) (h : ℕ),
      Merkle.groupRows dims (rows.map fun row => row.map g) h =
        (Merkle.groupRows dims rows h).map g
  | [], _, _ => by simp only [Merkle.groupRows, List.map_nil]
  | _ :: _, [], _ => by simp only [List.map_nil, Merkle.groupRows]
  | d :: dims, row :: rows, h => by
    simp only [List.map_cons, Merkle.groupRows]
    split
    · rw [List.map_append, groupRows_map g dims rows h, Array.toList_map]
    · exact groupRows_map g dims rows h

/-- The digest of the rows of one height, for the hasher that hashes the image
of a row. -/
theorem groupDigest_map (g : T → T') (H : MerkleHasher T' D) (dims : List Dimensions)
    (rows : List (Array T)) (h : ℕ) :
    Merkle.groupDigest ⟨fun xs => H.hashRows (xs.map g), H.compress⟩ dims rows h =
      Merkle.groupDigest H dims (rows.map fun row => row.map g) h := by
  simp only [Merkle.groupDigest, groupRows_map, List.map_toArray]

/-- The injection of the rows of one height, for the hasher that hashes the
image of a row. -/
theorem inject_map (g : T → T') (H : MerkleHasher T' D) (dims : List Dimensions)
    (rows : List (Array T)) (h : ℕ) (digest : D) :
    Merkle.inject ⟨fun xs => H.hashRows (xs.map g), H.compress⟩ dims rows h digest =
      Merkle.inject H dims (rows.map fun row => row.map g) h digest := by
  simp only [Merkle.inject, groupDigest_map]

/-- The parent of a node only depends on the compression function. -/
theorem parent_map (g : T → T') (H : MerkleHasher T' D) (index : ℕ) (digest sibling : D) :
    Merkle.parent ⟨fun xs => H.hashRows (xs.map g), H.compress⟩ index digest sibling =
      Merkle.parent H index digest sibling :=
  rfl

/-- The climb to the root, for the hasher that hashes the image of a row. -/
theorem climb_map (g : T → T') (H : MerkleHasher T' D) (dims : List Dimensions)
    (rows : List (Array T)) :
    ∀ (path : List D) (h index : ℕ) (digest : D),
      Merkle.climb ⟨fun xs => H.hashRows (xs.map g), H.compress⟩ dims rows h index digest path =
        Merkle.climb H dims (rows.map fun row => row.map g) h index digest path
  | [], _, _, _ => rfl
  | sibling :: path, h, index, digest => by
    simp only [Merkle.climb, inject_map, parent_map]
    exact climb_map g H dims rows path _ _ _

/-- The check of an opening at one index, for the hasher that hashes the image
of a row, is the check of the images of the rows. -/
theorem verifyOpening_map [DecidableEq D] (g : T → T') (H : MerkleHasher T' D) (root : D)
    (dims : Array Dimensions) (index : ℕ) (rows : Array (Array T)) (path : List D) :
    Merkle.verifyOpening ⟨fun xs => H.hashRows (xs.map g), H.compress⟩ root dims index rows path =
      Merkle.verifyOpening H root dims index (rows.map fun row => row.map g) path := by
  simp only [Merkle.verifyOpening, Array.toList_map, widthsMatch_map, climb_map, groupDigest_map]

end Checks

variable {T T' D : Type} [DecidableEq D]

/-- **The Merkle check under a map of the entries.** For the hasher that hashes
the image under `g` of a row, the check of openings at several indices is the
check, for the hasher `H`, of the images under `g` of the opened rows. -/
theorem verifyOpenings_map (g : T → T') (H : MerkleHasher T' D) (root : D)
    (dims : Array Dimensions) (indices : Array ℕ) (rows : Array (Array (Array T)))
    (paths : Array (List D)) :
    Merkle.verifyOpenings ⟨fun xs => H.hashRows (xs.map g), H.compress⟩ root dims indices rows
        paths =
      Merkle.verifyOpenings H root dims indices (rows.map fun r => r.map fun row => row.map g)
        paths := by
  simp only [Merkle.verifyOpenings, Array.size_map, Array.getElem?_map]
  congr 1
  refine List.all_congr rfl fun query => ?_
  cases indices[query]? <;> cases rows[query]? <;> cases paths[query]? <;>
    simp only [Option.map_none, Option.map_some, Checks.verifyOpening_map]

/-! ## Entries hashed as several entries -/

/-- The dimensions of a matrix whose entries are each hashed as `w` entries. -/
def scaleWidth (w : ℕ) (d : Dimensions) : Dimensions :=
  ⟨d.width * w, d.logHeight⟩

namespace Checks

variable {T T' D : Type} {w : ℕ} {g : T → Array T'}

/-- Expanding every entry into `w > 0` entries scales the widths of the rows. -/
theorem widthsMatch_flatMap (hg : ∀ x, (g x).size = w) (hw : 0 < w) :
    ∀ (dims : List Dimensions) (rows : List (Array T)),
      Merkle.widthsMatch (dims.map (scaleWidth w)) (rows.map fun row => row.flatMap g) =
        Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: dims, row :: rows => by
    simp only [List.map_cons, Merkle.widthsMatch, widthsMatch_flatMap hg hw dims rows]
    congr 1
    have hs : (row.flatMap g).size = row.size * w := by
      rw [← Array.length_toList, Array.toList_flatMap, ← Array.length_toList (xs := row)]
      generalize row.toList = l
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.flatMap_cons, List.length_append, ih, Array.length_toList, hg,
          List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hs, scaleWidth, Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact Nat.mul_right_cancel_iff hw

theorem groupRows_flatMap :
    ∀ (dims : List Dimensions) (rows : List (Array T)) (h : ℕ),
      Merkle.groupRows (dims.map (scaleWidth w)) (rows.map fun row => row.flatMap g) h =
        (Merkle.groupRows dims rows h).flatMap fun x => (g x).toList
  | [], _, _ => by simp only [List.map_nil, Merkle.groupRows, List.flatMap_nil]
  | _ :: _, [], _ => by simp only [List.map_nil, List.map_cons, Merkle.groupRows, List.flatMap_nil]
  | d :: dims, row :: rows, h => by
    simp only [List.map_cons, Merkle.groupRows, scaleWidth]
    split
    · rw [List.flatMap_append, groupRows_flatMap dims rows h, Array.toList_flatMap]
    · exact groupRows_flatMap dims rows h

theorem hasHeight_scaleWidth (dims : List Dimensions) (h : ℕ) :
    Merkle.hasHeight (dims.map (scaleWidth w)) h = Merkle.hasHeight dims h := by
  simp only [Merkle.hasHeight, List.any_map]
  rfl

theorem maxLogHeight_scaleWidth :
    ∀ dims : List Dimensions, Merkle.maxLogHeight (dims.map (scaleWidth w)) =
      Merkle.maxLogHeight dims
  | [] => rfl
  | d :: dims => by
    simp only [List.map_cons, Merkle.maxLogHeight, maxLogHeight_scaleWidth dims, scaleWidth]

theorem groupDigest_flatMap (H : MerkleHasher T' D) (dims : List Dimensions)
    (rows : List (Array T)) (h : ℕ) :
    Merkle.groupDigest ⟨fun xs => H.hashRows (xs.flatMap g), H.compress⟩ dims rows h =
      Merkle.groupDigest H (dims.map (scaleWidth w)) (rows.map fun row => row.flatMap g) h := by
  simp only [Merkle.groupDigest, groupRows_flatMap]
  congr 1
  apply Array.toList_inj.mp
  simp

theorem inject_flatMap (H : MerkleHasher T' D) (dims : List Dimensions)
    (rows : List (Array T)) (h : ℕ) (digest : D) :
    Merkle.inject ⟨fun xs => H.hashRows (xs.flatMap g), H.compress⟩ dims rows h digest =
      Merkle.inject H (dims.map (scaleWidth w)) (rows.map fun row => row.flatMap g) h digest := by
  simp only [Merkle.inject, groupDigest_flatMap (w := w), hasHeight_scaleWidth]

theorem climb_flatMap (H : MerkleHasher T' D) (dims : List Dimensions) (rows : List (Array T)) :
    ∀ (path : List D) (h index : ℕ) (digest : D),
      Merkle.climb ⟨fun xs => H.hashRows (xs.flatMap g), H.compress⟩ dims rows h index digest
          path =
        Merkle.climb H (dims.map (scaleWidth w)) (rows.map fun row => row.flatMap g) h index
          digest path
  | [], _, _, _ => rfl
  | sibling :: path, h, index, digest => by
    simp only [Merkle.climb, inject_flatMap (w := w)]
    exact climb_flatMap H dims rows path _ _ _

theorem verifyOpening_flatMap [DecidableEq D] (hg : ∀ x, (g x).size = w) (hw : 0 < w)
    (H : MerkleHasher T' D) (root : D) (dims : Array Dimensions) (index : ℕ)
    (rows : Array (Array T)) (path : List D) :
    Merkle.verifyOpening ⟨fun xs => H.hashRows (xs.flatMap g), H.compress⟩ root dims index rows
        path =
      Merkle.verifyOpening H root (dims.map (scaleWidth w)) index
        (rows.map fun row => row.flatMap g) path := by
  simp only [Merkle.verifyOpening, Array.toList_map, Array.size_map, widthsMatch_flatMap hg hw,
    maxLogHeight_scaleWidth, climb_flatMap (w := w), groupDigest_flatMap (w := w)]

end Checks

variable {T T' D : Type} [DecidableEq D]

/-- **The Merkle check when every entry is hashed as `w > 0` entries.** For the
hasher that hashes a row as the concatenation of the images of its entries
under `g`, the check of openings is the check, for `H`, of the expanded rows
against the dimensions with widths multiplied by `w`. -/
theorem verifyOpenings_flatMap {w : ℕ} {g : T → Array T'} (hg : ∀ x, (g x).size = w)
    (hw : 0 < w) (H : MerkleHasher T' D) (root : D) (dims : Array Dimensions)
    (indices : Array ℕ) (rows : Array (Array (Array T))) (paths : Array (List D)) :
    Merkle.verifyOpenings ⟨fun xs => H.hashRows (xs.flatMap g), H.compress⟩ root dims indices
        rows paths =
      Merkle.verifyOpenings H root (dims.map (scaleWidth w)) indices
        (rows.map fun r => r.map fun row => row.flatMap g) paths := by
  simp only [Merkle.verifyOpenings, Array.size_map, Array.getElem?_map]
  congr 1
  refine List.all_congr rfl fun query => ?_
  cases indices[query]? <;> cases rows[query]? <;> cases paths[query]? <;>
    simp only [Option.map_none, Option.map_some, Checks.verifyOpening_flatMap hg hw]

end Cryptix.CertiFRI.Exec
