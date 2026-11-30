import CertiFriP3.Pruned
import CertiFriP3.DomainSep

/-!
# The `v6-zk` hiding commitment scheme

multi-stark's `v6-zk` configuration commits with a *hiding* Merkle tree
(`HidingSpillableMmcs`, `src/p3_adapter/spill_zk.rs`; verifier
`verify_hiding_multi_batch`, `src/p3_adapter/zk.rs`). It is the tree of
`CertiFri.Merkle` with one change: wherever the rows of the matrices of one
height are hashed (the leaf, for the tallest matrices, and each injection, for
the shorter ones), a fresh 16-byte salt is appended to the bytes of the rows
before hashing:

    leaf digest = H_leaf(bytes(rows of the height group) ‖ salt)

The salts are not committed anywhere; the prover draws them and an opening
reveals the salt of every node it hashes. The opening proof
(`HidingMultiProof`) is the pruned sibling list of Plonky3's
`PrunedMerklePaths` together with the revealed salts: one array per height
group, tallest group first, holding the salts of the distinct nodes of that
group's layer above the queried indices, in ascending node order.

## The reduction to the certified tree

The hiding tree over entries `T` *is* a plain tree over entries
`ZkEntry T = T ⊕ Salt16`, in which each height group gets one more matrix of
width one, placed after every real matrix, whose row at a node is the salt of
that node (`augmentDims`, `augmentRows`): `Merkle.groupRows` concatenates the
rows of one height in batch order, so the salt lands after the rows of its
group, exactly as `verify_hiding_multi_batch` hashes them. `hidingMmcs`
therefore checks the salt counts as multi-stark does, places the salts, and
hands the augmented opening to `prunedMmcs`, which restores one path per query
and calls the certified `Merkle.verifyOpenings`.

So nothing about the hiding tree is trusted beyond the placement of the
salts: an opening `hidingMmcs` accepts is an accepted opening of the certified
tree over augmented rows (`hidingMmcs_accepts`), whose first `dims.size` rows
are the opened rows (`augmentRows_real`), and `Merkle.verifyOpening_binding`
applies to them.

## Coverage

Cap height 0 (one root), power-of-two heights, two-to-one compression: what
`CertiFri.Merkle` covers, and what the Endpoint 1 profiles use. Plonky3 checks
that repeated queries agree on their rows; here every query is checked along
its own restored path, which accepts the same openings unless the hash
collides (see `CertiFriP3/Pruned.lean`).
-/

namespace CertiFri.P3

open DomainSep (Salt16)

/-- An entry of an augmented row: a committed value, or a leaf salt. -/
inductive ZkEntry (T : Type) where
  /-- A committed value. -/
  | val (x : T)
  /-- The salt of a node. -/
  | salt (s : Salt16)
  deriving DecidableEq, Inhabited

/-- multi-stark's `HidingMultiProof`: the salts of every height group (tallest
first; within a group, one salt per distinct node above the queried indices,
by ascending node index) and the pruned sibling digests. -/
structure HidingProof (D : Type) where
  /-- One array per height group, tallest first. -/
  salts : Array (Array Salt16)
  /-- The pruned sibling digests (`PrunedMerklePaths`). -/
  pruned : PrunedPaths D

namespace Hiding

variable {T D : Type}

/-- Insert into a strictly decreasing list, keeping it strictly decreasing. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if y < x then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertDesc x ys

/-- The distinct log-heights of the matrices, tallest first: the height groups
(`height_groups_tallest_first`). -/
def heights (dims : Array Dimensions) : List Nat :=
  dims.toList.foldr (fun d acc => insertDesc d.logHeight acc) []

/-- The distinct nodes at `level` layers above the leaves that lie above a
queried index, in ascending order: the frontier of that layer. -/
def nodes (indices : Array Nat) (level : Nat) : List Nat :=
  ((indices.toList.map (· >>> level)).mergeSort (· ≤ ·)).eraseRepsBy (· == ·)

/-- The salt count multi-stark requires: one array per height group, and in
each, one salt per node of the group's frontier. -/
def saltCountsOk (top : Nat) (hs : List Nat) (salts : Array (Array Salt16))
    (indices : Array Nat) : Bool :=
  salts.size == hs.length
    && hs.zipIdx.all fun (h, g) => (salts.getD g #[]).size == (nodes indices (top - h)).length

/-- The salt of the node above `index` in height group `g` of log-height `h`. -/
def saltOf (top : Nat) (salts : Array (Array Salt16)) (indices : Array Nat) (g h index : Nat) :
    Option Salt16 :=
  let level := top - h
  match (nodes indices level).idxOf? (index >>> level) with
  | some pos => (salts.getD g #[])[pos]?
  | none => none

/-- The dimensions of the augmented tree: the matrices, then one width-one
salt matrix per height group, tallest first. -/
def augmentDims (dims : Array Dimensions) : Array Dimensions :=
  dims ++ ((heights dims).map fun h => ({ width := 1, logHeight := h } : Dimensions)).toArray

/-- The augmented rows of one query: the opened rows as values, then the salt
of each height group at the query's index. -/
def augmentQuery (top : Nat) (hs : List Nat) (salts : Array (Array Salt16))
    (indices : Array Nat) (index : Nat) (rows : Array (Array T)) :
    Option (Array (Array (ZkEntry T))) := do
  let saltRows ← hs.zipIdx.toArray.mapM fun (h, g) => do
    let s ← saltOf top salts indices g h index
    pure #[ZkEntry.salt s]
  pure (rows.map (·.map ZkEntry.val) ++ saltRows)

/-- The augmented rows of each query, or `none` where a salt is missing. -/
def augmentAll (top : Nat) (hs : List Nat) (salts : Array (Array Salt16))
    (indices : Array Nat) (openedRows : Array (Array (Array T))) :
    Array (Option (Array (Array (ZkEntry T)))) :=
  Array.ofFn (n := indices.size) fun q =>
    augmentQuery top hs salts indices indices[q] (openedRows.getD q.val #[])

/-- The augmented rows of every query; `none` if a salt is missing. -/
def augmentRows (top : Nat) (hs : List Nat) (salts : Array (Array Salt16))
    (indices : Array Nat) (openedRows : Array (Array (Array T))) :
    Option (Array (Array (Array (ZkEntry T)))) :=
  let all := augmentAll top hs salts indices openedRows
  if all.all Option.isSome then some (all.map (·.getD #[])) else none

/-- The first rows of an augmented query are the opened rows. -/
theorem augmentQuery_real {top : Nat} {hs : List Nat} {salts : Array (Array Salt16)}
    {indices : Array Nat} {index : Nat} {rows : Array (Array T)} {aug : Array (Array (ZkEntry T))}
    (h : augmentQuery top hs salts indices index rows = some aug) :
    ∃ saltRows, aug = rows.map (·.map ZkEntry.val) ++ saltRows := by
  unfold augmentQuery at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i saltRows _
    exact ⟨saltRows, (Option.some.inj h).symm⟩

/-- `ZkEntry.val` is injective on lists. -/
theorem list_map_val_inj : ∀ {l l' : List T}, l.map ZkEntry.val = l'.map ZkEntry.val → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq, ZkEntry.val.injEq] at h
    rw [h.1, list_map_val_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- `ZkEntry.val` is injective on rows. -/
theorem map_val_injective {r r' : Array T} (h : r.map ZkEntry.val = r'.map ZkEntry.val) :
    r = r' := by
  apply Array.toList_inj.mp
  have h' := congrArg Array.toList h
  simp only [Array.toList_map] at h'
  exact list_map_val_inj h'

end Hiding

open Hiding

variable {T D : Type}

/-- **The `v6-zk` hiding commitment scheme** over rows of `T`, with the salted
leaf hash and the compression of `H` (over augmented entries). Port of
`verify_hiding_multi_batch` for cap height 0. -/
def hidingMmcs [DecidableEq D] (H : MerkleHasher (ZkEntry T) D) : Mmcs T D where
  MultiProof := HidingProof D
  verifyMultiBatch root dims indices openedRows proof :=
    if indices.isEmpty then
      openedRows.isEmpty && proof.salts.isEmpty && proof.pruned.siblingHashes.isEmpty
    else
      let top := Merkle.maxLogHeight dims.toList
      let hs := heights dims
      openedRows.size == indices.size
        && openedRows.all (·.size == dims.size)
        && saltCountsOk top hs proof.salts indices
        && match augmentRows top hs proof.salts indices openedRows with
          | some rows => (prunedMmcs H).verifyMultiBatch root (augmentDims dims) indices rows proof.pruned
          | none => false

/-- **What an accepted hiding opening is.** For a nonempty set of queries, it
is an accepted opening of the certified Merkle tree over the augmented rows,
with paths restored from the pruned proof. -/
theorem hidingMmcs_accepts [DecidableEq D] {H : MerkleHasher (ZkEntry T) D} {root : D}
    {dims : Array Dimensions} {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {proof : HidingProof D}
    (h : (hidingMmcs H).verifyMultiBatch root dims indices openedRows proof = true)
    (hne : indices.isEmpty = false) :
    openedRows.size = indices.size ∧ openedRows.all (·.size == dims.size) = true ∧
    ∃ rows paths,
      augmentRows (Merkle.maxLogHeight dims.toList) (heights dims) proof.salts indices openedRows
          = some rows
        ∧ restorePaths H (augmentDims dims) indices rows proof.pruned = some paths
        ∧ Merkle.verifyOpenings H root (augmentDims dims) indices rows paths = true := by
  unfold hidingMmcs at h
  dsimp only at h
  rw [hne] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsz, hall⟩, -⟩, hm⟩ := h
  refine ⟨beq_iff_eq.mp hsz, hall, ?_⟩
  split at hm
  · rename_i rows hrows
    obtain ⟨paths, hp, hv⟩ := prunedMmcs_accepts hm
    exact ⟨rows, paths, hrows, hp, hv⟩
  · exact absurd hm Bool.false_ne_true

/-- `ZkEntry.val` is injective on optional rows. -/
theorem option_map_val_inj {o o' : Option (Array T)}
    (h : o.map (·.map ZkEntry.val) = o'.map (·.map ZkEntry.val)) : o = o' := by
  cases o <;> cases o' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at h ⊢
  exact map_val_injective h

/-- The augmented rows of query `q` start with the opened rows of query `q`. -/
theorem augmentRows_real {top : Nat} {hs : List Nat} {salts : Array (Array Salt16)}
    {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {rows : Array (Array (Array (ZkEntry T)))}
    (h : augmentRows top hs salts indices openedRows = some rows) {q : Nat}
    (hq : q < indices.size) :
    ∃ saltRows, rows[q]? = some ((openedRows.getD q #[]).map (·.map ZkEntry.val) ++ saltRows) := by
  unfold augmentRows at h
  dsimp only at h
  split at h
  · rename_i hall
    cases h
    have hsize : q < (augmentAll top hs salts indices openedRows).size := by
      simp only [augmentAll, Array.size_ofFn]; exact hq
    have hsome := (Array.all_eq_true.mp hall) q hsize
    have hget : (augmentAll top hs salts indices openedRows)[q] =
        augmentQuery top hs salts indices indices[q] (openedRows.getD q #[]) := by
      simp only [augmentAll, Array.getElem_ofFn]
      rfl
    rw [hget] at hsome
    obtain ⟨aug, haug⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨saltRows, haug'⟩ := augmentQuery_real haug
    refine ⟨saltRows, ?_⟩
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hsize, hget, haug, haug']
    rfl
  · cases h

/-! ## Binding -/

namespace Hiding

theorem mem_insertDesc {a b : Nat} : ∀ {l : List Nat}, b ∈ insertDesc a l → b = a ∨ b ∈ l
  | [], h => by
    simp only [insertDesc, List.mem_singleton] at h
    exact .inl h
  | y :: ys, h => by
    unfold insertDesc at h
    split at h
    · rcases List.mem_cons.mp h with e | h
      · exact .inl e
      · exact .inr h
    · split at h
      · exact .inr h
      · rcases List.mem_cons.mp h with e | h
        · exact .inr (e ▸ List.mem_cons_self)
        · rcases mem_insertDesc h with e | h
          · exact .inl e
          · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_foldr_insertDesc : ∀ {l : List Dimensions} {h : Nat},
    h ∈ l.foldr (fun d acc => insertDesc d.logHeight acc) [] → ∃ d ∈ l, d.logHeight = h
  | [], _, hm => by simp at hm
  | d :: l, h, hm => by
    simp only [List.foldr_cons] at hm
    rcases mem_insertDesc hm with e | e
    · exact ⟨d, List.mem_cons_self, e.symm⟩
    · obtain ⟨d', hd', e'⟩ := mem_foldr_insertDesc e
      exact ⟨d', List.mem_cons_of_mem _ hd', e'⟩

/-- Every height group is the height of a matrix. -/
theorem mem_heights {dims : Array Dimensions} {h : Nat} (hm : h ∈ heights dims) :
    ∃ d ∈ dims.toList, d.logHeight = h :=
  mem_foldr_insertDesc hm

theorem maxLogHeight_append : ∀ (l₁ l₂ : List Dimensions),
    Merkle.maxLogHeight (l₁ ++ l₂) = max (Merkle.maxLogHeight l₁) (Merkle.maxLogHeight l₂)
  | [], l₂ => by simp [Merkle.maxLogHeight]
  | d :: l₁, l₂ => by
    simp only [List.cons_append, Merkle.maxLogHeight, maxLogHeight_append l₁ l₂, Nat.max_assoc]

theorem maxLogHeight_le {n : Nat} : ∀ {l : List Dimensions}, (∀ d ∈ l, d.logHeight ≤ n) →
    Merkle.maxLogHeight l ≤ n
  | [], _ => Nat.zero_le _
  | d :: l, h => by
    simp only [Merkle.maxLogHeight]
    exact Nat.max_le.mpr ⟨h d List.mem_cons_self,
      maxLogHeight_le fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

/-- The salt matrices do not make the tree taller. -/
theorem maxLogHeight_augmentDims (dims : Array Dimensions) :
    Merkle.maxLogHeight (augmentDims dims).toList = Merkle.maxLogHeight dims.toList := by
  unfold augmentDims
  rw [Array.toList_append, maxLogHeight_append]
  apply Nat.max_eq_left
  apply maxLogHeight_le
  intro d hd
  simp only [List.mem_map] at hd
  obtain ⟨h, hh, rfl⟩ := hd
  obtain ⟨d', hd', rfl⟩ := mem_heights hh
  exact Merkle.le_maxLogHeight (d := d') hd'

/-- The real matrices keep their positions in the augmented tree. -/
theorem augmentDims_getElem? {dims : Array Dimensions} {m : Nat} {d : Dimensions}
    (hd : dims[m]? = some d) : (augmentDims dims)[m]? = some d := by
  unfold augmentDims
  rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hd).1]
  exact hd

end Hiding

/-- **One query of an accepted hiding opening** is an accepted opening of the
certified tree at its index, over the opened rows (as values) followed by the
salts of its nodes. -/
theorem hidingMmcs_query [DecidableEq D] {H : MerkleHasher (ZkEntry T) D} {root : D}
    {dims : Array Dimensions} {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {proof : HidingProof D}
    (h : (hidingMmcs H).verifyMultiBatch root dims indices openedRows proof = true)
    {q index : Nat} {opened : Array (Array T)} (hi : indices[q]? = some index)
    (ho : openedRows[q]? = some opened) :
    ∃ saltRows path, opened.size = dims.size ∧
      Merkle.verifyOpening H root (augmentDims dims) index
        (opened.map (·.map ZkEntry.val) ++ saltRows) path = true := by
  obtain ⟨hq, hiq⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨hqo, hoq⟩ := Array.getElem?_eq_some_iff.mp ho
  have hne : indices.isEmpty = false := by
    cases hc : indices.isEmpty
    · rfl
    · exact absurd (Array.isEmpty_iff_size_eq_zero.mp hc) (by omega)
  obtain ⟨-, hall, rows, paths, hrows, -, hv⟩ := hidingMmcs_accepts h hne
  have hsize : opened.size = dims.size := by
    have := (Array.all_eq_true.mp hall) q hqo
    rw [hoq] at this
    exact beq_iff_eq.mp this
  obtain ⟨saltRows, hrq⟩ := augmentRows_real hrows hq
  rw [Array.getD_eq_getD_getElem?, ho, Option.getD_some] at hrq
  obtain ⟨path, hpath⟩ := Merkle.verifyOpenings_query hv hi hrq
  exact ⟨saltRows, path, hsize, hpath⟩

/-- **Binding of the hiding commitment scheme.** Two queries of accepted hiding
openings under one root that address the same row of matrix `m` open the same
row of it, or the salted hasher collides. The salts are bound as well (they are
entries of the certified tree), but only the rows are stated. -/
theorem hidingMmcs_binding [DecidableEq T] [DecidableEq D] {H : MerkleHasher (ZkEntry T) D}
    {root : D} {dims : Array Dimensions} {indices indices' : Array Nat}
    {openedRows openedRows' : Array (Array (Array T))} {proof proof' : HidingProof D}
    (h : (hidingMmcs H).verifyMultiBatch root dims indices openedRows proof = true)
    (h' : (hidingMmcs H).verifyMultiBatch root dims indices' openedRows' proof' = true)
    {q q' index index' : Nat} {opened opened' : Array (Array T)}
    (hi : indices[q]? = some index) (ho : openedRows[q]? = some opened)
    (hi' : indices'[q']? = some index') (ho' : openedRows'[q']? = some opened')
    {m : Nat} {d : Dimensions} (hd : dims[m]? = some d)
    (hrow : index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)
      = index' >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) :
    opened[m]? = opened'[m]? ∨ H.Collides := by
  obtain ⟨s, p, hs, hv⟩ := hidingMmcs_query h hi ho
  obtain ⟨s', p', hs', hv'⟩ := hidingMmcs_query h' hi' ho'
  have hm : m < dims.size := (Array.getElem?_eq_some_iff.mp hd).1
  have hrow' : index >>> (Merkle.maxLogHeight (augmentDims dims).toList - d.logHeight)
      = index' >>> (Merkle.maxLogHeight (augmentDims dims).toList - d.logHeight) := by
    rw [maxLogHeight_augmentDims]; exact hrow
  rcases Merkle.verifyOpening_binding hv hv' (augmentDims_getElem? hd) hrow' with e | e
  · left
    rw [Array.getElem?_append_left (by simp only [Array.size_map, hs]; exact hm),
      Array.getElem?_append_left (by simp only [Array.size_map, hs']; exact hm),
      Array.getElem?_map, Array.getElem?_map] at e
    exact option_map_val_inj e
  · exact .inr e

end CertiFri.P3
