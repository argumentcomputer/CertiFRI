import Cryptix.CertiFRI.P3.VerifyBytesZk
import CryptixProofs.CertiFRI.P3.ByteOracle
import CryptixProofs.CertiFRI.Merkle.Tree
import CryptixProofs.CertiFRI.Exec.Stark.HidingMmcs

/-!
# Salted mixed-height Merkle commitments through the byte oracle

The honest side of `hidingMmcs (prunedMmcs H)`, the commitment scheme of every matrix group of a
hiding (`v6-zk`) proof, with every keyed BLAKE3 evaluation a query of the byte oracle `ByteAns`.

## The salted tree

A salted commitment to a nonempty list of matrices `ms` (rows of `T`) with the salt tape
`salt : ℕ → ℕ → Salt` (salt of row `j` of the height group `h`) is the Merkle tree of
`Cryptix.CertiFRI.Merkle` over `saltedMats ms salt`: the matrices of `ms` with entries `Sum.inl`, followed
by one matrix of width one per height group of `ms`, tallest first, whose row `j` is
`#[Sum.inr (salt h j)]`. Since `Merkle.groupRows` concatenates the rows of one height in batch
order, a leaf (or injected node) of height `h` hashes the rows of the matrices of that height
followed by their salt, as `hidingMmcs` requires.

* `nodeFromO`, `nodeO`, `rootO`: the nodes and the root of the tree over any matrices of
  `T ⊕ Salt`, every leaf hash `leafInput sep (enc row)` and every compression
  `nodeInput sep a b` a query of the oracle. Against a fixed oracle `G` they compute the nodes of
  `Merkle.node` for `saltedHasherOf sep enc G` (`run_nodeFromO`, `run_nodeO`, `run_rootO`); at
  `enc = saltedEntriesBytes` (resp. `saltedExt3EntriesBytes`) that hasher is the one of
  `zkInputMmcsOf sep G` (resp. `zkFriMmcsOf sep G`).

## The opening

* `siblingPositions top frontier`: the nodes, leaf level first and by ascending index within a
  level, whose digests the pruned verifier takes from the proof, for the queried leaves
  `frontier` (in ascending order, each once). Two nodes of a frontier with the same parent need
  nothing; any other node needs its sibling `j ^^^ 1`.
* `prunedProofOf H ms indices`: the digests of those nodes, as `PrunedPaths`.
* `saltSalts ms salt indices`: the salts of `HidingMultiProof`: for each height group, tallest
  first, the salt of every distinct node above a queried index.
* `hidingProofOf`, and its oracle form `hidingProofO` (`run_hidingProofO`).

## Completeness

* `PrunedComplete`: Plonky3's pruned scheme accepts the rows of the tree at queried indices with
  `prunedProofOf`. Stated here; it is `prunedMmcs_verifyMultiBatch_tree` of the completeness
  development (`P3/PrunedComplete.lean`), whose `prunedProofOf` lists the same digests
  (`treeSiblings H ms (h + 1) fr = (missingIdx fr).map (node H ms (h + 1)) ++ …`).
* `hidingMmcs_verifyMultiBatch_salted` (proved from `PrunedComplete`): the salted scheme accepts,
  under the root of the tree over `saltedMats ms salt`, the rows of `ms` at the queried indices
  with `hidingProofOf`.
-/

namespace Cryptix.CertiFRI.Zk.HidingProver

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec.Stark (maxLogHeight_append_saltDims)

/-! ## Salted matrices -/

section Salted

variable {T : Type}

/-- The salt tape of one tree: the salt of row `j` of the height group of log-height `h`. -/
abbrev SaltTape : Type := ℕ → ℕ → Wire.Salt

/-- A matrix with its entries as left entries. -/
def liftMatrix (M : Matrix T) : Matrix (T ⊕ Wire.Salt) :=
  { logHeight := M.logHeight, width := M.width, row := fun i => (M.row i).map Sum.inl }

/-- The salt matrix of the height group of log-height `h`: width one, row `j` the salt of row
`j`. -/
def saltMatrix (salt : SaltTape) (h : ℕ) : Matrix (T ⊕ Wire.Salt) :=
  { logHeight := h, width := 1, row := fun j => #[Sum.inr (salt h j)] }

/-- **The matrices of a salted tree**: the matrices of `ms` with left entries, then one salt
matrix per height group of `ms`, tallest first. -/
def saltedMats (ms : List (Matrix T)) (salt : SaltTape) : List (Matrix (T ⊕ Wire.Salt)) :=
  ms.map liftMatrix ++ (saltGroups (dimsOf ms).toList).map (saltMatrix salt)

/-- The dimensions of a salted tree are those of `ms` followed by those of the salt matrices. -/
theorem dimsOf_saltedMats (ms : List (Matrix T)) (salt : SaltTape) :
    dimsOf (saltedMats ms salt) = dimsOf ms ++
      ((saltGroups (dimsOf ms).toList).map fun h =>
        ({ width := 1, logHeight := h } : Dimensions)).toArray := by
  simp only [dimsOf, saltedMats, List.map_append, List.map_map, Function.comp_def, liftMatrix,
    saltMatrix, List.append_toArray]

/-- The salted tree has the depth of the tree of `ms`. -/
theorem maxLogHeight_saltedMats (ms : List (Matrix T)) (salt : SaltTape) :
    Merkle.maxLogHeight (dimsOf (saltedMats ms salt)).toList =
      Merkle.maxLogHeight (dimsOf ms).toList := by
  rw [dimsOf_saltedMats]
  exact maxLogHeight_append_saltDims 1 (dimsOf ms)

/-- The rows of a salted tree have the widths of their matrices when those of `ms` do. -/
theorem width_saltedMats {ms : List (Matrix T)} {salt : SaltTape}
    (hwidth : ∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) :
    ∀ M ∈ saltedMats ms salt, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width := by
  intro M hM i hi
  rcases List.mem_append.mp hM with h | h
  · obtain ⟨M', hM', rfl⟩ := List.mem_map.mp h
    simp only [liftMatrix, Array.size_map]
    exact hwidth M' hM' i hi
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl

theorem saltedMats_ne_nil {ms : List (Matrix T)} (hne : ms ≠ []) (salt : SaltTape) :
    saltedMats ms salt ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [saltedMats, List.length_append, List.length_map, List.length_nil] at this
  exact hne (List.length_eq_zero_iff.mp (by omega))

end Salted

/-! ## The tree through the oracle -/

section Oracle

variable {R : Type}

/-- The salted hasher with keyed BLAKE3 answered by `G`, rows encoded by `enc`: a leaf is `G` at
the leaf input of its bytes, two digests are compressed by `G` at the node input. -/
def saltedHasherOf (sep : DomainSep) (enc : Array R → ByteArray)
    (G : DomainSep.KeyedInput → Digest) : MerkleHasher R Digest where
  hashRows row := G (sep.leafInput (enc row))
  compress a b := G (sep.nodeInput a b)

theorem zkBaseHasherOf_eq (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    zkBaseHasherOf sep G = saltedHasherOf sep saltedEntriesBytes G := rfl

theorem zkExt3HasherOf_eq (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    zkExt3HasherOf sep G = saltedHasherOf sep saltedExt3EntriesBytes G := rfl

/-- The hash of a leaf row, a query of the oracle. -/
def hashRowsO (sep : DomainSep) (enc : Array R → ByteArray) (row : Array R) :
    OracleComp ByteAns Digest :=
  OracleComp.query (sep.leafInput (enc row))

/-- The compression of two digests, a query of the oracle. -/
def compressO (sep : DomainSep) (a b : Digest) : OracleComp ByteAns Digest :=
  OracleComp.query (sep.nodeInput a b)

/-- `Merkle.Tree.injectAt` through the oracle. -/
def injectAtO (sep : DomainSep) (enc : Array R → ByteArray) (ms : List (Matrix R)) (h j : ℕ)
    (digest : Digest) : OracleComp ByteAns Digest :=
  if ms.any fun M => M.logHeight = h then
    (hashRowsO sep enc (Merkle.Tree.groupAt ms h j).toArray).bind fun r => compressO sep digest r
  else .pure digest

/-- `Merkle.Tree.nodeFrom` through the oracle: node `j` of the layer with `2 ^ h` nodes, in a
tree whose leaves are `dist` layers above it. -/
def nodeFromO (sep : DomainSep) (enc : Array R → ByteArray) (ms : List (Matrix R)) :
    ℕ → ℕ → ℕ → OracleComp ByteAns Digest
  | 0, h, j => hashRowsO sep enc (Merkle.Tree.groupAt ms h j).toArray
  | dist + 1, h, j =>
    (nodeFromO sep enc ms dist (h + 1) (2 * j)).bind fun a =>
      (nodeFromO sep enc ms dist (h + 1) (2 * j + 1)).bind fun b =>
        (compressO sep a b).bind fun c => injectAtO sep enc ms h j c

/-- `Merkle.node` through the oracle. -/
def nodeO (sep : DomainSep) (enc : Array R → ByteArray) (ms : List (Matrix R)) (h j : ℕ) :
    OracleComp ByteAns Digest :=
  nodeFromO sep enc ms (Merkle.maxLogHeight (dimsOf ms).toList - h) h j

/-- `Merkle.root` through the oracle. -/
def rootO (sep : DomainSep) (enc : Array R → ByteArray) (ms : List (Matrix R)) :
    OracleComp ByteAns Digest :=
  nodeO sep enc ms 0 0

variable (sep : DomainSep) (enc : Array R → ByteArray) (G : DomainSep.KeyedInput → Digest)

theorem run_injectAtO (ms : List (Matrix R)) (h j : ℕ) (digest : Digest) :
    (injectAtO sep enc ms h j digest).run G =
      Merkle.Tree.injectAt (saltedHasherOf sep enc G) ms h j digest := by
  unfold injectAtO Merkle.Tree.injectAt
  split_ifs <;> rfl

theorem run_nodeFromO (ms : List (Matrix R)) :
    ∀ dist h j, (nodeFromO sep enc ms dist h j).run G =
      Merkle.Tree.nodeFrom (saltedHasherOf sep enc G) ms dist h j
  | 0, _, _ => rfl
  | dist + 1, h, j => by
    simp only [nodeFromO, OracleComp.run_bind, run_nodeFromO ms dist, run_injectAtO,
      Merkle.Tree.nodeFrom]
    rfl

theorem run_nodeO (ms : List (Matrix R)) (h j : ℕ) :
    (nodeO sep enc ms h j).run G = Merkle.node (saltedHasherOf sep enc G) ms h j :=
  run_nodeFromO sep enc G ms _ h j

theorem run_rootO (ms : List (Matrix R)) :
    (rootO sep enc ms).run G = Merkle.root (saltedHasherOf sep enc G) ms :=
  run_nodeO sep enc G ms 0 0

end Oracle

/-! ## Mapping through the oracle -/

section MapO

variable {α β : Type}

/-- Run `f` on every element of a list, in order, and collect the results. -/
def mapO (f : α → OracleComp ByteAns β) : List α → OracleComp ByteAns (List β)
  | [] => .pure []
  | a :: as => (f a).bind fun b => (mapO f as).bind fun bs => .pure (b :: bs)

theorem run_mapO (G : DomainSep.KeyedInput → Digest) (f : α → OracleComp ByteAns β) :
    ∀ l : List α, (mapO f l).run G = l.map fun a => (f a).run G
  | [] => rfl
  | a :: as => by simp only [mapO, OracleComp.run_bind, run_mapO G f as, OracleComp.run_pure,
      List.map_cons]

end MapO

/-! ## The pruned opening -/

section Pruned

/-- The sibling indices one level of the pruned walk takes from the proof, for a frontier in
ascending order: none for two nodes with the same parent, `j ^^^ 1` for any other node `j`. -/
def missingIdx : List ℕ → List ℕ
  | [] => []
  | [j] => [j ^^^ 1]
  | j :: k :: rest => if j / 2 = k / 2 then missingIdx rest else (j ^^^ 1) :: missingIdx (k :: rest)

/-- The frontier of the layer above a frontier in ascending order: the parents, each once. -/
def parentIndices : List ℕ → List ℕ
  | [] => []
  | [j] => [j / 2]
  | j :: k :: rest =>
    if j / 2 = k / 2 then j / 2 :: parentIndices rest else j / 2 :: parentIndices (k :: rest)

/-- The nodes `(log-height, index)` whose digests the pruned walk takes from the proof, from the
frontier of the layer of log-height `h` up to the root, leaf level first. -/
def siblingPositions : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | h + 1, frontier =>
    (missingIdx frontier).map (fun j => (h + 1, j)) ++ siblingPositions h (parentIndices frontier)

/-- The queried leaves: the distinct indices, in ascending order. -/
def frontierOf (indices : Array ℕ) : List ℕ :=
  indices.toList.toFinset.sort (· ≤ ·)

variable {T D : Type}

/-- **The honest pruned proof** of the rows of the tree over `ms` at `indices`. -/
def prunedProofOf (H : MerkleHasher T D) (ms : List (Matrix T)) (indices : Array ℕ) :
    PrunedPaths D :=
  ⟨((siblingPositions (Merkle.maxLogHeight (dimsOf ms).toList) (frontierOf indices)).map
    fun p => Merkle.node H ms p.1 p.2).toArray⟩

/-- **Completeness of Plonky3's pruned multi-openings** for the honest proof `prunedProofOf`
(`prunedMmcs_verifyMultiBatch_tree` of the completeness development). -/
def PrunedComplete : Prop :=
  ∀ (T : Type) (H : MerkleHasher T Digest) (ms : List (Matrix T)), ms ≠ [] →
    (∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) →
    ∀ indices : Array ℕ, (∀ i ∈ indices, i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList) →
      (prunedMmcs H).verifyMultiBatch (Merkle.root H ms) (dimsOf ms) indices
        (indices.map (rowsAt ms)) (prunedProofOf H ms indices) = true

end Pruned

/-! ## The salted opening -/

section SaltedOpening

variable {T : Type}

/-- The salts of a hiding multi-proof: none without a query; otherwise, for each height group
`h` of `ms`, tallest first, the salt of every distinct node above a queried index at that
height, in ascending order of node. -/
def saltSalts (ms : List (Matrix T)) (salt : SaltTape) (indices : Array ℕ) :
    Array (Array Wire.Salt) :=
  if indices.isEmpty then #[]
  else
    ((saltGroups (dimsOf ms).toList).map fun h =>
      ((saltNodes (Merkle.maxLogHeight (dimsOf ms).toList - h) indices).map
        (salt h)).toArray).toArray

/-- **The honest hiding multi-proof** of the rows of `ms` at `indices`, for the salted tree of
`ms` and `salt` under the hasher `H`. -/
def hidingProofOf (H : MerkleHasher (T ⊕ Wire.Salt) Digest) (ms : List (Matrix T))
    (salt : SaltTape) (indices : Array ℕ) : HidingMultiProof Wire.Salt (PrunedPaths Digest) where
  salts := saltSalts ms salt indices
  pruned := prunedProofOf H (saltedMats ms salt) indices

/-- `prunedProofOf` through the oracle. -/
def prunedProofO (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix (T ⊕ Wire.Salt))) (indices : Array ℕ) :
    OracleComp ByteAns (PrunedPaths Digest) :=
  (mapO (fun p => nodeO sep enc ms p.1 p.2)
    (siblingPositions (Merkle.maxLogHeight (dimsOf ms).toList) (frontierOf indices))).bind
    fun ds => .pure ⟨ds.toArray⟩

/-- `hidingProofOf` through the oracle. -/
def hidingProofO (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) (indices : Array ℕ) :
    OracleComp ByteAns (HidingMultiProof Wire.Salt (PrunedPaths Digest)) :=
  (prunedProofO sep enc (saltedMats ms salt) indices).bind fun pr =>
    .pure { salts := saltSalts ms salt indices, pruned := pr }

/-- The commitment to `ms` with the salt tape `salt`, through the oracle. -/
def saltedCommitO (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) : OracleComp ByteAns Digest :=
  rootO sep enc (saltedMats ms salt)

variable (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
  (G : DomainSep.KeyedInput → Digest)

theorem run_prunedProofO (ms : List (Matrix (T ⊕ Wire.Salt))) (indices : Array ℕ) :
    (prunedProofO sep enc ms indices).run G =
      prunedProofOf (saltedHasherOf sep enc G) ms indices := by
  simp only [prunedProofO, OracleComp.run_bind, run_mapO, run_nodeO, OracleComp.run_pure,
    prunedProofOf]

theorem run_hidingProofO (ms : List (Matrix T)) (salt : SaltTape) (indices : Array ℕ) :
    (hidingProofO sep enc ms salt indices).run G =
      hidingProofOf (saltedHasherOf sep enc G) ms salt indices := by
  simp only [hidingProofO, OracleComp.run_bind, run_prunedProofO, OracleComp.run_pure,
    hidingProofOf]

theorem run_saltedCommitO (ms : List (Matrix T)) (salt : SaltTape) :
    (saltedCommitO sep enc ms salt).run G =
      Merkle.root (saltedHasherOf sep enc G) (saltedMats ms salt) :=
  run_rootO sep enc G _

end SaltedOpening

/-! ## Completeness of the salted scheme -/

section Complete

theorem mem_eraseRepsBy_loop {a : ℕ} :
    ∀ (b : ℕ) (l acc : List ℕ), (a ∈ b :: l ∨ a ∈ acc) →
      a ∈ List.eraseRepsBy.loop (fun x y => x == y) b l acc
  | b, [], acc, h => by
    simp only [List.eraseRepsBy.loop, List.mem_reverse, List.mem_cons]
    rcases h with h | h
    · exact Or.inl (List.mem_singleton.mp h)
    · exact Or.inr h
  | b, c :: l, acc, h => by
    unfold List.eraseRepsBy.loop
    by_cases hbc : b = c
    · subst hbc
      simp only [beq_self_eq_true]
      refine mem_eraseRepsBy_loop b l acc ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inl (List.mem_cons.mpr (Or.inl h))
          · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
    · have hf : (b == c) = false := by simpa using hbc
      simp only [hf]
      refine mem_eraseRepsBy_loop c l (b :: acc) ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_eraseRepsBy {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ∈ l.eraseRepsBy (· == ·)
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => mem_eraseRepsBy_loop b l [] (Or.inl h)

/-- A node above a queried index is among the salted nodes of its level. -/
theorem mem_saltNodes {indices : Array ℕ} {index : ℕ} (hi : index ∈ indices) (level : ℕ) :
    index >>> level ∈ saltNodes level indices := by
  unfold saltNodes
  refine mem_eraseRepsBy ?_
  rw [List.mem_mergeSort]
  exact List.mem_map.mpr ⟨index, Array.mem_toList_iff.mpr hi, rfl⟩

private theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_eq_some_map f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

private theorem mapM_zipIdx_eq {α β : Type} (f : α × ℕ → Option β) (g : α → β) :
    ∀ (l : List α) (n : ℕ), (∀ i (hi : i < l.length), f (l[i], n + i) = some (g l[i])) →
      (l.zipIdx n).mapM f = some (l.map g)
  | [], _, _ => rfl
  | a :: l, n, h => by
    have h0 : f (a, n) = some (g a) := h 0 (Nat.succ_pos _)
    have hrest := mapM_zipIdx_eq f g l (n + 1) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [show n + (i + 1) = n + 1 + i by omega] at this
      exact this
    show ((a, n) :: l.zipIdx (n + 1)).mapM f = _
    rw [List.mapM_cons, h0, hrest]
    rfl

private theorem all_zipIdx_eq_true {α : Type} (p : α × ℕ → Bool) :
    ∀ (l : List α) (n : ℕ), (∀ i (hi : i < l.length), p (l[i], n + i) = true) →
      (l.zipIdx n).all p = true
  | [], _, _ => rfl
  | a :: l, n, h => by
    have h0 : p (a, n) = true := h 0 (Nat.succ_pos _)
    have hrest := all_zipIdx_eq_true p l (n + 1) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [show n + (i + 1) = n + 1 + i by omega] at this
      exact this
    show ((a, n) :: l.zipIdx (n + 1)).all p = true
    rw [List.all_cons, h0, hrest]
    rfl

private theorem mapM_zip_map {α β γ : Type} (F : α × β → Option γ) (f : α → β) (g : α → γ) :
    ∀ l : List α, (∀ a ∈ l, F (a, f a) = some (g a)) → (l.zip (l.map f)).mapM F = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, h a List.mem_cons_self,
      mapM_zip_map F f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

variable {T : Type}

theorem isEmpty_eq_false_of_mem {indices : Array ℕ} {index : ℕ} (hi : index ∈ indices) :
    indices.isEmpty = false := by
  cases h : indices.isEmpty
  · rfl
  · exact absurd hi (by simp_all [Array.isEmpty_iff])

/-- The salts of the honest proof at a queried index are the salts of the salted tree there. -/
theorem saltRowsAt_saltSalts (ms : List (Matrix T)) (salt : SaltTape) {indices : Array ℕ}
    {index : ℕ} (hi : index ∈ indices) :
    saltRowsAt (T := T) (dimsOf ms).toList (saltSalts ms salt indices) indices index =
      some ((saltGroups (dimsOf ms).toList).map fun h =>
        #[Sum.inr (salt h (index >>> (Merkle.maxLogHeight (dimsOf ms).toList - h)))]) := by
  have hne := isEmpty_eq_false_of_mem hi
  unfold saltRowsAt
  dsimp only
  refine mapM_zipIdx_eq _ _ _ 0 fun i hi' => ?_
  rw [Nat.zero_add]
  have hmem := mem_saltNodes hi
    (Merkle.maxLogHeight (dimsOf ms).toList - (saltGroups (dimsOf ms).toList)[i])
  obtain ⟨pos, hpos⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hmem)
  obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hpos
  have hsalt : ((saltSalts ms salt indices)[i]?).bind (·[pos]?) =
      some (salt (saltGroups (dimsOf ms).toList)[i] (index >>>
        (Merkle.maxLogHeight (dimsOf ms).toList - (saltGroups (dimsOf ms).toList)[i]))) := by
    simp only [saltSalts, hne, Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray,
      List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.bind_some]
    rw [List.getElem?_eq_getElem hlt, hget]
    rfl
  rw [hpos]
  change ((saltSalts ms salt indices)[i]?.bind fun x => x[pos]?).bind
    (fun s => some #[Sum.inr s]) = _
  rw [hsalt]
  rfl

/-- The rows of the salted tree at a queried index are the rows of `ms` there, with left
entries, followed by the salt rows of the honest proof. -/
theorem rowsAt_saltedMats (ms : List (Matrix T)) (salt : SaltTape) (index : ℕ) :
    rowsAt (saltedMats ms salt) index =
      (rowsAt ms index).map (·.map Sum.inl) ++
        ((saltGroups (dimsOf ms).toList).map fun h =>
          (#[Sum.inr (salt h (index >>> (Merkle.maxLogHeight (dimsOf ms).toList - h)))] :
            Array (T ⊕ Wire.Salt))).toArray := by
  unfold rowsAt
  rw [maxLogHeight_saltedMats]
  simp only [saltedMats, List.map_append, List.map_map, Function.comp_def, liftMatrix,
    saltMatrix, List.map_toArray, List.append_toArray]

/-- **Completeness of the salted scheme**, from that of the pruned scheme: under the root of the
tree over `saltedMats ms salt`, the salted scheme accepts the rows of `ms` at indices of the
tallest matrix with the honest hiding proof. -/
theorem hidingMmcs_verifyMultiBatch_salted (hP : PrunedComplete)
    (H : MerkleHasher (T ⊕ Wire.Salt) Digest) {ms : List (Matrix T)} (hne : ms ≠ [])
    (hwidth : ∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) (salt : SaltTape)
    (indices : Array ℕ)
    (hindices : ∀ i ∈ indices, i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList) :
    (hidingMmcs (prunedMmcs H)).verifyMultiBatch (Merkle.root H (saltedMats ms salt))
      (dimsOf ms) indices (indices.map (rowsAt ms)) (hidingProofOf H ms salt indices) = true := by
  have hext : (indices.toList.zip (indices.map (rowsAt ms)).toList).mapM
      (fun x : ℕ × Array (Array T) => Option.map
        (fun salts => Array.map (fun x => Array.map Sum.inl x) x.2 ++ salts.toArray)
        (saltRowsAt (dimsOf ms).toList (saltSalts ms salt indices) indices x.1)) =
      some (indices.toList.map (rowsAt (saltedMats ms salt))) := by
    rw [Array.toList_map]
    refine mapM_zip_map _ _ _ _ fun a ha => ?_
    show Option.map _ (saltRowsAt (T := T) (dimsOf ms).toList (saltSalts ms salt indices)
      indices a) = _
    rw [saltRowsAt_saltSalts ms salt (Array.mem_toList_iff.mp ha), rowsAt_saltedMats]
    rfl
  have hroot := hP (T ⊕ Wire.Salt) H (saltedMats ms salt) (saltedMats_ne_nil hne salt)
    (width_saltedMats hwidth) indices (by rw [maxLogHeight_saltedMats]; exact hindices)
  rw [dimsOf_saltedMats] at hroot
  have hrows : (indices.toList.map (rowsAt (saltedMats ms salt))).toArray =
      indices.map (rowsAt (saltedMats ms salt)) := by
    apply Array.ext'
    first | rfl | simp
  unfold hidingMmcs
  dsimp only [hidingProofOf]
  rw [hext]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp
  · rw [Array.all_eq_true]
    intro q hq
    simp [Merkle.size_rowsAt]
  · simp only [saltSalts]
    cases h : indices.isEmpty <;> simp
  · refine all_zipIdx_eq_true _ _ 0 fun i hi => ?_
    simp only [Nat.zero_add, saltSalts]
    cases hemp : indices.isEmpty
    · simp [List.getElem?_eq_getElem hi]
    · have : indices = #[] := Array.isEmpty_iff.mp hemp
      subst this
      first | rfl | (simp [saltNodes]; try rfl)
  · rw [hrows]
    exact hroot

end Complete

end Cryptix.CertiFRI.Zk.HidingProver
