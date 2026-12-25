import Mathlib.Data.Finset.Sort
import Cryptix.CertiFRI.P3.Pruned
import CryptixProofs.CertiFRI.Exec.HonestMmcs

/-!
# Completeness of Plonky3's pruned Merkle multi-openings

`Cryptix.CertiFRI.P3.Pruned` restores one authentication path per query from a pruned
multi-opening (`restorePaths`) and checks the paths with the certified
`Merkle.verifyOpenings` (`prunedMmcs`). This file proves the converse of
`prunedMmcs_accepts`: the honest pruned proof of a tree is accepted.

* `prunedProofOf H ms indices`: the siblings an honest prover sends for the
  tree over `ms` at `indices`. It runs the walk of `Pruned.walk` on the indices
  alone: the frontier of the leaf layer is the set of distinct indices in
  ascending order; at each level the frontier is climbed in ascending order, a
  node whose sibling is not in the frontier contributes the tree's digest of
  that sibling (`Pruned.missingSiblings`), and the next frontier is the set of
  parents (`Pruned.parentIndices`). The digests are listed leaf level first.
* `restorePaths_tree`: from the rows of the tree at `indices` and that proof,
  `restorePaths` restores exactly the tree's paths `indices.map (pathAt H ms)`,
  for any order of the indices, repeated indices, and no index at all.
* `prunedMmcs_verifyMultiBatch_tree`: the scheme accepts the rows of the tree at
  indices of the tallest matrix, under the root, with the honest proof.
* `HonestMmcs.pruned H`: the scheme with its honest prover, as the structure
  the completeness theorems of the opening proof take.

## The invariant of the walk

Every node of a frontier of the layer of log-height `g`, as the verifier's walk
computes it, has the digest of the tree's node at its index; its rows are the
rows of the tree at some queried index below it; and each entry of its `below`
list is a queried index below it with the first `top - g` siblings of its tree
path, latest first (`Good`). The verifier's frontier has the same indices as
the prover's, so the verifier takes from the proof exactly the digests the
prover put there, in the same order, and the proof is consumed exactly.

## Assumptions

None on the hash functions. The batch must not be empty, which `restorePaths`
requires; the conditions on the widths of the rows and on the range of the
indices are those of `Merkle.verifyOpenings_tree`, and the restoration itself
does not need them.

## Not covered

As for `prunedMmcs`: a cap of several digests (cap height above zero) and
compression of more than two digests. No program that builds the tree or the
proof is certified: both are mathematical functions of the matrices.
-/

namespace Cryptix.CertiFRI.P3

open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt pathAt)

variable {T D : Type}

namespace Pruned

/-- The siblings that one level of the walk takes from the proof, for a frontier
given by its indices in ascending order: two nodes with the same parent need
nothing, any other node needs the digest `sibling (j ^^^ 1)` of its sibling. -/
def missingSiblings (sibling : ℕ → D) : List ℕ → List D
  | [] => []
  | [j] => [sibling (j ^^^ 1)]
  | j :: k :: rest =>
    if j / 2 = k / 2 then missingSiblings sibling rest
    else sibling (j ^^^ 1) :: missingSiblings sibling (k :: rest)

/-- The frontier of the layer above a frontier given by its indices in
ascending order: the parents, in ascending order, each once. -/
def parentIndices : List ℕ → List ℕ
  | [] => []
  | [j] => [j / 2]
  | j :: k :: rest =>
    if j / 2 = k / 2 then j / 2 :: parentIndices rest else j / 2 :: parentIndices (k :: rest)

/-- The siblings that the walk takes from the proof from the frontier `frontier`
of the layer of log-height `h` of the tree over `ms` up to the root, leaf level
first. -/
def treeSiblings (H : MerkleHasher T D) (ms : List (Matrix T)) : ℕ → List ℕ → List D
  | 0, _ => []
  | h + 1, frontier =>
    missingSiblings (Merkle.node H ms (h + 1)) frontier
      ++ treeSiblings H ms h (parentIndices frontier)

end Pruned

/-- The honest pruned proof of the rows of the tree over `ms` at `indices`: the
siblings the verifier cannot compute, walking up from the distinct indices in
ascending order, leaf level first and by ascending node index within a level. -/
def prunedProofOf (H : MerkleHasher T D) (ms : List (Matrix T)) (indices : Array ℕ) :
    PrunedPaths D where
  siblingHashes :=
    (Pruned.treeSiblings H ms (Merkle.maxLogHeight (dimsOf ms).toList)
      (indices.toList.toFinset.sort (· ≤ ·))).toArray

namespace PrunedComplete

/-! ## Arithmetic of sibling indices -/

theorem xor_one_div_two (j : ℕ) : (j ^^^ 1) / 2 = j / 2 := by
  rw [Nat.xor_div_two, Nat.xor_zero]

theorem xor_one_mod_two (j : ℕ) : (j ^^^ 1) % 2 = 1 ↔ j % 2 ≠ 1 := by
  rw [Nat.xor_mod_two_eq_one]
  simp only [Nat.one_mod, iff_true]

/-- Of two indices with the same parent, the larger is the sibling of the
smaller. -/
theorem xor_one_of_pair {j k : ℕ} (hlt : j < k) (hpair : j / 2 = k / 2) : k = j ^^^ 1 := by
  have := xor_one_div_two j
  have := xor_one_mod_two j
  omega

/-- Of two indices with the same parent, the smaller is the sibling of the
larger. -/
theorem xor_one_of_pair' {j k : ℕ} (hlt : j < k) (hpair : j / 2 = k / 2) : j = k ^^^ 1 := by
  have := xor_one_div_two k
  have := xor_one_mod_two k
  omega

/-! ## Lemmas on lists -/

theorem eraseRepsBy_loop {α : Type} (r : α → α → Bool) :
    ∀ (a : α) (as acc : List α),
      List.eraseRepsBy.loop r a as acc = acc.reverse ++ List.eraseRepsBy r (a :: as)
  | a, [], acc => by simp [List.eraseRepsBy, List.eraseRepsBy.loop]
  | a, b :: as, acc => by
    simp only [List.eraseRepsBy, List.eraseRepsBy.loop]
    cases r a b
    · simp only
      rw [eraseRepsBy_loop r b as (a :: acc), eraseRepsBy_loop r b as [a]]
      simp
    · simp only
      rw [eraseRepsBy_loop r a as acc]
      rfl

theorem eraseRepsBy_cons_cons {α : Type} (r : α → α → Bool) (a b : α) (as : List α) :
    List.eraseRepsBy r (a :: b :: as) =
      if r a b then List.eraseRepsBy r (a :: as) else a :: List.eraseRepsBy r (b :: as) := by
  simp only [List.eraseRepsBy, List.eraseRepsBy.loop]
  cases r a b
  · simp [eraseRepsBy_loop]
  · rfl

/-- Erasing the repetitions of keys from a list sorted by key leaves a list
strictly sorted by key, made of elements of the list, with every key. -/
theorem eraseRepsBy_fst {β : Type} :
    ∀ l : List (ℕ × β), l.Pairwise (fun a b => a.1 ≤ b.1) →
      ((l.eraseRepsBy fun a b => a.1 == b.1).map Prod.fst).Pairwise (· < ·)
        ∧ (∀ x ∈ l.eraseRepsBy (fun a b => a.1 == b.1), x ∈ l)
        ∧ ∀ x ∈ l, ∃ y ∈ l.eraseRepsBy (fun a b => a.1 == b.1), y.1 = x.1
  | [], _ => by simp [List.eraseRepsBy]
  | [a], _ => by simp [List.eraseRepsBy, List.eraseRepsBy.loop]
  | a :: b :: as, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨ha, hbs⟩ := h
    have hab : a.1 ≤ b.1 := ha b List.mem_cons_self
    rw [eraseRepsBy_cons_cons]
    by_cases heq : a.1 = b.1
    · have hrab : (a.1 == b.1) = true := beq_iff_eq.mpr heq
      simp only [hrab, ↓reduceIte]
      have has : (a :: as).Pairwise (fun a b => a.1 ≤ b.1) :=
        List.pairwise_cons.mpr ⟨fun y hy => ha y (List.mem_cons_of_mem _ hy),
          (List.pairwise_cons.mp hbs).2⟩
      obtain ⟨ih1, ih2, ih3⟩ := eraseRepsBy_fst (a :: as) has
      refine ⟨ih1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp (ih2 x hx) with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ih3 x List.mem_cons_self
        · rcases List.mem_cons.mp hx with rfl | hx
          · obtain ⟨y, hy, hya⟩ := ih3 a List.mem_cons_self
            exact ⟨y, hy, hya.trans heq⟩
          · exact ih3 x (List.mem_cons_of_mem _ hx)
    · have hrab : (a.1 == b.1) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hrab, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih1, ih2, ih3⟩ := eraseRepsBy_fst (b :: as) hbs
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun k hk => ?_, ih1⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
        have hby : b.1 ≤ y.1 := by
          rcases List.mem_cons.mp (ih2 y hy) with rfl | hy'
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp hbs).1 y hy'
        omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih2 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hy, hyx⟩ := ih3 x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hyx⟩

/-- The parents of a strictly ascending frontier are strictly ascending, and
each is the parent of a node of the frontier. -/
theorem parentIndices_spec : ∀ fs : List ℕ, fs.Pairwise (· < ·) →
    (Pruned.parentIndices fs).Pairwise (· < ·) ∧ ∀ x ∈ Pruned.parentIndices fs, ∃ y ∈ fs, x = y / 2
  | [], _ => by simp [Pruned.parentIndices]
  | [j], _ => by simp [Pruned.parentIndices]
  | j :: k :: rest, h => by
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨⟨hjk, hjr⟩, hkr, hr⟩ := h
    by_cases hpair : j / 2 = k / 2
    · obtain ⟨ih1, ih2⟩ := parentIndices_spec rest hr
      simp only [Pruned.parentIndices, hpair, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, ih1⟩, fun x hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := ih2 x hx
        have := hkr y hy
        omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨k, by simp, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := ih2 x hx
          exact ⟨y, by simp [hy], rfl⟩
    · obtain ⟨ih1, ih2⟩ := parentIndices_spec (k :: rest) (List.pairwise_cons.mpr ⟨hkr, hr⟩)
      simp only [Pruned.parentIndices, hpair, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, ih1⟩, fun x hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := ih2 x hx
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hkr y hy
          omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨j, by simp, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := ih2 x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem lookup_of_mem {β : Type} :
    ∀ (l : List (ℕ × β)) (i : ℕ), (∃ p, (i, p) ∈ l) → ∃ p, l.lookup i = some p ∧ (i, p) ∈ l
  | [], _, ⟨_, h⟩ => absurd h List.not_mem_nil
  | (k, v) :: l, i, ⟨p, hp⟩ => by
    by_cases hik : i = k
    · subst hik
      exact ⟨v, by simp [List.lookup], List.mem_cons_self⟩
    · have hmem : (i, p) ∈ l := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd (Prod.mk.inj h).1 hik
        · exact h
      obtain ⟨q, hq, hmem'⟩ := lookup_of_mem l i ⟨p, hmem⟩
      refine ⟨q, ?_, List.mem_cons_of_mem _ hmem'⟩
      have hb : (i == k) = false := beq_eq_false_iff_ne.mpr hik
      simp only [List.lookup, hb, hq]

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_some f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-! ## The tree along the walk -/

variable (H : MerkleHasher T D) (ms : List (Matrix T))

/-- One level up: the index shifted by one more level is the parent's index. -/
theorem shift_succ {top g : ℕ} (hg : g < top) (i : ℕ) :
    i >>> (top - g) = (i >>> (top - (g + 1))) / 2 := by
  rw [show top - g = top - (g + 1) + 1 by omega, Nat.shiftRight_succ]

theorem parent_sibling (h j : ℕ) :
    Merkle.parent H j (Merkle.node H ms h j) (Merkle.node H ms h (j ^^^ 1)) =
      H.compress (Merkle.node H ms h (2 * (j / 2))) (Merkle.node H ms h (2 * (j / 2) + 1)) := by
  have hdiv := xor_one_div_two j
  have hmod := xor_one_mod_two j
  unfold Merkle.parent
  split
  · have hleft : 2 * (j / 2) = j := by omega
    have hright : 2 * (j / 2) + 1 = j ^^^ 1 := by omega
    rw [hright, hleft]
  · have hleft : 2 * (j / 2) = j ^^^ 1 := by omega
    have hright : 2 * (j / 2) + 1 = j := by omega
    rw [hright, hleft]

theorem inject_rowsAt (index h : ℕ) (digest : D) :
    Merkle.inject H (dimsOf ms).toList (rowsAt ms index).toList h digest =
      Merkle.Tree.injectAt H ms h
        (index >>> (Merkle.maxLogHeight (dimsOf ms).toList - h)) digest := by
  rw [Merkle.inject, Merkle.Tree.injectAt, Merkle.groupDigest, Merkle.hasHeight_dimsOf,
    Merkle.groupRows_rowsAt]

/-- The path of an index, up to the layer of log-height `g`, extends the path up
to the layer below by the sibling there. -/
theorem take_pathAt {g : ℕ} (hg : g < Merkle.maxLogHeight (dimsOf ms).toList) (i : ℕ) :
    (pathAt H ms i).take (Merkle.maxLogHeight (dimsOf ms).toList - g) =
      (pathAt H ms i).take (Merkle.maxLogHeight (dimsOf ms).toList - (g + 1))
        ++ [Merkle.node H ms (g + 1)
          ((i >>> (Merkle.maxLogHeight (dimsOf ms).toList - (g + 1))) ^^^ 1)] := by
  have hk : Merkle.maxLogHeight (dimsOf ms).toList - (g + 1)
      < Merkle.maxLogHeight (dimsOf ms).toList := by omega
  rw [show Merkle.maxLogHeight (dimsOf ms).toList - g
      = Merkle.maxLogHeight (dimsOf ms).toList - (g + 1) + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem (by rw [Merkle.length_pathAt]; exact hk),
    Merkle.getElem_pathAt _ _ _ _ hk,
    show Merkle.maxLogHeight (dimsOf ms).toList - (Merkle.maxLogHeight (dimsOf ms).toList - (g + 1))
      = g + 1 by omega]
  rfl

/-- A node of a frontier of the layer of log-height `g`, as the walk computes it
on the rows of the tree, agrees with the tree. -/
structure Good (g : ℕ) (n : Pruned.Node T D) : Prop where
  /-- The digest is the tree's node at the index. -/
  digest : n.digest = Merkle.node H ms g n.index
  /-- The rows are those of the tree at an index below the node. -/
  rows : ∃ i, n.rows = (rowsAt ms i).toList
    ∧ i >>> (Merkle.maxLogHeight (dimsOf ms).toList - g) = n.index
  /-- Each entry is an index below the node with the siblings of its path up to
  this layer, latest first. -/
  below : ∀ e ∈ n.below, e.1 >>> (Merkle.maxLogHeight (dimsOf ms).toList - g) = n.index
    ∧ e.2 = ((pathAt H ms e.1).take (Merkle.maxLogHeight (dimsOf ms).toList - g)).reverse

/-- The queried indices recorded below the nodes of a frontier. -/
def keys (nodes : List (Pruned.Node T D)) : List ℕ :=
  nodes.flatMap fun n => n.below.map Prod.fst

theorem keys_addSibling (s : D) :
    ∀ bs : List (ℕ × List D), (Pruned.addSibling s bs).map Prod.fst = bs.map Prod.fst
  | [] => rfl
  | (i, p) :: bs => by
    have ih := keys_addSibling s bs
    simp only [Pruned.addSibling, List.map_cons] at ih ⊢
    rw [ih]

variable {H ms}

theorem addSibling_good {g : ℕ} (hg : g < Merkle.maxLogHeight (dimsOf ms).toList)
    {m : Pruned.Node T D} (hm : Good H ms (g + 1) m) {s : D}
    (hs : s = Merkle.node H ms (g + 1) (m.index ^^^ 1)) :
    ∀ e ∈ Pruned.addSibling s m.below,
      e.1 >>> (Merkle.maxLogHeight (dimsOf ms).toList - g) = m.index / 2
        ∧ e.2 = ((pathAt H ms e.1).take (Merkle.maxLogHeight (dimsOf ms).toList - g)).reverse := by
  intro e he
  simp only [Pruned.addSibling, List.mem_map] at he
  obtain ⟨⟨i, p⟩, hmem, rfl⟩ := he
  obtain ⟨hi, hp⟩ := hm.below _ hmem
  dsimp only at hi hp ⊢
  refine ⟨by rw [shift_succ hg, hi], ?_⟩
  rw [take_pathAt H ms hg, hi, List.reverse_append, hp, hs]
  rfl

theorem good_parent {g : ℕ} (hg : g < Merkle.maxLogHeight (dimsOf ms).toList)
    {n : Pruned.Node T D} (hn : Good H ms (g + 1) n) {s : D}
    (hs : s = Merkle.node H ms (g + 1) (n.index ^^^ 1)) {bs : List (ℕ × List D)}
    (hbs : ∀ e ∈ bs, e.1 >>> (Merkle.maxLogHeight (dimsOf ms).toList - g) = n.index / 2
      ∧ e.2 = ((pathAt H ms e.1).take (Merkle.maxLogHeight (dimsOf ms).toList - g)).reverse) :
    Good H ms g (n.parent H (dimsOf ms).toList g s bs) where
  digest := by
    obtain ⟨i, hrows, hi⟩ := hn.rows
    show Merkle.inject H _ n.rows g (Merkle.parent H n.index n.digest s)
      = Merkle.node H ms g (n.index / 2)
    rw [hrows, inject_rowsAt, hn.digest, hs, parent_sibling, shift_succ hg, hi,
      Merkle.node_of_lt H hg]
  rows := by
    obtain ⟨i, hrows, hi⟩ := hn.rows
    exact ⟨i, hrows, by show _ = n.index / 2; rw [shift_succ hg, hi]⟩
  below := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact addSibling_good hg hn hs e he
    · exact hbs e he

/-! ## The walk -/

/-- One level of the walk on a frontier of the tree, with the siblings the
prover sends for it in front of the supplied digests, takes exactly those
siblings and gives the frontier above. -/
theorem ascend_tree {g : ℕ} (hg : g < Merkle.maxLogHeight (dimsOf ms).toList) :
    ∀ (nodes : List (Pruned.Node T D)), (∀ n ∈ nodes, Good H ms (g + 1) n) →
      (nodes.map (·.index)).Pairwise (· < ·) → ∀ rest : List D,
      ∃ parents, Pruned.ascend H (dimsOf ms).toList g nodes
          (Pruned.missingSiblings (Merkle.node H ms (g + 1)) (nodes.map (·.index)) ++ rest)
          = some (parents, rest)
        ∧ (∀ p ∈ parents, Good H ms g p)
        ∧ parents.map (·.index) = Pruned.parentIndices (nodes.map (·.index))
        ∧ keys parents = keys nodes
  | [], _, _, rest => ⟨[], by simp [Pruned.ascend, Pruned.missingSiblings], by simp,
      by simp [Pruned.parentIndices], rfl⟩
  | [n], hgood, _, rest => by
    have hn := hgood n List.mem_cons_self
    refine ⟨[n.parent H (dimsOf ms).toList g (Merkle.node H ms (g + 1) (n.index ^^^ 1)) []],
      ?_, ?_, ?_, ?_⟩
    · simp [Pruned.ascend, Pruned.missingSiblings]
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact good_parent hg hn rfl (by simp)
    · simp [Pruned.parentIndices, Pruned.Node.parent]
    · simp [keys, Pruned.Node.parent, keys_addSibling]
  | n :: m :: ns, hgood, hsorted, rest => by
    have hn := hgood n List.mem_cons_self
    have hm := hgood m (List.mem_cons_of_mem _ List.mem_cons_self)
    have hns : ∀ p ∈ ns, Good H ms (g + 1) p :=
      fun p hp => hgood p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsorted
    obtain ⟨⟨hnm, _⟩, hmns, hsns⟩ := hsorted
    by_cases hpair : n.index / 2 = m.index / 2
    · obtain ⟨parents, hasc, hpgood, hidx, hkeys⟩ := ascend_tree hg ns hns hsns rest
      have hmx : m.index = n.index ^^^ 1 := xor_one_of_pair hnm hpair
      have hnx : n.index = m.index ^^^ 1 := xor_one_of_pair' hnm hpair
      refine ⟨n.parent H (dimsOf ms).toList g m.digest (Pruned.addSibling n.digest m.below)
        :: parents, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, Pruned.missingSiblings,
          ite_eq_left_of_eq_true _ _ (eq_true hpair), Pruned.ascend.eq_def]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpair), hasc]
        rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · refine good_parent hg hn (hm.digest.trans (by rw [hmx])) fun e he => ?_
          rw [hpair]
          exact addSibling_good hg hm (hn.digest.trans (by rw [← hnx])) e he
        · exact hpgood p hp
      · rw [List.map_cons, List.map_cons, List.map_cons, Pruned.parentIndices,
          ite_eq_left_of_eq_true _ _ (eq_true hpair),
          hidx]
        rfl
      · simp only [keys, List.flatMap_cons, Pruned.Node.parent, List.map_append,
          keys_addSibling, List.append_assoc] at hkeys ⊢
        rw [hkeys]
    · obtain ⟨parents, hasc, hpgood, hidx, hkeys⟩ := ascend_tree hg (m :: ns)
        (fun p hp => hgood p (List.mem_cons_of_mem _ hp))
        (by simpa only [List.map_cons, List.pairwise_cons] using And.intro hmns hsns) rest
      refine ⟨n.parent H (dimsOf ms).toList g (Merkle.node H ms (g + 1) (n.index ^^^ 1)) []
        :: parents, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons] at hasc
        rw [List.map_cons, List.map_cons, Pruned.missingSiblings,
          ite_eq_right_of_eq_false _ _ (eq_false hpair), List.cons_append, Pruned.ascend.eq_def]
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hpair)]
        rw [hasc]
        rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact good_parent hg hn rfl (by simp)
        · exact hpgood p hp
      · simp only [List.map_cons] at hidx
        rw [List.map_cons, List.map_cons, List.map_cons, Pruned.parentIndices,
          ite_eq_right_of_eq_false _ _ (eq_false hpair),
          hidx]
        rfl
      · simp only [keys, List.flatMap_cons, Pruned.Node.parent,
          keys_addSibling, List.append_nil] at hkeys ⊢
        rw [hkeys]

/-- The walk on a frontier of the tree, with the siblings the prover sends from
it in front of the supplied digests, takes exactly those siblings and reaches
the root layer. -/
theorem walk_tree : ∀ g, g ≤ Merkle.maxLogHeight (dimsOf ms).toList →
    ∀ nodes : List (Pruned.Node T D), (∀ n ∈ nodes, Good H ms g n) →
      (nodes.map (·.index)).Pairwise (· < ·) → ∀ rest : List D,
      ∃ final, Pruned.walk H (dimsOf ms).toList g nodes
          (Pruned.treeSiblings H ms g (nodes.map (·.index)) ++ rest) = some (final, rest)
        ∧ (∀ n ∈ final, Good H ms 0 n) ∧ keys final = keys nodes
  | 0, _, nodes, hgood, _, rest =>
    ⟨nodes, by simp [Pruned.walk, Pruned.treeSiblings], hgood, rfl⟩
  | g + 1, hg, nodes, hgood, hsorted, rest => by
    obtain ⟨parents, hasc, hpgood, hidx, hkeys⟩ := ascend_tree (g := g) (by omega) nodes hgood
      hsorted (Pruned.treeSiblings H ms g (Pruned.parentIndices (nodes.map (·.index))) ++ rest)
    have hpsorted : (parents.map (·.index)).Pairwise (· < ·) :=
      hidx ▸ (parentIndices_spec _ hsorted).1
    obtain ⟨final, hwalk, hfgood, hfkeys⟩ := walk_tree g (by omega) parents hpgood hpsorted rest
    refine ⟨final, ?_, hfgood, hfkeys.trans hkeys⟩
    rw [Pruned.treeSiblings, List.append_assoc, Pruned.walk, hasc, ← hidx]
    exact hwalk

/-! ## The leaves -/

theorem queries_eq (indices : Array ℕ) :
    indices.toList.zip ((indices.map (rowsAt ms)).toList.map (·.toList))
      = indices.toList.map fun i => (i, (rowsAt ms i).toList) := by
  rw [Array.toList_map, List.map_map]
  induction indices.toList with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih, Function.comp]

/-- The leaves of the walk on the rows of the tree agree with the tree, are
the distinct indices in ascending order, and record every index. -/
theorem leaves_tree (indices : Array ℕ) {leaves : List (Pruned.Node T D)}
    (hl : Pruned.leaves H (dimsOf ms).toList (Merkle.maxLogHeight (dimsOf ms).toList)
      (indices.toList.map fun i => (i, (rowsAt ms i).toList)) = leaves) :
    (∀ n ∈ leaves, Good H ms (Merkle.maxLogHeight (dimsOf ms).toList) n)
      ∧ leaves.map (·.index) = indices.toList.toFinset.sort (· ≤ ·)
      ∧ ∀ i ∈ indices, i ∈ keys leaves := by
  subst hl
  simp only [Pruned.leaves]
  set S := (indices.toList.map fun i => (i, (rowsAt ms i).toList)).mergeSort
    fun a b => decide (a.1 ≤ b.1) with hS
  have hq : ∀ q ∈ S, q.2 = (rowsAt ms q.1).toList ∧ q.1 ∈ indices.toList := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hq)
    exact ⟨rfl, hi⟩
  have hsorted : S.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := List.pairwise_mergeSort
      (le := fun a b : ℕ × List (Array T) => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (indices.toList.map fun i => (i, (rowsAt ms i).toList))
    simpa only [decide_eq_true_eq] using this
  obtain ⟨hE1, hE2, hE3⟩ := eraseRepsBy_fst S hsorted
  set E := S.eraseRepsBy fun a b => a.1 == b.1 with hE
  have hmem : ∀ a, a ∈ E.map Prod.fst ↔ a ∈ indices.toList := by
    intro a
    constructor
    · intro ha
      obtain ⟨q, hqE, rfl⟩ := List.mem_map.mp ha
      exact (hq q (hE2 q hqE)).2
    · intro ha
      have hS' : (a, (rowsAt ms a).toList) ∈ S :=
        List.mem_mergeSort.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
      obtain ⟨y, hy, hya⟩ := hE3 _ hS'
      exact List.mem_map.mpr ⟨y, hy, hya⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨⟨i, rs⟩, hqE, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hrs, _⟩ := hq _ (hE2 _ hqE)
    dsimp only at hrs ⊢
    subst hrs
    refine ⟨?_, ⟨i, rfl, by rw [Nat.sub_self, Nat.shiftRight_zero]⟩, ?_⟩
    · show Merkle.groupDigest H _ _ _ = _
      rw [Merkle.groupDigest, Merkle.groupRows_rowsAt, Nat.sub_self, Nat.shiftRight_zero,
        Merkle.node_top]
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      simp
  · rw [List.map_map]
    show E.map Prod.fst = _
    exact List.Pairwise.eq_of_mem_iff hE1 (Finset.sortedLT_sort _).pairwise fun a => by
      rw [hmem, Finset.mem_sort, List.mem_toFinset]
  · intro i hi
    obtain ⟨y, hy, hyi⟩ := List.mem_map.mp ((hmem i).mpr (Array.mem_toList_iff.mpr hi))
    simp only [keys, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨y, hy, rfl⟩, (y.1, []), List.mem_singleton_self _, hyi⟩

end PrunedComplete

/-! ## Restoration and acceptance -/

open PrunedComplete in
/-- **The honest proof restores the paths of the tree.** From the rows of the
tree at `indices` and the honest pruned proof, `restorePaths` restores the path
of the tree at every index. -/
theorem restorePaths_tree (H : MerkleHasher T D) {ms : List (Matrix T)} (hne : ms ≠ [])
    (indices : Array ℕ) :
    restorePaths H (dimsOf ms) indices (indices.map (rowsAt ms)) (prunedProofOf H ms indices)
      = some (indices.map (pathAt H ms)) := by
  obtain ⟨hgood, hidx, hcover⟩ := leaves_tree (H := H) (ms := ms) indices rfl
  have hsorted : ((Pruned.leaves H (dimsOf ms).toList (Merkle.maxLogHeight (dimsOf ms).toList)
      (indices.toList.map fun i => (i, (rowsAt ms i).toList))).map (·.index)).Pairwise
        (· < ·) := by
    rw [hidx]
    exact (Finset.sortedLT_sort _).pairwise
  obtain ⟨final, hwalk, hfgood, hfkeys⟩ := walk_tree _ (Nat.le_refl _) _ hgood hsorted []
  rw [hidx, List.append_nil] at hwalk
  have hdims : (dimsOf ms).isEmpty = false := by
    cases ms with
    | nil => exact absurd rfl hne
    | cons M ms => rfl
  unfold restorePaths
  simp only [hdims, Array.size_map, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, queries_eq, prunedProofOf, List.toList_toArray]
  rw [hwalk]
  simp only
  rw [Array.mapM_eq_mapM_toList, mapM_some _ (pathAt H ms)]
  · apply congrArg some
    apply Array.ext'
    simp
  intro i hi
  have hkey : i ∈ keys final := hfkeys ▸ hcover i (Array.mem_toList_iff.mp hi)
  simp only [keys, List.mem_flatMap, List.mem_map] at hkey
  obtain ⟨n, hn, ⟨_, p⟩, hp, rfl⟩ := hkey
  obtain ⟨q, hlookup, hq⟩ := lookup_of_mem (final.flatMap (·.below)) _
    ⟨p, List.mem_flatMap.mpr ⟨n, hn, hp⟩⟩
  obtain ⟨n', hn', hq'⟩ := List.mem_flatMap.mp hq
  have hpath : q = _ := ((hfgood n' hn').below _ hq').2
  rw [hlookup, Option.map_some]
  simp only [hpath, Nat.sub_zero, List.reverse_reverse]
  rw [List.take_of_length_le (by rw [Merkle.length_pathAt])]

/-- **Completeness of the pruned multi-openings.** The scheme with Plonky3's
pruned proofs accepts, under the root of the tree, the rows of the tree at any
indices of the tallest matrix with the honest pruned proof. Repeated indices,
indices in any order and an empty array of indices are all accepted. -/
theorem prunedMmcs_verifyMultiBatch_tree [DecidableEq D] (H : MerkleHasher T D)
    {ms : List (Merkle.Matrix T)} (hne : ms ≠ [])
    (hwidth : ∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) (indices : Array ℕ)
    (hindices : ∀ i ∈ indices, i < 2 ^ Merkle.maxLogHeight (Merkle.dimsOf ms).toList) :
    (prunedMmcs H).verifyMultiBatch (Merkle.root H ms) (Merkle.dimsOf ms) indices
      (indices.map (Merkle.rowsAt ms)) (prunedProofOf H ms indices) = true := by
  show (match restorePaths H (dimsOf ms) indices (indices.map (rowsAt ms))
      (prunedProofOf H ms indices) with
    | some paths => Merkle.verifyOpenings H (Merkle.root H ms) (dimsOf ms) indices
        (indices.map (rowsAt ms)) paths
    | none => false) = true
  rw [restorePaths_tree H hne indices]
  exact Merkle.verifyOpenings_tree H hne hwidth indices hindices

end Cryptix.CertiFRI.P3

namespace Cryptix.CertiFRI.Exec

/-- The Merkle scheme with Plonky3's pruned multi-proofs: the root of the tree,
and the honest pruned proof of the indices. -/
def HonestMmcs.pruned {T D : Type} [DecidableEq D] (H : MerkleHasher T D) :
    HonestMmcs (P3.prunedMmcs H) where
  commit := Merkle.root H
  prove := P3.prunedProofOf H
  accepts _ hne hwidth indices hindices :=
    P3.prunedMmcs_verifyMultiBatch_tree H hne hwidth indices hindices

/-- The commitment of the pruned scheme is the root of the tree. -/
@[simp]
theorem HonestMmcs.pruned_commit {T D : Type} [DecidableEq D] (H : MerkleHasher T D) :
    (HonestMmcs.pruned H).commit = Merkle.root H :=
  rfl

end Cryptix.CertiFRI.Exec
