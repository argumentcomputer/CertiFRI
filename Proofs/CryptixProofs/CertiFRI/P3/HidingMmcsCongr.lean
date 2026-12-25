import CryptixProofs.CertiFRI.Exec.Stark.HidingRun

/-!
# The salted scheme reads its hasher only on salted leaves

`hidingMmcs (prunedMmcs H)` hashes, at every height of the tree, the rows of the matrices of that
height followed by one salt (`hidingMmcs`): every leaf it hashes is `xs.map Sum.inl ++ [Sum.inr s]`.
So two hashers that agree on such leaves, and compress alike, give the same scheme
(`hidingMmcs_prunedMmcs_congr`). The byte-level leaf hasher of the hiding verifier and the ideal
salted hasher agree on salted leaves only: the bytes of a leaf of base elements and salts do not
determine the leaf in general, but those of a salted leaf do (`DomainSep.saltedRowBytes_injective`).

## Main results

* `restorePaths_congr`, `verifyOpenings_congr`: the pruned restoration and the Merkle check under
  two hashers that compress alike and agree on the groups of every opened row list
  (`GroupsAgree`).
* `groupRows_salted`: the group of a height of the rows of a salted opening is the group of the
  opened rows, as left entries, followed by one salt.
* `hidingMmcs_prunedMmcs_congr`: **the salted pruned scheme depends on the hasher only through its
  salted leaves and its compression.**
-/

namespace Cryptix.CertiFRI.P3.HidingMmcsCongr

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark

/-! ## Hashers that agree on the groups of a row list -/

section Congr

variable {T D : Type} {H₁ H₂ : MerkleHasher T D} {dims : List Dimensions}

/-- Two hashers agree on the groups of the heights of `dims` of the row list `rows`. -/
def GroupsAgree (H₁ H₂ : MerkleHasher T D) (dims : List Dimensions) (rows : List (Array T)) :
    Prop :=
  ∀ h, Merkle.hasHeight dims h = true →
    Merkle.groupDigest H₁ dims rows h = Merkle.groupDigest H₂ dims rows h

variable (hc : H₁.compress = H₂.compress)
include hc

theorem inject_congr {rows : List (Array T)} (hg : GroupsAgree H₁ H₂ dims rows) (h : ℕ) (d : D) :
    Merkle.inject H₁ dims rows h d = Merkle.inject H₂ dims rows h d := by
  unfold Merkle.inject
  split_ifs with hh
  · rw [hc, hg h hh]
  · rfl

theorem parent_congr (i : ℕ) (d s : D) : Merkle.parent H₁ i d s = Merkle.parent H₂ i d s := by
  unfold Merkle.parent
  rw [hc]

theorem climb_congr {rows : List (Array T)} (hg : GroupsAgree H₁ H₂ dims rows) :
    ∀ (path : List D) (h index : ℕ) (digest : D),
      Merkle.climb H₁ dims rows h index digest path = Merkle.climb H₂ dims rows h index digest path
  | [], _, _, _ => rfl
  | s :: path, h, index, digest => by
    simp only [Merkle.climb]
    rw [parent_congr hc, inject_congr hc hg]
    exact climb_congr hg path _ _ _

theorem nodeParent_congr {node : Pruned.Node T D} (hg : GroupsAgree H₁ H₂ dims node.rows)
    (h : ℕ) (s : D) (b : List (ℕ × List D)) :
    node.parent H₁ dims h s b = node.parent H₂ dims h s b := by
  simp only [Pruned.Node.parent, parent_congr hc, inject_congr hc hg]

omit hc in
/-- The rows of the parents of a layer are rows of the layer. -/
theorem ascend_rows (H : MerkleHasher T D) (h : ℕ) :
    ∀ (nodes : List (Pruned.Node T D)) (supplied : List D) (ps : List (Pruned.Node T D) × List D),
      Pruned.ascend H dims h nodes supplied = some ps →
        ∀ n ∈ ps.1, ∃ m ∈ nodes, n.rows = m.rows := by
  intro nodes
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | ind k ih =>
    intro supplied ps hps n hn'
    match nodes, supplied with
    | [], supplied =>
      simp only [Pruned.ascend, Option.some.injEq] at hps
      subst hps
      simp at hn'
    | [node], [] => simp [Pruned.ascend] at hps
    | [node], s :: ss =>
      simp only [Pruned.ascend, Option.pure_def, Option.some.injEq] at hps
      subst hps
      simp only [List.mem_singleton] at hn'
      subst hn'
      exact ⟨node, List.mem_singleton_self _, rfl⟩
    | node :: next :: tail, supplied =>
      unfold Pruned.ascend at hps
      by_cases heq : node.index / 2 = next.index / 2
      · simp only [heq, ↓reduceIte] at hps
        cases hr : Pruned.ascend H dims h tail supplied with
        | none => simp [hr] at hps
        | some qs =>
          simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hps
          subst hps
          rcases List.mem_cons.mp hn' with rfl | hm
          · exact ⟨node, List.mem_cons_self, rfl⟩
          · obtain ⟨m, hm', e⟩ := ih tail.length (by simp at hn; omega) tail rfl supplied qs hr n hm
            exact ⟨m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'), e⟩
      · simp only [heq, ↓reduceIte] at hps
        cases supplied with
        | nil => simp at hps
        | cons s ss =>
          cases hr : Pruned.ascend H dims h (next :: tail) ss with
          | none => simp [hr] at hps
          | some qs =>
            simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at hps
            subst hps
            rcases List.mem_cons.mp hn' with rfl | hm
            · exact ⟨node, List.mem_cons_self, rfl⟩
            · obtain ⟨m, hm', e⟩ := ih (next :: tail).length (by simp at hn ⊢; omega)
                (next :: tail) rfl ss qs hr n hm
              exact ⟨m, List.mem_cons_of_mem _ hm', e⟩

theorem ascend_congr (h : ℕ) :
    ∀ (nodes : List (Pruned.Node T D)) (supplied : List D),
      (∀ n ∈ nodes, GroupsAgree H₁ H₂ dims n.rows) →
        Pruned.ascend H₁ dims h nodes supplied = Pruned.ascend H₂ dims h nodes supplied := by
  intro nodes
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | ind k ih =>
    intro supplied hg
    match nodes, supplied with
    | [], _ => simp [Pruned.ascend]
    | [node], [] => simp [Pruned.ascend]
    | [node], s :: ss =>
      simp only [Pruned.ascend, nodeParent_congr hc (hg node (List.mem_singleton_self _))]
    | node :: next :: tail, supplied =>
      have hnode := hg node List.mem_cons_self
      unfold Pruned.ascend
      by_cases heq : node.index / 2 = next.index / 2
      · simp only [heq, ↓reduceIte]
        rw [ih tail.length (by simp at hn; omega) tail rfl supplied
          (fun n hn' => hg n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn'))),
          nodeParent_congr hc hnode]
      · simp only [heq, ↓reduceIte]
        cases supplied with
        | nil => rfl
        | cons s ss =>
          dsimp only
          rw [ih (next :: tail).length (by simp at hn ⊢; omega) (next :: tail) rfl ss
            (fun n hn' => hg n (List.mem_cons_of_mem _ hn')), nodeParent_congr hc hnode]

theorem walk_congr :
    ∀ (h : ℕ) (nodes : List (Pruned.Node T D)) (supplied : List D),
      (∀ n ∈ nodes, GroupsAgree H₁ H₂ dims n.rows) →
        Pruned.walk H₁ dims h nodes supplied = Pruned.walk H₂ dims h nodes supplied
  | 0, _, _, _ => rfl
  | h + 1, nodes, supplied, hg => by
    unfold Pruned.walk
    rw [← ascend_congr hc h nodes supplied hg]
    cases hr : Pruned.ascend H₁ dims h nodes supplied with
    | none => rfl
    | some ps =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      refine walk_congr h ps.1 ps.2 fun n hn => ?_
      obtain ⟨m, hm, e⟩ := ascend_rows H₁ h nodes supplied ps hr n hn
      rw [e]
      exact hg m hm

omit hc in
theorem mem_eraseRepsBy_loop {α : Type} (r : α → α → Bool) :
    ∀ (a : α) (l acc : List α) (x : α), x ∈ List.eraseRepsBy.loop r a l acc →
      x = a ∨ x ∈ l ∨ x ∈ acc
  | a, [], acc, x, hx => by
    simp only [List.eraseRepsBy.loop, List.reverse_cons, List.mem_append, List.mem_reverse,
      List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact .inr (.inr hx)
    · exact .inl hx
  | a, b :: l, acc, x, hx => by
    unfold List.eraseRepsBy.loop at hx
    split at hx
    · rcases mem_eraseRepsBy_loop r a l acc x hx with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr h)
    · rcases mem_eraseRepsBy_loop r b l (a :: acc) x hx with h | h | h
      · exact .inr (.inl (h ▸ List.mem_cons_self))
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.mp h with h | h
        · exact .inl h
        · exact .inr (.inr h)

omit hc in
theorem mem_of_mem_eraseRepsBy {α : Type} (r : α → α → Bool) {l : List α} {x : α}
    (hx : x ∈ l.eraseRepsBy r) : x ∈ l := by
  cases l with
  | nil => simp [List.eraseRepsBy] at hx
  | cons a l =>
    rcases mem_eraseRepsBy_loop r a l [] x hx with h | h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
    · simp at h

omit hc in
theorem mem_leaves_rows (H : MerkleHasher T D) (top : ℕ) (queries : List (ℕ × List (Array T)))
    {n : Pruned.Node T D} (hn : n ∈ Pruned.leaves H dims top queries) :
    ∃ q ∈ queries, n.rows = q.2 := by
  unfold Pruned.leaves at hn
  simp only [List.mem_map] at hn
  obtain ⟨q, hq, rfl⟩ := hn
  exact ⟨q, (List.mem_mergeSort.mp (mem_of_mem_eraseRepsBy _ hq)), rfl⟩

omit hc in
theorem leaves_congr (top : ℕ) (htop : Merkle.hasHeight dims top = true)
    (queries : List (ℕ × List (Array T))) (hg : ∀ q ∈ queries, GroupsAgree H₁ H₂ dims q.2) :
    Pruned.leaves H₁ dims top queries = Pruned.leaves H₂ dims top queries := by
  unfold Pruned.leaves
  dsimp only
  refine List.map_congr_left fun q hq => ?_
  rw [hg q (List.mem_mergeSort.mp (mem_of_mem_eraseRepsBy _ hq)) top htop]

omit hc in
theorem exists_maxLogHeight : ∀ {dims : List Dimensions}, dims ≠ [] →
    ∃ d ∈ dims, d.logHeight = Merkle.maxLogHeight dims
  | [], h => absurd rfl h
  | d :: dims, _ => by
    simp only [Merkle.maxLogHeight]
    by_cases hd : Merkle.maxLogHeight dims ≤ d.logHeight
    · exact ⟨d, List.mem_cons_self, (max_eq_left hd).symm⟩
    · have hne : dims ≠ [] := by
        rintro rfl
        simp [Merkle.maxLogHeight] at hd
      obtain ⟨e, he, heq⟩ := exists_maxLogHeight hne
      exact ⟨e, List.mem_cons_of_mem _ he, by rw [heq, max_eq_right (by omega)]⟩

omit hc in
theorem hasHeight_maxLogHeight {dims : List Dimensions} (hne : dims ≠ []) :
    Merkle.hasHeight dims (Merkle.maxLogHeight dims) = true := by
  obtain ⟨d, hd, heq⟩ := exists_maxLogHeight hne
  simp only [Merkle.hasHeight, List.any_eq_true, decide_eq_true_eq]
  exact ⟨d, hd, heq⟩

/-- **The pruned restoration under two hashers** that compress alike and agree on the groups of
every opened row list. -/
theorem restorePaths_congr {dims : Array Dimensions} (indices : Array ℕ)
    (openedRows : Array (Array (Array T))) (proof : PrunedPaths D)
    (hg : ∀ r ∈ openedRows, GroupsAgree H₁ H₂ dims.toList r.toList) :
    restorePaths H₁ dims indices openedRows proof = restorePaths H₂ dims indices openedRows proof := by
  unfold restorePaths
  split_ifs with h
  · rfl
  · have hne : dims.toList ≠ [] := by
      intro he
      simp only [Bool.or_eq_true, Array.isEmpty_iff, bne_iff_ne, ne_eq] at h
      exact h (.inl (Array.toList_eq_nil_iff.mp he))
    have hq : ∀ q ∈ indices.toList.zip (openedRows.toList.map (·.toList)),
        GroupsAgree H₁ H₂ dims.toList q.2 := by
      intro q hq
      obtain ⟨-, hm⟩ := List.of_mem_zip hq
      obtain ⟨r, hr, e⟩ := List.mem_map.mp hm
      rw [← e]
      exact hg r (Array.mem_toList_iff.mp hr)
    dsimp only
    rw [leaves_congr _ (hasHeight_maxLogHeight hne) _ hq,
      walk_congr hc _ _ _ fun n hn => by
        obtain ⟨q, hq', e⟩ := mem_leaves_rows H₂ _ _ hn
        rw [e]
        exact hq q hq']

theorem verifyOpening_congr [DecidableEq D] {dims : Array Dimensions} (root : D) (index : ℕ)
    {rows : Array (Array T)} (path : List D) (hg : GroupsAgree H₁ H₂ dims.toList rows.toList) :
    Merkle.verifyOpening H₁ root dims index rows path =
      Merkle.verifyOpening H₂ root dims index rows path := by
  unfold Merkle.verifyOpening
  dsimp only
  by_cases hd : dims.size = 0
  · simp [hd]
  · have hne : dims.toList ≠ [] := by
      intro he
      exact hd (by simpa using congrArg List.length he)
    rw [hg _ (hasHeight_maxLogHeight hne), climb_congr hc hg]

theorem verifyOpenings_congr [DecidableEq D] {dims : Array Dimensions} (root : D)
    (indices : Array ℕ) (openedRows : Array (Array (Array T))) (paths : Array (List D))
    (hg : ∀ r ∈ openedRows, GroupsAgree H₁ H₂ dims.toList r.toList) :
    Merkle.verifyOpenings H₁ root dims indices openedRows paths =
      Merkle.verifyOpenings H₂ root dims indices openedRows paths := by
  unfold Merkle.verifyOpenings
  congr 1
  refine List.all_congr rfl fun q => ?_
  cases indices[q]? with
  | none => rfl
  | some index =>
    cases hr : openedRows[q]? with
    | none => rfl
    | some rows =>
      cases paths[q]? with
      | none => rfl
      | some path =>
        exact verifyOpening_congr hc root index path
          (hg rows (Array.mem_of_getElem? hr))

/-- **The pruned scheme under two hashers** that compress alike and agree on the groups of every
opened row list. -/
theorem prunedMmcs_congr [DecidableEq D] {dims : Array Dimensions} (root : D) (indices : Array ℕ)
    (openedRows : Array (Array (Array T))) (proof : PrunedPaths D)
    (hg : ∀ r ∈ openedRows, GroupsAgree H₁ H₂ dims.toList r.toList) :
    (prunedMmcs H₁).verifyMultiBatch root dims indices openedRows proof =
      (prunedMmcs H₂).verifyMultiBatch root dims indices openedRows proof := by
  show (match restorePaths H₁ dims indices openedRows proof with
    | some paths => Merkle.verifyOpenings H₁ root dims indices openedRows paths
    | none => false) = (match restorePaths H₂ dims indices openedRows proof with
    | some paths => Merkle.verifyOpenings H₂ root dims indices openedRows paths
    | none => false)
  rw [restorePaths_congr hc indices openedRows proof hg]
  cases restorePaths H₂ dims indices openedRows proof with
  | none => rfl
  | some paths => exact verifyOpenings_congr hc root indices openedRows paths hg

end Congr

/-! ## The groups of a salted opening -/

section Salted

variable {T S : Type}

theorem groupRows_append (h : ℕ) :
    ∀ (d₁ d₂ : List Dimensions) (r₁ r₂ : List (Array T)), r₁.length = d₁.length →
      Merkle.groupRows (d₁ ++ d₂) (r₁ ++ r₂) h =
        Merkle.groupRows d₁ r₁ h ++ Merkle.groupRows d₂ r₂ h
  | [], _, [], _, _ => by simp [Merkle.groupRows]
  | [], _, _ :: _, _, hl => by simp at hl
  | _ :: _, _, [], _, hl => by simp at hl
  | d :: d₁, d₂, r :: r₁, r₂, hl => by
    simp only [List.cons_append, Merkle.groupRows]
    rw [groupRows_append h d₁ d₂ r₁ r₂ (by simpa using hl)]
    split <;> simp

theorem groupRows_eq_nil_of_not_mem (h : ℕ) :
    ∀ (gs : List ℕ) (r : List (Array T)), h ∉ gs →
      Merkle.groupRows (gs.map fun g => ({ width := 1, logHeight := g } : Dimensions)) r h = []
  | [], _, _ => by simp [Merkle.groupRows]
  | _ :: _, [], _ => by simp [Merkle.groupRows]
  | g :: gs, x :: r, hh => by
    simp only [List.map_cons, Merkle.groupRows]
    have hg : g ≠ h := fun e => hh (e ▸ List.mem_cons_self)
    simp only [hg, ↓reduceIte]
    exact groupRows_eq_nil_of_not_mem h gs r fun hm => hh (List.mem_cons_of_mem _ hm)

/-- The salt matrices of the height groups `gs`, without repetition, contribute the one salt of
the group `h` to its group of rows. -/
theorem groupRows_saltRows (h : ℕ) :
    ∀ (gs : List ℕ) (vs : List S), gs.Nodup → vs.length = gs.length → h ∈ gs →
      ∃ s, Merkle.groupRows (gs.map fun g => ({ width := 1, logHeight := g } : Dimensions))
        (vs.map fun s => (#[Sum.inr s] : Array (T ⊕ S))) h = [Sum.inr s]
  | [], _, _, _, hh => absurd hh List.not_mem_nil
  | _ :: _, [], _, hl, _ => by simp at hl
  | g :: gs, v :: vs, hnd, hl, hh => by
    simp only [List.map_cons, Merkle.groupRows]
    rw [List.nodup_cons] at hnd
    by_cases hg : g = h
    · subst hg
      refine ⟨v, ?_⟩
      simp only [↓reduceIte]
      rw [groupRows_eq_nil_of_not_mem g gs _ hnd.1]
      rfl
    · simp only [hg, ↓reduceIte]
      exact groupRows_saltRows h gs vs hnd.2 (by simpa using hl)
        ((List.mem_cons.mp hh).resolve_left (Ne.symm hg))

theorem saltGroups_nodup (dims : List Dimensions) : (saltGroups dims).Nodup :=
  by unfold saltGroups; exact (List.nodup_reverse.mpr List.nodup_range).filter _

theorem mem_saltGroups {dims : List Dimensions} {h : ℕ} :
    h ∈ saltGroups dims ↔ Merkle.hasHeight dims h = true := by
  unfold saltGroups
  simp only [List.mem_filter, List.mem_reverse, List.mem_range, and_iff_right_iff_imp]
  intro hh
  simp only [Merkle.hasHeight, List.any_eq_true, decide_eq_true_eq] at hh
  obtain ⟨d, hd, rfl⟩ := hh
  exact Nat.lt_succ_of_le (Merkle.le_maxLogHeight hd)

theorem hasHeight_append_saltDims {dims : List Dimensions} {h : ℕ}
    (hh : Merkle.hasHeight (dims ++ (saltGroups dims).map fun g =>
      ({ width := 1, logHeight := g } : Dimensions)) h = true) :
    Merkle.hasHeight dims h = true := by
  simp only [Merkle.hasHeight, List.any_append, Bool.or_eq_true, List.any_map,
    List.any_eq_true, decide_eq_true_eq, Function.comp_apply] at hh
  rcases hh with hh | ⟨g, hg, rfl⟩
  · simpa [Merkle.hasHeight] using hh
  · exact mem_saltGroups.mp hg

/-- **The group of a height of a salted opening**: the group of the opened rows, as left entries,
followed by the salt of the height. -/
theorem groupRows_salted {dims : List Dimensions} {rows : List (Array T)} {vs : List S}
    (hr : rows.length = dims.length) (hv : vs.length = (saltGroups dims).length) {h : ℕ}
    (hh : Merkle.hasHeight dims h = true) :
    ∃ s, Merkle.groupRows (dims ++ (saltGroups dims).map fun g =>
        ({ width := 1, logHeight := g } : Dimensions))
      (rows.map (·.map Sum.inl) ++ vs.map fun s => (#[Sum.inr s] : Array (T ⊕ S))) h =
        (Merkle.groupRows dims rows h).map Sum.inl ++ [Sum.inr s] := by
  obtain ⟨s, hs⟩ := groupRows_saltRows (T := T) h (saltGroups dims) vs (saltGroups_nodup dims) hv
    (mem_saltGroups.mpr hh)
  refine ⟨s, ?_⟩
  rw [groupRows_append h _ _ _ _ (by simpa using hr), hs,
    Exec.Checks.groupRows_map Sum.inl dims rows h]

end Salted

/-! ## The salted pruned scheme -/

section Hiding

variable {T S D : Type} [DecidableEq D]

theorem length_of_mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | a :: l, r, h => by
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
        simp [length_of_mapM_some f l bs hl]

theorem saltValsAt_length {dims : List Dimensions} {salts : Array (Array S)} {indices : Array ℕ}
    {index : ℕ} {vs : List S} (h : saltValsAt dims salts indices index = some vs) :
    vs.length = (saltGroups dims).length := by
  unfold saltValsAt at h
  simpa using length_of_mapM_some _ _ _ h

/-- **The salted pruned scheme depends on the hasher only through its salted leaves and its
compression.** Two hashers of rows of `T ⊕ S` that compress alike and hash every salted leaf
`xs.map Sum.inl ++ [Sum.inr s]` alike give the same salted scheme. -/
theorem hidingMmcs_prunedMmcs_congr {H₁ H₂ : MerkleHasher (T ⊕ S) D}
    (hc : H₁.compress = H₂.compress)
    (hl : ∀ (xs : List T) (s : S), H₁.hashRows (xs.map Sum.inl ++ [Sum.inr s]).toArray =
      H₂.hashRows (xs.map Sum.inl ++ [Sum.inr s]).toArray) :
    hidingMmcs (prunedMmcs H₁) = hidingMmcs (prunedMmcs H₂) := by
  unfold hidingMmcs
  congr 1
  funext root dims indices openedRows proof
  dsimp only
  have key : ∀ (p m₁ m₂ : Bool), (p = true → m₁ = m₂) → (p && m₁) = (p && m₂) := by
    intro p m₁ m₂ h
    cases p
    · rfl
    · exact congrArg _ (h rfl)
  refine key _ _ _ fun hpre => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at hpre
  obtain ⟨⟨⟨hsz, hrows⟩, -⟩, -⟩ := hpre
  split
  · next ext hext =>
    simp only [hext]
    refine prunedMmcs_congr hc root indices ext.toArray proof.pruned fun r hr => ?_
    obtain ⟨hlen, hget⟩ := extRows_of_hidingMmcs hsz hext
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_toArray.mp hr)
    have hq' : q < openedRows.size := hlen ▸ hq
    obtain ⟨vs, hvs, he⟩ := hget q hq'
    rw [List.getElem?_eq_getElem hq] at he
    rw [Option.some.inj he]
    intro h hh
    simp only [Array.toList_append] at hh
    have hh' := hasHeight_append_saltDims hh
    obtain ⟨s, hs⟩ := groupRows_salted (T := T) (rows := openedRows[q].toList) (vs := vs)
      (by simpa using hrows _ (Array.getElem_mem hq')) (saltValsAt_length hvs) hh'
    simp only [Merkle.groupDigest, Array.toList_append, Array.toList_map]
    rw [hs, hl]
  · next hnone => simp only [hnone]

end Hiding

end Cryptix.CertiFRI.P3.HidingMmcsCongr
