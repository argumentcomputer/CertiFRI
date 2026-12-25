import CryptixProofs.CertiFRI.Exec.Stark.FixedFamily
import CryptixProofs.CertiFRI.Exec.Stark.FixedKey
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSq
import CryptixProofs.CertiFRI.Exec.Stark.BalancePinnedBatch

/-!
# Soundness of the pinned batch verifier for a key generated from fixed traces

The soundness theorems of the pinned batch verifier (`Exec/Stark/SoundnessPinnedSq.lean`) are
stated for one system `sys`, whose commitment to its fixed traces is a constant. In the
random-oracle model a key is generated from explicit fixed traces `T`: its commitment `d` is the
Merkle root of the low-degree extensions of `T` (`fixedMatsF`), computed with the oracle. The
system the verifier runs with is then `sys.withFixedCommit d`, a member of a family indexed by
the digest. This file proves the soundness of the pinned verifier for such a key, with the fixed
columns of the witness tied to `T`.

## The experiment

An attempt carries the digest `d` its key commits to and a pinned batch proof. The verifier
(`pinnedFixedAccepts`) checks that `d` is the root of the tree of the fixed traces under the
oracle, then runs the pinned batch verifier for `sys.withFixedCommit d`. The experiment
(`batchExperimentPinnedFixed`) runs the adversary, computes the root of the tree of the fixed
traces by oracle queries (`merkleRootComp`), and runs the verification of every shard for
`sys.withFixedCommit d`. The root computation makes Merkle queries only, at most
`fixedRootQueries M sys T`, and no squeeze query.

## The statement

`BatchStatementHolds M sys T B pre`: one tuple of polynomials per pair (shard, active circuit)
of the preamble, of degree at most the trace height of its pair, whose fixed coordinates are the
interpolants of `T`, satisfying every constraint of its circuit on every row of its trace at some
challenges, whose lookup messages, with the claims and the messages of the batch, are balanced
over the integers.

## Proof

The state functions of the systems `sys.withFixedCommit d` form a family keyed by the first
message (`Exec/Stark/FixedFamily.lean`): one bad-log bound for their conjunction covers every
digest. In a good log, the deterministic theorem `verifyBatchPinnedPrunedSpongeJ_good` applies to
the digest of the attempt and gives a witness in the Johnson balls. The root computation leaves
the tree of the fixed traces known to the log with root `d`, and the log has no collision: the
fixed coordinates of the witness are the interpolants of `T` (`inBall_fixed_eq_fixedInterp`).
The checks on the key and the statement turn balance in the field into balance over the integers
(`intBalanced_batchItemsJ_of_checks`).

## Main results

* `pinnedFixedAccepts`, `batchExperimentPinnedFixed`, `BatchStatementHolds`.
* `root_inputHasher_fixedMatsF`: the root the verifier recomputes from the base-field matrices is
  the root of the field-level matrices under the oracle.
* `queryBound_batchExperimentPinnedFixed`, `queryBoundOn_batchExperimentPinnedFixed`.
* `soundness_pinnedFixed_sq`: **the probability bound**
  `(Qs + S · shardQ) · εmax + 3 · (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)` for an
  adversary with at most `Q` queries, at most `Qs` of them squeeze queries.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The root of the fixed traces under the verifier's hasher -/

section RootMap

variable {α β D : Type}

/-- Sending the entries of the matrices through `g` sends the rows the tree hashes at a node
through `g`. -/
theorem groupAt_map_matrixMap (g : α → β) (ms : List (Merkle.Matrix α)) (h j : ℕ) :
    Tree.groupAt (ms.map (matrixMap g)) h j = (Tree.groupAt ms h j).map g := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [Tree.groupAt, List.map_cons, List.filter_cons] at ih ⊢
    by_cases hm : m.logHeight = h
    · have hm' : (matrixMap g m).logHeight = h := hm
      simp only [hm, hm', decide_true, ↓reduceIte, List.flatMap_cons, List.map_append, ih]
      simp [matrixMap]
    · have hm' : ¬ (matrixMap g m).logHeight = h := hm
      simp only [hm, hm', decide_false, Bool.false_eq_true, ↓reduceIte, ih]

/-- A hasher that hashes a row through `g` computes, on matrices, the tree of the hasher of the
image rows over the image matrices. -/
theorem nodeFrom_mapHasher (g : α → β) (H : MerkleHasher β D) (H' : MerkleHasher α D)
    (hrows : ∀ xs, H'.hashRows xs = H.hashRows (xs.map g))
    (hcomp : ∀ a b, H'.compress a b = H.compress a b) (ms : List (Merkle.Matrix α)) :
    ∀ dist h j, Tree.nodeFrom H' ms dist h j = Tree.nodeFrom H (ms.map (matrixMap g)) dist h j
  | 0, h, j => by
    rw [Tree.nodeFrom, Tree.nodeFrom, hrows, groupAt_map_matrixMap]
    congr 1
    simp
  | dist + 1, h, j => by
    rw [Tree.nodeFrom, Tree.nodeFrom, nodeFrom_mapHasher g H H' hrows hcomp ms dist,
      nodeFrom_mapHasher g H H' hrows hcomp ms dist, hcomp]
    have hany : ((ms.map (matrixMap g)).any fun M => decide (M.logHeight = h)) =
        ms.any fun M => decide (M.logHeight = h) := by
      rw [List.any_map]
      rfl
    unfold Tree.injectAt
    rw [hany]
    split_ifs
    · rw [hcomp, hrows, groupAt_map_matrixMap]
      congr 2
      simp
    · rfl

/-- **The root under a hasher of rows through `g`** is the root of the image matrices. -/
theorem root_mapHasher (g : α → β) (H : MerkleHasher β D) (H' : MerkleHasher α D)
    (hrows : ∀ xs, H'.hashRows xs = H.hashRows (xs.map g))
    (hcomp : ∀ a b, H'.compress a b = H.compress a b) (ms : List (Merkle.Matrix α)) :
    Merkle.root H' ms = Merkle.root H (ms.map (matrixMap g)) := by
  have hd : dimsOf (ms.map (matrixMap g)) = dimsOf ms := by
    unfold dimsOf
    rw [List.map_map]
    rfl
  unfold Merkle.root node
  rw [hd]
  exact nodeFrom_mapHasher g H H' hrows hcomp ms _ 0 0

end RootMap

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The root the verifier recomputes from the base-field matrices of the fixed traces** is the
root of the field-level matrices under the hash queries of the oracle. -/
theorem root_inputHasher_fixedMatsF (s₀ : D) (M : StarkModel F EF K) (sys : System F D)
    (T : FixedTrace F) (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T) =
      Merkle.root (funHasher spongeIface f) (fixedMats M sys T) := by
  rw [root_mapHasher M.base.toModel (funHasher spongeIface f) _ (fun _ => rfl) (fun _ _ => rfl),
    map_fixedMatsF]

/-! ## The queries of the root computation -/

section RootQueries

universe u

variable {X : Type u} {Y : X → Type} {A D' : Type}

/-- The number of queries of the computation of a node `dist` layers below the leaves: one for a
leaf; the queries of both children, one compression and at most one injection of two queries
above. -/
def nodeFromQueries : ℕ → ℕ
  | 0 => 1
  | dist + 1 => 2 * nodeFromQueries dist + 3

private theorem queryBound_inject (I : HashIface X Y A D') (ms : List (Merkle.Matrix A))
    (h j : ℕ) (c : D') :
    (if ms.any fun M => M.logHeight = h then
        (hashRowsComp I (Tree.groupAt ms h j).toArray).bind fun r => compressComp I c r
      else .pure c : OracleComp Y D').QueryBound 2 := by
  split
  · exact (show (hashRowsComp I (Tree.groupAt ms h j).toArray).QueryBound 1 from
      fun _ => trivial).bind fun r => (show (compressComp I c r).QueryBound 1 from fun _ => trivial)
  · trivial

/-- **The queries of the computation of a node.** -/
theorem queryBound_nodeFromComp (I : HashIface X Y A D') (ms : List (Merkle.Matrix A)) :
    ∀ dist h j, (nodeFromComp I ms dist h j).QueryBound (nodeFromQueries dist)
  | 0, _, _ => fun _ => trivial
  | dist + 1, h, j => by
    rw [nodeFromComp]
    refine ((queryBound_nodeFromComp I ms dist (h + 1) (2 * j)).bind fun a =>
      (queryBound_nodeFromComp I ms dist (h + 1) (2 * j + 1)).bind fun b =>
        (show (compressComp I a b).QueryBound 1 from fun _ => trivial).bind fun c =>
          queryBound_inject I ms h j c).mono ?_
    rw [nodeFromQueries]
    omega

/-- **The root computation makes at most `nodeFromQueries` of the depth queries.** -/
theorem queryBound_merkleRootComp (I : HashIface X Y A D') (ms : List (Merkle.Matrix A)) :
    (merkleRootComp I ms).QueryBound (nodeFromQueries (maxLogHeight (dimsOf ms).toList)) :=
  queryBound_nodeFromComp I ms _ 0 0

private theorem queryBoundOn_inject (I : HashIface X Y A D') {P : X → Prop}
    (hrows : ∀ xs, ¬ P (I.rowsQ xs)) (hnode : ∀ a b, ¬ P (I.nodeQ a b))
    (ms : List (Merkle.Matrix A)) (h j : ℕ) (c : D') :
    (if ms.any fun M => M.logHeight = h then
        (hashRowsComp I (Tree.groupAt ms h j).toArray).bind fun r => compressComp I c r
      else .pure c : OracleComp Y D').QueryBoundOn P 0 := by
  split
  · exact ((queryBoundOn_queryBind_of_not (hrows _) fun _ => queryBoundOn_pure _ _ :
      (hashRowsComp I (Tree.groupAt ms h j).toArray).QueryBoundOn P 0).bind fun r =>
      (queryBoundOn_queryBind_of_not (hnode _ _) fun _ => queryBoundOn_pure _ _ :
        (compressComp I c r).QueryBoundOn P 0)).mono (Nat.le_refl 0)
  · trivial

/-- **A root computation makes no query of a kind its hash queries are not of.** -/
theorem queryBoundOn_nodeFromComp (I : HashIface X Y A D') {P : X → Prop}
    (hrows : ∀ xs, ¬ P (I.rowsQ xs)) (hnode : ∀ a b, ¬ P (I.nodeQ a b))
    (ms : List (Merkle.Matrix A)) :
    ∀ dist h j, (nodeFromComp I ms dist h j).QueryBoundOn P 0
  | 0, _, _ => queryBoundOn_queryBind_of_not (hrows _) fun _ => trivial
  | dist + 1, h, j => by
    rw [nodeFromComp]
    exact ((queryBoundOn_nodeFromComp I hrows hnode ms dist (h + 1) (2 * j)).bind fun a =>
      (queryBoundOn_nodeFromComp I hrows hnode ms dist (h + 1) (2 * j + 1)).bind fun b =>
        (queryBoundOn_queryBind_of_not (hnode a b) fun _ => trivial :
          (compressComp I a b).QueryBoundOn P 0).bind fun c =>
          queryBoundOn_inject I hrows hnode ms h j c).mono (by omega)

end RootQueries

/-! ## The verifier, the experiment and the statement -/

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The pinned batch verifier for a key generated from the fixed traces `T`**, against an
incremental sponge oracle `f`: an attempt `(d, a)` is accepted when `d` is the root of the tree
of the low-degree extensions of `T` under the hasher of the verifier, and the pinned batch
verifier for `sys.withFixedCommit d` accepts the batch `a`. -/
noncomputable def pinnedFixedAccepts (multiArity : Bool)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : D × PAttemptPruned F EF D) : Bool :=
  (Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T)
      == a.1) &&
    batchPinnedPrunedSpongeAccepts s₀ M (sys.withFixedCommit a.1) multiArity f a.2

/-- `pinnedFixedAccepts`, with the shape check `shapeOkWith qlog`. -/
noncomputable def pinnedFixedAcceptsWith (qlog : Circuit F → ℕ) (s₀ : D) (M : StarkModel F EF K)
    (sys : System F D) (T : FixedTrace F) (multiArity : Bool)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : D × PAttemptPruned F EF D) : Bool :=
  (Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T)
      == a.1) &&
    batchPinnedPrunedSpongeAcceptsWith qlog s₀ M (sys.withFixedCommit a.1) multiArity f a.2

/-- The number of oracle queries of the computation of the root of the fixed traces. -/
noncomputable def fixedRootQueries : ℕ :=
  nodeFromQueries (maxLogHeight (dimsOf (fixedMats M sys T)).toList)

/-- **The experiment of the pinned batch verifier for a key generated from `T`**: the adversary,
whose attempt names a digest `d` and a batch; the computation of the root of the tree of the
fixed traces by oracle queries; the verification of every shard of the batch within the bounds,
for `sys.withFixedCommit d`. -/
noncomputable def batchExperimentPinnedFixed (B : Bounds) (multiArity : Bool) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → D × PAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (merkleRootComp spongeIface (fixedMats M sys T)).bind fun _ =>
      (shardsCompPinnedSponge s₀ M (sys.withFixedCommit (attempt a).1) B multiArity
        (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.batch.preamble)
        (pinnedMessage (attempt a).2.pinned) (attempt a).2.pinned
        ((attempt a).2.batch.proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

/-- **The statement of a batch for a key generated from the fixed traces `T`.** There is one
tuple of polynomials `w h p` for every pair of the preamble, made of the shard at position `h`
and an active circuit `p = (ci, pos)` of its header, with one coordinate per fixed, main and
stage-2 column of the circuit, such that:

* every coordinate has degree at most `2 ^ k`, `k = logDegrees[pos]` the log trace height of the
  pair in its header;
* for a circuit with a fixed trace, its fixed coordinates are the interpolants of the columns of
  its fixed trace in `T` (`fixedInterp M T ci i`);
* there are challenges `β`, `γ` and accumulators such that on every row `r < 2 ^ k` of every pair,
  every constraint value of the circuit (`CircCFail`) is zero for the columns of the tuple;
* there are integers `S` for the senders among the lookup messages of the batch (the claims of
  the headers, the messages of the batch, and the lookups of the circuits whose multiplicity the
  weight analysis bounds, `keyRecv`), lifting their multiplicities in `K`, of total absolute value
  at most `balanceWeight B sys`, and integers `R` for the table receivers, summing over the
  receivers of each message to, in `K`, the sum of their multiplicities; `S` and `R` carry
  exactly the messages of the batch, and they are balanced message by message over the integers:
  the multiset of the messages sent is that of the messages received. -/
def BatchStatementHolds (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    (∀ q ∈ shardPairs pre, ∀ i,
      (w q.1 q.2.2 i).natDegree ≤ 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) ∧
    (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ i : Fin (w12 (sys.circuits.getD q.2.2.1 default)),
        (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
          w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i) ∧
    (∃ (β γ : K) (acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K)
        (accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K),
      ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
        (colsOfTuple (sys.circuits.getD q.2.2.1 default)
          (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).map Prod.snd ∧
      (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).filter fun t => t.2 = m).map Prod.fst).sum) ∧
      ((S ++ R).map Prod.snd).Perm
        ((batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)).map Prod.snd) ∧
      IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)

end Defs

/-! ## Query bounds of the experiment -/

section Queries

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of the experiment**: those of the adversary, those of the root computation and
at most `B.shards * shardQueriesPinnedSponge` for the verifier. -/
theorem queryBound_batchExperimentPinnedFixed (multiArity : Bool) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → D × PAttemptPruned F EF D) :
    (batchExperimentPinnedFixed s₀ M sys T B multiArity adv attempt).QueryBound
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
        fixedRootQueries M sys T) := by
  have hsh : ∀ a, (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M (sys.withFixedCommit (attempt a).1) B multiArity
      (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.batch.preamble)
      (pinnedMessage (attempt a).2.pinned) (attempt a).2.pinned
      ((attempt a).2.batch.proofs.toList.take B.shards) 0).QueryBound
        (B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := fun a =>
    (queryBound_shardsCompPinnedSponge_sq s₀ M (sys.withFixedCommit (attempt a).1) B
      multiArity _ _ _ _ 0).mono (Nat.mul_le_mul_right _ (List.length_take_le _ _))
  refine (hadv.bind fun a => (queryBound_merkleRootComp spongeIface (fixedMats M sys T)).bind
    fun _ => (hsh a).bind fun _ => queryBound_pure _ 0).mono ?_
  unfold fixedRootQueries
  omega

omit [DecidableEq F] [DecidableEq EF] in
/-- **The squeeze queries of the experiment**: those of the adversary, and at most
`B.shards * shardQueriesPinnedSponge` for the verifier; the root computation makes none. -/
theorem queryBoundOn_batchExperimentPinnedFixed (multiArity : Bool) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn IsSqueezeQ Qs) (attempt : A → D × PAttemptPruned F EF D) :
    (batchExperimentPinnedFixed s₀ M sys T B multiArity adv attempt).QueryBoundOn IsSqueezeQ
      (Qs + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  have hsh : ∀ a, (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M (sys.withFixedCommit (attempt a).1) B multiArity
      (batchFirstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.batch.preamble)
      (pinnedMessage (attempt a).2.pinned) (attempt a).2.pinned
      ((attempt a).2.batch.proofs.toList.take B.shards) 0).QueryBound
        (B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := fun a =>
    (queryBound_shardsCompPinnedSponge_sq s₀ M (sys.withFixedCommit (attempt a).1) B
      multiArity _ _ _ _ 0).mono (Nat.mul_le_mul_right _ (List.length_take_le _ _))
  have hroot : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D)
      (Chal := UTensorChal K fslots slots width)) (fixedMats M sys T)).QueryBoundOn
        IsSqueezeQ 0 :=
    queryBoundOn_nodeFromComp _ (fun _ h => h) (fun _ _ h => h) _ _ 0 0
  exact (hadv.bind fun a => hroot.bind fun _ => (hsh a).queryBoundOn.bind fun _ =>
    queryBoundOn_pure _ 0).mono (by omega)

end Queries

/-! ## What acceptance gives -/

section Accepts

variable {s₀ : D} {M : StarkModel F EF K} {sys : System F D} {multiArity : Bool}
  {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : PAttemptPruned F EF D}

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- `shapes_of_accepts`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shapes_of_acceptsWith {qlog : Circuit F → ℕ}
    (hacc : batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f a = true)
    {i : ℕ} {hdr : ShardHeader F D} (hh : a.batch.preamble.headers[i]? = some hdr) :
    ∃ proof : Proof F EF D (PrunedPaths D) (PrunedPaths D), a.batch.proofs[i]? = some proof ∧
      Stark.shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
        hdr.logDegrees = proof.logDegrees := by
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAcceptsWith, verifyBatchPinnedWith,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨-, hszb⟩, -⟩, ⟨-, hall⟩, -⟩ := hacc'
  have hsz : a.batch.preamble.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hi : i < a.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  refine ⟨a.batch.proofs[i], Array.getElem?_eq_getElem hi, ?_⟩
  have h := hall ((hdr, a.batch.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.2⟩

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Every header of an accepted batch has a proof that passes the shape check and agrees with
it on the active circuits and the trace heights. -/
theorem shapes_of_accepts (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    {i : ℕ} {hdr : ShardHeader F D} (hh : a.batch.preamble.headers[i]? = some hdr) :
    ∃ proof : Proof F EF D (PrunedPaths D) (PrunedPaths D), a.batch.proofs[i]? = some proof ∧
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.logDegrees = proof.logDegrees :=
  shapes_of_acceptsWith (qlog := Stark.quotientLog) (hacc := hacc) (hh := hh) ..

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- `preOk_of_accepts`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem preOk_of_acceptsWith {qlog : Circuit F → ℕ}
    {B : Bounds}
    (hacc : batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) : PreOk sys B a.batch.preamble := by
  refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
  obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
  obtain ⟨proof, -, hshape, hactive, hlogs⟩ := shapes_of_acceptsWith (qlog := qlog) hacc hk
  exact headerOk_of_shardOkSWith (qlog := qlog) sys B hshape hactive hlogs (hcov.covered.claims h hh).1
    (hcov.covered.claims h hh).2

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- An accepted batch within the bounds has a preamble within the size bounds. -/
theorem preOk_of_accepts {B : Bounds}
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) : PreOk sys B a.batch.preamble :=
  preOk_of_acceptsWith (qlog := Stark.quotientLog) (hacc := hacc) (hcov := hcov) ..

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- `heights_of_accepts`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_acceptsWith {qlog : Circuit F → ℕ}
    (hacc : batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f a = true)
    {hdr : ShardHeader F D} (hh : hdr ∈ a.batch.preamble.headers) :
    ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
  obtain ⟨proof, -, hshape, hactive, hlogs⟩ := shapes_of_acceptsWith (qlog := qlog) hacc hk
  rintro ⟨ci, pos⟩ hq
  rw [hactive] at hq
  rw [hlogs]
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  exact (hshape.2 _ hq).1.1.1.1.2

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **Every active circuit of a header of an accepted batch has the height of its fixed trace**,
if it has one (`shapeOk`). -/
theorem heights_of_accepts
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    {hdr : ShardHeader F D} (hh : hdr ∈ a.batch.preamble.headers) :
    ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight :=
  heights_of_acceptsWith (qlog := Stark.quotientLog) (hacc := hacc) (hh := hh)

end Accepts

/-! ## The soundness theorem -/

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- `soundness_pinnedFixed_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_pinnedFixed_sqWith {qlog : Circuit F → ℕ}
    [Fintype K] [Fintype D] [Nonempty D] {char : ℕ} [CharP K char]
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ d, PinnedPcsRbr multiArity M (sys.withFixedCommit d) θ εpcs)
    (hε : ∀ d i, roundErrP M (sys.withFixedCommit d) B.toBounds L εpcs i ≤ εmax)
    (h0 : 0 ≤ εmax) (hkey : balanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          pinnedFixedAcceptsWith qlog s₀ M sys T multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ BatchStatementHolds M sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  set Pd : ∀ d, PinPcsState M (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs multiArity M (sys.withFixedCommit d) θ with hPd
  have hkeyed := keyedFamily_sdoomedPinnedLWith (qlog := qlog) (EF := EF) M sys θ B.toBounds N Pd
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := doomedAll (sdoomedPinnedFamWith qlog M sys θ B.toBounds N Pd))
      (r := pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) h0
      (hstep_doomedAll hkeyed h0 fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedLWith (qlog := qlog) (Pd := Pd d) hεpcs hθ0 hθ1 hgap hL hfslots
          (pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery (hpcs d)) hlen m hd).mono_right
          (hε d msgs.length))
      (queryBound_batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity hadv attempt)
      (queryBoundOn_batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hstmt, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [pinnedFixedAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  -- The witness of the deterministic theorem.
  have hgood' : GoodLogSponge
      (sdoomedPinnedLWith qlog M sys' (batchVariant sys' B.toBounds N) θ B.toBounds
        (pinPcs multiArity M sys' θ)) s₀
      (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood _
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hj := verifyBatchPinnedPrunedSpongeJ_goodWith (qlog := qlog) s₀ M sys' θ B.toBounds multiArity
    (hpcs _).hcap hplain h2 hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hmainW hθρ hθ1
    hgood' hf pa hcomp hacc hcov
  refine hj fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_acceptsWith (qlog := qlog) hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hpairs q hq).2) hbal hkey hstmt
  refine ⟨w, fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_acceptsWith (qlog := qlog) hacc hhdr) hθ hp hfix (hpairs q hq).1 i hi

/-- **Soundness of the pinned batch verifier for a key generated from fixed traces, charging the
squeeze queries.** Let the key be generated from the fixed traces `T`, which pass the shape
check `fixedTraceOk`, with the hypotheses of `soundness_verifyBatchPinnedPrunedSpongeJ_sq` for
every system `sys.withFixedCommit d`, and the key check `balanceKeyOk` of integer balance in
characteristic `char`. For an adversary with at most `Q` queries, at most `Qs` of them squeeze
queries, the probability that the verifier accepts an attempt `(d, a)` (`pinnedFixedAccepts`),
`a` within the bounds `B` for `sys.withFixedCommit d`, with claims and messages that pass
`statementOk`, whose statement does not hold (`BatchStatementHolds`), is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPinnedSponge`. -/
theorem soundness_pinnedFixed_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ} [CharP K char]
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ d, PinnedPcsRbr multiArity M (sys.withFixedCommit d) θ εpcs)
    (hε : ∀ d i, roundErrP M (sys.withFixedCommit d) B.toBounds L εpcs i ≤ εmax)
    (h0 : 0 ≤ εmax) (hkey : balanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ BatchStatementHolds M sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_pinnedFixed_sqWith (qlog := Stark.quotientLog) (multiArity := multiArity)
    (hplain := hplain) (h2 := h2) (hmainW := hmainW) (hfixed := hfixed) (hheightOk := hheightOk)
    (hN := hN) (hcast := hcast) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs)
    (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery)
    (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hkey := hkey) (hT := hT) (hadv := hadv)
    (hadvS := hadvS) (attempt := attempt) ..

end Main

end Cryptix.CertiFRI.Exec.Stark
