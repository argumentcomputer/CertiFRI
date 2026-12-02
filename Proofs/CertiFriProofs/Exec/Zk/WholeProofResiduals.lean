import CertiFriProofs.Exec.Zk.WholeProofHybrid

/-!
# Residuals of the whole-proof hybrid

Statements of `WholeProofHybrid.lean` discharged or refuted.

## A uniform query bound

`wholeQueryBound_of_dims`: `WholeQueryBound … (proverQ q fuel h nR T)` when every committed
matrix group of every algebraic part has log height at most `h` (`DimsLe`), the folding
schedule has at most `nR` rounds and the tensor schedule at most `T` extension samples. The
count is assembled from per-operation bounds:

* a challenger byte costs at most one query (a hash only when the output buffer is empty), a
  word eight, a base sample `8 · rejectionFuel`, an extension sample `extQ = 3 · 8 ·
  rejectionFuel`; a proof-of-work search with `fuel` candidates `8 · fuel`, its check `8`;
* a node of a tree of depth `d` costs at most `nodeQ d ≤ 4 · 2 ^ d` queries (one leaf hash, or
  two children, a compression and an injection of at most two queries), so a salted commitment
  of log height `≤ h` costs at most `treeQ h = 4 · 2 ^ h`;
* a pruned opening of `q` indices reads at most `h · q` sibling nodes (`siblingPositions`),
  each recomputed: `openQ q h = h · q · treeQ h`.

## Programmed freshness fails for the honest prover

`not_progFresh_hidingSingleProofO`: the honest prover recomputes the tensor batching schedule
from the state it already sampled it from, so its second schedule query repeats the first. Hence
`ProgFresh (hidingSingleProve …) [] ω` is false on every stream `ω` for which the state after
`ζ` is not exhausted, the claims have a value and the schedule has a column challenge.
`RealFresh`, `DummyFresh` and `LayoutFresh` with `ε < 1` are therefore false in general: the
honest prover also repeats the query-phase proof-of-work word in its check (`powCheckO`), every
pruned sibling of an opening (`prunedProofO` recomputes tree nodes) and every folding round
before the opened one (`friRunO` is replayed for each round opening).
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program
open CertiFri.P3.ByteOracle CertiFri.P3.ByteZk
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights
open CertiFri.Merkle (Matrix dimsOf)

/-! ## Query bounds of the challenger -/

section Challenger

/-- Query bounds compose along `bind` up to a larger total. -/
theorem qb_bind_le {X : Type*} {Y : X → Type*} {α β : Type*} {c : OracleComp Y α}
    {g : α → OracleComp Y β} {n m N : ℕ} (hc : c.QueryBound n) (hg : ∀ a, (g a).QueryBound m)
    (h : n + m ≤ N) : (c.bind g).QueryBound N :=
  (hc.bind hg).mono h

/-- The query count of one extension sample: three base samples, each at most
`rejectionFuel` words of eight bytes. -/
def extQ : ℕ := 3 * (8 * ChallengerState.rejectionFuel)

variable (sep : DomainSep)

theorem qb_sampleByteO (s : ChallengerState) : (sampleByteO sep s).QueryBound 1 := by
  unfold sampleByteO
  split
  · exact queryBound_pure _ _
  · exact (queryBound_queryBind_succ _ _ 0).mpr fun _ => queryBound_pure _ _

theorem qb_sampleBytesO : ∀ (n : ℕ) (shift acc : UInt64) (s : ChallengerState),
    (sampleBytesO sep n shift acc s).QueryBound n
  | 0, _, _, _ => queryBound_pure _ _
  | n + 1, shift, acc, s => by
    simp only [sampleBytesO]
    exact qb_bind_le (qb_sampleByteO sep s) (fun p => qb_sampleBytesO n _ _ p.2) (by omega)

theorem qb_sampleBitsO (s : ChallengerState) (bits : ℕ) :
    (sampleBitsO sep s bits).QueryBound 8 := by
  unfold sampleBitsO
  exact qb_bind_le (qb_sampleBytesO sep 8 0 0 s) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_sampleBaseWithO : ∀ (fuel : ℕ) (s : ChallengerState),
    (sampleBaseWithO sep fuel s).QueryBound (8 * fuel)
  | 0, _ => queryBound_pure _ _
  | fuel + 1, s => by
    simp only [sampleBaseWithO]
    split_ifs
    · exact queryBound_pure _ _
    · refine qb_bind_le (qb_sampleBytesO sep 8 0 0 s) (m := 8 * fuel) (fun p => ?_) (by omega)
      split
      · exact queryBound_pure _ _
      · exact qb_sampleBaseWithO fuel _

theorem qb_sampleExt3O (s : ChallengerState) : (sampleExt3O sep s).QueryBound extQ := by
  unfold sampleExt3O extQ
  refine qb_bind_le (qb_sampleBaseWithO sep _ s) (m := 2 * (8 * ChallengerState.rejectionFuel))
    (fun r₀ => ?_) (by omega)
  split
  · exact queryBound_pure _ _
  · refine qb_bind_le (qb_sampleBaseWithO sep _ _) (m := 8 * ChallengerState.rejectionFuel)
      (fun r₁ => ?_) (by omega)
    split
    · exact queryBound_pure _ _
    · refine qb_bind_le (qb_sampleBaseWithO sep _ _) (m := 0) (fun r₂ => ?_) (by omega)
      split <;> exact queryBound_pure _ _

theorem qb_sampleExtManyO : ∀ (n : ℕ) (s : ChallengerState),
    (sampleExtManyO sep n s).QueryBound (n * extQ)
  | 0, _ => queryBound_pure _ _
  | n + 1, s => by
    simp only [sampleExtManyO]
    refine qb_bind_le (qb_sampleExt3O sep s) (m := n * extQ) (fun p => ?_) (le_of_eq (by ring))
    exact qb_bind_le (qb_sampleExtManyO n p.2) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_scheduleO (s : ChallengerState) (mw mo : ℕ) :
    (scheduleO sep s mw mo).QueryBound
      ((tensorNumChallenges mw + tensorNumChallenges mo) * extQ) := by
  unfold scheduleO
  refine qb_bind_le (qb_sampleExtManyO sep _ s) (m := tensorNumChallenges mo * extQ)
    (fun p => ?_) (le_of_eq (by ring))
  exact qb_bind_le (qb_sampleExtManyO sep _ p.2) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_lookupChallengesO (s : ChallengerState) :
    (lookupChallengesO sep s).QueryBound (2 * extQ) := by
  unfold lookupChallengesO
  refine qb_bind_le (qb_sampleExt3O sep s) (m := extQ) (fun b => ?_) (by omega)
  exact qb_bind_le (qb_sampleExt3O sep _) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_grindO (bits : ℕ) : ∀ (fuel w : ℕ) (s : ChallengerState),
    (grindO sep bits fuel w s).QueryBound (8 * fuel)
  | 0, _, _ => queryBound_pure _ _
  | fuel + 1, w, s => by
    simp only [grindO]
    refine qb_bind_le (qb_sampleBitsO sep _ bits) (m := 8 * fuel) (fun p => ?_) (by omega)
    split_ifs
    · exact queryBound_pure _ _
    · exact qb_grindO bits fuel (w + 1) s

theorem qb_powO (bits fuel : ℕ) (s : ChallengerState) :
    (powO sep bits fuel s).QueryBound (8 * fuel) := by
  unfold powO
  split_ifs
  · exact queryBound_pure _ _
  · exact qb_grindO sep bits fuel 0 s

theorem qb_checkWitnessO (s : ChallengerState) (bits : ℕ) (w : Goldilocks) :
    (checkWitnessO sep s bits w).QueryBound 8 := by
  unfold checkWitnessO
  split_ifs
  · exact queryBound_pure _ _
  · exact queryBound_pure _ _
  · exact qb_bind_le (qb_sampleBitsO sep _ bits) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_powCheckO (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckO sep bits fuel s).QueryBound (8 * fuel + 8) := by
  unfold powCheckO
  refine qb_bind_le (qb_powO sep bits fuel s) (m := 8) (fun w => ?_) le_rfl
  exact qb_bind_le (qb_checkWitnessO sep s bits w.1) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_sampleIndicesO (bits : ℕ) : ∀ (count : ℕ) (s : ChallengerState),
    (sampleIndicesO sep bits count s).QueryBound (8 * count)
  | 0, _ => queryBound_pure _ _
  | count + 1, s => by
    simp only [sampleIndicesO]
    refine qb_bind_le (qb_sampleBitsO sep s bits) (m := 8 * count) (fun p => ?_) (by omega)
    exact qb_bind_le (qb_sampleIndicesO bits count p.2) (fun _ => queryBound_pure _ 0)
      (by omega)

end Challenger

/-! ## Query bounds of the salted trees -/

section Trees

/-- The query count of node `j` of a tree whose leaves are `d` layers below it: one leaf hash
at `d = 0`; otherwise two children, one compression and an injection of at most two queries. -/
def nodeQ : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * nodeQ d + 3

/-- The query budget of one node of a tree of log height `h`. -/
def treeQ (h : ℕ) : ℕ := 4 * 2 ^ h

theorem nodeQ_add_three_le : ∀ d, nodeQ d + 3 ≤ 4 * 2 ^ d
  | 0 => by norm_num [nodeQ]
  | d + 1 => by
    have := nodeQ_add_three_le d
    simp only [nodeQ, pow_succ]
    omega

theorem nodeQ_le_treeQ {d h : ℕ} (hd : d ≤ h) : nodeQ d ≤ treeQ h := by
  have h1 := nodeQ_add_three_le d
  have h2 : 2 ^ d ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hd
  unfold treeQ
  omega

variable (sep : DomainSep)

section Rows

variable {R : Type} (enc : Array R → ByteArray)

theorem qb_hashRowsO (row : Array R) : (hashRowsO sep enc row).QueryBound 1 :=
  queryBound_query _

theorem qb_compressO (a b : Digest) : (compressO sep a b).QueryBound 1 :=
  queryBound_query _

theorem qb_injectAtO (ms : List (Matrix R)) (h j : ℕ) (d : Digest) :
    (injectAtO sep enc ms h j d).QueryBound 2 := by
  unfold injectAtO
  split_ifs
  · exact qb_bind_le (qb_hashRowsO sep enc _) (fun _ => qb_compressO sep _ _) (by omega)
  · exact queryBound_pure _ _

theorem qb_nodeFromO (ms : List (Matrix R)) : ∀ (dist h j : ℕ),
    (nodeFromO sep enc ms dist h j).QueryBound (nodeQ dist)
  | 0, _, _ => qb_hashRowsO sep enc _
  | dist + 1, h, j => by
    simp only [nodeFromO]
    refine qb_bind_le (qb_nodeFromO ms dist (h + 1) (2 * j)) (m := nodeQ dist + 3)
      (fun a => ?_) (by simp only [nodeQ]; omega)
    refine qb_bind_le (qb_nodeFromO ms dist (h + 1) (2 * j + 1)) (m := 3) (fun b => ?_) le_rfl
    exact qb_bind_le (qb_compressO sep a b) (fun c => qb_injectAtO sep enc ms h j c) (by omega)

theorem qb_nodeO (ms : List (Matrix R)) (h j : ℕ) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (nodeO sep enc ms h j).QueryBound (treeQ t) := by
  unfold nodeO
  exact (qb_nodeFromO sep enc ms _ h j).mono (nodeQ_le_treeQ (by omega))

end Rows

theorem qb_mapO {α β : Type} (f : α → OracleComp ByteAns β) {b : ℕ} :
    ∀ (l : List α), (∀ a ∈ l, (f a).QueryBound b) → (mapO f l).QueryBound (l.length * b)
  | [], _ => queryBound_pure _ _
  | a :: as, hf => by
    simp only [mapO]
    refine qb_bind_le (hf a List.mem_cons_self) (m := as.length * b) (fun _ => ?_)
      (le_of_eq (by simp only [List.length_cons]; ring))
    exact qb_bind_le (qb_mapO f as fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun _ => queryBound_pure _ 0) (by omega)

theorem length_missingIdx_le : ∀ l : List ℕ, (missingIdx l).length ≤ l.length
  | [] => by simp [missingIdx]
  | [j] => by simp [missingIdx]
  | j :: k :: rest => by
    have h1 := length_missingIdx_le rest
    have h2 := length_missingIdx_le (k :: rest)
    simp only [missingIdx]
    split_ifs
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons] at h2 ⊢; omega

theorem length_parentIndices_le : ∀ l : List ℕ, (parentIndices l).length ≤ l.length
  | [] => by simp [parentIndices]
  | [j] => by simp [parentIndices]
  | j :: k :: rest => by
    have h1 := length_parentIndices_le rest
    have h2 := length_parentIndices_le (k :: rest)
    simp only [parentIndices]
    split_ifs
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons] at h2 ⊢; omega

/-- A pruned walk from a frontier of `n` nodes at log height `h` reads at most `h · n` sibling
digests: at most one per frontier node and level, and a frontier never grows. -/
theorem length_siblingPositions_le : ∀ (h : ℕ) (fr : List ℕ),
    (siblingPositions h fr).length ≤ h * fr.length
  | 0, _ => by simp [siblingPositions]
  | h + 1, fr => by
    have h1 := length_missingIdx_le fr
    have h2 := length_siblingPositions_le h (parentIndices fr)
    have h3 : h * (parentIndices fr).length ≤ h * fr.length :=
      Nat.mul_le_mul le_rfl (length_parentIndices_le fr)
    simp only [siblingPositions, List.length_append, List.length_map]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem length_frontierOf_le (indices : Array ℕ) : (frontierOf indices).length ≤ indices.size := by
  unfold frontierOf
  rw [Finset.length_sort]
  exact (List.toFinset_card_le (l := indices.toList)).trans (by simp)

section Salted

variable {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)

theorem qb_prunedProofO (ms : List (Matrix (T ⊕ Wire.Salt))) (indices : Array ℕ) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (prunedProofO sep enc ms indices).QueryBound (t * indices.size * treeQ t) := by
  unfold prunedProofO
  refine qb_bind_le (qb_mapO _ _ fun p _ => qb_nodeO sep enc ms p.1 p.2 ht)
    (fun _ => queryBound_pure _ 0) ?_
  have h1 := length_siblingPositions_le (Merkle.maxLogHeight (dimsOf ms).toList)
    (frontierOf indices)
  have h3 := Nat.mul_le_mul (h1.trans (Nat.mul_le_mul ht (length_frontierOf_le indices)))
    (le_refl (treeQ t))
  omega

theorem qb_hidingProofO (ms : List (Matrix T)) (salt : SaltTape) (indices : Array ℕ) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (hidingProofO sep enc ms salt indices).QueryBound (t * indices.size * treeQ t) := by
  unfold hidingProofO
  refine qb_bind_le (qb_prunedProofO sep enc _ indices (t := t) ?_)
    (fun _ => queryBound_pure _ 0) (by omega)
  rw [maxLogHeight_saltedMats]
  exact ht

theorem qb_saltedCommitO (ms : List (Matrix T)) (salt : SaltTape) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (saltedCommitO sep enc ms salt).QueryBound (treeQ t) := by
  unfold saltedCommitO rootO
  exact qb_nodeO sep enc _ 0 0 (by rw [maxLogHeight_saltedMats]; exact ht)

end Salted

end Trees

/-! ## The query bound of the honest prover -/

section Prover

/-- The query count of an opening of `q` indices in a tree of log height `h`. -/
def openQ (q h : ℕ) : ℕ := h * q * treeQ h

/-- The query count of one folding round: commitment, proof-of-work search and check, folding
challenge. -/
def stepQ (h fuel : ℕ) : ℕ := treeQ h + (8 * fuel + 8) + extQ

/-- The query count of the FRI part: schedule, `nR` rounds, final proof of work, `q` indices. -/
def friOutQ (q fuel h nR T : ℕ) : ℕ :=
  T * extQ + (nR * stepQ h fuel + (8 * fuel + 8 + 8 * q))

/-- **The query count of the honest prover**: the STARK part (three commitments, `β`, `γ`, `α`,
`ζ`), the FRI part, the replayed schedule, at most four input openings, and for each of the at
most `nR` round openings the replayed rounds before it and the opening. -/
def proverQ (q fuel h nR T : ℕ) : ℕ :=
  (3 * treeQ h + 4 * extQ) +
    (friOutQ q fuel h nR T + (T * extQ + (4 * openQ q h + nR * (nR * stepQ h fuel + openQ q h))))

/-- **Dimension bounds of an algebraic part.** Every committed matrix group (stage 1, stage 2,
quotient, every folding round, the fixed traces) has log height at most `h`; at every STARK run
the claims of its opened values give a folding schedule of at most `nR` rounds and a tensor
schedule of at most `T` extension samples. -/
structure DimsLe (pk : ProvingKey) (alg : HidingAlg) (h nR T : ℕ) : Prop where
  stage1 : Merkle.maxLogHeight (dimsOf alg.stage1).toList ≤ h
  stage2 : ∀ x y, Merkle.maxLogHeight (dimsOf (alg.stage2 x y)).toList ≤ h
  quotient : ∀ x y z, Merkle.maxLogHeight (dimsOf (alg.quotient x y z)).toList ≤ h
  fri : ∀ ch sched betas i,
    Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h
  fixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ h
  rounds : ∀ sr : StarkRun,
    (scheduleOfShape pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch)))).length ≤ nR
  tensor : ∀ sr : StarkRun,
    tensorNumChallenges (maxWidth (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch)))) +
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
        (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch)))) ≤ T

variable {alg : HidingAlg} {h : ℕ}

theorem qb_friStepO
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    (friStepO alg salts ch sched bits fuel i r).QueryBound (stepQ h fuel) := by
  unfold friStepO stepQ
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedExt3EntriesBytes _ _ (t := h)
    (hfri ch sched r.betas i)) (m := 8 * fuel + 8 + extQ) (fun commit => ?_) (by omega)
  refine qb_bind_le (qb_powCheckO .v6ZkSingle bits fuel _) (m := extQ) (fun pw => ?_) le_rfl
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_friRunO
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) :
    ∀ i, (friRunO alg salts ch sched bits fuel s i).QueryBound (i * stepQ h fuel)
  | 0 => queryBound_pure _ _
  | i + 1 => by
    simp only [friRunO]
    exact qb_bind_le (qb_friRunO hfri salts ch sched bits fuel s i)
      (fun r => qb_friStepO hfri salts ch sched bits fuel i r) (le_of_eq (by ring))

theorem qb_friOutO
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (params : FriParams) (salts : HidingSalts) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) {nR T : ℕ}
    (hr : (scheduleOfShape params (claimShape claims)).length ≤ nR)
    (ht : tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) ≤ T) :
    (friOutO params alg salts ch fuel claims s).QueryBound
      (friOutQ params.numQueries fuel h nR T) := by
  simp only [friOutO, friOutQ]
  refine qb_bind_le (qb_scheduleO .v6ZkSingle _ _ _)
    (m := nR * stepQ h fuel + (8 * fuel + 8 + 8 * params.numQueries)) (fun sched => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul ht le_rfl) _)
  refine qb_bind_le ((qb_friRunO hfri salts ch sched.1 params.commitPowBits fuel sched.2
    (scheduleOfShape params (claimShape claims)).length).mono (Nat.mul_le_mul hr le_rfl))
    (m := 8 * fuel + 8 + 8 * params.numQueries) (fun rr => ?_) le_rfl
  refine qb_bind_le (qb_powCheckO .v6ZkSingle _ fuel _) (m := 8 * params.numQueries)
    (fun pq => ?_) le_rfl
  exact qb_bind_le (qb_sampleIndicesO .v6ZkSingle _ _ _) (fun _ => queryBound_pure _ 0)
    (by omega)

theorem qb_starkRunO {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) :
    (starkRunO pk alg salts claims).QueryBound (3 * treeQ h + 4 * extQ) := by
  unfold starkRunO
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedEntriesBytes _ _ hd.stage1)
    (m := 2 * treeQ h + 4 * extQ) (fun c1 => ?_) (by omega)
  refine qb_bind_le (qb_lookupChallengesO .v6ZkSingle _) (m := 2 * treeQ h + 2 * extQ)
    (fun lc => ?_) (by omega)
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedEntriesBytes _ _ (hd.stage2 _ _))
    (m := treeQ h + 2 * extQ) (fun c2 => ?_) (by omega)
  refine qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (m := treeQ h + extQ) (fun alpha => ?_)
    (by omega)
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedEntriesBytes _ _ (hd.quotient _ _ _))
    (m := extQ) (fun c3 => ?_) (by omega)
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_inputOpeningO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape)
    (hb : Merkle.maxLogHeight (dimsOf b.1).toList ≤ h) :
    (inputOpeningO params shape indices b).QueryBound (openQ params.numQueries h) := by
  unfold inputOpeningO openQ
  refine qb_bind_le (qb_hidingProofO .v6ZkSingle saltedEntriesBytes b.1 b.2 _ hb)
    (fun _ => queryBound_pure _ 0) ?_
  simp only [inputIdx, Array.size_ofFn, Nat.add_zero, le_refl]

theorem qb_roundOpeningO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ)
    (hM : Merkle.maxLogHeight (dimsOf [M]).toList ≤ h) :
    (roundOpeningO numQueries arities salts indices M i).QueryBound (openQ numQueries h) := by
  unfold roundOpeningO openQ
  refine qb_bind_le (qb_hidingProofO .v6ZkSingle saltedExt3EntriesBytes [M] (salts.fri i) _ hM)
    (fun _ => queryBound_pure _ 0) ?_
  simp only [Array.size_ofFn, Nat.add_zero, le_refl]

theorem length_inputBatches_le (pk : ProvingKey) (salts : HidingSalts) (ch : StarkChal) :
    (inputBatches pk alg salts ch).length ≤ 4 := by
  unfold inputBatches
  split <;> simp

theorem maxLogHeight_inputBatches {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (ch : StarkChal) :
    ∀ b ∈ inputBatches pk alg salts ch, Merkle.maxLogHeight (dimsOf b.1).toList ≤ h := by
  intro b hb
  unfold inputBatches at hb
  rcases List.mem_append.mp hb with hb | hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hd.stage1
    · exact hd.stage2 _ _
    · exact hd.quotient _ _ _
  · split at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      exact hd.fixed
    · simp at hb

/-- **The query bound of the honest prover** under the dimension bounds `DimsLe`. -/
theorem qb_hidingSingleProofO {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) :
    (hidingSingleProofO pk alg salts claims fuel).QueryBound
      (proverQ pk.pub.sys.fri.numQueries fuel h nR T) := by
  simp only [hidingSingleProofO, proverQ]
  refine qb_bind_le (qb_starkRunO hd salts claims) (fun sr => ?_) le_rfl
  have hr := hd.rounds sr
  have ht := hd.tensor sr
  refine qb_bind_le (qb_friOutO hd.fri _ salts sr.ch fuel _ sr.state hr ht) (fun fr => ?_) le_rfl
  refine qb_bind_le (qb_scheduleO .v6ZkSingle _ _ _) (fun sch => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul ht le_rfl) _)
  refine qb_bind_le (qb_mapO _ _ fun b hb =>
      qb_inputOpeningO _ _ _ b (maxLogHeight_inputBatches hd salts sr.ch b hb))
    (fun ins => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul (length_inputBatches_le pk salts sr.ch) le_rfl) _)
  refine qb_bind_le (qb_mapO (b := nR * stepQ h fuel + openQ pk.pub.sys.fri.numQueries h) _ _
      fun i hi => ?_) (fun _ => queryBound_pure _ 0) ?_
  · have hi' : i ≤ nR := le_of_lt (lt_of_lt_of_le (List.mem_range.mp hi) hr)
    exact qb_bind_le ((qb_friRunO hd.fri salts sr.ch fr.sched _ fuel sch.2 i).mono
      (Nat.mul_le_mul hi' le_rfl)) (fun rr => qb_roundOpeningO _ _ salts _ _ i (hd.fri _ _ _ _))
      le_rfl
  · rw [List.length_range, Nat.add_zero]
    exact Nat.mul_le_mul hr le_rfl

theorem qb_hidingSingleProve {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) :
    (hidingSingleProve pk alg salts claims fuel).QueryBound
      (proverQ pk.pub.sys.fri.numQueries fuel h nR T) := by
  unfold hidingSingleProve
  exact qb_bind_le (qb_hidingSingleProofO hd salts claims fuel) (fun _ => queryBound_pure _ 0)
    (by omega)

/-- **`WholeQueryBound` with an explicit count.** If every algebraic part `algOf wt r` meets
the dimension bounds `DimsLe … h nR T`, the whole prover makes at most
`proverQ q fuel h nR T` queries on every path, `q` the number of FRI queries of the key. -/
theorem wholeQueryBound_of_dims {n w S P R WR : ℕ}
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (nF H L : ℕ) {nR T : ℕ}
    (hd : ∀ wt r, DimsLe pk (algOf wt r) h nR T) :
    WholeQueryBound C pk fuel algOf nF H L (proverQ pk.pub.sys.fri.numQueries fuel h nR T) :=
  fun cl wt ρ => qb_hidingSingleProve (hd wt ρ.1) (saltsOf ρ.2) cl fuel

end Prover

/-! ## Hidden keys against a fixed run -/

section HiddenCount

universe u v

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)]

open Classical in
/-- **A fixed run rarely ends on a hidden key.** If every fixed key is hidden for at most a
fraction `δ` of the `s`, a computation with at most `Q` queries run from the log `C` ends with a
key hidden at `s` in its log with average probability at most `(Q + |C|) · δ`: its final log
holds at most `Q + |C|` keys, none of which depends on `s`. -/
theorem avg_prob_hidden_le {Ω α : Type*} [Fintype Ω] (Hk : Ω → X → Prop) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hH : ∀ x, ((Finset.univ.filter fun s => Hk s x).card : ℝ) / Fintype.card Ω ≤ δ)
    {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q) (C : Log Y) :
    avg (fun s => prob (fun _ L => ∃ x ∈ L.keys, Hk s x) c C) ≤ (Q + C.length) * δ := by
  unfold prob
  rw [← expect_avg]
  refine expect_le_of_outcome fun a L hout => ?_
  obtain ⟨T, rfl, hTlen⟩ := hout.exists_append hc
  refine (avg_mono (g := fun s => if ∃ x ∈ (C ++ T).keys, Hk s x then (1 : ℝ) else 0)
    fun s => ?_).trans ?_
  · by_cases hE : ∃ x ∈ (C ++ T).keys, Hk s x
    · simp only [hE, ↓reduceIte, le_refl]
    · simp only [hE, ↓reduceIte, le_refl]
  · refine (avg_ind_exists_le (C ++ T).keys (fun x s => Hk s x) fun x _ => hH x).trans ?_
    have hT : (T.length : ℝ) ≤ Q := by exact_mod_cast hTlen
    have hk : ((C ++ T).keys.length : ℝ) ≤ Q + C.length := by
      have e : (C ++ T).keys.length = C.length + T.length := by simp [List.keys]
      rw [e]
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right hk hδ

end HiddenCount

/-! ## Repeated queries -/

section Repeat

universe u v w

variable {X : Type u} {Ans : Type v} [DecidableEq X] [Inhabited Ans]

/-- The key of the first query of a computation, if it makes one. -/
def firstKey {α : Type w} : OracleComp (fun _ : X => Ans) α → Option X
  | .pure _ => none
  | .queryBind x _ => some x

omit [DecidableEq X] [Inhabited Ans] in
theorem firstKey_bind {α β : Type w} {c : OracleComp (fun _ : X => Ans) α} {x : X}
    (hc : firstKey c = some x) (g : α → OracleComp (fun _ : X => Ans) β) :
    firstKey (c.bind g) = some x := by
  cases c with
  | pure a => exact absurd hc (by simp [firstKey])
  | queryBind y k => exact hc

theorem dlookup_eq_none_of_progFresh {α : Type w} {c : OracleComp (fun _ : X => Ans) α} {x : X}
    (hc : firstKey c = some x) {l : Log (fun _ : X => Ans)} {ω : List Ans}
    (h : ProgFresh c l ω) : l.dlookup x = none := by
  cases c with
  | pure a => exact absurd hc (by simp [firstKey])
  | queryBind y k =>
    have hy : y = x := Option.some.inj hc
    subst hy
    obtain ⟨hx, -⟩ := h
    exact hx

theorem progRun_queryBind_fresh' {α : Type w} {x : X} {l : Log (fun _ : X => Ans)}
    (hx : l.dlookup x = none) (k : Ans → OracleComp (fun _ : X => Ans) α) (ω : List Ans) :
    progRun (.queryBind x k) l ω =
      progRun (k (ω.headD default)) (l ++ [⟨x, ω.headD default⟩]) ω.tail := by
  cases ω with
  | nil => exact progRun_queryBind_of_fresh_nil hx k
  | cons y ω => exact progRun_queryBind_of_fresh hx k y ω

/-- The log of a programmed run extends the log it starts from. -/
theorem prefix_progRun {α : Type w} (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans), l <+: (progRun c l ω).2 := by
  induction c with
  | pure a => exact fun l _ => List.prefix_refl l
  | queryBind x k ih =>
    intro l ω
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx]
      exact ih y l ω
    | none =>
      rw [progRun_queryBind_fresh' hx]
      exact (List.prefix_append l _).trans (ih _ _ _)

/-- Freshness of a programmed run of `c.bind g` gives freshness of `c` and of the continuation
from the log and result of `c`, on some remaining stream. -/
theorem progFresh_bind {α β : Type w} {g : α → OracleComp (fun _ : X => Ans) β}
    (c : OracleComp (fun _ : X => Ans) α) :
    ∀ {l : Log (fun _ : X => Ans)} {ω : List Ans}, ProgFresh (c.bind g) l ω →
      ProgFresh c l ω ∧ ∃ ω', ProgFresh (g (progRun c l ω).1) (progRun c l ω).2 ω' := by
  induction c with
  | pure a =>
    intro l ω h
    exact ⟨trivial, ω, h⟩
  | queryBind x k ih =>
    intro l ω h
    obtain ⟨hx, hk⟩ := h
    obtain ⟨h1, ω', h2⟩ := ih (ω.headD default) hk
    refine ⟨⟨hx, h1⟩, ω', ?_⟩
    rw [progRun_queryBind_fresh' hx]
    exact h2

omit [Inhabited Ans] in
theorem dlookup_ne_none_of_prefix {x : X} {y : Ans} {l l' : Log (fun _ : X => Ans)}
    (h : l ++ [⟨x, y⟩] <+: l') : l'.dlookup x ≠ none := by
  intro hn
  rw [List.dlookup_eq_none] at hn
  exact hn (List.mem_keys_of_mem
    (h.subset (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))))

/-- **A repeated first query is never fresh.** If `c` queries `x` first and every continuation
`g b` queries `x` first again, no programmed run of `(c.bind f).bind g` is fresh: the first query
logs `x`, logs only grow, and the later query finds it. -/
theorem not_progFresh_repeat {α β γ : Type w} {c : OracleComp (fun _ : X => Ans) α}
    {f : α → OracleComp (fun _ : X => Ans) β} {g : β → OracleComp (fun _ : X => Ans) γ}
    {x : X} (hc : firstKey c = some x) (hg : ∀ b, firstKey (g b) = some x)
    (l : Log (fun _ : X => Ans)) (ω : List Ans) :
    ¬ ProgFresh ((c.bind f).bind g) l ω := by
  intro h
  cases c with
  | pure a => exact absurd hc (by simp [firstKey])
  | queryBind y k =>
    have hy : y = x := Option.some.inj hc
    subst hy
    obtain ⟨-, hk⟩ := h
    have hk' : ProgFresh (((k (ω.headD default)).bind f).bind g)
        (l ++ [⟨y, ω.headD default⟩]) ω.tail := hk
    obtain ⟨-, ω', h2⟩ := progFresh_bind ((k (ω.headD default)).bind f) hk'
    have hp := prefix_progRun ((k (ω.headD default)).bind f) (l ++ [⟨y, ω.headD default⟩])
      ω.tail
    exact dlookup_ne_none_of_prefix hp (dlookup_eq_none_of_progFresh (hg _) h2)

end Repeat

/-! ## The honest prover repeats its schedule queries -/

section Schedule

variable (sep : DomainSep)

theorem observe3_output (s : ChallengerState) (o : Observation Goldilocks Ext Digest) :
    (s.observe3 o).output = [] := by
  cases o <;> rfl

theorem observe3_exhausted (s : ChallengerState) (o : Observation Goldilocks Ext Digest) :
    (s.observe3 o).exhausted = s.exhausted := by
  cases o <;> rfl

theorem obs3_exhausted :
    ∀ (s : ChallengerState) (obs : List (Observation Goldilocks Ext Digest)),
      (obs3 s obs).exhausted = s.exhausted
  | _, [] => rfl
  | s, o :: obs => by
    show (obs3 (s.observe3 o) obs).exhausted = _
    rw [obs3_exhausted (s.observe3 o) obs, observe3_exhausted]

theorem obs3_output :
    ∀ (s : ChallengerState) (o : Observation Goldilocks Ext Digest)
      (obs : List (Observation Goldilocks Ext Digest)), (obs3 s (o :: obs)).output = []
  | s, o, [] => observe3_output s o
  | s, o, o' :: obs => obs3_output (s.observe3 o) o' obs

theorem obs3_output_of_ne_nil (s : ChallengerState)
    {obs : List (Observation Goldilocks Ext Digest)} (h : obs ≠ []) : (obs3 s obs).output = [] := by
  cases obs with
  | nil => exact absurd rfl h
  | cons o obs => exact obs3_output s o obs

theorem firstKey_sampleByteO (s : ChallengerState) (hout : s.output = []) :
    firstKey (sampleByteO sep s) = some (sep.transcriptInput s.input) := by
  obtain ⟨input, output, ex⟩ := s
  cases hout
  rfl

theorem firstKey_sampleBytesO (n : ℕ) (shift acc : UInt64) (s : ChallengerState)
    (hout : s.output = []) :
    firstKey (sampleBytesO sep (n + 1) shift acc s) = some (sep.transcriptInput s.input) :=
  firstKey_bind (firstKey_sampleByteO sep s hout) _

theorem firstKey_sampleBaseWithO (fuel : ℕ) (s : ChallengerState) (hex : s.exhausted = false)
    (hout : s.output = []) :
    firstKey (sampleBaseWithO sep (fuel + 1) s) = some (sep.transcriptInput s.input) := by
  simp only [sampleBaseWithO, hex, Bool.false_eq_true, ↓reduceIte]
  exact firstKey_bind (firstKey_sampleBytesO sep 7 0 0 s hout) _

theorem firstKey_sampleExt3O (s : ChallengerState) (hex : s.exhausted = false)
    (hout : s.output = []) :
    firstKey (sampleExt3O sep s) = some (sep.transcriptInput s.input) := by
  unfold sampleExt3O
  rw [show ChallengerState.rejectionFuel = 255 + 1 from rfl]
  exact firstKey_bind (firstKey_sampleBaseWithO sep 255 s hex hout) _

theorem firstKey_scheduleO (s : ChallengerState) (mw mo : ℕ) (hex : s.exhausted = false)
    (hout : s.output = []) (hn : 0 < tensorNumChallenges mw) :
    firstKey (scheduleO sep s mw mo) = some (sep.transcriptInput s.input) := by
  obtain ⟨n, hn'⟩ : ∃ n, tensorNumChallenges mw = n + 1 :=
    ⟨tensorNumChallenges mw - 1, by omega⟩
  unfold scheduleO
  rw [hn']
  exact firstKey_bind (firstKey_bind (firstKey_sampleExt3O sep s hex hout) _) _

/-- **The programmed honest run is not fresh.** Let `sr` be the STARK part of the programmed
run. If its final state is not exhausted, its claims have a value and the tensor schedule has a
column challenge, the prover's second sampling of the schedule (`scheduleO` in
`hidingSingleProofO`, after the same sampling at the start of `friOutO`) repeats a query. -/
theorem not_progFresh_hidingSingleProofO (pk : ProvingKey) (alg : HidingAlg)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (l : Log ByteAns) (ω : List Digest)
    (hex : (progRun (starkRunO pk alg salts claims) l ω).1.state.exhausted = false)
    (hcv : (claimValues (claimsOfRun pk.pub (progRun (starkRunO pk alg salts claims) l ω).1
      (alg.opened (progRun (starkRunO pk alg salts claims) l ω).1.ch))).toList ≠ [])
    (htn : 0 < tensorNumChallenges (maxWidth (claimShape
      (claimsOfRun pk.pub (progRun (starkRunO pk alg salts claims) l ω).1
        (alg.opened (progRun (starkRunO pk alg salts claims) l ω).1.ch))))) :
    ¬ ProgFresh (hidingSingleProofO pk alg salts claims fuel) l ω := by
  intro h
  obtain ⟨-, ω', h2⟩ := progFresh_bind (starkRunO pk alg salts claims) h
  have hne : ((claimValues (claimsOfRun pk.pub (progRun (starkRunO pk alg salts claims) l ω).1
      (alg.opened (progRun (starkRunO pk alg salts claims) l ω).1.ch))).toList.map
        (Observation.ext : Ext → Observation Goldilocks Ext Digest)) ≠ [] := by
    simpa using hcv
  have hfk := firstKey_scheduleO .v6ZkSingle _ _
    (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (claimShape
      (claimsOfRun pk.pub (progRun (starkRunO pk alg salts claims) l ω).1
        (alg.opened (progRun (starkRunO pk alg salts claims) l ω).1.ch))))
    ((obs3_exhausted _ _).trans hex) (obs3_output_of_ne_nil _ hne) htn
  refine absurd h2 (not_progFresh_repeat hfk ?_ _ _)
  intro b
  exact firstKey_bind hfk _

/-- The same for the bytes of the honest proof. -/
theorem not_progFresh_hidingSingleProve (pk : ProvingKey) (alg : HidingAlg)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (l : Log ByteAns) (ω : List Digest)
    (hex : (progRun (starkRunO pk alg salts claims) l ω).1.state.exhausted = false)
    (hcv : (claimValues (claimsOfRun pk.pub (progRun (starkRunO pk alg salts claims) l ω).1
      (alg.opened (progRun (starkRunO pk alg salts claims) l ω).1.ch))).toList ≠ [])
    (htn : 0 < tensorNumChallenges (maxWidth (claimShape
      (claimsOfRun pk.pub (progRun (starkRunO pk alg salts claims) l ω).1
        (alg.opened (progRun (starkRunO pk alg salts claims) l ω).1.ch))))) :
    ¬ ProgFresh (hidingSingleProve pk alg salts claims fuel) l ω := fun h =>
  not_progFresh_hidingSingleProofO pk alg salts claims fuel l ω hex hcv htn
    (progFresh_bind (hidingSingleProofO pk alg salts claims fuel) h).1

end Schedule

end CertiFri.Zk.WholeProof
