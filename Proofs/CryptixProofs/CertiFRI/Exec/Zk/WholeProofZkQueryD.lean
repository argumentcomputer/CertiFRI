import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoQuery

/-!
# Tighter query bounds of the memoized and plain provers

Two corrections to `memoQ` and `proverQ`:

* **Openings.** A pruned opening of `q` indices in a tree of log height `M ≤ h` reads, per level
  `ℓ = 1, …, M` from the leaves' parent level up, at most one sibling per frontier node, and a
  sibling at log height `ℓ` is a node `M - ℓ` layers above its leaves, which costs at most
  `nodeQ (M - ℓ)` queries. With `nodeQ d + 3 ≤ 4 · 2 ^ d`, the levels sum to
  `Σ_{d < M} nodeQ d ≤ 4 · 2 ^ M ≤ treeQ h` per frontier node (`sum_siblingCost_le`), so an
  opening costs at most `openQD q h = q · treeQ h` instead of `h · q · treeQ h`.
* **Commit-round proofs of work.** A proof-of-work check of `0` bits makes no query
  (`qb_powCheckMOD`, `qb_powCheckOD`), so a folding round costs
  `stepQD h fuel cb = treeQ h + powQ cb fuel + extQ` with `powQ 0 fuel = 0` and
  `powQ cb fuel = 8 · fuel + 8` otherwise, `cb` the commit-round bits.

`memoQD` and `proverQD` are `memoQ` and `proverQ` with these two counts
(`qb_hidingSingleProveMOWithD`, `qb_hidingSingleProofOD`); for `1 ≤ h` both are below the
old counts (`memoQD_le_memoQ`, `proverQD_le_proverQ`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Counts -/

/-- The query count of an opening of `q` indices in a tree of log height `h`. -/
def openQD (q h : ℕ) : ℕ := q * treeQ h

/-- The query count of a proof-of-work search and check of `bits` bits. -/
def powQ (bits fuel : ℕ) : ℕ := if bits = 0 then 0 else 8 * fuel + 8

/-- The query count of one folding round with `cb`-bit proofs of work. -/
def stepQD (h fuel cb : ℕ) : ℕ := treeQ h + powQ cb fuel + extQ

/-- The query count of the FRI part: schedule, `nR` rounds, final proof of work, `q` indices. -/
def friOutQD (q fuel cb h nR T : ℕ) : ℕ :=
  T * extQ + (nR * stepQD h fuel cb + (8 * fuel + 8 + 8 * q))

/-- The query count of the memoized prover. -/
def memoQD (q fuel cb h nR T : ℕ) : ℕ :=
  (3 * treeQ h + 4 * extQ) + (friOutQD q fuel cb h nR T + (4 * openQD q h + nR * openQD q h))

/-- The query count of the plain prover. -/
def proverQD (q fuel cb h nR T : ℕ) : ℕ :=
  (3 * treeQ h + 4 * extQ) +
    (friOutQD q fuel cb h nR T +
      (T * extQ + (4 * openQD q h + nR * (nR * stepQD h fuel cb + openQD q h))))

theorem powQ_le (bits fuel : ℕ) : powQ bits fuel ≤ 8 * fuel + 8 := by
  unfold powQ
  split_ifs <;> omega

theorem openQD_le (q : ℕ) {h : ℕ} (hh : 1 ≤ h) : openQD q h ≤ openQ q h := by
  unfold openQD openQ
  calc q * treeQ h = 1 * q * treeQ h := by ring
    _ ≤ h * q * treeQ h := by gcongr

theorem stepQD_le (h fuel cb : ℕ) : stepQD h fuel cb ≤ stepQ h fuel := by
  unfold stepQD stepQ
  have := powQ_le cb fuel
  omega

theorem friOutQD_le (q fuel cb h nR T : ℕ) : friOutQD q fuel cb h nR T ≤ friOutQ q fuel h nR T := by
  unfold friOutQD friOutQ
  have := Nat.mul_le_mul_left nR (stepQD_le h fuel cb)
  omega

theorem memoQD_le_memoQ (q fuel cb : ℕ) {h : ℕ} (nR T : ℕ) (hh : 1 ≤ h) :
    memoQD q fuel cb h nR T ≤ memoQ q fuel h nR T := by
  unfold memoQD memoQ
  have h1 := friOutQD_le q fuel cb h nR T
  have h2 := openQD_le q hh
  have h3 := Nat.mul_le_mul_left nR h2
  omega

theorem proverQD_le_proverQ (q fuel cb : ℕ) {h : ℕ} (nR T : ℕ) (hh : 1 ≤ h) :
    proverQD q fuel cb h nR T ≤ proverQ q fuel h nR T := by
  unfold proverQD proverQ
  have h1 := friOutQD_le q fuel cb h nR T
  have h2 := openQD_le q hh
  have h3 := Nat.mul_le_mul_left nR (stepQD_le h fuel cb)
  have h4 := Nat.mul_le_mul_left nR (Nat.add_le_add h3 h2)
  omega

/-! ## Pruned openings -/

section Pruned

/-- `mapO` with a bound per element: the sum of the bounds. -/
theorem qb_mapO_sum {α β : Type} (f : α → OracleComp ByteAns β) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).QueryBound (b a)) → (mapO f l).QueryBound (l.map b).sum
  | [], _ => queryBound_pure _ _
  | a :: as, hf => by
    simp only [mapO, List.map_cons, List.sum_cons]
    refine qb_bind_le (hf a List.mem_cons_self) (m := (as.map b).sum) (fun _ => ?_) le_rfl
    exact qb_bind_le (qb_mapO_sum f b as fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun _ => queryBound_pure _ 0) (by omega)

theorem sum_map_const {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.succ_mul, Nat.add_comm]

/-- **The sibling nodes of a pruned walk** from a frontier of `n` nodes at log height `h ≤ M`
cost at most `n · (4 · 2 ^ M - 4 · 2 ^ (M - h))` queries in a tree of log height `M`. -/
theorem sum_siblingCost_le (M : ℕ) : ∀ (h : ℕ) (fr : List ℕ), h ≤ M →
    ((siblingPositions h fr).map fun p => nodeQ (M - p.1)).sum + fr.length * (4 * 2 ^ (M - h)) ≤
      fr.length * (4 * 2 ^ M)
  | 0, fr, _ => by simp [siblingPositions]
  | h + 1, fr, hh => by
    have ih := sum_siblingCost_le M h (parentIndices fr) (by omega)
    have hmi := length_missingIdx_le fr
    have hpf := length_parentIndices_le fr
    have hX : 2 ^ (M - h) = 2 * 2 ^ (M - (h + 1)) := by
      rw [show M - h = (M - (h + 1)) + 1 by omega, pow_succ]
      ring
    have hY : 2 ^ (M - h) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn := nodeQ_add_three_le (M - (h + 1))
    simp only [siblingPositions, List.map_append, List.map_map, List.sum_append]
    have e : ((missingIdx fr).map ((fun p : ℕ × ℕ => nodeQ (M - p.1)) ∘ fun j => (h + 1, j))).sum =
        (missingIdx fr).length * nodeQ (M - (h + 1)) := by
      rw [show ((fun p : ℕ × ℕ => nodeQ (M - p.1)) ∘ fun j => (h + 1, j)) =
        fun _ => nodeQ (M - (h + 1)) from rfl]
      exact sum_map_const _ _
    rw [e]
    set S := ((siblingPositions h (parentIndices fr)).map fun p => nodeQ (M - p.1)).sum
    set X := 2 ^ (M - (h + 1))
    set Y := 2 ^ M
    set a := fr.length
    set pf := (parentIndices fr).length
    set mi := (missingIdx fr).length
    rw [hX] at ih hY
    have h1 : mi * nodeQ (M - (h + 1)) ≤ a * (4 * X) :=
      Nat.mul_le_mul hmi (by omega)
    have h2 : S + a * (4 * (2 * X)) ≤ a * (4 * Y) := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hpf
      rw [he]
      have : e * (4 * (2 * X)) ≤ e * (4 * Y) := Nat.mul_le_mul_left e (by omega)
      nlinarith
    nlinarith

variable (sep : DomainSep)

theorem qb_nodeFromO_le {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R)) (h j : ℕ) :
    (nodeO sep enc ms h j).QueryBound (nodeQ (Merkle.maxLogHeight (dimsOf ms).toList - h)) := by
  unfold nodeO
  exact qb_nodeFromO sep enc ms _ h j

theorem qb_nodeMO_le {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))
    (tb : NodeTable) (h j : ℕ) :
    (nodeMO sep enc ms tb h j).QueryBound (nodeQ (Merkle.maxLogHeight (dimsOf ms).toList - h)) := by
  unfold nodeMO
  split
  · exact queryBound_pure _ _
  · exact qb_nodeFromO_le sep enc ms h j

theorem sum_prunedCost_le {R : Type} (ms : List (Matrix R)) (indices : Array ℕ) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    ((siblingPositions (Merkle.maxLogHeight (dimsOf ms).toList) (frontierOf indices)).map
      fun p => nodeQ (Merkle.maxLogHeight (dimsOf ms).toList - p.1)).sum ≤
        indices.size * treeQ t := by
  have h1 := sum_siblingCost_le (Merkle.maxLogHeight (dimsOf ms).toList)
    (Merkle.maxLogHeight (dimsOf ms).toList) (frontierOf indices) le_rfl
  have h2 := length_frontierOf_le indices
  have h3 : 2 ^ Merkle.maxLogHeight (dimsOf ms).toList ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by norm_num) ht
  have h4 := Nat.mul_le_mul h2 (Nat.mul_le_mul_left 4 h3)
  unfold treeQ
  omega

variable {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)

theorem qb_prunedProofMOD (ms : List (Matrix (T ⊕ Wire.Salt))) (tb : NodeTable)
    (indices : Array ℕ) {t : ℕ} (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (prunedProofMO sep enc ms tb indices).QueryBound (indices.size * treeQ t) := by
  unfold prunedProofMO
  refine qb_bind_le (qb_mapO_sum _ (fun p => nodeQ (Merkle.maxLogHeight (dimsOf ms).toList - p.1))
    _ fun p _ => qb_nodeMO_le sep enc ms tb p.1 p.2) (fun _ => queryBound_pure _ 0) ?_
  have := sum_prunedCost_le ms indices ht
  omega

theorem qb_prunedProofOD (ms : List (Matrix (T ⊕ Wire.Salt))) (indices : Array ℕ) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (prunedProofO sep enc ms indices).QueryBound (indices.size * treeQ t) := by
  unfold prunedProofO
  refine qb_bind_le (qb_mapO_sum _ (fun p => nodeQ (Merkle.maxLogHeight (dimsOf ms).toList - p.1))
    _ fun p _ => qb_nodeFromO_le sep enc ms p.1 p.2) (fun _ => queryBound_pure _ 0) ?_
  have := sum_prunedCost_le ms indices ht
  omega

theorem qb_hidingProofMOD (ms : List (Matrix T)) (salt : SaltTape) (tb : NodeTable)
    (indices : Array ℕ) {t : ℕ} (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (hidingProofMO sep enc ms salt tb indices).QueryBound (indices.size * treeQ t) := by
  unfold hidingProofMO
  refine qb_bind_le (qb_prunedProofMOD sep enc _ tb indices (t := t) ?_)
    (fun _ => queryBound_pure _ 0) (by omega)
  rw [maxLogHeight_saltedMats]
  exact ht

theorem qb_hidingProofOD (ms : List (Matrix T)) (salt : SaltTape) (indices : Array ℕ) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (hidingProofO sep enc ms salt indices).QueryBound (indices.size * treeQ t) := by
  unfold hidingProofO
  refine qb_bind_le (qb_prunedProofOD sep enc _ indices (t := t) ?_)
    (fun _ => queryBound_pure _ 0) (by omega)
  rw [maxLogHeight_saltedMats]
  exact ht

end Pruned

/-! ## Proofs of work -/

section Pow

variable (sep : DomainSep)

theorem qb_powCheckMOD (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckMO sep bits fuel s).QueryBound (powQ bits fuel) := by
  by_cases hb : bits = 0
  · simp only [powQ, hb, ↓reduceIte]
    unfold powCheckMO
    split_ifs with h1 h2
    · exact queryBound_pure _ _
    · exact queryBound_pure _ _
    · exact absurd rfl h2
  · simp only [powQ, hb, ↓reduceIte]
    exact qb_powCheckMO sep bits fuel s

theorem qb_powCheckOD (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckO sep bits fuel s).QueryBound (powQ bits fuel) := by
  by_cases hb : bits = 0
  · simp only [powQ, hb, ↓reduceIte]
    unfold powCheckO
    refine qb_bind_le (n := 0) (m := 0) ?_ (fun w => ?_) le_rfl
    · unfold powO
      simp only [true_or, ↓reduceIte]
      exact queryBound_pure _ _
    · refine qb_bind_le (n := 0) (m := 0) ?_ (fun _ => queryBound_pure _ 0) le_rfl
      unfold checkWitnessO
      split_ifs with h1 h2
      · exact queryBound_pure _ _
      · exact queryBound_pure _ _
      · exact absurd rfl h2
  · simp only [powQ, hb, ↓reduceIte]
    exact qb_powCheckO sep bits fuel s

end Pow

/-! ## The provers -/

section Prover

variable {alg : HidingAlg} {h : ℕ}

theorem qb_friStepMOD
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    (friStepMO alg salts ch sched bits fuel i r).QueryBound (stepQD h fuel bits) := by
  unfold friStepMO stepQD
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes _ _ (t := h)
    (hfri ch sched r.betas i)) (m := powQ bits fuel + extQ) (fun ct => ?_) (by omega)
  refine qb_bind_le (qb_powCheckMOD .v6ZkSingle bits fuel _) (m := extQ) (fun pw => ?_) le_rfl
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_friRunMOD
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) :
    ∀ i, (friRunMO alg salts ch sched bits fuel s i).QueryBound (i * stepQD h fuel bits)
  | 0 => queryBound_pure _ _
  | i + 1 => by
    simp only [friRunMO]
    refine qb_bind_le (qb_friRunMOD hfri salts ch sched bits fuel s i) (m := stepQD h fuel bits)
      (fun rl => ?_) (le_of_eq (by ring))
    exact qb_bind_le (qb_friStepMOD hfri salts ch sched bits fuel i rl.1)
      (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_friStepOD
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    (friStepO alg salts ch sched bits fuel i r).QueryBound (stepQD h fuel bits) := by
  unfold friStepO stepQD
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedExt3EntriesBytes _ _ (t := h)
    (hfri ch sched r.betas i)) (m := powQ bits fuel + extQ) (fun commit => ?_) (by omega)
  refine qb_bind_le (qb_powCheckOD .v6ZkSingle bits fuel _) (m := extQ) (fun pw => ?_) le_rfl
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_friRunOD
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) :
    ∀ i, (friRunO alg salts ch sched bits fuel s i).QueryBound (i * stepQD h fuel bits)
  | 0 => queryBound_pure _ _
  | i + 1 => by
    simp only [friRunO]
    exact qb_bind_le (qb_friRunOD hfri salts ch sched bits fuel s i)
      (fun r => qb_friStepOD hfri salts ch sched bits fuel i r) (le_of_eq (by ring))

theorem qb_friOutMOD
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (params : FriParams) (salts : HidingSalts) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) {nR T : ℕ}
    (hr : (scheduleOfShape params (claimShape claims)).length ≤ nR)
    (ht : tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) ≤ T) :
    (friOutMO params alg salts ch fuel claims s).QueryBound
      (friOutQD params.numQueries fuel params.commitPowBits h nR T) := by
  simp only [friOutMO, friOutQD]
  refine qb_bind_le (qb_scheduleO .v6ZkSingle _ _ _)
    (m := nR * stepQD h fuel params.commitPowBits + (8 * fuel + 8 + 8 * params.numQueries))
    (fun sched => ?_) (Nat.add_le_add_right (Nat.mul_le_mul ht le_rfl) _)
  refine qb_bind_le ((qb_friRunMOD hfri salts ch sched.1 params.commitPowBits fuel sched.2
    (scheduleOfShape params (claimShape claims)).length).mono (Nat.mul_le_mul hr le_rfl))
    (m := 8 * fuel + 8 + 8 * params.numQueries) (fun rr => ?_) le_rfl
  refine qb_bind_le (qb_powCheckMO .v6ZkSingle _ fuel _) (m := 8 * params.numQueries)
    (fun pq => ?_) le_rfl
  exact qb_bind_le (qb_sampleIndicesO .v6ZkSingle _ _ _) (fun _ => queryBound_pure _ 0)
    (by omega)

theorem qb_friOutOD
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (params : FriParams) (salts : HidingSalts) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) {nR T : ℕ}
    (hr : (scheduleOfShape params (claimShape claims)).length ≤ nR)
    (ht : tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) ≤ T) :
    (friOutO params alg salts ch fuel claims s).QueryBound
      (friOutQD params.numQueries fuel params.commitPowBits h nR T) := by
  simp only [friOutO, friOutQD]
  refine qb_bind_le (qb_scheduleO .v6ZkSingle _ _ _)
    (m := nR * stepQD h fuel params.commitPowBits + (8 * fuel + 8 + 8 * params.numQueries))
    (fun sched => ?_) (Nat.add_le_add_right (Nat.mul_le_mul ht le_rfl) _)
  refine qb_bind_le ((qb_friRunOD hfri salts ch sched.1 params.commitPowBits fuel sched.2
    (scheduleOfShape params (claimShape claims)).length).mono (Nat.mul_le_mul hr le_rfl))
    (m := 8 * fuel + 8 + 8 * params.numQueries) (fun rr => ?_) le_rfl
  refine qb_bind_le (qb_powCheckO .v6ZkSingle _ fuel _) (m := 8 * params.numQueries)
    (fun pq => ?_) le_rfl
  exact qb_bind_le (qb_sampleIndicesO .v6ZkSingle _ _ _) (fun _ => queryBound_pure _ 0)
    (by omega)

theorem qb_inputOpeningMOD (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) (tb : NodeTable)
    (hb : Merkle.maxLogHeight (dimsOf b.1).toList ≤ h) :
    (inputOpeningMO params shape indices b tb).QueryBound (openQD params.numQueries h) := by
  unfold inputOpeningMO openQD
  refine qb_bind_le (qb_hidingProofMOD .v6ZkSingle saltedEntriesBytes b.1 b.2 tb _ hb)
    (fun _ => queryBound_pure _ 0) ?_
  simp only [inputIdx, Array.size_ofFn, Nat.add_zero, le_refl]

theorem qb_roundOpeningMOD (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) (tb : NodeTable)
    (hM : Merkle.maxLogHeight (dimsOf [M]).toList ≤ h) :
    (roundOpeningMO numQueries arities salts indices M i tb).QueryBound (openQD numQueries h) := by
  unfold roundOpeningMO openQD
  refine qb_bind_le (qb_hidingProofMOD .v6ZkSingle saltedExt3EntriesBytes [M] (salts.fri i) tb _
    hM) (fun _ => queryBound_pure _ 0) ?_
  simp only [Array.size_ofFn, Nat.add_zero, le_refl]

theorem qb_inputOpeningOD (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape)
    (hb : Merkle.maxLogHeight (dimsOf b.1).toList ≤ h) :
    (inputOpeningO params shape indices b).QueryBound (openQD params.numQueries h) := by
  unfold inputOpeningO openQD
  refine qb_bind_le (qb_hidingProofOD .v6ZkSingle saltedEntriesBytes b.1 b.2 _ hb)
    (fun _ => queryBound_pure _ 0) ?_
  simp only [inputIdx, Array.size_ofFn, Nat.add_zero, le_refl]

theorem qb_roundOpeningOD (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ)
    (hM : Merkle.maxLogHeight (dimsOf [M]).toList ≤ h) :
    (roundOpeningO numQueries arities salts indices M i).QueryBound (openQD numQueries h) := by
  unfold roundOpeningO openQD
  refine qb_bind_le (qb_hidingProofOD .v6ZkSingle saltedExt3EntriesBytes [M] (salts.fri i) _ hM)
    (fun _ => queryBound_pure _ 0) ?_
  simp only [Array.size_ofFn, Nat.add_zero, le_refl]

/-- **The query bound `memoQD` of the memoized prover** under the dimension bounds `DimsLe`, for
every table of the fixed tree. -/
theorem qb_hidingSingleProofMOWithD {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    (hidingSingleProofMOWith pk alg salts claims fuel fx).QueryBound
      (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits h nR T) := by
  simp only [hidingSingleProofMOWith, memoQD]
  refine qb_bind_le (qb_starkRunMO hd salts claims) (fun st => ?_) le_rfl
  have hr := hd.rounds st.1
  have ht := hd.tensor st.1
  refine qb_bind_le (qb_friOutMOD hd.fri _ salts st.1.ch fuel _ st.1.state hr ht)
    (fun fo => ?_) le_rfl
  refine qb_bind_le (qb_mapO _ _ fun e he =>
      qb_inputOpeningMOD _ _ _ e.1 e.2 (maxLogHeight_inputPairs hd salts _ _ _ _ _ e he))
    (fun ins => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul (length_inputPairs_le pk salts _ _ _ _ _) le_rfl) _)
  refine qb_bind_le (qb_mapO (b := openQD pk.pub.sys.fri.numQueries h) _ _
      fun i _ => qb_roundOpeningMOD _ _ salts _ _ i _ (hd.fri _ _ _ _))
    (fun _ => queryBound_pure _ 0) ?_
  rw [List.length_range, Nat.add_zero]
  exact Nat.mul_le_mul hr le_rfl

theorem qb_hidingSingleProveMOWithD {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    (HidingProverKeyed.hidingSingleProveMOWith pk alg salts claims fuel fx).QueryBound
      (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits h nR T) := by
  unfold HidingProverKeyed.hidingSingleProveMOWith
  exact qb_bind_le (qb_hidingSingleProofMOWithD hd salts claims fuel fx)
    (fun _ => queryBound_pure _ 0) (by omega)

/-- **The query bound `proverQD` of the plain prover** under the dimension bounds `DimsLe`. -/
theorem qb_hidingSingleProofOD {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) :
    (hidingSingleProofO pk alg salts claims fuel).QueryBound
      (proverQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits h nR T) := by
  simp only [hidingSingleProofO, proverQD]
  refine qb_bind_le (qb_starkRunO hd salts claims) (fun sr => ?_) le_rfl
  have hr := hd.rounds sr
  have ht := hd.tensor sr
  refine qb_bind_le (qb_friOutOD hd.fri _ salts sr.ch fuel _ sr.state hr ht) (fun fr => ?_)
    le_rfl
  refine qb_bind_le (qb_scheduleO .v6ZkSingle _ _ _) (fun sch => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul ht le_rfl) _)
  refine qb_bind_le (qb_mapO _ _ fun b hb =>
      qb_inputOpeningOD _ _ _ b (maxLogHeight_inputBatches hd salts sr.ch b hb))
    (fun ins => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul (length_inputBatches_le pk salts sr.ch) le_rfl) _)
  refine qb_bind_le (qb_mapO (b := nR * stepQD h fuel pk.pub.sys.fri.commitPowBits +
      openQD pk.pub.sys.fri.numQueries h) _ _ fun i hi => ?_) (fun _ => queryBound_pure _ 0) ?_
  · have hi' : i ≤ nR := le_of_lt (lt_of_lt_of_le (List.mem_range.mp hi) hr)
    exact qb_bind_le ((qb_friRunOD hd.fri salts sr.ch fr.sched _ fuel sch.2 i).mono
      (Nat.mul_le_mul hi' le_rfl)) (fun rr => qb_roundOpeningOD _ _ salts _ _ i (hd.fri _ _ _ _))
      le_rfl
  · rw [List.length_range, Nat.add_zero]
    exact Nat.mul_le_mul hr le_rfl

end Prover

end Cryptix.CertiFRI.Zk.WholeProof
