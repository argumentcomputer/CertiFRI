import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTotalAssembly

/-!
# The query bound of the memoized prover

`qb_hidingSingleProveMOWith`: under the dimension bounds `DimsLe pk alg h nR T`, the memoized
prover reading the fixed tree from any table `fx` makes at most `memoQ q fuel h nR T` queries on
every path, `q` the number of FRI queries. The count is that of `proverQ` without the replayed
schedule and rounds: a node read from the table costs nothing, a node missing from it at most
`treeQ h` (`qb_nodeMO`), so every opening costs at most `openQ q h` whatever the table.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

section Nodes

variable (sep : DomainSep)

theorem qb_nodeMO {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R)) (tb : NodeTable)
    (h j : ℕ) {t : ℕ} (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (nodeMO sep enc ms tb h j).QueryBound (treeQ t) := by
  unfold nodeMO
  split
  · exact queryBound_pure _ _
  · exact qb_nodeO sep enc ms h j ht

variable {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)

theorem qb_prunedProofMO (ms : List (Matrix (T ⊕ Wire.Salt))) (tb : NodeTable)
    (indices : Array ℕ) {t : ℕ} (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (prunedProofMO sep enc ms tb indices).QueryBound (t * indices.size * treeQ t) := by
  unfold prunedProofMO
  refine qb_bind_le (qb_mapO _ _ fun p _ => qb_nodeMO sep enc ms tb p.1 p.2 ht)
    (fun _ => queryBound_pure _ 0) ?_
  have h1 := length_siblingPositions_le (Merkle.maxLogHeight (dimsOf ms).toList)
    (frontierOf indices)
  have h3 := Nat.mul_le_mul (h1.trans (Nat.mul_le_mul ht (length_frontierOf_le indices)))
    (le_refl (treeQ t))
  omega

theorem qb_hidingProofMO (ms : List (Matrix T)) (salt : SaltTape) (tb : NodeTable)
    (indices : Array ℕ) {t : ℕ} (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (hidingProofMO sep enc ms salt tb indices).QueryBound (t * indices.size * treeQ t) := by
  unfold hidingProofMO
  refine qb_bind_le (qb_prunedProofMO sep enc _ tb indices (t := t) ?_)
    (fun _ => queryBound_pure _ 0) (by omega)
  rw [maxLogHeight_saltedMats]
  exact ht

end Nodes

section Prover

variable {alg : HidingAlg} {h : ℕ}

theorem qb_inputOpeningMO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) (tb : NodeTable)
    (hb : Merkle.maxLogHeight (dimsOf b.1).toList ≤ h) :
    (inputOpeningMO params shape indices b tb).QueryBound (openQ params.numQueries h) := by
  unfold inputOpeningMO openQ
  refine qb_bind_le (qb_hidingProofMO .v6ZkSingle saltedEntriesBytes b.1 b.2 tb _ hb)
    (fun _ => queryBound_pure _ 0) ?_
  simp only [inputIdx, Array.size_ofFn, Nat.add_zero, le_refl]

theorem qb_roundOpeningMO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) (tb : NodeTable)
    (hM : Merkle.maxLogHeight (dimsOf [M]).toList ≤ h) :
    (roundOpeningMO numQueries arities salts indices M i tb).QueryBound (openQ numQueries h) := by
  unfold roundOpeningMO openQ
  refine qb_bind_le (qb_hidingProofMO .v6ZkSingle saltedExt3EntriesBytes [M] (salts.fri i) tb _
    hM) (fun _ => queryBound_pure _ 0) ?_
  simp only [Array.size_ofFn, Nat.add_zero, le_refl]

theorem qb_friOutMO
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (params : FriParams) (salts : HidingSalts) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) {nR T : ℕ}
    (hr : (scheduleOfShape params (claimShape claims)).length ≤ nR)
    (ht : tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) ≤ T) :
    (friOutMO params alg salts ch fuel claims s).QueryBound
      (friOutQ params.numQueries fuel h nR T) := by
  simp only [friOutMO, friOutQ]
  refine qb_bind_le (qb_scheduleO .v6ZkSingle _ _ _)
    (m := nR * stepQ h fuel + (8 * fuel + 8 + 8 * params.numQueries)) (fun sched => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul ht le_rfl) _)
  refine qb_bind_le ((qb_friRunMO hfri salts ch sched.1 params.commitPowBits fuel sched.2
    (scheduleOfShape params (claimShape claims)).length).mono (Nat.mul_le_mul hr le_rfl))
    (m := 8 * fuel + 8 + 8 * params.numQueries) (fun rr => ?_) le_rfl
  refine qb_bind_le (qb_powCheckMO .v6ZkSingle _ fuel _) (m := 8 * params.numQueries)
    (fun pq => ?_) le_rfl
  exact qb_bind_le (qb_sampleIndicesO .v6ZkSingle _ _ _) (fun _ => queryBound_pure _ 0)
    (by omega)

theorem qb_starkRunMO {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) :
    (starkRunMO pk alg salts claims).QueryBound (3 * treeQ h + 4 * extQ) := by
  unfold starkRunMO
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ _ hd.stage1)
    (m := 2 * treeQ h + 4 * extQ) (fun c1 => ?_) (by omega)
  refine qb_bind_le (qb_lookupChallengesO .v6ZkSingle _) (m := 2 * treeQ h + 2 * extQ)
    (fun lc => ?_) (by omega)
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ _ (hd.stage2 _ _))
    (m := treeQ h + 2 * extQ) (fun c2 => ?_) (by omega)
  refine qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (m := treeQ h + extQ) (fun alpha => ?_)
    (by omega)
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ _ (hd.quotient _ _ _))
    (m := extQ) (fun c3 => ?_) (by omega)
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

theorem length_inputPairs_le (pk : ProvingKey) (salts : HidingSalts) (ch : StarkChal)
    (t1 t2 t3 fx : NodeTable) : (inputPairs pk alg salts ch t1 t2 t3 fx).length ≤ 4 := by
  have := length_inputBatches_le (alg := alg) pk salts ch
  rw [← map_fst_inputPairs pk alg salts ch t1 t2 t3 fx, List.length_map] at this
  exact this

theorem maxLogHeight_inputPairs {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (ch : StarkChal) (t1 t2 t3 fx : NodeTable) :
    ∀ e ∈ inputPairs pk alg salts ch t1 t2 t3 fx,
      Merkle.maxLogHeight (dimsOf e.1.1).toList ≤ h := by
  intro e he
  refine maxLogHeight_inputBatches hd salts ch e.1 ?_
  rw [← map_fst_inputPairs pk alg salts ch t1 t2 t3 fx]
  exact List.mem_map_of_mem he

/-- The query count of the memoized prover: the STARK part, the FRI part, at most four input
openings and at most `nR` round openings. -/
def memoQ (q fuel h nR T : ℕ) : ℕ :=
  (3 * treeQ h + 4 * extQ) + (friOutQ q fuel h nR T + (4 * openQ q h + nR * openQ q h))

/-- **The query bound of the memoized prover** under the dimension bounds `DimsLe`, for every
table of the fixed tree. -/
theorem qb_hidingSingleProofMOWith {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    (hidingSingleProofMOWith pk alg salts claims fuel fx).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel h nR T) := by
  simp only [hidingSingleProofMOWith, memoQ]
  refine qb_bind_le (qb_starkRunMO hd salts claims) (fun st => ?_) le_rfl
  have hr := hd.rounds st.1
  have ht := hd.tensor st.1
  refine qb_bind_le (qb_friOutMO hd.fri _ salts st.1.ch fuel _ st.1.state hr ht) (fun fo => ?_)
    le_rfl
  refine qb_bind_le (qb_mapO _ _ fun e he =>
      qb_inputOpeningMO _ _ _ e.1 e.2 (maxLogHeight_inputPairs hd salts _ _ _ _ _ e he))
    (fun ins => ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul (length_inputPairs_le pk salts _ _ _ _ _) le_rfl) _)
  refine qb_bind_le (qb_mapO (b := openQ pk.pub.sys.fri.numQueries h) _ _
      fun i _ => qb_roundOpeningMO _ _ salts _ _ i _ (hd.fri _ _ _ _))
    (fun _ => queryBound_pure _ 0) ?_
  rw [List.length_range, Nat.add_zero]
  exact Nat.mul_le_mul hr le_rfl

theorem qb_hidingSingleProveMOWith {pk : ProvingKey} {nR T : ℕ} (hd : DimsLe pk alg h nR T)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    (HidingProverKeyed.hidingSingleProveMOWith pk alg salts claims fuel fx).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel h nR T) := by
  unfold HidingProverKeyed.hidingSingleProveMOWith
  exact qb_bind_le (qb_hidingSingleProofMOWith hd salts claims fuel fx)
    (fun _ => queryBound_pure _ 0) (by omega)

end Prover

end Cryptix.CertiFRI.Zk.WholeProof
