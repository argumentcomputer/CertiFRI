import CryptixProofs.CertiFRI.Exec.Zk.HidingProver

/-!
# The honest hiding prover without replayed queries

`hidingSingleProofO` (`HidingProver.lean`) recomputes values it has already computed through the
oracle: the tensor schedule, the folding rounds before each opened round, the tree nodes of every
pruned opening, and the proof-of-work word of the search in its check. Each recomputation repeats
a query. `hidingSingleProofMO` computes the same proof with every value computed once:

* `nodeFromTO`, `saltedCommitTO`: a salted commitment that keeps the digest of every node it
  computes (`NodeTable`); `nodeMO`, `prunedProofMO`, `hidingProofMO` read the sibling digests from
  the table and compute a node through the oracle only when the table lacks it;
* `grindCheckMO`, `powCheckMO`: the proof-of-work search with its check, the check of the found
  witness being the word the search sampled for it;
* `friStepMO`, `friRunMO`, `friOutMO`: the folding phase, keeping the run before every round and
  the table of every round tree, so the round openings replay nothing;
* `starkRunMO`: the STARK part, keeping the tables of the three trees;
* `hidingSingleProofMOWith … fx`: the prover, reading the nodes of the fixed tree from the table
  `fx`; `hidingSingleProofMO` and `hidingSingleProveMO` with the empty table.

`run_hidingSingleProofMOWith`: against every oracle `G` whose values the fixed table records
(`TableOk`), the memoized prover computes `hidingSingleProofOf G`, as `hidingSingleProofO` does
(`run_hidingSingleProofO`); `run_hidingSingleProofMO`, `run_hidingSingleProveMO` for the empty
table, on every oracle.
-/

namespace Cryptix.CertiFRI.Zk.HidingProver

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec

/-! ## Node tables -/

section Table

/-- The digests of tree nodes, keyed by `(log-height, index)`. -/
abbrev NodeTable : Type := List ((ℕ × ℕ) × Digest)

/-- The first digest the table records at a position. -/
def findNode : NodeTable → ℕ × ℕ → Option Digest
  | [], _ => none
  | e :: t, p => if e.1 = p then some e.2 else findNode t p

theorem mem_of_findNode : ∀ {t : NodeTable} {p : ℕ × ℕ} {d : Digest},
    findNode t p = some d → (p, d) ∈ t
  | [], _, _, h => by simp [findNode] at h
  | e :: t, p, d, h => by
    unfold findNode at h
    split at h
    · rename_i he
      have hd : e.2 = d := Option.some.inj h
      subst hd
      rw [← he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_findNode h)

/-- Every entry of the table is the node of the tree over `ms` under `H` at its position. -/
def TableOk {T : Type} (H : MerkleHasher T Digest) (ms : List (Matrix T)) (t : NodeTable) :
    Prop :=
  ∀ e ∈ t, e.2 = Merkle.node H ms e.1.1 e.1.2

theorem tableOk_nil {T : Type} (H : MerkleHasher T Digest) (ms : List (Matrix T)) :
    TableOk H ms [] := fun _ he => absurd he List.not_mem_nil

/-- The entry `d` of `l` at position `n`, `d` past its end. -/
def nthD {β : Type*} : List β → ℕ → β → β
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, n + 1, d => nthD l n d

theorem nthD_append_lt {β : Type*} : ∀ (l l' : List β) (n : ℕ) (d : β), n < l.length →
    nthD (l ++ l') n d = nthD l n d
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: l, l', n + 1, d, h =>
    nthD_append_lt l l' n d (by simp only [List.length_cons] at h; omega)

theorem nthD_append_length {β : Type*} : ∀ (l : List β) (b d : β),
    nthD (l ++ [b]) l.length d = b
  | [], _, _ => rfl
  | _ :: l, b, d => nthD_append_length l b d

theorem nthD_append_of_length {β : Type*} {l : List β} {n : ℕ} (h : l.length = n) (b d : β) :
    nthD (l ++ [b]) n d = b := by
  subst h
  exact nthD_append_length l b d

end Table

/-! ## Trees that keep their nodes -/

section Tree

variable (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)

section Rows

variable {R : Type} (enc : Array R → ByteArray)

/-- `nodeFromO` that also returns the digest of every node it computes. -/
def nodeFromTO (ms : List (Matrix R)) : ℕ → ℕ → ℕ → OracleComp ByteAns (Digest × NodeTable)
  | 0, h, j => (hashRowsO sep enc (Merkle.Tree.groupAt ms h j).toArray).bind fun d =>
      .pure (d, [((h, j), d)])
  | dist + 1, h, j =>
    (nodeFromTO ms dist (h + 1) (2 * j)).bind fun a =>
      (nodeFromTO ms dist (h + 1) (2 * j + 1)).bind fun b =>
        (compressO sep a.1 b.1).bind fun c =>
          (injectAtO sep enc ms h j c).bind fun d => .pure (d, ((h, j), d) :: (a.2 ++ b.2))

/-- Against `G`, `nodeFromTO` computes the node of `nodeFrom`, and each recorded position
`(h', j')` lies at or above `h` and holds the node at distance `dist + h - h'` from the leaves. -/
theorem run_nodeFromTO (ms : List (Matrix R)) : ∀ dist h j,
    ((nodeFromTO sep enc ms dist h j).run G).1 =
        Merkle.Tree.nodeFrom (saltedHasherOf sep enc G) ms dist h j ∧
      ∀ e ∈ ((nodeFromTO sep enc ms dist h j).run G).2, h ≤ e.1.1 ∧ e.1.1 ≤ dist + h ∧
        e.2 = Merkle.Tree.nodeFrom (saltedHasherOf sep enc G) ms (dist + h - e.1.1) e.1.1 e.1.2
  | 0, h, j => by
    have hr : (nodeFromTO sep enc ms 0 h j).run G =
        (Merkle.Tree.nodeFrom (saltedHasherOf sep enc G) ms 0 h j,
          [((h, j), Merkle.Tree.nodeFrom (saltedHasherOf sep enc G) ms 0 h j)]) := rfl
    rw [hr]
    refine ⟨rfl, fun e he => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    refine ⟨le_rfl, by dsimp only; omega, ?_⟩
    simp
  | dist + 1, h, j => by
    obtain ⟨ha1, ha2⟩ := run_nodeFromTO ms dist (h + 1) (2 * j)
    obtain ⟨hb1, hb2⟩ := run_nodeFromTO ms dist (h + 1) (2 * j + 1)
    simp only [nodeFromTO, OracleComp.run_bind, OracleComp.run_pure, run_injectAtO]
    refine ⟨?_, fun e he => ?_⟩
    · rw [ha1, hb1]
      try rfl
    · simp only [List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · refine ⟨le_rfl, by dsimp only; omega, ?_⟩
        dsimp only
        rw [show dist + 1 + h - h = dist + 1 by omega, ha1, hb1]
        try rfl
      · obtain ⟨e1, e2, e3⟩ := ha2 e he
        refine ⟨by omega, by omega, ?_⟩
        rw [show dist + 1 + h - e.1.1 = dist + (h + 1) - e.1.1 by omega]
        exact e3
      · obtain ⟨e1, e2, e3⟩ := hb2 e he
        refine ⟨by omega, by omega, ?_⟩
        rw [show dist + 1 + h - e.1.1 = dist + (h + 1) - e.1.1 by omega]
        exact e3

/-- A node read from the table, computed through the oracle when the table lacks it. -/
def nodeMO (ms : List (Matrix R)) (t : NodeTable) (h j : ℕ) : OracleComp ByteAns Digest :=
  match findNode t (h, j) with
  | some d => .pure d
  | none => nodeO sep enc ms h j

theorem run_nodeMO {ms : List (Matrix R)} {t : NodeTable}
    (ht : TableOk (saltedHasherOf sep enc G) ms t) (h j : ℕ) :
    (nodeMO sep enc ms t h j).run G = Merkle.node (saltedHasherOf sep enc G) ms h j := by
  unfold nodeMO
  split
  · rename_i d hf
    exact ht _ (mem_of_findNode hf)
  · exact run_nodeO sep enc G ms h j

end Rows

variable {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)

/-- The salted commitment, keeping the digests of its nodes. -/
def saltedCommitTO (ms : List (Matrix T)) (salt : SaltTape) :
    OracleComp ByteAns (Digest × NodeTable) :=
  nodeFromTO sep enc (saltedMats ms salt) (Merkle.maxLogHeight (dimsOf (saltedMats ms salt)).toList)
    0 0

theorem run_saltedCommitTO_fst (ms : List (Matrix T)) (salt : SaltTape) :
    ((saltedCommitTO sep enc ms salt).run G).1 =
      Merkle.root (saltedHasherOf sep enc G) (saltedMats ms salt) := by
  rw [saltedCommitTO, (run_nodeFromTO sep G enc (saltedMats ms salt) _ 0 0).1]
  try rfl

theorem tableOk_saltedCommitTO (ms : List (Matrix T)) (salt : SaltTape) :
    TableOk (saltedHasherOf sep enc G) (saltedMats ms salt)
      ((saltedCommitTO sep enc ms salt).run G).2 := by
  intro e he
  obtain ⟨-, -, h3⟩ := (run_nodeFromTO sep G enc (saltedMats ms salt) _ 0 0).2 e he
  rw [h3, Nat.add_zero]
  try rfl

/-- `prunedProofO` reading the nodes from the table. -/
def prunedProofMO (ms : List (Matrix (T ⊕ Wire.Salt))) (t : NodeTable) (indices : Array ℕ) :
    OracleComp ByteAns (PrunedPaths Digest) :=
  (mapO (fun p => nodeMO sep enc ms t p.1 p.2)
    (siblingPositions (Merkle.maxLogHeight (dimsOf ms).toList) (frontierOf indices))).bind
    fun ds => .pure ⟨ds.toArray⟩

/-- `hidingProofO` reading the nodes from the table. -/
def hidingProofMO (ms : List (Matrix T)) (salt : SaltTape) (t : NodeTable) (indices : Array ℕ) :
    OracleComp ByteAns (HidingMultiProof Wire.Salt (PrunedPaths Digest)) :=
  (prunedProofMO sep enc (saltedMats ms salt) t indices).bind fun pr =>
    .pure { salts := saltSalts ms salt indices, pruned := pr }

theorem run_prunedProofMO {ms : List (Matrix (T ⊕ Wire.Salt))} {t : NodeTable}
    (ht : TableOk (saltedHasherOf sep enc G) ms t) (indices : Array ℕ) :
    (prunedProofMO sep enc ms t indices).run G =
      prunedProofOf (saltedHasherOf sep enc G) ms indices := by
  simp only [prunedProofMO, OracleComp.run_bind, run_mapO, run_nodeMO sep G enc ht,
    OracleComp.run_pure, prunedProofOf]

theorem run_hidingProofMO {ms : List (Matrix T)} {salt : SaltTape} {t : NodeTable}
    (ht : TableOk (saltedHasherOf sep enc G) (saltedMats ms salt) t) (indices : Array ℕ) :
    (hidingProofMO sep enc ms salt t indices).run G =
      hidingProofOf (saltedHasherOf sep enc G) ms salt indices := by
  simp only [hidingProofMO, OracleComp.run_bind, run_prunedProofMO sep G enc ht,
    OracleComp.run_pure, hidingProofOf]

end Tree

/-! ## Proof of work with its check -/

section Pow

variable (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)

/-- The search for a proof-of-work witness among `w, w + 1, …` (`grindO`) with the verifier's
check of the witness it returns: a found witness is checked by the word sampled for it; when the
search fails, the returned witness `0` is checked by the word sampled for candidate `0`
(`first`), or sampled now if the search tried no candidate. -/
def grindCheckMO (bits : ℕ) : ℕ → ℕ → Option (ℕ × ChallengerState) → ChallengerState →
    OracleComp ByteAns (Goldilocks × Bool × ChallengerState)
  | 0, _, none, s => (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).bind
      fun p => .pure (Goldilocks.ofNat 0, !p.2.exhausted && (p.1 == 0), p.2)
  | 0, _, some q, _ => .pure (Goldilocks.ofNat 0, !q.2.exhausted && (q.1 == 0), q.2)
  | fuel + 1, w, first, s =>
    (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
      else grindCheckMO bits fuel (w + 1) (first.or (some p)) s

/-- `powCheckO` without sampling the found witness twice. -/
def powCheckMO (bits fuel : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Goldilocks × Bool × ChallengerState) :=
  if s.exhausted = true then .pure (Goldilocks.ofNat 0, false, s)
  else if bits = 0 then .pure (Goldilocks.ofNat 0, true, s)
  else grindCheckMO sep bits fuel 0 none s

theorem run_grindCheckMO {bits : ℕ} {s : ChallengerState} (hex : s.exhausted = false)
    (hb : bits ≠ 0) : ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)),
    (first = none → w = 0) →
    (∀ q, first = some q →
      q = (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).run G) →
    (grindCheckMO sep bits fuel w first s).run G =
      (((grindO sep bits fuel w s).run G).1,
        (checkWitnessO sep s bits ((grindO sep bits fuel w s).run G).1).run G)
  | 0, w, none, _, _ => by
    simp only [grindCheckMO, grindO, OracleComp.run_bind, OracleComp.run_pure, checkWitnessO,
      hex, hb, Bool.false_eq_true, ↓reduceIte]
  | 0, w, some q, _, hq => by
    obtain rfl := hq q rfl
    simp only [grindCheckMO, grindO, OracleComp.run_bind, OracleComp.run_pure, checkWitnessO,
      hex, hb, Bool.false_eq_true, ↓reduceIte]
  | fuel + 1, w, first, h0, hq => by
    simp only [grindCheckMO, grindO, OracleComp.run_bind]
    split_ifs with hp
    · simp only [OracleComp.run_pure, checkWitnessO, hex, hb, Bool.false_eq_true, ↓reduceIte,
        OracleComp.run_bind]
    · refine run_grindCheckMO hex hb fuel (w + 1) _ (fun h => by cases first <;> cases h)
        fun q hq' => ?_
      cases first with
      | none =>
        obtain rfl := h0 rfl
        exact (Option.some.inj hq').symm
      | some q0 => exact (Option.some.inj hq').symm.trans (hq q0 rfl)

theorem run_powCheckMO (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckMO sep bits fuel s).run G = (powCheckO sep bits fuel s).run G := by
  unfold powCheckMO powCheckO powO
  by_cases hex : s.exhausted = true
  · simp [hex, checkWitnessO]
  · have hex' : s.exhausted = false := by simpa using hex
    by_cases hb : bits = 0
    · simp [hex', hb, checkWitnessO]
    · simp only [hex', hb, Bool.false_eq_true, or_self, ↓reduceIte, OracleComp.run_bind,
        OracleComp.run_pure]
      rw [run_grindCheckMO sep G hex' hb fuel 0 none (fun _ => rfl) (fun q hq => by cases hq)]

end Pow

/-! ## The folding phase -/

section Fri

variable (G : DomainSep.KeyedInput → Digest)

/-- Round `i` of the folding phase, keeping the table of the round tree. -/
def friStepMO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (i : ℕ)
    (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    OracleComp ByteAns (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) :=
  (saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes [alg.friRound ch sched r.betas i]
    (salts.fri i)).bind fun ct =>
  (powCheckMO .v6ZkSingle bits fuel (r.state.observe3 (.digest ct.1))).bind fun pw =>
  (sampleExt3O .v6ZkSingle pw.2.2).bind fun beta =>
  .pure ({ state := beta.2
           commits := r.commits.push ct.1
           witnesses := r.witnesses.push pw.1
           betas := r.betas.push beta.1
           powOk := r.powOk && pw.2.1 }, ct.2)

/-- The folding phase after `i` rounds, with the run before each round and the table of its
tree. -/
def friRunMO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) :
    ℕ → OracleComp ByteAns (HonestProver.Run ChallengerState Goldilocks Ext Digest ×
      List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))
  | 0 => .pure ({ state := s, commits := #[], witnesses := #[], betas := #[], powOk := true }, [])
  | i + 1 => (friRunMO alg salts ch sched bits fuel s i).bind fun rl =>
      (friStepMO alg salts ch sched bits fuel i rl.1).bind fun rt =>
        .pure (rt.1, rl.2 ++ [(rl.1, rt.2)])

theorem run_friStepMO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    ((friStepMO alg salts ch sched bits fuel i r).run G).1 =
        friStep G alg salts ch sched bits fuel i r ∧
      TableOk (friH G) (saltedMats [alg.friRound ch sched r.betas i] (salts.fri i))
        ((friStepMO alg salts ch sched bits fuel i r).run G).2 := by
  refine ⟨?_, ?_⟩
  · simp only [friStepMO, OracleComp.run_bind, run_saltedCommitTO_fst, run_powCheckMO,
      run_powCheckO, run_sampleExt3O, OracleComp.run_pure, friStep]
    try rfl
  · simp only [friStepMO, OracleComp.run_bind, OracleComp.run_pure]
    exact tableOk_saltedCommitTO _ G _ _ _

theorem run_friRunMO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) : ∀ i,
    ((friRunMO alg salts ch sched bits fuel s i).run G).1 =
        friRun G alg salts ch sched bits fuel s i ∧
      ((friRunMO alg salts ch sched bits fuel s i).run G).2.length = i ∧
      ∀ k < i, ∀ d, (nthD ((friRunMO alg salts ch sched bits fuel s i).run G).2 k d).1 =
          friRun G alg salts ch sched bits fuel s k ∧
        TableOk (friH G) (saltedMats
          [alg.friRound ch sched (friRun G alg salts ch sched bits fuel s k).betas k]
          (salts.fri k)) (nthD ((friRunMO alg salts ch sched bits fuel s i).run G).2 k d).2
  | 0 => ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | i + 1 => by
    have IH := run_friRunMO alg salts ch sched bits fuel s i
    simp only [friRunMO, OracleComp.run_bind, OracleComp.run_pure]
    generalize (friRunMO alg salts ch sched bits fuel s i).run G = P at IH ⊢
    obtain ⟨h1, h2, h3⟩ := IH
    obtain ⟨s1, s2⟩ := run_friStepMO G alg salts ch sched bits fuel i P.1
    refine ⟨?_, ?_, ?_⟩
    · rw [s1, h1]
      try rfl
    · rw [List.length_append, h2]
      try rfl
    · intro k hk d
      by_cases hki : k < i
      · rw [nthD_append_lt _ _ _ _ (by omega)]
        exact h3 k hki d
      · have hk' : k = i := by omega
        subst hk'
        rw [nthD_append_of_length h2]
        refine ⟨h1, ?_⟩
        rw [← h1]
        exact s2

/-- The FRI part, keeping the runs before the rounds and the tables of the round trees. -/
def friOutMO (params : FriParams) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    OracleComp ByteAns (FriRun ×
      List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) :=
  let shape := claimShape claims
  let arities := scheduleOfShape params shape
  (scheduleO .v6ZkSingle (obs3 s ((claimValues claims).toList.map .ext))
    (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)).bind fun sched =>
  (friRunMO alg salts ch sched.1 params.commitPowBits fuel sched.2 arities.length).bind fun rr =>
  (powCheckMO .v6ZkSingle params.queryPowBits fuel
    (obs3 rr.1.state (finalMessageMulti arities (alg.finalPoly ch sched.1 rr.1.betas)))).bind
    fun pq =>
  (sampleIndicesO .v6ZkSingle (logMaxHeight params.logBlowup shape) params.numQueries
    pq.2.2).bind fun idx =>
  .pure
    ({ sched := sched.1, rounds := rr.1, finalPoly := alg.finalPoly ch sched.1 rr.1.betas,
       queryWitness := pq.1, queryPowOk := pq.2.1, indices := idx.toArray }, rr.2)

/-- The schedule sample of the FRI part against `G`. -/
abbrev schedOf (params : FriParams) (claims : Array (CommitmentOpening Ext Digest))
    (s : ChallengerState) : TensorSchedule Ext × ChallengerState :=
  TensorSchedule.sample (chalS G) (obs3 s ((claimValues claims).toList.map .ext))
    (maxWidth (claimShape claims)) (maxOpeningsPerHeight params.logBlowup (claimShape claims))

theorem run_friOutMO (params : FriParams) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest))
    (s : ChallengerState) :
    ((friOutMO params alg salts ch fuel claims s).run G).1 =
        friOut G params alg salts ch fuel claims s ∧
      ((friOutMO params alg salts ch fuel claims s).run G).2 =
        ((friRunMO alg salts ch (schedOf G params claims s).1 params.commitPowBits fuel
          (schedOf G params claims s).2
          (scheduleOfShape params (claimShape claims)).length).run G).2 := by
  refine ⟨?_, ?_⟩
  · simp only [friOutMO, OracleComp.run_bind, run_scheduleO, OracleComp.run_pure,
      run_powCheckMO, run_powCheckO, run_sampleIndicesO]
    rw [(run_friRunMO G alg salts ch _ _ fuel _ _).1]
    simp only [friOut, observeAll_chalS]
    try rfl
  · simp only [friOutMO, OracleComp.run_bind, run_scheduleO, OracleComp.run_pure]
    try rfl

end Fri

/-! ## The STARK part and the openings -/

section Stark

variable (G : DomainSep.KeyedInput → Digest)

/-- The STARK part, keeping the tables of the stage-1, stage-2 and quotient trees. -/
def starkRunMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) :
    OracleComp ByteAns (StarkRun × NodeTable × NodeTable × NodeTable) :=
  (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 salts.stage1).bind fun c1 =>
  (lookupChallengesO .v6ZkSingle
    (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1.1 claims))).bind fun lc =>
  (saltedCommitTO .v6ZkSingle saltedEntriesBytes (alg.stage2 lc.1 lc.2.1) salts.stage2).bind
    fun c2 =>
  (sampleExt3O .v6ZkSingle
    (obs3 lc.2.2 (.digest c2.1 :: (alg.accs lc.1 lc.2.1).toList.map .ext))).bind fun alpha =>
  (saltedCommitTO .v6ZkSingle saltedEntriesBytes (alg.quotient lc.1 lc.2.1 alpha.1)
    salts.quotient).bind fun c3 =>
  (sampleExt3O .v6ZkSingle (alpha.2.observe3 (.digest c3.1))).bind fun zeta =>
  .pure
    ({ stage1Commit := c1.1, stage2Commit := c2.1, quotientCommit := c3.1,
       accs := alg.accs lc.1 lc.2.1, ch := ⟨lc.1, lc.2.1, alpha.1, zeta.1⟩,
       lookupState := lc.2.2, state := zeta.2 }, c1.2, c2.2, c3.2)

theorem run_starkRunMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) :
    ((starkRunMO pk alg salts claims).run G).1 = starkRun G pk alg salts claims ∧
      TableOk (inH G) (saltedMats alg.stage1 salts.stage1)
        ((starkRunMO pk alg salts claims).run G).2.1 ∧
      TableOk (inH G) (saltedMats (alg.stage2 ((starkRunMO pk alg salts claims).run G).1.ch.beta
        ((starkRunMO pk alg salts claims).run G).1.ch.gamma) salts.stage2)
        ((starkRunMO pk alg salts claims).run G).2.2.1 ∧
      TableOk (inH G) (saltedMats (alg.quotient ((starkRunMO pk alg salts claims).run G).1.ch.beta
        ((starkRunMO pk alg salts claims).run G).1.ch.gamma
        ((starkRunMO pk alg salts claims).run G).1.ch.alpha) salts.quotient)
        ((starkRunMO pk alg salts claims).run G).2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [starkRunMO, OracleComp.run_bind, run_saltedCommitTO_fst, run_lookupChallengesO,
      run_sampleExt3O, OracleComp.run_pure, starkRun, observeAll_chalS]; rfl
  · simp only [starkRunMO, OracleComp.run_bind, OracleComp.run_pure]
    exact tableOk_saltedCommitTO _ G _ _ _
  · simp only [starkRunMO, OracleComp.run_bind, OracleComp.run_pure]
    exact tableOk_saltedCommitTO _ G _ _ _
  · simp only [starkRunMO, OracleComp.run_bind, OracleComp.run_pure]
    exact tableOk_saltedCommitTO _ G _ _ _

/-- The opening of input batch `b`, reading its nodes from the table `t`. -/
def inputOpeningMO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) (t : NodeTable) :
    OracleComp ByteAns (BatchOpening Goldilocks Wire.HidingPaths) :=
  (hidingProofMO .v6ZkSingle saltedEntriesBytes b.1 b.2 t
    (inputIdx params shape indices b.1)).bind fun pf => .pure
      { openedValues := (inputIdx params shape indices b.1).map (rowsAt b.1),
        openingProof := pf }

theorem run_inputOpeningMO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) (t : NodeTable)
    (ht : TableOk (inH G) (saltedMats b.1 b.2) t) :
    (inputOpeningMO params shape indices b t).run G = inputOpening G params shape indices b := by
  simp only [inputOpeningMO, OracleComp.run_bind, run_hidingProofMO _ G _ ht,
    OracleComp.run_pure, inputOpening]

/-- The opening of folding round `i` with the matrix `M`, reading its nodes from the table. -/
def roundOpeningMO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) (t : NodeTable) :
    OracleComp ByteAns (CommitPhaseStep Ext Wire.HidingPaths) :=
  (hidingProofMO .v6ZkSingle saltedExt3EntriesBytes [M] (salts.fri i) t
    (Array.ofFn (n := numQueries) fun k =>
      indices.getD k.val 0 >>> cumLogArity arities (i + 1))).bind fun pf => .pure
      { logArity := arities.getD i 1
        siblingValues := Array.ofFn (n := numQueries) fun k =>
          siblingsAt (M.row (indices.getD k.val 0 >>> cumLogArity arities (i + 1)))
            (arities.getD i 1)
            ((indices.getD k.val 0 >>> cumLogArity arities i) % 2 ^ arities.getD i 1)
        openingProof := pf }

theorem run_roundOpeningMO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) {t : NodeTable}
    (ht : TableOk (friH G) (saltedMats [M] (salts.fri i)) t) :
    (roundOpeningMO numQueries arities salts indices M i t).run G =
      roundOpening G numQueries arities salts indices M i := by
  simp only [roundOpeningMO, OracleComp.run_bind, run_hidingProofMO _ G _ ht,
    OracleComp.run_pure, roundOpening]

/-- The input batches with the tables of their trees. -/
def inputPairs (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (t1 t2 t3 fx : NodeTable) : List ((List (Matrix Goldilocks) × SaltTape) × NodeTable) :=
  [((alg.stage1, salts.stage1), t1), ((alg.stage2 ch.beta ch.gamma, salts.stage2), t2),
    ((alg.quotient ch.beta ch.gamma ch.alpha, salts.quotient), t3)] ++
    match pk.pub.sys.preprocessedCommit with
    | some _ => [((pk.fixed, pk.fixedSalt), fx)]
    | none => []

theorem map_fst_inputPairs (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (t1 t2 t3 fx : NodeTable) :
    (inputPairs pk alg salts ch t1 t2 t3 fx).map Prod.fst = inputBatches pk alg salts ch := by
  unfold inputPairs inputBatches
  cases pk.pub.sys.preprocessedCommit <;> rfl

theorem tableOk_inputPairs {pk : ProvingKey} {alg : HidingAlg} {salts : HidingSalts}
    {ch : StarkChal} {t1 t2 t3 fx : NodeTable}
    (h1 : TableOk (inH G) (saltedMats alg.stage1 salts.stage1) t1)
    (h2 : TableOk (inH G) (saltedMats (alg.stage2 ch.beta ch.gamma) salts.stage2) t2)
    (h3 : TableOk (inH G) (saltedMats (alg.quotient ch.beta ch.gamma ch.alpha) salts.quotient)
      t3)
    (hfx : TableOk (inH G) (saltedMats pk.fixed pk.fixedSalt) fx) :
    ∀ e ∈ inputPairs pk alg salts ch t1 t2 t3 fx, TableOk (inH G) (saltedMats e.1.1 e.1.2) e.2 := by
  intro e he
  unfold inputPairs at he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · revert he
    cases pk.pub.sys.preprocessedCommit with
    | none => intro he; simp at he
    | some _ =>
      intro he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact hfx

theorem run_inputOpeningsMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (t1 t2 t3 fx : NodeTable) (params : FriParams) (shape : ClaimShape)
    (idx : Array ℕ)
    (h1 : TableOk (inH G) (saltedMats alg.stage1 salts.stage1) t1)
    (h2 : TableOk (inH G) (saltedMats (alg.stage2 ch.beta ch.gamma) salts.stage2) t2)
    (h3 : TableOk (inH G) (saltedMats (alg.quotient ch.beta ch.gamma ch.alpha) salts.quotient)
      t3)
    (hfx : TableOk (inH G) (saltedMats pk.fixed pk.fixedSalt) fx) :
    (mapO (fun e => inputOpeningMO params shape idx e.1 e.2)
      (inputPairs pk alg salts ch t1 t2 t3 fx)).run G =
      (inputBatches pk alg salts ch).map (inputOpening G params shape idx) := by
  rw [run_mapO, ← map_fst_inputPairs pk alg salts ch t1 t2 t3 fx, List.map_map]
  exact List.map_congr_left fun e he =>
    run_inputOpeningMO G params shape idx e.1 e.2 (tableOk_inputPairs G h1 h2 h3 hfx e he)

/-- The round openings of the memoized prover. -/
theorem run_roundOpeningsMO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched sched' : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) (n q : ℕ)
    (arities : List ℕ) (idx : Array ℕ)
    (d : HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)
    (hs : sched' = sched) :
    (mapO (fun i => roundOpeningMO q arities salts idx
        (alg.friRound ch sched'
          (nthD ((friRunMO alg salts ch sched bits fuel s n).run G).2 i d).1.betas i) i
        (nthD ((friRunMO alg salts ch sched bits fuel s n).run G).2 i d).2)
      (List.range n)).run G =
      (List.range n).map fun i => roundOpening G q arities salts idx
        (alg.friRound ch sched' (friRun G alg salts ch sched bits fuel s i).betas i) i := by
  subst hs
  rw [run_mapO]
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨e1, e2⟩ := (run_friRunMO G alg salts ch sched' bits fuel s n).2.2 i
    (List.mem_range.mp hi) d
  rw [e1]
  exact run_roundOpeningMO G q arities salts idx _ i e2


end Stark

/-! ## The memoized prover -/

section Prover

/-- **The honest single proof without replayed queries**, the nodes of the fixed tree read from
the table `fx`. -/
def hidingSingleProofMOWith (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) : OracleComp ByteAns Wire.ZkShardProof :=
  (starkRunMO pk alg salts claims).bind fun st =>
  let sr := st.1
  let op := alg.opened sr.ch
  let cl := claimsOfRun pk.pub sr op
  let params := pk.pub.sys.fri
  let shape := claimShape cl
  let arities := scheduleOfShape params shape
  (friOutMO params alg salts sr.ch fuel cl sr.state).bind fun fo =>
  (mapO (fun e => inputOpeningMO params shape fo.1.indices e.1 e.2)
    (inputPairs pk alg salts sr.ch st.2.1 st.2.2.1 st.2.2.2 fx)).bind fun ins =>
  (mapO (fun i => roundOpeningMO params.numQueries arities salts fo.1.indices
      (alg.friRound sr.ch fo.1.sched (nthD fo.2 i (fo.1.rounds, [])).1.betas i) i
      (nthD fo.2 i (fo.1.rounds, [])).2)
    (List.range arities.length)).bind fun rounds =>
  .pure (shardWith pk.pub sr op
    { commitPhaseCommits := fo.1.rounds.commits
      commitPowWitnesses := fo.1.rounds.witnesses
      inputOpenings := ins.toArray
      commitPhaseOpenings := rounds.toArray
      finalPoly := fo.1.finalPoly
      queryPowWitness := fo.1.queryWitness })

/-- **The memoized honest prover**, the fixed tree computed through the oracle where opened. -/
def hidingSingleProofMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) : OracleComp ByteAns Wire.ZkShardProof :=
  hidingSingleProofMOWith pk alg salts claims fuel []

/-- The bytes of the memoized honest proof. -/
def hidingSingleProveMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) : OracleComp ByteAns ByteArray :=
  (hidingSingleProofMO pk alg salts claims fuel).bind fun p => .pure (Wire.encodeZkSingle p)

variable (G : DomainSep.KeyedInput → Digest)

/-- **The memoized prover computes the honest single proof** against every oracle whose values
the fixed table records. -/
theorem run_hidingSingleProofMOWith (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable)
    (hfx : TableOk (inH G) (saltedMats pk.fixed pk.fixedSalt) fx) :
    (hidingSingleProofMOWith pk alg salts claims fuel fx).run G =
      hidingSingleProofOf G pk alg salts claims fuel := by
  obtain ⟨hs1, ht1, ht2, ht3⟩ := run_starkRunMO G pk alg salts claims
  simp only [hidingSingleProofMOWith, OracleComp.run_bind, OracleComp.run_pure]
  rw [run_inputOpeningsMO G pk alg salts _ _ _ _ fx _ _ _ ht1 ht2 ht3 hfx, hs1]
  obtain ⟨hf1, hf2⟩ := run_friOutMO G pk.pub.sys.fri alg salts
    (starkRun G pk alg salts claims).ch fuel
    (claimsOfRun pk.pub (starkRun G pk alg salts claims)
      (alg.opened (starkRun G pk alg salts claims).ch))
    (starkRun G pk alg salts claims).state
  rw [hf2, hf1, run_roundOpeningsMO G _ _ _ _ _ _ _ _ _ _ _ _ _ _]
  all_goals rfl

/-- **The memoized prover computes the honest single proof**, on every oracle. -/
theorem run_hidingSingleProofMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) :
    (hidingSingleProofMO pk alg salts claims fuel).run G =
      hidingSingleProofOf G pk alg salts claims fuel :=
  run_hidingSingleProofMOWith G pk alg salts claims fuel [] (tableOk_nil _ _)

theorem run_hidingSingleProveMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) :
    (hidingSingleProveMO pk alg salts claims fuel).run G =
      Wire.encodeZkSingle (hidingSingleProofOf G pk alg salts claims fuel) := by
  simp only [hidingSingleProveMO, OracleComp.run_bind, run_hidingSingleProofMO,
    OracleComp.run_pure]

end Prover

end Cryptix.CertiFRI.Zk.HidingProver
