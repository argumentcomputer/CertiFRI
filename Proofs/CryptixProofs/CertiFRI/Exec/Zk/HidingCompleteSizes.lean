import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteFinal

/-!
# The size checks and the wire bounds of the honest single proof

Two named components of `EngineComponents` for the honest proof
`p := hidingSingleProofOf G pk a salts claims fuel`, for any algebraic part `a` and any oracle
`G`.

* **Size checks.** `Profile.singleChecksZk` checks the activation bitmap, claims and grinding
  witnesses (`singleChecksZk_eq`). Under the key's FRI parameters the honest witnesses are
  canonical and its bitmap is `pk.pub.active`, so the check is the key-level Boolean `singleChecksKey Pf pk.pub claims`
  (`singleChecksZk_honest`), independent of `G`, `a`, the salts and the fuel.
* **Wire bounds.** Every length of the honest proof is bounded by quantities of the key, the FRI
  parameters and the algebraic part: the number of queries, the folding schedule `pubSchedule`,
  the number, log-heights and row lengths of the committed matrices, the sizes of the opened
  values, of the accumulators and of the final polynomial. A salted multi-proof of a tree of
  depth at most `N` at `q` indices has at most `N + 1` salt groups of at most `q` salts each and
  at most `N q` sibling digests. `zkSingleWireOk_honest`: the honest proof fits the wire format
  when the runnable key check `wireKeyOk pk.pub N` holds, the fixed matrices of the key are
  bounded by `N` (`MatsBounded`), and so is every matrix and array of the algebraic part
  (`AlgBounded`).
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)

/-! ## The size checks -/

/-- The profile's size checks on a single proof with activation bitmap `active` and the claims
`claims`: one shard is allowed, the claims are few and short enough, and, if the profile rejects
inactive fixed traces, `active` activates every circuit with a fixed trace. -/
def singleChecksActive (Pf : Profile) (sys : System Goldilocks Digest) (active : Array Bool)
    (claims : Claims) : Bool :=
  decide (1 ≤ Pf.bounds.shards) && decide (claims.size ≤ Pf.bounds.claims) &&
    claims.all (fun c => decide (c.size ≤ Pf.bounds.len)) &&
    (!Pf.rejectInactivePreprocessed ||
      (List.range sys.circuits.size).all fun ci =>
        active.getD ci false || !Admissible.hasFixed sys ci)

/-- **The size checks of a key**: those of a single proof with the key's activation bitmap. -/
def singleChecksKey (Pf : Profile) (pub : SinglePublic) (claims : Claims) : Bool :=
  singleChecksActive Pf pub.sys pub.active claims

/-- The profile checks both the batch sizes and the canonical grinding witnesses. -/
theorem singleChecksZk_eq (Pf : Profile) (sys : System Goldilocks Digest) (claims : Claims)
    (p : ZkShardProof) :
    Pf.singleChecksZk sys claims p =
      (singleChecksActive Pf sys p.active claims && Pf.powWitnessCanonicalZk p) := by
  simp [Profile.singleChecksZk, Admissible.preambleCoveredOk, Admissible.fixedActiveOk,
    zkSinglePreamble, singleChecksActive, Bool.and_assoc]

private theorem friRun_zero_witnesses (G : DomainSep.KeyedInput → Digest) (a : HidingAlg)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (fuel : ℕ)
    (s : ChallengerState) (n : ℕ) :
    ∀ w ∈ (friRun G a salts ch sched 0 fuel s n).witnesses, w = 0 := by
  induction n with
  | zero => simp [friRun]
  | succ n ih =>
    intro w hw
    simp only [friRun, friStep, Array.mem_push] at hw
    rcases hw with hw | rfl
    · exact ih w hw
    · rfl

/-- At zero difficulty the honest hiding prover writes the canonical zero witness. -/
theorem powWitnessCanonicalZk_honest (Pf : Profile) (G : DomainSep.KeyedInput → Digest)
    (pk : ProvingKey) (a : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)
    (hfri : pk.pub.sys.fri = Pf.fri) :
    Pf.powWitnessCanonicalZk (hidingSingleProofOf G pk a salts claims fuel) = true := by
  apply Profile.powWitnessCanonicalZk_iff.mpr
  rw [← hfri]
  constructor
  · intro h0 w hw
    change w ∈ (friRun G a salts _ _ pk.pub.sys.fri.commitPowBits fuel _ _).witnesses at hw
    rw [h0] at hw
    exact friRun_zero_witnesses G a salts _ _ fuel _ _ w hw
  · intro h0
    change grindOf G fuel _ pk.pub.sys.fri.queryPowBits = 0
    rw [h0]
    rfl

/-- The size checks suffice for an honest proof under the key's FRI parameters. -/
theorem singleChecksZk_honest (Pf : Profile) (G : DomainSep.KeyedInput → Digest)
    (pk : ProvingKey) (a : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)
    (hfri : pk.pub.sys.fri = Pf.fri) :
    Pf.singleChecksZk pk.pub.sys claims (hidingSingleProofOf G pk a salts claims fuel) =
      singleChecksKey Pf pk.pub claims := by
  rw [singleChecksZk_eq, active_honest, powWitnessCanonicalZk_honest Pf G pk a salts claims fuel hfri,
    Bool.and_true]
  rfl

theorem singleChecksZk_honest_of (Pf : Profile) (G : DomainSep.KeyedInput → Digest)
    (pk : ProvingKey) (a : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)
    (hfri : pk.pub.sys.fri = Pf.fri) (h : singleChecksKey Pf pk.pub claims = true) :
    Pf.singleChecksZk pk.pub.sys claims (hidingSingleProofOf G pk a salts claims fuel) = true :=
  (singleChecksZk_honest Pf G pk a salts claims fuel hfri).trans h

/-! ## Lengths of the salted multi-proofs -/

/-- `2 ^ 64`: a length fits a `u64` when it is below this. -/
local notation "cap64" => (18446744073709551616 : ℕ)

section Lengths

theorem length_eraseRepsBy_loop_le {α : Type} (r : α → α → Bool) :
    ∀ (a : α) (l acc : List α),
      (List.eraseRepsBy.loop r a l acc).length ≤ l.length + 1 + acc.length
  | a, [], acc => by
    simp only [List.eraseRepsBy.loop, List.length_reverse, List.length_cons, List.length_nil]
    omega
  | a, b :: l, acc => by
    unfold List.eraseRepsBy.loop
    split
    · have := length_eraseRepsBy_loop_le r a l acc
      simp only [List.length_cons]
      omega
    · have := length_eraseRepsBy_loop_le r b l (a :: acc)
      simp only [List.length_cons] at this ⊢
      omega

theorem length_eraseRepsBy_le {α : Type} (r : α → α → Bool) :
    ∀ l : List α, (l.eraseRepsBy r).length ≤ l.length
  | [] => by simp [List.eraseRepsBy]
  | a :: l => by
    have := length_eraseRepsBy_loop_le r a l []
    simp only [List.eraseRepsBy, List.length_cons, List.length_nil] at this ⊢
    omega

theorem length_saltNodes_le (level : ℕ) (indices : Array ℕ) :
    (saltNodes level indices).length ≤ indices.size := by
  unfold saltNodes
  refine (length_eraseRepsBy_le _ _).trans ?_
  simp

theorem length_saltGroups_le (dims : List Dimensions) :
    (saltGroups dims).length ≤ Merkle.maxLogHeight dims + 1 := by
  unfold saltGroups
  refine (List.length_filter_le _ _).trans ?_
  simp

theorem length_missingIdx_le : ∀ l : List ℕ, (missingIdx l).length ≤ l.length
  | [] => by simp [missingIdx]
  | [_] => by simp [missingIdx]
  | j :: k :: rest => by
    unfold missingIdx
    split
    · have := length_missingIdx_le rest
      simp only [List.length_cons]
      omega
    · have := length_missingIdx_le (k :: rest)
      simp only [List.length_cons] at this ⊢
      omega

theorem length_parentIndices_le : ∀ l : List ℕ, (parentIndices l).length ≤ l.length
  | [] => by simp [parentIndices]
  | [_] => by simp [parentIndices]
  | j :: k :: rest => by
    unfold parentIndices
    split
    · have := length_parentIndices_le rest
      simp only [List.length_cons]
      omega
    · have := length_parentIndices_le (k :: rest)
      simp only [List.length_cons] at this ⊢
      omega

theorem length_siblingPositions_le :
    ∀ (h : ℕ) (fr : List ℕ), (siblingPositions h fr).length ≤ h * fr.length
  | 0, _ => by simp [siblingPositions]
  | h + 1, fr => by
    simp only [siblingPositions, List.length_append, List.length_map]
    have h1 := length_missingIdx_le fr
    have h2 := length_siblingPositions_le h (parentIndices fr)
    have h3 : h * (parentIndices fr).length ≤ h * fr.length :=
      Nat.mul_le_mul_left _ (length_parentIndices_le fr)
    rw [Nat.succ_mul]
    omega

theorem length_frontierOf_le (indices : Array ℕ) : (frontierOf indices).length ≤ indices.size := by
  unfold frontierOf
  rw [Finset.length_sort]
  exact (List.toFinset_card_le _).trans (by simp)

theorem foldr_max_le {l : List ℕ} {N : ℕ} (h : ∀ x ∈ l, x ≤ N) : l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem maxLogHeight_le {T : Type} {ms : List (Matrix T)} {N : ℕ}
    (hh : ∀ M ∈ ms, M.logHeight ≤ N) : Merkle.maxLogHeight (dimsOf ms).toList ≤ N := by
  rw [Merkle.maxLogHeight_dimsOf]
  exact foldr_max_le fun x hx => by
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hx
    exact hh M hM

/-- **The honest salted multi-proof fits the wire format** when the tree has depth at most `N`:
at most `N + 1` salt groups of at most `|indices|` salts, at most `N |indices|` digests. -/
theorem hidingPathsWireOk_hidingProofOf {T : Type} (H : MerkleHasher (T ⊕ Wire.Salt) Digest)
    (ms : List (Matrix T)) (salt : SaltTape) (indices : Array ℕ) {N : ℕ}
    (hh : ∀ M ∈ ms, M.logHeight ≤ N) (hN : N + 1 < cap64) (hs : indices.size < cap64)
    (hq : N * indices.size < cap64) :
    HidingPathsWireOk (hidingProofOf H ms salt indices) := by
  have hm := maxLogHeight_le hh
  refine ⟨?_, ?_⟩
  · show VecOk (VecOk AnyOk) (saltSalts ms salt indices)
    unfold saltSalts
    split
    · exact ⟨by simp, fun x hx => by simp at hx⟩
    · refine ⟨?_, fun x hx => ?_⟩
      · rw [List.size_toArray, List.length_map]
        exact lt_of_le_of_lt ((length_saltGroups_le _).trans (by omega)) hN
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
        refine ⟨?_, fun _ _ => trivial⟩
        rw [List.size_toArray, List.length_map]
        exact lt_of_le_of_lt (length_saltNodes_le _ _) hs
  · refine ⟨?_, fun _ _ => trivial⟩
    show (HidingProver.prunedProofOf H (saltedMats ms salt) indices).siblingHashes.size < cap64
    unfold HidingProver.prunedProofOf
    rw [List.size_toArray, List.length_map]
    refine lt_of_le_of_lt ((length_siblingPositions_le _ _).trans ?_) hq
    rw [maxLogHeight_saltedMats]
    exact Nat.mul_le_mul hm (length_frontierOf_le _)

end Lengths

/-! ## The bounds -/

section Bounds

variable {α : Type}

/-- A list of matrices is bounded by `N`: at most `N` matrices, each of log-height at most `N`,
every row with at most `N` entries. -/
def MatsBounded (N : ℕ) (ms : List (Matrix α)) : Prop :=
  ms.length ≤ N ∧ ∀ M ∈ ms, M.logHeight ≤ N ∧ ∀ i, (M.row i).size ≤ N

/-- Opened values bounded by `N`: every nested length at most `N`. -/
def NestBounded (N : ℕ) (x : Array (Array (Array α))) : Prop :=
  x.size ≤ N ∧ ∀ y ∈ x, y.size ≤ N ∧ ∀ z ∈ y, z.size ≤ N

/-- **The algebraic part is bounded by `N`**, at every challenge: its committed matrices, its
accumulators, its opened values, the log-heights of its round matrices and the length of its
final polynomial. -/
structure AlgBounded (a : HidingAlg) (N : ℕ) : Prop where
  stage1 : MatsBounded N a.stage1
  stage2 : ∀ β γ, MatsBounded N (a.stage2 β γ)
  quotient : ∀ β γ α, MatsBounded N (a.quotient β γ α)
  accs : ∀ β γ, (a.accs β γ).size ≤ N
  opened : ∀ ch, NestBounded N (a.opened ch).quotient ∧ NestBounded N (a.opened ch).preprocessed
    ∧ NestBounded N (a.opened ch).stage1 ∧ NestBounded N (a.opened ch).stage2
  friRound : ∀ ch sched betas i, (a.friRound ch sched betas i).logHeight ≤ N
  finalPoly : ∀ ch sched betas, (a.finalPoly ch sched betas).size ≤ N

/-- **The wire check of a key** for the bound `N`: `(N + 1) (numQueries + 1)` fits a `u64`, so
do the bitmap, the log heights and the folding schedule; every log height fits a byte and every
log arity of the schedule is below `64`. -/
def wireKeyOk (pub : SinglePublic) (N : ℕ) : Bool :=
  decide ((N + 1) * (pub.sys.fri.numQueries + 1) < cap64) && decide (pub.active.size < cap64) &&
    decide (pub.logDegrees.size < cap64) && pub.logDegrees.all (fun d => decide (d < 256)) &&
    decide ((pubSchedule pub).length < cap64) && (pubSchedule pub).all (fun a => decide (a < 64))

theorem roundOk_of {x : Array (Array (Array α))} {N : ℕ} (h : NestBounded N x) (hN : N < cap64) :
    RoundOk x :=
  ⟨lt_of_le_of_lt h.1 hN, fun y hy => ⟨lt_of_le_of_lt (h.2 y hy).1 hN,
    fun z hz => ⟨lt_of_le_of_lt ((h.2 y hy).2 z hz) hN, fun _ _ => trivial⟩⟩⟩

end Bounds

/-! ## The openings -/

section Openings

variable (G : DomainSep.KeyedInput → Digest)

theorem caps_of {N q : ℕ} (hc : (N + 1) * (q + 1) < cap64) :
    N + 1 < cap64 ∧ q < cap64 ∧ N * q < cap64 := by
  have e : (N + 1) * (q + 1) = N * q + N + q + 1 := by ring
  omega

/-- The opening of an input batch bounded by `N` fits the wire format. -/
theorem batchOpeningWireOk_inputOpening (params : FriParams) (shape : ClaimShape)
    (indices : Array ℕ) (b : List (Matrix Goldilocks) × SaltTape) {N : ℕ}
    (hb : MatsBounded N b.1) (hc : (N + 1) * (params.numQueries + 1) < cap64) :
    BatchOpeningWireOk HidingPathsWireOk (inputOpening G params shape indices b) := by
  obtain ⟨hN, hq, hNq⟩ := caps_of hc
  refine ⟨⟨?_, fun x hx => ?_⟩, ?_⟩
  · show ((inputIdx params shape indices b.1).map (rowsAt b.1)).size < cap64
    rw [Array.size_map, inputIdx, Array.size_ofFn]
    exact hq
  · obtain ⟨i, -, rfl⟩ := Array.mem_map.mp hx
    refine ⟨?_, fun row hrw => ?_⟩
    · rw [Merkle.size_rowsAt]
      exact lt_of_le_of_lt hb.1 (by omega)
    · simp only [rowsAt, List.mem_toArray, List.mem_map] at hrw
      obtain ⟨M, hM, rfl⟩ := hrw
      exact ⟨lt_of_le_of_lt ((hb.2 M hM).2 _) (by omega), fun _ _ => trivial⟩
  · refine hidingPathsWireOk_hidingProofOf _ _ _ _ (N := N) (fun M hM => (hb.2 M hM).1) hN ?_ ?_
    · rw [inputIdx, Array.size_ofFn]
      exact hq
    · rw [inputIdx, Array.size_ofFn]
      exact hNq

/-- The opening of a folding round whose matrix has log-height at most `N` and whose log arity
is below `64` fits the wire format. -/
theorem commitPhaseStepWireOk_roundOpening (numQueries : ℕ) (arities : List ℕ)
    (salts : HidingSalts) (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) {N : ℕ}
    (ha : arities.getD i 1 < 64) (hh : M.logHeight ≤ N)
    (hc : (N + 1) * (numQueries + 1) < cap64) :
    CommitPhaseStepWireOk HidingPathsWireOk
      (roundOpening G numQueries arities salts indices M i) := by
  obtain ⟨hN, hq, hNq⟩ := caps_of hc
  refine ⟨?_, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · show arities.getD i 1 < 256
    omega
  · show (Array.ofFn (n := numQueries) _).size < cap64
    rw [Array.size_ofFn]
    exact hq
  · obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
    refine ⟨?_, fun _ _ => trivial⟩
    rw [siblingsAt, Array.size_ofFn]
    have h2 : 2 ^ arities.getD i 1 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ 63 < cap64 := by norm_num
    omega
  · refine hidingPathsWireOk_hidingProofOf _ _ _ _ (N := N) (fun M' hM' => ?_) hN ?_ ?_
    · rw [List.mem_singleton] at hM'
      subst hM'
      exact hh
    · rw [Array.size_ofFn]
      exact hq
    · rw [Array.size_ofFn]
      exact hNq

end Openings

/-! ## The honest proof -/

section Honest

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

theorem size_friOut_commits (params : FriParams) (ch : StarkChal)
    (cl : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    (friOut G params a salts ch fuel cl s).rounds.commits.size =
      (scheduleOfShape params (claimShape cl)).length :=
  size_friRun_commits G a salts _ _ _ fuel _ _

theorem size_friOut_witnesses (params : FriParams) (ch : StarkChal)
    (cl : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    (friOut G params a salts ch fuel cl s).rounds.witnesses.size =
      (scheduleOfShape params (claimShape cl)).length :=
  size_friRun_witnesses G a salts _ _ _ fuel _ _

theorem finalPoly_friOut (params : FriParams) (ch : StarkChal)
    (cl : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    (friOut G params a salts ch fuel cl s).finalPoly =
      a.finalPoly ch (friOut G params a salts ch fuel cl s).sched
        (friOut G params a salts ch fuel cl s).rounds.betas := rfl

theorem commitPhaseWitnesses_honest :
    (hidingSingleProofOf G pk a salts claims fuel).openingProof.commitPowWitnesses =
      (honestFri G pk a salts claims fuel).rounds.witnesses := rfl

theorem finalPoly_honest :
    (hidingSingleProofOf G pk a salts claims fuel).openingProof.finalPoly =
      (honestFri G pk a salts claims fuel).finalPoly := rfl

theorem commitPhaseOpenings_honest :
    (hidingSingleProofOf G pk a salts claims fuel).openingProof.commitPhaseOpenings =
      ((List.range (honestArities G pk a salts claims).length).map fun i =>
        roundOpening G pk.pub.sys.fri.numQueries (honestArities G pk a salts claims) salts
          (honestFri G pk a salts claims fuel).indices
          (roundMatrix G a (starkRun G pk a salts claims).ch (honestFri G pk a salts claims fuel)
            pk.pub.sys.fri.commitPowBits fuel salts (honestSchedState G pk a salts claims) i)
          i).toArray := rfl

theorem honestArities_eq : honestArities G pk a salts claims = pubSchedule pk.pub :=
  scheduleOfShape_claimsOfRun pk.pub _ _

theorem matsBounded_inputBatches {N : ℕ} (hfix : MatsBounded N pk.fixed) (ha : AlgBounded a N)
    (ch : StarkChal) : ∀ b ∈ inputBatches pk a salts ch, MatsBounded N b.1 := by
  intro b hb
  unfold inputBatches at hb
  rcases List.mem_append.mp hb with hb | hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ha.stage1
    · exact ha.stage2 _ _
    · exact ha.quotient _ _ _
  · split at hb
    · rw [List.mem_singleton] at hb
      subst hb
      exact hfix
    · simp at hb

theorem length_inputBatches_le (ch : StarkChal) : (inputBatches pk a salts ch).length ≤ 4 := by
  unfold inputBatches
  split <;> simp

/-- **The honest single proof fits the wire format**, under any oracle, when the key passes the
runnable wire check `wireKeyOk pk.pub N`, its fixed matrices are bounded by `N`, and the
algebraic part is bounded by `N`. -/
theorem zkSingleWireOk_honest {N : ℕ} (hk : wireKeyOk pk.pub N = true)
    (hfix : MatsBounded N pk.fixed) (ha : AlgBounded a N) :
    ZkSingleWireOk (hidingSingleProofOf G pk a salts claims fuel) := by
  simp only [wireKeyOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨hc, hact⟩, hld⟩, hld8⟩, hsl⟩, hsa⟩ := hk
  obtain ⟨hN, hq, -⟩ := caps_of hc
  have hN' : N < cap64 := by omega
  have hsched : (scheduleOfShape pk.pub.sys.fri
      (claimShape (honestClaims G pk a salts claims))).length < cap64 := by
    have := honestArities_eq G pk a salts claims
    unfold honestArities at this
    rw [this]
    exact hsl
  refine ⟨⟨hact, fun _ _ => trivial⟩, ⟨?_, fun _ _ => trivial⟩, ⟨hld, hld8⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [(opened_honest G pk a salts claims fuel).2.2.2.2]
    exact lt_of_le_of_lt (ha.accs _ _) hN'
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [commitPhaseCommits_honest, HidingProver.honestFri, size_friOut_commits]
    exact hsched
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [commitPhaseWitnesses_honest, HidingProver.honestFri, size_friOut_witnesses]
    exact hsched
  · rw [inputOpenings_honest]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.size_toArray, List.length_map]
      exact lt_of_le_of_lt (length_inputBatches_le pk a salts _) (by norm_num)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
      exact batchOpeningWireOk_inputOpening G _ _ _ b
        (matsBounded_inputBatches pk a salts hfix ha _ b hb) hc
  · rw [commitPhaseOpenings_honest]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.size_toArray, List.length_map, List.length_range]
      exact hsched
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
      rw [List.mem_range] at hi
      refine commitPhaseStepWireOk_roundOpening G _ _ _ _ _ _ (N := N) ?_ ?_ hc
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hsa _ (honestArities_eq G pk a salts claims ▸ List.getElem_mem hi)
      · unfold roundMatrix
        exact ha.friRound _ _ _ _
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [finalPoly_honest, HidingProver.honestFri, finalPoly_friOut]
    exact lt_of_le_of_lt (ha.finalPoly _ _ _) hN'
  · rw [(opened_honest G pk a salts claims fuel).2.2.1]
    exact roundOk_of ((ha.opened _).1) hN'
  · rw [(opened_honest G pk a salts claims fuel).2.2.2.1]
    exact roundOk_of ((ha.opened _).2.1) hN'
  · rw [(opened_honest G pk a salts claims fuel).1]
    exact roundOk_of ((ha.opened _).2.2.1) hN'
  · rw [(opened_honest G pk a salts claims fuel).2.1]
    exact roundOk_of ((ha.opened _).2.2.2) hN'

end Honest

end Cryptix.CertiFRI.Zk.HidingComplete
