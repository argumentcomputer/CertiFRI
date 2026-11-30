import CertiFriProofs.Exec.Stark.SoundnessTensorSponge
import CertiFriProofs.Exec.Stark.JohnsonLookups

/-!
# Constraints and lookup balance in the Johnson regime, with one witness

For a system with one circuit and a batch of one shard, verified by the pruned
multi-arity tensor STARK verifier (`Stark.verifyBatchTensorMultiArity` with
`prunedMmcs`) against an incremental sponge (`c = 3 / 2`): the probability that
the verifier accepts an attempt within the size bounds for which no tuple `w` of
the Johnson ball of the circuit both satisfies every constraint and has
balanced lookup messages is at most `N * εmax + 3 * N ^ 2 / (2 * |D|)`, for
`εmax` above every round error `roundErrJB`.

The event names one witness for both properties
(`BatchViolatesBalancedTensorPrunedSpongeJ`): stating separately that some tuple
satisfies the constraints and that some tuple is balanced would let different
tuples witness each.

## Contents

* `shard_goodTensorMultiSpongeJBL_of_derive_verify`,
  `shard_goodTensorMultiPrunedSpongeJBL`: in a good log for the Johnson state
  function with the lookup rounds (`sdoomedTensorMultiJBL`), an accepted shard
  has a tuple of its Johnson ball satisfying every constraint
  (`¬ ConstraintFailJ`), and, when it is the first shard of the preamble,
  neither lookup event happened at the drawn `β` and `γ` for the stage-1 ball
  of its first active circuit under the committed rows of the log.
* `verifyBatchTensorMultiArityPrunedSpongeJBL_good`: the deterministic
  statement. With one circuit, at most one shard, plain lookups and
  characteristic not two, an accepted batch in a good log has the joint
  witness (`balanced_of_johnson`).
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL`: the probability
  bound.
* `shard_goodTensorSpongeJBL_of_derive_verify`, `shard_goodTensorPrunedSpongeJBL`,
  `verifyBatchTensorPrunedSpongeJBL_good`,
  `soundness_verifyBatchTensorPrunedSpongeJBL`: the same for the binary-arity
  verifier `Stark.verifyBatchTensor` and the state function `sdoomedTensorJBL`.

The helpers on digests and Fiat–Shamir transcripts at the top restate those
of `Exec/Stark/SoundnessTensorSponge.lean` that are local to that file.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  projHashLog_append projHashLog_dlookup queryBound_mapHashToSponge run_mapHashToSponge
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Digests and transcripts -/

section Helpers

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_base_nilJB {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) : digestsIn mid = [] := by
  rw [digestsIn, List.filterMap_eq_nil_iff]
  intro o ho; obtain ⟨a, rfl⟩ := hmid o ho; rfl

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_batchFirstMessageSJB (sys : System F D) (pre : BatchPreamble F D) :
    digestsIn (batchFirstMessage (EF := EF) sys pre) =
      sys.preprocessedCommit.toList ++ pre.headers.toList.map (·.stage1Commit) := by
  have happ : ∀ m m' : RawMsg F EF D, digestsIn (m ++ m') = digestsIn m ++ digestsIn m' :=
    fun _ _ => List.filterMap_append
  have hcons : ∀ (n : ℕ) (m : RawMsg F EF D), digestsIn (observeNat n :: m) = digestsIn m :=
    fun _ _ => rfl
  have hshape : digestsIn (shapeMessage (EF := EF) sys) = [] :=
    digestsIn_base_nilJB fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, rfl⟩
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hfixed : digestsIn (fixedMessage (EF := EF) sys) = sys.preprocessedCommit.toList := by
    unfold fixedMessage; cases sys.preprocessedCommit <;> rfl
  have hactive : ∀ active : Array Bool,
      digestsIn (activeMessage (F := F) (EF := EF) (D := D) active) = [] := fun active =>
    digestsIn_base_nilJB fun o ho => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp ho; exact ⟨_, rfl⟩
  have hlogs : ∀ logs : Array ℕ,
      digestsIn (logs.toList.map (observeNat (F := F) (EF := EF) (D := D))) = [] := fun logs =>
    digestsIn_base_nilJB fun o ho => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp ho; exact ⟨_, rfl⟩
  have hclaims : ∀ claims : Array (Array F),
      digestsIn (claimsMessage (EF := EF) (D := D) claims) = [] := fun claims =>
    digestsIn_base_nilJB fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, rfl⟩
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ho
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨_, rfl⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; exact ⟨_, rfl⟩
  have hheaders : ∀ hs : List (ShardHeader F D),
      digestsIn (hs.flatMap fun h =>
        (activeMessage h.active ++ [.digest h.stage1Commit]
          ++ observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat
          ++ claimsMessage h.claims : RawMsg F EF D)) = hs.map (·.stage1Commit) := by
    intro hs
    induction hs with
    | nil => rfl
    | cons h hs ih =>
      rw [List.flatMap_cons, happ, ih, happ, happ, happ, hactive, hcons, hlogs, hclaims]; rfl
  have hmessages : ∀ ms : List (BatchMessage F),
      digestsIn (ms.flatMap fun m =>
        (observeNat m.args.size :: m.args.toList.map .base ++ [.base m.multiplicity] :
          RawMsg F EF D)) = [] := fun ms =>
    digestsIn_base_nilJB fun o ho => by
      obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp ho
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨_, rfl⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm; exact ⟨_, rfl⟩
      · exact ⟨_, List.mem_singleton.mp hm⟩
  rw [batchFirstMessage, happ, happ, happ, hshape, hfixed, hcons, hcons, hheaders, hmessages,
    List.nil_append, List.append_nil]


omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_batchFirstMessage_leJB (sys : System F D) (B : Bounds)
    {pre : BatchPreamble F D} (hsh : pre.headers.size ≤ B.shards) :
    (digestsIn (batchFirstMessage (EF := EF) sys pre)).length ≤ B.shards + 1 := by
  rw [digestsIn_batchFirstMessageSJB, List.length_append, List.length_map, Array.length_toList]
  cases sys.preprocessedCommit with
  | none => simp; omega
  | some _ => simp; omega

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem digestsIn_messagesMulti_le_oneJB {InputProof CommitProof : Type} (params : FriParams)
    (arities : List ℕ) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    (digestsIn (messagesMulti params arities commitments points values proof (j + 1))).length ≤ 1 := by
  rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero j)]
  split_ifs with hlt hcp hqp
  · simp [digestsIn]
  · simp [digestsIn]
  · simp [digestsIn, finalMessageMulti, List.filterMap_map]
  · simp [digestsIn, finalMessageMulti, List.filterMap_append, List.filterMap_map]

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_nextMsgTensorMulti_leJB (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (j : ℕ) (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) j) :
    (digestsIn (nextMsgTensorMulti M sys proof m0 mid j t)).length ≤ starkSpongeDigCap B j := by
  match j with
  | 0 => exact hm0
  | 1 => simp [nextMsgTensorMulti, digestsIn, starkSpongeDigCap]
  | 2 =>
    have hnil := digestsIn_base_nilJB hmid
    simp only [digestsIn] at hnil
    simp [nextMsgTensorMulti, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map,
      hnil, starkSpongeDigCap]
  | 3 => simp [nextMsgTensorMulti, digestsIn, starkSpongeDigCap]
  | 4 => simp [nextMsgTensorMulti, digestsIn, List.filterMap_map, starkSpongeDigCap]
  | k + 5 => exact digestsIn_messagesMulti_le_oneJB sys.fri _ #[] #[] #[] proof.openingProof k

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem headerOk_of_shardOkSJB {InputProof CommitProof : Type} (sys : System F D)
    (B : Bounds) {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true) {hdr : ShardHeader F D}
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (hclaims : hdr.claims.size ≤ B.claims) (hlen : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr := by
  simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, -⟩, hlogs'⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hact⟩ := hshape
  refine ⟨by rw [hactive]; exact hsize, by rw [hlogs, hactive]; exact hlogs', fun pos => ?_,
    hclaims, hlen⟩
  rw [hlogs]
  by_cases hpos : pos < (activeIndices proof.active).length
  · have hmem : ((activeIndices proof.active)[pos], pos) ∈ (activeIndices proof.active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hpos
    exact (hact _ hmem).1.1.1.1.1.1
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

omit [DecidableEq K] in
private theorem tAnsAt_chalsOf_fsTranscriptA_SJB {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) {i j : ℕ} (hj : j < i) :
    tAnsAt (chalsOf (fsTranscriptA f next i)) j =
      answer f (fun i => next i (fsTranscriptA f next i)) j := by
  have hlen : ∀ {n : ℕ} (tr : Transcript Msg (UTensorChal K fslots slots width) n),
      (chalsOf tr).length = n := by
    intro n tr
    induction tr with
    | nil => rfl
    | snoc _ _ _ ih =>
      show (chalsOf _ ++ [_]).length = _
      rw [List.length_append, ih, List.length_singleton]
  set ms : ℕ → Msg := fun i => next i (fsTranscriptA f next i)
  rw [fsTranscriptA_eq_fsTranscript]
  induction i with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ i ih =>
    show ((chalsOf (fsTranscript f ms i) ++ [answer f ms i])[j]?).getD _ = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
      exact ih hlt
    · have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript f ms j))
        (a := answer f ms j)
      rw [hlen] at heq
      rw [heq]; rfl

omit [DecidableEq K] in
private theorem tLastField_fsTranscriptA_SJB {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) (j : ℕ) :
    tLastField (fsTranscriptA f next (j + 1)) =
      (answer f (fun i => next i (fsTranscriptA f next i)) j).field := by
  show UTensorAns.field (f (.chal (fsTranscriptA f next j) (next j (fsTranscriptA f next j)))) =
    UTensorAns.field (f (.chal (fsTranscript f (fun i => next i (fsTranscriptA f next i)) j)
      (next j (fsTranscriptA f next j))))
  rw [← fsTranscriptA_eq_fsTranscript]

omit [Field K] [DecidableEq K] in
private theorem getElem?_msgs_fsTranscriptA_SJB {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) {i j : ℕ} (hj : j < i) :
    (fsTranscriptA f next i).msgs[j]? = some (next j (fsTranscriptA f next j)) := by
  induction i with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ i ih =>
    have hsnoc : (fsTranscriptA f next (i + 1)).msgs =
        (fsTranscriptA f next i).msgs ++ [next i (fsTranscriptA f next i)] := rfl
    rw [hsnoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [List.getElem?_append_left (by rw [Transcript.length_msgs]; exact hlt)]
      exact ih hlt
    · have heq := List.getElem?_concat_length (l := (fsTranscriptA f next j).msgs)
        (a := next j (fsTranscriptA f next j))
      rwa [Transcript.length_msgs] at heq

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The base-field rows under a root only depend on the committed rows under
that root. -/
private theorem baseRows_congrJB (M : StarkModel F EF K) {com com' : Compiled.Committed K D}
    {root : D} (h : com root = com' root) : M.baseRows com root = M.baseRows com' root := by
  funext dims mi i
  unfold StarkModel.baseRows
  rw [h]

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The lookup event at `β` only reads the committed rows under the commitments
to the main traces and to the fixed traces. -/
theorem lookupBetaFailJ_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {com com' : Compiled.Committed K D} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    {p : ℕ × ℕ} {b : K} (h1 : com hdr.stage1Commit = com' hdr.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    LookupBetaFailJ M sys θ com pre hdr p b ↔ LookupBetaFailJ M sys θ com' pre hdr p b := by
  unfold LookupBetaFailJ
  exact exists_congr fun _ => and_congr_left' (inBall1_congr h1 h3)

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The lookup event at `γ` only reads the committed rows under the commitments
to the main traces and to the fixed traces. -/
theorem lookupGammaFailJ_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {com com' : Compiled.Committed K D} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    {p : ℕ × ℕ} {b c : K} (h1 : com hdr.stage1Commit = com' hdr.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    LookupGammaFailJ M sys θ com pre hdr p b c ↔ LookupGammaFailJ M sys θ com' pre hdr p b c := by
  unfold LookupGammaFailJ
  exact exists_congr fun _ => and_congr_left' (inBall1_congr h1 h3)

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- What the shape check says about the sizes: the bitmap has one bit per
circuit, some circuit is active, and there is one lookup sum per active
circuit. -/
private theorem sizes_of_shapeOkJB {InputProof CommitProof : Type} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (hshape : Stark.shapeOk sys proof = true) :
    proof.active.size = sys.circuits.size ∧ 0 < (activeIndices proof.active).length ∧
      proof.intermediateAccumulators.size = (activeIndices proof.active).length := by
  simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, hact⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, haccs⟩, -⟩, -⟩ := hshape
  refine ⟨hsize, List.length_pos_iff.mpr fun hnil => ?_, haccs⟩
  rw [hnil] at hact
  cases hact

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- For a system of one circuit, a proof that passes the shape check has that
circuit as its only active circuit. -/
private theorem activeIndices_eq_of_shapeOkJB {InputProof CommitProof : Type} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (hone : sys.circuits.size = 1)
    (hshape : Stark.shapeOk sys proof = true) : activeIndices proof.active = [0] := by
  obtain ⟨hsize, hpos, -⟩ := sizes_of_shapeOkJB hshape
  unfold activeIndices at hpos ⊢
  rw [hsize, hone] at hpos ⊢
  simp only [List.range_one, List.filter_cons, List.filter_nil] at hpos ⊢
  split at hpos
  · next h => simp [h]
  · simp at hpos

omit [Field K] [DecidableEq K] [FieldOps F] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- For one lookup sum, the sum leaving the last circuit is the one leaving the
first. -/
private theorem toModel_back_getD_of_size_oneJB {K' : Type} [Field K'] (r : Refines EF K')
    {arr : Array EF} (h : arr.size = 1) :
    r.toModel (arr.back?.getD 0) = accOut (arr.map r.toModel) 0 := by
  rcases arr with ⟨_ | ⟨x, _ | ⟨y, l⟩⟩⟩
  · simp at h
  · simp [accOut]
  · simp at h

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem digestsIn_messages_le_oneJB {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    (digestsIn (messages params shape commitments points values proof (j + 1))).length ≤ 1 := by
  rw [messages, ite_eq_right (Nat.succ_ne_zero j)]
  split_ifs with hlt hcp hqp
  · simp [digestsIn]
  · simp [digestsIn]
  · simp [digestsIn, finalMessage, List.filterMap_map]
  · simp [digestsIn, finalMessage, List.filterMap_append, List.filterMap_map]

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_nextMsgTensor_leJB (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (j : ℕ) (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) j) :
    (digestsIn (nextMsgTensor M sys proof m0 mid j t)).length ≤ starkSpongeDigCap B j := by
  match j with
  | 0 => exact hm0
  | 1 => simp [nextMsgTensor, digestsIn, starkSpongeDigCap]
  | 2 =>
    have hnil := digestsIn_base_nilJB hmid
    simp only [digestsIn] at hnil
    simp [nextMsgTensor, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map,
      hnil, starkSpongeDigCap]
  | 3 => simp [nextMsgTensor, digestsIn, starkSpongeDigCap]
  | 4 => simp [nextMsgTensor, digestsIn, List.filterMap_map, starkSpongeDigCap]
  | k + 5 => exact digestsIn_messages_le_oneJB sys.fri _ #[] #[] #[] proof.openingProof k


end Helpers

/-! ## One witness for constraints and balance, multi-arity -/

section JohnsonLookupMultiSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem run_restoreShardPathsMultiHashMJB
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    (mapHashToSponge (restoreShardPathsMultiHashM M sys hcap pproof htwo t)).run f =
      (restoreShardPathsMultiM M sys hcap pproof htwo t).run (spongeToFS s₀ f) := by
  rw [run_mapHashToSponge]
  unfold restoreShardPathsMultiHashM restoreShardPathsMultiM
  simp only [run_bind, run_mapM_oc, run_restorePathsM, hasherOf_spongeToFS]
  generalize List.mapM (m := Option) id (List.map _ (List.finRange _)) = x
  generalize List.mapM (m := Option) id (List.map _ (List.range _)) = y
  cases x <;> cases y <;> rfl

private theorem outcome_shardsCompTensorMultiPrunedSpongeJB (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B m0 proofs i₀) l b l') (k : ℕ)
    {pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 [observeNat (i₀ + k)])
        l₀ b' l₁ ∧ l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompTensorMultiPrunedSponge] at h
    obtain ⟨b₁, l₁, h₁, h⟩ := outcome_bind.mp h
    obtain ⟨b₂, l₂, h₂, h₃⟩ := outcome_bind.mp h
    obtain ⟨-, rfl⟩ := h₃
    cases k with
    | zero =>
      obtain rfl : p = pproof := by simpa using hk
      exact ⟨l, b₁, l₁, h₁, h₂.prefix⟩
    | succ k =>
      obtain ⟨l₀, b', l₁', h', hp⟩ := ih (i₀ + 1) h₂ k (by simpa using hk)
      have e : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [e] at h'
      exact ⟨l₀, b', l₁', h', hp⟩

/-- **The Johnson state function with the lookup rounds, at the transcript of a
shard (multi-arity).** Given `GoodLogSponge` on `sdoomedTensorMultiJBL`, a
`deriveSpongeA` outcome and a subsequent `mapHashToSponge (P.verifyWithTensor ...)`
outcome of an accepted shard:

* every active circuit of the shard has a tuple of its Johnson ball satisfying
  all of its constraints, and
* if the shard is the first of the preamble, neither lookup event happened at
  the drawn `β` and `γ` for the stage-1 ball of its first active circuit, under
  the committed rows of the log.

The lookup rounds of the state function read the committed rows of the first
message, which carries the commitments to the main and the fixed traces, so the
two committed-row maps agree on the stage-1 ball. -/
theorem shard_goodTensorMultiSpongeJBL_of_derive_verify (V : Variant F EF D)
    (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJBL M sys V θ B hcap) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMulti M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoordMulti sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)))
      (modelProofMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (messagesMulti sys.fri
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers[0]? = some hdr → ∀ p, (activeIndices hdr.active).zipIdx[0]? = some p →
        hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ LookupBetaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p (M.ext.toModel β) ∧
          ¬ LookupGammaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p
            (M.ext.toModel β) (M.ext.toModel γ)) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood (sdoomedTensorMultiJBL_nil hcap)
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_SJB fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_SJB fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_SJB fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_SJB fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_goodTensorMultiJ_of_doomedL M sys hcap V θ B hfixed hheightOk hlb hθρ hθ1
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans hdl.2
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nilJB hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) =
          messagesMulti sys.fri arities #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < arities.length := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messagesMulti, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_SJB fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  rw [hcom_proj] at hres
  refine ⟨hres, fun h0 p hp => ?_⟩
  have hpmem : p ∈ (activeIndices proof.active).zipIdx := List.mem_of_getElem? hp
  have htwo' : proof.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem (d := M.extData.d) hpmem).trans htwo
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega)]; exact hdec
  obtain ⟨hb, hg⟩ := hdl.1 pre hdec' hpre _ h0 p hp htwo'
  have hβm : M.ext.toModel β = tFieldAt (chalsOf t) 0 := by
    rw [hfield 0 (by omega), hβ]; exact Function.surjInv_eq M.surj _
  have hγm : M.ext.toModel γ = tFieldAt (chalsOf t) 1 := by
    rw [hfield 1 (by omega), hγ]; exact Function.surjInv_eq M.surj _
  have h1 : M.baseRows (comAt msgs 0) proof.stage1Commit =
      M.baseRows (spongeCommittedRow l) proof.stage1Commit :=
    baseRows_congrJB M (by rw [hcom 0 (by omega)]; exact ite_eq_left hdig)
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comAt msgs 0) root = M.baseRows (spongeCommittedRow l) root :=
    fun root hroot => baseRows_congrJB M (by
      rw [hcom 0 (by omega)]; exact ite_eq_left (hdigFixed root hroot))
  rw [hβm, hγm]
  exact ⟨htwo', fun h => hb (by omega) ((lookupBetaFailJ_congr h1 h3).mpr h),
    fun h => hg (by omega) ((lookupGammaFailJ_congr h1 h3).mpr h)⟩

/-- `shard_goodTensorMultiSpongeJBL_of_derive_verify` for the pruned MMCS: the
paths are restored before the opening proof is checked. -/
theorem shard_goodTensorMultiPrunedSpongeJBL (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJBL M sys V θ B hcap) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 mid) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers[0]? = some hdr → ∀ p, (activeIndices hdr.active).zipIdx[0]? = some p →
        hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ LookupBetaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p (M.ext.toModel β) ∧
          ¬ LookupGammaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p
            (M.ext.toModel β) (M.ext.toModel γ)) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap (spongeToFS s₀ f) pproof m0
      mid hshape β γ acc s hγ hs hcheck
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorMultiPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensorMulti_leJB M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsMultiHashMJB s₀ M sys hcap f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    exact shard_goodTensorMultiSpongeJBL_of_derive_verify s₀ M sys hcap θ B V hfixed hheightOk hlb hθρ
      hθ1 hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver
      hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc
      hcheckUnp

/-- **The joint violation event (pruned batch).** Some shard of the batch has an
active circuit `p` for which no tuple `w` of its Johnson ball under the
committed rows of the log both satisfies every constraint of the circuit and
has balanced lookup messages. The messages of `w` are those of its `pre` and
`main` columns, with the public claims of the shard and the messages of the
batch (`itemsJ`). -/
def BatchViolatesBalancedTensorPrunedSpongeJ (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Prop :=
  ∃ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    a.preamble.headers[i]? = some hdr ∧ a.proofs[i]? = some proof ∧
    ∃ p ∈ (activeIndices proof.active).zipIdx,
      ¬ ∃ w : Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
        InBall M sys (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
            proof.stage1Commit proof.stage2Commit proof.quotientCommit θ p w ∧
          ¬ CircCFail M sys proof.logDegrees
            (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
            (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
            (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
              (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
            (proof.intermediateAccumulators.map M.ext.toModel) p
            (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w) ∧
          Balanced (itemsJ M sys a.preamble hdr p (projTuple1 (sys.circuits.getD p.1 default) w))

/-- **One witness for constraints and balance, deterministic (pruned
multi-arity batch).** For a system of one circuit with plain lookups, bounds of
one shard and characteristic not two: in a good log for the Johnson state
function with the lookup rounds, an accepted batch within the bounds has, for
its circuit, a tuple of the Johnson ball that satisfies every constraint and
has balanced lookup messages. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJBL_good
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hshards : B.shards = 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJBL M sys (batchVariant sys B N) θ B hcap) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f a := by
  rintro ⟨i, hdr, proof, hhdr, hproof, p, hp, hno⟩
  have hacc' := hacc
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  obtain rfl : i = 0 := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkSJB sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageSJB (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_leJB (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[0]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorMultiPrunedSpongeJB s₀ M sys hcap B _ _ 0 hout 0 hk
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat 0] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat 0]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat 0)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) 2)) = 0 :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  obtain ⟨hfail, hlook⟩ := shard_goodTensorMultiPrunedSpongeJBL s₀ M sys hcap θ B
    (batchVariant sys B N) hfixed hheightOk hlb hθρ hθ1 hgood hf proof
    (batchFirstMessage sys a.preamble) [observeNat 0] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck
  -- The only active circuit is circuit `0`, at position `0`.
  have hact : activeIndices proof.active = [0] := activeIndices_eq_of_shapeOkJB hone hshape
  obtain rfl : p = (0, 0) := by
    rw [hact] at hp
    simpa using hp
  obtain ⟨htwo, hβl, hγl⟩ := hlook hhdr (0, 0) (by rw [hactive, hact]; rfl)
  -- The verifier's sum checks.
  simp only [batchTensorMultiArityPrunedSpongeAccepts, batchTensorMultiArityPrunedAccepts,
    Stark.verifyBatchTensorMultiArity, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hacc'
  obtain ⟨-, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
  have hcl : (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true := by
    have hmem' : ((hdr, proof), 0) ∈
        (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem'
    simp only [Stark.shardOkTensorMultiArity, Bool.and_eq_true] at h
    exact h.2.1
  have hacc0 : M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (claimItems M hdr.claims) := by
    have hcm := (messagesAccumulator_model M _ _ (hdr.claims.toList.map fun claim => (claim, 1))
      hcl).2
    rw [List.map_map] at hcm
    refine hcm.trans (congrArg _ (List.map_congr_left fun c _ => ?_))
    simp [M.base.map_one]
  have hm : M.ext.toModel (messagesAccumulator
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (msgItems M a.preamble) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hlist : a.proofs.toList = [proof] := by
    have hsz1 : a.proofs.toList.length = 1 := by
      have := (Array.getElem?_eq_some_iff.mp hproof).1
      have := hcov.shards
      rw [Array.length_toList]
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz1
    have hp0 : a.proofs.toList[0]? = some proof := by rw [Array.getElem?_toList]; exact hproof
    rw [hx] at hp0 ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0
    rw [hp0]
  rw [← Array.foldl_toList, hlist] at hzero
  simp only [List.foldl] at hzero
  have hz := ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
  rw [M.ext.map_add] at hz
  change M.ext.toModel (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
    M.ext.toModel (Stark.residual proof) = 0 at hz
  rw [hm, Stark.residual,
    toModel_back_getD_of_size_oneJB M.ext (by rw [(sizes_of_shapeOkJB hshape).2.2, hact]; rfl)]
    at hz
  have hbal := balanced_of_johnson h2 (hdr := hdr) (pre := a.preamble)
    (by rw [hactive]; exact hact) hplain (le_trans (Nat.le_add_right _ _) htwo)
    (by rw [hactive, hstage1, hlogs]; exact hfail) hβl hγl hacc0 hz
  rw [hactive, hstage1, hlogs] at hbal
  exact hno hbal

/-- **Constraints and lookup balance with one witness, in the Johnson regime:
incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensorMultiArity` for one circuit and one shard** (beyond the
unique-decoding radius, `2 ^ (-lb) < θ ^ 2`), under any multi-arity tensor-PCS
`RbrSound` bound `εpcs`. The probability that the verifier accepts an attempt
within the bounds for which no tuple of the Johnson ball of the circuit both
satisfies every constraint and has balanced lookup messages is at most
`N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above every round error
`roundErrJB` and `N` the number of queries. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL [Fintype K] [Fintype D]
    [Nonempty D] (hone : sys.circuits.size = 1)
    (hplain : (sys.circuits.getD 0 default).LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hshards : B.shards = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJB M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJBL_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ hcap (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorMultiArityPrunedSpongeJBL_good s₀ M sys hcap θ B hone hplain h2 hshards
    hfixed hheightOk hN hcast hlb hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

end JohnsonLookupMultiSponge

/-! ## One witness for constraints and balance, binary arity -/

section JohnsonLookupSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem run_restoreShardPathsHashMJB
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) :
    (mapHashToSponge (restoreShardPathsHashM M sys pproof htwo t)).run f =
      (restoreShardPathsM M sys pproof htwo t).run (spongeToFS s₀ f) := by
  rw [run_mapHashToSponge]
  unfold restoreShardPathsHashM restoreShardPathsM
  simp only [run_bind, run_mapM_oc, run_restorePathsM, hasherOf_spongeToFS]
  generalize List.mapM (m := Option) id (List.map _ (List.finRange _)) = x
  generalize List.mapM (m := Option) id (List.map _ (List.range _)) = y
  cases x <;> cases y <;> rfl


private theorem outcome_shardsCompTensorPrunedSpongeJB (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompTensorPrunedSponge s₀ M sys B m0 proofs i₀) l b l') (k : ℕ)
    {pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompTensorPrunedSponge s₀ M sys B pproof m0 [observeNat (i₀ + k)]) l₀ b' l₁ ∧
        l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompTensorPrunedSponge] at h
    obtain ⟨b₁, l₁, h₁, h⟩ := outcome_bind.mp h
    obtain ⟨b₂, l₂, h₂, h₃⟩ := outcome_bind.mp h
    obtain ⟨-, rfl⟩ := h₃
    cases k with
    | zero =>
      obtain rfl : p = pproof := by simpa using hk
      exact ⟨l, b₁, l₁, h₁, h₂.prefix⟩
    | succ k =>
      obtain ⟨l₀, b', l₁', h', hp⟩ := ih (i₀ + 1) h₂ k (by simpa using hk)
      have e : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [e] at h'
      exact ⟨l₀, b', l₁', h', hp⟩


/-- **The Johnson state function with the lookup rounds, at the transcript of a
shard (binary arity).** As `shard_goodTensorMultiSpongeJBL_of_derive_verify`, for
`sdoomedTensorJBL`: every active circuit of the accepted shard has a tuple of its
Johnson ball satisfying all of its constraints, and, if the shard is the first
of the preamble, neither lookup event happened at the drawn `β` and `γ` for the
stage-1 ball of its first active circuit. -/
theorem shard_goodTensorSpongeJBL_of_derive_verify (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJBL M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensor M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoord sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (modelProof M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => view M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (messages sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParams M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers[0]? = some hdr → ∀ p, (activeIndices hdr.active).zipIdx[0]? = some p →
        hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ LookupBetaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p (M.ext.toModel β) ∧
          ¬ LookupGammaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p
            (M.ext.toModel β) (M.ext.toModel γ)) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensor (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood sdoomedTensorJBL_nil
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_SJB fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_SJB fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_SJB fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_SJB fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_goodTensorJ_of_doomedL M sys V θ B hfixed hheightOk hlb hθρ hθ1
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans hdl.2
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nilJB hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) = messages sys.fri shape #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < numRounds sys.fri shape := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messages, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_SJB fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  rw [hcom_proj] at hres
  refine ⟨hres, fun h0 p hp => ?_⟩
  have hpmem : p ∈ (activeIndices proof.active).zipIdx := List.mem_of_getElem? hp
  have htwo' : proof.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem (d := M.extData.d) hpmem).trans htwo
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega)]; exact hdec
  obtain ⟨hb, hg⟩ := hdl.1 pre hdec' hpre _ h0 p hp htwo'
  have hβm : M.ext.toModel β = tFieldAt (chalsOf t) 0 := by
    rw [hfield 0 (by omega), hβ]; exact Function.surjInv_eq M.surj _
  have hγm : M.ext.toModel γ = tFieldAt (chalsOf t) 1 := by
    rw [hfield 1 (by omega), hγ]; exact Function.surjInv_eq M.surj _
  have h1 : M.baseRows (comAt msgs 0) proof.stage1Commit =
      M.baseRows (spongeCommittedRow l) proof.stage1Commit :=
    baseRows_congrJB M (by rw [hcom 0 (by omega)]; exact ite_eq_left hdig)
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comAt msgs 0) root = M.baseRows (spongeCommittedRow l) root :=
    fun root hroot => baseRows_congrJB M (by
      rw [hcom 0 (by omega)]; exact ite_eq_left (hdigFixed root hroot))
  rw [hβm, hγm]
  exact ⟨htwo', fun h => hb (by omega) ((lookupBetaFailJ_congr h1 h3).mpr h),
    fun h => hg (by omega) ((lookupGammaFailJ_congr h1 h3).mpr h)⟩
/-- `shard_goodTensorSpongeJBL_of_derive_verify` for the pruned MMCS: the paths
are restored before the opening proof is checked. -/
theorem shard_goodTensorPrunedSpongeJBL (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJBL M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B pproof m0 mid) l₀ b l₁) (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers[0]? = some hdr → ∀ p, (activeIndices hdr.active).zipIdx[0]? = some p →
        hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ LookupBetaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p (M.ext.toModel β) ∧
          ¬ LookupGammaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p
            (M.ext.toModel β) (M.ext.toModel γ)) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensor_pruned M sys (spongeToFS s₀ f) pproof m0 mid hshape β γ
      acc s hγ hs hcheck
  have hnextEq : nextMsgTensor (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensor_leJB M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParams M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsHashMJB s₀ M sys f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    exact shard_goodTensorSpongeJBL_of_derive_verify s₀ M sys θ B V hfixed hheightOk hlb hθρ hθ1
      hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver hl₁ hdec
      hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc hcheckUnp

/-- **One witness for constraints and balance, deterministic (pruned
binary-arity batch).** For a system of one circuit with plain lookups, bounds of
one shard and characteristic not two: in a good log for the Johnson state
function with the lookup rounds, an accepted batch within the bounds has, for
its circuit, a tuple of the Johnson ball that satisfies every constraint and
has balanced lookup messages. -/
theorem verifyBatchTensorPrunedSpongeJBL_good
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hshards : B.shards = 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJBL M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f a := by
  rintro ⟨i, hdr, proof, hhdr, hproof, p, hp, hno⟩
  have hacc' := hacc
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  obtain rfl : i = 0 := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkSJB sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageSJB (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_leJB (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[0]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorPrunedSpongeJB s₀ M sys B _ _ 0 hout 0 hk
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat 0] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat 0]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat 0)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) 2)) = 0 :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  obtain ⟨hfail, hlook⟩ := shard_goodTensorPrunedSpongeJBL s₀ M sys θ B
    (batchVariant sys B N) hfixed hheightOk hlb hθρ hθ1 hgood hf proof
    (batchFirstMessage sys a.preamble) [observeNat 0] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck
  -- The only active circuit is circuit `0`, at position `0`.
  have hact : activeIndices proof.active = [0] := activeIndices_eq_of_shapeOkJB hone hshape
  obtain rfl : p = (0, 0) := by
    rw [hact] at hp
    simpa using hp
  obtain ⟨htwo, hβl, hγl⟩ := hlook hhdr (0, 0) (by rw [hactive, hact]; rfl)
  -- The verifier's sum checks.
  simp only [batchTensorPrunedSpongeAccepts, batchTensorPrunedAccepts,
    Stark.verifyBatchTensor, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hacc'
  obtain ⟨-, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
  have hcl : (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true := by
    have hmem' : ((hdr, proof), 0) ∈
        (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem'
    simp only [Stark.shardOkTensor, Bool.and_eq_true] at h
    exact h.2.1
  have hacc0 : M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (claimItems M hdr.claims) := by
    have hcm := (messagesAccumulator_model M _ _ (hdr.claims.toList.map fun claim => (claim, 1))
      hcl).2
    rw [List.map_map] at hcm
    refine hcm.trans (congrArg _ (List.map_congr_left fun c _ => ?_))
    simp [M.base.map_one]
  have hm : M.ext.toModel (messagesAccumulator
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (msgItems M a.preamble) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hlist : a.proofs.toList = [proof] := by
    have hsz1 : a.proofs.toList.length = 1 := by
      have := (Array.getElem?_eq_some_iff.mp hproof).1
      have := hcov.shards
      rw [Array.length_toList]
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz1
    have hp0 : a.proofs.toList[0]? = some proof := by rw [Array.getElem?_toList]; exact hproof
    rw [hx] at hp0 ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0
    rw [hp0]
  rw [← Array.foldl_toList, hlist] at hzero
  simp only [List.foldl] at hzero
  have hz := ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
  rw [M.ext.map_add] at hz
  change M.ext.toModel (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
    M.ext.toModel (Stark.residual proof) = 0 at hz
  rw [hm, Stark.residual,
    toModel_back_getD_of_size_oneJB M.ext (by rw [(sizes_of_shapeOkJB hshape).2.2, hact]; rfl)]
    at hz
  have hbal := balanced_of_johnson h2 (hdr := hdr) (pre := a.preamble)
    (by rw [hactive]; exact hact) hplain (le_trans (Nat.le_add_right _ _) htwo)
    (by rw [hactive, hstage1, hlogs]; exact hfail) hβl hγl hacc0 hz
  rw [hactive, hstage1, hlogs] at hbal
  exact hno hbal

/-- **Constraints and lookup balance with one witness, in the Johnson regime:
incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensor` for one circuit and one shard** (beyond the
unique-decoding radius, `2 ^ (-lb) < θ ^ 2`), under any tensor-PCS
`RbrSound` bound `εpcs`. The probability that the verifier accepts an attempt
within the bounds for which no tuple of the Johnson ball of the circuit both
satisfies every constraint and has balanced lookup messages is at most
`N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above every round error
`roundErrJB` and `N` the number of queries. -/
theorem soundness_verifyBatchTensorPrunedSpongeJBL [Fintype K] [Fintype D]
    [Nonempty D] (hone : sys.circuits.size = 1)
    (hplain : (sys.circuits.getD 0 default).LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hshards : B.shards = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJB M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJBL_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorPrunedSpongeJBL_good s₀ M sys θ B hone hplain h2 hshards
    hfixed hheightOk hN hcast hlb hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

end JohnsonLookupSponge

end CertiFri.Exec.Stark
