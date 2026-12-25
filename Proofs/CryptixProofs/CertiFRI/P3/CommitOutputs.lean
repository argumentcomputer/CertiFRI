import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.P3.Pruned
import CryptixProofs.CertiFRI.Merkle.Tree
import CryptixProofs.CertiFRI.P3.SimMerkle

/-!
# The commitments an accepting pinned verifier opens are hash outputs

A digest is an *output* of a Merkle hasher `H` if it is the hash of some rows or the compression
of some pair (`IsHashOutput`). The root of a tree is one (`isHashOutput_root`), and so is the root
an accepted opening climbs to, since a climb starts from the hash of the opened rows and every
step is a compression (`isHashOutput_of_verifyOpening`). The input checks of FRI open every
committed batch at every query, so with at least one query every input commitment is an output
(`isHashOutput_of_inputChecks`). Up the binary pinned batch verifier, this holds for the stage-1,
stage-2 and quotient commitments of every shard and for the fixed commitment of the system
(`commitOutputs_of_verifyBatchPinned`).

Under the byte-level hasher `baseHasherOf sep G`, an output is an answer of `G` to an input that
the transcript simulator reads as a Merkle query (`exists_merkleQ_of_isHashOutput`).
-/

namespace Cryptix.CertiFRI.P3.CommitOutputs

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

/-- `d` is an output of the hasher `H`: a hash of rows or a compression. -/
def IsHashOutput {T D : Type} (H : MerkleHasher T D) (d : D) : Prop :=
  (∃ xs, H.hashRows xs = d) ∨ ∃ a b, H.compress a b = d

/-! ## Roots and openings -/

section Merkle

variable {T D : Type} {H : MerkleHasher T D}

theorem isHashOutput_hashRows (xs : Array T) : IsHashOutput H (H.hashRows xs) :=
  .inl ⟨xs, rfl⟩

theorem isHashOutput_compress (a b : D) : IsHashOutput H (H.compress a b) :=
  .inr ⟨a, b, rfl⟩

/-- Every node of a tree is an output. -/
theorem isHashOutput_nodeFrom (ms : List (Cryptix.CertiFRI.Merkle.Matrix T)) :
    ∀ dist h j, IsHashOutput H (Cryptix.CertiFRI.Merkle.Tree.nodeFrom H ms dist h j)
  | 0, _, _ => by
    rw [Cryptix.CertiFRI.Merkle.Tree.nodeFrom]
    exact isHashOutput_hashRows _
  | _ + 1, _, _ => by
    rw [Cryptix.CertiFRI.Merkle.Tree.nodeFrom, Cryptix.CertiFRI.Merkle.Tree.injectAt]
    split
    · exact isHashOutput_compress _ _
    · exact isHashOutput_compress _ _

/-- **The root of a tree is an output.** -/
theorem isHashOutput_root (H : MerkleHasher T D) (ms : List (Cryptix.CertiFRI.Merkle.Matrix T)) :
    IsHashOutput H (Cryptix.CertiFRI.Merkle.root H ms) := by
  unfold Cryptix.CertiFRI.Merkle.root Cryptix.CertiFRI.Merkle.node
  exact isHashOutput_nodeFrom ms _ _ _

/-- A climb from an output reaches an output. -/
theorem isHashOutput_climb (dims : List Dimensions) (rows : List (Array T)) :
    ∀ (h index : ℕ) (digest : D) (path : List D), IsHashOutput H digest →
      IsHashOutput H (Merkle.climb H dims rows h index digest path)
  | _, _, _, [], hd => hd
  | _, _, _, _ :: path, _ => by
    rw [Merkle.climb]
    refine isHashOutput_climb dims rows _ _ _ path ?_
    unfold Merkle.inject Merkle.parent
    split
    · exact isHashOutput_compress _ _
    · split <;> exact isHashOutput_compress _ _

variable [DecidableEq D]

/-- **The root of an accepted opening is an output.** -/
theorem isHashOutput_of_verifyOpening {root : D} {dims : Array Dimensions} {index : ℕ}
    {rows : Array (Array T)} {path : List D}
    (h : Merkle.verifyOpening H root dims index rows path = true) : IsHashOutput H root := by
  obtain ⟨-, -, hroot⟩ := Merkle.verifyOpening_eq_true h
  rw [← hroot]
  exact isHashOutput_climb _ _ _ _ _ _ (isHashOutput_hashRows _)

/-- The root of an accepted opening at a non-empty list of indices is an output. -/
theorem isHashOutput_of_verifyOpenings {root : D} {dims : Array Dimensions}
    {indices : Array ℕ} {openedRows : Array (Array (Array T))} {paths : Array (List D)}
    (h : Merkle.verifyOpenings H root dims indices openedRows paths = true)
    (hpos : 0 < indices.size) : IsHashOutput H root := by
  have hsz : openedRows.size = indices.size := by
    simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  obtain ⟨_, hp⟩ := Merkle.verifyOpenings_query h (query := 0)
    (Array.getElem?_eq_getElem hpos) (Array.getElem?_eq_getElem (by omega))
  exact isHashOutput_of_verifyOpening hp

/-- The root of an opening at a non-empty list of indices that `prunedMmcs` accepts is an
output. -/
theorem isHashOutput_of_prunedMmcs {root : D} {dims : Array Dimensions} {indices : Array ℕ}
    {openedRows : Array (Array (Array T))} {proof : (prunedMmcs H).MultiProof}
    (h : (prunedMmcs H).verifyMultiBatch root dims indices openedRows proof = true)
    (hpos : 0 < indices.size) : IsHashOutput H root := by
  obtain ⟨_, -, hv⟩ := prunedMmcs_accepts h
  exact isHashOutput_of_verifyOpenings hv hpos

end Merkle

/-! ## The FRI verifier -/

section Fri

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [DecidableEq D] {H : MerkleHasher F D}

omit [FieldOps F] [TwoAdicOps F] in
/-- **With a query, the input checks make every input commitment an output.** -/
theorem isHashOutput_of_inputChecks {params : FriParams} {shape : ClaimShape}
    {commitments : Array D} {inputOpenings : Array (BatchOpening F (prunedMmcs H).MultiProof)}
    {indices : Array ℕ}
    (h : inputChecks (prunedMmcs H) params shape commitments inputOpenings indices = true)
    (hq : 0 < params.numQueries) {b : ℕ} (hb : b < shape.length) {r : D}
    (hr : commitments[b]? = some r) : IsHashOutput H r := by
  simp only [inputChecks, List.all_eq_true, List.mem_range] at h
  have hb' := h b hb
  cases ho : inputOpenings[b]? with
  | none => simp [hr, ho] at hb'
  | some o =>
    simp only [hr, ho] at hb'
    exact isHashOutput_of_prunedMmcs hb' (by simp [hq])

theorem inputChecks_of_verifyWithTensor {fM : Mmcs EF D} {params : FriParams}
    {shape : ClaimShape} {commitments : Array D} {points values : Array EF}
    {proof : FriProof F EF D (prunedMmcs H).MultiProof fM.MultiProof}
    {ch : TensorChallenges EF}
    (h : verifyWithTensor (prunedMmcs H) fM params shape commitments points values proof ch =
      true) :
    inputChecks (prunedMmcs H) params shape commitments proof.inputOpenings ch.indices = true := by
  simp only [verifyWithTensor, Bool.and_eq_true] at h
  exact h.1.1.2

/-- **The commitments of the claims of an accepted opening proof are outputs.** -/
theorem isHashOutput_of_verifyClaimsFromTensor [Inhabited D] {σ : Type} {fM : Mmcs EF D}
    {chal : Challenger σ F EF D} {s : σ} {params : FriParams}
    {claims : Array (CommitmentOpening EF D)}
    {proof : FriProof F EF D (prunedMmcs H).MultiProof fM.MultiProof}
    (h : verifyClaimsFromTensor (prunedMmcs H) fM chal s params claims proof = true)
    (hq : 0 < params.numQueries) {i : ℕ} (hi : i < claims.size) :
    IsHashOutput H claims[i].commitment := by
  simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at h
  exact isHashOutput_of_inputChecks (inputChecks_of_verifyWithTensor h.2.2) hq
    (b := i) (r := claims[i].commitment) (by simp [claimShape, hi]) (by simp [hi])

end Fri

/-! ## The pinned batch verifier -/

section Pinned

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]

/-- A property of every commitment of the pinned opening claims holds of the stage-1, stage-2
and quotient commitments and of the fixed commitment. -/
theorem forall_commitment_openingClaimsPinned {IP CP : Type} {P : D → Prop}
    (sys : System F D) (proof : Proof F EF D IP CP) (zeta z0 : EF) (pins : Array (Array EF))
    (h : ∀ i (hi : i < (openingClaimsPinned sys proof zeta z0 pins).size),
      P (openingClaimsPinned sys proof zeta z0 pins)[i].commitment) :
    P proof.stage1Commit ∧ P proof.stage2Commit ∧ P proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → P c := by
  unfold openingClaimsPinned at h
  cases hc : sys.preprocessedCommit with
  | none =>
    simp only [hc] at h
    refine ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp), fun _ hc' => by cases hc'⟩
  | some c =>
    simp only [hc] at h
    refine ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp), fun c' hc' => ?_⟩
    cases hc'
    simpa using h 3 (by simp)

variable [Inhabited D] [DecidableEq D]

omit [DecidableEq D] in
theorem verifyClaims_of_checkAfterChallengesPinned {iM : Mmcs F D} {fM : Mmcs EF D}
    {chal : Challenger σ F EF D} {sys : System F D}
    {proof : Proof F EF D iM.MultiProof fM.MultiProof} {s : σ}
    {beta gamma acc z0 : EF} {pins : Array (Array EF)}
    (h : checkAfterChallengesPinned false iM fM chal sys proof s beta gamma acc z0 pins = true) :
    verifyClaimsFromTensor iM fM chal (mainChallenges chal s proof).state sys.fri
      (openingClaimsPinned sys proof (mainChallenges chal s proof).zeta z0 pins)
      proof.openingProof = true := by
  simp only [checkAfterChallengesPinned, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  exact h.1.2

theorem checkAfterChallengesPinned_of_shardOkPinnedWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit F → ℕ}
    {multiArity : Bool} {iM : Mmcs F D}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D} {s : σ}
    {beta gamma z0 : EF} {shard : ℕ} {header : ShardHeader F D} {pins : Array (Array EF)}
    {proof : Proof F EF D iM.MultiProof fM.MultiProof}
    (h : shardOkPinnedWith qlog multiArity iM fM chal sys s beta gamma z0 shard header pins proof = true) :
    ∃ s' acc, checkAfterChallengesPinned multiArity iM fM chal sys proof s' beta gamma acc z0
      pins = true := by
  simp only [shardOkPinnedWith, Bool.and_eq_true] at h
  exact ⟨_, _, h.2.2⟩

theorem checkAfterChallengesPinned_of_shardOkPinned {multiArity : Bool} {iM : Mmcs F D}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D} {s : σ}
    {beta gamma z0 : EF} {shard : ℕ} {header : ShardHeader F D} {pins : Array (Array EF)}
    {proof : Proof F EF D iM.MultiProof fM.MultiProof}
    (h : shardOkPinned multiArity iM fM chal sys s beta gamma z0 shard header pins proof = true) :
    ∃ s' acc, checkAfterChallengesPinned multiArity iM fM chal sys proof s' beta gamma acc z0
      pins = true :=
  checkAfterChallengesPinned_of_shardOkPinnedWith (qlog := Stark.quotientLog) (h := h) ..

/-- `shardOkPinned_of_verifyBatchPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shardOkPinned_of_verifyBatchPinnedWith {qlog : Cryptix.CertiFRI.Stark.Circuit F → ℕ}
    {multiArity : Bool} {iM : Mmcs F D}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D iM.MultiProof fM.MultiProof}
    (h : verifyBatchPinnedWith qlog multiArity iM fM chal init sys pb = true)
    {k : ℕ} (hk : k < pb.batch.proofs.size) :
    ∃ s beta gamma z0 header pins,
      shardOkPinnedWith qlog multiArity iM fM chal sys s beta gamma z0 k header pins
        pb.batch.proofs[k] = true := by
  simp only [verifyBatchPinnedWith, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hsz⟩, -⟩, ⟨-, hall⟩, -⟩ := h
  have hlen : k <
    ((pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx).length := by
    simp [hsz, hk]
  have hx := hall _ (List.getElem_mem hlen)
  simp only [List.getElem_zipIdx, List.getElem_zip, Array.getElem_toList, Nat.zero_add] at hx
  exact ⟨_, _, _, _, _, _, hx⟩

/-- An accepted pinned batch has an accepted shard at every proof. -/
theorem shardOkPinned_of_verifyBatchPinned {multiArity : Bool} {iM : Mmcs F D}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D iM.MultiProof fM.MultiProof}
    (h : verifyBatchPinned multiArity iM fM chal init sys pb = true)
    {k : ℕ} (hk : k < pb.batch.proofs.size) :
    ∃ s beta gamma z0 header pins,
      shardOkPinned multiArity iM fM chal sys s beta gamma z0 k header pins
        pb.batch.proofs[k] = true :=
  shardOkPinned_of_verifyBatchPinnedWith (qlog := Stark.quotientLog) (h := h) (hk := hk) ..

/-- **An accepting run of the binary pinned batch verifier hashes to every commitment it
opens**: with at least one query, the stage-1, stage-2 and quotient commitments of every shard
and the fixed commitment of the system are outputs of the input-matrix hasher. -/
theorem commitOutputs_of_verifyBatchPinned {H₁ : MerkleHasher F D} {H₂ : MerkleHasher EF D}
    {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂) C init sys pb = true)
    {k : ℕ} (hk : k < pb.batch.proofs.size) :
    IsHashOutput H₁ pb.batch.proofs[k].stage1Commit ∧
      IsHashOutput H₁ pb.batch.proofs[k].stage2Commit ∧
      IsHashOutput H₁ pb.batch.proofs[k].quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := shardOkPinned_of_verifyBatchPinned h hk
  obtain ⟨_, _, hc⟩ := checkAfterChallengesPinned_of_shardOkPinned hs
  have hv := verifyClaims_of_checkAfterChallengesPinned hc
  exact forall_commitment_openingClaimsPinned sys _ _ _ _ fun _ hi =>
    isHashOutput_of_verifyClaimsFromTensor hv hq hi

end Pinned

/-! ## Byte level -/

open Encoding ByteOracle in
/-- **An output of the byte-level base hasher is an answer of `G` to a Merkle query of the
transcript simulator.** -/
theorem exists_merkleQ_of_isHashOutput {sep : DomainSep} {G : DomainSep.KeyedInput → Digest}
    {r : Digest} (h : IsHashOutput (baseHasherOf sep G) r) :
    ∃ x, G x = r ∧ ∃ q, TranscriptSim.merkleQ sep x = some q := by
  rcases h with ⟨xs, hx⟩ | ⟨a, b, hx⟩
  · exact ⟨_, hx, _, TranscriptSim.merkleQ_leaf sep xs⟩
  · exact ⟨_, hx, _, TranscriptSim.merkleQ_node sep a b⟩

end Cryptix.CertiFRI.P3.CommitOutputs
