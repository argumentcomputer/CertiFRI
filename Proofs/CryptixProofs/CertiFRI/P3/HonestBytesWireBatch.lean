import CryptixProofs.CertiFRI.P3.HonestBytesWire

/-!
# The honest batch proofs fit the wire format: shards and batches

The lengths of a shard proof of the honest prover other than those of its opening proof are fixed
by the activation bitmap, the log trace heights and the widths of the circuits; those of the
opening proof are bounded in `P3/HonestBytesWire.lean` from the claims it opens, which this file
bounds the same way. `honestWireOk` collects the bounds into one runnable check on the system and
the batch witness, and `wireOk_honestBytesBatch`, `wireOk_honestBytesBatchU` derive from it that
the honest batch proofs fit the wire format under every oracle.
-/

namespace Cryptix.CertiFRI.P3.HonestWire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.ByteOracle GoldilocksExt3

/-! ## The checks -/

/-- The widths of a circuit fit the wire format: its main and fixed columns together, its lookup
columns, and its quotient chunks over the cubic extension. -/
def circuitWireOk (c : Circuit Goldilocks) : Bool :=
  decide (c.mainWidth + c.preprocessedWidth < wireCap) && decide (c.stage2Width < wireCap) &&
    decide (c.quotientDegree * 3 < wireCap)

/-- What a shard header carries of a shard witness fits the wire format: the activation bitmap,
the log trace heights (each below `2 ^ 8`) and the claims. -/
def shardWitnessWireOk (w : ShardWitness Goldilocks) : Bool :=
  vecOk anyOk w.active && vecOk byteOk w.logDegrees && vecOk (vecOk anyOk) w.claims

/-- The bounds on the system: the number of queries times one more than the two-adicity, the
length of the final polynomial, `2 ^ maxLogArity`, the number of circuits and their widths. -/
def sysWireOk (sys : System Goldilocks Digest) : Bool :=
  decide ((TwoAdicOps.twoAdicity (F := Goldilocks) + 1) * sys.fri.numQueries < wireCap)
    && decide (sys.fri.finalPolyLen < wireCap) && decide (sys.fri.maxLogArity < 64)
    && decide (sys.circuits.size < wireCap) && sys.circuits.all circuitWireOk

/-- **The runnable bound on the lengths of the honest proofs**: `sysWireOk` on the system, and the
shards and the messages of the batch witness fit the wire format. It reads no oracle. -/
def honestWireOk (sys : System Goldilocks Digest) (bw : BatchWitness Goldilocks) : Bool :=
  sysWireOk sys && vecOk shardWitnessWireOk bw.shards && vecOk batchMessageWireOk bw.messages

structure SysWire (sys : System Goldilocks Digest) : Prop where
  queries : (TwoAdicOps.twoAdicity (F := Goldilocks) + 1) * sys.fri.numQueries < wireCap
  finalPoly : sys.fri.finalPolyLen < wireCap
  arity : sys.fri.maxLogArity < 64
  circuits : sys.circuits.size < wireCap
  widths : ∀ ci, circuitWireOk (sys.circuits.getD ci default) = true

theorem circuitWireOk_default : circuitWireOk (default : Circuit Goldilocks) = true := by
  have hq : (default : Circuit Goldilocks).quotientDegree = 1 := by
    show Nat.nextPowerOfTwo (max (default : Circuit Goldilocks).maxConstraintDegree 2 - 1) = 1
    rw [show (default : Circuit Goldilocks).maxConstraintDegree = 0 from rfl]
    exact Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  simp only [circuitWireOk, hq]
  decide

theorem sysWireOk_spec {sys : System Goldilocks Digest} (h : sysWireOk sys = true) :
    SysWire sys := by
  simp only [sysWireOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq, hf⟩, ha⟩, hc⟩, hw⟩ := h
  refine ⟨hq, hf, ha, hc, fun ci => ?_⟩
  rw [Array.getD_eq_getD_getElem?]
  rcases hci : sys.circuits[ci]? with _ | c
  · exact circuitWireOk_default
  · exact Array.all_eq_true_iff_forall_mem.mp hw c (Array.mem_of_getElem? hci)

theorem length_activeIndices_le (a : Array Bool) : (activeIndices a).length ≤ a.size := by
  unfold activeIndices
  exact (List.length_filter_le _ _).trans (by simp)

theorem vecOk_openRow (width : ℕ) (cols : ℕ → Polynomial Fp3Model) (x : Fp3Model)
    (h : width < wireCap) : vecOk anyOk (openRow starkModel width cols x) = true :=
  vecOk_of (by rw [openRow, Array.size_ofFn]; exact h) fun _ _ => rfl

theorem shardAt_mem {bw : BatchWitness Goldilocks} {h : ℕ} (hh : h < bw.shards.size) :
    bw.shardAt h ∈ bw.shards := by
  rw [BatchWitness.shardAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hh,
    Option.getD_some]
  exact Array.getElem_mem hh

/-! ## The shard proof but its opening proof -/

section Skeleton

variable {sys : System Goldilocks Digest} (T : FixedTrace Goldilocks)

theorem shardProofWireOk_shardSkeleton (hsys : SysWire sys)
    (commitIn : List (Merkle.Matrix Goldilocks) → Digest)
    (w : ShardWitness Goldilocks) (P : ShardPolys Fp3Model) (βK γK acc αK zK : Fp3Model)
    (stage2 quot : Digest)
    (op : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hw : shardWitnessWireOk w = true) (hop : friProofWireOk op = true) :
    shardProofWireOk
      (shardSkeleton starkModel sys T commitIn w P βK γK acc αK zK stage2 quot op) = true := by
  simp only [shardWitnessWireOk, Bool.and_eq_true] at hw
  obtain ⟨⟨ha, hl⟩, -⟩ := hw
  have hasz : w.active.size < wireCap := by
    simp only [vecOk, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  have hact : (activeIndices w.active).length < wireCap :=
    lt_of_le_of_lt (length_activeIndices_le _) hasz
  have hwid := hsys.widths
  simp only [circuitWireOk, Bool.and_eq_true, decide_eq_true_eq] at hwid
  simp only [shardProofWireOk, shardProofWireOkWith, shardSkeleton, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨ha, ?_⟩, hl⟩, hop⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine vecOk_of ?_ fun _ _ => rfl
    simpa using hact
  · refine vecOk_of (by simpa using hact) fun x hx => ?_
    simp only [List.mem_toArray, List.mem_map] at hx
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hx
    refine vecOk_of (by simp [wireCap]) fun r hr => ?_
    simp only [List.mem_toArray, List.mem_singleton] at hr
    subst hr
    exact vecOk_openRow _ _ _ (hwid ci).2
  · refine vecOk_of ?_ fun x hx => ?_
    · simp only [fixedOpened, List.size_toArray, List.length_map]
      exact lt_of_le_of_lt ((List.length_filter_le _ _).trans (by simp)) hsys.circuits
    · simp only [fixedOpened, List.mem_toArray, List.mem_map] at hx
      obtain ⟨ci, -, rfl⟩ := hx
      have hpw : (sys.circuits.getD ci default).preprocessedWidth < wireCap := by
        have := (hwid ci).1.1
        omega
      split
      · refine vecOk_of (by simp [wireCap]) fun r hr => ?_
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | rfl <;> exact vecOk_openRow _ _ _ hpw
      · refine vecOk_of (by simp [wireCap]) fun r hr => ?_
        simp only [List.mem_toArray, List.mem_singleton] at hr
        subst hr
        exact vecOk_openRow _ _ _ hpw
  · refine vecOk_of (by simpa using hact) fun x hx => ?_
    simp only [List.mem_toArray, List.mem_map] at hx
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hx
    have hmw : (sys.circuits.getD ci default).mainWidth < wireCap := by
      have := (hwid ci).1.1
      omega
    refine vecOk_of (by simp [wireCap]) fun r hr => ?_
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl <;> exact vecOk_openRow _ _ _ hmw
  · refine vecOk_of (by simpa using hact) fun x hx => ?_
    simp only [List.mem_toArray, List.mem_map] at hx
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hx
    refine vecOk_of (by simp [wireCap]) fun r hr => ?_
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl <;> exact vecOk_openRow _ _ _ (hwid ci).1.2

end Skeleton

/-! ## The claims and the committed rows of a shard -/

section Claims

variable {sys : System Goldilocks Digest} {IP CP : Type}

theorem openingClaimsPinned_wire (hsys : SysWire sys)
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP) (zeta z0 : GoldilocksExt3)
    (pins : Array (Array GoldilocksExt3)) (ha : proof.active.size < wireCap) :
    (openingClaimsPinned sys proof zeta z0 pins).size < wireCap ∧
      ∀ c ∈ openingClaimsPinned sys proof zeta z0 pins, c.matrices.size < wireCap := by
  have hact : (activeIndices proof.active).length < wireCap :=
    lt_of_le_of_lt (length_activeIndices_le _) ha
  have hfix : ∀ (f : ℕ → Option (MatrixOpening GoldilocksExt3)),
      ((List.range sys.circuits.size).filterMap f).length < wireCap := fun f =>
    lt_of_le_of_lt ((List.length_filterMap_le _ _).trans (by simp)) hsys.circuits
  constructor
  · unfold openingClaimsPinned
    split <;> simp [wireCap]
  · intro c hc
    unfold openingClaimsPinned at hc
    split at hc
    · simp only [Array.mem_append, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with ((rfl | rfl | rfl) | rfl)
      · simpa using hact
      · simpa using hact
      · simpa using hact
      · simpa using hfix _
    · simp only [Array.mem_append, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simpa using hact
      · simpa using hact
      · simpa using hact

theorem openingClaims_wire (hsys : SysWire sys)
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP) (zeta : GoldilocksExt3)
    (ha : proof.active.size < wireCap) :
    (openingClaims sys proof zeta).size < wireCap ∧
      ∀ c ∈ openingClaims sys proof zeta, c.matrices.size < wireCap := by
  have hact : (activeIndices proof.active).length < wireCap :=
    lt_of_le_of_lt (length_activeIndices_le _) ha
  have hfix : ∀ (f : ℕ → Option (MatrixOpening GoldilocksExt3)),
      ((List.range sys.circuits.size).filterMap f).length < wireCap := fun f =>
    lt_of_le_of_lt ((List.length_filterMap_le _ _).trans (by simp)) hsys.circuits
  constructor
  · unfold openingClaims
    split <;> simp [wireCap]
  · intro c hc
    unfold openingClaims at hc
    split at hc
    · simp only [Array.mem_append, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with ((rfl | rfl | rfl) | rfl)
      · simpa using hact
      · simpa using hact
      · simpa using hact
      · simpa using hfix _
    · simp only [Array.mem_append, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simpa using hact
      · simpa using hact
      · simpa using hact

theorem getD_row_lt {T : Type} {l : List (Merkle.Matrix T)} {d : Merkle.Matrix T}
    (hd : ∀ r, (d.row r).size < wireCap) (h : ∀ M ∈ l, ∀ r, (M.row r).size < wireCap)
    (mi r : ℕ) : ((l.getD mi d).row r).size < wireCap := by
  rw [List.getD_eq_getElem?_getD]
  rcases hm : l[mi]? with _ | M
  · exact hd r
  · exact h M (List.mem_of_getElem? hm) r

theorem row_ldeMatrix_lt (lb k width : ℕ) (cols : ℕ → Polynomial Fp3Model) (h : width < wireCap)
    (r : ℕ) : ((ldeMatrix starkModel lb k width cols).row r).size < wireCap := by
  simpa [ldeMatrix] using h

/-- Every row of the committed data of a shard has fewer than `2 ^ 64` entries. -/
theorem row_shardCommitted_lt (hsys : SysWire sys) (T : FixedTrace Goldilocks)
    (w : ShardWitness Goldilocks) (P : ShardPolys Fp3Model) (β γ acc α : Fp3Model) :
    ∀ b mi r, ((shardCommitted starkModel sys T w P β γ acc α).row b mi r).size < wireCap := by
  have hwid := hsys.widths
  simp only [circuitWireOk, Bool.and_eq_true, decide_eq_true_eq] at hwid
  have hd : ∀ r, ((⟨0, 0, fun _ => #[]⟩ : Merkle.Matrix Goldilocks).row r).size < wireCap :=
    fun _ => by simp
  intro b mi r
  rcases b with _ | _ | _ | b
  · refine getD_row_lt hd (fun M hM r => ?_) mi r
    simp only [stage1Mats, List.mem_map] at hM
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hM
    exact row_ldeMatrix_lt _ _ _ _ (lt_of_le_of_lt (Nat.le_add_right _ _) (hwid ci).1.1) r
  · refine getD_row_lt hd (fun M hM r => ?_) mi r
    simp only [stage2Mats, List.mem_map] at hM
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hM
    exact row_ldeMatrix_lt _ _ _ _ (hwid ci).1.2 r
  · refine getD_row_lt hd (fun M hM r => ?_) mi r
    simp only [quotientMats, List.mem_map] at hM
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hM
    exact row_ldeMatrix_lt _ _ _ _ (hwid ci).2 r
  · refine getD_row_lt hd (fun M hM r => ?_) mi r
    simp only [fixedMatsF, List.mem_map] at hM
    obtain ⟨M0, hM0, rfl⟩ := hM
    obtain ⟨ci, rfl⟩ := mem_fixedMats hM0
    simp only [matrixMap, fixedMatrix, Array.size_map, Array.size_ofFn]
    have := (hwid ci).1.1
    omega

end Claims

/-! ## The honest shard proofs -/

section Shards

variable {σ : Type} {sys : System Goldilocks Digest} (T : FixedTrace Goldilocks)

/-- **The honest shard proof under pinning fits the wire format**, for any commitment, challenger,
state, challenges and witness search. -/
theorem shardProofWireOk_honestShardProof (hsys : SysWire sys) (multiArity : Bool)
    (H1 : MerkleHasher Goldilocks Digest) (H2 : MerkleHasher GoldilocksExt3 Digest)
    (commitIn : List (Merkle.Matrix Goldilocks) → Digest)
    (chal : Challenger σ Goldilocks GoldilocksExt3 Digest) (grind : σ → ℕ → Goldilocks)
    (w : ShardWitness Goldilocks) (P : ShardPolys Fp3Model) (s : σ) (β γ z0 : GoldilocksExt3)
    (pins : Array (Array GoldilocksExt3)) (hw : shardWitnessWireOk w = true) :
    shardProofWireOk (honestShardProof starkModel sys T commitIn chal
      (tensorPcsProve starkModel multiArity (HonestMmcs.pruned H1) (HonestMmcs.pruned H2) chal
        grind) w P s β γ z0 pins) = true := by
  have ha : w.active.size < wireCap := by
    simp only [shardWitnessWireOk, vecOk, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.1.1
  unfold honestShardProof
  exact shardProofWireOk_shardSkeleton T hsys commitIn w P _ _ _ _ _ _ _ _ hw
    (friProofWireOk_tensorPcsProve _ _ _ _ _ _ _ _ _ hsys.queries hsys.finalPoly hsys.arity
      (openingClaimsPinned_wire hsys _ _ _ _ ha).1 (openingClaimsPinned_wire hsys _ _ _ _ ha).2
      (row_shardCommitted_lt hsys T w P _ _ _ _))

/-- **The honest shard proof without pinning fits the wire format.** -/
theorem shardProofWireOk_honestShardProofUnpinned (hsys : SysWire sys) (multiArity : Bool)
    (H1 : MerkleHasher Goldilocks Digest) (H2 : MerkleHasher GoldilocksExt3 Digest)
    (commitIn : List (Merkle.Matrix Goldilocks) → Digest)
    (chal : Challenger σ Goldilocks GoldilocksExt3 Digest) (grind : σ → ℕ → Goldilocks)
    (w : ShardWitness Goldilocks) (P : ShardPolys Fp3Model) (s : σ) (β γ : GoldilocksExt3)
    (hw : shardWitnessWireOk w = true) :
    shardProofWireOk (honestShardProofUnpinned starkModel sys T commitIn chal
      (tensorPcsProve starkModel multiArity (HonestMmcs.pruned H1) (HonestMmcs.pruned H2) chal
        grind) w P s β γ) = true := by
  have ha : w.active.size < wireCap := by
    simp only [shardWitnessWireOk, vecOk, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.1.1
  unfold honestShardProofUnpinned
  exact shardProofWireOk_shardSkeleton T hsys commitIn w P _ _ _ _ _ _ _ _ hw
    (friProofWireOk_tensorPcsProve _ _ _ _ _ _ _ _ _ hsys.queries hsys.finalPoly hsys.arity
      (openingClaims_wire hsys _ _ ha).1 (openingClaims_wire hsys _ _ ha).2
      (row_shardCommitted_lt hsys T w P _ _ _ _))

end Shards

/-! ## The batches -/

section Batches

variable {sys : System Goldilocks Digest}

theorem honestWireOk_spec {bw : BatchWitness Goldilocks} (h : honestWireOk sys bw = true) :
    SysWire sys ∧ bw.shards.size < wireCap ∧
      (∀ h < bw.shards.size, shardWitnessWireOk (bw.shardAt h) = true) ∧
      vecOk batchMessageWireOk bw.messages = true := by
  simp only [honestWireOk, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hw⟩, hm⟩ := h
  have hw' := hw
  simp only [vecOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at hw'
  exact ⟨sysWireOk_spec hs, hw'.1, fun h hh => hw'.2 _ (shardAt_mem hh), hm⟩

theorem preambleWireOk_honestPreamble {bw : BatchWitness Goldilocks}
    (commitIn : List (Merkle.Matrix Goldilocks) → Digest) (P : ℕ → ShardPolys Fp3Model)
    (h : honestWireOk sys bw = true) :
    (vecOk shardHeaderWireOk (honestPreamble starkModel sys commitIn bw P).headers &&
      vecOk batchMessageWireOk (honestPreamble starkModel sys commitIn bw P).messages) = true := by
  obtain ⟨-, hS, hw, hm⟩ := honestWireOk_spec h
  rw [Bool.and_eq_true]
  refine ⟨vecOk_of (by simpa [honestPreamble] using hS) fun x hx => ?_, hm⟩
  simp only [honestPreamble] at hx
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hx
  exact hw i.val i.isLt

/-- **The honest batch proof under pinning fits the wire format under every oracle `G`**, given
the runnable check `honestWireOk`. -/
theorem wireOk_honestBytesBatch (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) (h : honestWireOk sys bw = true) :
    (honestBytesBatch P G key sys T bw grind).wireOk = true := by
  obtain ⟨hsys, hS, hw, -⟩ := honestWireOk_spec h
  have hpre := preambleWireOk_honestPreamble (Merkle.root (baseHasherOf .v6Batch G))
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) h
  rw [Bool.and_eq_true] at hpre
  have hwid := hsys.widths
  simp only [circuitWireOk, Bool.and_eq_true, decide_eq_true_eq] at hwid
  simp only [honestBytesBatch, honestPinnedBatch, PinnedBatch.wireOk, Batch.wireOk,
    Bool.and_eq_true]
  refine ⟨⟨⟨hpre.1, hpre.2⟩, vecOk_of (size_ofFn_lt _ hS) fun x hx => ?_⟩,
    vecOk_of ?_ fun x hx => ?_⟩
  · obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hx
    exact shardProofWireOk_honestShardProof T hsys _ _ _ _ _ _ _ _ _ _ _ _ _ (hw i.val i.isLt)
  · simpa [honestPinned] using hS
  · simp only [honestPinned] at hx
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hx
    have ha : (bw.shardAt i.val).active.size < wireCap := by
      have := hw i.val i.isLt
      simp only [shardWitnessWireOk, vecOk, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.1
    refine vecOk_of ?_ fun r hr => ?_
    · simp only [honestPins, List.size_toArray, List.length_map, List.length_zipIdx]
      exact lt_of_le_of_lt (length_activeIndices_le _) ha
    · simp only [honestPins, List.mem_toArray, List.mem_map] at hr
      obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hr
      refine vecOk_of ?_ fun _ _ => rfl
      simp only [Array.size_append, openRow, Array.size_ofFn, pinnedFixedWidth]
      have := (hwid ci).1.1
      split <;> omega

/-- **The honest batch proof without pinning fits the wire format under every oracle `G`**, given
the runnable check `honestWireOk`. -/
theorem wireOk_honestBytesBatchU (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) (h : honestWireOk sys bw = true) :
    (honestBytesBatchU P G key sys T bw grind).wireOk = true := by
  obtain ⟨hsys, hS, hw, -⟩ := honestWireOk_spec h
  have hpre := preambleWireOk_honestPreamble (Merkle.root (baseHasherOf .v6Batch G))
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) h
  rw [Bool.and_eq_true] at hpre
  simp only [honestBytesBatchU, honestBatch, Batch.wireOk, Bool.and_eq_true]
  refine ⟨⟨hpre.1, hpre.2⟩, vecOk_of (size_ofFn_lt _ hS) fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hx
  exact shardProofWireOk_honestShardProofUnpinned T hsys _ _ _ _ _ _ _ _ _ _ _ (hw i.val i.isLt)

end Batches

end Cryptix.CertiFRI.P3.HonestWire
