import CertiFriProofs.P3.GoldilocksExt3FixedZk
import CertiFriProofs.P3.PinnedWalkFamily
import CertiFriProofs.P3.ByteLinkPinnedFixed
import CertiFriProofs.P3.WireZkRoundTrip
import CertiFriP3.KeygenZk

/-!
# Random-oracle soundness of the one-shard hiding byte-level verifier for generated keys

In the random-oracle model a hiding key fixed in advance commits to its fixed traces by a digest
that no oracle answer opens, except with negligible probability, so a theorem for a fixed key
(`P3/VerifyBytesZkNoFixed.lean`) says nothing about the fixed columns of a key with fixed traces.
Here the hiding key is generated inside the experiment from explicit fixed traces `T`: its
commitment is the root of the salted tree of the low-degree extensions of `T` at twice their
height, with the public salts of `v6-zk` (`KeygenZk.preprocessedSalt`), computed by byte-level
queries (`keygenRootZk`), and the adversary is given the bytes of the hiding key
`KeygenZk.zkKeyWith k₀ d` built from a template `k₀`.

## The experiment

`byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt`: key generation, then the
adversary on the bytes of the generated key, then the computation `verifyM` of the byte-level
check `fixedBatchCheckZkOf` (the root check and the hiding batch check) on the attempt
`(d, zkBatchOf proof)`. Key generation and the adversary form one byte-level adversary with
`fixedRootQueriesZk + Q` queries; the check makes at most `fixedRootQueriesZk + byteBatchQueries`.

## Main results

* `zkGrammarFam`, `zkGrammarFam_agrees`, `zkGrammarFam_walk`: one grammar for the hiding
  transcripts of all the systems `sys.withFixedCommit d`, which agrees with the grammar of every
  member, and the walk of the hiding verifier of every member from its coupling facts.
* `root_mergedOracleZ_fixedTreeZkB`: the byte-level salted tree of the fixed traces has, under the
  merged oracle of a reached state, the root of the ideal salted tree under the ideal oracle: every
  leaf of the tree is a salted leaf (`groupAt_fixedTreeZkS`), which the merged oracle answers as
  the ideal oracle answers its field-level row.
* `fixedBatchTranscriptSimulationZkSq`: the transcript simulator, sound for the ideal verifier of
  generated keys `tensorFixedAcceptsZk`, with at most `S + 11` coordinate queries, at most `5` of
  them squeeze coordinates, per byte-level query.
* `verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`: **the probability that
  `Profile.verifyBytesZkOf` accepts the bytes of the generated key with the adversary's claims,
  messages and proof while the decoded preamble does not satisfy
  `OneShardStatementHoldsFieldFixedZk` for `T` is at most**
  `(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss c (N_T + N) (N_T + Q)`,
  `M₀ = (N_T + Q) + (N_T + N)`, `N_T = fixedRootQueriesZk`, `N = byteBatchQueries 55 1`, `c = 12`.
* `verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_sq`: the same with
  `OneShardStatementHoldsFieldPlainFixedZk`, for plain zeros (`Admissible.constraintsPlainOk`).

## Residual

`FixedRootZkAgrees sys T`: the executable root `KeygenZk.fixedRootZkWith G sys T` is the root of the
salted tree `fixedTreeZkB sys T` under the byte-level hasher of `G`. The theorems above generate the
key with the oracle computation `keygenRootZk` and do not use it.
-/

namespace CertiFri.P3.VerifyBytesZkKeyed

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript CertiFri.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk VerifyBytesZkSound ByteLinkPinnedFixed

/-! ## Hiding keys built from a template -/

/-- The checks of a hiding key do not read the value of its single commitment root. -/
theorem zkKeyWith_check (k₀ : ZkKey) (d d' : Digest) :
    (KeygenZk.zkKeyWith k₀ d).check = (KeygenZk.zkKeyWith k₀ d').check := rfl

theorem zkKeyWith_wireOk {k₀ : ZkKey} (hw : k₀.key.wireOk = true)
    (hrw : k₀.randomizerWidth < 65536) (hml : k₀.minLogDegree < 65536) (d : Digest) :
    (KeygenZk.zkKeyWith k₀ d).WireOk := by
  have hk := Key.wireOk_spec hw
  exact ⟨⟨hk.params, hk.circuits_size, hk.circuits,
    fun cap h => by rw [← Option.some.inj h]; simp, hk.indices_size, hk.indices⟩, hrw, hml⟩

/-- **Every hiding key built from a template that fits the wire format and passes the checks of a
hiding key with one commitment root reads back.** -/
theorem decodeZkKey_zkKeyWith {k₀ : ZkKey} (hw : k₀.key.wireOk = true)
    (hrw : k₀.randomizerWidth < 65536) (hml : k₀.minLogDegree < 65536)
    (hc : (KeygenZk.zkKeyWith k₀ default).check = true) (d : Digest) :
    decodeZkKey (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) = some (KeygenZk.zkKeyWith k₀ d) :=
  decodeZkKey_encodeZkKey _ (zkKeyWith_wireOk hw hrw hml d)
    (by rw [zkKeyWith_check k₀ d default]; exact hc)

/-- The hiding system of the template with the commitment `d` is `sys.withFixedCommit d`. -/
theorem zkKeyWith_toSystem {k₀ : ZkKey} {sys : System Goldilocks Digest}
    (hs : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys) (d : Digest) :
    (KeygenZk.zkKeyWith k₀ d).toSystem = some (sys.withFixedCommit d) := by
  unfold ZkKey.toSystem Key.buildSystem at hs ⊢
  by_cases h₁ : k₀.key.params.stage1Pinning = true <;>
    by_cases h₂ : (k₀.key.params.capHeight != 0) = true
  all_goals simp only [KeygenZk.zkKeyWith, h₁, h₂, ↓reduceIte, Bool.false_eq_true,
    reduceCtorEq, Option.map_none] at hs ⊢
  cases hs
  rfl

/-! ## The salted tree of the fixed traces at the byte level -/

/-- The byte-level queries of a salted tree over Goldilocks rows: a row with its salt is a leaf
input of its bytes (`saltedEntriesBytes`), two digests a node input. -/
def byteIfaceZ (sep : DomainSep) :
    HashIface DomainSep.KeyedInput ByteAns (Goldilocks ⊕ DomainSep.Salt16) Digest where
  rowsQ xs := sep.leafInput (saltedEntriesBytes xs)
  nodeQ a b := sep.nodeInput a b
  ofRows _ y := y
  ofNode _ _ y := y

/-- The hasher of a total byte-level oracle for these queries is `zkBaseHasherOf`. -/
theorem funHasher_byteIfaceZ (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    funHasher (byteIfaceZ sep) G = zkBaseHasherOf sep G :=
  rfl

/-- **The salted tree of the fixed traces of a hiding key, at the byte level**: the base-field
low-degree extensions at twice the height of the traces, then the salt matrices with the public
salts of `v6-zk`. -/
noncomputable def fixedTreeZkB (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    List (Merkle.Matrix (Goldilocks ⊕ DomainSep.Salt16)) :=
  fixedTreeZkS starkModel sys T KeygenZk.preprocessedSalt

/-- The public salts of the fixed-trace commitments, in the ideal oracle field. -/
def fixedSaltsZk (h j : ℕ) : Fp3Model :=
  saltEmbed (KeygenZk.preprocessedSalt h j)

/-- **The residual of the executable key generation**: the executable root of the salted tree of
the fixed traces (`CertiFriP3/KeygenZk.lean`, evaluated by the Lagrange formula on the doubled
coset, salts computed by keyed BLAKE3) is the root of `fixedTreeZkB` under the byte-level hasher of
every oracle `G`. It needs the identification of the executable entries with the values of the
interpolants on the doubled coset (`FixedKeygenEq.toModel_fixedEntry` at blowup `lb + 1`, with the
height `fixedLog T ci + (lb + 1) = fixedLog T ci + 1 + lb`), of the executable salt matrices with
`saltMatsS`, and of the executable tree with `Merkle.root`; it is not used by the theorems below,
which generate the key by oracle queries. -/
def FixedRootZkAgrees (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest,
    KeygenZk.fixedRootZkWith G sys T =
      Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T)

/-- The salted tree of a system with a fixed trace is not empty. -/
theorem fixedTreeZkB_ne_nil {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true) :
    fixedTreeZkB sys T ≠ [] := by
  obtain ⟨ci, hci, hs⟩ := List.any_eq_true.mp hfix1
  have hs' : (sys.preprocessedIndices.getD ci none).isSome = true := hs
  have hmem : fixedMatrixZk starkModel sys.fri.logBlowup T ci
      (sys.circuits.getD ci default).preprocessedWidth ∈ fixedMatsZk starkModel sys T := by
    refine List.mem_filterMap.mpr ⟨ci, hci, ?_⟩
    have hnone : (sys.preprocessedIndices.getD ci none).isNone = false := by
      revert hs'
      cases sys.preprocessedIndices.getD ci none <;> simp
    rw [hnone]
    rfl
  unfold fixedTreeZkB fixedTreeZkS fixedMatsZkF
  exact List.ne_nil_of_mem (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hmem)))

section Merged

variable {fslots slots : ℕ}

/-- **A salted leaf of the merged oracle is the ideal answer to its field-level row.** -/
theorem hashRows_salted_mergedOracleZ [NeZero fslots] [NeZero slots] {sep : DomainSep}
    {G : Grammar} {s₀ : Digest}
    {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hr : ReachZ DigestWords.digestWords sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (s₁ : Digest) (xs : List Goldilocks)
    (s : DomainSep.Salt16) :
    (zkBaseHasherOf sep (mergedOracleZ sep l f)).hashRows (xs.map Sum.inl ++ [Sum.inr s]).toArray =
      (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₁ f))).hashRows (xs.map Sum.inl ++ [Sum.inr s]).toArray := by
  show mergedOracleZ sep l f (sep.leafInput (saltedEntriesBytes _)) = _
  rw [saltedEntriesBytes_salted,
    mergedOracleZ_merkle DigestWords.digestWords hr hco hf (merkleQZ_salted sep _ s),
    saltedRow_eq_map]
  rfl

/-- **The byte-level salted tree of the fixed traces has, under the merged oracle, the root of the
ideal salted tree under the ideal oracle.** Every leaf of the tree is a row of real entries
followed by one salt, which the merged oracle answers as the ideal oracle answers its field-level
row, and every node as the ideal oracle answers its compression. -/
theorem root_mergedOracleZ_fixedTreeZkB [NeZero fslots] [NeZero slots] {sep : DomainSep}
    {G : Grammar} {s₀ : Digest}
    {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hr : ReachZ DigestWords.digestWords sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (s₁ : Digest)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hne : fixedTreeZkB sys T ≠ []) :
    Merkle.root (zkBaseHasherOf sep (mergedOracleZ sep l f)) (fixedTreeZkB sys T) =
      Merkle.root (funHasher spongeIface f) (fixedTreeZk starkModel sys T fixedSaltsZk) := by
  calc Merkle.root (zkBaseHasherOf sep (mergedOracleZ sep l f)) (fixedTreeZkB sys T)
      = Merkle.root (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
          (hasherOf (spongeToFS s₁ f))) (fixedTreeZkB sys T) :=
        root_congr_of_groupAt hne
          (fun a b =>
            mergedOracleZ_merkle DigestWords.digestWords hr hco hf (merkleQZ_node sep a b))
          (fun h j hany => by
            rw [fixedTreeZkB, groupAt_fixedTreeZkS j hany]
            exact hashRows_salted_mergedOracleZ hr hco hf s₁ _ _)
    _ = Merkle.root (funHasher spongeIface f) ((fixedTreeZkB sys T).map
          (matrixMap (Sum.elim GoldilocksExt3.starkModel.toFieldModel.base.toModel saltEmbed))) :=
        root_mapHasher (Sum.elim GoldilocksExt3.starkModel.toFieldModel.base.toModel saltEmbed)
          (funHasher spongeIface f)
          (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
            (hasherOf (spongeToFS s₁ f))) (fun _ => rfl) (fun _ _ => rfl) (fixedTreeZkB sys T)
    _ = Merkle.root (funHasher spongeIface f) (fixedTreeZk starkModel sys T fixedSaltsZk) := by
        rw [fixedTreeZkB, map_fixedTreeZkS]
        rfl

end Merged

/-! ## The byte-level check of a generated key -/

section Check

variable (P : Profile) (k₀ : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- **The byte-level check of an attempt `(d, b)` for a hiding key generated from `T`**: `d` is the
root of the salted tree of the fixed traces under the byte-level hasher of `G`, and the hiding
batch check of the profile accepts `b` for the key `KeygenZk.zkKeyWith k₀ d` and its system
`sys.withFixedCommit d`. -/
noncomputable def fixedBatchCheckZkOf (G : DomainSep.KeyedInput → Digest) (a : Digest × ZkBatch) :
    Bool :=
  (Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) == a.1) &&
    P.batchCheckZkOf G (KeygenZk.zkKeyWith k₀ a.1) (sys.withFixedCommit a.1) a.2

/-- What an accepting run of the check from the log `l`, with no new query, gives: the root of the
salted tree under every oracle agreeing with `l` is `d`, and the hiding batch check accepts with the
log-strict challenger. -/
def FixedAcceptsBatchZk (l : Log ByteAns) (a : Digest × ZkBatch) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) = a.1) ∧
    StrictAcceptsBatchZk P (KeygenZk.zkKeyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- The computation of the root of the salted tree makes at most `fixedRootQueriesZk` queries. -/
theorem queryBound_fixedRootZkB {X : Type} {Y : X → Type} {D' : Type}
    (I : HashIface X Y (Goldilocks ⊕ DomainSep.Salt16) D') :
    (merkleRootComp I (fixedTreeZkB sys T)).QueryBound (fixedRootQueriesZk starkModel sys T) :=
  queryBound_merkleRootComp_fixedZk starkModel sys T I (fixedTreeZkB sys T)
    (maxLogHeight_fixedTreeZkS starkModel sys T _)

/-- **A computation of the byte-level check of a generated hiding key**, with at most
`fixedRootQueriesZk + byteBatchQueries q S` queries, whose accepting runs from a log without new
queries satisfy `FixedAcceptsBatchZk`. -/
theorem exists_fixedFaithfulBatchZk (hma : P.multiArity = true) :
    ∃ verifyM : Digest × ZkBatch → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T)
        (fixedRootQueriesZk starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsBatchZk P k₀ sys T l a := by
  choose vM hv hf using fun d =>
    exists_faithfulBatchZk hma (KeygenZk.zkKeyWith k₀ d) (sys.withFixedCommit d)
  refine ⟨fun a => (merkleRootComp (byteIfaceZ .v6ZkBatch) (fixedTreeZkB sys T)).bind
    fun r => if r = a.1 then vM a.1 a.2 else .pure false, ⟨fun a G => ?_, fun a => ?_⟩,
    fun a l h => ?_⟩
  · rw [run_bind, run_merkleRootComp, funHasher_byteIfaceZ]
    unfold fixedBatchCheckZkOf
    by_cases hr : Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), (hv a.1).run_eq, hr, beq_self_eq_true,
        Bool.true_and]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), run_pure, beq_eq_false_iff_ne.mpr hr,
        Bool.false_and]
  · refine (queryBound_fixedRootZkB sys T (byteIfaceZ .v6ZkBatch)).bind fun r => ?_
    split
    · exact (hv a.1).queryBound a.2
    · trivial
  · obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain rfl : l = l₁ := eq_of_prefix_of_prefix h₁.prefix h₂.prefix
    by_cases hr : r = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h₂
      refine ⟨fun G hG => ?_, hf a.1 a.2 l h₂⟩
      rw [← hr]
      exact outcome_merkleRootComp_fun h₁ hG
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h₂
      exact absurd (outcome_pure.mp h₂).1 (by decide)

end Check

/-! ## The grammar of the hiding transcripts of a family of fixed-trace commitments -/

section Family

variable (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest)

open Classical in
/-- **The grammar of the hiding batch verifier for the family `sys.withFixedCommit d`**: round `0`
is the first message of a batch of any member; the later rounds are read by the hiding grammar of
the member whose commitment the first round carries. -/
noncomputable def zkGrammarFam : Grammar where
  initBytes := (v6ZkBatchInit key).input
  parse hist bytes :=
    if hist = [] then
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
      else none
    else (zkGrammar P key (sysOf sys hist)).parse hist bytes
  sched L := (zkGrammar P key (sysOf sys L)).sched L
  maxDigests := P.bounds.shards + 1

variable {P key sys}

theorem zkGrammarFam_parse_cons (hist : List RawMsg) (hne : hist ≠ []) (b : ByteArray) :
    (zkGrammarFam P key sys).parse hist b = (zkGrammar P key (sysOf sys hist)).parse hist b := by
  show (if hist = [] then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem zkGrammarFam_sched (L : List RawMsg) :
    (zkGrammarFam P key sys).sched L = (zkGrammar P key (sysOf sys L)).sched L :=
  rfl

open Classical in
theorem zkGrammarFam_parse_nil_eq (b : ByteArray) :
    (zkGrammarFam P key sys).parse [] b =
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then some (Classical.choose h)
      else none := by
  show (if ([] : List RawMsg) = [] then (if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then
    some (Classical.choose h) else none) else
      (zkGrammar P key (sysOf sys [])).parse [] b) = _
  simp only [↓reduceIte]

theorem zkGrammarFam_parse_nil_spec {b : ByteArray} {m : RawMsg}
    (h : (zkGrammarFam P key sys).parse [] b = some m) :
    Valid0 P sys m ∧ obs3ListBytes m = b := by
  rw [zkGrammarFam_parse_nil_eq] at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem validZ_nil_iff {sys' : System Goldilocks Digest} {m : RawMsg} :
    ValidZ P key sys' [] m ↔
      ∃ pre, PreOk sys' P.bounds.toBounds pre ∧ m = batchFirstMessage sys' pre := by
  unfold ValidZ
  simp only [List.length_nil, ↓reduceIte]

theorem zkGrammarFam_parse_nil {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m : RawMsg} (h : Valid0 P sys m) :
    (zkGrammarFam P key sys).parse [] (obs3ListBytes m) = some m := by
  rw [zkGrammarFam_parse_nil_eq]
  split
  · next hex =>
    exact congrArg some (valid0_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

/-- **The family grammar agrees with the hiding grammar of every member**, for the key of the
template with the commitment of the member. -/
theorem zkGrammarFam_agrees {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) (d : Digest) :
    Agrees (zkGrammarFam P key sys)
      (zkGrammar P (KeygenZk.zkKeyWith key d) (sys.withFixedCommit d)) := by
  refine ⟨rfl, fun hs hp => ?_⟩
  cases hs with
  | nil =>
    refine ⟨fun j hj => absurd hj (by simp), fun k hk hk' => ?_⟩
    simp only [List.length_nil] at hk'
    omega
  | cons m0 rest =>
    obtain ⟨h0, -, -⟩ := hp 0 (by simp)
    simp only [List.take_zero, List.getElem_cons_zero] at h0
    obtain ⟨hv, -⟩ := zkGrammar_parse_spec (KeygenZk.zkKeyWith key d) h0
    obtain ⟨pre, hpre, hm0⟩ := validZ_nil_iff.mp hv
    have hv0 : Valid0 P sys m0 := ⟨d, valid_nil_iff.mpr ⟨pre, hpre, hm0⟩⟩
    have hsys : ∀ k, 0 < k → sysOf sys ((m0 :: rest).take k) = sys.withFixedCommit d := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      unfold sysOf
      rw [commitOf_of_head (pre := pre) (by rw [List.take_succ_cons]; exact hm0)]
    have hsch : ∀ k, 0 < k → (zkGrammarFam P key sys).sched ((m0 :: rest).take k) =
        (zkGrammar P (KeygenZk.zkKeyWith key d) (sys.withFixedCommit d)).sched
          ((m0 :: rest).take k) := by
      intro k hk
      rw [zkGrammarFam_sched, hsys k hk]
      rfl
    refine ⟨fun j hj => ?_, fun k hk _ => hsch k hk⟩
    obtain ⟨h₁, h₂, h₃⟩ := hp j hj
    refine ⟨?_, h₂, by rw [hsch (j + 1) (Nat.succ_pos j)]; exact h₃⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [List.take_zero, List.getElem_cons_zero]
      exact zkGrammarFam_parse_nil hN hNp hv0
    · have hne : (m0 :: rest).take j ≠ [] := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons]
        exact List.cons_ne_nil _ _
      rw [zkGrammarFam_parse_cons _ hne, hsys j hj0]
      have e : (zkGrammar P key (sys.withFixedCommit d)).parse =
          (zkGrammar P (KeygenZk.zkKeyWith key d) (sys.withFixedCommit d)).parse := rfl
      rw [e]
      exact h₁

/-- **The walk of the hiding verifier for the family grammar and every member of the family**: the
hiding batch verifier of the member `sys.withFixedCommit d`, for the key of the template with the
commitment `d`, that accepts with the log-strict challenger of a log whose rounds carry the
challenges of `f` for the family grammar accepts with the ideal challenger. -/
theorem zkGrammarFam_walk (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6ZkBatch l (zkGrammarFam P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.batchCoveredOk P.bounds b = true)
    (hstrict : verifyBatchTensorMultiArityZk (KeygenZk.zkKeyWith key d).hidingParams iM fM
      (strictLog .v6ZkBatch l) (some (v6ZkBatchInit (KeygenZk.zkKeyWith key d)))
      (sys.withFixedCommit d) b = true) :
    verifyBatchTensorMultiArityZk (KeygenZk.zkKeyWith key d).hidingParams iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) b = true :=
  zk_walk (sys := sys.withFixedCommit d) hNp hfslots hslots s₀
    (couplingFacts_of_agrees .v6ZkBatch l
      (zkGrammarFam_agrees (boundsLE_boundsMax sys P.bounds) hNp d) hc)
    iM fM b hcov hstrict

variable (P key sys)

/-- The properties of the family grammar that the coupling of the transcript simulator reads. -/
theorem zkGrammarFam_props :
    32 ≤ (zkGrammarFam P key sys).initBytes.size ∧
      (∀ hist b b' m, (zkGrammarFam P key sys).parse hist b = some m →
        (zkGrammarFam P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (zkGrammarFam P key sys).parse hist ByteArray.empty = none := by
  refine ⟨zkGrammar_initBytes_size P key sys, fun hist b b' m h h' => ?_, fun hist hne => ?_⟩
  · by_cases hnil : hist = []
    · subst hnil
      exact (zkGrammarFam_parse_nil_spec h).2.symm.trans (zkGrammarFam_parse_nil_spec h').2
    · rw [zkGrammarFam_parse_cons _ hnil] at h h'
      exact (zkGrammar_parse_spec key h).2.symm.trans (zkGrammar_parse_spec key h').2
  · rw [zkGrammarFam_parse_cons _ hne]
    exact (zkGrammar_props P key (sysOf sys hist)).2.2 hist hne

theorem zkGrammarFam_maxDigests : (zkGrammarFam P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

end Family

/-! ## The transcript simulator -/

section Simulation

variable (P : Profile) (k₀ : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ}

/-- **The transcript simulator of the family grammar is sound for a generated hiding key.** -/
theorem fixedBatchSoundZ [NeZero fslots] [NeZero slots]
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, ReachZ DigestWords.digestWords .v6ZkBatch (zkGrammarFam P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (zkGrammarFam P k₀ sys).initBytes) l → ¬ SpongeBad s₀ L →
      FixedAcceptsBatchZk P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        tensorFixedAcceptsZk s₀ starkModel sys k₀.hidingParams saltEmbed T fixedSaltsZk f a =
          true := by
  intro l st l' L a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  have hR := hroot (mergedOracleZ .v6ZkBatch l f) (mergedOracleZ_agrees l f)
  rw [root_mergedOracleZ_fixedTreeZkB hr hco hf s₀ sys T (fixedTreeZkB_ne_nil hfix1)] at hR
  obtain ⟨h₁, h₂, h₃⟩ := zkGrammarFam_props P k₀ sys
  have hc : CouplingFacts .v6ZkBatch l (zkGrammarFam P k₀ sys) s₀ f :=
    couplingFacts_of_reachZ .v6ZkBatch (zkGrammarFam P k₀ sys) s₀ h₁ h₂ h₃ hr hco hb hb' hf
  have e₁ : zkInputMmcsOf .v6ZkBatch (mergedOracleZ .v6ZkBatch l f) =
      hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkInputMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have e₂ : zkFriMmcsOf .v6ZkBatch (mergedOracleZ .v6ZkBatch l f) =
      hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkFriMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have hs' := hs (mergedOracleZ .v6ZkBatch l f) (mergedOracleZ_agrees l f)
  generalize mergedOracleZ .v6ZkBatch l f = G at e₁ e₂ hs'
  obtain ⟨hpc, hver⟩ := Bool.and_eq_true_iff.mp hs'
  have hpre : (Admissible.batchCoveredOk P.bounds a.2 &&
      (!P.rejectInactivePreprocessed ||
        Admissible.fixedActiveOk (sys.withFixedCommit a.1) a.2.preamble)) = true := hpc
  have hcov : Admissible.batchCoveredOk P.bounds a.2 = true := (Bool.and_eq_true_iff.mp hpre).1
  have hstrict : verifyBatchTensorMultiArityZk (KeygenZk.zkKeyWith k₀ a.1).hidingParams
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (strictLog .v6ZkBatch l) (some (v6ZkBatchInit (KeygenZk.zkKeyWith k₀ a.1)))
      (sys.withFixedCommit a.1) a.2 = true :=
    Eq.trans (verifyBatchTensorMultiArityZk_zkMmcsOf (KeygenZk.zkKeyWith k₀ a.1).hidingParams e₁
      e₂ (strictLog .v6ZkBatch l) (some (v6ZkBatchInit (KeygenZk.zkKeyWith k₀ a.1)))
      (sys.withFixedCommit a.1) a.2).symm hver
  have hw := zkGrammarFam_walk (P := P) (key := k₀) (sys := sys) hNp hfslots hslots s₀ a.1 hc
    (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
      (hasherOf (spongeToFS s₀ f)))))
    (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
      (hasherOf (spongeToFS s₀ f)))))
    a.2 hcov hstrict
  unfold tensorFixedAcceptsZk
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold batchTensorMultiArityPrunedSpongeAcceptsZk batchTensorMultiArityPrunedAcceptsZk
  exact hw

/-- **The transcript simulator of the byte-level check of a generated hiding key**: a computation
of `fixedBatchCheckZkOf` with at most `fixedRootQueriesZk + byteBatchQueries q S` queries, and a
simulator for `tensorFixedAcceptsZk` with at most `S + 11` coordinate queries, at most `5` of them
coordinates of squeeze queries, per byte-level query. -/
theorem fixedBatchTranscriptSimulationZkSq [NeZero fslots] [NeZero slots]
    (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × ZkBatch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × ZkBatch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T)
        (fixedRootQueriesZk starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedAcceptsZk s₀ starkModel sys k₀.hidingParams saltEmbed T
          fixedSaltsZk f a) Accepts (P.bounds.shards + 11),
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatchZk P k₀ sys T hma
  exact ⟨verifyM, FixedAcceptsBatchZk P k₀ sys T,
    prefixDigest (zkGrammarFam P k₀ sys).initBytes, hv, hfaith,
    simulatorZ DigestWords.digestWords .v6ZkBatch (zkGrammarFam P k₀ sys) s₀
      (prefixDigest (zkGrammarFam P k₀ sys).initBytes) _ _
      (fixedBatchSoundZ P k₀ sys T hNp hfix1 hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStepZ DigestWords.digestWords .v6ZkBatch _ s₀ s x⟩

end Simulation

/-! ## Key generation -/

section Keygen

variable (k₀ : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- **Key generation**: the root of the salted tree of the fixed traces `T`, computed by
byte-level queries. -/
noncomputable def keygenRootZk : OracleComp ByteAns Digest :=
  merkleRootComp (byteIfaceZ .v6ZkBatch) (fixedTreeZkB sys T)

/-- **Key generation, then the adversary on the bytes of the generated hiding key**, returning the
generated root with the adversary's output. -/
noncomputable def keyedAdversaryZk {A : Type} (adv : ByteArray → OracleComp ByteAns A) :
    OracleComp ByteAns (Digest × A) :=
  (keygenRootZk sys T).bind fun d =>
    (adv (encodeZkKey (KeygenZk.zkKeyWith k₀ d))).bind fun a => .pure (d, a)

theorem queryBound_keyedAdversaryZk {A : Type} {adv : ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hadv : ∀ vk, (adv vk).QueryBound Q) :
    (keyedAdversaryZk k₀ sys T adv).QueryBound (fixedRootQueriesZk starkModel sys T + Q) :=
  ((queryBound_fixedRootZkB sys T (byteIfaceZ .v6ZkBatch)).bind fun _ =>
    ((hadv _).bind fun _ => queryBound_pure _ 0).mono (by omega))

/-- **After the experiment, every oracle that agrees with the final log hashes the salted tree of
the fixed traces to the generated root.** -/
theorem root_of_keyedExperimentZk {A Att : Type} {verifyM : Att → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {attempt : Digest × A → Att}
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (h : Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt) [] out l)
    (G : DomainSep.KeyedInput → Digest) (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) = out.1.1 := by
  unfold byteExperiment at h
  obtain ⟨a, l₁, ha, h₂⟩ := outcome_bind.mp h
  obtain ⟨b, l₂, -, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := outcome_pure.mp h₃
  unfold keyedAdversaryZk at ha
  obtain ⟨d, l₀, hd, h₄⟩ := outcome_bind.mp ha
  obtain ⟨a', l₃, -, h₅⟩ := outcome_bind.mp h₄
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₅
  have hpre : l₀ <+: l := (h₄.prefix.trans h₂.prefix)
  exact outcome_merkleRootComp_fun hd fun x y hxy => hG x y (dlookup_of_prefix hxy hpre)

end Keygen

/-! ## The executable verifier on a generated key -/

/-- **Acceptance by the hiding byte-level verifier on the bytes of a generated key** is acceptance
by `fixedBatchCheckZkOf` against an oracle that hashes the salted tree of the fixed traces to its
root, for a template whose keys read back and describe the members of the family. -/
theorem fixedBatchCheckZkOf_of_verifyBytesZkOf (P : Profile) (k₀ : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hdec : ∀ d, decodeZkKey (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) =
      some (KeygenZk.zkKeyWith k₀ d))
    (hsys : ∀ d, (KeygenZk.zkKeyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) = d)
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    fixedBatchCheckZkOf P k₀ sys T G (d, zkBatchOf proofBytes) = true ∧ sys.fri = P.fri := by
  obtain ⟨hf, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck (hdec d) (hsys d) hacc
  have hbo : zkBatchOf proofBytes = b := by simp [zkBatchOf, hb]
  rw [hbo]
  refine ⟨?_, hf⟩
  unfold fixedBatchCheckZkOf
  rw [hroot, beq_self_eq_true, Bool.true_and]
  exact hchk

/-! ## The byte-level theorems -/

theorem bind_batchExperimentFixedZk {fslots slots : ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity)
    (T : FixedTrace Goldilocks) (B : Bounds) {A : Type}
    (adv : OracleComp (ByteLinkHybrid.IdealAns fslots slots 64) A)
    (attempt : A → Digest × ZkBatch) :
    adv.bind (fun a => batchExperimentFixedZk s₀ starkModel sys prm saltEmbed hcap T fixedSaltsZk B
      (.pure a) attempt) =
      batchExperimentFixedZk s₀ starkModel sys prm saltEmbed hcap T fixedSaltsZk B adv attempt :=
  rfl

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with lookup balance in the field, charging the squeeze
queries.**

The hiding key template `k₀` fits the wire format (`k₀.key.wireOk`, the randomizer width and the
least log trace height below `2 ^ 16`), passes the checks of a hiding key with one commitment root,
and describes a system `sys` with `logBlowup = 4` and at least one fixed trace (`hfix1`), passing
the checks of the one-shard hiding theorem (`hcap`, `hplain`, `hfixed`, `hheightOk`, `hNp`, `hB`,
`hG`, `hC`, `hZ`); `T` passes the shape check of the fixed traces of a hiding key
(`fixedTraceOkZk`). For every byte-level adversary that makes at most `Q` queries on the bytes of
every key, outputting claims, messages and a proof: in the experiment that generates the key from
`T` by oracle queries, runs the adversary on its bytes and then the byte-level check, the
probability that `verifyBytesZkOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the decoded preamble does not satisfy
`OneShardStatementHoldsFieldFixedZk` for `T` (one tuple per active circuit, of degree at most twice
its trace height, fixed columns the interpolants of `T`, every zero vanishing on every row, lookup
messages balanced in the field with the batch's claims and messages), is at most
`(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss c (N_T + N) (N_T + Q)`,
`N_T = fixedRootQueriesZk`, `N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`, `c = 12`,
`SQ = shardQueriesPrunedSponge`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedBatchTranscriptSimulationZkSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hNp hfix1 le_rfl le_rfl s₀
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversaryZk k₀ sys T hadv
  let attempt : Digest × A → Digest × ZkBatch := fun p => (p.1, zkBatchOf (output p.2).2.2)
  let E : Digest × ZkBatch → Prop := fun a =>
    ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
          (zkBatchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperimentZk k₀ sys T hout G hG
    obtain ⟨hchk, hf⟩ := fixedBatchCheckZkOf_of_verifyBytesZkOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
  have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
  have htwo : sys.maxLogDegree + 5 ≤ 31 := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentFixedZk s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
      P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversaryZk k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredZk P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckZkOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredZk_of_batchCheckZkOf h.2, hE⟩) cont hcont
  have hideal := soundness_fixedZk_ultraCompact400KBZk_sq P.bounds.toBounds s₀ sys hfri
    k₀.hidingParams saltEmbed T fixedSaltsZk hplain hfixed hheightOk htwo hshards1
    (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ hT le_rfl hslots (by norm_num)
    hcap (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt).bind cont =
      batchExperimentFixedZk s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
        P.bounds.toBounds (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt) attempt :=
    bind_batchExperimentFixedZk s₀ sys k₀.hidingParams hcap T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with every zero enforced on every row of the fixed and
main columns and lookup balance in the field**, for a key whose zeros are plain
(`Admissible.constraintsPlainOk`): the event is that an accepted batch fails
`OneShardStatementHoldsFieldPlainFixedZk` for `T`. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq hw hrw hml
    hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

end CertiFri.P3.VerifyBytesZkKeyed
