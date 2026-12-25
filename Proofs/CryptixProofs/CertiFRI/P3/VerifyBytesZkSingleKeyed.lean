import CryptixProofs.CertiFRI.P3.GoldilocksExt3FixedZkSingle
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSound

/-!
# Random-oracle soundness of the hiding byte-level single-proof verifier for generated keys

The single-proof counterpart of `P3/VerifyBytesZkKeyed.lean`. The hiding key is generated inside
the experiment from explicit fixed traces `T`: its commitment is the root of the salted tree of the
low-degree extensions of `T` at twice their height, with the public salts of `v6-zk`, computed by
byte-level queries (`VerifyBytesZkKeyed.keygenRootZk`), and the adversary is given the bytes of the
hiding key `KeygenZk.zkKeyWith k₀ d` built from a template `k₀`; it outputs claims and a hiding
single proof.

## The experiment

`byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt`: key generation, then the
adversary on the bytes of the generated key, then the computation `verifyM` of the byte-level
check `fixedSingleCheckZkOf` (the root check and the hiding single check) on the attempt
`(d, zkSingleOf claims proof)`. Key generation and the adversary form one byte-level adversary with
`fixedRootQueriesZk + Q` queries; the check makes at most `fixedRootQueriesZk + byteBatchQueries q 1`.
The commitment of the key is computed in the leaf and node domains of the batch, which the
single-proof domain shares (`zkBaseHasherOf_v6ZkSingle`).

## Main results

* `zkSingleGrammarFam`, `zkSingleGrammarFam_agrees`, `zkSingleGrammarFam_walk`: one grammar for
  the hiding single-proof transcripts of all the systems `sys.withFixedCommit d`, which agrees with
  the grammar of every member, and the walk of the hiding single-proof verifier of every member
  from its coupling facts. The commitment is read from the first message after the sizes of the
  system and one activation bit per circuit (`commitOfS`).
* `fixedSingleTranscriptSimulationZkSq`: the transcript simulator, sound for the ideal verifier of
  generated keys `singleFixedAcceptsZk`, with at most `12` coordinate queries, at most `5` of them
  squeeze coordinates, per byte-level query.
* `verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`: **the probability that
  `Profile.verifyBytesZkSingleOf` accepts the bytes of the generated key with the adversary's claims
  and proof while the preamble they describe does not satisfy `OneShardStatementHoldsFieldFixedZk`
  for `T` is at most**
  `(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (12 M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss 12 (N_T + N) (N_T + Q)`,
  `M₀ = (N_T + Q) + (N_T + N)`, `N_T = fixedRootQueriesZk`, `N = byteBatchQueries 55 1`.
* `verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_sq`: the same with
  `OneShardStatementHoldsFieldPlainFixedZk`, for plain zeros (`Admissible.constraintsPlainOk`).

## Residual

`VerifyBytesZkKeyed.FixedRootZkAgrees sys T`, as for batches: the executable root
`KeygenZk.fixedRootZkWith G sys T` is the root of `fixedTreeZkB sys T` under the byte-level hasher
of `G`. The theorems above generate the key with the oracle computation `keygenRootZk` and do not
use it.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed

/-- The leaf and node domains of the single-proof transcript are those of the batch. -/
theorem zkBaseHasherOf_v6ZkSingle (G : DomainSep.KeyedInput → Digest) :
    zkBaseHasherOf .v6ZkSingle G = zkBaseHasherOf .v6ZkBatch G :=
  rfl

/-! ## The grammar of the single-proof transcripts of a family of fixed-trace commitments -/

section Family

variable (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest)

/-- The commitment the first round of a single-proof history carries, or the default digest. -/
def commitOfS (hist : List RawMsg) : Digest :=
  (fixedKeyOfS (EF := GoldilocksExt3) sys (hist.getD 0 [])).getD default

/-- The member of the family a single-proof history names. -/
def sysOfS (hist : List RawMsg) : System Goldilocks Digest :=
  sys.withFixedCommit (commitOfS sys hist)

/-- The first messages the family grammar admits: those of a single proof of some member. -/
def Valid0S (m : RawMsg) : Prop :=
  ∃ d, ValidS P key (sys.withFixedCommit d) [] m

open Classical in
/-- **The grammar of the hiding single-proof verifier for the family `sys.withFixedCommit d`**:
round `0` is the first message of a single proof of any member; the later rounds are read by the
hiding single-proof grammar of the member whose commitment the first round carries. -/
noncomputable def zkSingleGrammarFam : Grammar where
  initBytes := (v6ZkSingleInit key).input
  parse hist bytes :=
    if hist = [] then
      if h : ∃ m, Valid0S P key sys m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
      else none
    else (zkSingleGrammar P key (sysOfS sys hist)).parse hist bytes
  sched L := (zkSingleGrammar P key (sysOfS sys L)).sched L
  maxDigests := 2

variable {P key sys}

theorem commitOfS_of_head {hist : List RawMsg} {d : Digest} {h : ShardHeader Goldilocks Digest}
    (hact : h.active.size = sys.circuits.size)
    (hh : hist.getD 0 [] = singleHeaderMessage (sys.withFixedCommit d) h) :
    commitOfS sys hist = d := by
  unfold commitOfS
  rw [hh, fixedKeyOfS_singleHeaderMessage sys d hact]
  rfl

theorem zkSingleGrammarFam_parse_cons (hist : List RawMsg) (hne : hist ≠ []) (b : ByteArray) :
    (zkSingleGrammarFam P key sys).parse hist b =
      (zkSingleGrammar P key (sysOfS sys hist)).parse hist b := by
  show (if hist = [] then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem zkSingleGrammarFam_sched (L : List RawMsg) :
    (zkSingleGrammarFam P key sys).sched L = (zkSingleGrammar P key (sysOfS sys L)).sched L :=
  rfl

open Classical in
theorem zkSingleGrammarFam_parse_nil_eq (b : ByteArray) :
    (zkSingleGrammarFam P key sys).parse [] b =
      if h : ∃ m, Valid0S P key sys m ∧ obs3ListBytes m = b then some (Classical.choose h)
      else none := by
  show (if ([] : List RawMsg) = [] then (if h : ∃ m, Valid0S P key sys m ∧ obs3ListBytes m = b
    then some (Classical.choose h) else none) else
      (zkSingleGrammar P key (sysOfS sys [])).parse [] b) = _
  simp only [↓reduceIte]

theorem zkSingleGrammarFam_parse_nil_spec {b : ByteArray} {m : RawMsg}
    (h : (zkSingleGrammarFam P key sys).parse [] b = some m) :
    Valid0S P key sys m ∧ obs3ListBytes m = b := by
  rw [zkSingleGrammarFam_parse_nil_eq] at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem validS_nil_iff {sys' : System Goldilocks Digest} {m : RawMsg} :
    ValidS P key sys' [] m ↔
      ∃ h, HeaderOk sys' P.bounds.toBounds h ∧ m = singleHeaderMessage sys' h := by
  unfold ValidS
  simp only [List.length_nil, ↓reduceIte]

/-- **First messages of single proofs under any two commitments with the same bytes are equal**,
within the size bounds: the bytes of the commitment sit right after the bytes of the sizes of the
system and of one activation bit per circuit, which do not depend on it. -/
theorem valid0S_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m m' : RawMsg} (h : Valid0S P key sys m)
    (h' : Valid0S P key sys m') (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  obtain ⟨d, hv⟩ := h
  obtain ⟨d', hv'⟩ := h'
  obtain ⟨hd, hhd, rfl⟩ := validS_nil_iff.mp hv
  obtain ⟨hd', hhd', rfl⟩ := validS_nil_iff.mp hv'
  have e' : obs3ListBytes (singleHeaderMessage (sys.withFixedCommit d) hd : RawMsg) ++
      ByteArray.empty =
      obs3ListBytes (singleHeaderMessage (sys.withFixedCommit d') hd' : RawMsg) ++
        ByteArray.empty := by
    rw [e]
  rw [singleHeaderMessage_eq', singleHeaderMessage_eq', shapeMessage_withFixedCommit,
    shapeMessage_withFixedCommit] at e'
  obtain ⟨-, e'⟩ := bytes_append_inj rfl e'
  simp only [activeMessage] at e'
  obtain ⟨-, e'⟩ := map_append_inj (valid := fun _ => True) (κ := 0) (fun _ => rfl)
    (fun _ _ _ _ hb => bit_inj_exec goldilocksBase_refines_fp3 hb) (l := hd.active.toList)
    (l' := hd'.active.toList)
    (by rw [Array.length_toList, Array.length_toList, hhd.active, hhd'.active]; rfl)
    (fun _ _ => trivial) (fun _ _ => trivial) e'
  simp only [fixedMessage, System.withFixedCommit, List.cons_append, List.nil_append] at e'
  obtain ⟨hdd, -⟩ := bytes_cons_inj e' rfl
  obtain rfl : d = d' := Observation.digest.inj hdd
  have hN' : BoundsLE (sys.withFixedCommit d) P.bounds.toBounds N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  rw [singleHeaderMessage_bytes_injective hNp hN' hhd hhd' e]

theorem zkSingleGrammarFam_parse_nil {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m : RawMsg} (h : Valid0S P key sys m) :
    (zkSingleGrammarFam P key sys).parse [] (obs3ListBytes m) = some m := by
  rw [zkSingleGrammarFam_parse_nil_eq]
  split
  · next hex =>
    exact congrArg some (valid0S_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

/-- **The family grammar agrees with the hiding single-proof grammar of every member**, for the
key of the template with the commitment of the member. -/
theorem zkSingleGrammarFam_agrees {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) (d : Digest) :
    Agrees (zkSingleGrammarFam P key sys)
      (zkSingleGrammar P (KeygenZk.zkKeyWith key d) (sys.withFixedCommit d)) := by
  refine ⟨rfl, fun hs hp => ?_⟩
  cases hs with
  | nil =>
    refine ⟨fun j hj => absurd hj (by simp), fun k hk hk' => ?_⟩
    simp only [List.length_nil] at hk'
    omega
  | cons m0 rest =>
    obtain ⟨h0, -, -⟩ := hp 0 (by simp)
    simp only [List.take_zero, List.getElem_cons_zero] at h0
    obtain ⟨hv, -⟩ := zkSingleGrammar_parse_spec (KeygenZk.zkKeyWith key d) h0
    obtain ⟨hdr, hhdr, hm0⟩ := validS_nil_iff.mp hv
    have hv0 : Valid0S P key sys m0 := ⟨d, validS_nil_iff.mpr ⟨hdr, hhdr, hm0⟩⟩
    have hsys : ∀ k, 0 < k → sysOfS sys ((m0 :: rest).take k) = sys.withFixedCommit d := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      unfold sysOfS
      rw [commitOfS_of_head (sys := sys) (h := hdr) hhdr.active
        (by rw [List.take_succ_cons]; exact hm0)]
    have hsch : ∀ k, 0 < k → (zkSingleGrammarFam P key sys).sched ((m0 :: rest).take k) =
        (zkSingleGrammar P (KeygenZk.zkKeyWith key d) (sys.withFixedCommit d)).sched
          ((m0 :: rest).take k) := by
      intro k hk
      rw [zkSingleGrammarFam_sched, hsys k hk]
      rfl
    refine ⟨fun j hj => ?_, fun k hk _ => hsch k hk⟩
    obtain ⟨h₁, h₂, h₃⟩ := hp j hj
    refine ⟨?_, h₂, by rw [hsch (j + 1) (Nat.succ_pos j)]; exact h₃⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [List.take_zero, List.getElem_cons_zero]
      exact zkSingleGrammarFam_parse_nil hN hNp hv0
    · have hne : (m0 :: rest).take j ≠ [] := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons]
        exact List.cons_ne_nil _ _
      rw [zkSingleGrammarFam_parse_cons _ hne, hsys j hj0]
      have e : (zkSingleGrammar P key (sys.withFixedCommit d)).parse =
          (zkSingleGrammar P (KeygenZk.zkKeyWith key d) (sys.withFixedCommit d)).parse := rfl
      rw [e]
      exact h₁

/-- **The walk of the hiding single-proof verifier for the family grammar and every member of the
family**: the hiding single-proof verifier of the member `sys.withFixedCommit d`, for the key of
the template with the commitment `d`, that accepts with the log-strict challenger of a log whose
rounds carry the challenges of `f` for the family grammar accepts with the ideal challenger. -/
theorem zkSingleGrammarFam_walk (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6ZkSingle l (zkSingleGrammarFam P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArityZk (KeygenZk.zkKeyWith key d).hidingParams iM fM
      (strictLog .v6ZkSingle l) (some (v6ZkSingleInit (KeygenZk.zkKeyWith key d)))
      (sys.withFixedCommit d) claims proof = true) :
    verifyTensorMultiArityZk (KeygenZk.zkKeyWith key d).hidingParams iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) claims proof = true :=
  zk_walk_single (sys := sys.withFixedCommit d) hNp hfslots hslots s₀
    (couplingFacts_of_agrees .v6ZkSingle l
      (zkSingleGrammarFam_agrees (boundsLE_boundsMax sys P.bounds) hNp d) hc)
    iM fM claims proof hcov hstrict

variable (P key sys)

/-- The properties of the family grammar that the coupling of the transcript simulator reads. -/
theorem zkSingleGrammarFam_props :
    32 ≤ (zkSingleGrammarFam P key sys).initBytes.size ∧
      (∀ hist b b' m, (zkSingleGrammarFam P key sys).parse hist b = some m →
        (zkSingleGrammarFam P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (zkSingleGrammarFam P key sys).parse hist ByteArray.empty = none := by
  refine ⟨zkSingleGrammar_initBytes_size P key sys, fun hist b b' m h h' => ?_,
    fun hist hne => ?_⟩
  · by_cases hnil : hist = []
    · subst hnil
      exact (zkSingleGrammarFam_parse_nil_spec h).2.symm.trans
        (zkSingleGrammarFam_parse_nil_spec h').2
    · rw [zkSingleGrammarFam_parse_cons _ hnil] at h h'
      exact (zkSingleGrammar_parse_spec key h).2.symm.trans (zkSingleGrammar_parse_spec key h').2
  · rw [zkSingleGrammarFam_parse_cons _ hne]
    exact (zkSingleGrammar_props P key (sysOfS sys hist)).2.2 hist hne

theorem zkSingleGrammarFam_maxDigests : (zkSingleGrammarFam P key sys).maxDigests = 2 :=
  rfl

end Family

/-! ## The byte-level check of a generated key -/

section Check

variable (P : Profile) (k₀ : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- **The byte-level check of an attempt `(d, a)` for a hiding key generated from `T`**: `d` is the
root of the salted tree of the fixed traces under the byte-level hasher of `G`, and the hiding
single check of the profile accepts the claims and the proof `a` for the key
`KeygenZk.zkKeyWith k₀ d` and its system `sys.withFixedCommit d`. -/
noncomputable def fixedSingleCheckZkOf (G : DomainSep.KeyedInput → Digest)
    (a : Digest × ZkSingleAttempt) : Bool :=
  (Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) == a.1) &&
    P.singleCheckZkOf G (KeygenZk.zkKeyWith k₀ a.1) (sys.withFixedCommit a.1) a.2.claims
      a.2.proof

/-- What an accepting run of the check from the log `l`, with no new query, gives: the root of the
salted tree under every oracle agreeing with `l` is `d`, and the hiding single check accepts with
the log-strict challenger. -/
def FixedAcceptsSingleZk (l : Log ByteAns) (a : Digest × ZkSingleAttempt) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) = a.1) ∧
    StrictAcceptsSingleZk P (KeygenZk.zkKeyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- **A computation of the byte-level check of a generated hiding key on a single proof**, with at
most `fixedRootQueriesZk + byteBatchQueries q 1` queries, whose accepting runs from a log without
new queries satisfy `FixedAcceptsSingleZk`. -/
theorem exists_fixedFaithfulSingleZk (hma : P.multiArity = true) :
    ∃ verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T)
        (fixedRootQueriesZk starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsSingleZk P k₀ sys T l a := by
  choose vM hv hf using fun d =>
    exists_faithfulSingleZk hma (KeygenZk.zkKeyWith k₀ d) (sys.withFixedCommit d)
  refine ⟨fun a => (merkleRootComp (byteIfaceZ .v6ZkBatch) (fixedTreeZkB sys T)).bind
    fun r => if r = a.1 then vM a.1 a.2 else .pure false, ⟨fun a G => ?_, fun a => ?_⟩,
    fun a l h => ?_⟩
  · rw [run_bind, run_merkleRootComp, funHasher_byteIfaceZ]
    unfold fixedSingleCheckZkOf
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

/-! ## The transcript simulator -/

section Simulation

variable (P : Profile) (k₀ : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ}

/-- **The transcript simulator of the family grammar is sound for a generated hiding key on a
single proof.** -/
theorem fixedSingleSoundZ [NeZero fslots] [NeZero slots]
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a,
      ReachZ DigestWords.digestWords .v6ZkSingle (zkSingleGrammarFam P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (zkSingleGrammarFam P k₀ sys).initBytes) l → ¬ SpongeBad s₀ L →
      FixedAcceptsSingleZk P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        singleFixedAcceptsZk s₀ starkModel sys k₀.hidingParams saltEmbed T fixedSaltsZk f a =
          true := by
  intro l st l' L a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  have hR := hroot (mergedOracleZ .v6ZkSingle l f) (mergedOracleZ_agrees l f)
  rw [← zkBaseHasherOf_v6ZkSingle,
    root_mergedOracleZ_fixedTreeZkB hr hco hf s₀ sys T (fixedTreeZkB_ne_nil hfix1)] at hR
  obtain ⟨h₁, h₂, h₃⟩ := zkSingleGrammarFam_props P k₀ sys
  have hc : CouplingFacts .v6ZkSingle l (zkSingleGrammarFam P k₀ sys) s₀ f :=
    couplingFacts_of_reachZ .v6ZkSingle (zkSingleGrammarFam P k₀ sys) s₀ h₁ h₂ h₃ hr hco hb hb' hf
  have e₁ : zkInputMmcsOf .v6ZkSingle (mergedOracleZ .v6ZkSingle l f) =
      hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkInputMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have e₂ : zkFriMmcsOf .v6ZkSingle (mergedOracleZ .v6ZkSingle l f) =
      hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))) :=
    zkFriMmcsOf_mergedOracleZ DigestWords.digestWords hr hco hf s₀
  have hs' := hs (mergedOracleZ .v6ZkSingle l f) (mergedOracleZ_agrees l f)
  generalize mergedOracleZ .v6ZkSingle l f = G at e₁ e₂ hs'
  obtain ⟨hpc, hver⟩ := Bool.and_eq_true_iff.mp hs'
  have hpre : (Admissible.preambleCoveredOk P.bounds (zkSinglePreamble a.2.proof a.2.claims) &&
      ((!P.rejectInactivePreprocessed ||
        Admissible.fixedActiveOk (sys.withFixedCommit a.1)
          (zkSinglePreamble a.2.proof a.2.claims))
        && P.powWitnessCanonicalZk a.2.proof)) = true := hpc
  have hcov : Admissible.preambleCoveredOk P.bounds (zkSinglePreamble a.2.proof a.2.claims) =
      true := (Bool.and_eq_true_iff.mp hpre).1
  have hstrict : verifyTensorMultiArityZk (KeygenZk.zkKeyWith k₀ a.1).hidingParams
      (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₀ f)))))
      (strictLog .v6ZkSingle l) (some (v6ZkSingleInit (KeygenZk.zkKeyWith k₀ a.1)))
      (sys.withFixedCommit a.1) a.2.claims a.2.proof = true :=
    Eq.trans (verifyTensorMultiArityZk_zkMmcsOf (KeygenZk.zkKeyWith k₀ a.1).hidingParams e₁ e₂
      (strictLog .v6ZkSingle l) (some (v6ZkSingleInit (KeygenZk.zkKeyWith k₀ a.1)))
      (sys.withFixedCommit a.1) a.2.claims a.2.proof).symm hver
  have hw := zkSingleGrammarFam_walk (P := P) (key := k₀) (sys := sys) hNp hfslots hslots s₀
    a.1 hc
    (hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
      (hasherOf (spongeToFS s₀ f)))))
    (hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
      (hasherOf (spongeToFS s₀ f)))))
    a.2.claims a.2.proof hcov hstrict
  unfold singleFixedAcceptsZk
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold verifyTensorMultiArityPrunedSpongeAcceptsZk verifyTensorMultiArityPrunedAcceptsZk
  exact hw

/-- **The transcript simulator of the byte-level check of a generated hiding key on a single
proof**: a computation of `fixedSingleCheckZkOf` with at most
`fixedRootQueriesZk + byteBatchQueries q 1` queries, and a simulator for `singleFixedAcceptsZk`
with at most `12` coordinate queries, at most `5` of them coordinates of squeeze queries, per
byte-level query. -/
theorem fixedSingleTranscriptSimulationZkSq [NeZero fslots] [NeZero slots]
    (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × ZkSingleAttempt → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T)
        (fixedRootQueriesZk starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => singleFixedAcceptsZk s₀ starkModel sys k₀.hidingParams saltEmbed T
          fixedSaltsZk f a) Accepts 12,
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulSingleZk P k₀ sys T hma
  exact ⟨verifyM, FixedAcceptsSingleZk P k₀ sys T,
    prefixDigest (zkSingleGrammarFam P k₀ sys).initBytes, hv, hfaith,
    simulatorZ DigestWords.digestWords .v6ZkSingle (zkSingleGrammarFam P k₀ sys) s₀
      (prefixDigest (zkSingleGrammarFam P k₀ sys).initBytes) _ _
      (fixedSingleSoundZ P k₀ sys T hNp hfix1 hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStepZ DigestWords.digestWords .v6ZkSingle _ s₀ s x⟩

end Simulation

/-! ## The executable verifier on a generated key -/

/-- **Acceptance by the hiding byte-level single-proof verifier on the bytes of a generated key**
is acceptance by `fixedSingleCheckZkOf` against an oracle that hashes the salted tree of the fixed
traces to its root, for a template whose keys read back and describe the members of the family. -/
theorem fixedSingleCheckZkOf_of_verifyBytesZkSingleOf (P : Profile) (k₀ : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hdec : ∀ d, decodeZkKey (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) =
      some (KeygenZk.zkKeyWith k₀ d))
    (hsys : ∀ d, (KeygenZk.zkKeyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sys T) = d)
    {claimsBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes
      proofBytes = true) :
    fixedSingleCheckZkOf P k₀ sys T G (d, zkSingleOf claimsBytes proofBytes) = true ∧
      sys.fri = P.fri := by
  obtain ⟨hf, hchk⟩ := verifyBytesZkSingleOf_singleCheck (hdec d) (hsys d) hacc
  refine ⟨?_, hf⟩
  unfold fixedSingleCheckZkOf
  rw [hroot, beq_self_eq_true, Bool.true_and]
  exact hchk

/-! ## The byte-level theorems -/

theorem bind_experimentFixedZkSingle {fslots slots : ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity)
    (T : FixedTrace Goldilocks) (B : Bounds) {A : Type}
    (adv : OracleComp (ByteLinkHybrid.IdealAns fslots slots 64) A)
    (attempt : A → Digest × ZkSingleAttempt) :
    adv.bind (fun a => experimentFixedZkSingle s₀ starkModel sys prm saltEmbed hcap T fixedSaltsZk
      B (.pure a) attempt) =
      experimentFixedZkSingle s₀ starkModel sys prm saltEmbed hcap T fixedSaltsZk B adv attempt :=
  rfl

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with lookup balance in the field, charging the squeeze queries.**

The hiding key template `k₀` fits the wire format (`k₀.key.wireOk`, the randomizer width and the
least log trace height below `2 ^ 16`), passes the checks of a hiding key with one commitment root,
and describes a system `sys` with `logBlowup = 4` and at least one fixed trace (`hfix1`), passing
the checks of the hiding single-proof theorem (`hcap`, `hplain`, `hfixed`, `hheightOk`, `hNp`,
`hB`, `hG`, `hC`, `hZ`); `T` passes the shape check of the fixed traces of a hiding key
(`fixedTraceOkZk`). For every byte-level adversary that makes at most `Q` queries on the bytes of
every key, outputting claims and a single proof: in the experiment that generates the key from `T`
by oracle queries, runs the adversary on its bytes and then the byte-level check, the probability
that `verifyBytesZkSingleOf` accepts the generated key with the adversary's output, against an
oracle agreeing with the final log, while the preamble the decoded proof and claims describe does
not satisfy `OneShardStatementHoldsFieldFixedZk` for `T` (one tuple per active circuit, of degree
at most twice its trace height, fixed columns the interpolants of `T`, every zero vanishing on
every row, lookup messages balanced in the field with the claims), is at most
`(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (12 M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss 12 (N_T + N) (N_T + Q)`,
`N_T = fixedRootQueriesZk`, `N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`,
`SQ = shardQueriesPrunedSponge`. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_field_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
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
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedSingleTranscriptSimulationZkSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀
      sys T hma hNp hfix1 le_rfl le_rfl s₀
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversaryZk k₀ sys T hadv
  let attempt : Digest × A → Digest × ZkSingleAttempt :=
    fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)
  let E : Digest × ZkSingleAttempt → Prop := fun a =>
    ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
          (output out.1.2).1 (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
          (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperimentZk k₀ sys T hout G hG
    obtain ⟨hchk, hf⟩ :=
      fixedSingleCheckZkOf_of_verifyBytesZkSingleOf P k₀ sys T hdec hsys hroot hacc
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
      (hybridLoss_nonneg 12 (NT + N) (NT + Q))
  have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
  have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
  have htwo : sys.maxLogDegree + 5 ≤ 31 := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    experimentFixedZkSingle s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
      P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversaryZk k₀ sys T adv)
    hadvK attempt E (fun a => SingleCoveredZk P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckZkOf, Bool.and_eq_true] at h
      exact ⟨singleCoveredZk_of_singleCheckZkOf h.2, hE⟩) cont hcont
  have hideal := soundness_fixedZkSingle_ultraCompact400KBZk_sq P.bounds.toBounds s₀ sys hfri
    k₀.hidingParams saltEmbed T fixedSaltsZk hplain hfixed hheightOk htwo
    (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ hT le_rfl hslots (by norm_num)
    hcap (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt).bind cont =
      experimentFixedZkSingle s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
        P.bounds.toBounds (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt) attempt :=
    bind_experimentFixedZkSingle s₀ sys k₀.hidingParams hcap T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with every zero enforced on every row of the fixed and main
columns and lookup balance in the field**, for a key whose zeros are plain
(`Admissible.constraintsPlainOk`): the event is that an accepted single proof fails
`OneShardStatementHoldsFieldPlainFixedZk` for `T`. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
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
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_sq hw hrw hml
    hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed
