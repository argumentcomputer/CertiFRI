import CryptixProofs.CertiFRI.P3.UnpinnedWalk
import CryptixProofs.CertiFRI.P3.PinnedWalkFamily
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The grammar of the batch verifier for a family of fixed-trace commitments

The systems `sys.withFixedCommit d` differ only in the commitment `d` to their fixed traces, which
the verifier absorbs in its first message right after the sizes of the system.
`unpinnedGrammarFam T P key sys` is one grammar for all of them: round `0` admits the first
message of a batch under any commitment (`PinnedWalkFamily.Valid0`, the same first messages as
the pinned family), and every later round is read as `unpinnedGrammarWith T P key
(sys.withFixedCommit d)` reads it, for the commitment `d` that the first round carries.

## Main results

* `unpinnedGrammarFam_agrees`: the family grammar agrees (`PinnedWalkFamily.Agrees`) with the
  grammar of every member, so the coupling facts of the family grammar are those of the member
  (`PinnedWalkFamily.couplingFacts_of_agrees`).
* `unpinnedGrammarFam_walk`: the walk of the binary batch verifier (`unpinned_walk`) for every
  member, from the coupling facts of the family grammar.
* `unpinnedGrammarFam_props`: the three properties the coupling reads.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk PinnedWalkFamily

section Family

variable (T : FriTail) (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest)

open Classical in
/-- **The grammar of the batch verifier for the family `sys.withFixedCommit d`**: round `0` is
the first message of a batch of any member; the later rounds are read by the grammar of the
member whose commitment the first round carries. -/
noncomputable def unpinnedGrammarFam : Grammar where
  initBytes := (v6BatchInit key).input
  parse hist bytes :=
    if hist = [] then
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
      else none
    else (unpinnedGrammarWith T P key (sysOf sys hist)).parse hist bytes
  sched L := (unpinnedGrammarWith T P key (sysOf sys L)).sched L
  maxDigests := P.bounds.shards + 1

variable {T P sys}

theorem unpinnedGrammarFam_parse_cons (hist : List RawMsg) (hne : hist ≠ []) (b : ByteArray) :
    (unpinnedGrammarFam T P key sys).parse hist b =
      (unpinnedGrammarWith T P key (sysOf sys hist)).parse hist b := by
  show (if hist = [] then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem unpinnedGrammarFam_sched (L : List RawMsg) :
    (unpinnedGrammarFam T P key sys).sched L =
      (unpinnedGrammarWith T P key (sysOf sys L)).sched L :=
  rfl

open Classical in
theorem unpinnedGrammarFam_parse_nil_eq (b : ByteArray) :
    (unpinnedGrammarFam T P key sys).parse [] b =
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then some (Classical.choose h)
      else none := by
  show (if ([] : List RawMsg) = [] then (if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then
    some (Classical.choose h) else none) else
      (unpinnedGrammarWith T P key (sysOf sys [])).parse [] b) = _
  simp only [↓reduceIte]

theorem unpinnedGrammarFam_parse_nil_spec {b : ByteArray} {m : RawMsg}
    (h : (unpinnedGrammarFam T P key sys).parse [] b = some m) :
    Valid0 P sys m ∧ obs3ListBytes m = b := by
  rw [unpinnedGrammarFam_parse_nil_eq] at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem validU_nil_iff {sys' : System Goldilocks Digest} {m : RawMsg} :
    ValidU T P sys' [] m ↔
      ∃ pre, PreOk sys' P.bounds.toBounds pre ∧ m = batchFirstMessage sys' pre := by
  unfold ValidU
  simp only [List.length_nil, ↓reduceIte]

theorem unpinnedGrammarFam_parse_nil {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m : RawMsg} (h : Valid0 P sys m) :
    (unpinnedGrammarFam T P key sys).parse [] (obs3ListBytes m) = some m := by
  rw [unpinnedGrammarFam_parse_nil_eq]
  split
  · next hex =>
    exact congrArg some (valid0_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

/-- **The family grammar agrees with the grammar of every member** whose initial buffer is that
of the family. -/
theorem unpinnedGrammarFam_agrees {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input) (d : Digest) :
    Agrees (unpinnedGrammarFam T P key sys) (unpinnedGrammarWith T P key' (sys.withFixedCommit d)) := by
  refine ⟨hkey.symm, fun hs hp => ?_⟩
  cases hs with
  | nil =>
    refine ⟨fun j hj => absurd hj (by simp), fun k hk hk' => ?_⟩
    simp only [List.length_nil] at hk'
    omega
  | cons m0 rest =>
    obtain ⟨h0, -, -⟩ := hp 0 (by simp)
    simp only [List.take_zero, List.getElem_cons_zero] at h0
    obtain ⟨hv, -⟩ := unpinnedGrammarWith_parse_spec key' h0
    obtain ⟨pre, hpre, hm0⟩ := validU_nil_iff.mp hv
    have hv0 : Valid0 P sys m0 := ⟨d, valid_nil_iff.mpr ⟨pre, hpre, hm0⟩⟩
    have hsys : ∀ k, 0 < k → sysOf sys ((m0 :: rest).take k) = sys.withFixedCommit d := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      unfold sysOf
      rw [commitOf_of_head (pre := pre) (by rw [List.take_succ_cons]; exact hm0)]
    have hsch : ∀ k, 0 < k → (unpinnedGrammarFam T P key sys).sched ((m0 :: rest).take k) =
        (unpinnedGrammarWith T P key' (sys.withFixedCommit d)).sched ((m0 :: rest).take k) := by
      intro k hk
      rw [unpinnedGrammarFam_sched, hsys k hk]
      rfl
    refine ⟨fun j hj => ?_, fun k hk _ => hsch k hk⟩
    obtain ⟨h₁, h₂, h₃⟩ := hp j hj
    refine ⟨?_, h₂, by rw [hsch (j + 1) (Nat.succ_pos j)]; exact h₃⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [List.take_zero, List.getElem_cons_zero]
      exact unpinnedGrammarFam_parse_nil key hN hNp hv0
    · have hne : (m0 :: rest).take j ≠ [] := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons]
        exact List.cons_ne_nil _ _
      rw [unpinnedGrammarFam_parse_cons key _ hne, hsys j hj0]
      have e : (unpinnedGrammarWith T P key (sys.withFixedCommit d)).parse =
          (unpinnedGrammarWith T P key' (sys.withFixedCommit d)).parse := rfl
      rw [e]
      exact h₁

/-- `unpinnedGrammarFam_walk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem unpinnedGrammarFam_walkWith {qlog : Stark.Circuit Goldilocks → ℕ} {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarFam binaryTail P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk (sys.withFixedCommit d) b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) b = true) :
    verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) b = true :=
  unpinned_walkWith (qlog := qlog) (sys := sys.withFixedCommit d) hNp hfslots hslots s₀
    (couplingFacts_of_agrees .v6Batch l
      (unpinnedGrammarFam_agrees key (boundsLE_boundsMax sys P.bounds) hNp hkey d) hc)
    b hpreOk H₁ H₂ hstrict

/-- **The walk for the family grammar and every member of the family**: the binary batch verifier
of the member `sys.withFixedCommit d` that accepts with the log-strict challenger of a log whose
rounds carry the challenges of `f` for the family grammar accepts with the ideal challenger. -/
theorem unpinnedGrammarFam_walk {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarFam binaryTail P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk (sys.withFixedCommit d) b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) b = true) :
    verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init (sys.withFixedCommit d) b = true :=
  unpinnedGrammarFam_walkWith (qlog := Stark.quotientLog) (hkey := hkey) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (d := d) (hc := hc) (b := b) (hpreOk := hpreOk) (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict) (key := key)

variable (T P sys)

/-- The properties of the family grammar that the coupling of the transcript simulator reads. -/
theorem unpinnedGrammarFam_props :
    32 ≤ (unpinnedGrammarFam T P key sys).initBytes.size ∧
      (∀ hist b b' m, (unpinnedGrammarFam T P key sys).parse hist b = some m →
        (unpinnedGrammarFam T P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (unpinnedGrammarFam T P key sys).parse hist ByteArray.empty = none := by
  refine ⟨pinnedGrammar_initBytes_size P key sys, fun hist b b' m h h' => ?_, fun hist hne => ?_⟩
  · by_cases hnil : hist = []
    · subst hnil
      exact (unpinnedGrammarFam_parse_nil_spec key h).2.symm.trans
        (unpinnedGrammarFam_parse_nil_spec key h').2
    · rw [unpinnedGrammarFam_parse_cons key _ hnil] at h h'
      exact unpinnedGrammarWith_parse_inj key hist b b' m h h'
  · rw [unpinnedGrammarFam_parse_cons key _ hne]
    exact unpinnedGrammarWith_parse_empty key hist hne

theorem unpinnedGrammarFam_maxDigests :
    (unpinnedGrammarFam T P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

end Family

end Cryptix.CertiFRI.P3.UnpinnedWalk
