import CryptixProofs.CertiFRI.P3.SimCoupling

/-!
# The transcript simulator of the pinned byte-level check

`pinnedTranscriptSimulation_of`: `PinnedTranscriptSimulation` (`P3/ByteLinkPinned.lean`) holds,
with at most `G.maxDigests + 10` coordinate queries per byte-level query, for the simulator of
`P3/TranscriptSim.lean` with a grammar `G`, the byte-level bad event `HybridBad z₀` for the first
32 bytes `z₀` of `G.initBytes`, and the computation of the check given by `exists_faithful`, from
two statements:

* *coupling*: in the states the simulator reaches, without a bad entry in either log, the rounds
  of the byte-level log carry the challenges of every field-level oracle that agrees with a
  field-level log carrying the coordinate log (`ChainCoupling.CouplingFacts`);
* *walk*: if the rounds of the log carry the challenges of `f`, the pinned verifier that accepts
  with the log-strict challenger accepts with the ideal challenger of `f`, for any Merkle
  hashers.

The Merkle hashes are those of the ideal model for the merged oracle of the log and `f`
(`hashers_mergedOracle`), which agrees with the log, so acceptance on the log (`StrictAccepts`)
gives acceptance by the ideal pinned verifier.
-/

namespace Cryptix.CertiFRI.P3.PinnedSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteLinkPinned
open Cryptix.CertiFRI.P3.Wire

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The coupling statement for the grammar `G`.** -/
def Coupling (G : Grammar) (s₀ : Digest) (fslots slots : ℕ) [NeZero fslots] [NeZero slots] :
    Prop :=
  ∀ (l : Log ByteAns) (st : St fslots slots) (l' : CLog fslots slots)
    (L : Log (ByteLinkHybrid.IdealAns fslots slots 64))
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x),
    Reach DigestWords.digestWords .v6Batch G s₀ l st l' →
    CoordsOf (idealCoords fslots slots 64) L l' →
    ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) l →
    ¬ ByteLinkHybrid.SpongeBad s₀ L →
    (∀ x y, L.dlookup x = some y → f x = y) → CouplingFacts .v6Batch l G s₀ f

/-- `Walk`, with the shape check `shapeOkWith qlog`. -/
def WalkWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ)
    (P : Profile) (key : Key) (sys : System Goldilocks Digest) (G : Grammar) (s₀ : Digest)
    (fslots slots : ℕ) : Prop :=
  ∀ (l : Log ByteAns) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x),
    CouplingFacts .v6Batch l G s₀ f → ∀ pb : PinnedBatch,
      P.pinnedPreambleChecks sys pb.batch = true →
      ∀ (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest),
        verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
          (some (v6BatchInit key)) sys pb = true →
        verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
          (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
          UStateTensor.init sys pb = true

/-- **The walk statement for the grammar `G` and the binary pinned verifier.** -/
def Walk (P : Profile) (key : Key) (sys : System Goldilocks Digest) (G : Grammar) (s₀ : Digest)
    (fslots slots : ℕ) : Prop :=
  ∀ (l : Log ByteAns) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x),
    CouplingFacts .v6Batch l G s₀ f → ∀ pb : PinnedBatch,
      P.pinnedPreambleChecks sys pb.batch = true →
      ∀ (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest),
        verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
          (some (v6BatchInit key)) sys pb = true →
        verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂)
          (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
          UStateTensor.init sys pb = true

/-- `pinnedTranscriptSimulation_of`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedTranscriptSimulation_ofWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) {G : Grammar} {s₀ : Digest}
    (hcoup : Coupling G s₀ fslots slots) (hwalk : WalkWith qlog P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulationWith qlog P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (G.maxDigests + 10) := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulWith (qlog := qlog) P key sys
  refine ⟨verifyM, StrictAcceptsWith qlog P key sys, prefixDigest G.initBytes, hv, hfaith,
    ⟨simulator DigestWords.digestWords .v6Batch G s₀ (prefixDigest G.initBytes) _ _ ?_⟩⟩
  intro l st l' L pb hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  unfold batchPinnedPrunedSpongeAcceptsWith
  rw [hma]
  exact hwalk l f (hcoup l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

/-- **`PinnedTranscriptSimulation` from the coupling and the walk.** -/
theorem pinnedTranscriptSimulation_of {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) {G : Grammar} {s₀ : Digest}
    (hcoup : Coupling G s₀ fslots slots) (hwalk : Walk P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulation P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (G.maxDigests + 10) :=
  pinnedTranscriptSimulation_ofWith (qlog := Stark.quotientLog) (hma := hma) (hcoup := hcoup)
    (hwalk := hwalk) ..

/-- **The coupling statement holds** for every grammar whose initial bytes hold a digest, that
reads each message from one byte string only, and that reads no round after the first from no
bytes. -/
theorem coupling_of {G : Grammar} {s₀ : Digest} (hinit : 32 ≤ G.initBytes.size)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none) :
    Coupling G s₀ fslots slots :=
  fun _ _ _ _ _ hr hco hb hb' hf =>
    SimCoupling.couplingFacts_of_reach .v6Batch G s₀ hinit hinj hne hr hco hb hb' hf

end Cryptix.CertiFRI.P3.PinnedSim
