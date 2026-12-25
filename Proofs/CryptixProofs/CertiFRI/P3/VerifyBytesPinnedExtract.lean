import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtract

/-!
# Straight-line extraction for the pinned byte-level verifier with a generated key

`P3/GoldilocksExt3PinnedExtract.lean` proves knowledge soundness of the field-level pinned
verifier for a generated key, with an extractor that reads the field-level log
(`extractPinnedFixed`). This file defines the byte-level extractor; knowledge soundness of the
byte-level verifier with it is `verifyBytesPinned_knowledge_v6_569_keyed_checked`
(`P3/VerifyBytesPinnedExtractKeyed.lean`).

## The byte-level extractor

`extractBytes k₀ sys θ l d proofBytes` reads the byte-level log `l` of the experiment of
`verifyBytesPinned_soundness_v6_569_keyed_checked` (key generation, the adversary, the byte-level
check), the digest `d` of the generated key (the commitment the key bytes carry) and the proof
bytes. Nothing else: no rewinding, no answer outside `l`.

* **Words**: the byte-level Merkle entries of `l` (a leaf hash of a row of Goldilocks elements,
  or a node hash of two digests: `TranscriptSim.merkleQ`), read as the Merkle entries of the
  field-level oracle with the same answers (`merkleLogOf`); the committed rows under a root are
  those its openings show (`spongeCommittedRow`).
* **Challenges**: `z₀`, `β`, `γ` as the log-strict byte-level challenger samples them
  (`byteChals`: `ByteFaithful.strictLog`, every transcript hash read from `l`, from the `v6`
  initial state of the key `keyWith k₀ d`). This is a function of `l` and the proof bytes, and it
  is computable from them; an accepting run of the byte-level check samples these values
  (`ByteFaithful.exists_faithful`).
* **Selection**: `pinnedSelect` (`Exec/Stark/ExtractPinned.lean`) with these words and
  challenges: per pair (shard, active circuit), a member of the Johnson ball at agreement `θ`
  whose stage-1 coordinates take the pinned values of the proof at `z₀` and whose columns satisfy
  the constraints at `β`, `γ`.

## Results

* `merkleLogOf`, `byteChals`, `extractBytes`: the byte-level extractor.
* `not_statementWitness_of_not_batchStatementHolds`: the soundness event is contained in the
  knowledge event, for every extractor.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful PinnedWalk VerifyBytesPinnedKeyed
open Polynomial

/-! ## The byte-level extractor -/

/-- The Merkle entries of a byte-level log, as entries of the field-level oracle: a leaf hash of
a row as the hash query of the row in the model, a node hash as the node query, with the same
answer. Other entries are dropped. -/
noncomputable def merkleLogOf {fslots slots : ℕ} (l : Log ByteAns) :
    Log (IdealAns fslots slots 64) :=
  l.filterMap fun e => (TranscriptSim.merkleQ .v6Batch e.1).map fun q =>
    (⟨.other q, e.2⟩ : Sigma (IdealAns fslots slots 64))

/-- **The challenges `z₀`, `β`, `γ` read off a byte-level log** by the log-strict challenger of
the `v6` transcript, for the key `keyWith k₀ d` and the pinned batch `pb`. -/
noncomputable def byteChals (k₀ : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (d : Digest) (pb : PinnedBatch) : GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3 :=
  ((z0Of (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
      pb.batch.preamble).1,
    (lcOf (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
      pb.batch.preamble pb.pinned).1,
    (lcOf (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
      pb.batch.preamble pb.pinned).2.1)

/-- **The byte-level extractor**: from the byte-level log `l`, the digest `d` of the generated key
and the proof bytes, one tuple of polynomials per pair (shard, active circuit), selected in the
Johnson ball at agreement `θ` under the committed rows of the Merkle entries of `l`, by the values
pinned at `z₀` and by the constraints at `β`, `γ`, for the challenges read off `l`. -/
noncomputable def extractBytes (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (proofBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  pinnedSelect starkModel (sys.withFixedCommit d)
    (starkModel.baseRows
      (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
    θ (pinnedBatchOf proofBytes).batch.proofs (pinnedBatchOf proofBytes).pinned
    (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).1
    (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).2.1
    (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).2.2
    (pinnedBatchOf proofBytes).batch.preamble

/-! ## Soundness and knowledge soundness -/

/-- The event of soundness is contained in the event of knowledge soundness, for every extracted
family: a family that witnesses the statement makes it hold. -/
theorem not_statementWitness_of_not_batchStatementHolds {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    (h : ¬ BatchStatementHolds starkModel sys T B pre)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X]) :
    ¬ StatementWitness starkModel sys T B pre w :=
  fun hw => h ⟨w, hw⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract
