import Cryptix.CertiFRI.P3.WireZk
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-!
# Round trips of the hiding key and hiding batch codecs

The decoders of `Cryptix/CertiFRI/P3/WireZk.lean` read back what their encoders write:

* `decodeZkKey_encodeZkKey`: `decodeZkKey (encodeZkKey k) = some k` for every
  hiding key whose fields fit their wire widths (`ZkKey.WireOk`) and that
  passes the checks of a hiding key (`ZkKey.check`).
* `decodeZkBatch_encodeZkBatch`: `decodeZkBatch (encodeZkBatch b) = some b`
  for every hiding batch proof whose lengths fit a `u64` and whose log trace
  heights and folding arities fit a byte (`ZkBatchWireOk`).

The generic parts of the batch codec are proved once for any decoder of the
Merkle multi-proofs that inverts its encoder (`batchWith_inverts`), as in
`P3/WireRoundTrip.lean`, through lemmas `Inverts p enc ok`.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

variable {α P : Type}

/-! ## Sequences -/

/-- A sequence fits the wire format: its length fits a `u64` and each element
satisfies `ok`. -/
def VecOk (ok : α → Prop) (xs : Array α) : Prop :=
  xs.size < 18446744073709551616 ∧ ∀ x ∈ xs, ok x

theorem vec_inverts' {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) : Inverts (vec p) (encVec enc) (VecOk ok) :=
  vec_inverts hp

/-- Values with no wire condition. -/
def AnyOk (_ : α) : Prop := True

/-- Opened values by matrix (or query), point (or matrix) and column. -/
def RoundOk : Array (Array (Array α)) → Prop := VecOk (VecOk (VecOk AnyOk))

theorem bool_inverts : Inverts bool encBool AnyOk := by
  intro b _ rest
  cases b
  · simp only [bool, encBool, Bool.false_eq_true, ↓reduceIte,
      bind_enc u8_inverts (show (0 : Nat) < 256 by decide)]
    rfl
  · simp only [bool, encBool, ↓reduceIte, Nat.one_ne_zero,
      bind_enc u8_inverts (show (1 : Nat) < 256 by decide)]
    rfl

theorem cap1_inverts : Inverts cap1 encCap1 AnyOk := by
  intro d _ rest
  simp only [cap1, encCap1, List.append_assoc,
    bind_enc u64_inverts (show (1 : Nat) < 18446744073709551616 by decide), ↓reduceIte]
  exact digest_inverts d trivial rest

theorem openedRound_inverts : Inverts openedRound encOpenedRound RoundOk :=
  vec_inverts' (vec_inverts' (vec_inverts' ext3_inverts))

theorem feltRound_inverts :
    Inverts (vec (vec (vec felt))) (encVec (encVec (encVec encFelt))) RoundOk :=
  vec_inverts' (vec_inverts' (vec_inverts' felt_inverts))

theorem option_none_enc (p : Decoder α) (rest : List UInt8) :
    option p (encU8 0 ++ rest) = some (none, rest) := by
  simp only [option, bind_enc u8_inverts (show (0 : Nat) < 256 by decide), ↓reduceIte]
  rfl

theorem option_some_enc {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) {x : α} (hx : ok x) (rest : List UInt8) :
    option p (encU8 1 ++ (enc x ++ rest)) = some (some x, rest) := by
  simp only [option, bind_enc u8_inverts (show (1 : Nat) < 256 by decide), Nat.one_ne_zero,
    ↓reduceIte, bind_enc hp hx]
  rfl

theorem preprocessedRound_inverts : Inverts preprocessedRound encPreprocessedRound RoundOk := by
  intro r h rest
  unfold preprocessedRound
  by_cases he : r.isEmpty
  · have hr : r = #[] := by simpa using he
    subst hr
    simp only [encPreprocessedRound, he, ↓reduceIte]
    rw [bind_apply, option_none_enc]
    rfl
  · simp only [encPreprocessedRound, he, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [bind_apply, option_some_enc openedRound_inverts h]
    have hs : r.size ≠ 0 := fun h0 => he (Array.isEmpty_iff_size_eq_zero.mpr h0)
    simp only [hs, ↓reduceIte]
    rfl

/-! ## Salts and hiding multi-proofs -/

theorem salt_inverts : Inverts salt encSalt AnyOk := by
  intro s _ rest
  have hlen : s.bytes.toList.length = DomainSep.saltLen := Vector.length_toList
  unfold salt encSalt
  split
  case isFalse h => exact absurd (by simp [hlen]) h
  simp only [List.take_left' hlen, List.drop_left' hlen, Option.some.injEq, Prod.mk.injEq,
    and_true]
  rcases s with ⟨v⟩
  simp only [DomainSep.Salt.mk.injEq]
  ext i hi
  simp

/-- A pruned Merkle proof fits the wire format: its number of digests fits a
`u64`. -/
def PrunedPathsWireOk (p : PrunedPaths Digest) : Prop := VecOk AnyOk p.siblingHashes

theorem prunedPaths_inverts : Inverts prunedPaths encPrunedPaths PrunedPathsWireOk := by
  intro p h rest
  simp only [prunedPaths, encPrunedPaths, bind_enc (vec_inverts' digest_inverts) h]
  rfl

/-- A hiding multi-proof fits the wire format: the number of salt groups, of
salts of each group and of digests fit a `u64`. -/
def HidingPathsWireOk (h : HidingPaths) : Prop :=
  VecOk (VecOk AnyOk) h.salts ∧ PrunedPathsWireOk h.pruned

theorem hidingPaths_inverts : Inverts hidingPaths encHidingPaths HidingPathsWireOk := by
  intro h hw rest
  simp only [hidingPaths, encHidingPaths, List.append_assoc,
    bind_enc (vec_inverts' (vec_inverts' salt_inverts)) hw.1,
    bind_enc prunedPaths_inverts hw.2]
  rfl

/-! ## Batch proofs over any multi-proof -/

section Generic

variable {proof : Decoder P} {enc : P → List UInt8} {ok : P → Prop}

/-- The openings of one input commitment fit the wire format. -/
def BatchOpeningWireOk (ok : P → Prop) (o : BatchOpening Goldilocks P) : Prop :=
  RoundOk o.openedValues ∧ ok o.openingProof

theorem batchOpeningWith_inverts (hp : Inverts proof enc ok) :
    Inverts (batchOpeningWith proof) (encBatchOpeningWith enc) (BatchOpeningWireOk ok) := by
  intro o h rest
  simp only [batchOpeningWith, encBatchOpeningWith, List.append_assoc,
    bind_enc feltRound_inverts h.1, bind_enc hp h.2]
  rfl

/-- The openings of one folding round fit the wire format: the arity fits a
byte. -/
def CommitPhaseStepWireOk (ok : P → Prop) (s : CommitPhaseStep GoldilocksExt3 P) : Prop :=
  s.logArity < 256 ∧ VecOk (VecOk AnyOk) s.siblingValues ∧ ok s.openingProof

theorem commitPhaseStepWith_inverts (hp : Inverts proof enc ok) :
    Inverts (commitPhaseStepWith proof) (encCommitPhaseStepWith enc)
      (CommitPhaseStepWireOk ok) := by
  intro s h rest
  simp only [commitPhaseStepWith, encCommitPhaseStepWith, List.append_assoc,
    bind_enc u8_inverts h.1, bind_enc (vec_inverts' (vec_inverts' ext3_inverts)) h.2.1,
    bind_enc hp h.2.2]
  rfl

/-- An opening proof fits the wire format. -/
structure FriProofWireOk (ok : P → Prop) (f : FriProof Goldilocks GoldilocksExt3 Digest P P) :
    Prop where
  commits : VecOk AnyOk f.commitPhaseCommits
  commitPow : VecOk AnyOk f.commitPowWitnesses
  inputs : VecOk (BatchOpeningWireOk ok) f.inputOpenings
  rounds : VecOk (CommitPhaseStepWireOk ok) f.commitPhaseOpenings
  finalPoly : VecOk AnyOk f.finalPoly

theorem friProofWith_inverts (hp : Inverts proof enc ok) :
    Inverts (friProofWith proof) (encFriProofWith enc) (FriProofWireOk ok) := by
  intro f h rest
  simp only [friProofWith, encFriProofWith, List.append_assoc,
    bind_enc (vec_inverts' cap1_inverts) h.commits,
    bind_enc (vec_inverts' felt_inverts) h.commitPow,
    bind_enc (vec_inverts' (batchOpeningWith_inverts hp)) h.inputs,
    bind_enc (vec_inverts' (commitPhaseStepWith_inverts hp)) h.rounds,
    bind_enc (vec_inverts' ext3_inverts) h.finalPoly, bind_enc felt_inverts trivial]
  rfl

/-- A shard proof fits the wire format: its lengths fit a `u64` and its log
trace heights a byte. -/
structure ShardProofWireOk (ok : P → Prop) (p : Proof Goldilocks GoldilocksExt3 Digest P P) :
    Prop where
  active : VecOk AnyOk p.active
  accumulators : VecOk AnyOk p.intermediateAccumulators
  logDegrees : VecOk (· < 256) p.logDegrees
  openingProof : FriProofWireOk ok p.openingProof
  quotient : RoundOk p.quotientOpened
  preprocessed : RoundOk p.preprocessedOpened
  stage1 : RoundOk p.stage1Opened
  stage2 : RoundOk p.stage2Opened

theorem shardProofWith_inverts (hp : Inverts proof enc ok) :
    Inverts (shardProofWith proof) (encShardProofWith enc) (ShardProofWireOk ok) := by
  intro p h rest
  simp only [shardProofWith, encShardProofWith, List.append_assoc,
    bind_enc (vec_inverts' bool_inverts) h.active, bind_enc cap1_inverts trivial,
    bind_enc (vec_inverts' ext3_inverts) h.accumulators,
    bind_enc (vec_inverts' u8_inverts) h.logDegrees,
    bind_enc (friProofWith_inverts hp) h.openingProof,
    bind_enc openedRound_inverts h.quotient,
    bind_enc preprocessedRound_inverts h.preprocessed,
    bind_enc openedRound_inverts h.stage1, bind_enc openedRound_inverts h.stage2]
  rfl

end Generic

/-- A shard header fits the wire format. -/
def ShardHeaderWireOk (h : ShardHeader Goldilocks Digest) : Prop :=
  VecOk AnyOk h.active ∧ VecOk (· < 256) h.logDegrees ∧ VecOk (VecOk AnyOk) h.claims

theorem shardHeader_inverts : Inverts shardHeader encShardHeader ShardHeaderWireOk := by
  intro h hw rest
  simp only [shardHeader, encShardHeader, List.append_assoc,
    bind_enc (vec_inverts' bool_inverts) hw.1, bind_enc cap1_inverts trivial,
    bind_enc (vec_inverts' u8_inverts) hw.2.1,
    bind_enc (vec_inverts' (vec_inverts' felt_inverts)) hw.2.2]
  rfl

/-- A batch proof fits the wire format. -/
def BatchWireOk (ok : P → Prop) (b : BatchProof Goldilocks GoldilocksExt3 Digest P P) : Prop :=
  VecOk ShardHeaderWireOk b.preamble.headers ∧ VecOk MessageWireOk b.preamble.messages
    ∧ VecOk (ShardProofWireOk ok) b.proofs

theorem batchWith_inverts {proof : Decoder P} {enc : P → List UInt8} {ok : P → Prop}
    (hp : Inverts proof enc ok) : Inverts (batchWith proof) (encBatchWith enc) (BatchWireOk ok) := by
  intro b h rest
  simp only [batchWith, encBatchWith, List.append_assoc,
    bind_enc (vec_inverts' shardHeader_inverts) h.1,
    bind_enc (vec_inverts' batchMessage_inverts) h.2.1,
    bind_enc (vec_inverts' (shardProofWith_inverts hp)) h.2.2]
  rfl

/-! ## Hiding batch proofs -/

/-- A hiding batch proof fits the wire format: every length fits a `u64`, and
every log trace height and folding arity a byte. -/
def ZkBatchWireOk (b : ZkBatch) : Prop := BatchWireOk HidingPathsWireOk b

theorem zkBatch_inverts : Inverts zkBatch encZkBatch ZkBatchWireOk :=
  batchWith_inverts hidingPaths_inverts

/-- **The hiding batch decoder reads back the hiding batch encoder.** -/
theorem decodeZkBatch_encodeZkBatch (b : ZkBatch) (h : ZkBatchWireOk b) :
    decodeZkBatch (encodeZkBatch b) = some b :=
  run_mk (zkBatch_inverts b h [])

/-! ## Hiding keys -/

/-- A hiding key fits the wire format: the key fits it, the randomizer width
and the least log trace height fit a `u16`. -/
structure ZkKey.WireOk (k : ZkKey) : Prop where
  key : k.key.WireOk
  randomizerWidth : k.randomizerWidth < 65536
  minLogDegree : k.minLogDegree < 65536

theorem zkKeyParams_inverts :
    Inverts zkKeyParams (fun x => encZkKeyParams x.1 x.2.1 x.2.2)
      (fun x => x.1.WireOk ∧ x.2.1 < 65536 ∧ x.2.2 < 65536 ∧ x.1.stage1Pinning = false) := by
  intro x h rest
  obtain ⟨⟨lb, cap, lf, la, nq, cp, qp, pin⟩, w, m⟩ := x
  obtain ⟨hp, hw, hm, hpin⟩ := h
  simp only at hpin
  subst hpin
  simp only [zkKeyParams, encZkKeyParams, List.append_assoc,
    bind_enc u16_inverts hp.logBlowup, bind_enc u16_inverts hp.capHeight,
    bind_enc u16_inverts hp.logFinalPolyLen, bind_enc u16_inverts hp.maxLogArity,
    bind_enc u16_inverts hp.numQueries, bind_enc u16_inverts hp.commitPowBits,
    bind_enc u16_inverts hp.queryPowBits, bind_enc u16_inverts hw, bind_enc u16_inverts hm]
  rfl

theorem zkKey_inverts :
    Inverts zkKey encZkKey (fun k => k.WireOk ∧ k.key.params.stage1Pinning = false) := by
  intro k ⟨h, hpin⟩ rest
  have hidx : ∀ o ∈ k.key.preprocessedIndices, ∀ i, o = some i → i < 65535 := by
    intro o ho i hi
    subst hi
    exact h.key.indices i ho
  have hpar := zkKeyParams_inverts (k.key.params, k.randomizerWidth, k.minLogDegree)
    ⟨h.key.params, h.randomizerWidth, h.minLogDegree, hpin⟩
  simp only [zkKey, encZkKey, List.append_assoc,
    bind_enc u16_inverts (show (6 : Nat) < 65536 by decide),
    bind_enc u16_inverts (show (3 : Nat) < 65536 by decide),
    bind_enc u16_inverts (show (1 : Nat) < 65536 by decide),
    beq_self_eq_true, ensure_true_bind, bind_enc digest_inverts trivial]
  rw [bind_apply, hpar]
  simp only [bind_enc u16_inverts h.key.circuits_size,
    bind_many keyCircuit_inverts h.key.circuits rfl,
    bind_enc keyCommit_inverts h.key.commit,
    bind_many prepIndex_inverts hidx h.key.indices_size.symm]
  rfl

theorem ZkKey.stage1Pinning_of_check {k : ZkKey} (hc : k.check = true) :
    k.key.params.stage1Pinning = false := by
  unfold ZkKey.check ZkKey.paramsOk at hc
  cases h : k.key.params.stage1Pinning
  · rfl
  · simp [h] at hc

/-- **The hiding key decoder reads back the hiding key encoder**, for a key that
fits the wire format and passes the checks of a hiding key. -/
theorem decodeZkKey_encodeZkKey (k : ZkKey) (hw : k.WireOk) (hc : k.check = true) :
    decodeZkKey (encodeZkKey k) = some k := by
  simp only [decodeZkKey, encodeZkKey,
    run_mk (zkKey_inverts k ⟨hw, ZkKey.stage1Pinning_of_check hc⟩ []), hc, ↓reduceIte]

end Cryptix.CertiFRI.P3.Wire
