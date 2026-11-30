import CertiFri.Stark.Verifier
import CertiFriP3.Wire
import CertiFriP3.DomainSep

/-!
# The byte-level verifier of a profile

`Profile.verifyBytes P vkBytes claimsBytes proofBytes` decides whether a batch
proof, given as bytes, proves the public claims given as bytes for the
verifying key given as bytes, under the parameters a profile `P` fixes. It
decodes the three inputs (`CertiFriP3/Wire.lean`), checks the key against the
profile and the batch against the profile's size bounds, runs the STARK
verifier of this library (`Stark.verifyBatchTensor`, or
`Stark.verifyBatchTensorMultiArity` for folding arities above two) with the
concrete primitives of multi-stark `v6`, and compares the claims the verified
batch carries with the expected ones.

## The primitives

The commitments are BLAKE3 Merkle trees with Plonky3's pruned multi-proofs
(`prunedMmcs`) and the `v6` batch domain separation (`baseHasherSep .v6Batch`,
`ext3HasherSep .v6Batch`); the challenger is `challenger3V6Batch`. The
challenger starts from multi-stark's `v6` seed (`build_v6_challenger_seed`:
the protocol tag, the extension, the FRI batching and the seven parameters of
the key) and then absorbs the extension degree, the modulus tag and the digest
of the circuits (`System::observe_shape`, the part before the circuit count),
which is `v6BatchInit`. The rest of the shape is absorbed by the verifier
itself (`Stark.shapeMessage`).

## The statement a proof is bound to

A batch carries its claims in its shard headers. The verifier checks the batch
against the claims it carries; the comparison with the expected claims, in
shard order, is what makes acceptance a statement about the expected claims.
The decoders of the key and of the claims therefore fix the statement, and are
specified by round trips (`Proofs/CertiFriProofs/P3/WireRoundTrip.lean`). A
wrong decoding of the proof can only make the verifier reject.

## What is not checked here

The messages of a batch are not compared with anything: which messages are
admissible is the application's policy, as in multi-stark. Neither are
application limits beyond the profile's bounds.
-/

namespace CertiFri.P3

open CertiFri CertiFri.Stark CertiFri.P3.Wire

/-- Bounds on the sizes of what a batch prover sends: the number of shards,
the number of public claims of a shard, the number of messages of a batch, and
the length of a claim or of a message. The soundness theorems of the proofs
package are stated for batches within such bounds (`Bounds`,
`BatchCoveredPruned`). -/
structure BatchBounds where
  /-- The largest number of shards. -/
  shards : Nat
  /-- The largest number of public claims of one shard. -/
  claims : Nat
  /-- The largest number of messages of a batch. -/
  messages : Nat
  /-- The largest length of a claim or of a message. -/
  len : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **A verification profile**: the parameters a deployment fixes for every
proof it accepts.

* `fri`: the FRI parameters. A key is accepted only if it has exactly these.
  Its `maxLogArity` is the folding arity: `1` (or `0`) folds by two, more
  selects the multi-arity verifier (`multiArity`).
* `bounds`: the largest batch accepted; a larger one is rejected before it is
  verified.
* `L`: the list size of the proximity regime the soundness of the profile is
  stated in; `1` for unique decoding. The verifier does not read it.
* `zk`: whether proofs are made with the hiding (zero-knowledge) commitment
  scheme. -/
structure Profile where
  /-- The FRI parameters of every accepted key. -/
  fri : FriParams
  /-- The size bounds of every accepted batch. -/
  bounds : BatchBounds
  /-- The list size of the proximity regime of the soundness statement. -/
  L : Nat
  /-- Whether proofs are hiding. -/
  zk : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether a profile folds by more than two in some round. -/
def Profile.multiArity (P : Profile) : Bool := decide (1 < P.fri.maxLogArity)

/-- **The batch is within the bounds**: at most `B.shards` headers, each with
at most `B.claims` claims of length at most `B.len`, and at most `B.messages`
messages of length at most `B.len`. -/
def batchCoveredOk {F EF D InputProof CommitProof : Type} (B : BatchBounds)
    (b : BatchProof F EF D InputProof CommitProof) : Bool :=
  decide (b.preamble.headers.size ≤ B.shards)
    && b.preamble.headers.all (fun h =>
      decide (h.claims.size ≤ B.claims) && h.claims.all (fun c => decide (c.size ≤ B.len)))
    && decide (b.preamble.messages.size ≤ B.messages)
    && b.preamble.messages.all (fun m => decide (m.args.size ≤ B.len))

theorem batchCoveredOk_sound {F EF D InputProof CommitProof : Type} {B : BatchBounds}
    {b : BatchProof F EF D InputProof CommitProof} (h : batchCoveredOk B b = true) :
    b.preamble.headers.size ≤ B.shards
      ∧ (∀ hd ∈ b.preamble.headers, hd.claims.size ≤ B.claims ∧ ∀ c ∈ hd.claims, c.size ≤ B.len)
      ∧ b.preamble.messages.size ≤ B.messages
      ∧ ∀ m ∈ b.preamble.messages, m.args.size ≤ B.len := by
  simp only [batchCoveredOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at h
  obtain ⟨⟨⟨hs, hh⟩, hm⟩, hl⟩ := h
  exact ⟨hs, hh, hm, hl⟩

/-- The bytes multi-stark's `v6` challenger starts from
(`build_v6_challenger_seed`): the tag `multi-stark/v6`, then as `u64`s the
extension degree `3`, the modulus tag `2` (cubic trinomial) and its parameter
`0`, the FRI batching tag `1` (tensor), and the seven parameters of the key. -/
def v6Seed (p : KeyParams) : ByteArray :=
  "multi-stark/v6".toUTF8 ++
    ⟨(encU64 3 ++ encU64 2 ++ encU64 0 ++ encU64 1 ++ encU64 p.logBlowup ++ encU64 p.capHeight
      ++ encU64 p.logFinalPolyLen ++ encU64 p.maxLogArity ++ encU64 p.numQueries
      ++ encU64 p.commitPowBits ++ encU64 p.queryPowBits).toArray⟩

/-- The state of the `v6` batch challenger when the verifier starts: the seed,
then the extension degree, the modulus tag and the digest of the circuits. -/
def v6BatchInit (k : Key) : ChallengerState :=
  challenger3V6Batch.observeAll (ChallengerState.new (v6Seed k.params))
    [observeNat 3, observeNat 2, .digest k.vkDigest]

/-- The commitment scheme of the traces: BLAKE3 Merkle trees over Goldilocks
rows, pruned multi-proofs, `v6` batch domain separation. -/
def v6InputMmcs : Mmcs Goldilocks Digest := prunedMmcs (baseHasherSep .v6Batch)

/-- The commitment scheme of the folded codewords: BLAKE3 Merkle trees over
rows of the cubic extension, pruned multi-proofs, `v6` batch domain
separation. -/
def v6FriMmcs : Mmcs GoldilocksExt3 Digest := prunedMmcs (ext3HasherSep .v6Batch)

/-- The claims a batch carries: those of its headers, in shard order. -/
def batchClaims (b : Batch) : Array (Array Goldilocks) :=
  b.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[]

/-- The STARK verifier of the profile on a decoded batch, from the challenger
state `init`: `Stark.verifyBatchTensorMultiArity` if the profile folds by more
than two, `Stark.verifyBatchTensor` otherwise. -/
def Profile.verifyBatch (P : Profile) (init : ChallengerState) (sys : System Goldilocks Digest)
    (b : Batch) : Bool :=
  if P.multiArity then
    verifyBatchTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch init sys b
  else
    verifyBatchTensor v6InputMmcs v6FriMmcs challenger3V6Batch init sys b

/-- **The byte-level verifier of a profile.** Accept `proofBytes` as a batch
proof of the claims `claimsBytes` for the key `vkBytes`. In order:

1. a hiding profile is rejected: proofs made with the hiding commitment
   scheme carry a randomizer matrix and twice as many quotient chunks per
   circuit, a shape no verifier of this library accepts;
2. the key decodes and passes its checks (`decodeKey`), describes a system
   (`Key.toSystem`), and has the profile's FRI parameters;
3. the expected claims and the batch decode (`decodeClaims`, `decodeBatch`);
4. the batch is within the profile's bounds (`batchCoveredOk`);
5. the STARK verifier accepts the batch (`Profile.verifyBatch`), from the
   `v6` initial state of the key (`v6BatchInit`);
6. the claims the batch carries are the expected claims. -/
def Profile.verifyBytes (P : Profile) (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  if P.zk then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeBatch proofBytes with
          | some expected, some b =>
            batchCoveredOk P.bounds b
              && P.verifyBatch (v6BatchInit key) sys b
              && decide (batchClaims b = expected)
          | _, _ => false

/-- **What acceptance means**, unfolded: the profile is not hiding, the three
inputs decode, the key has the profile's FRI parameters, the batch is within
the bounds, the STARK verifier accepts it, and it carries the expected
claims. -/
theorem Profile.verifyBytes_eq_true {P : Profile} {vkBytes claimsBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeBatch proofBytes = some b
        ∧ batchCoveredOk P.bounds b = true
        ∧ P.verifyBatch (v6BatchInit key) sys b = true
        ∧ batchClaims b = expected := by
  unfold Profile.verifyBytes at h
  cases hzk : P.zk
  · simp only [hzk, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases hk : decodeKey vkBytes with
    | none => simp only [hk] at h; exact absurd h Bool.false_ne_true
    | some key =>
      simp only [hk] at h
      cases hs : key.toSystem with
      | none => simp only [hs] at h; exact absurd h Bool.false_ne_true
      | some sys =>
        simp only [hs] at h
        by_cases hf : sys.fri = P.fri
        · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte] at h
          cases hc : decodeClaims claimsBytes with
          | none => simp only [hc] at h; exact absurd h Bool.false_ne_true
          | some expected =>
            cases hb : decodeBatch proofBytes with
            | none => simp only [hc, hb] at h; exact absurd h Bool.false_ne_true
            | some b =>
              simp only [hc, hb, Bool.and_eq_true, decide_eq_true_eq] at h
              exact ⟨key, sys, expected, b, rfl, hs, hf, rfl, rfl, h.1.1, h.1.2, h.2⟩
        · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
          exact absurd h Bool.false_ne_true
  · simp only [hzk, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true

/-- A hiding profile accepts nothing. -/
theorem Profile.verifyBytes_zk {P : Profile} (hzk : P.zk = true)
    (vkBytes claimsBytes proofBytes : ByteArray) :
    P.verifyBytes vkBytes claimsBytes proofBytes = false := by
  unfold Profile.verifyBytes
  simp only [hzk, ↓reduceIte]

end CertiFri.P3
