import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.Stark.Statement
import Cryptix.CertiFRI.Stark.Verifier
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.DomainSep

/-!
# The byte-level verifier of a profile

`Profile.verifyBytes P vkBytes claimsBytes proofBytes` decides whether a batch
proof, given as bytes, proves the public claims given as bytes for the
verifying key given as bytes, under the parameters a profile `P`
(`Cryptix/CertiFRI/Stark/Admissible.lean`) fixes. It decodes the three inputs
(`Cryptix/CertiFRI/P3/Wire.lean`), checks the key against the profile and the batch
against the profile's size bounds, runs the STARK verifier of this library
(`Stark.verifyBatchTensor`, or `Stark.verifyBatchTensorMultiArity` for folding
arities above two) with the concrete primitives of multi-stark `v6`, and
compares the claims the verified batch carries with the expected ones.

## The primitives

The commitments are BLAKE3 Merkle trees with Plonky3's pruned multi-proofs
(`prunedMmcs`) and the `v6` batch domain separation (`baseHasherSep .v6Batch`,
`ext3HasherSep .v6Batch`); the challenger is `challenger3V6Batch`. The
challenger starts from multi-stark's `v6` seed (`build_v6_challenger_seed`:
the protocol tag, the extension, the FRI batching, the seven parameters of
the key and, for a key with stage-1 pinning, the pinning tag) and then absorbs
the extension degree, the modulus tag and the digest of the circuits
(`System::observe_shape`, the part before the circuit count), which is
`v6BatchInit`. The rest of the shape is absorbed by the verifier itself
(`Stark.shapeMessage`).

## Stage-1 pinning

A profile with `stage1Pinning` is verified by `Profile.verifyBytesPinned`:
the key must carry the pinning flag (`Key.toPinnedSystem`), the proof is
decoded with its claimed values at `z₀` (`decodeBatchPinned`), its headers
must be within the row budgets of the profile (`Admissible.rowBudgetOk`, in
`Profile.pinnedPreambleChecks`), and the STARK verifier is `Stark.verifyBatchTensorPinned` or
`Stark.verifyBatchTensorMultiArityPinned` (`Cryptix/CertiFRI/Stark/Pinned.lean`).
`Profile.verifyBytes` rejects every pinned profile (`Profile.preambleOk`) and
every key with the flag (`Key.toSystem`); `Profile.verifyBytesAny` selects
between the two by the profile's flag.

## The statement a proof is bound to

A batch carries its claims in its shard headers and its messages in its
preamble; both enter the lookup sum the verifier checks. The verifier checks
the batch against the claims and messages it carries; the comparison with the
expected claims, in shard order, and with the expected messages, in order, is
what makes acceptance a statement about the expected claims and messages. The
decoders of the key, of the claims and of the messages therefore fix the
statement, and are specified by round trips
(`Proofs/CryptixProofs/CertiFRI/P3/WireRoundTrip.lean`). A wrong decoding of the proof
can only make the verifier reject.

The messages are the caller's: which messages are admissible is the
application's policy, as in multi-stark (for ix, `validate_preamble`). A
caller that learns them from the proof (`Wire.pinnedBatchMessagesOf`) applies
its policy to them before passing them in; acceptance then states balance
against exactly those messages.

## What is not checked here

Application limits beyond the profile's bounds, except, when the profile asks
for it, that no shard leaves a circuit with a fixed trace inactive
(`Profile.rejectInactivePreprocessed`).
-/

namespace Cryptix.CertiFRI.P3

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-- The bytes multi-stark's `v6` challenger starts from
(`build_v6_challenger_seed`): the tag `multi-stark/v6`, then as `u64`s the
extension degree `3`, the modulus tag `2` (cubic trinomial) and its parameter
`0`, the FRI batching tag `1` (tensor), the seven commitment and FRI parameters
of the key and, if the key pins the stage-1 columns, `1`. The first `u64`
absorbed after the seed is the extension degree `3`, so no transcript with
pinning is a transcript without it. -/
def v6Seed (p : KeyParams) : ByteArray :=
  "multi-stark/v6".toUTF8 ++
    ⟨(encU64 3 ++ encU64 2 ++ encU64 0 ++ encU64 1 ++ encU64 p.logBlowup ++ encU64 p.capHeight
      ++ encU64 p.logFinalPolyLen ++ encU64 p.maxLogArity ++ encU64 p.numQueries
      ++ encU64 p.commitPowBits ++ encU64 p.queryPowBits
      ++ (if p.stage1Pinning then encU64 1 else [])).toArray⟩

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

/-- The batch carries the expected claims, in shard order, and the expected
messages, in order. -/
def carriesStatement (b : Batch) (claims : Array (Array Goldilocks))
    (messages : Array (BatchMessage Goldilocks)) : Bool :=
  decide (batchClaims b = claims) && decide (b.preamble.messages = messages)

end Cryptix.CertiFRI.P3

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3

/-- The statement passes the profile's checks on statements: if the profile asks
for them (`statementChecks`), every claim and message is on a channel of the
key with its arity and every message has multiplicity `1` or `-1`
(`Model.statementOk`). -/
def Profile.statementAdmitted (P : Profile) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (messages : Array (BatchMessage Goldilocks)) : Bool :=
  !P.statementChecks || Model.statementOk sys claims messages

theorem Profile.statementAdmitted_spec {P : Profile} {sys : System Goldilocks Digest}
    {claims : Array (Array Goldilocks)} {messages : Array (BatchMessage Goldilocks)}
    (h : P.statementAdmitted sys claims messages = true) (hP : P.statementChecks = true) :
    Model.statementOk sys claims messages = true := by
  simpa [Profile.statementAdmitted, hP] using h

end Cryptix.CertiFRI.Stark

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- Whether a profile folds by more than two in some round. -/
def Profile.multiArity (P : Profile) : Bool := decide (1 < P.fri.maxLogArity)

/-- The STARK verifier of the profile on a decoded batch, from the challenger
state `init`: `Stark.verifyBatchTensorMultiArity` if the profile folds by more
than two, `Stark.verifyBatchTensor` otherwise. -/
def Profile.verifyBatch (P : Profile) (init : ChallengerState) (sys : System Goldilocks Digest)
    (b : Batch) : Bool :=
  if P.multiArity then
    verifyBatchTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch init sys b
  else
    verifyBatchTensor v6InputMmcs v6FriMmcs challenger3V6Batch init sys b

/-- The grinding witnesses of a batch are canonical for the profile: with no
commit grinding every commit witness of every shard proof is `0`, and with no
query grinding so is every query witness. At zero bits a witness is neither
absorbed nor checked (`Challenger.checkWitness`), so without this check every
value of it would give another encoding of the same proof; `0` is what the
prover's grinding returns, and what multi-stark's verifier requires
(`pow_witnesses_admissible`). -/
def Profile.powWitnessesCanonical (P : Profile) (b : Batch) : Bool :=
  b.proofs.all fun p =>
    (P.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0))
      && (P.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)

/-- The profile's checks on a batch before the STARK verifier runs, none of
which reads the transcript: the batch is within the size bounds
(`Admissible.batchCoveredOk`); if the profile rejects inactive fixed traces,
every shard activates every circuit with a fixed trace
(`Admissible.fixedActiveOk`); and the grinding witnesses are canonical
(`Profile.powWitnessesCanonical`). -/
def Profile.preambleChecks (P : Profile) (sys : System Goldilocks Digest) (b : Batch) : Bool :=
  Admissible.batchCoveredOk P.bounds b &&
    ((!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys b.preamble)
      && P.powWitnessesCanonical b)

/-- The batch passes the profile's checks on its preamble for the verifier
without stage-1 pinning: `Profile.preambleChecks`, and the profile does not ask
for pinning (a pinned profile is verified by `Profile.verifyBytesPinned`). -/
def Profile.preambleOk (P : Profile) (sys : System Goldilocks Digest) (b : Batch) : Bool :=
  P.preambleChecks sys b && !P.stage1Pinning

/-- **The byte-level verifier of a profile.** Accept `proofBytes` as a batch
proof of the claims `claimsBytes` and the batch messages `messagesBytes` for the
key `vkBytes`. In order:

1. a hiding profile is rejected: proofs made with the hiding commitment
   scheme carry a randomizer matrix and twice as many quotient chunks per
   circuit, a shape no verifier of this library accepts;
2. the key decodes and passes its checks (`decodeKey`), describes a system
   without stage-1 pinning (`Key.toSystem`), and has the profile's FRI
   parameters; the system's largest log trace height is then
   `Profile.maxLogDegree P`, which the STARK verifier's shape check enforces
   on every trace and quotient domain;
3. the expected claims, the expected messages and the batch decode
   (`decodeClaims`, `decodeMessages`, `decodeBatch`);
4. the preamble passes the profile's checks (`Profile.preambleOk`): the batch
   is within the profile's bounds and, if the profile asks for it, leaves no
   circuit with a fixed trace inactive, its grinding witnesses are canonical
   (`Profile.powWitnessesCanonical`), and the profile does not ask for
   stage-1 pinning;
5. the STARK verifier accepts the batch (`Profile.verifyBatch`), from the
   `v6` initial state of the key (`v6BatchInit`);
6. the claims and the messages the batch carries are the expected ones
   (`carriesStatement`). -/
def Profile.verifyBytes (P : Profile) (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    Bool :=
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
          match decodeClaims claimsBytes, decodeMessages messagesBytes, decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleOk sys b
              && P.verifyBatch (v6BatchInit key) sys b
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- **What acceptance means**, unfolded: the profile is not hiding, the four
inputs decode, the key has the profile's FRI parameters, the preamble passes
the profile's checks, the STARK verifier accepts the batch, and it carries the
expected claims and messages. -/
theorem Profile.verifyBytes_eq_true {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected msgs b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatch proofBytes = some b
        ∧ P.preambleOk sys b = true
        ∧ P.verifyBatch (v6BatchInit key) sys b = true
        ∧ batchClaims b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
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
            cases hm : decodeMessages messagesBytes with
            | none => simp only [hc, hm] at h; exact absurd h Bool.false_ne_true
            | some msgs =>
              cases hb : decodeBatch proofBytes with
              | none => simp only [hc, hm, hb] at h; exact absurd h Bool.false_ne_true
              | some b =>
                simp only [hc, hm, hb, carriesStatement, Bool.and_eq_true,
                  decide_eq_true_eq] at h
                exact ⟨key, sys, expected, msgs, b, rfl, hs, hf, rfl, rfl, rfl, h.1.1.1,
                  h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩
        · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
          exact absurd h Bool.false_ne_true
  · simp only [hzk, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true

/-- What the profile's checks on the preamble say: the size bounds hold, and
if the profile rejects inactive fixed traces, every shard activates every
circuit with a fixed trace. -/
theorem Profile.preambleOk_spec {P : Profile} {sys : System Goldilocks Digest} {b : Batch}
    (h : P.preambleOk sys b = true) :
    Admissible.batchCoveredOk P.bounds b = true ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys b.preamble = true) := by
  simp only [Profile.preambleOk, Profile.preambleChecks, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun hr => ?_⟩
  rcases h.1.2.1 with h' | h'
  · rw [hr] at h'; exact absurd h' (by decide)
  · exact h'

/-- The three parts of `Profile.preambleChecks`: the size bounds, the fixed traces' activity if
the profile asks for it, and canonical grinding witnesses. -/
theorem Profile.preambleChecks_spec {P : Profile} {sys : System Goldilocks Digest} {b : Batch}
    (h : P.preambleChecks sys b = true) :
    Admissible.batchCoveredOk P.bounds b = true ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys b.preamble = true) ∧
      P.powWitnessesCanonical b = true := by
  simp only [Profile.preambleChecks, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨h.1, fun hr => ?_, h.2.2⟩
  rcases h.2.1 with h' | h'
  · rw [hr] at h'; exact absurd h' (by decide)
  · exact h'

/-- What `Profile.powWitnessesCanonical` says: in every shard proof, with no commit grinding
every commit witness is `0`, and with no query grinding the query witness is `0`. -/
theorem Profile.powWitnessesCanonical_spec {P : Profile} {b : Batch}
    (h : P.powWitnessesCanonical b = true) :
    ∀ p ∈ b.proofs,
      (P.fri.commitPowBits = 0 → ∀ w ∈ p.openingProof.commitPowWitnesses, w = 0) ∧
      (P.fri.queryPowBits = 0 → p.openingProof.queryPowWitness = 0) := by
  intro p hp
  have hp' := Array.all_eq_true'.mp h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  refine ⟨fun h0 w hw => ?_, fun h0 => ?_⟩
  · rcases hp'.1 with h' | h'
    · exact absurd h0 h'
    · exact (beq_iff_eq.mp (Array.all_eq_true'.mp h' w hw))
  · rcases hp'.2 with h' | h'
    · exact absurd h0 h'
    · exact h'

/-- **The height cap of a profile without stage-1 pinning**: the largest log
trace height of the system of every key `Profile.verifyBytes P` accepts,
`unpinnedMaxLogLdeHeight - logBlowup` (`29` at `logBlowup = 2`, `27` at
`logBlowup = 4`). -/
def Profile.maxLogDegree (P : Profile) : Nat := unpinnedMaxLogLdeHeight - P.fri.logBlowup

/-- **The verifier enforces the height cap of the profile**: an accepted key
describes a system whose largest log trace height is `P.maxLogDegree`, and every
batch the STARK verifier accepts against it has traces and quotient domains of
log height at most that. -/
theorem Profile.verifyBytes_maxLogDegree {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = true) :
    ∃ key sys, decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧
      sys.maxLogDegree = P.maxLogDegree := by
  obtain ⟨-, key, sys, -, -, -, hk, hs, hf, -⟩ := Profile.verifyBytes_eq_true h
  refine ⟨key, sys, hk, hs, ?_⟩
  rw [Key.toSystem_maxLogDegree hs, hf, Profile.maxLogDegree]

/-- **Acceptance under a profile that rejects inactive fixed traces.** The key
and the batch decode, the STARK verifier accepts the batch, and in every shard
of the batch every circuit with a fixed trace (a position under the fixed-trace
commitment, or a nonzero fixed-trace height) is active. -/
theorem Profile.verifyBytes_fixedActive {P : Profile} (hflag : P.rejectInactivePreprocessed = true)
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = true) :
    ∃ key sys b, decodeKey vkBytes = some key ∧ key.toSystem = some sys
      ∧ decodeBatch proofBytes = some b
      ∧ P.verifyBatch (v6BatchInit key) sys b = true
      ∧ ∀ hdr ∈ b.preamble.headers, ∀ ci < sys.circuits.size,
          ((sys.preprocessedIndices.getD ci none).isSome ∨
              (sys.circuits.getD ci default).preprocessedHeight ≠ 0) →
            hdr.active.getD ci false = true := by
  obtain ⟨-, key, sys, -, -, b, hk, hs, -, -, -, hb, hpre, hv, -⟩ := Profile.verifyBytes_eq_true h
  exact ⟨key, sys, b, hk, hs, hb, hv,
    Admissible.fixedActiveOk_spec ((Profile.preambleOk_spec hpre).2 hflag)⟩

/-- A hiding profile accepts nothing. -/
theorem Profile.verifyBytes_zk {P : Profile} (hzk : P.zk = true)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = false := by
  unfold Profile.verifyBytes
  simp only [hzk, ↓reduceIte]

/-- The byte-level verifier without stage-1 pinning accepts nothing under a
profile that asks for pinning. -/
theorem Profile.verifyBytes_pinned {P : Profile} (hpin : P.stage1Pinning = true)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = false := by
  cases h : P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes
  · rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpre, _, _⟩ := Profile.verifyBytes_eq_true h
    simp [Profile.preambleOk, hpin] at hpre

/-! ## Stage-1 pinning -/

/-- The STARK verifier of the profile on a decoded batch under stage-1 pinning,
from the challenger state `init`: `Stark.verifyBatchTensorMultiArityPinned` if
the profile folds by more than two, `Stark.verifyBatchTensorPinned` otherwise. -/
def Profile.verifyBatchPinned (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (pb : PinnedBatch) : Bool :=
  if P.multiArity then
    verifyBatchTensorMultiArityPinned v6InputMmcs v6FriMmcs challenger3V6Batch init sys pb
  else
    verifyBatchTensorPinned v6InputMmcs v6FriMmcs challenger3V6Batch init sys pb

/-- The profile's checks on the preamble of a batch under stage-1 pinning:
`Profile.preambleChecks`, and the row budgets of the profile's bounds
(`Admissible.rowBudgetOk`), which read the activation bitmaps and the log
trace heights of the headers only. -/
def Profile.pinnedPreambleChecks (P : Profile) (sys : System Goldilocks Digest) (b : Batch) :
    Bool :=
  P.preambleChecks sys b && Admissible.rowBudgetOk sys P.bounds b.preamble

/-- **The byte-level verifier of a profile with stage-1 pinning.** Accept
`proofBytes` as a batch proof under pinning of the claims `claimsBytes` and the
batch messages `messagesBytes` for the key `vkBytes`. As `Profile.verifyBytes`,
except:

* the profile must ask for pinning (`stage1Pinning`), and the key must carry
  the pinning flag (`Key.toPinnedSystem`); the flag is in the challenger seed
  (`v6Seed`), so the transcript differs from that of a key without it;
* the preamble must also be within the row budgets of the profile
  (`Profile.pinnedPreambleChecks`);
* the proof is decoded with its claimed values at `z₀` (`decodeBatchPinned`),
  and checked by `Profile.verifyBatchPinned`. -/
def Profile.verifyBytesPinned (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk || !P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toPinnedSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && P.verifyBatchPinned (v6BatchInit key) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- **The byte-level verifier a profile selects**: `Profile.verifyBytesPinned`
if the profile asks for stage-1 pinning, `Profile.verifyBytes` otherwise. A key
whose pinning flag differs from the profile's is rejected either way. -/
def Profile.verifyBytesAny (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.stage1Pinning then P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes
  else P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes

/-- **What acceptance under pinning means**, unfolded: the profile is not
hiding and asks for pinning, the four inputs decode, the key carries the
pinning flag and has the profile's FRI parameters, the preamble passes the
profile's checks, the pinned STARK verifier accepts the batch, and it carries
the expected claims and messages. -/
theorem Profile.verifyBytesPinned_eq_true {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ P.stage1Pinning = true ∧ ∃ key sys expected msgs pb,
      decodeKey vkBytes = some key ∧ key.params.stage1Pinning = true
        ∧ key.toPinnedSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatchPinned proofBytes = some pb
        ∧ P.pinnedPreambleChecks sys pb.batch = true
        ∧ P.verifyBatchPinned (v6BatchInit key) sys pb = true
        ∧ batchClaims pb.batch = expected ∧ pb.batch.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  unfold Profile.verifyBytesPinned at h
  cases hzk : P.zk <;> cases hp : P.stage1Pinning <;>
    simp only [hzk, hp, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, rfl, ?_⟩
  cases hk : decodeKey vkBytes with
  | none => simp only [hk] at h; exact absurd h Bool.false_ne_true
  | some key =>
    simp only [hk] at h
    cases hs : key.toPinnedSystem with
    | none => simp only [hs] at h; exact absurd h Bool.false_ne_true
    | some sys =>
      have hflag : key.params.stage1Pinning = true := by
        unfold Key.toPinnedSystem at hs
        cases hf : key.params.stage1Pinning
        · simp [hf] at hs
        · rfl
      simp only [hs] at h
      by_cases hf : sys.fri = P.fri
      · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hc : decodeClaims claimsBytes with
        | none => simp only [hc] at h; exact absurd h Bool.false_ne_true
        | some expected =>
          cases hm : decodeMessages messagesBytes with
          | none => simp only [hc, hm] at h; exact absurd h Bool.false_ne_true
          | some msgs =>
            cases hb : decodeBatchPinned proofBytes with
            | none => simp only [hc, hm, hb] at h; exact absurd h Bool.false_ne_true
            | some pb =>
              simp only [hc, hm, hb, carriesStatement, Bool.and_eq_true,
                decide_eq_true_eq] at h
              exact ⟨key, sys, expected, msgs, pb, rfl, hflag, hs, hf, rfl, rfl, rfl, h.1.1.1,
                h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-- **Acceptance of a proof of one shard.** Under `P.oneShard` the pinned
byte-level verifier accepts only a batch of at most one shard and no messages,
which the pinned STARK verifier accepts and which carries the expected claims:
a single proof under stage-1 pinning is a pinned batch of one shard. -/
theorem Profile.verifyBytesPinned_oneShard {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.oneShard.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true) :
    ∃ key sys pb, decodeKey vkBytes = some key ∧ key.toPinnedSystem = some sys
      ∧ decodeBatchPinned proofBytes = some pb
      ∧ pb.batch.preamble.headers.size ≤ 1 ∧ pb.batch.preamble.messages.size = 0
      ∧ P.oneShard.verifyBatchPinned (v6BatchInit key) sys pb = true
      ∧ decodeClaims claimsBytes = some (batchClaims pb.batch) := by
  obtain ⟨-, -, key, sys, expected, -, pb, hk, -, hs, -, hc, -, hb, hpre, hv, hcl, -⟩ :=
    Profile.verifyBytesPinned_eq_true h
  simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
  obtain ⟨hshards, -, hmsgs, -⟩ := Admissible.batchCoveredOk_spec hpre.1.1
  refine ⟨key, sys, pb, hk, hs, hb, hshards, Nat.le_zero.mp hmsgs, hv, ?_⟩
  rw [hc, hcl]

end Cryptix.CertiFRI.Stark
