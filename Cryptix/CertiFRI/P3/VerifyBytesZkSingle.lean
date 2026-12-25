import Cryptix.CertiFRI.P3.VerifyBytesZk
import Cryptix.CertiFRI.P3.WireZkSingle

/-!
# The byte-level verifier of hiding single proofs

`Profile.verifyBytesZkSingle P vkBytes claimsBytes proofBytes` decides whether a
hiding (`v6-zk`) single proof, given as bytes (`Cryptix/CertiFRI/P3/WireZkSingle.lean`),
proves the claims given as bytes for the hiding key given as bytes, under a
hiding profile `P`. It is multi-stark's `System::verify_multiple_claims` under
`GoldilocksBlake3V6ZkConfig`, the verifier Ix runs on its hiding proofs
(`ZkBackend::verify`): `Stark.verifyTensorZk`, or
`Stark.verifyTensorMultiArityZk` when the profile folds by more than two, with
the concrete primitives of `v6-zk` and the single-proof transcript.

## The single-proof transcript and the one-shard batch transcript

A hiding single proof and a hiding batch of one shard carry the same shard
proof and are checked by the same shape check (`shapeOkZk`), the same check
after the lookup challenges (`checkAfterChallengesTensor{,MultiArity}Zk`:
opening claims, opening proof, constraints at `ζ`) and the same salted Merkle
trees. They differ in four places, all before the lookup challenges or at the
very end:

1. **The transcript domain.** The single proof's challenger hashes in the
   domain `multi-stark/v6-zk/transcript/single`
   (`initialise_challenger_for_mode(TranscriptMode::Single)`,
   `Blake3Domain::ZkTranscriptSingle`, `DomainSep.v6ZkSingle`); the batch's in
   `multi-stark/v6-zk/transcript/batch` (`DomainSep.v6ZkBatch`). The seed
   (`v6ZkSeed`) and the observations of the extension degree, the modulus tag
   and the circuit digest are the same, and observing does not hash, so the
   initial states agree (`v6ZkSingleInit_eq`); every squeezed value differs.
   The Merkle leaf and node keys of `v6ZkSingle` and `v6ZkBatch` are the same
   (`multi-stark/v6-zk/merkle/{leaf,compress}`), so the commitment schemes
   agree (`zkInputMmcsOf_v6ZkSingle`, `zkFriMmcsOf_v6ZkSingle`).
2. **The first message** (what is absorbed before `β`). Single
   (`Stark.firstMessage`, `verify_multiple_claims`): the circuit sizes, the
   activation bitmap of the proof (no length), the fixed-trace commitment if
   any, the stage-1 commitment, the log trace heights (no length), then the
   claims with their lengths (`observe_claims`). Batch
   (`Stark.batchFirstMessage`, `preamble_challenger`): the circuit sizes, the
   fixed-trace commitment, the number of headers, every header (bitmap,
   stage-1 commitment, the number of heights and the heights, its claims), then
   the number of messages and every message (length, arguments,
   multiplicity). The fixed-trace commitment comes after the bitmap in the
   single transcript and before it in the batch transcript.
3. **The position of the shard.** The batch absorbs the shard index
   (`observeNat k`) after `γ` and before the stage-2 commitment
   (`verify_shard_with`); the single proof absorbs nothing there.
4. **The final lookup check.** Single: the sum leaving the last active
   circuit is zero (`residual proof == 0`, checked by Rust before the
   transcript). Batch: the messages accumulator plus the residuals of all
   shards is zero, after a check that the headers agree with the shard proofs
   (bitmap, stage-1 commitment, heights).

## The bytes

A single proof is one `Proof` (`decodeZkSingle`), with no header, no claims
and no messages; the expected claims are an input, and the statement is the
claims alone (`Profile.statementAdmitted sys claims #[]`). The profile's size
bounds are checked on the preamble of one shard that the proof and the claims
describe (`zkSinglePreamble`), so a single proof is within the bounds exactly
when the batch of that one header is.

## Structure

`Profile.verifyBytesZkSingleOf P G` decodes the key, the claims and the proof,
then makes one check, `Profile.singleCheckZkOf P G key sys claims p` (the
profile's size checks and the hiding single-proof verifier against `G`), and
the statement check. `Profile.verifyBytesZkSingle` is
`Profile.verifyBytesZkSingleOf` at `keyedBlake3`.
-/

namespace Cryptix.CertiFRI.P3

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-! ## The primitives of the single-proof transcript -/

/-- The state of the `v6-zk` single-proof challenger when the verifier starts:
the seed, then the extension degree, the modulus tag and the digest of the
circuits (`System::observe_shape`, before the circuit count). -/
def v6ZkSingleInit (k : ZkKey) : ChallengerState :=
  challenger3V6ZkSingle.observeAll (ChallengerState.new (v6ZkSeed k))
    [observeNat 3, observeNat 2, .digest k.key.vkDigest]

/-- Observing does not hash: the challengers of any two hashes observe alike. -/
theorem challenger3With_observeAll (h₁ h₂ : ByteArray → ByteArray) (s : ChallengerState)
    (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (challenger3With h₁).observeAll s obs = (challenger3With h₂).observeAll s obs := rfl

/-- Observing does not hash: the single-proof and the batch challengers start
from the same state. -/
theorem v6ZkSingleInit_eq (k : ZkKey) : v6ZkSingleInit k = v6ZkBatchInit k :=
  challenger3With_observeAll _ _ _ _

/-- At `keyedBlake3` the single-proof hiding challenger is
`challenger3V6ZkSingle`. -/
theorem zkChallengerOf_v6ZkSingle_keyedBlake3 :
    zkChallengerOf .v6ZkSingle keyedBlake3 = challenger3V6ZkSingle := rfl

/-- The salted input commitment scheme of the single-proof domain is that of the
batch domain: the two domains share their leaf and node keys. -/
theorem zkInputMmcsOf_v6ZkSingle (G : DomainSep.KeyedInput → Digest) :
    zkInputMmcsOf .v6ZkSingle G = zkInputMmcsOf .v6ZkBatch G := rfl

/-- The salted folding commitment scheme of the single-proof domain is that of
the batch domain. -/
theorem zkFriMmcsOf_v6ZkSingle (G : DomainSep.KeyedInput → Digest) :
    zkFriMmcsOf .v6ZkSingle G = zkFriMmcsOf .v6ZkBatch G := rfl

/-! ## The statement -/

/-- The preamble of the batch of one shard that a single proof and its claims
describe: one header (the proof's bitmap, stage-1 commitment and heights, and
the claims) and no messages. -/
def zkSinglePreamble (p : ZkShardProof) (claims : Array (Array Goldilocks)) :
    BatchPreamble Goldilocks Digest :=
  ⟨#[⟨p.active, p.stage1Commit, p.logDegrees, claims⟩], #[]⟩

end Cryptix.CertiFRI.P3

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The verifier -/

/-- The hiding single-proof verifier of the profile on a decoded proof, from the
challenger state `init`, every keyed BLAKE3 evaluation answered by `G`:
`Stark.verifyTensorMultiArityZk` if the profile folds by more than two,
`Stark.verifyTensorZk` otherwise, with the `v6-zk` single-proof primitives. -/
def Profile.verifySingleZkOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (hp : HidingParams) (init : ChallengerState) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (p : ZkShardProof) : Bool :=
  if P.multiArity then
    verifyTensorMultiArityZk hp (zkInputMmcsOf .v6ZkSingle G) (zkFriMmcsOf .v6ZkSingle G)
      (zkChallengerOf .v6ZkSingle G) init sys claims p
  else
    verifyTensorZk hp (zkInputMmcsOf .v6ZkSingle G) (zkFriMmcsOf .v6ZkSingle G)
      (zkChallengerOf .v6ZkSingle G) init sys claims p

/-- The profile's checks on a single proof and its claims, none of which reads
the transcript: the batch of one shard they describe (`zkSinglePreamble`) is
within the size bounds (`Admissible.preambleCoveredOk`: at least one shard
allowed, few enough claims, none too long); if the profile rejects inactive
fixed traces, the proof activates every circuit with a fixed trace
(`Admissible.fixedActiveOk`); and the proof's grinding witnesses are canonical
(`Profile.powWitnessCanonicalZk`). -/
def Profile.singleChecksZk (P : Profile) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (p : ZkShardProof) : Bool :=
  Admissible.preambleCoveredOk P.bounds (zkSinglePreamble p claims) &&
    ((!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys (zkSinglePreamble p claims))
      && P.powWitnessCanonicalZk p)

/-- **The check a hiding profile makes on a decoded single proof** for the
hiding key `key` with system `sys` and the claims `claims`, against `G`: the
size checks, then the hiding single-proof verifier of the profile with the
key's hiding parameters from the key's initial single-proof challenger
state. -/
def Profile.singleCheckZkOf (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : ZkKey)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ZkShardProof) :
    Bool :=
  P.singleChecksZk sys claims p &&
    P.verifySingleZkOf G key.hidingParams (v6ZkSingleInit key) sys claims p

/-- **The byte-level hiding single-proof verifier of a profile, against `G`.**
Accept `proofBytes` as a hiding single proof of the claims `claimsBytes` for the
hiding key `vkBytes`. In order:

1. the profile is hiding and does not ask for stage-1 pinning;
2. the key decodes and passes its checks (`decodeZkKey`), describes a system
   (`ZkKey.toSystem`), and has the profile's FRI parameters;
3. the expected claims and the proof decode (`decodeClaims`,
   `decodeZkSingle`);
4. the single check accepts (`Profile.singleCheckZkOf`): the proof and the
   claims are within the profile's bounds, the proof's grinding witnesses are
   canonical, and the hiding single-proof verifier accepts against `G`;
5. the claims pass the profile's statement checks, with no messages. -/
def Profile.verifyBytesZkSingleOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  if !P.zk || P.stage1Pinning then false
  else
    match decodeZkKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeZkSingle proofBytes with
          | some claims, some p =>
            P.singleCheckZkOf G key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false

/-- **The byte-level hiding single-proof verifier of a profile**:
`Profile.verifyBytesZkSingleOf` with keyed BLAKE3. -/
def Profile.verifyBytesZkSingle (P : Profile) (vkBytes claimsBytes proofBytes : ByteArray) :
    Bool :=
  P.verifyBytesZkSingleOf keyedBlake3 vkBytes claimsBytes proofBytes

/-- **What acceptance by `verifyBytesZkSingleOf P G` means**, unfolded: the
profile is hiding and not pinned, the three inputs decode, the key describes a
system with the profile's FRI parameters, the single check accepts against `G`,
and the claims pass the statement checks. -/
theorem Profile.verifyBytesZkSingleOf_eq_true {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes proofBytes : ByteArray}
    (h : P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = true) :
    P.zk = true ∧ P.stage1Pinning = false ∧ ∃ key sys claims p,
      decodeZkKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some claims ∧ decodeZkSingle proofBytes = some p
        ∧ P.singleCheckZkOf G key sys claims p = true
        ∧ P.statementAdmitted sys claims #[] = true := by
  unfold Profile.verifyBytesZkSingleOf at h
  cases hzk : P.zk <;> cases hp : P.stage1Pinning <;>
    simp only [hzk, hp, Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, rfl, ?_⟩
  cases hk : decodeZkKey vkBytes with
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
        | some claims =>
          cases hd : decodeZkSingle proofBytes with
          | none => simp only [hc, hd] at h; exact absurd h Bool.false_ne_true
          | some p =>
            simp only [hc, hd, Bool.and_eq_true] at h
            exact ⟨key, sys, claims, p, rfl, hs, hf, rfl, rfl, h.1, h.2⟩
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-- **What acceptance by `verifyBytesZkSingle` means**:
`verifyBytesZkSingleOf_eq_true` at keyed BLAKE3. -/
theorem Profile.verifyBytesZkSingle_eq_true {P : Profile}
    {vkBytes claimsBytes proofBytes : ByteArray}
    (h : P.verifyBytesZkSingle vkBytes claimsBytes proofBytes = true) :
    P.zk = true ∧ P.stage1Pinning = false ∧ ∃ key sys claims p,
      decodeZkKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some claims ∧ decodeZkSingle proofBytes = some p
        ∧ P.singleCheckZkOf keyedBlake3 key sys claims p = true
        ∧ P.statementAdmitted sys claims #[] = true :=
  Profile.verifyBytesZkSingleOf_eq_true h

/-- A profile that is not hiding accepts nothing under the hiding single-proof
verifier. -/
theorem Profile.verifyBytesZkSingleOf_not_zk {P : Profile} (hzk : P.zk = false)
    (G : DomainSep.KeyedInput → Digest) (vkBytes claimsBytes proofBytes : ByteArray) :
    P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = false := by
  unfold Profile.verifyBytesZkSingleOf
  simp only [hzk, Bool.not_false, Bool.true_or, ↓reduceIte]

/-- What the single check gives: the batch of one shard the proof and the claims
describe is within the profile's bounds, and the hiding single-proof verifier
accepts. -/
theorem Profile.singleCheckZkOf_spec {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {key : ZkKey} {sys : System Goldilocks Digest} {claims : Array (Array Goldilocks)}
    {p : ZkShardProof} (h : P.singleCheckZkOf G key sys claims p = true) :
    Admissible.preambleCoveredOk P.bounds (zkSinglePreamble p claims) = true ∧
      P.verifySingleZkOf G key.hidingParams (v6ZkSingleInit key) sys claims p = true := by
  simp only [Profile.singleCheckZkOf, Profile.singleChecksZk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2⟩

/-- An accepted single check has canonical grinding witnesses. -/
theorem Profile.singleCheckZkOf_powWitnessCanonicalZk {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {key : ZkKey} {sys : System Goldilocks Digest}
    {claims : Array (Array Goldilocks)} {p : ZkShardProof}
    (h : P.singleCheckZkOf G key sys claims p = true) : P.powWitnessCanonicalZk p = true := by
  simp only [Profile.singleCheckZkOf, Profile.singleChecksZk, Bool.and_eq_true] at h
  exact h.1.2.2

end Cryptix.CertiFRI.Stark
