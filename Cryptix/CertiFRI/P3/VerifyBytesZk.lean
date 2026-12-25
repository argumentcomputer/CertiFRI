import Cryptix.CertiFRI.MultiArity
import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.CertiFRI.P3.VerifyBytes
import Cryptix.CertiFRI.P3.WireZk

/-!
# The byte-level verifier of a hiding profile

`Profile.verifyBytesZk P vkBytes claimsBytes messagesBytes proofBytes` decides
whether a hiding (`v6-zk`) batch proof, given as bytes, proves the claims and
the batch messages given as bytes for the hiding key given as bytes, under a
hiding profile `P`. It is `Profile.verifyBytes` with the hiding decoders
(`Cryptix/CertiFRI/P3/WireZk.lean`), the hiding STARK verifiers of
`Cryptix/CertiFRI/Stark/VerifierZk.lean` (`Stark.verifyBatchTensorZk`, or
`Stark.verifyBatchTensorMultiArityZk` when the profile folds by more than
two), and the concrete primitives of multi-stark `v6-zk`.
`Profile.verifyBytesAll` selects between this verifier and
`Profile.verifyBytesAny` by the profile's `zk` flag.

## The primitives

Every keyed BLAKE3 evaluation is one call of a function
`G : DomainSep.KeyedInput → Digest`; the executable verifier takes
`G = keyedBlake3`, the keyed BLAKE3 digest of the input, and every definition
below is stated for any `G` (`…Of`) so that a random-oracle argument can
replace it.

* Merkle leaves are salted: a leaf of a height group hashes the rows of the
  matrices of that height, in batch order, followed by one salt of `DomainSep.saltLen` bytes
  (`hash_leaf_rows_with_salt`). The hiding commitment scheme `hidingMmcs` opens
  the salts as one width-one matrix per height group after the real matrices,
  so a leaf is a row of `T ⊕ Salt`, the salt last, and the leaf hasher
  (`zkBaseHasherOf`, `zkExt3HasherOf`) hashes the bytes of the row
  (`saltedEntriesBytes`, `saltedExt3EntriesBytes`): eight bytes per base
  element, twenty-four per extension element (its coordinates `c0, c1, c2`),
  `saltLen` per salt, in the domain `multi-stark/v6-zk/merkle/leaf`. Two digests
  are compressed in the domain `multi-stark/v6-zk/merkle/compress`.
* The input commitments (`zkInputMmcsOf`) are `hidingMmcs (prunedMmcs …)` over
  Goldilocks. The folding rounds are committed by multi-stark with
  `ExtensionMmcs` over the same hiding scheme: an extension row is flattened to
  its base coordinates and salted like any base row. `zkFriMmcsOf` is
  `hidingMmcs (prunedMmcs …)` over the cubic extension, whose leaf bytes are
  those of the flattened row followed by the salt; the two agree byte for byte.
* The challenger (`zkChallengerOf`) is `challenger3With` with the transcript
  hash in the domain `multi-stark/v6-zk/transcript/batch`. It starts from the
  `v6-zk` seed (`v6ZkSeed`, `build_v6_zk_challenger_seed`) and absorbs the
  extension degree, the modulus tag and the digest of the circuits
  (`v6ZkBatchInit`), as `System::observe_shape` does before the circuit count.
* The hiding parameters (`ZkKey.hidingParams`) are the key's randomizer width
  and least log trace height, which the key's checks tie to the key's FRI
  parameters.

## Structure

`Profile.verifyBytesZkOf P G` decodes the key, the claims, the messages and the
batch, and then makes one check on the decoded batch,
`Profile.batchCheckZkOf P G key sys b` (the preamble checks of the profile and
the hiding STARK verifier against `G`), and the statement checks
(`carriesStatementZk`, `Profile.statementAdmitted`). `Profile.verifyBytesZk` is
`Profile.verifyBytesZkOf` at `keyedBlake3`.
-/

namespace Cryptix.CertiFRI.P3

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-! ## Keyed BLAKE3 -/

/-- One keyed BLAKE3 evaluation: the digest of the payload under the chaining
key and the domain flags of the input. Every hash of the hiding verifier is
one such evaluation. -/
def keyedBlake3 (k : DomainSep.KeyedInput) : Digest :=
  Blake3.hashBlocksWith k.contextKey k.domainFlags k.payload.size (Blake3.bytesBlock k.payload)

/-! ## Salted leaves -/

/-- The bytes of a salted base row: eight bytes per element (its canonical
word, least significant byte first), `saltLen` per salt. A leaf of the hiding
input commitment is the rows of its height group followed by one salt, so its
bytes are `DomainSep.saltedRowBytes` of the rows and the salt. -/
def saltedEntriesBytes (row : Array (Goldilocks ⊕ Salt)) : ByteArray :=
  row.foldl (fun bytes e =>
    match e with
    | .inl a => Goldilocks.pushBytes bytes a
    | .inr s => bytes ++ s.toBytes) ByteArray.empty

/-- The bytes of a salted extension row: twenty-four bytes per element (its
coordinates `c0, c1, c2`), `saltLen` per salt. A leaf of a folding round is one
row of the folded codeword followed by one salt, so its bytes are
`DomainSep.saltedExt3RowBytes` of the row and the salt, which are the bytes of
the row flattened to base coordinates followed by the salt (`ExtensionMmcs`
over the hiding scheme). -/
def saltedExt3EntriesBytes (row : Array (GoldilocksExt3 ⊕ Salt)) : ByteArray :=
  row.foldl (fun bytes e =>
    match e with
    | .inl a => GoldilocksExt3.pushBytes bytes a
    | .inr s => bytes ++ s.toBytes) ByteArray.empty

/-- The salted hasher of base rows, every keyed BLAKE3 evaluation answered by
`G`: a leaf is `G` on the leaf input of its bytes, two digests are compressed
by `G` on the node input. -/
def zkBaseHasherOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    MerkleHasher (Goldilocks ⊕ Salt) Digest where
  hashRows row := G (sep.leafInput (saltedEntriesBytes row))
  compress a b := G (sep.nodeInput a b)

/-- The salted hasher of extension rows, every keyed BLAKE3 evaluation answered
by `G`. -/
def zkExt3HasherOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    MerkleHasher (GoldilocksExt3 ⊕ Salt) Digest where
  hashRows row := G (sep.leafInput (saltedExt3EntriesBytes row))
  compress a b := G (sep.nodeInput a b)

/-- The hiding commitment scheme of the traces: salted pruned BLAKE3 Merkle
trees over Goldilocks rows. -/
def zkInputMmcsOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    Mmcs Goldilocks Digest :=
  hidingMmcs (prunedMmcs (zkBaseHasherOf sep G))

/-- The hiding commitment scheme of the folded codewords: salted pruned BLAKE3
Merkle trees over rows of the cubic extension. -/
def zkFriMmcsOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    Mmcs GoldilocksExt3 Digest :=
  hidingMmcs (prunedMmcs (zkExt3HasherOf sep G))

/-- The transcript hash with keyed BLAKE3 answered by `G`. -/
def zkTranscriptOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) (input : ByteArray) :
    ByteArray :=
  (G (sep.transcriptInput input)).toBytes

/-- The challenger with keyed BLAKE3 answered by `G`. -/
def zkChallengerOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    Challenger ChallengerState Goldilocks GoldilocksExt3 Digest :=
  challenger3With (zkTranscriptOf sep G)

/-- At `keyedBlake3` the hiding challenger is `challenger3V6ZkBatch`. -/
theorem zkChallengerOf_keyedBlake3 :
    zkChallengerOf .v6ZkBatch keyedBlake3 = challenger3V6ZkBatch := rfl

/-! ## The seed -/

/-- The bytes multi-stark's `v6-zk` challenger starts from
(`build_v6_zk_challenger_seed`): the tag `multi-stark/v6-zk`, then as `u64`s
the extension degree `3`, the modulus tag `2` (cubic trinomial) and its
parameter `0`, the FRI batching tag `1` (tensor), the salt length `DomainSep.saltLen`, the
randomizer width, the least log trace height, and the seven commitment and FRI
parameters of the key. -/
def v6ZkSeed (k : ZkKey) : ByteArray :=
  let p := k.key.params
  "multi-stark/v6-zk".toUTF8 ++
    ⟨(encU64 3 ++ encU64 2 ++ encU64 0 ++ encU64 1 ++ encU64 DomainSep.saltLen ++ encU64 k.randomizerWidth
      ++ encU64 k.minLogDegree ++ encU64 p.logBlowup ++ encU64 p.capHeight
      ++ encU64 p.logFinalPolyLen ++ encU64 p.maxLogArity ++ encU64 p.numQueries
      ++ encU64 p.commitPowBits ++ encU64 p.queryPowBits).toArray⟩

/-- The state of the `v6-zk` batch challenger when the verifier starts: the
seed, then the extension degree, the modulus tag and the digest of the
circuits. Observing does not hash, so the state does not depend on the hash. -/
def v6ZkBatchInit (k : ZkKey) : ChallengerState :=
  challenger3V6ZkBatch.observeAll (ChallengerState.new (v6ZkSeed k))
    [observeNat 3, observeNat 2, .digest k.key.vkDigest]

/-! ## The statement -/

/-- The claims a hiding batch carries: those of its headers, in shard order. -/
def batchClaimsZk (b : ZkBatch) : Array (Array Goldilocks) :=
  b.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[]

/-- The hiding batch carries the expected claims, in shard order, and the
expected messages, in order. -/
def carriesStatementZk (b : ZkBatch) (claims : Array (Array Goldilocks))
    (messages : Array (BatchMessage Goldilocks)) : Bool :=
  decide (batchClaimsZk b = claims) && decide (b.preamble.messages = messages)

end Cryptix.CertiFRI.P3

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The verifier -/

/-- The hiding STARK verifier of the profile on a decoded batch, from the
challenger state `init`, every keyed BLAKE3 evaluation answered by `G`:
`Stark.verifyBatchTensorMultiArityZk` if the profile folds by more than two,
`Stark.verifyBatchTensorZk` otherwise, with the `v6-zk` batch primitives. -/
def Profile.verifyBatchZkOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (hp : HidingParams) (init : ChallengerState) (sys : System Goldilocks Digest) (b : ZkBatch) :
    Bool :=
  if P.multiArity then
    verifyBatchTensorMultiArityZk hp (zkInputMmcsOf .v6ZkBatch G) (zkFriMmcsOf .v6ZkBatch G)
      (zkChallengerOf .v6ZkBatch G) init sys b
  else
    verifyBatchTensorZk hp (zkInputMmcsOf .v6ZkBatch G) (zkFriMmcsOf .v6ZkBatch G)
      (zkChallengerOf .v6ZkBatch G) init sys b

/-- The grinding witnesses of a hiding shard proof are canonical for the
profile: with no commit grinding every commit witness is `0`, and with no query
grinding so is the query witness. At zero bits a witness is neither absorbed
nor checked (`Challenger.checkWitness`), so without this check every value of
it would give another encoding of the same proof; `0` is what the prover's
grinding returns, and what multi-stark's verifier requires of hiding proofs as
of transparent ones (`pow_witnesses_admissible`). -/
def Profile.powWitnessCanonicalZk (P : Profile) (p : ZkShardProof) : Bool :=
  (P.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0))
    && (P.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)

/-- The grinding witnesses of every shard proof of a hiding batch are canonical
(`Profile.powWitnessCanonicalZk`). -/
def Profile.powWitnessesCanonicalZk (P : Profile) (b : ZkBatch) : Bool :=
  b.proofs.all P.powWitnessCanonicalZk

/-- The profile's checks on the preamble of a hiding batch, none of which reads
the transcript: it is within the size bounds (`Admissible.batchCoveredOk`); if
the profile rejects inactive fixed traces, every shard activates every circuit
with a fixed trace (`Admissible.fixedActiveOk`); and the grinding witnesses are
canonical (`Profile.powWitnessesCanonicalZk`). The body of
`Profile.preambleChecks`. -/
def Profile.preambleChecksZk (P : Profile) (sys : System Goldilocks Digest) (b : ZkBatch) :
    Bool :=
  Admissible.batchCoveredOk P.bounds b &&
    ((!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys b.preamble)
      && P.powWitnessesCanonicalZk b)

/-- **The check a hiding profile makes on a decoded batch** for the hiding key
`key` with system `sys`, against `G`: the preamble checks, then the hiding
STARK verifier of the profile with the key's hiding parameters from the key's
initial challenger state. -/
def Profile.batchCheckZkOf (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : ZkKey)
    (sys : System Goldilocks Digest) (b : ZkBatch) : Bool :=
  P.preambleChecksZk sys b && P.verifyBatchZkOf G key.hidingParams (v6ZkBatchInit key) sys b

/-- **The byte-level hiding verifier of a profile, against `G`.** Accept
`proofBytes` as a hiding batch proof of the claims `claimsBytes` and the batch
messages `messagesBytes` for the hiding key `vkBytes`. In order:

1. the profile is hiding and does not ask for stage-1 pinning;
2. the key decodes and passes its checks (`decodeZkKey`), describes a system
   (`ZkKey.toSystem`), and has the profile's FRI parameters;
3. the expected claims, the expected messages and the batch decode
   (`decodeClaims`, `decodeMessages`, `decodeZkBatch`);
4. the batch check accepts (`Profile.batchCheckZkOf`): the preamble passes the
   profile's checks (size bounds, fixed traces, canonical grinding witnesses)
   and the hiding STARK verifier accepts against `G`;
5. the claims and the messages the batch carries are the expected ones
   (`carriesStatementZk`), and they pass the profile's statement checks. -/
def Profile.verifyBytesZkOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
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
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeZkBatch proofBytes with
          | some expected, some msgs, some b =>
            P.batchCheckZkOf G key sys b
              && carriesStatementZk b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- **The byte-level hiding verifier of a profile**: `Profile.verifyBytesZkOf`
with keyed BLAKE3. -/
def Profile.verifyBytesZk (P : Profile) (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    Bool :=
  P.verifyBytesZkOf keyedBlake3 vkBytes claimsBytes messagesBytes proofBytes

/-- **The byte-level verifier a profile selects**: `Profile.verifyBytesZk` for
a hiding profile, `Profile.verifyBytesAny` otherwise. -/
def Profile.verifyBytesAll (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk then P.verifyBytesZk vkBytes claimsBytes messagesBytes proofBytes
  else P.verifyBytesAny vkBytes claimsBytes messagesBytes proofBytes

/-- **What acceptance by `verifyBytesZkOf P G` means**, unfolded: the profile is
hiding and not pinned, the four inputs decode, the key describes a system with
the profile's FRI parameters, the batch check accepts against `G`, the batch
carries the expected claims and messages, and they pass the statement
checks. -/
theorem Profile.verifyBytesZkOf_eq_true {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = true ∧ P.stage1Pinning = false ∧ ∃ key sys expected msgs b,
      decodeZkKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeZkBatch proofBytes = some b
        ∧ P.batchCheckZkOf G key sys b = true
        ∧ batchClaimsZk b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  unfold Profile.verifyBytesZkOf at h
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
        | some expected =>
          cases hm : decodeMessages messagesBytes with
          | none => simp only [hc, hm] at h; exact absurd h Bool.false_ne_true
          | some msgs =>
            cases hb : decodeZkBatch proofBytes with
            | none => simp only [hc, hm, hb] at h; exact absurd h Bool.false_ne_true
            | some b =>
              simp only [hc, hm, hb, carriesStatementZk, Bool.and_eq_true,
                decide_eq_true_eq] at h
              exact ⟨key, sys, expected, msgs, b, rfl, hs, hf, rfl, rfl, rfl, h.1.1,
                h.1.2.1, h.1.2.2, h.2⟩
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-- **What acceptance by `verifyBytesZk` means**: `verifyBytesZkOf_eq_true` at
keyed BLAKE3. -/
theorem Profile.verifyBytesZk_eq_true {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesZk vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = true ∧ P.stage1Pinning = false ∧ ∃ key sys expected msgs b,
      decodeZkKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeZkBatch proofBytes = some b
        ∧ P.batchCheckZkOf keyedBlake3 key sys b = true
        ∧ batchClaimsZk b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true :=
  Profile.verifyBytesZkOf_eq_true h

/-- A profile that is not hiding accepts nothing under the hiding verifier. -/
theorem Profile.verifyBytesZkOf_not_zk {P : Profile} (hzk : P.zk = false)
    (G : DomainSep.KeyedInput → Digest) (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes = false := by
  unfold Profile.verifyBytesZkOf
  simp only [hzk, Bool.not_false, Bool.true_or, ↓reduceIte]

/-- What `Profile.powWitnessCanonicalZk` says: with no commit grinding every
commit witness is `0`, and with no query grinding the query witness is `0`. -/
theorem Profile.powWitnessCanonicalZk_iff {P : Profile} {p : ZkShardProof} :
    P.powWitnessCanonicalZk p = true ↔
      (P.fri.commitPowBits = 0 → ∀ w ∈ p.openingProof.commitPowWitnesses, w = 0) ∧
      (P.fri.queryPowBits = 0 → p.openingProof.queryPowWitness = 0) := by
  simp only [Profile.powWitnessCanonicalZk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq, Array.all_eq_true']
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun h0 w hw => ?_, fun h0 => ?_⟩
    · rcases h₁ with h' | h'
      · exact absurd h0 h'
      · exact h' w hw
    · rcases h₂ with h' | h'
      · exact absurd h0 h'
      · exact h'
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · by_cases h0 : P.fri.commitPowBits = 0
      · exact Or.inr fun w hw => h₁ h0 w hw
      · exact Or.inl h0
    · by_cases h0 : P.fri.queryPowBits = 0
      · exact Or.inr (h₂ h0)
      · exact Or.inl h0

/-- A hiding shard proof with a nonzero grinding witness at zero grinding bits
is not canonical. -/
theorem Profile.powWitnessCanonicalZk_eq_false {P : Profile} {p : ZkShardProof}
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.powWitnessCanonicalZk p = false := by
  cases hc : P.powWitnessCanonicalZk p with
  | false => rfl
  | true =>
    obtain ⟨h₁, h₂⟩ := Profile.powWitnessCanonicalZk_iff.mp hc
    rcases h with ⟨h0, w, hw, hne⟩ | ⟨h0, hne⟩
    · exact absurd (h₁ h0 w hw) hne
    · exact absurd (h₂ h0) hne

/-- The three parts of `Profile.preambleChecksZk`: the size bounds, the fixed
traces' activity if the profile asks for it, and canonical grinding witnesses
in every shard proof. -/
theorem Profile.preambleChecksZk_spec {P : Profile} {sys : System Goldilocks Digest}
    {b : ZkBatch} (h : P.preambleChecksZk sys b = true) :
    Admissible.batchCoveredOk P.bounds b = true ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys b.preamble = true) ∧
      ∀ p ∈ b.proofs, P.powWitnessCanonicalZk p = true := by
  simp only [Profile.preambleChecksZk, Profile.powWitnessesCanonicalZk, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
  refine ⟨h.1, fun hr => ?_, h.2.2⟩
  rcases h.2.1 with h' | h'
  · rw [hr] at h'; exact absurd h' (by decide)
  · exact h'

/-! ## The hiding profile of `ultraCompact400KBZk` -/

/-- The hiding profile at `FriParams.ultraCompact400KBZk` (blowup `16`,
folding by eight, `55` queries, `30` bits of query grinding, a final
polynomial of `256` coefficients) with the size bounds `bounds` and Johnson
balls of list size `10`, the list size of the round errors of
`P3/GoldilocksExt3JohnsonStarkZk.lean`. -/
def Profile.ultraCompact400KBZk (bounds : BatchBounds) : Profile where
  fri := FriParams.ultraCompact400KBZk
  bounds := bounds
  listSize := 10
  zk := true

end Cryptix.CertiFRI.Stark
