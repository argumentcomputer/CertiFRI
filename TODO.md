# What remains

What is certified today: the Lean verifiers `Fri.verify`, `Stark.verify` and
`Stark.verifyBatch` are proved sound in the random-oracle model, over
Goldilocks and its quadratic extension, with nothing assumed about the field
arithmetic. The [README](README.md) states the theorems and their assumptions.

This file lists what stands between those theorems and "a proof accepted in
production is a proof of the statement". Each item says where the gap shows in
the code and what closing it takes. The order within a section is by how much
the item matters.

## 1. Between the theorems and the verifier that runs

- [ ] **The Rust verifier of multi-stark is not the Lean verifier.** The two
  are connected by tests only: the Lean verifier accepts four proofs made by
  multi-stark, derives the same challenges, and rejects tampered ones
  (`CertiFriTest/Stark/MultiStark.lean`); the byte-level verifier of a
  profile (`Profile.verifyBytes`) accepts five `v6` batch proofs written by
  the Rust prover and rejects changed ones
  (`CertiFriTest/Stark/V6Bytes.lean`). Nothing is proved about the Rust
  code. To close: run the compiled Lean verifier as the check, or as a second
  check, in production; the trusted base is then the Lean compiler and
  runtime. Short of that, compare the two verifiers on many more proofs,
  including malformed ones. That is evidence, not a proof.
- [ ] **ix's `validate_preamble` is not modelled.** The theorems say that the
  lookup messages of a batch are balanced. What the claims and messages mean,
  and which ones ix admits, is decided by `validate_preamble`, which is not
  part of multi-stark. To close: port it, and state what an accepted batch
  says about ix's messages.
- [ ] **The port is a restriction of multi-stark** (`CertiFri/Stark/Verifier.lean`,
  "Differences from multi-stark"): the two `omit_*` options are off, the
  opening proof folds by two only, and the theorems are stated for one Merkle
  path per query (a pruned proof of Plonky3 is unpacked and then checked,
  `P3.prunedMmcs_accepts`). The configuration ix ships is outside the
  restriction: multi-stark v6 batches the opening claims with tensor weights
  (`FriBatching::Tensor`, which ix's keys require), while the port and every
  theorem here batch by powers of one challenge; v6 also absorbs the extension
  degree, a modulus tag and the verifying-key digest into its transcript and
  works over the cubic extension of Goldilocks, for which there is no
  `StarkModel`. No theorem here covers a v6 proof. `CertiFri/TensorBatching.lean`
  and `Exec/SoundnessTensor.lean` hold the tensor weights and a proximity
  property of them (`Tensor2DMCA`), which no verifier and no soundness theorem
  uses. *Update:* this paragraph predates the tensor-batched verifier
  (`Stark.verifyBatchTensor`, `checkAfterChallengesTensor`) and the
  `GoldilocksExt3` model (`P3/GoldilocksExt3*.lean`). Both are now proved
  sound, up to the unique-decoding radius and in the Johnson regime; see the
  README section "Tensor-batched STARK soundness". The v6 transcript preamble
  (verifying-key digest, extension degree, modulus tag) is not modelled by the
  Lean port itself. ix supplies it through the initial challenger state
  (`v6BatchInit`, passed to the unchanged `verifyBatchTensor`).
- [ ] **There is no decoder for multi-stark's proof format.** The tests read
  proofs from JSON files written by Rust programs of this repository
  (`CertiFriTest/vectors`). Running the Lean verifier on production proofs
  needs a decoder of multi-stark's serialisation, for the proof and for the
  public claims. A bug in decoding the proof can only make the verifier
  reject, since soundness holds for whatever proof object comes out; a bug in
  decoding the claims or the system changes the statement.

## 2. Ideal primitives

The security theorems are about the verifier run with ideal primitives. The
hash function being a random oracle is a standard assumption and stays one.
The rest of this section can be proved.

- [x] **The hashers.** The model hashes a row of base elements as the
  oracle's answer to the row of its values in the field (`inputHasher`) and a
  row of extension elements as the answer to the row of the values of the base
  coordinates of its entries (`friHasher`); the code hashes the bytes of the
  same base elements (`CertiFriP3/Hashers.lean`). Proved: the byte encodings
  of rows, pairs of digests and transcripts are injective and domain-separated
  (`P3/EncodingInjective.lean`), and one field-level oracle reproduces both
  byte hashers (`induced_hashers`, `P3/ByteLink.lean`). The compiled model
  hashes a folding row as the coordinates of its values and reads it back
  (`Compiled.Params.encRow`, `entryDec`); every ideal-model theorem is about
  this model.
- [ ] **The challenger.** The model's challenger (`uChallenger`) returns
  independent uniform challenges, proof-of-work bits and query indices as one
  answer of the oracle to everything absorbed so far. The code
  (`CertiFriP3/Challenger.lean`) is Plonky3's
  `SerializingChallenger64<Goldilocks, HashChallenger<u8, Blake3, 32>>`: a hash
  chain over bytes with nothing added to delimit the values, field elements by
  rejection sampling of 64-bit words (cut off after a fixed number of
  rejections), bits and indices from the low bits of a word. Proved: sampling
  is exact over a uniform word stream (`P3/ChallengerUniform.lean`); a failed
  sample makes the whole verifier reject (`P3/ByteFailClosed.lean`); the
  encoding of observations is prefix-free for fixed kinds, hash chains are
  unique without a digest collision, collisions have probability at most
  `N(N-1)/2^257`, and the kinds of every message are fixed by the key and the
  sizes of the proof (`P3/ByteTranscript.lean`); the byte verifiers make at
  most `byteBatchQueries` hashes (`P3/ByteQueries.lean`); relabelling queries
  injectively preserves probabilities (`Theory/Oracle/Relabel.lean`); a
  stateful simulation that answers like a random oracle preserves
  probabilities exactly (`Theory/Oracle/Simulate.lean`); the hybrid itself
  (`P3/ByteLinkHybrid.lean`): the links `ByteLinkObligation`,
  `ByteLinkObligationMultiArity` (`P3/ByteLink.lean`) and
  `ByteLinkObligationPinned` (`P3/ByteLinkPinned.lean`) follow from a
  transcript simulator, with `Q' = c · (Q + N)` and loss
  `(Q + N)(Q + N - 1) / 2^256 + M (M + 1) / 2^257`, `M = c · (Q + N)`; the
  pinned byte-level check makes at most `2304 + S · (50721 + 6985 q)` hashes
  (`P3/ByteQueriesPinned.lean`). The pinned byte-level statement from a
  simulator alone is `verifyBytesPinned_soundness_v6_569_of_simulation`.
  Missing: the transcript simulators `TranscriptSimulation`,
  `TranscriptSimulationMultiArity` and `PinnedTranscriptSimulation`: a
  stateful simulator of keyed BLAKE3 by the ideal oracle that answers fresh
  queries with uniform digests at most `c` ideal queries each (the coupling of
  the ideal challenge to the byte digests through rejection sampling, the
  rehash chain and spare queries; the Merkle relabelling), and that is sound
  on logs without the bad events (a canonical parser along the chain for
  every round of the transcript, and the chunking into sponge steps).
- [ ] **BLAKE3** (`CertiFriP3/Blake3.lean`) is tested against reference
  vectors here. ix proves the plain hash equal to the specification
  `Blake3.Pure.digest` (`blake3_eq_pure`, ix's
  `Ix/Cert/MultiStark/Blake3Parity.lean`). The keyed `derive_key` modes that
  multi-stark v6 hashes with (`CertiFriP3/DomainSep.lean`) have no such
  theorem: their context keys are kernel-checked, and they are tested against
  vectors.

## 3. The statement of soundness

- [x] **The proved error is for the unique-decoding radius.** Constraint soundness
  of the tensor-batched STARK is now also proved in the Johnson regime
  (`2 ^ (-lb) < θ ^ 2`), by list decoding with per-circuit Johnson balls.
  - Theorems: `Exec.Stark.soundness_verify{,Batch}Tensor{,MultiArity}PrunedSpongeJ`.
  - Concrete `v6` / `EP1` instances with per-query error `(3 / 4) / 2 ^ 128`
    are in `P3/GoldilocksExt3JohnsonStark.lean` (see the README).

  What remains open is listed in the next four items.
- [ ] **Lookup balance in the Johnson regime.** The Johnson theorems conclude
  constraint satisfaction for a tuple in each circuit's Johnson ball. They do
  not conclude balance of the lookup messages: LogUp items range over all
  circuits and shards, so a union bound over the decoded tuples costs
  `L ^ (#circuits · S)`. Balance is proved up to the unique-decoding radius
  only.
  - Feasible next step: a balance corollary for single-circuit, single-shard
    systems (`StarkShrinker`), where the factor is just `L ≤ 10`. It needs:
    - a pre+main Johnson ball fixed at round 0;
    - the `β, γ` rounds quantified over that ball;
    - the LogUp sum identity (`Exec/Stark/Lookups.lean`) re-derived for the
      decoded tuple instead of `shardCols`.
- [ ] **System-size hypotheses of the Johnson instances.** The concrete theorems
  assume `4 · 2 ^ 128 · L · (constraintBound - 1) ≤ 3 p ^ 3` and
  `4 · 2 ^ 128 · (L · zetaBound + cosetBound) ≤ 3 p ^ 3`. These are not
  checked for any concrete system (IxVM, `StarkShrinker`).
- [ ] **Blowup at least 2 in the Johnson regime.** `shard_goodTensorJ_of_doomedL`
  needs `1 ≤ logBlowup`: it builds `Supported` at the trivial agreement `1`.
- [ ] **Runtime tensor cap.** Both the Johnson and the Tier-2 PCS theorems rely
  on `tensorCapOk` (`logMaxHeight ≤ 32`, `kCol + kOpen ≤ 32`), which
  `checkAfterChallengesTensor{,MultiArity}` enforces. Shapes outside this
  domain are rejected, not covered.
- [ ] **The system is fixed before the adversary runs.** The transcript
  absorbs the sizes of the circuits, not their constraint graphs. For a
  verifying key fixed in advance this is the right statement; an adversary
  that chooses the system after seeing the oracle is not covered.
- [ ] **Balance is in the field.** The theorems give balance of the lookup
  messages with multiplicities in the field, up to trailing zeros. Balance
  over the integers follows when the multiplicities are integers whose
  absolute values add up to less than the characteristic
  (`Theory/Stark/BalanceInt.lean`). For systems with table receivers, whose
  multiplicity is a free column, field balance gives table balance
  (`Theory/Stark/BalanceReceiver.lean`): every message the senders use with a
  nonzero net count is a table message, and the receivers of a message take
  minus that count in sum; with distinct table messages, integer balance and
  equal multisets of messages sent and received. The batch corollaries
  (`Exec/Stark/BalanceReceiverBatch.lean`) come with checks for the sender
  classification, booleanity from `c * (c - 1)` zeros, channel arity, and
  distinct entries of a fixed table. Missing: `itemWeightBound < p` for a
  real system; that the decoded fixed columns are the key's fixed trace;
  distinctness of the receivers across the batch (a table active in two
  shards repeats its entries); and any check that a main-trace table has
  distinct entries.
- [ ] **`Circuit.LookupsPlain` has no executable check.** The lookup theorems
  assume that the lookups of every circuit read only the main and fixed traces
  and the selectors of multi-stark's compiler (`Exec/Stark/Meaning.lean`). It
  is a proposition about the system. Missing: a function that checks it, with
  a proof that the check implies the proposition, so that it can be run on a
  system.
- [ ] **Size bounds.** The theorems are about proofs with at most a stated
  number of shards, claims and messages (`Covered`, `BatchCovered`); the
  bounds enter the error.
- [ ] **The exact degree.** A decoded column has degree at most `2 ^ k`, one
  more than an honest column of a trace of `2 ^ k` rows.
- [ ] **No efficient extractor.** The traces of the conclusion are decoded
  from the oracle's log by a mathematical definition, not by an algorithm
  with a stated running time.

## 4. Completeness

- [ ] **Completeness of the STARK verifier is not proved.** That honest proofs
  are accepted is tested on proofs made by multi-stark. A theorem needs a
  model of the honest prover (traces, their low-degree extensions, the lookup
  traces, the quotient, the openings), as `Exec.completeness` has for the
  opening proof. This is the theorem that would have caught the selector
  values in lookups (section 6): an honest proof that the verifier rejects.
- [ ] **Completeness of the opening proof** assumes that the search for a
  proof-of-work witness succeeded, and is stated for one Merkle path per
  query, not for pruned proofs.

## 5. Fields

Proved (`Proofs/CertiFriProofs/P3/`): Goldilocks on machine words and its
quadratic extension; BabyBear and its quartic extension; the scalar field of
BN254. Each order is proved prime, each operation is the field operation, and
the generators of the two-adic subgroups are primitive roots.

- [ ] **Byte encodings of field elements**: see section 2.
- [ ] **BabyBear has no hasher and no challenger here.** multi-stark's
  BabyBear configuration hashes with Poseidon2 and uses a duplex challenger;
  neither is in `CertiFriP3`. The field laws are proved, but no verifier runs
  over BabyBear end to end.
- [ ] **BN254 is a field only.** The scalar field is the one ix's compression
  pipeline computes in. The base field of the curve, the curve, the pairing
  and the KZG, PLONK and Groth16 verifiers are not in this repository
  (section 7).
- [ ] **Other fields of Plonky3.** KoalaBear and its quartic extension would be
  another instance of `Fp` and `Quartic` (`W = 3`), with a primality proof of
  the order. Mersenne31 has no two-adic subgroups and needs the circle
  version of the protocol, which is not here.

## 6. Upstream

- [ ] **multi-stark, branch `gb/lookup-selector-fix`** (two commits, not
  merged): public values and the three row selectors are compile errors in
  lookup expressions. Without the second, a system that uses a selector in a
  lookup has honest proofs that the verifier rejects. When ix moves to that
  branch, two tests of `crates/proof-compression` that put selectors in
  lookups need indicator columns instead.
- [ ] **Graphs that are not built by multi-stark's `compile`** (a deserialised
  key, ix's `stark-key` decoder) bypass both compile errors. They need the
  same check when they are loaded.

## 7. Outside this repository

- [ ] **What the constraints mean.** The theorems say that the committed
  traces satisfy the constraints of the system. That the constraints of an
  Aiur program say what the program computes is a statement about ix's
  compiler from Aiur to multi-stark.
- [ ] **The compression pipeline.** ix compresses a multi-stark proof through
  KZG, PLONK or Groth16 over BN254. None of those verifiers is modelled.
- [ ] **The verifier written in Aiur** is a third copy of the multi-stark
  verifier. It is out of scope by decision.
- **Zero knowledge** is out of scope by decision: the protocol is not
  zero-knowledge. multi-stark's v6-zk mode is not modelled: no theorem here
  states hiding, and the `…_v6Zk_soundness_…` theorems of
  `Exec/SoundnessZk.lean` are the soundness theorems of the unsalted,
  Horner-batched `Fri.verify`.
