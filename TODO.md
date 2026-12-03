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
- [ ] **ix's `validate_preamble` is not modelled.** The batch messages are
  part of the public statement: the byte-level verifiers take them as an
  input (`messagesBytes`, a bincode `Vec<BatchMessage>`) and reject a proof
  that carries other messages (`carriesStatement`; Rust
  `System::verify_batch_statement`), and the soundness theorems state balance
  against exactly those messages. Which messages ix admits is decided by
  `validate_preamble`, which the caller runs on the messages before passing
  them in (they can be read from the proof with
  `Wire.pinnedBatchMessagesOf`). To close: port it, and state what an
  accepted batch says about ix's memory boundaries.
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
  The pinned simulator is proved (`P3/TranscriptSim.lean`,
  `P3/SimCoupling.lean`, `P3/PinnedWalk*.lean`), and the pinned byte-level
  statement has no unproved hypothesis:
  `verifyBytesPinned_soundness_v6_569_final`, loss
  `((Q + N)(Q + N - 1) + (Q + N)) / 2^256 + M (M + 1) / 2^257`,
  `M = (S + 11)(Q + N)`. The round error is charged to squeeze queries only,
  at most 5 per byte-level query (`P3/TranscriptSimSq.lean`,
  `verifyBytesPinned_soundness_v6_569_sq`: leading term `5 (Q + N) / 2^128`),
  and the headline statement generates the key from its fixed trace inside the
  experiment (`verifyBytesPinned_soundness_v6_569_keyed`, design document,
  "The keyed pinned statement"). The verifier without stage-1 pinning
  "The keyed pinned statement"). The same statement holds for the pinned
  verifier with variable-arity folding at the two `EP1` presets
  (`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`,
  `P3/VerifyBytesPinnedMultiKeyed.lean`; design document, "The keyed pinned
  statement with variable arity"), non-hiding only: `verifyBytesPinned`
  rejects hiding profiles (the hiding verifier is `Profile.verifyBytesZk`,
  below). Missing: `TranscriptSimulation` and
  `TranscriptSimulationMultiArity` (unpinned verifiers): their grammars and
  walks; the simulator, coupling and faithful computation are generic.

  rejects hiding profiles. The verifier without stage-1 pinning
  (`Profile.verifyBytes`, binary) is done as well: constraint soundness for
  any number of shards (`UnpinnedWalk.verifyBytes_soundness_v6_569_sq`) and,
  for one shard with the key generated from its fixed trace, constraints and
  integer lookup balance
  (`VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed`);
  design document, "The unpinned byte-level statements". The simulator is
  `BatchTranscriptSimulation`, for the batch check with its size bounds;
  `TranscriptSimulation` as stated (`verifyBatchBoundedOf`, no size bounds)
  is not proved: without bounds on lengths the first message is not
  determined by its bytes. Missing: the multi-arity verifier (a `FriTail` for
  variable-arity folding and its walk; the grammar, the family grammar and
  the faithful computation `fqc_verifyBatchTensorMultiArity` are in place).
  "The keyed pinned statement"). The same statement holds for the pinned
  verifier with variable-arity folding at the two `EP1` presets
  (`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`,
  `P3/VerifyBytesPinnedMultiKeyed.lean`; design document, "The keyed pinned
  statement with variable arity"), non-hiding only: `verifyBytesPinned`
  rejects hiding profiles. Missing: `TranscriptSimulation` and
  `TranscriptSimulationMultiArity` (unpinned verifiers): their grammars and
  walks; the simulator, coupling and faithful computation are generic.
  `TranscriptSimulation` and `TranscriptSimulationMultiArity` as stated
  (`verifyBatchBoundedOf`, no size bounds) are not proved: without bounds on
  lengths the first message is not determined by its bytes. Without stage-1
  pinning, variable arity: the grammar `unpinnedGrammarWith multiTail`, walk
  and simulators (`P3/UnpinnedWalkMulti.lean`,
  `P3/ByteLinkUnpinnedFixedMulti.lean`); one shard, generated key, at
  `compact400KBBalanced`, `ultraCompact400KBZk` (non-hiding) and
  `compact400KBFast` (`P3/VerifyBytesUnpinnedMultiKeyed.lean`,
  `P3/VerifyBytesUnpinnedMultiField.lean`, `P3/UnpinnedMultiFast.lean`); any
  number of shards, constraints only (`verifyBytes_soundness_ep1*_sq`,
  `P3/VerifyBytesUnpinnedMultiSound.lean`); design document, "The unpinned
  byte-level statements with variable arity". The tight bound (collision
  terms at the transcript load `W` in place of `c · M₀`) covers the unpinned
  one-shard soundness and knowledge theorems (binary and the three `EP1`
  presets), pinned variable-arity soundness, and pinned binary, variable-arity
  and no-fixed knowledge (`_tight`, `P3/*Tight.lean`; design document, "The
  tight bound for the other byte-level theorems"). Not covered: the
  any-shard unpinned `_sq` theorems (binary and variable arity), and the integer
  noFixed unpinned forms with variable arity (which have no earlier theorem).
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
- [x] **Balance is in the field.** For the pinned batch verifier this is
  closed (`Exec/Stark/BalancePinnedBatch.lean`): with the key check
  `balanceKeyOk p B sys` (every lookup on a channel of the key with its arity,
  and `shards · claims + lookupRows · keyWeight + messages < p`) and the
  statement check `statementOk` (claims and messages on the key's channels,
  messages of multiplicity `±1`, verifier-enforced under
  `Profile.statementChecks`), field balance of a witness gives integer
  multiset balance (`intBalanced_batchItemsJ_of_checks`): the senders have
  their unique small integer lifts, every receiver message gets an integer
  count congruent to the sum of its receivers' multiplicities, and the
  multisets of messages sent and received are equal; the channel arity makes
  the Horner fingerprint injective (no trailing-zero ambiguity). What is not
  determined, and cannot be: the integer multiplicity of an individual table
  row that occurs more than once (only the sum over its occurrences is fixed).
  The unpinned verifier gives integer balance for one shard, with the key
  check `oneShardBalanceKeyOk` (`balanceKeyOk` at the row budgets the key
  bounds for one shard, `Exec/Stark/OneShardStatement.lean`); for more shards
  it gives constraint soundness only. For keys failing the channel check the
  one-shard field forms (`verifyBytes_oneShard_soundness_v6_569_{keyed,noFixed}{,_plain}_field`)
  need no balance hypothesis, and `oneShardBalanceKeyOk'` (weight only) gives
  balance by fingerprint polynomial; `Key.unpinned_cases` covers every
  unpinned key.
  What the integer balance means per channel is stated in
  `Exec/Stark/LookupMeaning.lean`: exact counting of the messages pushed and
  pulled on channels with no table receiver (`senderOnlyChan`, runnable,
  `CertiFri/Stark/LookupChannels.lean`), and only membership in the rows of the
  tables on the others (design document, "Reading the keyed statement").
- [x] **Balance for keys that fail the channel check.** Real Aiur keys fail
  `balanceKeyOk` (one tag at many arities; grouped circuits select the tag by
  columns). `verifyBytesPinned_soundness_v6_569_{keyed,keyed_checked,keyed_plain,noFixed,noFixed_plain}_field`
  conclude field balance of the extracted witness with no channel hypothesis;
  with `balanceKeyOk'` (weight only, holds on the real keys) and
  `messagesUnitOk`, `FieldWitness.tableBalanceFp` / `intBalancedTrim` give
  integer balance per fingerprint polynomial, i.e. of messages up to trailing
  zeros. Table in the design document ("Lookup balance for every key").
- [ ] **Trailing-zero identification is used by the real keys.** Grouped
  circuits pad short calls with zeros to the group arity, and the callee
  receives the short message: exact-length balance is false for honest proofs.
  Anyone who needs exact messages must rule out, at the circuit level, two
  semantically different messages on one prefix that differ by trailing zeros
  (e.g. by the prefix channel's arity, `prefixChansOk 2`, which holds, and the
  padded branches being the channel message followed by zeros). The selector
  analysis in `scripts/KeyBalanceChecks.lean` is heuristic, not a proof.
- [x] **User constraints that read the lookup trace or public values.** The
  keyed statement's constraint conjunct is existential in the lookup
  challenges, so such a zero is not enforced. For keys passing the runnable
  `Admissible.constraintsPlainOk` (every zero in the plain prefix of its
  graph; all production circuits) the conclusion is
  `BatchStatementHoldsPlain`: every user zero vanishes on every row of the
  fixed and main columns alone
  (`verifyBytesPinned_soundness_v6_569_keyed_plain`). Keys with extension
  constraints, or base constraints reading public values, keep only the
  existential form.
- [x] **The modelled key generator against the real one.** `fixedMatsF` is
  computed by `CertiFriP3/FixedKeygen.lean` (`fixedRoot`), proved equal to the
  model (`P3/FixedKeygenEq.lean`), and the root it computes from multi-stark's
  dump of the `pinned_three_shard` fixed traces is the commitment of that
  fixture's key (`CertiFriTest/Stark/FixedKeygen.lean`,
  `multi-stark/tests/fixed_trace_fixture.rs`). The extension is a radix-2 coset
  transform, proved equal to the model (`P3/FixedKeygenFast.lean`).
- [x] **Keys without fixed traces.** Covered by
  `verifyBytesPinned_soundness_v6_569_noFixed`, with the statement of the
  keyed theorem at the empty fixed traces (and `_noFixed_plain`); every pinned
  key is covered by one of the two (`Key.pinned_cases`).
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
  with a stated running time. For the pinned verifier with a generated key
  there is now a straight-line extractor with knowledge soundness at the
  soundness bound (`Exec/Stark/ExtractPinned.lean`,
  `P3/GoldilocksExt3PinnedExtract.lean`; see "Straight-line extraction" in
  `docs/verified-128-bit-stark-design.md`), at the field and byte level, for
  binary folding at `v6` and for variable arity at the two `EP1` presets
  (`P3/GoldilocksExt3PinnedExtractMulti.lean`,
  `P3/VerifyBytesPinnedExtractMulti.lean`; with lookup balance in the field
  and without `balanceKeyOk`/`statementOk`: `Exec/Stark/ExtractPinnedField.lean`,
  `P3/VerifyBytesPinnedExtractMultiField.lean`, binary
  `P3/VerifyBytesPinnedExtractBinField.lean`; keys without fixed traces:
  `P3/VerifyBytesPinnedExtractNoFixed.lean`), but it is still a choice
  `docs/verified-128-bit-stark-design.md`), and likewise for the unpinned
  one-shard verifier, binary and variable arity, selecting the member of the
  shard ball that opens to the proof at the out-of-domain point
  (`Exec/Stark/ExtractOneShard.lean`, `Exec/Stark/ExtractOneShardMulti.lean`,
  "The unpinned one-shard verifier"). Multi-shard unpinned batches have no
  extractor (no cross-shard lookup balance to extract). Both are still a choice
  function: list decoding, the committed rows and the challenges are
  classical choices. Missing: a Guruswami–Sudan list decoder in the model,
  committed words reconstructed from the Merkle entries of the log, the
  challenges by replaying the verifier against the log, and the proof that
  this algorithm returns the defined family.
- [ ] **Unpinned one-shard extraction: unbuilt pieces.** Written during the
  build pause and not yet compiled: the variable-arity byte-level knowledge
  theorems (`P3/VerifyBytesUnpinnedExtractMulti.lean`), the plain form
  (`Exec/Stark/ExtractOneShardPlain.lean`), the base-field tables
  (`Exec/Stark/ExtractOneShardBase.lean`, needs `verified128/auditbase`
  merged) and their axiom pins (`Audit128/ExtractOneShard128.lean`).

## 4. Completeness

- [x] **Completeness of the pinned STARK verifier, to the byte level.**
  `verifyBytesPinnedOf_complete` and `verifyBytesPinned_complete`
  (`P3/VerifyBytesPinnedComplete.lean`): the encoded proof of the honest prover
  (`Exec/Stark/HonestProver.lean`, a mathematical function) is accepted, for a
  key generated from fixed traces and a witness whose zeros hold on every row
  and whose messages balance; failure events are a vanishing lookup denominator
  and bad `z₀`/`ζ` points (`Exec/Stark/CompletenessProb.lean`, density bound over
  ideal challenges). See the design note, section "Completeness".
- [x] **Completeness of the unpinned verifier** (`P3/VerifyBytesComplete.lean`) and of
  variable-arity profiles (Endpoint 1, `compact400KBBalanced`).
- [x] **Completeness of the opening proof** for tensor batching, binary and
  variable-arity folding (`Exec/HonestTensor.lean`) and Plonky3's pruned Merkle
  proofs (`P3/PrunedComplete.lean`), conditional on the proof-of-work search
  succeeding (or no proof of work).
- [x] **Keys whose quotient does not fit.** `Key.check` and multi-stark's
  `System::new` now require `Graph.quotientFits` / `quotient_fits`.
- [ ] **Ix `stark-key`** must add the same check to its decoder to stay equal
  to `Key.check`.
  The exact change is in the design note, "Downstream: the `stark-key` decoder".
- [x] **Proof-of-work as a search** (`P3/PowSearch.lean`, unbuilt): `grindList`
  returns a passing witness whenever a candidate passes; against the oracle no
  candidate among `W` fresh distinct queries passes with probability at most
  `(1 - 2^-b)^W`. Threaded into the honest run in `P3/CompleteEndPow.lean`.
- [ ] **Upstream report to Plonky3**: `degree_multiple` gives `IsTransition`
  degree zero and `get_max_constraint_degree_extension` sizes the quotient from
  it; a constraint `IsTransition² · x · y` has no accepted honest proof. Text
  ready in the design note, "Upstream report: the transition selector's degree".
- [x] **The honest run over the oracle** (`P3/OracleSplit.lean`,
  `P3/HonestRunC.lean`, `P3/HonestRunBound.lean`, unbuilt): the oracle splits into
  its transcript and Merkle parts (`mix GM GT`); for every `GM` the challenge part
  of the honest run is an oracle computation over `GT` that computes
  `ChallengesGood` (pinned and unpinned); at most `6144 (3 + 2S)` queries;
  transcript collisions bounded by `Σ_{i<Q} (i+1)/2^256` (`badQFraction`);
  `verifyBytesPinned_complete_prob`, `verifyBytes_complete_prob`.
- [x] **The ideal bound of the honest run** (`HonestRunIdealBound`): without a
  transcript collision, the run returns `false` with probability at most
  `idealPinned` / `idealUnpinned` (`honestRunC_ideal`, `honestRunUC_ideal`,
  `P3/HonestRunIdeal.lean`).
- [x] **Proof-of-work search in the final theorem**: the honest run searches
  `candsOf W` with `grindList` (`P3/CompleteEndPow.lean`, cost `powCost`), and
  the final theorems `verifyBytesPinned_complete_final`,
  `verifyBytes_complete_final` (`P3/CompleteFinal.lean`) have no hypothesis on
  the honest bytes or the search: every hypothesis is the decoded key, a
  runnable check, `ZerosHold`/`Balanced`, the key's commitment to `T`, or
  `1 ≤ W ≤ p`. Profile instances in `P3/CompleteFinalProfiles.lean` (binary
  pinned `v6`, `EP1` balanced and ultra-compact one shard) and
  `P3/CompleteFinalFast.lean`; checks guarded on fixtures in
  `Audit128/CompleteFinalFixtures.lean`; table in the design note, "The final
  theorems".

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
- [ ] **Zero knowledge of the hiding (`v6-zk`) STARK**
  ([docs/hiding-zero-knowledge.md](docs/hiding-zero-knowledge.md)). Proved:
  exact honest-verifier zero knowledge of the algebraic view of one active
  circuit in the base-field model the Rust prover implements
  (`Exec/Zk/HidingHvzk.lean`, `hiding_hvzk`; Goldilocks/`Fp3Model` at 55
  queries and `log N ≥ 9`: `hiding_hvzk_goldilocks`), for every challenge
  outside a bad set (`ζ` in the base field: `1/p²`; randomizer weights not
  spanning `Fp3Model`); and the random-oracle step: HVZK with programming
  implies NIZK against `Q`-query adversaries (`Theory/Oracle/Program.lean`,
  `nizk_of_hvzkRom`; chained Fiat–Shamir: `Theory/Oracle/FiatShamirZk.lean`,
  `nizk_fiatShamir`). The opening count shows the verifier's floor
  `log N ≥ 9` suffices (one input row per query, `2d + 2Q ≤ N`); the older
  `V6ZkHvzk.lean` model over-counts. Also: several active circuits of one
  height with the boundary mask (`hiding_hvzk_multi`) and the NIZK theorem with
  ideal hiding commitments (`Exec/Zk/HidingNizk.lean`, `hiding_nizk`);
  different heights with FRI roll-ins (`hiding_hvzk_heights_fri`, averaged
  over `(ζ, β₀)`: `hiding_hvzk_heights_fri_avg_fp3`); the shipped challenge
  decoding (`P3/DecodeZk.lean`); salted mixed-height MMCS commitments with the
  same oracle (`Theory/Oracle/SaltedMmcsZk.lean`, `hvzkRom_hidingMmcs`, from
  `OpenedRowsLaw`); proof-of-work simulation (`powSimulation`). Open: the
  byte challenger's law (`ShippedBadBound`); the honest single prover and the
  whole-proof theorem (see the progress section of the notes).
- The `…_v6Zk_soundness_…` theorems of `Exec/SoundnessZk.lean` are the soundness
  theorems of the unsalted,
  Horner-batched `Fri.verify`.
- [ ] **Hiding (`v6-zk`) soundness** (`docs/hiding-shape-soundness.md`).
  Proved in the ideal model for the hiding batch verifier with salted
  commitments, any number of circuits and of active circuits per shard
  (masked intermediate sums): constraints for any number of shards
  (`soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed`), constraints
  and lookup balance for one shard
  (`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed`), and their
  `ultraCompact400KBZk` instances (`P3/GoldilocksExt3JohnsonZkClosed.lean`).
  The executable byte verifier `Profile.verifyBytesZk` (`CertiFriP3/WireZk.lean`,
  `CertiFriP3/VerifyBytesZk.lean`) accepts Rust hiding batch proofs
  (`CertiFriTest/Stark/V6ZkBytes.lean`). The hiding system caps traces at
  `2^(32 − 2 − lb)` rows, one bit below Rust (completeness only). Open:
  single hiding proofs (`ZkTranscriptSingle`, what Ix ships); the binary
  hiding chain; a hiding key format in Ix's `stark-key`; the byte-level
  random-oracle theorems for `Profile.verifyBytesZk` (`P3/VerifyBytesZk*.lean`)
  until built.
