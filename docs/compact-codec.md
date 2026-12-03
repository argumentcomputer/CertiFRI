# The compact proof format of Ix's Endpoint 1

Ix ships the outer proof of Endpoint 1 (`IXSTARK6`, the `StarkShrink` hop) in the *compact*
encoding of `crates/stark-shrinker/src/compact_codec.rs` (`encode_v6` / `decode_v6`, and the
`_zk` variants for `--stark-128-zk`). This note says what the bytes contain, how they relate to
what the Lean verifiers read, and what is proved.

## What the bytes are

One multi-stark `Proof` (not a `BatchProof`): no header, no claims, no messages, no lengths
the key already fixes. Lean: `CertiFriP3/Compact.lean` (`compactProof`, `encCompactProof`).

```text
u8 version = 1
ceil(n/8) bytes   activation bitmap (bit i of byte j = circuit 8j+i; unused bits zero)
m bytes           log trace height per active circuit (m = number of active circuits)
m ext3            lookup sum leaving each active circuit
3 caps            stage 1, stage 2, quotient (2^min(cap_height, max_log_lde) roots each)
OOD values        stage 1 (2 points), stage 2 (2), quotient (1), fixed traces if the key
                  commits to them (2 points if active, 1 if not), rows of `width` ext3
u8 R, R bytes     folding rounds and their log-arities
R caps            commit-phase commitments
R+1 felt          commit grinding witnesses, query grinding witness
2^lfp ext3        final polynomial
per input batch   num_queries x rows (felt), then u32 count + 32-byte sibling digests
per fold round    num_queries x (2^arity - 1) ext3, then u32 count + sibling digests
```

Widths, point counts and counts come from the key (`Key.compactShape`) and from the bitmap and
heights already read, as in Rust's `compute_layout`. Field elements must be canonical (`< p`);
trailing bytes are rejected.

## Which protocol

The bytes do not say which transcript produced them. Ix proves and verifies them with the
**single-proof** protocol: `WideOuterBackend::prove_ref` / `verify_raw` call
`System::prove_committed` / `System::verify` (`verify_multiple_claims`), transcript domain
`multi-stark/v6/transcript/single`. A batch of one shard (`prove_one_shard`) carries the same
`Proof` but is made under `multi-stark/v6/transcript/batch` with a different first message
(`batchFirstMessage`: header count, bitmap after the fixed commitment, height count, message
count), the shard index absorbed after `γ`, and the batch residual check. The challenges differ,
so a proof valid under one protocol is rejected by the other (checked on the fixtures in both
Rust and Lean). The Merkle leaf and node keys are shared.

Lean has a verifier for each reading of the same bytes, decoded by the same decoder:

| verifier | protocol | checks | theorem |
|---|---|---|---|
| `Profile.verifyCompactSingleBytes` | single (what Ix ships) | `Profile.singleCheck`: `preambleChecks` of the one-shard view, then `Stark.verifyTensorMultiArity` with `challenger3V6Single` from `v6SingleInit` | `verifyCompactSingleBytes_soundness_ep1*` |
| `Profile.verifyCompactBytes` | batch of one shard | decode, `oneShardBatch claims p` (no messages), re-encode as bincode (`encodeBatch`), `Profile.verifyBytes` | `verifyCompactBytes_soundness_ep1*` |

## Canonicity

`decodeCompactWith` accepts bytes only if `encCompactProof` of the decoded proof gives them back
(Ix's `decode_outer_proof` makes the same re-encoding check), so
`decodeCompactV6_canonical : decodeCompactV6 sh b = some p → encodeCompactV6 p = b`: every proof
object has at most one accepted encoding. Freedom left in the proof object itself: none that
the verifiers accept twice for different objects except as the protocol allows (the grinding
witnesses at zero bits are pinned to `0` by `Profile.powWitnessesCanonical`; the pruned Merkle
proofs are fully consumed by `prunedMmcs`).

## Soundness of the one-shard reading

`P3/VerifyCompactBytes.lean`: for each preset (`compact400KBBalanced`, `ultraCompact400KBZk`
non-hiding, `compact400KBFast`) and each form (`_keyed`, `_keyed_field`, `_keyed_plain_field`,
`_noFixed_field`, `_noFixed_plain_field`), the hypotheses and bound of the corresponding
`verifyBytes_oneShard_soundness_*` theorem. Reduction: a compact adversary is, unchanged, a
bincode adversary whose proof bytes are `encodeBatch (oneShardBatch claims p)`; same queries,
same experiment; acceptance of the compact verifier is acceptance of the batch verifier on those
bytes, and `decodeBatch (encodeBatch b) = some b` (`P3/BatchRoundTrip.lean`) identifies the
decoded preamble with `compactBatchOf`.

## Soundness of the single-proof reading

These are the theorems about the bytes Ix ships. `P3/VerifyBytesCompactSingleEp1.lean` has
`verifyCompactSingleBytes_soundness_ep1{Balanced,UltraZk,Fast}_{keyed,keyed_field,
keyed_plain_field,noFixed_field,noFixed_plain_field}`. Each takes the same hypotheses and gives
the same bound as the corresponding `verifyBytes_oneShard_soundness_*` theorem. The event is that
`verifyCompactSingleBytesOf` accepts against an oracle agreeing with the final log while the
preamble of the decoded attempt (`compactSingleOf`) does not satisfy the statement.

The proof mirrors the hiding single-proof development and the transparent one-shard batch link:

* the grammar and the walk of the single transcript and of its fixed-commitment family
  (`P3/UnpinnedWalkSingle.lean`);
* the faithful byte-level computation of `Profile.singleCheckOf` (`P3/ByteFaithfulSingle.lean`);
* the transcript simulators, with at most 12 coordinate queries per byte-level query, at most 5
  of them squeeze queries (`P3/VerifyBytesCompactSingleSound.lean`,
  `P3/VerifyBytesCompactSingleKeyed.lean`);
* the ideal-model theorems of the single-proof verifier (`Exec/Stark/SingleMulti.lean`,
  `P3/GoldilocksExt3SingleMulti.lean`).

Both readings also have tight forms (`_tight`: bound `tightBound 1 N_T N SQ Q W` for adversaries whose
transcript load is at most `W`; `P3/VerifyBytesCompactSingleTight.lean`,
`P3/VerifyCompactBytesTight.lean`) and base-field forms (`_base`: statements over Goldilocks tuples
and tables; `P3/VerifyBytesCompactSingleBase.lean`, `P3/VerifyCompactBytesTight.lean`), mirroring
`P3/VerifyBytesUnpinnedMultiTight.lean` and `P3/VerifyBytesUnpinnedMultiBase.lean`.

The axioms of every headline theorem are pinned in `Audit128/CompactCodec.lean`. The signature of each headline
theorem is locked there by `#check @`.

## Shipped parameter sets

The compact codec is used only by the v3 Aiur shrinker (`AIUR_PROFILES`). Its parameter sets are
exactly `compact400KBBalanced` (the default), `compact400KBFast` (fast proof of work) and
`ultraCompact400KBZk` (`--compact`), each in both transparent and hiding mode. The fixtures
(`CertiFriTest/vectors/stark/v6-bytes/compact_*`) use exactly these parameters.

The v1 standalone shrinker (`DEFAULT_PARAMS` `(logBlowup 3, 78 queries, query PoW 20)` and
`COMPACT_PARAMS` `(4, 66, 20)`, binary folding, `logFinalPolyLen 0`) ships bincode
`Proof::to_bytes()` single proofs, not compact ones. It is out of scope because that path is
being removed: Catalog roots are routed through the v3 shrinker. If the path were kept, a
theorem for it would need four things:

* a decoder for bincode single proofs, with canonicity (the hiding branch's `Wire.decodeZkSingle`
  and `encodeZkSingle` show the pattern);
* the single-transcript byte link above, specialised to binary folding (`Stark.verifyTensor`)
  and built on the binary one-shard ideal theorems;
* Johnson-regime instances (θ, list size, numeric checks) at exactly `(3, 78, 20)` and
  `(4, 66, 20)`, with the bits each set achieves under the proved bound;
* fixtures at those sets.

## Lean and Rust decoders

* Lean requires `cap_height = 0` (one root per cap); Rust reads `2^min(cap_height, h)` roots.
  The keys the Lean verifiers accept have `cap_height = 0` (`Key.buildSystem`), as do Ix's outer
  parameters.
* Lean caps trace heights of unpinned keys at `2^(31 - log_blowup)` (`2^27` here); the
  multi-stark revision Ix pins (`d0d12be`) allows `2^28`. Proofs with a trace of `2^28` rows are
  decoded by both and rejected by Lean's verifier.
* Lean's verifier additionally rejects a nonzero grinding witness at zero grinding bits (Rust's
  FRI verifier does too, `pow_witnesses_admissible`) and, for `verifyCompactBytes`, a batch
  whose bincode lengths do not fit a `u64` (unreachable).
* Otherwise the two decoders accept the same byte strings: same layout, same canonical field
  check, same padding check, same log-arity schedule check, both reject trailing bytes; Rust's
  early "count exceeds input" checks only fail earlier on inputs that run out anyway.
* Not covered by either Lean verifier: Ix's envelope (`IXSTARK6\0` header, digests, the shrinker
  key pin) and the outer key's correspondence to the recursive verifier program.

## The hiding format

`decode_v6_zk` differs from the transparent decoder only in the layout parameters and the Merkle
multi-proof codec. `CertiFriP3/CompactZk.lean` instantiates `compactProof` with
`ZkKey.compactShape` and `compactHiding`:

* `ldeShift = 1`;
* a stage-2 mask matrix of width `3 (m - 1)`, opened at one point when `m > 1` circuits are active;
* a quotient randomizer of width `zk_randomizer_width`, opened at one point;
* a quotient width of `2 q_zk · 3`, with `q_zk = nextPowerOfTwo (max d 1)`;
* the hiding multi-proof: a `u16` number of salt groups (at most `64`), each a `u32` count of
  16-byte salts, then the transparent `u32` count and digests.

Unlike the transparent case, the hiding bytes and the bincode hiding single proof that
`Profile.verifyBytesZkSingle` reads are the same protocol: one hiding single proof under
`multi-stark/v6-zk/transcript/single`. So `Profile.verifyCompactZkBytes` decodes, re-encodes in
bincode (`encodeZkSingle`) and runs `Profile.verifyBytesZkSingleOf`.

`P3/VerifyCompactZkBytes.lean` states every `verifyBytesZkSingle_soundness_*` theorem
(29 of them) as `verifyCompactZkBytes_soundness_*`, with the same hypotheses, experiment and bound.
For imported hiding keys (the shipped use case), `P3/VerifyCompactZkBytesImported.lean` gives
`verifyCompactZkBytes_soundness_v6zk_imported_{field,plain_field,plain_field_base}_sq`.
The reduction is in `P3/CompactZkTransfer.lean`: the adversary is unchanged, acceptance carries
over, and the decoded attempt is the same by `decodeZkSingle_encodeZkSingle`. The decoder is
canonical (`decodeCompactV6Zk_canonical`). The presets do not grind in the commit phase, and the
hiding verifiers, like the transparent ones and Rust's, require every grinding witness at zero
bits to be `0` (`Profile.powWitnessCanonicalZk`, in `Profile.singleChecksZk` and
`Profile.preambleChecksZk`): `verifyCompactZkBytesOf_rejects_nonzero_pow` and its bincode and batch
forms (`P3/HidingCanonical.lean`).

The fixtures `CertiFriTest/vectors/stark/v6-zk-compact/{balanced,ultra,fast}` hold the
three-circuit hiding system (a fixed table and the boundary mask) at the three presets. In
`CertiFriTest/Stark/CompactZk.lean`:

* each compact proof re-encodes in bincode to Rust's `proof.bin` byte for byte;
* the verifier accepts each one and rejects the tampers;
* the proof with a commit witness of `1` (`commit_pow{,_compact}.bin`, written by Rust, whose
  verifier rejects it) passes every check but the canonical witnesses, and is rejected;
* the hypotheses of the hiding theorems evaluate to `true`.

The imported-key hypotheses, the commitment `KeygenZk.fixedRootZk sys T` included, are evaluated
on all three fixtures (`KeygenZkFixtures.importedKeyChecks`).
