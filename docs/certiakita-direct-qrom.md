# Direct CertiAkita QROM proof status

## What a verifier can check today

The v3-p275-b2 handoff contains six real CheckEnv cases. Independent
Rust and compiled Lean backend readers reproduce both folds and the
conjugate-line output. The result is one **pending** packed evaluation
under the second successor commitment. The detached tests compare
the request with the arithmetic team's output. Only the integrated
interface derives that request from the selected arithmetic checker.

| Case | Committed live cells | Measured bytes through the line | Coordinates left | Room through byte 99,999 |
|---|---:|---:|---:|---:|
| leaf-a | 120,556,032 | 53,793 | 22 | 46,206 |
| base-a | 122,803,712 | 53,793 | 22 | 46,206 |
| arithmetic-a | 133,250,048 | 53,857 | 22 | 46,142 |
| containers-a | 185,680,384 | 53,857 | 22 | 46,142 |
| leaf-c | 922,058,240 | 60,724 | 23 | 39,275 |
| base-c | 950,237,184 | 60,724 | 23 | 39,275 |

Counts include heights, native arithmetic, F, both public reductions
and the line message. They exclude the remaining opening and envelope.
The two selector coefficients are part of the derived claim. They are
not free coordinates or extra prover inputs. The [size analysis](certiakita-trace-line.md)
explains the restrictions of the earlier dense geometry. The 99,192 B
example is conditional on an unimplemented reduction to 8,192 digits.

## Full-width provisioning and input

[DirectNative](../Cryptix/CertiAkita/DirectNative.lean) takes separate
64-byte identities for the package, standalone key and segmented VK
authentication. The first two are raw BLAKE2b-512 digests of the full
files. The third is the externally selected Option 1A value. None is
accepted from a serialized request. The public context starts with
`Ix.Akita.Native.v2`, then five LE64-length-prefixed fields in order.

1. The literal entry `IxVM::verify_claim`.
2. The package digest, at offsets [52,116).
3. The standalone key digest, at offsets [124,188).
4. The full canonical 160-byte leaf row.
5. One height byte per circuit.

Four LE64 words follow for live cells, rank, lookups and nv. The
context is 673 B for A and 628 B for C. The 32-byte package context
from v2-p275 is a regression control. Changing those bytes requires
fresh roots and arithmetic challenges. The root hash takes eleven
compression blocks for both roles. Provisioning, VK authentication
and the native arithmetic verifier are outside the backend hash count.

[DirectNativeExact](../Proofs/CryptixProofs/CertiAkita/DirectNativeExact.lean)
proves that equal context bytes recover the complete package, key,
profile, statement, heights and layout. It also verifies that the
full root query fits the physical oracle address space. The fixture
digests are conformance pins and confer no release authority.

## Security statement and its limits

[Sequential.checkEnv_iff](../Proofs/CryptixProofs/CertiAkita/DirectSequenceNative.lean)
identifies concrete full-width replay with a record of the sequential
experiment. Its companion `scope` connects that record to the full
statement, segmented VK label, claims, input context and byte count.
[execute_blake](../Proofs/CryptixProofs/CertiAkita/DirectSequenceConcrete.lean)
covers rejection and success, including the byte cap and malformed
transcripts.

[Sequential.native_reduction](../Proofs/CryptixProofs/CertiAkita/DirectSequenceNative.lean)
and [Sequential.reduction](../Proofs/CryptixProofs/CertiAkita/DirectSequenceQrom.lean)
bound a joint event for a Q-query quantum prover. The covered portions
are both range samplers, both pairs of range sum-checks and the
conjugate switch. The bad event on continued runs is an out-of-range
digit in either registered vector or a false evaluation entering the
line. Its probability is at most

```text
Pr[the required lengths or evaluations fail on the same continued run]
+ 2⁻¹⁴ × ((Q+81)/2¹²⁸)².
```

The required data are the exact registered lengths, five evaluations per
vector and the final packed evaluation on the second vector. This is
a reduction to those obligations, with their failure probability
still explicit. Honest recovery of an array from an adversarial
commitment has yet to be proved.

The [range program](../Proofs/CryptixProofs/CertiAkita/DirectRangeProgram.lean)
uses at most 3n+2 calls per edge, including aborts. Counting one line
draw gives 146 calls for the two A checks or 152 for C on success.
The calculation uses separate event bounds on the same physical
oracle. The largest range check uses 80 calls, giving the Q+81 term
with final adversary readout. That term is not the query count of
the full verifier.

The prover may choose the packet after coherent access. A registered
array is a function of its commitment and answers outside its own
range region and the line region. The second range input can use all
first range responses. The line uses both. Exact query separation
follows from [length framing](../Proofs/CryptixProofs/CertiAkita/DirectRangeFrame.lean),
[the physical labels](../Proofs/CryptixProofs/CertiAkita/DirectRangeQueries.lean)
and [the replay order](../Proofs/CryptixProofs/CertiAkita/DirectSequenceOrder.lean).
The model lets surrounding computations depend on other responses
and earlier results. The concrete specialization runs the existing
arithmetic callback and product checks. No security cost for these
surrounding computations is included in this theorem.

## Remaining release gates

1. **Final opening.** Authenticate the packed evaluation against the
   same commitment with no witness replay. Account for the last edge,
   terminal inner state, trace, response bounds, nonce, aborts and every
   envelope byte. Require one complete packet under the cap.
2. **Product and fold soundness.** Prove each fast public projection
   represents all 1,894 affine equations on its actual layout. Price the
   batching and product draws in the joint QROM. Reduce the ten pending
   range evaluations and both matrix paths to authenticated openings,
   retaining any actual disagreement events.
3. **Adversarial registration and extraction.** Construct the registries
   from the hidden multilayer commitments. Account for collapsing,
   shared setup, response and compression paths, readout loss, incompatible
   openings and the extractor's concrete time and query budgets.
   Instantiate a reviewed p275 parameter certificate and retain explicit
   computational assumptions at those budgets.
4. **Native statement and total error.** Replace the callback premise
   with the pinned Aiur arithmetic and LogUp theorem, prove the actual
   CheckEnv relation, authenticate the release pins, and compose the
   complete error curve including all challenge, hash, work and
   computational terms. A random-oracle bound does not by itself
   certify a fixed hash implementation.
5. **Route D.** Ground the complete accepting verifier through IxCC and
   verify the matching ELF, binary and theorem objects under four reviewed
   pins. Earlier range-only artifacts do not cover this interface.

Route B privacy is independent. It needs the actual hiding boundary,
joint simulator, metadata, abort and retry behavior, quantum side
information and oracle view. Neither F9 0D nor F9 0E is enabled.
