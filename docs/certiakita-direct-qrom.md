# Direct CertiAkita QROM proof status

## Constructive recovery option

[The fork recovery theorem](certiakita-fork-recovery.md) constructs the
second carry from measured responses using the actual PLane03 addresses.
[The measured controller](certiakita-retry-controller.md) realizes the
joint retry law with B = (1 + R)(Q + 1,592 + L) queries. For B ≤ 2¹²⁸,
[Control.pinned_metered](../Proofs/CryptixProofs/CertiAkita/DirectControlMetered.lean)
charges the covered oracle terms, including the family PFold03 scan,
at most `(B/2^128)² / 6`. Its separate costs include earlier comparisons,
a full-family matrix scan, readout and decoder failures, overlap and
finite retries. The finite circuit construction still has very large
controlled-gate costs. No numerical end-to-end claim follows yet.

## Recorded readout theorem

[Check.pinned](../Proofs/CryptixProofs/CertiAkita/DirectTailCheckPinned.lean)
covers the third signed tape and the energy product. Its covered
oracle term is `(289/16384) ((Q+81)/2^128)²`. The remaining
[private readout test and comparison costs](certiakita-third-readout.md)
include measurement, computation, matrix, digest and overlap terms.
The check still returns a pending opening. No release route is enabled.

## Product reduction after the line

[Route.pinned and the third commitment](certiakita-packed-tail.md)
extend the conditional bound through a 1,992 or 2,060 byte message.
Rust and Lean agree on synthetic A26 and C30 inputs. The third
evaluation remains pending. The covered oracle term for this extension
is `(225/16384) ((Q+81)/2^128)²`, plus the explicit computational,
recovery and disturbance costs. The six native packages and the
earlier oracle prices below cover the prefix through the line.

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

## Pinned PCS reduction

The [measured evidence proof](certiakita-measured-evidence.md) now
specifies all five comparison programs and their output checks.
[Pair.pinned_sound](../Proofs/CryptixProofs/CertiAkita/DirectPairSound.lean)
separates the short-vector and fixed-hash games at explicit resource
reservations. It can charge the weighted number of disputed keys
without selecting a frequency threshold. This remains conditional on
the measurement plan, program realizations and numerical game limits.

The [signed-fold theorem](certiakita-signed-folds.md) now places both
signed lane vectors on the same oracle as the range, product and line
queries. [Physical.pinned_fresh](../Proofs/CryptixProofs/CertiAkita/DirectSignedSound.lean)
bounds failure of the live-column opening relation. The covered
oracle term is at most `(193/16384) × ((Q+81)/2¹²⁸)²`. It also charges
unfinished recovery, physical disagreements, four comparisons of
fresh preparations, and readout disturbance. The executable still
ends with a pending packed claim.

The [fold proof](certiakita-fold-equations.md) now derives all
1,889 lower rows and all five signed evaluations per fold. It
recovers the first successor scalar from the child's partial
evaluations when they match the first array. The pinned result
[Fold.pinned_reduction](../Proofs/CryptixProofs/CertiAkita/DirectFoldPinned.lean)
bounds continuation without a live array meeting the commitment and
the original arithmetic request. It retains measured failures,
conditional disagreement, readout disturbance and the joint oracle
term. The arithmetic verifier is still a selected callback.

## Range, product and line bound for a fixed signed tape

[Product.native_iff](../Proofs/CryptixProofs/CertiAkita/DirectProductConcrete.lean)
connects the pinned native reader to the experiment at BLAKE2b-512.
The reader checks malformed inputs and the byte cap as well as successful
runs. The probability theorem uses a single random oracle. The adversary
may make Q coherent queries before selecting a packet. A continuation
may inspect the outcome, the table and the resulting packed claim.

[Product.native_reduction](../Proofs/CryptixProofs/CertiAkita/DirectProductJoint.lean)
bounds a joint event for the externally selected input, on the original
probability space without conditioning on success.

```text
Pr[continued and Recovered fails]
  ≤ Pr[continued and Required fails] + (65/16384) × ((Q+81)/2¹²⁸)²
```

* **Required** checks both registered lengths, the evaluation of the
  first successor at the first product endpoint and the final packed
  evaluation of the second successor.
* **Recovered** includes both digit alphabets, all ten signed lane
  evaluations, the evaluation entering the line, the packed claim and
  both lower matrix identities. The ten lane evaluations were premises
  in the [range and line result](../Proofs/CryptixProofs/CertiAkita/DirectSequenceNative.lean).
* **Registration** uses a fixed rule per edge indexed by commitment.
  It may depend on other oracle answers. The rule masks the edge's own
  range and product regions and the line region. The
  [ordering proof](../Proofs/CryptixProofs/CertiAkita/DirectProductOrder.lean)
  and [physical labels](../Proofs/CryptixProofs/CertiAkita/DirectProductLabel.lean)
  keep this restriction explicit.

The [batch argument](../Proofs/CryptixProofs/CertiAkita/DirectProductBatch.lean)
uses the actual projected weights. The upper five coefficients are
the lane discrepancies. The first 1,889 powers yield an identity
`MatrixHolds` for every batching scalar. [Fold.equations_iff](../Proofs/CryptixProofs/CertiAkita/DirectFoldEquations.lean)
now identifies this statement with the individual equations in the
same order. The [reports](../Proofs/CryptixProofs/CertiAkita/DirectFoldReport.lean)
give the compression, response and scalar conclusions on both arrays.

The range checks and the line cost at most 2⁻¹⁴ times the squared
factor. Each [product argument](../Proofs/CryptixProofs/CertiAkita/DirectProductQrom.lean)
costs at most `16 (Q+30)² × 1893/2²⁸⁰ + 58/2⁵¹²`, bounded by 1/512
times that factor. The [priced calls](../Proofs/CryptixProofs/CertiAkita/DirectProductMeter.lean)
on success total 199 for A and 207 for C. The shift 81 comes from
the largest single range check plus readout. The arithmetic callback,
root, seeds, lane draws, session updates and eventual terminal are
outside this error accounting.

## From measured outcomes to arrays

[Readout.native_recovery](../Proofs/CryptixProofs/CertiAkita/DirectProductNative.lean)
records two labels using controlled copies at the same Q. It bounds
the probability of continuing by the sum of the following terms.

1. Measured outcomes with two identified arrays satisfying the conclusions.
2. [Local failures](../Proofs/CryptixProofs/CertiAkita/DirectProductRecovery.lean)
   including weak bounded openings under the shared setup, matching
   layouts and the two remaining scalar checks.
3. [Disagreement](certiakita-extract-registry.md) at each commitment
   key, weighted by the conditional distribution at that key.
4. The joint oracle term above and [measurement disturbance](certiakita-extract-disturbance.md).
   With the required prediction guarantees the latter costs at most
   `2√ε₁ + 2√ε₂`. A separate bound uses the suffix operators.

This theorem quantifies over a readout plan. It supplies no plan with
small losses. The paired reduction
gives a finite comparison process for each disagreement term. Concrete
classical programs and their resource-indexed game limits remain open.

The [shared stopping bound](certiakita-extract-repeat.md) uses a single
allowance of 2dK fresh attempts for eligible width sum K and certified
gap at least 1/d. One fixed site of width 1,024 needs an allowance of
2,048d in this bound, down from 25,165,824d. This comparison concerns
proof allowances only. For two levels the [retained tree](certiakita-extract-tree.md)
uses at most `1+S+(m+1)R` preparations for m parent lanes, S parent
attempts and R attempts per expanded branch. It charges child failure
and incompatibility. The [instruction meter](certiakita-extract-meter.md)
and [retry accounting](certiakita-extract-attempts.md) include failed
attempts. The selection rule, reconstruction, callbacks and numerical
losses still need production instantiations.

## Remaining release gates

1. **Final opening.** Authenticate the third evaluation under C3 with
   no witness replay. Account for the last edge,
   terminal inner state, trace, response bounds, nonce, aborts and every
   envelope byte. Require one complete packet under the cap.
2. **Fold consistency costs.** Bound the remaining hash and matrix
   disagreement events on the shared setup. Realize the recorded
   circuit, five earlier postprocessors, the third decoder and both new
   signed comparison programs. Bound the weighted
   disagreement factors or their alternative rare-key charges.
3. **Adversarial registration and extraction.** Produce useful readouts
   from the hidden multilayer commitments and recover the live cells. Account for collapsing,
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
