# AKR1 public root certificates

**Only use public inputs.** Anyone with a covered honest certificate
can recover the complete source grid. AKR1 is a separate experiment
with the dimension-two Lean reference. It has its own acceptance
predicate and no Ix wire tag. Its theorem does not certify the Rust
fp128 profiles, zero knowledge or the original Akita PCS.

## What Lean proves

The measured output of a finite quantum prover selects the commitment,
point, value and packet, including the nonce. In Q rounds it can query
each of two independent random functions once per round. The registers
share one state, with arbitrary unitaries before, between and after
calls. One function supplies the tagged reference oracle. The other
supplies a 512-bit word per root request and slot. The answer update
is an involutive permutation taking the blank to the answer, with XOR
in the concrete example.

Let B = 2^vars be the number of blocks, with B ≤ 256. The
[joint theorems](../Proofs/CryptixProofs/CertiAkita/RootJoint.lean)
give two bounds. Each concerns a joint event over the sampled functions
and the prover's measurement.

| Event together with packet acceptance | Sufficient slots k | Probability bound |
| --- | ---: | ---: |
| No weak opening exists on the authenticated paths, with a valid half | 264 | `((Q+1)/2^128)² / 2` |
| The executable extractor fails to return a certified weak source | `264 + vars + 4^B / 2` | `((Q+1)/2^128)² / 2` |

For [two blocks](../Proofs/CryptixProofs/CertiAkita/RootExample.lean),
273 slots suffice for recovery, with probability of the second event
at most 2⁻¹²⁹ when Q+1 ≤ 2⁶⁴. The recovery requirement grows to 394
slots at four blocks and 33,035 at eight. This growth limits the
experiment to small tables.

## Verification and extraction

The [codec](../Cryptix/CertiAkita/RootPacket.lean) reads the four ASCII
bytes `AKR1`, the canonical original opening and k vectors of 2 × n
ring elements. The caller fixes setup, shape, nonce budget, packing
response cap and k. No schedule or challenge tape comes from the packet.

1. [Check the original opening](../Cryptix/CertiAkita/RootBase.lean)
   and solve the public terminal equations. Reject failed solves.
   Require canonical path digits, matching public payloads, the native
   equations for the original root draw and the response bound.
2. [Bind the extra request](../Cryptix/CertiAkita/RootChallenge.lean)
   to the public inputs, original opening context, replayed point,
   nonce and both recovered paths. Check every response directly
   against those same paths. These extra native checks replace reliance
   on the original sum-check error estimate for this certificate.
3. [Recover each block](../Cryptix/CertiAkita/RootPairs.lean) from
   two observed sign vectors differing only by the prescribed flip
   at that coordinate. The pairs can be disjoint. The algorithm scans
   at most k² index pairs per block and needs no further prover run.

[`extract_sound`](../Cryptix/CertiAkita/RootSound.lean) binds the result
to the same opening bytes. Its blocks reproduce both payloads, evaluate
to the public scalar at the supplied point and obey the scaled bounds
of `FoldExtract.WeakOpening`. The theorem leaves uniqueness and
canonical source digits for adversarial packets open.

[`verifyPacket`](../Cryptix/CertiAkita/RootVerifier.lean) checks all
responses. The stronger `verifyCovered` also requires successful recovery
and gives a deterministic guarantee under any oracle functions.
[`augment_complete`](../Proofs/CryptixProofs/CertiAkita/RootHonest.lean)
requires a successful honest opening and terminal solve, a signed root,
q > 2, at most 256 blocks, positive k and packing cap at least twice
the block count. Every extra oracle then yields a verifying packet.
Coverage is a separate test. Upon honest recovery,
[`original_table`](../Cryptix/CertiAkita/RootGrid.lean) identifies
every entry in the original grid.

## Why the slot counts differ

At each coordinate the flip partitions the 4^B challenges into pairs.
If a weak opening does not exist on fixed paths,
[some coordinate has no accepting pair](../Proofs/CryptixProofs/CertiAkita/RootSupport.lean).
At most half the challenges then admit a response. For k fresh words
the fraction of compatible tuples is at most 2⁻ᵏ.

For executable recovery the sample itself must include pairs. Missing a
pair at a coordinate means choosing at most one endpoint of each pair.
There are `2^(4^B / 2)` ways to choose sides. A union over the coordinates
gives a [failure fraction](../Proofs/CryptixProofs/CertiAkita/RootCoverage.lean)
of at most `B × 2^(4^B / 2) / 2^k`.

The [adaptive reduction](../Proofs/CryptixProofs/CertiAkita/RootBounds.lean)
conditions on the entire first oracle and allows the prover to depend on
it. For either fraction ε the [indexed simulation](../Proofs/CryptixProofs/CertiAkita/VectorOracle.lean)
charges at most `16 (2Q+2)² ε + 2 / (2^512)^k`. Averaging over the
first domain preserves this bound. The
[statement locks](../Proofs/CryptixProofs/CertiAkita/AuditRoot.lean)
pin the events, resource hypotheses and verifier interfaces.

## Original single-root verifier

[`Tagged.source_bound`](../Proofs/CryptixProofs/CertiAkita/AdaptiveRoot.lean)
retains the earlier branch residual and algebraic error. It separately
charges conflicting paths or support above a threshold δ. The remaining
estimate is `16 (Q+2)² δ + 2/2^512`. At δ = 1/2 this is at least 32.
Direct averaging gives 1/2 for the conflict-free root term at zero
adversary queries. These inequalities describe limitations of the
bound. A production proof still needs computational path binding
and efficient extraction across challenges without disclosing the grid.

## Reproduce

The [cap-one fixture](../Proofs/CryptixProofs/CertiAkita/RootWitness.lean)
uses q = 131,071, a 3,247-byte opening, a four-byte header and
273 × 108 response bytes. The resulting 32,735-byte packet has a
kernel-checked acceptance and recovery witness. The
[2,360-byte nonzero fixture](../CryptixTest/CertiAkita/RootVerifier.lean)
uses q = 13 and two disjoint pairs among the last four slots. It
recovers entries 1 through 8 and evaluation 12. A constant-oracle
control passes the response checks but fails coverage. The fixtures
are deterministic test inputs, distinct from the uniform experiment.

Run from the repository root with a fresh directory for export.

```sh
scripts/check-akita-qrom.sh
cd Proofs
lake env lean --run ../scripts/CheckAkitaRoot.lean --export root-fixtures
lake env lean --run ../scripts/CheckAkitaRoot.lean --check root-fixtures
```
