# Linked sumcheck in the quantum random oracle model

The [seven-family extension](certiakita-link-channel.md) now also
prices the sampling event. This page describes the sumcheck component
in isolation and its original four-family oracle.

The public Ix verifier checks 20 quintic evaluations against one
Akita opening. The [linked certificate](../scripts/akita-ixcc/CheckLinkedCertificate.lean)
now includes a QROM bound on the quadratic sumcheck inside that
verification. Its seven-argument verifier premise and the proof
bytes are unchanged.

**The result falls short of the 128-bit target.** The hash outputs
are 512 bits in this experiment. The active sumcheck uses one
128-bit field element per round. The [hash-width audit](certiakita-hash-widths.md)
also identifies shorter digest bindings elsewhere in the protocol.

## Statement and price

Fix a machine, its full aggregation key, the expected output digest,
and a candidate interpretation X assigning a matrix to every
commitment root. A Q-query quantum prover selects all four sections
by measurement. Let N = Q + 36. For N ≤ 2⁶⁴ the
[Ix theorem](../scripts/akita-ixcc/CheckLinkedSecurity.lean) gives

```text
Pr[accepted and some scaled cell or column claim is incorrect]
    ≤ Pr[accepted and (opening error or sample error)]
      + N² / 2¹⁰⁸ + 286720 / 2⁵¹².
```

A correct result means that every centered residue of four times a
cell meets the 2⁸⁵ bound, and every one of the twenty AIR targets
equals its decoded column evaluation. The same X, verifier,
measurement and oracle appear on both sides. X is fixed before the
experiment. The theorem does not extract X from an Akita commitment.

* An **opening error** means that the PCS value differs from X at
  the derived point.
* A **sample error** includes a collision of the column mixer or an
  accepted algebraic discrepancy in the integer reports or sign
  probes. The [interactive bound](../Proofs/CryptixProofs/CertiAkita/LinkOutcome.lean)
  is for independent uniform sampling with a fixed reporting strategy.
  The sample selected by the bytes remains in the residual probability.

The [exact price calculation](../Proofs/CryptixProofs/CertiAkita/LinkPathBound.lean)
also proves that this upper bound on the sumcheck term exceeds one
at N = 2⁶⁴. It therefore cannot establish the requested guarantee over
that range. This is a limitation of the estimate. It supplies no lower
bound on a prover's success probability.

## Which queries are covered

The [address type](../Proofs/CryptixProofs/CertiAkita/LinkDigestSpace.lean)
admits all 16-byte personalizations and variable-length messages up to
1,048,956 bytes. Distinct logical keys have distinct encoded inputs.
The size includes each eight-byte length prefix. The experiment routes
the following calls through one uniform 512-bit function.

| Personalization | Message bytes | Input |
| --- | ---: | --- |
| `IX.Akita.LSeed01` | 380 + AIR length | Outer context, root, AIR proof, public nonce |
| `IX.Akita.LBody01` | 17,984 | Seed and 17,904 report bytes |
| `IX.Akita.LStep01` | 124 | Previous digest, round number, two fp128 coefficients |
| `IX.Akita.LDraw01` | 96 | Step digest, index **3**, trial number 0 through 15 |

Queries outside this subset are allowed in superposition. The
[complement theorem](../Proofs/CryptixProofs/CertiAkita/LinkMaskAmbient.lean)
can fix the other answers while retaining Q active queries. The
current verifier uses its ordinary deterministic implementations
for the Goldilocks mixer, sign vectors, draw indices 0 through 2,
session finalization, AIR and Akita replay. The extended model
includes the mixer, signs, batching challenges and session digest.
AIR and PCS calls remain separate.

The [specialization proof](../Proofs/CryptixProofs/CertiAkita/LinkPathSecurity.lean)
substitutes the concrete personalized BLAKE2b function and recovers
the exact executable result, including rejection. This equality does
not assign an ideal distribution to BLAKE2b.

## Why the order of queries matters

1. The [header reconstruction](../Proofs/CryptixProofs/CertiAkita/LinkHeader.lean)
   reads the public statement, AIR results and signed reports before
   any round body can influence the comparison. The
   [policy](../Proofs/CryptixProofs/CertiAkita/LinkPathPolicy.lean)
   determines the initial sum and the product of the two multilinear
   extensions from this prefix.
2. The [cube proof](../Proofs/CryptixProofs/CertiAkita/LinkCube.lean)
   relates the low-bit-first point to both matrices. The first correct
   successor of a false partial sum must be a root of a nonzero
   polynomial of degree at most two. At most two field values work.
   Sixteen canonical rejection trials give a conservative fraction
   of at most 32/2¹²⁸ per fresh row.
3. The verifier absorbs a step digest separately from drawing the
   challenge. Past draws are absent from later hash inputs. The
   [masking proof](../Proofs/CryptixProofs/CertiAkita/LinkMask.lean)
   randomly colors the draw rows. When the selected digest is new,
   a fraction at least 1/128 of colorings expose the selected row
   while freezing at most 31 previous rows. A repeated digest is
   charged by the recorded chain's collision event. This argument
   permits the adversary to query the rows out of order.
4. The chain recorder uses at most two header queries, 32 step queries
   and one vector query for the selected counter row. The quantum
   simulation charges one additional prover call. The
   [price proof](../Proofs/CryptixProofs/CertiAkita/LinkPathPrice.lean)
   includes all 32 round choices, the masking loss, the row fraction
   and the recording error. These 35 verifier queries are for the
   proof's recorder only. They do not measure the cost of a complete
   verification or a lattice extractor.

## Certification boundary

The [replay and export instructions](certiakita-linked-opening.md#reproduce-on-a-cpu-build-host)
apply to the enlarged theorem. The earlier memory-prefix theorem
and this sumcheck theorem quantify over different experiments. Adding
their two numbers would leave a gap. Full certification still needs a
production challenge schedule, a joint transcript bound, hidden-fold
extraction and computational budgets, the Ix execution correspondence,
and the executable Route D artifact. The current public proof also
exceeds the byte cap. Route B privacy is a separate requirement.
