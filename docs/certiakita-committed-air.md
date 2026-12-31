# Authenticating the GKR leaf from a committed multiplication trace

**This is a public reference backend. The proof reveals every trace
cell.** The arithmetic verifier now reduces [indexed GKR](certiakita-gkr-v2.md)
and fourteen Goldilocks multiplication gates to one scalar request at
a point on the original committed table. Its concrete opening backend
recomputes the 14-variable Akita commitment using the disclosed table.
A succinct opening, zero knowledge, full Ix verification and production
PCS security remain open.

The [sequential verifier](certiakita-sequential-qrom.md) adds an opt-in
transcript with extra work on two draws, decomposes the alternate-grid
event into four disjoint layer events and checks the first quadratic
opening message. Its new frame has a separate Lean acceptance theorem.
All IxCC results on this page concern the original 44,108 bytes.

## What a proof carries

The public [example](../Cryptix/CertiAkita/AirExample.lean) has
512 rows, eight distinct operand pairs repeated 64 times, and 32 columns.
The example pins the commitment, setup seed, range bus, challenges and
layout independently of stdin. The public bus derives from the eight
input pairs, with multiplicity 64 for each range cell in a period.
The layout uses the first nine address bits for the row. Column j starts
at offset 512·j. These columns hold

- 26 range cells for the two operands, quotient, remainder and carry,
- four overflow flags,
- two zero padding cells.

The [wire parser](../Cryptix/CertiAkita/AirWire.lean) fixes the shape
from the row count. Its encoding and decoding theorems cover all 32
field targets and every nonce. The sample has the following exact size.

| Region | Offset | Bytes |
| --- | ---: | ---: |
| Indexed GKR for 16,384 leaves | 0 | 8,796 |
| Nine row-coordinate nonces and one mixing nonce | 8,796 | 40 |
| Nine AIR sum-check messages with nonces | 8,836 | 1,476 |
| 32 quadratic column evaluations | 10,312 | 1,024 |
| Final column challenge nonce | 11,336 | 4 |
| 16,384 public cells, two bytes each | 11,340 | 32,768 |
| **Complete frame** | | **44,108** |

The 256-byte expected commitment is a separate public input. It uses
the existing [fp128_dense commitment](../Cryptix/CertiAkita/Fp128.lean)
and the public SHAKE256 setup stream. The opening request uses
the quadratic field with u² = 7. The existing Rust v8 opening protocol
does not consume this request. The [public adapter](../Cryptix/CertiAkita/AirPublic.lean)
checks the actual commitment, canonical cell widths, both padding
columns, point length and scalar evaluation. The [grid proof](../Proofs/CryptixProofs/CertiAkita/AirGrid.lean)
shows that the width, padding and gate conditions together characterize
a grid of native multiplication witnesses, including their auxiliary
cells. The arithmetic statement by itself does not impose an Ix program,
memory order or a particular operand sequence.

## How the reduction works

The verifier hashes the caller's anchor, row arity, bus challenges and
canonical commitment under `Ix-Akita-Q2-TR01`. For arities up to 252,
[binding_injective](../Cryptix/CertiAkita/AirBinding.lean) proves that
the hash input uniquely determines those four inputs. The public bus
entries enter the GKR root transcript separately. The verifier replays GKR with
`Ix-Akita-Q2-GK02` and uses `Ix-Akita-Q2-AI01` for subsequent challenge
requests. The [typed request framing](../Cryptix/CertiAkita/AirKeyCodec.lean)
is injective for a given row arity, before hashing.

1. Each active trace cell contributes one tag-16 LogUp entry. The
   six non-lookup columns have empty leaves. The [leaf identity](../Proofs/CryptixProofs/CertiAkita/AirLeaf.lean)
   splits the GKR point into a row point z and a five-bit column point.
   Interpolating the 32 row evaluations recovers the rational numerator
   and denominator at that exact point.
2. Draw a fresh test point y one coordinate at a time. Each step that
   would erase every continuation of a nonzero gate has at most one
   accepting scalar. Draw a mixing scalar λ. The first two coefficients
   of the discrepancy polynomial represent the numerator and denominator
   errors. The next fourteen represent the multilinear extensions of the
   [gate residuals](../Cryptix/CertiAkita/AirGates.lean) at y. A wrong
   leaf or surviving residual gives a nonzero polynomial of degree at
   most 15. See the [row and mixing proofs](../Proofs/CryptixProofs/CertiAkita/AirWeights.lean).
3. The [combined sum-check](../Cryptix/CertiAkita/AirRelation.lean)
   weights the leaf by the equality polynomial at z and the gate
   contributions by the equality polynomial at y. The [Boolean sum](../Proofs/CryptixProofs/CertiAkita/AirSum.lean)
   gives the claimed linear combination. The [individual degree](../Proofs/CryptixProofs/CertiAkita/AirDegree.lean)
   is at most three. The implementation reuses the degree-five AIR
   message profile.
4. At the final row point, bind all 32 targets before drawing r.
   Check the sum-check endpoint and use the five coordinates
   r, r², r⁴, r⁸ and r¹⁶. The [column proof](../Proofs/CryptixProofs/CertiAkita/AirMle.lean)
   gives degree at most 31 for a wrong target vector to match. Appending
   those coordinates to the row point produces one opening of the
   original contiguous table. The [request theorem](../Cryptix/CertiAkita/AirRequest.lean)
   also covers adversarial bytes. The callback receives the original
   commitment and the derived point, scalar and final digest.

## Security statement and its limits

For a fixed reference trace, context and commitment, let Q be the
number of quantum challenge queries, V the verifier query budget and
N = Q + 1 + V. Each answer is 512 bits. The two field limbs must be
canonical and the high 12 bits of the third limb must vanish. The
[per-key error](../Proofs/CryptixProofs/CertiAkita/AirMarks.lean) is
at most 31/2²⁶⁸, including work. The [program proof](../Proofs/CryptixProofs/CertiAkita/AirReplay.lean)
uses one finite oracle domain for GKR, AIR and batching, including
malformed inputs. The context hash and setup are deterministic.

[verify_reduction](../Proofs/CryptixProofs/CertiAkita/AirSecurity.lean)
bounds the joint acceptance event over the sampled ideal oracle and
the measured prover output.

```text
Pr[accepted and either the gate equations or native LogUp check fail]
  ≤ Pr[accepted false opening at the derived point]
    + 16 N² (31/2²⁶⁸) + 2 V/2⁵¹²
  ≤ Pr[accepted false opening at the derived point] + (N/2¹²⁸)² / 8.
```

The opening callback may use the same oracle. The [adaptive version](../Proofs/CryptixProofs/CertiAkita/AirAdaptive.lean)
also allows the statement, commitment and trace to vary after quantum
queries. Before sampling the oracle, assign two bus challenges and a
trace to each derived anchor. The adaptive bound also charges acceptance
when the selected challenges or trace differ from this assignment.
The bus entries themselves can vary without incurring this extra term.

The public example uses 83 draws, so the information term is at most
2⁻¹³¹ for Q + 84 ≤ 2⁶⁴. The [public opening theorem](../Proofs/CryptixProofs/CertiAkita/AirPublic.lean)
retains the probability of accepting a different disclosed grid with
the same commitment. The [pinned theorem](../Proofs/CryptixProofs/CertiAkita/AirExample.lean)
states this first as an alternate opening of the pinned digest.
`alternate_collision` identifies the two commitment inputs given the
setup and reference commitment equality. Both the native fixture and
Python replay check this pin. No numerical hardness guarantee is
assigned to this event.

The bound establishes the stated rational equation and native rows.
A production range argument needs its own challenge sampling and
multiset soundness proof. The example fixes the two bus challenges
and also checks the 16-bit disclosure directly. The ideal-oracle theorem
does not assign a random distribution to concrete BLAKE2b.

## Work and reproducibility

[Exact trace lengths](../Proofs/CryptixProofs/CertiAkita/AirCost.lean)
give 69,156 total challenge input bytes and 587 BLAKE2b compression
blocks at nine row bits. This excludes the initial context hashes,
setup expansion, commitment recomputation and prover nonce search.

| Row bits | GKR leaf bits | Draws | Compression blocks | Reduction bytes |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 14 | 83 | 587 | 11,340 |
| 16 | 21 | 166 | 1,494 | 22,968 |
| 20 | 25 | 224 | 2,262 | 31,392 |
| 22 | 27 | 256 | 2,723 | 36,096 |
| 24 | 29 | 290 | 3,242 | 41,128 |

At 22 row bits the reduction would leave 63,903 bytes for all other
data under the original strict 100,000-byte target. This is a layout
calculation. Only the nine-bit public opening was implemented here.
The row count differs from the inner WHIR blinding parameter and
from the four-bank Ix worksheet.

The prover [prepares complete BLAKE2b prefix blocks](../Cryptix/CertiAkita/HashPrefix.lean)
once per nonce search. [cached_eq](../Cryptix/CertiAkita/WorkSearch.lean)
proves that the bounded search gives the same result for all budgets,
including exhaustion. Every nonce supplies a nonempty suffix. The
[honest proof](../Proofs/CryptixProofs/CertiAkita/AirHonest.lean)
derives the packed point, value and callback invocation from raw
generation. Successful generation gives [public verifier acceptance](../Proofs/CryptixProofs/CertiAkita/AirPublic.lean).

In three paired native Lean runs on the same CPU, median proving time
fell from 15.022 s to 6.742 s with prefix reuse, a 2.23× speedup for this
stage. Both versions reproduced all 44,108 bytes in every run. The
baseline predates the equivalent total lookup and commitment comparison
used by the IxCC client. These timings include the prover's self-check
and exclude the separate commitment and public verification steps.

| Median over three runs | Direct hashing | Cached prefixes |
| --- | ---: | ---: |
| Setup and trace construction | 0.074 s | 0.071 s |
| Commitment | 3.606 s | 3.739 s |
| Proving | 15.022 s | 6.742 s |
| Public verification | 3.609 s | 3.613 s |

```sh
lake exe akita-air-check
python3 -B CryptixTest/CertiAkita/vectors/air_public.py
scripts/check-akita-qrom.sh
```

The native prover reproduces the [complete frame](../CryptixTest/CertiAkita/vectors/air_public.bin)
byte for byte. Its SHA-256 is
`158a2263d6a2f1f93e1d512e273846f3ab219d1b6e4ae3eada490eee98b4ec5c`.
The [Python replay](../CryptixTest/CertiAkita/vectors/air_public.py)
recomputes the public cells, Akita commitment, all challenge draws,
child columns, 32 targets and packed scalar. It checks the supplied
nonces without repeating the search. It rejects 100 mutations.
The [audit module](../Proofs/CryptixProofs/CertiAkita/AuditAir.lean)
pins the deterministic and probability statements.

## IxCC client

The [client](../scripts/check-akita-outer-ixcc.sh) selects
`Cryptix.CertiAkita.OuterAir.Example.verify` with `--air`. Its theorem
is [Example.accepts](../Cryptix/CertiAkita/AirExample.lean). A modeled
successful execution printing `#1` must have consumed the exact frame.
The theorem identifies the setup, the request produced from the prefix,
the 14-coordinate point and a canonical decoded grid with zero padding.
It proves that recomputing the commitment gives the pinned value and
that the grid evaluates to the requested scalar. Lean separately checks
`Example.modeled_blake` and `Example.pinned_bound`. The former specializes
the modeled verifier to the executable hash. The latter quantifies over
ideal oracles and retains the alternate-grid term.

The export supplies a closed base-field zero as a typed witness for
the setup sampler. Two source changes keep the verifier inside the
compiler's supported subset. [same_iff](../Cryptix/CertiAkita/AirPublic.lean)
proves that comparing all 16 words is exactly commitment equality.
[target_eq](../Cryptix/CertiAkita/Air.lean) proves that total recursive
indexing preserves the default on missing entries. This avoids importing
an unused panic formatter. IxCC and its grounding checks are unchanged.

The compiler grounded the stdin verifier in mode `0x03` with the
certificate embedded. The 160 MiB limit applies to the environment
decoder. The proof budget applies to the stdin frame. All sizes below
are in bytes.

| Item | Bytes |
| --- | ---: |
| Public proof on stdin | 44,108 |
| Binary environment, 18,000 constants | 138,659,332 |
| Anonymous theorem environment, 18,082 constants | 78,569,526 |
| Replay certificate | 47,791,275 |
| x86-64 Linux executable including the certificate | 188,331,776 |

Both the detached certificate replay and the grounded `verify-exe` check
passed. The latter used the expected target and environment root from
the paired export. The independently built Route D checker returned 0
on the complete artifact and 3 on each negative test, a changed ELF
and an incorrect theorem digest. The executable accepted the public
input and rejected all 13 [negative cases](../scripts/akita-ixcc/fixtures.py)
on both CPU hosts. The SHA-256 of this ELF is
`03a513b860eb27ebe3663536861108411180b9c8386ca5654a99a417783e582e`.

In one local run on an AMD Ryzen AI 9 HX 370 the executable accepted
the honest frame in 48.104 s with 17,856 KiB peak resident memory.
The measurement starts at process launch, includes setup and commitment
recomputation and ends at process exit. It excludes certificate replay.
The compiler's stdin verifier has a different cost from the native Lean
code above.

Use Lean 4.37.1 and Ix revision
`10574de6504530bc41b36917843c86ba17bcdab6` in the isolated Ix 0.7
checkout. Build and pin derivation each return 5 on successful partial
checks. Review the four pins independently before using the full
Route D check, which must return 0. Values from the same artifact
alone cannot authenticate the expected statement.

```sh
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --air --build
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --air --derive-pins
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --air --route-d "$target" "$envRoot" "$thmDigest" "$theorem"
python3 scripts/akita-ixcc/fixtures.py --air .lake/akita-air-ixcc/verify
```
