# Indexed GKR for CertiAkita

**Lean now bounds all GKR layers in one quantum random oracle.** The
new V2 transcript is opt-in. The public example verifies the final
leaf by reading the whole table. A succinct Ix application still needs
to authenticate that leaf against its committed trace and prove the
link to the original claim. V2 adds no Ix tag, production Akita PCS
security rating or privacy guarantee.

## Precise claim

Let Q count the prover's standard quantum oracle queries, V count the
verifier's challenge requests and N = Q + 1 + V. The extra query
accounts for the final quantum unitary before measurement. The prover
can select its proof bytes and statement adaptively. Fix a reference
leaf table at each public anchor before sampling the oracle. Under
that condition [verify_reduction](../Proofs/CryptixProofs/CertiAkita/OuterV2Security.lean)
proves

```text
Pr[verification accepts and the supplied boundary is wrong]
  ≤ Pr[verification accepts an incorrect leaf evaluation]
    + (N / 2^128)^2 / 32.
```

The leaf event requires the same replay, point, numerator, denominator
and successful callback. The callback may use the prover's output and
the same oracle. The bound is on the joint event, with no conditioning
on verification succeeding.

[verifyTableWith](../Cryptix/CertiAkita/OuterV2Table.lean) checks
the leaf by evaluating the full table. For a fixed public context and
table, `fixed_table_64` bounds acceptance together with failure of the
native [LogUp verifier](../Cryptix/CertiAkita/OuterLogUp.lean) on the
same transmitted denominator by 2⁻¹³³ when N ≤ 2⁶⁴. The adaptive version
`table_bound_128` requires that statements with the same anchor refer
to the same leaf function. No binding of a real PCS is assumed in the
fixed-table example.

### From bytes to the probability bound

1. The [verifier](../Cryptix/CertiAkita/OuterV2.lean) checks the configured
   depth and exact length, reads the canonical root denominator and derives
   the public numerator. It checks a binary root for odd depth, then
   four-way layers. [program_run and program_cost](../Proofs/CryptixProofs/CertiAkita/OuterV2Replay.lean)
   cover rejection paths as well as accepted frames.
2. Each [query](../Cryptix/CertiAkita/OuterKey.lean) includes the type of
   request, fan, depth, remaining four-way layers, anchor and complete
   point. Sum-check requests include the mixing scalar and the nested
   chain key. Folding requests include all the children. The high fold
   binds the previous digest. The [encoding proof](../Cryptix/CertiAkita/OuterKeyCodec.lean)
   gives injectivity and a 16,746-byte maximum input length. This is a
   property of the preimages.
3. All four query kinds share one uniform function with 512-bit answers.
   The executable specialization uses BLAKE2b-512 with personalization
   `Ix-Akita-Q2-GK02`. The initialization digest uses the existing
   `Ix-Akita-Q2-GR01` rule. It is deterministic in this experiment.
   The work test requires the high 12 bits of the third 128-bit slot to
   vanish. The first two slots must be canonical field coordinates.
   Failed work and invalid draws reject the submitted frame.
4. [Mixing and interpolation](../Proofs/CryptixProofs/CertiAkita/OuterCoins.lean)
   can hide a fixed discrepancy at at most one scalar. A four-way low
   draw must restore both pairs simultaneously. The sum-check polynomial
   degree is at most five. Thus the [per-key fraction](../Proofs/CryptixProofs/CertiAkita/OuterV2Marks.lean)
   of marked answers is at most 5/2²⁶⁸, counted over all digest words.
5. On a trace with no marked answer, [backwards induction](../Proofs/CryptixProofs/CertiAkita/OuterV2Layers.lean)
   recovers both low interpolants from a correct final node, then the
   exact children, the weighted parent and finally the unmixed parent.
   Repeating through the tree recovers the original boundary. The
   [functional root](../Proofs/CryptixProofs/CertiAkita/OuterReference.lean)
   agrees with the native tree, including its pole checks. One recording
   bound for the full trace charges `16 N² (5 / 2^268) + 2 V / 2^512`.

## Public byte example

The [pinned verifier](../Cryptix/CertiAkita/OuterV2Pinned.lean)
accepts exactly 1,392 input bytes in its frame. The first 32 encode a
variable public value v. The rest is a 1,360-byte GKR proof. It starts
with a 32-byte denominator. The 32 fixed groups include 16 signed pairs
and two public interactions. The variable v supplies the value in the
second public interaction, whose multiplicity is −2.

[table_iff](../Proofs/CryptixProofs/CertiAkita/OuterV2Claim.lean)
proves cancellation of the pairs. The full rational relation accepts
exactly v = 6 in the quadratic field and the calculated denominator
`honestDen`. The [pinned QROM theorem](../Proofs/CryptixProofs/CertiAkita/OuterV2Pinned.lean)
therefore bounds acceptance with *either* of the first two scalars wrong
by `((Q + 13) / 2^128)^2 / 32`. This includes an adversarial choice of
the complete input. The deterministic theorem `Pinned.accepts` on actual
BLAKE2b establishes frame length, canonical public value, replay and the
full-table leaf evaluation. The random-oracle probability statement
remains a separate theorem.

The [independent Python implementation](../CryptixTest/CertiAkita/vectors/gkr_v2.py)
uses hashlib and integer field arithmetic. It regenerates the entire
[fixture](../CryptixTest/CertiAkita/vectors/gkr_v2.bin), checks the final
point and node, and rejects 32 mutations. The [Lean tests](../CryptixTest/CertiAkita/OuterV2.lean)
also reject changes to every nonce, the claim, framing and public inputs.

## Verifier costs

For each layer, the [wire codec](../Cryptix/CertiAkita/OuterV2Wire.lean)
reads a four-byte mixing nonce, the usual sum-check frames, the child
evaluations in numerator-first order and one four-byte nonce per child
address bit. The prover searches bounded nonce ranges. Verification
checks each transmitted nonce once. Compared with the earlier quadratic
transcript this adds 8 bytes per binary layer and 12 per four-way layer.

The [trace theorem](../Proofs/CryptixProofs/CertiAkita/OuterV2Cost.lean)
identifies the entire list of successful challenge input lengths with
the [cost calculation](../Cryptix/CertiAkita/OuterV2Cost.lean). The
following counts exclude the context-dependent initialization hash.
Each challenge is a single logical oracle call, even when the preimage
requires many BLAKE2b compression blocks.

| Leaf bits | GKR bytes | Challenges | Challenge input bytes | Compression blocks |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 1,360 | 12 | 5,037 | 46 |
| 16 | 11,360 | 80 | 63,360 | 540 |
| 18 | 14,252 | 99 | 84,762 | 718 |
| 20 | 17,472 | 120 | 110,440 | 930 |
| 24 | 24,896 | 168 | 176,160 | 1,470 |

For the four-bank worksheet at outer log height t = 22, the GKR tree
uses 24 leaf bits. Adding the [modeled AIR and shift
sections](certiakita-quadratic.md#space-available-for-the-pcs) gives
34,152 bytes, leaving 65,847 bytes under the strict 100,000-byte limit.
The estimate excludes the commitment, openings, statement and envelope.
The 1,470 blocks would account for 73,946,880 mixing equations using the
existing 50,304-equation compression trace if this verifier were itself
arithmetized. This is independent of the cost of checking the inner
WHIR or aggregation-v7 verifier.

## Prover

The [reference generator](../Cryptix/CertiAkita/OuterV2Prover.lean)
returns a proof only after bounded nonce search. The [chain proof](../Cryptix/CertiAkita/OuterV2ChainProof.lean)
and [frame induction](../Cryptix/CertiAkita/OuterV2Generate.lean)
prove replay from raw generation. The [honest result](../Proofs/CryptixProofs/CertiAkita/OuterV2Honest.lean)
identifies the correct leaf and rational boundary before the extra
prover self-check. These results do not guarantee nonce-search success.

The [incremental prover](../Cryptix/CertiAkita/OuterV2Fast.lean) folds
the child table immediately after each round. [The invariant](../Proofs/CryptixProofs/CertiAkita/OuterV2Invariant.lean)
states that every remaining suffix evaluates identically on the folded
table and on the original with the previous coordinates prepended.
[Cache.prove_eq](../Proofs/CryptixProofs/CertiAkita/OuterV2Fast.lean)
proves identical output bytes, point, link, node and failure behavior
for every context, geometry and nonce budget.

### CPU measurements

The [range-table experiment](../scripts/CheckAkitaGkr.lean) builds
public synthetic Goldilocks product rows and one 16-bit lookup per leaf,
padding to the selected depth. Both drivers use a 131,072-candidate
limit per nonce. Proving includes the final self-check. Standalone replay
and the direct leaf evaluation were timed separately on the incremental
run. All times are milliseconds from a single run per version.

| Leaves | Multiplications | GKR bytes | Reference | Incremental | Replay | Leaf check |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | 39 | 4,652 | 2,595 | 2,807 | 3 | 4 |
| 4,096 | 157 | 6,560 | 4,029 | 3,627 | 10 | 16 |
| 65,536 | 2,520 | 11,360 | 33,243 | 16,405 | 96 | 250 |
| 262,144 | 10,082 | 14,252 | 122,946 | 42,680 | 184 | 1,057 |
| 1,048,576 | 40,329 | 17,472 | 496,927 | 152,491 | 182 | 3,973 |

The largest sample covered 1,048,554 range entries, with 22 empty
padding leaves. The incremental prover was 3.26 times as fast on that
input. At 1,024 leaves the reference was faster. The reference run
preceded the equivalent integer zero-test simplification described
below. The numbers cover the public GKR experiment only. The fixed
bus challenges, public histogram and local range checks do not certify
a verifier AIR or the private WHIR route.

## IxCC client

The opt-in client targets `Cryptix.CertiAkita.OuterGkr.V2.Pinned.verify`
and the deterministic theorem `Pinned.accepts`. The original product
example still uses the default client. The GKR experiment uses a
different directory and separate review pins.

The first export reached `checkArrL: proj`. A projection diagnostic
reported a missing projection for the indexed proposition `Int.NonNeg`.
The public-weight Boolean comparison imported the integer order
instance. [activeWeight_eq](../Cryptix/CertiAkita/OuterLogUp.lean)
proves that a direct case split on zero selects the same interactions
for all signed integers. The revised export reached 668 definitions
in its stdin closure and the diagnostic reported zero projection
failures. No compiler or grounding check changed.

The build uses Lean 4.37.1 and Ix revision
`10574de6504530bc41b36917843c86ba17bcdab6` in the isolated Ix 0.7
worktree. The [client script](../scripts/check-akita-outer-ixcc.sh)
selects the new verifier with `--gkr-v2`. All sizes are in bytes.

| Item | Bytes |
| --- | ---: |
| Public claim and GKR proof on stdin | 1,392 |
| Binary environment, 17,162 constants | 137,111,318 |
| Anonymous theorem environment, 17,541 constants | 78,587,959 |
| Replay certificate | 30,324,542 |
| x86-64 Linux ELF including the certificate | 168,645,192 |

Certificate replay and `ixcc verify-exe` both passed. The latter used
the expected target and environment from the paired export. The
independently linked Route D checker returned 0 on the
unmodified artifact and 3 on both a modified ELF and an incorrect
theorem digest. Both CPU runs of the executable accepted the honest
input and rejected all 13 [negative controls](../scripts/akita-ixcc/fixtures.py).
The theorem at a modeled exit 0 printing `#1` is `Pinned.accepts`.
The QROM proof `Pinned.false_header_128` is checked separately by Lean
and makes an explicit ideal-oracle assumption.

## Reproduce

Run with the pinned Lean release and proof dependencies. The larger
timings below can take minutes on a CPU.

```sh
python3 -B CryptixTest/CertiAkita/vectors/gkr_v2.py
lake exe akita-gkr-check --v2-fixture
lake exe akita-gkr-check --v2 12
lake exe akita-gkr-check --v2-reference 12
scripts/check-akita-qrom.sh
```

For an IxCC build, use the matching Ix checkout. Building and deriving
pins are separate partial operations that return 5 on success. The
full check requires independently reviewed addresses for this exact
profile. A set of pins copied from the same archive only reproduces the
experiment.

```sh
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --gkr-v2 --build
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --gkr-v2 --derive-pins
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --gkr-v2 --route-d "$target" "$envRoot" "$thmDigest" "$theorem"
python3 scripts/akita-ixcc/fixtures.py --gkr-v2 .lake/akita-gkr-ixcc/verify
```

The [audit module](../Proofs/CryptixProofs/CertiAkita/AuditGkrV2.lean)
pins the oracle events, quantitative hypotheses, raw generation,
incremental equivalence, byte predicate and remaining leaf event.
The pinned example has a public rational identity. The separate
[committed multiplication trace](certiakita-committed-air.md) derives
the leaf and the AIR constraints from one 32-column table and reduces
both to a single scalar opening. It checks that opening by disclosing
the table. A succinct PCS opening theorem remains open.
