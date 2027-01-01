# Public aggregation-v7 and APQ2 in one QROM experiment

The [linked Init A benchmark](certiakita-linked-opening.md) now checks
an Akita opening of the wide AIR columns on public inputs. The APQ2
experiment below retains its own separate verification premise.

The [public Hop 2.5 CPU path](certiakita-wide-route.md) now runs
the complete wide AIR and produces a separately checked Ix opening
request. Its IxCK theorem and the APQ2 comparison below have
different verifier premises. Neither closes the production Route D
requirements.

The [physical byte-oracle proof](certiakita-physical.md) derives
the real execution and bounds sampler exhaustion. The subsequent
[five-draw proof](certiakita-prefix.md) reduces the one-shard live
v7 term to five disjoint opening events. The [recorded-history
theorem](certiakita-recorded.md) then bounds the tensor, fold and
query terms. The two independent-bank results below are retained.

The [base theorem](../scripts/akita-ixcc/CheckV7Certificate.lean) is
`Ix.Cert.Akita.Binding.Direct.Game.accepted`. Its premise is acceptance
of the key, original claims, aggregation proof and APQ2 packet by
`Ix.Cert.Akita.Binding.Admission.verify`. It recovers the decoded key,
pinned setup, actual verified body and three statements for every
initial digest. These are a pointwise transcript comparison, a
probability reduction, and a conditional numerical bound in that model.
The [combined theorem](../scripts/akita-ixcc/CheckV7PackedCertificate.lean)
`Ix.Cert.Akita.Binding.Direct.Packed.accepted_receipt` retains the base
result and specializes both sampler layouts to a measured processor
for one declared shard.

**Both proofs are still verified.** Only the APQ2 packet is limited to
99,999 bytes. This comparison cannot replace the aggregation proof.
The separate [APQ2 executable certificate](certiakita-apq2.md) covers
a 512-row multiplication example.

## Reproduce the Lean checks

Use Lean 4.37.1 and matching Cryptix dependencies. The comparison
build uses the local `jcb/ix-0.7-certiakita` worktree at
`47439ccd93c7c500031160f5ab703107f68b0515` based on Ix
`10574de6504530bc41b36917843c86ba17bcdab6`. Its sibling
`../Cryptix` must contain the runtime changes from `abe3b8f`.
Use the same Cryptix revision for both packages when rebuilding.

```sh
scripts/akita-ixcc/check-v7-route-a.sh "$IX_ROOT"
```

The runner builds the two Ix modules including their tests, checks
the cross-package proofs with warnings as errors, checks the
[statement and axiom locks](../scripts/akita-ixcc/CheckV7Audit.lean),
then kernel-replays each listed module. It leaves the Ix dispatcher and
wire tags unchanged. The review bundle includes the added Ix modules
and tests to use with the indicated Ix base.

### Source-derived dynamic key

The [source key check](../scripts/akita-ixcc/CheckSourceKey.lean) uses
`Ix.FormalKeyLean.Program.aggregationV7.v7KeyBytes` on CPU. Use an
absolute path to a new key file.

```sh
script=$PWD/scripts/akita-ixcc/CheckSourceKey.lean
(
  cd "$IX_ROOT"
  ulimit -s 262144
  lake build +Ix.Prover.KeyLean +Ix.Cert.Akita.Admission
  lake env lean --run "$script" --emit "$NEW_KEY"
  lake env lean --run "$script" "$NEW_KEY"
)
```

The generated 880,539-byte key matches the whole key B2M16, embedded
digest and authenticator for dynamic A and C. Both machine identities
resolve. A swap with fixed C is refused. There are 62 circuits, log
blowup 3, maximum log arity 4, maximum log degree 29, 187 queries,
maximum matrix width 1,264 and an opening count bound of 434. Fixed
system and round guards pass with one shard, one claim, no messages,
item length at most 18, at most `2^30` trace rows and `2^29` lookup
rows. These proposed bounds still need to cover an actual accepted
proof. This check supplies neither that proof nor a fixed-C key.

### Checking a theorem environment

Use `--export-recorded` for the full challenge reduction,
`--export-prefix` for the five-draw theorem, `--export-physical` for
its predecessor, `--export-theorem` for the combined theorem or
`--export-base` for the base theorem. Exit 5 after successful export signals that independent
pin review is pending. The default builds the compiler in the chosen
Ix checkout. On a split host build, `AKITA_IX_COMPILE` may name the
absolute path of a trusted compiler from the same Ix sources.

```sh
rc=0
scripts/akita-ixcc/check-v7-route-a.sh "$IX_ROOT" --export-recorded "$NEW_DIR" || rc=$?
test "$rc" = 5 || exit 1
python3 -B scripts/akita-ixcc/build-native-checkers.py "$IX_ROOT" "$CHECKERS"
ulimit -s 262144
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
"$CHECKERS/CheckAdmission" "$NEW_DIR/direct.ixe" "${pins[@]}"
```

Supply the three hexadecimal pins in order, one per line. They are the
verifier address, theorem address and B2M16 digest of the anonymous
theorem environment. [CheckAdmission](../scripts/akita-ixcc/CheckAdmission.lean)
checks the digest, runs IxCK admission, looks up both declarations and
checks the verifier premise. The theorem address pins the full statement.
Review the statement and hypotheses independently. The checker has no
executable input. The four-pin APQ2 Route D certificate remains separate.

## What acceptance fixes

The caller supplies the route, machine identity, output, expected
commitment, context and batch bounds. The route chooses either raw v7
or a transparent `F9 00 00 06` envelope with a 141-byte header. A
decoded layout-8 key must match the complete B2M16 address, embedded
64-byte digest and program authenticator. The original serialized
statement is 160 bytes, with two counts and 18 Goldilocks words.
The 144 bytes of field data give the v7 claim digest in the half-open
APQ2 byte range `[4,68)`. The full commitment is also fixed.

The [preamble reader](../Cryptix/CertiAkita/V7Prefix.lean) checks
counts before decoding the single header and bounded messages. The
additional guard requires one shard and activity of every circuit with
a fixed trace. The original verifier allows more shards. The proofs
relate the unmodified verifier and these extra checks to a single
[typed execution](../scripts/akita-ixcc/CheckV7Execution.lean).
The [front-end constraints](../scripts/akita-ixcc/CheckV7Front.lean)
cover the following parts of the original input, for `c` circuits.

| Checked data | fp128 equations |
| --- | ---: |
| Claim serialization and BLAKE2b-512 digest | 105,865 |
| One-shard header count and activity flags | 17 + 2c |
| Transparent header and pins, when selected | 269 |

The remaining body checks include both Merkle schemes and the full
`verifyBatchV7Core` execution. They run in Lean. The APQ2 grid does
not constrain those computations.

## Which FRI schedules are priced

The [key selector](../Cryptix/CertiAkita/V7Schedule.lean) requires
log final polynomial length 8, commit work 0 and query work 28.

| Log blowup | Queries | Maximum log arity | Log height cap | Log degree cap |
| ---: | ---: | ---: | ---: | ---: |
| 3 | at least 187 | 3 or 4 | 32 | 29 |
| 4 | at least 142 | 3 or 4 | 32 | 28 |
| 4 | exactly 136 | 3 | 31 | 27 |

The last branch needs a separate proof that the accepted trace,
quotient and preprocessed degrees fit 27. The older 130-query schedule
fails the decoder floor. [Checked integer tests](../Cryptix/CertiAkita/V7Budget.lean)
bound the five per-round contributions in the degree-five Goldilocks
extension using list size 10. Coverage of the actual batch, lookup
counts and row totals is a separate condition. Regression controls
exercise the real Ix decoder on its two-circuit sample and mutations.
The [layout proof](../scripts/akita-ixcc/CheckDeploymentLayout.lean)
derives main widths, fixed layout and plain lookup dependencies for
every decoded key. On an accepted capped singleton the
[remaining size test](../scripts/akita-ixcc/CheckDeployment.lean)
requires the declared shard, claim, message and length limits to be
below the characteristic. A single-circuit test with a placeholder
root distinguishes fixed heights `2^27` and `2^28` at 136 queries.

## Exact statement of the modeled bound

Fix the program, decoded key, policy, bounds, setup and initial digest
before drawing the oracle. A single output selects all four arrays of
bytes. The [failure event](../scripts/akita-ixcc/CheckV7Game.lean)
is acceptance in the tagged model without both of the following.

* A CertiFRI `BatchHasWitness` for the decoded v7 body. This is
  existence of polynomial tuples with the required aggregate constraints
  and balance for some challenge values. An IxVM execution theorem
  requires further reduction.
* A public grid satisfying the APQ2 relation for the packet statement.
  There is no assertion that this grid implements the inner verifier.

The prover can query the two domains in superposition. The v7 part
uses an indexed 512-bit response with a proved translation from the
bank of logical replies. One event in the same experiment is success
of the signed matrix witness script on the APQ2 packet. If the
resolver supplies a committed grid for the authorized statement, define

```text
N = Q + Checked.usage sys bounds + 101
S = (N / 2^128)^2
Pr[failure] ≤ Pr[matrix witness] + (215/256) S       when N ≤ 2^128
```

The 215 parts combine 194 for v7 including its sampler, and 21 for APQ2.
The 101 reserves 100 extractor calls and one additional unit. The v7
charge counts logical verifier queries. It gives no estimate of
BLAKE2b compressions, gate counts or wall time.

The [metered theorem](../Proofs/CryptixProofs/CertiAkita/V7Meter.lean)
requires an implementation of the witness script, a bound on its
combined time, width and calls with the prover, and
`Meter.Matrix.Limit` for **the full tagged domain** at that cost.
If this last term is at most `(41/256) S`, then failure is at most
`S`, hence at most `2^-128` when `N ≤ 2^64`. The computational
premise is explicit. No concrete hardness estimate is certified.

### Measured costs and the consecutive-word variant

For a declared shard limit `d` and query count `q`, the
[exact v7 cost](../scripts/akita-ixcc/CheckWorkload.lean) is
`d (d + 75 + 6984 q)`. A large declared allowance remains expensive
when a proof contains only one shard. A [checked counterexample](../scripts/akita-ixcc/CheckWorkloadCertificate.lean)
passes admission of the preamble at `d = 2^32` while exceeding the
numerical ceiling without any adversary queries.

| q at d = 1 | v7 charge | Largest Q at N ≤ 2^64 |
| ---: | ---: | ---: |
| 187 | 1,306,084 | 18,446,744,073,708,245,431 |
| 142 | 991,804 | 18,446,744,073,708,559,711 |
| 136 | 949,900 | 18,446,744,073,708,601,615 |

The [contiguous sampler](../Proofs/CryptixProofs/CertiAkita/V7DuplexReplay.lean)
assigns a field-slot capacity to each logical address before the game.
The number of words consumed depends on rejection. For a matched live
squeeze with 32 slots and a fresh field counter, a fitting tensor
schedule either matches both weight arrays or incurs the bank rejection
event. A separate zero-slot squeeze with a fresh bit counter after the
witness observation reproduces the 28-bit PoW check and query indices.
The [joint proof](../scripts/akita-ixcc/CheckV7PackedJoint.lean)
charges two calls to simulate each indexed query for the v7 bound.
For this layout use `N = 2Q + Checked.usage sys bounds + 101` throughout
the probability bound and matrix allowance. At 187 queries the exact
limit becomes [9,223,372,036,854,122,715](../scripts/akita-ixcc/CheckV7PackedMeter.lean).
Distinct logical keys still have independent banks.

Both measured forms use a fixed encoding of the inner index in `j−1`
bits, one tag bit and the full APQ2 address. The measurement includes
899,991 packet wires and `j` auxiliary wires. The original APQ2 byte
processor has width `D` and instruction count `C`. The prover has tape
length `L`. The [port proof](../Proofs/CryptixProofs/CertiAkita/V7PortCost.lean)
charges the complete tagged log and processor.

```text
time  = L + C + 2D + 54,948,974 + 306j
width = 2D + 16,979,928 + 103j
calls = Q + 100
```

These are costs in the gate and instruction model. The matrix
experiment uses the actual prover call count Q in both layouts.
The constructor needs a correct byte processor for every packet up
to 99,999 bytes, including all rejection paths, and an independently
fixed inner encoding. The measured side information can select the
other candidate arrays in the event. Only the APQ2 packet is consumed
by the extractor. The theorem does not price generation of a full Ix
proof from that auxiliary description.

## Remaining release gates

1. Bound the [remaining two row events](certiakita-recorded.md#remaining-row-problem)
   on one common interpretation of committed rows. The isolated physical
   challenge estimates cover tensor, folding, grinding and index draws.
   Complete the joint Merkle readout argument at its actual call count.
2. Prove the complete inner verification in the outer relation, including
   the connection to the intended Ix statement. Exercise a positive
   deployment proof with authenticated keys.
3. Pin the actual Akita schedule, prove consistency and extraction for
   the hidden opening across folds, account for the setup and all
   computational costs, and combine the losses on that schedule.
4. Generate and check the production verifier ELF and both Ixon
   environments against four independently reviewed Route D pins.

Route B has a separate privacy obligation. It needs the joint observable
view for the selected M22 blinding profile, including metadata, aborts,
retries, quantum side information and oracle access.
