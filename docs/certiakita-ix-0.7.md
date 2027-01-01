# CertiAkita for Ix 0.7

The [radix-16 continuation](certiakita-range16.md) consumes 88,904
public section bytes through the two range sum-checks. The additional
product argument reaches one pending opening at 90,912 bytes, or
87,183 with an optional short transport. Neither size includes a
complete recursive opening. The new experimental Ix entry point is
`Ix.Cert.Akita.Wide.MatrixRange.checkRangeRequest`.

The [p275 first-fold run](certiakita-matrix-fold.md) on pinned Init A
regenerates the AIR from a compressed commitment, binds the partial
evaluations and checks the response against the source. The public
request uses 77,620 bytes before recursive authentication. Its
single-oracle reduction covers the ten link and first-fold hash
domains. The public verifier still needs a recursive opening proof
and a reviewed computational budget. Route B privacy is separate.

The [native first-fold verifier](certiakita-matrix-fold.md#running-the-first-fold-request-as-an-elf)
passed the grounded IxCC check and the separate Route D consumer on
the CPU server with producer-generated addresses. It returned `#1`
on the public Init A request and `#0` on all ten mutations. The
stored theorem covers issuance of the first challenge. Independent
address review and certification of a complete opening remain open.

The [linked Route A benchmark](certiakita-linked-opening.md) now passes
Rust and Lean on pinned Init A after Hop 2.5 without WHIR proof hops.
Its four sections total 153,328 bytes. The remaining release work
includes the size cap, a joint QROM theorem and Route D certification.

The [digest audit](certiakita-hash-widths.md) identifies the short
bindings in the pinned Ix claim and Akita v8. The
[joint link reduction](certiakita-link-channel.md) prices sampling
and quadratic sumcheck failures together in one 512-bit oracle.
The remaining event is an incorrect opening for the fixed matrix
interpretation. The single-field price exceeds the deployment budget.

The [Route A comparison](certiakita-v7-route-a.md) now verifies the
original v7 and APQ2 bodies together. It provides a conditional QROM
bound for the joint model and a checklist for the single-proof route.
The [physical-address extension](certiakita-physical.md) models the
deployed byte transcript, including the shared squeeze buffer.
The [single-shard proof through ζ](certiakita-prefix.md) prices the
first five extension draws and isolates the remaining PCS events.
The [recorded-history theorem](certiakita-recorded.md) charges the
remaining field and index tests. The [CPU benchmark](certiakita-cpu-route.md)
measures both a real fixed-C root and a smaller AIR fixture.

## Agreed design

Target `jcb/ix-0.7`. The public route skips WHIR. The private route uses
one blinding proof, kept entirely on the prover side. The recipient gets a
single Akita-backed proof with an independent public statement. Keep
the existing hash-only CertiWHIR routes available.

| Route | Inputs and proof | Priority |
| --- | --- | --- |
| A · `F9 0D 00 07` | One-shard public aggregation-v7 → v7 verifier AIR → GKR and sum-check → Akita. Zero WHIR hops. | First IxVM implementation |
| B · `F9 0E 00 07` | Private computation → one blinded WHIR proof → blinded-proof verifier AIR → GKR and sum-check → Akita. | Co-primary IxVM route |
| C · zkML experiment | Open-weight native fp128 sum-check and Akita opening. Private weights require a hiding route. | Small parallel prototype alongside Gate 3 after Gate 1 |

Start with **`fp128_dense`, k = 1** from the reference catalog. Keep k = 2
as an explicit parameterized alternative. Its [field, shell, GKR and
sum-check components](certiakita-quadratic.md) now have separate tests and
theorems. The production schedule and measurements remain open. Use a separate **ModuleSisRom** classification
for the future combined route. Assign no bit count until a checked
`AkitaParamCert` and composition theorem support it.
The [QROM research roadmap](certiakita-qrom.md) separates Tier B
engineering from the Tier C1 knowledge-soundness target.

The M23 D2 ladder is a control for performance comparisons. Neither A nor B
pays for that ladder before wrapping. For B, start the sweep at **m = 22,
b0 = 4** and measure both prover cost and the hashes the outer AIR must
verify. A smaller low-degree extension (LDE) can require more queries.

Three results have separate release gates.

| Result | Required evidence |
| --- | --- |
| Size | The complete serialized Ix proof is **strictly below 100,000 bytes**. A parser theorem enforces the cap, and honest production fixtures fit it. Count all proof-specific data, including setup openings. Report the enclosing Ix object and transport sizes too. |
| Privacy on B | Given the public statement alone, a simulator can reproduce the observable output to the stated bound in a named model. Prove this for the exact WHIR profile, the actual prover distribution and the wrapper. |
| Certified verifier | A single pure Lean entry checks the expected statement and the actual bytes. A reviewed theorem about that entry is attached to the exact grounded x86-64 ELF by IxCC Route D. |

The working interpretation of 100 KB is decimal. The branch's existing
[zkML proposal, §7.1](https://github.com/argumentcomputer/ix/blob/b3cbaa0e91c6c9a19c68a25035d2bf7afa8cf60d/docs/0.7-zkml-plan.md)
uses a looser 115 KiB target. A proof can meet that earlier target and miss
this one. The public claim is supplied independently. If a deployment
transmits the claim and proof together, give the whole bundle a separate
size line and make clear which limit it meets.

### What is private

For B, start with a public Ix `CheckEnv` claim, its intended program, pinned keys
and policy. Hide the original witness, execution trace and intermediate
proofs beyond what the public statement reveals. If the **claim itself**
must stay secret, first change the inner statement to open a randomized,
hiding commitment to that claim and prove the requested public predicate.
Publish only that commitment and allowed outputs. A deterministic hash of
a private claim is insufficient. Keep the claim and opening randomness
inside the blinded computation in that variant.

## Pinned starting point

Inspected on 2026-12-30. Paths beginning with `Ix/`, `IxCC/`, `Scripts/` or
`crates/ix-prover/` below are relative to the Ix checkout.

| Source | Revision and relevance |
| --- | --- |
| `~/projects/ix-0.7` | `jcb/ix-0.7` at `b3cbaa0e91c6c9a19c68a25035d2bf7afa8cf60d`. The local branch and its remote-tracking ref agreed. `~/projects/ix` is on `main`. |
| `~/projects/Cryptix-0.7` | `jcb/cryptix-0.7` based on `eafbcb5fafcf00a72ca95a2f538885b3ee5e36c5` plus the [CertiAkita work in this checkout](certiakita-plan.md). Record the actual integrated commit before benchmarking. |
| `~/projects/akita` | Rust `3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`. Use the [paper](https://eprint.iacr.org/2026/1983) for the protocol and that revision for catalog and codec evidence. |
| Toolchains | Ix 0.7, IxCC and Cryptix 0.7 pin Lean 4.37.1. Ix's Lake and Cargo dependencies resolve via `../Cryptix`, currently `jcb/cryptix-0.6` at `f33fb4081290212255d251ec528273b500950f57`. |

The isolated pair is `~/projects/certiakita-0.7/{ix,Cryptix}`. The Ix
reservation branch `jcb/ix-0.7-certiakita` starts from the above Ix
revision with local reservation commit `6d94994af5`. The first reference
smoke test pairs Ix `a569911eb7` with Cryptix `977e22c`.
Keep the sibling named `Cryptix` at the matching local commit
and record both revisions before each benchmark. Check resolution of
`cryptix`, `cryptix-proofs`, `multi-stark` and `whir-prover` via
`lakefile.lean`, `lake-manifest.json`, `Cargo.toml` and the packaged Nix
inputs. Leave the shared 0.6 checkout unchanged.

## Proof architecture

```text
A   public v7 proof        → v7 verifier trace    ┐
B   one blinded WHIR proof → ZOOK verifier trace  ┘
                       ↓
     commit trace with Akita → GKR/LogUp → AIR sum-check
                       ↓
     shift batching → column batching → Akita opening
                       ↓
     expected claim + pins + bounded envelope → Lean → IxCC

C   native fp128 zkML sum-check → batched Akita MLE opening
```

### The relation is part of the proof

Let `x` fix the public claim, program, verification key, route, parameter
and setup identities and application context. Specify `InnerOK(x,b)` by
the **executed** byte verifier for the selected route. The outer AIR
must enforce its acceptance. Committing to the bytes after
checking them on the host would leave the recipient without that evidence.

1. Begin with a real `aggregation-v7-c` `CheckEnv` proof with one shard.
   Admit the canonical `Ix.Claim.ser` through the applicable `ClaimPolicy`
   rules. Derive the exact expected row via `PureStarkVerifier.aggrClaimsBytes`
   and digest via `V7PureVerifier.v7ClaimDigest64OfBytes`. Fix the allowed
   table, entry index, expected VK and program independently of proof bytes.
   Share that pure derivation between the CLI, AIR public inputs and compiled verifier.
2. **A** uses `Ix/Cert/MultiStark/V7PureVerifier.lean` and its
   `verifyV7EnvelopeBytes false` on the authenticated v7 root. Check the
   one-shard restriction explicitly. A separate raw adapter must prove
   equivalence to `verifyProtocolV7Bytes`. Build the accepting
   `PROG_VERIFY_BATCH_V7` trace, check it against the byte verifier and
   commit directly to its columns with Akita.
3. **B** starts from the same verified relation. Evaluate the
   [v7 aggregation verifier AIR](../whir-prover/src/hop3_v7_aggr_air.rs)
   directly under a **new** ZOOK profile. Use
   `Hop3V7AggrAir::build_witness_trace_from_bytes` and
   `estimate_hop3_min_tier` to measure the real work, and
   [`prove_air_zk_seeded`](../whir-prover/src/hop4_air.rs) as the initial
   prover interface. Prove that the verifier enforces the complete pinned
   program, public bus, ROM, AIR/GKR, shifted openings, extra mask and
   WHIR root equality. The outer AIR must verify these blinded bytes.
   The [existing WHIR verifier AIR](../whir-prover/src/hop4_whir_ver_air.rs)
   takes a transparent proof as input. Extend its input program and
   prove correspondence to the new ZOOK byte verifier. No additional
   transparent Hop 3 proof is produced.
   A single `F9 02` v7-zk proof is a separate candidate, checked with
   `verifyV7EnvelopeBytes true`, its own VK, hiding proof and profile.
   Select the route publicly in advance. Never fall back on a private failure.
4. Constrain the live length, canonical bytes and zero suffix of a fixed
   public-size buffer. Prove every valid AIR trace gives accepted
   bytes for the exact expected statement. Conversely, construct a valid
   trace from an honest accepted proof. Constrain all parser branches,
   reduction checks, transcript replay, grinding, lookups and padding.
5. For B the wrapping process receives only `(x,b,u)`, where `b` is the
   final blinded proof and `u` independent fresh randomness. Reconstruct
   every auxiliary trace from these inputs. Isolate the process from the
   original witness, prior transparent proofs, private caches, WHIR seed
   and masking state. Include any observable failure, length, selected
   schedule or retry behavior in the privacy analysis.

For the **existing baseline**, run `WhirD2Compressor::with_live_backend`
in `crates/ix-prover/src/whir_d2.rs` and
`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` with
`.s1`, `.v7J`, ZK and no bridge. Check the 141-byte header, strict
`< 560,000 B` cap and key and claim invariants. The current M23 path uses
[`verifyBoundHop4ZkForWhirVerWith`](../Cryptix/CertiWHIR/Hop4Air.lean)
and `verifyWhirZkWithWeightWith` on `some outer.extraMask`. Add a bridged
control for larger inputs separately. The standalone PCS decoder cannot
establish a bound Ix claim.

## Gate 3 — measure the one-hop blinder

A new proof of aggregation-v7 and a small Hop 4 proof of Hop 3 verify
different programs. The micro-VM trace for the former needs its own
capacity report. With the current four-bank layout the necessary bound is
`2^(m-2) - 4096` compute macro-rows, giving **258,048** for M20 and
**1,044,480** for M22. Measure the actual pinned trace *before* allocating
the LDE. Changing `b0` cannot make an oversized trace fit. If the generic
VM exceeds the limit, cost a dedicated v7 verifier AIR, or measure the
single v7-zk candidate. Prove the new AIR implements the same relation.

### Initial query grid and stronger proof checks

[The test-only Lean grid](../CryptixTest/CertiAkita/WhirCandidates.lean)
uses 20 columns, folding factor 3 and 64-byte salts. It uses the selected
v7-J slack numerators, including the extra MSB, and tests each ladder
against `WhirParamCert.checkOK`. The M20 rounds retain the M20 target
and the M22 rounds retain the M22 target. The last column sums
`queries[i] × roundLeaves(i)` before path sharing. It excludes leaf
hashes and transcript work. Measure the actual compressed paths separately.

| m | b0 | qpow | First LDE | Queries | Unshared path nodes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 3 | 28 | 2²⁴ | 384 | 7,668 |
| 20 | 4 | 28 | 2²⁵ | 315 | 6,580 |
| 20 | 5 | 28 | 2²⁶ | 269 | 5,874 |
| 22 | 3 | 28 | 2²⁶ | 423 | 9,163 |
| 22 | 4 | 28 | 2²⁷ | 349 | 7,875 |
| 22 | 5 | 28 | 2²⁸ | 302 | 7,092 |
| 22 | 3 | 32 | 2²⁶ | 414 | 8,969 |
| 22 | 4 | 32 | 2²⁷ | 344 | 7,761 |
| 22 | 5 | 32 | 2²⁸ | 296 | 6,952 |
| 22 | 8 | 32 | 2³¹ | 217 | 5,719 |

Use the [revised candidates](certiakita-qrom.md#independent-privacy-gate-for-the-blinded-route)
for subsequent experiments. The original b0 = 3 rows exceed the existing
proof's per-round query ceiling, and the original low-blowup M22 rows
need different slack certificates. The
[proof-side check](../scripts/CheckAkitaQrom.lean) verifies the revised
M22, b0 = 4, qpow = 28 vector `[123,80,60,48,40]` with **351 queries**.
It also verifies five comparison ladders. The [revised M22 proofs](certiakita-sequential-qrom.md#m22-whir-and-the-private-route)
derive 7,920 unshared path positions for this candidate and instantiate
the ordinary WHIR opening forgery theorem. They also bind the weighted
mask to the two accepted sections. The [weighted QROM reduction](certiakita-weighted-m22.md)
covers all five rounds, including adaptive points and targets. The
remaining mismatch term concerns the AIR-derived sparse weights.
Transferring an arbitrary accepted envelope to the WHIR recorder
requires the exact parsed request and an outer query budget. The
first-tree privacy result still assumes fixed openings and independent
public challenges.

M22 at b0 = 4 reduces the first domain by 16× against b0 = 8. At qpow 32
the unshared path count grows by about 36%. Select the fastest end-to-end
profile at the required security level. Record inner proving milliseconds,
actual BLAKE2b blocks by role, corresponding AIR rows and lookups, outer proving
milliseconds, peak memory and verifier time. Minimize measured total time
and report the time/hash tradeoff. Avoid adding milliseconds to raw counts.
A larger private proof is acceptable if the buffer is bounded and the final
envelope and privacy gates still pass. Verify CDHZ25 and complete model
hypotheses separately before shipping a profile.

### D2 comparison only

| ZK Hop 4 parameter | Current M23 | Candidate M22 |
| --- | ---: | ---: |
| Lean v7-J preset | `hop4V7JM23ZkParams` | `hop4V7JParams .zk` |
| Base rows / blinded rows | 2²³ / 2²⁴ | 2²² / 2²³ |
| Usable compute macro-rows | 2,093,056 | 1,044,480 |
| Raw 20-column base trace, 8 bytes per element | 1,280 MiB | 640 MiB |
| First extended domain / leaves | 2³² / 2²⁹ | 2³¹ / 2²⁸ |
| Base / blinded final log length | 8 / 9 | 7 / 8 |
| v7-J queries, qpow 32 | `[65,49,41,35,32]` | `[63,48,40,35,31]` |
| CDHZ25 queries, qpow 34 | `[65,49,41,36,32]` | `[64,49,41,35,31]` |

I evaluated these four [Lean presets and certificates](../Cryptix/CertiWHIR/Params.lean)
with Lean 4.37.1. All four `checkOK` checks returned true. These are
parameter results. They do not show a bound Ix trace fits. Equal width
halves raw trace bytes and the first domain. End-to-end time still includes
the earlier hops, trace generation, grinding, the outer proof and I/O.

### Measured baseline and gap

[`Hop4WhirVerAir::build_witness_trace`](../whir-prover/src/hop4_whir_ver_air.rs)
checks `needed ≤ 2^(m-2) - 4096` since each macro-row spans four base rows
and the XOR lookup table reserves 4,096 macro-rows. Its separate FSM
step budget must pass too. The test named
`hop4_whir_ver_production_m22_capacity_check` asserts the **M23** limit.
It generates an m18 test proof with a small ROM and production-like query
counts, then extrapolates to m24. Two local CPU runs produced the same
counts. Both projections come from small test inputs. Production bridge
measurements remain outstanding.

| Input query vector | Observed m18 macro-rows | Test's m24 projection | Projected reduction needed for M22 |
| --- | ---: | ---: | ---: |
| `[65,49,41,35,32]` | 1,115,473 | 1,504,350 | 459,870 (30.6%) |
| `[66,50,42,36,33]` | 1,122,619 | 1,518,600 | 474,120 (31.2%) |

The tracked standalone Cargo lock needed a refresh. I copied
`whir-prover/` and its sibling `multi-stark/` into a temporary directory
and ran the test offline with Rust 1.98.1, then repeated it with
`--locked` there. No checked-in lock or verifier changed. Reproduce from
an isolated copy with the pinned dependencies cached.

```sh
cargo test --offline --release --manifest-path whir-prover/Cargo.toml \
  --lib hop4_whir_ver_production_m22_capacity_check -- --nocapture
```

The first projection includes 7,963 BLAKE2b compressions at 108 macro-rows
each, 582,913 FSM steps and 61,433 other rows. It estimates the cost of
*checking a transparent WHIR proof*. It does not estimate the proposed
one-hop Route B. Keep these numbers solely as a baseline. Changing any
layout requires accounting for selector, lookup, memory and width costs.
At fixed rate an M22 trace with C columns consumes C/40 of the M23 base
trace storage at 20 columns.

The existing `Tests/Ix/WhirD2Tests.lean`, `crates/ix-prover/src/whir_d2.rs`
and [Rust wire code](../whir-prover/src/wire.rs) reject retired M22 shapes
under v2. Preserve those checks. Give the new internal blinder a separate
identity and profile-specific byte limits, proof, pins and tests.

## Native AIR, GKR and Akita

Both IxVM routes use the same transparent outer argument. The program
being proved differs. A checks a v7 proof. B checks a blinded WHIR proof.
The prover commits to the verifier trace before any challenge, and the
verifier checks the trace constraints and authenticates the resulting
evaluations with Akita. Keep the PCS library independent of the AIR.

### From a committed trace to one opening

Use [`verifyAirSectionTransparentWithSpec`](../Cryptix/CertiWHIR/Hop4Air.lean)
and [the matching Rust prover](../whir-prover/src/hop4_air.rs) as the
reference for the order of messages. Use a new fp128 implementation and
transcript for the outer proof. Keep the existing WHIR wire format intact.

1. Bind the route, program, VK, public claim, layout, schedule and Akita
   commitment to the transcript. The public bus entries must be derived
   from the expected statement. Bind every auxiliary commitment before
   sampling challenges that depend on it.
2. Use GKR to check the rational LogUp identity for the public bus and
   lookups. Check the denominator and derive the leaf evaluation point.
   The AIR sum-check ties those leaf claims and the randomized trace
   residual to evaluations of current and shifted columns. Prove the
   degree bound for each gate in the new field.
3. Batch the shifts to one row point `z` and check the weighted claim
   against the supplied column targets. The existing four-bank layout
   reads 80 current and 40 shifted values and ends with 20 targets at
   one point. Derive these counts from the chosen AIR for each route.
4. For one dense table, place the row bits first and the column bits
   last. If `T` contains `2^t` rows, column `j` starts at `j * 2^t`.
   Bind the ordered targets `v[j]` before drawing a fresh column point
   `s`. Check the Akita opening of **the original commitment** at
   `(z,s)` against the multilinear evaluation at `s` of the target vector
   padded with zeros. Compute this expected value in the verifier.
   [`ColumnBatch.packed` and `ColumnBatch.twenty_columns`](../Cryptix/CertiAkita/ColumnBatch.lean)
   prove the row-first identity and a `6/q` bound for six fresh uniform
   column coordinates when a fixed target is wrong. Prove that the
   transcript meets the necessary independence or reduction conditions.
   If the application depends on globally zero unused cells, enforce
   that property in the trace relation.
5. Prove that extracting a satisfying committed trace yields bytes
   accepted by `InnerOK(x,b)` for the same `x`. Test changes to the
   program, public bus, shift mapping, target order, point, padding,
   commitment and claim independently. The one-opening design depends
   on a single table and a common row point. Account explicitly for any
   additional tables, setup openings or points.

### Field and trace costs

Use native fp128 for the outer AIR, GKR, batching and Akita. The inner
verifier still computes Goldilocks and quintic extension arithmetic.
Akita's current embedding requires the extension degree to divide a
power-of-two ring factor. The Rust fp64 prime also differs from Goldilocks.
A change of the PCS call alone would leave incompatible evaluations.

Constrain canonical limbs, ranges, carries, quotients and reduction,
including the WHIR basis `X^5 = 3`. A single unsigned 64-by-64 product
fits below the outer modulus. The [multiplication proof](../Proofs/CryptixProofs/CertiAkita/OuterGoldilocks.lean)
also checks canonical reduction. Bound accumulated products separately.
Check BLAKE2b word loading, XOR, rotations, carries, padding,
Merkle paths, transcript calls and challenge derivation. Test the native
verifier and AIR on the same accepted and rejected inputs, phase by phase.

For each route record live and padded rows, trace width, lookup table
occupancy, bus and memory events, maximum gate degrees, number of openings
and peak memory. Include the cost of the hash and field gadgets. Measure
the outer trace height `t` separately from the inner WHIR parameter `m`.
The M22 blinder sets no upper bound on `t`.

## Size and performance experiment

The [quadratic candidate](certiakita-quadratic.md#space-available-for-the-pcs)
has its own byte counts for 32-byte challenges, four-byte work nonces
and the executable GKR codec. At outer height 22 it leaves 65,991 bytes
for the entire PCS and envelope under the existing cap. The rest of
this section models the original base-field proposal.

The [indexed GKR V2 alternative](certiakita-gkr-v2.md#verifier-costs)
adds 144 bytes of mixing and folding nonces at this height. Its whole-tree
theorem covers 168 challenge draws. This leaves 65,847 bytes for all
other proof data if the modeled AIR and shift counts hold. The
application still needs to authenticate the last leaf against the
committed trace.

Start with the actual message counts of the transparent 20-column
[Lean AIR verifier](../Cryptix/CertiWHIR/Hop4Air.lean). The following
worksheet assumes those counts survive the field port, with 16 bytes
per fp128 scalar. It gives a budget for the first prototype. Measure
each route again once the new AIR shape and encoding exist.

For even `t` the GKR tree has `k = (t + 2) / 2` four-way layers. It
sends one initial denominator, five coefficients per round at depths
`0, 2, …, 2k-2` and eight child values per layer. The AIR sends
`5(t-2)` coefficients and 120 evaluations. Shift batching sends
`2t` coefficients and 20 targets. The column point and expected value
are derived locally. Thus the scalar messages occupy
`16 × (1 + 5k(k-1) + 8k + 5(t-2) + 120 + 2t + 20)` bytes.
For odd `t` use the binary first layer from `gkrLayerSchedule`.

A single column-packed table needs at least `t + 5` variables for 20
columns. Use the next available dense row in the [pinned Rust catalog](https://github.com/LayerZero-Labs/akita/blob/3bb2915cf2d9064ce027b0d491f6df9517d7f5a6/artifacts/schedule-catalog.tsv)
and pad the column axis. These examples use 64 column slots. The PCS
column is the catalog's opening estimate. The remaining allowance must
cover the commitment, envelope, additional disclosures, work and any
difference between the estimated and serialized opening.

| Outer log rows `t` | Catalog variables | AIR/GKR scalar bytes | PCS estimate | Remaining through 99,999 B |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 26 | 14,544 | 77,707 | 7,748 |
| 22 | 28 | 16,656 | 78,203 | 5,140 |
| 24 | 30 | 18,928 | 79,324 | 1,747 |
| 26 | 32 | 21,360 | 79,556 | −917 |

At `t = 22` the padded table alone occupies 4 GiB if fully materialized.
At `t = 26` the model already misses the cap before adding the commitment.
Recompute the budget when widths, degrees, repetitions, challenge fields
or the schedule change. Inspect whether unused columns can be implicit
in the prover while preserving the committed table.

Record the following for each real fixture.

- Serialize the full envelope. Count header, commitments, GKR, AIR and
  shift messages, column evaluations, Akita proof, setup openings, nonces,
  padding and detached proof data once. Report reusable setup and VK sizes
  and cold generation and load times separately.
- Compare end-to-end time and bytes with the existing bound D2 route on
  the same inputs and hardware. Separate blinding, trace construction,
  commitment, sum-checks, opening and verification. Report Lean and IxCC
  separately. Record peak RAM and VRAM, nonce attempts, sample count,
  p50, p95, maximum sizes and reject and abort counts.
- Keep the security objective fixed. Require an enforced size limit and
  quantify honest aborts if the worst-case size can exceed it. Show that
  actual honest production proofs fit and verify.

## Gate 6 — privacy and soundness obligations

### Privacy of the inner proof

The existing [WHIR privacy results](../Proofs/CryptixProofs/CertiWHIR/P3/WhirExt5Sound.lean)
are useful starting lemmas. In particular,
`exec_whir_zk_hvzk_hop4_v7J` and its CDHZ25 counterpart use
`hop4V7JParams .zk` and `hop4Cdhz25Params .zk` at **m = 22**.
Ix's existing D2 `hop4ProdWhirParams` selects **m = 23**. The
[parameter file](../Cryptix/CertiWHIR/Params.lean) shows different
extension sizes and query vectors. The M23 geometry and ladder certificates
do not by themselves give a simulator for the complete serialized envelope.

1. Reuse the M22 algebraic hiding lemmas in
   [WhirZk](../Proofs/CryptixProofs/CertiWHIR/Theory/WhirZk.lean)
   where hypotheses match. A low-blowup M22 ladder changes point counts,
   leaf geometry and the masking budget, even at the same m. Instantiate
   them at the selected width, ladder and program. Cover MSB masks, the
   full extended table, 64-byte salts, batching, masked AIR/GKR messages,
   shifted openings, `ExtraMaskOpening`, all disclosed values and authentication paths.
   Preserve the order in [VerifyZk](../Cryptix/CertiWHIR/VerifyZk.lean)
   that absorbs `maskTarget` before sampling `zookRho` and `batchGamma`.
2. Prove simulation of the **joint distribution** of the inner bytes,
   public metadata, rejection and retry outcomes and the observable oracle
   interface. Account for challenge conditioning, unopened leaves, adaptive
   queries, Fiat–Shamir programming, grinding and repeated proofs. State
   the exact leakage function and distinguish honest-verifier ZK from
   noninteractive ZK in the chosen model. State the
   remaining error terms even where conditional algebraic distance is zero.
3. Begin with a specified randomized prover and fresh, independent mask
   entropy per proof. Prove the distribution of every shipped producer
   refines it, including the Rust/CUDA path through
   [`prove_air_zk_seeded`](../whir-prover/src/hop4_air.rs). Known-answer
   tests with fixed seeds support interoperability only. Enforce production
   seed handling, no seed logging and no secret-dependent side inputs.
4. Define `Wrap(x,b,u)` on all inputs, including failure. The proposed
   simulator samples the WHIR simulator on `x`, constructs the same
   canonical verifier trace and runs the honest wrapper with independent
   coins `u`. Preserve a consistent oracle across inner simulation, outer
   proving and verification. For statistical simulation, prove
   `TV(Wrap(real), Wrap(sim)) ≤ TV(real, sim)` for that common randomized
   map. In the computational setting give the corresponding distinguisher
   reduction and its query costs. Model retries and conditioning on success
   explicitly. If any outer input requires the original witness, stop the
   privacy claim until the boundary or simulator is repaired.

### Integrity of the composed statement

Prove that acceptance means the claimed Ix object satisfies the intended
predicate, subject to explicit security assumptions and error terms.
The deterministic [CertiAkita correctness theorem](../Cryptix/CertiAkita.lean)
and fixed-message uniqueness theorem are starting points. The production
PCS additionally needs schedule-correct decoding, opening knowledge
soundness and its Fiat–Shamir theorem for the concrete transcript.

For A and B prove the GKR public bus invariant, the LogUp leaf equations,
AIR residual and shift identities, and the reduction from column claims
to the packed opening. Bind all stages to the same trace and account for
their joint errors in the actual Fiat–Shamir transcript.

Use a named outer extractor that recovers an accepting inner proof, or
an equally strong proved reduction to the inner security game. Mere
existence of some accepting string does not transfer computational
soundness. Link the recovered bytes to the same claim and pins, then
to the Ix acceptance theorem. For A use the v7 verification theorem.
For B compose with the actual single-hop AIR and opening theorem. Keep
D2-specific assumptions in
[WhirVerScheduleSound](../Proofs/CryptixProofs/CertiWHIR/Exec/WhirVerScheduleSound.lean)
separate from these routes.

The proposed `AkitaParamCert` binds the field, extension degree, schedule,
challenge distributions and budgets to the executed verifier. Check
integer inequalities for all sum-check degrees and rounds, batching,
folds, repetitions, extraction loss, response bounds and Fiat–Shamir
queries. Make the Module-SIS assumption explicit and parameterized.
Keep the reference project's cost estimates separate from the theorem.
If the chosen release target is missed, measure and prove a degree-two
or repeated profile with an independent identity and byte budget.

The [experimental three-point column theorem](certiakita-qrom.md#the-fp128-column-check)
reserves half the target curve for batching. Applying it here would
require three evaluations of one authenticated table. Specify a joint
opening, bind the same claim and column order at all three points, and
measure the full wire cost before proposing a schedule change. The
current route tags and single-point GPU fixtures are unchanged.

The [AKR1 certificate](certiakita-root.md) is a public extraction
experiment. Its 32,735-byte example uses two source blocks with eight
field entries. Its extra native responses reveal the grid. Keep it out
of both Ix route decoders. The experiment supplies no proof-size or
privacy evidence for the production wrapper.

The [linked successor bound](certiakita-qrom.md#the-linked-successor-theorem)
uses a finite tagged oracle for the dimension-two reference. Its
256-bit links, challenge geometry and one-fold terminal are specific
to that experiment. Before carrying this result to Ix, prove a replay
theorem for the actual sequential transcript, account for its query
costs and close the terminal and multi-branch extraction obligations.
The current Route D smoke artifact still certifies byte acceptance only.

The [adaptive terminal experiment](certiakita-qrom.md#adaptive-terminal-extraction)
preserves the one-fold reference prefix. The extra 264 responses cost
3,168 bytes in the cap-one example with three-byte field elements.
That overhead is specific to two ring elements of dimension two.
For Ix, pin the real terminal rank, ring dimension, challenge derivation
and response codec, then measure the joint opening size and honest abort
probability. No existing tag admits the experimental packet.

Akita §10.3 gives a classical random-oracle result. Neither a 256-bit
challenge nor WHIR's QROM-Q1 results supply a QROM composition theorem.
Keep this route out of the hash-only security class. Review the
[Fiat–Shamir transcript requirements](https://datatracker.ietf.org/doc/draft-irtf-cfrg-fiat-shamir/)
when freezing the new encoding.

## BLAKE2b-512 and the wire contract

Keep the existing D2 hash domains and the exact v7 claim and VK digests.
Use [`Cryptix.CertiBlake2b`](../Cryptix/CertiBlake2b.lean), already
re-exported by `Ix/Crypto/Blake2b512.lean`. Keep the reference
[`Shake.setup?`](../Cryptix/CertiAkita/Shake.lean) and its tests stable.
The new Ix profile needs a distinct transcript specification on both sides.

- Assign fresh 16-byte personalization strings for setup, profile,
  statement, GKR, AIR, shifts, column batching, Akita commitment and opening, folding,
  and sampling. Prove lengths and disjointness against the current 56
  blocks and each other. Preserve the current tags and alias exports.
- Specify length-delimited fields, little-endian canonical scalars, role,
  phase, level, request, coordinate, retry and block counters. Bind version,
  security model, setup seed and registry, expected AIR program and VK, claim,
  public context, inner-profile digest and Akita row digest before the first
  relevant challenge. Use separate setup and Fiat–Shamir namespaces.
- [BLAKE2b-512 emits 64 bytes](https://www.rfc-editor.org/rfc/rfc7693.html#section-1).
  Specify indexed output expansion and unbiased rejection with a bounded
  failure path. Pin counter widths, overflow rejection and byte consumption.
  Prove that setup prefixes agree, retries keep all preceding messages fixed,
  and native and AIR transcript replay agree. Cross-check Lean, Rust
  and independent hash vectors. Revisit the oracle model for the new framing.
- Keep `F9 06..0C` for the [existing zkML payloads](../zkml-whir/src/lib.rs).
  [CertiAkita](../Cryptix/CertiAkita/Tags.lean), `Ix/TagRegistry.lean`
  and `crates/ixon/src/tag_registry.rs` reserve `certiAkitaV7Fp128`
  (`F9 0D 00 07`) and `certiAkitaV7Fp128Zk` (`F9 0E 00 07`). The
  production Ix decoder still uses `IxVersion.current = 00 06` and rejects
  both reservations. Keep `F9 11` banned. Once the new epoch and verifiers
  land, activate both tags with the agreed security class and regenerate
  `headers_prod_valid.ixon` under Lean and Rust parity tests.
- The envelope carries the version, profile selector, bound claim and VK
  identities, setup/schedule identity, witness commitment, reduction
  messages and Akita proof. Resolve identities through a trusted manifest.
  Derive the opening point in the verifier. Reject unknown fields, routes,
  schedules, oversized lengths before allocation, noncanonical residues,
  excess nonces and trailing bytes. The retired v1 PCS-only decoder and
  custom WHIR backends stay outside the new production path.

## Gate 2 — IxCC verifier

Develop the compiled path alongside the proof system. Its first milestone
is independent of proving a production-sized WHIR trace.

On `jcb/ix-0.7-certiakita`, run
`bash Scripts/Akita/build-smoke.sh --lean-only` from the Ix root to
replay the two reference modules and generate five stdin fixtures.
`Ix.Cert.Akita.verifyIxAkitaSmoke_accepts` consumes the actual verifier's
Boolean result. It proves byte framing, canonical commitment and opening,
and typed acceptance at a fixed point. The example uses the 175-byte
modulo-13 reference input, with no Ix claim or production profile.

The `--build` experiment uses `ix-compile` and the checked natural number
library. The Akita harness sets a 160 MiB binary environment budget for
the compiler, certificate replay, executable verification and Route D.
The default Route D binary limit remains 64 MiB. The independent theorem
limit stays at 128 MiB. Both are separate from proof size on the wire.

| CPU export | Constants | Bytes |
| --- | ---: | ---: |
| Reference verifier without explicit library seeds | 5,555 | 11,744,236 |
| EP1 compact claim verifier without explicit library seeds | 7,982 | 17,480,741 |
| Checked `IxCC.NatEntry.mul_eqn` alone | 12,520 | 114,339,037 |
| Checked natural number seeds used by the smoke test | 15,990 | 134,844,657 |
| Binary environment with the byte-specific slice and read equations | 17,236 | 137,718,283 |
| Anonymous theorem environment with the same equations | 18,338 | 80,104,345 |

The first four rows isolate dependencies at the original smoke revision.
They overlap and cannot be summed. Omitting the checked equations would
leave missing library entries. Two small tests reproduce the independent
export issues without any Akita imports. `Tests/Ix/RoleCompile.lean`
exports `def keep (b : Bool) := b` with `--anon` and verifies the single
anonymous name at index zero. `Tests/Ix/Compile/Equations.lean` isolates
a recursive `Fin` sampler with a proof applied under a local let and
checks the generated equation against Lean's by definitional equality.
The parallel boxing regression in `IxCC/IxCCTests/PackedCellsTests.lean`
checks that distinct trie positions keep their own function bodies.

At Ix revision `3b440a8193`, `Tests/Ix/Compile/StringEquations.lean`
exercises a closure that uses both byte and 64-bit limb slices. A single
polymorphic extraction loop had lost the packed limb layout after type
erasure. The exporter produces a kernel-checked equation for the byte
operation. Both types now retain their own loops. The stock layout
validator accepted the 321-function smoke program.

Ix revision `10574de650` addresses the subsequent `checkArrL: notOpaque`
refusal. Lean's default `GetElem?` dictionary contains the partial
indexing method as well as the optional read. Only the former reaches
`String.Internal.append` through the panic formatter. For plain optional
byte reads, the exporter produces reflexivity proofs of the equations
using the optional method directly. The unchanged grounding check then
passes all 31 array conditions. Custom dictionaries and pre-existing
equations retain their behavior.

The native `VerifyRouteD.lean --closures-only` check admitted this
theorem and established that the binary environment agrees with its
reading inside the theorem environment. It returned 5, the expected
partial success code. Each of four independently substituted pins gave
exit 3. A one-byte alteration of either environment or of the ELF was
also rejected. The closure test omits the executable and ABI checks.

### Reference artifact result

**Full Route D passed with exit 0** for the modulo-13 smoke verifier.
The CPU run used Ix `10574de650`, Cryptix `4008683` and Lean 4.37.1.
The Mode `0x03` x86-64 ELF is 184,448,472 bytes with its certificate
embedded. The separate replay certificate is 45,240,876 bytes.
`ixcc check-cert` passed replay. Both `ixcc verify-exe` and the
independently linked `IxCC/tools/VerifyRouteD.lean` passed grounding.
The ELF and Lean agreed on all five fixtures. Only the honest 175-byte
input printed `#1`. The other inputs changed the commitment, claim,
response or length. Each returned `#0`.

The theorem is `Ix.Cert.Akita.verifyIxAkitaSmoke_accepts` in
`Ix/Cert/Akita/VerifyPinnedSound.lean`. A modeled exit 0 printing `#1`
establishes its conclusion for the actual stdin bytes. This milestone
covers the reference byte interface. The fp128 verifier, Ix claim,
production proof size, knowledge soundness and privacy remain open.

From the Ix root, the build command deliberately returns 5 for a
successful build without the independent Route D check. The second
command takes four independently authenticated 64-byte addresses as
hexadecimal strings. Only its exit 0 completes the artifact check.

```sh
bash Scripts/Akita/build-smoke.sh --build
bash Scripts/Akita/build-smoke.sh --route-d "$target" "$envRoot" "$thmDigest" "$theorem"
```

The review copy lives under `.lake/akita-smoke/` in the isolated Ix
worktree. Its `review-pins.txt` lists candidate addresses in that order.
The artifact and those values were produced in the same experiment.
An independent consumer must authenticate them before relying on them.
The broader branch trust-ledger audit remains open. The 11 affected
IxCC file pins match, with 72 other inherited file mismatches reported
separately in `ixcc-inherited.tsv`.

The [artifact contract](certiakita-qrom.md#what-an-ix-verifier-artifact-must-establish)
specifies the additional theorem for the production target.

### Quadratic sum-check artifact

The [second Route D target](certiakita-quadratic.md#ixcc-artifact)
checks 3,640 bytes, including canonical 128-bit limbs, quadratic
arithmetic and 22 BLAKE2b-512 draws. Its verifier and acceptance theorem
are pinned to the public product example. The full application verifier
and PCS remain separate milestones.

### Indexed GKR artifact

The [multi-layer verifier](certiakita-gkr-v2.md#ixcc-client) also passed
Route D. It exercises all three layers of the 32-group example, uses
a variable claim from stdin and checks the leaf directly. Its pins are
specific to that example. The original quadratic product-sum client
remains the default.

### Committed multiplication trace

The [AIR client](certiakita-committed-air.md#ixcc-client) takes a
44,108-byte public frame and passed Route D with the pinned
`OuterAir.Example.accepts` theorem. It derives one scalar request for 512
Goldilocks multiplication rows and checks the opening by recomputing
the pinned Akita commitment. The 11,340-byte reduction prefix and
32,768-byte grid use a dedicated 32-column layout. These sizes apply
only to this fixture. Routes A and B still require a complete verifier
trace and a succinct opening.

### Paired first fold

The [compact AFQ2 client](certiakita-paired-fold.md) passed Route D
for `Paired.Pinned.accepts`. It uses the same public statement and
requires constant partials within each D block. The
97,215-byte example includes two actual bounded responses. Its small
size depends on that periodic structure and does not estimate the
size of either Ix application route.

### Public claim binding

The [APQ2 client](certiakita-apq2.md) carries a 64-byte statement digest
and the commitment. It retains the multiplication example. The
comparison modules on `jcb/ix-0.7-certiakita` additionally check the
original proof and key, derive the authorized statement from the
canonical Ix batch and check a second APQ2 packet under that statement.
The [claim trace](../scripts/akita-ixcc/CheckBindingTrace.lean)
proves a field-equation characterization for the two BLAKE2b blocks.
The rest of the inner proof still runs through the native Ix verifier.
The comparison consumes both proofs. The WHIR comparison accepts the
existing M23 profile. Route B continues to target M22 with one blinded
hop and requires a separate joint-view privacy result.

### Production verifier requirements

1. In the **Ix application**, define a monomorphic
   `verifyIxAkitaPinned (stdin : ByteArray) : Bool`. First compile the
   existing small CertiAkita proof verifier as an explicitly experimental
   smoke target. Exercise big naturals, array and byte handling, signed
   coefficients, BLAKE2b and bounded loops early. Measure compile time,
   closure size, stack, heap and execution time. Keep any specialization
   tied to the executable Lean definition by an equality theorem.
2. For the actual target, parse an exact frame of canonical claim and
   proof. Keep policy and keys pinned by the target or authenticate them
   to embedded pins. Rebuild the public statement inside Lean. Check the
   full wrapper reduction and all Akita openings. Share this function
   with `ix verify`. The consumer must match the claim to its intended
   statement. CLI dispatch, caches and environment variables cannot
   supply acceptance-critical facts.
3. Separate the executable closure from the theorem closure. Use
   `Ix/Cert/MultiStark/OuterClaimPinned{,Sound}.lean` and
   `Scripts/VerifyEp1Elf.lean` as design precedents. Keep `IxCC/` independent
   of Ix, Cryptix and Mathlib imports. Compile client code through Ixon.
   Ground the exact source, reachable primitives, equations and resources.
4. Build a new Mode `0x03` profile with
   `--nat-cells --stdin --rc on --opt --embed-cert`. Run
   `ixcc check-cert`, `ixcc verify-exe` and the independent
   `IxCC/tools/VerifyRouteD.lean` checker. Pin target, environment, theorem
   envelope digest and theorem address using the checker’s own required
   algorithms. Keep compiler artifact digests independent of the proof
   transcript choice. Verify the resulting ELF bytes and compare with the
   interpreter on honest and malformed inputs, including resource limits.
5. Record the precise theorem applied to modeled exit 0 printing `#1`.
   Start with byte-level acceptance implying the executed protocol checks,
   then link that result to the security theorem and its explicit model.
   Verify actual non-vacuity witnesses and binder inventory. A compilation,
   a closure-only check or an ACC trailer alone does not certify this claim.
   Packaging an application ELF with an Akita ACC proof is separate work.

## Delivery order and stop conditions

| Gate | Changes and required evidence |
| --- | --- |
| 0 · Foundation | Pin the siblings, reserve the tags, keep existing decoders closed, and test the small reference through serialized verification. Commit the two repositories separately. |
| 1 · General PCS | Follow the [PCS proof plan](certiakita-plan.md) for general dimensions, ranks, folds, projection and schedule handling. Replay the original Rust transcript and wire format on pinned positive and negative vectors before adding the BLAKE2b-512 profile. |
| 2 · IxCC smoke | The small reference ELF passed Route D. Replace the fixture with full fp128 inputs when available, bind the public Ix claim and check the final ELF again after integration. |
| 3 · Sizing | Measure the two verifier AIRs independently on a real one-shard input. Record trace geometry, lookups, GKR and sum-check traffic, packed table size and serialized bytes. Compare low-blowup ZOOK at M20/M22 with v7-zk and keep D2 as the end-to-end control. |
| 4 · Prover and integration | Keep a CPU reference. Compare the pinned Rust implementation and pure verifier. Add Blackwell sm_120 acceleration for CRT/NTT, Ajtai products and sum-checks only with differential tests. Bind the chosen profiles to the CLI and final Route D entry. |
| 5 · zkML experiment | In parallel with Gate 3, implement one open-weight fp128 matmul and its native MLE opening. Expand only after the first measured comparison. A/B retain release priority. |
| 6 · Proof closure | Develop proofs with each component. Require the exact acceptance theorem, explicit security budget, B simulator and non-vacuity checks before allowing any production or privacy claim. |

### Gate 1 fixture selection

Use the standalone `fp128_dense.aks` row `final=14:1;precommitted=`
with digest `611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1`
first. At the pinned Rust commit the single-polynomial dense rows are
14, 16, 24, 26, 28, 30 and 32 variables. Test 24 and 26 before scaling
further. Generate and independently validate missing rows such as 20
before claiming a continuous range. A verified scalar fixture alone
does not establish upstream proof replay.

### Gate 4 prover benchmark

The [Blackwell benchmark](../akita-gpu/README.md) now retains opening state
and generates complete fp128 proofs. CUDA computes A, B, F1 and F2, dense
and recursive witness folds, direct range sum-checks and large lane
reductions. The pinned Rust implementation handles the rest of the proof,
including Fiat–Shamir and verification. CPU and hybrid outputs matched
byte for byte on deterministic tables at 14, 20, 24, 26 and 28 variables.

At 28 variables the upstream BLAKE2b-512 transcript produced a 75,490-byte
PCS opening. On the same host the median time to commit and open was
1.069 s with CUDA and 2.634 s with CPU only, over five warm runs after
setup and source import. This used the upstream quickstart session tag.
The 20-variable test uses the separately pinned
`fp128_dense_recursive` schedule. Its 178,980-byte opening exceeds the
entire Ix byte budget. The missing 20-variable standalone dense row is
still open. WHIR's `m` and the Akita table's variable count are independent.

These sizes cover a single synthetic PCS opening. An Ix measurement must
include the actual verifier trace, all claims, reduction messages and
outer framing. The CUDA kernels have no Lean correctness proof and are
outside the verifier dependency graph.

### Gate 5 scope

Keep the current WHIR backend. Add a dedicated native-field sum-check to
`zkml-whir` for one public-weight matmul, with the matching Lean model
and tests. Carry the existing integer relation, quantization, signed
ranges, scales and overflow bounds into the new field. Recompute all
challenges, points, commitments and opening claims in that field. The
current Goldilocks quintic transcript cannot be reused as fp128 scalars.
The matmul sum-check feeds Akita directly. It needs transcript hashing
and a proof binding the model commitment to the intended weights.
Measure against the same shape,
hardware and security target, including offline and per-query costs.
Defer batching, jagged layouts and private weights until this works.

### Integration changes in Ix

- Put the shared checked profile and verifier under proposed
  `Ix/Cert/Akita/`. Use `Ix/Cert/Whir/{EnvelopeV2,BoundVerifier}.lean` as
  the live reference. Hoist shared claim derivation below the CLI without
  importing CLI or IO into the certified entry.
- Integrate Rust generation in `crates/ix-prover` alongside `whir_d2.rs`.
  In `Ix/Cli/CompressCmd.lean` accept only admitted aggregate roots,
  thread the fresh seed through the blinding step and dispatch explicitly.
  Route `VerifyCmd`, `FormalAggregate` and `CatalogAggregate` through the
  same pure verifier via `PureStarkVerifier{,Kernel}`. Reject unsupported
  claims. Update `Ix/Ledger/VerifiedExit.lean`, registry parity and claim
  inventories. No automatic fallback or inherited WHIR certification flag.
- Test exact envelope lengths 99,999 and 100,000, wrong claim, wrong program
  and VK, cross-profile replay, missing setup opening, reordered messages,
  wrong commitment, scalar equal to the modulus, bad nonce, truncated
  and trailing bytes. At the Route B boundary test a transparent proof,
  stale M22 header, altered mask claim, swapped roots, absent extra mask
  and incorrect public IO. Require the expected verdict at the producer,
  pure verifier and ELF boundaries where the input is visible.
- Run the Cryptix root build, proof-package build, kernel replay, options
  and axiom checks on the changed closure. In Ix run `whir-d2-tests`,
  `whir-acc-tests` and a new Akita suite, then the shared-pin, import,
  hygiene, claim, non-vacuity and kernel-replay gates listed in
  [the branch guide](https://github.com/argumentcomputer/ix/blob/b3cbaa0e91c6c9a19c68a25035d2bf7afa8cf60d/AGENTS.md).
  Run the IxCC build graph, trust-ledger and Route D checks from the
  prescribed package roots. Label every skipped gate.

**Decision after measurement.** Ship a route only when it meets its
security, privacy where required, end-to-end cost and byte targets. If
no single-hop blinder fits, keep B experimental. If A misses the cap,
revisit layout and batching. The hash-only backend remains separately
selectable in both cases.
