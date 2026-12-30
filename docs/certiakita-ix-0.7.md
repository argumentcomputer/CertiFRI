# CertiAkita for Ix 0.7

## Agreed design

Target `jcb/ix-0.7`. The public route skips WHIR. The private route uses
one blinding proof, kept entirely on the prover side. The recipient gets a
single Akita-backed proof with an independent public statement. Keep
the existing hash-only CertiWHIR routes available.

| Route | Inputs and proof | Priority |
| --- | --- | --- |
| A · `F9 0D 00 07` | One-shard public aggregation-v7 → transparent constraint argument with Akita. Zero WHIR hops. | First IxVM implementation |
| B · `F9 0E 00 07` | Private computation → one fast ZOOK proof of the v7 relation → transparent proof of its verification with Akita. | Co-primary IxVM route |
| C · zkML experiment | Open-weight native fp128 sum-check and Akita opening. Private weights require a hiding route. | Small parallel prototype alongside Gate 3 after Gate 1 |

Start with **`fp128_dense`, k = 1** from the reference catalog. Keep k = 2
as an explicit parameterized alternative subject to its own proofs,
schedule and measurements. Use a separate **ModuleSisRom** classification
for the future combined route. Assign no bit count until a checked
`AkitaParamCert` and composition theorem support it.
The [QROM research roadmap](certiakita-qrom.md) separates Tier B
engineering from the Tier C1 knowledge-soundness target.

The M23 D2 ladder is a control for performance comparisons. Neither A nor B
pays for that ladder before wrapping. For B, start the sweep at **m = 22,
b0 = 4** and measure both prover cost and the hashes the outer circuit must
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
A   public v7 proof ───────────────────────────┐
                                               ├─ prove verification with
B   private inputs → blinded proof bytes b ─────┘  sum-check + Akita PCS
                                                             │
    expected public claim + pins + bounded outer envelope ────┘
                             ↓
             pure Lean verification → IxCC grounded ELF

C   native fp128 zkML sum-check → batched Akita MLE opening
```

### The relation is part of the proof

Let `x` fix the public claim, program, verification key, route, parameter
and setup identities and application context. Specify `InnerOK(x,b)` by
the **executed** byte verifier for the selected route. The outer constraint
argument must enforce its acceptance. Committing to the bytes after
checking them on the host would leave the recipient without that evidence.

1. Begin with a real `aggregation-v7-c` `CheckEnv` proof with one shard.
   Admit the canonical `Ix.Claim.ser` through the applicable `ClaimPolicy`
   rules. Derive the exact expected row via `PureStarkVerifier.aggrClaimsBytes`
   and digest via `V7PureVerifier.v7ClaimDigest64OfBytes`. Fix the allowed
   table, entry index, expected VK and program independently of proof bytes.
   Share that pure derivation between the CLI, circuit and compiled verifier.
2. **A** uses `Ix/Cert/MultiStark/V7PureVerifier.lean` and its
   `verifyV7EnvelopeBytes false` on the authenticated v7 root. Check the
   one-shard restriction explicitly. A separate raw adapter must prove
   equivalence to `verifyProtocolV7Bytes`. Compare direct verification
   with arithmetizing the accepting `PROG_VERIFY_BATCH_V7` trace. A trace
   is private assignment material, with no intermediate WHIR opening.
3. **B** starts from the same verified relation. Evaluate the
   [v7 aggregation verifier AIR](../whir-prover/src/hop3_v7_aggr_air.rs)
   directly under a **new** ZOOK profile. Use
   `Hop3V7AggrAir::build_witness_trace_from_bytes` and
   `estimate_hop3_min_tier` to measure the real work, and
   [`prove_air_zk_seeded`](../whir-prover/src/hop4_air.rs) as the initial
   prover interface. Prove that the verifier enforces the complete pinned
   program, public bus, ROM, AIR/GKR, shifted openings, extra mask and
   WHIR root equality. No additional transparent Hop 3 proof is produced.
   A single `F9 02` v7-zk proof is a separate candidate, checked with
   `verifyV7EnvelopeBytes true`, its own VK, hiding proof and profile.
   Select the route publicly in advance. Never fall back on a private failure.
4. Constrain the live length, canonical bytes and zero suffix of a fixed
   public-size buffer. Prove every satisfying assignment gives accepted
   bytes for the exact expected statement. Conversely, construct a satisfying
   assignment from an honest accepted proof. Constrain all parser branches,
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
It also verifies five comparison ladders. Full profile security and the
joint privacy theorem remain separate gates.

M22 at b0 = 4 reduces the first domain by 16× against b0 = 8. At qpow 32
the unshared path count grows by about 36%. Select the fastest end-to-end
profile at the required security level. Record inner proving milliseconds,
actual BLAKE2b blocks by role, corresponding outer constraints, outer proving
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

## Outer argument and field choice

Use a [Spartan-style R1CS reduction](https://www.microsoft.com/en-us/research/publication/spartan-efficient-and-general-purpose-zksnarks-without-trusted-setup/)
as the first **size experiment**. The Akita PCS authenticates an evaluation
of a committed table. The reduction supplies the proof that the table
encodes an accepting verification. This is new work beyond the executable
[one-fold profile](../Cryptix/CertiAkita.lean).

- Lower the fixed verifier into rank-one constraints over Akita's native
  `fp128_dense` field, starting with the canonical parser, one BLAKE2b
  compression, one Goldilocks multiplication and one extension product.
  Count constraints and witness cells on the actual WHIR path before
  selecting a schedule. Produce the full trace from the same instrumented
  semantics used for the correctness proof.
- Keep Goldilocks and its quintic extension inside the checked computation.
  Prove canonical 64-bit representations, limb ranges, carries, quotient
  bounds and modular reduction. Represent extension elements in the
  WHIR basis with `X^5 = 3`. Check byte order and word operations for
  BLAKE2b, rejection sampling, query positions and Merkle paths. A raw
  64-by-64 product may exceed the outer prime. A field equality without
  integer bounds cannot establish the required word equation.
- The paper's §4.1 uses extension degrees 1, 2 and 4. Its §3.1 embedding
  requires the extension degree to divide a power-of-two ring factor.
  Rust `fp64` uses `Prime64Offset59`, a different prime from Goldilocks.
  A direct Goldilocks quintic PCS substitution has no matching profile here.
  Rust `fp128` uses `Prime128Offset6A23801F` with degree one.
- Commit once to the padded private assignment before drawing row
  challenges. Check the randomized R1CS residual by cubic sum-check.
  Bind the three matrix-vector evaluations, batch them with fresh
  coefficients and use a quadratic sum-check over columns. Split the
  public and private assignment halves. Derive every public coordinate
  from `x`, then check one Akita MLE opening at the resulting private
  point. Prove the reduction, including padding and degree bounds.
- Initially evaluate the fixed public matrices directly. Measure time and
  memory separately. For a succinct verifier, derive structured matrix
  evaluations or use a proved preprocessing argument and count its bytes,
  keys and assumptions. No unchecked matrix evaluations may come from
  the prover. Reassess feasibility if this dominates IxCC verification.

### Constraint sizing decision

Instrument both routes independently. Count arithmetic operations in the
actual byte verifier, then lower representative complete subcircuits and
count generated constraints, private cells and sparse matrix nonzeros.
For BLAKE2b-512 include message loading, all rounds, rotations, XOR, carry
checks, padding, Merkle paths, transcript calls and query derivation.
Check the circuit trace against the reference after every phase. Repeat
with real accepted and rejected inputs. Count the full circuit after
lowering before choosing the backend.

| Observed scale | Decision |
| --- | --- |
| Up to 2²⁷ constraints and 2²⁷ witness cells | Prototype plain R1CS. At 16 bytes per field element the witness alone fits in 2 GiB. |
| Between 2²⁷ and 2²⁹ on either axis | Compare direct and lookup-assisted encodings on the same traces. Measure memory, verifier work, number of openings and proof bytes. |
| At least 2²⁹ on either axis | Prototype byte XOR, range and carry tables using LogUp or Lasso-style checks. Count table commitments, extra sum-checks, openings and proof obligations. Reassess before building the full prover. |

Count padded variables separately from constraints. A smaller inner LDE
does not reduce the size of a fixed verifier trace. Only reductions in
checked work, or a more efficient layout, can make that trace fit.

## Size and performance experiment

The [Rust schedule catalog](https://github.com/LayerZero-Labs/akita/blob/3bb2915cf2d9064ce027b0d491f6df9517d7f5a6/artifacts/schedule-catalog.tsv)
provides estimates. Its generator calls `expanded_schedule_proof_estimate_bytes`.
Paper Table 5 excludes the commitment. Neither source measures this Ix
composition. Use the catalog to decide what to prototype, then replace
estimates with exact serialized lengths.

For an initial worksheet reserve 512 B for envelope fields, identifiers,
transcript metadata, lengths and nonces, plus 256 B for one public
commitment, following the Rust book's [compression profile](https://github.com/LayerZero-Labs/akita/blob/3bb2915cf2d9064ce027b0d491f6df9517d7f5a6/book/src/how/commitment.md).
Model a single R1CS system padded to `2^r` constraints and a witness of
`2^n` field elements. Assume one compressed degree-3 message per row bit,
one degree-2 message per column bit including the half selector, three
matrix-vector evaluations and one witness evaluation. At 16 B per scalar
this is `16 × (3r + 2(n + 1) + 4)` bytes. Count anything else separately.

| Single dense table | Catalog PCS estimate | Reduction at r = 32 | Modeled envelope | Remaining through 99,999 B |
| --- | ---: | ---: | ---: | ---: |
| 2²⁴ | 76,204 | 2,400 | 79,372 | 20,627 |
| 2²⁶ | 77,707 | 2,464 | 80,939 | 19,060 |
| 2²⁸ | 78,203 | 2,528 | 81,499 | 18,500 |
| 2³⁰ | 79,324 | 2,592 | 82,684 | 17,315 |
| 2³² | 79,556 | 2,656 | 82,980 | 17,019 |

Reproduce the table against the pinned checkout with this command.

```sh
awk -F '\t' '
  $1 == "fp128_dense" && $2 ~ /^final=(24|26|28|30|32):1;precommitted=$/ {
    n = substr($2, 7, 2)
    reduction = 16 * (3 * 32 + 2 * (n + 1) + 4)
    total = 512 + 256 + $6 + reduction
    print n, $6, reduction, total, 99999 - total
  }' ~/projects/akita/artifacts/schedule-catalog.tsv
```

The illustrative `2^28` row requires 4 GiB for the uncompressed witness
alone. At `2^32` that becomes
64 GiB, before matrices, proving scratch space or WHIR. The row count is
also hypothetical. Profile the exact number of BLAKE2b blocks, extension
operations, field reductions and parser steps. Record bypass-free positive
verification and the following costs for the same fixture.

- Count header, commitments, both sum-checks, evaluations, canonical
  Akita payload, setup openings, nonces, padding and any detached data
  needed for verification. Account for every byte once. Report shared
  static setup and verifier key sizes, cold generation and load times.
- Report wall time, peak RAM and VRAM, CPU or GPU model, number of
  nonce attempts, sample count, p50, p95 and maximum sizes, and reject
  and abort counts. Compare against producing and verifying the original
  bound D2 proof on the same machine. Measure native Lean and IxCC
  separately. Disclose the verifier work of any linear scan.
- Keep the same security objective across comparisons. If the profile
  needs larger challenges, repetitions, matrix openings or extra PCS
  tables, charge them before deciding whether the route fits. Require
  the actual maximum or an enforced cap plus quantified honest aborts.
  A successful parser size check alone cannot show that honest proofs fit.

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
  statement, wrapper sum-checks, Akita commitment and opening, folding,
  and sampling. Prove lengths and disjointness against the current 56
  blocks and each other. Preserve the current tags and alias exports.
- Specify length-delimited fields, little-endian canonical scalars, role,
  phase, level, request, coordinate, retry and block counters. Bind version,
  security model, setup seed and registry, expected circuit and VK, claim,
  public context, inner-profile digest and Akita row digest before the first
  relevant challenge. Use separate setup and Fiat–Shamir namespaces.
- [BLAKE2b-512 emits 64 bytes](https://www.rfc-editor.org/rfc/rfc7693.html#section-1).
  Specify indexed output expansion and unbiased rejection with a bounded
  failure path. Pin counter widths, overflow rejection and byte consumption.
  Prove that setup prefixes agree, retries keep all preceding messages fixed,
  and native and circuit transcript replay agree. Cross-check Lean, Rust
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
library. The executable closure currently contains 17,215 constants and
occupies 137,666,524 bytes, above the Mode `0x03` 64 MiB limit. The
anonymous theorem exporter separately reports an environment mismatch
after serialization. The independent checker also requires the branch's
`IxCCCorrect.Ep1Bridge.CellsShipped` build to pass. Keep the original
admission checks and limits in place. There is no certified Akita ELF.
The [artifact contract](certiakita-qrom.md#what-an-ix-verifier-artifact-must-establish)
specifies the additional theorem for the production target.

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
| 2 · IxCC smoke | In parallel with Gate 1, compile the existing reference verifier. Replace the fixture with full fp128 inputs when available and check the final ELF again after integration. |
| 3 · Sizing | Once the PCS is available, measure A and B independently. Prioritize a real one-shard input, the M20/M22 grid, low-blowup ZOOK versus v7-zk, and exact direct versus lookup-assisted constraint counts. |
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

### Gate 5 scope

Keep the current WHIR backend. Add a dedicated native-field sum-check to
`zkml-whir` for one public-weight matmul, with the matching Lean model
and tests. Carry the existing integer relation, quantization, signed
ranges, scales and overflow bounds into the new field. Recompute all
challenges, points, commitments and opening claims in that field. The
current Goldilocks quintic transcript cannot be reused as fp128 scalars.
This experiment avoids putting WHIR Merkle verification into an outer
R1CS. It still needs transcript hashing and a proof binding the model
commitment to the intended weights. Measure against the same shape,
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
