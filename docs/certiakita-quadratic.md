# CertiAkita quadratic candidate

**The production Akita PCS and Ix application theorem remain open.**
The new Lean code certifies specific components. It does not introduce
a new Ix wire tag or change the existing Rust profile. The public
sum-check below is independent of the AKR1 disclosure experiment.

The [indexed GKR V2 extension](certiakita-gkr-v2.md) now handles mixing,
sum-checks and folding across the whole tree. V2 has its own transcript,
size worksheet and public byte example. The one-layer results and
benchmarks below describe the original quadratic profile.

The [committed AIR example](certiakita-committed-air.md) uses V2 to
check a public trace of 512 Goldilocks multiplications. Its final
evaluation is at a quadratic point on the original base-field table.
The current verifier reads the entire table and recomputes its Akita
commitment. The 44,108-byte example includes this disclosure.

## What a verifier can check today

The [pinned verifier](../Cryptix/CertiAkita/OuterPinned.lean) checks a
public sum of the polynomial ∏ᵢ (1 + xᵢ)⁵ on the 22-dimensional Boolean
cube. Its last evaluation is computed directly. Each variable contributes
1 + 32 at the two endpoints. Consequently the correct sum is 33²² in the
extension field. This example exercises 22 degree-five rounds. It does
not execute a WHIR verifier or select a WHIR profile.

The 3,640-byte fixture starts with the 32-byte claimed sum. Each of the
22 messages carries five 32-byte coefficients and a four-byte nonce.
The [independent Python implementation](../CryptixTest/CertiAkita/vectors/outer_q2.py)
uses integer arithmetic and hashlib. The [Lean test](../CryptixTest/CertiAkita/OuterPinned.lean)
checks the final digest and scalar, all 22 coordinates and 20 rejection
controls covering altered claims, coefficients, invalid residues, nonces,
lengths, domains and context. The native Lean prover reproduces every
byte after 72,431 candidate hashes. The fixture has SHA-256
`82fcd184b24b64278a4970650f111a06f9abeaf46b8d07c9d31bd73f0cb333c4`.

[OuterPinned.accepts](../Cryptix/CertiAkita/OuterPinned.lean) is a
deterministic statement about the BLAKE2b-512 implementation. Acceptance
implies exact framing, canonical encoding of the sum, successful replay
and the last polynomial evaluation. The [ideal-oracle theorem](../Proofs/CryptixProofs/CertiAkita/OuterPinned.lean)
uses the same byte predicate with a uniform random function on the
[framed keys](../Cryptix/CertiAkita/OuterChain.lean). The measured
quantum prover chooses the entire byte string. Lean proves

```text
Pr[verifyWith H bytes and first 32 bytes differ from encode(33^22)]
  ≤ ((Q + 23) / 2^128)^2 / 32
  ≤ 2^-133 when Q + 23 ≤ 2^64.
```

This is a joint probability over the ideal oracle and measurement.
The deterministic BLAKE2b theorem does not assert that the hash function
has this distribution. No PCS, lattice or hiding assumption is used in
the product example.

## Field and fold plan

[Ext](../Cryptix/CertiAkita/Fp128Ext.lean) represents a + b·u, where
u² = 7 and q = 2¹²⁸ − 0x6a23801f. The [field proof](../Proofs/CryptixProofs/CertiAkita/Fp128Ext.lean)
shows 7 is a nonsquare for the pinned prime, identifies the executable
operations with the quadratic algebra and proves the field size q².
The [codec](../Cryptix/CertiAkita/Fp128ExtCodec.lean) rejects short
windows and noncanonical coordinates. Real and imaginary coordinates
each occupy 16 little-endian bytes.

[Shallow.Plan](../Cryptix/CertiAkita/Shallow.lean) selects one or two
nonterminal shells and one terminal shell. A separate 128-byte request
binds the version, extension degree, three dimensions (zero for an
absent middle level), level, 64-bit slot index and caller-supplied
transcript link under `Ix-Akita-Q2-SH01`. The slot index is local to the
level. The caller must bind the setup, statement, group and nonce into
the link before requesting any challenges.

| Dimension D | Unit weight w | Slot bits K | Rank bits K − w |
| ---: | ---: | ---: | ---: |
| 256 | 64 | 267 | 203 |
| 512 | 46 | 265 | 219 |
| 1024 | 38 | 268 | 230 |
| 2048 | 32 | 265 | 233 |

These are exact widths for the chosen unfiltered signed shells. In
particular, weight 63 at D = 256 gives only 264 full bits. Lean proves
[the lower and upper bounds](../Cryptix/CertiAkita/ShellProfile.lean)
on 2ʷ·choose(D,w) and the [minimum weight and balanced projection](../Proofs/CryptixProofs/CertiAkita/ShellProfile.lean).
Each word samples the first 2ᴷ ranks with the low w bits giving the
signs in increasing coordinate order. [UnitShell](../Cryptix/CertiAkita/UnitShell.lean)
computes branch sizes by an exact recurrence. Re-encoding recovers the
full slot. The pinned Rust sampler at `3bb2915` uses u128 rank arithmetic.
It cannot directly represent these rank spaces.

The [single-target bound](../Proofs/CryptixProofs/CertiAkita/Shallow.lean)
allows the prover to choose the slot and link adaptively. It covers
one predetermined target per key. A proof about all accepting answers
for an invalid fold needs a bound for that set. No shell weight establishes
a Module-SIS security category. The matrix schedule, setup, gadget and
norm bounds, response distribution, abort criteria, two-fold recursion
and collapsing argument are still required.

## Outer AIR and GKR

* [Goldilocks multiplication](../Cryptix/CertiAkita/OuterGoldilocks.lean)
  has 30 trace cells, 26 range lookups of 16 bits and 14 field residuals
  of degree at most two. The [proof](../Proofs/CryptixProofs/CertiAkita/OuterGoldilocks.lean)
  gives a unique accepted witness for fixed canonical operands and the
  native quotient and remainder. Even (2⁶⁴ − 1)² fits below q. Sums of
  products still need bounds. The small checker performs range lookups
  locally. The trace-wide lookup bus remains to be wired.
* [LogUp](../Cryptix/CertiAkita/OuterLogUp.lean) checks signed public
  entries, nonzero denominators, denominator product and the rational
  sum. [GKR](../Cryptix/CertiAkita/OuterGkr.lean) implements the
  transparent binary root for odd depths and four-way layers. A
  [successful reference proof](../Proofs/CryptixProofs/CertiAkita/OuterGkr.lean)
  replays its bytes, passes the full-table boundary check and returns
  the actual leaf multilinear evaluation. The public depth-three fixture
  occupies 580 bytes. Dense generation enumerates Boolean suffixes and
  is intended for small tests.
* The [sum-check](../Cryptix/CertiAkita/OuterRound.lean) transmits the
  constant and degrees 2 through d. It restores the linear coefficient
  from the incoming sum. Degrees are 2 for shifts, 3 for a binary gate
  and 5 for a four-way gate or AIR. The prover uses
  [verified interpolation](../Proofs/CryptixProofs/CertiAkita/OuterDense.lean).
  Each key includes the count, anchor, stage, preceding digest, claim,
  packet and full partial evaluation point. Rehashing the point costs
  extra bytes in the hash input and keeps it available to the reduction.
* Under `Ix-Akita-Q2-SC01`, the first two little-endian 128-bit slots
  of a digest must be below q. The high 12 bits of slot 2 must vanish.
  Slot 3 is unrestricted. This candidate work predicate is local to
  each sum-check round. Rejected draws abort verification. The
  [joint count](../Proofs/CryptixProofs/CertiAkita/OuterRound.lean)
  bounds the fraction of all digests passing work and hiding a wrong
  update by 5/2²⁶⁸. No conditioning on work success is needed.
* For a fixed reference table per anchor satisfying the degree bound,
  [verify_reduction](../Proofs/CryptixProofs/CertiAkita/OuterSecurity.lean)
  bounds a stage of n rounds by the probability of accepting an incorrect
  final evaluation plus `((Q+1+n)/2^128)^2/32`. The [one-layer GKR
  theorem](../Proofs/CryptixProofs/CertiAkita/OuterGkrSecurity.lean)
  retains disagreement with the anchor's incoming point or child tuple.
  Its oracle experiment randomizes the sum-check chain. Anchor binding,
  the separate mixing and folding draws, joint composition across layers
  and authentication of the final leaf claims remain open.

### Space available for the PCS

The [worksheet](../Cryptix/CertiAkita/Shallow.lean) uses the implemented
GKR framing. The AIR and shift columns assume a four-bank verifier with
120 trace evaluations and 20 targets. Those counts can change when the
new trace is assembled. The original Ix ceiling is strictly below
100,000 bytes. The remaining amount must cover **all** other data.

| Outer log rows t | GKR bytes | AIR model | Shift model | Subtotal | Remaining |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 20,888 | 6,792 | 2,000 | 29,680 | 70,319 |
| 22 | 24,752 | 7,120 | 2,136 | 34,008 | 65,991 |
| 24 | 28,944 | 7,448 | 2,272 | 38,664 | 61,335 |
| 26 | 33,464 | 7,776 | 2,408 | 43,648 | 56,351 |
| 28 | 38,312 | 8,104 | 2,544 | 48,960 | 51,039 |
| 32 | 48,992 | 8,760 | 2,816 | 60,568 | 39,431 |

The outer log row count t must be measured on the actual inner verifier.
The private route's m = 22 and b₀ = 4 are independent inner parameters.
The proposed 105–200 KB range would require a separate envelope decision
if observed. Neither route currently accepts this format.

### BLAKE2b trace

[One mixing operation](../Cryptix/CertiAkita/OuterBlake.lean) uses
520 fp128 witness cells. Its 524 equations cover Boolean bits, packed
64-bit additions with two-bit carries, XOR and the four rotations.
[Row.check_iff](../Proofs/CryptixProofs/CertiAkita/OuterBlake.lean)
proves uniqueness for six fixed input words. The [compression theorem](../Proofs/CryptixProofs/CertiAkita/OuterCompression.lean)
checks 12 rounds of four column and four diagonal operations in order.
That is 50,304 G equations per compression. The trace height depends on the
layout of these gates.

The [full-byte checker](../Cryptix/CertiAkita/OuterHash.lean) checks
every intermediate digest. [Hash.check_iff and Hash.key_iff](../Proofs/CryptixProofs/CertiAkita/OuterHash.lean)
identify the exact trace and output for arbitrary message bytes and for
the framed sum-check input. The checker derives byte loading, padding,
counter updates, input bit expansions, initialization and feed-forward
with native Lean functions. A committed AIR must constrain those
operations and the state transitions inside its own trace. The tests
cover empty, aligned and partial final blocks, a four-block sum-check
key, altered carries, flags, counters, intermediate states and digests.

### CPU range-table experiment

[CheckAkitaGkr](../scripts/CheckAkitaGkr.lean) constructs deterministic
Goldilocks products. It checks all 14 arithmetic gates and places the
26 range cells of each row on a bus with one entry per leaf. It derives
a public histogram and uses fixed bus challenges. The final check
recomputes the leaf evaluation directly from the supplied table. A
changed proof must fail. These public inputs and direct checks keep the
test independent of a PCS or private witness.

[fastMessage_eq](../Cryptix/CertiAkita/OuterGkrProver.lean) proves
that high Boolean coordinates select a subtree without changing the
message. [Cost.layer_reads](../Proofs/CryptixProofs/CertiAkita/OuterGkr.lean)
bounds reads per column and interpolation node by n·2ⁿ across the
n rounds of one layer. Each number below comes from one native Lean
CPU run with a 131,072-attempt budget per nonce. Proving includes
nonce search. Replay excludes the direct leaf check. All times are
in milliseconds, with fixture construction outside the timers.

| Leaves | Products | Range entries | Proof bytes | Dense prover | Optimized prover | Replay | Leaf check |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | 39 | 1,014 | 4,592 | 3,791 | 1,208 | 3 | 3 |
| 4,096 | 157 | 4,082 | 6,488 | 47,627 | 2,897 | 9 | 14 |
| 65,536 | 2,520 | 65,520 | 11,264 | — | 25,632 | 97 | 241 |
| 262,144 | 10,082 | 262,132 | 14,144 | — | 105,915 | 170 | 970 |

## IxCC artifact

The [client](../scripts/check-akita-outer-ixcc.sh) targets the
[public product verifier](../Cryptix/CertiAkita/OuterPinned.lean)
with Ix `10574de650` on `jcb/ix-0.7-certiakita`, Lean 4.37.1 and
IxCC Mode `0x03`. This is a separate target from the modulo-13 smoke.
The proof input is 3,640 bytes. The ELF with its embedded certificate
is 156,092,872 bytes. The separate replay certificate is 19,096,877
bytes. The reader uses the existing 160 MiB binary budget.

The first attempt stopped at `ground.tier1: checkArrL: letWitL`.
The only missing domain in the 534-definition stdin closure belonged
to `Fp128.readScalar?.ixByteRead`. The exporter now includes
[a closed definition of type UInt8](../scripts/akita-ixcc/Export.lean)
in both environments. The independent reader confirmed identical
verifier and theorem addresses before and after adding the witness.
The environment root and theorem file digest changed. All original
grounding predicates remain enabled.

| Artifact | Constants | Bytes |
| --- | ---: | ---: |
| Binary environment | 16,841 | 136,343,662 |
| Anonymous theorem environment | 17,218 | 78,152,257 |

The CPU run passed certificate replay, grounded executable verification
and the separately linked `IxCC/tools/VerifyRouteD.lean` checker. The
last check returned 0. Altering the ELF or supplying the wrong theorem
digest returned 3. The compiled verifier printed `#1` only for the
honest input and `#0` for seven mutations. The modeled exit theorem
applies `Cryptix.CertiAkita.OuterPinned.accepts` to stdin. The probabilistic
theorem `OuterPinned.false_sum_128` is in the Lean proof package and is
outside the ELF's deterministic statement.

Use the commands below with a built Ix worktree of the indicated revision.
The build and pin derivation each return 5 on successful partial work.
The four values must be independently reviewed and authenticated. Values
produced alongside the ELF let a reviewer reproduce this experiment and
provide no external trust anchor.

```sh
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --build
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --derive-pins
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --route-d "$target" "$env" "$thmDigest" "$theorem"
python3 scripts/akita-ixcc/fixtures.py .lake/akita-outer-ixcc/verify
```

## Remaining production work

1. Bind the candidate draws to a full Rust and Lean matrix schedule.
   Verify the extension embedding, setup, all equations, rejection rules
   and canonical proof bytes. Obtain and check the required MSIS evidence
   with explicit assumptions. No Category 5 or 256-bit claim is assigned.
2. Constrain the real one-shard aggregation-v7 or blinded WHIR verifier,
   including its exact claim and program, parser, quintic operations,
   Merkle paths, hash transcript and global bus. Commit the trace and
   authenticate GKR, AIR, shifted evaluations and column openings.
3. Prove the computational binding and collapsing-Ajtai bridge for
   that schedule, compose quantum extraction and prove blinding for
   the private route under its actual joint distribution.
4. Export the complete authenticated verifier, measure the full proof
   size, validate the final application theorem via Route D and compare
   against real accepted and rejected inputs. Keep the existing Ix
   protocol available until those gates pass.

## Reproduce the component checks

Run from the Cryptix root with Lean 4.37.1 and the pinned proof dependencies.

```sh
python3 CryptixTest/CertiAkita/vectors/outer_q2.py
lake exe akita-outer-check
lake exe akita-gkr-check 12
scripts/check-akita-qrom.sh
make -C akita-gpu test-q2-host
```

The [statement locks](../Proofs/CryptixProofs/CertiAkita/AuditOuter.lean)
include the numerical bounds and the remaining GKR event. The
[CUDA source](../akita-gpu/q2.cu) shares the host implementation of
extension folding, polynomial updates and signed draws. The CPU checks
compare those functions with independent integer arithmetic. Device
compilation and execution are pending.
