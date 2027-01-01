# Ix 0.6 handoff · Where should WHIR end when Akita is available?

**Please record stage timings for the current fixed-C claim and save
its proofs before and after Hop 2.5.** Include the first WHIR proof
if available. The 0.7 team can then measure which stages can disappear.
Keep the 0.6 verifier, tags, keys, rejection tests and release pins
intact. Run experiments separately on the CPU build server. GPU
testing is on hold.

On the shared Xeon, use a unique directory under `/var/tmp` or
`/home/john/tmp` for repositories, Lake trees, Cargo targets, scratch
and proof files. Set `TMPDIR` and `CARGO_TARGET_DIR` there explicitly.
The [reproduction steps](certiakita-matrix-fold.md#reproduction)
include a shell example. Check for other users of shared dependencies
before discarding a staging tree.

Akita changes the objective. Today the last WHIR proof must be small
enough to send. If Akita proves the inner verifier accepted, **only the
outer proof goes on the wire**. An internal proof can be larger if it
makes the whole prover faster and its verifier cheaper to prove. Public
jobs can skip WHIR entirely. Private jobs need a hiding boundary before
the transparent outer prover sees its inputs.

## What the CPU measurements change

**Benchmark both zero-WHIR public routes.** On a historical 69-circuit
Mathlib pair with identical original claim bytes, Hop 2.5 removed
**90.2% of the verifier compute macro-rows** and **79.4% of its runtime
BLAKE2b compressions**. This can justify the extra stage if its proving
cost is lower than the outer work saved. For the private route even
the smaller trace exceeds M22 by a factor of 21.4. Start a dedicated
blinding AIR or bound v7-zk comparison before tuning the LDE.

| Input to the verifier | VM steps | Runtime BLAKE2b compressions | Compute macro-rows | Minimum log₂ rows |
| --- | ---: | ---: | ---: | ---: |
| Archived Mathlib, original v7 | 198,413,309 | 222,439 | 229,242,405 | 30 |
| Same archived claim after Hop 2.5 | 16,435,136 | 45,866 | 22,353,562 | 27 |
| Pinned Init A after Hop 2.5 | 16,399,618 | 45,656 | 22,293,264 | 27 |
| Pinned Mathlib fixed-C, original v7 | 204,456,495 | 218,282 | 234,899,821 | 30 |

**Only the first two rows are paired.** The [CPU regression](../whir-prover/src/akita_cut_tests.rs)
checks both historical key identities, equality of the original claims,
the derived narrow claim, both v7 proofs and full tape consumption.
It does not establish equivalence of the historical program to a
current release pin. The archived keys are test-only. The pinned Init
and fixed-C rows use different statements. No row times the generation
of Hop 2.5, an outer proof or an LDE. A move from log₂ rows 30 to 27
reduces the padded trace by 8× at equal width. Proving time must be
measured separately.

The [wide AIR replay](certiakita-cpu-route.md#streaming-the-wide-air)
checked every padded macro-row of both archived inputs in one CPU
run. The direct replay took **62.299 s** and the narrow replay took
**8.283 s**. This is a 54.016 s saving for the host check alone. Use
actual outer prover times for the Hop 2.5 break-even test. Each replay
still consumes its original proof and evaluates one diagnostic LogUp
point. Neither produces a compressed proof.

The pinned Init narrow proof is 3,755,292 bytes with 142 queries and
28 grinding bits. Three runs gave identical counts. It has 5,487,198,208
lookup rows in the **inner v7 statement**. The Hop 2.5 profiler uses
a separate 2³³ sizing budget, and checks the original and narrow VK
authenticators as a pair. This leaves the direct verifier's budgets
unchanged. Inner v7 lookups and the 4,096-row verifier XOR table count
different things.

The [linked Init A run](certiakita-linked-opening.md) after Hop 2.5
provides a measured **zero-WHIR public route**. The verifier accepts
a 280-byte context, 56,708-byte AIR, 18,932-byte cross-field argument
and 77,408-byte Akita packet against the key and original statement.
The four sections total **153,328 bytes**. Rust and Lean verified them
without the earlier v7 proof. The outer prover and its checks took
1,244.30 s on the CPU server, excluding generation of Hop 2.5. The
AIR step accounted for 1,099.52 s. Reducing the amount of verifier
computation sent to the AIR matters more in this run than optimizing
the 9.50 s for projections and the new sumcheck.

For fixed-C, compare the original v7 verifier, Hop 2.5 verifier and
a retained short WHIR verifier on the **same claim**. Include the cost
of producing each retained proof. The old 133,855-byte AIR and PCS
measurement lacks the cross-field argument and excludes its context.
Use the four-section total for architecture comparisons. Size, full
QROM soundness and executable certification remain open. Private
claims still need a separate privacy boundary.

The [pure Lean probe](../scripts/akita-ixcc/CheckHop25.lean) additionally
checked the full pinned A root key, the manifest endorsement and
authenticator of its narrow key, the 160 → 176 byte derivation and
`verifyV7EnvelopeBytes false` on that exact proof. It took 34.664 s
under `lean --run` and rejected changes to either claim. Its
`check_iff` theorem passed strict kernel replay. It describes these
checks and stops before the Ix execution relation. The 142-query
profile needs its own bound before using any 187-query theorem.

## Experiments in priority order

| Case | Work after a common aggregation-v7 root | What would justify keeping it |
| --- | --- | --- |
| Deployed control | Optional Hop 2.5 → Hop 3 WHIR → terminal WHIR, with the M24 bridge only when selected | Establish the actual time, memory, bytes and security profile for transparent `F9 04` and ZK `F9 05` separately. |
| A, direct public | `F9 00` root → prove the bound v7 verifier with Akita | Zero WHIR hops. Prefer this if the cost of checking the wide root is low enough. |
| A, narrow public | Hop 2.5 → prove the narrow v7 verifier with Akita | Also zero WHIR hops. Keep Hop 2.5 only if it saves more outer proving time than it costs. |
| A, early WHIR cut | One transparent WHIR proof → prove its verifier with Akita | Test if the much smaller verifier pays for one WHIR pass. Stop before the WHIR size-reduction tail. |
| B, private | One bound CertiWHIR-ZOOK proof → prove the blinded verifier with Akita | Spend one hop on blinding. Start at M22 with low blowup if the actual relation fits. |
| Size-only control | Finish the deployed ladder → wrap its final proof | Measures the benefit of replacing only the final wire object. It still pays for the entire ladder. |

For the Akita rows, “prove the verifier” means enforce the pinned key,
original public statement, canonical parsing, transcript, grinding,
openings and acceptance in an AIR checked by GKR, sum-check, LogUp
and Akita. A commitment to serialized proof bytes or a swap of the PCS
in the old WHIR prover does not establish this relation. The proposed
Ix 0.7 routes are `F9 0D` and `F9 0E`. No 0.6 dispatch change is requested.

**If checking v7 dominates**, move the boundary earlier. Compare a
dedicated verifier AIR with proving the upstream aggregation AIR and
its lookup and public buses directly using Akita. That second design
can eliminate production of the v7 root itself. It requires access to
the upstream columns and a fresh proof connecting them to the same Ix
`CheckEnv` claim. Measure it from the common *upstream* input and include
all witness generation. For private inputs the analogous experiment
must blind before crossing into the transparent prover.

## New public benchmark after Hop 2.5

The [current continuation](certiakita-range16.md) commits the small
range digits, verifies both range stages and reduces the fold and
five pending claims to one opening. The Init A public packet reaches
90,912 bytes, or 87,183 bytes with exact restoration of the narrower
signed prefix. The single opening is still pending. These measurements
do not justify removing the existing 0.6 release verifier. The
experiment still bypasses all WHIR proof hops on the public route.

The [p275 matrix run](certiakita-matrix-fold.md) on the pinned Init A
claim now goes through a fresh commitment, AIR, quadratic link and
first challenge with **zero WHIR proof hops**. The prover checked
both first-fold equations against its source. The four sections take
77,620 bytes before recursive authentication. The 100,000-byte target
and full security certification remain open.

The largest CPU cost in that run was the external AIR, 945 seconds
after loading, versus 6.8 seconds for the source commitment. The full
separate response diagnostic took 53.54 seconds, including 11.75
seconds for the fold itself. These numbers exclude the earlier v7 and
Hop 2.5 proof generation. For the fixed-C comparison please retain
the cut-specific macro counts, timings and peak memory alongside the
WHIR timings. A change in the outer AIR height can dominate a change
in the inner proof byte count.

The [private successor runs](certiakita-matrix-fold.md#cpu-successor-measurements)
also reproduced the challenge and committed the private fold vector in
memory. Packing, checking the two paths and forming the candidate
payload took 0.46–0.67 seconds on Init A. Those runs reused the AIR
and link proofs. The paper's recursive range schedule does not admit
the experimental 16-bit carried digits. Keep these costs separate
from a full compression comparison until the range proof and terminal
opening are measured. The Route B privacy obligation is unchanged.

Cryptix commit `e74b6444` is the independent CPU memory change.
It defers the GKR leaf columns and the bank tables on large external
transparent proofs. Peak memory on the new Init A AIR was 67.6 GiB.
The ordinary WHIR, ZOOK and CUDA callers retain their previous paths.
Compare the `compact_cpu_` parity tests before applying this idea to
any other caller. Both archived Mathlib and pinned Init A cut tests
passed separately on the server.

### IxCC notes for the parallel session

On the isolated 0.7 worktree a C2 failure in `cast` at `Eq.rec`
traced to `String.toNat?` while parsing the key manifest. The
list-based `entryNat?` in local Ix commit `b0a8e7e2f3` has a Lean proof
of equality for every input string. `Scripts/Akita/CheckEntries.lean`
covers separators, malformed indices, duplicate entries and the
original manifest bytes. The 128-byte literal split at `bcf114b77b`
also brings the matrix request under the counted-cell closure
conversion work limit. Recheck all addresses after either change.

A separate issue involved `IxStringEquations.String_length` and two
lemmas it uses. Generating those proofs independently with different
imports left three declarations out of the theorem environment. The
[matrix export script](../scripts/akita-ixcc/matrix-ixcc.sh) imports
the same length proof before loading the proof-side dependencies.
A passing closure check exits 5. Only the full Route D path on the
exact ELF can certify an executable.

On `bcf114b77b` all four changed pins were rejected. The native build
stopped at the [verified array layout check](certiakita-matrix-fold.md#verification-results)
for the `natToLimbs` binding `f8.x2`. The function and variable numbers
are specific to the matrix export.

The [compiler replay](certiakita-matrix-fold.md#replaying-the-array-layout-check)
found one recursive worker shared between the verifier and the Nat
library after type erasure. Ix `06c28ed7b4` separates the two uses of
`Array.appendCore.loop` with a full-arity P4 specialization. On the
same binary input the shared count fell to zero and all 14 failing
arithmetic layouts passed. If a 0.6 target reports a similar error,
inspect the call graph from the program roots and the Nat roots
before changing the array checker. The compiler change affects
specialization replay and lives on the isolated 0.7 branch.

The [stdin and manifest checks](certiakita-matrix-fold.md#checking-the-stdin-verifier-and-the-key-manifest)
also give two diagnostics for large 0.6 closures. Repeated empty
options can make source checking explore many types. A named constant
of type `Option String` for the four digest slots preserves the exact
parser result. When `Array.casesOn` disappears from the inferred
source types, check that the compiler actually selected the equality
equations. The current matrix experiment needs complete 64-byte
addresses for the subjects and theorems. Extract them from the
matching named export before assessing a backport.

On the 0.7 branch, `d2c5271c37` fixes the manifest initializer and
`a88a4f63aa` registers the two full-width equality pairs. The latter
also compares the endorsement against the existing key strings with a
proof that all five equal the formatted digest words. Together with
the [byte equality equation](../scripts/akita-ixcc/MatrixDecEq.lean)
these changes kept the actual stdin root through source checking.
The original Ix claim still uses two 32-byte prefixes. Changing that
wire format would require a separate coordinated migration.

The v7 header validator is also relevant to 0.6. If a large verifier
hits the stored-term limit, inspect `validateV7KeyHeader` before
changing the limit. Ix `8aa425be93` factors its continuation after
the length check. The [matrix measurement](certiakita-matrix-fold.md#grounding-budgets)
fell from 26,506,434 to 10,624,594 nodes. The kernel checked equality
on all inputs, including rejected keys. These counts are specific
to the 0.7 matrix verifier. Repeat the measurement on the exact 0.6
target and regenerate any affected pins if adopting the change.

The [five grounding diagnostics](certiakita-matrix-fold.md#from-array-layouts-to-grounding)
are useful for full-sized closures. At Ix `57325c3bbd`, the Boolean
prefix method and explicit program-line branch preserve all three
manifest parsers and bring the stdin closure down to 5,447,920 tree
nodes. The [kernel-checked replacements](../scripts/akita-ixcc/MatrixPrimitives.lean)
cover the bounded cursor header, successful UTF-8 decoding and signed
boundary sums. The matrix export also supplies a closed quadratic
field witness. Each of the five checks now passes on that input.
Run them on the exact 0.6 target before considering any of these
changes for release.

After the five source checks pass, test strict evaluation separately.
In the transparent AIR, `verifyAirSectionTransparentWithSpec` updated
the challenger once more after the final challenge and discarded it.
Removing only this unused update passed the strict evaluation test.
The kernel replayed equality with the original function for all
inputs. Keep the target reads, final shift check, and every observation
that feeds a subsequent challenge. The ZK path is unchanged.

Two additional compiler changes are independent of the manifest.
Ix `52c1e95341` aligns the executable reader with the 32,768-instance
direct-object shape limit. This raises the resource allowance of all
counted-cells executable readers. Ix `511476f3de` lets late parameter
promotion finish boxing the stored values, with an upper bound of
six passes. Recheck the consumption limits, generated code and
independent artifact pins when assessing either change.

Exercise the ELF on a real input in addition to checking its certificate.
The matrix program exhausted the default 64 MiB region on the honest
1,041,351-byte Init A frame even though Route D passed. Replaying
the same certificate with a 2 GiB virtual region and a 128 MiB stack
gave the expected result on that frame and every mutation. Recheck
the exact ELF after any layout change. See the [native run](certiakita-matrix-fold.md#running-the-first-fold-request-as-an-elf).

Both `verify-exe` and the separate Route D consumer passed on that
larger ELF. The consumer used producer-supplied addresses. Two
shared-Xeon runs checked the honest first-fold request in 29.31 and
35.17 seconds. These figures exclude recursive authentication and
the one-time compiler and executable checks.

## What the 0.6 session can return now

1. For the same public one-shard input, save the original VK, claims
   and `root_v7_envelope.bin`. Also capture `hop25.vk.bin`,
   `hop25_claims.bin`, `hop25_v7_envelope.bin` and the Hop 2.5 report
   from `crates/ix-prover/src/e2e_prove.rs`. Record the actual selected
   tier, preset and bridge flag. Inspect the existing `--no-hop25` and
   `--hop25-dir` branches. If a branch fails sizing, report the failure
   and retain its public inputs for measurement.
2. Bind both runs to the original claim. In `hop25.rs`,
   `hop25_narrow_claims_from_inner_claims` derives a **20-word** row
   from the pinned bus code, 16 words of the original claim digest and
   three zeros. Check that derivation, the verifier program, both key
   pins and both claim digests. The direct profiler below takes an
   **18-word** claim. Use its separate `--hop25` mode below and cross-check
   the Ix tier selector. Truncating or swapping the narrow claim would
   change the statement.
3. In `whir_d2.rs` record the first WHIR output and timing separately
   from the terminal pass. Preserve the program, public inputs, parameter
   vector and verifier result needed to replay that boundary. Use public
   fixtures only. Avoid double-counting a shared Hop 3 or Hop 4a when
   both terminal modes are emitted.
4. Return one row per stage using the worksheet below. Mark unavailable
   quantities as unknown. The 0.7 session owns the outer prover, measurement
   of the new AIR and the new proof and artifact pins.

| Stage and input ID | Prove / verify ms | Peak RAM | Inner / final bytes | Verifier BLAKE2b blocks | CPU / hash / memory / lookup rows | Width, padded rows, fits? |
| --- | --- | --- | --- | --- | --- | --- |
| Raw v7 root | | | | | | |
| Hop 2.5 | | | | | | |
| First WHIR | | | | | | |
| Each terminal or bridge | | | | | | |
| Outer witness and proof at each viable boundary | | | | | | |

Count Merkle, transcript and other BLAKE2b work separately, including
actual path sharing. Separate verifier work inside the next AIR from
hashes executed by the inner prover. Record CPU, thread count, build
revision, repetitions, setup and I/O consistently. For each eligible
route compare **retained stage time + outer witness time + outer proof
time**, measured from the same starting point. For example, keep Hop
2.5 if `T25 + Touter(narrow) < Touter(raw)` or if it is needed to fit.
Report verifier time separately. A smaller first LDE or fewer hashes
alone cannot decide the winner.

## One-hop privacy and M22 feasibility

The new blinder would prove the bound aggregation relation directly.
The current Hop 4 verifier checks an earlier WHIR proof. Changing its
preset to M22 would still leave the earlier proof to produce. The
[existing Hop 4 projections](certiakita-ix-0.7.md#measured-baseline-and-gap)
answer a different sizing question.

* Check capacity **before allocating an LDE**. In the present four-bank,
  20-column layout, M22 leaves `2^(22−2) − 4,096 = 1,044,480` compute
  macro-rows. The direct fixed-C run below took 234,899,821. Its
  218,282 runtime BLAKE2b compressions alone require
  `218,282 × (104 + 4) = 23,574,456` hash and message macro-rows,
  **22.6 times the budget**, even before ROM hashes and CPU work.
  These costs belong to this layout. Widening addresses or reducing
  blowup does not fix the row count. After Hop 2.5, the pinned Init
  fixture still needs 4,930,848 runtime hash and message macro-rows.
  Even with zero other work the present layout fits just 9,671 such
  compressions. The fixture has 45,656.
* Measure the narrow boundary separately. If neither fits, cost a
  dedicated or wider verifier AIR with its own lookup, memory and
  padding costs. In parallel compare a single bound v7-zk `F9 02` proof
  with its own key, statement check and privacy argument. Select a
  route publicly in advance. Never fall back to a transparent proof
  based on a private failure.
* For an input that fits, start with **m = 22, b0 = 4, qpow = 28**.
  The [revised queries](certiakita-qrom.md#independent-privacy-gate-for-the-blinded-route)
  are `[123,80,60,48,40]`, 351 total and 7,920 unshared path positions.
  Compare b0 = 5 at the same qpow, `[99,69,53,44,38]`. The original
  b0 = 3 grid exceeds the per-round proof limit. The blinded first
  domain is `2^(m+1+b0)`, so M22 b0 = 4 gives 2²⁷ points versus 2³¹ at
  M22 b0 = 8 or 2³² at M23 b0 = 8. This measures domain size only.
* Give the internal proof its own profile and bounds. Preserve v2
  rejection of retired M22 shapes. The isolated wrapper receives only
  the public statement, the bound blinded proof and independent fresh
  randomness. Keep the original witness, transparent proofs and masking
  state out. The [weighted M22 results](certiakita-weighted-m22.md)
  leave a separate joint privacy proof over bytes, metadata, retries,
  aborts, oracle access and quantum side information. A secret claim
  itself needs a hiding public statement.

## Evidence required to call a route compressed

The recipient must verify **one** proof with the expected statement
and reviewed pins, without the inner envelope, disclosed columns or
a second replay. Count all framing, setup openings and proof-specific
data toward **< 100,000 decimal bytes**. Report the transport size too.
The [linked public result](certiakita-linked-opening.md) reaches
standalone verification of the four experimental sections on pinned
Init A. It misses the wire cap by at least 53,329 bytes. The older
[fixed-C tape and synthetic AIR packets](certiakita-cpu-route.md)
still require the original v7 body. Neither benchmark gives a 128-bit
QROM result. The production schedule,
full bound and Route D artifact remain separate gates in the
[0.7 integration plan](certiakita-ix-0.7.md).

## 0.6 regression and proof reuse

The comparison used Ix 0.6 `4f92d630bcdb`, Ix 0.7 base `47439ccd93c7`,
Cryptix 0.6 `f33fb4081290` and Cryptix 0.7 `a47f37e`. The shared
inputs were compared before adding the 0.7 Rust diagnostics. Both
pairs use Lean 4.37.1. The 0.6 worktrees were left untouched.

### A real fixed-C root exceeds the direct Hop 3 profile

The public Mathlib one-shard fixture has a 963,730-byte verifying key,
a 160-byte original claim and a 22,458,305-byte transparent envelope.
The key authenticator matches `aggregation-v7-c-vk-auth64` in the Ix
formal key manifest. The CPU Rust verifier, the `ix-prover` statement
check and the shared pure Lean `verifyV7EnvelopeBytes false` all
accepted it. Lean rejected a changed external claim. Its envelope SHA-256 is
`807e7ed831eb2428797411975b7e9d664b7fd5c3ae5c360423bf643ee7cf4b72`.
The key SHA-256 is
`0a40d14f6d155e34ca5b23dc3def40bc6bc778b04531b878307fc7bfd658ea9f`.

| Resource | Fixed-C fixture | Existing limit |
| --- | ---: | ---: |
| Circuits | 70, with 66 active | 32 in the Hop 3 ROM |
| Constraint graph nodes | 172,359 | 4,096 in the ROM |
| Pinned values | 8,814 | 2,048 in the ROM |
| Matrices | 204 | 96 in the ROM |
| Maximum main width | 1,264 | 512 in the ROM |
| Batch messages | 28, up to 3 arguments | 0 in the dynamic Lean profile |
| Lookup rows | 1,413,745,664 | 536,870,912 in the dynamic Lean profile |
| Interpreter steps | 204,456,495 | Less than 2²⁴ in the AIR |
| Memory cells | 1,798,322 allocated | At most 65,536 in the AIR |

The last two measurements come from a separate, wider counting ROM.
Its 234,899,821 compute macro-rows plus the lookup region imply
`log_n = 30` at four rows per macro-row. This run checks every
instruction and consumes both witness tapes. It cannot produce
valid witness columns under the original address and timestamp checks.
The larger allocations also affect the memory initialization and
drain cost.

The [fixed-C Lean probe](../scripts/akita-ixcc/CheckFixedC.lean)
reports that the dynamic prefix check fails. At batch bounds
`⟨1,1,64,18,2^30,2^31⟩`, the fixed-key, preparation and prefix checks
all pass and the five-field numerator is 3,548,716,785,950. The
original verification ran in 224.53 seconds via `lean --run`. This
is an interpreted regression, separate from native performance.

**Check the exact input to Hop 3.** A single shard alone does not
justify a size tier. The measured narrow roots fit a larger Hop 3
tier in the current ladder. The direct fixed-C numbers apply to a
different program.

The [CPU profiler](../whir-prover/src/bin/akita-profile.rs) checks
the transparent fixture and, with an expected authenticator, reports
actual execution counts. Retain the independent key pin. The embedded
header digest, whole-key digest and VK authenticator have different
meanings. The claim digest covers 18 canonical words, excluding the
two bincode lengths.

```sh
export AKITA_EXPECT_AUTH=$(awk '$1 == "vk-b2m16" && $2 == "aggregation-v7-c-vk-auth64" {print $3}' "$IX_ROOT/tools/formal-aiur.keys")
test "${#AKITA_EXPECT_AUTH}" = 128
cargo run --release --locked --manifest-path whir-prover/Cargo.toml --bin akita-profile -- \
  "$VK" "$ENVELOPE" "$CLAIMS"
```

For the pinned A or C Hop 2.5 measurement, supply the **original**
key and claim alongside the three narrow files. Use the same build
directory on the CPU server. The command checks the pair internally.

```sh
cargo run --release --locked --manifest-path whir-prover/Cargo.toml --bin akita-profile -- \
  --hop25 "$VK" "$CLAIMS" "$HOP25/hop25.vk.bin" \
  "$HOP25/hop25_v7_envelope.bin" "$HOP25/hop25_claims.bin"
```

To check the same input with the isolated Ix 0.7 worktree, choose
`A` or `C` externally. Run from Cryptix with absolute file paths.

```sh
(cd "$IX_ROOT" && lake build +Ix.Cert.Akita.BindingPins)
export LEAN_PATH="$(cd "$IX_ROOT" && lake env printenv LEAN_PATH)"
lean --run scripts/akita-ixcc/CheckHop25.lean "$KIND" "$VK" "$CLAIMS" \
  "$HOP25/hop25.vk.bin" "$HOP25/hop25_claims.bin" "$HOP25/hop25_v7_envelope.bin"
```

The optional external-fixture tests use `AKITA_69_ROOT` for the old
69-circuit Mathlib root directory, `AKITA_69_HOP25` for its matching
narrow proof and `AKITA_INIT_HOP25` for the pinned Init A directory.
They check the recorded counts and reject changed keys, claims, headers
and proof data. They need no GPU. Add `AKITA_REPLAY_CUTS=1` to also
stream and check all the padded rows on the historical pair. See the
[wide replay commands](certiakita-cpu-route.md#streaming-the-wide-air)
for individual pinned jobs.

```sh
cargo test --release --locked --manifest-path whir-prover/Cargo.toml \
  --lib akita_trace::cuts -- --ignored --nocapture
```

### Proofs worth porting

* The compared revisions have identical `Ix/Cert/MultiStark`,
  `Cryptix/CertiFRI`, `Cryptix/CertiBlake2b`, and
  `crates/ix-prover/src/whir_d2.rs`. The baseline `whir-prover`
  sources also agree. The new Rust diagnostic code is a separate
  change. Keep the local 0.6 `BoundVerifier.lean`, wrapper and pins.
* The only change under `Proofs/CryptixProofs/CertiFRI` at the
  compared revisions is [the Fp5 norm proof](../Proofs/CryptixProofs/CertiFRI/P3/GoldilocksExt5.lean).
  Commit `8d22d683b4ecca746eccbcd64b0aa652a39d19cf` proves the
  projection identity before substituting the five-factor product.
  This is the smallest candidate for IxCK replay trouble in that proof.
* [Physical execution](../Proofs/CryptixProofs/CertiAkita/V7PhysicalBatch.lean),
  [rejection windows](../Proofs/CryptixProofs/CertiAkita/V7WireWindow.lean),
  [the tensor projection](../Proofs/CryptixProofs/CertiAkita/V7TensorProjection.lean),
  [zero-bit fold replay](../Proofs/CryptixProofs/CertiAkita/V7RecoverLoop.lean)
  and [the final counter stream](../Proofs/CryptixProofs/CertiAkita/V7TailWordsProjection.lean)
  exercise shared behavior. In particular the generic live
  `Challenger.checkWitness` at zero bits skips the witness entirely.
  At 28 bits, grinding and the 187 indices consume 188 whole words
  from 24 counter blocks. Four words stay buffered.
* [The physical challenge reduction](../Proofs/CryptixProofs/CertiAkita/V7RecordSum.lean)
  prices all tensor and fold tests and the final queries, with the
  row-authentication term visible. It uses one shard, the checked
  system, a sufficient physical message span and 187 queries.
  The dynamic-key specialization does not apply to this fixture.
  The [recorded numerical theorem](../scripts/akita-ixcc/CheckV7RecordedBounds.lean)
  uses the executable field numerator and accepts either profile's
  arithmetic. It still requires row and matrix bounds. The APQ2, matrix
  and two-body admission conclusions concern 0.7. Rebuild any imported
  proof closure with 0.6’s verifier.

The M22 weighted results apply to that blinding profile. A deployed
M23 hop needs its own instantiation and privacy argument. The
recorded-history theorem supplies neither a production Akita ELF
nor a new privacy result for the 0.6 release.
