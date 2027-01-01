# Route A CPU benchmark

See the [four-section benchmark](certiakita-linked-opening.md) for the
newer verification path that needs only public inputs. The commands
below cover the earlier replay measurements.

The [wide public benchmark](certiakita-wide-route.md) now runs GKR
and Akita on a pinned Init A input after Hop 2.5. The two sections
total 133,855 bytes. The measurements below also cover the direct
fixed-C root, which has a different statement and much larger trace.

This is a public replay benchmark for the [pinned Ix comparison](certiakita-recorded.md).
It runs the real v7 verifier and produces independently replayable Akita
commitments. There is **no standalone compressed Ix proof yet**. Both
commands require the original v7 envelope at verification. The packets
start with `IxAkCPU1`. No production tag is assigned.

## Measurements

The CPU server used Rust 1.99.1, release mode, 12 Rayon threads and
the BLAKE2b-512 transcript in Akita `3bb2915`. It was a shared machine.
These times include neither CUDA nor an IxCC executable.

| Input | Fixed-C Mathlib root | Generated one-circuit v7 fixture |
| --- | ---: | ---: |
| Original transparent envelope | 22,458,305 B | 209,187 B |
| Public claim | 160 B | 160 B |
| FRI queries / grinding | 187 / 28 bits | 187 / 28 bits |
| Verifier steps | 204,456,495 | 1,890,116 |
| Compute macro-rows | 234,899,821 | 2,795,611 |
| Allocated memory cells | 1,798,322 | 36,662 |
| Row count at four rows per macro-row | 2³⁰ in separate streaming replay | 2²⁴ materialized |
| Akita source | Checked scalar and extension tapes | All 20 banked columns |
| Packed Fp128 entries | 2,022,023 | 167,772,160 |
| Padded polynomial variables | 24 | 28 |
| Akita opening | 73,560 B | 75,567 B |
| Serialized public group | 471 B | 471 B |
| Setup identity and framing including value | 122 B | 122 B |
| AIR, GKR and shift sumcheck | Absent | 47,388 B |
| Benchmark packet | 74,153 B | 123,548 B |
| Envelope plus packet | 22,532,458 B | 332,735 B |

The fixed-C run used `ix-prover akita-bench`. Median wall time across
three fresh producer and replay processes was **3.579 s** to produce
and **3.308 s** to check. Median Akita setup, import, commitment, MLE
and opening time together was **365 ms**. All three packets had SHA-256
`b88db1978cc2f4efd9d7ff2f606342b805bea59ea12c61bf6047555f987217e9`.
The harness confirmed rejection of changed claims, v7 body, frame
and PCS proof. The two process times include the Ix statement check
and worker startup. The PCS timing does not.

The AIR fixture used the standalone worker in one release run. It
took 153.02 s including self-checks and negative controls. The AIR
prover and its own checks took 143.98 s, the Akita stage took 3.91 s,
and independent full replay took 7.35 s. A changed AIR payload was
rejected. The fixture uses the v7 floor with a small circuit and one
FRI fold. It is not an aggregation deployment key. The larger fixed-C
input is explicitly rejected by the original `prove-air` mode.

The smaller fixture misses the strict packet limit by **23,549 B**.
At this opening size only 23,839 B remain for the AIR section under
the 99,999 B maximum. These are direct measurements with the current
field choices. They do not price a future non-native opening proof.

## Verification boundary

[The trace adapter](../whir-prover/src/akita_trace.rs) decodes the
layout-8 key, checks its independent authenticator and original claim,
checks the v7 parameters, runs the reference verifier and constructs
the actual witness tapes. The normal ROM retains its 16-bit address
and 24-bit time checks. A separate, explicitly identified sizing ROM
counts execution for larger keys. It never emits truncated AIR columns.
The [0.6 handoff](certiakita-ix-0.6-handoff.md) records the capacity
limits and fixture identity.

[The worker](../akita-gpu/route/src/lib.rs) packs two canonical
Goldilocks words per Fp128 scalar in little-endian order. No reduction
is needed because the largest packed pair is below the Fp128 modulus.
The shape and both tape lengths are bound before challenge generation.
The [PCS adapter](../akita-gpu/route_pcs.rs) uses the public seed,
direct schedule row and canonical group. The versioned context binds
the original key, proof and claim, verifier program, shape, mode and
expected authenticator. The verifier re-executes and recommits first.

For a supported AIR, the digest of the public commitment seeds the
[transparent GKR/LogUp and shift proof](../whir-prover/src/hop4_air.rs)
before challenge sampling. The host separately checks every Goldilocks
extension target against the disclosed columns. The Akita opening
proves an Fp128 evaluation of packed data. A pairwise serialization
cannot transfer the arithmetic of the Goldilocks quintic extension.
Removing replay requires a proved relation between these evaluations,
or a native Fp128 verifier AIR. The real fixed-C execution still needs a
succinct prover for a feasible trace. The stock PCS has its own
challenge and setup assumptions.

## Streaming the wide AIR

The [host checker](../whir-prover/src/akita_wide.rs) now evaluates
the full fixed-C trace. It uses separate 24-bit addresses and 32-bit
clocks, without changing the v2 layout or wire acceptance rules.
The [streaming interpreter](../whir-prover/src/micro_vm.rs) first
collects the ROM and memory multiplicities, then replays the CPU
steps. A tile holds 32,768 macro-rows and the last four predecessor
rows. The interpreter also retains RAM and coprocessor events.

These are single release runs using 12 Rayon threads on the shared
CPU host. The replay timer starts after key, claim, v7 verification and
sizing. Peak RSS and wall time cover the whole profiler process.
The pinned inputs are different jobs.

| Input | Macro-rows checked including padding | Replay time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Fixed-C Mathlib | 268,435,456 | 59.339 s | 62.64 s | 1,517,540 KiB |
| Pinned Init A after Hop 2.5 | 33,554,432 | 7.492 s | 7.79 s | 404,304 KiB |
| Generated one-circuit fixture | 4,194,304 | 1.009 s | 1.04 s | 269,712 KiB |

A separate paired run on the archived 69-circuit Mathlib fixture took
62.299 s for 268,435,456 macro-rows before Hop 2.5 and 8.283 s for
33,554,432 after it. The [handoff](certiakita-ix-0.6-handoff.md)
identifies the historical keys and the timing boundary. Both runs used
the same original claim. They omit the production of the narrow proof.

The host checks the emitted order, dimensions, zero padding and
each active algebraic constraint separately. It evaluates all 16
rational leaves per macro-row at a deterministic pair of Goldilocks
challenges, rejects zero denominators, and compares the combined sum
to the key, claim, program and memory boundary. This is one diagnostic
point. Passing it gives no cryptographic assurance of exact multiset
equality. The host reads the v7 proof again. It emits no proof packet
and runs no PCS, WHIR, LDE or GKR prover.

The [Lean high-byte proofs](../Proofs/CryptixProofs/CertiAkita/WideLimbBridge.lean)
give exact address and timestamp ranges from the constituent byte
lookups. Under prior-timestamp provenance they give strict memory
ordering. [Extension-field checks](../Proofs/CryptixProofs/CertiAkita/WideLimbExt.lean)
and [the audit](../Proofs/CryptixProofs/CertiAkita/WideLimbAudit.lean)
cover the field operations and theorem statements. A full verifier
proof must still establish selector validity, lookup membership and
memory provenance, forbid an overflowing final timestamp, and tie
the executable to this AIR. This changes the host capacity result.
The standalone opening and Route D requirements are unchanged.

Use the profiler on the CPU host with the release key manifest. For
the narrow command set the original and derived paths to a matched
pair. Use the A or C root VK and its own original claims file.

```sh
export RUSTUP_TOOLCHAIN=1.99.1 RAYON_NUM_THREADS=12
export AKITA_EXPECT_AUTH=$(awk '$1 == "vk-b2m16" && $2 == "aggregation-v7-c-vk-auth64" {print $3}' "$IX_ROOT/tools/formal-aiur.keys")
test "${#AKITA_EXPECT_AUTH}" = 128
cargo run --release --locked --manifest-path whir-prover/Cargo.toml --bin akita-profile -- \
  --check-wide "$VK" "$F900" "$CLAIMS"
cargo run --release --locked --manifest-path whir-prover/Cargo.toml --bin akita-profile -- \
  --check-wide --hop25 "$ROOT_VK" "$ROOT_CLAIMS" "$HOP25/hop25.vk.bin" \
  "$HOP25/hop25_v7_envelope.bin" "$HOP25/hop25_claims.bin"
```

## Reproduce on a CPU host

Use sibling directories `Cryptix`, `akita` and `ix`. Use the exact
Akita revision below. The Ix command is in local commit
`5caeebf9b80879cdaef4f185d0dd0dfb86e72ea9` on
`jcb/ix-0.7-certiakita`. On a machine without that worktree,
the worker also accepts a separate binary authenticator via the runner.
Run from the Cryptix root on the build host.

```sh
test "$(git -C ../akita rev-parse HEAD)" = 3bb2915cf2d9064ce027b0d491f6df9517d7f5a6
echo 'b365a9e684e5516b3a5d3ced1fc8a80b021402a4ad445d775614e36bf7d2ac80  ../akita/artifacts/schedules/fp128_dense.aks' | sha256sum -c -
export RUSTUP_TOOLCHAIN=1.99.1 RAYON_NUM_THREADS=12
export CARGO_TARGET_DIR="$PWD/target/akita-route"
cargo build --release --locked --manifest-path akita-gpu/route/Cargo.toml
cargo build --release --manifest-path ../ix/Cargo.toml -p ix-prover --bin ix-prover
worker="$CARGO_TARGET_DIR/release/ix-prover-akita"
ixprover="$CARGO_TARGET_DIR/release/ix-prover"
python3 scripts/akita-route-bench.py tapes "$worker" "$VK" "$F900" "$CLAIMS" \
  "$NEW_RESULTS" --ix-prover "$ixprover" --runs 3 --controls
```

The CLI takes an explicitly trusted executable path, checks the
fixed-C key and verifies the original transparent batch. It rejects
hiding proofs. Only use public inputs. The worker will reopen the
files, repeat input validation and refuse an existing output path.
The separate Ix checkout had an existing missing `ix-zkml-bisect`
entry in its workspace lockfile. Cargo regenerated that entry in
the isolated server build. The local Ix benchmark commit changes
only the three Rust sources.

For the one-circuit AIR exercise, use fresh directories. Proof
generation includes real 28-bit work. The generated authenticator
is appropriate only for testing this fixture.

```sh
cargo run --release --locked --manifest-path whir-prover/Cargo.toml \
  --example akita_fixture -- "$NEW_FIXTURE" --trace
python3 scripts/akita-route-bench.py air "$worker" "$NEW_FIXTURE/key.vk" \
  "$NEW_FIXTURE/transparent.bin" "$NEW_FIXTURE/claims.bin" "$NEW_AIR_RESULTS" \
  --auth "$NEW_FIXTURE/auth.bin" --controls
```

To inspect the size and repetition budgets separately, run

```sh
python3 scripts/akita-shell/route_budget.py --nv 28 --air-bytes 47388 \
  --opening-bytes 75567 --commitment-bytes 471 --header-bytes 90 --setup-bytes 32 \
  --q 2^60 --verifier-calls 100 --lanes 64,64 --sites 1 --success 2^-128 --call-cap 2^128
```

Here the lane counts, success probability and call budget are
hypothetical inputs. Even one full unshortened invocation at these
values costs more than 2²⁰⁴ scalar calls. This is a cost of the
particular calibrated repetition strategy. The calculation does
not establish the number of live coordinates from a schedule, a
lower bound on other extractors or a multi-fold composition theorem.
