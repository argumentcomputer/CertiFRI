# Akita fp128 prover benchmarks

The separate [p275 matrix and first-fold benchmark](../docs/certiakita-matrix-fold.md)
uses `route/src/bin/akita-quadratic.rs` on the CPU. Its public output
is a challenge request. The complete upstream opening sizes below
apply only to the original fp128 schedules.

The [radix-16 continuation](../docs/certiakita-range16.md) is also
CPU-only. It produces the range extension, two sum-checks and a
product argument ending at one pending opening. Use the documented
public replay commands to measure it separately from the CUDA path.

The hybrid prover commits to one dense polynomial, retains the private
opening state and generates a complete Akita opening. It supports the pinned
14, 20, 24, 26 and 28 variable schedules. The driver compares against a
separate CPU build of Akita `3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`.
The unmodified Rust verifier checks the proof, then rejects a changed
evaluation and a one-bit change to the proof.

These are public synthetic inputs. The benchmark has no side-channel
guarantee. The CUDA code is outside the Lean proof and verifier. There is
no Ix envelope, zkML computation or WHIR privacy layer in this measurement.

## Commitment and opening results

One host used an RTX PRO 6000 Blackwell Server Edition, driver 620.70.10,
CUDA 13.5, a Xeon Platinum 8559C and 16 Rayon threads. Rust 1.99.1 built
both executables with the release profile. The table uses the default
upstream Keccak transcript. Times are milliseconds. Each row gives the
median of five warm samples after one cold run for each executable.
The cold column records that first hybrid run, including CUDA initialization.
Each total is the median of the per-run sums of commitment and opening.

| nv | Input | Proof bytes | CPU total | CUDA commit | Hybrid open | Hybrid total | Speedup | Cold hybrid |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 14 | 256 KiB | 68,826 | 90.210 | 2.956 | 81.781 | 84.737 | 1.06× | 352.003 |
| 20 | 16 MiB | 178,961 | 89.035 | 5.985 | 68.303 | 74.177 | 1.20× | 225.801 |
| 24 | 256 MiB | 73,514 | 391.362 | 42.547 | 214.056 | 257.415 | 1.52× | 479.416 |
| 26 | 1 GiB | 75,044 | 893.664 | 145.016 | 297.334 | 442.914 | 2.02× | 668.917 |
| 28 | 4 GiB | 75,563 | 2,614.727 | 550.583 | 519.183 | 1,069.427 | 2.44× | 1,324.283 |

The same experiment with the **upstream BLAKE2b-512** transcript kept
the commitments identical. The proof digests and lengths changed.

| nv | Proof bytes | CPU total | CUDA commit | Hybrid open | Hybrid total | Speedup | Cold hybrid |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 14 | 68,787 | 88.612 | 3.012 | 84.189 | 87.249 | 1.02× | 350.439 |
| 20 | 178,980 | 89.431 | 6.155 | 69.072 | 75.333 | 1.19× | 227.999 |
| 24 | 73,540 | 390.887 | 41.400 | 216.013 | 257.014 | 1.52× | 469.094 |
| 26 | 75,027 | 856.111 | 146.117 | 299.401 | 445.093 | 1.92× | 679.159 |
| 28 | 75,490 | 2,634.289 | 557.663 | 510.902 | 1,068.565 | 2.47× | 1,343.529 |

**The 20-variable row is recursive.** It comes from
`fp128_dense_recursive.aks`. All other rows use `fp128_dense.aks`, which
has no 20-variable single-polynomial row at this pin. The 20-variable
opening alone exceeds 100,000 bytes. Every commitment payload is 256
bytes. The proof column counts `proof.bin` alone.

The timers include device allocations, transfers, CPU work inside
`commit` and `batched_prove`, and a fresh transcript per opening. Setup,
input generation, the independent multilinear evaluation, import,
claim construction, file I/O and verification are separate. At 28
variables the Keccak hybrid process spent 22 ms on setup and 4,701 ms on
generating, evaluating and importing the synthetic table once. Median
verification took 8.9 ms. For a single cold proof the CPU was faster at
14, 20 and 24 variables.

## Reproduce the full prover

Use Linux x86-64, Python 3, C++17, GNU Make, a CUDA toolkit with support
for the selected GPU, and the Rust toolchain and dependencies pinned by
Akita. Run the following in this directory with `AKITA` pointing at the Rust
repository. Use an idle device. The largest input needs multiple GiB of
host and device memory. Start with `--nv 14 20` for a smaller run.

```sh
set -eu
here="$PWD"
pin=3bb2915cf2d9064ce027b0d491f6df9517d7f5a6
work=$(mktemp -d)
make scaled ARCH=sm_120
nvidia-smi
make test-scaled
for variant in cpu gpu
do
    mkdir "$work/$variant"
    git -C "$AKITA" archive "$pin" | tar -x -C "$work/$variant"
done
python3 install.py --cpu-only "$work/cpu"
python3 install.py "$work/gpu"
(cd "$work/cpu" && cargo build --locked --release -p akita-pcs --example scaled)
(cd "$work/gpu" && AKITA_CUDA_LIB_DIR="$here/build" \
    cargo build --locked --release -p akita-pcs --example scaled)
export LD_LIBRARY_PATH="$here/build${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export RAYON_NUM_THREADS=16
ulimit -s 262144
cd "$work/gpu"
python3 "$here/bench.py" --cpu "$work/cpu/target/release/examples/scaled" \
    --gpu "$work/gpu/target/release/examples/scaled" --output "$work/results" \
    --samples 5 --check
```

To test upstream BLAKE2b-512, use the same archives and rebuild both
examples with the alternate Cargo feature. The runner selects a second
set of known proof digests. This is the upstream transcript with the
quickstart session tag. Ix-specific domain separation is still pending.

```sh
(cd "$work/cpu" && cargo build --locked --release -p akita-pcs --example scaled \
    --no-default-features --features parallel,transcript-blake2b)
(cd "$work/gpu" && AKITA_CUDA_LIB_DIR="$here/build" \
    cargo build --locked --release -p akita-pcs --example scaled \
    --no-default-features --features parallel,transcript-blake2b)
cd "$work/gpu"
python3 "$here/bench.py" --cpu "$work/cpu/target/release/examples/scaled" \
    --gpu "$work/gpu/target/release/examples/scaled" --output "$work/blake2b" \
    --transcript blake2b --samples 5 --check
```

`install.py` refuses a checkout and checks the two schedule digests.
The CPU archive gets only [the example](scaled.rs). In the GPU archive,
the installers check the hashes of the upstream files they edit and
attach the adapters to the CPU backend. The verifier, transcript, schedule
selection and wire codec keep their original implementation. When using
different build and device hosts, link against a copy of
`build/libakita_cuda.so` and use that same library on the device host.
The runner needs the binaries, the library and the two catalogs under
`artifacts/schedules/` relative to its working directory.

[The runner](bench.py) requires a new output directory. For every sample
it compares `row.bin`, `group.bin`, `payload.bin`, `value.bin` and
`proof.bin` to the CPU run. It checks a pinned proof hash and the number
of calls to each CUDA stage. The 20-variable BLAKE2b fixture exercises
three attempts at the last fold, giving five calls overall. The Keccak
fixture uses three calls overall. Per-size subdirectories hold the raw logs,
artifacts and `timings.json`. The separate `--check` run compares the
private handle, all folded witnesses, range messages, final range
evaluations and fused lane results against the CPU code. It is excluded
from the timings. Private witness tables are never written to disk.

Direct invocation is `scaled NV OUTPUT_DIR [commit|open] [RUNS]`.
Run from the archive root. One run writes directly to an empty output
directory. Multiple runs create numbered subdirectories. The quickstart
uses evaluations `i+1`. Larger tests use fixed SplitMix64 outputs for
both halves of each field element. The opening point is `(2,3,…,nv+1)`
in binding order. The driver independently evaluates the table by folding
adjacent values in the field before importing it.

## GPU coverage and memory

* [gpu.cu](gpu.cu) computes A, B, F1 and F2 with two NTT primes and
  six 22-bit matrix limbs. The largest unreduced limb sum is bounded
  by `2^22 × 2^15 × (2^22 − 1) < 2^59`, within the signed CRT interval.
  Each tile covers at most `2^26` digits. Rust retains the inner rows,
  binary compression witnesses and quotient lifts for the opening.
* [fold.cu](fold.cu) applies sparse negacyclic challenges to dense and
  recursive witnesses. The immutable source owns the A digit planes
  on device until its first fold consumes them. A clone starts with
  an empty cache. For lower memory use, `bench.py --stream` re-uploads
  the input in tiles. At 28 variables it removes the 4 GiB retained
  allocation. The first fold took 452 ms streamed and 21 ms cached.
  Three warm streamed runs gave a median of 1,502 ms to commit and open.
* [sumcheck.cu](sumcheck.cu) unpacks signed digits on device and keeps
  the range image resident through every round of a direct base-4 or
  base-8 leaf. It also folds and reduces the fused relation and norm
  lane messages for witnesses with at least 4,096 entries. Rust supplies
  the equality factors, derives each challenge, reconstructs omitted
  coefficients and runs the other sum-check paths and terminal checks.
  At 28 variables the driver used seven GPU folds, three direct range
  sessions and 21 lane reductions.

For isolated comparisons use the driver directly. Set any of
`AKITA_GPU_COMMIT`, `AKITA_GPU_FOLD`, `AKITA_GPU_SUMCHECK` to `0` for the
CPU path of that stage. Use `AKITA_GPU_RETAIN=0` to stream, or
`AKITA_GPU_CHECK=1` to enable intermediate comparisons. A CUDA execution
error fails the proof attempt.

The tests exercise 5,000 host arithmetic cases, 12 device geometries
including a 16+1 vector tile, 79,680 independently accumulated fold
coefficients, eight complete range sessions and 20 lane examples.
The Python oracle deliberately triggers two invalid-input diagnostics.
On Blackwell, the full 14-variable Keccak run passed CUDA memcheck with
no leaks. The BLAKE2b-512 run at that size passed racecheck with no hazards.
For additional diagnostics run from this directory on an idle device.

```sh
compute-sanitizer --tool memcheck --error-exitcode 3 build/commitment_test
compute-sanitizer --tool memcheck --error-exitcode 3 build/fold_test
compute-sanitizer --tool racecheck --error-exitcode 3 build/fold_test
compute-sanitizer --tool memcheck --error-exitcode 3 python3 test_sumcheck.py build/libakita_cuda.so
compute-sanitizer --tool racecheck --error-exitcode 3 python3 test_sumcheck.py build/libakita_cuda.so
```

## Opt-in quadratic field and signed shell kernels

[q2.cu](q2.cu) builds a separate library for the candidate arithmetic.
The existing Rust prover and `libakita_cuda.so` keep their base-field
transcript. The three synchronous calls operate on host buffers. Counts
are in elements. An extension element stores two canonical 16-byte
little-endian residues, real first, with `u² = 7`.

* `akita_q2_fold(x,n,r,out,m)` interpolates adjacent extension elements
  at one extension challenge. A missing last neighbor is zero and
  `m = ceil(n/2)`.
* `akita_q2_next(x,n,degree,out,m)` evaluates the compressed messages in
  [OuterRound](../Cryptix/CertiAkita/OuterRound.lean) at supplied challenges.
  Each record holds `claim,r,c0,c2,…,cd` for degree 2, 3 or 5.
  The kernel restores the linear term. It requires `n = m*(degree+2)`.
* `akita_q2_shell(x,n,d,out,m)` consumes `n` little-endian 64-byte digests.
  It uses the four [shell profiles](../Cryptix/CertiAkita/ShellProfile.lean)
  and writes `m = n*d` signed bytes, with −1 representing `p−1`.

Use output only on status zero. Status 1 denotes bad geometry, 2 an
invalid field element or rank, and 3 a runtime failure. These calls do
not hash the transcript, check work nonces or construct an opening.
The [Python oracle](test_q2.py) checks interpolation, explicit polynomial
evaluation, colex ranks and high-bit boundaries using integer arithmetic.

```sh
make test-q2-host
# On an idle CUDA device
make test-q2 ARCH=sm_120
```

## Original 14-variable commitment microbenchmark

The separate [quickstart](quickstart.cu) computes the 256-byte commitment payload for
the single-polynomial `fp128_dense` quickstart at 14 variables. It follows
[the Lean implementation](../Cryptix/CertiAkita/Fp128.lean) and Rust Akita
`3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`. The schedule row is
`611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1`.

The GPU keeps the intermediate vectors on device between A, B, F1 and F2.
Only the source table and the resulting commitment cross the bus during a
timed run. This code handles public benchmark inputs. It has no production
prover integration, side-channel guarantee, opening generator or Lean proof
of GPU correctness.

### Reproduce the quickstart

Run from this directory with Python 3, GNU Make, C++17, OpenMP and CUDA.
The CPU target builds independently of CUDA. Both executables take the
corpus path, batch size (1–256) and measured repetitions (1–1000).
The GPU command targets Blackwell by default. Set `NVCC` to the compiler
path if needed. Use an available device and check for other users first.

```sh
make test-cpu
OMP_NUM_THREADS=8 build/akita_cpu_bench build/fixture.bin 1 51
OMP_NUM_THREADS=8 build/akita_cpu_bench build/fixture.bin 8 51

make gpu ARCH=sm_120
nvidia-smi
build/akita_gpu_bench build/fixture.bin 1 51
build/akita_gpu_bench build/fixture.bin 8 51
compute-sanitizer --tool memcheck --error-exitcode 3 build/akita_gpu_bench build/fixture.bin 3 1
compute-sanitizer --tool racecheck --error-exitcode 3 build/akita_gpu_bench build/fixture.bin 1 1
```

If building on separate machines, use `make corpus` on the CPU host and
copy `build/fixture.bin` to the GPU host. The corpus contains a version tag,
65,536 public setup elements and three full traces, all in little-endian
form. Its SHA-256 is
`885d59abb56b985bb721b0e5c83bc49b6a8df8d2e4cc88bbf92f5c97611ad1ee`.

To check against the upstream Rust backend, set `AKITA` to the local Rust
checkout and use a disposable archive. This example uses the workspace's
existing quickstart setup and its unmodified `CpuBackend::commit` method.
Use Rust 1.99.1 and the dependencies pinned by its lockfile.

```sh
make corpus
corpus="$PWD/build/fixture.bin"
work=$(mktemp -d)
git -C "$AKITA" archive 3bb2915cf2d9064ce027b0d491f6df9517d7f5a6 | tar -x -C "$work"
cp rust_commit.rs "$work/crates/akita-pcs/examples/rust_commit.rs"
(cd "$work" && RAYON_NUM_THREADS=8 cargo run --locked --release -p akita-pcs \
  --example rust_commit -- "$corpus" 51)
```

### Quickstart correctness checks

`prepare.py` expands the public SHAKE256 stream and checks the seed,
schedule, setup samples and quickstart payload against the
[saved Rust outputs](../CryptixTest/CertiAkita/vectors/fp128_dense_14).
It computes each exact negacyclic product by packing signed coefficients
into Python integers with 160-bit spacing. The C++ and CUDA executables
independently use two modular NTTs. Before timing they compare all 13,968
output coefficients across three cases with that oracle. The cases are
the quickstart table `i+1`, signed-lift and radix boundaries, and a
deterministic dense table. Each timed result is checked again. The Rust
harness independently checks each final payload.

Each matrix scalar is split into four 32-bit words. Inputs to each row
are balanced base-1024 or base-8 digits, or the negated bits of the
canonical negated residue. For each word the unreduced signed result
has magnitude below `2^56` since the sum has at most
`columns × dimension` terms of magnitude below `2^(32 + bits - 1)`.
The product of the two NTT primes exceeds twice this bound. CRT therefore
recovers the integer word sums uniquely. Signed carry propagation and
two folds using `2^128 ≡ 0x6a23801f (mod q)` recover the fp128 residue.

| Pass | Products per table | Ring dimension | Columns | Digit bits |
| --- | ---: | ---: | ---: | ---: |
| A | 8 | 512 | 52 | 10 |
| B | 8 | 64 | 344 | 3 |
| F1 | 1 | 32 | 2,048 | 1 |
| F2 | 1 | 16 | 256 | 1 |

### Quickstart timings

One CPU host used an Intel Xeon 6975P-C and GCC 15.2. The GPU host used
an RTX PRO 6000 Blackwell Server Edition, CUDA 13.5, driver 620.70.10.
Each row is the elapsed time per **batch** after warmup, with 51 samples.
The batch of eight cycles through the three cases. The Rust row times
the quickstart alone with eight Rayon threads, excluding source import.
The C++ baseline uses one worker per table, capped at eight.

| Work | Batch | Median ms | p95 ms |
| --- | ---: | ---: | ---: |
| Rust backend commitment | 1 | 7.201467 | 8.292757 |
| C++ NTT/CRT | 1 | 14.603966 | 14.753941 |
| C++ NTT/CRT | 8 | 14.834392 | 14.937064 |
| CUDA event interval | 1 | 0.122848 | 0.125312 |
| CUDA including copies | 1 | 0.156090 | 0.160854 |
| CUDA event interval | 8 | 0.162688 | 0.164256 |
| CUDA including copies | 8 | 0.305371 | 0.318680 |

Single-table CUDA event medians were 33.344 µs for A, 27.648 µs for B,
47.104 µs for F1 and 14.336 µs for F2. Wall times include 262,144 input
bytes and 256 output bytes per table. Setup expansion is offline.
Host matrix transforms, GPU uploads of setup, and allocation took a
separate 14.652 ms on the single-table GPU run after CUDA initialization.
The Rust backend also produces reusable private prover state. The GPU
benchmark returns only public payloads. These measurements cannot be
extrapolated to complete proof generation or a larger schedule.
