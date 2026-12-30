# Akita fp128 commitment benchmark

This standalone prototype computes the 256-byte commitment payload for
the single-polynomial `fp128_dense` quickstart at 14 variables. It follows
[the Lean implementation](../Cryptix/CertiAkita/Fp128.lean) and Rust Akita
`3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`. The schedule row is
`611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1`.

The GPU keeps the intermediate vectors on device between A, B, F1 and F2.
Only the source table and the resulting commitment cross the bus during a
timed run. This code handles public benchmark inputs. It has no production
prover integration, side-channel guarantee, opening generator or Lean proof
of GPU correctness.

## Reproduce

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

## Correctness checks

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

## Observed timings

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
