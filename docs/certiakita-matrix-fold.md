# First Akita fold on the public Ix CPU path

The [pinned matrix request](../scripts/akita-ixcc/CheckMatrixCertificate.lean)
now starts at the expected Ix output digest and aggregation key, checks
the wide AIR against a fresh p275 commitment, and issues the first
Akita challenge. On Init A it consumes **77,620 public section bytes**
after Hop 2.5, with no WHIR proof hops. The full-source CPU diagnostic
recomputed the commitment, opening and first response. The public
checker still needs the recursive proof that authenticates this response.

**There is no production PCS opening or end-to-end security claim here.**
The request leaves 22,379 bytes under a strict 100,000-byte cap. It
does not establish that the remaining messages fit. No release tag or
dispatcher accepts this packet. The previous [quadratic request](certiakita-quadratic-link.md)
used the existing fp128 AIR root as a fixture. This run regenerates the
AIR from a new matrix commitment before sampling any AIR challenges.

## What is certified

For Q quantum queries put N = Q + 36. Fix the Ix public statement and
the AIR verifier. For N ≤ 2⁶⁴ the [Lean theorem](../Proofs/CryptixProofs/CertiAkita/QuadFoldSecurity.lean)
gives the following inequality in a single oracle experiment.

```text
Pr[accepted request and (incorrect column or oversized scaled cell)]
  ≤ Pr[accepted request with unresolved authentication or matrix conflict]
    + (5/128) × (N / 2^128)²
```

The added term is at most 5 × 2⁻¹³⁵. The [column condition](../Proofs/CryptixProofs/CertiAkita/QuadRunCases.lean)
checks all twenty Goldilocks extension targets and bounds the centered
residue of four times every cell by 2⁸⁵. The prover chooses all four
sections by measurement. A probability bound for the remaining event
requires an actual extractor, its resource costs and computational
assumptions. It can be one for an unauthenticated request.

The [interpretations and response reader](../Proofs/CryptixProofs/CertiAkita/QuadFoldEvidence.lean)
are explicit parameters. Their allowed dependencies matter.

* One table per root may depend on the root class of oracle addresses.
  The [first conditioning argument](../Proofs/CryptixProofs/CertiAkita/QuadRootSplit.lean)
  keeps the link challenges fresh for this table.
* For each fold seed the source, opening point and proposed partial
  array may depend on the oracle outside the challenge lanes. An
  interpretation has to agree with the actual packet and point.
* The response reader may depend on the entire oracle and measured
  output. Its result must satisfy the two folded equations and the
  signed height check. Ready also checks deterministic setup, both
  source commitments, the D/H path and the scalar equation. These
  obligations appear on the right side of the inequality.
* If the two padded grids differ under the same source commitment,
  the [binding reduction](../Proofs/CryptixProofs/CertiAkita/QuadCompress.lean)
  identifies different inputs with equal images in A, B or one of
  the F rows. If a bounded response differs from the recomputed
  response, the A equation gives an explicit pair of bounded inputs
  with the same image. The [case split](../Proofs/CryptixProofs/CertiAkita/QuadFoldCases.lean)
  charges these conflicts to the unresolved event.

The proof therefore does not assume that the claimed scalar equals
the opening. When authentication holds and the matrix inputs agree,
an incorrect partial array selects a block with a nonzero discrepancy.
The [carrier cancellation proof](../Proofs/CryptixProofs/CertiAkita/QuadShellCancel.lean)
permits at most one signed vector there for fixed other lanes. The
[masked query proof](../Proofs/CryptixProofs/CertiAkita/QuadLaneMask.lean)
conditions first on the non-lane oracle and then on all other lanes.
It allows the selecting packet and its computed seed to be adaptive.
The resulting [lane term](../Proofs/CryptixProofs/CertiAkita/QuadFoldPrice.lean)
is 8(Q+2)²/2²⁶⁷ + 2/2⁵¹². The previous link term is at most
(N / 2¹²⁸)² / 32. Both are charged to the same prover. This argument
covers the first fold at the specified oracle dependencies. It does
not resolve how to extract that interpretation from later folds.

## Profile and message order

The arithmetic follows the direct coefficient layout of Akita,
ePrint 2026/1983, sections 4.5 and 5.3–5.5. The experimental
descriptor is `IX.Akita.QMat002`. The base is p = 2¹²⁸ − 275 and
the extension uses u² = 2. The upstream `3bb2915` catalog contains
no approved SIS profile for this modulus. The tool uses the upstream
field and exact public-matrix operations, with its own experimental
profile. There is no claim of compatibility with `fp128_dense.aks`.

1. [Setup](../Proofs/CryptixProofs/CertiAkita/QuadSetup.lean) uses the
   upstream public sample seed and the SHAKE256 paged stream over p.
   Each 4,096-element page allows 64 extra candidates. Successful
   derivation fixes every shorter prefix, including partial pages.
   Each row below starts at the beginning of that same stream.
2. [Commit](../Cryptix/CertiAkita/QuadMatrixCommit.lean) reads centered
   cells in column-major order and pads the final grid with zeros.
   The 30- and 32-variable profiles have 1,024 and 2,048 positions
   per block respectively, and the same number of blocks as positions.
   Input and opening digits use eight balanced radix-65,536 planes.
   A has one row in dimension 1,024. B reinterprets each inner image as
   four consecutive 256-coefficient polynomials with one outer row.
3. Akita requires two compression levels at the root. The two F maps
   use 128 negative-binary planes with bit index outermost, reducing
   256 coefficients to 32 and then 16. The D image uses corresponding
   H maps. Both public images have 256 bytes. The [root](../Cryptix/CertiAkita/QuadRoot.lean)
   binds the context, 288-byte descriptor and F payload under
   `IX.Akita.QRoot01`. Only canonical field encodings are admitted.
4. The transparent AIR contains this exact root. Its twenty targets
   feed the [quadratic link](certiakita-quadratic-link.md), which
   determines the extension point, session and scalar obligation.
5. [Partial openings](../Proofs/CryptixProofs/CertiAkita/QuadPartialDirect.lean)
   contract the lowest two coefficient bits and the position axis.
   The remaining eight coefficient bits index 256 carrier slots.
   D binds the ordered real and imaginary rows of each block, in
   that order, with one unsliced 256-coefficient row.
6. The [first-fold seed](../Cryptix/CertiAkita/QuadFold.lean) hashes
   the root, complete derived request, H payload and fixed LE32 nonce
   zero under `IX.Akita.QFold01`. This experiment allows one nonce.
   Each `IX.Akita.QLane01` input frames this seed and the LE64 block
   number. The low 267 bits select the 64 signed units in 256 positions.
7. The [full-source diagnostic](../akita-gpu/route/src/bin/akita-quadratic/response.rs)
   computes z by folding the digit blocks with stride four. It checks
   A z against folded inner images and the contraction of G z against
   folded partial evaluations. Lean proves [both equations](../Proofs/CryptixProofs/CertiAkita/QuadPartialResponse.lean)
   for honest z and an absolute coefficient bound of 2³², with
   [three signed planes](../Proofs/CryptixProofs/CertiAkita/QuadPartialBoundDigits.lean)
   sufficient to recompose every coefficient.

The [hash-width audit](certiakita-hash-widths.md) still applies to
the two 32-byte Ix claim prefixes. The ten link, root and fold domain
outputs are BLAKE2b-512. The [support theorem](../Proofs/CryptixProofs/CertiAkita/QuadFoldSupport.lean)
bounds the inputs controlling the accepted packet and every active
challenge by 264,344 distinct addresses and 272,728 compression blocks.
The corresponding 30-variable bounds are 132,244 and 140,626. The
selected-path count N excludes the full classical replay and the
extractor's runtime. Neither the AIR nor the underlying v7 transcript
is randomized in this experiment.

## Measurements

Single CPU runs on a shared server. The 32-variable AIR used 17
Rayon threads. The other 32-variable stages used 12. The synthetic
run used nine for generation and twelve for the response check.

| Component | Synthetic | Pinned Init A |
|---|---:|---:|
| Live cells | 335,544,320 | 2,684,354,560 |
| Public context | 280 B | 280 B |
| F payload | 256 B | 256 B |
| AIR | 47,388 B | 56,708 B |
| Link | 19,952 B | 20,088 B |
| Value and H payload | 288 B | 288 B |
| Total request | 68,164 B | 77,620 B |
| Commitment computation after loading | 1.31 s | 6.80 s |
| AIR proving and replay after loading | 249.14 s | 945.22 s |
| Link generation, including source and commitment replay | 34.16 s | 68.86 s |
| First response equations within a separate source run | 2.11 s | 11.75 s |
| Full separate source and response run | 7.45 s | 53.54 s |
| Measured digest calls over ten domains | 132,169 | 264,269 |
| Measured compression blocks | 132,730 | 264,904 |

The external transparent CPU prover regenerates the GKR leaf columns
after releasing parent tables and delays bank materialization through
two folds on large inputs. The 32-variable AIR peaked at 70,842,156
KiB (67.6 GiB). The public Rust request checker took 0.12 seconds
including key validation and the challenge comparison. The interpreted
Lean request took 49.68 seconds before expanding the lane bank. The
[Python reference](../scripts/akita-ixcc/quad-call-trace.py), the
full-source Rust run, the public Rust checker and Lean matched on the
64-byte seed and a checksum of all 524,288 signed coefficient bytes.
A different canonical H image changes the seed. This is expected
before checking the remaining response proof.

## Reproduction

On the shared Xeon, create a fresh session directory on NVMe before
staging the three sibling repositories. Keep their Lake trees, Cargo
outputs and proof files on that filesystem. The session may need
substantial RAM for the prover itself.

```bash
session=$(mktemp -d /var/tmp/certiakita.XXXXXXXX) || exit 1
export TMPDIR="$session" CARGO_TARGET_DIR="$session/target"
RESULT="$session/result"
OUT="$session/export"
CHECKERS="$session/checkers"
```

Archive the review files and verify their checksums before removing
disposable build directories. Check for shared links before cleanup.

Use Lean 4.37.1, Rust 1.99.1, sibling Akita `3bb2915` and
Ix `982eb170dd1babd1791e8fe89fa38f5873925be6` on the local
`jcb/ix-0.7-certiakita` branch. From the paired Cryptix root on a
CPU host, use absolute paths for the inputs.

```bash
export RUSTUP_TOOLCHAIN=1.99.1 RAYON_NUM_THREADS=12
ulimit -s 262144
manifest=akita-gpu/route/Cargo.toml
cargo test --release --locked --manifest-path "$manifest" --features trace-pcs --lib --bin akita-quadratic
cargo build --release --locked --manifest-path "$manifest" --bin akita-quadratic
tool="${CARGO_TARGET_DIR:-$PWD/akita-gpu/route/target}/release/akita-quadratic"
lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita
scratch=$(mktemp -d)
python3 -B scripts/akita-ixcc/quad-matrix-fixtures.py "$tool" "$scratch/fixtures"
lake env lean --run scripts/akita-ixcc/CheckQuadMatrix.lean "$scratch/fixtures"
```

For generation, `RESULT` must be a new directory. The prover and
source check require the external Hop 2.5 envelope.

```bash
args=(--hop25 "$ROOT_VK" "$CLAIMS" "$NARROW_VK" "$NARROW_PROOF" "$NARROW_CLAIMS")
"$tool" matrix-begin "$RESULT" "${args[@]}"
"$tool" matrix-air "$RESULT" "${args[@]}"
"$tool" matrix-finish "$RESULT" "${args[@]}"
"$tool" matrix-response "$RESULT" "${args[@]}"
```

For public replay, `CASE` contains only `context.bin`, `commitment.bin`,
`air.bin` and `tail.bin`. Supply the original key and claim independently.

```bash
"$tool" matrix-public "$CASE" a "$ROOT_VK" "$CLAIMS"
python3 -B scripts/akita-ixcc/check-matrix-public.py "$tool" a "$ROOT_VK" "$CLAIMS" "$CASE"
trace=$(python3 -B scripts/akita-ixcc/quad-call-trace.py --matrix "$CASE" | od -An -tx1 -v | tr -d ' \n')
runner="$PWD/scripts/akita-ixcc/CheckMatrixRoute.lean"
(cd "$IX_ROOT" && lake env lean --run "$runner" A "$ROOT_VK" "$CLAIMS" "$CASE" "$trace")
bash scripts/akita-ixcc/check-book.sh --matrix "$IX_ROOT"
```

To export the seven-argument request receipt, use the same command
with `--export-matrix NEW_DIRECTORY`. Exit 5 indicates candidate
addresses awaiting independent review. Check the anonymous environment
with `CheckAdmission --linked` as in the [quadratic review instructions](certiakita-quadratic-link.md).
The theorem environment alone gives no executable or ABI guarantee.

## Single-input build

The [single-input theorem](../scripts/akita-ixcc/CheckMatrixStdin.lean)
applies to `Ix.Cert.Akita.Wide.MatrixStdin.verify`. Its first premise
is the actual Boolean result on stdin. The frame contains the eight
bytes `IxQMat02`, a one-byte machine selector (0 for A, 1 for C), the
32-byte expected output digest, two four-byte little-endian lengths
for the key and AIR, the full key, then the four sections. For Init A
the key is 963,682 bytes and the frame is 1,041,351 bytes. The cap
covers the four sections. The expected output and key are external
public inputs. The caller must compare the expected digest to the
application's intended claim.

Use local Ix commit `57325c3bbdd7b8a03c750e2cbbc94b7fcd1af5b6`
on `jcb/ix-0.7-certiakita` for the single-input export below.
The earlier closure comparisons and compiler diagnostics refer to
their own revisions. All keep the same manifest bytes. The
entry-index parser has a proof of equality to
`String.toNat?`. Splitting the long literal across constants and
moving two fixed lists out of the parser reduces the largest
first-pass ANF definition from 16,882 nodes to 13,522, below the
16,384-node limit. These changes affect content addresses. Never mix
the single-input pins with the seven-argument receipt's addresses.

The export script elaborates Ix's `String.length` equation in the
same environment for both closures. Both include the [byte equality
theorem](../scripts/akita-ixcc/MatrixDecEq.lean) and [three operation
equations](../scripts/akita-ixcc/MatrixPrimitives.lean). The independent Route D reader
offers an opt-in `--large-theorem` mode with a 256 MiB theorem file
limit and 131,072 records and blobs. The default remains 128 MiB and
65,536 records and blobs. The binary cap is separately set to 160 MiB.
Use an absolute path for the new output directory.
For these Ix commands the vendored Blake3 Lake target expects its
Cargo archive under its own checkout. The Xeon checkout itself must
be on NVMe. Scope this override to Ix builds.

```bash
export CARGO_TARGET_DIR="$IX_ROOT/vendor/Blake3/rust/target"
python3 -B scripts/akita-ixcc/matrix-stdin.py a "$ROOT_VK" "$CLAIMS" "$CASE" "$scratch/positive.bin"
testfile="$PWD/scripts/akita-ixcc/CheckMatrixStdinTest.lean"
(cd "$IX_ROOT" && lake env lean --run "$testfile" "$scratch/positive.bin")
rc=0
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --export || rc=$?
test "$rc" = 5 || exit 1
python3 -B scripts/akita-ixcc/build-native-checkers.py "$IX_ROOT" "$CHECKERS"
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
rc=0
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --closures-only "$CHECKERS" "${pins[@]}" || rc=$?
test "$rc" = 5 || exit 1
```

`--compile` attempts the counted-cells build and returns 5 on a
successful local build. Only `--route-d` with four reviewed pins
can certify the shipped executable. The candidate addresses
generated by the producer are useful for self-consistency checks.

### Verification results

The seven-argument request theorem passed IxCK admission. Its
anonymous environment is 118,476,411 bytes and its export lists
63,433 declarations with no ungrounded dependencies. Strict
kernel replay checked 457 modules. Four negative admission tests
rejected a changed file digest, missing target, theorem supplied
as a program, and wrong verifier arity.

At Ix `b0a8e7e2f3` the single-input target passed the
1,041,351-byte Init A fixture and all ten rejection controls. Two
exports reproduced the 152,309,088-byte binary and 188,760,043-byte
anonymous theorem environments byte for byte. The larger-theorem
reader admitted the proof and checked the binary as a sub-reading,
returning the expected partial status 5. A changed digest failed.
Independent reviewers must still authenticate the four addresses.

The same revision passed relevance and
the per-definition size limit. The first ANF pass has 1,895 globals,
340,447 nodes and an estimated back-end work count of 800,076,364.
That exceeds the ordinary pass budget of 268,435,456. The counted-cell
path has its own 2,147,483,648 budget. An isolated [producer diagnostic](../scripts/akita-ixcc/CheckMatrixWork.lean)
measured 1,538,259,402 work units before closure conversion and
2,156,876,544 afterward. Three generated dispatchers account for
665,694,956 of those units. The final program exceeds the counted-cell
budget by 9,392,896 units. No compiler budget or proof check was
disabled.

At Ix `bcf114b77b` splitting the manifest at 128 bytes instead of
384 bytes reduced the first-pass charge to 778,680,052. Dictionary
specialization and closure conversion fit the existing counted-cell
budget. The work count immediately after closure conversion is
1,956,279,384. The post-conversion program has 1,109 globals and a
work count of 1,717,466,527. The three dispatchers contribute
343,241,986. The manifest bytes, pin policy, scalar derivation and
2,048 challenge vectors are unchanged.

At this revision the Route D consumer accepted the 152,327,377-byte
binary input and the 188,772,490-byte theorem environment in
`--closures-only` mode (exit 5). Replacing each of the four candidate
pins in turn caused rejection (exit 3). The native compiler then
stopped at the verified array layout check in
`IxCC/IxCC/Cfg/Rc/Raw.lean:369`.

```text
rt: rc.lower: verified array layout check declined: the natRep binding x2 := natToLimbs of f8 is not a packed 64-bit limb array
```

That build ended before producing an ELF or a certificate.

### Replaying the array layout check

The diagnostic names `IxCC.NatEntry.add` because the fallback layout
boxes its limb array. The preceding shape inference had **14** failing
arithmetic functions. Traversing the call graph from the verifier and
from the 14 Nat library roots found one shared recursive worker,
`Array.appendCore.loop`. It copied array slices in both paths. Their
element layouts differ after type erasure.

Ix `06c28ed7b4` lets the existing P4 specialization step preserve
every parameter when copying a worker. The producer tries this when
ordinary specialization fails to separate the two groups. An
all-false mask now explicitly asks for a copy. Rechecking a certificate
that uses this operation requires the updated compiler. The standard
arity, work, shape and array layout checks remain enabled.

On the same `bin.ixe`, the first-order program grew from 1,109 to
1,110 globals. Work after closure conversion was 1,956,328,497 units,
followed by 1,717,514,927 after optimization. The lowered program
contained 1,226 functions. The two groups shared zero functions,
and **all array layouts passed**.

To measure a binary export, run

```bash
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --measure
```

Exit zero from the diagnostic indicates that the survey ran. Check
the reported shared function count, shape and layout results.
Only the independent Route D consumer checks a shipped executable.

The isolated Ix checks covered full-arity and fixed-but-dynamic
arguments, certificate encoding and replay, call graph separation,
and malformed masks. The closure optimization suite passed 116
assertions. Separate runs of 1,000 generated programs and 300
closure-conversion cases passed. Strict kernel replay checked the
specialization proof modules and `IxCCCorrect.Ep1Bridge.CellsShipped`.
The rebuilt Route D consumer returned 5 on the original closure pair
and 3 on each of the four individual pin changes. The four original
addresses came from the producer and still require independent review.

The wider Ix checks still have separate failures on this branch.
The unchanged IxON reader rejects all ten K1 fixtures before the
ANF tests can use them. The trust ledger disagrees with 73 tracked
files both before and after the change. Only the three files edited
for specialization received new pins. The proof bridge builds with
eight deprecation warnings across `WordTernary` and `RootCheckExt`,
so the full warnings-as-errors build fails. The changed Lean files
passed their individual warnings-as-errors checks. On Cryptix the
CertiAkita and CertiWHIR library and test targets passed with warnings
treated as errors. The normal proof build succeeded with 33 existing
warnings from five CertiFRI dependencies in the export log.

### Checking the stdin verifier and the key manifest

The full array layout check precedes other native compiler checks.
The first native retry on the earlier `bcf114b77b` input was stopped
after 45 minutes while investigating slow source checking. Four
`none` bindings in `parseV7AggrPinFor` each admitted 90 possible
types in the initial certificate, giving 65,610,000 combinations.
At Ix `d2c5271c37` they share one constant of type `Option String`.
The kernel replayed an equality by reflexivity against the original
parser for all text and program strings. All 6,430 entries completed
the first source check in twelve groups. That revision's native
compiler later refused a 64-bit packed store in `f1010` at `x18`.
The source shape check separately lost the verifier root.

The first function lost entirely during source checking was
`Array.casesOn`. The rejection propagated through string and byte
equality to the frame parser. The [full-width equation addresses](certiakita-hash-widths.md#compiler-equation-addresses)
keep both comparisons on the verified byte path. A separate rejection
at `Digest64.hexDigit` affected the endorsement check. The code now
compares the manifest with the five strings already present in
`PinnedAggrV7Program`. The theorem `Binding.authHex` proves each
string equals the computed hexadecimal encoding of all 64 bytes.
The statement of `endorsed_iff` is unchanged.

At Ix `a88a4f63aa` two exports agreed on all 152,326,111 bytes of
`bin.ixe`. The export has 22,584 constants and zero ungrounded
dependencies. The input passed the positive Lean replay and rejected
all ten altered frames. The lowered program has 1,262 functions with
disjoint verifier and arithmetic call graphs. In the source check,
5,571 of 6,406 initial instances survived, including the verifier.
IxCC accepted the array-aware source certificate for the single
`ByteArray` input, Boolean result and 14 arithmetic entries. The
scalar-only fallback cannot type this target. This stage does not
certify machine code.

The anonymous theorem environment is 188,769,959 bytes. The consumer
accepted the theorem and the program sub-reading with the newly
generated addresses (exit 5). Each of four separate address mutations
was rejected (exit 3). The old and new addresses cannot be mixed.

### Executable certificate reader

On `a88a4f63aa` the native command reached `decodeCellsShape`
after 1,834 seconds. The executable reader rejected the 5,571
instances because it still allowed only 4,000. IxCC's direct object
compiler already allowed 32,768. At `52c1e95341` both use the same
`Compile.maxShapeInsts` definition. This changes the resource limit
for every counted-cells executable using that decoder. The source,
entry, grounding and byte checks are unchanged.

Eight decoder assertions passed, including the exact limit and the
first excessive table. The reader returned `shape.large` for 32,769
entries and `shape.decode` for malformed bytes. The wider executable
suite stopped after 162 assertions on the existing IxON fixture
failure. The kernel replayed `IxCC.Exe.Cert.CellsGrounded` and
`IxCCCorrect.Ep1Bridge.CellsShipped` on the revised compiler.

### Grounding budgets

At Ix `52c1e95341` the previous binary input passed shape decoding
but exceeded the stdin grounding budget. IxCC counts terms as trees,
including repeated continuations in conditionals. Five lines added
to `Ix/Cert/V7/KeyValidate.lean` at `8aa425be93` move the continuation
after the minimum-length check into a separate definition. The
kernel replayed the equality of the old and new validators by
reflexivity for every byte array and both values of `allowZk`.
All results, including error strings, are preserved.

| Stored term nodes | Earlier input | Refactored input |
| --- | ---: | ---: |
| Key validator including the new helper | 16,036,818 | 154,978 |
| Manifest parser | 9,194,430 | 9,194,430 |
| Full stdin closure | 26,506,434 | 10,624,594 |
| Separate Nat library closure | 4,154,972 | 4,154,972 |

Each closure has its own unchanged 16,777,216-node limit. The
[diagnostic](../scripts/akita-ixcc/CheckMatrixNodes.lean) reads the
actual binary input and calls IxCC's `budgetB`. It checks each total
against `kWithin` at the reported count and one below it. To repeat
the measurement before a native build, run

```bash
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --nodes
```

Exit 0 means both counts fit. Exit 3 means a limit was exceeded.
The result does not cover the other grounding checks.

### From array layouts to grounding

At `8aa425be93` a later parameter promotion changed the layout of
an array in `Cryptix.CertiFRI.P3.Wire.manyAux`. The four-pass
compiler tried to push a counted natural into a packed 64-bit array.
The fifth pass inserted the missing `UInt64.ofNat`, and the sixth
found no further change. Ix `511476f3de` uses six as the common limit
for the three boxing paths and stops at the first fixed point.
The kernel replayed the simulation proofs at that bound. The packed
store check remains in force.

That input passed lowering, but five checks in `groundCheckArrL`
still failed. The Nat library grounded separately. The following
changes left all five predicates intact.

| Predicate | Cause in the first failing input | Change |
| --- | --- | --- |
| `notOpaque` | Two paths reached the panic formatter and `String.Internal.append`. | Compare only the Boolean prefix method and use proved in-bounds reads after the four-byte header check. |
| `caseRecP` | UTF-8 decoding used the equality recursor in the dependent option getter. | Use `Option.get_eq_getD` with the existing success premise. |
| `proj` | The signed public sum reached `Int.NonNeg` via order instances. | Split on the signed integer constructors and use the proved zero-multiplicity test. |
| `letWitL` | The two quadratic computations lacked a closed domain witness. | Export zero of type `QuadField.E` in both environments. |
| `letTyped` | The manifest loop generated a continuation over the program-line match. | Write the two branches explicitly and prove equality to the prior parser. |

With Ix `57325c3bbd` each predicate reported **zero failures across
2,135 declarations**. The kernel replayed equality of the three
manifest readers for every input. The stdin node count dropped to
5,447,920. Two exports reproduced the same 152,488,668-byte program
before the final transparent AIR change. That program passed the
five source predicates but failed the separate strict evaluation check.

### Transparent AIR transcript

The strict evaluation check identified one unused computation in
`verifyAirSectionTransparentWithSpec`. After the last challenge it
observed the final 20 targets into a new challenger state and discarded
it. The verifier returns the root, evaluation point and targets.
No later challenge reads this state. The transparent verifier now
omits that computation. The target reads, end-of-input test, batch
weights and final shift equation are unchanged. The ZK verifier is
unchanged too.

The kernel replayed equality by reflexivity with the original
transparent AIR function at Cryptix `97dd1a15`. This covers the
result for every oracle, AIR evaluator, parameter set, public input
and byte string. It makes no claim that the two functions perform
the same number of operations. The revised export reported zero
strict local-binding failures, zero array-bound failures and zero
empty-recursion or empty-case failures. The same Init A frame passed
in Lean and all ten altered frames were rejected.

Two exports agreed on the 152,488,471-byte program, with 22,626
constants. Its anonymous theorem environment has 73,715 constants
and 188,857,224 bytes. The program still uses 5,447,920 stdin nodes
and 4,154,972 Nat library nodes. The affected CertiWHIR `AirSection`
and `WhirBody` proofs and the CertiAkita prefix and frame audits
rebuilt on the CPU server. The lowered program has 1,203 functions.

To run the [source checks](../scripts/akita-ixcc/CheckMatrixSource.lean)
on a named binary before paying for native compilation, use

```bash
rc=0
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --source-checks || rc=$?
test "$rc" = 5 || exit 1
```

This diagnostic uses the counted-cells stdin front end, the array-aware
shape certificate and both grounding decisions. Passing returns 5.
The diagnostic checks neither theorem admission nor executable bytes.

### Running the first-fold request as an ELF

For the revised input, the source checks passed for both the stdin
verifier and the Nat library. IxCK admitted the theorem and the
binary sub-reading. The closure-only consumer returned 5 and rejected
each individual pin substitution with exit 3.

The first grounded ELF used the default 64 MiB region. It passed
certificate replay, `verify-exe` and the Route D consistency check,
then ran out of heap on the positive frame (exit 65). Route D
establishes an implication when the process exits successfully and
prints `#1`. A capacity failure is outside that premise.

The matrix build now requests a 2 GiB virtual region and a 128 MiB
stack. These settings change the ELF bytes. They leave the program
and theorem environments, four addresses, request cap and verification
budgets unchanged. The larger ELF was built by replaying the original
optimized object certificate.

| Larger-layout test on the shared Xeon | Result |
| --- | --- |
| Positive frame, two runs | `#1` in 29.310 s and 35.169 s |
| Ten altered frames per run | All printed `#0` and exited successfully |
| Peak memory including negative controls | 181,780 and 182,292 KiB |
| Standalone executable with embedded certificate | 298,779,576 bytes |
| Separate object replay certificate | 140,417,837 bytes |
| Grounded `verify-exe` | Exit 0 in 727.80 s |
| Independent Route D consumer with candidate pins | Exit 0 in 776.82 s |

The runtime measurements cover one first-fold request with the key
supplied on stdin. They exclude proof generation, recursive response
authentication and checking the ELF itself. The two certification
times measure the checks on the executable. The Route D check used
addresses from the producer. Authentication by an independent reviewer
remains outstanding. The full consumer rejected a damaged ELF header
and a separate change to the theorem-file digest with exit 3.

To build, check against independently reviewed pins, and exercise the
fixture on a trusted x86-64 Linux host, run

```bash
rc=0
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --compile || rc=$?
test "$rc" = 5 || exit 1
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
bash scripts/akita-ixcc/matrix-ixcc.sh "$IX_ROOT" "$OUT" --route-d "$CHECKERS" "${pins[@]}" || exit 1
python3 -B scripts/akita-ixcc/check-matrix-elf.py "$OUT/request.elf" "$scratch/positive.bin"
```

The [native regression](../scripts/akita-ixcc/check-matrix-elf.py)
mirrors the [Lean frame controls](../scripts/akita-ixcc/CheckMatrixStdinTest.lean).
In particular, running out of heap, trapping or printing an unexpected
value fails the regression even on a malformed request.

## Remaining work

The public checker must still verify a recursive argument for the
relations currently recomputed with the full source. The proof needs
to construct the policies and reader for adversarial transcripts,
price their failures and matrix conflicts with explicit computational
budgets under a reviewed setup, and compose the AIR and v7 arguments
through the claimed Ix execution. The production Route D target needs
four independently reviewed addresses. Route B additionally needs
its own joint-view QROM privacy theorem. None of these checks is
implied by the public Init A run.
