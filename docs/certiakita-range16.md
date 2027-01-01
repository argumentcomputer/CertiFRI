# CertiAkita radix-16 successor on Ix 0.7

The pinned Init A run reaches **one pending polynomial opening** in
90,912 public section bytes. The optional signed-prefix transport
reduces this to **87,183 bytes**. A full proof still needs the opening,
its extraction and computational bounds, the remaining Ix execution
argument and independent review. These are public Route A experiments
after Hop 2.5, with no WHIR proof hops. They do not establish privacy.

| Checked path | Init A bytes | What is still open |
|---|---:|---|
| [Original matrix request](certiakita-matrix-fold.md) | 77,620 | First response and recursive proof |
| Single radix-16 commitment and range point | 77,992 | Range, fold equations and opening |
| New Ix stdin target through both range sum-checks | 88,904 | Fold equations and five evaluation claims |
| Rust public product replay and typed Lean reduction | 90,912 | One opening at a 29-coordinate point |
| Same product replay with optional short transport | 87,183 | Same single opening |

The executable target `Ix.Cert.Akita.Wide.MatrixRange.checkRangeRequest`
stops at the third row. Its Boolean result means that the request and
the two sum-checks replayed successfully. No release dispatcher uses
this result for an Ix execution verdict. The product and transport
layers are outside this ELF. The original machine, aggregation key and
32-byte output digest must be authenticated externally.

## How the successor is bound

The [layout](../Cryptix/CertiAkita/QuadSuccessorRadix.lean) replaces
the original i16-only successor trial. Each main coefficient x uses
the four low-to-high nibbles of x + 32768, each centered by subtracting
eight. The [inverse](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorRadixDigit.lean)
is c₀ + 16c₁ + 256c₂ + 4096c₃ + 2184. The 73,728 negative-binary
entries follow once, with zero padding outside the active domain.
The four small digits are now part of the **same commitment** as the
suffix. The [two round trips](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorRadixLayout.lean)
identify the vector read by the fold equations and by the range tests.

| Geometry | Synthetic nv30 | Init A nv32 |
|---|---:|---:|
| Active digits | 151,068,672 | 302,063,616 |
| Padded domain | 2²⁸ | 2²⁹ |
| Positions per block | 1,024 | 1,024 |
| Blocks | 256 | 512 |
| Largest setup prefix, in p275 elements | 8,388,608 | 16,777,216 |

The new A row consumes the small digits directly. B uses 32
balanced radix-16 planes per 256-coefficient slice. Both binary
compression rows reuse the same setup prefix. This fits the existing
setup allocation and preserves every byte of the original request.
It is an experimental affine extension of Akita §6.1. No upstream
security catalog has approved the p275 profile. For **two valid
vectors** with the same payload the [binding theorem](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorRadixBinding.lean)
identifies a differing row with equal matrix action, with difference
bound 15 for A or B and 1 for the binary rows. This result requires
the range condition and alone cannot justify a pre-challenge
interpretation of arbitrary malicious commitments.

## Public transcript

The extension `range16.bin` starts with `IxQR1601`, a 256-byte
compressed image and 26 or 27 little-endian 32-bit work nonces.
Each [draw](../Cryptix/CertiAkita/QuadSuccessorChallenge.lean)
absorbs the four original sections, version, profile, image, earlier
coordinates, index and current nonce. The point indexes the original
26- or 27-variable signed grid. Lane zero holds the binary suffix.
The remaining four lanes hold the ordered nibbles at each main
address. Unused entries in each lane are zero.

For the [range proof](../Cryptix/CertiAkita/QuadSuccessorSum.lean)
in `range16-sc.bin`, write Sⱼ(x) = Yⱼ(x)(Yⱼ(x)+1) on Boolean inputs.
The first stage checks the binary lane directly and evaluates
∏ᵢ₌₀⁷(Sⱼ − i(i+1)) on each main lane. The second stage checks the
products that define Sⱼ. Each stage batches five claims using powers
of one fresh scalar. The degrees including equality are nine and
three. Each univariate message omits the linear coefficient, which
is determined by the running endpoint sum. Each stage uses one
mixing nonce, one nonce per round, and five terminal scalars. The
total is 328 + 392n bytes. In particular, the product table is formed
**before** interpolation.

All three new domains use BLAKE2b-512 with distinct 16-byte
personalizations. The first 32 bytes must decode as two canonical
p275 coordinates. Bytes 45 through 47 must be zero. The CPU producer
searches four-byte nonces and the verifier checks the chosen nonce.
The [independent Python replay](../scripts/akita-ixcc/quad-successor-trace.py)
matched both fixtures on the range point, the five pending claims
and the final product claim. The figures below count the new
physical verifier messages and compression blocks, excluding the
original request, prover search and diagnostic hashes.

| Domain | Synthetic calls / blocks | Init A calls / blocks |
|---|---:|---:|
| `IX.Akita.QRng016` | 26 / 14,014 | 27 / 16,548 |
| `IX.Akita.QSum016` | 54 / 32,431 | 56 / 37,903 |
| `IX.Akita.QFus016` | 29 / 18,085 | 30 / 21,015 |

## What the QROM bounds cover

For N = Q + 36 ≤ 2⁶⁴ the [pinned theorem](../scripts/akita-ixcc/CheckMatrixRange.lean)
reduces a continued incorrect column conclusion to

```text
Pr[Unanchored] + Pr[Missing] + Pr[Disputed]
  + (5/128 + 2⁻¹⁹ + 2⁻¹⁵) × (N/2¹²⁸)².
```

All three probabilities remain explicit and **unpriced**.
`Unanchored` covers missing setup, root table or pre-lane references.
`Missing` includes failure to supply a registered vector under the
new row, the fold equations and the last five openings.
`Disputed` covers bounded disagreements in the earlier matrix
relations. The register can see non-range addresses. The
[physical prefix proof](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorTracking.lean)
derives prefix agreement from the query labels for that register.
The [two-stage reduction](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorSumSecurity.lean)
removes the two intermediate evaluations and the ideal range-test
premise. Its [trace proof](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorSumStages.lean)
uses at most 56 verifier calls, including malformed outputs.
The work predicate is part of each marked-draw bound.

### Additional product protocol

The [1,894 scalar residuals](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorLinearRows.lean)
are the two compressed paths (304 each), one direct evaluation,
1,024 image equations, 256 carrier equations and five range-stage
outputs. Their order is fixed. They are affine in the same padded
vector. A new draw batches them with powers 0 through 1,893. The
[product proof](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorFusionProduct.lean)
uses one degree-two sum-check on the 28- or 29-variable domain.
`fusion16.bin` carries one four-byte nonce, 68 bytes per round,
and one final quadratic scalar.

The [typed theorem](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorFusionSecurity.lean)
adds at most (1/512) × (N/2¹²⁸)² to the bound above. Its missing
event requires the vector length, commitment and **one** opening.
The public endpoint uses two [directional evaluations](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorFusionDirections.lean)
of the affine equations. The [concrete replay theorem](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorProductReplay.lean)
identifies the byte reader with the typed check for these mathematical
public functions. The [CPU implementation](../akita-gpu/route/src/bin/akita-quadratic/weights.rs)
transposes the geometric weights instead. Lean proves the core
[negacyclic recurrence](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorTranspose.lean).
The end-to-end refinement of the optimized Rust calculation and its
integration into the pinned checker remain open. The Lean and Python
differential tests receive the two public evaluation inputs from Rust.
Neither accepts them as independent evidence of correctness.

## Size limit and transport

The [transport](../Cryptix/CertiAkita/QuadSuccessorTransport.lean)
uses the eight-byte version `IxPk7892`. It packs the 704 signed
reports into 78 bits each and 635 moments into 92 bits each.
Every later byte is unchanged. The restored tail must match exactly.
Out-of-range inputs cannot use this transport. Unused bits must be
zero. Both profiles saved 3,729 bytes. All transcript calls use the
original bytes, including the original signed fields.

The [budget theorem](../Proofs/CryptixProofs/CertiAkita/QuadSuccessorBudget.lean)
explains why a smaller packet still matters. With the new 512-block
unsliced commitment, the next image and opening planes alone force
at least 25 variables at radix 16. Repeating the present dense range
format would cost at least 10,128 bytes. Without packing this would
already put the packet at 101,040 bytes. Even with packing, repeating
the same range and product costs plus both payloads and nonces leaves
at most **332 bytes** for all remaining data. At 26 variables it
would exceed the cap. This applies to the stated dense schedule only.
A product tree with equality-factored messages or a different terminal
schedule still needs to be evaluated.

## CPU observations

These are individual runs on a shared Xeon. The producer used
12 threads for Init A and 9 for the synthetic input. Each command
reconstructs its inputs independently. The following stage times
exclude that repeated work, the original AIR and link generation,
and the missing opening.

| Operation | Synthetic | Init A |
|---|---:|---:|
| Expand and recheck paths | 209 ms | 402 ms |
| Commit expanded successor | 211 ms | 376 ms |
| Search range-point nonces | 6.61 s | 5.61 s |
| Prove both range stages including work | 28.00 s | 34.75 s |
| Prove additional product including work | 21.34 s | 23.37 s |
| Public product replay after checking range | 1.52 s | 2.27 s |

The separate public-only Init A processes took 0.12 s through the
range reduction and 3.02 s through the additional product. The
packed input took 2.91 s to restore and replay through the same
endpoint, peaking at 2,637,220 KiB. The three Init A source commands
took 56.25 s, 84.72 s and 88.22 s respectively, including repeated
reconstruction. The complete proof benchmark must also include the remaining opening.

## Native range receipt

The new ELF and anonymous theorem file were exported from Cryptix
`8aad8b43a520addaa477709fcb74673283cda609` and the paired Ix revision
below. The stored theorem is
`Ix.Cert.Akita.Wide.MatrixRange.receipt`. Its statement includes the
external frame pin, exact section lengths, original request, five
remaining evaluations and the quantified conditional bound. The
program closure had 22,863 constants and 152,896,075 bytes. The
theorem closure had 74,905 constants and 192,187,721 bytes. The named
and anonymous theorem exports agreed and reported no ungrounded entries.

| Check | Xeon result |
|---|---|
| Lean strict replay over the successor modules and Ix bridge | 71 modules, 2,291 declarations |
| IxCK theorem and program sub-reading | Expected partial exit 5, changed digest rejected with exit 3 |
| Counted-cells certificate replay | Exit 0 in 392.31 seconds |
| Grounded `verify-exe` | Exit 0 in 791.53 seconds |
| Full Route D | Exit 0 in 799.36 seconds, peak 13,001,336 KiB |
| Native Init A | `#1` in 47.832 seconds, all ten mutations returned `#0` |

The 311,027,016-byte ELF was built in counted-cells mode with an
embedded certificate, a 2 GiB virtual region and a 128 MiB stack.
The checks used producer-generated candidate addresses. Independent
review of the target, program environment, theorem digest and theorem
address is outstanding. Under the platform assumptions Route D
transfers the stored conditional conclusion to a modeled exit 0
printing `#1`. It cannot discharge the three remaining probability
terms. The review archive is named `certiakita-ix07-range16.tar.gz`.

## Reproduction

Use the [paired checkout and NVMe instructions](certiakita-matrix-fold.md#reproduction)
with Ix `cae96f19015ef59b8717f874b3e4011556029362`, Akita
`3bb2915cf2d9064ce027b0d491f6df9517d7f5a6`, Lean 4.37.1 and Rust
1.99.1. Start from the original `matrix-finish` result. The new
producer commands create files and refuse to overwrite them.

```bash
"$tool" matrix-range "$RESULT" "${args[@]}"
"$tool" matrix-range-proof "$RESULT" "${args[@]}"
"$tool" matrix-fusion "$RESULT" "${args[@]}"
"$tool" matrix-pack "$RESULT"
"$tool" matrix-range-proof-public "$RESULT" a "$ROOT_VK" "$CLAIMS"
"$tool" matrix-fusion-public "$RESULT" a "$ROOT_VK" "$CLAIMS"
"$tool" matrix-packed-public "$RESULT" a "$ROOT_VK" "$CLAIMS"
python3 -B scripts/akita-ixcc/matrix-stdin.py a "$ROOT_VK" "$CLAIMS" "$RESULT" "$scratch/input.bin" --range
```

The packed public run needs only the six original and range sections
with `tail-packed.bin` in place of `tail.bin`, plus `fusion16.bin` and
the external key and claim. The native range checker uses the original
unpacked tail and excludes `fusion16.bin`. It takes a separate
`IxQSum01` frame containing the previous canonical stdin frame, range
header and range proof. For Init A the complete stdin including the
key, expected digest and framing is 1,052,651 bytes.

For the new IxCC target use `matrix-ixcc.sh` with `--export-range`
and `--compile-range` in a fresh directory. Both commands return
5 after successful production. Use `--route-d` with four independently
reviewed addresses and run `check-matrix-elf.py` with `--range`.
The public scripts under `scripts/` also include
`CheckAkitaRange.lean`, `CheckAkitaProduct.lean` and
`CheckAkitaTransport.lean`. Supply the full comparison digests and
the public target and weight emitted by the CPU run. No private
vector needs to leave the prover.
