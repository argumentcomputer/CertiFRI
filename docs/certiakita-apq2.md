# APQ2 public openings and the measured-ticket theorem

**APQ2 is an experimental public multiplication verifier.** The
accepted frame identifies a claim and commitment. The public example
has 512 rows. Its proof includes a GKR and AIR prefix and two lattice
responses. The checked client recomputes the reference commitment from
the public seed and grid. Its security theorem is a reduction with a
specific matrix term. It does not certify the production Akita PCS or
replace the verification of an Ix aggregation proof.

The [joint v7 experiment](certiakita-v7-route-a.md) keeps both
proofs and accounts for their queries in a single model.

The [end-to-end goal](certiakita-qrom.md#the-statement-to-prove)
also requires a production schedule, extraction without a supplied
public grid, the trace semantics of the actual Ix verifier, and a
quantitative bound on the combined experiment. The
[weighted M22 proof](certiakita-weighted-m22.md) and its privacy game
are separate results.

## Start with the verifier and the theorem

The target for the quantified artifact is
[`PublicCert.Bytes.verify`](../Cryptix/CertiAkita/PairedCheckedBytes.lean).
Its theorem is
[`PublicCert.Bytes.sound_ep1`](../Proofs/CryptixProofs/CertiAkita/PairedCheckedEp1.lean).
Both names are relative to `Cryptix.CertiAkita.OuterAir.Paired`.
The theorem takes the bytes and an accepting result. Its conclusion
exposes the exact setup pin, expected statement, parsed packet,
canonical encoding, size checks, equality to the oracle program on
every input, and [`PublicCert.Security`](../Proofs/CryptixProofs/CertiAkita/PairedPublicEp1.lean).

The [public client check](../scripts/CheckAkitaPublic.lean) imports the
proof umbrella and uses both parts of this conclusion. The first part
quantifies over finite quantum strategies and retains the probability
of a specific script returning a bounded matrix witness. The second
gives a numerical bound under the cost and success premises below.
The probability always concerns fresh experiments. A successful
invocation by itself gives no posterior probability for the supplied
proof.

| Byte range | Meaning |
| --- | --- |
| `[0,4)` | Local ASCII header `APQ2` |
| `[4,68)` | All 64 bytes of the public claim digest |
| `[68,324)` | 16 canonical little-endian fp128 commitment words |
| `[324,end)` | AFQ2 packet, strictly fewer than 99,676 bytes |

The [parser](../Cryptix/CertiAkita/PairedPublicWire.lean) caps the
entire frame at 99,999 bytes. Each oracle draw hashes the 320-byte
statement, the previous 16-byte domain and the original draw input,
under [`Ix-Akita-Q2-PU01`](../Cryptix/CertiAkita/PairedPublicKey.lean).
The previous unscoped AFQ2 packet cannot simply be prefixed with a
claim. The [specialized comparison](../Cryptix/CertiAkita/PairedPublicBytes.lean)
is proved equal to the full decoder and authorization check on every
byte array. It avoids compiling a derived vector equality. A native
implementation may initialize its closed setup value once at startup.

The [97,539-byte fixture](../CryptixTest/CertiAkita/vectors/paired_public.bin)
uses the eight-word example anchor and nonce 279,462. Its SHA-256 is
`9fbc6a51868c4eeada6a6dd96c24885c87404fc96fa70c31ec0093ed918b40f0`.
The packet exposes intermediate data. The wire bound allows at most 18
active response columns in total for compact partials and 4 for dense
partials. [`PublicCert.wire_limit`](../Proofs/CryptixProofs/CertiAkita/PairedPublicCertAudit.lean)
states the exact condition. There is no general sub-100,000-byte
production size guarantee.

## What the public-grid reduction proves

[The family experiment](../Proofs/CryptixProofs/CertiAkita/PairedFamilyBound.lean)
allows one quantum query to superpose labels, AIR stages, tickets and
fold lanes. A final measurement determines the entire frame. The
query program uses at most 83 AIR and 17 fold calls. With N = Q + 101,
including the accounting unit for the final prover operation, the
[pinned reduction](../Proofs/CryptixProofs/CertiAkita/PairedPublicClaim.lean)
proves

```text
Pr[accepted and inconsistent with the pinned grid or its checked relation]
    ≤ Pr[the measured frame produces a matrix witness] + (21/256) · (N / 2¹²⁸)².
```

The [relation](../Proofs/CryptixProofs/CertiAkita/PairedPublicRelation.lean)
requires equality to the commitment, all 14 gates at every row, and the
public LogUp equation. The opening event also checks the particular
point, scalar, partials and both responses. For a family of statements
a fixed resolver assigns the public grid. Authorization must ensure
agreement with the corresponding commitment. The
[unrestricted variant](../Proofs/CryptixProofs/CertiAkita/PairedPublicBound.lean)
charges a separate mismatch probability. For the pinned example
`Example.pin?` establishes agreement at the only permitted statement.

### Dense partials

[`dense_separates`](../Proofs/CryptixProofs/CertiAkita/SeparationDense.lean)
removes the exceptional partial-table event for every pair of distinct
tables. It uses the signed 64-coefficient support of this verifier.
Each difference lifts to integers with absolute value at most four.
The associated negacyclic matrix has nonzero integer determinant by
irreducibility of the 128th cyclotomic polynomial. Over the pinned
prime every irreducible factor has degree four. A nonzero kernel would
force four rows to vanish modulo the prime after a determinant-one
row transformation. The [determinant bound](../Proofs/CryptixProofs/CertiAkita/SeparationDeterminant.lean)
gives the contradiction `0 < |det| ≤ 64! · 4⁶⁴ < q⁴` and `q⁴ ∣ det`.
The proof applies directly to the verifier's convolution. It makes
no hardness estimate for the commitment.

### Computational term and costs

[`Public.extract`](../Proofs/CryptixProofs/CertiAkita/PairedPublicExtract.lean)
parses the measured bytes and uses at most 100 calls on the same
tagged oracle. Success is equivalent to the designated accepted
matrix discrepancy for an assigned statement. The returned signed
vector is nonzero and has zero image at one of four prefixes of
**one shared setup**. The
[relation](../Proofs/CryptixProofs/CertiAkita/MatrixWitness.lean)
has these exact parameters.

| Stage | Columns | Ring dimension | Maximum absolute coefficient |
| --- | ---: | ---: | ---: |
| A | 52 | 512 | 417,792 |
| B | 344 | 64 | 7 |
| First compression | 2,048 | 32 | 1 |
| Final compression | 256 | 16 | 1 |

For N ≤ 2⁶⁴ the conditional theorem gives the curve `(N / 2¹²⁸)²`,
hence at most 2⁻¹²⁸, if the matrix experiment fits the remaining
`235/256` share of that curve. This premise is about the actual
overlapping setup and the specified machines. It cannot be inferred
from four independent matrix assumptions or from a parameter label.

[`Meter.Circuit`](../Proofs/CryptixProofs/CertiAkita/MeterCircuit.lean)
accounts for a reversible prefix in a two-level instruction set.
[`Meter.Realization`](../Proofs/CryptixProofs/CertiAkita/MeterRealization.lean)
ties the classical bit program to the measured packet, every answer in
the log and the final output. The
[guard compiler](../Proofs/CryptixProofs/CertiAkita/MeterGuardFixture.lean)
normalizes the 899,991 packet bits, checks the outer frame and expected
commitment, suppresses rejected queries, and masks the result. For
suffix processor B and quantum prefix A, it charges

```text
time  = A.tape.length + B.code.length + 2 · sites(B.code) + 2 · B.width + 56,020,187
width = 2 · B.width + 16,979,932
calls = A.calls + 100
```

These are abstract instruction counts. A concrete implementation of the
remaining inner parser, algebra and 100-query script with proof of
`Meter.Guard.Handles`, an actual budget fit, and the computational
bound `Meter.Matrix.Limit` are still needed for a numerical deployment
claim. The pinned quickstart seed and compact reference profile do not
instantiate the planned production shell schedule.

## Extraction without a reference table

This second line of work has a different event. The
[coordinate extractor](../Cryptix/CertiAkita/CoordinateGrid.lean)
takes one anchor and eight accepted neighbors, each changing exactly
one challenge word. These responses are inputs to an extraction
experiment. A single APQ2 packet does not supply them.

- [`Coordinate.Fork.grid`](../Proofs/CryptixProofs/CertiAkita/CoordinateSpecial.lean)
  recovers the scalar and partials. Successful canonical re-encoding
  additionally authenticates the original commitment. The honest
  generator recovers every grid exactly.
- [The ticket reduction](../Proofs/CryptixProofs/CertiAkita/ReprogramPublic.lean)
  keeps the entire public label. It permits the B inputs to depend on
  the reply because the opening ticket does not fix them. Conflicting
  accepted inputs yield a matrix witness.
- [The measured continuation](../Proofs/CryptixProofs/CertiAkita/ReprogramTotal.lean)
  accounts for both simulations, all slots and the final 18 work bits.
  If p is its mean first-response acceptance probability, the original
  event is at most `(8Q+1)² · p / 2¹⁸`. Only eligible measured tickets
  contribute in the [statement-restricted result](../Proofs/CryptixProofs/CertiAkita/ReprogramScope.lean).
- [The nine-probe argument](../Proofs/CryptixProofs/CertiAkita/ReprogramExtraction.lean)
  charges rejection, readout disturbance, failed recoding and matrix
  witnesses. Its constant term alone exceeds one at Q ≥ 65 after the
  transfer. [Resampling one coordinate](../Proofs/CryptixProofs/CertiAkita/ReprogramBlock.lean)
  gives a cubic guarantee for that coordinate, with exact duplicate mass
  p/2¹²⁸. Separate invocations do not produce one joint transcript.
- [The joint argument](../Proofs/CryptixProofs/CertiAkita/ReprogramGrid.lean)
  obtains all eight neighbors from one 3,281-projection history. It
  charges 3,280 readout comparisons, a duplicate term of 8p/2¹²⁸,
  recoding and a matrix witness. Its exponent is 6,561. These losses
  do not yield the desired concrete security bound. A tight extraction
  argument for the production schedule is still open.

## Ix 0.7 comparison and claim constraints

The isolated Ix branch `jcb/ix-0.7-certiakita` at
`499343244b67d5856bfc6c564175a0086782d401` adds the comparison
consumer to `10574de6504530bc41b36917843c86ba17bcdab6`. Its
`Ix.Cert.Akita.Binding.verifyLinked` takes a fixed policy, original
VK, claim batch, original proof and APQ2 packet. The policy provides
the route and original expected identity. The checks authenticate the
program and VK, verify the original proof under that policy, and check
that the APQ2 claim and commitment are the expected ones. They do not
enable automatic dispatch of a new Ix proof format.

The [cross-package client](../scripts/akita-ixcc/CheckBinding.lean)
proves that the comparison agrees with its public oracle program at
the concrete hash. The output can select all four byte strings. The
comparison keeps the inner hash computations deterministic. Its QROM
bound concerns the APQ2 relation, with at most 100 calls to the APQ2
oracle. It does not charge the cost or error of the original proof.
The optional numerical version has explicit implementation, budget
and matrix premises.

The original batch has two eight-byte counts followed by 18 canonical
Goldilocks words. Only the 144 payload bytes enter the v7 claim hash.
[ClaimWire](../scripts/akita-ixcc/CheckBindingWire.lean) checks exactly
the expected decoded row and the 64 digest bytes at APQ2 offsets
4 through 67. Its field equations have a unique solution on valid
inputs. The count is for this claim check alone.

| Equations | Role |
| ---: | --- |
| 100,608 | 192 BLAKE2b mixing operations over both blocks |
| 2,048 | The two XOR layers in each compression |
| 2,016 | Boolean decomposition and packing of 224 bytes |
| 1,170 | Range checks for all 18 field elements |
| 18 | Agreement with the policy row |
| 2 | Encoded row and column counts |
| 3 | Physical length checks |
| **105,865** | **Total** |

The host exposes the raw bytes, saturated lengths and expected policy
row. The two B2M16 identity derivations, authorization and proof
bodies still require a full circuit. This checker has no commitment to
the generated constraint columns. The synthetic fixed-C comparison
packet has nonce 57,057. It supplies no matching accepted aggregation
proof. The existing WHIR route in that comparison uses M23. The
planned M22 blinded route still needs its own linked verifier and
joint-view privacy theorem.

Run the comparison checks with the isolated Ix checkout as IX_ROOT,
with this Cryptix version as the sibling dependency.

```sh
scripts/akita-ixcc/check-binding.sh "$IX_ROOT"
scripts/akita-ixcc/check-binding-trace.sh "$IX_ROOT"
scripts/akita-ixcc/check-binding-wire.sh "$IX_ROOT"
```

## Grounded verifier and review procedure

The quantification in the theorem matters when selecting an artifact.
The `--paired-public` target has a canonical acceptance theorem only.
The `--paired-checked` target uses `PublicCert.Bytes.sound_ep1` and the
proved equality of a total recursive grid lookup with the original
indexing operation. This keeps the panic formatter out of the executable
closure. Both profiles use the same CPU examples. The quantitative
theorem and pins below apply to the latter profile only.

| Quantified artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Embedded x86-64 ELF | 203,260,560 | `456e01ecc290d1fcff6fdf6b160faeb443ca291c2f71edf08c67796b4413f0ec` |
| Executable environment | 139,968,865 | `7127094b0dcf77ef86eaaed45804da2054faa4b08ad105bd8bbefb5c180c5c33` |
| Anonymous theorem closure | 176,570,127 | `f59c5fbd6e0204c7f9bde647142e16ec408f0b0dd64071727c8259783f5eb456` |

These are reusable verifier and proof-of-correctness materials. The
97,539-byte packet is the per-invocation input. The separate
[Route D client](../scripts/akita-ixcc/CheckPublic.lean) budgets
160 MiB for the executable environment and 192 MiB for the theorem
closure, with a 65,536-record limit each. Both exports are fully
grounded. The consumer uses `Cells.verify` with four required pins.
The [candidate pins](certiakita-apq2-review-pins.txt) are the target,
environment root, B2M16 theorem digest and theorem address in that
order. Locally derived pins provide reproducibility. Review the exact
statement, source and compiler under an independent trust path before
authorizing them.

On the local build, grounded IxCC Mode 0x03 verification and full
Route D passed. All four individual pin substitutions and substitution
of the acceptance-only ELF were rejected. The executable accepted the
fixture and rejected 26 altered inputs. Passing Route D proves that an
accepting modeled execution satisfies the pinned theorem on that stdin.
It does not prove any premise inside the quantified implication.

The producer used Lean 4.37.1 and the unchanged IxCC and IxCK sources
of the Ix base above. Its isolated build refreshed the missing local
`ix-zkml-bisect` entry in Cargo.lock with already pinned dependencies.
The NixOS loader adjustment applies to host tools only. The resulting
verifier ELF is the exact file produced by IxCC.

```sh
lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita
(cd Proofs && lake build CryptixProofs.CertiAkita && lake env lean -DwarningAsError=true ../scripts/CheckAkitaPublic.lean)
python3 -B CryptixTest/CertiAkita/vectors/paired_public.py
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --paired-checked --build
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --paired-checked --derive-pins
scripts/check-akita-outer-ixcc.sh "$IX_ROOT" --paired-checked --route-d "$target" "$envRoot" "$thmDigest" "$theorem"
ulimit -s 262144
python3 -B scripts/akita-ixcc/fixtures.py --jobs 8 --paired-checked .lake/akita-ground-ixcc/verify
```

Run the steps individually. The producer's build, pin derivation and
successful closure-only checks return 5 to prevent partial work from
passing a full gate. Full verification returns 0. Check the four
independent values before supplying them. For repeated verification,
[build the native checker](../scripts/akita-ixcc/build-native-checkers.py)
from trusted source and call it with the ELF, executable environment,
theorem closure and the same four reviewed values.

The [signed-shell extraction results](certiakita-shell.md) and
`scripts/CheckAkitaShell.lean` are separate Lean proofs. They are
outside this ELF's theorem closure. Production use needs the actual
multi-layer relation, its schedule and resource assumptions, a combined
security analysis, and new independently reviewed verifier pins.
