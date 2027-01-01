# Third opening after the packed trace

This is a candidate extension to the [direct field-2 opening](p275-verifier-spec.md).
Its public result is a **pending evaluation**. The 21 or 22 coordinates
still need authentication. Neither reserved F9 route accepts it. The
first two folds, line, IXOPREQ1 and public statement are unchanged.

## Byte and witness budgets

[Lean checks the sizes](../Proofs/CryptixProofs/CertiAkita/DirectTailReceipt.lean)
assuming the measured native arithmetic lengths. Each total includes
heights, arithmetic, the initial commitment, both reductions, the line
and this new message. Every later message and envelope byte must fit
in the last column. Diagnostic records do not travel in the proof.

| Profile | Incoming digits | Live blocks | Next cells | Variables | Tail bytes | Subtotal | Left through 99,999 |
|---|---:|---:|---:|---:|---:|---:|---:|
| A26 | 11,608,064 | 45 | 1,994,752 | 21 | 1,992 | 55,785 | 44,214 |
| A27 | 11,608,064 | 45 | 1,994,752 | 21 | 1,992 | 55,849 | 44,150 |
| C30 | 17,899,520 | 69 | 2,879,488 | 22 | 2,060 | 62,784 | 37,215 |

The six native v3 fixtures still end at the line. The table combines
their prefix lengths with the new fixed wire lengths. Only synthetic
A26 and C30 inputs have run through the new fold. The packet size
goal remains open.

## Layout and honest computation

Let `r` be the previous packed point and `(x,y)` the homogeneous
selector. Let `χ` be the multilinear equality basis with the first
coordinate least significant, and `u` the quadratic field generator.
The source index is `(256*b+i)*1024+4*j+k`. Only 72 polynomials
are live in the last block. Missing slots contribute zero.

For each block and carrier position `j < 256`, sum the source
coefficients over positions `i < 256` and `k < 4` with weight
`χ(r[8..16],i) χ(r[0..2],k)`. This gives a quadratic partial
`E[b,j]`. Its contribution to the packed evaluation multiplies

* the block weight `χ(r[16..],b)`,
* the residue weight `χ(r[2..8],j mod 64)`, and
* quarter `j / 64` from `[x, u(x+y)/2, y, u(y−x)/2]`.

[Scalar reconstruction](../Proofs/CryptixProofs/CertiAkita/DirectTailScalar.lean)
proves this is the old packed value. The [zero block proof](../Proofs/CryptixProofs/CertiAkita/DirectTailScalarCommit.lean)
justifies trimming the previous commitment to live blocks. The old
inner images `T[b]` have 1,024 coefficients. Each signed challenge
has 64 nonzero coefficients among 256. Substitution of X⁴ for X
lifts it into the source ring. [Matrix action](../Proofs/CryptixProofs/CertiAkita/DirectTailScalarAction.lean)
and [contraction](../Proofs/CryptixProofs/CertiAkita/DirectTailScalarContract.lean)
commute with this signed sum for the honest response.

The [CPU witness](../akita-gpu/direct/src/tail_witness.rs) builds one
array U in this order, where B is the live block count.

| Region | Cells | Representation |
|---|---:|---|
| Signed response | 262,144 | One signed coefficient per cell |
| Quadratic partials | 4,096 B | Two components, eight balanced radix-65,536 planes each |
| Old images | 32,768 B | Four quarters of 32 balanced radix-16 planes |
| Compression paths | 73,728 | Negative bits in F1, H1, F2, H2 order |

A radius-eight source gives response heights 23,040 or 35,328.
The CPU splits signed 32-bit values only for the narrow transform
interface. Recombination happens before the matrix equality check.
The [third commitment](../Proofs/CryptixProofs/CertiAkita/DirectTailCommit.lean)
uses a 256-polynomial action on degree-below-256 blocks with implicit
zero extension to 32 or 64 images. The second action uses eight planes
per image. Both binary compressions use the same setup prefix.

## Transcript and energy

[The byte reader](../Cryptix/CertiAkita/DirectTailReader.lean) rejects
noncanonical images, invalid selectors, oversized energies, wrong
lengths and out-of-budget packets. Here LEj means j little-endian
bytes, all ranges are half-open and a frame concatenates each part
preceded by its LE8 byte length. The previous claim C serializes the
image, point, two selectors, value and 64-byte session in that order.
All new hash calls use BLAKE2b-512 with 16-byte personalizations.

| Offset | Contents |
|---:|---|
| 0 | Eight ASCII bytes `IxNR1603` |
| 8 | Commitment H to the partials, 256 bytes |
| 264 | Third commitment C3 to U, 256 bytes |
| 520 | LE8 sum of squares e |
| 528 | LE4 batching nonce |
| 532 | n rounds of two 32-byte quadratic elements and an LE4 nonce |
| 532 + 68n | Final 32-byte value v |

The first 528 bytes form the header. The `IX.Akita.PFold03` seed
frames C, H and LE4(2). The `IX.Akita.PLane03` lane at i frames the
seed and LE8(i). [Cached evaluation](../Proofs/CryptixProofs/CertiAkita/DirectTailLanesRead.lean)
uses 46 or 70 physical calls including the seed. A parsed header
always has room for the physical seed address.

The prior frames `IX.Akita.Nrg1603`, C, the header and LE8(n).
Each `IX.Akita.NProd03` draw frames the prior, batching scalar,
current claim, point so far, low and high message coefficients, LE8
round index, LE1 initial flag and nonce. The initial flag is 1 only
on the batching draw, when all other scalar fields are zero and
the point is empty. Draws reuse the 24-bit work check. The next
session uses `IX.Akita.PNext03` on C, the entire message and the
concatenation of the final point and v, framed as three parts.

For batching scalar α, the public linear combination W uses powers
0 through 1,888. Let β = α^1889. The product sum is over Boolean
indices with summand `(W(i)+β U(i)) U(i)`. The right-hand side
adds `β e`. The final check evaluates `(W(r′)+β v) v` at the
replayed point r′. Both columns use the same U, including padding.
The polynomial has individual degree at most two. The [batching
proof](../Proofs/CryptixProofs/CertiAkita/DirectTailDegreeBatch.lean)
separates the energy coefficient from the linear equations.

The integer cap is

```
262144 (512 B)² + 4096 B 32768² + 32768 B 8² + 73728
```

It is 337,069,127,835,648 for A and 630,638,782,783,488 for C.
[Weak recovery](../Proofs/CryptixProofs/CertiAkita/DirectTailDegreeBounds.lean)
requires every centered magnitude to be at most 2^53−1 before using
the field check. With at most 2^22 cells the sum cannot wrap modulo
2^128−275. The resulting integer equality bounds each magnitude by
the floor of √e. This alone does not establish individual bit,
nibble or balanced-digit membership. Recovery of a bounded opening
is an explicit obligation even when the wire cap passes.

## Product reduction and signed extension

[The signed reduction](certiakita-third-readout.md) now covers the
third tape. Its oracle coefficient is 289/16384. The smaller
coefficient below is for the intermediate product reduction.

[Route.bad_bytes](../Proofs/CryptixProofs/CertiAkita/DirectTailReadout.lean)
specializes the original failure event to the native reader with a
pinned input and an arbitrary terminal continuation. [Replay.scope](../Proofs/CryptixProofs/CertiAkita/DirectTailNative.lean)
connects the same execution to the 197-byte statement, 160-byte claims
row, role, full-width digests and byte accounting. The front end must
supply the actual arithmetic checker.

[Route.pinned](../Proofs/CryptixProofs/CertiAkita/DirectTailPinned.lean)
bounds this event using one recorded prover. Its covered oracle term
is `(225/16384) ((Q+81)/2^128)²`. The [new product cost](../Proofs/CryptixProofs/CertiAkita/DirectTailQrom.lean)
is at most `16 (Q+24)² (1893/2^280) + 46/2^512`, including at most
23 physical draws. It contributes 32/16384 to the displayed
coefficient. The other 193/16384 comes from the previous proof.
The remaining terms are additive.

* The [earlier five comparisons](certiakita-measured-evidence.md) still
  require implemented programs, game limits, overlap and a bound on
  unfinished predecessor openings. Their continuation now contains
  the simultaneous matrix and integer claims of the third opening.
* A missing third readout is charged on the measured executions where
  the stronger continuation is unavailable. [The registry](../Proofs/CryptixProofs/CertiAkita/DirectTailRecovery.lean)
  is defined by modal selection over those measured outcomes that
  explain the endpoint. Its key consists only of the C3 image and
  the oracle with the product tag hidden. It is a proof device.
* Two disagreeing readouts for the same key reduce to [four possible
  shared matrix disagreements](../Proofs/CryptixProofs/CertiAkita/DirectTailBinding.lean).
  The dimensions and column counts are (256,256), (256,8 times the
  image count), (32,1024) and (16,256). The respective difference
  bounds are 2(2^53−1), 65,535, 1 and 1. A separate row-game limit
  covers the new shapes. The comparison charge is the square root
  of the measured overlap times that game limit. A threshold form
  is also available in [Route.metered_cutoff](../Proofs/CryptixProofs/CertiAkita/DirectTailCharge.lean).
* The [comparison decoder](../Proofs/CryptixProofs/CertiAkita/DirectTailMeter.lean)
  must implement both measured outputs with no extra oracle calls.
  The two preparations take 2Q calls. The selector has 145 scratch
  bits and 291 ticks per clean XOR. The decoder reserves 256 times
  the active-cell count in output bits for the two arrays, plus the
  time and workspace in its checked plan. The proof does not supply
  that plan. Recording disturbance is charged once.

These bounds do not prove that the measured prover recovers the
hidden vectors with sufficiently high probability. The signed
extension reduces a false old packed claim to explicit readout,
row and hash costs. No concrete p275 parameter
approval, total 128-bit bound, final opening, Aiur relation proof,
production Route D artifact or Route B privacy result follows.

## CPU replay and native handoff

Run `bash scripts/check-akita-direct.sh SESSION-A FRESH-OUTPUT` on the
CPU build host. Add `--regenerate` to reproduce the synthetic records.
The checked-in cases have only five nonzero original entries with
`width*1024+3` live words. They exercise the full downstream layouts.
Both Rust and Lean check the 1,024 or 1,056 byte diagnostic
`pending3.bin` against replay. The negative controls cover altered
predecessors, headers, nonces, messages, endpoints and lengths.

On a concurrent 12-thread-per-case CPU run, `--prefix-tail` took
70.638 s and 86.168 s in the two generation sections. These include
intermediate replays. Extending existing prefixes with `--tail` took
7.904 s and 13.078 s including reconstruction, with public replay
taking 1.396 s and 2.580 s. These single observations exclude native
arithmetic, terminal proving and GPU work.

The native issuer needs the original word stream. The public fixtures
alone stop at the line. In the isolated field-2 producer, update the
reviewed backend revision and source digests together, then on the
packed branch call the new API while the stream is still available.

```rust
let prefix = backend::tail::prove_all(x, &cm, &q, &op, z.words())?;
let next = backend::tail::derive_and_replay(
    x, &cm, &air, &prefix, |_, data, root| front.reduce(data, root),
)?;
```

Keep the earlier public messages unchanged. Stage `prefix.tail` as
`tail.bin` and `next.bytes()?` as `pending3.bin` together, in addition
to the existing files, and refresh the public handoff manifest.
Both readers check this pair when present. Omit the source, private
arrays, keys and intermediate state from the handoff. The complete
native verifier must rederive the request and independently check
the remaining opening before it can authorize a child.
