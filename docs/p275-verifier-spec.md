# Direct p275² verifier for the Aiur join

**Frozen boundary v2 through the second product endpoint.** Compile the
statement and field primitives against this boundary. Leave final child
acceptance disconnected. The next opening, terminal schedule and parameter
approval are pending. A parent cannot treat any intermediate output below
as a verified child. The complete recursive circuit is not frozen.

Session A owns the join and arithmetic, Session B the opening. Use only
field 2 of [IXOPREQ1](certiakita-opening-request-v1.md). The recursive
join must check each child's expected role, segmented release VK label,
complete statement, framed claim, arithmetic and complete PCS before
authorizing a union. Preserve the ordered inputs and all sixteen words per
digest. The stock opening and FRI baseline have no role in this verifier.

The [line switch](certiakita-trace-line.md) and [third opening](certiakita-packed-tail.md)
are candidate extensions beyond the frozen boundary. Use the latter
note for the CPU producer API, byte layout, pending output and exact
scope of the conditional security proof.

## Producer and verifier interface

Use `certi-akita-direct` in `akita-gpu/direct` with sibling Akita
`3bb2915`. Set `Input` from checked dimensions and authenticated bytes.
Stream canonical u128 columns to `commit` before arithmetic. Feed its
64-byte root into arithmetic. The application returns q from
`Input::derive`, then `prepare_opening(x,F,q,columns)` gives H and the
first seed. Call `reduction::prove(x,F,q,H,columns)` on the producer
and `reduction::derive_and_replay` on the verifier. Pass arguments by
reference where specified in Rust. The latter returns a **Pending**
value, never authorization. No witness goes to the receiver. Please
stage public `reduction.bin`, `pending.bin`, `fold2.bin` and
`pending2.bin` next to each real fixture. Keep columns private.
The two-fold producer can instead call `second::prove_both` once with
the same arguments as `reduction::prove`. To extend an existing reduction,
use `second::prove(x,F,q,first,columns)` and check the resulting pair
with `second::derive_and_replay(x,F,arithmetic,first,second,front)`.
The first and second openings still require a terminal proof.

Integers are little endian. E is p275² with u²=2. Each E is two canonical
LE16 base scalars, real first. Reject either limb ≥ p = 2¹²⁸−275. Use
(a,b)(c,d)=(ac+2bd,ad+bc). Encode lists by concatenation in order.
The equality polynomial χ(r,i) multiplies r[j] when bit j of i is set
and 1−r[j] otherwise. Fold low bits first. Rings have X^d = −1.
All matrix views start at zero in the same fixed setup. Derive that setup
offline with `QuadSetup.derive?`, over the pinned SHAKE256 pages.
Use authenticated fixed constants for the join. There is no in-circuit
SHAKE transcript or Merkle authentication path in the PCS.

| Quantity | IXP2LA01 / IXP2LA02 | IXP2LC01 |
|---|---:|---:|
| nv, width w, range dimension n | 28, 512, 25 | 30, 1024, 26 |
| Fixed setup base coefficients | 4,194,304 | 8,388,608 |
| Derived request Q, bytes | 1,288 | 1,352 |
| H bytes from offset 0 | 256 | 256 |
| Range header R from offset 256 | 364 | 368 |
| Range sum-check S offset, bytes | 620, 10,128 | 624, 10,520 |
| Product P offset, bytes | 10,748, 1,872 | 11,144, 1,940 |
| Exact reduction length | 12,620 | 13,084 |
| Next dimensions, diagnostic bytes | 27, 1,216 | 28, 1,248 |
| BLAKE2b-512 calls below, including root and next session | 620 | 1,136 |

F, H and the successor commitment C are each sixteen canonical LE16 scalars.
F precedes the reduction and is counted separately. Read no suffix in the
reduction. Q is derived, never carried. Account for the complete envelope,
heights, arithmetic, F, all reductions and terminal in the 99,999 B cap.

## First reduction and physical hashes

Let `B(tag,parts)` be BLAKE2b-512 with the exact 16 ASCII bytes of tag
as personalization, no salt, input `concat(LE8(len(v)) || v for v in parts)`.
The compression count is max(1,ceil((8 × partCount + sum of lengths)/128)).
Every nonce below is exactly LE4. The draws in steps 3, 4 and 5 require
bytes [45,48) of the digest to be zero and decode bytes [0,32) as E.
Failure rejects. Only the producer searches for nonces.

1. `IX.Akita.PRoot01` on [descriptor, Q[0:232], context, F].
   Descriptor is ASCII `IxP275m1`, LE16(p), LE32(0xdeadbeefcafebabe),
   then LE8 words [nv,w,1024,256,65536,8,32,16,128,64,267]. Arithmetic
   consumes this root and returns Q including session, point and y.
2. `IX.Akita.PFold01` on [Q,H,LE4(0)]. For b from 0 to w−1 draw
   `IX.Akita.PLane01` on [seed,LE8(b)]. Bits 64..266 are the colex
   rank of a 64-subset of 256. The first 64 bits sign its positions in
   increasing order, one means −1. All other coefficients are zero.
3. Put L = [ASCII `IX.Akita.Dir1601`, F, Q, H]. R is ASCII
   `IxQR1601` || C || n nonces. For i from 0 through n−1 draw
   `IX.Akita.QRng016` on L followed by [version, LE8(nv), C,
   previously drawn coordinates, LE8(i), nonce]. The resulting point is τ.
4. `IX.Akita.QSum016` on L followed by [R, S before current message,
   C, stage point, five initial E values, β, running claim, drawn point,
   current coefficients, LE8(code), LE8(round), LE8(nv), nonce].
   Each stage starts with one mixing nonce, zero β and zero claim,
   empty coefficients and point, round zero. Its result becomes β.
   Codes are 0/1 for mixing/round in stage one, 2/3 in stage two.
5. Let T = length-framed concatenation of L followed by [R,S,LE8(nv)]
   using the same per-part rule, without hashing. `IX.Akita.QFus016`
   on [T, α, claim, point, c₀, c₂, LE8(round), LE1(initial), nonce].
   P starts with one nonce, initial=1, zero scalars and empty point.
   That result becomes α. Then n+2 rounds use initial=0.
6. `IX.Akita.PNext01` on [Q,F,H||R||S||P,next point || next value].
   The diagnostic output is C || next point || next value || that digest.

## Algebraic checks

For each range stage, read n messages of d E coefficients [c₀,c₂,…,c_d]
and one nonce per message, then five E values v. Recover
c₁ = claim − 2c₀ − Σ_{i≥2} c_i. Evaluate at the current draw, append
that draw and continue. Start with the β-power mix of the five initial
values. The final claim must equal eq(stage point, drawn point) times
the β-power mix of the gated values. Each eq factor is ab+(1−a)(1−b).

* Stage one uses d=9, τ and five zeros. Gate lane zero by identity and
  each other lane by ∏(v−t) for t in [0,2,6,12,20,30,42,56].
* Stage two uses d=3 and stage one's drawn point and returned values.
  Apply v(v+1) to all five lanes. Keep point ρ and the five outputs.

Batch the following 1,894 linear equations in order with powers α⁰
through α¹⁸⁹³. Work on the signed nibble vector U. Its main portion
holds 36,864w original digits in groups of four. Read each signed
coefficient as 2184 + Σ16^j U[4i+j]. The suffix holds 73,728 single
binary digits. All remaining entries are zero.

* For F then H use 256, 32, 16 equations. Take the 256-coefficient
  B row on T images or D row on partials using eight radix-65536 planes
  per slice. Subtract that row from the first binary recomposition.
  Subtract the 32-coefficient matrix action on those binary digits
  from the second recomposition. The 16-coefficient action on the
  second digits equals the payload. Binary digits represent negative
  bits of −x with plane weights 2^j. Suffix order is F₁,H₁,F₂,H₂.
* One equation recovers y from the partials weighted by χ on block
  and carrier axes. The 1,024 A-image equations are Az minus the
  sum of T rows times the signed lanes lifted by X ↦ X⁴. The 256
  contraction equations reconstruct z with radix 65536, contract the
  low two and position axes, then subtract the lane-weighted partials.
  Main order is z (position, plane, three limbs, coefficient), partials
  (block, real/imaginary, plane, coefficient), T (block, four slices,
  plane, coefficient). The last index varies fastest.
* Subtract five range evaluations at ρ. Lane zero is the suffix at
  row 36,864w+i. Lanes 1..4 are the four nibbles at row i. Subtract
  the corresponding reported outputs from the right-hand side too.

Move all constants to the right. Call the batched target t and the
multilinear extension of the left coefficients W. Recompute both
from public inputs. The executable reference is `DirectWeights.lean`.
P has n+2 messages (c₀,c₂,nonce), then one E value z′. Start with t
and use the same omitted-linear rule. Check final claim = W(r) z′.
The outstanding obligation is the opening of C at r to z′. No release
route is enabled by this check.

## Second reduction

The first output, including C, point, value and session, is the byte
string J. Always derive J. The next input vector has 1,024 positions
per block, ring degree 1,024, and one signed digit per coefficient.
The old F becomes C. The two low coordinates and the ten position
coordinates contract the MLE into two degree-256 coordinate polynomials
per block. The high axes select the block. The B and D matrices each
use 32 balanced radix-16 planes per degree-256 slice. Both retain the
two negative-binary compression paths and identical fixed setup prefix.

| Quantity | A | C |
|---|---:|---:|
| Incoming point length, blocks | 27, 128 | 28, 256 |
| Second n, new point length | 22, 24 | 23, 25 |
| Second H bytes from offset 0 | 256 | 256 |
| Second R bytes from offset 256 | 352 | 356 |
| Second S offset, bytes | 608, 8,952 | 612, 9,344 |
| Second P offset, bytes | 9,560, 1,668 | 9,956, 1,736 |
| Exact second reduction bytes | 11,228 | 11,692 |
| First and second reduction bytes | 23,848 | 24,776 |
| Additional BLAKE2b-512 calls | 223 | 355 |

Use `IX.Akita.PFold02` on [J, second H, LE4(1)] and
`IX.Akita.PLane02` on [second seed, LE8(block)]. The same colex
rule applies. Use L = [ASCII `IX.Akita.Dir1602`, C, J, second H].
Repeat steps 3–5 with this L, the incoming point length as nv,
the new n and only the second R, S, P messages. The same range and
product domains apply. The next session uses `IX.Akita.PNext02` on
[J, C, second reduction, new point || new value]. The second
diagnostic output has the same field order as J.

The second product uses the same residual ordering. Replace the
three radix-65536 response limbs by five signed base-16 digits per
position and coefficient, position first, then limb, then coefficient.
The next main vector is already in the signed alphabet. Do not add
2184 or expand by four again. Its length is
5 × 1,024² + 32 × 1,536 × blocks. Group adjacent quadruples for
range lanes 1..4. Lane zero starts at main length / 4. Append the
same 73,728 binary digits. The new commitment has one digit per
coefficient, 256 positions, 64 or 128 blocks and 32 radix-16 planes
in B. The final evaluation under this commitment is **pending**.

The compact registration set should include the digest of the fixed
setup, the selected field, both dimensions and the complete role. The
circuit must not take a claimed public projection as independent
advice. The two Lean reference implementations compute projections in
`DirectWeights.lean` and `DirectSecond.lean`. The measured CPU results
do not certify the recursive circuit, privacy or a security level.

## Join cost through the second endpoint

The table below is for the v2-p275 regression set. The
[new package ID](certiakita-direct-qrom.md) adds one root compression
block on C and none on A. Use 14,485 and 16,172 blocks respectively
through Fold 2 on v3-p275-b2. The optional line adds a further 15 and
16 blocks.

The [Lean accounting](../Proofs/CryptixProofs/CertiAkita/DirectBudget.lean)
counts one instance of each successful transcript draw. Context sizes
are 641 bytes for A, 596 for C. These figures omit provisioning,
statement hashing, native arithmetic and the terminal opening.

| BLAKE2b-512 input blocks | A fold 1 | A fold 2 | C fold 1 | C fold 2 |
|---|---:|---:|---:|---:|
| Root, fold seed and lanes | 536 | 140 | 1,047 | 268 |
| Range point | 516 | 429 | 552 | 457 |
| Both range sum-checks | 4,158 | 3,335 | 4,470 | 3,605 |
| Product | 2,856 | 2,291 | 3,063 | 2,476 |
| Next session | 118 | 106 | 123 | 110 |
| **Total** | **8,184** | **6,301** | **9,255** | **6,916** |

An A child requires 843 digests over 14,485 input blocks and a C child
1,491 digests over 16,171 blocks through this point. These are padded
input blocks before any exact common-state sharing. Account for the
BLAKE2b parameter block, total input length, counter and last-block flag
when sharing circuit operations. Zero Merkle paths still leaves substantial
hashing in the sum-check transcript.

## Hold the final recursion gate

The current successor C is an outer image. The terminal described in
Akita §8.2 requires the predecessor to bind the terminal inner images
and to finish any pending setup claim. A verifier cannot drop the
outer equation and switch that input type implicitly. Even if the last
block were reconstructed, the present 64 or 128 degree-1,024 inner
images alone would cost 1,032,192 B or 2,080,768 B respectively.

[DirectTerminalBudget](../Proofs/CryptixProofs/CertiAkita/DirectTerminalBudget.lean)
also rules out blindly repeating the second layout. With m positions
and b blocks it holds at most 1024mb input digits and emits
5120m + 49152b + 73728 digits. An input of at least one million
digits therefore gives at least one million output digits for every
aspect ratio. Both actual second outputs exceed this threshold.

For a clear terminal of degree at least 256, count just two ring
polynomials per transmitted block at 16 bytes per coefficient.
Omit one block and allow
one bit per response coefficient. If each input slot holds
one digit, the cap permits at most 733,488 A26, 731,952 A27 or
567,912 C30 input digits even with every remaining byte available.
A different encoding, smaller-state reduction or externally reviewed
schedule is needed. This lower bound concerns exactly those premises.
It is not a lower bound on all Akita protocols. Keep the recursive
child acceptance gate closed while the terminal edge is redesigned.

## Optional handoff after Fold 2

[The quadratic trace switch](certiakita-trace-line.md) keeps the same
commitment and adds one 740- or 772-byte message. The line uses a
separate `IX.Akita.PLine01` domain. Support is experimental and the
frozen two-fold handoff stays unchanged. Preserve the exact input
context when reproducing the existing vectors. A revised package
identity or arithmetic transcript requires a new root and new proofs.
