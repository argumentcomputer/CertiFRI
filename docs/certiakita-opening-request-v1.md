# Direct Aiur opening interface for CertiAkita 0.7

See the [joint proof status and v3 input](certiakita-direct-qrom.md)
for the current full-width package identity, measured native controls
and remaining proof obligations. Preserve v2-p275 as a regression set.

## Backend contract for Session A

Session A owns the direct arithmetic verifier, the CheckEnv workload,
key authentication, layouts, and the shared `OpeningRequestV1` interchange.
Session B owns the p275 PCS and the combined verification theorem. This
document fixes the backend input types and byte order. The interchange
must carry an explicit profile. The PCS request is a derived value,
never unchecked advice in a public proof.

1. Select the role, trusted key, public statement, native layout and
   maximum domain externally. Use the complete 64-byte B2M16 statement
   digest, the 64-byte Option 1A VK authentication digest and the
   complete framed v7 claim digest. VM leaves have 18 fields, aggregate
   claims 34. An application with 144 payload words has 146 fields.
   These are different roles. A component field occupies eight LE bytes.
   A digest contributes sixteen ordered LE32 words, each zero-extended.
   Domain 25 uses `ix/v7/claim/dig` followed by one zero byte, including
   both LE64 length prefixes and the complete row. A package identifier
   or a hash of a standalone native key cannot replace the authenticated
   release key.
2. Commit to the exact base-field columns, in native flat order, before
   drawing the arithmetic challenges. Include the column count and
   the PCS profile in the statement context. The p275 backend returns
   the 256-byte F payload and a 64-byte root over the payload and
   context. All positions after the live prefix are zero.
3. The front end consumes the public arithmetic bytes exactly and
   derives the point, claimed value, and final transcript session.
   The same root must be used in both steps. The uniform interface
   needs **one** opening, with the full statement and key binding
   available to the backend. The arithmetic section is separate
   from the request and the PCS proof. It must not include an old
   PCS opening, FRI proof, or WHIR proof.
4. The backend checks the opening at precisely those values. The
   global cap is 99,999 bytes including header, heights, arithmetic,
   commitment and every opening message. `F9 0D 00 07` and
   `F9 0E 00 07` remain reserved and fail closed. No release tag,
   WHIR dependency or fallback to a stock opening is introduced.

## Required p275 representation

| Item | Encoding |
|---|---|
| Base field | p = 2¹²⁸ − 275. Canonical integers [0,p) encoded LE16 |
| Extension | p275² with u² = 2. Real then imaginary coefficient, 32 bytes total |
| Column | Base field. Re-evaluate field-dependent native cells over p275 |
| Matrix | One degree-1024 A row, eight centered radix-65536 planes per position. B consumes four slices per A image in degree 256 |
| Domain | nv = 28 or 30, respectively 512 × 512 or 1024 × 1024 rings. The least significant ten bits index the coefficient, then position, then block |
| Public F image | Sixteen canonical base scalars after two negative-binary compressions, 256 bytes |
| Root | 64 bytes, BLAKE2b-512 |
| MLE point | Exactly nv extension elements in low-bit-first folding order |
| Value | One extension element in the same basis |
| Session | 64-byte final arithmetic transcript binding the statement, role, shape, profile, root and arithmetic |

**The stock front end uses a different field.** Its `fp128_dense`
transcript and 16-byte point/value cannot be cast into p275². Cross-field
tests must reject such substitution. The 14,336-byte measurement uses
896 base scalars. The same message count in the quadratic field would
take 28,672 bytes before any extra work nonces. This must be measured
on a new run. No 128-bit QROM statement follows from changing the PCS
under stock arithmetic.

For the handoff, provide the exact field/profile, role, live column
count, trusted key and 64-byte statement binding, context bytes, root,
point, value and session for every shared fixture. A stock fixture is
useful as a negative control. For a positive p275 check, enable
replay with a backend-supplied commitment before arithmetic and a
p275-compatible native arithmetic producer. No whole witness is needed
by the receiver. The producer needs a local stream of base columns.

## Session A interchange agreement

The backend consumes Session A's `IXOPREQ1` frame with field selector
**2 only**. Its conformance input is exactly 1,288 bytes at nv 28 and
1,352 at nv 30. The first 232 bytes are fixed before committing. They
include the arithmetic tag, selector, nv, rank and lookup depths,
LE32 heights byte count, LE32 arithmetic length, LE64 live count,
four reserved zero bytes, and all three 64-byte digests in Session A
order (statement, release VK authentication, framed claim). The next
64 bytes are the root. The body is the point followed by the 64-byte
session and the value. Never use an `IXALFA01`, `IXALFA02` or
`IXALFC01` tag for field 2. The initial backend test profiles use
`IXP2LA01` (28/26/27/277), `IXP2LA02` (28/27/27/277) and
`IXP2LC01` (30/30/30/232), in nv/rank/lookup/height order. These are
experimental tags for coordinated testing. Both live count and
arithmetic length come from the checked front end, independently of
the interchange bytes. No authority is granted by matching a tag.

Call the backend with the **232-byte prefix**, the complete native
arithmetic context before the PCS root is observed, and the base
columns in native order. It returns the compressed F row and root.
For this experiment the root is BLAKE2b-512 with 16-byte personalization
`IX.Akita.PRoot01` over these four LE64-length-prefixed parts in order.

1. The descriptor `IxP275m1` (ASCII), p (16 bytes), the sampled setup
   seed (32-byte LE encoding of 0xdeadbeefcafebabe) and LE64 words
   [nv, width, 1024, 256, 65536, 8, 32, 16, 128, 64, 267].
2. The exact 232-byte public prefix.
3. The native arithmetic context, with the full height vector.
4. The canonical 256-byte F row.

After arithmetic replay, call the backend with the derived request,
the same prefix and context and the F row. The first fold uses
`IX.Akita.PFold01` with parts [complete request, 256-byte opening image,
LE32(0)] and `IX.Akita.PLane01` with parts [fold seed, LE64(block)].
The same length framing applies. There is no old AIR, old link,
statement truncation, implicit field conversion or hidden transcript
suffix. No production constants are approved by this interface.

## Direct reduction on the shared CheckEnv vectors

This path supersedes the micro-VM plan for the active integration.
The field-1 receipts in Session A's package are negative controls.
The six backend test vectors deliberately use a sparse test polynomial
with the same public statement, release key label and claim bytes.
They exercise the real 28- and 30-axis layouts. They cannot establish
that a witness satisfies CheckEnv. The separate `v2-p275`
handoff now has native p275² arithmetic for all six cases. Both backend readers checked the public inputs against the
earlier statement, context and expected key, canonical arithmetic
encoding, F root, opening request and H-bound fold seed. Native
arithmetic replay remains the front end's responsibility. Its public
handoff does not include the private column stream.

The [Rust backend](../akita-gpu/direct/src/reduction.rs) and
[Lean executable](../Cryptix/CertiAkita/DirectReduction.lean) share
the following first-fold encoding. The range header is `IxQR1601`,
the next 256-byte commitment and one four-byte nonce per range draw.
The range and product transcripts always absorb the four sections
[`IX.Akita.Dir1601`, F, the full derived request, H]. The direct
verifier regenerates the setup and all weights. The serialized
request never contributes extra packet bytes.

| Reduction component | A26 and A27 | C30 |
|---|---:|---:|
| H payload | 256 | 256 |
| Range header | 364 | 368 |
| Two range sum-checks | 10,128 | 10,520 |
| Product proof for 1,894 equations | 1,872 | 1,940 |
| **Reduction bytes** | **12,620** | **13,084** |
| Pending opening dimension | 27 | 28 |
| Active successor digits | 75,571,200 | 151,068,672 |

The pending session uses `IX.Akita.PNext01` with the four framed
inputs [request, F, complete reduction, next point followed by value].
The diagnostic `pending.bin` stores the next commitment, next point,
value and session. Receivers must derive it.

Using the measured A26/A27/C30 arithmetic lengths, the subtotal
for heights, arithmetic, F and the reduction is 41,825 B at A26,
41,889 B at A27 and 48,260 B at C30. The corresponding room under
the strict cap is at most 58,174 B, 58,110 B and 51,739 B. This room
must also cover the envelope, any additional arithmetic messages and
all remaining PCS work. There is no measured complete packet yet.

The [Aiur verifier specification](p275-verifier-spec.md) fixes the
public computation through both product endpoints. The [kernel-checked first receipt](../Proofs/CryptixProofs/CertiAkita/DirectReductionExact.lean)
connects the caller's strict statement and the chosen arithmetic
checker to the setup, range stages, batched product and pending
evaluation. The [commitment proof](../Proofs/CryptixProofs/CertiAkita/DirectCommit.lean)
retains the concrete disagreement event. The [MLE theorem](../Proofs/CryptixProofs/CertiAkita/DirectMLE.lean)
identifies the partial evaluations with the full zero-extended cube.
The fast public projection agrees with the independent producer on
both layouts. A proof equating that implementation with the affine
system, hidden multi-fold extraction, the direct QROM and runtime
bounds and reviewed MSIS parameters remain open. No previous Route D
binary or theorem authenticates these new requests. Route B joint
privacy remains a separate task.

## Reproduction on the CPU build host

Use the sibling Akita source at `3bb2915`, the ordinary Lean 4.37.1
toolchain, Rust 1.99.1, cached Cargo dependencies and an unused
output path on the build volume. The script verifies both manifests.
It reads Session A's six public v1 cases, regenerates the synthetic
p275 F and H rows and checks the complete challenge banks. The two
[stored reduction vectors](../CryptixTest/CertiAkita/vectors/direct)
cover the base statement under both VM roles. Add `--regenerate` to
recompute all work nonces. When `v2-p275` is present, the runner also
checks each native arithmetic handoff and any supplied reduction. The checker rejects field-1 substitutions,
altered public bindings, noncanonical field words and damaged messages.

```bash
export TMPDIR=/var/tmp
bash scripts/check-akita-direct.sh /var/tmp/shared-akita-fixtures/session-a "$OUT"
```

The six-case test uses the ASCII bytes `Ix.Akita.Direct.TestV1`
followed by the height bytes as the context. The live count is
1024 × width + 3. Only indices 0, 3, 1023, 1024 and live−1 are
nonzero, with values 1, p−1, 2^123, floor(p/2) and p−2. The point
uses (3+i)+7u. The test session is BLAKE2b-512 of the root with
personalization `IX.Akita.KAT0001`.

On the shared CPU host with ten Rayon threads, the Rust generation
and test run for base-a took 48.45 s and peaked at 3,170,280 KiB.
For base-c it took 58.84 s and peaked at 6,294,088 KiB. Compiled
Lean independently replayed these two cases in 16.38 and 32.60 s
at 327,004 and 637,916 KiB. These are single runs on sparse input,
including checks. Neither is a native Aiur proving benchmark.

## Second direct reduction

The [second checker](../Cryptix/CertiAkita/DirectSecond.lean) takes its
input from the first replay. It independently computes all 1,894 weights
again for the new rectangular grid, now using a single input digit,
five signed response digits, and 32 radix-16 image planes. The
[second receipt](../Proofs/CryptixProofs/CertiAkita/DirectSecondExact.lean)
links both records to the same arithmetic callback, proves the two grid
sizes, and bounds each honest signed response by 64 × 8 × block count.
Five nibbles suffice over that entire interval.

| Observed arithmetic profile | Arithmetic bytes | F + heights | Two reductions | Subtotal | Room through byte 99,999 |
|---|---:|---:|---:|---:|---:|
| A26 | 28,672 | 533 | 23,848 | 53,053 | 46,946 |
| A27 | 28,736 | 533 | 23,848 | 53,117 | 46,882 |
| C30 | 34,688 | 488 | 24,776 | 59,952 | 40,047 |

The arithmetic lengths come from the real Session A handoffs. The
reduction lengths are fixed by the checked schedule. Both reductions
have been generated on synthetic inputs and replayed from public bytes
in Rust and compiled Lean. The second output still requires one opening
in 24 variables for A or 25 for C. The envelope and that opening must
fit into the remaining room. A complete standalone cap check and the
joint QROM proof remain open.

The independent Rust and Lean readers also replayed Session A's native
first and second reductions for all six public v2 cases, including
the 922,058,240-cell live prefix of `leaf-c`. No private
column stream was copied. The current verifier cost for Aiur is
[tabulated in the join specification](p275-verifier-spec.md#join-cost-through-the-second-endpoint).
These counts price transcript hashing only.

The [terminal size proof](../Proofs/CryptixProofs/CertiAkita/DirectTerminalBudget.lean)
shows why a third identical fold cannot close this schedule. A
degree-1,024 continuation with the present five-digit response and
both 32-plane paths preserves a one-million-digit lower bound.
The clear terminal with two full rings per transmitted block, one
omitted block, degree at least 256 and at least one response bit per
input slot in a block cannot fit at that size. The
[terminal handoff notes](p275-verifier-spec.md#hold-the-final-recursion-gate)
give the precise assumptions and cutoffs. No change to the cap is
assumed.

A [separate trace candidate](certiakita-trace-line.md) changes the
representation of the pending evaluation after these two checks. Its
length and public replay now match the native v3-p275-b2 controls.
The 99,999-byte cap remains in force. The candidate uses an experimental
line restriction in place of a tensor sum-check for this transition.
