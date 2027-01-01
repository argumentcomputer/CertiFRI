# Hash widths in the linked CertiAkita verifier

**The current linked route still has 256-bit bindings.** Ix keeps the
first 32 bytes of two B2M16 roots. Akita v8 uses SHA3-256 for the
commitment digest inside its transcript and for two terminal block
digests. The outer PCS commitment, link transcript and AIR transcript
use full BLAKE2b-512 outputs.

This audit follows the [linked public benchmark](certiakita-linked-opening.md)
through Ix 0.7 `Ix/Cert/Akita/Linked.lean:19–28` and the
[Rust packet verifier](../akita-gpu/route/src/link_source.rs#L273-L298).
The Akita references below use upstream revision `3bb2915`. Byte
intervals are half-open. [B2M16](../Cryptix/B2M16.lean#L85-L93)
uses 16 KiB leaves and 64-byte BLAKE2b digests at every node.
Digest sizes alone do not establish a QROM soundness bound.

The [Lean width check](../scripts/akita-ixcc/CheckLinkedWidths.lean)
runs under `bash scripts/akita-ixcc/check-book.sh --linked "$IX_ROOT"`.
Its `prefix_limbs` theorem shows that cutting a byte array to 32 bytes
leaves the Ix limb encoder unchanged. The `accepted_widths` theorem
starts at the actual `checkLinked` premise and identifies the output,
outer, session, commitment and terminal digest widths. The
[joint link bound](certiakita-link-channel.md) accounts for all
seven hash families and the shorter field draws.

## Live statement and proof bindings

| Boundary | What the verifier binds | Source |
| --- | --- | --- |
| Fixed IxVM-A or IxVM-C | The full aggregation key B2M16 address, embedded circuit digest and v7 VK authenticator are each 64 bytes. The machine selects the matching Hop 2.5 key. | Ix `Ix/Cert/Akita/BindingPins.lean:32–37,67–72`, [Rust key checks](../whir-prover/src/akita_wide.rs#L89-L125) |
| Original claim | The 144-byte identity contains two full key addresses and their entry indices. The 160-byte claim carries **32 bytes each** of the identity and output B2M16 roots. Eight little-endian u32 limbs per digest are zero-extended to u64. | Ix `Ix/Aggr/Protocol.lean:15–34`, `Ix/Cert/Akita/Wide.lean:46–66,79–80`, [Rust claim encoding](../whir-prover/src/akita_wide.rs#L136-L174) |
| Hop 2.5 | The narrow claim carries all 16 u32 limbs of the 64-byte v7 hash of the original field words. The resulting narrow claim is hashed again to 64 bytes. Neither hash restores the discarded halves. | Ix `Ix/Cert/Whir/BoundVerifier.lean:564–576`, `Ix/Cert/MultiStark/V7PureVerifier.lean:575–584`, [Rust narrowing](../whir-prover/src/akita_trace.rs#L104-L133) |
| Retained v7 verifier | BLAKE2b-512 hashes Merkle leaves and each 128-byte pair of child digests. Caps, siblings, absorb state and squeeze blocks use 64 bytes. The micro-VM checks these during v7 verification. | [v7 hash and nodes](../whir-prover/src/v7_wire.rs#L30-L48), [v7 transcript](../whir-prover/src/v7_wire.rs#L1058-L1157), [FRI path](../whir-prover/src/hop3_v7_aggr_air.rs#L6969-L6977) |
| Linked PCS and AIR | `IX.Akita.Root.v1` hashes the 280-byte context and `pcs[0..556]` with length framing. The transparent `F9 04` AIR section carries this 64-byte root immediately after the four-byte header. AIR replay absorbs it and uses the inner 264-byte context. | [Linked frame](../Cryptix/CertiAkita/LinkCheck.lean#L23-L45), [PCS root](../akita-gpu/route_pcs.rs#L142-L172), [AIR replay](../whir-prover/src/hop4_air.rs#L1061-L1081), [root comparison](../whir-prover/src/hop4_air.rs#L1254-L1271) |
| Cross-field argument | Seed, report hash, each step and linked opening session use 64-byte personalized BLAKE2b outputs. The value at `pcs[556..572]` is a canonical fp128 scalar checked at the resulting point. | [Link domains](../Cryptix/CertiAkita/LinkWire.lean#L53-L86), [frame checks](../Proofs/CryptixProofs/CertiAkita/LinkFrame.lean), [opening replay](../Proofs/CryptixProofs/CertiAkita/LinkBookReplay.lean) |
| Akita duplex | The sponge uses 64-byte BLAKE2b states and blocks. The `v8/sha3` protocol tag identifies the separate digest suite. Its **32-byte SHA3-256** commitment digest is recomputed from the canonical commitment and absorbed before the point and value. | [Sponge](../Cryptix/CertiAkita/BookSpongeCore.lean#L22-L38), [commitment and transcript](../Cryptix/CertiAkita/BookStart.lean#L39-L54), Akita `crates/akita-transcript/src/lib.rs:48–49` and `src/proof_stream.rs:58–80,278–292` in that crate |
| Terminal E and T | The verifier reads **two 32-byte digests**, one in the last nonterminal level and one in the terminal. It checks SHA3-256 of the reconstructed sixth E and T blocks under `akita-pcs/field-digest/v8`. | [Wire order](../Cryptix/CertiAkita/BookWireSchedule.lean#L70-L88), [digest width](../Cryptix/CertiAkita/BookLevel.lean#L50-L61), [recomputation](../Cryptix/CertiAkita/BookTerminal.lean#L42-L44), [comparison](../Cryptix/CertiAkita/BookTerminal.lean#L76-L83) |

## Quadratic request candidate

The [p275 request](certiakita-quadratic-link.md) keeps the same
32-byte Ix claim prefixes. Its seven link domains return full
64-byte BLAKE2b-512 digests. It encodes an extension element in
32 bytes, with two canonical 16-byte coordinates. The new
[Ix receipt](../scripts/akita-ixcc/CheckQuadCertificate.lean)
proves the root and session are each 64 bytes and the supplied
scalar is 32 bytes. A [draw](../Cryptix/CertiAkita/QuadDraw.lean)
uses the first 32 bytes of a digest for the coordinates and checks
bytes 45 through 47 for work at the selected indices. These are
field samples and a separate work check.

The candidate stops before PCS verification. The live v8 digest
checks listed above still apply to the complete base-field verifier.
A replacement PCS digest suite and a versioned full-width Ix claim
remain separate decisions.

The [matrix experiment](certiakita-matrix-fold.md) retains both
32-byte Ix inputs. Its matrix root and first fold seed use full
64-byte BLAKE2b-512 outputs. Each lane takes 267 bits from its own
64-byte output. The 256-byte F and H payloads and the experimental
256-byte successor payload are **sixteen field elements each**.
They are not 256-bit digests. The paged public setup uses SHAKE256.
The i16-only trial has no public transcript entry. Its
[radix-16 replacement](certiakita-range16.md) binds the compressed
row before the range draws. The three new domains produce a full
64-byte BLAKE2b-512 response, with two canonical 16-byte coordinates
and a separate 24-bit work predicate. The optional compact transport
restores the exact signed fields before hashing. It truncates no
digests. Both 32-byte Ix input bindings remain.

The [matrix request](certiakita-matrix-fold.md) also uses 64-byte
BLAKE2b digests for `IX.Akita.QRoot01`, `IX.Akita.QFold01` and
`IX.Akita.QLane01`. Each lane consumes 267 bits of its answer for
the signed-unit challenge. The 256-byte public source and opening
images each encode sixteen base-field elements. The setup uses the
upstream 32-byte public sample seed and SHAKE256. This experiment
retains the original Ix claim widths and stops before the v8 terminal
checks. It establishes no migration of the earlier SHA3-256 bindings.

## Fixed identifiers and setup

The PCS header contains the 32-byte schedule row digest at
`[17..49]` and 32-byte setup seed digest at `[49..81]`. The verifier
checks both against the selected catalog. The public descriptor also
binds the effective schedule, grinding plan and opening batch. Akita
uses its SHA3-256 descriptor hash for these identifiers. See the
[Rust decoder](../akita-gpu/route_pcs.rs#L428-L447) and Akita
`crates/akita-params/src/descriptor_bytes.rs:33–47`,
`schedule_selection.rs:52–76`, `transcript_grinding.rs:916–917` and
`crates/akita-types/src/instance_descriptor/mod.rs:56–60,277–287`.
The embedded SIS table also has a 32-byte provenance digest in
`crates/akita-params/src/sis/generated_sis_table/mod.rs:18–19`.

The [fixed standalone session identifier](../Cryptix/CertiAkita/Spongefish.lean#L22-L28)
is 32 bytes from SHAKE128. The [duplex initialization](../Cryptix/CertiAkita/BookSpongeCore.lean#L75-L78)
absorbs that constant and the separately derived 64-byte linked session.
[SHAKE256 expands the public setup seed](../Cryptix/CertiAkita/BookSetup.lean#L49-L60)
into field elements.

## Challenge widths and work checks

- The v7 challenger samples 64-bit words and rejects noncanonical
  Goldilocks values. A quintic challenge has five coefficients. The
  [CDHZ25 floor](../whir-prover/src/v7_wire.rs#L145-L156) specifies
  0 commit and 28 query work bits. The [work check](../whir-prover/src/v7_wire.rs#L1159-L1174)
  tests the requested low bits. The [AIR challenger](../whir-prover/src/transcript.rs#L61-L100)
  uses 64-byte hashes. No standalone WHIR opening accompanies this AIR.
- A link scalar trial reads 16 bytes and a Goldilocks trial reads
  eight. Each 704-bit sign row takes 64 bytes plus 24 bytes from two
  indexed digests. The four-byte nonce, eleven-byte signed reports,
  sixteen-byte moments and 32-byte pairs of sumcheck coefficients
  are [encoded numerical inputs](../akita-gpu/route/src/link_wire.rs#L179-L228).
- [Akita grinding](../Cryptix/CertiAkita/BookSpongeGrind.lean#L15-L26)
  absorbs an eight-byte nonce and tests selected bits of the next
  eight squeeze bytes. The [field sampler](../Cryptix/CertiAkita/BookSpongeDraw.lean#L17-L85)
  can request 32 bytes to obtain one canonical 16-byte scalar.

## Other profiles in this workspace

- The [earlier tagged oracle model](../Proofs/CryptixProofs/CertiAkita/OracleReplayTagged.lean#L21-L35)
  splits a 512-bit answer into a 256-bit link and a 256-bit draw.
  The [linked sumcheck](../Proofs/CryptixProofs/CertiAkita/LinkDigestKey.lean)
  retains the full step digest and queries separate draw rows.
- The proposed private route reuses CertiWHIR blinding. Its
  [ZOOK seed derivation](../Cryptix/CertiWHIR/Prover/ZookMsb.lean#L61-L76)
  keeps 32-byte keys and takes the first 32 bytes of a keyed
  BLAKE2b-512 result for each sub-seed. Its
  [Merkle salt derivation](../Cryptix/CertiWHIR/Prover/Merkle.lean#L40-L78)
  uses a 32-byte key and emits a 64-byte leaf salt. These private
  random inputs are separate from the public digest checks above.
  No blinding hop runs in the public Init A benchmark.

## Native verifier pins

Ix `tools/formal-aiur.keys` also lists 32-byte BLAKE3 build and key
identifiers. The linked key check selects the separate `vk-b2m16`
and `-vk64` entries through `Ix/Cli/FormalKeys.lean:300–333`.

IxCC `tools/VerifyRouteD.lean:32–42,65–78` requires four 64-byte
addresses for target, environment, theorem envelope and theorem
statement. The command also reports ELF and binary closure B2M16
addresses separately. `IxCCCorrect/Ep1Bridge/CellsShipped.lean:144`
calls `Ixon.Address.blake3Pure`. On this branch
`IxCC/Ixon/PureHash.lean:17–23` aliases that name to the 64-byte
B2M16 implementation. Ix retains a distinct legacy
`AddressV05.blake3Pure` in `Ix/Address/Pure.lean:39–42`.
The [existing pin generator](../scripts/check-akita-outer-ixcc.sh#L124-L143)
produces candidates for other examples. The linked verifier still
needs its own reviewed pins and certified executable.

## Compiler equation addresses

There are also 256-bit constants in the IxCC compiler. On the isolated
Ix branch at `06c28ed7b4`, `IxCC/IxCC/Src/AutoHints.lean` contains
three older pairs for string operations alongside a 512-bit pair for
`ByteArray.copySlice`. `IxCC/IxCC/Src/Pinned.lean` also has legacy
`lazyPins`. Its `addrOfNat` encodes every number as 64 big-endian
bytes. A 256-bit literal gets 32 leading zero bytes. Matching compares
the *entire* address. The consequence for a new address is a missed
compiler hint, without truncating the new digest.

For example, the Lean 4.37.1 matrix export at Ix `d2c5271c37` contains
both `String.decEq` and `IxStringEquations.String_decEq`. Their
64-byte addresses begin with `73a41abca255fc6b` and
`100031d4e31d278b`. The old pairs cannot select that equation. These
lookup failures occur during compilation, separately from the 32-byte
prefixes bound into the original claim on this path. The four Route D review addresses
are still 64 bytes each.

Ix `a88a4f63aa` registers both full addresses for string equality
and the 64-byte pair for `ByteArray.decEq` and its [equality theorem](../scripts/akita-ixcc/MatrixDecEq.lean).
The repaired table proposes these equations for the matrix input.
The kernel still checks each proposal. The older table entries remain
for compatibility. These changes leave the claim encoding and Akita
v8 digest suite unchanged.

At Ix `57325c3bbd`, three additional operations use full 64-byte
address pairs. The export includes the [UTF-8, header-read and
signed-sum equations](../scripts/akita-ixcc/MatrixPrimitives.lean).
All five active pairs can be read from the named binary environment.

## If every live binding must use 512 bits

1. Version the Ix claim encoding and its circuits. Keeping one u32
   limb per field word would grow the original row from 18 to 34
   words and its bincode claim from 160 to 288 bytes. Regenerate the
   affected keys, allowed identities and Hop 2.5 statement fixtures.
2. Version the Akita digest suite and protocol tags. Widen the inner
   commitment digest and both terminal checks in Rust and Lean.
   The two transmitted digests alone add 64 bytes. The commitment
   digest changes the transcript without adding a separate wire field.
3. Decide separately whether the requirement includes fixed IDs and
   XOF-derived constants. Widening the two header IDs adds another
   64 bytes and moves every following PCS offset. Regenerate the
   catalog and descriptor bytes for the new suite.
4. Give the new route a distinct version, regenerate cross-language
   fixtures, and repeat mutation checks and proof audits. Build and
   independently review the four Route D pins for that exact verifier.
