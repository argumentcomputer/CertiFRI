# Cryptix

Unified Mathlib-free verified cryptography and proof-system library (`v0.6.0`).
Lean proofs cover verifiers, core primitives and a single-fold Akita prover.
The Rust provers (`multi-stark/` and `whir-prover/`) are ordinary Rust crates until `Ix 0.7` adds
`IxCC` GPU/PTX backends.

## Naming Policy

- **`Cryptix.Certi<Algorithm>`** for formally verified implementations of
  existing algorithms and protocols, including `Cryptix.CertiAkita`, `Cryptix.CertiFRI` (incl.
  `Cryptix.CertiFRI.P3`), `Cryptix.CertiWHIR`, `Cryptix.CertiBlake2b`,
  `Cryptix.CertiXChaCha20`.
- **Novel names** strictly for genuine algorithmic/protocol novelty:
  `Cryptix.B2M16`, `Cryptix.Hcbpt512`, `Cryptix.BlackQuartz`.
- No dot in repo or package name: `Cryptix` / `cryptix` / `cryptix-proofs`.

## Package Layout

| Path | Contents |
| --- | --- |
| `Cryptix.lean` | Top-level Mathlib-free umbrella (`Cryptix.CertiAkita`, `Cryptix.CertiFRI`, `Cryptix.CertiFRI.P3`, `Cryptix.CertiWHIR`, `Cryptix.CertiBlake2b`, `Cryptix.B2M16`, `Cryptix.Hcbpt512`, `Cryptix.BlackQuartz`, `Cryptix.CertiXChaCha20`). |
| `Cryptix/CertiAkita/` | [Akita PCS reference profile](#certiakita) with an executable prover, verifier, transcript and verified byte codec. |
| `Cryptix/CertiFRI/` | Certified FRI verifier and multi-stark verifier (`Stark/`), plus Plonky3 instantiation (`P3/`). |
| `Cryptix/CertiWHIR/` | Executable WHIR / WHIR-ZK (ZOOK) verifier and certified dyadic Johnson bounds. |
| `Cryptix/CertiBlake2b.lean` | Full RFC 7693 `BLAKE2b-512` (`outLen`, `key`, `salt[0..16]`, `personal[0..16]`) + frozen `/v1` `DomainTag` registry with kernel-checked disjointness against all 15 `CertiFRI` v7 and 10 `CertiWHIR` `ix/whir/*` tags. |
| `Cryptix/B2M16.lean` | 16 KiB `BLAKE2b-512` streaming Merkle tree and `E9 08` outboard verifier (default wire version `[0x00, 0x06]`). |
| `Cryptix/Hcbpt512.lean` | 512-bit hash-addressed compressed binary Patricia trie and `F8 40`/`F8 41`/`F8 42` proof codecs. |
| `Cryptix/BlackQuartz/` | Cat-5 stateless hash-based signatures (`SLH-DSA-BLAKE2b-256s` `F9 20` and `SLH-DSA-SHAKE-256s` `F9 21`). |
| `Cryptix/CertiXChaCha20.lean` | Key-committing `CMT-4` `XChaCha20-BLAKE2b-512` AEAD (`EA 09`). |
| `CryptixTest/` | Executable KATs, Plonky3/multi-stark/WHIR reference-vector checks, negative controls, and primitive checks (`Primitives.lean`). |
| `Proofs/` | Separate Lake package (`cryptix-proofs`) with Mathlib 4.37.1. Includes `CryptixProofs.CertiAkita`, `CryptixProofs.CertiFRI`, `CryptixProofs.CertiWHIR` and `CryptixProofsFixtures`. |
| `multi-stark/` | Rust GPU/CPU STARK prover crate (kept intact under crate name `multi-stark` until `Ix 0.7` adds `IxCC` GPU/PTX backends). |
| `whir-prover/` | Rust WHIR / WHIR-ZK reference prover crate (kept intact under crate name `whir-prover` until `Ix 0.7` adds `IxCC` GPU/PTX backends). |
| `plonky3/` | Submodule: Plonky3 at `3152b14a`. |

```sh
lake build --wfail Cryptix CryptixTest
(cd Proofs && lake build --wfail CryptixProofs.CertiAkita)
(cd Proofs && lake build --wfail CryptixProofs.CertiWHIR && lake build --wfail CryptixProofs.CertiFRI)
./scripts/check-locks.sh && ./scripts/check-options.sh
(cd Proofs && lake env lean ../scripts/CheckAxioms.lean)
```

---

## CertiAkita

[CertiAkita](Cryptix/CertiAkita.lean) implements the single-polynomial,
single-point case of [Akita](https://eprint.iacr.org/2026/1983) with one
packing fold and a full-disclosure trace terminal. Both commitment paths
use two binary compression steps. The fold carries quotient digits and
uses the range and fused sum-checks. All matrices have one row, the rings
have dimension two, and the evaluation field is the base field.

**Use this profile for verification experiments only.** Its SHAKE256
transcript and byte format are local. A public-coin version also supports
repeated packing folds with the same small rings.

The [one-fold quantum extraction proof](Proofs/CryptixProofs/CertiAkita.lean)
uses reversible access to a responder on a prescribed family of interactive
verifier tapes. It recovers a weak opening from measured bytes and accounts
for the probability of inconsistent histories and the effect of reading
the responses. See the [bound and its limitations](docs/certiakita-qrom.md#the-one-fold-interactive-result).

The [linked QROM reduction](docs/certiakita-qrom.md#the-linked-successor-theorem)
recovers both sum-check comparisons from the recorded prefix and the
terminal images. It gives all nine scalar rows and one native-ring
branch with explicit costs for missing terminal openings, ambiguous
images and the branch's extra digit and response conditions. A separate
[three-point fp128 check](docs/certiakita-qrom.md#the-fp128-column-check)
meets a 128-bit error curve for column batching with exact replies.
The theorem explicitly retains the PCS false-opening probability.
For the [terminal stage](docs/certiakita-qrom.md#adaptive-terminal-extraction),
an executable solver recovers a checked weak opening from the original
disclosures on the unit branch. A separate packet with 264 extra response
pairs meets a 128-bit QROM curve for missing terminal openings. Its
successor theorem retains the algebraic and image ambiguity errors.
The separate [AKR1 public certificate](docs/certiakita-root.md) proves
a 128-bit query curve for executable recovery of a weak source opening
with 273 slots at two blocks. **Covered honest packets disclose the
entire source.** Neither the original PCS nor Ix uses this format.
Run `scripts/check-akita-qrom.sh` to replay the component proofs.

The [quadratic candidate](docs/certiakita-quadratic.md) includes a
checked extension field, four signed shell samplers, a Goldilocks
multiplication row, a GKR prover and a QROM reduction for a complete
sum-check stage. `lake exe akita-outer-check` reproduces the public
22-round, 3,640-byte polynomial fixture. [Indexed GKR V2](docs/certiakita-gkr-v2.md)
bounds the entire tree with an explicit leaf-opening error. Run
`lake exe akita-gkr-check --v2-fixture` for the direct public-table
example. The [committed multiplication trace](docs/certiakita-committed-air.md)
combines this tree and 14 Goldilocks gates in one opening request.
`lake exe akita-air-check` reproduces its 44,108-byte frame. This
example discloses all 512 rows and recomputes the Akita commitment.
The QROM bound retains an alternate disclosure with the same commitment
as a separate error. Production Akita certification and the Ix
application theorem remain open.

Run `lake exe akita-air-work-check` to reproduce the opt-in
[44,620-byte frame](docs/certiakita-sequential-qrom.md) with stronger
work checks on two draws. It adds the first quadratic opening message
to the public trace. Lean proves conditional grid recovery and accounts
for the four commitment layers separately. The same notes cover the
revised M22 WHIR opening bound.

The [paired first-fold verifier](docs/certiakita-paired-fold.md)
checks two responses to the same derived request. Its 97,215-byte
fixture omits the original grid but reveals intermediate values. Run
`scripts/check-akita-first-fold.sh --compact --verify CryptixTest/CertiAkita/vectors/paired_fold.bin`.
The standard QROM consistency reduction leaves the matrix-binding
probability explicit.

The [APQ2 client](docs/certiakita-apq2.md) binds a full 64-byte claim
digest and the commitment at every draw. Its 97,539-byte example has a
quantified Route D theorem with explicit matrix and cost premises.
The [signed-shell proof](docs/certiakita-shell.md) recovers one selected
block from two measurements and accounts for repeated challenges. It
uses a different challenge schedule. The full Ix relation and production
extraction proof remain open.

The [public path](docs/certiakita-shell-path.md) checks ordered frames,
balanced repacking and a terminal equality in one QROM experiment.

The [Ix aggregation-v7 comparison](docs/certiakita-v7-route-a.md)
binds the original claim and both proof bodies to a fixed-key reduction.
The [physical oracle certificate](docs/certiakita-physical.md) shares one
byte table across both Merkle backends, the batch challenger and APQ2.
The [five-draw certificate](docs/certiakita-prefix.md) bounds sampler
exhaustion and the transitions through ζ. It splits the remaining
opening probability into five disjoint events. The [recorded-history
proof](docs/certiakita-recorded.md) bounds three of these. Row
authentication, the matrix assumption and single-proof compression
remain open. The separate
[joint extraction proof](docs/certiakita-shell.md#joint-coordinates-and-the-repetition-budget)
quantifies the cost of recovering all blocks at a site.

The [weighted M22 WHIR proof](docs/certiakita-weighted-m22.md)
covers all five rounds and the eight terminal sum-check steps. It allows
adaptive points and targets, with a separate error for sparse weights
that disagree with a fixed policy. The first-tree privacy theorem
requires fixed openings and independent algebraic challenges and
retains the keyed salt distinguishing gap.

For Rust interoperability, the [fp128_dense quickstart test](CryptixTest/CertiAkita/RustQuickstart.lean)
reconstructs the commitment and first opening, replays the first fold draw,
and parses the full 68,826-byte Rust proof, including its terminal response.
Full upstream verification, binding and knowledge soundness remain open.
See the [proof map](docs/certiakita-plan.md), [Ix 0.7 routes](docs/certiakita-ix-0.7.md)
and [requirements for QROM certification](docs/certiakita-qrom.md).

The [Route A CPU benchmark](docs/certiakita-cpu-route.md) measures
actual fixed-C witness tapes and the AIR on a smaller fixture. See
the [Ix 0.6 handoff](docs/certiakita-ix-0.6-handoff.md) for the shared
verifier checks and direct fixed-C capacity limits.

The [optional CUDA benchmark](akita-gpu/README.md) generates complete
single-polynomial fp128 commitments and openings at 14, 20, 24, 26 and
28 variables. It checks proof bytes against the pinned Rust prover and
uses its stock verifier for both Keccak and BLAKE2b-512. The 20-variable
row uses the recursive catalog and exceeds 100,000 bytes.
CUDA accelerates the prover only and remains
outside the Lean proof and verifier dependencies.

The table binds its least significant bit first. In this small example
the eight entries are 1 through 8, and the claimed value at (2, 3, 4)
is 12 modulo 13.

```lean
import Cryptix.CertiAkita
open Cryptix.CertiAkita

def exampleOpening : Bool := Id.run do
  let seed := ByteArray.mk (Array.replicate 32 0)
  let some (p, oracle) := Shake.setup? 13 seed 1 4 10 | return false
  let f := fun i => Fin.ofNat 13 (i + 1)
  let cm := p.commit f
  let r : Point 13 := ⟨2, 3, [4]⟩
  let some proof := Wire.openBytes? p oracle f r | return false
  return Wire.verifyOpeningBytes p oracle cm r 12 proof

#guard exampleOpening
```

`Cryptix.CertiAkita.complete` gives the exact conditions under which honest
generation succeeds and its serialized proof verifies. The verifier
derives its own challenges. `Wire.verifyOpeningBytes_iff` proves that
accepted inputs are canonical encodings of accepted typed openings.
Build the library and run the known-answer and rejection tests with
`lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita`.

## CertiFRI Details (migrated from `certifri`)

A FRI polynomial commitment verifier in Lean 4, with a proof of soundness.
Only the verifier is certified. The prover is an ordinary Rust program.

The protocol is Plonky3's `TwoAdicFriPcs` at revision `3152b14a`, the revision
the Rust prover pins, with folding by two. The theorems are about the
commitment scheme and about the verifier of the STARK built on it, multi-stark
in its v5 protocol (`Cryptix/CertiFRI/Stark/`): see
[The multi-stark verifier](#the-multi-stark-verifier). The protocol is not
zero-knowledge.

The protocol ix ships, multi-stark v6, batches the opening claims with tensor weights
(`FriBatching::Tensor`), absorbs the extension degree, a modulus tag and the verifying-key digest
into its transcript, and works over the cubic extension of Goldilocks. The theorems of the first
sections below (`Fri.verify`, the v5 port) do not cover it: they batch by powers of one challenge
and are stated over the quadratic extension. The v6 verifiers (`Profile.verifyBytes`,
`Profile.verifyBytesPinned` and the compact verifiers of `CertiFriP3/`) and their byte-level
soundness theorems over the cubic extension are in
[Tensor-batched STARK soundness](#tensor-batched-stark-soundness-v6-ep1) and
[docs/verified-128-bit-stark-design.md](docs/verified-128-bit-stark-design.md); their statements
are locked under `Proofs/CertiFriProofs/Audit128/`.

## Status

- **The verifier** is `Fri.verify` in `CertiFri/Verifier.lean`: executable,
  generic over the two fields, the two commitment schemes and the challenger,
  with no dependency beyond the Lean toolchain.
- **It is proved sound** in the random-oracle model, up to the unique-decoding
  radius, with no hypothesis about Reed–Solomon codes
  (`Exec.soundness_uniqueDecoding` in
  `Proofs/CertiFriProofs/Exec/SoundnessUnconditional.lean`), and from that
  **knowledge-sound** (`Exec.knowledge_soundness`) and **binding**
  (`Exec.binding`). It is also **complete** (`Exec.completeness`): it accepts
  every proof that follows the protocol, for any hash functions and any
  challenger. All on `propext`, `Classical.choice` and `Quot.sound`, with no
  `sorry`. The security theorems are about the verifier with ideal primitives;
  see [What the theorems assume](#what-the-theorems-assume).
- **It accepts proofs made by Plonky3**: with the Goldilocks, BLAKE3 and
  challenger code of `CertiFriP3`, it accepts the opening proofs that Plonky3
  produces and derives the same challenges, and it rejects tampered ones
  (`CertiFriTest/P3/Fri.lean`). This is a test on a handful of proofs, not a
  theorem. BLAKE3 and the challenger of `CertiFriP3` are tested against
  Plonky3, not proved.
- **The field arithmetic is proved.** The Goldilocks code on machine words and
  its quadratic extension implement a field of `p ^ 2` elements, with the
  structure the theorems need (`P3.Goldilocks.starkModel`), so the theorems
  hold over Goldilocks with nothing assumed about the arithmetic. The same is
  proved for BabyBear with its quartic extension and for the scalar field of
  BN254; see [The fields](#the-fields).
- **The multi-stark verifier** (`Stark.verify`, `Stark.verifyBatch` in
  `CertiFri/Stark/`) is a port of the STARK verifier that runs on this
  commitment scheme, in multi-stark's v5 protocol. It accepts proofs made by
  multi-stark in that protocol and derives the same challenges (`CertiFriTest/Stark/MultiStark.lean`). **It is proved
  sound** in the random-oracle model (`Exec.Stark.soundness_verify_ud`,
  `Exec.Stark.soundness_verifyBatch_ud`): except with small probability, an
  accepted proof has committed columns that decode to base-field traces which
  satisfy every constraint on every row, and whose lookup messages are
  balanced. The theorems cover proofs of every trace height within stated size
  bounds. Over Goldilocks they are `P3.Goldilocks.soundness_verify` and
  `P3.Goldilocks.soundness_verifyBatch`; see
  [What is proved about it](#what-is-proved-about-it).
- **What remains** is listed in [TODO.md](TODO.md).
- **Tensor-batched STARKs over the cubic extension (multi-stark v6 and EP1)**
  are proved sound with incremental-sponge chaining (collision term
  `3 N ^ 2 / (2 |D|)`, independent of the number of shards). This holds both
  up to the unique-decoding radius and **beyond it, in the Johnson regime**,
  with per-query error `(3 / 4) / 2 ^ 128`. See
  [Tensor-batched STARK soundness](#tensor-batched-stark-soundness-v6-ep1).

## The verifier

```lean
Fri.verify inputMmcs friMmcs chal init params shape commitments points values proof : Bool
```

The claims are given by a public shape and two flat arrays. The shape lists,
for each commitment, the matrices under it: the log of the row count, the
width, and the number of opening points. `points` holds the opening points in
the order batch, matrix, point, and `values` the claimed evaluations in the
order batch, matrix, point, column. `Fri.verifyClaims` (`CertiFri/Pcs.lean`)
takes the claims nested the way Plonky3's `pcs.verify` does.

The verifier absorbs the commitments, the opening points and the claimed values
into the challenger, and then follows Plonky3's `verify_fri`. Plonky3 leaves the
first two to the caller; a Plonky3 prover matches by observing the commitments
and the points before `pcs.open`.

It rejects a proof with a folding round of arity other than two.

## What is proved

`Proofs/CertiFriProofs/Exec/` relates the executable verifier to a model
verifier, and `Proofs/CertiFriProofs/Theory/` proves the model sound.

**Refinement** (`Exec.run_model_of_accepts`). If `Fri.verify` accepts, the model
verifier accepts the corresponding transcript. It has three parts: the
arithmetic of one query (`Exec/Arith.lean`), the commitment checks and the
verdict (`Exec/Checks.lean`), and the transcript (`Exec/Transcript.lean`).

**Soundness** (`Exec.soundness`). Fix the parameters and the shape of the
claims. An adversary making at most `Q` oracle queries gets the executable
verifier to accept claims that fail with probability at most

    N * εmax + ((batches + 1) * (rounds + 2) + 3) * N * (N - 1) / (2 * |D|)

where `N` is `Q` plus the verifier's own queries, `εmax` bounds the error of
every round (divided by `2 ^ bits` where the round has a proof-of-work check),
and `D` is the digest type. "The claims fail" is about the functions that the
adversary's hash queries commit to under the commitments: at some height they
do not agree, on a `θ` fraction of the domain, with polynomials of the degree
bound that take the claimed values.

`Exec.soundness` takes two proximity hypotheses about Reed–Solomon codes, at
any agreement `θ`. `Exec.soundness_uniqueDecoding` proves both, for agreement
`θ = 1 - δ` with `2 * δ + ρ ≤ 1`, where `ρ = 2 ^ (-logBlowup)` is the rate:
every distance up to the unique-decoding radius. Its round errors are, with `n`
the log of the size of the first domain and `c = 2 ^ n * (δ * 2 ^ n + 1) + 1`,

- batching: `(number of claimed values) * c / |K|`,
- each folding round: `2 * c / |K| / 2 ^ commitPowBits`,
- queries: `(1 - δ) ^ numQueries / 2 ^ queryPowBits`,

for an extension field `K`, and `εmax` is their maximum.

For example, with blowup 4 the radius is `δ = 3/8`, so each query contributes
`log₂ (8/5) ≈ 0.68` bits: 100 queries give a query error of about `2 ^ -68`,
or `2 ^ -88` with 20 bits of proof of work. Over the quadratic extension of
Goldilocks (`|K| ≈ 2 ^ 128`), a trace of `2 ^ 20` rows (`n = 22`) with a
thousand claimed values has a batching error of about `2 ^ -75`, which is then
the largest of the three. These figures are arithmetic on the bound above, not
separate theorems.

**Knowledge soundness** (`Exec.knowledge_soundness`, `Exec/Extract.lean`).
`Exec.extractColumn` reads a polynomial for every committed column off the
commitments and the oracle query log, and nothing else: the function the hash
queries commit to under the commitment of the column's batch, decoded. The
probability that the verifier accepts while some claimed value is not the value
of the extracted polynomial at the opening point is at most the soundness
bound.

**Binding** (`Exec.binding`, `Exec/Binding.lean`). An adversary outputs two
statements with proofs, and both are verified. The probability that both are
accepted while they claim two different values for one column of the same
commitment at the same opening point is at most twice the soundness bound, with
the queries of both verifications counted.

Both need the extracted polynomial to be unique, which takes a margin inside
the radius: `2 * δ + ρ + 3 / n ≤ 1` at every level that has a claim, where `n`
is the size of that level's coset. The extracted polynomial has degree at most
the bound, one more than an honest polynomial. The extractor is a mathematical
choice read from the final log of the experiment: it is not computable as
defined, and its efficiency is not addressed.

**Completeness** (`Exec.completeness`, `Exec/Completeness.lean`). If the
statement is honest and the proof follows the protocol, `Fri.verify` returns
`true`. `Exec/Honest.lean` says what that means: behind the commitments are
polynomials of the allowed degree whose evaluations are the committed rows, the
claimed values are their values at the opening points, and, for the challenges
the verifier derives from the proof, each round commits to the fold of the
round before, the openings are the committed rows with Merkle paths that
verify, and the final polynomial is the last fold. `Merkle/Tree.lean` defines
the Merkle tree and proves that its openings verify. The hash functions and the
challenger are arbitrary: no random oracle is involved. Four conditions are
part of the statement: no opening point lies on the coset its matrix is
committed on; the proof-of-work witnesses pass; every field element has one
executable representation; the challenger returns indices of the first domain.

`Exec/HonestProver.lean` constructs such a proof: a prover, as a mathematical
function, that commits to each round after deriving the challenges of the
rounds before it. `Exec.completeness_honestProver`: for every honest statement
of a well-formed shape, the proof this prover builds is accepted, provided its
proof-of-work witness search succeeded.

The theory behind it:

| Module | Contents |
| --- | --- |
| `Theory/Basic` | Shared definitions: codewords, the fold, the proximity hypotheses, the query check. |
| `Theory/Domain` | Two-adic evaluation domains; query indices and domain points; cosets. |
| `Theory/Fold`, `Completeness` | Even and odd parts of a polynomial; honest codewords pass every query. |
| `Theory/Soundness`, `SoundnessCount` | Oracle-model soundness of the low-degree test, relative to the folding hypothesis. |
| `Theory/ProximityGap`, `StepMCA`, `Unconditional` | The proximity hypotheses proved by an elementary argument for `δ ≤ (1 - ρ) / (m + 1)` with `m` terms, and the low-degree test with no hypothesis under `4 * δ + ρ ≤ 1`. |
| `Theory/ProximityGap/UniqueDecoding`, `UniqueDecodingMCA` | The proximity hypotheses proved up to the unique-decoding radius `δ ≤ (1 - ρ) / 2`, for any number of terms: correlated agreement by the Berlekamp–Welch decoder with the challenge as an indeterminate, then the mutual form. |
| `Theory/Quotient`, `Pcs` | From the low-degree test to the evaluation claims. |
| `Theory/PcsRbr` | The whole check as one round-by-round sound protocol, with grinding. |
| `Theory/Oracle` | The random-oracle model: bad-event and collision bounds, Fiat–Shamir, Merkle binding and frozen trees against the query log. |
| `Theory/Compiled` | The model of the non-interactive protocol and its soundness. |
| `Theory/PcsRbr/Decode` | The polynomial a committed function decodes to, and that claims which hold are its evaluations. |
| `Theory/Compiled/TwoAttempts` | Soundness for two attempts on one oracle. |
| `Merkle/Tree` | The Merkle tree of a batch of matrices, and that the opening check accepts its openings. |
| `Exec` | The executable verifier refines the model; soundness of the executable verifier, with the proximity hypotheses and with them proved; knowledge soundness; binding; completeness. |

Also proved, about executable code: the Merkle opening check is binding up to a
hash collision (`CertiFri/Merkle.lean`), and Horner's rule computes the
evaluation of the final polynomial (`Proofs/CertiFriProofs/Poly.lean`).

### What the theorems assume

- **Ideal primitives.** The leaf hash, the compression function and the
  challenger are one random oracle. A row is hashed as the oracle's answer to
  the row of field elements it holds, and each challenge is the oracle's answer
  to everything the verifier has absorbed so far, in rounds
  (`Exec.freeChallenger`). The oracle answers the three kinds of query
  independently. Plonky3's BLAKE3 instantiation does not separate them: a leaf
  hash, a compression and a transcript hash are the same function on bytes.
- **Proximity gaps, beyond the unique-decoding radius only.** The theorems
  need two facts about Reed–Solomon codes, `CurveMCA` (batching the claims) and
  `StepMCA` (folding). Up to the unique-decoding radius, `2 * δ + ρ ≤ 1`, both
  are proved here and `Exec.soundness_uniqueDecoding` assumes nothing about
  the code. For a larger radius (towards the Johnson bound or capacity) they
  are hypotheses of `Exec.soundness`: arguments of the theorem, not axioms.
  The proved error is quadratic in the size of the domain.
- **The fields.** The two executable fields implement one mathematical field,
  every element of which is represented (`Exec.FieldModel`), the generator of
  the first domain is a primitive root of unity, and the coset shift is not
  zero (`Exec.WellFormed`). Both are proved for the Goldilocks code of
  `CertiFriP3` (`P3.Goldilocks.fieldModel`, `P3.Goldilocks.wellFormed`).
- **Merkle commitments with one path per query** (`merkleMmcs`).
- **A fixed shape.** The parameters and the shape of the claims are fixed
  before the adversary runs. The shape is not absorbed into the transcript.

### What they do not establish

- Anything about BLAKE3 or the challenger of `CertiFriP3`: that they are
  implemented correctly, or that they behave like a random oracle. The field
  arithmetic is proved ([The fields](#the-fields)).
- Soundness with Plonky3's pruned Merkle proofs as such. A pruned proof is
  unpacked and then checked by the certified Merkle check
  (`P3.prunedMmcs_accepts`), but the soundness theorem is stated for one path
  per query.
- For the FRI verifier alone, that a proof-of-work witness exists: its
  completeness theorem assumes the search succeeded, and it is stated for one
  Merkle path per query. The STARK-level completeness theorems
  (`verifyBytesPinned_complete_final`, `verifyBytes_complete_final`, see
  [the design document](docs/verified-128-bit-stark-design.md#completeness))
  search the candidates `0, …, W − 1`, bound the probability that the search
  fails, and open with Plonky3's pruned Merkle proofs.
- Anything about the Rust prover: the honest prover of every completeness
  theorem is a mathematical (noncomputable) definition.
- An efficient extractor, binding for two openings of different shapes, and
  knowledge soundness or binding for columns on cosets too small for the
  margin above.
- Zero knowledge of the proofs the verifiers accept. The v5 protocol is not
  zero-knowledge. For multi-stark's v6-zk mode the hiding verifier is sound
  (design document, G5), and `goldilocksExt3_ultraCompact400KBZk_hvzk` is
  honest-verifier zero knowledge of an algebraic model with the challenges as
  inputs; zero knowledge of the Fiat-Shamir proofs is not proved.
- That the verifier accepts exactly what Plonky3's accepts. The tests compare
  the two on a few proofs.
- The honest degree bound: an accepted claim is about a polynomial of degree at
  most the bound, one more than an honest polynomial has, and agreement is not
  asked at the claim's own opening point. The committed functions take values
  in the extension field.

## The multi-stark verifier

`CertiFri/Stark/` is a port of the verifier of
[multi-stark](https://github.com/argumentcomputer/multi-stark) at revision
`3515632`: a STARK for systems of several circuits connected by lookups, over
Plonky3's FRI. That revision was imported as the crate `multi-stark/` of this
repository; the crate has since gained the v6 and v6-zk protocols
(`ProtocolVersion` in `multi-stark/src/config.rs`), which the port does not
implement.

```lean
Stark.verify      inputMmcs friMmcs chal init sys claims proof : Bool   -- System::verify_multiple_claims
Stark.verifyBatch inputMmcs friMmcs chal init sys batch        : Bool   -- System::verify_batch
```

`sys` is the verifying key: for each circuit its constraint graph, its lookups
and its widths, the commitment to the fixed traces, and the parameters. The
verifier checks the shape of the proof, derives the lookup challenges, the
constraint challenge and the out-of-domain point with the challenger, checks
the opened values with `Fri.verifyFrom` (the FRI verifier above, started from
the challenger state the STARK transcript reaches, as Plonky3's `pcs.verify`
is), and evaluates the constraints of every active circuit, the logUp
constraints among them, on the opened values.

| File | Content |
| --- | --- |
| `Stark/Graph.lean` | Constraint graphs and their evaluation |
| `Stark/Logup.lean` | The values of the lookup constraints, in coordinates of the extension |
| `Stark/System.lean` | Systems, proofs, batch preambles |
| `Stark/Verifier.lean` | The shape check, the transcript, the opening claims, the constraint check, `verify`, `verifyBatch` |

### What is proved about it

The theorems are in `Proofs/CertiFriProofs/Exec/Stark/`, over the algebra in
`Proofs/CertiFriProofs/Theory/Stark/`. All are on `propext`, `Classical.choice`
and `Quot.sound`, with no `sorry`.

**The experiment.** The system (the verifying key) is fixed. An adversary with
`Q` queries to a random oracle outputs public claims and a proof, or a batch.
Then the queries of the verification are made. One oracle answers the
challenge queries of the Fiat–Shamir chains and the hash queries of the Merkle
trees.

**Soundness** (`soundness_verify_ud`, `soundness_verifyBatch_ud` in
`Unconditional.lean`). Let `δ ≥ 0` with `2 * δ + 2 ^ (-logBlowup) < 1`. The
probability of the following event is at most
`N * starkErr + ((S + 1) * r + 3) * N * (N - 1) / (2 * |D|)`: some answer
function that agrees with the final log makes the verifier accept a proof
within the size bounds (`Covered`), and some constraint value of some active circuit (a zero of its graph,
or a lookup constraint) is not zero on some row of its trace domain. The
constraint values are those of the polynomials that the committed columns
decode to, at agreement `1 - δ`, against the log; they are functions of the
commitments and the oracle queries alone.

`N` is the number of oracle queries of the experiment, `S` the bound on the
number of shards, `r` the largest number of rounds of a chain and `|D|` the
number of digests. `starkErr` is the largest error of a round:

| Round | Error |
| --- | --- |
| lookup challenge `β` | `2 * itemBound / \|K\|` |
| lookup challenge `γ` | `2 * itemBound * lenBound / \|K\|` |
| constraint challenge `α` | `(constraintBound - 1) / \|K\|` |
| out-of-domain point `ζ` | `(zetaBound + cosetBound) / \|K\|` |
| opening proof, batching | `valueBound * c / \|K\|` |
| opening proof, each folding round | `2 * c / \|K\| / 2 ^ commitPowBits` |
| opening proof, queries | `(1 - δ) ^ numQueries / 2 ^ queryPowBits` |

Here `c = 2 ^ n * (δ * 2 ^ n + 1) + 1` with `n = maxLogDegree + logBlowup`;
`itemBound` bounds the number of lookup messages and `lenBound` their length,
`constraintBound` is the largest number of constraint values of a circuit,
`zetaBound` the degree of the polynomial checked at `ζ`, `cosetBound` the
number of points `ζ` at which an opening point falls in a committed coset, and
`valueBound` the number of opened values.

The columns are decoded with no slack (`decodeT` in
`Theory/PcsRbr/DecodeTight.lean`): inside the unique-decoding radius, which is
what `2 * δ + 2 ^ (-logBlowup) < 1` says, a word has at most one polynomial at
agreement `1 - δ`, whatever the height of the trace. The opening proof only
guarantees agreement away from an opening point that lies in the committed
coset; the `cosetBound` term pays for the points `ζ` where that can happen.

**What the conclusion means** (`Meaning.lean`, `Lookups.lean`,
`Theory/Stark/BalanceInt.lean`).

- If the zeros of a circuit read only the fixed and the main traces
  (`Circuit.ZerosPlain`), every one of them holds on every row, on the values
  of the decoded fixed and main columns (`zeros_of_not_constraintFail`). These
  columns have base-field coefficients (`coeff_shardCols_mem_base`).
- If the lookups of every circuit read only the fixed and the main traces
  (`Circuit.LookupsPlain`; the zeros may read anything), the lookup messages of
  an accepted proof are balanced (`soundness_verify_lookups_ud`,
  `soundness_verifyBatch_lookups_ud`, with the same bound): the public claims,
  what every circuit sends on every row of its trace, and the messages of a
  batch are such that, for every fingerprint polynomial `Σ m_i X^i` (a message
  up to trailing zeros), the multiplicities of the messages with that
  polynomial add up to zero in the field. multi-stark compiles the lookups of a
  circuit first and without the lookup trace, so its systems meet the condition
  once public values are kept out of lookups.
- Balanced in the field is balanced over the integers when the multiplicities
  are integers whose absolute values add up to less than the characteristic
  (`balanced_int_of_balanced`); for multiplicities `1` and `-1`, the multiset
  of the fingerprint polynomials of the sent messages is then that of the
  received ones (`map_fpPoly_eq_of_balanced`), which is the multiset of
  messages up to trailing zeros. That the multiplicities of a circuit are such
  integers is not proved here. Exact cancellation of messages of different
  lengths that agree up to trailing zeros needs an injectivity argument about
  the message encoding (for instance, a fixed arity per channel), which a
  consumer supplies for its own system; Ix's Aiur keys do not have fixed-arity
  channels.

**On the way.** The state function of the protocol and its round-by-round
soundness (`rbrSound_sdoomed` in `State.lean`); the injectivity of the
transcript encoding of both entry points (`Encode.lean`); the round-by-round
soundness of the opening protocol for every supported shape, with one error
bound (`PcsSound.lean`); the refinement of the executable checks
(`Arith.lean`, `Run.lean`).

### What these theorems assume

- **The random-oracle model with ideal primitives**, as for the commitment
  scheme. The challenger is idealised (`uChallenger`): the field challenge, the
  proof-of-work bits and the query indices of a round are independent parts of
  one uniform answer of the oracle to everything absorbed so far. Merkle trees
  hash with the same oracle.
- **`StarkModel`**: the executable fields implement a field, with the
  extension basis and coordinates the verifier uses, and compatible two-adic
  generators that are primitive roots. These laws are proved for the
  Goldilocks code of `CertiFriP3` (`P3.Goldilocks.starkModel`), and the four
  theorems are restated over Goldilocks without this assumption
  (`Proofs/CertiFriProofs/P3/GoldilocksSoundness.lean`).
- **A system fixed before the adversary runs.** The transcript absorbs the
  sizes of the circuits, not their constraint graphs.
- **A well-formed system**: a circuit without a fixed trace has fixed-trace
  width zero (`System.FixedOk`), no fixed trace is taller than the largest
  trace the system supports (`System.HeightOk`), and that largest trace exists
  in the field.
- **`Covered`**, the only condition on the proof the event is about: the
  numbers of shards, public claims and messages, and their lengths, are within
  bounds. The bounds enter the errors, and all sizes are below the
  characteristic. There is no condition on the shape of the proof or on the
  heights of its traces: what the theorems need of them follows from
  acceptance.
- For the meaning of the conclusion: `Circuit.ZerosPlain` or
  `Circuit.LookupsPlain` as above, and a characteristic other than two.

### What they do not establish

- What the constraints mean for a particular system, and any policy on claims
  and messages (ix's `validate_preamble` is not part of multi-stark and not
  modelled). "Balanced" is in the field: multiplicities are field elements, and
  two messages that differ by trailing zeros are the same message.
- Anything about proofs that are not covered: more shards, claims or messages
  than the bounds.
- End-to-end completeness of the shipped hiding prover. The modeled transparent
  prover has completeness theorems for bincode batches and both compact
  readings. The modeled hiding bincode single prover has a conditional bound
  on rejection. Its grinding term is bounded for each salt table. Its
  per-circuit layout and AIR/quotient obligations remain open for the shipped
  hiding compact proof. See [the completeness results](docs/verified-128-bit-stark-design.md#completeness).
  Equivalence to Rust prover output remains a separate obligation.
- The exact degree: a decoded column has degree at most `2 ^ k`, one more than
  an honest column of a trace of `2 ^ k` rows.
- The Plonky3 instantiation, as for the commitment scheme.

## Tensor-batched STARK soundness (v6, EP1)

These results are over `GoldilocksExt3` (`Fp3Model`, `|K| = p ^ 3`). All of them
use only `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. They are
locked by `#guard_msgs` in `Proofs/CertiFriProofs/Audit128.lean`.

- **Tensor PCS, unconditional over full Goldilocks.** These theorems discharge
  `BatchedLineListCA` from `curveListCA_fp3`, so they carry no proximity
  hypothesis:
  - `P3.GoldilocksExt3.rbrSound_pcsTensor_johnson_v6_full` (`θ = 71 / 128`) and
    `..._v6_569_1024_full`;
  - `rbrSound_pcsTensorMulti_compact400KBBalanced_full` (`θ = 77 / 256`) and
    `..._ultraCompact400KBZk_full` (`θ = 37 / 128`).

  The round error is `(3 / 4) / 2 ^ 128`. They hold for every shape with
  `kCol + kOpen ≤ 32` and `logMaxHeight ≤ 32`, a domain that includes IxVM's
  shapes. The executable verifier enforces this domain at runtime:
  `checkAfterChallengesTensor` checks `tensorCapOk` (`CertiFri/Stark/Verifier.lean`).
- **Sponge chaining (`c = 3 / 2`).** In `Exec/Stark/SoundnessTensorSponge.lean`,
  binary and multi-arity, unpruned and pruned MMCS, single proof and batch.
  The collision term is `3 N ^ 2 / (2 |D|)`, independent of `B.shards` and
  `maxRounds`.
- **Johnson-regime STARK soundness (DEEP-ALI, Lemmas A–E).** This applies
  beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`) and needs no
  `StrictMargin`. The construction:
  1. All claims at one height are explained by one decoder on one agreement
     set (`Exec.Stark.exists_decoder_of_not_claimsFail`, `decodeOnSet_eq`).
  2. Each circuit's interleaved Johnson ball has at most `L` tuples
     (`exists_ballFinset`).
  3. The constraint and out-of-domain rounds are quantified over that ball
     (`ConstraintFailJ`, `ZetaFailJ`).

  The resulting state functions are `sdoomedTensorJL` and
  `sdoomedTensorMultiJL`. Their round error `roundErrJ` carries the Johnson
  factor `L` only, independently of the number of circuits, heights and
  shards. The generic theorems are
  `soundness_verify{,Batch}Tensor{,MultiArity}PrunedSpongeJ`.
  The concrete instances are in `P3/GoldilocksExt3JohnsonStark.lean`:
  - `soundness_verifyBatchTensorPrunedSpongeJ_v6_569` (`L = 5`);
  - its `BLAKE2b-512` corollary `..._digest64`, which is literally
    `≤ N / 2 ^ 128`;
  - `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced`
    (`L = 8`) and `..._ultraCompact400KBZk` (`L = 10`).

  Each instance holds for any number of shards. It assumes explicit
  system-size bounds (`L · constraintBound` and `L · zetaBound + cosetBound`
  below `≈ 2 ^ 63.6`) and `lb ≥ 1`.

  What it concludes: every active circuit of every shard of an accepted batch
  has a tuple in its Johnson ball (polynomials of the committed degree that
  agree with the committed columns on a `θ`-fraction of the coset) that
  satisfies all of its constraints.

  **For this verifier no lookup-balance claim is made in the Johnson regime.** LogUp items
  range over all circuits and shards, so a list-decoding union bound would cost
  `L ^ (#circuits · S)`. The verifiers of the design document get lookup balance in the Johnson
  regime another way: the pinned verifier (`Profile.verifyBytesPinned`) fixes the stage-1
  columns at an out-of-domain point before the lookup challenges, which proves balance at
  `L = 5`, `θ = 569 / 1024` (and at the 8-ary presets), and the unpinned verifier proves it for
  one shard.

## The fields

The theorems hold for any executable fields that implement a mathematical
field with the structure the verifier uses (`FieldModel`, `StarkModel`). For
the fields of `CertiFriP3` this is proved, in `Proofs/CertiFriProofs/P3/`.

| Field | Code | Model |
| --- | --- | --- |
| Goldilocks, `p = 2^64 - 2^32 + 1` | `Goldilocks.lean`, on 64-bit words | `ZMod p` |
| its quadratic extension | `GoldilocksExt.lean` | `(ZMod p)[X] / (X^2 - 7)`, `p ^ 2` elements |
| BabyBear, `p = 2^31 - 2^27 + 1` | `BabyBear.lean`, on natural numbers | `ZMod p` |
| its quartic extension | `Quartic.lean` | `(ZMod p)[X] / (X^4 - 11)`, `p ^ 4` elements |
| the scalar field of BN254 | `Bn254.lean`, on natural numbers | `ZMod r` |

For each of them:

- **The order is prime** (`Primes.lean`), by Lucas's test on a factorisation
  of `p - 1`, with the modular powers evaluated by Lean's kernel. For BN254
  the two large prime factors of `r - 1` have their own certificates.
- **Each operation of the code is the field operation.** For Goldilocks this
  is a proof about machine words (`GoldilocksWord.lean`): sums and differences
  with one correction, the product through a 128-bit value reduced with
  `2^64 = 2^32 - 1` and `2^96 = -1` modulo `p`, and the inverse by the extended
  Euclidean algorithm. BabyBear and BN254 share one implementation on natural
  numbers (`CertiFriP3/PrimeField.lean`, proved in `FpLaws.lean`), whose
  inverse is a power, by Fermat's little theorem.
- **The extension is a field**: `X^2 - 7` is irreducible over Goldilocks and
  `X^4 - 11` over BabyBear (`Binomial.lean`, `Primes.lean`), and the code of
  the extension computes in the quotient (`GoldilocksModel.lean`,
  `QuarticLaws.lean`), inverses included.
- **The generators of the two-adic subgroups are primitive roots of unity**
  of their orders: each entry of Plonky3's table is the square of the next,
  checked by evaluating the code, and the entry of order two is `-1`.

The results are `P3.Goldilocks.starkModel` and `P3.BabyBear.starkModel`, the
models the theorems assume, and `P3.Bn254.refines` with
`P3.Bn254.isPrimitiveRoot_twoAdicGenerator`. A new field needs three facts
(`PrimeRep`, `TwoAdicRep`, `BinomialRep` in `PrimeRep.lean` and `Model.lean`),
from which `P3.starkModel` builds the model.

Not proved: the encodings of field elements as bytes, which the hashers and
the challenger use. BabyBear has no hasher and no challenger in this
repository, so no verifier runs over it end to end; the scalar field of BN254
is there for the field alone.

## Tests

They run as part of the build: a failing `#guard` fails the build.

- `CertiFriTest/Fri.lean`: an honest prover over the field with 97 elements,
  written as test code, with a toy hasher and a toy challenger. The verifier
  accepts its proofs and rejects tampered ones.
- `CertiFriTest/P3/Fri.lean`: the verifier on four opening proofs made by
  Plonky3 (`CertiFriTest/vectors/fri`, a Rust program that also checks each
  proof with Plonky3's verifier). Each is accepted with one Merkle path per
  query and with Plonky3's pruned proofs, the derived challenges equal
  Plonky3's, and tampered values, points, final polynomials, sibling values,
  opened entries, witnesses and parameters are rejected.
- `CertiFriTest/P3/`: Goldilocks, its quadratic extension, BLAKE3, the Merkle
  hashers, the challenger and the pruned Merkle proofs against values computed
  by Plonky3. BabyBear, its quartic extension and the scalar field of BN254
  against natural-number arithmetic and against values computed by Plonky3 at
  revision `3152b14a` (`CertiFriTest/vectors/fields`).
- `CertiFriTest/Merkle.lean`: the Merkle tree layout against openings produced
  by Plonky3.
- `CertiFriTest/Stark/MultiStark.lean`: `Stark.verify` on three proofs and
  `Stark.verifyBatch` on a batch of two shards, all made by multi-stark at
  revision `3515632` in its v5 configuration, `GoldilocksBlake3Config`
  (`CertiFriTest/vectors/stark`, a Rust program that
  also checks each proof with multi-stark's verifier). Between them the
  systems have circuits of different heights, fixed traces, an inactive
  circuit with and without a fixed trace, lookups in groups, extension
  constraints and quotients of up to four chunks. Each proof is accepted, the
  derived challenges equal multi-stark's, and changed opened values,
  accumulators, commitments, bitmaps, claims, messages, constraints and
  parameters are rejected. `CertiFriTest/Stark/Arith.lean` checks the
  coordinate arithmetic of the lookup constraints.

The JSON format of the vectors is this repository's own. Decoding the bytes a
Plonky3 prover serializes is not written.

## Benchmark

```sh
(cd CryptixTest/CertiFRI/vectors/fri && cargo run --release -- --bench /tmp/bench 200)  # Plonky3's verifier
lake exe cryptix-bench /tmp/bench/bench-16.json 50                                        # this verifier, compiled
```

Both verify the same proofs (blowup 4, 100 queries, 16 bits of grinding), on
one thread, without the time to decode the proof. On the machine these were
last run on (AMD Ryzen 7 8845HS), per verification:

| First domain | Plonky3 | This verifier, one path per query | This verifier, pruned proofs |
| --- | --- | --- | --- |
| `2^12` | 1.3 ms | 3.9 ms | 4.9 ms |
| `2^16` | 2.2 ms | 5.8 ms | 8.0 ms |
| `2^20` | 3.2 ms | 7.4 ms | 10.3 ms |

Plonky3 verifies pruned proofs, so the last column is the like-for-like one.
More than half of this verifier's time with one path per query is the
arithmetic of the queries, which inverts one extension-field element per
claimed value; Plonky3 inverts one per opening point, in a batch.

## Layout

| Path | Contents |
| --- | --- |
| `CertiFri/` | The certified FRI verifier, and the port of the multi-stark verifier (`Stark/`). No dependency beyond the Lean toolchain. Proofs that need only core Lean sit next to the code. |
| `CertiFriP3/` | The Plonky3 instantiation: the fields (Goldilocks, BabyBear, the scalar field of BN254, and extensions), BLAKE3, the challenger, pruned Merkle proofs. The fields are proved in `Proofs/CertiFriProofs/P3/`; the rest is tested. |
| `CertiFriTest/` | Executable checks against reference code and against Plonky3, and the generators of their vectors. |
| `Proofs/` | A separate Lake package that depends on Mathlib and on `CertiFri`: the security theory, and the refinement of the executable verifier to it. |
| `multi-stark/` | The Rust crate multi-stark, prover and verifier, with its CPU and CUDA backends: revision `3515632` of `argumentcomputer/multi-stark`, imported with its history, and since extended with the v6 and v6-zk protocols. Its license files are in the directory. The STARK test vectors are made with its v5 configuration. |
| `plonky3/` | Submodule: Plonky3 at `3152b14a`, the revision multi-stark builds on. The generator of the field vectors (`CertiFriTest/vectors/fields`) builds from it. |

Mathlib is confined to `Proofs/` so that a project can depend on the verifier
without inheriting it.

`CertiFri/Schedule.lean` and `CertiFri/Shape.lean` derive a folding schedule
from the claims, as later Plonky3 revisions do, and prove two properties of it.
The verifier does not use them: at revision `3152b14a` the arities are read
from the proof, and the verifier requires each to be two.

## Build

```sh
lake build --wfail                 # the verifier, the Plonky3 instantiation, the tests
(cd Proofs && lake build --wfail)  # the proofs; fetches Mathlib on first use
```

`--wfail` turns warnings into errors, so a `sorry` fails the build.
The two `lean-toolchain` files must name the same toolchain.
