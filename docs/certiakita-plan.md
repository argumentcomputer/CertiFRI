# CertiAkita implementation and verification plan

The [Ix 0.7 integration plan](certiakita-ix-0.7.md) covers direct
transparent proving, the M20/M22 one-hop WHIR blinding experiment,
the native AIR and GKR reduction to Akita, the BLAKE2b-512 transcript,
the proof budget and the IxCC verifier.

Implement [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983)
as a library in Cryptix. The 179-page download `2026-1983.pdf` and
`akita_paper.pdf` in the Akita checkout compared byte-for-byte equal
on 2026-12-30. Both have SHA-256
`f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5`.
The PDFs are untracked in that checkout. The digest identifies the paper
independently of the Rust revision.

## Implementation status and proof map

The [quadratic track](certiakita-quadratic.md) records the separate
fp128² transcript and fold sampler, exact stage error, one-layer GKR
reduction and byte budget. An [opt-in indexed version](certiakita-gkr-v2.md)
now proves an all-layer reduction and an adaptive bound for a public
32-group verifier. Its candidate parameters do not modify the
reference profile or the pinned Rust catalog.

The [committed multiplication trace](certiakita-committed-air.md)
links the GKR leaf to 14 gate equations, then batches all 32 columns
into one quadratic evaluation of the original committed table.
The reference opening reveals the 512 rows and recomputes the commitment.
The [sequential verifier](certiakita-sequential-qrom.md) checks the
first quadratic opening message and both carrier identities on this
grid. The [paired fold](certiakita-paired-fold.md) checks bounded
responses on transmitted B inputs and D partials. The compact profile
has a conditional standard QROM consistency bound. Remaining work
includes the production schedule, successor authentication, terminal
verification and knowledge extraction at the derived point.

The first executable profile now runs through Fig. 7 for one packing
fold and its full-disclosure terminal. All of its proofs live in the
Mathlib-free library. A setup, a commitment and an opening can be run
with the [Lean example in the README](../README.md#certiakita).

The shape uses a full-field input with `2^(vars+2)` values. Index the
table by `4*block + 2*position + coefficient`. The point follows that
order from the low bit upward. The trusted setup fixes `vars`, the
modulus, the seed, the terminal coefficient cap and the nonce budget.
In `Shake.setup? 13 seed 1 4 10`, these select arithmetic modulo 13,
two source blocks, a terminal bound of four and ten available nonces.
All dimensions and the modulus are local inputs to setup. Use a prime
modulus for the field interpretation. Setup checks the seed length,
minimum modulus and nonzero budget. It does not check primality.

The following results are exported by [Cryptix.CertiAkita](../Cryptix/CertiAkita.lean).

| Component | Kernel-checked result |
| --- | --- |
| Setup and coefficients | `Shake.setupPrefix_agree`, `Shake.setup_covers` and `drive_fits` establish shared setup prefixes, gadget capacities and matching transcript dimensions. |
| Commitment and fold | `Gadget.decode_base4`, `Gadget.decode_binary`, `Source.eval_eq`, `Params.carrier` and `Params.consistency` connect the input MLE, partials, images and folded response. |
| Successor table | `Layout.get_base4`, `Layout.get_binary`, `Layout.encode_past`, `Layout.encode_range` and `Layout.encode_binary` cover addressing, padding and digit predicates. |
| Ring and scalar equations | `R.scan_eq` proves the quotient identity. `Params.row_correct` proves all nine rows on the honest witness, including scalar evaluation. `Params.batch_linear` and `Linear.eval_columns` justify the verifier's direct evaluation of their combined row. |
| Sum-checks and terminal | `Params.range_complete`, `Params.fused_complete` and `Terminal.verify_prove_iff` link both compressed sum-checks to the terminal MLE. `Terminal.verify_iff` exposes all three equations and bounds on arbitrary inputs. |
| Interactive verification | `Params.verify_prove_iff` characterizes honest verification. `Params.value_unique` fixes the messages, commitment, point and tape. It requires no zero divisors and nonzero scalar weight and Stage 2 coordinates. Its conclusion does not compare different proofs. |
| Transcript | `Params.replay_prove` equates verifier and prover draws and terminal input state. `Params.open_success_iff` characterizes which attempts can succeed. `Params.open_correct` proves successful typed generation verifies. |
| Byte interface | `Wire.decode_encode_commitment`, `Wire.encode_decode_commitment`, `Wire.decode_encode_opening` and `Wire.encode_decode_opening` establish both directions. `Wire.openBytes_success` proves serialization introduces no new abort. |
| Assembled PCS | `Cryptix.CertiAkita.complete` shows that for matching setup and point, successful byte generation with acceptance at the true evaluation is equivalent to successful field sampling and existence of a permitted nonce meeting the terminal response cap. |

The concrete transcript uses the domain prefix
`Cryptix.CertiAkita/local/SHAKE256/v1/`. Setup expansion is indexed.
The root nonce is zero, with one signed monomial per block. The terminal
draws a fresh tuple for each attempted nonce. The verifier uses the same
trusted parameters as the prover and rejects a nonce outside the budget.
The local noninteractive encoding puts the fixed-width little-endian
nonce before the raw proof. The latter contains the opening payload,
terminal images, Stage 1 messages and mapped claim, Stage 2 messages and
witness claim, then all terminal partials and the two response elements.
The parser checks the size before decoding and rejects noncanonical
scalar representatives. No serialized challenge or schedule is accepted.

### Interactive extraction

The [one-fold result](certiakita-qrom.md#the-one-fold-interactive-result)
uses four executable-library modules and a separate Mathlib proof package.

| Component | Kernel-checked result |
| --- | --- |
| [TerminalExtract](../Cryptix/CertiAkita/TerminalExtract.lean) | Accepted neighboring sign challenges with common images and partials reconstruct the terminal table and its evaluation. An invertible determinant implies response uniqueness. |
| [FusedTree](../Cryptix/CertiAkita/FusedTree.lean) | A complete Boolean tree with shared message prefixes forces a selected row through the actual fused checks. |
| [FoldRows](../Cryptix/CertiAkita/FoldRows.lean) | On a fixed table with checked canonical paths and bounds, testing the nine scalar rows at four points recovers the ring equations. |
| [FoldExtract](../Cryptix/CertiAkita/FoldExtract.lean) | A chain of neighboring responses with matching paths yields a weak opening. The two recomputed payloads and the MLE of the decoded grid match the original statement. |
| [CryptixProofs.CertiAkita](../Proofs/CryptixProofs/CertiAkita.lean) | The recorded quantum experiment composes the above results on ordinary interactive proof bytes. The proof keeps the costs of measurement and incompatibility explicit. |

### Noninteractive QROM components

The [recording theorem](certiakita-qrom.md#the-noninteractive-reference-verifier)
relates reference byte acceptance to the compressed database game.
The [linked successor theorem](certiakita-qrom.md#the-linked-successor-theorem)
reconstructs both comparisons from the recorded prefix. A missing weak
opening or two distinct certified tables for the same terminal images
remain explicit events. The branch theorem also charges canonical
gadget paths and response bounds. The cap-one example proves uniqueness
for its particular terminal row.
The [adaptive terminal proofs](certiakita-qrom.md#adaptive-terminal-extraction)
now include a direct checked solver and an optional repeated packet.
The packet bounds the missing-opening term at 264 slots. The original
single-word estimate remains above one at the general half-support bound.
The [column experiment](certiakita-qrom.md#the-fp128-column-check)
proves a numerical bound for three scalar requests. The production
schedule, table binding and extractor still need a common theorem.

The [public root certificate](certiakita-root.md) adds independent
native responses on shared paths. Lean proves weak-opening existence
and bounds failure of the executable pair search separately. This gives
a public reference for testing extraction. Anyone can read the source
from an honest covered packet. The original tagged verifier has its
own bound with residual path and support terms.

### Recursion, general algebra and Rust replay

The [public-coin recursion](../Cryptix/CertiAkita/Recursion.lean) commits
to each padded successor table. Its depth is fixed before proving.
`Recursion.verify_prove_iff` and `Recursion.honest_reachable` cover
arbitrary depth in the dimension-two packing model. The two-fold test
changes the value, point shape, successor commitment and proof messages.
The upstream schedule changes dimensions and fold types along the way.

| Component | Checked scope |
| --- | --- |
| General arithmetic | `Gadget.decode_balanced`, `Poly.pair_mul`, `Poly.eval_mul` and `Poly.scan_eq` cover even radices, the dimension-two specialization, quotient lifting and matrix actions at general dimensions and ranks. `Poly.Packed.row_correct` connects carry-free integer products to the direct action. |
| Pinned fp128 root | `Fp128.commit_direct` and `Fp128.opening_direct` give the direct matrix specifications of the executable code. `Fp128.scalar_recomposed`, `Fp128.carrier_digits` and `Fp128.inner_digits` relate the packed response to the same opening and commitment digits. |
| Wire and transcript | `Fp128.readScalar?_iff` characterizes canonical scalar reads. `Fp128.Wire.parse_valid` and `Rice.canonical` cover the bounded terminal stream. `Fp128.rootDraw_valid` proves the nonce bounds, work check and state transition. `Fp128.rootChallenges_valid` links the first draw to eight valid sparse challenges with exact re-encoding. |

The [Rust fixture](../CryptixTest/CertiAkita/RustQuickstart.lean) tests
the 14-variable dense row. Lean derives the public setup, recomputes the
471-byte committed group and its digest, and compares the first 256
opening bytes. It replays the v8 Spongefish session through the first
work check and 128 challenge bytes. It checks all 617 wire boundaries,
the 16,384 signed terminal coordinates and their squared norm. The
fixture's proof digest only detects changes to the file. The remaining
transcript, successor checks, sum-checks and terminal equations still
need to be linked to actual verifier acceptance. No parameter security,
probabilistic completeness or knowledge-soundness claim follows.

## Delivery order

1. Establish executable arithmetic, multilinear evaluation and the direct
   terminal, with kernel proofs for all three terminal checks. Start with
   the nontrivial ring `(ℤ/qℤ)[X]/(X²+1)` to exercise signs and quotients.
   Use Lean's `Fin q` and its core commutative ring instance to prove identities
   for any nonzero modulus. Field protocols additionally require prime q.
2. Implement the singleton packing fold described below. Work from a public
   setup stream and interactive challenges, and test each intermediate value
   before testing an opening from commitment through the terminal. Include
   compressed commitments, quotient columns and both sum-checks.
3. Prove the link from the executable checks to the stated relations. Track
   exactly which honest-prover hypotheses remain and test failure paths.
   An arithmetic example uses small parameters for testing only. It cannot
   be advertised as an admissible production schedule.
4. Generalize dimensions and schedules, add transcript and wire replay, then
   establish correspondence on versioned Rust fixtures. Track algebraic
   correctness, interactive soundness under the paper's assumptions and
   Fiat–Shamir security as separate claims. Document the assumptions and
   scope of each theorem in the module that exports it.

## Paper protocol and proof obligations

Use Fig. 7 (§9.5) for the PCS interface, Fig. 4 for message order, Fig. 5 for
the algebraic relation and Fig. 6 for its reduction. Keep a public statement,
private prover state, transmitted messages and verifier-derived challenges
separate. The first integration target is one polynomial and one point,
identity projection, one outer slice, no setup offload, one packing fold and a
full-disclosure trace terminal. Choose extension degree `k = 1`, `dcar = dA`,
coefficient bounds and a common range base of four. This removes the tensor
prefix and makes the challenge embedding the identity (§§3.1, 5.2–5.3).
Even this root needs both two-stage compression paths and quotient lifting
under §9.3 F1–F3. Raw maps are independently testable intermediate steps.

1. **Prove the terminal first (§8.2).** Take the preceding fold's bound
   images `tᵢ = Aterm sᵢ`, point and value as inputs. Compute position weights
   `a`, block weights `χ` and the packing functional `T` from the point.
   For `k = 1`, `T` is the coefficient dot product with packing equality weights.
   Fix all `eᵢ = aᵀ G sᵢ` before the nonce and challenges, then reveal
   `z = ∑ᵢ cᵢ sᵢ`. Check the encoding and bound on the centered response and
   all of `Aterm z = ∑ᵢ cᵢ tᵢ`, `∑ᵢ cᵢ eᵢ = aᵀ G z` and
   `θ ∑ᵢ χᵢ T(eᵢ) = vtensor` (128–130). Here `θ = 1` and `vtensor` is the
   incoming value. Prove the first two by linearity and the third by
   factoring the Boolean MLE. Acceptance should imply each checked equation
   and bound for arbitrary proof inputs. This result needs authenticated
   images from the predecessor to serve as the last stage of the PCS.
2. **Build Setup and Commit (§§3.3, 4.3–4.6, Fig. 3).** Derive each
   row-major matrix as a prefix view of the same coefficient stream (34–36).
   In `Fq[X]/(X^d+1)`, prove the sign on wraparound, balanced decomposition
   and recomposition with the asymmetric lift of §3.3, and packing inverses.
   Pad the final block with zeros and keep exactly the actual blocks in
   commitments and challenge counts. Prove (42) and honest decoding to the
   padded grid. A general opening need not certify the last block's padding.
   Map source digits through A, decompose each image, apply B to their
   concatenation and compress the stack through F₁ and F₂. Each compression
   step negates the binary digits of the residue of `−x` and stores digit
   planes in order (App. L.1). Return the frozen shape and payload separately
   from the private blocks and digits. Prove each recomposition and image row.
3. **Open and fold (§5).** Absorb setup identity, schedule digest, handles,
   points, projections and values. Bind (57)'s partials with D and H₁,H₂
   before drawing challenges. A singleton has weight one. Retry the whole
   challenge tuple together under the scheduled nonce limit. Prove (59),
   (61), (63–64) and (73–74) for an encodable response. Assemble the
   successor digits in (75–76) order, including native-dimension quotient
   digits and the alignment zeros of App. L.2. Show they satisfy every
   family in Fig. 5, including the scalar row with no quotient. The final
   fold sends the successor's inner images before any ring-check challenges.
4. **Reduce and link (§§6–8).** Prove the lift (111–115) separately for
   each native dimension. Draw α, τ₀ and τ₁ in order. Prove the Stage 1
   range identity (79–80) with a single equality-factored sum-check for
   base four. Interpolate the table `s(x) = w(x)(w(x)+1)` formed on Boolean
   points. Its value off the cube can differ from `w̃(r)(w̃(r)+1)`. Draw
   ζbin then γ. Prove the cubic Stage 2 identity (125), including the
   restricted binary positions, using the direct setup scan (126).
   Verify round degree, endpoint sums, final evaluations and exact round
   counts. Prove that the forwarded claim is the MLE of the committed
   successor at the final Stage 2 point, and pass it to the terminal.
5. **Compose correctness (§10.2).** For admitted shapes and consistent
   challenge replay, prove that honest commitment followed by a successful
   opening verifies at the actual MLE. Separately prove the precise failure
   cases for the honest prover, including exhausted sampling or response
   retries, zero tensor factors and exhausted proof-of-work attempts where
   enabled. The probabilistic completeness bound of Theorem 10.9 needs
   explicit distribution and response-admission hypotheses. Functional
   correctness alone establishes neither that bound nor knowledge soundness.

Extend by induction over the schedule. Check every successor shape against
its next input. Add sliced B, heterogeneous groups, projections and scalar
batching (§5), subring challenges and extension-field trace with shared
tensor reduction (54), including rejection of zero factors. Support deeper
range trees, the optional squared-norm certificate (§6.2), and quotient-free
trace suffixes (118–121) where F3 permits. Offloaded edges (§9) add the
Stage 3 product check (134–135) and exactly one registered setup claim
before the witness claim at the next fold. No setup claim reaches the
terminal. Prove the omitted-last-block variant (131) against the full
terminal, checking both digests and multiplying back. Cover response
chunking (§11) as a separate layout and prove its relation to the same PCS.

## Lean architecture and verification gates

Keep executable code and its Lean-core proofs in `Cryptix/CertiAkita/`, under
`Cryptix.CertiAkita`. Import the public entry point in `Cryptix.lean` and the
test entry point in `CryptixTest.lean`. The root Lake libraries already cover
these module trees. Leave Mathlib in `Proofs/`. Add the following modules as
their corresponding stages become executable.

| Proposed module | Interface and verification goal |
| --- | --- |
| `Algebra` | Dimensioned coefficient vectors, negacyclic products and matrix actions. Prove the sign on wraparound and distributivity needed by the response equations. Distinguish the coefficient ring from the challenge extension field. |
| `Layout` | Validate shape, padding and block order. Prove digit recomposition, index bounds and agreement between direct multilinear evaluation and its blockwise expansion. |
| `Commit` | Separate the verifier's public handle from private prover state. Prove that the produced images match the specified matrix views and digit order. |
| `Terminal` | Separate challenge-dependent responses from earlier messages. Prove the three terminal identities and check the selected bound in integer arithmetic, including equality at the bound. |
| `Fold` and `Sumcheck` | Specify incoming and successor claim relations. Prove each honest fold preserves the relation, and prove compressed round recovery, degree and endpoint checks for each active stage. |
| `Protocol` | Compose folds by induction on the validated schedule, ending at the terminal theorem. Make setup data and public claims independent inputs to verification. |
| `Transcript` and `Wire` | Derive challenges from the absorbed prefix. Prove agreement of prover and verifier traces, codec round trips, exact input consumption and rejection of noncanonical encodings. |

### Reuse and proof boundaries

- `Cryptix.CertiFRI.P3.PrimeField` supplies `Fp p`, `Fp.ofCanonical?` and
  `FieldOps`. Use `ofNat` for deliberate reduction. Under a primality hypothesis,
  `CryptixProofs.CertiFRI.P3.FpLaws` supplies `Fp.primeRep` for refinement to
  `ZMod p`. State any algebraic laws required of generic operations explicitly.
- Compare indexing with `Cryptix.CertiWHIR.Multilinear`, whose executable
  functions specialize to Goldilocks and its quintic extension. Align the
  model's variable order and degree bound before using the generic
  `sumcheck_complete` in `CryptixProofs.CertiWHIR.Theory.Sumcheck`.
  Check the exact domain bytes and framing before reusing `Cryptix.Sha3`.
- For each supported profile prove that an honest opening at the actual
  evaluation is accepted under the stated well-formedness, sampler success
  and response-bound hypotheses. Prove prover success separately where
  possible. For arbitrary accepted proofs derive the checked equations.
  Neither conclusion alone establishes binding or knowledge soundness.
- Keep additional model and refinement theorems in
  `Proofs/CryptixProofs/CertiAkita/`. The umbrella is imported by
  `Proofs/CryptixProofs.lean` and built explicitly in `scripts/ci.sh lean-build`.

### Acceptance gates

1. Use `lake build --wfail Cryptix.CertiAkita CryptixTest.CertiAkita` for
   focused iteration. Include deterministic `#guard` checks of intermediate
   values, honest acceptance, and isolated changes to each checked value.
   Record separately which fixtures came from an independent implementation.
2. Run `scripts/check-options.sh` and apply its AWK check to any still-untracked
   Lean files. Use default elaboration budgets and kernel proofs throughout.
3. Run `scripts/ci.sh lean-build leanchecker axioms` on the repository's
   pinned Lean 4.37.1. The audit allows only `propext`, `Classical.choice`
   and `Quot.sound`. Use the matched Ix 0.7 sibling when checking the
   application theorem.

## Rust interoperability and test gates

Use `~/projects/akita` at `3bb2915cf2d9064ce027b0d491f6df9517d7f5a6` as
the reference for implementation details. Paths below are relative to that checkout.
Keep the paper equations, the supported Lean profiles and the Rust wire format
separate in the test report. An interactive model with explicit challenges can
test identities before a Fiat–Shamir codec exists.

The following three checks belong to Gate 1 of the Ix integration plan.

To reproduce the checked-in public vectors, use Rust 1.99.1 on a
disposable archive of the pinned tree. The exporter instruments the
quickstart, restores its source on exit and writes public data after
successful Rust verification. The `ranges.tsv` trace is summarized in
Lean by the SHA3-256 digest of the ordered offset, length and kind triples.
Run from the Cryptix root with `AKITA` set to the Rust repository path.

```sh
tmp=$(mktemp -d)
mkdir "$tmp/src"
git -C "$AKITA" archive 3bb2915cf2d9064ce027b0d491f6df9517d7f5a6 | tar -x -C "$tmp/src"
vectors=CryptixTest/CertiAkita/vectors
python3 "$vectors/export_quickstart.py" "$tmp/src" "$tmp/out"
for f in "$vectors"/fp128_dense_14/*.bin; do
  cmp "$f" "$tmp/out/${f##*/}" || exit 1
done
lake build --wfail CryptixTest.CertiAkita.RustQuickstart
```

### Algebra and layout

- Use `crates/akita-pcs/examples/quickstart.rs` as an independent Lagrange
  evaluation test. With table entry `i + 1` and coordinate `r[j] = j + 2`, bind
  adjacent pairs first. The result is `1 + n * 2^n` in the field, hence 229377
  for the 14-variable fp128 example. Also check a Boolean point and a point
  with distinct non-Boolean coordinates to catch reversed bit order.
- Test negacyclic wrap at `X^D = -1`, balanced digit endpoints, and exact
  recomposition for every supported radix and depth. Compare the four fold
  rows and scalar projection separately with `book/src/how/proving/akita-fold.md`.
  Mutate the claimed evaluation, commitment, partials and response individually
  on fixed examples and require rejection at the corresponding check.
- Match `crates/akita-params/src/witness.rs` (`WitnessLayout`, `WitnessUnitLayout`).
  After the coefficient axis, position varies faster than block. Use only live
  blocks. For raw payloads, order units by chunk then group, each containing
  Z, E and T, with native coefficients contiguous inside each digit ring.
  Check a partial final block and separate alignment from sumcheck zero padding.
  Add ordinary quotient rows only for `QuotientLift`. Test compressed F/H spans
  and their support intervals separately.

### Replay one selected schedule

- Start with `artifacts/schedules/fp128_dense.aks` and the 14-variable,
  one-polynomial row of `artifacts/schedule-catalog.tsv` used by quickstart.
  Its row digest is `611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1`.
  Resolve `OpeningScheduleSelection` against a trusted catalog before parsing.
  Reject unknown digests and mismatched profiles. This row uses two coefficient
  packing folds with quotient lifting, three reduced evaluation-trace folds,
  and a terminal level. A uniform raw base-field fold alone cannot replay it.
- Compare `crates/akita-prover/src/protocol/prove/` (`prove_root`, `prove_fold`,
  `prove_recursive_step`, `prove_terminal_suffix`) with
  `crates/akita-verifier/src/fold/mod.rs` (`verify_fold`). Record intermediate
  claims after each challenge draw, successor binding, ring switch, Stage 1,
  Stage 2 rounds, optional Stage 3 and `validate_stage2_replay`. Keep witness
  openings and offloaded setup openings distinct. Close setup obligations
  using `SetupPolicy::Check(None)` for the standalone case.
- Match `crates/akita-verifier/src/terminal/direct.rs` functions
  `verify_terminal_ring_relations` and `verify_terminal_trace`. The wire profile
  recovers the omitted final block of E and T and checks both digests.
  Check canonical Golomb–Rice data, signed 16-bit response and scheduled
  integer norm bounds. Test cap equality and one step beyond the cap.

### Byte compatibility

- Use `fixtures/jolt-field-cutover/{fields,malformed}.txt` for canonical field
  decoding. The proof, setup and transcript files in that directory are historical.
  For v8 use `crates/akita-transcript/src/proof_stream/tests.rs` known answers.
  Pin sponge and digest choices separately. Bind the session, protocol tag,
  canonical descriptor, commitment digests, points and values in Rust order.
- Generate a fresh fixture from quickstart with the revision, features, catalog,
  setup, domain, basis, statement, proof bytes and challenge trace recorded.
  Compare Lean against `AkitaVerifier::batched_verify` in
  `crates/akita-verifier/src/fold/verify.rs`. Require exact end of input.
  Include truncation, trailing bytes, wrong session, malformed encodings and
  changed claims. Extend to other profiles only when each has a replay fixture.
  Report byte agreement as a test result. A Lean refinement theorem must
  separately connect successful decoding and replay to the verified relation.
