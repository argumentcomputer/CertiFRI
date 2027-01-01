# Direct Akita opening verification in the public Ix CPU route

The [linked CPU experiment](certiakita-linked-opening.md) now checks
the relationship between the 20 columns and the commitment on pinned
Init A. The measurements and theorem here describe the earlier pair
of independent checks.

The public Init A benchmark now has a pure Lean checker for both
the Akita opening and the wide AIR. Its five input files are the
trusted aggregation key, original public claim, public context, PCS
packet and AIR section. It needs no previous proof body or prover
witness. It derives its own setup and every challenge.

**The two checks do not yet prove an Ix execution.** Akita opens a
packed fp128 polynomial at a point sampled from the commitment. The
AIR returns 20 Goldilocks quintic evaluations at a different point.
The next argument must establish that these evaluations come from
the committed columns. The Rust replay can check the correspondence
using the original v7 proof. The new Lean certificate cannot remove
that remaining proof obligation.

## Checked revisions

| Input | Revision |
| --- | --- |
| Ix | Local `jcb/ix-0.7-certiakita` at `8962c13fb99c90b5ec073ab3531db24bf380da10` |
| Akita | `3bb2915cf2d9064ce027b0d491f6df9517d7f5a6` |
| Catalog | `fp128_dense.aks`, SHA-256 `b365a9e684e5516b3a5d3ced1fc8a80b021402a4ad445d775614e36bf7d2ac80` |
| Compiler | Lean 4.37.1 and Rust 1.99.1 on the CPU server |

The Ix branch still emits wire version 0.6.0. The entry point is
`Ix.Cert.Akita.Wide.checkOpeningAndAir`, in `Ix/Cert/Akita/Book.lean`.
No production dispatch tag has been enabled. The benchmark rows
use one polynomial, Lagrange mode, k = 1 and the sample setup seed.
Their schedule, field choice and cost do not support a claim of
128-bit quantum soundness.

## Two measured checks

| Quantity | Pinned Init A after Hop 2.5 | Synthetic one-circuit case |
| --- | ---: | ---: |
| Polynomial variables | 30 | 28 |
| Nonterminal levels | 7 | 6 |
| Scheduled frames before the terminal length | 850 | 759 |
| Terminal Rice payload | 21,218 B | 21,285 B |
| Decoded signed terminal coordinates | 16,384 | 16,384 |
| Sparse challenges including terminal | 1,373 | 702 |
| Public matrix elements | 11,272,192 | 4,194,304 |
| PCS packet | 77,147 B | 76,143 B |
| AIR section | 56,708 B | 47,388 B |
| Lean decision time | 198.683 s for Ix, PCS and AIR | 85.072 s for PCS only |

These are single interpreted `lean --run` measurements, with the
public matrix derived afresh. Timing excludes the mutation tests.
A separate scan measurement took 170.201 s just to generate the
pinned matrix. That is the largest measured cost in this Lean path.
There was no GPU run. The [producer measurements](certiakita-wide-route.md)
still apply. The pinned sections total **133,855 bytes** before framing,
so at least 33,856 bytes must be removed to reach 99,999 bytes.

The independent Rust controls accepted the same inputs. A diagnostic
copy of the reference checker printed stage values during verification.
All 13 starting claims, final claims, relation weights, packing,
compression, trace and norm contributions agreed. The 198,336 signed
challenge coefficients agreed byte for byte. The unmodified checker
reproduced the same public schedule descriptors and diagnostic event
sequences. No reference outputs are used by the Lean decision.

## What the Lean proof covers

1. [The frame and statement](../Cryptix/CertiAkita/WideFrame.lean)
   fix the row, setup, public commitment, point, session and value.
   Ix reconstructs the original 160-byte statement from the pinned
   identities and a 32-byte output digest, derives the Hop 2.5 row
   and binds its full 64-byte claim digest. The full output-byte
   entry computes that output digest separately. The measured test
   starts from the digest supplied in the public claim.
2. [Canonical parsing](../Cryptix/CertiAkita/BookWire.lean) and
   [the standalone channel](../Cryptix/CertiAkita/BookStart.lean)
   consume the actual v8 argument through EOF. The standalone session
   identifier uses SHAKE128. The duplex uses BLAKE2b-512. Commitment
   and missing-block digests use SHA3-256, as specified by the tag.
3. [The fold history](../Proofs/CryptixProofs/CertiAkita/BookChain.lean)
   carries the exact point, commitment and claimed value between
   consecutive levels. It ties work checks and sparse tapes to those
   cursors, handles equality-factored range reductions, product stages,
   physical L2 and the cubic sum-check.
4. [Public setup](../Proofs/CryptixProofs/CertiAkita/BookSetup.lean)
   uses 4,096 accepted scalars per SHAKE256 page with up to 64
   spare candidates. Exhaustion rejects. The checker explicitly
   compares the first 65,536 values with the terminal matrix reader.
   [The scan](../Proofs/CryptixProofs/CertiAkita/BookScan.lean)
   sums the signed A, B and D terms of a shared matrix prefix.
   [Each terminal equation](../Proofs/CryptixProofs/CertiAkita/BookResolve.lean)
   uses the packing and quotient terms or the reduced-evaluation
   terms of its selected level.
5. [Terminal recovery](../Proofs/CryptixProofs/CertiAkita/BookTerminal.lean)
   checks the final challenge is a unit, recomputes the omitted E ring
   and four T rings, checks both digests, the response norm, the matrix
   equations and the final Lagrange opening.
6. [The full functional receipt](../Proofs/CryptixProofs/CertiAkita/BookComplete.lean)
   links the checked equations to the same decoded proof. The
   [Ix theorem](../scripts/akita-ixcc/CheckBookCertificate.lean)
   uses the stronger checker as its premise. It includes the
   [previous conditional memory bound](certiakita-wide-route.md#exact-scope-of-the-quantum-bound)
   at the same three WHIR block-oracle queries. This is a functional
   refinement of our implementation with two differential tests.
   A formal equivalence to arbitrary Rust executions is outside this result.

## Theorem artifact

The anonymous file has 97,754,429 bytes and SHA-256
`af914967644af896c9f6f3f6fc36e635e9ee5b3310443dafcea2056aedf73b00`.
IxCK admitted the theorem and confirmed the six-argument checker
premise. The named and anonymous exports share a closure of 56,365
constants, with zero ungrounded entries. Strict replay passed for 109
modules. The checker does not accept a verifier ELF or certify an ABI.
The candidate pins in the export are producer-derived. Obtain
independent review before relying on them.

Use matching sibling checkouts on a CPU build host. Use absolute
paths for the checker directories and the independent public inputs.

```sh
bash scripts/akita-ixcc/check-book.sh "$IX_ROOT"
export LEAN_PATH="$(cd Proofs && lake env printenv LEAN_PATH):$(cd "$IX_ROOT" && lake env printenv LEAN_PATH)"
lean --run scripts/akita-ixcc/CheckBookRoute.lean A "$ROOT_VK" "$CLAIMS" "$RESULT"
case28="$PWD/CryptixTest/CertiAkita/vectors/fp128_dense_28_b2"
lean --run scripts/CheckAkitaBook.lean "$case28" "$case28/auth.bin" "$case28/claim-digest.bin"
```

`RESULT` needs only `context.bin`, `pcs.bin` and `air.bin`. The
last command independently checks the smaller PCS packet and does
not use the AIR. The optional public reference logger regenerates
the fixed descriptors and event sequence from the Rust catalog.

```sh
export RUSTUP_TOOLCHAIN=1.99.1
cargo run --release --locked --manifest-path akita-gpu/route/Cargo.toml \
  --features trace-pcs --bin akita-transcript -- profile 30
cargo run --release --locked --manifest-path akita-gpu/route/Cargo.toml \
  --features trace-pcs --bin akita-transcript -- "$FULL_RUST_RESULT"
```

The Rust result directory also contains `root.bin`. To regenerate
the theorem use a new export directory. The exporter returns 5
after producing candidate pins.

```sh
rc=0
bash scripts/akita-ixcc/check-book.sh "$IX_ROOT" --export-book "$NEW_DIR" || rc=$?
test "$rc" = 5 || exit 1
python3 -B scripts/akita-ixcc/build-native-checkers.py "$IX_ROOT" "$CHECKERS"
ulimit -s 262144
mapfile -t pins < "$INDEPENDENTLY_REVIEWED_PINS"
"$CHECKERS/CheckAdmission" "$NEW_DIR/direct.ixe" "${pins[@]}"
```

## Outstanding security and deployment obligations

* Prove the cross-field column relation and the complete verifier ROM
  correspondence to the pinned Ix execution. Bind the original CheckEnv
  statement and the actual 142-query inner verifier.
* Prove knowledge extraction for the selected hidden multi-fold
  commitment and account for all setup, matrix and hash assumptions,
  including the cost of the extractor. Combine the physical hash
  queries, GKR, sum-check and opening losses in a single game.
* Meet and enforce the final byte cap, then generate the production
  Route D ELF, binary and theorem environments with four reviewed pins.
  The independent Route B privacy proof remains open.
