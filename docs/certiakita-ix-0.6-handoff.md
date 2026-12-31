# What the Ix 0.6 team can reuse

The two highest-priority items are a fixed-C capacity regression and
the physical v7 verifier checks. This comparison used Ix 0.6
`4f92d630bcdb`, Ix 0.7 worktree `47439ccd93c7`, Cryptix 0.6
`f33fb4081290` and Cryptix 0.7 `2de28a8` plus the recorded-history
changes. The 0.6 worktrees were left untouched. Both pairs use Lean
4.37.1.

## A real fixed-C root exceeds the direct Hop 3 profile

The public Mathlib one-shard fixture has a 963,730-byte verifying key,
a 160-byte original claim and a 22,458,305-byte transparent envelope.
The key authenticator matches `aggregation-v7-c-vk-auth64` in the Ix
formal key manifest. The CPU Rust verifier, the `ix-prover` statement
check and the shared pure Lean `verifyV7EnvelopeBytes false` all
accepted it. Lean rejected a changed external claim. Its envelope SHA-256 is
`807e7ed831eb2428797411975b7e9d664b7fd5c3ae5c360423bf643ee7cf4b72`.
The key SHA-256 is
`0a40d14f6d155e34ca5b23dc3def40bc6bc778b04531b878307fc7bfd658ea9f`.

| Resource | Fixed-C fixture | Existing limit |
| --- | ---: | ---: |
| Circuits | 70, with 66 active | 32 in the Hop 3 ROM |
| Constraint graph nodes | 172,359 | 4,096 in the ROM |
| Pinned values | 8,814 | 2,048 in the ROM |
| Matrices | 204 | 96 in the ROM |
| Maximum main width | 1,264 | 512 in the ROM |
| Batch messages | 28, up to 3 arguments | 0 in the dynamic Lean profile |
| Lookup rows | 1,413,745,664 | 536,870,912 in the dynamic Lean profile |
| Interpreter steps | 204,456,495 | Less than 2²⁴ in the AIR |
| Memory cells | 1,798,322 allocated | At most 65,536 in the AIR |

The last two measurements come from a separate, wider counting ROM.
Its 234,899,821 compute macro-rows plus the lookup region imply
`log_n = 30` at four rows per macro-row. This run checks every
instruction and consumes both witness tapes. It cannot produce
valid witness columns under the original address and timestamp checks.
The larger allocations also affect the memory initialization and
drain cost.

The [fixed-C Lean probe](../scripts/akita-ixcc/CheckFixedC.lean)
reports that the dynamic prefix check fails. At batch bounds
`⟨1,1,64,18,2^30,2^31⟩`, the fixed-key, preparation and prefix checks
all pass and the five-field numerator is 3,548,716,785,950. The
original verification ran in 224.53 seconds via `lean --run`. This
is an interpreted regression, separate from native performance.

**Check the exact input to Hop 3.** If 0.6 feeds a narrower Hop 2.5
root, measure that root independently. These numbers apply to the
direct fixed-C root. They do not show a failure in the narrower
compression ladder. A single shard alone does not justify a size tier.

The [CPU profiler](../whir-prover/src/bin/akita-profile.rs) checks
the transparent fixture and, with an expected authenticator, reports
actual execution counts. Retain the independent key pin. The embedded
header digest, whole-key digest and VK authenticator have different
meanings. The claim digest covers 18 canonical words, excluding the
two bincode lengths.

```sh
export AKITA_EXPECT_AUTH=$(awk '$1 == "vk-b2m16" && $2 == "aggregation-v7-c-vk-auth64" {print $3}' "$IX_ROOT/tools/formal-aiur.keys")
test "${#AKITA_EXPECT_AUTH}" = 128
cargo run --release --locked --manifest-path whir-prover/Cargo.toml --bin akita-profile -- \
  "$VK" "$ENVELOPE" "$CLAIMS"
```

## Proofs worth porting

* The compared revisions have identical `Ix/Cert/MultiStark`,
  `Cryptix/CertiFRI`, `Cryptix/CertiBlake2b`, and
  `crates/ix-prover/src/whir_d2.rs`. The baseline `whir-prover`
  sources also agree. The new Rust diagnostic code is a separate
  change. Keep the local 0.6 `BoundVerifier.lean`, wrapper and pins.
* The only change under `Proofs/CryptixProofs/CertiFRI` at the
  compared revisions is [the Fp5 norm proof](../Proofs/CryptixProofs/CertiFRI/P3/GoldilocksExt5.lean).
  Commit `8d22d683b4ecca746eccbcd64b0aa652a39d19cf` proves the
  projection identity before substituting the five-factor product.
  This is the smallest candidate for IxCK replay trouble in that proof.
* [Physical execution](../Proofs/CryptixProofs/CertiAkita/V7PhysicalBatch.lean),
  [rejection windows](../Proofs/CryptixProofs/CertiAkita/V7WireWindow.lean),
  [the tensor projection](../Proofs/CryptixProofs/CertiAkita/V7TensorProjection.lean),
  [zero-bit fold replay](../Proofs/CryptixProofs/CertiAkita/V7RecoverLoop.lean)
  and [the final counter stream](../Proofs/CryptixProofs/CertiAkita/V7TailWordsProjection.lean)
  exercise shared behavior. In particular the generic live
  `Challenger.checkWitness` at zero bits skips the witness entirely.
  At 28 bits, grinding and the 187 indices consume 188 whole words
  from 24 counter blocks. Four words stay buffered.
* [The physical challenge reduction](../Proofs/CryptixProofs/CertiAkita/V7RecordSum.lean)
  prices all tensor and fold tests and the final queries, with the
  row-authentication term visible. It uses one shard, the checked
  system, a sufficient physical message span and 187 queries.
  Its numerical dynamic-key corollary does not cover the fixed-C
  fixture above. The APQ2, matrix and two-body admission conclusions
  concern 0.7. Rebuild any imported proof closure with 0.6’s verifier.

The M22 weighted results apply to that blinding profile. A deployed
M23 hop needs its own instantiation and privacy argument. The
recorded-history theorem supplies neither a production Akita ELF
nor a new privacy result for the 0.6 release.
