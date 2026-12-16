# Upstream sync of `verified128/upstream-sync` (base `verified128/batch5a` at `aa15c6d`)

Remote: `origin` (`argumentcomputer/CertiFRI`), as fetched on 2026-12-02.

Classes: (a) Lean verifier/spec, (b) Lean proof, (c) Rust protocol/wire
(proof bytes, key bytes, transcript, domain separation, FRI presets, height
caps, pinning), (d) Rust prover performance / GPU only, (e) fixtures/tests,
(f) docs/CI.

## Result

| Branch | New vs batch5a | Decision |
|---|---|---|
| `jcb/certifri-p5-gpu` (`431c10f`) | 20 (superset of `jcb/certifri-v128-batch5b`) | merged in two steps: `jcb/certifri-v128-batch5b`, then the six commits on top |
| `jcb/certifri-v128-batch5b` (`3cb6a4b`) | 14 = `verified128/checkpoint-1` + `jcb/certifri-batch5b` + `3cb6a4b` | merged |
| `jcb/certifri-batch5b` (`90b0ead`) | 10 | merged (through `jcb/certifri-v128-batch5b`) |
| `verified128/checkpoint-1` (`e607644`) | 2 merge commits | content already here (both parents are ancestors of batch5a); merge resolutions superseded by batch5a's |
| `jcb/opt3-ep1-turbo` (`25f6370`) | 5 | identical commits are in `jcb/certifri-batch5b`; merged |
| `jcb/opt3-blake3-air` (`be4de67`) | 3 | same changes as `37401ce`, `4d885e7`, `5b8a6a6`; merged through batch5b |
| `jcb/opt3-gpu-merkle-ntt` (`554ecdf`), `jcb/opt3-gpu-5-keep` (`760e8f2`) | 13 / 18 | first 7 already in batch5a (patch-equivalent); the rest squashed into `963ac67`, `3c1c111`, `f5a5416`, `90b0ead`; merged through batch5b |
| `jcb/opt3-gpu-4` (`a280ae8`) | 18 | as `opt3-gpu-5-keep`, except `b8acf87` (GPU-5a) and `a280ae8`: an alternative quotient-occupancy variant upstream did not keep (batch5b took GPU-5-keep); skipped |
| `jcb/opt2-gpu-quotient` (`a1b1e34`) | 5 | 4 already in batch5a; `a1b1e34` (`&EF` in a CUDA test helper) already applied here; nothing to take |
| `jcb/opt3-prover-cache` (`a38406f`) | 4 | all patch-equivalent to commits in batch5a; nothing to take |
| `jcb/128bit-fp3-johnson` (`900225e`) | 9 | pre-squash history of what reached `main`; every file is present here in a later revision; nothing to take |
| `jcb/ep1-zk-verifier` (`7de946f`) | 7 | skipped, decision needed (below) |
| `jcb/certifri-batch5a`, `remediation/t4-certifri`, `main`, `formal/t53-v6-zk-hvzk`, `formal/t5-fp3-stark-model`, `w2/tensor-fri-soundness`, `jcb/autoaudit-fixes`, `jcb/v6-consolidated`, `gb/v6` | 0 | already ancestors of batch5a |

## Commits taken

| Commit | Class | What it does | Decision |
|---|---|---|---|
| `37401ce` | c (opt-in), e | `blake3_air.rs`: native 16-row BLAKE3 compression AIR; Plonkish `HashStore::{Compact, Air}`; `CircuitBuilder::enable_blake3_air` lowers hash calls through a 3-byte-per-row bridge (lookup pushes at offsets `j = 0, 1, 2`). The default `enable_compact_blake3` path (stride 1) produces the same relations as before | take: additive, no existing circuit, key or proof changes |
| `4d885e7`, `5b8a6a6` | e | clippy and test fixes for the above | take |
| `caa7cc0` | d | `ProverKeyCache` `CacheMode::CompactNoLde` (stores 1x traces and the Merkle tree, recomputes the LDE on load); local cache format version 1 → 2 | take: prover cache only, not a wire or key format |
| `25f6370` | d | drops the unused `build_salted_merkle_digests_from_spilled` helper and a CUDA import | take |
| `963ac67`, `3865632`, `3c1c111`, `f5a5416`, `90b0ead`, `3cb6a4b` | d | CUDA kernels GPU-2b to GPU-5-keep: batched NTT/LDE, packed quotient DAG, coalesced quotient, padded NTT strides, bit-reversed selector denominators; CUDA clippy fixes | take: `#[cfg(feature = "cuda")]` only, unbuilt here |
| `b118798`, `4d8282c` | d | truncated stage-1 Merkle tree kept across the batch barrier under `Retention::Regenerate` (`ProofConfig::extract_stage_1_tree`, `commit_main_with_retained_tree`; CPU defaults return `None` / fall back), round one via `prove_stage_1_header_only`, opt-in phase timers, CUDA leaf rematerialisation and plan cache; CUDA test asserting `Regenerate` proofs are byte-identical to `Retain` | take: prover only; the verifier and the bytes of honest proofs are unchanged |
| `91191c6`, `d84b868`, `7e4e06f`, `431c10f` | d | CUDA clippy fixes, VRAM-gated 1x trace spill, public stage-1 tree-reuse hooks | take: CUDA only except two `pub(crate)` → `pub` widenings in `prover.rs` |
| `e607644`, `4628757`, `8995ff9` | a, b, f | merge commits of `verified128/{ep1,extract}` and batch5b | content already here; `Proofs/CertiFriProofs.lean` and the design doc kept as on batch5a (batch5a rewrote parts of the doc after those merges, e.g. the shard-bound security table in `249099e`) |

## Protocol impact on the Lean side

None of the taken commits touches `verifier.rs`, `system.rs`, `batch.rs`
verification, `pinning.rs`, the FRI adapter, the wire codecs, the key
layout, `Blake3Domain`, the presets or the height caps. Nothing on our side
is invalidated: fixture files, `CertiFriP3/Wire*.lean`, `Compact*.lean`,
`FriParams` presets, the Lean transcript initialisation, key layout version
7, and the caps `31 − logBlowup` (unpinned) / `31 − 1 − logBlowup` (hiding)
all stand. The merge keeps batch5a's cap constants and tests
(`V6_UNPINNED_MAX_LOG_LDE_HEIGHT`, `unpinned_traces_are_capped_below_the_two_adicity`).

Circuits built with `enable_blake3_air` are new circuits with their own
keys. The Lean verifier is generic in the constraint system, but no fixture
exercises the Blake3Air chip, so its agreement with multi-stark on such
circuits is untested.

## Skipped, decision needed: `jcb/ep1-zk-verifier`

A second Lean port of the multi-stark `v6-zk` verifier
(`CertiFri/Stark/Zk.lean`, `CertiFriP3/HidingPruned.lean`,
`CertiFriP3/V6Zk.lean` with `verifyV6Zk`, `verifyEp1Zk`, `verifyEp1ZkIxPin`),
a Rust vector generator (`CertiFriTest/vectors/stark_zk/`), a
`certifri-zk-diff` executable, and unique-decoding soundness lemmas under
`Proofs/CertiFriProofs/Exec/Zk/Stark/`. It is built on `9ae7dc7`, before
this line's hiding verifier (`VerifierZk`, `WireZk`, `WireZkSingle`,
`KeygenZk`, `CompactZk`, `VerifyBytesZk*`), and duplicates it.

The one thing it covers that this line does not: proofs whose seed carries
the legacy `min_log_degree` (`log2(next_pow2(2q + 2D))`, 7 for
`ultraCompact400KBZk`) that multi-stark at `e815d47` — the revision Ix
pins — writes. This line's `WireZk` requires the arity-aware
`minZkLogDegree` (9 at that preset), so it rejects those proofs. Whether to
support the legacy seed is a decision about which Ix revision the hiding
theorems must cover.

## Not built here

The CUDA sources (`multi-stark/cuda/*.cu`, `*.cuh`, `src/cuda/`) need
`nvcc`; they compile only with `--features cuda` and are not part of the
default or `parallel` build.

The taken commits add 13 `#[allow(clippy::…)]` attributes (mostly
`too_many_arguments`). The one outside CUDA code (`Blake3AirProgram::emit_subtree`)
is removed on this branch by deriving the root flag from the output
destination; the other 12 are in `#[cfg(feature = "cuda")]` code
(`src/cuda/`, CUDA helpers in `cache.rs`), which the non-CUDA clippy run
does not check and which cannot be compiled here.
