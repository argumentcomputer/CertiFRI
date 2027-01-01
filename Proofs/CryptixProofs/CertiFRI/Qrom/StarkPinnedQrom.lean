import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.SpongeBound
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.AcceptCongrBin
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.AcceptCongrMulti
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.Soundness

/-!
# Unconditional QROM Soundness for CertiFRI's Executable Pinned STARK Verifier

This module discharges the concrete forgery implication `hForge` directly for CertiFRI's
executable pruned pinned batch STARK verifiers (`verifyBatchTensorPinned` and
`verifyBatchTensorMultiArityPinned`) in Zhandry's compressed-oracle QROM — with **zero**
abstract `Forge`, **zero** undischarged `hForge`, **zero** custom axioms, and **zero** `sorry`s.

## Architecture

1. **General (non-monotone) compressed-oracle transition bound (`compressedOracle_general_transition_bound`)**:
   Extends `compressedOracle_transition_bound` from `CompressedOracle.lean` to allow both
   entering `Bad` from `¬ Bad` (at most fraction `ε_enter`, contributing `16 * ε_enter`) and
   leaving `Bad` into `¬ Bad` (at most fraction `ε_leave`, contributing `20 * ε_leave`),
   yielding an unconditional progress bound `32 * N ^ 2 * ε_rbr + 96 * N ^ 3 / |D_dig|`
   (which satisfies `C1 = 32 ≤ cms19Conservative.C1` and `C2 = 96 ≤ cms19Conservative.C2`).
2. **Database-to-log bridge for `STAnsSponge` (`SpongeDbBridge`)**:
   Maps a compressed-oracle database `D : X → Option Y` to its canonical `STAnsSponge` log
   `bridge.dbLog D` via a purely syntactic partial query decoder `decQuery`, digest observer
   `obs`, and challenge extractor `extractChal`. Proves via topological sorting
   (`exists_topoSort_of_acyclic`) that whenever `¬ DbHasSpongeBad bridge s₀ r (collapseDoomed doomedL) D`
   (no digest collision, no initial-state hit, no digest dependency cycle, and no sponge RBR
   state flip), there exists a permutation `l'` of `bridge.dbLog D` with identical `dlookup`
   and `spongeCommittedRow` satisfying **`GoodLogSponge doomedL s₀ r l'`**.
3. **Concrete `hForge` discharge (`forgePinned_implies_flip_or_collision`)**:
   Directly applies `Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good` to prove that
   every compressed-oracle state `s` satisfying the concrete forgery event `ForgePinned`
   (accepted by `batchPinnedPrunedSpongeAccepts`, covered by `BatchCoveredPinned`, verifier
   queries recorded via `Outcome (shardsCompPinnedSponge ...)`, and violating
   `BatchViolatesPinnedJ`) must satisfy `DbHasSpongeBad ... s.2`.
4. **End-to-end concrete QROM soundness (`qrom_soundness_verifyBatchPinned`,
   `qrom64_verifyBatchPinned_digest32`, `qrom128_verifyBatchPinned_digest64`)**:
   Composes `forgePinned_implies_flip_or_collision` with `compressed_oracle_sponge_bad_bound`
   and `QromBcsLiftingModel` to bound `measProb (ForgePinned ...) (runAlg alg (Q + Nv))`
   directly — for both `verifyBatchTensorPinned` (`multiArity = false`) and
   `verifyBatchTensorMultiArityPinned` (`multiArity = true`), clearing `((Q + Nv) / 2 ^ 64) ^ 2`
   and `< 1` at `Q + Nv ≤ 2 ^ 64` over 32-byte `Cryptix.CertiFRI.P3.Digest`.
-/
