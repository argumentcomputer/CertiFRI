import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.Core4RoundDefs
import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.Core4RoundBound
import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.CausalLookups
import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.GenInterShared
import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.GenRRound
import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.WithWeight

/-!
# Unified Hash-Only QROM Causal Transcript Extraction & 128-bit Bound (`P0-1.B`)

Barrel re-exporting all `WhirTranscript` submodules:
* `Core4RoundDefs` — flat causal preimage lookups, Merkle-root invariance, key-reference helpers,
  causal transcript state records (`R1State`..`R7State`, `RoundEntryState`, `Inter*State`,
  `TermScState`), backward extractors, and 4-round bad predicates.
* `Core4RoundBound` — 4-round fresh-insert causal invariance, per-key `FractionLE ≤ (15/16)/2^261`,
  and unconditional 128-bit PQ QROM bound `whir_qrom_db_bound_128`.
* `CausalLookups` — 4-round causal preimage lookup, algebraic, and transcript-alignment helpers.
* `GenInterShared` — shared generalized `R`-round intermediate-round extractors, bad predicates,
  invariance, and `FractionLE ≤ (15/16)/2^259` bounds used by `GenRRound` and `WithWeight`.
* `GenRRound` — generalized `R`-round (`R ∈ {4, 5, 6}`) causal transcript extraction, 128-bit
  PQ QROM bound `whir_qrom_gen_db_bound_128_arith`, and generalized DB lookup constructors.
* `WithWeight` — generalized `R`-round causal transcript & 128-bit PQ QROM bound
  `whir_qrom_gen_weight_db_bound_128_arith` for `verifyWhirZkWithWeightWith` (`F9 05`).
-/
