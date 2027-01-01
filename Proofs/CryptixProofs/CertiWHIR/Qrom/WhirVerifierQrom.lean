import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.Base
import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.FourRound
import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.GenRRound
import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.WithWeight

/-!
# Reversible `Nv`-Query Classical WHIR Verifier Inside the QROM (`runVerifierInQrom`, `P0-1`)

Closes the `Nv` / key-recording half of Carbon Pass-3 audit **`P0-1`** unconditionally:

1. **Standard XOR Quantum Oracle on `WhirQromY` (`whirOpY`, `whirX0`, `whirY0`):**
   Bitwise XOR permutation on `WhirQromY := Fin 25 → Digest64` (`|WhirQromY| = 2 ^ 12800`),
   instantiating `Cryptix.CertiFRI.Qrom.permOracleV whirOpY` with recording error
   `2 * Nv / 2 ^ 12800 ≤ (1 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`.
2. **Bounded-Query Classical WHIR Verifier (`whirVerComp`, `whirVerifierQueryBound = 32768`):**
   Executes EVERY `.hash` and `.compress` query of `verifyTransparentMultiWith` / `verifyZkMultiWith`
   across Init, Setup (`r = 1, 2`), ALL 4 WHIR rounds `0, 1, 2, 3` (sumcheck, next-root/residual,
   OOD, PoW, pruned Merkle leaf + node queries), and Terminal Sumcheck (`r = 26 .. 26 + fln - 1`)
   inside `OracleComp (fun _ : WhirQromX => WhirQromY) Unit` with `QueryBound whirVerifierQueryBound`.
3. **`runVerifierInQrom` & Unconditional Key Recording:**
   Runs the `Q`-query quantum adversary followed by the `Nv`-query reversible classical verifier
   (`whirVerifierQueryBound ≤ Nv`) via `StdEquiv.verCOAlg` and `StdEquiv.verFinalOfComp`.
   Using `StdEquiv.decompAll_runAlg_eq_embedStd` + `StdEquiv.zhandry_recording_error_bound`,
   proves that outside probability `≤ (1 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`, EVERY key queried by
   `whirVerComp` is genuinely present in `s.2` (`AllQueriesInDb H s.2 (whirVerComp ctx proof)`),
   discharging `round0TranscriptKeysInDb`, `round0MerkleKeysInDb`, and Rounds `1..3` + Terminal
   key recording with **ZERO** unproved assumptions!

## Submodules

- `CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.Base`: XOR permutation, `WhirComp`,
  `AllQueriesInDb`, `ChMeta`, primitive `WhirComp` operations, `prunedOpeningM`, and shared
  verifier step primitives.
- `CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.FourRound`: 4-round + terminal sumcheck
  verifier (`whirVerComp`, `runVerifierInQrom`).
- `CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.GenRRound`: Generalized `R`-round
  (`R ∈ {4, 5, 6}`) verifier QROM (`whirOracleOfDbFor R`).
- `CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.WithWeight`: Reversible `Nv`-query verifier
  for `verifyWhirZkWithWeightWith` (`F9 05`).
-/
