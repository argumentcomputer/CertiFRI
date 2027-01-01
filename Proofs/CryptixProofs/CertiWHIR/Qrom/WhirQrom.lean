import CryptixProofs.CertiWHIR.Qrom.WhirQrom.Common
import CryptixProofs.CertiWHIR.Qrom.WhirQrom.FourRound
import CryptixProofs.CertiWHIR.Qrom.WhirQrom.GenRRound
import CryptixProofs.CertiWHIR.Qrom.WhirQrom.WithWeight

/-!
# Full WHIR 128-bit PQ QROM-Q1 Soundness (Barrel)

Re-exports all submodules of `Cryptix.CertiWHIR.Qrom`:
* `WhirQrom.Common` — shared committed-opening definitions and algebraic/chain helpers.
* `WhirQrom.FourRound` — locked 4-round contexts & transparent/ZK QROM-Q1 soundness (`v7-J` & `CDHZ25`).
* `WhirQrom.GenRRound` — generalized `R`-round (`2 ≤ R ≤ 6`, Option D2 presets) QROM-Q1 soundness.
* `WhirQrom.WithWeight` — `verifyWhirZkWithWeightWith` (`F9 05`) QROM-128 soundness.
-/
