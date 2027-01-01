import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.Common
import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.Transparent
import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.Round1ToTerm
import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.GenericEmptyDb

/-!
# Constructive Non-Vacuity Witnesses for Direct WHIR QROM Forgery Predicates (Barrel)

Re-exports all submodules of `Cryptix.CertiWHIR.Qrom` non-vacuity witnesses:
* `WhirNonVacuity.Common` — shared constants, `ZeroSqueezeChWith` challenger invariants,
  generic leaf-decoding / pruned-MMCS / sumcheck / folding / DB-extraction helpers, and the
  `emptyDB` / `emptyH` zero-oracle foundation.
* `WhirNonVacuity.Transparent` — 35-entry collision-free `nvDb` transparent witness
  (`whirForgeTransparent_nonvacuous`, `P0-1`).
* `WhirNonVacuity.Round1ToTerm` — Round `1..3` / terminal `emptyDB` forgery witness
  (`whirForgeTransparent_round1_to_term_nonvacuous`, `P0-1`).
* `WhirNonVacuity.GenericEmptyDb` — generic `emptyDB` engine and constructive ZK / CDHZ25 /
  Option D2 non-vacuity witnesses (`whirForgeZk_nonvacuous`, `whirForgeZkGen_*`,
  `whirForgeTransparentGen_*`, `P1-2`).
-/
