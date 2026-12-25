import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamKeyTPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyOkBTightPer

/-!
# Zero knowledge of the hiding single proof from the runnable key checks, per-circuit widths

`nizk_hidingSingle_concreteK` at the per-circuit batch of the key (`keyDataPer pk fv`, circuit
`c` on its own `keyWPer pk c` columns), its opened fixed traces `keyPre pk fv`, the slice counts
`S c = Sn c` and a layout at the levels of the key's layers, with `KeyOkPer` from the runnable
check `keyOkBTight` (`keyOk_of_keyOkBTight`).

What remains besides the runnable checks `keyOkBTight`, `layersAtRoundsB` and `streamKeyB`:
the record bounds `4 ≤ W_R ≤ mw`, `L.oR < mo`, `0 < nR`; the conditions on the sizes of the
zeros of the layout (`kOpen`, the column challenges of the widest matrix and nonempty claims, the
query bounds `memoQ`, `proverQ ≤ B`, the randomizer within the widest matrix and the opening
groups); the fixed tree within the first domain; and the query bounds `Q1`, `Q2` of the
adversary.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

variable {P WR kOpen mw mo nR : ℕ}

open Classical Cryptix.CertiFRI.P3.ZkConcreteChecks in
/-- **Zero knowledge of the hiding single proof from the runnable key checks.** -/
theorem nizk_hidingSingle_concreteB (pk : ProvingKey)
    (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (Sn : ℕ → ℕ)
    (Num₀ : NumFam (nOf pk) (keyWPer pk) P)
    (L : DecodeZkPer.Layout (nOf pk) (keyWPer pk) (fun c => Sn c.val) P (rOf pk))
    (hL : L.lvl = keyLvl pk.pub) (W : AlgWidths) (Dfin : ℕ)
    (claimsOf : WitBG (nOf pk) (keyWPer pk) P → ByteZk.Claims) (fuel nF B : ℕ)
    (hkey : keyOkBTight pk.pub.sys pk.pub.active pk.pub.logDegrees Sn P fuel nF = true)
    (hlr : layersAtRoundsB pk.pub = true)
    (hsk : streamKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hWR : 4 ≤ WR) (hmw : WR ≤ mw) (hmo : L.oR < mo) (hnR : 0 < nR)
    (hkOpen : tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk)
        (keyPre pk fv))) = kOpen)
    (hwidth : 2 ≤ c1Of (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk)
        (keyPre pk fv) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := fun c => Sn c.val) (P := P) (WR := WR) (keyClPer pk)
          (keyPre pk fv)))).toList ≠ [])
    (hmemo : memoQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length
        (tsOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv)) ≤ B)
    (hprover : proverQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length
        (tsOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv)) ≤ B)
    (hcW : WR ≤ maxWidth (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk)
      (keyPre pk fv)))
    (hcO : L.oR < maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv)))
    (hfixedH : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) (keyWPer pk) P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := fun c => Sn c.val) (kOpen := kOpen) (mw := mw) (mo := mo)
          (nR := nR) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv))) (keyedA1 ms A1) A2
        (wholeProve (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv)) pk fuel
          (algHonest2 (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre pk fv) L W
            (recSc pk.pub (rOf pk)) Dfin claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := fun c => Sn c.val) (kOpen := kOpen) (mw := mw) (mo := mo)
          (nR := nR) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv))) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
          (numOfRec (numAtOf (keyDataPer pk fv))) MaskFloor.rdAdj pk fuel
          (dummyK (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyDataPer pk fv)
            (keyPre pk fv) W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) L)
          (viewK pk (pqK (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk.pub))
          (algLay2 pk (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre pk fv) L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv))
          (c1Of (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv))
          kOpen fuel nF B hfix Q1 Q2 (lookupLoss (keyDataPer pk fv)) :=
  nizk_hidingSingle_concreteK pk (keyDataPer pk fv) Num₀ (keyPre pk fv) L W Dfin claimsOf fuel
    nF B
    (keyOk_of_keyOkBTight pk fv Sn L hL fuel nF B hkey hkOpen hwidth hmemo hprover hfixedH)
    hlr hL hsk hWR hmw hmo hnR hcW hcO ms hh A1 A2 hA1 hA2

end Cryptix.CertiFRI.Zk.WholeProofPer
