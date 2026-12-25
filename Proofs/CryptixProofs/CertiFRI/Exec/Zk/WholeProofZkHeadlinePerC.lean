import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkSizeChecksPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfKeyOk3Key

/-!
# Zero knowledge of the hiding single proof from runnable checks only, per-circuit widths

`nizk_hidingSingle_concreteB` at parameters read off the key: the key's randomizer width
`W_R = wrK pk`, the widest matrix `mw = mwPer` and the most opening groups at one height
`mo = moPer` of the executable claim shape of the zeros of the layout, as many folding challenges
as rounds (`nR = |schedule|`), the opening challenges `kOpen = kOpenPer`, and the query bound
`B = bK`, the larger of the query counts of the memoized and plain provers.

At these parameters every condition on the sizes of the zeros of the layout is a runnable check
on the key (`sizeB`, through `shapeOf_eq`, `tsOf_eq`, `c1Of_eq`), the fixed tree fits the first
domain by `fixedHB` on its dimensions (which the key generation gives, `fixedHB_of_fixLayB`),
and the randomizer group of the layout is an opening group
by `oRB`. What remains besides the runnable checks is the level map of the layout, `hL`, and the
query bounds of the adversary.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.P3.ZkConcreteChecks Cryptix.CertiFRI.P3.ZkSizeChecks
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

section Params

variable (pk : ProvingKey) (Sn : ℕ → ℕ)

/-- The randomizer width of the key. -/
abbrev wrK : ℕ := pk.pub.key.randomizerWidth

/-- The widest matrix of the executable claim shape of the zeros. -/
abbrev mwK : ℕ := mwPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk)

/-- The most opening groups at one height of the executable claim shape of the zeros. -/
abbrev moK : ℕ := moPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk)

/-- The opening challenges of the executable claim shape of the zeros. -/
abbrev kOpenK : ℕ := kOpenPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk)

/-- One folding challenge per round. -/
abbrev nRK : ℕ := (pubSchedule pk.pub).length

/-- The query bound: the larger of the query counts of the memoized and plain provers. -/
abbrev bK (fuel : ℕ) : ℕ :=
  max (memoQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk)))
    (proverQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk)))

end Params

/-- The published sums and the folding rounds from `keyOkBTight`. -/
theorem pubs_rounds_of_keyOkBTight {sys : System Goldilocks Digest} {active : Array Bool}
    {ld : Array ℕ} {S : ℕ → ℕ} {P fuel nF : ℕ} (h : keyOkBTight sys active ld S P fuel nF = true) :
    P + 1 = nAct active ∧ 1 ≤ (sched sys active ld).length := by
  simp only [keyOkBTight, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- **`fixedHB` from the key generation**: when the key's fixed matrices are the matrices `ms`
passing `fixLayB`, every fixed matrix sits at the log height of its claims, within the first
domain. -/
theorem fixedHB_of_fixLayB (pk : ProvingKey) (T : FixedKeygen.FixedTrace Goldilocks)
    (ms : List (FixedKeygen.RowsMatrix Goldilocks))
    (hB : ZkFixedChecks.fixLayB pk.pub.sys pk.pub.active pk.pub.logDegrees T ms = true)
    (hms : pk.fixed = ms.map FixedKeygenEq.toMatrix) :
    fixedHB pk.pub.sys pk.pub.active pk.pub.logDegrees (dimsOf pk.fixed).toList = true := by
  obtain ⟨wd, rows, he, -⟩ := fixLay_of_fixLayB pk T ms hB hms
  rw [he]
  exact decide_eq_true (maxLogHeight_layBatch_le _ _ _ _)

open Classical in
/-- **Zero knowledge of the hiding single proof from runnable checks**: under the runnable key
checks `keyOkBTight`, `layersAtRoundsB`, `streamKeyB`, `sizeB` and `fixedHB`, the check `oRB` on
the randomizer group of a layout at the levels of the key's layers, against an adversary whose
phases make at most `Q1` and `Q2` queries, the real and simulated games differ by at most
`zkLoss` at the executable tensor size `tsPer` and column challenges `c1Per`. -/
theorem nizk_hidingSingle_concreteC (pk : ProvingKey)
    (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (Sn : ℕ → ℕ) {P : ℕ}
    (Num₀ : NumFam (nOf pk) (keyWPer pk) P)
    (L : DecodeZkPer.Layout (nOf pk) (keyWPer pk) (fun c => Sn c.val) P (rOf pk))
    (hL : L.lvl = keyLvl pk.pub) (W : AlgWidths) (Dfin : ℕ)
    (claimsOf : WitBG (nOf pk) (keyWPer pk) P → ByteZk.Claims) (fuel nF : ℕ)
    (hkey : keyOkBTight pk.pub.sys pk.pub.active pk.pub.logDegrees Sn P fuel nF = true)
    (hlr : layersAtRoundsB pk.pub = true)
    (hsk : streamKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hsz : sizeB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) = true)
    (hoR : oRB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) L.oR = true)
    (hfx : fixedHB pk.pub.sys pk.pub.active pk.pub.logDegrees (dimsOf pk.fixed).toList = true)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) (keyWPer pk) P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := fun c => Sn c.val) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
          (mo := moK pk Sn) (nR := nRK pk) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv))) (keyedA1 ms A1) A2
        (wholeProve (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv)) pk fuel
          (algHonest2 (WR := wrK pk) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn)
            (nR := nRK pk) pk (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre pk fv) L W
            (recSc pk.pub (rOf pk)) Dfin claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := fun c => Sn c.val) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
          (mo := moK pk Sn) (nR := nRK pk) (keyShape pk.pub) Num₀ (keyDataPer pk fv) claimsOf pk
          (lookupLoss (keyDataPer pk fv))) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
          (numOfRec (numAtOf (keyDataPer pk fv))) MaskFloor.rdAdj pk fuel
          (dummyK (S := fun c => Sn c.val) (P := P) (WR := wrK pk) pk (keyDataPer pk fv)
            (keyPre pk fv) W Dfin) (toCRec pk)
          (decOf (WR := wrK pk) (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) L)
          (viewK pk (pqK (kOpen := kOpenK pk Sn) (mw := mwK pk Sn) (mo := moK pk Sn)
            (nR := nRK pk) pk.pub))
          (algLay2 pk (circK (S := fun c => Sn c.val) (P := P) pk (keyDataPer pk fv))
            (numAtOf (keyDataPer pk fv)) (keyDataPer pk fv).cl (keyPre pk fv) L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) (bK pk Sn fuel))|
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
          (c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk))
          (kOpenK pk Sn) fuel nF (bK pk Sn fuel) hfix Q1 Q2 (lookupLoss (keyDataPer pk fv)) := by
  obtain ⟨hP, hr⟩ := pubs_rounds_of_keyOkBTight hkey
  have hP' : P + 1 = nOf pk := hP
  simp only [sizeB, Bool.and_eq_true, decide_eq_true_eq] at hsz
  obtain ⟨⟨⟨h4, hw⟩, hc⟩, hne⟩ := hsz
  have hshape := shapeOf_eq pk fv Sn (WR := wrK pk) hP'
  have hts := tsOf_eq pk fv Sn (WR := wrK pk) hP'
  have h := nizk_hidingSingle_concreteB (WR := wrK pk) (kOpen := kOpenK pk Sn) (mw := mwK pk Sn)
    (mo := moK pk Sn) (nR := nRK pk) pk fv Sn Num₀ L hL W Dfin claimsOf fuel nF (bK pk Sn fuel)
    hkey hlr hsk h4 hw (of_decide_eq_true hoR) hr (kOpen_eq pk fv Sn hP')
    ⟨by rw [c1Of_eq pk fv Sn hP']; exact hc,
      claimValues_ne_nil pk fv Sn hP' (by simpa using hne)⟩
    (by rw [hts]; exact le_max_left _ _) (by rw [hts]; exact le_max_right _ _)
    (by rw [hshape]; exact hw) (by rw [hshape]; exact of_decide_eq_true hoR)
    (fixedH_of_fixedHB pk hfx) ms hh A1 A2 hA1 hA2
  rwa [hts, c1Of_eq pk fv Sn hP'] at h

end Cryptix.CertiFRI.Zk.WholeProofPer
