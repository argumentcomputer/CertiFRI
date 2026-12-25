import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHeadlinePerN
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkQueryLoss
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLossBound
import CryptixProofs.CertiFRI.Exec.Zk.HidingGeneratedLossChecks

/-!
# The hiding single prover with per-circuit widths

The concrete prover publishes one lookup accumulator per circuit and folds the fixed
columns into the opening proof. Its distinguishing bound is `zkLossD`, with the
simulator stream sized by `hidingStreamBudget`.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: Zk.WholeProofPer.nizk_hidingSingle_concreteN : ∀ (pk : Zk.HidingProver.ProvingKey)
  (fv : Fin (Zk.WholeProof.nOf pk) → ℕ → ℕ → P3.GoldilocksField) (fvi : ℕ → ℕ → ℕ → P3.GoldilocksField) (Sn : ℕ → ℕ)
  {P : ℕ} (Num₀ : Zk.WholeProofPer.NumFam (Zk.WholeProof.nOf pk) (Zk.WholeProof.keyWPer pk) P)
  (L :
    P3.DecodeZkPer.Layout (Zk.WholeProof.nOf pk) (Zk.WholeProof.keyWPer pk) (fun c => Sn ↑c) P (Zk.WholeProof.rOf pk)),
  L.lvl = Zk.WholeProof.keyLvl pk.pub →
    ∀ (W : Zk.WholeProof.AlgWidths) (Dfin : ℕ)
      (claimsOf : Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf pk) (Zk.WholeProof.keyWPer pk) P → P3.ByteZk.Claims)
      (fuel nF : ℕ),
      P3.ZkConcreteChecks.keyOkBTight pk.pub.sys pk.pub.active pk.pub.logDegrees Sn P fuel nF = true →
        Zk.WholeProof.layersAtRoundsB pk.pub = true →
          P3.ZkConcreteChecks.streamKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees = true →
            P3.ZkSizeChecks.sizeB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (Zk.WholeProofPer.wrK pk) = true →
              P3.ZkSizeChecks.oRB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (Zk.WholeProofPer.wrK pk) L.oR = true →
                P3.ZkSizeChecks.fixedHB pk.pub.sys pk.pub.active pk.pub.logDegrees (Merkle.dimsOf pk.fixed).toList =
                    true →
                  ∀ (ms : List (Merkle.Matrix (P3.Goldilocks ⊕ P3.DomainSep.Salt))) {hfix Q1 Q2 : ℕ},
                    Merkle.maxLogHeight (Merkle.dimsOf ms).toList ≤ hfix →
                      ∀ {St : Type}
                        (A1 :
                          P3.Digest →
                            Oracle.OracleComp P3.ByteOracle.ByteAns
                              (P3.ByteZk.Claims ×
                                Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf pk) (Zk.WholeProof.keyWPer pk) P × St))
                        (A2 : St → ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns Bool),
                        (∀ (d : P3.Digest), (A1 d).QueryBound Q1) →
                          (∀ (st : St) (π : ByteArray), (A2 st π).QueryBound Q2) →
                            |Oracle.Program.realGame
                                    (Zk.WholeProofPer.concreteRel (Zk.WholeProof.keyShape pk.pub) Num₀
                                      (Zk.WholeProof.keyDataPer pk fv) claimsOf pk
                                      (Zk.WholeProofPer.lookupLoss (Zk.WholeProof.keyDataPer pk fv)))
                                    (Zk.WholeProofPer.keyedA1 ms A1) A2
                                    (Zk.WholeProofPer.wholeProve
                                      (Zk.WholeProofPer.circK pk (Zk.WholeProof.keyDataPer pk fv)) pk fuel
                                      (Zk.WholeProofPer.algHonest3N pk
                                        (Zk.WholeProofPer.circK pk (Zk.WholeProof.keyDataPer pk fv))
                                        (Zk.WholeProofPer.numAtOf (Zk.WholeProof.keyDataPer pk fv))
                                        (Zk.WholeProof.keyDataPer pk fv).cl (Zk.WholeProof.keyPre2 pk fv fvi) L W
                                        (Zk.WholeProof.recSc pk.pub (Zk.WholeProof.rOf pk)) Dfin
                                        (Zk.WholeProofPer.fixDeep pk (Zk.WholeProof.keyDataPer pk fv).cl
                                          (Zk.WholeProof.keyPre2 pk fv fvi) (Zk.WholeProof.fpOf pk fv fvi))
                                        claimsOf)
                                      nF (Zk.WholeProof.pubLogMaxHeight pk.pub + 1)
                                      (2 ^ Zk.WholeProof.pubLogMaxHeight pk.pub)) -
                                  Oracle.Program.simGame
                                    (Zk.WholeProofPer.concreteRel (Zk.WholeProof.keyShape pk.pub) Num₀
                                      (Zk.WholeProof.keyDataPer pk fv) claimsOf pk
                                      (Zk.WholeProofPer.lookupLoss (Zk.WholeProof.keyDataPer pk fv)))
                                    (Zk.WholeProofPer.keyedA1 ms A1) A2
                                    (Zk.WholeProofPer.wholeProofSim
                                      (Zk.WholeProofPer.circK pk (Zk.WholeProof.keyDataPer pk fv))
                                      (Zk.WholeProofPer.numOfRec
                                        (Zk.WholeProofPer.numAtOf (Zk.WholeProof.keyDataPer pk fv)))
                                      Zk.WholeProof.MaskFloor.rdAdj pk fuel
                                      (Zk.WholeProofPer.algDummyN pk (Zk.WholeProof.nOf pk) (fun c => Sn ↑c) P
                                        (Zk.WholeProofPer.wrK pk) (Zk.WholeProof.keyDataPer pk fv).cl
                                        (Zk.WholeProof.keyPre2 pk fv fvi) W Dfin)
                                      (Zk.WholeProof.toCRec pk)
                                      (Zk.WholeProofPer.decOf
                                        (Zk.WholeProofPer.circK pk (Zk.WholeProof.keyDataPer pk fv))
                                        (Zk.WholeProofPer.numAtOf (Zk.WholeProof.keyDataPer pk fv)) L)
                                      (Zk.WholeProof.viewMap3 pk (Zk.WholeProof.recSc pk.pub (Zk.WholeProof.rOf pk))
                                        (Zk.WholeProofPer.pqK pk.pub)
                                        (Zk.WholeProofPer.fixDeep pk (Zk.WholeProof.keyDataPer pk fv).cl
                                          (Zk.WholeProof.keyPre2 pk fv fvi) (Zk.WholeProof.fpOf pk fv fvi)))
                                      (Zk.WholeProofPer.algLay2N pk
                                        (Zk.WholeProofPer.circK pk (Zk.WholeProof.keyDataPer pk fv))
                                        (Zk.WholeProofPer.numAtOf (Zk.WholeProof.keyDataPer pk fv))
                                        (Zk.WholeProof.keyDataPer pk fv).cl (Zk.WholeProof.keyPre2 pk fv fvi) L W Dfin)
                                      nF (Zk.WholeProof.pubLogMaxHeight pk.pub + 1)
                                      (2 ^ Zk.WholeProof.pubLogMaxHeight pk.pub)
                                      (Zk.WholeProofPer.hidingStreamBudget pk Sn fuel))| ≤
                              Zk.WholeProof.zkLossD (Zk.WholeProof.pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries
                                (Zk.WholeProof.pubSchedule pk.pub).length
                                (P3.ZkSizeChecks.tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn
                                  (Zk.WholeProofPer.wrK pk))
                                (P3.ZkSizeChecks.c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn
                                  (Zk.WholeProofPer.wrK pk))
                                (Zk.WholeProofPer.kOpenK pk Sn) fuel pk.pub.sys.fri.commitPowBits nF
                                (Zk.WholeProofPer.hidingStreamBudget pk Sn fuel) hfix Q1 Q2
                                (Zk.WholeProofPer.lookupLoss (Zk.WholeProof.keyDataPer pk fv))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProofPer.nizk_hidingSingle_concreteN

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.nizk_hidingSingle_concreteN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.nizk_hidingSingle_concreteN

/--
info: Zk.WholeProof.zkLossD_split_queries : ∀ (lg q nRd TS C1 kOpen fuel cb nF B hfix Q1 Q2 : ℕ) (εL : ℝ),
  Zk.WholeProof.zkLossD lg q nRd TS C1 kOpen fuel cb nF B hfix Q1 Q2 εL =
    Zk.WholeProof.zkLossD lg q nRd TS C1 kOpen fuel cb nF B hfix 0 0 εL +
        (↑Q1 + ↑Q2) * ↑(2 * (nF + 3) * (lg + 1) * 2 ^ lg) / ↑(Fintype.card P3.Wire.Salt) +
      ↑Q1 * ↑(2 * (Zk.WholeProof.memoQD q fuel cb lg nRd TS + B)) / ↑(Fintype.card P3.Digest)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.zkLossD_split_queries

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.zkLossD_split_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.zkLossD_split_queries

/--
info: @Zk.WholeProof.query_budgets_compact : ∀ {lg q nRd TS fuel : ℕ},
  lg ≤ 31 →
    q ≤ 62 →
      nRd ≤ 19 →
        TS ≤ 64 →
          fuel ≤ 2 ^ 64 →
            max (Zk.WholeProof.memoQD q fuel 0 lg nRd TS) (Zk.WholeProof.proverQD q fuel 0 lg nRd TS) ≤ 2 ^ 68
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.query_budgets_compact

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.query_budgets_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.query_budgets_compact

/--
info: @Zk.WholeProof.zkLossD_compact_query_bound : ∀ {lg q nRd TS fuel nF : ℕ},
  lg ≤ 31 →
    q ≤ 62 →
      nRd ≤ 19 →
        TS ≤ 64 →
          fuel ≤ 2 ^ 64 →
            nF ≤ 19 →
              ∀ (C1 kOpen hfix Q1 Q2 : ℕ) (εL : ℝ),
                have B := max (Zk.WholeProof.memoQD q fuel 0 lg nRd TS) (Zk.WholeProof.proverQD q fuel 0 lg nRd TS);
                Zk.WholeProof.zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2 εL ≤
                  Zk.WholeProof.zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix 0 0 εL + (↑Q1 + ↑Q2) / 2 ^ 185
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_query_bound

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_query_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_query_bound

/--
info: @Zk.WholeProof.zkLossD_compact_total : ∀ {lg q nRd TS C1 kOpen fuel nF hfix : ℕ},
  lg ≤ 31 →
    q ≤ 62 →
      nRd ≤ 19 →
        TS ≤ 64 →
          C1 ≤ 64 →
            kOpen ≤ 64 →
              fuel ≤ 2 ^ 64 →
                nF ≤ 19 →
                  hfix ≤ 31 →
                    ∀ (Q1 Q2 : ℕ) (εL : ℝ),
                      have B :=
                        max (Zk.WholeProof.memoQD q fuel 0 lg nRd TS) (Zk.WholeProof.proverQD q fuel 0 lg nRd TS);
                      Zk.WholeProof.zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2 εL ≤
                        1 / 2 ^ 109 + εL + (↑Q1 + ↑Q2) / 2 ^ 185
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_total

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_total

/--
info: @Zk.WholeProof.zkLossD_compact_total_short_fuel : ∀ {lg q nRd TS C1 kOpen fuel nF hfix : ℕ},
  lg ≤ 31 →
    q ≤ 62 →
      nRd ≤ 19 →
        TS ≤ 64 →
          C1 ≤ 64 →
            kOpen ≤ 64 →
              fuel ≤ 2 ^ 37 →
                nF ≤ 19 →
                  hfix ≤ 31 →
                    ∀ (Q1 Q2 : ℕ) (εL : ℝ),
                      have B :=
                        max (Zk.WholeProof.memoQD q fuel 0 lg nRd TS) (Zk.WholeProof.proverQD q fuel 0 lg nRd TS);
                      Zk.WholeProof.zkLossD lg q nRd TS C1 kOpen fuel 0 nF B hfix Q1 Q2 εL ≤
                        1 / 2 ^ 126 + εL + (↑Q1 + ↑Q2) / 2 ^ 185
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_total_short_fuel

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_total_short_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.zkLossD_compact_total_short_fuel

/--
info: P3.ZkSizeChecks.compactLossShapeB_iff : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (active : Array Bool)
  (ld : Array ℕ) (slices : ℕ → ℕ) (wr nF hfix : ℕ),
  P3.ZkSizeChecks.compactLossShapeB sys active ld slices wr nF hfix = true ↔
    sys.fri.commitPowBits = 0 ∧
      P3.ZkConcreteChecks.logMax sys active ld ≤ 31 ∧
        sys.fri.numQueries ≤ 62 ∧
          (P3.ZkConcreteChecks.sched sys active ld).length ≤ 19 ∧
            P3.ZkSizeChecks.tsPer sys active ld slices wr ≤ 64 ∧
              P3.ZkSizeChecks.c1Per sys active ld slices wr ≤ 64 ∧
                P3.ZkSizeChecks.kOpenPer sys active ld slices wr ≤ 64 ∧ nF ≤ 19 ∧ hfix ≤ 31
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkSizeChecks.compactLossShapeB_iff

/--
info: 'Cryptix.CertiFRI.P3.ZkSizeChecks.compactLossShapeB_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkSizeChecks.compactLossShapeB_iff

/--
info: Zk.WholeProofPer.Generated.loss_le_of_compactLossShapeB : ∀ (pub : P3.ByteZk.SinglePublic)
  (T : P3.FixedKeygen.FixedTrace P3.Goldilocks) (Sn : ℕ → ℕ) (fuel nF hfix Q1 Q2 : ℕ) (d : P3.Digest),
  fuel ≤ 2 ^ 64 →
    (have pk := Zk.RootSetup.generatedKey pub T d;
      P3.ZkSizeChecks.compactLossShapeB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (Zk.WholeProofPer.wrK pk) nF
          hfix =
        true) →
      Zk.WholeProofPer.Generated.loss pub T Sn fuel nF hfix Q1 Q2 d ≤
        (1 / 2 ^ if fuel ≤ 2 ^ 37 then 126 else 109) +
            Zk.WholeProofPer.lookupLoss
              (Zk.WholeProof.keyDataPer (Zk.RootSetup.generatedKey pub T d)
                (Zk.WholeProof.fvT (Zk.RootSetup.generatedKey pub T d) T)) +
          (↑Q1 + ↑Q2) / 2 ^ 185
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss_le_of_compactLossShapeB

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss_le_of_compactLossShapeB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss_le_of_compactLossShapeB

end Cryptix.CertiFRI.Audit128
