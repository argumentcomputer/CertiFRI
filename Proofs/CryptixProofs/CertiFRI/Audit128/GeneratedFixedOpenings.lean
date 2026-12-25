import CryptixProofs.CertiFRI.Exec.Zk.HidingGeneratedFixedOpenings

/-!
# Fixed tables and the polynomials opened by the generated hiding key

The generated Merkle matrices equal the executable doubled-domain matrices. A successful
fixed-layout check on the template identifies their rows with the fixed-opening polynomials
for every sampled root.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @Zk.RootSetup.fixedOpeningMats : {D : Type} →
  Stark.System P3.Goldilocks D →
    P3.FixedKeygen.FixedTrace P3.Goldilocks → List (P3.FixedKeygen.RowsMatrix P3.Goldilocks)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.fixedOpeningMats

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.fixedOpeningMats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.fixedOpeningMats

/--
info: @Zk.RootSetup.fixedMatsZkF_eq_fixedOpeningMats : ∀ {D : Type} (sys : Stark.System P3.Goldilocks D)
  (T : P3.FixedKeygen.FixedTrace P3.Goldilocks),
  Exec.Stark.fixedMatsZkF P3.GoldilocksExt3.starkModel sys T =
    List.map P3.FixedKeygenEq.toMatrix (Zk.RootSetup.fixedOpeningMats sys T)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.fixedMatsZkF_eq_fixedOpeningMats

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.fixedMatsZkF_eq_fixedOpeningMats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.fixedMatsZkF_eq_fixedOpeningMats

/--
info: Zk.RootSetup.generatedKey_fixedOpeningMats : ∀ (pub : P3.ByteZk.SinglePublic)
  (T : P3.FixedKeygen.FixedTrace P3.Goldilocks) (d : P3.Digest),
  (Zk.RootSetup.generatedKey pub T d).fixed =
    List.map P3.FixedKeygenEq.toMatrix (Zk.RootSetup.fixedOpeningMats pub.sys T)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedOpeningMats

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedOpeningMats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedOpeningMats

/--
info: Zk.RootSetup.fixLayB_withFixedCommit : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  (d d' : P3.Digest),
  P3.ZkFixedChecks.fixLayB (pub.sys.withFixedCommit d) pub.active pub.logDegrees T
      (Zk.RootSetup.fixedOpeningMats pub.sys T) =
    P3.ZkFixedChecks.fixLayB (pub.sys.withFixedCommit d') pub.active pub.logDegrees T
      (Zk.RootSetup.fixedOpeningMats pub.sys T)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.fixLayB_withFixedCommit

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.fixLayB_withFixedCommit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.fixLayB_withFixedCommit

/--
info: Zk.RootSetup.generatedKey_fixedRows : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  (d : P3.Digest),
  P3.ZkFixedChecks.fixLayB (pub.sys.withFixedCommit default) pub.active pub.logDegrees T
        (Zk.RootSetup.fixedOpeningMats pub.sys T) =
      true →
    ∀ (j : ℕ) (m : Merkle.Matrix P3.Goldilocks),
      (Zk.RootSetup.generatedKey pub T d).fixed[j]? = some m →
        have pk := Zk.RootSetup.generatedKey pub T d;
        m.logHeight = Zk.WholeProof.hgtOf pk.pub 3 j ∧
          ∀ r < 2 ^ m.logHeight,
            m.row r =
              Zk.WholeProof.ldeRow (Zk.WholeProof.pubLogMaxHeight pk.pub) m.logHeight
                (Zk.WholeProof.fpOf pk (Zk.WholeProof.fvT pk T) (Zk.WholeProof.fviT T) j) r
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedRows

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedRows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedRows

/--
info: Zk.RootSetup.generatedKey_keyOk3 : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  (d : P3.Digest) {P : ℕ} {w S : Fin (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T d)) → ℕ}
  (D : Zk.WholeProof.NumDataPer (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T d)) w),
  P3.ZkConcreteChecks.shapeB pub.active pub.logDegrees = true →
    P3.ZkFixedChecks.slotsB pub.sys = true →
      P3.ZkFixedChecks.fixLayB (pub.sys.withFixedCommit default) pub.active pub.logDegrees T
            (Zk.RootSetup.fixedOpeningMats pub.sys T) =
          true →
        let pk := Zk.RootSetup.generatedKey pub T d;
        Zk.WholeProofPer.KeyOk3 (Zk.WholeProofPer.circK pk D) pk
          (Zk.WholeProof.keyPre2 pk (Zk.WholeProof.fvT pk T) (Zk.WholeProof.fviT T))
          (Zk.WholeProof.fpOf pk (Zk.WholeProof.fvT pk T) (Zk.WholeProof.fviT T))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.generatedKey_keyOk3

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey_keyOk3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey_keyOk3

end Cryptix.CertiFRI.Audit128
