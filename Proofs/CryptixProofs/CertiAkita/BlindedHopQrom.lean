import CryptixProofs.CertiAkita.BlindedHop

/-!
# 128-bit QROM-Q1 curve for the revised M22 opening verifier

This records the precise WHIR event. The point and column targets are
fixed before the oracle experiment. WHIR charges acceptance without a
valid polynomial opening in the recorded database. This does not yet
cover extracting bytes from an outer proof, an Ix claim or an extra
MSB-half mask opening.
-/

namespace Cryptix.CertiAkita.BlindedHop

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

theorem query_reserve : whirVerifierQueryBound = 32768 := rfl

/-- The verifier in the experiment is the oracle-parametric version of
the ordinary ZK multi-column verifier at this same certificate. -/
theorem specialize (point targets : Array GoldilocksExt5) (b : ByteArray) :
    verifyZkMultiWith blake2bWhirOracle (context point targets).p
      (context point targets).evalPointArr (context point targets).targetsArr b =
    verifyZkMulti cert.params point targets b := rfl

/-- An accepting packet always authenticates the mask target before the
two challenges. The core checks 23 variables with the extra coordinate
fixed to zero. These are inner WHIR bytes, with the WHIR ZK header. -/
theorem accepted {H : WhirHashOracle} {point targets : Array GoldilocksExt5} {b : ByteArray}
    (h : verifyZkMultiWith H cert.params point targets b = true) :
    point.size = 22 ∧ targets.size = 20 ∧
    4 ≤ b.size ∧ b[0]! = 0xf9 ∧ b[1]! = 0x05 ∧ b[2]! = 0x00 ∧ b[3]! = 0x06 ∧
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger)
      (claim : GoldilocksExt5) (root : Digest64) (mask rho gamma : GoldilocksExt5)
      (oods : Array (GoldilocksExt5 × GoldilocksExt5)) (comb : GoldilocksExt5),
      cur0 = ⟨b,4,b.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1,root) ∧ cur1.readFrontExt5 = some (cur2,mask) ∧
      let ch0 := initWhirChallengerMultiWith H cert.params point targets
      let ch1 := ch0.observeDigest64 root
      let ch2 := observeTaggedWith H ch1 .whirSumcheck (GoldilocksExt5.pushBytes .empty mask)
      sampleChallengeExt5With H ch2 = some (ch3,rho) ∧
      sampleChallengeExt5With H ch3 = some (ch4,gamma) ∧
      readOodSamplesWith H cur2 ch4 2 = some (cur3,ch5,oods) ∧
      sampleChallengeExt5With H ch5 = some (ch6,comb) ∧
      verifyWhirCoreWith H cert.params.activeParams cur3 ch6
        (point.push GoldilocksExt5.zero) claim root gamma oods comb (some rho) = true :=
  (verifyZkMultiWith_maskTarget_before_zookRho h).2.2.2

/-- Keep the existing database witness and root in the statement. -/
theorem forge_iff {A : Type*} (point targets : Array GoldilocksExt5)
    (proofOf : A → ByteArray) (st : COState A WhirQromX WhirQromY) :
    WhirForgeZkGen (context point targets) proofOf st ↔
      ∃ root, proofRoot0 (proofOf st.1) = some root ∧
        verifyZkMultiWith (whirOracleOfDbFor 5 st.2) cert.params point targets (proofOf st.1) = true ∧
        ¬ ExistsValidWhirOpeningZk st.2 cert.params ((context point targets).rcAt 0)
          point targets root := Iff.rfl

variable {W : Type*} [Fintype W] (point targets : Array GoldilocksExt5)
  {advU : ℕ → QState (WhirQromX × (WhirQromY × W)) → QState (WhirQromX × (WhirQromY × W))}
  (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (WhirQromX × (WhirQromY × W))} (hψ : IsUnitState ψ₀)
  {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv)
  (proofOf : WhirQromX × (WhirQromY × W) → ByteArray)
  [DecidablePred (WhirForgeZkGen (context point targets)
    (fun s : VerState WhirQromX WhirQromY W Nv => proofOf (verSavedAdv s)))]

include hNv in
/-- Retain the 62/64 coefficient from the generic database reduction.
The verifier query reserve is included in the sum. -/
theorem qrom_bound (hN : Q + Nv ≤ 2 ^ 128) :
    measProb
      (WhirForgeZkGen (context point targets)
        (fun s : VerState WhirQromX WhirQromY W Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen (context point targets) proofOf hAdvU hψ Q Nv) ≤
    (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have ok := context_ok point targets
  exact runVerifierInQromGen_measProb_le ok proofOf hAdvU hψ hNv hN _
    (fun s D recorded forged => whirForgeZkGen_implies_bad_of_allQueries ok rfl
      (fun st => proofOf (verSavedAdv st)) s D recorded forged)

include hNv in
theorem qrom_bound_64 (hN : Q + Nv ≤ 2 ^ 64) :
    measProb
      (WhirForgeZkGen (context point targets)
        (fun s : VerState WhirQromX WhirQromY W Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen (context point targets) proofOf hAdvU hψ Q Nv) ≤
    1 / (2 : ℝ) ^ 128 :=
  qrom_soundness_whir_gen_zk_128_decay (context_ok point targets) rfl hAdvU hψ
    (s := 64) (by decide) hNv hN proofOf

end Cryptix.CertiAkita.BlindedHop
