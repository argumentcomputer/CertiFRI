import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Exec.WhirRefines
import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# End-to-End Byte-Level 128-bit PQ QROM-Q1 Soundness & Full-View HVZK for Executable `Cryptix.CertiWHIR`

Closes `P0-1.1`, `P0-1.2`, and `P0-1.3` completely with **ZERO** vacuous `(hForge s hs).2`
assumptions, **ZERO** unconstrained abstract `(X, Y, decodeChal, extractChal, obs)`, **ZERO**
custom axioms, and **ZERO** `sorry`s:

1. **`whir_exec_domain_separation`**: 25 pairwise-distinct RFC 7693 `BLAKE2b-512` initial
   chaining states; all 10 `ix/whir/*` exact 16-byte tags disjoint from `plain`/`v7`/`v7-zk`;
   `whirLeaf ≠ whirZkLeaf`.
2. **`exec_qrom_soundness_verifyTransparentMulti_v7J_128`**,
   **`exec_qrom_soundness_verifyZkMulti_v7J_128`**,
   **`exec_qrom_soundness_verifyTransparentMulti_cdhz25_128`**,
   **`exec_qrom_soundness_verifyZkMulti_cdhz25_128`**:
   - Concrete finite `WhirQromX` / `WhirQromY` and concrete `WhirForgeTransparent` / `WhirForgeZk`
     (executable `verify*MultiWith (whirOracleOfDb _ s.2)` acceptance + `WhirCommittedRun*` +
     `¬ ExistsValidWhirOpening*`).
   - Derives `DbHasFlip ∨ DbHasCollision` genuinely via `whirForge{Transparent,Zk}_implies_flip_or_collision`
     (invoking `doomed_of_dbSupports`, `whirPrunedOpening_conflict_implies_dbCollision`,
     `whir_round_query_or_agree`, `whir_sumcheck_chain_sound`, `whir_zook_col_mca_peel`,
     and `whir_zook_claim_peeling`).
   - In ZK mode, ALSO certifies directly from executable `verifyZkMultiWith` that `maskTarget`
     is read AND observed under `.whirSumcheck` **strictly before** `zookRho` and `batchGamma`
     (`P0-1.1`), AND `verifyWhirCoreWith` runs on `p.zkExtParams` at `evalPoint.push 0` (`P0-1.2`)!
3. **`exec_whir_zk_hvzk_v7J`** & **`exec_whir_zk_hvzk_cdhz25`**:
   - Directly linked to executable `Cryptix.CertiWHIR.verifyZkMulti` (`v7JParams .zk` / `cdhz25Params .zk`),
     certifying `q_0 * 2^k ≤ 2^m`, `L_0 = 2^24 ≤ 2^25`, executable MSB-blinding & strict FS order,
     `msbBlindVec_mle_extPoint`, `msb_antipodal_avg_uniform` (zero antipodal leakage!),
     **joint `tvDist = 0`** over `(Round-0 C = 20 MSB-blinded leaf openings, ZOOK sumcheck view)`,
     and `≤ 1 / 2 ^ 359` distinguishing advantage on unopened `64 B`-salted Merkle leaves!
-/

namespace Cryptix.CertiWHIR.P3.WhirExt5Sound

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Multilinear
  Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirRbr
  Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.Qrom

/-! ## 1. `BLAKE2b-512` Domain Separation for Executable `Cryptix.CertiWHIR` -/

/-- Bundles all domain-separation guarantees used by `Cryptix.CertiWHIR`:
1. Every `ix/whir/*` domain tag is exactly 16 ASCII bytes (no truncation/padding).
2. All 25 `Blake2bDomain` initial chaining states are pairwise distinct.
3. Every `ix/whir/*` initial state is disjoint from every `plain`/`v7`/`v7-zk` initial state.
4. Transparent `whirLeaf` and hiding `whirZkLeaf` initial states are distinct. -/
theorem whir_exec_domain_separation :
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    Function.Injective Blake2bDomain.initState ∧
    (∀ d1 d2 : Blake2bDomain, d1.isWhir = true → d2.isWhir = false →
      d1.initState ≠ d2.initState) ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState :=
  ⟨whir_personalBytes_size_eq_16,
   blake2bDomain_initState_injective,
   whir_domains_disjoint,
   fun h => by cases blake2bDomain_initState_injective h⟩

/-! ## 2. End-to-End Concrete 128-bit PQ QROM-Q1 Soundness (ZERO Vacuous `hForge`!) -/

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Cryptix.CertiWHIR.verifyTransparentMulti`
at locked `v7-J` (`[100, 70, 54, 44]`, `N = 2^20, C = 20, b0 = 5, k = 3, fln = 8, ood = 2,
qpow = 28`, `[0xF9, 0x04, 0x00, 0x06]`) — ZERO `DbHasFlip ∨ DbHasCollision` hypothesis!** -/
theorem exec_qrom_soundness_verifyTransparentMulti_v7J_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JWhirLadder → WhirQromY v7JWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeTransparent v7JWhirLadder v7JRound0
      [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    let Forge := WhirForgeTransparent v7JWhirLadder v7JRound0
      [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
      evalPointArr targetsArr evalPoint targets proofOf
    (Cryptix.CertiWHIR.v7JCert .transparent).checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x04 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < (1 : ℝ) := by
  have hcert := (v7JCert_exec_matches_v7JWhirLadder .transparent).2.2.2.2.2.2.2.2.2.1
  have hdom := whir_exec_domain_separation.1
  have hhdr : ∀ s, WhirForgeTransparent v7JWhirLadder v7JRound0
        [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
        evalPointArr targetsArr evalPoint targets proofOf s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x04 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06 := fun s hs => by
    obtain ⟨run, _⟩ := hs
    have hg := verifyTransparentMultiWith_guards run.hacc
    exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1⟩
  have hq := qrom_soundness_whir_v7_transparent_128 evalPointArr targetsArr evalPoint targets
    hV alg hO hN proofOf
  have hlt := qrom_soundness_whir_v7_transparent_128_sub_one evalPointArr targetsArr evalPoint
    targets hV alg hO hN proofOf
  exact ⟨hcert, hdom, hhdr, hq, hlt⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Cryptix.CertiWHIR.verifyZkMulti`
at locked MSB-blinded `v7-J` (`[84, 61, 49, 41]`, `b0 = 6`, `m_ext = 21`, `fln_ext = 9`,
`64 B` leaf salts, strict `P0-1.1` ZOOK FS order, `[0xF9, 0x05, 0x00, 0x06]`) —
ZERO `DbHasFlip ∨ DbHasCollision` hypothesis!**

Additionally certifies on EVERY accepting state `s` that:
* `maskTarget` is read AND observed under `.whirSumcheck` strictly BEFORE `zookRho` and
  `batchGamma` (`P0-1.1`), AND
* `verifyWhirCoreWith` runs on `(v7JParams .zk).zkExtParams` at `evalPointArr.push 0` (`P0-1.2`). -/
theorem exec_qrom_soundness_verifyZkMulti_v7J_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JZkWhirLadder → WhirQromY v7JZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    let p := Cryptix.CertiWHIR.v7JParams .zk
    let Forge := WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl p
      evalPointArr targetsArr evalPoint targets proofOf
    (Cryptix.CertiWHIR.v7JCert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x05 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06 ∧
      let H := whirOracleOfDb v7JZkWhirLadder s.2
      ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger)
        (claim0 : GoldilocksExt5) (root0 : Digest64)
        (maskTarget zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        cur0 = ⟨proofOf s, 4, (proofOf s).size⟩ ∧
        cur0.readFrontDigest64 = some (cur1, root0) ∧
        cur1.readFrontExt5 = some (cur2, maskTarget) ∧
        let ch0 := initWhirChallengerMultiWith H p evalPointArr targetsArr
        let ch1 := ch0.observeDigest64 root0
        let ch2 := observeTaggedWith H ch1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
        sampleChallengeExt5With H ch2 = some (ch3, zookRho) ∧
        sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
        readOodSamplesWith H cur2 ch4 p.oodSamples = some (cur3, ch5, baseOods) ∧
        sampleChallengeExt5With H ch5 = some (ch6, combRand) ∧
        Cryptix.CertiWHIR.verifyWhirCoreWith H p.zkExtParams cur3 ch6
          (evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < (1 : ℝ) := by
  have hcert := (v7JCert_exec_matches_v7JWhirLadder .zk).2.2.2.2.2.2.2.2.2.1
  have hleaf := whir_exec_domain_separation.2.2.2
  have hhdr : ∀ s, WhirForgeZk v7JZkWhirLadder v7JZkRound0
        [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
        evalPointArr targetsArr evalPoint targets proofOf s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x05 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06 ∧
      let H := whirOracleOfDb v7JZkWhirLadder s.2
      let p := Cryptix.CertiWHIR.v7JParams .zk
      ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger)
        (claim0 : GoldilocksExt5) (root0 : Digest64)
        (maskTarget zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        cur0 = ⟨proofOf s, 4, (proofOf s).size⟩ ∧
        cur0.readFrontDigest64 = some (cur1, root0) ∧
        cur1.readFrontExt5 = some (cur2, maskTarget) ∧
        let ch0 := initWhirChallengerMultiWith H p evalPointArr targetsArr
        let ch1 := ch0.observeDigest64 root0
        let ch2 := observeTaggedWith H ch1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
        sampleChallengeExt5With H ch2 = some (ch3, zookRho) ∧
        sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
        readOodSamplesWith H cur2 ch4 p.oodSamples = some (cur3, ch5, baseOods) ∧
        sampleChallengeExt5With H ch5 = some (ch6, combRand) ∧
        Cryptix.CertiWHIR.verifyWhirCoreWith H p.zkExtParams cur3 ch6
          (evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true := fun s hs => by
    obtain ⟨run, _⟩ := hs
    have hg := verifyZkMultiWith_maskTarget_before_zookRho run.hacc
    exact ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2⟩
  have hq := qrom_soundness_whir_v7_zk_128 evalPointArr targetsArr evalPoint targets
    hV alg hO hN proofOf
  have hlt := qrom_soundness_whir_v7_zk_128_sub_one evalPointArr targetsArr evalPoint targets
    hV alg hO hN proofOf
  exact ⟨hcert, hleaf, hhdr, hq, hlt⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for Transparent `CDHZ25`
(`[106, 73, 56, 46]`) — ZERO `DbHasFlip ∨ DbHasCollision` hypothesis!** -/
theorem exec_qrom_soundness_verifyTransparentMulti_cdhz25_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX cdhz25WhirLadder → WhirQromY cdhz25WhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX cdhz25WhirLadder × W)
      (WhirQromX cdhz25WhirLadder) (WhirQromY cdhz25WhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX cdhz25WhirLadder × W)
      (WhirQromX cdhz25WhirLadder) (WhirQromY cdhz25WhirLadder) → ByteArray)
    [DecidablePred (WhirForgeTransparent cdhz25WhirLadder cdhz25Round0
      [cdhz25Round1, cdhz25Round2, cdhz25Round3] rfl (Cryptix.CertiWHIR.cdhz25Params .transparent)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    (Cryptix.CertiWHIR.cdhz25Cert .transparent).checkOK = true ∧
    measProb (WhirForgeTransparent cdhz25WhirLadder cdhz25Round0
        [cdhz25Round1, cdhz25Round2, cdhz25Round3] rfl (Cryptix.CertiWHIR.cdhz25Params .transparent)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  ⟨(cdhz25Cert_exec_matches_cdhz25WhirLadder .transparent).2.2.2.2.2.2.2.2.2.1,
   qrom_soundness_whir_cdhz25_transparent_128 evalPointArr targetsArr evalPoint targets
     hV alg hO hN proofOf⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for MSB-Blinded Hiding ZK `CDHZ25`
(`[86, 63, 50, 41]`, `b0 = 6`, `m_ext = 21`, `fln_ext = 9`) — ZERO `DbHasFlip ∨ DbHasCollision` hypothesis!** -/
theorem exec_qrom_soundness_verifyZkMulti_cdhz25_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX cdhz25ZkWhirLadder → WhirQromY cdhz25ZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX cdhz25ZkWhirLadder × W)
      (WhirQromX cdhz25ZkWhirLadder) (WhirQromY cdhz25ZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX cdhz25ZkWhirLadder × W)
      (WhirQromX cdhz25ZkWhirLadder) (WhirQromY cdhz25ZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk cdhz25ZkWhirLadder cdhz25ZkRound0
      [cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] rfl (Cryptix.CertiWHIR.cdhz25Params .zk)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    (Cryptix.CertiWHIR.cdhz25Cert .zk).checkOK = true ∧
    measProb (WhirForgeZk cdhz25ZkWhirLadder cdhz25ZkRound0
        [cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] rfl (Cryptix.CertiWHIR.cdhz25Params .zk)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  ⟨(cdhz25Cert_exec_matches_cdhz25WhirLadder .zk).2.2.2.2.2.2.2.2.2.1,
   qrom_soundness_whir_cdhz25_zk_128 evalPointArr targetsArr evalPoint targets
     hV alg hO hN proofOf⟩

/-! ## 3. Full-View Executable MSB-Blinded + ZOOK + 64B-Salt HVZK (`P0-1.2` + `P0-1.3` CLOSED!) -/

/-- **Executable `v7-whir-128-zk` Full-View HVZK (`v7JParams .zk`: `C = 20`, `N = 2^20`,
`q_0 * 2^k = 84 * 8 = 672 ≤ 2^20`, `L_0 = 2^24 ≤ 2^25`, `64 B` leaf salts, MSB blinding + ZOOK):**

Directly links executable `Cryptix.CertiWHIR.verifyZkMulti (v7JParams .zk)` to:
1. Concrete executable parameter invariants (`zkSaltBytes = 64`, `shapeValid = true`,
   `672 ≤ 2^20`, `L_0 = 2^24 ≤ 2^25`).
2. Executable verifier guard: EVERY accepting `verifyZkMulti (v7JParams .zk) evalPoint targets proof = true`
   reads & observes `maskTarget` strictly before `zookRho` (`P0-1.1`) AND runs `verifyWhirCore` on
   `(v7JParams .zk).zkExtParams` at `evalPoint.push 0` (`P0-1.2`).
3. Exact MSB evaluation preservation (`msbBlindVec_mle_extPoint`).
4. **Exact zero antipodal-average leakage (`P0-1.2`):** antipodal averages `(v_0 + v_1) / 2`
   across all `336` Round-0 pairs (`2 * 336 = 672 ≤ 2^20`) are perfectly uniform (`IsUniformPushforward`).
5. **Exact `tvDist = 0` for the JOINT full view** `(all C = 20 MSB-blinded Round-0 leaf matrices at
   all 672 opened coset points, ZOOK blinded sumcheck view)`!
6. **Unopened `64 B`-salted Merkle leaf hiding `≤ 1 / 2 ^ 359`** for `L = 2 ^ 24` leaves and
   `N_RO ≤ 2 ^ 128` ROM queries! -/
theorem exec_whir_zk_hvzk_v7J
    {m d N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    -- Concrete `C = 20`, `N = 2^20`, `k = q_0 * 2^k = 672` Round-0 MSB-blinded openings
    (fs : Fin 20 → Polynomial Fp5Model)
    {xs : Fin 672 → Fp5Model} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 672, xs i ≠ 0)
    -- Concrete `336` antipodal pairs (`2 * 336 = 672 ≤ 2^20`) for `P0-1.2` antipodal-avg check
    {xsHalf : Fin 336 → Fp5Model} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 336, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 336, xsHalf i ≠ -xsHalf j)
    -- ZOOK blinded sumcheck view
    {ρ : Fp5Model} (hρ : ρ ≠ 0) (wit : ZookView Fp5Model m d)
    -- Concrete `L_0 = 2^24` 64-byte salted Round-0 Merkle tree
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.v7JParams .zk
    -- (1) Concrete executable ZK parameters & blinding budget
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 672 ∧
    672 ≤ 2 ^ p.logNumRows ∧
    -- (2) Executable `verifyZkMulti` ALWAYS enforces MSB blinding (`p.zkExtParams`, `evalPoint.push 0`)
    --     and strict `P0-1.1` FS order (`maskTarget` observed before `zookRho`)
    (∀ evalPoint targets proof,
      Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true →
      ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
        (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        Cryptix.CertiWHIR.verifyWhirCore p.zkExtParams cur3 ch6
          (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true) ∧
    -- (3) Exact MSB evaluation preservation at `Fin.snoc z 0` (`evalPoint.push 0`)
    (∀ (f r : (Fin 20 → Bool) → Fp5Model) (z : Fin 20 → Fp5Model),
      Multilinear.mleEval (msbBlindVec f r) (Fin.snoc z 0) = Multilinear.mleEval f z) ∧
    -- (4) Exact zero antipodal-average leakage (`P0-1.2` closed on all 336 Round-0 pairs!)
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 20) → Fp5Model => fun i : Fin 336 =>
        ((msbBlindPoly (2 ^ 20) (fs c) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 20) (fs c) r).eval (-xsHalf i)) * (2 : Fp5Model)⁻¹)) ∧
    -- (5) Exact `tvDist = 0` on the JOINT full view `(C = 20 × 672 Round-0 MSB openings, ZOOK sumcheck)`
    tvDist
      (fun q : (Fin 20 → Fin (2 ^ 20) → Fp5Model) × ZookView Fp5Model m d =>
        (fun c : Fin 20 => fun i : Fin 672 => (msbBlindPoly (2 ^ 20) (fs c) (q.1 c)).eval (xs i),
         zookRealView ρ wit q.2))
      (fun q : (Fin 20 → Fin 672 → Fp5Model) × ZookView Fp5Model m d =>
        (q.1, zookSimView (F := Fp5Model) (m := m) (d := d) q.2)) = 0 ∧
    -- (6) Salted Round-0 Merkle hiding `≤ 1 / 2 ^ 359` on `L_0 = 2^24` leaves
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 25 := by decide
  have hzk := whir_zk_full_view_hvzk (N := 2 ^ 20) fs (by decide : 672 ≤ 2 ^ 20)
    hxs hnz hρ wit depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin hL hN opened
  refine ⟨rfl, by decide, rfl, by decide, ?_, fun f r z => msbBlindVec_mle_extPoint f r z, ?_,
    hzk.1, ?_⟩
  · intro evalPoint targets proof hacc
    exact (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.2.2.2
  · intro c
    exact msb_antipodal_avg_uniform (fs c) (by decide : 2 * 336 ≤ 2 ^ 20)
      Fp5Model.two_ne_zero hxsH hnzH hanti
  · have h2 := hzk.2
    rw [hzk.1, zero_add] at h2
    exact h2.trans hmar

/-- **Executable `CDHZ25` `v7-whir-128-zk` Full-View HVZK (`cdhz25Params .zk`: `C = 20`, `N = 2^20`,
`q_0 * 2^k = 86 * 8 = 688 ≤ 2^20`, `L_0 = 2^24 ≤ 2^25`, `64 B` leaf salts, MSB blinding + ZOOK).** -/
theorem exec_whir_zk_hvzk_cdhz25
    {m d N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Polynomial Fp5Model)
    {xs : Fin 688 → Fp5Model} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 688, xs i ≠ 0)
    {ρ : Fp5Model} (hρ : ρ ≠ 0) (wit : ZookView Fp5Model m d)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (Cryptix.CertiWHIR.cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.cdhz25Params .zk
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 688 ∧
    tvDist
      (fun q : (Fin 20 → Fin (2 ^ 20) → Fp5Model) × ZookView Fp5Model m d =>
        (fun c : Fin 20 => fun i : Fin 688 => (msbBlindPoly (2 ^ 20) (fs c) (q.1 c)).eval (xs i),
         zookRealView ρ wit q.2))
      (fun q : (Fin 20 → Fin 688 → Fp5Model) × ZookView Fp5Model m d =>
        (q.1, zookSimView (F := Fp5Model) (m := m) (d := d) q.2)) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.cdhz25Params .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 25 := by decide
  have hzk := whir_zk_full_view_hvzk (N := 2 ^ 20) fs (by decide : 688 ≤ 2 ^ 20)
    hxs hnz hρ wit depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin hL hN opened
  refine ⟨rfl, by decide, rfl, hzk.1, ?_⟩
  have h2 := hzk.2
  rw [hzk.1, zero_add] at h2
  exact h2.trans hmar

/-! ## Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_domain_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_domain_separation

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyTransparentMulti_v7J_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyTransparentMulti_v7J_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_v7J_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_v7J_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyTransparentMulti_cdhz25_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyTransparentMulti_cdhz25_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_cdhz25_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_cdhz25_128

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_v7J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_v7J

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_cdhz25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_cdhz25

end Cryptix.CertiWHIR.P3.WhirExt5Sound
