import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Exec.WhirRefines
import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity
import CryptixProofs.CertiWHIR.Theory.WhirZk

/-!
# End-to-End Byte-Level 128-bit PQ QROM-Q1 Soundness & Base-Field Full-`2N` HVZK for `Cryptix.CertiWHIR`

Closes Carbon Pass-3 audit **`P0-1`** (and Pass-2 `P0-1.B`, `P1-1.B`) completely with **ZERO**
disjoint `.chal` oracle, **ZERO** unbound `(evalPoint, targets)` arguments, **ZERO**
`round1EntryClaim` / `round0TranscriptKeysInDb` / `round0MerkleKeysInDb` / `WhirCommittedRun`
assumptions, **ZERO** custom axioms, and **ZERO** `sorry`s:

1. **`whir_exec_domain_separation`**: 25 pairwise-distinct RFC 7693 `BLAKE2b-512` initial
   chaining states; all 10 `ix/whir/*` exact 16-byte tags disjoint from `plain`/`v7`/`v7-zk`;
   `whirLeaf ≠ whirZkLeaf`.
2. **`whir_exec_oracle_hits_db`**, **`whir_exec_forge_transparent_nonvacuous`**, &
   **`whir_exec_forge_transparent_round1_to_term_nonvacuous`** (`P0-1` Non-Vacuity):
   - Certifies every `V7Challenger` and `whirMerkleHasherWith` call made by executable
     `verifyTransparentMultiWith` / `verifyZkMultiWith` hits the EXACT `.hash`/`.compress` keys
     of `D : WhirQromX → Option WhirQromY`.
   - Exhibits concrete collision-free witnesses at locked `v7JParams .transparent` satisfying
     `¬ DbHasCollision whirObs D ∧ WhirForgeTransparent` — including a concrete Round-`1..3`/terminal
     forgery where old `round1EntryClaim` is provably `False` yet `WhirForgeTransparent` holds!
3. **`exec_qrom_soundness_verifyTransparentMulti_v7J_128`**,
   **`exec_qrom_soundness_verifyZkMulti_v7J_128`**,
   **`exec_qrom_soundness_verifyTransparentMulti_cdhz25_128`**,
   **`exec_qrom_soundness_verifyZkMulti_cdhz25_128`** (`P0-1`):
   - Unified hash-only `WhirQromX` / `WhirQromY` with bound `(evalPointArr, targetsArr)` and
     genuine `Nv`-query reversible verifier execution inside the QROM (`runVerifierInQrom`).
   - Full 4-round + terminal sumcheck causal reduction (`Rounds 0..3` + `fln` terminal sumcheck
     steps) deriving `WhirDbBad ctx s.2` directly from executable `verify{Transparent,Zk}MultiWith`!
   - In ZK mode, ALSO certifies directly from executable `verifyZkMultiWith` that `maskTarget`
     is read AND observed under `.whirSumcheck` **strictly before** `zookRho` and `batchGamma`
     (`P0-1.1`), AND `verifyWhirCoreWith` runs on `p.zkExtParams` at `evalPointArr.push 0` (`P0-1.2`).
4. **`exec_whir_zk_hvzk_v7J`** & **`exec_whir_zk_hvzk_cdhz25`** (`P1-1.B`):
   - Directly instantiates `whir_zk_baseField_full_2N_hvzk` over `GoldilocksField ↪ Fp5Model`
     (`Fp5Model.embedHom`) with base-field `P_{c,rnd} ∈ GoldilocksField^{2^20}`, full-`2N`
     (`2^21`) extension-field `g_ext`, strengthened Round-0 blinding budget `q_0 * 2^k + 1 ≤ 2^20`
     (`673 ≤ 2^20` for `v7-J`, `689 ≤ 2^20` for `CDHZ25`), arbitrary deterministic Round-`0..R`
     downstream view `round1ToR`, **exact `tvDist = 0`**, and `≤ 1 / 2 ^ 359` distinguishing
     advantage on unopened `64 B`-salted Merkle leaves!
-/

namespace Cryptix.CertiWHIR.P3.WhirExt5Sound

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Multilinear
  Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirRbr
  Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.Qrom
open scoped BigOperators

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

/-! ## 2. Unified Hash-Only Oracle DB Alignment & Constructive Non-Vacuity (`P0-1.B`) -/

/-- Re-exports `whirOracleOfDb_queries_hit_db`: every `V7Challenger` and `whirMerkleHasherWith`
query executed by `verifyTransparentMultiWith` / `verifyZkMultiWith` hits the exact `.hash`/`.compress`
keys of `D : WhirQromX → Option WhirQromY`. -/
abbrev whir_exec_oracle_hits_db := @Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db

/-- Re-exports `whirForgeTransparent_nonvacuous`: concrete collision-free non-vacuity witness
at locked `v7JParams .transparent`. -/
theorem whir_exec_forge_transparent_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) :=
  whirForgeTransparent_nonvacuous

/-- Re-exports `whirForgeTransparent_round1_to_term_nonvacuous`: concrete collision-free Round
`1..3` / terminal forgery witness at locked `v7JParams .transparent` demonstrating that forgeries
failing the obsolete Pass-2 `round1EntryClaim` wrapper ARE genuinely covered by `WhirForgeTransparent`. -/
theorem whir_exec_forge_transparent_round1_to_term_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      (∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D)) ∧
      (∀ wt : (Fin 17 → Bool) → Fp5Model,
        ¬ ∃ P₁ ∈ dbRound1JohnsonList D nvP v7JRound1 V7Challenger.zeroDigest,
          GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable 17 P₁)) :=
  whirForgeTransparent_round1_to_term_nonvacuous

/-! ## 3. End-to-End Full 4-Round + Terminal 128-bit PQ QROM-Q1 Soundness (`P0-1`) -/

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Cryptix.CertiWHIR.verifyTransparentMulti`
at locked `v7-J` (`[100, 70, 54, 44]`, `N = 2^20, C = 20, b0 = 5, k = 3, fln = 8, ood = 2,
qpow = 28`, `[0xF9, 0x04, 0x00, 0x06]`) over the unified hash-only QROM (`runVerifierInQrom`).**
Covers ALL Rounds `0..3` + Terminal Sumcheck forgeries with ZERO wrapper assumptions! -/
theorem exec_qrom_soundness_verifyTransparentMulti_v7J_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofS
    (Cryptix.CertiWHIR.v7JCert .transparent).checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hcert := (v7JCert_exec_matches_v7JWhirLadder .transparent).2.2.2.2.2.2.2.2.2.1
  have hdom := whir_exec_domain_separation.1
  have hhdr : ∀ s, WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)) s →
      4 ≤ (proofOf (verSavedAdv s.1)).size ∧
      (proofOf (verSavedAdv s.1))[0]! = 0xF9 ∧ (proofOf (verSavedAdv s.1))[1]! = 0x04 ∧
      (proofOf (verSavedAdv s.1))[2]! = 0x00 ∧ (proofOf (verSavedAdv s.1))[3]! = 0x06 := fun s hs => by
    obtain ⟨_, _, hacc, _⟩ := hs
    have hg := verifyTransparentMultiWith_guards_full hacc
    exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1⟩
  have hq := qrom_soundness_whir_v7_transparent_128 evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf
  have hlt := qrom_soundness_whir_v7_transparent_128_sub_one evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf
  exact ⟨hcert, hdom, hhdr, hq, hlt⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Cryptix.CertiWHIR.verifyZkMulti`
at locked MSB-blinded `v7-J` (`[84, 61, 49, 41]`, `b0 = 6`, `m_ext = 21`, `fln_ext = 9`,
`64 B` leaf salts, strict `P0-1.1` ZOOK FS order, `[0xF9, 0x05, 0x00, 0x06]`) over the unified
hash-only QROM (`runVerifierInQrom`).**

Covers ALL Rounds `0..3` + Terminal Sumcheck forgeries with ZERO wrapper assumptions, and
additionally certifies on EVERY accepting state `s` that:
* `maskTarget` is read AND observed under `.whirSumcheck` strictly BEFORE `zookRho` and
  `batchGamma` (`P0-1.1`), AND
* `verifyWhirCoreWith` runs on `(v7JParams .zk).zkExtParams` at `evalPointArr.push 0` (`P0-1.2`). -/
theorem exec_qrom_soundness_verifyZkMulti_v7J_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let p := Cryptix.CertiWHIR.v7JParams .zk
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZk (v7JZkCtx evalPointArr targetsArr) proofS
    (Cryptix.CertiWHIR.v7JCert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      let H := whirOracleOfDb s.2
      ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger)
        (claim0 : GoldilocksExt5) (root0 : Digest64)
        (maskTarget zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        cur0 = ⟨proofS s.1, 4, (proofS s.1).size⟩ ∧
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
    measProb Forge
      (runVerifierInQrom (v7JZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge
      (runVerifierInQrom (v7JZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hcert := (v7JCert_exec_matches_v7JWhirLadder .zk).2.2.2.2.2.2.2.2.2.1
  have hleaf := whir_exec_domain_separation.2.2.2
  have hhdr : ∀ s, WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)) s →
      4 ≤ (proofOf (verSavedAdv s.1)).size ∧
      (proofOf (verSavedAdv s.1))[0]! = 0xF9 ∧ (proofOf (verSavedAdv s.1))[1]! = 0x05 ∧
      (proofOf (verSavedAdv s.1))[2]! = 0x00 ∧ (proofOf (verSavedAdv s.1))[3]! = 0x06 ∧
      let H := whirOracleOfDb s.2
      let p := Cryptix.CertiWHIR.v7JParams .zk
      ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger)
        (claim0 : GoldilocksExt5) (root0 : Digest64)
        (maskTarget zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        cur0 = ⟨proofOf (verSavedAdv s.1), 4, (proofOf (verSavedAdv s.1)).size⟩ ∧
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
    obtain ⟨_, _, hacc, _⟩ := hs
    obtain ⟨_, _, _, _, _, hsz, h0, h1, h2, h3,
      cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0,
      maskTarget, zookRho, batchGamma, baseOods, combRand,
      hcur0, hr0, hmt, hrho, hgamma, hoods, hcomb, _, hcore⟩ :=
      verifyZkMultiWith_guards_full hacc
    exact ⟨hsz, h0, h1, h2, h3, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0,
      maskTarget, zookRho, batchGamma, baseOods, combRand,
      hcur0, hr0, hmt, hrho, hgamma, hoods, hcomb, hcore⟩
  have hq := qrom_soundness_whir_v7_zk_128 evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf
  have hlt := qrom_soundness_whir_v7_zk_128_sub_one evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf
  exact ⟨hcert, hleaf, hhdr, hq, hlt⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for Transparent `CDHZ25`
(`[106, 73, 56, 46]`) over the unified hash-only QROM (`runVerifierInQrom`).**
Covers ALL Rounds `0..3` + Terminal Sumcheck forgeries with ZERO wrapper assumptions! -/
theorem exec_qrom_soundness_verifyTransparentMulti_cdhz25_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    (Cryptix.CertiWHIR.cdhz25Cert .transparent).checkOK = true ∧
    measProb
      (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (cdhz25TransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  ⟨(cdhz25Cert_exec_matches_cdhz25WhirLadder .transparent).2.2.2.2.2.2.2.2.2.1,
   qrom_soundness_whir_cdhz25_transparent_128 evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for MSB-Blinded Hiding ZK `CDHZ25`
(`[86, 63, 50, 41]`, `b0 = 6`, `m_ext = 21`, `fln_ext = 9`) over the unified hash-only QROM
(`runVerifierInQrom`).** Covers ALL Rounds `0..3` + Terminal Sumcheck forgeries! -/
theorem exec_qrom_soundness_verifyZkMulti_cdhz25_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    (Cryptix.CertiWHIR.cdhz25Cert .zk).checkOK = true ∧
    measProb
      (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr)
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQrom (cdhz25ZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  ⟨(cdhz25Cert_exec_matches_cdhz25WhirLadder .zk).2.2.2.2.2.2.2.2.2.1,
   qrom_soundness_whir_cdhz25_zk_128 evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf⟩

/-! ## 4. Base-Field (`Fp ↪ Fp^5`) + Full-`2N` `g_ext` + Round-`0..R` HVZK (`P1-1.B` CLOSED!) -/

/-- **Executable `v7-whir-128-zk` Base-Field + Full-`2N` Full-Protocol HVZK (`v7JParams .zk`:
`C = 20`, `N = 2^20`, `q_0 * 2^k + 1 = 673 ≤ 2^20`, `L_0 = 2^24 ≤ 2^25`, `64 B` leaf salts,
base-field MSB blinding `P_{c,rnd} ∈ Fp^{2^20}` + full-`2N` ZOOK `g_ext ∈ (Fp^5)^{2^21}`):**

Directly links executable `Cryptix.CertiWHIR.verifyZkMulti (v7JParams .zk)` to:
1. Concrete executable parameter invariants (`zkSaltBytes = 64`, `shapeValid = true`,
   strengthened `P0-1.A` budget `q_0 * 2^k + 1 = 673 ≤ 2^20`, `L_0 = 2^24 ≤ 2^25`).
2. Executable verifier guard: EVERY accepting `verifyZkMulti (v7JParams .zk)` enforces MSB
   blinding (`p.zkExtParams`, `evalPoint.push 0`) and strict `P0-1.1` FS order.
3. Exact MSB evaluation preservation (`msbBlindVec_mle_extPoint`).
4. **Exact zero antipodal-average leakage (`P0-1.2`):** base-field antipodal averages across
   all `336` Round-0 pairs are perfectly uniform (`IsUniformPushforward`).
5. **Exact `tvDist = 0` directly over base-field blinding (`GoldilocksField ↪ Fp5Model`) +
   full `2N = 2^21` `g_ext` + ANY deterministic downstream Round-`0..R` view `round1ToR(h_ext)`!**
6. **Unopened `64 B`-salted Merkle leaf hiding `≤ 1 / 2 ^ 359`** for `L_0 = 2 ^ 24` leaves and
   `N_RO ≤ 2 ^ 128` ROM queries! -/
theorem exec_whir_zk_hvzk_v7J
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    -- Base-field witness columns `fs : Fin 20 → Fin (2^20) → GoldilocksField` & `673` coset/mask points
    (fs : Fin 20 → Fin (2 ^ 20) → GoldilocksField)
    {xs : Fin 673 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 673, xs i ≠ 0)
    -- Concrete `336` antipodal pairs (`2 * 336 = 672 ≤ 2^20`) over base field `GoldilocksField`
    {xsHalf : Fin 336 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 336, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 336, xsHalf i ≠ -xsHalf j)
    -- Lower-half target weight `wTarget` (`eq(evalPoint ++ [0])`) & public batched target `tW`
    (wTarget : Fin (2 * 2 ^ 20) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 20), 2 ^ 20 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 20), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    -- Arbitrary deterministic Round-0 OOD + sumcheck + Round-1..R + residual view of `h_ext`
    (round1ToR : (Fin (2 * 2 ^ 20) → Fp5Model) → RestView)
    -- Concrete `L_0 = 2^24` 64-byte salted Round-0 Merkle tree
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.v7JParams .zk
    -- (1) Concrete executable ZK parameters & strengthened `P0-1.A` blinding budget (`q_0*2^k + 1 ≤ 2^m`)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 673 ∧
    673 ≤ 2 ^ p.logNumRows ∧
    -- (2) Executable `verifyZkMulti` ALWAYS enforces MSB blinding (`p.zkExtParams`, `evalPoint.push 0`)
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
    -- (4) Exact zero antipodal-average leakage over base-field `GoldilocksField`
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 20) → GoldilocksField => fun i : Fin 336 =>
        ((msbBlindPoly (2 ^ 20) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 20) (polyOfFin (fs c)) r).eval (-xsHalf i)) * (2 : GoldilocksField)⁻¹)) ∧
    -- (5) Exact `tvDist = 0` for FULL base-field + `2N` `g_ext` + Round-`0..R` algebraic view (`P1-1.B`)
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    -- (6) Salted Round-0 Merkle hiding `≤ 1 / 2 ^ 359` on `L_0 = 2^24` leaves
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.v7JParams .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 25 := by decide
  have hzk := whir_zk_baseField_full_2N_hvzk Fp5Model.embedHom fs (by decide : 673 ≤ 2 ^ 20)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin hL hN opened
  have h2nz : (2 : GoldilocksField) ≠ 0 := by decide
  refine ⟨rfl, by decide, rfl, by decide, ?_, fun f r z => msbBlindVec_mle_extPoint f r z, ?_,
    hzk.1, ?_⟩
  · intro evalPoint targets proof hacc
    exact (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.2.2.2
  · intro c
    exact msb_antipodal_avg_uniform (polyOfFin (fs c)) (by decide : 2 * 336 ≤ 2 ^ 20)
      h2nz hxsH hnzH hanti
  · have h2 := hzk.2
    rw [hzk.1, zero_add] at h2
    exact h2.trans hmar

/-- **Executable `CDHZ25` `v7-whir-128-zk` Base-Field + Full-`2N` Full-Protocol HVZK
(`cdhz25Params .zk`: `C = 20`, `N = 2^20`, `q_0 * 2^k + 1 = 689 ≤ 2^20`, `L_0 = 2^24 ≤ 2^25`,
base-field `P_{c,rnd}` + full-`2N` `g_ext` + `64 B` leaf salts).** -/
theorem exec_whir_zk_hvzk_cdhz25
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 20) → GoldilocksField)
    {xs : Fin 689 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 689, xs i ≠ 0)
    (wTarget : Fin (2 * 2 ^ 20) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 20), 2 ^ 20 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 20), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 20) → Fp5Model) → RestView)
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
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 689 ∧
    689 ≤ 2 ^ p.logNumRows ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.cdhz25Params .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 25 := by decide
  have hzk := whir_zk_baseField_full_2N_hvzk Fp5Model.embedHom fs (by decide : 689 ≤ 2 ^ 20)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin hL hN opened
  refine ⟨rfl, by decide, rfl, by decide, hzk.1, ?_⟩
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

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_oracle_hits_db' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_oracle_hits_db

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_forge_transparent_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_forge_transparent_nonvacuous

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_forge_transparent_round1_to_term_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_forge_transparent_round1_to_term_nonvacuous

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
