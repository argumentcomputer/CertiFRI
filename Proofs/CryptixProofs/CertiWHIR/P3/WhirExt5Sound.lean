import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Exec.WhirRefines
import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity
import CryptixProofs.CertiWHIR.Theory.WhirZk
import CryptixProofs.CertiWHIR.Theory.WhirZkWithWeight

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
  Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.WhirZkWithWeight Cryptix.CertiWHIR.Qrom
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

/-- Re-exports `whirForgeZk_nonvacuous`: concrete collision-free ZK non-vacuity witness
at locked `v7JParams .zk` (`F9 05`, MSB blinding, `64 B` salt). -/
abbrev whir_exec_forge_zk_nonvacuous := @Cryptix.CertiWHIR.Qrom.whirForgeZk_nonvacuous

/-- Re-exports `whirForgeZkGen_hop4V7J_nonvacuous`: Option D2 `Hop 4` `v7-J` ZK (`R = 5`, `F9 05`)
non-vacuity witness exercising `maskTarget → ρ → γ`, MSB blinding, and `64 B` leaf salts. -/
abbrev whir_exec_forge_zk_gen_hop4_v7J_nonvacuous :=
  @Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4V7J_nonvacuous

/-- Re-exports `whirForgeZkGen_hop4Cdhz25_nonvacuous`: Option D2 `Hop 4` `CDHZ25` ZK (`R = 5`, `qpow = 34`)
non-vacuity witness. -/
abbrev whir_exec_forge_zk_gen_hop4_cdhz25_nonvacuous :=
  @Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4Cdhz25_nonvacuous

/-- Re-exports `whirForgeTransparentGen_hop4V7J_nonvacuous`: Option D2 `Hop 4` `v7-J` Transparent
(`R = 5`, `F9 04`) non-vacuity witness. -/
abbrev whir_exec_forge_transparent_gen_hop4_v7J_nonvacuous :=
  @Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7J_nonvacuous

/-- Re-exports `whirForgeTransparentGen_hop3V7J8Sh_nonvacuous`: Option D2 `Hop 3` `v7-J` `S ≤ 8`
Transparent (`R = 6`, `F9 04`) non-vacuity witness. -/
abbrev whir_exec_forge_transparent_gen_hop3_v7J_8sh_nonvacuous :=
  @Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop3V7J8Sh_nonvacuous

/-- Re-exports `whirForgeTransparentGen_hop4V7JM24_nonvacuous`: Option D2 Path I `Hop 4` `v7-J`
`m = 24` Transparent (`R = 5`, `F9 04`, `qpow = 32`) non-vacuity witness. -/
abbrev whir_exec_forge_transparent_gen_hop4_v7J_m24_nonvacuous :=
  @Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7JM24_nonvacuous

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

/-! ## 5. `Ix 0.6.0` Option D2 (`WHIR-in-WHIR`) 128-bit PQ QROM-Q1 Soundness (`R ∈ {5, 6}`) -/

private theorem whirQromGenCtx_ok_of_ladder {p : WhirParams} {lad : WhirLadderCert}
    (hFull : lad.FullQrom259OK)
    (h1 : p.numCols = 20 ∧ p.foldingFactor = 3 ∧ p.oodSamples = 2 ∧
      2 ≤ p.numRounds ∧ p.numRounds ≤ 6 ∧ lad.rounds.length = p.numRounds ∧
      p.shapeValid = true)
    (e1 t1 : Array GoldilocksExt5)
    (h2 : let ctx := WhirQromGenCtx.mk p lad.rounds e1 t1
      2 ≤ ctx.fln ∧ ctx.fln ≤ 9 ∧ ctx.m0 = ctx.pAct.logNumRows ∧
      (∀ k < ctx.numRounds, ctx.pAct.queries[k]? = some (ctx.rcAt k).numQueries) ∧
      (∀ k < ctx.numRounds, 0 < (ctx.rcAt k).numQueries) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).numQueries + 60 ≤ 192) ∧
      (∀ k < ctx.numRounds, 0 < (ctx.rcAt k).qpow) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).qpow < 64) ∧
      (∀ k < ctx.numRounds, ctx.pAct.queryPowBits = (ctx.rcAt k).qpow) ∧
      (∀ k < ctx.numRounds, ctx.logDomAt k = ctx.logLeavesAt k + 3) ∧
      (∀ k < ctx.numRounds, ctx.logDomAt k ≤ 32) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).cert.n = 2 ^ ctx.logDomAt k) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).cert.d = 2 ^ ctx.mAt k) ∧
      (∀ k < ctx.numRounds, 3 ≤ (ctx.rcAt k).cert.κ) ∧
      (Finset.range ctx.numRounds).sum (fun k =>
        (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) ≤ 31000) :
    (WhirQromGenCtx.mk p lad.rounds e1 t1).OK := by
  let ctx := WhirQromGenCtx.mk p lad.rounds e1 t1
  have hmem : ∀ k < ctx.numRounds, ctx.rcAt k ∈ lad.rounds := fun k hk => by
    have hlt : k < lad.rounds.length := by rw [h1.2.2.2.2.2.1]; exact hk
    have heq : ctx.rcAt k = lad.rounds[k]'hlt := by
      unfold WhirQromGenCtx.rcAt; simp [ctx, List.getD_eq_getElem?_getD, hlt]
    rw [heq]; exact List.getElem_mem hlt
  have hstep0 : (ctx.rcAt 0).step0OK259 := by
    cases hl : lad.rounds with
    | nil => exact absurd hl hFull.2.1
    | cons rc0 rest =>
      have h0eq : ctx.rcAt 0 = rc0 := by unfold WhirQromGenCtx.rcAt; simp [ctx, hl]
      rw [h0eq]; exact hFull.2.2.1 rc0 rest hl
  exact {
    numCols20 := h1.1, foldK3 := h1.2.1, ood2 := h1.2.2.1,
    numRoundsGe2 := h1.2.2.2.1, numRoundsLe6 := h1.2.2.2.2.1,
    rcsLen := h1.2.2.2.2.2.1, shapeOk := h1.2.2.2.2.2.2,
    flnPos := h2.1, flnLe9 := h2.2.1, m0EqAct := h2.2.2.1,
    qEq := h2.2.2.2.1, qPos := h2.2.2.2.2.1, qBound := h2.2.2.2.2.2.1,
    qpowPos := h2.2.2.2.2.2.2.1, qpowLt := h2.2.2.2.2.2.2.2.1,
    qpowEq := h2.2.2.2.2.2.2.2.2.1, domEq := h2.2.2.2.2.2.2.2.2.2.1,
    domLe32 := h2.2.2.2.2.2.2.2.2.2.2.1, nEq := h2.2.2.2.2.2.2.2.2.2.2.2.1,
    dEq := h2.2.2.2.2.2.2.2.2.2.2.2.2.1, κGe3 := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    qTotalBound := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    step0Ok259 := hstep0,
    rcQromOk := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.1,
    sub1Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.1,
    sub2Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.1,
    sub3Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.2.1,
    oodShiftOk259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.2.2 }

private theorem whirQromGenCtx_ok_of_eq {p : WhirParams} {rcs : List WhirMCA.WhirRoundCert}
    {e1 t1 e2 t2 : Array GoldilocksExt5}
    (h : (WhirQromGenCtx.mk p rcs e1 t1).OK) :
    (WhirQromGenCtx.mk p rcs e2 t2).OK :=
  { numCols20 := h.numCols20, foldK3 := h.foldK3, ood2 := h.ood2,
    numRoundsGe2 := h.numRoundsGe2, numRoundsLe6 := h.numRoundsLe6,
    rcsLen := h.rcsLen, shapeOk := h.shapeOk, flnPos := h.flnPos, flnLe9 := h.flnLe9,
    m0EqAct := h.m0EqAct, qEq := h.qEq, qPos := h.qPos, qBound := h.qBound,
    qpowPos := h.qpowPos, qpowLt := h.qpowLt, qpowEq := h.qpowEq, domEq := h.domEq,
    domLe32 := h.domLe32, nEq := h.nEq, dEq := h.dEq, κGe3 := h.κGe3,
    qTotalBound := h.qTotalBound, step0Ok259 := h.step0Ok259, rcQromOk := h.rcQromOk,
    sub1Ok259 := h.sub1Ok259, sub2Ok259 := h.sub2Ok259, sub3Ok259 := h.sub3Ok259,
    oodShiftOk259 := h.oodShiftOk259 }

/-! Note on `(evalPointArr, targetsArr)` array lengths in `*_ok` and `exec_qrom_soundness_*`:
the certificates below hold for arbitrary arrays (`#[]` is used to prove `OK` independent of public
inputs). At verification time, `verify{Transparent,Zk}MultiWith` fail-closed rejects unless
`evalPointArr.size = p.logNumRows` and `targetsArr.size = p.numCols = 20` (non-vacuity on exact
canonical lengths is constructively proved in `WhirNonVacuity.lean`). -/

theorem hop4V7JZkCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JZkCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4V7JZkWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4Cdhz25ZkCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25ZkCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4Cdhz25ZkWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4V7JTransCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JTransCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4V7JTransWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4Cdhz25TransCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25TransCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4Cdhz25TransWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop3V7J1ShB8Ctx_ok (e t : Array GoldilocksExt5) : (hop3V7J1ShB8Ctx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop3V7J1ShB8WhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4V7JM24TransCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JM24TransCtx e t).OK :=
  hop3V7J1ShB8Ctx_ok e t

theorem hop4Cdhz25M24TransCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25M24TransCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4Cdhz25M24TransWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop3V7J1ShCtx_ok (e t : Array GoldilocksExt5) : (hop3V7J1ShCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop3V7J1ShWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop3V7J5ShCtx_ok (e t : Array GoldilocksExt5) : (hop3V7J5ShCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop3V7J5ShWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop3V7J5ShB4Ctx_ok (e t : Array GoldilocksExt5) : (hop3V7J5ShB4Ctx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop3V7J5ShB4WhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop3V7J8ShCtx_ok (e t : Array GoldilocksExt5) : (hop3V7J8ShCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop3V7J8ShWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop3V7J8ShB4Ctx_ok (e t : Array GoldilocksExt5) : (hop3V7J8ShB4Ctx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop3V7J8ShB4WhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

private theorem trans_hdr_of_forge {A : Type*} {ctx : WhirQromGenCtx} {proofOf : A → ByteArray}
    {s : COState A WhirQromX WhirQromY} (hs : WhirForgeTransparentGen ctx proofOf s) :
    4 ≤ (proofOf s.1).size ∧
    (proofOf s.1)[0]! = 0xF9 ∧ (proofOf s.1)[1]! = 0x04 ∧
    (proofOf s.1)[2]! = 0x00 ∧ (proofOf s.1)[3]! = 0x06 := by
  obtain ⟨_, _, hacc, _⟩ := hs
  have hg := verifyTransparentMultiWith_guards_full hacc
  exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
    hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1⟩

private theorem zk_guards_of_forge {A : Type*} {ctx : WhirQromGenCtx} {proofOf : A → ByteArray}
    {s : COState A WhirQromX WhirQromY} (hs : WhirForgeZkGen ctx proofOf s) :
    4 ≤ (proofOf s.1).size ∧
    (proofOf s.1)[0]! = 0xF9 ∧ (proofOf s.1)[1]! = 0x05 ∧
    (proofOf s.1)[2]! = 0x00 ∧ (proofOf s.1)[3]! = 0x06 ∧
    let H := whirOracleOfDbFor ctx.numRounds s.2
    let p := ctx.p
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger)
      (claim0 : GoldilocksExt5) (root0 : Digest64)
      (maskTarget zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
      cur0 = ⟨proofOf s.1, 4, (proofOf s.1).size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      let ch0 := initWhirChallengerMultiWith H p ctx.evalPointArr ctx.targetsArr
      let ch1 := ch0.observeDigest64 root0
      let ch2 := observeTaggedWith H ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      sampleChallengeExt5With H ch2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
      readOodSamplesWith H cur2 ch4 p.oodSamples = some (cur3, ch5, baseOods) ∧
      sampleChallengeExt5With H ch5 = some (ch6, combRand) ∧
      Cryptix.CertiWHIR.verifyWhirCoreWith H p.zkExtParams cur3 ch6
        (ctx.evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
        (some zookRho) = true := by
  obtain ⟨_, _, hacc, _⟩ := hs
  obtain ⟨_, _, _, _, _, hsz, h0, h1, h2, h3,
    cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0,
    maskTarget, zookRho, batchGamma, baseOods, combRand,
    hcur0, hr0, hmt, hrho, hgamma, hoods, hcomb, _, hcore⟩ :=
    verifyZkMultiWith_guards_full hacc
  exact ⟨hsz, h0, h1, h2, h3, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0,
    maskTarget, zookRho, batchGamma, baseOods, combRand,
    hcur0, hr0, hmt, hrho, hgamma, hoods, hcomb, hcore⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 4` `v7-J` ZK (`F9 05`)**:
`(m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7, qpow = 32, R = 5, d0 = 31,
q = [63, 48, 40, 35, 31])` (`~488.39 KiB < 512,000 B`). Covers ALL 5 WHIR rounds +
`fln_ext = 8` terminal sumcheck rounds + strict `P0-1.1` ZOOK FS order + MSB blinding. -/
theorem exec_qrom_soundness_hop4_v7J_zk_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkGen (hop4V7JZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4V7JZkCtx evalPointArr targetsArr
    let p := Cryptix.CertiWHIR.hop4V7JParams .zk
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZkGen ctx proofS
    (Cryptix.CertiWHIR.hop4V7JCert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      let H := whirOracleOfDbFor ctx.numRounds s.2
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
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_zk_128 (hop4V7JZkCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨(hop4V7JCert_exec_matches .zk).2.1, whir_exec_domain_separation.2.2.2,
    fun _ hs => zk_guards_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 4` `CDHZ25` ZK (`F9 05`)**:
`(m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7, qpow = 34, R = 5, d0 = 31,
q = [64, 49, 41, 35, 31])` (`~495.1 KiB < 512,000 B`). Covers ALL 5 WHIR rounds +
`fln_ext = 8` terminal sumcheck rounds + strict `P0-1.1` ZOOK FS order + MSB blinding. -/
theorem exec_qrom_soundness_hop4_cdhz25_zk_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkGen (hop4Cdhz25ZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4Cdhz25ZkCtx evalPointArr targetsArr
    let p := Cryptix.CertiWHIR.hop4Cdhz25Params .zk
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZkGen ctx proofS
    (Cryptix.CertiWHIR.hop4Cdhz25Cert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      let H := whirOracleOfDbFor ctx.numRounds s.2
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
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_zk_128 (hop4Cdhz25ZkCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨(hop4Cdhz25Cert_exec_matches .zk).2.1, whir_exec_domain_separation.2.2.2,
    fun _ hs => zk_guards_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 4` `v7-J` Transparent (`F9 04`)**:
`(m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7, qpow = 28, R = 5, d0 = 30,
q = [64, 49, 41, 35, 31])`. -/
theorem exec_qrom_soundness_hop4_v7J_transparent_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4V7JTransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4V7JTransCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    (Cryptix.CertiWHIR.hop4V7JCert .transparent).checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop4V7JTransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨(hop4V7JCert_exec_matches .transparent).2.1, whir_exec_domain_separation.1,
    fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 4` `CDHZ25` Transparent (`F9 04`)**:
`(m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7, qpow = 28, R = 5, d0 = 30,
q = [66, 51, 42, 36, 32])`. -/
theorem exec_qrom_soundness_hop4_cdhz25_transparent_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4Cdhz25TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4Cdhz25TransCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    (Cryptix.CertiWHIR.hop4Cdhz25Cert .transparent).checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop4Cdhz25TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨(hop4Cdhz25Cert_exec_matches .transparent).2.1, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 3` `v7-J` `S = 1` (`b0 = 8`)
Transparent (`F9 04`)**: `(m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, R = 5,
d0 = 32, q = [65, 49, 41, 35, 32])` (`~482.92 KiB < 512,000 B`, `~6,057` Merkle BLAKE2b blocks
fitting 1-hop `Hop 4` `m = 22` dedicated `WhirVerAir`). -/
theorem exec_qrom_soundness_hop3_v7J_1sh_b8_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop3V7J1ShB8Ctx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop3V7J1ShB8Ctx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop3V7J1ShB8Cert.checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop3V7J1ShB8Ctx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨Cryptix.CertiWHIR.hop3V7J1ShB8Cert_ok, whir_exec_domain_separation.1,
    fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 4` `v7-J` `m = 24` Transparent (`F9 04`)**:
`(m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, R = 5, d0 = 32,
q = [65, 49, 41, 35, 32])` (`~482.92 KiB < 512,000 B`, `4,177,920` macro-rows; serves both direct
`S ≤ 8` transparent `Hop 4` and the `Hop 4a` bridge feeding `Hop 4b` `m = 22` ZK). -/
theorem exec_qrom_soundness_hop4_v7J_m24_transparent_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4V7JM24TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4V7JM24TransCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop4V7JM24TransCert.checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop4V7JM24TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨Cryptix.CertiWHIR.hop4V7JM24TransCert_ok, whir_exec_domain_separation.1,
    fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 4` `CDHZ25` `m = 24` Transparent (`F9 04`)**:
`(m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, R = 5, d0 = 32,
q = [66, 50, 42, 36, 33])` (`~491.48 KiB < 512,000 B`). -/
theorem exec_qrom_soundness_hop4_cdhz25_m24_transparent_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4Cdhz25M24TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4Cdhz25M24TransCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop4Cdhz25M24TransCert.checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop4Cdhz25M24TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨Cryptix.CertiWHIR.hop4Cdhz25M24TransCert_ok, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 3` `v7-J` Transparent `S = 1` (`F9 04`)**:
`(m = 24, C = 20, b0 = 5, k = 3, s = 1, fln = 9, qpow = 28, R = 5, d0 = 29,
q = [100, 69, 54, 44, 37])`. -/
theorem exec_qrom_soundness_hop3_v7J_1sh_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop3V7J1ShCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop3V7J1ShCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop3V7J1ShCert.checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop3V7J1ShCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop3V7J1ShCert_exec_matches.2.1, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 3` `v7-J` Transparent `S ≤ 5` (`b0 = 5`, `F9 04`)**:
`(m = 26, C = 20, b0 = 5, k = 3, s = 1, fln = 8, qpow = 28, R = 6, d0 = 31,
q = [101, 69, 54, 44, 38, 33])`. -/
theorem exec_qrom_soundness_hop3_v7J_5sh_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop3V7J5ShCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop3V7J5ShCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop3V7J5ShCert.checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop3V7J5ShCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop3V7J5ShCert_exec_matches.2.1, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 3` `v7-J` Transparent `S ≤ 5` (`b0 = 4`, `F9 04`)**:
`(m = 26, C = 20, b0 = 4, k = 3, s = 1, fln = 8, qpow = 28, R = 6, d0 = 30,
q = [126, 81, 60, 48, 40, 35])`. -/
theorem exec_qrom_soundness_hop3_v7J_5sh_b4_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop3V7J5ShB4Ctx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop3V7J5ShB4Ctx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop3V7J5ShB4Cert.checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop3V7J5ShB4Ctx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop3V7J5ShB4Cert_exec_matches.2.1, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 3` `v7-J` Transparent `S ≤ 8` (`b0 = 5`, `F9 04`)**:
`(m = 27, C = 20, b0 = 5, k = 3, s = 1, fln = 9, qpow = 28, R = 6, d0 = 32,
q = [103, 70, 54, 45, 38, 34])`. -/
theorem exec_qrom_soundness_hop3_v7J_8sh_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop3V7J8ShCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop3V7J8ShCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop3V7J8ShCert.checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop3V7J8ShCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop3V7J8ShCert_exec_matches.2.1, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Hop 3` `v7-J` Transparent `S ≤ 8` (`b0 = 4`, `F9 04`)**:
`(m = 27, C = 20, b0 = 4, k = 3, s = 1, fln = 9, qpow = 28, R = 6, d0 = 31,
q = [128, 81, 61, 49, 41, 35])`. -/
theorem exec_qrom_soundness_hop3_v7J_8sh_b4_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop3V7J8ShB4Ctx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop3V7J8ShB4Ctx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop3V7J8ShB4Cert.checkOK = true ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop3V7J8ShB4Ctx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop3V7J8ShB4Cert_exec_matches.2.1, fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-! ## 6. `Hop 4` Base-Field (`Fp ↪ Fp^5`) + Full-`2N` `g_ext` + Round-`0..4` HVZK (`m = 22`) -/

private theorem whir_zook_hvzk_advantage_256_margin_28 {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 28) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 356 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 28 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 28 := hL
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) ≤ (2 : ℝ) ^ 156 := by
    have : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 28 := Nat.mul_le_mul hN hu
    have hpow : (2 : ℕ) ^ 128 * 2 ^ 28 = 2 ^ 156 := by rw [← pow_add]
    rw [hpow] at this
    exact_mod_cast this
  calc (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 156 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 356 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 156 * (2 : ℝ) ^ 356 by rw [← pow_add]]
        field_simp

set_option maxRecDepth 4000 in
/-- Exact probability of the `ρ = 0` conditioning failure event over uniform `ρ ∈ Fp^5`:
`Pr[ρ = 0] = |{r : Fp5Model | r = 0}| / |Fp5Model| = 1 / |Fp^5| ≤ 1 / 2 ^ 319`.
Matches the exact `hρ : ρ ≠ 0` conditioning hypothesis of `whir_zk_baseField_full_2N_hvzk`
(marginalizing over a uniform `ρ ∈ Fp^5` adds at most `Pr[ρ = 0] ≤ 1 / 2 ^ 319` to `tvDist`). -/
private theorem hop4_rho_zero_prob_le :
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ)) ∧
    (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 := by
  have hfilt : (Finset.univ.filter fun r : Fp5Model => r = 0) = {0} := by
    ext r; simp
  have hEq : (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) /
      (Fintype.card Fp5Model : ℝ)) = (1 : ℝ) / (Fintype.card Fp5Model : ℝ) := by
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  refine ⟨hEq, ?_⟩
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 319 := pow_pos (by norm_num : (0 : ℝ) < 2) 319
  rw [hcard, div_le_div_iff₀ hP hT, one_mul, one_mul]
  have hbase : 39 * (2 : ℝ) ^ 63 ≤ 20 * (Goldilocks.order : ℝ) := by
    unfold Goldilocks.order; norm_num
  have hpow5 : (39 * (2 : ℝ) ^ 63) ^ 5 ≤ (20 * (Goldilocks.order : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hbase 5
  have h315 : ((2 : ℝ) ^ 63) ^ 5 = (2 : ℝ) ^ 315 := by rw [← pow_mul]
  have h319 : (2 : ℝ) ^ 319 = 16 * (2 : ℝ) ^ 315 := by
    rw [show (319 : ℕ) = 4 + 315 by decide, pow_add]; norm_num
  rw [mul_pow, mul_pow, h315] at hpow5
  rw [h319]
  have hT315 : (0 : ℝ) < (2 : ℝ) ^ 315 := pow_pos (by norm_num : (0 : ℝ) < 2) 315
  generalize (2 : ℝ) ^ 315 = T at hT315 hpow5 ⊢
  have hcoeff : (16 : ℝ) * (20 : ℝ) ^ 5 ≤ (39 : ℝ) ^ 5 := by norm_num
  have hmul : (16 : ℝ) * (20 : ℝ) ^ 5 * T ≤ (39 : ℝ) ^ 5 * T :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hT315)
  have h20 : (0 : ℝ) < (20 : ℝ) ^ 5 := by norm_num
  nlinarith

set_option maxRecDepth 4000 in
/-- Exact Hop-4 ZK (`R = 5, k = 3, fln_ext = 8, ood = 2`) `Fp^5` verifier draw count (`P1-1`):
`zookRho (1) + batchGamma (1) + baseOods (2) + combRand (1) + 4 * (3 + 2 + 1) + 3 + 8 = 40`
`Fp5Model` draws across `verifyZkMulti` and `verifyWhirCore`, yielding the exact union-bound
ceiling `40 / |Fp^5| ≤ 1 / 2 ^ 314`. -/
private theorem hop4_uncond_bad_chal_le :
    ((40 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 314 := pow_pos (by norm_num : (0 : ℝ) < 2) 314
  rw [hcard, div_le_div_iff₀ hP hT, one_mul]
  have hbase : 39 * (2 : ℝ) ^ 63 ≤ 20 * (Goldilocks.order : ℝ) := by
    unfold Goldilocks.order; norm_num
  have hpow5 : (39 * (2 : ℝ) ^ 63) ^ 5 ≤ (20 * (Goldilocks.order : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hbase 5
  have h315 : ((2 : ℝ) ^ 63) ^ 5 = (2 : ℝ) ^ 315 := by rw [← pow_mul]
  have h315' : (2 : ℝ) ^ 315 = 2 * (2 : ℝ) ^ 314 := by
    rw [show (315 : ℕ) = 1 + 314 by decide, pow_add]; norm_num
  rw [mul_pow, mul_pow, h315, h315'] at hpow5
  generalize (2 : ℝ) ^ 314 = T at hT hpow5 ⊢
  have hcoeff : ((40 : ℕ) : ℝ) * (20 : ℝ) ^ 5 ≤ (39 : ℝ) ^ 5 * 2 := by norm_num
  have hmul : ((40 : ℕ) : ℝ) * (20 : ℝ) ^ 5 * T ≤ (39 : ℝ) ^ 5 * 2 * T :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hT)
  have h20 : (0 : ℝ) < (20 : ℝ) ^ 5 := by norm_num
  nlinarith

/-- **Executable `Hop 4` `v7-J` ZK (`F9 05`) Base-Field + Full-`2N` Full-Protocol HVZK
(`hop4V7JParams .zk`: `C = 20`, `N = 2^22`, `q_0 = 63`, `q_0 * 2^k + 1 = 505 ≤ 2^22`,
`252` antipodal pairs, `L_0 = 2^28`, `64 B` leaf salts, `R = 5`):**
* Exact `tvDist = 0` conditioned on fixed `(γ, ρ)` with `ρ ≠ 0` (over base-field
  `P_{c,rnd} ∈ Fp^{2^22}` + full-`2N` `g_ext ∈ (Fp^5)^{2^23}` + arbitrary deterministic
  Round-`0..4` downstream view `round1ToR(h_ext)`).
* Exact zero antipodal-average leakage across all `252` Round-0 pairs.
* Explicit `ρ = 0` conditioning probability:
  `Pr[ρ = 0] = |{r : Fp5Model | r = 0}| / |Fp^5| = 1 / |Fp^5| ≤ 1 / 2 ^ 319`
  (marginalizing the `hρ : ρ ≠ 0` `tvDist = 0` statement over uniform `ρ ∈ Fp^5` incurs
  at most `1 / 2 ^ 319`).
* Exact Hop-4 ZK `Fp5Model` draw-count union ceiling (`40` draws:
  `zookRho(1) + batchGamma(1) + baseOods(2) + combRand(1) + 4*(3+2+1) + 3 + 8 = 40`):
  `40 / |Fp^5| ≤ 1 / 2 ^ 314`.
* Unopened `64 B`-salted Round-0 Merkle leaf hiding `≤ 1 / 2 ^ 356` for `L_0 = 2^28`
  (`d0 = 31, k = 3`) and `N_RO ≤ 2 ^ 128` ROM queries (`228` bits beyond 128-bit PQ). -/
theorem exec_whir_zk_hvzk_hop4_v7J
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 505 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 505, xs i ≠ 0)
    {xsHalf : Fin 252 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 252, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 252, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 22) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 22), 2 ^ 22 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 22), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4V7JParams .zk
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 505 ∧
    505 ≤ 2 ^ p.logNumRows ∧
    (∀ evalPoint targets proof,
      Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true →
      ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
        (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        Cryptix.CertiWHIR.verifyWhirCore p.zkExtParams cur3 ch6
          (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true) ∧
    (∀ (f r : (Fin 22 → Bool) → Fp5Model) (z : Fin 22 → Fp5Model),
      Multilinear.mleEval (msbBlindVec f r) (Fin.snoc z 0) = Multilinear.mleEval f z) ∧
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 22) → GoldilocksField => fun i : Fin 252 =>
        ((msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (-xsHalf i)) * (2 : GoldilocksField)⁻¹)) ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    ((40 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 356 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hzk := whir_zk_baseField_full_2N_hvzk Fp5Model.embedHom fs (by decide : 505 ≤ 2 ^ 22)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin_28 hL hN opened
  have h2nz : (2 : GoldilocksField) ≠ 0 := by decide
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, ?_,
    fun f r z => msbBlindVec_mle_extPoint f r z, ?_, hzk.1, hop4_rho_zero_prob_le,
    hop4_uncond_bad_chal_le, ?_⟩
  · intro evalPoint targets proof hacc
    exact (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.2.2.2
  · intro c
    exact msb_antipodal_avg_uniform (polyOfFin (fs c)) (by decide : 2 * 252 ≤ 2 ^ 22)
      h2nz hxsH hnzH hanti
  · have h2 := hzk.2
    rw [hzk.1, zero_add] at h2
    exact h2.trans hmar

/-- **Executable `Hop 4` `CDHZ25` ZK (`F9 05`) Base-Field + Full-`2N` Full-Protocol HVZK
(`hop4Cdhz25Params .zk`: `C = 20`, `N = 2^22`, `q_0 = 64`, `q_0 * 2^k + 1 = 513 ≤ 2^22`,
`256` antipodal pairs, `L_0 = 2^28`, `64 B` leaf salts, `R = 5`, `qpow = 34`):**
* Exact `tvDist = 0` conditioned on fixed `(γ, ρ)` with `ρ ≠ 0`.
* Exact zero antipodal-average leakage across all `256` Round-0 pairs.
* Explicit `ρ = 0` conditioning probability:
  `Pr[ρ = 0] = |{r : Fp5Model | r = 0}| / |Fp^5| = 1 / |Fp^5| ≤ 1 / 2 ^ 319`.
* Exact Hop-4 ZK `Fp5Model` draw-count union ceiling (`40` draws:
  `zookRho(1) + batchGamma(1) + baseOods(2) + combRand(1) + 4*(3+2+1) + 3 + 8 = 40`):
  `40 / |Fp^5| ≤ 1 / 2 ^ 314`.
* Unopened `64 B`-salted Round-0 Merkle leaf hiding `≤ 1 / 2 ^ 356` for `L_0 = 2^28`,
  `N_RO ≤ 2 ^ 128`. -/
theorem exec_whir_zk_hvzk_hop4_cdhz25
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 513 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 513, xs i ≠ 0)
    {xsHalf : Fin 256 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 256, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 256, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 22) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 22), 2 ^ 22 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 22), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4Cdhz25Params .zk
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 513 ∧
    513 ≤ 2 ^ p.logNumRows ∧
    (∀ evalPoint targets proof,
      Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true →
      ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
        (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        Cryptix.CertiWHIR.verifyWhirCore p.zkExtParams cur3 ch6
          (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true) ∧
    (∀ (f r : (Fin 22 → Bool) → Fp5Model) (z : Fin 22 → Fp5Model),
      Multilinear.mleEval (msbBlindVec f r) (Fin.snoc z 0) = Multilinear.mleEval f z) ∧
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 22) → GoldilocksField => fun i : Fin 256 =>
        ((msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (-xsHalf i)) * (2 : GoldilocksField)⁻¹)) ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    ((40 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 356 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hzk := whir_zk_baseField_full_2N_hvzk Fp5Model.embedHom fs (by decide : 513 ≤ 2 ^ 22)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin_28 hL hN opened
  have h2nz : (2 : GoldilocksField) ≠ 0 := by decide
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, ?_,
    fun f r z => msbBlindVec_mle_extPoint f r z, ?_, hzk.1, hop4_rho_zero_prob_le,
    hop4_uncond_bad_chal_le, ?_⟩
  · intro evalPoint targets proof hacc
    exact (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.2.2.2
  · intro c
    exact msb_antipodal_avg_uniform (polyOfFin (fs c)) (by decide : 2 * 256 ≤ 2 ^ 22)
      h2nz hxsH hnzH hanti
  · have h2 := hzk.2
    rw [hzk.1, zero_add] at h2
    exact h2.trans hmar

private theorem whir_zook_unindexed_hvzk_advantage_256_margin_28 {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 28) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
      ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ≤
      1 / (2 : ℝ) ^ 355 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 28 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 28 := hL
  have h1 : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 156 := by
    calc N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 28 := Nat.mul_le_mul hN hu
      _ = 2 ^ 156 := by rw [← pow_add]
  have h2 : (Finset.univ \ opened).card * (L - 1) ≤ 2 ^ 156 := by
    have hL1 : L - 1 ≤ 2 ^ 128 := by
      have h28 : (2 : ℕ) ^ 28 ≤ 2 ^ 128 := Nat.pow_le_pow_right two_pos (by decide)
      omega
    calc (Finset.univ \ opened).card * (L - 1) ≤ 2 ^ 28 * 2 ^ 128 := Nat.mul_le_mul hu hL1
      _ = 2 ^ 156 := by rw [mul_comm, ← pow_add]
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
      ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 157 := by
    have hnat : N_RO * (Finset.univ \ opened).card + (Finset.univ \ opened).card * (L - 1) ≤
        2 ^ 157 := by
      have h157 : (2 : ℕ) ^ 156 + 2 ^ 156 = 2 ^ 157 := by
        rw [show (157 : ℕ) = 156 + 1 by decide, pow_succ]; omega
      omega
    exact_mod_cast hnat
  rw [← add_div]
  calc ((N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 157 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 355 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 157 * (2 : ℝ) ^ 355 by rw [← pow_add]]
        field_simp

/-- Concrete `L ≤ 2 ^ 29` (Option A `m_4 = 23`) unindexed-leaf (`RO(payload || salt_64B)`)
Merkle hiding floor (`≤ 1 / 2^354`) including both `N_RO * L_unopened / 2^512` and
`L_unopened * (L - 1) / 2^512`. -/
theorem whir_zook_unindexed_hvzk_advantage_256_margin_29 {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 29) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
      ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ≤
      1 / (2 : ℝ) ^ 354 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 29 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 29 := hL
  have h1 : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 157 := by
    calc N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 29 := Nat.mul_le_mul hN hu
      _ = 2 ^ 157 := by rw [← pow_add]
  have h2 : (Finset.univ \ opened).card * (L - 1) ≤ 2 ^ 157 := by
    have hL1 : L - 1 ≤ 2 ^ 128 := by
      have h29 : (2 : ℕ) ^ 29 ≤ 2 ^ 128 := Nat.pow_le_pow_right two_pos (by decide)
      omega
    calc (Finset.univ \ opened).card * (L - 1) ≤ 2 ^ 29 * 2 ^ 128 := Nat.mul_le_mul hu hL1
      _ = 2 ^ 157 := by rw [mul_comm, ← pow_add]
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
      ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 158 := by
    have hnat : N_RO * (Finset.univ \ opened).card + (Finset.univ \ opened).card * (L - 1) ≤
        2 ^ 158 := by
      have h158 : (2 : ℕ) ^ 157 + 2 ^ 157 = 2 ^ 158 := by
        rw [show (158 : ℕ) = 157 + 1 by decide, pow_succ]; omega
      omega
    exact_mod_cast hnat
  rw [← add_div]
  calc ((N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 158 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 354 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 158 * (2 : ℝ) ^ 354 by rw [← pow_add]]
        field_simp

/-- **Unindexed-Leaf (`RO(payload || salt_64B)`) Base-Field + Full-`2N` `g_ext` WHIR-ZK HVZK:**
matches shipped `CertiWHIR/Wire.lean` (`payload ++ salt` without hashing the leaf index) with
exact algebraic `tvDist = 0` and explicit two-term unindexed Merkle-hiding advantage
`N_RO * L_unopened / 2 ^ 512 + L_unopened * (L - 1) / 2 ^ 512`. -/
theorem whir_zk_baseField_full_2N_unindexed_hvzk
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C N k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (fs : Fin C → Fin N → K₀) (hkN : k₀ ≤ N)
    {xs : Fin k₀ → K₀} (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wTarget : Fin (2 * N) → K)
    (hwLo : ∀ j : Fin (2 * N), N ≤ j.val → wTarget j = 0)
    (tW γ : K)
    (htW : tW = ∑ c : Fin C, γ ^ c.val *
      ∑ a : Fin N, wTarget ⟨a.val, by omega⟩ * ι (fs c a))
    {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist
      (realZkAlgebraicView ι fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 := by
  have hunif := msb_baseField_and_combinedVirtualPoly_uniform ι fs hkN hxs hnz γ hρ
  have hmass : ∀ y : (Fin C → Fin k₀ → K₀) × (Fin (2 * N) → K),
      unifMass
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C => fun i : Fin k₀ =>
              (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) y =
      unifMass (id : (Fin C → Fin k₀ → K₀) × (Fin (2 * N) → K) → _) y := fun y =>
    (hunif y).trans (isUniformPushforward_id y).symm
  have hcomp := realZkAlgebraicView_eq_comp ι fs xs wTarget hwLo tW γ htW hρ round1ToR
  have htv : tvDist
      (realZkAlgebraicView ι fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR) = 0 := by
    rw [hcomp]
    exact tvDist_comp_eq_zero_of_eq hmass (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR)
  have hmerkle := salted_leaf_unindexed_rom_indistinguishable depth rows opened D hD
  rw [card_salt64, Nat.cast_pow, Nat.cast_ofNat, add_div] at hmerkle
  exact ⟨htv, hmerkle⟩

/-- **Executable `Hop 4` `v7-J` ZK (`F9 05`) Shipped Unindexed-Leaf (`UnindexedSaltedAns`)
Base-Field + Full-`2N` Full-Protocol HVZK (`exec_whir_zk_unindexed_hvzk_hop4_v7J`):**
Matches shipped `CertiWHIR/Wire.lean` (`payload ++ salt_64B` leaf hashing without leaf index)
on `hop4V7JParams .zk` (`L_0 = 2^28`, `N_RO ≤ 2^128`), proving exact algebraic `tvDist = 0`,
zero antipodal-average leakage across all `252` pairs, `1 / |Fp^5| ≤ 1 / 2^319`,
`40 / |Fp^5| ≤ 1 / 2^314`, explicit unindexed Merkle-hiding bound
`N_RO * L_unopened / 2^512 + L_unopened * (L_0 - 1) / 2^512`, AND concrete `≤ 1 / 2^355`. -/
theorem exec_whir_zk_unindexed_hvzk_hop4_v7J
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 505 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 505, xs i ≠ 0)
    {xsHalf : Fin 252 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 252, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 252, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 22) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 22), 2 ^ 22 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 22), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4V7JParams .zk
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 505 ∧
    505 ≤ 2 ^ p.logNumRows ∧
    (∀ evalPoint targets proof,
      Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true →
      ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
        (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        Cryptix.CertiWHIR.verifyWhirCore p.zkExtParams cur3 ch6
          (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true) ∧
    (∀ (f r : (Fin 22 → Bool) → Fp5Model) (z : Fin 22 → Fp5Model),
      Multilinear.mleEval (msbBlindVec f r) (Fin.snoc z 0) = Multilinear.mleEval f z) ∧
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 22) → GoldilocksField => fun i : Fin 252 =>
        ((msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (-xsHalf i)) * (2 : GoldilocksField)⁻¹)) ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    ((40 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hzk := whir_zk_baseField_full_2N_unindexed_hvzk Fp5Model.embedHom fs (by decide : 505 ≤ 2 ^ 22)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_unindexed_hvzk_advantage_256_margin_28 hL hN opened
  have h2nz : (2 : GoldilocksField) ≠ 0 := by decide
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, ?_,
    fun f r z => msbBlindVec_mle_extPoint f r z, ?_, hzk.1, hop4_rho_zero_prob_le,
    hop4_uncond_bad_chal_le, hzk.2, hzk.2.trans hmar⟩
  · intro evalPoint targets proof hacc
    exact (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.2.2.2
  · intro c
    exact msb_antipodal_avg_uniform (polyOfFin (fs c)) (by decide : 2 * 252 ≤ 2 ^ 22)
      h2nz hxsH hnzH hanti

/-- **Executable `Hop 4` `CDHZ25` ZK (`F9 05`) Shipped Unindexed-Leaf (`UnindexedSaltedAns`)
Base-Field + Full-`2N` Full-Protocol HVZK (`exec_whir_zk_unindexed_hvzk_hop4_cdhz25`):**
Matches shipped `CertiWHIR/Wire.lean` (`payload ++ salt_64B` leaf hashing without leaf index)
on `hop4Cdhz25Params .zk` (`L_0 = 2^28`, `N_RO ≤ 2^128`), proving exact algebraic `tvDist = 0`,
zero antipodal-average leakage across all `256` pairs, `1 / |Fp^5| ≤ 1 / 2^319`,
`40 / |Fp^5| ≤ 1 / 2^314`, explicit unindexed Merkle-hiding bound
`N_RO * L_unopened / 2^512 + L_unopened * (L_0 - 1) / 2^512`, AND concrete `≤ 1 / 2^355`. -/
theorem exec_whir_zk_unindexed_hvzk_hop4_cdhz25
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 513 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 513, xs i ≠ 0)
    {xsHalf : Fin 256 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 256, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 256, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 22) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 22), 2 ^ 22 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 22), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4Cdhz25Params .zk
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 513 ∧
    513 ≤ 2 ^ p.logNumRows ∧
    (∀ evalPoint targets proof,
      Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true →
      ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
        (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
        Cryptix.CertiWHIR.verifyWhirCore p.zkExtParams cur3 ch6
          (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
          (some zookRho) = true) ∧
    (∀ (f r : (Fin 22 → Bool) → Fp5Model) (z : Fin 22 → Fp5Model),
      Multilinear.mleEval (msbBlindVec f r) (Fin.snoc z 0) = Multilinear.mleEval f z) ∧
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 22) → GoldilocksField => fun i : Fin 256 =>
        ((msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 22) (polyOfFin (fs c)) r).eval (-xsHalf i)) * (2 : GoldilocksField)⁻¹)) ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    ((40 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hzk := whir_zk_baseField_full_2N_unindexed_hvzk Fp5Model.embedHom fs (by decide : 513 ≤ 2 ^ 22)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_unindexed_hvzk_advantage_256_margin_28 hL hN opened
  have h2nz : (2 : GoldilocksField) ≠ 0 := by decide
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, ?_,
    fun f r z => msbBlindVec_mle_extPoint f r z, ?_, hzk.1, hop4_rho_zero_prob_le,
    hop4_uncond_bad_chal_le, hzk.2, hzk.2.trans hmar⟩
  · intro evalPoint targets proof hacc
    exact (verifyZkMulti_guards hacc).2.2.2.2.2.2.2.2.2.2
  · intro c
    exact msb_antipodal_avg_uniform (polyOfFin (fs c)) (by decide : 2 * 256 ≤ 2 ^ 22)
      h2nz hxsH hnzH hanti

/-! ## Strict Axiom Fences for Option D2 (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_zk_baseField_full_2N_unindexed_hvzk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_zk_baseField_full_2N_unindexed_hvzk

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_unindexed_hvzk_hop4_v7J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_unindexed_hvzk_hop4_v7J

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_unindexed_hvzk_hop4_cdhz25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_unindexed_hvzk_hop4_cdhz25

/-! ## 7. Option A (`m_4 = 23`) & Live `verifyWhirZkWithWeightWith` (`F9 05`) QROM-128 Capstones -/

/-- Option A (`m_4 = 23`) `Hop 4` `v7-J` ZK QROM context (`hop4V7JM23ZkParams`, `R = 5`, `qpow = 32`). -/
def hop4V7JM23ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4V7JM23ZkParams, hop4V7JM23ZkWhirLadder.rounds, evalPointArr, targetsArr⟩

/-- Option A (`m_4 = 23`) `Hop 4` `CDHZ25` ZK QROM context (`hop4Cdhz25M23ZkParams`, `R = 5`, `qpow = 34`). -/
def hop4Cdhz25M23ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams, hop4Cdhz25M23ZkWhirLadder.rounds, evalPointArr, targetsArr⟩

/-- Option A (`m_4 = 23`) `Hop 4` `v7-J` Transparent QROM context (`hop4V7JM23TransParams`, `R = 5`, `b0 = 9`, `qpow = 28`). -/
def hop4V7JM23TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4V7JM23TransParams, hop4V7JM23TransWhirLadder.rounds, evalPointArr, targetsArr⟩

/-- Option A (`m_4 = 23`) `Hop 4` `CDHZ25` Transparent QROM context (`hop4Cdhz25M23TransParams`, `R = 5`, `b0 = 9`, `qpow = 28`). -/
def hop4Cdhz25M23TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨Cryptix.CertiWHIR.hop4Cdhz25M23TransParams, hop4Cdhz25M23TransWhirLadder.rounds, evalPointArr, targetsArr⟩

theorem hop4V7JM23ZkCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JM23ZkCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4V7JM23ZkWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4Cdhz25M23ZkCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25M23ZkCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4Cdhz25M23ZkWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4V7JM23TransCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JM23TransCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4V7JM23TransWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4Cdhz25M23TransCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25M23TransCtx e t).OK :=
  whirQromGenCtx_ok_of_eq <| whirQromGenCtx_ok_of_ladder hop4Cdhz25M23TransWhirLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4V7JZkCtx_step0Weight259_ok (e t : Array GoldilocksExt5) :
    ((hop4V7JZkCtx e t).rcAt 0).step0WeightOK259 :=
  hop4V7JZkRound0_step0Weight259_ok

theorem hop4Cdhz25ZkCtx_step0Weight259_ok (e t : Array GoldilocksExt5) :
    ((hop4Cdhz25ZkCtx e t).rcAt 0).step0WeightOK259 :=
  hop4Cdhz25ZkRound0_step0Weight259_ok

theorem hop4V7JM23ZkCtx_step0Weight259_ok (e t : Array GoldilocksExt5) :
    ((hop4V7JM23ZkCtx e t).rcAt 0).step0WeightOK259 :=
  hop4V7JM23ZkRound0_step0Weight259_ok

theorem hop4Cdhz25M23ZkCtx_step0Weight259_ok (e t : Array GoldilocksExt5) :
    ((hop4Cdhz25M23ZkCtx e t).rcAt 0).step0WeightOK259 :=
  hop4Cdhz25M23ZkRound0_step0Weight259_ok

private theorem zk_with_weight_guards_of_accept {H : WhirHashOracle} {p : WhirParams}
    {evalPoint targets : Array GoldilocksExt5} {em : ExtraMaskOpening} {proof : ByteArray}
    {root0 : Digest64} {maskTarget : GoldilocksExt5}
    (hge2 : 2 ≤ p.zkExtParams.numRounds)
    (hacc : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof =
      some (root0, maskTarget)) :
    4 ≤ proof.size ∧
    proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
    em.rDots.size = p.numCols ∧
    em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger)
      (zookRho batchGamma betaMask combRand : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)),
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      let ch0 := initWhirChallengerMultiWith H p evalPoint targets
      let ch1 := ch0.observeDigest64 root0
      let chMt := observeTaggedWith H ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let chEm0 := observeTaggedWith H chMt .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
      let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
        (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
      let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
      sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
      sampleChallengeExt5With H ch4 = some (ch5, betaMask) ∧
      readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods) ∧
      sampleChallengeExt5With H ch6 = some (ch7, combRand) := by
  have hq : ∀ r < p.zkExtParams.numRounds,
      p.zkExtParams.queries[r]? = some (p.zkExtParams.queries.getD r 0) := fun r hr => by
    have hlt : r < p.zkExtParams.queries.length := hr
    rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  obtain ⟨ext⟩ := verifyWhirZkWithWeightWith_fullR_extract hge2 hq hacc
  obtain ⟨hsz, h0, h1, h2, h3, hcur0⟩ := (twoCursor_init_zk_iff proof ext.cur0).mp ext.hinit
  exact ⟨hsz, h0, h1, h2, h3, ext.hrdots, ext.hmsbSz,
    ext.cur0, ext.cur1, ext.cur2, ext.cur3, ext.ch3, ext.ch4, ext.ch5, ext.ch6, ext.ch7,
    ext.zookRho, ext.batchGamma, ext.betaMask, ext.combRand, ext.baseOods,
    hcur0, ext.hroot0, ext.hmask, ext.hrho, ext.hgamma, ext.hbeta, ext.hoods, ext.hcomb⟩

private theorem zk_with_weight_guards_of_forge {A : Type*} {ctx : WhirQromGenCtx}
    (hctx : ctx.OK) {em : ExtraMaskOpening} {proofOf : A → ByteArray}
    {s : COState A WhirQromX WhirQromY} (hs : WhirForgeZkWithWeightGen ctx em proofOf s) :
    4 ≤ (proofOf s.1).size ∧
    (proofOf s.1)[0]! = 0xF9 ∧ (proofOf s.1)[1]! = 0x05 ∧
    (proofOf s.1)[2]! = 0x00 ∧ (proofOf s.1)[3]! = 0x06 ∧
    em.rDots.size = ctx.p.numCols ∧
    em.msbWeights.size ≤ 2 ^ ctx.p.logNumRows ∧
    let H := whirOracleOfDbFor ctx.numRounds s.2
    let p := ctx.p
    ∃ (root0 : Digest64) (maskTarget : GoldilocksExt5)
      (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger)
      (zookRho batchGamma betaMask combRand : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)),
      cur0 = ⟨proofOf s.1, 4, (proofOf s.1).size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      let ch0 := initWhirChallengerMultiWith H p ctx.evalPointArr ctx.targetsArr
      let ch1 := ch0.observeDigest64 root0
      let chMt := observeTaggedWith H ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let chEm0 := observeTaggedWith H chMt .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
      let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
        (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
      let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
      sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
      sampleChallengeExt5With H ch4 = some (ch5, betaMask) ∧
      readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods) ∧
      sampleChallengeExt5With H ch6 = some (ch7, combRand) := by
  obtain ⟨root0, maskTarget, hacc, _⟩ := hs
  have hge2 : 2 ≤ ctx.p.zkExtParams.numRounds := hctx.numRoundsGe2
  obtain ⟨hsz, h0, h1, h2, h3, hrd, hmsb, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, ch7,
    zookRho, batchGamma, betaMask, combRand, baseOods, hrest⟩ :=
    zk_with_weight_guards_of_accept hge2 hacc
  exact ⟨hsz, h0, h1, h2, h3, hrd, hmsb, root0, maskTarget,
    cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, ch7,
    zookRho, batchGamma, betaMask, combRand, baseOods, hrest⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for live `verifyWhirZkWithWeightWith`
(`F9 05`, `extraMask = some em`) at `Hop 4` `v7-J` (`m = 22`, `R = 5`, `qpow = 32`,
`q = [63, 48, 40, 35, 31]`):**
Directly closes Red-Team A1 on `m = 22` `v7-J` by certifying 3-stage Round-0 peeling
(`betaMask → batchGamma → zookRho`) recovering ALL 6 clauses of `ExistsValidWhirOpeningZkWithWeight`,
strict 5-digest FS order (`root0`, `maskTarget`, `em.msbCoord`, `em.rDots`, `em.maskEval` before
`zookRho`, `batchGamma`, `betaMask`), and `measProb Forge ≤ ((Q + Nv) / 2^128)^2 < 1`! -/
theorem exec_qrom_soundness_hop4_v7J_zk_with_weight_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4V7JZkCtx evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4V7JZkCtx evalPointArr targetsArr
    let p := Cryptix.CertiWHIR.hop4V7JParams .zk
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZkWithWeightGen ctx em proofS
    (Cryptix.CertiWHIR.hop4V7JCert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧
      em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
      let H := whirOracleOfDbFor ctx.numRounds s.2
      ∃ (root0 : Digest64) (maskTarget : GoldilocksExt5)
        (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger)
        (zookRho batchGamma betaMask combRand : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)),
        cur0 = ⟨proofS s.1, 4, (proofS s.1).size⟩ ∧
        cur0.readFrontDigest64 = some (cur1, root0) ∧
        cur1.readFrontExt5 = some (cur2, maskTarget) ∧
        let ch0 := initWhirChallengerMultiWith H p evalPointArr targetsArr
        let ch1 := ch0.observeDigest64 root0
        let chMt := observeTaggedWith H ch1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
        let chEm0 := observeTaggedWith H chMt .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
        let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
          (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
        let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
        sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
        sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
        sampleChallengeExt5With H ch4 = some (ch5, betaMask) ∧
        readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods) ∧
        sampleChallengeExt5With H ch6 = some (ch7, combRand)) ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hctx := hop4V7JZkCtx_ok evalPointArr targetsArr
  have hq := qrom_soundness_whir_gen_zk_with_weight_128 hctx rfl
    (hop4V7JZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hNv hN proofOf
  exact ⟨(hop4V7JCert_exec_matches .zk).2.1, whir_exec_domain_separation.2.2.2,
    fun _ hs => zk_with_weight_guards_of_forge hctx hs, hq.1, hq.2⟩

/-- **128-bit PQ QROM-Q1 Decay Corollary for `Hop 4` `v7-J` (`m = 22`) `verifyWhirZkWithWeightWith`:**
whenever `Q + Nv ≤ 2 ^ (128 - s)`, forgery probability decays to `≤ 1 / 2 ^ (2 * s)`. -/
theorem exec_qrom_soundness_hop4_v7J_zk_with_weight_128_decay
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4V7JZkCtx evalPointArr targetsArr) em
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    let ctx := hop4V7JZkCtx evalPointArr targetsArr
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_gen_zk_with_weight_128_decay (hop4V7JZkCtx_ok evalPointArr targetsArr) rfl
    (hop4V7JZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hs hNv hN proofOf

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for live `verifyWhirZkWithWeightWith`
(`F9 05`, `extraMask = some em`) at `Hop 4` `CDHZ25` (`m = 22`, `R = 5`, `qpow = 34`,
`q = [64, 49, 41, 35, 31]`).** -/
theorem exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4Cdhz25ZkCtx evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4Cdhz25ZkCtx evalPointArr targetsArr
    let p := Cryptix.CertiWHIR.hop4Cdhz25Params .zk
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZkWithWeightGen ctx em proofS
    (Cryptix.CertiWHIR.hop4Cdhz25Cert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧
      em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
      let H := whirOracleOfDbFor ctx.numRounds s.2
      ∃ (root0 : Digest64) (maskTarget : GoldilocksExt5)
        (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger)
        (zookRho batchGamma betaMask combRand : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)),
        cur0 = ⟨proofS s.1, 4, (proofS s.1).size⟩ ∧
        cur0.readFrontDigest64 = some (cur1, root0) ∧
        cur1.readFrontExt5 = some (cur2, maskTarget) ∧
        let ch0 := initWhirChallengerMultiWith H p evalPointArr targetsArr
        let ch1 := ch0.observeDigest64 root0
        let chMt := observeTaggedWith H ch1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
        let chEm0 := observeTaggedWith H chMt .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
        let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
          (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
        let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
        sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
        sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
        sampleChallengeExt5With H ch4 = some (ch5, betaMask) ∧
        readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods) ∧
        sampleChallengeExt5With H ch6 = some (ch7, combRand)) ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hctx := hop4Cdhz25ZkCtx_ok evalPointArr targetsArr
  have hq := qrom_soundness_whir_gen_zk_with_weight_128 hctx rfl
    (hop4Cdhz25ZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hNv hN proofOf
  exact ⟨(hop4Cdhz25Cert_exec_matches .zk).2.1, whir_exec_domain_separation.2.2.2,
    fun _ hs => zk_with_weight_guards_of_forge hctx hs, hq.1, hq.2⟩

/-- **128-bit PQ QROM-Q1 Decay Corollary for `Hop 4` `CDHZ25` (`m = 22`) `verifyWhirZkWithWeightWith`.** -/
theorem exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128_decay
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4Cdhz25ZkCtx evalPointArr targetsArr) em
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    let ctx := hop4Cdhz25ZkCtx evalPointArr targetsArr
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_gen_zk_with_weight_128_decay (hop4Cdhz25ZkCtx_ok evalPointArr targetsArr) rfl
    (hop4Cdhz25ZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hs hNv hN proofOf

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for Option A (`m_4 = 23`) live
`verifyWhirZkWithWeightWith` (`F9 05`, `extraMask = some em`) at `Hop 4` `v7-J`
(`m = 23 -> m_ext = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 8, qpow = 32, R = 5, d0 = 32`,
`q = [65, 49, 41, 35, 32]`):**
Directly closes Red-Team A1 on shipped Option A `m_4 = 23` `v7-J` ZK! -/
theorem exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4V7JM23ZkCtx evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4V7JM23ZkCtx evalPointArr targetsArr
    let p := Cryptix.CertiWHIR.hop4V7JM23ZkParams
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZkWithWeightGen ctx em proofS
    Cryptix.CertiWHIR.hop4V7JM23ZkCert.checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧
      em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
      let H := whirOracleOfDbFor ctx.numRounds s.2
      ∃ (root0 : Digest64) (maskTarget : GoldilocksExt5)
        (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger)
        (zookRho batchGamma betaMask combRand : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)),
        cur0 = ⟨proofS s.1, 4, (proofS s.1).size⟩ ∧
        cur0.readFrontDigest64 = some (cur1, root0) ∧
        cur1.readFrontExt5 = some (cur2, maskTarget) ∧
        let ch0 := initWhirChallengerMultiWith H p evalPointArr targetsArr
        let ch1 := ch0.observeDigest64 root0
        let chMt := observeTaggedWith H ch1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
        let chEm0 := observeTaggedWith H chMt .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
        let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
          (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
        let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
        sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
        sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
        sampleChallengeExt5With H ch4 = some (ch5, betaMask) ∧
        readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods) ∧
        sampleChallengeExt5With H ch6 = some (ch7, combRand)) ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hctx := hop4V7JM23ZkCtx_ok evalPointArr targetsArr
  have hq := qrom_soundness_whir_gen_zk_with_weight_128 hctx rfl
    (hop4V7JM23ZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hNv hN proofOf
  exact ⟨hop4V7JM23ZkCert_exec_matches.2.1, whir_exec_domain_separation.2.2.2,
    fun _ hs => zk_with_weight_guards_of_forge hctx hs, hq.1, hq.2⟩

/-- **128-bit PQ QROM-Q1 Decay Corollary for Option A (`m_4 = 23`) `Hop 4` `v7-J`
`verifyWhirZkWithWeightWith`.** -/
theorem exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128_decay
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4V7JM23ZkCtx evalPointArr targetsArr) em
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    let ctx := hop4V7JM23ZkCtx evalPointArr targetsArr
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_gen_zk_with_weight_128_decay (hop4V7JM23ZkCtx_ok evalPointArr targetsArr) rfl
    (hop4V7JM23ZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hs hNv hN proofOf

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for Option A (`m_4 = 23`) live
`verifyWhirZkWithWeightWith` (`F9 05`, `extraMask = some em`) at `Hop 4` `CDHZ25`
(`m = 23 -> m_ext = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 8, qpow = 34, R = 5, d0 = 32`,
`q = [65, 49, 41, 36, 32]`):**
Directly closes Red-Team A1 on shipped Option A `m_4 = 23` `CDHZ25` ZK! -/
theorem exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4Cdhz25M23ZkCtx evalPointArr targetsArr
    let p := Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZkWithWeightGen ctx em proofS
    Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert.checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x05 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧
      em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
      let H := whirOracleOfDbFor ctx.numRounds s.2
      ∃ (root0 : Digest64) (maskTarget : GoldilocksExt5)
        (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger)
        (zookRho batchGamma betaMask combRand : GoldilocksExt5)
        (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)),
        cur0 = ⟨proofS s.1, 4, (proofS s.1).size⟩ ∧
        cur0.readFrontDigest64 = some (cur1, root0) ∧
        cur1.readFrontExt5 = some (cur2, maskTarget) ∧
        let ch0 := initWhirChallengerMultiWith H p evalPointArr targetsArr
        let ch1 := ch0.observeDigest64 root0
        let chMt := observeTaggedWith H ch1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
        let chEm0 := observeTaggedWith H chMt .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
        let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
          (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
        let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
        sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
        sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
        sampleChallengeExt5With H ch4 = some (ch5, betaMask) ∧
        readOodSamplesWith H cur2 ch5 p.zkExtParams.oodSamples = some (cur3, ch6, baseOods) ∧
        sampleChallengeExt5With H ch6 = some (ch7, combRand)) ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hctx := hop4Cdhz25M23ZkCtx_ok evalPointArr targetsArr
  have hq := qrom_soundness_whir_gen_zk_with_weight_128 hctx rfl
    (hop4Cdhz25M23ZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hNv hN proofOf
  exact ⟨hop4Cdhz25M23ZkCert_exec_matches.2.1, whir_exec_domain_separation.2.2.2,
    fun _ hs => zk_with_weight_guards_of_forge hctx hs, hq.1, hq.2⟩

/-- **128-bit PQ QROM-Q1 Decay Corollary for Option A (`m_4 = 23`) `Hop 4` `CDHZ25`
`verifyWhirZkWithWeightWith`.** -/
theorem exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128_decay
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    let ctx := hop4Cdhz25M23ZkCtx evalPointArr targetsArr
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_gen_zk_with_weight_128_decay (hop4Cdhz25M23ZkCtx_ok evalPointArr targetsArr) rfl
    (hop4Cdhz25M23ZkCtx_step0Weight259_ok evalPointArr targetsArr) em hAdvU hψ0 hs hNv hN proofOf

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for Option A (`m_4 = 23`) `Hop 4`
`v7-J` Transparent (`F9 04`):**
`(m = 23, C = 20, b0 = 9, k = 3, s = 1, fln = 8, qpow = 28, R = 5, d0 = 32,
q = [58, 46, 39, 34, 31])`. -/
theorem exec_qrom_soundness_hop4_v7J_m23_transparent_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4V7JM23TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4V7JM23TransCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop4V7JM23TransCert.checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop4V7JM23TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop4V7JM23TransCert_exec_matches.2.1, whir_exec_domain_separation.1,
    fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **128-bit PQ QROM-Q1 Decay Corollary for Option A (`m_4 = 23`) `Hop 4` `v7-J` Transparent.** -/
theorem exec_qrom_soundness_hop4_v7J_m23_transparent_128_decay
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4V7JM23TransCtx evalPointArr targetsArr)
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    let ctx := hop4V7JM23TransCtx evalPointArr targetsArr
    measProb
      (WhirForgeTransparentGen ctx
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_gen_transparent_128_decay (hop4V7JM23TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hs hNv hN proofOf

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for Option A (`m_4 = 23`) `Hop 4`
`CDHZ25` Transparent (`F9 04`):**
`(m = 23, C = 20, b0 = 9, k = 3, s = 1, fln = 8, qpow = 28, R = 5, d0 = 32,
q = [60, 47, 40, 35, 32])`. -/
theorem exec_qrom_soundness_hop4_cdhz25_m23_transparent_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4Cdhz25M23TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := hop4Cdhz25M23TransCtx evalPointArr targetsArr
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparentGen ctx proofS
    Cryptix.CertiWHIR.hop4Cdhz25M23TransCert.checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofS s.1).size ∧
      (proofS s.1)[0]! = 0xF9 ∧ (proofS s.1)[1]! = 0x04 ∧
      (proofS s.1)[2]! = 0x00 ∧ (proofS s.1)[3]! = 0x06) ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hq := qrom_soundness_whir_gen_transparent_128 (hop4Cdhz25M23TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hNv hN proofOf
  exact ⟨hop4Cdhz25M23TransCert_exec_matches.2.1, whir_exec_domain_separation.1,
    fun _ hs => trans_hdr_of_forge hs, hq.1, hq.2⟩

/-- **128-bit PQ QROM-Q1 Decay Corollary for Option A (`m_4 = 23`) `Hop 4` `CDHZ25` Transparent.** -/
theorem exec_qrom_soundness_hop4_cdhz25_m23_transparent_128_decay
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4Cdhz25M23TransCtx evalPointArr targetsArr)
      (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))] :
    let ctx := hop4Cdhz25M23TransCtx evalPointArr targetsArr
    measProb
      (WhirForgeTransparentGen ctx
        (fun st : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv st)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_gen_transparent_128_decay (hop4Cdhz25M23TransCtx_ok evalPointArr targetsArr) rfl
    hAdvU hψ0 hs hNv hN proofOf

/-! ## 8. `hwLo`-Free `verifyWhirZkWithWeightWith` Unindexed 64B-Salt HVZK (`m = 22` & Option A `m = 23`) -/

/-- **Executable `Hop 4` `v7-J` (`m = 22`) Live `verifyWhirZkWithWeightWith` (`F9 05`, `msbCoord ≠ 0`)
`hwLo`-Free Unindexed-Salt Full-Protocol HVZK (Closes Red-Team A1 Part 2 & A5):**
Eliminates the obsolete `hwLo : ∀ j ≥ N, wTarget j = 0` hypothesis completely!
Works for ANY `S ≤ 2 ^ 11` (covering `Hop4ZkMaskLayout.build 22` with `982 ≤ 2048` slots),
`k₀ = q_0 * 2^k = 504`, `L_0 = 2 ^ 28`, `N_RO ≤ 2 ^ 128`, `msbCoord ≠ 0`, `ρ ≠ 0`:
* Exact algebraic `tvDist = 0` on every `evalPoint : Fin 22 → Fp5Model` satisfying `SuffixKerSurj`,
* Bad-`evalPoint` probability `≤ 1 / 2^315` (`< 1 / 2^314`),
* Marginalized expected algebraic `tvDist ≤ 1 / 2^315` (`< 1 / 2^314`),
* `Pr[ρ = 0] = 1 / |Fp^5| ≤ 1 / 2^319`,
* Shipped unindexed `UnindexedSaltedAns` 64B-salt Merkle hiding `≤ 1 / 2^355`. -/
theorem exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 504 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 504, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4V7JParams .zk
    let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 504 ∧
    (Hop4Air.Hop4ZkMaskLayout.build 22).totalSlots ≤ 2 ^ 11 ∧
    (Hop4Air.validateHop4ZkLayout p).isSome = true ∧
    (∀ evalPoint targets em proof root0 maskTarget,
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith blake2bWhirOracle p
        evalPoint targets (some em) proof = some (root0, maskTarget) →
      4 ≤ proof.size ∧ proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows) ∧
    (∀ evalPoint : Fin 22 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 22 → Fp5Model) → (Fin 22 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 22 → Fp5Model) → (Fin 22 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hzk := whir_zk_with_weight_hop4_fp5_unindexed_hvzk (b := 11) (t := 11)
    (by decide) (by decide) hSb (by decide : 504 < 2 ^ 11) hL hN
    fs hxs hnz hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, ?_,
    hzk.1, hzk.2.1, hzk.2.2.1, hop4_rho_zero_prob_le, hzk.2.2.2.1, hzk.2.2.2.2⟩
  intro evalPoint targets em proof root0 maskTarget hacc
  obtain ⟨hsz, h0, h1, h2, h3, hrd, hmsb', _⟩ :=
    zk_with_weight_guards_of_accept (by decide) hacc
  exact ⟨hsz, h0, h1, h2, h3, hrd, hmsb'⟩

/-- **Executable `Hop 4` `v7-J` (`m = 22`) `verifyWhirZkWithWeightWith` (`msbCoord = 0`)
`hwLo`-Free Unconditional Exact `tvDist = 0` + Unindexed 64B-Salt HVZK (`≤ 1 / 2^355`).** -/
theorem exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 504 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 504, xs i ≠ 0)
    (wEval : Fin (2 ^ 22) → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin 20 → Fp5Model)
    (htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 22), wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4V7JParams .zk
    let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 504 ∧
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4V7JParams .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
  have hkS : 504 + S ≤ 2 ^ 22 := by omega
  have hzk := whir_zk_with_weight_hop4_fp5_msbZero_unindexed_hvzk hSN hkS hL hN
    fs hxs hnz wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  exact ⟨rfl, by decide +kernel, rfl, hzk.1, hzk.2.1, hzk.2.2⟩

/-- **Executable `Hop 4` `CDHZ25` (`m = 22`) Live `verifyWhirZkWithWeightWith` (`F9 05`, `msbCoord ≠ 0`)
`hwLo`-Free Unindexed-Salt Full-Protocol HVZK (Closes Red-Team A1 Part 2 & A5):**
`k₀ = 512`, `S ≤ 2 ^ 11`, `L_0 = 2 ^ 28`, `N_RO ≤ 2 ^ 128`, bad-`evalPoint` & expected algebraic
`tvDist ≤ 1 / 2^315 < 1 / 2^314`, unindexed 64B-salt Merkle hiding `≤ 1 / 2^355`. -/
theorem exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 512 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 512, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4Cdhz25Params .zk
    let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 512 ∧
    (Hop4Air.Hop4ZkMaskLayout.build 22).totalSlots ≤ 2 ^ 11 ∧
    (Hop4Air.validateHop4ZkLayout p).isSome = true ∧
    (∀ evalPoint targets em proof root0 maskTarget,
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith blake2bWhirOracle p
        evalPoint targets (some em) proof = some (root0, maskTarget) →
      4 ≤ proof.size ∧ proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows) ∧
    (∀ evalPoint : Fin 22 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 22 → Fp5Model) → (Fin 22 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 22 → Fp5Model) → (Fin 22 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hzk := whir_zk_with_weight_hop4_fp5_unindexed_hvzk (b := 11) (t := 11)
    (by decide) (by decide) hSb (by decide : 512 < 2 ^ 11) hL hN
    fs hxs hnz hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, ?_,
    hzk.1, hzk.2.1, hzk.2.2.1, hop4_rho_zero_prob_le, hzk.2.2.2.1, hzk.2.2.2.2⟩
  intro evalPoint targets em proof root0 maskTarget hacc
  obtain ⟨hsz, h0, h1, h2, h3, hrd, hmsb', _⟩ :=
    zk_with_weight_guards_of_accept (by decide) hacc
  exact ⟨hsz, h0, h1, h2, h3, hrd, hmsb'⟩

/-- **Executable `Hop 4` `CDHZ25` (`m = 22`) `verifyWhirZkWithWeightWith` (`msbCoord = 0`)
`hwLo`-Free Unconditional Exact `tvDist = 0` + Unindexed 64B-Salt HVZK (`≤ 1 / 2^355`).** -/
theorem exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 22) → GoldilocksField)
    {xs : Fin 512 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 512, xs i ≠ 0)
    (wEval : Fin (2 ^ 22) → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin 20 → Fp5Model)
    (htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 22), wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 22) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4Cdhz25Params .zk
    let hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 512 ∧
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (Cryptix.CertiWHIR.hop4Cdhz25Params .zk).zkExtParams.roundLeaves 0 ≤ 2 ^ 28 := by
    decide +kernel
  have hSN : S ≤ 2 ^ 22 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 22)
  have hkS : 512 + S ≤ 2 ^ 22 := by omega
  have hzk := whir_zk_with_weight_hop4_fp5_msbZero_unindexed_hvzk hSN hkS hL hN
    fs hxs hnz wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  exact ⟨rfl, by decide +kernel, rfl, hzk.1, hzk.2.1, hzk.2.2⟩

/-- Concrete Goldilocks `Fp5Model` Option A (`m_4 = 23`, `b = 11, t = 12`, `L ≤ 2 ^ 29`)
standalone `verifyWhirZkWithWeightWith` (`msbCoord ≠ 0`) `hwLo`-free unindexed 64B-salt HVZK:
bad-`evalPoint` & expected algebraic `tvDist ≤ 1 / 2^315 < 1 / 2^314`, unindexed Merkle hiding
`≤ N_RO * L_unopened / 2^512 + L_unopened * (L - 1) / 2^512 ≤ 1 / 2^354`. -/
private theorem whir_zk_with_weight_hop4_m23_fp5_unindexed_hvzk
    {RestView : Type*} [Fintype RestView]
    {C S k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hk₀b : k₀ < 2 ^ 11)
    (hL : L ≤ 2 ^ 29) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin C → Fin (2 ^ 23) → GoldilocksField) {xs : Fin k₀ → GoldilocksField}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    (∀ evalPoint : Fin 23 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      1 / (2 : ℝ) ^ 354 := by
  have hcard : Fintype.card Fp5Model = (Fintype.card GoldilocksField) ^ 5 :=
    Fp5Model.card_fp5Model.trans (congrArg (· ^ 5) (ZMod.card Goldilocks.order).symm)
  have hmain := whir_zk_with_weight_msbNeZero_unindexed_hvzk (b := 11) (t := 12)
    Fp5Model.embedHom hcard hSb hk₀b (by decide : 1 ≤ 12)
    fs hxs hnz hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  have hle := fp5_bad_evalPoint_bound_le_pow315 (b := 11) (t := 12) (by decide) (by decide)
  have hmar := whir_zook_unindexed_hvzk_advantage_256_margin_29 hL hN opened
  have h21 :
      unifProb (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
        (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom
          (le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)) xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 := by
    have h1 := hmain.2.1
    rw [show (5 - 1 : ℕ) = 4 from rfl] at h1
    exact h1.trans hle
  have h22 :
      unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights (le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)) msbWeights)
              γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom
              (le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23))
              xs (eqWeights evalPoint) msbCoord msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 := by
    have h2 := hmain.2.2.1
    rw [show (5 - 1 : ℕ) = 4 from rfl] at h2
    exact h2.trans hle
  exact ⟨hmain.1, h21, h22, hmain.2.2.2, hmain.2.2.2.trans hmar⟩

/-- **Executable Option A (`m_4 = 23`) `Hop 4` `v7-J` Live `verifyWhirZkWithWeightWith`
(`F9 05`, `msbCoord ≠ 0`) `hwLo`-Free Unindexed-Salt Full-Protocol HVZK
(Closes Red-Team A1 Part 2 & A5 on Shipped Production `m_4 = 23`):**
Works for ANY `S ≤ 2 ^ 11` (covering `Hop4ZkMaskLayout.build 23` with `1057 ≤ 2048` slots),
`k₀ = q_0 * 2^k = 520`, `L_0 = 2 ^ 29`, `N_RO ≤ 2 ^ 128`, `msbCoord ≠ 0`, `ρ ≠ 0`:
* Exact algebraic `tvDist = 0` on every `evalPoint : Fin 23 → Fp5Model` satisfying `SuffixKerSurj`,
* Bad-`evalPoint` probability `≤ 1 / 2^315` (`< 1 / 2^314`),
* Marginalized expected algebraic `tvDist ≤ 1 / 2^315` (`< 1 / 2^314`),
* `Pr[ρ = 0] = 1 / |Fp^5| ≤ 1 / 2^319`,
* Shipped unindexed `UnindexedSaltedAns` 64B-salt Merkle hiding `≤ 1 / 2^354`. -/
theorem exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4V7JM23ZkParams
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 520 ∧
    (Hop4Air.Hop4ZkMaskLayout.build 23).totalSlots ≤ 2 ^ 11 ∧
    (Hop4Air.validateHop4ZkLayout p).isSome = true ∧
    (∀ evalPoint targets em proof root0 maskTarget,
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith blake2bWhirOracle p
        evalPoint targets (some em) proof = some (root0, maskTarget) →
      4 ≤ proof.size ∧ proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows) ∧
    (∀ evalPoint : Fin 23 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  have hL : 2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0 ≤ 2 ^ 29 := by
    decide +kernel
  have hzk := whir_zk_with_weight_hop4_m23_fp5_unindexed_hvzk
    hSb (by decide : 520 < 2 ^ 11) hL hN
    fs hxs hnz hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, ?_,
    hzk.1, hzk.2.1, hzk.2.2.1, hop4_rho_zero_prob_le, hzk.2.2.2.1, hzk.2.2.2.2⟩
  intro evalPoint targets em proof root0 maskTarget hacc
  obtain ⟨hsz, h0, h1, h2, h3, hrd, hmsb', _⟩ :=
    zk_with_weight_guards_of_accept (by decide) hacc
  exact ⟨hsz, h0, h1, h2, h3, hrd, hmsb'⟩

/-- **Executable Option A (`m_4 = 23`) `Hop 4` `v7-J` `verifyWhirZkWithWeightWith` (`msbCoord = 0`)
`hwLo`-Free Unconditional Exact `tvDist = 0` + Unindexed 64B-Salt HVZK (`≤ 1 / 2^354`).** -/
theorem exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J_m23
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin 20 → Fp5Model)
    (htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4V7JM23ZkParams
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 520 ∧
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  have hL : 2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0 ≤ 2 ^ 29 := by
    decide +kernel
  have hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
  have hkS : 520 + S ≤ 2 ^ 23 := by omega
  have hzk := whir_zk_with_weight_msbZero_unindexed_hvzk Fp5Model.embedHom hSN hkS
    fs hxs hnz wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_unindexed_hvzk_advantage_256_margin_29 hL hN opened
  exact ⟨rfl, by decide +kernel, rfl, hzk.1, hzk.2, hzk.2.trans hmar⟩

/-- **Executable Option A (`m_4 = 23`) `Hop 4` `CDHZ25` Live `verifyWhirZkWithWeightWith`
(`F9 05`, `msbCoord ≠ 0`) `hwLo`-Free Unindexed-Salt Full-Protocol HVZK
(Closes Red-Team A1 Part 2 & A5 on Shipped Production `m_4 = 23`):**
`k₀ = 520`, `S ≤ 2 ^ 11`, `L_0 = 2 ^ 29`, `N_RO ≤ 2 ^ 128`, bad-`evalPoint` & expected algebraic
`tvDist ≤ 1 / 2^315 < 1 / 2^314`, unindexed 64B-salt Merkle hiding `≤ 1 / 2^354`. -/
theorem exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 520 ∧
    (Hop4Air.Hop4ZkMaskLayout.build 23).totalSlots ≤ 2 ^ 11 ∧
    (Hop4Air.validateHop4ZkLayout p).isSome = true ∧
    (∀ evalPoint targets em proof root0 maskTarget,
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith blake2bWhirOracle p
        evalPoint targets (some em) proof = some (root0, maskTarget) →
      4 ≤ proof.size ∧ proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows) ∧
    (∀ evalPoint : Fin 23 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  have hL : 2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0 ≤ 2 ^ 29 := by
    decide +kernel
  have hzk := whir_zk_with_weight_hop4_m23_fp5_unindexed_hvzk
    hSb (by decide : 520 < 2 ^ 11) hL hN
    fs hxs hnz hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  refine ⟨rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, ?_,
    hzk.1, hzk.2.1, hzk.2.2.1, hop4_rho_zero_prob_le, hzk.2.2.2.1, hzk.2.2.2.2⟩
  intro evalPoint targets em proof root0 maskTarget hacc
  obtain ⟨hsz, h0, h1, h2, h3, hrd, hmsb', _⟩ :=
    zk_with_weight_guards_of_accept (by decide) hacc
  exact ⟨hsz, h0, h1, h2, h3, hrd, hmsb'⟩

/-- **Executable Option A (`m_4 = 23`) `Hop 4` `CDHZ25` `verifyWhirZkWithWeightWith` (`msbCoord = 0`)
`hwLo`-Free Unconditional Exact `tvDist = 0` + Unindexed 64B-Salt HVZK (`≤ 1 / 2^354`).** -/
theorem exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25_m23
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin 20 → Fp5Model)
    (htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 520 ∧
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  have hL : 2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0 ≤ 2 ^ 29 := by
    decide +kernel
  have hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
  have hkS : 520 + S ≤ 2 ^ 23 := by omega
  have hzk := whir_zk_with_weight_msbZero_unindexed_hvzk Fp5Model.embedHom hSN hkS
    fs hxs hnz wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_unindexed_hvzk_advantage_256_margin_29 hL hN opened
  exact ⟨rfl, by decide +kernel, rfl, hzk.1, hzk.2, hzk.2.trans hmar⟩

/-! ## Strict Axiom Fences for Option A (`m_4 = 23`), `F9 05` WithWeight QROM-128 & `hwLo`-Free HVZK (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_with_weight_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_with_weight_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_with_weight_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_with_weight_128_decay

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128_decay

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128_decay

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128_decay

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128_decay

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128_decay

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J_m23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J_m23

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23

/--
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25_m23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25_m23

end Cryptix.CertiWHIR.P3.WhirExt5Sound
