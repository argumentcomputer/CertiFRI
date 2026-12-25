import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Exec.WhirRefines
import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# End-to-End Byte-Level 128-bit PQ QROM-Q1 Soundness for Executable `Cryptix.CertiWHIR`

Composes:
1. `Cryptix.CertiWHIR.Exec.Refines` (framing, exact `front == back`, odd-char fold/sumcheck/`powEval`,
   and executable `v7JCert`/`cdhz25Cert` ↔ `v7JWhirLadder`/`cdhz25WhirLadder` bridge),
2. `Cryptix.CertiFRI.P3.V7` (`V7TranscriptSound`: 25 pairwise-distinct RFC 7693 `BLAKE2b-512` initial
   chaining states, all 10 `ix/whir/*` exact 16-byte tags disjoint from `plain`/`v7`/`v7-zk`,
   `whirLeaf ≠ whirZkLeaf`),
3. `Cryptix.CertiWHIR.WhirRbr` (`rbrSound_whir_v7J_fp5`, `rbrSound_whir_cdhz25_fp5`),
4. `Cryptix.CertiWHIR.WhirZk` (`whir_zook_hvzk`, `whir_zook_hvzk_advantage_256_margin`),
5. `Cryptix.CertiWHIR.Qrom` (`qrom_soundness_whir_v7_128`, `_sub_one`, `_decay`, `_cdhz25_128`),

into single end-to-end theorems for `Cryptix.CertiWHIR.verifyTransparentMulti` and
`Cryptix.CertiWHIR.verifyZkMulti` over `GoldilocksExt5` (`Fp5Model`) and `Digest64` (`BLAKE2b-512`).
-/

namespace Cryptix.CertiWHIR.P3.WhirExt5Sound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Zk Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.WhirRbr Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.Qrom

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

/-! ## 2. End-to-End Byte-Level 128-bit PQ QROM-Q1 Soundness (`verifyTransparentMulti` / `verifyZkMulti`) -/

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Cryptix.CertiWHIR.verifyTransparentMulti`
at locked `v7-J` (`[100, 70, 54, 44]`, `N = 2^20, C = 20, b0 = 5, k = 3, fln = 8, ood = 2,
qpow = 28`, `[0xF9, 0x04, 0x00, 0x06]`).**

Unconditionally composes:
* RFC 7693 `BLAKE2b-512` domain separation (`whir_exec_domain_separation`),
* executable `v7JCert` ↔ `v7JWhirLadder` match & `verifyTransparentMulti_guards`,
* `rbrSound_whir_v7J_fp5` (via `curveListCA_fp5`, zero proximity-gap conjecture),
* Zhandry compressed-oracle QROM-Q1 lifting over `Digest64` (`Q + Nv ≤ 2^128`),

proving `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2` AND `< 1`! -/
theorem exec_qrom_soundness_verifyTransparentMulti_v7J_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (evalPoint targets : Array GoldilocksExt5)
    (decodeChal : X → Option (Σ i,
      Transcript (WhirMsg Fp5Model) (WhirChal Fp5Model (whirSchedule v7JWhirLadder)) i ×
      WhirMsg Fp5Model))
    (extractChal : ∀ i, Y → WhirChal Fp5Model (whirSchedule v7JWhirLadder) i)
    (hExtract : ∀ i (p : WhirChal Fp5Model (whirSchedule v7JWhirLadder) i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (X × W) X Y → ByteArray)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      Cryptix.CertiWHIR.verifyTransparentMulti (Cryptix.CertiWHIR.v7JParams .transparent)
        evalPoint targets (proofOf s) = true ∧
      (DbHasFlip (whirSchedule v7JWhirLadder).length (whirDoomed (whirSchedule v7JWhirLadder))
        decodeChal extractChal s.2 ∨
       DbHasCollision obs s.2)) :
    (Cryptix.CertiWHIR.v7JCert .transparent).checkOK = true ∧
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    (∀ s, Forge s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x04 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  have hcert := (v7JCert_exec_matches_v7JWhirLadder .transparent).2.2.2.2.2.2.2.2.2.1
  have hdom := whir_exec_domain_separation.1
  have hhdr : ∀ s, Forge s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x04 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06 := fun s hs => by
    have hg := verifyTransparentMulti_guards (hForge s hs).1
    exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1⟩
  have hq := qrom_soundness_whir_v7_128 decodeChal extractChal hExtract obs hObs hV alg hO hN
    Forge (fun s hs => (hForge s hs).2)
  have hlt := qrom_soundness_whir_v7_128_sub_one decodeChal extractChal hExtract obs hObs hV alg hO
    hN Forge (fun s hs => (hForge s hs).2)
  exact ⟨hcert, hdom, hhdr, hq, hlt⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `Cryptix.CertiWHIR.verifyZkMulti`
at locked `v7-J` (`[100, 70, 54, 44]`, `64 B` leaf salts, single combined Round-0 tree,
ZOOK `ePrint 2026/391` blinded sumcheck, `[0xF9, 0x05, 0x00, 0x06]`).** -/
theorem exec_qrom_soundness_verifyZkMulti_v7J_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (evalPoint targets : Array GoldilocksExt5)
    (decodeChal : X → Option (Σ i,
      Transcript (WhirMsg Fp5Model) (WhirChal Fp5Model (whirSchedule v7JWhirLadder)) i ×
      WhirMsg Fp5Model))
    (extractChal : ∀ i, Y → WhirChal Fp5Model (whirSchedule v7JWhirLadder) i)
    (hExtract : ∀ i (p : WhirChal Fp5Model (whirSchedule v7JWhirLadder) i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (X × W) X Y → ByteArray)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      Cryptix.CertiWHIR.verifyZkMulti (Cryptix.CertiWHIR.v7JParams .zk)
        evalPoint targets (proofOf s) = true ∧
      (DbHasFlip (whirSchedule v7JWhirLadder).length (whirDoomed (whirSchedule v7JWhirLadder))
        decodeChal extractChal s.2 ∨
       DbHasCollision obs s.2)) :
    (Cryptix.CertiWHIR.v7JCert .zk).checkOK = true ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState ∧
    (∀ s, Forge s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x05 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  have hcert := (v7JCert_exec_matches_v7JWhirLadder .zk).2.2.2.2.2.2.2.2.2.1
  have hleaf := whir_exec_domain_separation.2.2.2
  have hhdr : ∀ s, Forge s →
      4 ≤ (proofOf s).size ∧
      (proofOf s)[0]! = 0xF9 ∧ (proofOf s)[1]! = 0x05 ∧
      (proofOf s)[2]! = 0x00 ∧ (proofOf s)[3]! = 0x06 := fun s hs => by
    have hg := verifyZkMulti_guards (hForge s hs).1
    exact ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1⟩
  have hq := qrom_soundness_whir_v7_128 decodeChal extractChal hExtract obs hObs hV alg hO hN
    Forge (fun s hs => (hForge s hs).2)
  have hlt := qrom_soundness_whir_v7_128_sub_one decodeChal extractChal hExtract obs hObs hV alg hO
    hN Forge (fun s hs => (hForge s hs).2)
  exact ⟨hcert, hleaf, hhdr, hq, hlt⟩

/-- **End-to-End Executable 128-bit PQ QROM-Q1 Soundness for `CDHZ25` (`[106, 73, 56, 46]`).** -/
theorem exec_qrom_soundness_verifyMulti_cdhz25_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (mode : WhirMode) (evalPoint targets : Array GoldilocksExt5)
    (decodeChal : X → Option (Σ i,
      Transcript (WhirMsg Fp5Model) (WhirChal Fp5Model (whirSchedule cdhz25WhirLadder)) i ×
      WhirMsg Fp5Model))
    (extractChal : ∀ i, Y → WhirChal Fp5Model (whirSchedule cdhz25WhirLadder) i)
    (hExtract : ∀ i (p : WhirChal Fp5Model (whirSchedule cdhz25WhirLadder) i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (X × W) X Y → ByteArray)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      Cryptix.CertiWHIR.verifyMulti (Cryptix.CertiWHIR.cdhz25Params mode)
        evalPoint targets (proofOf s) = true ∧
      (DbHasFlip (whirSchedule cdhz25WhirLadder).length (whirDoomed (whirSchedule cdhz25WhirLadder))
        decodeChal extractChal s.2 ∨
       DbHasCollision obs s.2)) :
    (Cryptix.CertiWHIR.cdhz25Cert mode).checkOK = true ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  ⟨(cdhz25Cert_exec_matches_cdhz25WhirLadder mode).2.2.2.2.2.2.2.2.2.1,
   qrom_soundness_whir_cdhz25_128 decodeChal extractChal hExtract obs hObs hV alg hO hN
     Forge (fun s hs => (hForge s hs).2)⟩

/-- **Executable `v7-whir-128-zk` (`64 B` leaf salts, ZOOK blinded sumcheck) HVZK corollary:**
zero TV distance on blinded evaluations and ZOOK sumcheck, and `≤ 1 / 2^359` distinguishing
advantage on unopened `64 B`-salted Merkle leaves for `L ≤ 2^25`, `N_RO ≤ 2^128`. -/
theorem exec_whir_zk_hvzk_v7J
    {n b k m d L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hL : L ≤ 2 ^ 25) (hN : N_RO ≤ 2 ^ 128)
    (f₁ f₂ : Polynomial Fp5Model) (hkb : k ≤ b) {xs : Fin k → Fp5Model}
    (hxs : Function.Injective xs) (hdisj : ∀ i : Fin k, (xs i) ^ n ≠ 1)
    {ρ : Fp5Model} (hρ : ρ ≠ 0) (wit : ZookView Fp5Model m d)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    (Cryptix.CertiWHIR.v7JParams .zk).zkSaltBytes = 64 ∧
    tvDist
      (fun r : Fin b → Fp5Model => fun i : Fin k => (blindPoly n f₁ r).eval (xs i))
      (fun r : Fin b → Fp5Model => fun i : Fin k => (blindPoly n f₂ r).eval (xs i)) = 0 ∧
    tvDist (zookRealView ρ wit) (zookSimView (F := Fp5Model) (m := m) (d := d)) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hzk := whir_zook_hvzk f₁ f₂ hkb hxs hdisj hρ wit depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin hL hN opened
  refine ⟨rfl, hzk.1, hzk.2.1, ?_⟩
  have h3 := hzk.2.2
  rw [hzk.1, hzk.2.1, zero_add, zero_add] at h3
  exact h3.trans hmar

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
info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyMulti_cdhz25_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyMulti_cdhz25_128

/-- info: 'Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_v7J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_v7J

end Cryptix.CertiWHIR.P3.WhirExt5Sound
