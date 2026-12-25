import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiWHIR.P3.V7Lb2Johnson
import CryptixProofs.CertiWHIR.Theory.WhirRbr
import CryptixProofs.CertiWHIR.Theory.WhirZk

/-!
# Unconditional 128-bit Post-Quantum QROM-Q1 Soundness for WHIR over `Fp5Model` + `Digest64`

Instantiates `Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift` and
`Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq` directly for `Cryptix.CertiWHIR.WhirRbr.rbrSound_whir_johnson_fp5`
over `GoldilocksExt5` (`Fp5Model`, `|Fp5Model| = p ^ 5 ≈ 2 ^ 320`) and 64-byte `BLAKE2b-512`
`Digest64` (`Fintype.card Digest64 = 2 ^ 512`):

* `qrom_soundness_whir_v7_128`: `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2`
  for `v7JWhirLadder` (`[100, 70, 54, 44]`, `qpow = 28`, `ood = 2`, `fln = 8`, `k = 3`, `b0 = 5`).
* `qrom_soundness_whir_v7_128_sub_one`: strictly `< 1` at `Q + Nv ≤ 2 ^ 128`.
* `qrom_soundness_whir_v7_128_decay`: `≤ 1 / 2 ^ (2 * s)` for `s ≤ 128`, `Q + Nv ≤ 2 ^ (128 - s)`.
* `qrom_soundness_whir_cdhz25_128`: matching 128-bit PQ theorem for `cdhz25WhirLadder`
  (`[106, 73, 56, 46]`).
* `#guard_msgs` axiom fences asserting all headline theorems depend strictly on
  `[propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirRbr

/-- **Unconditional 128-bit Post-Quantum QROM-Q1 Soundness for WHIR over `Fp5Model` + `Digest64`**
(general theorem for any kernel-checked `WhirLadderCert`). -/
theorem qrom_soundness_whir_ladder_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (lad : WhirLadderCert) (hlad : lad.OK)
    (hinit : lad.initLogMsg ≤ 20) (hdeg : ∀ rc ∈ lad.rounds, rc.cert.d ≤ 2 ^ 20)
    (decodeChal : X → Option (Σ i,
      Transcript (WhirMsg Fp5Model) (WhirChal Fp5Model (whirSchedule lad)) i ×
      WhirMsg Fp5Model))
    (extractChal : ∀ i, Y → WhirChal Fp5Model (whirSchedule lad) i)
    (hExtract : ∀ i (p : WhirChal Fp5Model (whirSchedule lad) i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip (whirSchedule lad).length (whirDoomed (whirSchedule lad))
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    (rbrSound_whir_johnson_fp5 lad hlad hinit hdeg)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Unconditional 128-bit PQ QROM-Q1 Soundness for the locked `v7-J` `<500 KiB` WHIR ladder**
(`N = 2^20, C = 20, b0 = 5, k = 3, shrink = 1, fln = 8, ood = 2, qpow = 28`, `[100, 70, 54, 44]`). -/
theorem qrom_soundness_whir_v7_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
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
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip (whirSchedule v7JWhirLadder).length (whirDoomed (whirSchedule v7JWhirLadder))
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    rbrSound_whir_v7J_fp5
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Strict sub-unit corollary: `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_whir_v7_128_sub_one
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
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
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip (whirSchedule v7JWhirLadder).length (whirDoomed (whirSchedule v7JWhirLadder))
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 :=
  v7_compressed_oracle_128bit_pq_sub_one
    rbrSound_whir_v7J_fp5
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Quadratic advantage decay: `measProb Forge ≤ 1 / 2 ^ (2 * s)` for `s ≤ 128`,
`Q + Nv ≤ 2 ^ (128 - s)`. -/
theorem qrom_soundness_whir_v7_128_decay
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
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
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip (whirSchedule v7JWhirLadder).length (whirDoomed (whirSchedule v7JWhirLadder))
        decodeChal extractChal s'.2 ∨
      DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    rbrSound_whir_v7J_fp5
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-- **Unconditional 128-bit PQ QROM-Q1 Soundness for the locked `CDHZ25` WHIR ladder**
(`[106, 73, 56, 46]`, `qpow = 28`, `ood = 2`, `fln = 8`, `k = 3`, `b0 = 5`, `N = 2 ^ 20`). -/
theorem qrom_soundness_whir_cdhz25_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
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
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip (whirSchedule cdhz25WhirLadder).length (whirDoomed (whirSchedule cdhz25WhirLadder))
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    rbrSound_whir_cdhz25_fp5
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-! ## Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Cryptix.CertiWHIR.P3.V7Lb2.qrom_soundness_v7_inner_lb2_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.P3.V7Lb2.qrom_soundness_v7_inner_lb2_128

/-- info: 'Cryptix.CertiWHIR.WhirRbr.rbrSound_whir_johnson_fp5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirRbr.rbrSound_whir_johnson_fp5

/-- info: 'Cryptix.CertiWHIR.WhirZk.whir_zook_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZk.whir_zook_hvzk

/-- info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_128

end Cryptix.CertiWHIR.Qrom
