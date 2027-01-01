import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiWHIR.Exec.Hop3AirSound

/-!
# Soundness Proofs for Pinned `Hop 3` Verifying Keys (`Cryptix.CertiWHIR.Hop3Pins`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 soundness proofs for the
frozen Option 1A (`DOM_V7_VK_AUTH`) verifying-key pins and pinned-VK `Hop 3` wrappers,
split out of `CryptixProofs.CertiWHIR.Exec.Hop3AirSound` into the exact same
`Cryptix.CertiWHIR.Exec.Hop3AirSound` namespace so key rotations do not invalidate
pin-free AIR or ROM proofs:

1. `pinnedAggregationV7_pairwise_distinct`, `isPinnedAggregationVk_iff`
2. `verifyBoundHop3PinnedWith_binds_pinned_vk`
3. `hop3_air_implies_batch_v7_accept`
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3AirSound

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
  Cryptix.Merkle.Blake2b8Way Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Pinned Verifying-Key Distinctness & Characterization -/

set_option maxRecDepth 4096 in
/-- All 5 active Option 1A (`DOM_V7_VK_AUTH`) pinned verifying-key digests (`aggregation-v7`,
`aggregation-v7-a`, `hop25-tiling2-v7-a`, `aggregation-v7-c`, `hop25-tiling2-v7-c`
from `ix-0.6/tools/formal-aiur.keys`) are pairwise distinct. -/
theorem pinnedAggregationV7_pairwise_distinct :
    pinnedAggregationV7Vk64 ≠ pinnedAggregationV7AVk64 ∧
    pinnedAggregationV7Vk64 ≠ pinnedHop25Tiling2V7AVk64 ∧
    pinnedAggregationV7Vk64 ≠ pinnedAggregationV7CVk64 ∧
    pinnedAggregationV7Vk64 ≠ pinnedHop25Tiling2V7CVk64 ∧
    pinnedAggregationV7AVk64 ≠ pinnedHop25Tiling2V7AVk64 ∧
    pinnedAggregationV7AVk64 ≠ pinnedAggregationV7CVk64 ∧
    pinnedAggregationV7AVk64 ≠ pinnedHop25Tiling2V7CVk64 ∧
    pinnedHop25Tiling2V7AVk64 ≠ pinnedAggregationV7CVk64 ∧
    pinnedHop25Tiling2V7AVk64 ≠ pinnedHop25Tiling2V7CVk64 ∧
    pinnedAggregationV7CVk64 ≠ pinnedHop25Tiling2V7CVk64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; exact absurd (congrArg Digest64.w0 h) (by decide))

/-- Exact characterization of `isPinnedAggregationVk`. -/
theorem isPinnedAggregationVk_iff (d : Digest64) :
    isPinnedAggregationVk d = true ↔
      d = pinnedAggregationV7Vk64 ∨
      d = pinnedAggregationV7AVk64 ∨
      d = pinnedHop25Tiling2V7AVk64 ∨
      d = pinnedAggregationV7CVk64 ∨
      d = pinnedHop25Tiling2V7CVk64 := by
  unfold isPinnedAggregationVk pinnedAggregationV7CVk64? pinnedHop25Tiling2V7CVk64?
  simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-! ## 2. Pinned-VK `Hop 3` Verifier Binding -/

/-- Exact pinned-VK binding theorem for `verifyBoundHop3PinnedWith`: acceptance guarantees
`innerVk` is one of the 5 frozen Option 1A (`DOM_V7_VK_AUTH`) pinned VKs and passes
`verifyBoundHop3TransparentWith` against §8.7 `hop3Cdhz25ProdConfig` on `hop3TierParams tier`. -/
theorem verifyBoundHop3PinnedWith_binds_pinned_vk (H : WhirHashOracle) (tier : Hop3Tier)
    (innerVk claim : Digest64) (env : ByteArray)
    (h : verifyBoundHop3PinnedWith H tier innerVk claim env = true) :
    (innerVk = pinnedAggregationV7Vk64 ∨
     innerVk = pinnedAggregationV7AVk64 ∨
     innerVk = pinnedHop25Tiling2V7AVk64 ∨
     innerVk = pinnedAggregationV7CVk64 ∨
     innerVk = pinnedHop25Tiling2V7CVk64) ∧
    verifyBoundHop3TransparentWith H (hop3TierParams tier) innerVk claim env = true := by
  unfold verifyBoundHop3PinnedWith verifyBoundHop3PinnedForProgWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(isPinnedAggregationVk_iff innerVk).mp h.1, h.2⟩

/-! ## 3. Compositional `Hop 3` → `BatchVerifierV7` Soundness (Explicit Program-Refinement Boundary) -/

/-- **Compositional `Hop 3` → `BatchVerifierV7` / `PureVerifierV7` Soundness (`hop3_air_implies_batch_v7_accept`):**
Composes unconditional `CoreChipAir` v2 DAG-flow → Micro-VM simulation (`microVm_air_sound`)
with an explicit guest-program soundness assumption `hProgSound` (for a concrete `Hop 3` ROM
such as Rust `PROG_VERIFY_BATCH_V7`, `hop3Cdhz25ProdConfig`).

**Scope / Honesty Note (Helium QC P1-1):**
- Unconditionally proved in Lean: `T : CoreChipAirV2Trace` → accepting Micro-VM execution
  (`microVm_air_sound`), plus unpacking `verifyBatchV7Core` into `meetsCdhz25FloorHop3`,
  `1 ≤ S ≤ 8`, `v7ClaimDigest64`, `v7PowWitnessesCanonical`, and unmodified
  `Cryptix.CertiFRI.Stark.verifyBatchPinned`.
- Explicitly assumed (composition boundaries): verifier-accept → `CoreChipAirV2Trace` extraction
  (via interactive sumcheck/GKR/LogUp soundness) and `hProgSound` (refinement of the concrete
  24,872-instruction `PROG_VERIFY_BATCH_V7` bytecode to `verifyBatchV7Core`). -/
theorem hop3_air_implies_batch_v7_accept
    {prog : Array VmInstr} {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (T : CoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg)
    (hProgSound : ∀ tape maxSteps,
      runMicroVm prog (hop3PubIoMap innerVk claim) cfg.memSize maxSteps tape = some true →
      isPinnedAggregationVk innerVk = true ∧
      ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
        (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
          v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
        v7VkAuthDigest64 sys vkMeta = innerVk ∧
        verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true) :
    isPinnedAggregationVk innerVk = true ∧
    ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
      v7VkAuthDigest64 sys vkMeta = innerVk ∧
      meetsCdhz25FloorHop3 0 sys.fri = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ hop3MaxShards ∧
      Admissible.fixedActiveOk sys pb.batch.preamble = true ∧
      v7ClaimDigest64 (v7BatchClaims pb) = claim ∧
      v7PowWitnessesCanonical sys.fri pb = true ∧
      verifyBatchPinned (decide (1 < sys.fri.maxLogArity))
        v7InputMmcs v7FriMmcs v7BatchChallenger
        (v7BatchInit (v7BatchSeedBytes 0 sys.fri) (v7VkDigest64 sys vkMeta)) sys pb = true ∧
      verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true := by
  obtain ⟨tape, steps, hrun⟩ := microVm_air_sound T
  obtain ⟨hPin, sys, vkMeta, pb, hVk, hCore⟩ := hProgSound tape (steps + 1) hrun
  have hUnp := hCore
  unfold verifyBatchV7Core at hUnp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hUnp
  obtain ⟨⟨⟨⟨⟨hFri, hSh0, hSh8⟩, hFixed⟩, hClm⟩, hPow⟩, hPinned⟩ := hUnp
  exact ⟨hPin, sys, vkMeta, pb, hVk, hFri, hSh0, hSh8, hFixed, hClm, hPow, hPinned, hCore⟩

/-! ## 4. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.Hop3AirSound.hop3_air_implies_batch_v7_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop3_air_implies_batch_v7_accept

end Cryptix.CertiWHIR.Exec.Hop3AirSound
