import Cryptix.CertiAkita.V7DegreeHeader
import Cryptix.CertiAkita.V7DegreeTranscript
import Cryptix.CertiWHIR.Hop3Air

/-!
# Restriction of the concrete v7 batch core

The raw proof, key digest, claim digest, FRI configuration and
fixed-activity check are unchanged. Only the two active degree
comparisons in each shard can distinguish the two executions.
-/

namespace Cryptix.CertiAkita.V7Degree

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop3Air Cryptix.Merkle.Blake2b8Way

variable (sys : System Goldilocks Digest64) (vk claim : Digest64)
  (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
    v7InputMmcs.MultiProof v7FriMmcs.MultiProof)

attribute [local irreducible] verifyBatchPinned Admissible.fixedActiveOk

theorem core_iff (d : Nat) (hd : d ≤ sys.maxLogDegree) :
    verifyBatchV7Core (reduce sys d) vk claim pb = true ↔
      verifyBatchV7Core sys vk claim pb = true ∧ effective sys pb ≤ d := by
  have eq := verify_iff (decide (1 < sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
    v7BatchChallenger (v7BatchInit (v7BatchSeedBytes 0 sys.fri) vk) sys pb d hd
  simp only [verifyBatchV7Core,Bool.and_eq_true,fixed_activity]
  constructor
  · rintro ⟨guards,inner⟩
    obtain ⟨yes,within⟩ := eq.mp inner
    exact ⟨⟨guards,yes⟩,within⟩
  · rintro ⟨⟨guards,yes⟩,within⟩
    exact ⟨guards,eq.mpr ⟨yes,within⟩⟩

theorem core_bound (yes : verifyBatchV7Core sys vk claim pb = true) :
    effective sys pb ≤ sys.maxLogDegree :=
  ((core_iff sys vk claim pb _ (Nat.le_refl _)).mp yes).2

theorem core_effective (yes : verifyBatchV7Core sys vk claim pb = true) :
    verifyBatchV7Core (reduce sys (effective sys pb)) vk claim pb = true :=
  (core_iff sys vk claim pb _ (core_bound sys vk claim pb yes)).mpr ⟨yes,Nat.le_refl _⟩

theorem core_height (yes : verifyBatchV7Core sys vk claim pb = true) :
    Admissible.heightOk (reduce sys (effective sys pb)) = true := by
  simp only [verifyBatchV7Core,Bool.and_eq_true] at yes
  exact fixed_height yes.2 yes.1.1.1.2 (Nat.le_refl _)

theorem core_singleton {hdr : ShardHeader Goldilocks Digest64}
    (one : pb.batch.preamble.headers = #[hdr]) (d : Nat) (hd : d ≤ sys.maxLogDegree) :
    verifyBatchV7Core (reduce sys d) vk claim pb = true ↔
      verifyBatchV7Core sys vk claim pb = true ∧ headerDegree sys hdr ≤ d := by
  rw [core_iff sys vk claim pb d hd]
  apply and_congr_right
  intro yes
  simp only [verifyBatchV7Core,Bool.and_eq_true] at yes
  rw [header_effective yes.2 one]

end Cryptix.CertiAkita.V7Degree
