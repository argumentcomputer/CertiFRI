import Cryptix.CertiAkita.V7Budget
import Cryptix.CertiAkita.V7DegreeCore
import Cryptix.CertiAkita.V7Schedule

/-!
# A fixed-key batch policy for the v7 inner relation

The key and bounds are specified before seeing the body. The public
degree limit depends only on the key's decoded FRI parameters. Check
the actual header and lookup counts before assigning the round bound.
The typed verifier consumes all the supplied claims in their original
order as well as their digest. Key authentication and byte decoding
are the responsibility of the calling Ix verifier.
-/

namespace Cryptix.CertiAkita.V7.Profile

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop3Air Cryptix.Merkle.Blake2b8Way

abbrev Key := System Goldilocks Digest64
abbrev Body := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  v7InputMmcs.MultiProof v7FriMmcs.MultiProof

variable (sys : Key) (bounds : BatchBounds)

def schedule := Schedule.select sys.fri

def capped := V7Degree.reduce sys (schedule sys).maximum

def prepared :=
  meetsCdhz25FloorHop3 0 sys.fri && decide ((schedule sys).maximum ≤ sys.maxLogDegree) &&
    Budget.check (capped sys) bounds

def covered (pb : Body) :=
  Admissible.batchCoveredOk bounds pb.batch &&
  Admissible.rowBudgetOk (capped sys) bounds pb.batch.preamble

def within (pb : Body) :=
  prepared sys bounds && covered sys bounds pb &&
  decide (V7Degree.effective sys pb ≤ (schedule sys).maximum)

def verify (vk : Digest64) (claims : Array (Array Goldilocks)) (pb : Body) :=
  prepared sys bounds && (pb.batch.preamble.headers.size == 1) &&
  covered sys bounds pb && decide (v7BatchClaims pb = claims) &&
  verifyBatchV7Core (capped sys) vk (v7ClaimDigest64 claims) pb

attribute [local irreducible] Budget.check V7Degree.effective verifyBatchV7Core v7BatchClaims

theorem prepared_iff :
    prepared sys bounds = true ↔ (schedule sys).Admits sys.fri ∧
      (schedule sys).maximum ≤ sys.maxLogDegree ∧ Budget.check (capped sys) bounds = true := by
  rw [prepared,Bool.and_eq_true,Bool.and_eq_true,Schedule.admits_iff,decide_eq_true_eq,and_assoc]
  rfl

theorem covered_iff (pb : Body) :
    covered sys bounds pb = true ↔ Admissible.batchCoveredOk bounds pb.batch = true ∧
      Admissible.rowBudgetOk (capped sys) bounds pb.batch.preamble = true := by
  rw [covered,Bool.and_eq_true]

theorem verify_iff (vk : Digest64) (claims : Array (Array Goldilocks)) (pb : Body) :
    verify sys bounds vk claims pb = true ↔
      within sys bounds pb = true ∧ pb.batch.preamble.headers.size = 1 ∧
      v7BatchClaims pb = claims ∧ verifyBatchV7Core sys vk (v7ClaimDigest64 claims) pb = true := by
  simp only [verify,within,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨pre,count⟩,fit⟩,eq⟩,yes⟩
    have hd := ((prepared_iff ..).mp pre).2.1
    obtain ⟨raw,degree⟩ := (V7Degree.core_iff sys vk _ pb _ hd).mp yes
    exact ⟨⟨⟨pre,fit⟩,degree⟩,count,eq,raw⟩
  · rintro ⟨⟨⟨pre,fit⟩,degree⟩,count,eq,yes⟩
    have hd := ((prepared_iff ..).mp pre).2.1
    exact ⟨⟨⟨⟨pre,count⟩,fit⟩,eq⟩,(V7Degree.core_iff sys vk _ pb _ hd).mpr ⟨yes,degree⟩⟩

end Cryptix.CertiAkita.V7.Profile
