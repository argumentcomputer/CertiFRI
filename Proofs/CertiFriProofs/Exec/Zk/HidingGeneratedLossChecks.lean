import CertiFriProofs.Exec.Zk.HidingGeneratedPrivacy
import CertiFriProofs.Exec.Zk.WholeProofZkLossBound
import CertiFriP3.ZkLossChecks

namespace CertiFri.Zk.WholeProofPer.Generated

open CertiFri CertiFri.P3 CertiFri.P3.ZkSizeChecks CertiFri.P3.ByteZk
open CertiFri.Zk.RootSetup CertiFri.Zk.WholeProof CertiFri.Zk.HidingProver

/-- Bounds the exact loss of the generated-key theorem using a single executable
dimension check and the honest prover's chosen grinding budget. -/
theorem loss_le_of_compactLossShapeB (pub : SinglePublic) (T : FixedKeygen.FixedTrace Goldilocks)
    (Sn : Nat → Nat) (fuel nF hfix Q1 Q2 : Nat) (d : Digest)
    (hf : fuel ≤ 2 ^ 64)
    (bounded : let pk := generatedKey pub T d
      compactLossShapeB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) nF hfix = true) :
    loss pub T Sn fuel nF hfix Q1 Q2 d ≤
      (1 : ℝ) / 2 ^ (if fuel ≤ 2 ^ 37 then 126 else 109) +
        lookupLoss (keyDataPer (generatedKey pub T d) (fvT (generatedKey pub T d) T)) +
        ((Q1 : ℝ) + Q2) / 2 ^ 185 := by
  let pk := generatedKey pub T d
  change compactLossShapeB pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (wrK pk) nF hfix = true at bounded
  obtain ⟨cb, lg, q, rounds, ts, c1, op, nf, height⟩ := of_decide_eq_true bounded
  unfold loss hidingStreamBudget
  change pk.pub.sys.fri.commitPowBits = 0 at cb
  change zkLossD _ _ _ _ _ _ _ pk.pub.sys.fri.commitPowBits _ (max (memoQD _ _ pk.pub.sys.fri.commitPowBits _ _ _)
    (proverQD _ _ pk.pub.sys.fri.commitPowBits _ _ _)) _ _ _ _ ≤ _
  rw [cb]
  split
  · exact zkLossD_compact_total_short_fuel lg q rounds ts c1 op (by assumption) nf height Q1 Q2 _
  · exact zkLossD_compact_total lg q rounds ts c1 op hf nf height Q1 Q2 _

end CertiFri.Zk.WholeProofPer.Generated
