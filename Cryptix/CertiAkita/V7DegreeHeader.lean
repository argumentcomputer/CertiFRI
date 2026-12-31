import Cryptix.CertiAkita.V7DegreeBounds

/-!
# Reading the maximum degree from an accepted singleton header

The header commits to the active bitmap and ordered trace heights.
After verification these fields agree with the unique proof. At that
point the quotient degrees in the original key suffice to compute the
active maximum directly from the header.
-/

namespace Cryptix.CertiAkita.V7Degree

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {σ F E D : Type}

def headerDegree (sys : System F D) (hdr : ShardHeader F D) :=
  ((activeIndices hdr.active).zipIdx.map fun (ci,pos) =>
    hdr.logDegrees.getD pos 0 + Nat.log2 (sys.circuits.getD ci default).quotientDegree).foldr max 0

theorem header_le (sys : System F D) (hdr : ShardHeader F D) (d : Nat) :
    headerDegree sys hdr ≤ d ↔
      ∀ ci pos, (ci,pos) ∈ (activeIndices hdr.active).zipIdx →
        let k := hdr.logDegrees.getD pos 0
        k ≤ d ∧ k + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤ d := by
  simp only [headerDegree,maximum_le,Prod.forall]
  constructor
  · intro bound ci pos mem
    have le := bound ci pos mem
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) le,le⟩
  · exact fun bound ci pos mem => (bound ci pos mem).2

variable [FieldOps F] [FieldOps E] [TwoAdicOps F] [ExtensionOps F E] [Inhabited D] [BEq D]
  {multi : Bool} {iM : Mmcs F D} {fM : Mmcs E D} {chal : Challenger σ F E D}
  {init : σ} {sys : System F D} {pb : PinnedBatchProof F E D iM.MultiProof fM.MultiProof}
  {hdr : ShardHeader F D}

theorem header_effective (yes : verifyBatchPinned multi iM fM chal init sys pb = true)
    (one : pb.batch.preamble.headers = #[hdr]) : effective sys pb = headerDegree sys hdr := by
  obtain ⟨hh,len⟩ := lengths yes
  have hp : 0 < pb.batch.proofs.size := by rwa [← len]
  obtain ⟨proof,single⟩ := Array.size_eq_one_iff.mp (len.symm.trans (by rw [one];rfl))
  obtain ⟨_,active,logs⟩ := matched yes hh hp
  simp only [one,single] at active logs
  have same : ∀ d, effective sys pb ≤ d ↔ headerDegree sys hdr ≤ d := by
    intro d
    rw [active_limits yes,header_le,single]
    simp only [Array.mem_singleton,forall_eq]
    change hdr.active = proof.active at active
    change hdr.logDegrees = proof.logDegrees at logs
    rw [active,logs]
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

theorem singleton_iff (one : pb.batch.preamble.headers = #[hdr])
    {d : Nat} (hd : d ≤ sys.maxLogDegree) :
    verifyBatchPinned multi iM fM chal init (reduce sys d) pb = true ↔
      verifyBatchPinned multi iM fM chal init sys pb = true ∧ headerDegree sys hdr ≤ d := by
  rw [verify_iff multi iM fM chal init sys pb d hd]
  apply and_congr_right
  intro yes
  rw [header_effective yes one]

end Cryptix.CertiAkita.V7Degree
