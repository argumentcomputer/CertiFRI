import Cryptix.CertiAkita.V7Degree

/-!
# Accepted batch degrees and fixed-trace coverage

The complete header and proof lists are paired by the verified zip.
For accepted shards any nonzero active fixed height equals the trace
height. The application must impose fixed activity to extend this to
all fixed traces, including ones that might otherwise be inactive.
-/

namespace Cryptix.CertiAkita.V7Degree

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {σ F E D P R : Type}

private theorem indexed {α β : Type} {xs : Array α} {ys : Array β} {i : Nat}
    (hx : i < xs.size) (hy : i < ys.size) :
    ((xs[i],ys[i]),i) ∈ (xs.toList.zip ys.toList).zipIdx := by
  have lt : i < (xs.toList.zip ys.toList).length := by
    rw [List.length_zip,Array.length_toList,Array.length_toList]
    omega
  apply List.mem_zipIdx_iff_getElem?.mpr
  exact List.getElem?_eq_some_iff.mpr
    ⟨lt,by rw [List.getElem_zip,Array.getElem_toList,Array.getElem_toList]⟩

variable [FieldOps F] [FieldOps E] [ExtensionOps F E]

private theorem row_of_shape (sys : System F D) (proof : Stark.Proof F E D P R)
    (shape : Stark.shapeOk sys proof = true) {ci pos : Nat}
    (mem : (ci,pos) ∈ (activeIndices proof.active).zipIdx) :
    Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ proof.logDegrees.getD pos 0 := by
  have rows := (Bool.and_eq_true_iff.mp shape).2
  have check := List.all_eq_true.mp rows (ci,pos) mem
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at check
  rcases check.1.1.1.1.2 with none | eq
  · rw [none,Nat.log2_zero];exact Nat.zero_le _
  · rw [← eq,Nat.log2_two_pow]; exact Nat.le_refl _

variable [TwoAdicOps F] [Inhabited D] [BEq D]
  {multi : Bool} {iM : Mmcs F D} {fM : Mmcs E D} {chal : Challenger σ F E D}
  {init : σ} {sys : System F D} {pb : PinnedBatchProof F E D iM.MultiProof fM.MultiProof}
  (yes : verifyBatchPinned multi iM fM chal init sys pb = true)
include yes

theorem lengths :
    0 < pb.batch.preamble.headers.size ∧ pb.batch.preamble.headers.size = pb.batch.proofs.size := by
  simp only [verifyBatchPinned,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at yes
  exact ⟨Nat.pos_of_ne_zero yes.1.1.1,yes.1.1.2⟩

theorem matched {i : Nat} (hh : i < pb.batch.preamble.headers.size)
    (hp : i < pb.batch.proofs.size) :
    let hdr := pb.batch.preamble.headers[i]
    let proof := pb.batch.proofs[i]
    Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees := by
  simp only [verifyBatchPinned,Bool.and_eq_true] at yes
  have checked := List.all_eq_true.mp yes.2.1.2 _ (indexed hh hp)
  simp only [shardOkPinned,Bool.and_eq_true,beq_iff_eq] at checked
  exact ⟨checked.1.1.1.1,checked.1.1.1.2,checked.1.2⟩

/-- Once the ordinary verifier accepts, the two active-domain bounds
alone are equivalent to the full maximum including fixed heights. -/
theorem active_limits (d : Nat) :
    effective sys pb ≤ d ↔
      ∀ proof ∈ pb.batch.proofs,
      ∀ ci pos, (ci,pos) ∈ (activeIndices proof.active).zipIdx →
        let k := proof.logDegrees.getD pos 0
        k ≤ d ∧ k + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤ d := by
  rw [effective_le]
  constructor
  · intro bound proof mem ci pos active
    obtain ⟨trace,quotient,_⟩ := bound proof mem ci pos active
    exact ⟨trace,quotient⟩
  · intro bound proof mem ci pos active
    obtain ⟨trace,quotient⟩ := bound proof mem ci pos active
    obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem mem
    have shape := (matched yes (by rwa [(lengths yes).2]) hi).1
    exact ⟨trace,quotient,Nat.le_trans (row_of_shape sys _ shape active) trace⟩

theorem active_verify_iff (d : Nat) (hd : d ≤ sys.maxLogDegree) :
    verifyBatchPinned multi iM fM chal init (reduce sys d) pb = true ↔
      ∀ proof ∈ pb.batch.proofs,
      ∀ ci pos, (ci,pos) ∈ (activeIndices proof.active).zipIdx →
        let k := proof.logDegrees.getD pos 0
        k ≤ d ∧ k + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤ d := by
  rw [verify_iff multi iM fM chal init sys pb d hd,and_iff_right yes,active_limits yes]

theorem fixed_height (fixed : Admissible.fixedActiveOk sys pb.batch.preamble = true)
    {d : Nat} (bound : effective sys pb ≤ d) :
    Admissible.heightOk (reduce sys d) = true := by
  have hh := (lengths yes).1
  have hp : 0 < pb.batch.proofs.size := by rwa [← (lengths yes).2]
  obtain ⟨good,same,_⟩ := matched yes hh hp
  have active := Admissible.fixedActiveOk_spec fixed _ (Array.getElem_mem hh)
  rw [same] at active
  have width : pb.batch.proofs[0].active.size = sys.circuits.size := by
    simp only [Stark.shapeOk,Bool.and_eq_true,beq_iff_eq] at good
    exact good.1.1.1.1.1.1.1.1.1.1.2
  rw [Admissible.heightOk,List.all_eq_true]
  intro ci mem
  apply decide_eq_true
  change Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ d
  by_cases zero : (sys.circuits.getD ci default).preprocessedHeight = 0
  · rw [zero,Nat.log2_zero]; exact Nat.zero_le _
  have inRange : ci < sys.circuits.size := List.mem_range.mp mem
  have live : ci ∈ activeIndices pb.batch.proofs[0].active :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by rwa [width]),active ci inRange (.inr zero)⟩
  obtain ⟨pos,lt,eq⟩ := List.getElem_of_mem live
  have atPos : (ci,pos) ∈ (activeIndices pb.batch.proofs[0].active).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩)
  exact ((effective_le ..).mp bound _ (Array.getElem_mem hp) ci pos atPos).2.2

theorem log_degrees {d : Nat} (bound : effective sys pb ≤ d) :
    Admissible.logDegreesOk (reduce sys d) pb.batch.preamble = true := by
  rw [Admissible.logDegreesOk,Array.all_eq_true]
  intro i hh
  have hp : i < pb.batch.proofs.size := by rwa [← (lengths yes).2]
  obtain ⟨good,_,same⟩ := matched yes hh hp
  rw [same,Array.all_eq_true]
  intro pos lt
  have size : (pb.batch.proofs[i]).logDegrees.size =
      (activeIndices pb.batch.proofs[i].active).length := by
    simp only [Stark.shapeOk,Bool.and_eq_true,beq_iff_eq] at good
    exact good.1.1.1.1.1.1.1.1.2
  have act : pos < (activeIndices pb.batch.proofs[i].active).length := by rwa [← size]
  have seen : ((activeIndices pb.batch.proofs[i].active)[pos],pos) ∈
      (activeIndices pb.batch.proofs[i].active).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem act)
  have cap := ((effective_le ..).mp bound _ (Array.getElem_mem hp) _ pos seen).1
  apply decide_eq_true
  simpa [Array.getD,lt,reduce] using cap

theorem row_budget (B : BatchBounds) {d : Nat} (bound : effective sys pb ≤ d) :
    Admissible.rowBudgetOk (reduce sys d) B pb.batch.preamble =
      Admissible.rowBudgetOk sys B pb.batch.preamble := by
  have old : Admissible.logDegreesOk sys pb.batch.preamble = true :=
    log_degrees yes (effective_bound multi iM fM chal init sys pb yes)
  rw [Admissible.rowBudgetOk,Admissible.rowBudgetOk,old,log_degrees yes bound]
  rfl

end Cryptix.CertiAkita.V7Degree
