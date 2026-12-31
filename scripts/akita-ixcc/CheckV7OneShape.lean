import CheckV7One

/-!
# Single-shard layout and admissibility consequences

One shard can have several active circuits. Each circuit's proof rows
and pin row use its position among active circuits. The shape check
also admits inactive fixed traces with a single opened row. The
fixed-activity policy is automatic in the one-circuit special case.
-/

set_option autoImplicit false

namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiWHIR
open Ix.Cert.MultiStark.V7PureVerifier

structure Geometry (k : DecodedV7Key) (h : Header) (shard : Shard) (pins : PinRows) : Prop where
  circuits : k.sys.circuits.size ≠ 0
  bitmap : h.active.size = k.sys.circuits.size
  nonempty : activeIndices h.active ≠ []
  logs : h.logDegrees.size = (activeIndices h.active).length
  committed : k.sys.preprocessedCommit.isNone =
    ((k.sys.preprocessedIndices.toList.filter Option.isSome).length == 0)
  preprocessed : shard.preprocessedOpened.size =
    (k.sys.preprocessedIndices.toList.filter Option.isSome).length
  stage1 : shard.stage1Opened.size = (activeIndices h.active).length
  stage2 : shard.stage2Opened.size = (activeIndices h.active).length
  quotients : shard.quotientOpened.size = (activeIndices h.active).length
  accumulators : shard.intermediateAccumulators.size = (activeIndices h.active).length
  pinCount : pins.size = (activeIndices h.active).length
  inactive : ∀ ci < k.sys.circuits.size, h.active.getD ci false = false →
    (k.sys.preprocessedIndices.getD ci none).isSome →
    rowsOk (preprocessedRows k.sys shard ci) 1 (k.sys.circuits.getD ci default).preprocessedWidth =
      true
  row : ∀ ci pos, (ci,pos) ∈ (activeIndices h.active).zipIdx →
    let c := k.sys.circuits.getD ci default
    let degree := h.logDegrees.getD pos 0
    (pins.getD pos #[]).size = pinnedWidth k.sys ci ∧
    degree ≤ k.sys.maxLogDegree ∧
    degree + Nat.log2 c.quotientDegree ≤ k.sys.maxLogDegree ∧
    (c.preprocessedHeight = 0 ∨ 2 ^ degree = c.preprocessedHeight) ∧
    rowsOk (shard.stage1Opened.getD pos #[]) 2 c.mainWidth = true ∧
    rowsOk (shard.stage2Opened.getD pos #[]) 2 c.stage2Width = true ∧
    ((k.sys.preprocessedIndices.getD ci none).isNone = true ∨
      rowsOk (preprocessedRows k.sys shard ci) 2 c.preprocessedWidth = true) ∧
    rowsOk (shard.quotientOpened.getD pos #[]) 1 (c.quotientDegree * 5) = true

variable {k : DecodedV7Key} {expected : Array (Array Goldilocks)} {pb : Body}
  {h : Header} {shard : Shard} {pins : PinRows}

theorem Single.geometry (s : Single k expected pb h shard pins) : Geometry k h shard pins := by
  have shape := s.shape
  simp only [Stark.shapeOk, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ← s.active, ← s.degrees] at shape
  obtain ⟨circuits,bitmap,nonempty,logs,committed,fixed,first,second,qs,accs,inactive,rows⟩ := shape
  have layout := s.layout
  rw [shardPinsOk,Bool.and_eq_true,beq_iff_eq] at layout
  refine ⟨circuits,bitmap,nonempty,logs,committed,fixed,first,second,qs,accs,layout.1,?_,?_⟩
  · intro ci lt no yes
    have check := List.all_eq_true.mp inactive ci (List.mem_range.mpr lt)
    obtain ⟨j,someSlot⟩ := Option.isSome_iff_exists.mp yes
    simpa only [no,someSlot,Option.isNone_some,Bool.false_or] using check
  · intro ci pos mem
    have check := List.all_eq_true.mp rows (ci,pos) mem
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at check
    exact ⟨beq_iff_eq.mp (List.all_eq_true.mp layout.2 (ci,pos) mem),check⟩

theorem Geometry.index (g : Geometry k h shard pins) {ci pos : Nat}
    (mem : (ci,pos) ∈ (activeIndices h.active).zipIdx) :
    ci < k.sys.circuits.size ∧ h.active.getD ci false = true ∧ pos < h.logDegrees.size := by
  obtain ⟨_,lt,eq⟩ := List.mem_zipIdx mem
  have row : ci ∈ activeIndices h.active := by rw [eq]; exact List.getElem_mem _
  obtain ⟨inside,active⟩ := List.mem_filter.mp row
  rw [List.mem_range,g.bitmap] at inside
  exact ⟨inside,active,by rw [g.logs]; simpa using lt⟩

theorem Single.log_degrees (s : Single k expected pb h shard pins) :
    Admissible.logDegreesOk k.sys pb.batch.preamble = true := by
  rw [Admissible.logDegreesOk,s.headers,Array.all_eq_true_iff_forall_mem]
  intro hdr mem
  have eq : hdr = h := by simpa using mem
  subst hdr
  rw [Array.all_eq_true]
  intro i hi
  have g := s.geometry
  have lt := hi
  rw [g.logs] at lt
  have atPos : ((activeIndices h.active)[i],i) ∈ (activeIndices h.active).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
  have le := (g.row _ i atPos).2.1
  simpa [Array.getD,hi] using le

theorem Single.fixed_single (s : Single k expected pb h shard pins)
    (unique : k.sys.circuits.size = 1) :
    Admissible.fixedActiveOk k.sys pb.batch.preamble = true := by
  rw [V7Raw.fixed_iff k.sys s.headers]
  intro ci lt _
  have g := s.geometry
  obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil _ g.nonempty
  obtain ⟨inside,active⟩ := List.mem_filter.mp mem
  rw [List.mem_range,g.bitmap] at inside
  rwa [show ci = j by omega]

/-- A batch size budget still has to cover the public claims and
the separate lookup-message vector. -/
theorem Single.covered_iff (s : Single k expected pb h shard pins) (bounds : BatchBounds) :
    Admissible.batchCoveredOk bounds pb.batch = true ↔
      1 ≤ bounds.shards ∧ expected.size ≤ bounds.claims ∧
      (∀ c ∈ expected, c.size ≤ bounds.len) ∧
      pb.batch.preamble.messages.size ≤ bounds.messages ∧
      (∀ m ∈ pb.batch.preamble.messages, m.args.size ≤ bounds.len) := by
  simp [Admissible.batchCoveredOk,Admissible.preambleCoveredOk,s.headers,s.claims,
    -Array.all_eq_true,Array.all_eq_true_iff_forall_mem,and_assoc]

theorem Single.row_budget_iff (s : Single k expected pb h shard pins) (bounds : BatchBounds) :
    Admissible.rowBudgetOk k.sys bounds pb.batch.preamble = true ↔
      Admissible.headerRows (fun _ => 1) k.sys h ≤ bounds.rows ∧
      Admissible.headerRows (fun c => c.graph.lookups.size) k.sys h ≤ bounds.lookupRows := by
  simp [Admissible.rowBudgetOk,s.log_degrees,Admissible.preambleRows,s.headers]

end Ix.Cert.Akita.Binding.V7Raw
