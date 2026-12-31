import CryptixProofs.CertiAkita.V7PhysicalCap
import CryptixProofs.CertiAkita.V7PhysicalBatch
import CryptixProofs.CertiAkita.V7PhysicalLink

/-!
# Physical byte lengths at a checked preamble

A general observation is at most 64 bytes. In the first batch message,
every observation other than a digest is a base element, so the actual
budget can be bounded much more tightly than 64 bytes per observation.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.Merkle.Blake2b8Way
open V7Duplex (Attempt)
open OracleReplay (trace)

def NoExt : Obs → Prop
  | .ext _ => False
  | _ => True

theorem no_ext (sys : Sys) (pre : BatchPreamble Goldilocks Digest64) :
    ∀ o ∈ batchFirstMessage sys pre, NoExt o := by
  unfold batchFirstMessage shapeMessage fixedMessage activeMessage claimsMessage
  cases sys.preprocessedCommit <;>
    simp only [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_flatMap,
      List.forall_mem_map,List.not_mem_nil,IsEmpty.forall_iff,observeNat,NoExt,
      implies_true,and_true]

theorem base_observation (x : Goldilocks) :
    (observed (.base x)).size = 8 := by
  simp only [observed,Goldilocks.pushBytes,ByteArray.size_push,ByteArray.size_empty]

theorem digest_observation (x : Digest64) :
    (observed (.digest x)).size = 64 := pushDigest64_size _ _

theorem bytes_bound (os : List Obs) : (bytes os).size ≤ 64 * os.length := by
  induction os with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    rw [bytes,ByteArray.size_append,List.length_cons]
    have size : (observed o).size ≤ 64 := by
      cases o with
      | base x => rw [base_observation];decide
      | ext x => rw [observed,goldilocksExt5_pushBytes_size,ByteArray.size_empty];decide
      | digest x => exact (digest_observation x).le
    omega

theorem bytes_exact (os : List Obs) (ok : ∀ o ∈ os, NoExt o) :
    (bytes os).size = 8*os.length + 56*(digestsIn os).length := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [bytes,ByteArray.size_append,List.length_cons,ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))]
    cases o with
    | base x =>
      rw [base_observation,show digestsIn (.base x :: os) = digestsIn os from rfl]
      omega
    | ext x => exact (ok _ List.mem_cons_self).elim
    | digest x =>
      rw [digest_observation,show digestsIn (.digest x :: os) = x :: digestsIn os from rfl,
        List.length_cons]
      omega

variable {sys : Sys} {b : BatchBounds} {vk : Digest64}
    {claims : Array (Array Goldilocks)} {a : Attempt}

/-- Extract the two header sizes actually required by the generic
length lemma, using the real header/proof pairing. -/
theorem headers {multi : Bool} {chal : Challenger State Goldilocks GoldilocksExt5 Digest64}
    {initial : State}
    (ok : verifyBatchPinned multi v7InputMmcs v7FriMmcs chal initial sys a = true) :
    ∀ h ∈ a.batch.preamble.headers, h.active.size = sys.circuits.size ∧
      h.logDegrees.size ≤ sys.circuits.size := by
  intro h mem
  obtain ⟨i,front,rfl⟩ := Array.mem_iff_getElem.mp mem
  have back := front.trans_eq (V7Degree.lengths ok).2
  obtain ⟨shape,active,logs⟩ := V7Degree.matched ok front back
  simp only [Stark.shapeOk,Bool.and_eq_true,beq_iff_eq] at shape
  have width : a.batch.proofs[i].active.size = sys.circuits.size :=
    shape.1.1.1.1.1.1.1.1.1.1.2
  have degrees : a.batch.proofs[i].logDegrees.size =
      (activeIndices a.batch.proofs[i].active).length :=
    shape.1.1.1.1.1.1.1.1.2
  have le (xs : Array Bool) : (activeIndices xs).length ≤ xs.size :=
    (List.length_filter_le ..).trans (by rw [List.length_range])
  exact ⟨(congrArg Array.size active).trans width,
    ((congrArg Array.size logs).trans degrees).trans_le ((le _).trans width.le)⟩

theorem first_length (receipt : Profile.Receipt sys b vk claims a) :
    (batchFirstMessage (EF := GoldilocksExt5) sys a.batch.preamble).length ≤
      pinnedFirstMsgMax sys b.toBounds := by
  have cap := Admissible.batchCoveredOk_sound receipt.preamble
  have accepted := receipt.body
  simp only [verifyBatchV7Core,Bool.and_eq_true] at accepted
  exact length_batchFirstMessage_le sys b.toBounds _ cap.shards cap.claims cap.messages
    cap.message_len (headers (a := a) accepted.2)

theorem first_bytes (receipt : Profile.Receipt sys b vk claims a) :
    (bytes (batchFirstMessage sys a.batch.preamble)).size ≤
      8*pinnedFirstMsgMax sys b.toBounds + 56*(b.toBounds.shards+1) := by
  have cap := Admissible.batchCoveredOk_sound receipt.preamble
  have digs := digestsIn_batchFirstMessage_le (EF := GoldilocksExt5) sys b.toBounds cap.shards
  rw [bytes_exact _ (no_ext sys a.batch.preamble)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (first_length receipt)) (Nat.mul_le_mul_left _ digs)

end Cryptix.CertiAkita.V7.Physical
