import CheckV7Core
import CheckV7Degree
import CheckV7KeyMeta
import Cryptix.CertiAkita.V7Schedule
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti

/-!
# A v7 degree ceiling determined entirely by the decoded key

The 136-query branch requires one additional degree check on a
singleton header. For the other two schedules the original verifier
already enforces the fixed ceiling. The original circuit digest,
authenticated digest, commitment and FRI parameters are retained.
This is a pointwise verifier equivalence at a key-selected cap.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.V7Raw.Fixed

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiAkita
open Cryptix.CertiAkita.V7 (Schedule)
open Cryptix.CertiAkita.V7Degree
open Ix.Cert.MultiStark.V7PureVerifier

def schedule (k : DecodedV7Key) := Schedule.select k.sys.fri
def degree (k : DecodedV7Key) := (schedule k).maximum
def capped (k : DecodedV7Key) := reduce k.sys (degree k)

variable {vk : ByteArray} {k : DecodedV7Key} {pb : Body} {h : Header}
  (key : decodeV7Key vk = some k)

include key

theorem ad : (schedule k).Admits k.sys.fri :=
  (Schedule.admits_iff _).mp (V7Key.decoded key).floor

theorem special : schedule k = .ep1 ↔ k.sys.fri.numQueries = 136 := by
  have admitted := ad key
  cases eq : schedule k <;> rw [eq] at admitted <;>
    simp only [Schedule.Admits,Schedule.minimum] at admitted <;> simp <;> omega

theorem degree_delta :
    k.sys.maxLogDegree = degree k + (if k.sys.fri.numQueries = 136 then 1 else 0) := by
  have exactDegree : k.sys.maxLogDegree = 32 - k.sys.fri.logBlowup := (V7Key.decoded key).degree
  rw [exactDegree,(ad key).1,Schedule.decoded_degree,degree]
  simp only [special key]

theorem degree_le : degree k ≤ k.sys.maxLogDegree := by
  rw [degree_delta key]
  exact Nat.le_add_right _ _

theorem degree_eq (other : k.sys.fri.numQueries ≠ 136) :
    degree k = k.sys.maxLogDegree := by
  rw [degree_delta key,ite_eq_right other,Nat.add_zero]

theorem degree_136 (queries : k.sys.fri.numQueries = 136) :
    degree k = 27 ∧ k.sys.maxLogDegree = 28 := by
  rw [degree_delta key,ite_eq_left queries,degree,(special key).mpr queries]
  exact ⟨rfl,rfl⟩

theorem unchanged (other : k.sys.fri.numQueries ≠ 136) : capped k = k.sys := by
  rw [capped,degree_eq key other]
  rfl

theorem domain_height :
    (capped k).maxLogDegree + (capped k).fri.logBlowup = (schedule k).height := by
  change (schedule k).maximum + k.sys.fri.logBlowup = _
  rw [(ad key).1,Schedule.maximum_eq]

/-- Both premises of the older endpoint theorem fail separately on
a successfully decoded key. Lowering only the degree does not recover
its 130-query FRI configuration. -/
theorem excludes_legacy :
    k.sys.fri ≠ GoldilocksExt5.v7Ep1FriParams ∧ ¬ k.sys.maxLogDegree ≤ 23 ∧
    (capped k).fri ≠ GoldilocksExt5.v7Ep1FriParams ∧ ¬ (capped k).maxLogDegree ≤ 23 := by
  have no : k.sys.fri ≠ GoldilocksExt5.v7Ep1FriParams :=
    fun eq => (ad key).excludes130 (congrArg FriParams.numQueries eq)
  have minimum : 27 ≤ degree k := by unfold degree; cases schedule k <;> decide
  have order := degree_le key
  exact ⟨no,by omega,no,show ¬ degree k ≤ 23 by omega⟩

omit key in
theorem preimages (k : DecodedV7Key) (m : V7VkDigestMeta) :
    v7VkDigestPreimage (capped k) m = v7VkDigestPreimage k.sys m ∧
    v7VkAuthPreimageOf (capped k) k.vkDigest64 = v7VkAuthPreimageOf k.sys k.vkDigest64 :=
  ⟨rfl,rfl⟩

theorem auth :
    v7VkAuthDigest64OfKeyBytes vk = .ok (v7VkAuthDigest64Of (capped k) k.vkDigest64) :=
  (V7Key.decoded key).auth

theorem authenticated :
    vk.extract 6 70 = k.vkDigest64.toBytes ∧
    k.seed = v7BatchSeedBytes 0 (capped k).fri ∧
    (capped k).preprocessedCommit = k.sys.preprocessedCommit ∧
    ∃ m, m.lookupPrefixLens.size = (capped k).circuits.size ∧
      m.userMaxes.size = (capped k).circuits.size ∧
      v7VkDigest64 (capped k) m = k.vkDigest64 ∧
      v7VkAuthDigest64OfKeyBytes vk = .ok (v7VkAuthDigest64 (capped k) m) :=
  ⟨(V7Key.decoded key).embedded,(V7Key.decoded key).seed,rfl,V7Key.recomputed key⟩

attribute [local irreducible] verifyBatchV7Core V7Guard.eligible verifyProtocolV7Bytes

theorem core_iff (one : pb.batch.preamble.headers = #[h]) (claim : Digest64) :
    verifyBatchV7Core (capped k) k.vkDigest64 claim pb = true ↔
      verifyBatchV7Core k.sys k.vkDigest64 claim pb = true ∧ headerDegree k.sys h ≤ degree k :=
  core_singleton k.sys k.vkDigest64 claim pb one (degree k) (degree_le key)

theorem core_guard_iff (one : pb.batch.preamble.headers = #[h]) (claim : Digest64) :
    verifyBatchV7Core (capped k) k.vkDigest64 claim pb = true ↔
      verifyBatchV7Core k.sys k.vkDigest64 claim pb = true ∧
      (k.sys.fri.numQueries = 136 → headerDegree k.sys h ≤ 27) := by
  by_cases queries : k.sys.fri.numQueries = 136
  · rw [core_iff key one,(degree_136 key queries).1,imp_iff_right queries]
  · rw [unchanged key queries]
    simp only [queries,false_implies,and_true]

theorem raw_fixed_iff {claims raw : ByteArray} {expected : Array (Array Goldilocks)}
    (cl : decodeClaims claims = some expected) (body : Decoder.run bodyDecoder raw = some pb)
    (one : pb.batch.preamble.headers = #[h]) :
    (V7Guard.eligible k.sys raw = true ∧ verifyProtocolV7Bytes vk claims raw = true ∧
      (k.sys.fri.numQueries = 136 → headerDegree k.sys h ≤ 27)) ↔
      h.claims = expected ∧ verifyBatchV7Core (capped k) k.vkDigest64
        (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 expected) pb = true := by
  have size : pb.batch.preamble.headers.size = 1 := by rw [one];rfl
  rw [← and_assoc,V7Raw.eligible_iff key cl body,core_guard_iff key one,single_claims one,
    and_iff_right size,and_assoc]

theorem accepted_one (one : pb.batch.preamble.headers = #[h]) {claim : Digest64}
    (accepted : verifyBatchV7Core (capped k) k.vkDigest64 claim pb = true) :
    ∃ shard pins, Single k h.claims pb h shard pins ∧
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      headerDegree k.sys h ≤ degree k := by
  obtain ⟨prior,bound⟩ := (core_iff key one claim).mp accepted
  have size : pb.batch.preamble.headers.size = 1 := by rw [one];rfl
  obtain ⟨active,_,_,yes⟩ := (V7Raw.core_iff key size claim).mp prior
  obtain ⟨hdr,shard,pins,single⟩ := one_shard size (single_claims one) yes
  have eq : h = hdr := by simpa using one.symm.trans single.headers
  subst hdr
  exact ⟨shard,pins,single,active,bound⟩

theorem height (one : pb.batch.preamble.headers = #[h]) {claim : Digest64}
    (accepted : verifyBatchV7Core (capped k) k.vkDigest64 claim pb = true) :
    Admissible.heightOk (capped k) = true := by
  obtain ⟨_,_,single,active,bound⟩ := accepted_one key one accepted
  exact single.heights active bound

/-- Each required fixed trace occurs in the ordered active list.
Whenever its height is nonzero, the corresponding trace has exactly
that height. Both the trace and quotient fit the key-selected cap. -/
theorem fixed_heights (one : pb.batch.preamble.headers = #[h]) {claim : Digest64}
    (accepted : verifyBatchV7Core (capped k) k.vkDigest64 claim pb = true) :
    ∀ ci < k.sys.circuits.size, Admissible.hasFixed k.sys ci = true →
      ∃ pos, (ci,pos) ∈ (activeIndices h.active).zipIdx ∧
        let c := k.sys.circuits.getD ci default
        let log := h.logDegrees.getD pos 0
        (c.preprocessedHeight = 0 ∨ 2^log = c.preprocessedHeight) ∧
        log ≤ degree k ∧ log + Nat.log2 c.quotientDegree ≤ degree k ∧
        Nat.log2 c.preprocessedHeight ≤ degree k := by
  obtain ⟨_,_,single,active,bound⟩ := accepted_one key one accepted
  intro ci hi fixed
  have bit := (V7Raw.fixed_iff k.sys one).mp active ci hi fixed
  have live : ci ∈ activeIndices h.active :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by rwa [single.geometry.bitmap]),bit⟩
  obtain ⟨pos,lt,eq⟩ := List.getElem_of_mem live
  have atPos : (ci,pos) ∈ (activeIndices h.active).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩)
  obtain ⟨trace,quotient,prep⟩ := single.active_bounds ci pos atPos
  exact ⟨pos,atPos,(single.geometry.row ci pos atPos).2.2.2.1,
    trace.trans bound,quotient.trans bound,prep.trans bound⟩

end Ix.Cert.Akita.Binding.V7Raw.Fixed
