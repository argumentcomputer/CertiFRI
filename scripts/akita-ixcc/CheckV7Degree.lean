import CheckV7OneShape
import Cryptix.CertiAkita.V7DegreeCore

/-!
# Degree restriction at the single-shard v7 byte boundary

The proof and key bytes are decoded once by the Ix functions. The
ceiling used for the restricted system comes from the decoded header
and the original system. The original transcript initialization and
ordered claims are retained. A fixed-activity check remains necessary
for a bound on all preprocessed heights.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiAkita.V7Degree
open Ix.Cert.MultiStark.V7PureVerifier

variable {k : DecodedV7Key} {expected : Array (Array Goldilocks)} {pb : Body}
  {h : Header} {shard : Shard} {pins : PinRows} {d : Nat}

theorem typed_cap (one : pb.batch.preamble.headers = #[h]) (hd : d ≤ k.sys.maxLogDegree) :
    verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
      challenger (initial k.seed k.vkDigest64) (reduce k.sys d) pb = true ↔
      typed k pb = true ∧ headerDegree k.sys h ≤ d :=
  singleton_iff one hd

theorem raw_capped {vk claims proof : ByteArray}
    (key : decodeV7Key vk = some k) (cl : decodeClaims claims = some expected)
    (body : Decoder.run bodyDecoder proof = some pb)
    (one : pb.batch.preamble.headers = #[h]) (hd : d ≤ k.sys.maxLogDegree) :
    (verifyProtocolV7Bytes vk claims proof = true ∧ headerDegree k.sys h ≤ d) ↔
      h.claims = expected ∧ canonical k.sys.fri pb = true ∧
      verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
        challenger (initial k.seed k.vkDigest64) (reduce k.sys d) pb = true := by
  have size : pb.batch.preamble.headers.size = 1 := by rw [one]; rfl
  rw [typed_cap one hd, raw_one key cl body size]
  constructor
  · rintro ⟨⟨pow,h',shard,pins,s⟩,bound⟩
    have same : h = h' := by simpa using one.symm.trans s.headers
    exact ⟨same ▸ s.claims,pow,s.verified,bound⟩
  · rintro ⟨eq,pow,yes,bound⟩
    exact ⟨⟨pow,one_shard size ((single_claims one).trans eq) yes⟩,bound⟩

namespace Single

variable (s : Single k expected pb h shard pins)
include s

theorem degree_eq : effective k.sys pb = headerDegree k.sys h := by
  have accepted := s.verified
  unfold typed at accepted
  exact header_effective accepted s.headers

theorem degree_bound : headerDegree k.sys h ≤ k.sys.maxLogDegree := by
  rw [← degree_eq s]
  exact effective_bound (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
    challenger (initial k.seed k.vkDigest64) k.sys pb s.verified

theorem verify_header :
    verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
      challenger (initial k.seed k.vkDigest64) (reduce k.sys (headerDegree k.sys h)) pb = true :=
  (typed_cap s.headers s.degree_bound).mpr ⟨s.verified,Nat.le_refl _⟩

theorem active_bounds :
    ∀ ci pos, (ci,pos) ∈ (activeIndices h.active).zipIdx →
      let c := k.sys.circuits.getD ci default
      let log := h.logDegrees.getD pos 0
      log ≤ headerDegree k.sys h ∧
      log + Nat.log2 c.quotientDegree ≤ headerDegree k.sys h ∧
      Nat.log2 c.preprocessedHeight ≤ headerDegree k.sys h := by
  have bound : shardDegree k.sys shard ≤ headerDegree k.sys h := by
    rw [← effective_single k.sys pb shard s.proofs,s.degree_eq]
    exact Nat.le_refl _
  rw [s.active,s.degrees]
  exact (shard_le ..).mp bound

theorem reduced_shape (hd : d ≤ k.sys.maxLogDegree) (enough : headerDegree k.sys h ≤ d) :
    Stark.shapeOk (reduce k.sys d) shard = true := by
  refine (shape_iff _ _ _ hd).mpr ⟨s.shape,?_⟩
  rwa [← effective_single k.sys pb shard s.proofs,s.degree_eq]

theorem heights (fixed : Admissible.fixedActiveOk k.sys pb.batch.preamble = true)
    (enough : headerDegree k.sys h ≤ d) : Admissible.heightOk (reduce k.sys d) = true := by
  have accepted := s.verified
  unfold typed at accepted
  exact fixed_height accepted fixed (s.degree_eq ▸ enough)

theorem rows_iff (bounds : BatchBounds) (enough : headerDegree k.sys h ≤ d) :
    Admissible.rowBudgetOk (reduce k.sys d) bounds pb.batch.preamble = true ↔
      Admissible.headerRows (fun _ => 1) k.sys h ≤ bounds.rows ∧
      Admissible.headerRows (fun c => c.graph.lookups.size) k.sys h ≤ bounds.lookupRows := by
  have accepted := s.verified
  unfold typed at accepted
  rw [row_budget accepted bounds (d := d) (s.degree_eq ▸ enough)]
  exact s.row_budget_iff bounds

end Single
end Ix.Cert.Akita.Binding.V7Raw
