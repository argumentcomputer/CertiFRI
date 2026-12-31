import CryptixProofs.CertiAkita.V7DrawLabelWords

/-!
# The physical one-shard preamble layout

For a fixed system, key and one shard, the opening bytes through the
shard count are known. What follows is exactly one field word for
every activation bit, the 64-byte commitment, the vector of log
degrees as u64 words, and the length-prefixed claims and messages.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

def front (sys : Sys) (vk : Digest64) :=
  bytes (Physical.header vk) ++ bytes (shapeMessage sys ++ fixedMessage sys ++ [observeNat 1])

def pending (sys : Sys) (vk : Digest64) (pre : Pre) :=
  bytes (Physical.header vk) ++ bytes (batchFirstMessage sys pre)

def suffix (h : Header) (ms : BatchMessages) :=
  encMany activeWord h.active ++ (Prefix.words h.stage1Commit ++
    (encVec encU64 h.logDegrees ++ (encClaims h.claims ++ encMessages ms)))

/-- The necessary canonical ranges for the variable fields. -/
structure Fits (sys : Sys) (h : Header) (ms : BatchMessages) : Prop where
  active : h.active.size = sys.circuits.size
  count : h.logDegrees.size < Goldilocks.order
  degrees : ∀ i ∈ h.logDegrees, i < Goldilocks.order
  claimCount : h.claims.size < Goldilocks.order
  lengths : ∀ r ∈ h.claims, r.size < Goldilocks.order
  messageCount : ms.size < Goldilocks.order
  arguments : ∀ m ∈ ms, m.args.size < Goldilocks.order

def Ready (sys : Sys) (p : Pre) :=
  ∃ h, p.headers = #[h] ∧ Fits sys h p.messages

variable {sys : Sys} {b : BatchBounds} {pre : Pre} {h : Header} {ms : BatchMessages}

theorem of_pre (small : Admissible.boundsMax sys b < Goldilocks.order)
    (valid : PreOk sys b.toBounds pre) (one : pre.headers.size = 1) :
    Ready sys pre := by
  obtain ⟨h,header⟩ := Array.size_eq_one_iff.mp one
  have good := valid.header h (by rw [header];simp)
  obtain ⟨size,degree,_,cs,messages,len⟩ := Admissible.le_boundsMax sys b
  have high : (activeIndices h.active).length ≤ h.active.size :=
    (List.length_filter_le ..).trans (by rw [List.length_range])
  refine ⟨h,header,good.active,?_,?_,good.claims.trans_lt (cs.trans_lt small),?_,
    valid.messages.trans_lt (messages.trans_lt small),?_⟩
  · rw [good.logDegrees]
    rw [good.active] at high
    exact high.trans_lt (size.trans_lt small)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hi
    rw [Array.getElem_eq_getD 0]
    exact (good.logDegree_le j).trans_lt (degree.trans_lt small)
  · exact fun r hr => (good.claim_len _ hr).trans_lt (len.trans_lt small)
  · exact fun x hx => (valid.message_len _ hx).trans_lt (len.trans_lt small)

private theorem header_part (ok : Fits sys h ms) :
    (bytes (activeMessage h.active ++ [.digest h.stage1Commit] ++
      observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat ++
      claimsMessage h.claims ++ messages ms)).data.toList = suffix h ms := by
  simp only [bytes_append,bytes,ByteArray.data_append,Array.toList_append,
    active,digest,natural ok.count,logs _ ok.degrees,claims _ ok.claimCount ok.lengths,
    message_bytes _ ok.messageCount ok.arguments,show ByteArray.empty.data.toList = [] from rfl,
    List.append_nil,List.append_assoc,suffix,encVec]

theorem layout (vk : Digest64) (ok : Fits sys h ms) :
    pending sys vk ⟨#[h],ms⟩ = front sys vk ++ ByteArray.mk (suffix h ms).toArray := by
  have data : bytes (activeMessage h.active ++ [.digest h.stage1Commit] ++
      observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat ++
      claimsMessage h.claims ++ messages ms) = ByteArray.mk (suffix h ms).toArray := by
    apply Cryptix.CertiBlake2b.byteArray_ext_toList
    rw [header_part ok,List.toList_toArray]
  rw [pending,front,←data,batchFirstMessage]
  simp only [List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.cons_append,List.append_assoc]
  simp only [messages,bytes_append,bytes,ByteArray.append_assoc,
    ByteArray.empty_append]
  rfl

end Cryptix.CertiAkita.V7.DrawLabel
