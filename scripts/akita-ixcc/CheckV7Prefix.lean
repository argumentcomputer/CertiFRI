import CheckV7Core
import CheckV7Degree
import CryptixProofs.CertiAkita.V7Prefix

/-!
# Transparent v7 bounded preamble policy

The full decoder determines both the singleton header and the messages
used by the policy. The accepted shard fixes the bitmap width and the
number of degree bytes. The bounded reader stops at the first byte of
the proof vector, leaving that vector and the pins to the full decoder.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Ix.Cert.MultiStark.V7PureVerifier
open private digest64Dec cap64_1 shardHeader64Dec batchMessage64Dec
  pinnedBatch64With prunedPaths64Dec from Ix.Cert.MultiStark.V7PureVerifier

theorem prefix_decoders : Prefix.digest64 = digest64Dec ∧ Prefix.cap64 = cap64_1 ∧
    Prefix.header = shardHeader64Dec ∧ Wire.batchMessage = batchMessage64Dec :=
  ⟨rfl,rfl,rfl,rfl⟩

variable {vk claims raw : ByteArray} {k : DecodedV7Key} {pb : Body}
  {expected : Array (Array Goldilocks)} {h : Header} {shard : Shard} {pins : PinRows}

attribute [local irreducible] vec many V7Guard.count Profile.prepared Admissible.rowBudgetOk
  Admissible.preambleCoveredOk

theorem prefix_fields (body : run bodyDecoder raw = some pb)
    (one : pb.batch.preamble.headers = #[h]) :
    ∃ tail, Prefix.fields raw.data.toList = some ((h,pb.batch.preamble.messages),tail) := by
  have read := V7Guard.full body
  unfold bodyDecoder pinnedBatch64With at read
  obtain ⟨hs,tail,start,read⟩ := bind_eq_some_inv read
  obtain ⟨ms,rest,msgs,read⟩ := bind_eq_some_inv read
  obtain ⟨_,_,_,read⟩ := bind_eq_some_inv read
  obtain ⟨_,_,_,read⟩ := bind_eq_some_inv read
  cases read
  dsimp only at one
  rw [one] at start
  obtain ⟨xs,bytes,head⟩ := V7Guard.first start
  have a : Prefix.header xs = some (h,tail) := head
  have b : messages tail = some (ms,rest) := msgs
  refine ⟨rest,?_⟩
  rw [bytes,Prefix.fields,bind_enc u64_inverts (by decide),beq_self_eq_true,ensure_true_bind]
  simp only [bind_apply,a,b]
  rfl

theorem Single.prefix_decoded (s : Single k expected pb h shard pins)
    (body : run bodyDecoder raw = some pb) :
    Prefix.Decoded k.sys raw (h,pb.batch.preamble.messages) := by
  refine ⟨(one_iff body).mpr (by rw [s.headers];rfl),s.width,?_,prefix_fields body s.headers⟩
  change h.logDegrees.size ≤ h.active.size
  rw [s.geometry.logs,activeIndices]
  exact (List.length_filter_le ..).trans (Nat.le_of_eq (List.length_range ..))

theorem Single.prefix_suffix (s : Single k expected pb h shard pins)
    (body : run bodyDecoder raw = some pb) (bounds : BatchBounds)
    (covered : Admissible.preambleCoveredOk bounds pb.batch.preamble = true) :
    ∃ n, Prefix.read? k.sys bounds raw = some ((h,pb.batch.preamble.messages),n) ∧
      Prefix.fields raw.data.toList =
        some ((h,pb.batch.preamble.messages),raw.data.toList.drop n) := by
  have d := s.prefix_decoded body
  obtain ⟨tail,parsed⟩ := d.parsed
  have bytes := (Prefix.read_fields parsed).2
  refine ⟨_,(d.read_iff bounds).mpr ⟨?_,rfl,rfl⟩,?_⟩
  · dsimp only
    rw [← s.headers]
    exact covered
  · have kept : raw.data.toList.drop (Prefix.pack (h,pb.batch.preamble.messages)).length =
        tail := by rw [← bytes,List.drop_left]
    rwa [kept]

theorem Single.prefix_check (s : Single k expected pb h shard pins)
    (body : run bodyDecoder raw = some pb) (bounds : BatchBounds) :
    Prefix.check k.sys bounds raw = true ↔
      V7Guard.eligible k.sys raw = true ∧ Profile.within k.sys bounds pb = true := by
  have eq : (⟨#[h],pb.batch.preamble.messages⟩ : BatchPreamble Goldilocks Digest64) =
      pb.batch.preamble := by rw [← s.headers]
  simp only [(s.prefix_decoded body).policy_iff bounds,Prefix.policy,Profile.within,
    Profile.covered,Admissible.batchCoveredOk,eq,Bool.and_eq_true,and_assoc]
  rw [← s.degree_eq]
  rfl

theorem prefix_iff (key : decodeV7Key vk = some k)
    (body : run bodyDecoder raw = some pb) (accepted : verifyProtocolV7Bytes vk claims raw = true)
    (bounds : BatchBounds) : Prefix.check k.sys bounds raw = true ↔
      V7Guard.eligible k.sys raw = true ∧ Profile.within k.sys bounds pb = true := by
  by_cases eligible : V7Guard.eligible k.sys raw = true
  · obtain ⟨k',expected,pb',hk,_,hb,_,ordered,_,yes⟩ := (raw_iff ..).mp accepted
    cases Option.some.inj (key.symm.trans hk)
    cases Option.some.inj (body.symm.trans hb)
    have size := (one_iff body).mp (Bool.and_eq_true_iff.mp eligible).1
    obtain ⟨h,shard,pins,s⟩ := one_shard size ordered yes
    exact s.prefix_check body bounds
  · simp [Prefix.check,eligible]

theorem prefix_eq (key : decodeV7Key vk = some k)
    (body : run bodyDecoder raw = some pb) (accepted : verifyProtocolV7Bytes vk claims raw = true)
    (bounds : BatchBounds) : Prefix.check k.sys bounds raw =
      (V7Guard.eligible k.sys raw && Profile.within k.sys bounds pb) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,prefix_iff key body accepted]

end Ix.Cert.Akita.Binding.V7Raw
