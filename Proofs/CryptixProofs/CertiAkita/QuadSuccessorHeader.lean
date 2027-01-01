import Cryptix.CertiAkita.QuadSuccessorChallenge
import CryptixProofs.CertiAkita.QuadSuccessorRadixBinding

/-!
# Canonical public extension

The original request fixes the profile before the new payload is
parsed. The two sizes count all four original sections, a version,
one compressed row and exactly one four-byte nonce per coordinate.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadProduct (encodeRow encodeRow_size)

theorem version_size : version.size = 8 := rfl

theorem bytes_size (h : Header) : h.bytes.size = extra h.profile := by
  simp only [Header.bytes,ByteArray.size_append,version_size,encodeRow_size,h.fits,extra]

theorem row_slice (h : Header) : h.bytes.extract 8 264 = encodeRow h.row := by
  have v : 8 = version.size := version_size.symm
  have w : 264 = (version ++ encodeRow h.row).size := by
    rw [ByteArray.size_append,version_size,encodeRow_size]
  have head : h.bytes.extract 0 264 = version ++ encodeRow h.row :=
    ByteArray.extract_append_eq_left w
  have mid := congrArg (fun b : ByteArray => b.extract 8 264) head
  rw [ByteArray.extract_extract] at mid
  exact mid.trans (ByteArray.extract_append_eq_right v (w.trans ByteArray.size_append))

theorem nonce_slice (h : Header) : h.bytes.extract 264 h.bytes.size = h.nonces := by
  have w : 264 = (version ++ encodeRow h.row).size := by
    rw [ByteArray.size_append,version_size,encodeRow_size]
  exact ByteArray.extract_append_eq_right w ByteArray.size_append

theorem parse_iff (b : Packet) (raw : ByteArray) (h : Header) :
    parse? b raw = some h ↔ h.packet = b ∧ h.bytes = raw ∧
      ∃ k, (QuadFold.base b).key? = some k ∧ h.profile = k.profile := by
  constructor
  · intro yes
    unfold parse? at yes
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨k,key,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨row,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    case isFalse => cases rest
    split at rest
    case isFalse => cases rest
    obtain ⟨_,good,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj last
    unfold guard at good
    split at good
    · next eq => exact ⟨rfl,eq,k,key,rfl⟩
    · cases good
  · rintro ⟨rfl,rfl,k,key,profile⟩
    have cap : h.packet.size+h.bytes.size < 100000 := by rw [bytes_size];exact h.cap
    have read := (QuadRoot.parse_iff ..).mpr (row_slice h)
    simp only [parse?,guard,ite_eq_left cap,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,key,read,nonce_slice,← profile,dite_eq_left h.fits,dite_eq_left h.cap]
    cases h
    simp

theorem nonce_size (h : Header) {i : ℕ} (hi : i < dimension h.profile) :
    (h.nonce i).size = 4 := by
  rw [Header.nonce,ByteArray.size_extract,h.fits]
  omega

theorem profile_width (a : Profile) :
    0 < dimension a ∧ dimension a ≤ 27 ∧ (extra a = 368 ∨ extra a = 372) := by
  cases a <;> decide +kernel

end Cryptix.CertiAkita.QuadSuccessor.Radix16
