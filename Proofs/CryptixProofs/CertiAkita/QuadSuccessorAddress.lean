import CryptixProofs.CertiAkita.QuadSuccessorHeader

/-!
# Exact addresses for the new sequential challenges

The preimage carries the original sections and the new commitment.
Recover the profile, compressed row and exact prefix from equality of
two query addresses. No hash output is assumed to be unique.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open scoped Classical

theorem coordinates_size (xs : List E) : (coordinates xs).size = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [coordinates,ByteArray.size_append,QuadField.encode_size,ih,List.length_cons]
    omega

theorem coordinates_injective : Function.Injective coordinates := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    intro h
    have sz := congrArg ByteArray.size h
    rw [coordinates_size,coordinates_size,List.length_nil] at sz
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro h
      have sz := congrArg ByteArray.size h
      rw [coordinates_size,coordinates_size,List.length_nil,List.length_cons] at sz
      omega
    | cons y ys =>
      intro h
      rw [coordinates,coordinates] at h
      have left := ByteArray.append_inj_left h (by rw [QuadField.encode_size,QuadField.encode_size])
      rw [left,ByteArray.append_right_inj] at h
      rw [QuadField.encode_injective left,ih h]

def message (h : Header) (xs : List E) := payload (parts h xs)

theorem message_size (h : Header) (xs : List E) (live : xs.length < dimension h.profile) :
    (message h xs).size = h.packet.size + 364 + 32*xs.length := by
  simp only [message,payload,parts,List.foldl,put_size,ByteArray.size_empty,version_size,
    le_size,encodeRow_size,coordinates_size,nonce_size h live,QuadRoot.Packet.size]
  omega

def address (h : Header) (xs : List E) (live : xs.length < dimension h.profile) : Space :=
  ⟨tag.toUTF8,message h xs,rfl,by
    rw [message_size _ _ live]
    have bound := (profile_width h.profile).2.1
    have cap := h.cap
    omega⟩

theorem address_code (h : Header) (xs : List E) (live : xs.length < dimension h.profile) :
    LinkCoin.tagCode (address h xs live) = 274 := by
  change LinkCoin.code tag.toUTF8 = _
  decide +kernel

theorem address_blake (h : Header) (xs : List E) (live : xs.length < dimension h.profile) :
    blake (address h xs live) = challenge h xs := LinkDigest.concrete_eq _ _

theorem address_inj {h g : Header} {xs ys : List E} {hx : xs.length < dimension h.profile}
    {hy : ys.length < dimension g.profile} (eq : address h xs hx = address g ys hy) :
    h.profile = g.profile ∧ h.row = g.row ∧ xs = ys := by
  have raw := congrArg Space.message eq
  change message h xs = message g ys at raw
  simp only [message,parts,payload,List.foldl] at raw
  obtain ⟨p₈,_⟩ := put_inj raw (.inr (by rw [nonce_size h hx,nonce_size g hy]))
  obtain ⟨p₇,step⟩ := put_inj p₈ (.inr (by rw [le_size,le_size]))
  have ix := (profile_width h.profile).2.1
  have iy := (profile_width g.profile).2.1
  have len : xs.length = ys.length := congrArg Fin.val
    (QuadLane.index_injective (i:=⟨xs.length,by omega⟩) (j:=⟨ys.length,by omega⟩) step)
  obtain ⟨p₆,point⟩ := put_inj p₇ (.inr (by rw [coordinates_size,coordinates_size,len]))
  obtain ⟨p₅,row⟩ := put_inj p₆ (.inr (by rw [encodeRow_size,encodeRow_size]))
  obtain ⟨_,prof⟩ := put_inj p₅ (.inr (by rw [le_size,le_size]))
  have unique {a b : Profile} (same : le 8 a.nv = le 8 b.nv) : a = b := by
    cases a <;> cases b
    · rfl
    · exact False.elim ((by decide +kernel : le 8 30 ≠ le 8 32) same)
    · exact False.elim ((by decide +kernel : le 8 32 ≠ le 8 30) same)
    · rfl
  exact ⟨unique prof,QuadMatrixCommit.encodeRow_injective row,coordinates_injective point⟩

theorem call_blocks (h : Header) (xs : List E) (live : xs.length < dimension h.profile) :
    LinkCoin.Calls.blocks (address h xs live) =
      (h.packet.size + 363 + 32*xs.length)/128 + 1 := by
  change ((message h xs).size-1)/128+1 = _
  rw [message_size _ _ live]
  omega

end Cryptix.CertiAkita.QuadSuccessor.Radix16
