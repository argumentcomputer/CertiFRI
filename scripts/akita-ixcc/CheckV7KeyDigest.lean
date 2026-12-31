import Batteries.Tactic.OpenPrivate
import Ix.Cert.MultiStark.V7PureVerifier
import CryptixProofs.CertiFRI.P3.KeyCanonical
import Cryptix.CertiBlake2b.P3Bridge

/-!
# Raw bytes consumed by the v7 verifying-key digest decoder

The Ix decoder reads eight little-endian words. The fixed-width
integer reader determines the consumed bytes, including leading zero
bytes of each word. These are exactly the P3 digest's serialized bytes.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiBlake2b.P3Bridge
open private digest64Dec from Ix.Cert.MultiStark.V7PureVerifier

theorem bytes_injective {a b : Digest64} (eq : a.toBytes = b.toBytes) : a = b :=
  ofP3Digest_injective (Cryptix.CertiBlake2b.Digest64.toBytes_injective
    ((toBytes_ofP3Digest a).trans (eq.trans (toBytes_ofP3Digest b).symm)))

private theorem word_read {bs rest : List UInt8} {u : Nat} (read : u64 bs = some (u,rest)) :
    Cryptix.CertiBlake2b.word64Bytes (UInt64.ofNat u) ++ rest = bs := by
  obtain ⟨bound,bytes⟩ := u64_reads read
  rw [Cryptix.CertiBlake2b.word64Bytes_eq_encodeLittleEndian,
    UInt64.toNat_ofNat_of_lt' bound]
  exact bytes

theorem digest_reads : Reads digest64Dec (fun d => d.toBytes.data.toList) := by
  intro bs d rest h
  unfold digest64Dec at h
  obtain ⟨w₀,b₀,h₀,h⟩ := bind_eq_some_inv h
  obtain ⟨w₁,b₁,h₁,h⟩ := bind_eq_some_inv h
  obtain ⟨w₂,b₂,h₂,h⟩ := bind_eq_some_inv h
  obtain ⟨w₃,b₃,h₃,h⟩ := bind_eq_some_inv h
  obtain ⟨w₄,b₄,h₄,h⟩ := bind_eq_some_inv h
  obtain ⟨w₅,b₅,h₅,h⟩ := bind_eq_some_inv h
  obtain ⟨w₆,b₆,h₆,h⟩ := bind_eq_some_inv h
  obtain ⟨w₇,b₇,h₇,h⟩ := bind_eq_some_inv h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  dsimp only
  rw [←toBytes_ofP3Digest,Cryptix.CertiBlake2b.Digest64.toBytes_toList]
  simp only [ofP3Digest,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append,
    word_read h₇,word_read h₆,word_read h₅,word_read h₄,word_read h₃,word_read h₂,
    word_read h₁,word_read h₀]

theorem run_success {α : Type} {p : Decoder α} {bytes : ByteArray} {x : α}
    (h : Decoder.run p bytes = some x) : p bytes.data.toList = some (x,[]) := by
  unfold Decoder.run Decoder.runList at h
  split at h
  · next a read =>
    cases h
    exact read
  · cases h

theorem ensure_success {α : Type} {c : Bool} {next : Unit → Decoder α} {bs : List UInt8}
    {x : α × List UInt8} (h : (Decoder.ensure c >>= next) bs = some x) :
    c = true ∧ next () bs = some x := by
  obtain ⟨u,rest,ok,run⟩ := bind_eq_some_inv h
  obtain ⟨yes,same⟩ := ensure_eq_some_inv ok
  exact ⟨yes,by rw [← show rest = bs from same];exact run⟩

end Ix.Cert.Akita.V7Key
