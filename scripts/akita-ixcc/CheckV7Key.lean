import CheckV7KeyMeta
import Ix.Cert.Akita.BindingEvidence

/-!
# The checked v7 key at the Ix policy boundary

The raw key, embedded circuit digest and program authenticator have
distinct roles. A successful Ix key check supplies the actual decoded
system, the embedded digest pin and the authenticated program pin.
Both latter equalities hold on typed digests as well as their bytes.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiBlake2b.P3Bridge
open Ix.Cert.MultiStark.V7PureVerifier

attribute [local irreducible] Binding.checkKey decodeV7Key v7VkAuthDigest64OfKeyBytes
  v7VkAuthDigest64Of v7VkDigest64 v7VkAuthDigest64

variable {r : Binding.Root} {pins : Binding.Pins} {vk : ByteArray}

theorem checked (ok : Binding.checkKey r pins vk = true) :
    ∃ k, decodeV7Key vk = some k ∧ Facts vk k ∧ k.vkDigest64 = toP3Digest pins.embedded ∧
      v7VkAuthDigest64Of k.sys k.vkDigest64 = toP3Digest r.program.vkDigest64 := by
  obtain ⟨_,embedded,_,_,a,auth,program⟩ := (Binding.checkKey_iff ..).mp ok
  obtain ⟨k,read,value⟩ := (auth_iff vk a).mp auth
  have f := decoded read
  refine ⟨k,read,f,bytes_injective ?_,bytes_injective ?_⟩
  · rw [toBytes_toP3Digest,←embedded,f.embedded]
  · rw [value,program,toBytes_toP3Digest]

theorem checked_at {k : DecodedV7Key} (ok : Binding.checkKey r pins vk = true)
    (read : decodeV7Key vk = some k) :
    k.vkDigest64.toBytes = pins.embedded.toBytes ∧
      (v7VkAuthDigest64Of k.sys k.vkDigest64).toBytes = r.program.vkDigest64.toBytes := by
  obtain ⟨j,other,_,embedded,program⟩ := checked ok
  cases Option.some.inj (read.symm.trans other)
  exact ⟨(congrArg Cryptix.CertiFRI.P3.Digest64.toBytes embedded).trans (toBytes_toP3Digest _),
    (congrArg Cryptix.CertiFRI.P3.Digest64.toBytes program).trans (toBytes_toP3Digest _)⟩

theorem bound_key (key : Binding.KeyBinding r pins vk) :
    (Address.b2m16 vk).hash = pins.whole.toBytes ∧
    ∃ k m, decodeV7Key vk = some k ∧ Facts vk k ∧
      m.lookupPrefixLens.size = k.sys.circuits.size ∧ m.userMaxes.size = k.sys.circuits.size ∧
      v7VkDigest64 k.sys m = k.vkDigest64 ∧
      k.vkDigest64 = toP3Digest pins.embedded ∧
      v7VkAuthDigest64 k.sys m = toP3Digest r.program.vkDigest64 := by
  obtain ⟨k,read,f,embedded,program⟩ := checked key.2.1
  obtain ⟨m,sizes,counts,digest,_⟩ := recomputed read
  refine ⟨(Binding.full_key_bytes key.2.1).1,k,m,read,f,sizes,counts,digest,embedded,?_⟩
  rw [v7VkAuthDigest64,digest,program]

end Ix.Cert.Akita.V7Key
