import CheckV7KeyDecoded

/-!
# Matching Ix circuit metadata to the Hop 3 key preimage

The circuit conversion keeps each graph and its widths. The lookup
prefix lengths are carried separately in Hop 3. The validated maxima
are in the same circuit order. The two preimages agree before hashing.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
open Ix.Cert.MultiStark.V7PureVerifier
open private validateV7Circuit v7VkDigestPreimage v7KeyCircuitToCircuit
  from Ix.Cert.MultiStark.V7PureVerifier

def metadata (cs : Array KeyCircuit) (maxes : Array Nat) : Hop3Air.V7VkDigestMeta :=
  ⟨cs.map KeyCircuit.lookupPrefixLen,maxes⟩

private theorem lengths {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem maxima_size {cs : Array KeyCircuit} {lb : Nat} {maxes : Array Nat}
    (ok : cs.mapM (validateV7Circuit lb false) = some maxes) : maxes.size = cs.size := by
  have eq : cs.toList.mapM (validateV7Circuit lb false) = some maxes.toList := by
    rw [←Array.toList_mapM,ok]
    rfl
  simpa only [Array.length_toList] using (lengths (List.mapM_eq_some_iff_forall₂.mp eq)).symm

private theorem get_prefix {cs : Array KeyCircuit} {c : KeyCircuit} {i : Nat}
    (mem : (c,i) ∈ cs.toList.zipIdx) (d : Nat) :
    (cs.map KeyCircuit.lookupPrefixLen).getD i d = c.lookupPrefixLen := by
  have read := List.mem_zipIdx_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at read
  change cs[i]? = some c at read
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_map,read]
  rfl

private theorem flat {α : Type} {xs : List α} {f g : α → List UInt8}
    (h : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g :=
  by rw [List.flatMap_def,List.flatMap_def,List.map_congr_left h]

attribute [local irreducible] encU64 encU32 encU8 encMany encFelt Blake2bDomain.hashBytes

theorem preimage (k : DecodedV7Key) (cs : Array KeyCircuit) (maxes : Array Nat)
    (shape : k.sys.circuits = cs.map v7KeyCircuitToCircuit) :
    Hop3Air.v7VkDigestPreimage k.sys (metadata cs maxes) = v7VkDigestPreimage cs maxes := by
  simp only [Hop3Air.v7VkDigestPreimage,metadata,v7VkDigestPreimage,shape,
    Array.size_map,Array.toList_map,List.zipIdx_map,List.flatMap_map]
  apply congrArg (fun xs : List UInt8 => ByteArray.mk xs.toArray)
  apply congrArg (fun xs : List UInt8 => encU64 5 ++ encU8 1 ++ encU64 3 ++ encU64 cs.size ++ xs)
  apply flat
  rintro ⟨c,i⟩ mem
  dsimp only [Prod.map_fst,Prod.map_snd,id_eq]
  rw [get_prefix mem]
  rfl

theorem recomputed {vk : ByteArray} {k : DecodedV7Key} (read : decodeV7Key vk = some k) :
    ∃ m : Hop3Air.V7VkDigestMeta,
      m.lookupPrefixLens.size = k.sys.circuits.size ∧ m.userMaxes.size = k.sys.circuits.size ∧
      Hop3Air.v7VkDigest64 k.sys m = k.vkDigest64 ∧
      v7VkAuthDigest64OfKeyBytes vk = .ok (Hop3Air.v7VkAuthDigest64 k.sys m) := by
  obtain ⟨cs,maxes,checked,shape,digest⟩ := (decoded_source read).2
  have same : Hop3Air.v7VkDigest64 k.sys (metadata cs maxes) = k.vkDigest64 := by
    rw [Hop3Air.v7VkDigest64,preimage k cs maxes shape,digest]
  refine ⟨metadata cs maxes,?_,?_,same,?_⟩
  · simp only [metadata,shape,Array.size_map]
  · simpa only [metadata,shape,Array.size_map] using maxima_size checked
  · rw [Hop3Air.v7VkAuthDigest64,same,auth_eq read]

end Ix.Cert.Akita.V7Key
