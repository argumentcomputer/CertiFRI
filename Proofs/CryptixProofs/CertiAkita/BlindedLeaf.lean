import CryptixProofs.CertiWHIR.Qrom.WhirOracle
import CryptixProofs.CertiWHIR.Theory.WhirZk
import Cryptix.CertiWHIR.Prover.Merkle

/-!
# The unindexed WHIR leaf and node oracle addresses

A leaf is a bounded payload followed by exactly 64 salt bytes. Its
address has no index. A salt is sampled uniformly in the game. The
serialization lemma relates it to the prover's byte layout only.
The keyed salt derivation needs its own randomness argument.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Leaf

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirZk
open scoped Classical

abbrev Bytes := {bs : ByteArray // bs.size = 64}

def bytesEquiv : Bytes ≃ (Fin 64 → Fin 256) where
  toFun b i := (b.val.data[i.val]'(i.isLt.trans_eq b.property.symm)).toFin
  invFun v := ⟨⟨Array.ofFn (fun i => UInt8.ofFin (v i))⟩,by simp [ByteArray.size]⟩
  left_inv b := by
    apply Subtype.ext
    apply ByteArray.ext
    apply Array.ext
    · exact (Array.size_ofFn ..).trans b.property.symm
    · intro i h h'
      simp only [Array.getElem_ofFn,UInt8.ofFin_toFin]
  right_inv v := by
    funext i
    simp only [Array.getElem_ofFn,UInt8.toFin_ofFin]

/-- The choice of enumeration has no effect on the uniform distribution. -/
def saltDigest : Salt64 ≃ Digest64 :=
  Fintype.equivOfCardEq (card_salt64.trans card_digest64.symm)

def encode (σ : Salt64) := digest64Bytes (saltDigest σ)

theorem encode_size (σ : Salt64) : (encode σ).size = 64 := digest64Bytes_size _

theorem encode_injective : Function.Injective encode :=
  fun _ _ h => saltDigest.injective (digest64Bytes_injective h)

attribute [local irreducible] encode saltDigest

def encoded (σ : Salt64) : Bytes := ⟨encode σ,encode_size σ⟩

theorem encoded_injective : Function.Injective encoded := by
  intro σ τ h
  apply encode_injective
  have eq := congrArg (fun b : Bytes => b.val) h
  dsimp only [encoded] at eq
  exact eq

/-- Uniform sampling of the finite salt space covers every byte string
of the exact encoded length, once. -/
def codec : Salt64 ≃ Bytes := by
  letI : Fintype Bytes := Fintype.ofEquiv _ bytesEquiv.symm
  refine Equiv.ofBijective encoded
    ((Fintype.bijective_iff_injective_and_card encoded).mpr ⟨?_,?_⟩)
  · exact encoded_injective
  · rw [card_salt64,Fintype.card_congr bytesEquiv,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,show (256 : ℕ) = 2^8 from rfl,←pow_mul]

theorem codec_encode (σ : Salt64) : (codec σ).val = encode σ := rfl

theorem prover_bytes (sd : Prover.SaltDeriver) (n i : ℕ) :
    encode (saltDigest.symm (sd.deriveDigest n i)) = sd.deriveBytes n i := by
  rw [encode,saltDigest.apply_symm_apply]
  rfl

abbrev Payload := {bs : ByteArray // bs.size + 64 ≤ whirMaxHashBytes}

theorem fits (p : Payload) (σ : Salt64) : (p.val ++ encode σ).size ≤ whirMaxHashBytes := by
  rw [ByteArray.size_append,encode_size]
  exact p.property

def key (p : Payload) (σ : Salt64) : WhirQromX :=
  .hash .whirZkLeaf (BoundedBytes.ofByteArray (p.val ++ encode σ) (fits p σ))

def node (a b : Digest64) : WhirQromX := .compress .whirNode a b

theorem key_injective {p p' : Payload} {σ τ : Salt64} (eq : key p σ = key p' τ) :
    p = p' ∧ σ = τ := by
  have same := BoundedBytes.ofByteArray_injective (fits p σ) (fits p' τ)
    (WhirQromX.hash.inj eq).2
  have len := congrArg ByteArray.size same
  simp only [ByteArray.size_append,encode_size,add_left_inj] at len
  have all := congrArg (fun x : ByteArray => x.data.toList) same
  simp only [ByteArray.data_append,Array.toList_append] at all
  obtain ⟨a,b⟩ := List.append_inj all (by rw [Array.length_toList,Array.length_toList];exact len)
  exact ⟨Subtype.ext (ByteArray.ext (Array.toList_inj.mp a)),
    encode_injective (ByteArray.ext (Array.toList_inj.mp b))⟩

abbrev Oracle := WhirQromX → WhirQromY

def active (H : Oracle) := whirMerkleHasherWith (whirOracleOfDbFor 5 (fun x => some (H x))) .whirZkLeaf

theorem hash_leaf (H : Oracle) (p : Payload) (σ : Salt64) :
    (active H).hashRows #[p.val ++ encode σ] = H (key p σ) 0 :=
  whirOracleOfDbFor_hashBytes_ne_sqz (D := fun x => some (H x)) (R := 5)
    (dom := .whirZkLeaf) (by decide) (fits p σ) rfl

theorem compress (H : Oracle) (a b : Digest64) :
    (active H).compress a b = H (node a b) 0 :=
  whirOracleOfDbFor_compressPair_some (D := fun x => some (H x)) (R := 5)
    (dom := .whirNode) (l := a) (r := b) rfl

end Cryptix.CertiAkita.BlindedHop.Leaf
