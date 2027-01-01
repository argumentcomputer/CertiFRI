import CryptixProofs.CertiAkita.LinkDigestKey
import CryptixProofs.CertiAkita.LinkSignJoint
import Cryptix.CertiBlake2b.Proofs

/-!
# Exact sign coordinates in a digest row

The low and high sides occupy disjoint banks of 131,072 digests.
A coordinate takes two consecutive blocks. Each probe uses its own
bit, with bit zero first within each byte. The largest probe uses
byte 23 of the second block.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle

abbrev SignRow := Qrom.Chain.Row 262143

def signIndex (side : Bool) (index : Fin 65536) (block : Fin 2) : Fin 262144 :=
  ⟨(if side then 131072 else 0) + index.val*2 + block.val,by split <;> omega⟩

theorem signIndex_inj {s t : Bool} {i j : Fin 65536} {u v : Fin 2}
    (h : signIndex s i u = signIndex t j v) : s = t ∧ i = j ∧ u = v := by
  have val := congrArg Fin.val h
  cases s <;> cases t <;> simp [signIndex] at val ⊢ <;> omega

abbrev Bit := Fin 64 × Fin 8

def unpackBits (d : Digest64) (ij : Bit) : Bool :=
  (d.toBytes[ij.1.val]?.getD 0).toNat.testBit ij.2.val

attribute [local irreducible] Digest64.toBytes

theorem unpackBits_injective : Function.Injective unpackBits := by
  intro a b eq
  apply Digest64.toBytes_injective
  apply ByteArray.ext_getElem (a.toBytes_size.trans b.toBytes_size.symm)
  intro i hi hj
  apply UInt8.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  have bit := congrFun eq (⟨i,hi.trans_eq a.toBytes_size⟩,⟨j,bound⟩)
  simp only [unpackBits,getElem?_pos a.toBytes i hi,getElem?_pos b.toBytes i hj,
    Option.getD_some] at bit
  exact bit

theorem unpackBits_balanced : Balanced unpackBits := by
  apply Balanced.of_bijective
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨unpackBits_injective,?_⟩
  rw [Qrom.digest_card,Fintype.card_fun,Fintype.card_bool]
  simp only [Bit,Fintype.card_prod,Fintype.card_fin]

def block (k : Fin 704) : Fin 2 := ⟨k.val/512,by omega⟩

def within (k : Fin 704) : Bit :=
  (⟨k.val/8%64,by omega⟩,⟨k.val%8,by omega⟩)

theorem probe_inj {k l : Fin 704} (h : block k = block l) (e : within k = within l) :
    k = l := by
  have b := congrArg Fin.val h
  have i := congrArg (fun p : Bit => p.1.val) e
  have j := congrArg (fun p : Bit => p.2.val) e
  simp only [block,within] at b i j
  exact Fin.ext (by omega)

def signAt (v : SignRow) (side : Bool) (i : Fin 65536) (k : Fin 704) : Bool :=
  unpackBits (v (signIndex side i (block k))) (within k)

def signs {n : ℕ} (size : n ≤ 65536) (v : SignRow) : LinkSign.Signs (Fin n) (Fin n) :=
  fun k => (fun i => signAt v false (Fin.castLE size i) k,
    fun i => signAt v true (Fin.castLE size i) k)

end Cryptix.CertiAkita.LinkCoin
