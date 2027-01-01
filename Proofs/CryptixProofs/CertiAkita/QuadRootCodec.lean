import Cryptix.CertiAkita.QuadRoot
import CryptixProofs.CertiAkita.QuadMatrixCommitBinding
import CryptixProofs.CertiAkita.LinkCoinCallsBlocks

/-!
# Canonical two-stage commitment and its exact digest address

The two profiles have different fixed descriptors. Address equality
determines the descriptor, the full context and every field element
of the committed image. This makes no injectivity claim about the hash.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadRoot

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size encodeRow_at)

theorem descriptor_size (a : Profile) : (descriptor a).size = 288 := by
  cases a <;> decide +kernel

theorem descriptor_injective : Function.Injective descriptor := by
  intro a b h
  have ne : descriptor .nv30 ≠ descriptor .nv32 := by decide +kernel
  cases a <;> cases b
  · rfl
  · exact False.elim (ne h)
  · exact False.elim (ne h.symm)
  · rfl

theorem payload_size (k : Key) : (payload (parts k)).size = 848 := by
  change (put (put (put .empty k.ctx) (descriptor k.profile)) (encodeRow k.row)).size = _
  rw [put_size,put_size,put_size,k.size,descriptor_size,encodeRow_size,ByteArray.size_empty]

def address (k : Key) : Space :=
  ⟨tag.toUTF8,payload (parts k),rfl,by rw [payload_size]; decide⟩

theorem root_tag (k : Key) : (address k).personal = tag.toUTF8 := rfl

theorem root_blocks (k : Key) : LinkCoin.Calls.blocks (address k) = 7 := by
  change ((payload (parts k)).size - 1) / 128 + 1 = _
  rw [payload_size]

theorem address_injective : Function.Injective address := by
  rintro ⟨a,ctx,x,sz⟩ ⟨b,ctx',y,sz'⟩ eq
  have e := congrArg Space.message eq
  change put (put (put .empty ctx) (descriptor a)) (encodeRow x) =
    put (put (put .empty ctx') (descriptor b)) (encodeRow y) at e
  obtain ⟨head,row⟩ := put_inj e (.inr (by rw [encodeRow_size,encodeRow_size]))
  obtain ⟨body,profile⟩ := put_inj head (.inr (by rw [descriptor_size,descriptor_size]))
  obtain ⟨_,same⟩ := put_inj body (.inl rfl)
  have r := QuadMatrixCommit.encodeRow_injective row
  have p := descriptor_injective profile
  subst ctx' b y
  rfl

def oracle (H : Hash) (k : Key) := toP3Digest (H (address k))

theorem oracle_blake : oracle blake = hash := by
  funext k
  change toP3Digest (LinkDigest.concrete (tag.toUTF8,payload (parts k))) = _
  rw [LinkDigest.concrete_eq]
  exact toP3Digest_ofP3Digest _

theorem select_iff (l : ℕ) (a : Profile) :
    select? l = some a ↔ l = QuadWire.size a.nv + 32 := by
  cases a
  · change select? l = some .nv30 ↔ l = 19984
    unfold select?
    split <;> simp_all
  · change select? l = some .nv32 ↔ l = 20120
    unfold select?
    split
    · rename_i h
      rw [h]
      decide
    · split <;> simp_all

attribute [local irreducible] encodeRow Fp128.readBounded?

theorem parse_iff (cm : ByteArray) (row : Row) :
    parse? cm = some row ↔ cm = encodeRow row := by
  constructor
  · intro read
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,ok,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj last
    unfold guard at ok
    split at ok
    · symm; assumption
    · contradiction
  · rintro rfl
    have eq : (Vector.ofFn fun i : Fin 16 =>
        (Fp128.readBounded? QuadField.p (encodeRow row) (16*i.val)).getD 0) = row := by
      apply Vector.ext
      intro i hi
      have read := (QuadField.limb_iff ..).mpr (encodeRow_at row ⟨i,hi⟩)
      rw [Vector.getElem_ofFn,read,Option.getD_some]
      rfl
    have sz : (encodeRow row).size = 256 := encodeRow_size _
    simp only [parse?,guard,ite_eq_left sz,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      eq,ite_true]

end Cryptix.CertiAkita.QuadRoot
