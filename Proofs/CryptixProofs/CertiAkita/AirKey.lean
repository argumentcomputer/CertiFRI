import Cryptix.CertiAkita.AirKeyCodec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Finite domain for the outer AIR oracle

The first 16 bytes identify the personalization. Keep the total length
alongside the zero-padded vector so trailing zero bytes are unambiguous.
This embedding is used only in the finite random-oracle model.
-/

namespace Cryptix.CertiAkita.OuterAir

variable {n : ℕ}

private def Key.framed (k : Key n) : ByteArray := k.domain ++ k.input

private theorem Key.framed_bound (k : Key n) : k.framed.size ≤ 16 + maxSize n := by
  rw [framed, ByteArray.size_append, domain_size]
  exact Nat.add_le_add_left k.input_bound _

private def Key.index (k : Key n) :
    Fin (16 + maxSize n + 1) × (Fin (16 + maxSize n) → Fin 256) :=
  (⟨k.framed.size, Nat.lt_succ_of_le k.framed_bound⟩,
    fun i => (k.framed[i.val]?.getD 0).toFin)

private theorem Key.index_injective : Function.Injective (index (n := n)) := by
  intro x y h
  obtain ⟨len,bytes⟩ := Prod.mk.inj h
  apply Key.framed_injective
  change x.framed = y.framed
  apply ByteArray.ext_getElem (congrArg Fin.val len)
  intro i hi hj
  have bound := Nat.lt_of_lt_of_le hi x.framed_bound
  have same := congrArg UInt8.ofFin (congrFun bytes ⟨i,bound⟩)
  simp only [getElem?_pos x.framed i hi, getElem?_pos y.framed i hj, Option.getD_some,
    UInt8.ofFin_toFin] at same
  exact same

noncomputable instance Key.finite (n : ℕ) : Fintype (Key n) :=
  Fintype.ofInjective Key.index Key.index_injective

end Cryptix.CertiAkita.OuterAir
