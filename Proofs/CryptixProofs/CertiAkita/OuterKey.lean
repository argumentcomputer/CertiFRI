import Cryptix.CertiAkita.OuterKeyCodec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Finite domain for the V2 GKR oracle

Embed each framed key into a length and a zero-padded byte vector.
Keeping the length distinguishes an actual trailing zero from padding.
The argument never enumerates the domain or assumes hash injectivity.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

private def Key.index (k : Key) : Fin (maxSize + 1) × (Fin maxSize → Fin 256) :=
  (⟨k.input.size, Nat.lt_succ_of_le k.input_bound⟩, fun i =>
    (k.input[i.val]?.getD 0).toFin)

private theorem Key.index_injective : Function.Injective index := by
  intro x y h
  obtain ⟨len,bytes⟩ := Prod.mk.inj h
  apply Key.input_injective
  apply ByteArray.ext_getElem (congrArg Fin.val len)
  intro i hi hj
  have bound := Nat.lt_of_lt_of_le hi x.input_bound
  have same := congrArg UInt8.ofFin (congrFun bytes ⟨i,bound⟩)
  simp only [getElem?_pos x.input i hi, getElem?_pos y.input i hj,
    Option.getD_some, UInt8.ofFin_toFin] at same
  exact same

noncomputable instance Key.finite : Fintype Key :=
  Fintype.ofInjective Key.index Key.index_injective

end Cryptix.CertiAkita.OuterGkr.V2
