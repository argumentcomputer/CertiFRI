import Cryptix.CertiAkita.AirLeaf

/-!
# Row-first packing and the 26-column bus boundary
-/

namespace CryptixTest.CertiAkita.AirLeaf

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterLogUp (Node group emptyLeaf)

private def table : Trace := fun j i => ⟨Fin.ofNat q (j+1), Fin.ofNat q i⟩
private def ctx : OuterGkr.Context := ⟨.zero,Ext.embed 42,Ext.u,[]⟩

private def direct (z col : List Ext) : Node :=
  let entries := (groups z.length table).map (group ctx.alpha ctx.beta)
  OuterGkr.evaluate (z ++ col) (OuterGkr.lookup entries)

-- Four rows per column. Slot 25 ends at address 103, and 26 starts at 104.
#guard (groups 2 table).size == 128
#guard decide ((groups 2 table)[103]? = some [⟨1,16,[⟨26,3⟩]⟩])
#guard decide ((groups 2 table)[104]? = some [])
#guard decide (direct [0,1] [1,0,0,1,1] =
  group ctx.alpha ctx.beta [⟨1,16,[⟨26,2⟩]⟩])
#guard direct [0,1] [0,1,0,1,1] == emptyLeaf

private def col : List Ext := [Ext.u, ⟨1,2⟩, 0, ⟨4,1⟩, ⟨3,5⟩]
private def z : List Ext := [⟨7,3⟩,Ext.u]

#guard direct [] col == leaf ctx col (row [] table)
#guard direct z col == leaf ctx col (row z table)
#guard leaf ctx col (row z table) ==
  leaf ctx col (fun j => if j < 26 then row z table j else Ext.embed 99)
#guard leaf ctx col (row z table) == OuterGkr.foldPair (⟨7,3⟩ : Ext)
  (leaf ctx col (row [0, Ext.u] table)) (leaf ctx col (row [1, Ext.u] table))

end CryptixTest.CertiAkita.AirLeaf
