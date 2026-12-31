import Cryptix.CertiAkita.OuterV2Fast
import Cryptix.CertiAkita.OuterV2Cost
import CryptixTest.CertiAkita.OuterV2

/-! Incremental evaluator and exact resource regressions. -/

namespace CryptixTest.CertiAkita.OuterV2Cache

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterLogUp
open Cryptix.CertiAkita.OuterGkr OuterV2

private def table := groups.map (group ctx.alpha ctx.beta)

private def same (fan : Fan) (r : Ext) (xs : List Ext) : Bool :=
  let input := V2.Cache.shrink fan table r
  input.size == 16 && atChildren fan xs (lookup input) ==
    atChildren fan (r :: xs) (lookup table)

#guard [Fan.two, .four].all fun fan =>
  [0,1,Ext.u,⟨-1,23⟩].all fun r =>
    [[],[1],[Ext.u,0],[1,1,1],[1,1,1,1,1]].all (same fan r)

/-- After two successive materializations the next message is identical
to direct evaluation on the original table, including non-Boolean points. -/
private def steps : Bool :=
  let l : V2.Layer := ⟨.four,3,0,ctx.anchor,[1,Ext.u,0],by decide,by decide,rfl⟩
  let xs := V2.Cache.shrink .four (V2.Cache.shrink .four table Ext.u) ⟨7,8⟩
  let past := [Ext.u,Ext.mk 7 8]
  V2.Cache.message l 1 xs past == fastMessage .four 3 l.point 1 (lookup table) past 0

#guard steps
#guard (V2.Cache.prove? ctx 5 0 groups).isNone
#guard (V2.Cache.prove? ctx 4 1 groups).isNone
#guard (V2.Cache.prove? ctx 0 0 #[[a,b]]) == V2.prove? ctx 0 0 #[[a,b]]
#guard (V2.Cost.schedule 5).length == 12 && V2.Cost.compressions 5 == 46
#guard V2.queries 24 == 168 && V2.byteSize 24 == 24896
#guard V2.byteSize 24 - OuterGkr.byteSize 24 == 144

end CryptixTest.CertiAkita.OuterV2Cache
