import Cryptix.CertiAkita.OuterLogUp

/-!
# Outer rational LogUp fixtures over fp128²

With β = u and u² = 7, the first tuple has fingerprint 22 + 2u.
At α = 12 the two fractions are 3 / (−10 − 2u) and −2 / (8 − 6u).
The additional pair +5 / 3, −5 / 3 cancels in the sum while multiplying
both parts of the root by nine.
-/

namespace CryptixTest.CertiAkita.OuterLogUp

open Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterLogUp

private def alpha := Ext.embed 12
private def beta := Ext.u
private def a : Entry := ⟨3,1,[Ext.embed 2,Ext.embed 3]⟩
private def b : Entry := ⟨-2,4,[Ext.embed 6]⟩
private def pos : Entry := ⟨5,9,[]⟩
private def neg : Entry := ⟨-5,9,[]⟩
private def pub := [a,b]

private def ab : Node := ⟨⟨44,-14⟩,⟨4,44⟩⟩
private def expected : Node := ⟨⟨396,-126⟩,⟨36,396⟩⟩

#guard fingerprint beta a.tag a.vals == (⟨22,2⟩ : Ext)
#guard signed (-2) == -(Ext.embed 2)
#guard signed (Int.ofNat q) == 0 && signed (-(Int.ofNat q)) == 0
#guard group alpha beta [] == emptyLeaf
#guard group alpha beta pub == ab
#guard gate2 (leaf alpha beta a) (leaf alpha beta b) beta == (⟨352,-10⟩ : Ext)
#guard gate4 (leaf alpha beta a) (leaf alpha beta b)
  (leaf alpha beta pos) (leaf alpha beta neg) beta == (⟨3168,-90⟩ : Ext)

#guard layerWidths 0 == [] && layerWidths 1 == [2]
#guard layerWidths 6 == [4,16,64] && layerWidths 7 == [2,8,32,128]

private def odd : Array (List Entry) := #[[a],[],[b],[],[pos],[],[],[neg]]
private def even : Array (List Entry) := #[[a,b],[pos,neg]] ++ Array.replicate 14 []

private def layers : Bool := Id.run do
  let some t := prove? alpha beta 3 odd | return false
  let some u := prove? alpha beta 4 even | return false
  return t.root == expected && u.root == expected &&
    t.children == #[#[ab, ⟨0, Ext.embed 9⟩], odd.map (group alpha beta)] &&
    u.children == #[#[expected,emptyLeaf,emptyLeaf,emptyLeaf], even.map (group alpha beta)]

#guard layers
#guard verify alpha beta 0 #[[]] [] 1
#guard verify alpha beta 1 #[[a],[b]] pub ab.den
#guard verify alpha beta 3 odd pub expected.den
#guard verify alpha beta 4 even pub expected.den

-- Match the verifier's public claim and exact denominator, even for
-- different groupings with equal rational sums.
#guard !verify alpha beta 3 odd pub ab.den
#guard !verify alpha beta 3 odd pub 0
#guard !verify alpha beta 3 odd [a,{b with mult := 2}] expected.den
#guard !verify alpha beta 3 odd [{a with tag := 2},b] expected.den
#guard !verify alpha beta 3 odd [{a with vals := a.vals.reverse},b] expected.den
#guard !checkRoot alpha beta pub expected.den {expected with num := 0}
#guard !checkRoot alpha beta pub 0 ⟨0,0⟩

-- Reject malformed shapes, poles in a lower layer, and zero public
-- denominators even with numerators summing to zero.
private def pole : Entry := ⟨1,12,[]⟩
#guard (prove? alpha beta 0 #[]).isNone
#guard (prove? alpha beta 4 odd).isNone
#guard (prove? alpha beta 3 (odd.push [])).isNone
#guard (prove? alpha beta 3 (odd.set! 7 [pole])).isNone
#guard (prove? alpha beta 0 #[[pole,{pole with mult := -1}]]).isNone
#guard !verify alpha beta 3 odd (pole :: pub) expected.den
#guard !verify alpha beta 3 odd ({pole with mult := Int.ofNat q} :: pub) expected.den

-- Zero integer weights are omitted only on the public side.
#guard verify alpha beta 3 odd ({pole with mult := 0} :: pub) expected.den
#guard (prove? alpha beta 0 #[[{pole with mult := 0}]]).isNone

end CryptixTest.CertiAkita.OuterLogUp
