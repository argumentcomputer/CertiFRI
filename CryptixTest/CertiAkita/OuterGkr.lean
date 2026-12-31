import Cryptix.CertiAkita.OuterGkrProver

/-!
# Transparent GKR transcript checks

The three-bit fixture has a binary root followed by a four-way layer
with one degree-five sum-check round. It uses the signed public entries
of the rational-tree fixture. The saved proof avoids nonce search at
build time. The one- and two-bit tests run the dense prover directly.
-/

namespace CryptixTest.CertiAkita.OuterGkr

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterLogUp
open Cryptix.CertiAkita.OuterGkr
open Cryptix.CertiBlake2b (Digest64)

private def a : Entry := ⟨3,1,[Ext.embed 2,Ext.embed 3]⟩
private def b : Entry := ⟨-2,4,[Ext.embed 6]⟩
private def pos : Entry := ⟨5,9,[]⟩
private def neg : Entry := ⟨-5,9,[]⟩
private def ctx : Context := ⟨.zero, Ext.embed 12, Ext.u, [a,b]⟩
private def groups : Array (List Entry) := #[[a],[],[b],[],[pos],[],[],[neg]]

private def checkLeaf (xs : Array (List Entry)) (s : State) : Bool :=
  let table := xs.map (group ctx.alpha ctx.beta)
  decide (table.size = 2^s.point.length ∧ s.node = evaluate s.point (lookup table))

private def simple (bits : Nat) (xs : Array (List Entry)) : Bool := Id.run do
  let some (proof,out) := OuterGkr.prove? ctx bits 0 xs | return false
  return proof.size == byteSize bits && out.point.length == bits &&
    replay? ctx bits proof == some out && OuterGkr.verify ctx bits proof (checkLeaf xs)

#guard simple 0 #[[a,b]]
#guard simple 1 #[[a],[b]]
#guard simple 2 #[[a],[b],[pos],[neg]]
#guard (OuterGkr.prove? ctx 3 0 groups).isNone
#guard (OuterGkr.prove? ctx 1 0 #[[a],[]]).isNone

-- Generated once by OuterGkr.prove? ctx 3 340 groups.
private def fixture : ByteArray :=
  Ext.encodeList [⟨36,396⟩,⟨44,-14⟩,0,⟨4,44⟩,Ext.embed 9] ++
  Ext.encodeList [
    ⟨315479460940919330820840571808845909129,328959496852870360174606005812917922641⟩,
    ⟨83907535682649420493950022281747508157,59237752418684930644732278896559304698⟩,
    ⟨20160602989273655312145144699534650472,294444968362492296148572729252075503784⟩,
    ⟨221969836593414435945909728409769353940,8848422157053447873476952369205627236⟩,
    0] ++ le 4 339 ++
  Ext.encodeList [
    ⟨99077898839475844667276684706452481943,248235401475034806745874410199470566157⟩,0,
    ⟨99077898839475844667276684706452481938,248235401475034806745874410199470566157⟩,
    ⟨92587619822248851795182895663856295151,230117413614759141793750493076292334610⟩,
    ⟨339959951256205856778171677408310095693,181337357282979002930274617568067411954⟩,1,
    ⟨102217648144426996840649713696473202501,279115708658151869049706136996179214267⟩,
    ⟨99077898839475844667276684706452481941,248235401475034806745874410199470566157⟩]

private def expected : State :=
  ⟨⟨4486660298851353500,9553182385273551844,14340525443785826738,1852174356763786938,
     17101456889161260667,12993631903476160250,9507058731438020228,2266453344136977775⟩,
    [⟨127712751038619043832012423253998635330,122552705437281589106463787101737188567⟩,
     ⟨176225110550611370965865464223821333404,34166586339109187481882349469923418546⟩,
     ⟨49538949419737922333638342353226240970,294258884197986635104624508814729033079⟩],
    ⟨⟨39513778281259702693248306345474944593,305107562741545763076957387384448965098⟩,
      ⟨90200781799187045913130182351170263452,89314786933818498861095476100178477850⟩⟩⟩

#guard fixture.size == 580 && byteSize 3 == 580
#guard replay? ctx 3 fixture == some expected
#guard OuterGkr.verify ctx 3 fixture (checkLeaf groups)
#guard !OuterGkr.verify ctx 3 fixture (checkLeaf (groups.set! 0 []))

-- Recompute the entire saved degree-five message with its original
-- nonce, without repeating the search during every build.
private def sameRound : Bool := Id.run do
  let some start := start? ctx 3 ⟨36,396⟩ | return false
  let some s := layer? .two 0 start (fixture.extract 32 160) | return false
  let some lam := draw? (mixLink .four s) | return false
  let f := lookup (groups.map (group ctx.alpha ctx.beta))
  let msg := fastMessage .four 1 s.point lam f [] (mix lam s.node)
  return msg.encode (le 4 339) == fixture.extract 160 324

#guard sameRound

-- Exercise every partial length, with zero/one and non-Boolean inputs
-- on both sides of the interpolation node.
private def sameMessages (fan : Fan) : Bool :=
  let point : List Ext := [Ext.u,⟨3,1⟩,0,1]
  let table := Array.ofFn (n := 2^(point.length+fan.bits)) fun i =>
    (⟨⟨Fin.ofNat q (7*i.val+1),1⟩,⟨3,Fin.ofNat q i.val⟩⟩ : Node)
  let f := lookup table
  let fast := fastMessage fan point.length point Ext.u f
  let dense := OuterRound.denseMessage fan.stage point.length (summand fan point Ext.u f)
  [[], [Ext.u], [1,0], [0,1,Ext.u], [⟨4,5⟩,⟨2,1⟩,⟨0,7⟩]].all fun pre =>
    decide (fast pre 1 = dense pre 1)

#guard sameMessages .two
#guard sameMessages .four

private def rejects (bs : ByteArray) : Bool := (replay? ctx 3 bs).isNone
private def flip (i : Nat) := fixture.set! i (fixture[i]! ^^^ 1)

-- Root denominator, binary children, chain polynomial, nonce, and four-way children.
#guard [0,32,128,160,320,324,579].all (fun i => rejects (flip i))
#guard rejects (fixture.extract 0 579) && rejects (fixture.push 0)
#guard rejects ((Ext.encode 0) ++ fixture.extract 32 580)
#guard rejects (fixture.extract 0 324 ++ le 16 q ++ fixture.extract 340 580)
#guard (replay? ctx 2 fixture).isNone && (replay? ctx 258 fixture).isNone
#guard (replay? {ctx with anchor := { Digest64.zero with w0 := 1 }} 3 fixture).isNone
#guard (replay? {ctx with alpha := Ext.embed 13} 3 fixture).isNone
#guard (replay? {ctx with publicEntries := [a]} 3 fixture).isNone
-- Reordering the bus preserves the rational sum but changes the transcript.
#guard (replay? {ctx with publicEntries := [b,a]} 3 fixture).isNone

private def limit : Digest64 :=
  ⟨0xffffffff95dc7fe1,0xffffffffffffffff,0,0,0,0,0,0⟩
#guard (draw? limit).isNone
#guard (draw? ⟨0,0,limit.w0,limit.w1,0,0,0,0⟩).isNone
#guard draw? {limit with w0 := limit.w0 - 1} == some (Ext.embed (-1))

end CryptixTest.CertiAkita.OuterGkr
