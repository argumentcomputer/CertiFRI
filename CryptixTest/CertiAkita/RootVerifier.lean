import Cryptix.CertiAkita.RootProver

/-!
# A nonzero public root certificate with 273 slots

Use two source blocks with the eight entries 1 through 8. Only the
last four slots supply usable sign flips, in two disjoint pairs.
The deterministic oracle functions serve as reproducible test data.
-/

namespace CryptixTest.CertiAkita.RootVerifier

open Cryptix.CertiAkita Cryptix.CertiAkita.RootBatch

def p : Params 13 :=
  ⟨fun i => if i = 0 then 1 else if i = 2 then 5 else 0, 1, 2, 4, 6⟩

def r : Point 13 := ⟨2,3,[4]⟩

def f (i : Nat) : Fin 13 := if i < 8 then Fin.ofNat 13 (i+1) else 0

def o : Oracle 13 Unit where
  start _ _ _ _ := (fun _ => ⟨1,0⟩, ())
  bindImages _ _ := ((5, List.replicate (p.tail+2) 2, [3,4,5,6]), ())
  range _ _ := (7, ())
  combine _ _ := ((8,9), ())
  fused _ _ := (1, ())
  finish _ _ _ _ := fun _ => ⟨1,0⟩
  valid _ := true
  tries := 2

def cap := 4
abbrev k := 273

/-- Nonce zero ends with (1,X), (−1,X), (X,1), (X,−1).
The other nonce uses (X,X) throughout, so it cannot replay these answers. -/
def G : Draw p o.tries k := fun x =>
  if nonce p x.1 != 0 then (0,10) else
  match x.2.val with
  | 269 => (0,8)
  | 270 => (0,9)
  | 271 => (0,2)
  | 272 => (0,6)
  | _ => (0,10)

def packet : ByteArray := (prove? p o f r cap k G).getD .empty

private def cm := p.commit f
private def v := Params.value f r
private def base := RootPacket.prefix p o.tries packet

private def disjoint (b : Base p) : Bool :=
  let _ : NeZero p.count := ⟨by decide⟩
  let cs := coins p o cm r v k G b
  let reps : List (Fin k) := [0,269,270,271,272]
  let same := fun x y : FoldExtract.Challenge p =>
    (List.finRange p.count).all fun i => x i == y i
  let flips := fun i a b => same (FoldExtract.change p (cs a) i) (cs b)
  (List.finRange k).all (fun a => reps.any fun u => same (cs a) (cs u)) &&
  flips 0 269 270 && flips 1 271 272 &&
  reps.all (fun a => !(reps.any (flips 0 a) && reps.any (flips 1 a)))

private def endToEnd : Bool := Id.run do
  let some original := Wire.openBytes? p o f r | return false
  let some (b,_) := read? p o cm r v cap k packet | return false
  unless disjoint b do return false
  let some res := extract? p o cm r v cap k G packet | return false
  let src := res.source
  let images := fun i => R.dot p.width (R.pair p.setup) (src.block i)
  let partials := fun i => Source.project p.n r.pos (src.block i)
  return verifyPacket p o cm r v cap k G packet &&
    verifyCovered p o cm r v cap k G packet &&
    base == original && original.size == 172 && packet.size == 4 + original.size + 273*8 &&
    (List.range 8).map (fun i => (src.table i).val) == [1,2,3,4,5,6,7,8] &&
    Params.value src.table r == v && p.payload images == cm &&
    p.payload partials == res.original.proof.opening &&
    res.original.proof.opening == p.opening f r &&
    (List.finRange p.count).all fun i =>
      (List.finRange p.width).all fun j => src.source i j == Source.block p.n f i.val j.val

private def rejects : Bool := Id.run do
  let check := verifyPacket p o cm r v cap k G
  let start := 4 + base.size
  let mutate (i : Nat) := packet.set! i ((packet[i]! + 1) % 13)
  let last := packet.size - 1
  return !(check (packet.set! 0 0)) && !(check (packet.set! 4 1)) && !(check (packet.set! 4 2)) &&
    !(check (packet.set! start 13)) && !(check (packet.extract 0 last)) &&
    !(check (packet.push 0)) && !(check base) &&
    !(check (mutate start)) && !(check (mutate last)) &&
    (extract? p o cm r v cap k G (mutate last)).isNone &&
    !(verifyPacket p o cm r (v+1) cap k G packet) &&
    !(verifyPacket p o (cm + ⟨1,0⟩) r v cap k G packet) &&
    (augment? p o f r (cap-1) k G base).isNone

-- A correct response at every slot need not provide a flip at either coordinate.
private def incomplete : Bool := Id.run do
  let constant : Draw p o.tries k := fun _ => (0,10)
  let response := FoldExtract.response p f (challenge p (0,10))
  let repeated := RootPacket.header ++ (base ++ RootPacket.extraBytes p k (fun _ => response))
  return verifyPacket p o cm r v cap k constant repeated &&
    (extract? p o cm r v cap k constant repeated).isNone &&
    !(verifyCovered p o cm r v cap k constant repeated) &&
    !(verifyPacket p o cm r v cap k constant packet)

#guard endToEnd && rejects && incomplete

end CryptixTest.CertiAkita.RootVerifier
