import Cryptix.CertiAkita.DirectForkRecover
import Cryptix.CertiAkita.DirectForkPaths

/-!
# Synthetic CPU controls for signed fork recovery

The default run uses two blocks of one polynomial each. The independent
response constructor adds signed monomials directly with the negacyclic
wrap. Neither the production packed multiplier nor the recovery routine
generates the expected response.

An optional `--full-a` or `--full-c` runs the complete third-fold bank
on a sparse public fixture with 45 or 69 lanes and 256 positions.
Use `--full` for both. No mode reads columns or proof files.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Direct
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (F p)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open Direct.Fork (Sample)

private def ensure (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"failed {name}")

private def digest (i : Nat) : Digest64 :=
  hashWithPersonal "IX.Akita.PLane03".toUTF8
    (framed [Digest64.zero.toBytes,Fp128.le 8 i])

private abbrev Terms := List (Nat × F)

private def materialize (len : Nat) (terms : Terms) : Array F :=
  terms.foldl (fun v t => v.setIfInBounds t.1 t.2) (Array.replicate len 0)

-- Each address is a block number followed by a position and a power.
-- The signed challenge has 256 coefficients and acts by X ↦ X⁴.
private def independent {n : Nat} (m : Nat) (bank : Vector Challenge n)
    (terms : Terms) : Array F := Id.run do
  let mut out := Array.replicate (m*1024) (0 : F)
  for (addr,x) in terms do
    let c := bank[addr/1024/m]!
    let start := addr/1024%m*1024
    for i in [:256] do
      let sign := c[i]!
      if sign != 0 then
        let degree := addr%1024 + 4*i
        let dst := start + degree%1024
        let term := sign*x
        let val := if degree ≥ 1024 then out[dst]! - term else out[dst]! + term
        out := out.setIfInBounds dst val
  return out

private def fixture (bank : Vector Challenge 2) (terms : Terms) : Sample 2 1 :=
  let raw := independent 1 bank terms
  ⟨bank.get,fun _ k => raw.getD k.val 0⟩

private def checkRecovery : IO Unit := do
  let terms : Terms := [(0,3),(1,-5),(1023,-8),(1024,-1),(1025,7)]
  let expected := materialize 1026 terms
  let lanes := Vector.ofFn fun i : Fin 2 => QuadShell.draw (digest i.val)
  for c in lanes.toList do
    ensure "shell support" ((c.toList.filter QuadShell.isUnit).length == 64)
    ensure "both challenge signs" (c.toList.contains 1 && c.toList.contains (-1))
  let x := fixture lanes terms
  let pairs := Vector.ofFn fun i : Fin 2 =>
    let changed := Vector.ofFn (Fork.substitute lanes.get i (digest (i.val+2)))
    fixture changed terms
  for i in List.finRange 2 do
    let y := pairs.get i
    ensure "changed slot" (x.lanes i != y.lanes i)
    let some inv := Fork.inverse? (x.lanes i) (y.lanes i)
      | throw (IO.userError "missing checked inverse")
    let diff := Fork.delta (x.lanes i) (y.lanes i)
    ensure "unit product" (QuadProduct.multiply inv.get diff == Vector.ofFn Fork.one)
    ensure "invalid inverse" ((Fork.checked diff (Vector.replicate 256 0)).isNone)
    ensure "unchanged lane" ((Fork.recover? i x x).isNone)
  let y := pairs.get 0
  ensure "wrong changed slot" ((Fork.recover? 1 x y).isNone)
  let old := digest 0
  let masked := {old with w7 := old.w7 ^^^ 1}
  let unchanged : Sample 2 1 := ⟨Fork.substitute lanes.get 0 masked,y.output⟩
  ensure "changed digest with unchanged shell" ((Fork.recover? 0 x unchanged).isNone)
  let both := Vector.ofFn fun i : Fin 2 => QuadShell.draw (digest (i.val+2))
  ensure "off-axis change" ((Fork.recover? 0 x (fixture both terms)).isNone)
  let some t := Fork.collect? x pairs.get | throw (IO.userError "missing recovered blocks")
  ensure "recovered signed monomials" (Fork.agrees t expected)
  ensure "live prefix" (Fork.carried? 1026 8 x pairs.get == some expected)
  ensure "too small radius" ((Fork.accept 1026 7 t).isNone)
  ensure "nonzero omitted term" ((Fork.accept 1025 8 t).isNone)
  ensure "oversize prefix" ((Fork.accept 2049 8 t).isNone)
  ensure "explicit zero padding"
    (Fork.accept 2048 8 t == some (expected ++ Array.replicate 1022 0))

private def checkResponses : IO Unit := do
  let words : Array F := #[-32768,32767,-1,1,65536,-65536,0,2184,8,-8]
  let high : F := Fin.ofNat p (2^39+1)
  let wide := words ++ #[high,-high]
  let narrow := words ++ #[(-8*69905 : F),7*69905]
  let src₁ := Array.ofFn fun i : Fin (2*1024) => wide[i.val%wide.size]!
  let src₂ := Array.ofFn fun i : Fin (2*1024) => narrow[i.val%narrow.size]!
  let first := Array.ofFn fun t : Fin (2*3*1024*4) =>
    let addr := t.val/4
    let x := src₁[addr/1024/3*1024+addr%1024]!
    let digit := Gadget.balanced 32768 3 x (addr/1024%3)
    QuadSuccessor.Radix16.digit digit (t.val%4)
  let second := Array.ofFn fun t : Fin (2*5*1024) =>
    let x := src₂[t.val/1024/5*1024+t.val%1024]!
    Gadget.balanced 8 5 x (t.val/1024%5)
  let c := QuadShell.draw (digest 7)
  let x := Fork.sample₁ .a26 (fun _ => c) first
  let y := Fork.sample₂ .a26 (fun _ => c) second
  for pos in List.finRange 2 do
    for k in List.finRange 1024 do
      let idx := pos.val*1024+k.val
      ensure "three signed words" (x.output (pos.castLE (by decide)) k == src₁[idx]!)
      ensure "five signed nibbles" (y.output (pos.castLE (by decide)) k == src₂[idx]!)
  for a in [Profile.a26,.a27,.c30] do
    let raw := words ++ #[Fin.ofNat p (p/2),Fin.ofNat p (p/2+1)]
    let planes := fun b : Fin a.width => QuadMatrixCommit.digits raw 1024 a.width (b.val*a.width)
    ensure "parent reassembly" (Fork.reassemble a raw.size planes == raw)
    ensure "parent length overflow" ((Fork.reassemble a (2^a.nv+1) planes).isEmpty)

private def checkLengths (a : Profile) (width first second tail : Nat) : IO Unit := do
  ensure "physical lane count" (Tail.blocks a == width)
  ensure "first signed layout" (Fork.firstSize a == first)
  ensure "second signed layout" (Second.active a == second)
  ensure "tail layout" (Tail.active a == tail)
  ensure "last block" (second == (width-1)*256*1024+72*1024)
  ensure "active tail fits" (tail ≤ 2^Tail.variables a)

private def checkCanonical : IO Unit := do
  let main := Array.ofFn fun j : Fin 1024 => if j.val%2 = 0 then (7 : F) else -8
  let first := Vector.ofFn fun j : Fin 256 => Fin.ofNat p (31*j.val+1)
  let second := Vector.ofFn fun j : Fin 32 => -(Fin.ofNat p (17*j.val+2))
  let path : QuadSuccessor.Path 16 :=
    ⟨QuadSuccessor.Radix16.planes main 1,QuadCompress.digits 32 1024 first,
      QuadCompress.digits 16 256 second⟩
  let u := Array.replicate (Fork.imageStart .a26*256) 0 ++ QuadSuccessor.flatten path.main
  let decoded := Array.ofFn fun i : Fin 1024 => Fork.imageValue .a26 u i.val
  let bits := QuadSuccessor.flatten path.first ++ Array.replicate 32768 0 ++
    QuadSuccessor.flatten path.second
  let left := Fork.bitWords bits 0 256
  let right := Fork.bitWords bits 65536 32
  ensure "image plane reconstruction" (main == decoded)
  ensure "binary plane reconstruction" (first == left && second == right)
  ensure "canonical path" (Fork.normalPath 1 path decoded left right)
  let altered := bits.setIfInBounds 0 1
  let bad := {path with first := QuadSuccessor.load altered 0}
  ensure "positive binary coefficient"
    (!Fork.normalPath 1 bad decoded (Fork.bitWords altered 0 256) right)
  let alteredLast := bits.setIfInBounds 65536 1
  let badLast := {path with second := QuadSuccessor.load alteredLast 65536}
  ensure "positive second binary coefficient"
    (!Fork.normalPath 1 badLast decoded left (Fork.bitWords alteredLast 65536 32))
  let changed := u.setIfInBounds (Fork.imageStart .a26*256) 8
  let wrong := {path with main := QuadSuccessor.load changed (Fork.imageStart .a26*256)}
  let recomposed := Array.ofFn fun i : Fin 1024 => Fork.imageValue .a26 changed i.val
  ensure "noncanonical radix digit" (!Fork.normalPath 1 wrong recomposed left right)

private def checkMask : IO Unit := do
  let d := digest 0
  let base := QuadShell.draw d
  let unused := { d with w7 := d.w7 ^^^ 1, w4 := d.w4 ^^^ 2048 }
  let last := { d with w4 := d.w4 ^^^ 1024 }
  ensure "267-bit slot ignores unused digest bits" (QuadShell.draw unused == base)
  ensure "267-bit slot retains the high slot bit" (QuadShell.draw last != base)

private def full (a : Profile) : IO Unit := do
  let start ← IO.monoMsNow
  let n := Tail.blocks a
  let len := Second.active a
  let terms : Terms := (List.range n).map (fun b =>
    (b*256*1024+1023,if b%2 = 0 then (7 : F) else -8)) ++ [(len-1,-1)]
  let hashes := Vector.ofFn fun i : Fin n => digest i.val
  let lanes := hashes.map QuadShell.draw
  let anchor := independent 256 lanes terms
  let neighbors := Vector.ofFn fun i : Fin n =>
    let d := digest (n+i.val)
    let changed := Vector.ofFn (Fork.substitute lanes.get i d)
    (d,independent 256 changed terms)
  let some recovered := Fork.bank a hashes.get anchor neighbors.get
    | throw (IO.userError s!"{a.tag} bank rejected its synthetic responses")
  ensure "all recovered live coefficients" (recovered == materialize len terms)
  let stop ← IO.monoMsNow
  IO.println s!"{a.tag} recovered {n} blocks and {recovered.size} cells in {stop-start} ms"

def main (args : List String) : IO Unit := do
  for arg in args do
    unless ["--full-a","--full-c","--full"].contains arg do
      throw (IO.userError s!"unknown option {arg}")
  checkMask
  checkLengths .a26 45 75571200 11608064 1994752
  checkLengths .a27 45 75571200 11608064 1994752
  checkLengths .c30 69 151068672 17899520 2879488
  checkResponses
  checkCanonical
  checkRecovery
  IO.println "Synthetic fork recovery, signed layouts and canonicality checks passed."
  if args.contains "--full" || args.contains "--full-a" then full .a26
  if args.contains "--full" || args.contains "--full-c" then full .c30
