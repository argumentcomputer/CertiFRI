import Cryptix.CertiAkita.ShellPathBytes
import Lean

/-!
# Two balanced repackings and a terminal public shell comparison

This CPU fixture exercises the physical parent and child hashes and
the packed arithmetic at dimensions 256, 512 and 1024. The tables are
public test data. It makes no claim about a private PCS opening.
-/

namespace CryptixTest.CertiAkita.ShellPathCases

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow Fp128 Fp128.UnitShell
open ShellMessageMatrix (Batch Family)
open Cryptix.CertiBlake2b (Digest64)

private def plan := Plan.two .d256 .d512 .d1024
private def cap := 256
private abbrev Label := ShellMessage.Message plan cap
private def codec := ShellMessage.bounded plan cap
private def expected : OuterAir.Paired.Public.Statement :=
  ⟨⟨1,3,5,7,9,11,13,15⟩, Vector.ofFn fun i => Fin.ofNat q (2*i.val+1)⟩

private def step : ShellRepack.Step := ⟨2^31,4,2,1,1⟩

private def source (alter : Bool) : Batch .d256 :=
  let data (change : Bool) := Vector.ofFn fun i : Fin 2 => Vector.ofFn fun _ : Fin 1 =>
    Vector.ofFn fun k : Fin 256 =>
      let n := 256*i.val+k.val+1
      Fin.ofNat q (0x9e3779b97f4a7c15bb67ae8584caa73b * n^2 + if change && n = 512 then 1 else 0)
  ⟨2,1,1,by decide,by decide,data false,data alter⟩

private structure Fixed where
  root : Batch .d256
  middle : Batch .d512
  terminal : Batch .d1024

private def physical {u : Profile} (m : Label) (t : Batch u) : Recover.Digests t.count :=
  let parent := ShellMessage.link plan codec m
  Vector.ofFn fun j => Shallow.blake plan (m.1,Fin.castLE t.fits j,parent)

/-- Prepare the public inputs once, before calling the verifier. -/
private def prepare (x y : Label) (root : Batch .d256) : Option Fixed := do
  let middle ← ShellRepack.generate? .d512 step root (physical x root)
  let terminal ← ShellRepack.generate? .d1024 step middle (physical y middle)
  return ⟨root,middle,terminal⟩

private def Fixed.level (s : Fixed) : (i : ShellMessage.Level plan) → Batch (plan.levels.get i)
  | ⟨0,_⟩ => s.root
  | ⟨1,_⟩ => s.middle
  | ⟨2,_⟩ => s.terminal
  | ⟨n+3,h⟩ => by have : n+3 < 3 := h; omega

/-- The high bit of the first prefix byte selects a precomputed table.
No hashing or table generation occurs in the resolver. -/
private def tables (normal alternate : Fixed) : Family plan codec := fun m =>
  let tag := m.2.2.bytes[0]?.getD 0
  (if tag < 128 then normal else alternate).level m.1

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"shell path failed at {name}")

private def frame (i : ShellMessage.Level plan) (payload : ByteArray) : IO Label := do
  let some m := ShellMessage.message? plan cap i expected payload
    | throw (IO.userError "invalid path message")
  return m

private def digest (bs : ByteArray) := (Cryptix.CertiBlake2b.hash bs).toHex

private def hashes (t : Family plan codec) (m : Label) : ByteArray :=
  let ds := ShellPath.draws plan codec t m (ShellMessage.concrete plan codec)
  ds.toArray.foldl (fun bs d => bs ++ d.toBytes) (ShellMessage.link plan codec m).toBytes

private def output {u : Profile} (m : Label) (t : Batch u) : ByteArray :=
  let f := Recover.fold u t.stride (physical m t) t.lhs
  f.flatten.toArray.foldl (fun bs x => bs ++ le 16 x.val) ByteArray.empty

private def recodes {u v : Profile} (m : Label) (t : Batch u) (next : Batch v) : Bool :=
  let f := Recover.fold u t.stride (physical m t) t.lhs
  let digits := Bind.encode step.radius step.depth f
  Bind.decode step.radius step.depth digits == f &&
    digits.flatten.toArray == (ShellRepack.stream next.lhs).toArray

/-- Reference digests from Python hashlib.blake2b, math.comb colex
unranking, ordinary negacyclic convolution, and balanced radix 2^32.
Hash every folded coefficient as a 16-byte little-endian residue. -/
private def known (x y z : Label) (wire : ByteArray) (good bad : Fixed) : IO Unit := do
  let t := tables good bad
  require "frames" (wire.size == 1419 && digest wire ==
    "2547e1f37274720058c743d49b9796a239cb9ee7593b541b73b914826d7a1ca6" ++
    "7d877cd28679cf4b7113a91037ca60177662d53c4dfa2ff4a3f3b60fe6043a60")
  let stream := hashes t x ++ hashes t y ++ hashes t z
  require "three parents and six children" (stream.size == 576 && digest stream ==
    "563026fae6e44b6a130597c29698d4924cb204cf86fe39dd8bdb05a05ef7d154" ++
    "35baad97e446455440b6aa7483fa28ca6f269462fc16b2cad00282c669a673f6")
  let folds := output x good.root ++ output y good.middle ++ output z good.terminal
  require "all three folded outputs" (folds.size == 28672 && digest folds ==
    "2f64f8dcc4e2e2affa6fee4f08ccb4ec88bbd9c0cec6daba7a6c736a8eb5d840" ++
    "6c72f7b10de9cdfa415714b174cb71f3ab833a2f0ff6738bbc7aab47658df572")
  require "first balanced recoding" (recodes x good.root good.middle)
  require "second balanced recoding" (recodes y good.middle good.terminal)

private def flip (wire : ByteArray) (i : Nat) (mask : UInt8 := 1) :=
  wire.set! i (wire[i]! ^^^ mask)

private def checks (x y z : Label) (wire : ByteArray) (good bad : Fixed) : IO Unit := do
  let t := tables good bad
  let verify := ShellPath.verify plan cap expected t (fun _ => step)
  let read := ShellFrames.read? plan cap expected
  let some ms := read wire | throw (IO.userError "valid path failed to parse")
  require "canonical path" (ShellFrames.encode plan cap ms == wire &&
    ms.map (fun m => m.2.2.bytes.size) == [3,256,2])
  require "positive path" (verify wire)

  -- Alter only the last source coefficient and regenerate both successors.
  -- Each edge checks out, so rejection must come from the terminal.
  require "unequal sources" (bad.root.lhs != bad.root.rhs)
  require "first negative link"
    (ShellRepack.link step bad.root (physical x bad.root) bad.middle)
  require "second negative link"
    (ShellRepack.link step bad.middle (physical y bad.middle) bad.terminal)
  require "unequal terminal folds"
    (!ShellMessageMatrix.Bytes.equal bad.terminal (physical z bad.terminal))
  require "negative path" (!ShellPath.verify plan cap expected (tables bad good) (fun _ => step) wire)

  let run := ShellPath.replay plan codec t (ShellPath.repack plan cap t (fun _ => step))
  let actual := ShellMessage.concrete plan codec
  let changed := fun k : ShellMessage.Scalar plan Label =>
    let d := actual k
    match k with
    | (.inr (l,_),j) => if l.val == 1 && j.val == 1 then {d with w0 := d.w0 ^^^ 1} else d
    | _ => d
  require "changed middle child" (!run changed ms)
  let wrong := {step with radius := step.radius+1}
  require "valid but different balanced alphabet" (wrong.check &&
    !ShellPath.verify plan cap expected t (fun _ => wrong) wire)
  for (label,invalid) in [("short radix", {step with radius := 2^30}),
      ("wrong shape", {step with count := 1})] do
    require label (!ShellPath.verify plan cap expected t (fun _ => invalid) wire)

  -- The first two prefix changes leave the resolver's selector intact.
  -- The third switches the terminal to the other fixed table.
  let mid := (ShellFrames.frame plan cap x).size
  let last := mid + (ShellFrames.frame plan cap y).size
  let payload := ShellFrames.width cap + 384
  for (label,badWire) in [("root",flip wire (mid-1)), ("middle",flip wire (last-1)),
      ("terminal",flip wire (last+payload) 128)] do
    require s!"well-framed {label} prefix mutation" ((read badWire).isSome && !verify badWire)
  let cell := mid + ShellFrames.width cap + 64 + 64
  let noncanonical := wire.extract 0 cell ++ le 16 q ++ wire.extract (cell+16) wire.size
  for (label,malformed) in [("truncated",wire.extract 0 (wire.size-1)), ("trailing",wire.push 0),
      ("long prefix",flip wire mid), ("wrong lane",flip wire (ShellFrames.width cap + 48)),
      ("wrong scope",flip wire (last + ShellFrames.width cap + 64)), ("modulus",noncanonical),
      ("swapped",ShellFrames.encode plan cap [y,x,z]),
      ("missing terminal",ShellFrames.encode plan cap [x,y])] do
    require s!"invalid frame ({label})" ((read malformed).isNone && !verify malformed)

private def check : IO Unit := do
  let x ← frame ⟨0,by decide⟩ ⟨#[0x11,0,0x22]⟩
  let y ← frame ⟨1,by decide⟩ ⟨Array.ofFn fun i : Fin 256 => i.val.toUInt8⟩
  let z ← frame ⟨2,by decide⟩ ⟨#[0x33,0]⟩
  let wire := ShellFrames.encode plan cap [x,y,z]
  let some good := prepare x y (source false) | throw (IO.userError "positive tables")
  let some bad := prepare x y (source true) | throw (IO.userError "negative tables")
  known x y z wire good bad
  checks x y z wire good bad

run_cmd check

end CryptixTest.CertiAkita.ShellPathCases
