import Cryptix.CertiAkita.QuadSuccessorSum

/-!
# Public replay and radix-16 arithmetic regression

This tool recovers the key and claim from the fixture for differential
testing. Use the pinned Ix statement for a trusted statement check.
-/

set_option autoImplicit false
open Cryptix.CertiAkita
open QuadSuccessor (dimension)
open QuadSuccessor.Radix16
open QuadField (p F)
open Cryptix.CertiFRI.P3 (Digest64)

private def fixture : IO Unit := do
  let some s := QuadSetup.derive? 32768 | throw (IO.userError "setup failed")
  let upper := ((2^128 - 1) / 15) * 7
  let edges : Array Nat := #[0,1,7,8,upper-1,upper,upper+1,p/2,p/2+1,p-2,p-1]
  let v := Array.ofFn fun i : Fin 512 =>
    Fin.ofNat p (edges.getD (min i.val (511-i.val)) 0)
  let r := outer s v 1
  let data := QuadProduct.encodeRow r ++ QuadProduct.encodeRow (QuadCompress.compress s r)
  unless (Cryptix.CertiBlake2b.hash data).toHex == ("46af93b36f643ec532c8d945ded6aab4b5839a4048a5d8f709f904d928dbb0dd" ++
      "6c10188a96c76f341f7c0c5162bd50be20bab42e2a3208f2eda8b82d70210f1c") do
    throw (IO.userError "radix-16 outer image differs from Rust")
  IO.println "4096-byte outer row and both compression layers matched Rust"

private def changed (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

private def check (dir : System.FilePath) (expected : String) (pending : Option String) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (dir / name)
  let ctx ← read "context.bin"
  let b : QuadRoot.Packet := ⟨ctx,← read "commitment.bin",← read "air.bin",← read "tail.bin"⟩
  let x ← read "range16.bin"
  let some key := Digest64.ofBytes? (ctx.extract 32 96) | throw (IO.userError "missing key")
  let some claim := Digest64.ofBytes? (ctx.extract 96 160) | throw (IO.userError "missing claim")
  let some out := request? ⟨key,claim⟩ b x | throw (IO.userError "request failed")
  let h := out.header
  let pt := coordinates out.point
  unless h.bytes == x && pt.size == 32*dimension h.profile && (Cryptix.CertiBlake2b.hash pt).toHex == expected do
    throw (IO.userError "challenge sequence mismatch")
  IO.println s!"nv={h.profile.nv} total={b.size+x.size} point_bytes={pt.size} matched"
  (← IO.getStdout).flush
  let bad := fun y => (parse? b y).isNone
  let over := x.extract 0 8 ++ Fp128.le 16 p ++ x.extract 24 x.size
  let reject := fun y => match parse? b y with
    | none => false
    | some g => (collect (challenge g) (dimension g.profile) []).isNone
  unless bad (changed x 1) && bad (x.push 0) && bad (x.extract 0 (x.size-1)) &&
      bad over && reject (changed x 9) && reject (changed x 264) &&
      reject (changed x (x.size-1)) do throw (IO.userError "mutation control failed")
  IO.println "Rejected wrong version, both length changes, overflow, changed payload and two nonce mutations"

  if let some goal := pending then
    let sc ← read "range16-sc.bin"
    let run := RangeSum.reduce RangeSum.concrete out
    let some claims := run sc | throw (IO.userError "range sum-check failed")
    unless claims.point.length == dimension h.profile &&
        (Cryptix.CertiBlake2b.hash claims.bytes).toHex == goal do
      throw (IO.userError "range terminal claims mismatch")
    IO.println s!"Both stages matched, total={b.size+x.size+sc.size}, five openings pending"
    (← IO.getStdout).flush
    let badProof := fun v => (run v).isNone
    let high := sc.extract 0 4 ++ Fp128.le 16 p ++ sc.extract 20 sc.size
    unless badProof (sc.push 0) && badProof (sc.extract 0 (sc.size-1)) && badProof high &&
        badProof (changed sc 0) && badProof (changed sc 4) && badProof (changed sc (sc.size-1)) do
      throw (IO.userError "sum-check mutation control failed")
    IO.println "Rejected two sum-check lengths, overflow, changed mix, coefficient and terminal value"

def main (args : List String) : IO Unit := do
  fixture
  if args.isEmpty then return
  match args with
  | [dir,expected] => check dir expected none
  | [dir,expected,last] => check dir expected (some last)
  | _ => throw (IO.userError "CheckAkitaRange DIRECTORY POINT_BLAKE2B512 [CLAIMS_BLAKE2B512]")
