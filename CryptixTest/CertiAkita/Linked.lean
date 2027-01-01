import Cryptix.CertiAkita.LinkCheck
import Lean

/-!
# Synthetic one-circuit cross-field known answer

The four public files come from the direct CPU benchmark. The fixture
context is pinned locally. It has no endorsed Ix key. The test exercises
the AIR, the full link and Akita through the terminal. The separate
pinned application run also derives and scans the full public matrix.
-/

set_option autoImplicit false
namespace CryptixTest.CertiAkita.Linked

open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)

private def check (dir : System.FilePath) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (dir / name)
  let ctx ← read "context.bin"
  let pcs ← read "pcs.bin"
  let air ← read "air.bin"
  let link ← read "link.bin"
  unless (Cryptix.CertiBlake2b.hash ctx).toHex ==
      "370c9f237f65f6e9d2c3efd28b7df756da0ff0e0f5c8eb05696ae15e1420baaab316a25324ca6de877363d893b8e869afacf7ec3032f7f3db072b812de7aa629" do
    throw (IO.userError "unexpected fixture statement")
  let some key := Digest64.ofBytes? (ctx.extract 32 96) | throw (IO.userError "key")
  let some claim := Digest64.ofBytes? (ctx.extract 96 160) | throw (IO.userError "claim")
  let some o := LinkCheck.prepareWith blake2bWhirOracle ⟨key,claim⟩ ctx pcs air |
    throw (IO.userError "AIR replay")
  let some t := LinkCheck.link? o ctx air link | throw (IO.userError "link replay")
  unless t.nv == 30 && t.nonce == 0 && t.point.size == 30 &&
      (LinkKernel.final? t).map Fin.val == some 241509079603329973024875355813639541331 do
    throw (IO.userError "wrong sumcheck endpoint")
  let some c := LinkCheck.checkpoint? o.pcs t | throw (IO.userError "PCS replay")
  unless c.pending.length == 7 && c.transcript.frame.messages.size == 850 do
    throw (IO.userError "wrong fold schedule")
  let parse := LinkWire.replay? o.pcs.nv ctx o.pcs.root air
  let overflow := (link.extract 0 LinkWire.roundsStart ++ Fp128.le 16 Fp128.q) ++
    link.extract (LinkWire.roundsStart+16) link.size
  for bad in [link.push 0,link.extract 0 (link.size-1),link.set! 0 16,link.set! 14 255,
      link.set! (LinkWire.momentsStart+15) 128,overflow] do
    unless (parse bad).isNone do throw (IO.userError "noncanonical link encoding")
  unless (Book.checkpoint? o.pcs).isNone do
    throw (IO.userError "accepted legacy commitment-only challenges")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (dir / "vectors" / "fp128_link_30")

#guard (Cryptix.CertiBlake2b.hash (Book.descriptor .nv32)).toHex ==
  "37f8b3882f06e4955bd9cbdc7bb17034af5679763beb135dc0df90a3fd006a1e0871efe8a15f3cc96a2d3732cdf11d45aba9c06f22f2fdd1d9fa33a4d01c0b1d"
#guard BookSetup.sizes .nv32 == [22544384,1048576,1572864,399040,327680,131072,131072]
#guard LinkWire.wireSize 32 == 18932
#guard (LinkAxis.nv? 26).isNone

end CryptixTest.CertiAkita.Linked
