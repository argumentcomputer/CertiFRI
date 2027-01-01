import Cryptix.CertiAkita.BookVerify
import Lean

/-!
# Known answers from the BLAKE2b CPU verifier

The synthetic 28-variable fixture is generated from the public
one-circuit v7 example. Its Akita packet has no AIR section or
original v7 body. Replay the channel and terminal here. The full
seed-derived scan is tested by scripts/CheckAkitaBook.lean.
-/

set_option autoImplicit false
namespace CryptixTest.CertiAkita.Book
open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)

private def shell (b : ByteArray) (cs : Array BookSparse.Challenge) : ByteArray :=
  cs.foldl (fun bytes c => c.row.foldl (fun out x =>
    out.push (BookSparse.Challenge.signed x % 256).toNat.toUInt8) bytes) b

private def check (dir : System.FilePath) : IO Unit := do
  let read := fun s => IO.FS.readBinFile (dir / s)
  let some key := Digest64.ofBytes? (← read "auth.bin") | throw (IO.userError "key")
  let some claim := Digest64.ofBytes? (← read "claim-digest.bin") | throw (IO.userError "claim")
  let ctx ← read "context.bin"
  let pcs ← read "pcs.bin"
  let some shape := WideAir.shape? ⟨key,claim⟩ ctx | throw (IO.userError "context")
  let some f := WideAir.readFrame? shape ctx pcs | throw (IO.userError "PCS frame")
  let some xs := f.point? | throw (IO.userError "point")
  unless xs.size == 28 && Book.encode xs ++ f.session.toBytes ++ Fp128.le 16 f.value.val ==
      (← read "request.bin") do throw (IO.userError "standalone statement differs")
  let some c := Book.checkpoint? f | throw (IO.userError "replay rejected")
  unless c.pending.length == 6 && c.transcript.frame.messages.size == 759 &&
      c.transcript.frame.response.size == 21285 && c.terminal.size == 6 do
    throw (IO.userError "schedule drift")
  let rows := c.pending.foldl (fun b r => shell b r.challenges) ByteArray.empty
  let signed := shell rows c.terminal
  unless signed.size == 44928 && (Cryptix.CertiBlake2b.hash signed).toHex ==
      "d05afe9114a20d0f23df08b8db39e7633997ef44de99bfad1cc36281107cd1b0327b66c5ffceba0516abfd084b74a24d95f4217525e38d839378535469254a44" do
    throw (IO.userError "sparse challenges differ")
  let bad := f.proof.set! 0 (f.proof[0]! ^^^ 1)
  unless (Book.checkpoint? { f with proof := bad }).isNone &&
      (BookWire.parseNv 28 (f.proof.push 0)).isNone &&
      (BookWire.parseNv 28 (f.proof.extract 0 (f.proof.size-1))).isNone do
    throw (IO.userError "invalid proof accepted")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (dir / "vectors" / "fp128_dense_28_b2")

#guard (Cryptix.CertiBlake2b.hash (Book.descriptor .nv30)).toHex ==
  "0df338cbb4034e6808081f938e3eff66ae32bf7756935cd2857644e14af6db75a3233fc1c97514445caa2ea1fe215453bd4ef6f00cf34aec8aabc3752f575627"
#guard (Cryptix.CertiBlake2b.hash (Book.descriptor .nv28)).toHex ==
  "2326a06c4e617a6d9825dd102d5edd9ab11271d5d6faef9a3a6e57e5956127b29c5e42b7fc9f918819d32c495ba32766e7c33777270a7503049a94498f18975b"
#guard (BookWire.Profile.ofNv? 29).isNone
#guard (BookSparse.levelBytes? 30 8).isNone
#guard (BookSparse.levelBytes? 28 7).isNone
#guard (BookSetup.sizes .nv30).head? == some 11272192
#guard (BookSetup.sizes .nv28).head? == some 4194304

end CryptixTest.CertiAkita.Book
