import CheckBindingTrace
import Lean

/-!
# CPU controls for the local claim constraints

Run from the selected Ix root via check-binding-trace.sh. The
fixture supplies a fixed-C APQ2 packet. No inner proof is needed to
test the hash equations.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimTrace

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake
open Cryptix.CertiBlake2b
open Fp128 (F)

open OuterAir

private def corruptWord (w : Word) : Word :=
  fun i => if i.val = 7 then 2 else w i

private def corrupt (v : Eight) : Eight :=
  fun i => if i.val = 3 then corruptWord (v i) else v i

private def breakColumn (r : Compression.Round) : Compression.Round :=
  let y := r.columns.r0
  let changed := { y.second with b := corruptWord y.second.b }
  { r with columns := { r.columns with r0 := { y with second := changed } } }

private def flip (b : ByteArray) (i : ℕ) := b.set! i (b[i]! ^^^ 1)

private def controls (packet : ByteArray) : IO Unit := do
  let some pins := pins? .fixedC | throw (IO.userError "missing fixed-C pin")
  let some allowed := allowed? .fixedC pins | throw (IO.userError "missing fixed-C identity")
  let p : Policy := ⟨.transparent .fixedC,allowed,"APQ2 binding example".toUTF8,
    Example.commitment,fun d => { Example.context with anchor := d }⟩
  let i : Issue := ⟨.empty,p.claimsBytes,.empty,packet⟩
  let m := ClaimHash.message p
  let out := output (claimed i)
  let t := generate m
  unless m.size == 144 && t.first.length == 12 && t.last.length == 12 &&
      (gates m out t).length == 102656 && check p i t do
    throw (IO.userError "honest fixed-C hash constraints failed")
  let col :: rest := t.first | throw (IO.userError "empty first block")
  let r :: s :: tail := t.last | throw (IO.userError "short last block")
  let cases := [
    ("first XOR", {t with firstXor := corrupt t.firstXor}),
    ("chaining digest", {t with link := corrupt t.link}),
    ("last XOR", {t with lastXor := corrupt t.lastXor}),
    ("column output", {t with first := breakColumn col :: rest}),
    ("round order", {t with last := s :: r :: tail}),
    ("missing round", {t with first := rest})]
  for (name,bad) in cases do
    if check p i bad then throw (IO.userError s!"accepted changed {name}")
  for j in [0,127,128,143] do
    if zero (gates (flip m j) out t) then
      throw (IO.userError s!"ignored message byte {j}")
  for j in [4,67] do
    if check p {i with packet := flip packet j} t then
      throw (IO.userError s!"ignored APQ2 digest byte {j}")
  IO.println "Checked 102656 local residuals and rejected all 12 altered inputs or witnesses."

run_cmd do
  controls (← IO.FS.readBinFile "Tests/Fixtures/Akita/fixed-c-apq2.bin")

end Ix.Cert.Akita.Binding.QromBridge.ClaimTrace
