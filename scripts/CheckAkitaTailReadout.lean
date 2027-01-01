import CryptixProofs.CertiAkita.DirectTailCheck
import CryptixProofs.CertiAkita.DirectTailCheckCarry

/-!
# Synthetic CPU checks for the packed-tail readout diagnostic

The default checks cover malformed sizes and centered field boundaries.
Use `--full-a` for A26, `--full-c` for C30, or `--full` for both.
The full checks use a zero setup of the requested size, a public
one-cell fixture and a zero commitment. They exercise the diagnostic
without any secret inputs, pinned setup data or production proof.
-/

open Cryptix.CertiAkita
open Cryptix.CertiAkita.Direct
open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F)
open Tail.Check (weak carry initial third)

private def ensure (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"failed {name}")

private def checkBounds : IO Unit := do
  ensure "empty" (weak #[] 0)
  ensure "zero" (weak #[0] 0)
  ensure "signed digits" (weak #[0,1,8,-1,-8] 8)
  ensure "positive digit overflow" (!weak #[0,9] 8)
  ensure "negative digit overflow" (!weak #[0,-9] 8)
  let bound := 2^53-1
  let last : F := Fin.ofNat QuadField.p bound
  let past : F := Fin.ofNat QuadField.p (bound+1)
  ensure "both signed endpoints" (weak #[last,-last] bound)
  ensure "positive overflow" (!weak #[0,past] bound)
  ensure "negative overflow" (!weak #[0,-past] bound)

private def pending (n i : Nat) (value : E) : Reduction.Pending :=
  let point : List E := (List.range n).map fun k => if i.testBit k then 1 else 0
  ⟨Vector.replicate 16 0,point,value,Digest64.zero⟩

private def checkSizes (a : Profile) (n count : Nat) : IO Unit := do
  ensure "expected point length" (Tail.variables a == n)
  ensure "expected active count" (Tail.active a == count)
  let x : Input := ⟨a,⟨Digest64.zero,Digest64.zero,Digest64.zero⟩,1,1,⟨#[0]⟩⟩
  for len in [0,255,257] do
    ensure s!"initial image length {len}" (!initial x #[] #[1] ⟨Array.replicate len 0⟩)
  ensure "noncanonical initial image" (!initial x #[] #[1] ⟨Array.replicate 256 255⟩)
  let zero := Vector.replicate 16 (0 : F)
  ensure "short first carry" (!carry a .first #[] #[] 8 zero)
  ensure "short second carry" (!carry a .second #[] #[] 8 zero)
  ensure "short third readout" (!third a #[] #[] (pending n 0 0))
  let row := Array.replicate count (0 : F)
  ensure "long third readout" (!third a #[] (row.push 0) (pending n 0 0))
  for len in [0,n-1,n+1] do
    ensure s!"wrong point length {len}" (!third a #[] row (pending len 0 0))

private def checkFull (name : String) (a : Profile) (i : Nat) (value : F) : IO Unit := do
  let n := Tail.variables a
  ensure s!"{name} live cell" (i < Tail.active a)
  let row := (Array.replicate (Tail.active a) (0 : F)).set! i value
  let setup := Array.replicate a.capacity (0 : F)
  IO.println s!"{name} synthetic zero setup, {row.size} cells, {n} coordinates, cell {i}"
  ensure s!"{name} wrong endpoint rejected" (!third a setup row (pending n i 0))
  IO.println s!"{name} wrong endpoint returned false"
  ensure s!"{name} correct endpoint accepted" (third a setup row (pending n i (QuadField.embed value)))
  IO.println s!"{name} correct endpoint returned true"

def main (args : List String) : IO Unit := do
  for arg in args do
    unless ["--full","--full-a","--full-c"].contains arg do
      throw (IO.userError s!"unknown option {arg}")
  checkBounds
  checkSizes .a26 21 1994752
  checkSizes .a27 21 1994752
  checkSizes .c30 22 2879488
  IO.println "Synthetic tail readout size and centered range checks passed"
  if args.contains "--full" || args.contains "--full-a" then checkFull "A26" .a26 0 1
  if args.contains "--full" || args.contains "--full-c" then checkFull "C30" .c30 2879487 (-8)
