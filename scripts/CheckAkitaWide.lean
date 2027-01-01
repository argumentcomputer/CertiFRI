import Cryptix.CertiAkita.WideAir

/-!
Cross-check public Rust extension-field evaluations. The first three
words name the fixture, row and dimension. The remaining quintics
encode the exact input to the last AIR equation and its three outputs.
-/

set_option autoImplicit false

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiAkita.WideAir

private def checkLine (line : String) : Except String Nat := do
  let mut xs := #[]
  for word in line.splitOn " " do
    let some n := word.toNat? | throw "invalid coefficient"
    if n >= Goldilocks.order || toString n != word then throw "noncanonical coefficient"
    xs := xs.push n
  if xs.size < 3 then throw "short row"
  let kind := xs[0]!
  let g := xs[1]!
  let m := xs[2]!
  unless m ≥ 13 && m ≤ 30 && xs.size == 3 + 5 * (m+130) &&
      (if kind == 0 then g == 2^m else kind ≤ 2 && g < 2^m) do
    throw "unexpected row geometry"
  let elem (i : Nat) : E :=
    let lane (j : Nat) := Goldilocks.ofNat xs[3 + 5*i + j]!
    ⟨lane 0,lane 1,lane 2,lane 3,lane 4⟩
  let z := Array.ofFn fun i : Fin m => elem i
  if kind != 0 then
    for i in [:m] do
      unless z[i]! == ext5OfNat (g >>> i % 2) do throw "wrong Boolean coordinate"
  let some w := macroRowOfArray (Array.ofFn fun i : Fin 80 => elem (m+i))
    | throw "invalid row"
  let some prev := shiftInOfArray (Array.ofFn fun i : Fin 40 => elem (m+80+i))
    | throw "invalid shift"
  let r := Array.ofFn fun i : Fin 4 => elem (m+123+i)
  let a := evalAir z w prev (elem (m+122))
  let some (n,d) := evalLeaves (elem (m+120)) (elem (m+121)) z r w prev
    | throw "invalid slot dimension"
  unless a == elem (m+127) do throw s!"AIR mismatch on {kind}/{g} at dimension {m}"
  unless n == elem (m+128) do throw s!"numerator mismatch on {kind}/{g} at dimension {m}"
  unless d == elem (m+129) do throw s!"denominator mismatch on {kind}/{g} at dimension {m}"
  if kind != 0 && a != 0 then throw "nonzero AIR residual"
  return kind

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "CheckAkitaWide FILE ...")
  for path in args do
    let lines := (← IO.FS.readFile path).trimAsciiEnd.toString.splitOn "\n"
    let mut counts := #[0,0,0]
    for line in lines do
      let k ← IO.ofExcept (checkLine line)
      counts := counts.set! k (counts[k]!+1)
    unless counts[0]! == 3 do throw (IO.userError "missing dense tests")
    IO.println s!"{path} dense={counts[0]!} direct={counts[1]!} narrow={counts[2]!}"
