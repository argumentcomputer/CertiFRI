import CryptixTest.CertiFRI.Stark.FixedKeygen

/-!
# Benchmark of the commitment to fixed traces

`lake exe cryptix-fixedkeygen-bench <method> <logRows> [width] [runs]` times, as compiled code,
the root of one synthetic fixed trace (`syntheticEntry`) of `2 ^ logRows` rows and `width` columns
(default `2`) at blowup `4`, the low-degree extension computed by `fixedMatrix` (`fast`),
`baryMatrix` (`bary`) or `lagrangeMatrix` (`lagrange`). It prints the root, so that the methods can
be compared, and the mean time of a run. Building the trace is not timed.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.FixedKeygen
open CryptixTest.CertiFRI.Stark.FixedKeygen

/-- The root of the fixed traces `T` of `sys`, extended by `method`. -/
@[noinline] def benchRoot (method : String) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) : Digest :=
  let lb := sys.fri.logBlowup
  let mats := (List.range sys.circuits.size).map fun ci =>
    let w := (sys.circuits.getD ci default).preprocessedWidth
    match method with
    | "bary" => baryMatrix lb T ci w
    | "lagrange" => lagrangeMatrix lb T ci w
    | _ => fixedMatrix lb T ci w
  root (baseHasherSep .v6Batch) mats

def main (args : List String) : IO UInt32 := do
  match args with
  | method :: logRows :: rest =>
    let some logRows := logRows.toNat? | IO.eprintln "logRows must be a number"; return 1
    let width := (rest.head?.bind String.toNat?).getD 2
    let runs := ((rest.drop 1).head?.bind String.toNat?).getD 1
    let shapes := #[(2 ^ logRows, width)]
    let some sys := syntheticSystem shapes | IO.eprintln "no system"; return 1
    let ref ← IO.mkRef (syntheticTrace shapes)
    let T ← ref.get
    IO.println s!"{method}: 2^{logRows} rows, {width} columns, {T.size} trace"
    let start ← IO.monoNanosNow
    let mut d : Digest := default
    for _ in [0:runs] do
      let T ← ref.get
      d := benchRoot method sys T
    let stop ← IO.monoNanosNow
    let micros := (stop - start) / (1000 * runs)
    IO.println s!"root {d.toHex}: {micros / 1000}.{(micros % 1000) / 100} ms per run over {runs} runs"
    return 0
  | _ =>
    IO.eprintln "usage: cryptix-fixedkeygen-bench <fast|bary|lagrange> <logRows> [width] [runs]"
    return 1
