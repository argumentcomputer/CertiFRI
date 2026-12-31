import CryptixProofs.CertiWHIR.Exec.DagAirOutputs

/-!
Check the nine canonical static DAGs exported by the production builder.
Only the IO layer knows the file names. The checker receives an array and
the corresponding committed configuration, independently of the exporter.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.WhirVerTables Cryptix.CertiWHIR.Exec.TraceExtract

private def word16 (bs : ByteArray) (i : Nat) : Nat :=
  bs[i]!.toNat + 256 * bs[i + 1]!.toNat

private def readGate (bs : ByteArray) (i : Nat) : DagGate :=
  ⟨word16 bs i, word16 bs (i+2), word16 bs (i+4), word16 bs (i+6)⟩

private def decode (cfg : WhirVerConfig) (bs : ByteArray) : Except String (Array DagEntry) := do
  unless bs.size == cfg.dagLen * 16 do throw "wrong DAG length"
  let mut dag := Array.emptyWithCapacity cfg.dagLen
  for i in [:cfg.dagLen] do
    let j := 16 * i
    if bs[j + 15]! == 255 then
      let value := (TwoCursor.getU64LE bs j).toNat
      unless value < Goldilocks.order do throw "noncanonical field element"
      dag := dag.push (.const (word16 bs (j+8)) (Goldilocks.ofNat value))
    else
      dag := dag.push (.ops (readGate bs j) (readGate bs (j+8)))
  unless encodeDagBytes dag == bs do throw "noncanonical DAG bytes"
  return dag

private def invalidate (dag : Array DagEntry) (r : Nat) : Array DagEntry :=
  let changeGate (g : DagGate) :=
    if g.to_ = r then {g with td := Cryptix.CertiWHIR.Ext5Air.dagInvSentinel} else g
  dag.map fun e => match e with
    | .const _ _ => e
    | .ops a b => .ops (changeGate a) (changeGate b)

private def changeSource (dag : Array DagEntry) (source : Nat) : Array DagEntry :=
  let f (g : DagGate) :=
    if g.tb = source then {g with tb := 0} else g
  dag.map fun e => match e with
    | .const _ _ => e
    | .ops a b => .ops (f a) (f b)

private def testInputs (cfg : WhirVerConfig) (dag : Array DagEntry) : IO Unit := do
  -- Recompute only the test length and digest to isolate the structural checks.
  let accepts (d : Array DagEntry) :=
    let trial := { cfg with dagLen := d.size, innerDagDigest64 := dagDigest64With blake2bWhirOracle d }
    checkProductionDag trial d
  let sample : Array DagEntry := (Array.range 8).map fun i => .const (349 + i) Goldilocks.zero
  let sample := sample.set! 7 (.const 32767 Goldilocks.zero)
  unless accepts sample do throw (IO.userError "valid boundary registers rejected")
  for reg in [0, 15, 16, 348, 32768, 65535] do
    if accepts (sample.set! 0 (.const reg Goldilocks.zero)) then
      throw (IO.userError s!"out-of-range register {reg} accepted")
  let gate : DagGate := ⟨0, 0, 0, 349⟩
  for bad in [sample.set! 1 (.const 349 Goldilocks.zero),
              sample.set! 0 (.ops gate gate),
              sample.set! 0 (.ops gate {gate with to_ := 350}),
              sample.set! 0 (.ops gate {gate with to_ := 32768})] do
    if accepts bad then throw (IO.userError "invalid output assignment accepted")
  -- Keep mutations of the actual production table as well.
  for bad in [dag.set! 0 (.const 16 Goldilocks.zero),
              dag.set! 0 (.const 348 Goldilocks.zero),
              (dag.set! 0 (.const 1024 Goldilocks.zero)).set! 1 (.const 1024 Goldilocks.zero)] do
    if accepts bad then throw (IO.userError "invalid production output assignment accepted")
  if checkProductionDag { cfg with dagLen := cfg.dagLen + 1 } dag then
    throw (IO.userError "wrong length accepted")
  if checkProductionDag cfg (dag.set! 0 (.const 1024 (Goldilocks.ofNat 12345))) then
    throw (IO.userError "changed digest accepted")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the folder containing the nine DAGs")
  for (name, tier) in [("s1", Hop3Tier.s1), ("s5", .s5), ("s8", .s8)] do
    for (bridge, preset, label) in [(false, Hop4Preset.v7J, s!"direct_{name}"),
        (true, .v7J, s!"bridged_{name}_v7J"), (true, .cdhz25, s!"bridged_{name}_cdhz25")] do
      let cfg := prodWhirVerConfigFor bridge tier preset
      let path := System.FilePath.mk dir / (label ++ ".bin")
      unless (← path.metadata).byteSize.toNat == 16 * cfg.dagLen do
        throw (IO.userError s!"{label} unexpected file size")
      let dag ← IO.ofExcept (decode cfg (← IO.FS.readBinFile path))
      unless DagAir.checkDag bridge tier preset dag do
        throw (IO.userError s!"{label} failed")
      for source in [295, 328, 336, 344, 346, 347] do
        if DagAir.checkShift (changeSource dag source) then
          throw (IO.userError s!"{label} accepted changed source {source}")
      if DagAir.checkShift (invalidate dag 355) then
        throw (IO.userError s!"{label} accepted invalid shift")
      let p := if bridge then hop4M24TransParams preset else hop3TierParams tier
      for r in [360, 719, 356] do
        if DagAuth.checkSlices p bridge (invalidate dag r) then
          throw (IO.userError s!"{label} accepted invalid output register {r}")
      if DagAuth.checkSlices p (!bridge) dag then
        throw (IO.userError s!"{label} accepted incorrect route")
      if !bridge && name == "s1" then testInputs cfg dag
      IO.println s!"OK {label}, {dag.size} entries, shift source/output and route controls"

#print axioms checkProductionDag_sound
#print axioms DagAuth.checkSlices_sound
#print axioms DagAir.checkShift_sound
