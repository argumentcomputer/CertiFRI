import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ShardPayload
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1System
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3First

/-! Check the canonical bytes of the production Hop 3 program and the
instruction ranges consumed by the phase proofs. -/

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Hop3Rom
  Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom

private def decode (bs : ByteArray) : Except String (Array VmInstr) := do
  let n := hop3Cdhz25ProdConfig.romLen
  unless bs.size == n * 16 do throw "invalid production ROM size"
  let mut prog := Array.emptyWithCapacity n
  for i in [:n] do
    let j := i * 16
    let value := (TwoCursor.getU64LE bs (j+8)).toNat
    unless value < Goldilocks.order do throw s!"noncanonical immediate at {i}"
    prog := prog.push ⟨bs[j]!.toNat, bs[j+1]!.toNat, bs[j+2]!.toNat, bs[j+3]!.toNat,
      Goldilocks.ofNat value⟩
  unless encodeRomBytes prog == bs do throw "noncanonical program counters"
  return prog

private def controls (prog : Array VmInstr) (bs : ByteArray) : IO Unit := do
  unless (decode (bs.extract 0 (bs.size - 1))).toOption.isNone &&
      (decode (bs.set! 4 1)).toOption.isNone do throw (IO.userError "noncanonical ROM accepted")
  let mut bad := bs
  for j in [8:16] do bad := bad.set! j 255
  unless (decode bad).toOption.isNone do throw (IO.userError "noncanonical immediate accepted")
  for pc in [start, start+1112, start+1113, start+1719, addresses.failPc, addresses.failPc+1,
      addresses.assertU32LtPc, 5647, 5692, 5735, 5745, addresses.readDig16Pc,
      addresses.log2Pow2Pc] do
    let changed := prog.set! pc { prog[pc]! with a2 := prog[pc]!.a2 ^^^ 1 }
    if checkBlocks changed then throw (IO.userError s!"altered instruction accepted at {pc}")
  for pc in [initPc, initPc + 164, b2.feed5Pc, b2.feed8Pc, b2.zeroPc, b2.initPc, b2.flushPc,
      b2.pushBytePc, b2.pushU32WPc, b2.pushValPc, b2.pushU32Pc, b2.pushDigPc, b2.finPc, b2.ltBoolPc] do
    let altered := prog.set! pc { prog[pc]! with a0 := prog[pc]!.a0 ^^^ 1 }
    if checkCalls altered then throw (IO.userError s!"altered subroutine accepted at {pc}")
  for (pc, code) in [(7482, LookupCalls.main), (7519, LookupLimbs.main),
      (19040, ExtSlice.main), (7270, Pins.main), (24330, ExtDispatch.main), (24335, Restart.slow),
      (19074, ExtDispatch.step), (19710, ExtDispatch.step), (22729, ExtFast.main),
      (22826, ExtSlow.main), (19101, ExtBulk.main), (6561, Observe.main), (Observe.observePc, Observe.observeVal),
      (Observe.beginPc, Observe.beginStream),
      (Observe.digestPc, emitSubB2PushDigestH b2.pushU32WPc),
      (1160, Entry.main), (1791, Nodes.main), (2359, Zeros.main),
      (2562, Lookups.main), (2847, Widths.main), (3022, Chunks.main),
      (3588, Prep.main), (7263, Sample.main), (21561, Sample.readState), (24411, Sample.flush),
      (24468, Sample.squeeze), (24586, Sample.sampleU64), (24633, Sample.sampleBase),
      (24678, Sample.sampleExt), (7017, ClaimRows.main), (6806, Header.main), (7138, Messages.main), (6598, Shape.main), (6582, ObserveVk.main), (ObserveVk.digestObserverPc, ObserveVk.digestObserver),
      (3624, emitPhase1VkHash 3624 b2), (4463, emitPhase1VkAuth 4463 b2)] do
    for off in [0, code.length - 1] do
      let changed := prog.set! (pc + off) { prog[pc + off]! with a1 := prog[pc + off]!.a1 ^^^ 1 }
      if checkAt changed pc code then
        throw (IO.userError s!"incorrect observation block at {pc + off} accepted")
  let wide := prog.set! 0 { prog[0]! with op := prog[0]!.op + 256 }
  unless encodeRomBytes wide == bs && !(check wide) do
    throw (IO.userError "invalid instruction width control")
  let changed := prog.set! 0 { prog[0]! with a2 := prog[0]!.a2 ^^^ 1 }
  unless checkBlocks changed && !(check changed) do
    throw (IO.userError "program digest control failed")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "provide the exported production ROM")
  let bs ← IO.FS.readBinFile path
  let prog ← IO.ofExcept (decode bs)
  unless check prog do
    for (i, ins) in mainCode.zipIdx.map Prod.swap do
      if prog[start+i]? != some ins then
        throw (IO.userError s!"first difference at {start+i}, expected {repr ins}, got {repr prog[start+i]?}")
    throw (IO.userError s!"ROM check failed, phase checks {checkBlocks prog}, call checks {checkCalls prog}")
  unless checkObserve prog do throw (IO.userError "observation block mismatch")
  unless checkVk prog do throw (IO.userError "VK observation block mismatch")
  unless checkVkAuth prog do throw (IO.userError "VK hash or authentication block mismatch")
  unless checkShape prog do throw (IO.userError "circuit shape block mismatch")
  unless checkMessages prog do throw (IO.userError "message block mismatch")
  unless checkHeader prog do throw (IO.userError "header block mismatch")
  unless checkClaimRows prog do throw (IO.userError "claim rows block mismatch")
  unless checkFirst prog do throw (IO.userError "first message execution blocks mismatch")
  unless checkDecoder prog do
    for (pc,code) in [(1160, Entry.main), (1791, Nodes.main), (2359, Zeros.main),
        (2562, Lookups.main), (2847, Widths.main), (3022, Chunks.main),
        (3588, Prep.main)] do
      for (ins,i) in code.zipIdx do
        if prog[pc+i]? != some ins then
          throw (IO.userError s!"circuit mismatch at {pc+i} expected {repr ins}, got {repr prog[pc+i]?}")
    throw (IO.userError "circuit decoder check failed")
  unless checkSample prog do
    for (pc, code) in [(7263, Sample.main), (21561, Sample.readState), (24411, Sample.flush),
        (24468, Sample.squeeze), (24586, Sample.sampleU64), (24633, Sample.sampleBase),
        (24678, Sample.sampleExt)] do
      for (ins,i) in code.zipIdx do
        if prog[pc+i]? != some ins then
          throw (IO.userError s!"sampling mismatch at {pc+i} expected {repr ins}, got {repr prog[pc+i]?}")
    throw (IO.userError "sample block mismatch")
  unless checkLookupLimbs prog do throw (IO.userError "pinned observations or lookup challenges mismatch")
  unless checkAt prog 19101 ExtBulk.main do throw (IO.userError "extension bulk mismatch")
  for pc in [7270,7481,19040,19060,19074,19090,19101,19697,19706,19710,19726,19735,24330,24368] do
    let altered := prog.set! pc { prog[pc]! with a1 := prog[pc]!.a1 ^^^ 1 }
    if checkPinnedMessage altered then
      throw (IO.userError s!"pinned observer accepted a change at {pc}")
  for pc in [7482,7483,7489,7495,7496,7497,7503,7518,7519,7564,7608] do
    let altered := prog.set! pc { prog[pc]! with a2 := prog[pc]!.a2 ^^^ 1 }
    if checkLookupLimbs altered then
      throw (IO.userError s!"lookup wrapper accepted a change at {pc}")
  for (pc, code) in [(7609, MessageAcc.main), (18158, MessageFp.main),
      (20945, emitSubExt5Inv addresses.failPc)] do
    for (op, i) in code.zipIdx do
      if prog[pc+i]? != some op then
        throw (IO.userError s!"mismatch at {pc+i} expected {repr op} actual {repr prog[pc+i]?}")
      let changed := prog.set! (pc+i) { op with a2 := op.a2 ^^^ 1 }
      if checkMessageAccumulator changed then
        throw (IO.userError s!"message accumulator accepted a change at {pc+i}")
    IO.println s!"OK block at {pc}, {code.length} exact instructions, {code.length} mutation controls"
  unless checkMessageAccumulator prog do throw (IO.userError "whole message block check failed")
  unless checkClaimAccumulator prog do throw (IO.userError "whole claim block check failed")
  unless checkShardStart prog do throw (IO.userError "shard restart block check failed")
  for (base, code, checkBlock) in [(7687, ClaimAcc.main, checkClaimAccumulator),
      (7826, ShardStart.main, checkShardStart)] do
    for (op, i) in code.zipIdx do
      let pc := base + i
      if prog[pc]? != some op then
        throw (IO.userError s!"mismatch at {pc} expected {repr op} actual {repr prog[pc]?}")
      let changed := prog.set! pc { op with a2 := op.a2 ^^^ 1 }
      if checkBlock changed then
        throw (IO.userError s!"block at {base} accepted a change at {pc}")
    IO.println s!"OK block at {base}, {code.length} exact instructions and mutation controls"
  controls prog bs
  IO.println s!"OK Hop 3 production ROM, {prog.size} instructions, {bs.size} bytes, \
    {mainCode.length} phase instructions, 165 initializer instructions, 2464 system decoder instructions, VK authentication, \
    first batch observations, challenge sampler, pinned openings, extension observation blocks, lookup challenges, \
    message and shard claim accumulators, shard restart and all controls"
