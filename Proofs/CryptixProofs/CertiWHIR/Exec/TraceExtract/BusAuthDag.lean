import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.ChainBytes
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.SharedAuth
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.CoreRom
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.WhirVerDag

/-!
# Boundary 1, Stage 1F-c: ROM / DAG Hash-Chain Authentication, `TAG_PUB_IO` Isolation, `TAG_ROM`, and `WhirVerDag` `TAG_EXT5_BUS` Extraction

This module closes the remaining bus-level extraction obligations shared by `CoreChipAir` v2
(`Hop 3`) and `WhirVerAir` (`Hop 4a`/`4b`) without circularity or vacuous hypotheses:

1. **RFC 7693 Chain Equivalence & Non-Vacuous Per-Trace `BadRomDagHash`:**
   - Proves `Blake2b.hashWithInit h0 targetBytes` (`targetBytes.size = 128 * K`, `1 ≤ K ≤ 8191`)
     equals the `K`-block sequential `Blake2b.compress` chain `blake2bChainDigest`.
   - Defines concrete per-trace `BadRomDagHash` (holds only if an actual `d_chain(isRomBlk = 1)`
     row of the committed trace `W` exhibits a `BLAKE2b-512` compression collision against the
     reference chain of `targetBytes`).
   - Proves exact byte-level decoding lemmas for `encodeRomBytes` (`VmInstr`) and
     `encodeDagBytes` (`DagEntry`).
2. **`SharedAuthTrace` (Zero-Mod-`p`-Cycle ROM/DAG Authentication + `TAG_PUB_IO` Isolation):**
   - Instantiated by BOTH `CoreAirBusCtx` and `WhirVerAirBusCtx`.
   - Uses `TAG_ROM_CHAIN` (`dag_flow_unique_chain`), Pigeonhole cycle exclusion on
     `TAG_ROM_HASH_CHAIN`, `TAG_ROM_BLK_AUTH` (`#auth = 8 * #dchain`), and `TAG_PUB_IO`
     bucket counting to prove:
     - Every `idx < 8 * K` has a unique `s_Rom` / `s_DagAuth` row with `blk = idx / 8 < K` and
       `slot = idx % 8`, and ZERO rows exist at `idx ≥ 8 * K`.
     - There is a UNIQUE `d_pub` row, pinned to `(targetDigest, K - 1)`, and ZERO client
       (`s_CpuIo`/`s_FsmCh`) rows touch `romIoBaseFixed + 0..4` (`0x10000..0x10004`), so every
       client `+1 TAG_PUB_IO` query satisfies `pubIo idx.toNat = some (v0, v1, v2, v3)`.
     - Under `¬ BadRomDagHash`, every block `j < K` satisfies
       `packTableBlock (packTableOfTrace W isSM0) hBlk_j = Blake2b.bytesBlock targetBytes (128 * j)`.
3. **`CoreChipAir` v2 `TAG_ROM` & `WhirVerAir` `DagSatisfied` + `WhirVerChRpc.{rpc0,rpc11,rpc12}`:**
   - Proves `CoreAirBusCtx.tagRom_sound` and `CoreAirBusCtx.tagPubIo_sound` parametrically over
     any well-formed `prog : Array VmInstr`.
   - Defines verbatim `DagGateSat`, `DagEntrySat`, `DagSatisfied` (matching `WhirVerSchedule/DagSpec.lean`),
     static SSA well-formedness `DagEntriesSsa`, and `WhirVerDagPushOk`, and proves
     `WhirVerAirBusCtx.dag_and_ext5_sound` discharging `DagSatisfied dagEntries dagRegs`,
     `WhirVerChRpc.rpc0`, `WhirVerChRpc.rpc11`, and `WhirVerChRpc.rpc12` even with unconstrained
     `Goldilocks` output multiplicities `outMult` / `multC` / `p2`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

/-! ## 6. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.SharedAuthTrace.authRow_pack_eq_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SharedAuthTrace.authRow_pack_eq_target

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CoreAirBusCtx.tagRom_and_pubIo_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreAirBusCtx.tagRom_and_pubIo_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.WhirVerAirBusCtx.dag_and_ext5_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WhirVerAirBusCtx.dag_and_ext5_sound

end Cryptix.CertiWHIR.Exec.TraceExtract
