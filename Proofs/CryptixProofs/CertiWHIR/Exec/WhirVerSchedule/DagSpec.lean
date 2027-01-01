import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Core
import Cryptix.CertiWHIR.Hop3Air

/-!
# `WhirVerDag` Specification (`DagSatisfied` & `WhirVerDagSpec`)

Formalizes the exact contract between the authenticated straight-line SSA `WhirVerDag`
(`s_DagAuth` + `s_E` + `d_chain` + `d_pub`, verified against `cfg.innerDagDigest64`) and the
`WhirVerFsm` (`OP_CH_DAG_PUSH` / `OP_CH_DAG_POP`):

1. **`DagSatisfied dag dagRegs`:** Exact gate-by-gate satisfaction of every `.const` and `.ops`
   entry in `dag : Array DagEntry` (aligned with `WhirVerAir` `s_DagAuth` + `s_E` extraction).
2. **`buildStartupConsts innerParams isBridged`:** Exact pure-Lean mirror of the 360 startup
   constants popped from `dagRegs[360..719]` into `mem[1..360]` during Phase 0 (`st = 1..8`).
3. **`WhirVerDagSpec`:** Exact functional specification of the 360 startup constants and the 5
   algebraic DAG outputs (`OUT_PUB_RAT`, `OUT_AIR_RHS`, `OUT_SHIFT_CLAIM`, `OUT_SHIFT_RHS`,
   `OUT_WHIR_INIT_CLAIM`), specialized to both:
   - `DirectHop3DagSpec` (`Hop 4` / `Hop 4a` verifying `Hop 3` `CoreChipAir` v2), and
   - `BridgedHop4aDagSpec` (`Hop 4b` verifying `Hop 4a` `WhirVerAir`).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air

/-! ## 1. Executable Gate-by-Gate `DagSatisfied` Predicate -/

/-- One SSA gate of `WhirVerDag` is satisfied by `dagRegs`:
- `td = 0xFFFF` (`dagInvSentinel`): inversion gate `dagRegs[ta] * dagRegs[to_] = 1`,
- otherwise: FMA gate `dagRegs[to_] = dagRegs[ta] * dagRegs[tb] + dagRegs[td]`. -/
def DagGateSat (g : DagGate) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  if g.td == dagInvSentinel then
    (dagRegs g.ta).mul (dagRegs g.to_) = GoldilocksExt5.one
  else
    dagRegs g.to_ = ((dagRegs g.ta).mul (dagRegs g.tb)).add (dagRegs g.td)

/-- One 16-byte `s_DagAuth` entry is satisfied by `dagRegs`. -/
def DagEntrySat (e : DagEntry) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  match e with
  | .const reg val => dagRegs reg = GoldilocksExt5.embed val
  | .ops g0 g1     => DagGateSat g0 dagRegs ∧ DagGateSat g1 dagRegs

/-- Every entry of the authenticated `WhirVerDag` is satisfied by `dagRegs`. -/
def DagSatisfied (dag : Array DagEntry) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  ∀ (i : Nat) (hi : i < dag.size), DagEntrySat (dag[i]'hi) dagRegs

/-! ## 2. Exact `360`-Constant Startup Table Mirror (`hop4_whir_ver_air.rs::build_startup_const_vec`) -/

/-- Read a little-endian `u32` at byte offset `4 * i` in `bs` (returning `0` if out of bounds). -/
def readU32LEAt (bs : ByteArray) (i : Nat) : Nat :=
  let off := 4 * i
  if off + 4 ≤ bs.size then
    (bs.get! off).toNat +
    256 * (bs.get! (off + 1)).toNat +
    65536 * (bs.get! (off + 2)).toNat +
    16777216 * (bs.get! (off + 3)).toNat
  else 0

/-- Canonical `VK_PREFIX_BYTES` for Phase 1 (`hop3VkDigest64` direct vs `hop4aVkDigest64` bridged). -/
def vkPrefixBytesFor (innerParams : WhirParams) (isBridged : Bool) : ByteArray :=
  let dom := if isBridged then "ix/whir/hop4avk/v2\x00".toUTF8 else "ix/whir/hop3vk/v2\x00".toUTF8
  dom ++ innerParams.encodeSeedHeader

/-- Canonical `AIR_SEED` prefix bytes (`seed_hdr || ("ix/whir/hop4/v2\0" | "ix/whir/hop3/v2\0")`). -/
def airSeedPrefixBytesFor (innerParams : WhirParams) (isBridged : Bool) : ByteArray :=
  let dom := if isBridged then "ix/whir/hop4/v2\x00".toUTF8 else "ix/whir/hop3/v2\x00".toUTF8
  innerParams.encodeSeedHeader ++ dom

/-- Canonical `TWID_2X` table (`2 * omega_{k-s}^{bitRev(i, k-s-1)}`) for `k = 3` (`7` active entries
in `0..6`, matching `hop4_whir_ver_air.rs::build_startup_const_vec`). -/
def twid2xEntry (k : Nat) (pos : Nat) : Goldilocks :=
  let rec go (s rem : Nat) : Goldilocks :=
    if s ≥ k then Goldilocks.zero
    else
      let logCur := k - s
      let half := 2 ^ (logCur - 1)
      if rem < half then
        let omegaCur := Goldilocks.twoAdicGenerator logCur
        let exp := if logCur - 1 == 0 then 0 else bitRev rem (logCur - 1)
        let tw := powBase omegaCur exp
        tw.add tw
      else
        go (s + 1) (rem - half)
  termination_by k - s
  go 0 pos

/-- Functional definition of the `360` startup constants popped from `dagRegs[360 + idx]` into
`mem[1 + idx]` (`idx ∈ 0..359`, i.e., RAM address `addr = 1 + idx ∈ 1..360`). -/
def startupConstAt (innerParams : WhirParams) (isBridged : Bool) (addr : Nat) : Goldilocks :=
  let k := innerParams.foldingFactor
  let gkrSched := gkrLayerSchedule (innerParams.logNumRows + 2)
  let vkPre := vkPrefixBytesFor innerParams isBridged
  let airPre := airSeedPrefixBytesFor innerParams isBridged
  let whirPre := innerParams.encodeSeedHeader
  if addr == H4MemLayout.constOne then Goldilocks.one
  else if addr == H4MemLayout.constInv2 then invTwoBase
  else if addr == H4MemLayout.constGen7 then Goldilocks.generator
  else if addr == H4MemLayout.const2_32 then Goldilocks.ofNat (2 ^ 32)
  else if H4MemLayout.twid2x ≤ addr && addr < H4MemLayout.gkrLTbl then
    twid2xEntry k (addr - H4MemLayout.twid2x)
  else if H4MemLayout.gkrLTbl ≤ addr && addr < H4MemLayout.gkrStepTbl then
    let i := addr - H4MemLayout.gkrLTbl
    match gkrSched[i]? with
    | some spec => Goldilocks.ofNat spec.bitDepth
    | none => Goldilocks.zero
  else if H4MemLayout.gkrStepTbl ≤ addr && addr < H4MemLayout.rQ then
    let i := addr - H4MemLayout.gkrStepTbl
    match gkrSched[i]? with
    | some spec => Goldilocks.ofNat spec.arity
    | none => Goldilocks.zero
  else if H4MemLayout.rQ ≤ addr && addr < H4MemLayout.rLl then
    let r := addr - H4MemLayout.rQ
    match innerParams.queries[r]? with
    | some q => Goldilocks.ofNat q
    | none => Goldilocks.zero
  else if H4MemLayout.rLl ≤ addr && addr < H4MemLayout.rTwoLl then
    let r := addr - H4MemLayout.rLl
    if r < innerParams.numRounds then Goldilocks.ofNat (innerParams.roundLeaves r)
    else Goldilocks.zero
  else if H4MemLayout.rTwoLl ≤ addr && addr < H4MemLayout.rRemBits then
    let r := addr - H4MemLayout.rTwoLl
    if r < innerParams.numRounds then Goldilocks.ofNat (2 ^ (innerParams.roundLeaves r))
    else Goldilocks.zero
  else if H4MemLayout.rRemBits ≤ addr && addr < H4MemLayout.rFs then
    let r := addr - H4MemLayout.rRemBits
    if r < innerParams.numRounds then Goldilocks.ofNat (32 - innerParams.roundLeaves r)
    else Goldilocks.zero
  else if H4MemLayout.rFs ≤ addr && addr < H4MemLayout.omBits29 then
    let r := addr - H4MemLayout.rFs
    if r < innerParams.numRounds then Goldilocks.ofNat ((r + 1) * k)
    else Goldilocks.zero
  else if H4MemLayout.omBits29 ≤ addr && addr < H4MemLayout.vkPrefixBytes then
    let b := addr - H4MemLayout.omBits29
    let omBase := Goldilocks.twoAdicGenerator (29 + k)
    powBase omBase (2 ^ (28 - b))
  else if H4MemLayout.vkPrefixBytes ≤ addr && addr < H4MemLayout.airSeedU32 then
    let i := addr - H4MemLayout.vkPrefixBytes
    if i < vkPre.size then Goldilocks.ofNat (vkPre.get! i).toNat
    else Goldilocks.zero
  else if H4MemLayout.airSeedU32 ≤ addr && addr < H4MemLayout.whirSeedU32 then
    let i := addr - H4MemLayout.airSeedU32
    if 4 * i + 4 ≤ airPre.size then Goldilocks.ofNat (readU32LEAt airPre i)
    else Goldilocks.zero
  else if H4MemLayout.whirSeedU32 ≤ addr && addr < H4MemLayout.initConstEnd then
    let i := addr - H4MemLayout.whirSeedU32
    if 4 * i + 4 ≤ whirPre.size then Goldilocks.ofNat (readU32LEAt whirPre i)
    else Goldilocks.zero
  else
    Goldilocks.zero

/-- Exact batched WHIR target sum `∑_{c=0}^{targets.size-1} batchGamma^c * targets[c]`
matching `Verify.lean::verifyTransparentMultiWith`. -/
def whirBatchedTarget (batchGamma : GoldilocksExt5) (targets : Array GoldilocksExt5) :
    GoldilocksExt5 :=
  let gammas := powersExt5 batchGamma targets.size
  Id.run do
    let mut acc := GoldilocksExt5.zero
    for c in [0:targets.size] do
      acc := acc.add (gammas[c]!.mul targets[c]!)
    return acc

/-- Extract the 16 canonical `u32` limbs `[lo0, hi0, lo1, hi1, ..., lo7, hi7]` of a `Digest64`. -/
def digest64U32Limb (d : Digest64) (i : Nat) : Goldilocks :=
  let ws := digest64Words d
  let w := ws.getD (i / 2) 0
  if i % 2 == 0 then Goldilocks.ofNat (w.toNat % 2 ^ 32)
  else Goldilocks.ofNat (w.toNat / 2 ^ 32)

/-- `dagRegs` matches the 16 `u32` limbs of `d` starting at register `base`. -/
def DagHasDigestLimbs (dagRegs : Nat → GoldilocksExt5) (base : Nat) (d : Digest64) : Prop :=
  ∀ i < 16, dagRegs (base + i) = GoldilocksExt5.embed (digest64U32Limb d i)

/-! ## 3. Complete Algebraic Specification `WhirVerDagSpec` -/

/-- Complete functional specification of `tape.dagRegs` enforced by the compiled `WhirVerDag`
(`s_DagAuth` + `s_E` + `d_chain` + `d_pub` pinned to `cfg.innerDagDigest64`).

Every field corresponds 1-to-1 to an output of `hop4_whir_ver_air.rs::build_hop4_dag`:
- `hConsts`: all 360 startup constants at `DagReg.constBase + 0..359`,
- `hPubRat`: `OUT_PUB_RAT (352)` = `computeSignedPubRat alphaLu betaBus innerPubEntries`,
- `hAirRhs`: `OUT_AIR_RHS (353)` = `eq(tauHi, zHi) * evalAir + eq(rHiLu, zHi) * (lamNum * luN + lamDen * luD)`,
- `hShiftClaim`: `OUT_SHIFT_CLAIM (354)` = `shiftBatchInitialClaim ...`,
- `hShiftRhs`: `OUT_SHIFT_RHS (355)` = `evalShiftBatchTarget ...`,
- `hWhirInitClaim`: `OUT_WHIR_INIT_CLAIM (356)` = `whirBatchedTarget batchGamma targets`. -/
structure WhirVerDagSpec
    (innerParams : WhirParams) (isBridged : Bool)
    (innerPubEntries : Array SignedPubEntry)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (innerVk claim : Digest64) (hop3Vk? : Option Digest64)
    (dagRegs : Nat → GoldilocksExt5) : Prop where
  hConsts : ∀ k < H4MemLayout.nStartupConsts,
    dagRegs (DagReg.constBase + k) =
      GoldilocksExt5.embed (startupConstAt innerParams isBridged (H4MemLayout.initConstBase + k))
  hPubRat :
    DagHasDigestLimbs dagRegs DagReg.pubInnerVk innerVk →
    DagHasDigestLimbs dagRegs DagReg.pubClaimDig claim →
    (match hop3Vk? with | none => True | some h3 => DagHasDigestLimbs dagRegs DagReg.pubHop3Vk h3) →
    computeSignedPubRat (dagRegs DagReg.alphaLu) (dagRegs DagReg.betaBus) innerPubEntries =
      some (dagRegs DagReg.outPubRat)
  hAirRhs :
    let mHi := innerParams.logNumRows - 2
    let w120 := Array.ofFn (n := 120) fun i => dagRegs (DagReg.flat120 + i.val)
    let zHi := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.zHi + i.val)
    let rSlot := Array.ofFn (n := 4) fun i => dagRegs (DagReg.rSlot + i.val)
    let tauHi := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.tauHi + i.val)
    let rHiLu := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.rHiLu + i.val)
    ∃ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5)
      (eqTauZ eqRluZ luNum luDen : GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur ∧
      shiftInOfArray (w120.extract 80 120) = some wShift ∧
      eqEval tauHi zHi = some eqTauZ ∧
      eqEval rHiLu zHi = some eqRluZ ∧
      evalLeaves (dagRegs DagReg.alphaLu) (dagRegs DagReg.betaBus) zHi rSlot wCur wShift =
        some (luNum, luDen) ∧
      dagRegs DagReg.outAirRhs =
        (eqTauZ.mul (evalAir zHi wCur wShift (dagRegs DagReg.zeta))).add
          (eqRluZ.mul (((dagRegs DagReg.lamNum).mul luNum).add ((dagRegs DagReg.lamDen).mul luDen)))
  hShiftClaim :
    let w120 := Array.ofFn (n := 120) fun i => dagRegs (DagReg.flat120 + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      dagRegs DagReg.outShiftClaim =
        shiftBatchInitialClaim wCur wShift
          (dagRegs DagReg.z0) (dagRegs DagReg.z1)
          (dagRegs DagReg.muA) (dagRegs DagReg.muB)
          (dagRegs DagReg.muC) (dagRegs DagReg.muD)
          (dagRegs DagReg.gammaSh)
  hShiftRhs :
    let mIn := innerParams.logNumRows
    let mHi := mIn - 2
    let zHi := Array.ofFn (n := mHi) fun i => dagRegs (DagReg.zHi + i.val)
    let zWhir := Array.ofFn (n := mIn) fun i => dagRegs (DagReg.zWhir + i.val)
    let targets := Array.ofFn (n := 20) fun c => dagRegs (DagReg.targets + c.val)
    ∃ (wA wB wS wC : GoldilocksExt5),
      evalShiftBatchWeights
        (dagRegs DagReg.z0) (dagRegs DagReg.z1)
        (dagRegs DagReg.muA) (dagRegs DagReg.muB)
        (dagRegs DagReg.muC) (dagRegs DagReg.muD)
        zHi zWhir = some (wA, wB, wS, wC) ∧
      evalShiftBatchTarget wA wB wS wC (dagRegs DagReg.gammaSh) targets =
        some (dagRegs DagReg.outShiftRhs)
  hWhirInitClaim :
    let targets := Array.ofFn (n := 20) fun c => dagRegs (DagReg.targets + c.val)
    dagRegs DagReg.outWhirInitClaim = whirBatchedTarget (dagRegs DagReg.batchGamma) targets

/-- Direct `Hop 4` / `Hop 4a` `WhirVerDag` specification (inner `Hop 3` `CoreChipAir` v2). -/
abbrev DirectHop3DagSpec (hop3Cfg : CoreProgramConfig) (hop3Params : WhirParams)
    (innerVk claim : Digest64) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  WhirVerDagSpec hop3Params false
    (hop3SignedPubEntries hop3Cfg innerVk claim)
    evalCoreBankedAirResidual evalCore16LogupLeaves
    innerVk claim none dagRegs

/-- Bridged `Hop 4b` `WhirVerDag` specification (inner `Hop 4a` `WhirVerAir`). -/
abbrev BridgedHop4aDagSpec (cfg4a : WhirVerConfig) (hop4aParams : WhirParams)
    (innerVk claim hop3Vk : Digest64) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  WhirVerDagSpec hop4aParams true
    (hop4WhirVerSignedPubEntries cfg4a innerVk claim hop3Vk)
    evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4a.phaseTable)
    innerVk claim (some hop3Vk) dagRegs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
