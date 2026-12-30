import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Core

/-!
# Parametric `WhirVerFsm` Schedule Emitter (`ScheduleEmit`)

Pure-Lean parametric specification of the `WhirVerFsm` instruction schedule compiled by
`hop4_whir_ver_air.rs::build_hop4_whir_ver` for BOTH direct (`Hop 3 → Hop 4 / Hop 4a`) and
bridged (`Hop 4a → Hop 4b`) configurations, parameterized over `H4MemLayout` (`prod160` / `safe256`).

Every phase and subroutine is emitted as a transparent `List PhaseEntry` via `seqEmit`, so:
1. Indexing `table[base + k]?` inside Hoare-logic proofs reduces definitionally by `rfl` with
   zero string/map lookup overhead.
2. Concrete `WhirVerTables` instantiation in `ProdTables.lean` checks every slice in O(1)
   kernel time (`< 5 GiB` Peak RSS) via `phaseSlice_of_check` and `decide`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air

/-! ## 1. Field Constant Immediates & `seqEmit` DSL -/

def pNeg1 : Nat := 18446744069414584320 -- p - 1 = -1
def pNeg4 : Nat := 18446744069414584317 -- p - 4 = -4
def pInv2M1 : Nat := 9223372034707292160 -- inv2 - 1

/-- Sequential PC-assigning emitter: `seqEmit base [f0, f1, ...]` passes `base + k` to `fk`. -/
def seqEmit (base : Nat) : List (Nat → PhaseEntry) → List PhaseEntry
  | [] => []
  | f :: fs => f base :: seqEmit (base + 1) fs

@[inline] def iOp (op p0 p1 p2 : Nat) : Nat → PhaseEntry :=
  fun pc => PhaseEntry.ofNat op p0 p1 p2 (pc + 1)

@[inline] def iOpTo (op p0 p1 p2 nxt : Nat) : Nat → PhaseEntry :=
  fun _ => PhaseEntry.ofNat op p0 p1 p2 nxt

@[inline] def iLoadE (addr : Nat) : Nat → PhaseEntry := iOp opMLoadE addr 0 0
@[inline] def iLoadY (addr : Nat) : Nat → PhaseEntry := iOp opMLoadY addr 0 0
@[inline] def iStoreE (addr : Nat) : Nat → PhaseEntry := iOp opMStoreE addr 0 0
@[inline] def iStoreETo (addr nxt : Nat) : Nat → PhaseEntry := iOpTo opMStoreE addr 0 0 nxt
@[inline] def iLoadA0 (addr : Nat) : Nat → PhaseEntry := iOp opMLoadA0 addr 0 0
@[inline] def iLoadA0To (addr nxt : Nat) : Nat → PhaseEntry := iOpTo opMLoadA0 addr 0 0 nxt
@[inline] def iStoreA0 (addr : Nat) : Nat → PhaseEntry := iOp opChStoreA0 addr 0 0
@[inline] def iStoreImm (addr imm : Nat) : Nat → PhaseEntry := iOp opMStoreImm addr 0 imm
@[inline] def iStoreImmTo (addr imm nxt : Nat) : Nat → PhaseEntry := iOpTo opMStoreImm addr 0 imm nxt
@[inline] def iMulMem (addr : Nat) : Nat → PhaseEntry := iOp opMMulMem addr 0 0
@[inline] def iAddMem (addr : Nat) : Nat → PhaseEntry := iOp opMLinMem addr 0 1
@[inline] def iSubMem (addr : Nat) : Nat → PhaseEntry := iOp opMLinMem addr 0 pNeg1
@[inline] def iSetA0 (imm : Nat) : Nat → PhaseEntry := iOp opMRegLin regA0 pNeg1 imm
@[inline] def iAddA0 (imm : Nat) : Nat → PhaseEntry := iOp opMRegLin regA0 0 imm
@[inline] def iSubA0 (imm : Nat) : Nat → PhaseEntry :=
  iOp opMRegLin regA0 0 (Goldilocks.order - imm)
@[inline] def iBrEq (imm tgt : Nat) : Nat → PhaseEntry := iOp opMBrEq 0 imm tgt
@[inline] def iBrEqElse (imm taken notTaken : Nat) : Nat → PhaseEntry :=
  iOpTo opMBrEq 0 imm taken notTaken
@[inline] def iCall (ra subPc : Nat) : Nat → PhaseEntry :=
  fun pc => PhaseEntry.ofNat opMStoreImm ra 0 (pc + 1) subPc
@[inline] def iJmp (tgt : Nat) : Nat → PhaseEntry := iOpTo opMRegLin regA0 0 0 tgt

def iRet (ra : Nat) : List (Nat → PhaseEntry) :=
  [iLoadA0 ra, iOp opFsmRetA0 0 0 0]

def iIncMem (addr : Nat) : List (Nat → PhaseEntry) :=
  [iLoadA0 addr, iOp opChStoreA0 addr 0 1]

def iIncMemTo (addr nxt : Nat) : List (Nat → PhaseEntry) :=
  [iLoadA0 addr, iOpTo opChStoreA0 addr 0 1 nxt]

def iCopyReg (reg : Nat) : List (Nat → PhaseEntry) :=
  [iSetA0 0, iOp opMRegLin reg 1 0]

def iStoreIdxFrom (base idxAddr valAddr : Nat) : List (Nat → PhaseEntry) :=
  [iLoadA0 idxAddr, iLoadE valAddr, iOp opMStoreE base 1 0]

def iStoreIdxE (base idxAddr : Nat) : List (Nat → PhaseEntry) :=
  [iLoadA0 idxAddr, iOp opMStoreE base 1 0]

/-- Exact 4–6-cycle `emit_b2_call` matching `hop4_whir_ver_air.rs`. -/
def iB2Call (hAddr : Nat) (tloImm? : Option Nat) (tloAddr : Nat)
    (prevImm? : Option Nat) (prevAddr : Nat) (f0 isFirst : Nat) (goto? : Option Nat) :
    List (Nat → PhaseEntry) :=
  let sTlo := match tloImm? with | some v => [iSetA0 v] | none => [iLoadA0 tloAddr]
  let sPrev := match prevImm? with
    | some v => [iSetA0 v, iOp opChSetE0 0 0 0]
    | none => [iLoadE prevAddr]
  let sCall := match goto? with
    | some tgt => [iOpTo opChB2Call 0 f0 isFirst tgt]
    | none => [iOp opChB2Call 0 f0 isFirst]
  sTlo ++ [iOp opChMovA1 0 0 0] ++ sPrev ++ [iLoadA0 hAddr] ++ sCall

/-! ## 2. `ScheduleParams` & `SubPc` Entry-Point Layout -/

/-- Parameters uniquely determining a `WhirVerFsm` schedule (`k = 3`, `0 < queryPowBits ≤ 32`). -/
structure ScheduleParams where
  L          : H4MemLayout
  p          : WhirParams
  isBridged  : Bool
  b2StartH   : Nat
  memSize    : Nat
  deriving DecidableEq, Repr

namespace ScheduleParams

def mIn (sp : ScheduleParams) : Nat := sp.p.logNumRows
def mHi (sp : ScheduleParams) : Nat := sp.p.logNumRows - 2
def numRounds (sp : ScheduleParams) : Nat := sp.p.numRounds
def fln (sp : ScheduleParams) : Nat := sp.p.logFinalPolyLen
def resLen (sp : ScheduleParams) : Nat := 2 ^ sp.p.logFinalPolyLen
def oodN (sp : ScheduleParams) : Nat := sp.p.oodSamples
def qpow (sp : ScheduleParams) : Nat := sp.p.queryPowBits
def gkrLen (sp : ScheduleParams) : Nat := (gkrLayerSchedule (sp.p.logNumRows + 2)).size
def tailStart (sp : ScheduleParams) : Nat := sp.p.numRounds * sp.p.foldingFactor
def seedHdrLen (sp : ScheduleParams) : Nat := sp.p.encodeSeedHeader.size
def vkPrefixLen (sp : ScheduleParams) : Nat :=
  (if sp.isBridged then 19 else 18) + sp.seedHdrLen
def airU32Len (sp : ScheduleParams) : Nat := (sp.seedHdrLen + 16) / 4
def whirU32Len (sp : ScheduleParams) : Nat := sp.seedHdrLen / 4
def off (sp : ScheduleParams) : Nat := if sp.isBridged then 6 else 0

end ScheduleParams

/-- Entry PCs of every subroutine and major section in `WhirVerFsm` (`off = 0` direct, `6` bridged). -/
structure SubPc where
  phase0      : Nat
  phase1      : Nat
  phase2a     : Nat
  phase2b     : Nat
  phase2c     : Nat
  phase2d     : Nat
  phase3a     : Nat
  phase3b     : Nat
  phase3c     : Nat
  phase3d     : Nat
  phase3e     : Nat
  phase3f     : Nat
  phase3g     : Nat
  acceptPc    : Nat
  failPc      : Nat
  buildBitrev : Nat
  readPub16   : Nat
  readExt5    : Nat
  readDigW8   : Nat
  copyW8      : Nat
  b2Unpack    : Nat
  b2UnpackRaw : Nat
  assertW8Eq  : Nat
  b2PackU32   : Nat
  b2PackW16   : Nat
  b2CompFF    : Nat
  b2StrInit   : Nat
  b2FlushBlk  : Nat
  b2PushU32   : Nat
  b2PushByte  : Nat
  b2PushBSlc  : Nat
  b2PushU32B  : Nat
  b2PushU32S  : Nat
  b2PushExt5  : Nat
  b2StrFin    : Nat
  chInitH     : Nat
  chObsW8     : Nat
  chObsExt5   : Nat
  chFlush     : Nat
  chFlushRaw  : Nat
  chRefillRaw : Nat
  chSampU64   : Nat
  chSampExt5  : Nat
  whirScRnd   : Nat
  eqEval      : Nat
  sampReadOod : Nat
  glueOod     : Nat
  verifyMdag  : Nat
  zeroB2From1 : Nat
  zeroB2From9 : Nat
  zeroB2From10 : Nat
  zeroB2_0To8 : Nat
  zeroB2_1To8 : Nat
  soteFlush   : Nat
  foldBfly    : Nat
  deriving DecidableEq, Repr

/-- Exact canonical `SubPc` table for `off = 0` (direct) or `off = 6` (bridged). -/
def SubPc.ofOffset (off : Nat) : SubPc where
  phase0       := 0
  phase1       := 41
  phase2a      := 73 + off
  phase2b      := 113 + off
  phase2c      := 290 + off
  phase2d      := 348 + off
  phase3a      := 391 + off
  phase3b      := 428 + off
  phase3c      := 475 + off
  phase3d      := 546 + off
  phase3e      := 631 + off
  phase3f      := 738 + off
  phase3g      := 839 + off
  acceptPc     := 969 + off
  failPc       := 971 + off
  buildBitrev  := 973 + off
  readPub16    := 1012 + off
  readExt5     := 1037 + off
  readDigW8    := 1051 + off
  copyW8       := 1072 + off
  b2Unpack     := 1086 + off
  b2UnpackRaw  := 1093 + off
  assertW8Eq   := 1117 + off
  b2PackU32    := 1140 + off
  b2PackW16    := 1155 + off
  b2CompFF     := 1194 + off
  b2StrInit    := 1204 + off
  b2FlushBlk   := 1213 + off
  b2PushU32    := 1236 + off
  b2PushByte   := 1245 + off
  b2PushBSlc   := 1259 + off
  b2PushU32B   := 1275 + off
  b2PushU32S   := 1302 + off
  b2PushExt5   := 1318 + off
  b2StrFin     := 1350 + off
  chInitH      := 1399 + off
  chObsW8      := 1438 + off
  chObsExt5    := 1447 + off
  chFlush      := 1572 + off
  chFlushRaw   := 1575 + off
  chRefillRaw  := 1629 + off
  chSampU64    := 1661 + off
  chSampExt5   := 1681 + off
  whirScRnd    := 1721 + off
  eqEval       := 1761 + off
  sampReadOod  := 1792 + off
  glueOod      := 1818 + off
  verifyMdag   := 1844 + off
  zeroB2From1  := 1922 + off
  zeroB2From9  := 1930 + off
  zeroB2From10 := 1931 + off
  zeroB2_0To8  := 1939 + off
  zeroB2_1To8  := 1940 + off
  soteFlush    := 1950 + off
  foldBfly     := 1978 + off

/-! ## 3. Subroutine Emitters (35 Subroutines, `973+off .. 1999+off`) -/

open H4MemLayout in
def emitFailTrap (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.failPc [iSetA0 0, iOp opFsmHaltAccept 0 0 0]

open H4MemLayout in
def emitSubBuildBitrev (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.buildBitrev
  seqEmit b (
    [ iStoreImm subI0 0, iStoreImm subI1 1,
      -- b+2: sbb_outer
      iLoadE arg2, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 37),
      iLoadA0 arg1, iOp opChMovA1 0 0 0, iLoadA0 subI0, iOp opMRegLin regA1 1 0,
      iOp opMLoadY 0 1 0, iSetA0 0, iOp opChMovIdx 0 0 0,
      -- b+13: sbb_inner
      iLoadA0 subI1, iOp opMRegLin regIdx pNeg1 0, iBrEq 0 (b + 32),
      iLoadA0 arg0, iOp opMRegLin regIdx 1 0, iOp opMLoadE 0 1 0,
      iSetA0 0, iOp opChMovJ 0 0 0, iOp opMHorner constZero 0 0,
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI1, iOp opMRegLin regA1 1 0,
      iOp opMRegLin regIdx 1 0, iOp opMStoreE 0 1 0 ] ++
    iCopyReg regIdx ++
    [ iAddA0 1, iOpTo opChMovIdx 0 0 0 (b + 13),
      -- b+32: sbb_next_b
      iLoadA0 subI1, iOp opMRegLin regA0 1 0, iStoreA0 subI1 ] ++
    iIncMemTo subI0 (b + 2) ++
    -- b+37: sbb_done
    iRet raL0)

open H4MemLayout in
def emitSubReadPub16 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.readPub16
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: srp_loop
      iLoadA0 subI0, iBrEq 4 (b + 23),
      iOp opChMovA1 0 0 0, iLoadA0 arg0, iOp opMRegLin regA1 1 0,
      iOp opChMovJ 0 0 0, iOp opChPubIo 0 0 0, iStoreE subT0, iStoreImm subI1 0,
      -- b+10: srp_u_loop
      iLoadA0 subI1, iBrEq 4 (b + 21),
      iLoadE subT0, iOp opChERotate 0 0 0, iStoreE subT0, iOp opChSetE0 0 0 0,
      iLoadA0 arg1, iOp opMStoreE 0 1 0, iOp opChStoreA0 arg1 0 1 ] ++
    iIncMemTo subI1 (b + 10) ++
    -- b+21: srp_next
    iIncMemTo subI0 (b + 1) ++
    -- b+23: srp_done
    iRet raL0)

open H4MemLayout in
def emitSubReadExt5 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.readExt5
  seqEmit b (
    [ iLoadE constZero,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iStoreE ret0 ] ++ iRet raL0)

open H4MemLayout in
def emitSubReadDigW8 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.readDigW8
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: srd_loop
      iLoadA0 subI0, iBrEq 8 (b + 19),
      iLoadE constZero,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iOp opChWitA0 0 0 0, iOp opChERotate 0 0 0,
      iSetA0 0, iOp opChERotate 0 0 0, iOp opChERotate 0 0 0, iOp opChERotate 0 0 0,
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMStoreE 0 1 0 ] ++
    iIncMemTo subI0 (b + 1) ++
    -- b+19: srd_done
    iRet raL0)

open H4MemLayout in
def emitSubCopyW8 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.copyW8
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: scw_loop
      iLoadA0 subI0, iBrEq 8 (b + 12),
      iOp opChMovIdx 0 0 0, iLoadA0 arg0, iOp opMRegLin regIdx 1 0, iOp opMLoadE 0 1 0,
      iLoadA0 arg1, iOp opMRegLin regIdx 1 0, iOp opMStoreE 0 1 0 ] ++
    iIncMemTo subI0 (b + 1) ++
    -- b+12: scw_done
    iRet raL0)

open H4MemLayout in
def emitSubB2Unpack (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.b2Unpack (
    [ iLoadA0 arg0, iStoreA0 subT1, iLoadA0 arg1, iStoreA0 subT2,
      iCall raL2 pcs.b2UnpackRaw ] ++ iRet raL0)

open H4MemLayout in
def emitSubB2UnpackRaw (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2UnpackRaw
  seqEmit b (
    [ iStoreImm subI2 0,
      -- b+1: sbu_loop
      iLoadA0 subI2, iBrEq 4 (b + 22),
      iOp opChMovJ 0 0 0, iLoadA0 subT1, iOp opChB2ReadOut 0 0 0, iStoreE tmpSt,
      iSetA0 0, iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0,
      iLoadA0 subT2, iOp opMRegLin regJ 1 4, iOp opMStoreE 0 1 0,
      iMulMem constExtX2, iStoreE subT0, iLoadE tmpSt, iSubMem subT0,
      iOp opMRegLin regA0 0 pNeg4, iOp opMStoreE 0 1 0 ] ++
    iIncMemTo subI2 (b + 1) ++
    -- b+22: sbu_done
    iRet raL2)

open H4MemLayout in
def emitSubAssertW8Eq (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.assertW8Eq
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: sawe_loop
      iLoadA0 subI0, iBrEq 8 (b + 21),
      iOp opChMovIdx 0 0 0,
      iLoadA0 arg1, iOp opMRegLin regIdx 2 1, iOp opMLoadE 0 1 0,
      iMulMem constExtX, iStoreE subT0,
      iLoadA0 arg1, iOp opMRegLin regIdx 2 0, iOp opMLoadE 0 1 0,
      iAddMem subT0, iStoreE subT0,
      iLoadA0 arg0, iOp opMRegLin regIdx 1 0, iOp opMLoadE 0 1 0,
      iSubMem subT0, iOp opMrkAssertE0 0 0 0 ] ++
    iIncMemTo subI0 (b + 1) ++
    -- b+21: sawe_done
    iRet raL0)

open H4MemLayout in
def emitSubB2PackU32 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PackU32
  seqEmit b (
    [ iSetA0 0, iOp opChMovIdx 0 0 0 ] ++
    -- b+2: sbuf_mk_loop
    iCopyReg regIdx ++
    [ iBrEq 16 pcs.b2PackW16,
      iOp opMRegLin regIdx 1 1, iOp opMLoadE b2U32Buf 1 0, iMulMem constExtX,
      iOp opMRegLin regA0 0 pNeg1, iOp opMLinMem b2U32Buf 1 1 ] ++
    iCopyReg regIdx ++
    [ iOp opMStoreE b2BlkW 1 0, iAddA0 1, iOpTo opChMovIdx 0 0 0 (b + 2) ])

open H4MemLayout in
def emitSubB2PackW16 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PackW16
  let pair (p : Nat) : List (Nat → PhaseEntry) :=
    [ iLoadE (b2BlkW + 2 * p + 1), iMulMem constExtX2,
      iAddMem (b2BlkW + 2 * p), iOp opChPackU32Pair 0 0 0 ]
  seqEmit b (
    [ iLoadA0 b2NextH, iStoreA0 b2HCur, iOp opChStoreA0 b2NextH 0 26,
      iLoadA0 b2HCur, iOp opMRegLin regA0 7 0 ] ++
    pair 0 ++ pair 1 ++ pair 2 ++ pair 3 ++
    pair 4 ++ pair 5 ++ pair 6 ++ pair 7 ++
    iRet raL2)

open H4MemLayout in
def emitSubB2CompFF (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.b2CompFF (
    [ iCall raL2 pcs.b2PackW16 ] ++
    iB2Call b2HCur none arg0 none arg1 1 1 none ++
    [ iLoadE b2HCur, iStoreE ret0 ] ++ iRet raL0)

open H4MemLayout in
def emitSubB2StrInit (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.b2StrInit (
    [ iStoreImm b2IsFirst 1, iStoreImm b2TLo 0, iStoreImm b2WCnt 0,
      iStoreImm b2ByteAcc 0, iStoreImm b2ByteShift 1,
      iLoadE b2Dom, iStoreE b2HPrev ] ++ iRet raL0)

open H4MemLayout in
def emitSubB2FlushBlk (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2FlushBlk
  seqEmit b (
    [ iLoadE raL2, iStoreE tmpSt, iCall raL2 pcs.b2PackU32,
      iLoadA0 b2TLo, iOp opChStoreA0 b2TLo 0 128,
      iLoadA0 b2IsFirst, iBrEq 1 (b + 12) ] ++
    iB2Call b2HCur none b2TLo none b2HPrev 0 0 (some (b + 17)) ++
    -- b+12: sbuf_c_first
    iB2Call b2HCur none b2TLo none b2HPrev 0 1 none ++
    -- b+17: sbuf_c_done
    [ iLoadE b2HCur, iStoreE b2HPrev, iStoreImm b2IsFirst 0, iStoreImm b2WCnt 0 ] ++
    iRet tmpSt)

open H4MemLayout in
def emitSubB2PushU32 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PushU32
  seqEmit b (
    [ iLoadA0 b2WCnt, iBrEqElse 32 (b + 2) (b + 3),
      iCall raL2 pcs.b2FlushBlk ] ++
    iStoreIdxFrom b2U32Buf b2WCnt subT0 ++
    [ iOp opChStoreA0 b2WCnt 0 1 ] ++ iRet raL1)

open H4MemLayout in
def emitSubB2PushByte (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PushByte
  seqEmit b (
    [ iLoadE subT1, iMulMem b2ByteShift, iAddMem b2ByteAcc, iStoreE b2ByteAcc,
      iLoadA0 b2ByteShift, iBrEq 16777216 (b + 10),
      iOp opMRegLin regA0 255 0, iStoreA0 b2ByteShift ] ++
    iRet raL1 ++
    -- b+10: sbpb_word_full
    [ iLoadE b2ByteAcc, iStoreE subT0, iStoreImm b2ByteAcc 0,
      iStoreImmTo b2ByteShift 1 pcs.b2PushU32 ])

open H4MemLayout in
def emitSubB2PushBSlc (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PushBSlc
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: sbpbs_loop
      iLoadE arg1, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 14),
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadE 0 1 0, iStoreE subT1,
      iCall raL1 pcs.b2PushByte ] ++
    iIncMemTo subI0 (b + 1) ++
    -- b+14: sbpbs_done
    iRet raL0)

open H4MemLayout in
def emitSubB2PushU32B (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PushU32B
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: sbpub_loop
      iLoadE arg1, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 25),
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadA0 0 1 0, iStoreA0 subT2,
      iStoreImm subI1 0,
      -- b+12: sbpub_b_loop
      iLoadA0 subI1, iBrEq 4 (b + 23),
      iLoadA0 subT2, iOp opChSplitU64 splitModeByte 0 0, iStoreA0 subT1 ] ++
    iCopyReg regA1 ++
    [ iStoreA0 subT2, iCall raL1 pcs.b2PushByte ] ++
    iIncMemTo subI1 (b + 12) ++
    -- b+23: sbpub_next
    iIncMemTo subI0 (b + 1) ++
    -- b+25: sbpub_done
    iRet raL0)

open H4MemLayout in
def emitSubB2PushU32S (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PushU32S
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: sbpus_loop
      iLoadE arg1, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 14),
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadE 0 1 0, iStoreE subT0,
      iCall raL1 pcs.b2PushU32 ] ++
    iIncMemTo subI0 (b + 1) ++
    -- b+14: sbpus_done
    iRet raL0)

open H4MemLayout in
def emitSubB2PushExt5 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2PushExt5
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: sbpeu_loop
      iLoadE arg1, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 30),
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadE 0 1 0, iStoreE subT2,
      iStoreImm subI1 0,
      -- b+12: sbpeu_l_loop
      iLoadA0 subI1, iBrEq 5 (b + 28),
      iLoadE subT2, iOp opChERotate 0 0 0, iStoreE subT2,
      iOp opChSplitU64 splitModeU32 0 0, iStoreA0 subT0 ] ++
    iCopyReg regA1 ++
    [ iStoreA0 subT1, iCall raL1 pcs.b2PushU32,
      iLoadE subT1, iStoreE subT0, iCall raL1 pcs.b2PushU32 ] ++
    iIncMemTo subI1 (b + 12) ++
    -- b+28: sbpeu_next
    iIncMemTo subI0 (b + 1) ++
    -- b+30: sbpeu_done
    iRet raL0)

open H4MemLayout in
def emitSubB2StrFin (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.b2StrFin
  seqEmit b (
    [ iStoreImm subT1 0, iLoadA0 b2ByteShift,
      iBrEq 1 (b + 15), iBrEq 256 (b + 6), iBrEq 65536 (b + 7),
      iStoreImmTo subT1 3 (b + 8),
      -- b+6: sbsf_eb1
      iStoreImmTo subT1 1 (b + 8),
      -- b+7: sbsf_eb2
      iStoreImm subT1 2,
      -- b+8: sbsf_push_rem_w
      iLoadA0 b2WCnt, iBrEqElse 32 (b + 10) (b + 11),
      iCall raL2 pcs.b2FlushBlk ] ++
    -- b+11: sbsf_nofl
    iStoreIdxFrom b2U32Buf b2WCnt b2ByteAcc ++
    [ iOpTo opChStoreA0 subI0 0 1 (b + 17),
      -- b+15: sbsf_no_rem_b
      iLoadA0 b2WCnt, iStoreA0 subI0,
      -- b+17: sbsf_pad_loop
      iLoadA0 subI0, iBrEq 32 (b + 23) ] ++
    iStoreIdxFrom b2U32Buf subI0 constZero ++
    [ iOpTo opChStoreA0 subI0 0 1 (b + 17),
      -- b+23: sbsf_pad_done
      iCall raL2 pcs.b2PackU32,
      iLoadA0 b2WCnt, iOp opMRegLin regA0 3 0, iOp opChMovIdx 0 0 0,
      iLoadA0 b2TLo, iOp opMRegLin regIdx 1 0, iOp opChMovIdx 0 0 0,
      iLoadA0 subT1, iOp opMRegLin regIdx 1 0, iStoreA0 subT2,
      iLoadA0 b2IsFirst, iBrEq 1 (b + 40) ] ++
    iB2Call b2HCur none subT2 none b2HPrev 1 0 (some (b + 45)) ++
    -- b+40: sbsf_c_first
    iB2Call b2HCur none subT2 none b2HPrev 1 1 none ++
    -- b+45: sbsf_c_done
    [ iLoadE b2HCur, iStoreE ret0 ] ++ iRet raL0)

open H4MemLayout in
def emitSubChInitH (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chInitH
  seqEmit b (
    [ iLoadA0 arg0, iStoreA0 subT1, iStoreImm subT2 tmpDigW,
      iCall raL2 pcs.b2UnpackRaw, iCall raL2 pcs.zeroB2_0To8, iSetA0 0,
      -- b+6: sci_cp0
      iOp opMLoadE tmpDigW 1 0, iOp opMStoreE (b2BlkW + 9) 1 0,
      iAddA0 1, iBrEqElse 7 (b + 10) (b + 6),
      -- b+10: sci_b0
      iCall raL2 pcs.b2PackW16 ] ++
    iB2Call b2HCur (some 128) 0 (some 1) 0 0 1 none ++
    [ iLoadE b2HCur, iStoreE b2HPrev,
      iLoadE (tmpDigW + 7), iStoreE b2BlkW,
      iCall raL2 pcs.zeroB2From1, iCall raL2 pcs.b2PackW16 ] ++
    iB2Call b2HCur (some 136) 0 none b2HPrev 1 0 none ++
    [ iLoadA0 b2HCur, iStoreA0 subT1, iStoreImm subT2 chStateW,
      iCall raL2 pcs.b2UnpackRaw,
      iStoreImm chRoundId 0, iStoreImm chSqzCtr 0,
      iStoreImm chOutPos 4, iStoreImm chOutHalf 1, iStoreImm chPendCnt 0 ] ++
    iRet raL0)

open H4MemLayout in
def emitSubChObsW8 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chObsW8
  seqEmit b
    [ iStoreImm chOutPos 4, iStoreImm chOutHalf 1, iLoadA0 chPendCnt,
      iBrEq 0 (b + 5), iBrEqElse 1 (b + 7) pcs.failPc,
      -- b+5: sco_p0
      iStoreImm chPendCnt 1, iStoreImmTo arg1 chPend0W pcs.copyW8,
      -- b+7: sco_p1
      iStoreImm chPendCnt 2, iStoreImmTo arg1 chPend1W pcs.copyW8 ]

open H4MemLayout in
def emitSubChObsExt5 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chObsExt5
  let par0Pair (flOff nfOff : Nat) (loadWCnt : Bool) : List (Nat → PhaseEntry) :=
    (if loadWCnt then [iLoadA0 b2WCnt] else []) ++
    [ iBrEqElse 16 (b + flOff) (b + nfOff),
      iCall raL2 pcs.soteFlush,
      iOp opChERotate 0 0 0, iOp opChMovA1 0 0 0,
      iLoadA0 b2PairId, iOp opChPackValPair 0 0 0, iStoreA0 b2PairId,
      iOp opChERotate 0 0 0, iLoadA0 b2WCnt, iOp opChStoreA0 b2WCnt 0 2 ]
  let par1Pair (flOff nfOff : Nat) (discard : Bool) : List (Nat → PhaseEntry) :=
    [ iBrEqElse 16 (b + flOff) (b + nfOff),
      iCall raL2 pcs.soteFlush,
      iOp opChERotate 0 0 0, iOp opChMovA1 0 0 0,
      iLoadA0 b2PairId, iOp opChPackValPair 0 0 0, iStoreA0 b2PairId ] ++
    (if discard then [iOp opChERotate 0 0 0] else []) ++
    [ iLoadA0 b2WCnt, iOp opChStoreA0 b2WCnt 0 2 ]
  seqEmit b (
    [ iLoadA0 arg2, iOp opMRegLin regA0 4 0, iStoreA0 subI2,
      iStoreImm b2IsFirst 1, iStoreImm b2TLo 0, iLoadE arg0, iStoreE b2HPrev,
      iLoadA0 b2NextH, iStoreA0 b2HCur, iOp opChStoreA0 b2NextH 0 26,
      iLoadA0 b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 b2PairId,
      iStoreImm b2WCnt 0, iStoreImm subT1 0, iStoreImm subI0 0,
      -- b+16: sote_e_loop
      iLoadE arg2, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 85),
      iLoadA0 arg1, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadE 0 1 0,
      iLoadA0 subT1, iBrEq 1 (b + 55) ] ++
    par0Pair 29 30 true ++
    par0Pair 39 40 false ++
    [ iBrEqElse 16 (b + 49) (b + 50),
      iCall raL2 pcs.soteFlush,
      iOp opChERotate 0 0 0, iStoreA0 b2ByteAcc, iStoreImm subT1 1 ] ++
    iIncMemTo subI0 (b + 16) ++
    -- b+55: sote_par1
    [ iLoadA0 b2ByteAcc, iOp opChMovA1 0 0 0,
      iLoadA0 b2PairId, iOp opChPackValPair 0 0 0, iStoreA0 b2PairId,
      iOp opChERotate 0 0 0, iLoadA0 b2WCnt, iOp opChStoreA0 b2WCnt 0 2 ] ++
    par1Pair 64 65 true ++
    par1Pair 74 75 false ++
    [ iStoreImm subT1 0 ] ++
    iIncMemTo subI0 (b + 16) ++
    -- b+85: sote_fin
    [ iLoadA0 subT1, iBrEq 0 (b + 95),
      iLoadA0 b2ByteAcc, iOp opChMovA1 0 0 0, iLoadE constZero,
      iLoadA0 b2PairId, iOp opChPackValPair 0 0 0, iStoreA0 b2PairId,
      iLoadA0 b2WCnt, iOp opChStoreA0 b2WCnt 0 2,
      -- b+95: sote_pad_loop
      iLoadA0 b2WCnt, iBrEq 16 (b + 105),
      iSetA0 0, iOp opChMovA1 0 0 0, iLoadE constZero,
      iLoadA0 b2PairId, iOp opChPackValPair 0 0 0, iStoreA0 b2PairId,
      iLoadA0 b2WCnt, iOpTo opChStoreA0 b2WCnt 0 2 (b + 95),
      -- b+105: sote_compress_fin
      iLoadA0 subI2, iOp opMRegLin regA0 7 0, iStoreA0 subT2,
      iLoadA0 b2IsFirst, iBrEq 1 (b + 115) ] ++
    iB2Call b2HCur none subT2 none b2HPrev 1 0 (some (b + 120)) ++
    -- b+115: sote_cf_first
    iB2Call b2HCur none subT2 none b2HPrev 1 1 none ++
    -- b+120: sote_cf_done
    [ iLoadA0 b2HCur, iStoreA0 subT1, iStoreImm subT2 tmpDigW,
      iCall raL2 pcs.b2UnpackRaw, iStoreImmTo arg0 tmpDigW pcs.chObsW8 ])

open H4MemLayout in
def emitSubChFlush (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.chFlush ([ iCall raL1 pcs.chFlushRaw ] ++ iRet raL0)

open H4MemLayout in
def emitSubChFlushRaw (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chFlushRaw
  seqEmit b (
    [ iLoadA0 chPendCnt, iBrEq 0 (b + 52) ] ++
    iIncMem chRoundId ++
    [ iLoadE chRoundId, iStoreE b2BlkW, iSetA0 0,
      -- b+7: scf_cp_st
      iOp opMLoadE chStateW 1 0, iOp opMStoreE (b2BlkW + 1) 1 0,
      iAddA0 1, iBrEqElse 8 (b + 11) (b + 7),
      -- b+11: scf_cp_p0_s
      iSetA0 0,
      -- b+12: scf_cp_p0
      iOp opMLoadE chPend0W 1 0, iOp opMStoreE (b2BlkW + 9) 1 0,
      iAddA0 1, iBrEqElse 7 (b + 16) (b + 12),
      -- b+16: scf_b0_go
      iCall raL2 pcs.b2PackW16 ] ++
    iB2Call b2HCur (some 128) 0 (some 1) 0 0 1 none ++
    [ iLoadE b2HCur, iStoreE b2HPrev,
      iLoadE (chPend0W + 7), iStoreE b2BlkW,
      iCall raL2 pcs.zeroB2From9,
      iLoadA0 chPendCnt, iBrEq 2 (b + 32),
      iCall raL2 pcs.zeroB2_1To8, iStoreImmTo subT1 136 (b + 38),
      -- b+32: scf_pend2
      iSetA0 0,
      -- b+33: scf_cp_p1
      iOp opMLoadE chPend1W 1 0, iOp opMStoreE (b2BlkW + 1) 1 0,
      iAddA0 1, iBrEqElse 8 (b + 37) (b + 33),
      -- b+37: scf_t200
      iStoreImm subT1 200,
      -- b+38: scf_b1_go
      iCall raL2 pcs.b2PackW16 ] ++
    iB2Call b2HCur none subT1 none b2HPrev 1 0 none ++
    [ iLoadA0 b2HCur, iStoreA0 subT1, iStoreImm subT2 chStateW,
      iCall raL2 pcs.b2UnpackRaw,
      iStoreImm chPendCnt 0, iStoreImm chSqzCtr 0,
      iStoreImm chOutPos 4, iStoreImm chOutHalf 1 ] ++
    -- b+52: scf_ret
    iRet raL1)

open H4MemLayout in
def emitSubChRefillRaw (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chRefillRaw
  seqEmit b (
    [ iLoadE chRoundId, iStoreE b2BlkW, iSetA0 0,
      -- b+3: scr_cp_st
      iOp opMLoadE chStateW 1 0, iOp opMStoreE (b2BlkW + 1) 1 0,
      iAddA0 1, iBrEqElse 8 (b + 7) (b + 3),
      -- b+7: scr_ctr
      iLoadE chSqzCtr, iStoreE (b2BlkW + 9),
      iCall raL2 pcs.zeroB2From10, iCall raL2 pcs.b2PackW16 ] ++
    iB2Call b2HCur (some 80) 0 (some 2) 0 1 1 none ++
    [ iSetA0 0,
      -- b+18: scr_out_loop
      iOp opChMovJ 0 0 0, iLoadA0 b2HCur, iOp opChB2ReadOut 0 0 0 ] ++
    iCopyReg regJ ++
    [ iOp opMStoreE chOutW 1 0, iAddA0 1, iBrEqElse 4 (b + 26) (b + 18) ] ++
    -- b+26: scr_out_done
    iIncMem chSqzCtr ++
    [ iStoreImm chOutPos 0, iStoreImm chOutHalf 0 ] ++ iRet raL1)

open H4MemLayout in
def emitSubChSampU64 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chSampU64
  seqEmit b (
    [ iLoadA0 chPendCnt, iBrEq 0 (b + 3), iCall raL1 pcs.chFlushRaw,
      -- b+3: scsu_chk_pos
      iLoadA0 chOutPos, iBrEqElse 4 (b + 5) (b + 10),
      -- b+5: scsu_chk_half
      iLoadA0 chOutHalf, iBrEqElse 1 (b + 9) (b + 7),
      -- b+7: scsu_flip
      iStoreImm chOutHalf 1, iStoreImmTo chOutPos 0 (b + 10),
      -- b+9: scsu_refill
      iCall raL1 pcs.chRefillRaw,
      -- b+10: scsu_pop
      iLoadA0 chOutPos, iOp opMLoadE chOutW 1 0, iOp opChStoreA0 chOutPos 0 1,
      iLoadA0 chOutHalf, iBrEq 0 (b + 17),
      iOp opChERotate 0 0 0, iOp opChERotate 0 0 0,
      -- b+17: scsu_done
      iStoreE ret0 ] ++ iRet raL0)

open H4MemLayout in
def emitSubChSampExt5 (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.chSampExt5
  seqEmit b (
    [ iLoadA0 chPendCnt, iBrEq 0 (b + 3), iCall raL1 pcs.chFlushRaw,
      -- b+3: scse_start
      iStoreImm subI0 0, iLoadE constZero, iStoreE ret0,
      -- b+6: scse_loop
      iLoadA0 subI0, iBrEq 5 (b + 38),
      -- b+8: scse_draw
      iLoadA0 chOutPos, iBrEqElse 4 (b + 10) (b + 15),
      -- b+10: scse_chk_half
      iLoadA0 chOutHalf, iBrEqElse 1 (b + 14) (b + 12),
      -- b+12: scse_flip
      iStoreImm chOutHalf 1, iStoreImmTo chOutPos 0 (b + 15),
      -- b+14: scse_refill
      iCall raL1 pcs.chRefillRaw,
      -- b+15: scse_pop
      iLoadA0 chOutPos, iOp opMLoadE chOutW 1 0, iOp opChStoreA0 chOutPos 0 1,
      iLoadA0 chOutHalf, iBrEq 0 (b + 22),
      iOp opChERotate 0 0 0, iOp opChERotate 0 0 0,
      -- b+22: scse_ext_lo
      iOp opChERotate 0 0 0, iOp opChMovA1 0 0 0,
      iOp opChERotate 0 0 0, iStoreA0 subT0,
      iBrEqElse 4294967295 (b + 27) (b + 30) ] ++
    -- b+27: scse_chk_lo
    iCopyReg regA1 ++
    [ iBrEqElse 0 (b + 30) (b + 8),
      -- b+30: scse_accept
      iLoadA0 subT0, iOp opMRegLin regA0 4294967295 0, iOp opMRegLin regA1 1 0,
      iLoadE ret0, iOp opChERotate 0 0 0, iStoreE ret0 ] ++
    iIncMemTo subI0 (b + 6) ++
    -- b+38: scse_done
    iRet raL0)

open H4MemLayout in
def emitSubWhirScRnd (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.whirScRnd
  seqEmit b (
    [ iLoadE raL0, iStoreE t7, iLoadA0 arg0, iStoreA0 t6,
      iCall raL0 pcs.readExt5, iLoadE ret0, iStoreE b2U32Buf, iStoreE scCoeffs,
      iLoadE claim, iSubMem scCoeffs, iSubMem scCoeffs, iStoreE (scCoeffs + 1),
      iStoreImm t5 1,
      -- b+13: swsc_rd_loop
      iLoadE t6, iSubMem t5, iOp opChGetE0 0 0 0, iBrEq 0 (b + 26),
      iCall raL0 pcs.readExt5 ] ++
    iStoreIdxFrom b2U32Buf t5 ret0 ++
    [ iOp opMStoreE (scCoeffs + 1) 1 0, iLoadE (scCoeffs + 1), iSubMem ret0,
      iStoreE (scCoeffs + 1), iOpTo opChStoreA0 t5 0 1 (b + 13),
      -- b+26: swsc_rd_done
      iStoreImm arg0 8, iStoreImm arg1 b2U32Buf, iLoadA0 t6, iStoreA0 arg2,
      iCall raL0 pcs.chObsExt5, iCall raL0 pcs.chSampExt5,
      iLoadY ret0, iLoadA0 t6, iOp opChMovJ 0 0 0, iLoadE constZero,
      iOp opMHorner scCoeffs 0 0, iStoreE claim ] ++
    iRet t7)

open H4MemLayout in
def emitSubEqEval (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.eqEval
  seqEmit b (
    [ iLoadE constOne, iStoreE ret0, iStoreImm subI0 0,
      -- b+3: seq_loop
      iLoadE arg2, iSubMem subI0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 29),
      iLoadA0 arg0, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadE 0 1 0, iStoreE subT0,
      iLoadA0 arg1, iOp opChMovA1 0 0 0, iLoadA0 subI0,
      iOp opMRegLin regA1 1 0, iOp opMLoadE 0 1 0, iStoreE subT1,
      iMulMem subT0, iStoreE subT2, iAddMem subT2, iAddMem constOne,
      iSubMem subT0, iSubMem subT1, iMulMem ret0, iStoreE ret0 ] ++
    iIncMemTo subI0 (b + 3) ++
    -- b+29: seq_done
    iRet raL0)

open H4MemLayout in
def emitSubSampReadOod (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.sampReadOod
  seqEmit b (
    [ iLoadE raL0, iStoreE t7, iStoreImm t6 0,
      -- b+3: sood_p_loop
      iLoadA0 t6, iBrEq sp.oodN (b + 10),
      iCall raL0 pcs.chSampExt5 ] ++
    iStoreIdxFrom oodPts t6 ret0 ++
    [ iOpTo opChStoreA0 t6 0 1 (b + 3),
      -- b+10: sood_p_done
      iStoreImm t6 0,
      -- b+11: sood_v_loop
      iLoadA0 t6, iBrEq sp.oodN (b + 24),
      iCall raL0 pcs.readExt5 ] ++
    iStoreIdxFrom oodVals t6 ret0 ++
    [ iStoreImm arg0 7, iAddA0 oodVals, iStoreA0 arg1, iStoreImm arg2 1,
      iCall raL0 pcs.chObsExt5 ] ++
    iIncMemTo t6 (b + 11) ++
    -- b+24: sood_v_done
    iRet t7)

open H4MemLayout in
def emitSubGlueOod (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.glueOod
  seqEmit b (
    [ iStoreImm subI0 0,
      -- b+1: sgo_loop
      iLoadA0 subI0, iBrEq sp.oodN (b + 24) ] ++
    iStoreIdxFrom gluedCoeff gluedCnt crPow ++
    [ iLoadA0 subI0, iOp opMLoadE oodPts 1 0 ] ++
    iStoreIdxE gluedY gluedCnt ++
    iStoreIdxFrom gluedStart gluedCnt arg0 ++
    [ iOp opChStoreA0 gluedCnt 0 1,
      iLoadA0 subI0, iOp opMLoadE oodVals 1 0,
      iMulMem crPow, iAddMem claim, iStoreE claim,
      iLoadE crPow, iMulMem combRand, iStoreE crPow ] ++
    iIncMemTo subI0 (b + 1) ++
    -- b+24: sgo_done
    iRet raL0)

open H4MemLayout in
def emitSubVerifyMdag (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.verifyMdag
  let nd := sp.L.nodes
  seqEmit b (
    [ iLoadE raL0, iStoreE t7, iLoadA0 nUnique,
      iOp opChMovIdx 0 0 0, iOp opChMovJ 0 0 0, iLoadY b2NextH,
      -- b+6: mdag_loop
      iOp opChWitA0 0 0 0,
      iBrEq 1 (b + 11), iBrEq 2 (b + 15), iBrEq 0 (b + 19),
      iBrEqElse 3 (b + 48) pcs.failPc,
      -- b+11: mdag_k1
      iOp opChMrkMarkNode nd 0 0, iOp opChMrkMergeSib0 4 0 0,
      iOp opChMrkMergeSib1 4 0 0, iOpTo opMStoreE nd 1 0 (b + 6),
      -- b+15: mdag_k2
      iOp opChMrkMarkNode nd 0 0, iOp opChMrkMergeSib0 0 0 0,
      iOp opChMrkMergeSib1 0 1 0, iOpTo opMStoreE nd 1 0 (b + 6),
      -- b+19: mdag_k0
      iOp opChMrkMarkNode nd 0 0, iStoreE t0,
      iOp opChMrkMarkNode nd 0 0, iStoreE t1,
      iSubMem t0, iOp opChERotate 0 0 0, iOp opChERotate 0 0 0,
      iBrEqElse 0 (b + 27) pcs.failPc,
      -- b+27: mdag_k0_lvl_ok
      iOp opChERotate 0 0 0, iBrEqElse 1 (b + 29) pcs.failPc,
      -- b+29: mdag_k0_idx_ok
      iLoadE t0, iOp opChERotate 0 0 0, iStoreA0 t2,
      iOp opChERotate 0 0 0, iStoreA0 t3,
      iOp opChERotate 0 0 0, iOp opMRegLin regA0 pInv2M1 0, iStoreA0 t4,
      iLoadA0 t1, iStoreA0 t5,
      iLoadE t4, iMulMem constExtX, iAddMem t3, iMulMem constExtX,
      iAddMem t5, iMulMem constExtX, iAddMem t2,
      iOp opChMrkMergeInt 0 0 0, iOpTo opMStoreE nd 1 0 (b + 6) ] ++
    -- b+48: mdag_root
    iCopyReg regJ ++
    [ iBrEqElse 1 (b + 51) pcs.failPc,
      -- b+51: mdag_act_ok
      iLoadE constOne, iSetA0 0, iOp opChMovJ 0 0 0, iOp opMHorner constZero 0 0,
      iStoreE b2NextH, iOp opChMrkMarkNode nd 0 0,
      iBrEqElse 0 (b + 58) pcs.failPc,
      -- b+58: mdag_idx0_ok
      iStoreE t0 ] ++
    iCopyReg regA1 ++
    [ iOp opChSetE0 0 0 0, iSubMem rCurLl, iSubMem constOne, iOp opMrkAssertE0 0 0 0,
      iLoadA0 t0, iStoreA0 subT1, iStoreImm subT2 tmpDigW,
      iCall raL2 pcs.b2UnpackRaw, iStoreImm subI0 0,
      -- b+70: mdag_eq_loop
      iLoadA0 subI0, iBrEq 8 (b + 76),
      iOp opMLoadE tmpDigW 1 0, iOp opMLinMem curRootW 1 pNeg1,
      iOp opMrkAssertE0 0 0 0, iOpTo opChStoreA0 subI0 0 1 (b + 70) ] ++
    -- b+76: mdag_eq_done
    iRet t7)

open H4MemLayout in
def emitZeroB2From1 (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.zeroB2From1 (
    [ iStoreImm (b2BlkW + 1) 0, iStoreImm (b2BlkW + 2) 0, iStoreImm (b2BlkW + 3) 0,
      iStoreImm (b2BlkW + 4) 0, iStoreImm (b2BlkW + 5) 0, iStoreImm (b2BlkW + 6) 0,
      iStoreImm (b2BlkW + 7) 0, iStoreImm (b2BlkW + 8) 0, iStoreImm (b2BlkW + 9) 0,
      iStoreImm (b2BlkW + 10) 0, iStoreImm (b2BlkW + 11) 0, iStoreImm (b2BlkW + 12) 0,
      iStoreImm (b2BlkW + 13) 0, iStoreImm (b2BlkW + 14) 0, iStoreImm (b2BlkW + 15) 0 ] ++
    iRet raL2)

open H4MemLayout in
def emitZeroB2_0To8 (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.zeroB2_0To8 (
    [ iStoreImm (b2BlkW + 0) 0, iStoreImm (b2BlkW + 1) 0, iStoreImm (b2BlkW + 2) 0,
      iStoreImm (b2BlkW + 3) 0, iStoreImm (b2BlkW + 4) 0, iStoreImm (b2BlkW + 5) 0,
      iStoreImm (b2BlkW + 6) 0, iStoreImm (b2BlkW + 7) 0, iStoreImm (b2BlkW + 8) 0 ] ++
    iRet raL2)

open H4MemLayout in
def emitSubSoteFlush (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.soteFlush
  seqEmit b (
    [ iStoreE subT0, iLoadA0 b2TLo, iOp opChStoreA0 b2TLo 0 128,
      iLoadA0 b2IsFirst, iBrEq 1 (b + 10) ] ++
    iB2Call b2HCur none b2TLo none b2HPrev 0 0 (some (b + 15)) ++
    -- b+10: sote_fl_first
    iB2Call b2HCur none b2TLo none b2HPrev 0 1 none ++
    -- b+15: sote_fl_next
    [ iLoadE b2HCur, iStoreE b2HPrev, iStoreImm b2IsFirst 0, iStoreImm b2WCnt 0,
      iLoadA0 b2NextH, iStoreA0 b2HCur, iOp opChStoreA0 b2NextH 0 26,
      iLoadA0 b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 b2PairId, iLoadE subT0 ] ++
    iRet raL2)

open H4MemLayout in
def emitSubFoldBfly (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.foldBfly (
    [ iLoadA0 arg2, iLoadE xCur, iOp opMMulMem 0 1 0, iStoreE t2,
      iOp opMrkInv t2 0 0, iStoreE t3,
      iLoadA0 arg0, iOp opMLoadE 0 1 0, iOp opMLinMem 1 1 1, iMulMem constInv2, iStoreE t4,
      iOp opMLoadE 0 1 0, iOp opMLinMem 1 1 pNeg1, iMulMem t3, iStoreE t5,
      iSetA0 0, iLoadE t4, iOp opMFoldPair t5 0 0,
      iLoadA0 arg1, iOp opMStoreE 0 1 0 ] ++
    iRet raL0)

/-! ## 4. Main Phase Emitters (`Phase 0`, `Phase 1`, `Phase 2a..2d`, `Phase 3a..3g`) -/

open H4MemLayout in
def emitPhase0 (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase0
  let tbl (tBase omOff nbits : Nat) : List (Nat → PhaseEntry) :=
    [ iLoadE constOne, iStoreE tBase,
      iStoreImm arg0 tBase, iStoreImm arg1 (omBits29 + omOff), iStoreImm arg2 nbits,
      iCall raL0 pcs.buildBitrev ]
  seqEmit b (
    [ iStoreImm b2NextH sp.b2StartH,
      iSetA0 0, iOp opChMovJ 0 0 0,
      -- b+3: init_c_loop
      iOp opChDagPop DagReg.constBase 0 0, iOp opMStoreE initConstBase 1 0,
      iAddA0 1, iOp opChMovJ 0 0 0, iBrEqElse nStartupConsts (b + 8) (b + 3),
      -- b+8: init_c_done
      iLoadE constZero, iSetA0 1, iOp opChERotate 0 0 0,
      iSetA0 0, iOp opChERotate 0 0 0, iOp opChERotate 0 0 0, iStoreE constExtX2,
      iOp opChERotate 0 0 0, iStoreE constExtX,
      iLoadE constGen7, iStoreE bitrevT0,
      iStoreImm arg0 bitrevT0, iStoreImm arg1 omBits29, iStoreImm arg2 8,
      iCall raL0 pcs.buildBitrev ] ++
    tbl bitrevT1 8 8 ++ tbl bitrevT2 16 8 ++ tbl bitrevT3 24 5)

open H4MemLayout in
def emitPhase1 (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase1
  let readPub (ioBase dst : Nat) : List (Nat → PhaseEntry) :=
    [ iStoreImm arg0 ioBase, iStoreImm arg1 dst, iCall raL0 pcs.readPub16 ]
  let pubReads :=
    readPub 0 pubInnerVk ++ readPub 4 pubClaimDig ++ readPub 8 pubHop3Vk ++
    (if sp.isBridged then readPub 12 pubHop4aVk else [])
  let pushBase := b + pubReads.length
  let pushCnt := if sp.isBridged then 48 else 32
  let vkPushHop3 :=
    if sp.isBridged then
      [ iStoreImm arg0 pubHop3Vk, iStoreImm arg1 16, iCall raL0 pcs.b2PushU32B ]
    else []
  let vkDst := if sp.isBridged then pubHop4aVk else pubHop3Vk
  seqEmit b (
    pubReads ++
    [ iSetA0 0, iOp opChMovJ 0 0 0,
      -- pushBase+2: push_pub_dag_loop
      iOp opMLoadE pubInnerVk 1 0, iOp opChDagPush DagReg.pubInnerVk 0 1,
      iAddA0 1, iOp opChMovJ 0 0 0,
      iBrEqElse pushCnt (pushBase + 7) (pushBase + 2),
      -- pushBase+7: push_pub_dag_done
      iStoreImm b2Dom 0, iCall raL0 pcs.b2StrInit,
      iStoreImm arg0 vkPrefixBytes, iStoreImm arg1 sp.vkPrefixLen, iCall raL0 pcs.b2PushBSlc,
      iStoreImm arg0 pubInnerVk, iStoreImm arg1 16, iCall raL0 pcs.b2PushU32B ] ++
    vkPushHop3 ++
    [ iCall raL0 pcs.b2StrFin,
      iLoadA0 ret0, iStoreA0 arg0, iStoreImm arg1 tmpDigW, iCall raL0 pcs.b2Unpack,
      iStoreImm arg0 tmpDigW, iStoreImm arg1 vkDst, iCall raL0 pcs.assertW8Eq ])

open H4MemLayout in
def emitPhase2a (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let pubWords := if sp.isBridged then 48 else 32
  seqEmit pcs.phase2a
    [ iStoreImm b2Dom 0, iCall raL0 pcs.b2StrInit,
      iStoreImm arg0 airSeedU32, iStoreImm arg1 sp.airU32Len, iCall raL0 pcs.b2PushU32S,
      iStoreImm arg0 pubInnerVk, iStoreImm arg1 pubWords, iCall raL0 pcs.b2PushU32S,
      iCall raL0 pcs.b2StrFin,
      iLoadA0 ret0, iStoreA0 arg0, iCall raL0 pcs.chInitH,
      iStoreImm arg0 hopRoot0W, iCall raL0 pcs.readDigW8,
      iStoreImm arg0 hopRoot0W, iCall raL0 pcs.chObsW8,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opChDagPush DagReg.alphaLu 0 1,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opChDagPush DagReg.betaBus 0 1,
      iOp opChDagPop DagReg.outPubRat 0 0, iStoreE pubRat,
      iCall raL0 pcs.readExt5, iLoadE ret0, iStoreE vDen, iOp opMrkInv vDen 0 0,
      iStoreImm arg0 8, iStoreImm arg1 vDen, iStoreImm arg2 1, iCall raL0 pcs.chObsExt5,
      iLoadE pubRat, iMulMem vDen, iStoreE vNum, iStoreImm gkrCur 0 ]

open H4MemLayout in
def emitPhase2b (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase2b
  let n0 := gkrCh
  let d0 := gkrCh + 4
  let d0b := gkrCh + 2
  seqEmit b (
    -- b+0: gkr_layer_loop
    [ iLoadA0 gkrCur, iBrEq sp.gkrLen (b + 163),
      iOp opMLoadE gkrLTbl 1 0, iStoreE gkrCurL,
      iOp opMLoadE gkrStepTbl 1 0, iStoreE gkrCurStep,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE lam,
      iMulMem vDen, iAddMem vNum, iStoreE claim,
      iLoadA0 gkrCurStep, iBrEq 2 (b + 16),
      iStoreImm i1 3, iStoreImmTo i2 4 (b + 18),
      -- b+16: gkr_deg5
      iStoreImm i1 5, iStoreImm i2 8,
      -- b+18: gkr_sc_start
      iStoreImm i0 0,
      -- b+19: gkr_sc_loop
      iLoadE gkrCurL, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 30),
      iLoadA0 i1, iStoreA0 arg0, iCall raL0 pcs.whirScRnd ] ++
    iStoreIdxFrom gkrUL i0 ret0 ++
    [ iOpTo opChStoreA0 i0 0 1 (b + 19),
      -- b+30: gkr_sc_done
      iStoreImm i0 0,
      -- b+31: gkr_rdch_loop
      iLoadE i2, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 40),
      iCall raL0 pcs.readExt5 ] ++
    iStoreIdxFrom gkrCh i0 ret0 ++
    [ iOpTo opChStoreA0 i0 0 1 (b + 31),
      -- b+40: gkr_rdch_done
      iStoreImm arg0 8, iStoreImm arg1 gkrCh, iLoadA0 i2, iStoreA0 arg2,
      iCall raL0 pcs.chObsExt5,
      iStoreImm arg0 gkrRCur, iStoreImm arg1 gkrUL, iLoadA0 gkrCurL, iStoreA0 arg2,
      iCall raL0 pcs.eqEval, iLoadE ret0, iStoreE t0,
      iLoadA0 gkrCurStep, iBrEq 1 (b + 136),
      -- 4-ary gate (b+54)
      iLoadE n0, iMulMem (d0 + 1), iStoreE t1,
      iLoadE (n0 + 1), iMulMem d0, iAddMem t1, iStoreE t1,
      iLoadE d0, iMulMem (d0 + 1), iStoreE t2,
      iLoadE (n0 + 2), iMulMem (d0 + 3), iStoreE t3,
      iLoadE (n0 + 3), iMulMem (d0 + 2), iAddMem t3, iStoreE t3,
      iLoadE (d0 + 2), iMulMem (d0 + 3), iStoreE t4,
      iLoadE t1, iMulMem t4, iStoreE t5,
      iLoadE t3, iMulMem t2, iAddMem t5, iStoreE t5,
      iLoadE t2, iMulMem t4, iMulMem lam, iAddMem t5,
      iMulMem t0, iSubMem claim, iOp opMrkAssertE0 0 0 0,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE t1,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE t2,
      iSetA0 0,
      -- foldQuad n0 -> vNum
      iLoadY t1, iLoadE n0, iOp opMFoldPair (n0 + 1) 0 0, iStoreE t3,
      iLoadE (n0 + 2), iOp opMFoldPair (n0 + 3) 0 0, iStoreE t4,
      iLoadY t2, iLoadE t3, iOp opMFoldPair t4 0 0, iStoreE vNum,
      -- foldQuad d0 -> vDen
      iLoadY t1, iLoadE d0, iOp opMFoldPair (d0 + 1) 0 0, iStoreE t3,
      iLoadE (d0 + 2), iOp opMFoldPair (d0 + 3) 0 0, iStoreE t4,
      iLoadY t2, iLoadE t3, iOp opMFoldPair t4 0 0, iStoreE vDen,
      -- b+117: gkr_cp_start
      iStoreImm i0 0,
      -- b+118: gkr_cp_loop
      iLoadE gkrCurL, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 130),
      iLoadA0 i0, iOp opMLoadE gkrUL 1 0, iOp opChMovA1 0 0 0,
      iLoadA0 gkrCurStep, iOp opMRegLin regA1 1 0, iOp opMStoreE gkrRCur 1 0 ] ++
    iIncMemTo i0 (b + 118) ++
    -- b+130: gkr_cp_done
    [ iLoadE t1, iStoreE gkrRCur, iLoadA0 gkrCurStep, iBrEq 1 (b + 161),
      iLoadE t2, iStoreETo (gkrRCur + 1) (b + 161),
      -- b+136: gkr_step1 (binary gate)
      iLoadE n0, iMulMem (d0b + 1), iStoreE t1,
      iLoadE (n0 + 1), iMulMem d0b, iAddMem t1, iStoreE t1,
      iLoadE d0b, iMulMem (d0b + 1), iMulMem lam, iAddMem t1,
      iMulMem t0, iSubMem claim, iOp opMrkAssertE0 0 0 0,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE t1,
      iSetA0 0, iLoadY t1,
      iLoadE n0, iOp opMFoldPair (n0 + 1) 0 0, iStoreE vNum,
      iLoadE d0b, iOp opMFoldPair (d0b + 1) 0 0, iStoreETo vDen (b + 117) ] ++
    -- b+161: gkr_layer_next
    iIncMemTo gkrCur b ++
    -- b+163: gkr_layer_done
    [ iSetA0 0, iOp opChMovJ 0 0 0,
      -- b+165: push_rslot_loop
      iOp opMLoadE gkrRCur 1 0, iOp opChDagPush DagReg.rSlot 0 1,
      iAddA0 1, iOp opChMovJ 0 0 0, iBrEqElse 4 (b + 170) (b + 165),
      -- b+170: push_rslot_done
      iSetA0 0, iOp opChMovJ 0 0 0,
      -- b+172: push_rhilu_loop
      iOp opMLoadE (gkrRCur + 4) 1 0, iOp opChDagPush DagReg.rHiLu 0 1,
      iAddA0 1, iOp opChMovJ 0 0 0, iBrEqElse sp.mHi (b + 177) (b + 172) ])

open H4MemLayout in
def emitPhase2c (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase2c
  seqEmit b
    [ iStoreImm i0 0,
      -- b+1: air_tau_loop
      iLoadA0 i0, iBrEq sp.mHi (b + 9),
      iCall raL0 pcs.chSampExt5, iLoadA0 i0, iOp opChMovJ 0 0 0,
      iLoadE ret0, iOp opChDagPush DagReg.tauHi 0 1, iOpTo opChStoreA0 i0 0 1 (b + 1),
      -- b+9: air_tau_done
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opChDagPush DagReg.zeta 0 1,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opChDagPush DagReg.lamNum 0 1, iMulMem vNum, iStoreE claim,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opChDagPush DagReg.lamDen 0 1, iMulMem vDen, iAddMem claim, iStoreE claim,
      iStoreImm i0 0,
      -- b+30: air_sc_loop
      iLoadA0 i0, iBrEq sp.mHi (b + 39),
      iStoreImm arg0 5, iCall raL0 pcs.whirScRnd,
      iLoadA0 i0, iOp opChMovJ 0 0 0, iLoadE ret0,
      iOp opChDagPush DagReg.zHi 0 1, iOpTo opChStoreA0 i0 0 1 (b + 30),
      -- b+39: air_sc_done
      iStoreImm i0 0,
      -- b+40: air_rd120_loop
      iLoadA0 i0, iBrEq 120 (b + 49),
      iCall raL0 pcs.readExt5, iLoadA0 i0, iOp opChMovJ 0 0 0,
      iLoadE ret0, iOp opChDagPush DagReg.flat120 0 1,
      iOp opMStoreE flat120 1 0, iOpTo opChStoreA0 i0 0 1 (b + 40),
      -- b+49: air_rd120_done
      iStoreImm arg0 8, iStoreImm arg1 flat120, iStoreImm arg2 120,
      iCall raL0 pcs.chObsExt5,
      iSetA0 0, iOp opChMovJ 0 0 0, iOp opChDagPop DagReg.outAirRhs 0 0,
      iSubMem claim, iOp opMrkAssertE0 0 0 0 ]

open H4MemLayout in
def emitPhase2d (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase2d
  seqEmit b
    [ iStoreImm i0 0,
      -- b+1: sh_ch7_loop
      iLoadA0 i0, iBrEq 7 (b + 9),
      iCall raL0 pcs.chSampExt5, iLoadA0 i0, iOp opChMovJ 0 0 0,
      iLoadE ret0, iOp opChDagPush DagReg.z0 0 1, iOpTo opChStoreA0 i0 0 1 (b + 1),
      -- b+9: sh_ch7_done
      iSetA0 0, iOp opChMovJ 0 0 0, iOp opChDagPop DagReg.outShiftClaim 0 0, iStoreE claim,
      iStoreImm i0 0,
      -- b+14: sh_sc_loop
      iLoadA0 i0, iBrEq sp.mIn (b + 24),
      iStoreImm arg0 2, iCall raL0 pcs.whirScRnd,
      iLoadA0 i0, iOp opChMovJ 0 0 0, iLoadE ret0,
      iOp opChDagPush DagReg.zWhir 0 1, iOp opMStoreE zWhir 1 0,
      iOpTo opChStoreA0 i0 0 1 (b + 14),
      -- b+24: sh_sc_done
      iStoreImm i0 0,
      -- b+25: sh_tgt_loop
      iLoadA0 i0, iBrEq 20 (b + 34),
      iCall raL0 pcs.readExt5, iLoadA0 i0, iOp opChMovJ 0 0 0,
      iLoadE ret0, iOp opChDagPush DagReg.targets 0 1,
      iOp opMStoreE targets 1 0, iOpTo opChStoreA0 i0 0 1 (b + 25),
      -- b+34: sh_tgt_done
      iStoreImm arg0 8, iStoreImm arg1 targets, iStoreImm arg2 20,
      iCall raL0 pcs.chObsExt5,
      iSetA0 0, iOp opChMovJ 0 0 0, iOp opChDagPop DagReg.outShiftRhs 0 0,
      iSubMem claim, iOp opMrkAssertE0 0 0 0 ]

open H4MemLayout in
def emitPhase3a (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  seqEmit pcs.phase3a
    [ iStoreImm b2Dom 0, iCall raL0 pcs.b2StrInit,
      iStoreImm arg0 whirSeedU32, iStoreImm arg1 sp.whirU32Len, iCall raL0 pcs.b2PushU32S,
      iStoreImm arg0 zWhir, iStoreImm arg1 sp.mIn, iCall raL0 pcs.b2PushExt5,
      iStoreImm arg0 targets, iStoreImm arg1 20, iCall raL0 pcs.b2PushExt5,
      iCall raL0 pcs.b2StrFin,
      iLoadA0 ret0, iStoreA0 arg0, iCall raL0 pcs.chInitH,
      iStoreImm arg0 hopRoot0W, iStoreImm arg1 curRootW, iCall raL0 pcs.copyW8,
      iStoreImm arg0 curRootW, iCall raL0 pcs.chObsW8,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE batchGamma,
      iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opChDagPush DagReg.batchGamma 0 1, iOp opChDagPop DagReg.outWhirInitClaim 0 0,
      iStoreE claim,
      iStoreImm gluedCnt 0, iStoreImm allAlphasLen 0,
      iCall raL0 pcs.sampReadOod, iCall raL0 pcs.chSampExt5,
      iLoadE ret0, iStoreE combRand, iStoreE crPow,
      iStoreImm arg0 0, iCall raL0 pcs.glueOod ]

open H4MemLayout in
def emitPhase3b (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase3b
  let rDone := pcs.phase3g + 58
  let afterCommit := pcs.phase3c
  seqEmit b (
    [ iStoreImm rCur 0,
      -- b+1: whir_r_loop
      iLoadA0 rCur, iBrEq sp.numRounds rDone,
      iOp opMLoadE rQ 1 0, iStoreE rCurQ,
      iOp opMLoadE rLl 1 0, iStoreE rCurLl,
      iOp opMLoadE rTwoLl 1 0, iStoreE rCurTwoLl,
      iOp opMLoadE rRemBits 1 0, iStoreE rCurRemBits,
      iOp opMLoadE rFs 1 0, iStoreE rCurFs,
      iStoreImm i0 0,
      -- b+14: whir_r_sc
      iLoadA0 i0, iBrEq 3 (b + 27),
      iStoreImm arg0 2, iCall raL0 pcs.whirScRnd ] ++
    iStoreIdxFrom roundAlphas i0 ret0 ++
    iStoreIdxFrom allAlphas allAlphasLen ret0 ++
    [ iOp opChStoreA0 allAlphasLen 0 1 ] ++
    iIncMemTo i0 (b + 14) ++
    -- b+27: whir_r_sc_done
    [ iLoadA0 rCur, iBrEq (sp.numRounds - 1) (b + 35),
      iStoreImm arg0 nextRootW, iCall raL0 pcs.readDigW8,
      iStoreImm arg0 nextRootW, iCall raL0 pcs.chObsW8,
      iCall raL0 pcs.sampReadOod, iJmp afterCommit,
      -- b+35: whir_r_read_res
      iStoreImm i0 0,
      -- b+36: whir_res_rd
      iLoadA0 i0, iBrEq sp.resLen (b + 43),
      iCall raL0 pcs.readExt5 ] ++
    iStoreIdxFrom residual i0 ret0 ++
    [ iOpTo opChStoreA0 i0 0 1 (b + 36),
      -- b+43: whir_res_done
      iStoreImm arg0 8, iStoreImm arg1 residual, iStoreImm arg2 sp.resLen,
      iCall raL0 pcs.chObsExt5 ])

open H4MemLayout in
/-- Phase 3c: PoW (`0 < qpow ≤ 32`) + query sampling (`q_rem_loop`). -/
def emitPhase3c (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase3c
  seqEmit b (
    [ iCall raL0 pcs.chFlush,
      iOp opChWitA0 0 0 0, iOp opChSplitU64 splitModeU32 0 0, iStoreA0 t0 ] ++
    iCopyReg regA1 ++
    [ iOp opChSetE0 0 0 0, iMulMem constExtX, iAddMem t0, iStoreE b2BlkW,
      iStoreImm arg0 chStateW, iStoreImm arg1 (b2BlkW + 1), iCall raL0 pcs.copyW8,
      iCall raL2 pcs.zeroB2From9,
      iStoreImm arg0 72, iStoreImm arg1 6, iCall raL0 pcs.b2CompFF,
      iSetA0 0, iOp opChMovJ 0 0 0, iLoadA0 ret0, iOp opChB2ReadOut 0 0 0,
      iOp opChERotate 0 0 0, iOp opChMovIdx 0 0 0, iOp opChERotate 0 0 0, iStoreA0 t2,
      iStoreImm i0 sp.qpow,
      -- b+26: pow_lo_loop
      iLoadA0 i0, iBrEq 0 (b + 36),
      iOp opChStoreA0 i0 0 pNeg1 ] ++
    iCopyReg regIdx ++
    [ iOp opChSplitU64 splitModeBit 0 0, iBrEqElse 0 (b + 33) pcs.failPc ] ++
    -- b+33: pow_lo_ok
    iCopyReg regA1 ++
    [ iOpTo opChMovIdx 0 0 0 (b + 26),
      -- b+36: pow_lo_done
      iLoadA0 ret0, iStoreA0 arg0, iStoreImm arg1 tmpDigW, iCall raL0 pcs.b2Unpack,
      iStoreImm arg0 tmpDigW, iCall raL0 pcs.chObsW8,
      iStoreImm i0 0,
      -- b+43: whir_q_loop
      iLoadE rCurQ, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 71),
      iCall raL0 pcs.chSampU64,
      iOp opChWitA0 0 0 0, iStoreA0 t1, iOp opChMovA1 0 0 0,
      iLoadA0 rCurRemBits, iStoreA0 i1,
      -- b+53: q_rem_loop
      iBrEq 0 (b + 59),
      iOp opChStoreA0 i1 0 pNeg1 ] ++
    iCopyReg regA1 ++
    [ iOp opChSplitU64 splitModeBit 0 0, iLoadA0To i1 (b + 53) ] ++
    -- b+59: q_rem_chk0
    iCopyReg regA1 ++
    [ iBrEqElse 0 (b + 62) pcs.failPc,
      -- b+62: q_rem_ok
      iLoadE t1, iMulMem rCurTwoLl, iStoreE t2,
      iLoadA0 ret0, iOp opChSetE0 0 0 0, iSubMem t2 ] ++
    iStoreIdxE queries i0 ++
    [ iOpTo opChStoreA0 i0 0 1 (b + 43) ])

open H4MemLayout in
/-- Phase 3d: `n_unique` check, `whir_u_loop` header, and `r == 0` 1-pass leaf hashing. -/
def emitPhase3d (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase3d
  let leafHashed := pcs.phase3f
  let uDone := pcs.phase3f + 71
  let r1Start := pcs.phase3e
  let r0Pair : List (Nat → PhaseEntry) :=
    [ iOp opMrkLeafR0Even cosetBuf 1 0, iOp opMrkLeafR0Odd cosetBuf 1 0 ]
  seqEmit b (
    [ iOp opChWitA0 0 0 0, iBrEq 0 pcs.failPc, iStoreA0 nUnique,
      iOp opChSplitU64 splitModeByte 0 0 ] ++
    iCopyReg regA1 ++
    [ iBrEqElse 0 (b + 7) pcs.failPc,
      -- b+7: nu_ok
      iStoreImm i0 0,
      -- b+8: whir_u_loop
      iLoadE nUnique, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 uDone,
      iOp opChWitA0 0 0 0, iStoreA0 t0, iOp opChSetE0 0 0 0,
      iMulMem constExtX, iAddMem rCur, iAddMem constOne ] ++
    iStoreIdxE sp.L.leafTag i0 ++
    [ iLoadE constZero, iSetA0 0,
      -- b+22: coset_z_loop
      iOp opMStoreE cosetBuf 1 0, iAddA0 1, iBrEqElse 8 (b + 25) (b + 22),
      -- b+25: coset_z_done
      iLoadA0 rCur, iBrEqElse 0 (b + 27) r1Start,
      -- b+27: leaf_r0_start
      iLoadY constOne, iStoreImm t6 3, iStoreImm i1 0, iStoreImm t7 0,
      -- b+31: r0_blk_loop
      iLoadA0 i1, iBrEq 10 leafHashed,
      iLoadA0 t7, iOp opChStoreA0 t7 0 128,
      iLoadA0 b2NextH, iStoreA0 b2HCur, iOp opChStoreA0 b2NextH 0 26,
      iLoadA0 b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 b2PairId,
      iStoreImm i2 0,
      -- b+42: r0_col_loop
      iLoadA0 i2, iBrEq 2 (b + 63),
      iLoadE b2PairId, iSetA0 0 ] ++
    r0Pair ++ r0Pair ++ r0Pair ++ r0Pair ++
    [ iStoreE b2PairId, iLoadE batchGamma, iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opMHorner constZero 0 0, iStoreE t5, iLoadY t5 ] ++
    iIncMemTo i2 (b + 42) ++
    -- b+63: r0_col_done
    [ iLoadA0 i1, iBrEq 0 (b + 71), iBrEq 9 (b + 76) ] ++
    iB2Call b2HCur none t7 none t6 0 0 (some (b + 81)) ++
    -- b+71: r0_b_first
    iB2Call b2HCur none t7 none t6 0 1 (some (b + 81)) ++
    -- b+76: r0_b_last
    iB2Call b2HCur none t7 none t6 1 0 none ++
    -- b+81: r0_b_next
    [ iLoadE b2HCur, iStoreE t6 ] ++
    iIncMemTo i1 (b + 31))

open H4MemLayout in
/-- Phase 3e: `r > 0` leaf hashing (`40` base vals = `3` BLAKE2b blocks → `COSET_BUF[0..8]`). -/
def emitPhase3e (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase3e
  let leafHashed := pcs.phase3f
  let r1Pair : List (Nat → PhaseEntry) :=
    [ iOp opMrkLeafR0Even leafVals 1 0, iOp opMrkLeafR0Odd leafVals 1 0 ]
  seqEmit b (
    [ iLoadE constZero, iSetA0 0,
      -- b+2: r1_zero_loop
      iOp opMStoreE leafVals 1 0, iAddA0 1, iBrEqElse 40 (b + 5) (b + 2),
      -- b+5: r1_zero_done
      iLoadY constOne, iStoreImm t6 3, iStoreImm i1 0, iStoreImm t7 0,
      -- b+9: r1_blk_loop
      iLoadA0 i1, iBrEq 3 (b + 82),
      iLoadA0 b2NextH, iStoreA0 b2HCur, iOp opChStoreA0 b2NextH 0 26,
      iLoadA0 b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 b2PairId,
      iLoadA0 i1, iBrEq 2 (b + 52),
      iLoadE b2PairId, iLoadA0 t7 ] ++
    r1Pair ++ r1Pair ++ r1Pair ++ r1Pair ++
    r1Pair ++ r1Pair ++ r1Pair ++ r1Pair ++
    [ iStoreA0 t7, iOp opMRegLin regA0 7 0, iStoreA0 t5,
      iLoadA0 i1, iBrEq 0 (b + 47) ] ++
    iB2Call b2HCur none t5 none t6 0 0 (some (b + 78)) ++
    -- b+47: r1_b_first
    iB2Call b2HCur none t5 none t6 0 1 (some (b + 78)) ++
    -- b+52: r1_blk_last
    [ iLoadE b2PairId, iLoadA0 t7 ] ++
    r1Pair ++ r1Pair ++ r1Pair ++ r1Pair ++
    [ iOp opChGetE0 0 0 0, iOp opChMovIdx 0 0 0, iSetA0 0,
      iOp opChMovA1 0 0 0, iOp opChSetE0 0 0 0 ] ++
    iCopyReg regIdx ++
    [ iOp opChPackValPair 0 0 0, iOp opChPackValPair 0 0 0,
      iOp opChPackValPair 0 0 0, iOp opChPackValPair 0 0 0 ] ++
    iB2Call b2HCur (some 320) 0 none t6 1 0 none ++
    -- b+78: r1_b_next
    [ iLoadE b2HCur, iStoreE t6 ] ++
    iIncMemTo i1 (b + 9) ++
    -- b+82: r1_unpack
    [ iStoreImm i1 0, iStoreImm i2 0,
      -- b+84: r1_upk_loop
      iLoadA0 i1, iBrEq 8 leafHashed,
      iLoadE constZero, iLoadA0 i2,
      iOp opMLoadA0 leafVals 1 0, iOp opChERotate 0 0 0, iLoadA0 i2,
      iOp opMLoadA0 (leafVals + 1) 1 0, iOp opChERotate 0 0 0, iLoadA0 i2,
      iOp opMLoadA0 (leafVals + 2) 1 0, iOp opChERotate 0 0 0, iLoadA0 i2,
      iOp opMLoadA0 (leafVals + 3) 1 0, iOp opChERotate 0 0 0, iLoadA0 i2,
      iOp opMLoadA0 (leafVals + 4) 1 0, iOp opChERotate 0 0 0 ] ++
    iStoreIdxE cosetBuf i1 ++
    [ iOp opChStoreA0 i1 0 1, iLoadA0 i2, iOpTo opChStoreA0 i2 0 5 (b + 84) ])

open H4MemLayout in
/-- Phase 3f: `leaf_hashed` (`NODES` init, `BITREV_T0..T3`, `fold_coset`, `verifyMdag`, `whir_map_loop`). -/
def emitPhase3f (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase3f
  let uLoop := pcs.phase3d + 8
  seqEmit b (
    -- b+0: leaf_hashed
    [ iLoadA0 t6, iOp opChMovA1 0 0 0, iLoadA0 t0, iOp opChMovIdx 0 0 0,
      iLoadE constZero, iSetA0 1, iOp opChERotate 0 0 0 ] ++
    iCopyReg regA1 ++
    [ iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0 ] ++
    iCopyReg regIdx ++
    [ iOp opChERotate 0 0 0, iSetA0 0, iOp opChERotate 0 0 0 ] ++
    iStoreIdxE sp.L.nodes i0 ++
    [ iLoadA0 t0, iOp opChSplitU64 splitModeByte 0 0, iOp opMLoadE bitrevT0 1 0 ] ++
    iCopyReg regA1 ++
    [ iOp opChSplitU64 splitModeByte 0 0, iOp opMMulMem bitrevT1 1 0 ] ++
    iCopyReg regA1 ++
    [ iOp opChSplitU64 splitModeByte 0 0, iOp opMMulMem bitrevT2 1 0 ] ++
    iCopyReg regA1 ++
    [ iOp opMMulMem bitrevT3 1 0, iStoreE xCur,
      iStoreImm i1 0, iStoreImm i2 4, iStoreImm arg2 twid2x,
      -- b+37: fc_s_loop
      iLoadA0 i1, iBrEq 3 (b + 64),
      iOp opMLoadY roundAlphas 1 0,
      iStoreImm arg0 cosetBuf, iStoreImm arg1 cosetBuf,
      iLoadA0 i2, iStoreA0 t6,
      -- b+44: fc_i_loop
      iLoadA0 t6, iBrEq 0 (b + 54),
      iOp opChStoreA0 t6 0 pNeg1, iCall raL0 pcs.foldBfly,
      iLoadA0 arg0, iOp opChStoreA0 arg0 0 2 ] ++
    iIncMem arg1 ++
    iIncMemTo arg2 (b + 44) ++
    -- b+54: fc_s_next
    [ iLoadE xCur, iMulMem xCur, iStoreE xCur,
      iLoadA0 i2, iOp opChSplitU64 splitModeBit 0 0 ] ++
    iCopyReg regA1 ++
    [ iStoreA0 i2 ] ++
    iIncMemTo i1 (b + 37) ++
    -- b+64: fc_done
    iStoreIdxFrom sp.L.leafFv i0 cosetBuf ++
    iStoreIdxFrom sp.L.leafY i0 xCur ++
    [ iOpTo opChStoreA0 i0 0 1 uLoop,
      -- b+71: whir_u_done
      iCall raL0 pcs.verifyMdag,
      iStoreImm i0 0,
      -- b+73: whir_map_loop
      iLoadE rCurQ, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 101),
      iOp opChWitA0 0 0 0, iStoreA0 t0, iOp opChSplitU64 splitModeByte 0 0 ] ++
    iCopyReg regA1 ++
    [ iBrEqElse 0 (b + 83) pcs.failPc,
      -- b+83: map_s_ok
      iLoadA0 i0, iOp opMLoadE queries 1 0, iMulMem constExtX,
      iAddMem rCur, iAddMem constOne, iStoreE t1,
      iLoadA0 t0, iOp opMLoadE sp.L.leafTag 1 0, iSubMem t1, iOp opMrkAssertE0 0 0 0,
      iOp opMLoadE sp.L.leafFv 1 0 ] ++
    iStoreIdxE sp.L.roundFvs i0 ++
    [ iLoadA0 t0, iOp opMLoadE sp.L.leafY 1 0 ] ++
    iStoreIdxE sp.L.roundYs i0 ++
    [ iOpTo opChStoreA0 i0 0 1 (b + 73) ])

open H4MemLayout in
/-- Phase 3g: Glue/final Horner, tail `fln` sumchecks, `whir_tw_loop`, `mle_outer`, terminal assert + accept! -/
def emitPhase3g (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  let b := pcs.phase3g
  let rLoop := pcs.phase3b + 1
  seqEmit b (
    [ iLoadA0 rCur, iBrEq (sp.numRounds - 1) (b + 39),
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE combRand, iStoreE crPow,
      iLoadA0 rCurFs, iStoreA0 arg0, iCall raL0 pcs.glueOod,
      iStoreImm i0 0,
      -- b+10: whir_gl_loop
      iLoadE rCurQ, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 35) ] ++
    iStoreIdxFrom gluedCoeff gluedCnt crPow ++
    [ iLoadA0 i0, iOp opMLoadE sp.L.roundYs 1 0 ] ++
    iStoreIdxE gluedY gluedCnt ++
    iStoreIdxFrom gluedStart gluedCnt rCurFs ++
    [ iOp opChStoreA0 gluedCnt 0 1,
      iLoadA0 i0, iOp opMLoadE sp.L.roundFvs 1 0,
      iMulMem crPow, iAddMem claim, iStoreE claim,
      iLoadE crPow, iMulMem combRand, iStoreE crPow ] ++
    iIncMemTo i0 (b + 10) ++
    -- b+35: whir_gl_done
    [ iStoreImm arg0 nextRootW, iStoreImm arg1 curRootW,
      iCall raL0 pcs.copyW8, iJmp (b + 56),
      -- b+39: whir_r_final_horner
      iStoreImm i0 0,
      -- b+40: whir_fh_loop
      iLoadE rCurQ, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 56),
      iLoadA0 i0, iOp opMLoadY sp.L.roundYs 1 0,
      iLoadE constZero, iSetA0 (sp.resLen - 1), iOp opChMovJ 0 0 0,
      iOp opMHorner residual 0 0, iStoreE t0,
      iLoadA0 i0, iOp opMLoadE sp.L.roundFvs 1 0, iSubMem t0,
      iOp opMrkAssertE0 0 0 0, iOpTo opChStoreA0 i0 0 1 (b + 40) ] ++
    -- b+56: whir_r_next
    iIncMemTo rCur rLoop ++
    -- b+58: whir_r_done
    [ iStoreImm i0 0,
      -- b+59: whir_tail_sc_loop
      iLoadA0 i0, iBrEq sp.fln (b + 69),
      iStoreImm arg0 2, iCall raL0 pcs.whirScRnd ] ++
    iStoreIdxFrom allAlphas allAlphasLen ret0 ++
    [ iOp opChStoreA0 allAlphasLen 0 1 ] ++
    iIncMemTo i0 (b + 59) ++
    -- b+69: whir_tail_sc_done
    [ iStoreImm arg0 zWhir, iStoreImm arg1 allAlphas, iStoreImm arg2 sp.mIn,
      iCall raL0 pcs.eqEval, iLoadE ret0, iStoreE twAcc,
      iStoreImm i0 0,
      -- b+76: whir_tw_loop
      iLoadE gluedCnt, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (b + 98),
      iLoadE constOne, iStoreE pwAcc,
      iLoadA0 i0, iOp opMLoadY gluedY 1 0, iOp opMLoadA0 gluedStart 1 0,
      iOp opChMovJ 0 0 0,
      -- b+86: pw_var_loop
      iOp opMPwTerm allAlphas 0 0, iMulMem pwAcc, iStoreE pwAcc,
      iOp opMYSq 0 0 0, iOp opMRegLin regJ 1 0, iBrEqElse sp.mIn (b + 92) (b + 86),
      -- b+92: pw_var_done
      iLoadA0 i0, iOp opMLoadE gluedCoeff 1 0, iMulMem pwAcc,
      iAddMem twAcc, iStoreE twAcc, iOpTo opChStoreA0 i0 0 1 (b + 76),
      -- b+98: whir_tw_done
      iStoreImm i1 0, iStoreImm i2 (2 ^ (sp.fln - 1)),
      -- b+100: mle_outer
      iLoadA0 i1, iBrEq sp.fln (b + 126),
      iOp opMLoadY (allAlphas + sp.tailStart) 1 0, iSetA0 0, iOp opChMovIdx 0 0 0,
      -- b+105: mle_inner
      iLoadA0 i2, iOp opMRegLin regIdx pNeg1 0, iBrEq 0 (b + 119) ] ++
    iCopyReg regIdx ++
    [ iOp opMRegLin regIdx 1 0, iOp opMLoadE residual 1 0, iAddA0 1,
      iOp opMFoldPair residual 0 0 ] ++
    iCopyReg regIdx ++
    [ iOp opMStoreE residual 1 0, iAddA0 1, iOpTo opChMovIdx 0 0 0 (b + 105),
      -- b+119: mle_next_s
      iLoadA0 i2, iOp opChSplitU64 splitModeBit 0 0 ] ++
    iCopyReg regA1 ++
    [ iStoreA0 i2 ] ++
    iIncMemTo i1 (b + 100) ++
    -- b+126: mle_done
    [ iLoadE twAcc, iMulMem residual, iSubMem claim, iOp opMrkAssertE0 0 0 0,
      -- b+130 = acceptPc:
      iSetA0 1, iOp opFsmHaltAccept 0 0 0 ])

/-! ## 5. Bundled `ScheduleSlices` Predicate -/

/-- Complete slice specification asserting that `table` implements every phase, fail trap,
and subroutine of `WhirVerFsm` at the PCs in `pcs` for parameters `sp`. -/
structure ScheduleSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hPhase0      : PhaseSlice table pcs.phase0 (emitPhase0 sp pcs)
  hPhase1      : PhaseSlice table pcs.phase1 (emitPhase1 sp pcs)
  hPhase2a     : PhaseSlice table pcs.phase2a (emitPhase2a sp pcs)
  hPhase2b     : PhaseSlice table pcs.phase2b (emitPhase2b sp pcs)
  hPhase2c     : PhaseSlice table pcs.phase2c (emitPhase2c sp pcs)
  hPhase2d     : PhaseSlice table pcs.phase2d (emitPhase2d sp pcs)
  hPhase3a     : PhaseSlice table pcs.phase3a (emitPhase3a sp pcs)
  hPhase3b     : PhaseSlice table pcs.phase3b (emitPhase3b sp pcs)
  hPhase3c     : PhaseSlice table pcs.phase3c (emitPhase3c sp pcs)
  hPhase3d     : PhaseSlice table pcs.phase3d (emitPhase3d sp pcs)
  hPhase3e     : PhaseSlice table pcs.phase3e (emitPhase3e pcs)
  hPhase3f     : PhaseSlice table pcs.phase3f (emitPhase3f sp pcs)
  hPhase3g     : PhaseSlice table pcs.phase3g (emitPhase3g sp pcs)
  hFailTrap    : PhaseSlice table pcs.failPc (emitFailTrap pcs)
  hBuildBitrev : PhaseSlice table pcs.buildBitrev (emitSubBuildBitrev pcs)
  hReadPub16   : PhaseSlice table pcs.readPub16 (emitSubReadPub16 pcs)
  hReadExt5    : PhaseSlice table pcs.readExt5 (emitSubReadExt5 pcs)
  hReadDigW8   : PhaseSlice table pcs.readDigW8 (emitSubReadDigW8 pcs)
  hCopyW8      : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs)
  hB2Unpack    : PhaseSlice table pcs.b2Unpack (emitSubB2Unpack pcs)
  hB2UnpackRaw : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs)
  hAssertW8Eq  : PhaseSlice table pcs.assertW8Eq (emitSubAssertW8Eq pcs)
  hB2PackU32   : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs)
  hB2PackW16   : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs)
  hB2CompFF    : PhaseSlice table pcs.b2CompFF (emitSubB2CompFF pcs)
  hB2StrInit   : PhaseSlice table pcs.b2StrInit (emitSubB2StrInit pcs)
  hB2FlushBlk  : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs)
  hB2PushU32   : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs)
  hB2PushByte  : PhaseSlice table pcs.b2PushByte (emitSubB2PushByte pcs)
  hB2PushBSlc  : PhaseSlice table pcs.b2PushBSlc (emitSubB2PushBSlc pcs)
  hB2PushU32B  : PhaseSlice table pcs.b2PushU32B (emitSubB2PushU32B pcs)
  hB2PushU32S  : PhaseSlice table pcs.b2PushU32S (emitSubB2PushU32S pcs)
  hB2PushExt5  : PhaseSlice table pcs.b2PushExt5 (emitSubB2PushExt5 pcs)
  hB2StrFin    : PhaseSlice table pcs.b2StrFin (emitSubB2StrFin pcs)
  hChInitH     : PhaseSlice table pcs.chInitH (emitSubChInitH pcs)
  hChObsW8     : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs)
  hChObsExt5   : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs)
  hChFlush     : PhaseSlice table pcs.chFlush (emitSubChFlush pcs)
  hChFlushRaw  : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs)
  hChRefillRaw : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs)
  hChSampU64   : PhaseSlice table pcs.chSampU64 (emitSubChSampU64 pcs)
  hChSampExt5  : PhaseSlice table pcs.chSampExt5 (emitSubChSampExt5 pcs)
  hWhirScRnd   : PhaseSlice table pcs.whirScRnd (emitSubWhirScRnd pcs)
  hEqEval      : PhaseSlice table pcs.eqEval (emitSubEqEval pcs)
  hSampReadOod : PhaseSlice table pcs.sampReadOod (emitSubSampReadOod sp pcs)
  hGlueOod     : PhaseSlice table pcs.glueOod (emitSubGlueOod sp pcs)
  hVerifyMdag  : PhaseSlice table pcs.verifyMdag (emitSubVerifyMdag sp pcs)
  hZeroB2From1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs)
  hZeroB2_0To8 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs)
  hSoteFlush   : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs)
  hFoldBfly    : PhaseSlice table pcs.foldBfly (emitSubFoldBfly pcs)

theorem scheduleSlices_isFailTrap {table : Array PhaseEntry} {sp : ScheduleParams} {pcs : SubPc}
    (hs : ScheduleSlices table sp pcs) : IsFailTrap table pcs.failPc :=
  ⟨by simpa [emitFailTrap, seqEmit, iSetA0, iOp, regA0, pNeg1] using hs.hFailTrap 0 (by simp [emitFailTrap, seqEmit]),
   by simpa [emitFailTrap, seqEmit, iOp] using hs.hFailTrap 1 (by simp [emitFailTrap, seqEmit])⟩

/-- Concatenation of all 51 phase, fail-trap, and subroutine slices in exact `WhirVerTables` order. -/
def emitFullSchedule (sp : ScheduleParams) (pcs : SubPc) : List PhaseEntry :=
  emitPhase0 sp pcs ++ emitPhase1 sp pcs ++
  emitPhase2a sp pcs ++ emitPhase2b sp pcs ++ emitPhase2c sp pcs ++ emitPhase2d sp pcs ++
  emitPhase3a sp pcs ++ emitPhase3b sp pcs ++ emitPhase3c sp pcs ++ emitPhase3d sp pcs ++
  emitPhase3e pcs ++ emitPhase3f sp pcs ++ emitPhase3g sp pcs ++
  emitFailTrap pcs ++
  emitSubBuildBitrev pcs ++ emitSubReadPub16 pcs ++ emitSubReadExt5 pcs ++
  emitSubReadDigW8 pcs ++ emitSubCopyW8 pcs ++ emitSubB2Unpack pcs ++
  emitSubB2UnpackRaw pcs ++ emitSubAssertW8Eq pcs ++ emitSubB2PackU32 pcs ++
  emitSubB2PackW16 pcs ++ emitSubB2CompFF pcs ++ emitSubB2StrInit pcs ++
  emitSubB2FlushBlk pcs ++ emitSubB2PushU32 pcs ++ emitSubB2PushByte pcs ++
  emitSubB2PushBSlc pcs ++ emitSubB2PushU32B pcs ++ emitSubB2PushU32S pcs ++
  emitSubB2PushExt5 pcs ++ emitSubB2StrFin pcs ++ emitSubChInitH pcs ++
  emitSubChObsW8 pcs ++ emitSubChObsExt5 pcs ++ emitSubChFlush pcs ++
  emitSubChFlushRaw pcs ++ emitSubChRefillRaw pcs ++ emitSubChSampU64 pcs ++
  emitSubChSampExt5 pcs ++ emitSubWhirScRnd pcs ++ emitSubEqEval pcs ++
  emitSubSampReadOod sp pcs ++ emitSubGlueOod sp pcs ++ emitSubVerifyMdag sp pcs ++
  emitZeroB2From1 pcs ++ emitZeroB2_0To8 pcs ++ emitSubSoteFlush pcs ++
  emitSubFoldBfly pcs

private theorem phaseSlice_of_concat {table : Array PhaseEntry}
    (xs ys : List PhaseEntry) (base : Nat)
    (h : PhaseSlice table base (xs ++ ys)) :
    PhaseSlice table base xs ∧ PhaseSlice table (base + xs.length) ys := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := h k (by simp; omega)
    simpa [List.getElem_append_left hk] using h1
  · have h1 := h (xs.length + k) (by simp; omega)
    rw [← Nat.add_assoc] at h1
    simpa [List.getElem_append_right (Nat.le_add_right xs.length k)] using h1

private theorem phaseSlice_of_toList {table : Array PhaseEntry} {xs : List PhaseEntry}
    (heq : table.toList = xs) : PhaseSlice table 0 xs := by
  intro k hk
  simp only [Nat.zero_add]
  have hlen : k < table.size := by
    have hs : table.size = xs.length := by rw [← Array.length_toList, heq]
    omega
  rw [Array.getElem?_eq_getElem hlen]
  congr 1
  have : table.toList[k]'(by rw [heq]; exact hk) = table[k] := rfl
  rw [← this]
  cases heq; rfl

theorem seqEmit_length (b : Nat) (fs : List (Nat → PhaseEntry)) :
    (seqEmit b fs).length = fs.length := by
  induction fs generalizing b with
  | nil => rfl
  | cons _ _ ih => simp [seqEmit, ih]

private theorem iRet_len (ra : Nat) : (iRet ra).length = 2 := rfl
private theorem iIncMem_len (a : Nat) : (iIncMem a).length = 2 := rfl
private theorem iIncMemTo_len (a n : Nat) : (iIncMemTo a n).length = 2 := rfl
private theorem iCopyReg_len (r : Nat) : (iCopyReg r).length = 2 := rfl
private theorem iStoreIdxFrom_len (b i v : Nat) : (iStoreIdxFrom b i v).length = 3 := rfl
private theorem iStoreIdxE_len (b i : Nat) : (iStoreIdxE b i).length = 2 := rfl
private theorem iB2Call_len (h a1 a2 f0 isF : Nat) (t1 p1 : Option Nat) (g : Option Nat) :
    (iB2Call h t1 a1 p1 a2 f0 isF g).length =
      (match p1 with | some _ => 6 | none => 5) := by
  cases t1 <;> cases p1 <;> cases g <;> rfl

/-- Extract ALL 51 `PhaseSlice`s in O(1) from a single linear `table.toList = emitFullSchedule sp pcs` check! -/
theorem scheduleSlices_of_toList_eq {table : Array PhaseEntry} {sp : ScheduleParams}
    (heq : table.toList = emitFullSchedule sp (SubPc.ofOffset sp.off)) :
    ScheduleSlices table sp (SubPc.ofOffset sp.off) := by
  let pcs := SubPc.ofOffset sp.off
  have hAll : PhaseSlice table 0 (emitFullSchedule sp pcs) := phaseSlice_of_toList heq
  unfold emitFullSchedule at hAll
  have l0  : (emitPhase0 sp pcs).length = 41 := by
    unfold emitPhase0; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have l1  : (emitPhase1 sp pcs).length = 32 + sp.off := by
    unfold emitPhase1 ScheduleParams.off; rw [seqEmit_length]
    cases sp.isBridged <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_append, List.length_cons, List.length_nil]
  have l2a : (emitPhase2a sp pcs).length = 40 := by
    unfold emitPhase2a; rw [seqEmit_length]; rfl
  have l2b : (emitPhase2b sp pcs).length = 177 := by
    unfold emitPhase2b; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iIncMemTo_len]
  have l2c : (emitPhase2c sp pcs).length = 58 := by
    unfold emitPhase2c; rw [seqEmit_length]; rfl
  have l2d : (emitPhase2d sp pcs).length = 43 := by
    unfold emitPhase2d; rw [seqEmit_length]; rfl
  have l3a : (emitPhase3a sp pcs).length = 37 := by
    unfold emitPhase3a; rw [seqEmit_length]; rfl
  have l3b : (emitPhase3b sp pcs).length = 47 := by
    unfold emitPhase3b; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iIncMemTo_len]
  have l3c : (emitPhase3c sp pcs).length = 71 := by
    unfold emitPhase3c; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iStoreIdxE_len]
  have l3d : (emitPhase3d sp pcs).length = 85 := by
    unfold emitPhase3d; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iStoreIdxE_len, iIncMemTo_len, iB2Call_len]
  have l3e : (emitPhase3e pcs).length = 107 := by
    unfold emitPhase3e; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iStoreIdxE_len, iIncMemTo_len, iB2Call_len]
  have l3f : (emitPhase3f sp pcs).length = 101 := by
    unfold emitPhase3f; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iStoreIdxE_len, iStoreIdxFrom_len, iIncMem_len, iIncMemTo_len]
  have l3g : (emitPhase3g sp pcs).length = 132 := by
    unfold emitPhase3g; rw [seqEmit_length]
    simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iStoreIdxE_len, iStoreIdxFrom_len, iIncMemTo_len]
  have lf  : (emitFailTrap pcs).length = 2 := by unfold emitFailTrap; rw [seqEmit_length]; rfl
  have ls01 : (emitSubBuildBitrev pcs).length = 39 := by unfold emitSubBuildBitrev; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iIncMemTo_len, iRet_len]
  have ls02 : (emitSubReadPub16 pcs).length = 25 := by unfold emitSubReadPub16; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls03 : (emitSubReadExt5 pcs).length = 14 := by unfold emitSubReadExt5; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls04 : (emitSubReadDigW8 pcs).length = 21 := by unfold emitSubReadDigW8; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls05 : (emitSubCopyW8 pcs).length = 14 := by unfold emitSubCopyW8; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls06 : (emitSubB2Unpack pcs).length = 7 := by unfold emitSubB2Unpack; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls07 : (emitSubB2UnpackRaw pcs).length = 24 := by unfold emitSubB2UnpackRaw; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls08 : (emitSubAssertW8Eq pcs).length = 23 := by unfold emitSubAssertW8Eq; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls09 : (emitSubB2PackU32 pcs).length = 15 := by unfold emitSubB2PackU32; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len]
  have ls10 : (emitSubB2PackW16 pcs).length = 39 := by unfold emitSubB2PackW16; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls11 : (emitSubB2CompFF pcs).length = 10 := by unfold emitSubB2CompFF; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iB2Call_len, iRet_len]
  have ls12 : (emitSubB2StrInit pcs).length = 9 := by unfold emitSubB2StrInit; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls13 : (emitSubB2FlushBlk pcs).length = 23 := by unfold emitSubB2FlushBlk; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iB2Call_len, iRet_len]
  have ls14 : (emitSubB2PushU32 pcs).length = 9 := by unfold emitSubB2PushU32; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iRet_len]
  have ls15 : (emitSubB2PushByte pcs).length = 14 := by unfold emitSubB2PushByte; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls16 : (emitSubB2PushBSlc pcs).length = 16 := by unfold emitSubB2PushBSlc; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls17 : (emitSubB2PushU32B pcs).length = 27 := by unfold emitSubB2PushU32B; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iIncMemTo_len, iRet_len]
  have ls18 : (emitSubB2PushU32S pcs).length = 16 := by unfold emitSubB2PushU32S; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls19 : (emitSubB2PushExt5 pcs).length = 32 := by unfold emitSubB2PushExt5; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iIncMemTo_len, iRet_len]
  have ls20 : (emitSubB2StrFin pcs).length = 49 := by unfold emitSubB2StrFin; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iB2Call_len, iRet_len]
  have ls21 : (emitSubChInitH pcs).length = 39 := by unfold emitSubChInitH; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iB2Call_len, iRet_len]
  have ls22 : (emitSubChObsW8 pcs).length = 9 := by unfold emitSubChObsW8; rw [seqEmit_length]; rfl
  have ls23 : (emitSubChObsExt5 pcs).length = 125 := by
    unfold emitSubChObsExt5; rw [seqEmit_length]
    simp only [↓reduceIte, Bool.false_eq_true, List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iB2Call_len]
  have ls24 : (emitSubChFlush pcs).length = 3 := by unfold emitSubChFlush; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls25 : (emitSubChFlushRaw pcs).length = 54 := by unfold emitSubChFlushRaw; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMem_len, iB2Call_len, iRet_len]
  have ls26 : (emitSubChRefillRaw pcs).length = 32 := by unfold emitSubChRefillRaw; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iIncMem_len, iB2Call_len, iRet_len]
  have ls27 : (emitSubChSampU64 pcs).length = 20 := by unfold emitSubChSampU64; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls28 : (emitSubChSampExt5 pcs).length = 40 := by unfold emitSubChSampExt5; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iIncMemTo_len, iRet_len]
  have ls29 : (emitSubWhirScRnd pcs).length = 40 := by unfold emitSubWhirScRnd; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iRet_len]
  have ls30 : (emitSubEqEval pcs).length = 31 := by unfold emitSubEqEval; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iIncMemTo_len, iRet_len]
  have ls31 : (emitSubSampReadOod sp pcs).length = 26 := by unfold emitSubSampReadOod; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iIncMemTo_len, iRet_len]
  have ls32 : (emitSubGlueOod sp pcs).length = 26 := by unfold emitSubGlueOod; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len, iStoreIdxE_len, iIncMemTo_len, iRet_len]
  have ls33 : (emitSubVerifyMdag sp pcs).length = 78 := by unfold emitSubVerifyMdag; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iCopyReg_len, iRet_len]
  have ls34 : (emitZeroB2From1 pcs).length = 17 := by unfold emitZeroB2From1; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls35 : (emitZeroB2_0To8 pcs).length = 11 := by unfold emitZeroB2_0To8; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iRet_len]
  have ls36 : (emitSubSoteFlush pcs).length = 28 := by unfold emitSubSoteFlush; rw [seqEmit_length]; simp only [List.length_append, List.length_cons, List.length_nil, iB2Call_len, iRet_len]
  -- Peel from right to left (matching left-associative `++`):
  -- Helper: given `PhaseSlice table 0 (pre ++ suf)` with `pre.length = pos`, extract `pre` and `suf`!
  have peel : ∀ (pre suf : List PhaseEntry) (pos : Nat),
      pre.length = pos → PhaseSlice table 0 (pre ++ suf) →
      PhaseSlice table 0 pre ∧ PhaseSlice table pos suf := by
    intro pre suf pos hlen h
    obtain ⟨h1, h2⟩ := phaseSlice_of_concat pre suf 0 h
    rw [Nat.zero_add, hlen] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hAll, s37⟩ := peel _ _ (1978 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30, ls31, ls32, ls33, ls34, ls35, ls36]; omega) hAll
  obtain ⟨hAll, s36⟩ := peel _ _ (1950 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30, ls31, ls32, ls33, ls34, ls35]; omega) hAll
  obtain ⟨hAll, s35⟩ := peel _ _ (1939 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30, ls31, ls32, ls33, ls34]; omega) hAll
  obtain ⟨hAll, s34⟩ := peel _ _ (1922 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30, ls31, ls32, ls33]; omega) hAll
  obtain ⟨hAll, s33⟩ := peel _ _ (1844 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30, ls31, ls32]; omega) hAll
  obtain ⟨hAll, s32⟩ := peel _ _ (1818 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30, ls31]; omega) hAll
  obtain ⟨hAll, s31⟩ := peel _ _ (1792 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29, ls30]; omega) hAll
  obtain ⟨hAll, s30⟩ := peel _ _ (1761 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28, ls29]; omega) hAll
  obtain ⟨hAll, s29⟩ := peel _ _ (1721 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27, ls28]; omega) hAll
  obtain ⟨hAll, s28⟩ := peel _ _ (1681 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26, ls27]; omega) hAll
  obtain ⟨hAll, s27⟩ := peel _ _ (1661 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25, ls26]; omega) hAll
  obtain ⟨hAll, s26⟩ := peel _ _ (1629 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24, ls25]; omega) hAll
  obtain ⟨hAll, s25⟩ := peel _ _ (1575 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23, ls24]; omega) hAll
  obtain ⟨hAll, s24⟩ := peel _ _ (1572 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22, ls23]; omega) hAll
  obtain ⟨hAll, s23⟩ := peel _ _ (1447 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21, ls22]; omega) hAll
  obtain ⟨hAll, s22⟩ := peel _ _ (1438 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20, ls21]; omega) hAll
  obtain ⟨hAll, s21⟩ := peel _ _ (1399 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19, ls20]; omega) hAll
  obtain ⟨hAll, s20⟩ := peel _ _ (1350 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18, ls19]; omega) hAll
  obtain ⟨hAll, s19⟩ := peel _ _ (1318 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17, ls18]; omega) hAll
  obtain ⟨hAll, s18⟩ := peel _ _ (1302 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16, ls17]; omega) hAll
  obtain ⟨hAll, s17⟩ := peel _ _ (1275 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15, ls16]; omega) hAll
  obtain ⟨hAll, s16⟩ := peel _ _ (1259 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14, ls15]; omega) hAll
  obtain ⟨hAll, s15⟩ := peel _ _ (1245 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13, ls14]; omega) hAll
  obtain ⟨hAll, s14⟩ := peel _ _ (1236 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12, ls13]; omega) hAll
  obtain ⟨hAll, s13⟩ := peel _ _ (1213 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11, ls12]; omega) hAll
  obtain ⟨hAll, s12⟩ := peel _ _ (1204 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10, ls11]; omega) hAll
  obtain ⟨hAll, s11⟩ := peel _ _ (1194 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09, ls10]; omega) hAll
  obtain ⟨hAll, s10⟩ := peel _ _ (1155 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08, ls09]; omega) hAll
  obtain ⟨hAll, s09⟩ := peel _ _ (1140 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07, ls08]; omega) hAll
  obtain ⟨hAll, s08⟩ := peel _ _ (1117 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06, ls07]; omega) hAll
  obtain ⟨hAll, s07⟩ := peel _ _ (1093 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05, ls06]; omega) hAll
  obtain ⟨hAll, s06⟩ := peel _ _ (1086 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04, ls05]; omega) hAll
  obtain ⟨hAll, s05⟩ := peel _ _ (1072 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03, ls04]; omega) hAll
  obtain ⟨hAll, s04⟩ := peel _ _ (1051 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02, ls03]; omega) hAll
  obtain ⟨hAll, s03⟩ := peel _ _ (1037 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01, ls02]; omega) hAll
  obtain ⟨hAll, s02⟩ := peel _ _ (1012 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf, ls01]; omega) hAll
  obtain ⟨hAll, s01⟩ := peel _ _ (973 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g, lf]; omega) hAll
  obtain ⟨hAll, hf⟩  := peel _ _ (971 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f, l3g]; omega) hAll
  obtain ⟨hAll, h3g⟩ := peel _ _ (839 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e, l3f]; omega) hAll
  obtain ⟨hAll, h3f⟩ := peel _ _ (738 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d, l3e]; omega) hAll
  obtain ⟨hAll, h3e⟩ := peel _ _ (631 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c, l3d]; omega) hAll
  obtain ⟨hAll, h3d⟩ := peel _ _ (546 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b, l3c]; omega) hAll
  obtain ⟨hAll, h3c⟩ := peel _ _ (475 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a, l3b]; omega) hAll
  obtain ⟨hAll, h3b⟩ := peel _ _ (428 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d, l3a]; omega) hAll
  obtain ⟨hAll, h3a⟩ := peel _ _ (391 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c, l2d]; omega) hAll
  obtain ⟨hAll, h2d⟩ := peel _ _ (348 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b, l2c]; omega) hAll
  obtain ⟨hAll, h2c⟩ := peel _ _ (290 + sp.off) (by simp only [List.length_append, l0, l1, l2a, l2b]; omega) hAll
  obtain ⟨hAll, h2b⟩ := peel _ _ (113 + sp.off) (by simp only [List.length_append, l0, l1, l2a]; omega) hAll
  obtain ⟨hAll, h2a⟩ := peel _ _ (73 + sp.off) (by simp only [List.length_append, l0, l1]; omega) hAll
  obtain ⟨h0, h1⟩    := peel _ _ 41 l0 hAll
  exact ⟨h0, h1, h2a, h2b, h2c, h2d, h3a, h3b, h3c, h3d, h3e, h3f, h3g, hf,
    s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16,
    s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32,
    s33, s34, s35, s36, s37⟩

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
