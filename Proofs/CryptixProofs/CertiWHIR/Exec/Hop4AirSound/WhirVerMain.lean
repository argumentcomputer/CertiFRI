import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.WhirVerMath
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.WhirVerMerkleCh

/-!
# Master `WhirVerAir` Soundness (`whirVerAir_sound`) & Top-Level Path I Compositional Soundness
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ### 5.4 Master `WhirVerAir` Soundness Theorem (`whirVerAir_sound`) -/

/-- Vertex on the acyclic `TAG_FSM_EXEC` bus (`step, st, idx, j, a0, a1, E, Y`). -/
structure FsmExecVertex where
  step : Nat
  st   : Nat
  idx  : Goldilocks
  j    : Goldilocks
  a0   : Goldilocks
  a1   : Goldilocks
  e    : GoldilocksExt5
  y    : GoldilocksExt5
  deriving DecidableEq

def FsmExecVertex.init : FsmExecVertex :=
  { step := 0, st := 0, idx := Goldilocks.zero, j := Goldilocks.zero,
    a0 := Goldilocks.zero, a1 := Goldilocks.zero,
    e := GoldilocksExt5.zero, y := GoldilocksExt5.zero }

def FsmExecVertex.halt : FsmExecVertex :=
  { step := 0, st := fsmHaltSentinel, idx := Goldilocks.zero, j := Goldilocks.zero,
    a0 := Goldilocks.zero, a1 := Goldilocks.zero,
    e := GoldilocksExt5.zero, y := GoldilocksExt5.zero }

/-- Opaque RAM update step for one `WhirVerAir` FSM row `(u, v, w)` (handles ALL 5 memory-writing
opcodes: `s_FsmMathA` `OP_M_STORE_E` + `OP_M_STORE_IMM` (`w 2 16 + w 2 19 = 1`, both write `fo`),
`s_FsmMerkle` `LEAF_R0` (`w 2 14 + w 2 15 = 1`, writes `fo`), `s_FsmCh` `OP_CH_STORE_A0`
(`fsmChOh w 2 = 1`, writes `[a0 + p2, 0..0]` at `p0`), and `s_FsmCh` `OP_CH_MRK_MARK_NODE`
(`fsmChOh w 10 = 1`, writes `[0, w01..w04]` at `p0 + w05 + 256*w06`)). -/
def whirVerMemStep (_u : FsmExecVertex) (w : MacroRow Goldilocks)
    (acc : Nat → GoldilocksExt5) (a : Nat) : GoldilocksExt5 :=
  if selFsmMathA w == 1 && (w 2 16 + w 2 19) == 1 && (w 1 18 + w 1 19 * w 1 5).toNat == a then
    ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
  else if selFsmMerkle w == 1 && (w 2 14 + w 2 15) == 1 && (w 1 18 + w 1 19 * w 1 5).toNat == a then
    ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
  else if selFsmCh w == 1 && fsmChOh w ⟨2, by decide⟩ == 1 && (w 1 18).toNat == a then
    GoldilocksExt5.embed ((w 1 5).add (w 3 0))
  else if selFsmCh w == 1 && fsmChOh w ⟨10, by decide⟩ == 1 &&
      (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat == a then
    ⟨Goldilocks.zero, w 0 1, w 0 2, w 0 3, w 0 4⟩
  else acc a

/-- Flat header bindings for one `WhirVerAir` FSM execution row (`u → v` on macro-row `w`). -/
structure WhirVerRowHeader (cfg : WhirVerConfig) (u v : FsmExecVertex)
    (w : MacroRow Goldilocks) : Prop where
  hst_lt    : u.st < cfg.phaseTable.size
  hstep_lt  : u.step < 2 ^ 24
  hop_lt    : cfg.phaseTable[u.st]!.op < 39
  hnxt_lt   : cfg.phaseTable[u.st]!.nxt < fsmHaltSentinel
  hwStep    : w 1 0 = Goldilocks.ofNat u.step
  hwSt      : w 1 1 = Goldilocks.ofNat u.st
  hwIdx     : w 1 3 = u.idx
  hwJ       : w 1 4 = u.j
  hwA0      : w 1 5 = u.a0
  hwA1      : w 1 6 = u.a1
  hwe0      : w 2 0 = u.e.c0
  hwe1      : w 2 1 = u.e.c1
  hwe2      : w 2 2 = u.e.c2
  hwe3      : w 2 3 = u.e.c3
  hwe4      : w 2 4 = u.e.c4
  hwy0      : w 2 5 = u.y.c0
  hwy1      : w 2 6 = u.y.c1
  hwy2      : w 2 7 = u.y.c2
  hwy3      : w 2 8 = u.y.c3
  hwy4      : w 2 9 = u.y.c4
  hwOp      : w 1 17 = Goldilocks.ofNat cfg.phaseTable[u.st]!.op
  hwP0      : w 1 18 = cfg.phaseTable[u.st]!.p0
  hwP1      : w 1 19 = cfg.phaseTable[u.st]!.p1
  hwP2      : w 3 0 = cfg.phaseTable[u.st]!.p2
  hwNxt     : w 3 1 = Goldilocks.ofNat cfg.phaseTable[u.st]!.nxt
  hvStep_lt : v.step < Goldilocks.order
  hvSt_lt   : v.st < Goldilocks.order
  hwStepN   : w 1 7 = Goldilocks.ofNat v.step
  hwStN     : w 1 8 = Goldilocks.ofNat v.st
  hwIdxN    : w 1 10 = v.idx
  hwJN      : w 1 11 = v.j
  hwA0N     : w 1 12 = v.a0
  hwA1N     : w 1 13 = v.a1

/-- Flat RPC bus bindings for one `s_FsmCh` row (`op = 19..38`). -/
structure WhirVerChRpc (pubIo : PubIoMap) (memSize : Nat)
    (packTable : Nat → UInt64 × UInt64) (b2Table : Nat → Digest64)
    (dagRegs : Nat → GoldilocksExt5) (w : MacroRow Goldilocks) : Prop where
  rpc0 : fsmChOh w ⟨0, by decide⟩ = 1 →
    pubIo (w 1 18 + w 1 4).toNat = some (w 0 0, w 0 1, w 0 2, w 0 3)
  rpc1 : fsmChOh w ⟨1, by decide⟩ = 1 →
    (w 1 19).toNat < 2 ∧ (w 3 0).toNat < 2 ∧ (w 1 18 + w 1 6).toNat < 2 ^ 32 ∧
    ((w 3 0).toNat = 1 → (w 2 0).toNat < numBlake2bDomains) ∧
    b2Table (w 1 5).toNat =
      Blake2b.compress
        (if (w 3 0).toNat == 1 then blake2bDomainH0 (w 2 0).toNat else b2Table (w 2 0).toNat)
        (packTableBlock packTable (w 1 5).toNat)
        (w 1 18 + w 1 6).toNat.toUInt64 0 ((w 1 19).toNat == 1)
  rpc2 : fsmChOh w ⟨2, by decide⟩ = 1 → (w 1 18).toNat < memSize
  rpc3 : fsmChOh w ⟨3, by decide⟩ = 1 →
    (w 1 4).toNat < 4 ∧ digest64LaneLimbs (b2Table (w 1 5).toNat) (w 1 4).toNat = (w 0 0, w 0 1, w 0 2, w 0 3)
  rpc4 : fsmChOh w ⟨4, by decide⟩ = 1 →
    packTable (w 1 5).toNat = ((w 1 6).toNat.toUInt64, (w 2 0).toNat.toUInt64)
  rpc5 : fsmChOh w ⟨5, by decide⟩ = 1 →
    (w 2 0).toNat < 2 ^ 32 ∧ (w 2 1).toNat < 2 ^ 32 ∧ (w 2 2).toNat < 2 ^ 32 ∧ (w 2 3).toNat < 2 ^ 32 ∧
    packTable (w 1 5).toNat =
      ((w 2 0).toNat.toUInt64 ||| ((w 2 1).toNat.toUInt64 <<< 32),
       (w 2 2).toNat.toUInt64 ||| ((w 2 3).toNat.toUInt64 <<< 32))
  rpc6 : fsmChOh w ⟨6, by decide⟩ = 1 →
    ((w 1 18).toNat = splitModeU32 ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2 ^ 32) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2 ^ 32)) ∨
    ((w 1 18).toNat = splitModeByte ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 256) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 256)) ∨
    ((w 1 18).toNat = splitModeBit ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2))
  rpc7 : fsmChOh w ⟨7, by decide⟩ = 1 →
    b2Table (w 2 5).toNat =
      Blake2bDomain.whirNode.compressPair (b2Table (w 2 0).toNat) (b2Table (w 2 1).toNat)
  rpc8 : fsmChOh w ⟨8, by decide⟩ = 1 →
    (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
    (let pb := ((Goldilocks.ofNat 8).mul (w 2 5) |>.add (w 1 18)).toNat
     packTable pb =
       ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
        (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
     packTable (pb + 1) =
       ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
        (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32)))
  rpc9 : fsmChOh w ⟨9, by decide⟩ = 1 →
    (w 1 19).toNat < 2 ∧
    (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
    (let pb := (((Goldilocks.ofNat 8).mul (w 2 5)).add (w 1 18) |>.add (Goldilocks.ofNat 2)).toNat
     packTable pb =
       ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
        (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
     packTable (pb + 1) =
       ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
        (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32))) ∧
    (let hNode := (w 2 5).toNat
     let child := b2Table (w 2 0).toNat
     let sibOff := if (w 1 19).toNat == 0 then 4 else 0
     let sib := packTableDigest packTable (8 * hNode + sibOff)
     let (leftD, rightD) := if (w 1 19).toNat == 0 then (child, sib) else (sib, child)
     b2Table hNode = Blake2bDomain.whirNode.compressPair leftD rightD)
  rpc10 : fsmChOh w ⟨10, by decide⟩ = 1 →
    (w 0 5).toNat < 256 ∧ (w 0 6).toNat < 16 ∧
    (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat < memSize
  rpc11 : fsmChOh w ⟨11, by decide⟩ = 1 →
    dagRegs (w 1 18 + w 1 4).toNat = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
  rpc12 : fsmChOh w ⟨12, by decide⟩ = 1 →
    dagRegs (w 1 18 + w 1 4).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩

/-- Per-chip witness dispatch for one `WhirVerAir` FSM row (`s_FsmMathA`, `s_FsmMathB`,
`s_FsmMerkle`, or `s_FsmCh`). -/
inductive WhirVerRowChip (pubIo : PubIoMap) (cfg : WhirVerConfig)
    (packTable : Nat → UInt64 × UInt64) (b2Table : Nat → Digest64)
    (dagRegs : Nat → GoldilocksExt5) (u v : FsmExecVertex)
    (w : MacroRow Goldilocks) : Prop where
  | mathA
      (hsMa : selFsmMathA w = 1) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
      (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
        (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
      (hMaR : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
      (hMaAddr : (1 - w 1 2 = 1) → (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize)
      (hve : v.e = (if cfg.phaseTable[u.st]!.op = 1 ∨ cfg.phaseTable[u.st]!.op = 3 ∨
          cfg.phaseTable[u.st]!.op = 5 ∨ cfg.phaseTable[u.st]!.op = 6 then u.e
        else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
      (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 1 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y))
  | mathB
      (hsMb : selFsmMathB w = 1) (hsMa0 : selFsmMathA w = 0)
      (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
      (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
        (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
      (hMbR : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
      (hMbAddr : (w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1) →
        (w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat < cfg.memSize)
      (hve : v.e = (if cfg.phaseTable[u.st]!.op = 10 ∨ cfg.phaseTable[u.st]!.op = 11 then u.e
        else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
      (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 10 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y))
  | merkle
      (hsMk : selFsmMerkle w = 1) (hsMa0 : selFsmMathA w = 0) (hsCh0 : selFsmCh w = 0)
      (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
        (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
      (hMkR : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
      (hMkAddr : (w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1) →
        (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize)
      (hMkPack : w 2 15 = 1 → packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64))
      (hve_y : cfg.phaseTable[u.st]!.op ≠ 17 →
        v.e = (if cfg.phaseTable[u.st]!.op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
               else if cfg.phaseTable[u.st]!.op = 15 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
               else if cfg.phaseTable[u.st]!.op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
               else u.e) ∧ v.y = u.y)
  | ch
      (hsCh : selFsmCh w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0)
      (hChR : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
      (hve : v.e = (if cfg.phaseTable[u.st]!.op = 19 ∨ cfg.phaseTable[u.st]!.op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 26 then ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 28 then ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 29 then ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩
        else if cfg.phaseTable[u.st]!.op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
        else if cfg.phaseTable[u.st]!.op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
        else if cfg.phaseTable[u.st]!.op = 37 then ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
        else u.e))
      (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 26 ∨ cfg.phaseTable[u.st]!.op = 28 then ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩
        else u.y))
      (hRpc : WhirVerChRpc pubIo cfg.memSize packTable b2Table dagRegs w)

/-- Extracted `WhirVerAir` (`§8`, finalized `#1298`) execution trace bundle for `(pubIo, cfg)`.

**Explicit Proof Boundary:** This structure packages the row-level algebraic residuals
(`fsmMathA`, `fsmMathB`, `fsmMerkle`, `fsmCh`, Bank-0 `Ext5` FMA) together with the
bus-extracted invariants (`PhaseProgLut(2048)` bindings in `WhirVerRowHeader`, `TAG_FSM_EXEC`
DAG flow, coprocessor RPC relations `WhirVerChRpc` for `packTable`/`b2Table`/`dagRegs`, and
chronological `mem_consistent`). Extracting a `WhirVerAirTrace` directly from an accepting
`verifyWhirVerAirSection*` proof is an explicit proof boundary; conditioned on it,
`whirVerAir_sound` unconditionally proves `runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true`. -/
structure WhirVerAirTrace (pubIo : PubIoMap) (cfg : WhirVerConfig) where
  cfgValid  : cfg.isValid = true
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64
  dagRegs   : Nat → GoldilocksExt5
  fsmRows   : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks)
  fsm_flow_init :
    edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) FsmExecVertex.init = 1
  fsm_flow_halt :
    edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) FsmExecVertex.halt = -1
  fsm_flow_mid :
    ∀ x, x ≠ FsmExecVertex.init → x ≠ FsmExecVertex.halt →
      edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) x = 0
  fsmRows_valid : ∀ e ∈ fsmRows,
    WhirVerRowHeader cfg e.1 e.2.1 e.2.2 ∧
    WhirVerRowChip pubIo cfg packTable b2Table dagRegs e.1 e.2.1 e.2.2
  mem_consistent : ∀ (hist : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks))
      (u v : FsmExecVertex) (w : MacroRow Goldilocks),
      (u, v, w) ∈ fsmRows →
      (∀ e ∈ hist, e ∈ fsmRows ∧ e.1.step < u.step) →
      (∀ s < u.step, ∃ e ∈ hist, e.1.step = s) →
      let memAt : Nat → GoldilocksExt5 :=
        hist.foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) (fun _ => GoldilocksExt5.zero)
      (selFsmMathA w = 1 → 1 - w 1 2 = 1 →
        memAt (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩) ∧
      (selFsmMathB w = 1 → w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 →
        let isH := w 2 14 + w 2 15
        memAt (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
          ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
           isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
           isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
           isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
           isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩) ∧
      (selFsmMerkle w = 1 → w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 →
        let isR0 := w 2 14 + w 2 15
        memAt (w 1 18 + w 1 19 * w 1 5).toNat =
          ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
           isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
           isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
           isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
           isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩) ∧
      (selFsmCh w = 1 → fsmChOh w ⟨10, by decide⟩ = 1 →
        memAt (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)

private def whirVerPrefix (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks) :=
  (List.range i).map fun k =>
    (path.getD k FsmExecVertex.init, path.getD (k + 1) FsmExecVertex.halt, rowAt k)

private def whirVerMemAfter (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : Nat → GoldilocksExt5 :=
  (whirVerPrefix path rowAt i).foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc)
    (fun _ => GoldilocksExt5.zero)

private theorem whirVerMemAfter_zero (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks) :
    whirVerMemAfter path rowAt 0 = fun _ => GoldilocksExt5.zero := rfl

private theorem whirVerMemAfter_succ (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (hi : i < path.length) :
    whirVerMemAfter path rowAt (i + 1) =
      whirVerMemStep (path[i]'hi) (rowAt i) (whirVerMemAfter path rowAt i) := by
  have hpre : whirVerPrefix path rowAt (i + 1) =
      whirVerPrefix path rowAt i ++
        [(path.getD i FsmExecVertex.init, path.getD (i + 1) FsmExecVertex.halt, rowAt i)] := by
    unfold whirVerPrefix
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold whirVerMemAfter
  rw [hpre, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem path FsmExecVertex.init hi]

private theorem whirVer_run_from {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {path : List FsmExecVertex} {memAt : Nat → Nat → GoldilocksExt5}
    (hst_ok : ∀ (i : Nat) (hi : i + 1 < path.length), path[i].st < table.size)
    (hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = FsmExecVertex.halt)
    (hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let sCur : FsmState :=
        { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
          e := u.e, y := u.y, mem := memAt i }
      fsmStep pubIo memSize tape table[u.st]! sCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       fsmStep pubIo memSize tape table[u.st]! sCur = some (Sum.inr
         { step := path[i + 1].step, st := path[i + 1].st,
           idx := path[i + 1].idx, j := path[i + 1].j, a0 := path[i + 1].a0, a1 := path[i + 1].a1,
           e := path[i + 1].e, y := path[i + 1].y, mem := memAt (i + 1) }))) :
    ∀ (rem i : Nat) (hi : i + 2 + rem = path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      runWhirVerFsmFuel table pubIo memSize tape (rem + 1)
        { step := (path[i]'(by omega)).step, st := (path[i]'(by omega)).st,
          idx := (path[i]'(by omega)).idx, j := (path[i]'(by omega)).j,
          a0 := (path[i]'(by omega)).a0, a1 := (path[i]'(by omega)).a1,
          e := (path[i]'(by omega)).e, y := (path[i]'(by omega)).y, mem := memAt i } = some true := by
  intro rem
  induction rem with
  | zero =>
    intro i hi hsteps
    have hst_lt : (path[i]'(by omega)).st < table.size := hst_ok i (by omega)
    have hget : table[(path[i]'(by omega)).st]? = some (table[(path[i]'(by omega)).st]!) := by
      rw [Array.getElem?_eq_getElem hst_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, _⟩
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hhalt]
    · exfalso
      have hidx : i + 1 = path.length - 1 := by omega
      have hl : (path[i + 1]'(by omega)).step = 0 := by
        have h1 : path[i + 1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1
        rw [h1, hpathLast (by omega)]; rfl
      omega
  | succ rem ih =>
    intro i hi hsteps
    have hst_lt : (path[i]'(by omega)).st < table.size := hst_ok i (by omega)
    have hget : table[(path[i]'(by omega)).st]? = some (table[(path[i]'(by omega)).st]!) := by
      rw [Array.getElem?_eq_getElem hst_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, hnext⟩
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hhalt]
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hnext]; dsimp only
      exact ih (i + 1) (by omega) fun k hk =>
        if hki : k ≤ i then hsteps k hki else by
          have : k = i + 1 := by omega
          subst this; exact hst_nxt

private def whirVerTape {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) : FsmTape :=
  { witScalar := fun s =>
      if selFsmMerkle (rowAt s) == 1 then (rowAt s) 2 19
      else if selFsmCh (rowAt s) == 1 && fsmChOh (rowAt s) ⟨10, by decide⟩ == 1 then
        (rowAt s) 0 5 + fieldOfNat 256 * (rowAt s) 0 6
      else (rowAt s) 1 12
    witSib    := fun s k => (rowAt s) 0 ⟨k.val, by omega⟩
    packTable := T.packTable
    b2Table   := T.b2Table
    dagRegs   := T.dagRegs
    invWit    := fun s => ⟨(rowAt s) 0 0, (rowAt s) 0 1, (rowAt s) 0 2, (rowAt s) 0 3, (rowAt s) 0 4⟩ }

private theorem WhirVerRowHeader.ue_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
  have h0 := hdr.hwe0; have h1 := hdr.hwe1; have h2 := hdr.hwe2; have h3 := hdr.hwe3; have h4 := hdr.hwe4
  cases he : u.e; simp [he] at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

private theorem WhirVerRowHeader.uy_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    u.y = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
  have h0 := hdr.hwy0; have h1 := hdr.hwy1; have h2 := hdr.hwy2; have h3 := hdr.hwy3; have h4 := hdr.hwy4
  cases hy : u.y; simp [hy] at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

private theorem WhirVerRowHeader.entry_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    cfg.phaseTable[u.st]! =
      { op := cfg.phaseTable[u.st]!.op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt := cfg.phaseTable[u.st]!.nxt } := by
  have hp0 := hdr.hwP0; have hp1 := hdr.hwP1; have hp2 := hdr.hwP2
  cases he : cfg.phaseTable[u.st]!; simp [he] at hp0 hp1 hp2 ⊢; exact ⟨hp0.symm, hp1.symm, hp2.symm⟩

private theorem WhirVerRowHeader.sCur_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) (memCur : Nat → GoldilocksExt5) :
    ({ step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
       e := u.e, y := u.y, mem := memCur } : FsmState) =
    { step := u.step, st := u.st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
      e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem := memCur } := by
  rw [hdr.hwIdx, hdr.hwJ, hdr.hwA0, hdr.hwA1, hdr.ue_eq, hdr.uy_eq]

private theorem whirVerTape_witMk {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk : selFsmMerkle (rowAt s) = 1) :
    (whirVerTape T rowAt).witScalar s = (rowAt s) 2 19 := by
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold whirVerTape; dsimp only
  simp only [hsMk, h1eq1, ↓reduceIte]

private theorem whirVerTape_witCh1 {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk0 : selFsmMerkle (rowAt s) = 0) (hsCh : selFsmCh (rowAt s) = 1)
    (h10 : fsmChOh (rowAt s) ⟨10, by decide⟩ = 1) :
    (whirVerTape T rowAt).witScalar s = (rowAt s) 0 5 + fieldOfNat 256 * (rowAt s) 0 6 := by
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold whirVerTape; dsimp only
  simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

private theorem whirVerTape_witCh0 {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk0 : selFsmMerkle (rowAt s) = 0) (hsCh : selFsmCh (rowAt s) = 1)
    (h10 : fsmChOh (rowAt s) ⟨10, by decide⟩ = 0) :
    (whirVerTape T rowAt).witScalar s = (rowAt s) 1 12 := by
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold whirVerTape; dsimp only
  simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem whirVerAir_step_mathA {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMa : selFsmMathA w = 1) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMaR : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
    (hMaOk : (1 - w 1 2 = 1) →
      (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize ∧
      memCur (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hve : v.e = (if cfg.phaseTable[u.st]!.op = 1 ∨ cfg.phaseTable[u.st]!.op = 3 ∨
        cfg.phaseTable[u.st]!.op = 5 ∨ cfg.phaseTable[u.st]!.op = 6 then u.e
      else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
    (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 1 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y)) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
    some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop7, hwOp', sN, hstep, hsN_step, hsN_st, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
    heN, hyN, hwr25, hne25⟩ :=
    fsmMathA_row_sound w hsMa hFma hMaR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur hMaOk tape
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
  have hvst : v.st = cfg.phaseTable[u.st]!.nxt :=
    gl_ofNat_inj_of_lt hdr.hvSt_lt (by have := hdr.hnxt_lt; omega) (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    by_cases h25 : op = 2 ∨ op = 5
    · obtain ⟨hoh25, hsm⟩ := hwr25 h25
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa, hoh25, h1eq1, Bool.true_and, Bool.true_and]
      by_cases ha : a = (w 1 18 + w 1 19 * w 1 5).toNat
      · simp only [beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, ↓reduceIte]
      · simp only [beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.false_eq_true, ↓reduceIte,
          hsMk0, hsCh0, h0ne1, Bool.false_and]
    · have hne : op ≠ 2 ∧ op ≠ 5 := ⟨fun h => h25 (Or.inl h), fun h => h25 (Or.inr h)⟩
      obtain ⟨hoh25, hsm⟩ := hne25 hne
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa, hoh25, hsMk0, hsCh0]
      simp only [h1eq1, h0ne1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
  cases sN
  dsimp only at hsN_step hsN_st hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hsN_st.trans hvst.symm, hidxN.symm.trans hdr.hwIdxN,
    hjN.symm.trans hdr.hwJN, ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
  · rw [heN, hve, hop_eq, hue]
  · rw [hyN, hvy, hop_eq, huy]

private theorem whirVerAir_step_mathB {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (htblLe : cfg.phaseTable.size ≤ phaseLutSize)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMb : selFsmMathB w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMbR : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
    (hMbOk : (w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1) →
      let isH := w 2 14 + w 2 15
      (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat < cfg.memSize ∧
      memCur (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
        ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
         isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
         isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
         isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
         isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩)
    (hve : v.e = (if cfg.phaseTable[u.st]!.op = 10 ∨ cfg.phaseTable[u.st]!.op = 11 then u.e
      else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩))
    (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 10 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y)) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
    some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop7, hop12, hwOp', sN, hstep, hsN_step, hsN_st_lt, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
    heN, hyN, hmem_s⟩ :=
    fsmMathB_row_sound w hsMb hFma hMbR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      (by have := hdr.hst_lt; unfold phaseLutSize Goldilocks.order at *; omega)
      (by have := hdr.hnxt_lt; omega)
      hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur hMbOk tape
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
  have hvst : v.st = sN.st := gl_ofNat_inj_of_lt hdr.hvSt_lt hsN_st_lt (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    rw [hmem_s]; funext a; unfold whirVerMemStep
    rw [hsMa0, hsMk0, hsCh0]
    simp only [h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
  cases sN
  dsimp only at hsN_step hvst hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hvst.symm, hidxN.symm.trans hdr.hwIdxN, hjN.symm.trans hdr.hwJN,
    ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
  · rw [heN, hve, hop_eq, hue]
  · rw [hyN, hvy, hop_eq, huy]

private theorem whirVerAir_step_merkle {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMk : selFsmMerkle w = 1) (hsMa0 : selFsmMathA w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMkR : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
    (hMkOk : (w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1) →
      let isR0 := w 2 14 + w 2 15
      (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize ∧
      memCur (w 1 18 + w 1 19 * w 1 5).toNat =
        ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
         isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
         isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
         isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
         isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩)
    (hWitMk : tape.witScalar u.step = w 2 19)
    (hInvMk : tape.invWit u.step = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hMkPack : w 2 15 = 1 → tape.packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64))
    (hve_y : cfg.phaseTable[u.st]!.op ≠ 17 →
      v.e = (if cfg.phaseTable[u.st]!.op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
             else if cfg.phaseTable[u.st]!.op = 15 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
             else if cfg.phaseTable[u.st]!.op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
             else u.e) ∧ v.y = u.y) :
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } = some (Sum.inl true) ∨
    (v.step = i + 1 ∧
     fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
     some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur })) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop12, hop19, hwOp', hmkCase⟩ :=
    fsmMerkle_row_sound w hsMk hFma hMkR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      (by have := hdr.hnxt_lt; omega) hdr.hwStep hdr.hwSt hdr.hwNxt
      pubIo cfg.memSize memCur hMkOk tape hWitMk hInvMk hMkPack
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  rcases hmkCase with ⟨rfl, _, _, _, _, _, _, _, hhalt⟩ |
                      ⟨hop_ne17, sN, hstep, hsN_step, hsN_st_lt, hstepN, hstN, hidxN, hjN, ha0N, ha1N, heN, hyN, hwrR0, hneR0⟩
  · left; rw [hentry_eq, hop_eq, hsCur_eq]; exact hhalt
  · right
    have hvstep : v.step = i + 1 := by
      have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
    have hvst : v.st = sN.st := gl_ofNat_inj_of_lt hdr.hvSt_lt hsN_st_lt (hdr.hwStN.symm.trans hstN)
    have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
      by_cases hr0 : op = 12 ∨ op = 13
      · obtain ⟨hr1, hsm⟩ := hwrR0 hr0
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk, hr1]
        by_cases ha : a = (w 1 18 + w 1 19 * w 1 5).toNat
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm]
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), hsCh0]
      · have hne : op ≠ 12 ∧ op ≠ 13 := ⟨fun h => hr0 (Or.inl h), fun h => hr0 (Or.inr h)⟩
        obtain ⟨hr0', hsm⟩ := hneR0 hne
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk, hr0', hsCh0]
        simp only [h1eq1, h0ne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have ⟨hve, hvy⟩ := hve_y (by rw [hop_eq]; exact hop_ne17)
    refine ⟨hvstep, ?_⟩
    rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
    cases sN
    dsimp only at hsN_step hvst hidxN hjN ha0N ha1N heN hyN hmem_eq
    rw [FsmState.mk.injEq]
    refine ⟨by omega, hvst.symm, hidxN.symm.trans hdr.hwIdxN, hjN.symm.trans hdr.hwJN,
      ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
    · rw [heN, hve, hop_eq, hue]
    · rw [hyN, hvy, huy]

private theorem whirVerAir_step_ch {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (w : MacroRow Goldilocks) (u v : FsmExecVertex)
    (memCur : Nat → GoldilocksExt5) (tape : FsmTape) (i : Nat)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsCh : selFsmCh w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0)
    (hChR : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
    (hWitCh :
      (fsmChOh w ⟨10, by decide⟩ = 1 → tape.witScalar u.step = w 0 5 + fieldOfNat 256 * w 0 6) ∧
      (fsmChOh w ⟨10, by decide⟩ = 0 → tape.witScalar u.step = w 1 12))
    (hSibCh : ∀ k : Fin 8, tape.witSib u.step k = w 0 ⟨k.val, by omega⟩)
    (hRpc : WhirVerChRpc pubIo cfg.memSize tape.packTable tape.b2Table tape.dagRegs w)
    (hMem10 : fsmChOh w ⟨10, by decide⟩ = 1 →
      memCur (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hve : v.e = (if cfg.phaseTable[u.st]!.op = 19 ∨ cfg.phaseTable[u.st]!.op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 26 then ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 28 then ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 29 then ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩
      else if cfg.phaseTable[u.st]!.op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
      else if cfg.phaseTable[u.st]!.op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
      else if cfg.phaseTable[u.st]!.op = 37 then ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      else u.e))
    (hvy : v.y = (if cfg.phaseTable[u.st]!.op = 26 ∨ cfg.phaseTable[u.st]!.op = 28 then ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩
      else u.y)) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
    some (Sum.inr
      { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
        e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (Ne.symm gl_one_ne_zero)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  have hue := hdr.ue_eq
  have huy := hdr.uy_eq
  have hentry_eq := hdr.entry_eq
  have hsCur_eq := hdr.sCur_eq memCur
  obtain ⟨op, hop19, hop39, hwOp', sN, hstep, hsN_step, hsN_st, hstepN, hstN, hidxN, hjN,
    ha0N, ha1N, heN, hyN, hwr21, hwr29, hne2129⟩ :=
    fsmCh_row_sound w hsCh hChR u.step u.st cfg.phaseTable[u.st]!.nxt hdr.hstep_lt
      hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur tape hWitCh hSibCh
      ⟨hRpc.rpc0, hRpc.rpc1, hRpc.rpc2, hRpc.rpc3, hRpc.rpc4, hRpc.rpc5, hRpc.rpc6, hRpc.rpc7,
       hRpc.rpc8, hRpc.rpc9,
       fun h10 => let ⟨a, b, c⟩ := hRpc.rpc10 h10; ⟨a, b, c, hMem10 h10⟩,
       hRpc.rpc11, hRpc.rpc12⟩
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (by have := hdr.hop_lt; omega) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; omega) (hdr.hwStepN.symm.trans hstepN); omega
  have hvst : v.st = cfg.phaseTable[u.st]!.nxt :=
    gl_ofNat_inj_of_lt hdr.hvSt_lt (by have := hdr.hnxt_lt; omega) (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    by_cases h21 : op = 21
    · obtain ⟨hoh2, hoh10, hsm⟩ := hwr21 h21
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
      by_cases ha : a = (w 1 18).toNat
      · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm]
      · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.and_false]
    · by_cases h29 : op = 29
      · obtain ⟨hoh2, hoh10, hsm⟩ := hwr29 h29
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
        by_cases ha : a = (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, Bool.and_false]
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.and_false]
      · obtain ⟨hoh2, hoh10, hsm⟩ := hne2129 ⟨h21, h29⟩
        rw [hsm]; funext a; unfold whirVerMemStep
        rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
        simp only [h1eq1, h0ne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hentry_eq, hop_eq, hsCur_eq, hstep]; congr 2
  cases sN
  dsimp only at hsN_step hsN_st hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hsN_st.trans hvst.symm, hidxN.symm.trans hdr.hwIdxN,
    hjN.symm.trans hdr.hwJN, ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N, ?_, ?_, hmem_eq⟩
  · rw [heN, hve, hop_eq, hue]
  · rw [hyN, hvy, hop_eq, huy]

private theorem whirVerAir_step_sim {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) (htblLe : cfg.phaseTable.size ≤ phaseLutSize)
    (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.fsmRows)
    (i : Nat) (hi : i + 1 < path.length)
    (hsteps : ∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) :
    let u := path[i]
    let sCur : FsmState :=
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := whirVerMemAfter path rowAt i }
    fsmStep pubIo cfg.memSize (whirVerTape T rowAt) cfg.phaseTable[u.st]! sCur = some (Sum.inl true) ∨
    (path[i + 1].step = i + 1 ∧
     fsmStep pubIo cfg.memSize (whirVerTape T rowAt) cfg.phaseTable[u.st]! sCur = some (Sum.inr
       { step := path[i + 1].step, st := path[i + 1].st,
         idx := path[i + 1].idx, j := path[i + 1].j, a0 := path[i + 1].a0, a1 := path[i + 1].a1,
         e := path[i + 1].e, y := path[i + 1].y, mem := whirVerMemAfter path rowAt (i + 1) })) := by
  have hmem_i := hrowAt_mem i hi
  obtain ⟨hdr, hchip⟩ := T.fsmRows_valid _ hmem_i
  have hi_step : path[i].step = i := hsteps i (le_refl i)
  have hmc_all := T.mem_consistent (whirVerPrefix path rowAt i) path[i] path[i + 1] (rowAt i) hmem_i
    (fun e he => by
      rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
      have hk_lt : k < i := List.mem_range.mp hk
      have hk1 : k + 1 < path.length := by omega
      simp only [List.getD_eq_getElem _ _ (by omega : k < path.length),
        List.getD_eq_getElem _ _ hk1]
      exact ⟨hrowAt_mem k hk1, by rw [hsteps k (by omega), hi_step]; exact hk_lt⟩)
    (fun s hs => by
      have hs_lt : s < i := by omega
      have hs1 : s + 1 < path.length := by omega
      refine ⟨(path[s]'(by omega), path[s + 1]'hs1, rowAt s), ?_, hsteps s (by omega)⟩
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs_lt, ?_⟩
      simp [List.getD, List.getElem?_eq_getElem (by omega : s < path.length),
        List.getElem?_eq_getElem hs1])
  dsimp only
  rw [whirVerMemAfter_succ path rowAt i (by omega)]
  cases hchip with
  | mathA hsMa hsMk0 hsCh0 hFma hMaR hMaAddr hve hvy =>
    exact Or.inr (whirVerAir_step_mathA (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i hdr hi_step
      hsMa hsMk0 hsCh0 hFma hMaR (fun hEn => ⟨hMaAddr hEn, hmc_all.1 hsMa hEn⟩) hve hvy)
  | mathB hsMb hsMa0 hsMk0 hsCh0 hFma hMbR hMbAddr hve hvy =>
    exact Or.inr (whirVerAir_step_mathB (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i htblLe hdr hi_step
      hsMb hsMa0 hsMk0 hsCh0 hFma hMbR (fun hEn => ⟨hMbAddr hEn, hmc_all.2.1 hsMb hEn⟩) hve hvy)
  | merkle hsMk hsMa0 hsCh0 hFma hMkR hMkAddr hMkPack hve_y =>
    exact whirVerAir_step_merkle (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i hdr hi_step
      hsMk hsMa0 hsCh0 hFma hMkR (fun hEn => ⟨hMkAddr hEn, hmc_all.2.2.1 hsMk hEn⟩)
      (by rw [hi_step]; exact whirVerTape_witMk T rowAt i hsMk)
      (by dsimp only [whirVerTape]; rw [hi_step])
      hMkPack hve_y
  | ch hsCh hsMa0 hsMk0 hChR hve hvy hRpc =>
    exact Or.inr (whirVerAir_step_ch (rowAt i) path[i] path[i + 1]
      (whirVerMemAfter path rowAt i) (whirVerTape T rowAt) i hdr hi_step
      hsCh hsMa0 hsMk0 hChR
      ⟨fun h10 => by rw [hi_step]; exact whirVerTape_witCh1 T rowAt i hsMk0 hsCh h10,
       fun h10 => by rw [hi_step]; exact whirVerTape_witCh0 T rowAt i hsMk0 hsCh h10⟩
      (fun k => by dsimp only [whirVerTape]; rw [hi_step])
      hRpc (fun h10 => hmc_all.2.2.2 hsCh h10) hve hvy)

/-- **Master `WhirVerAir` (`§8`) Soundness Theorem (`whirVerAir_sound`):**
From ANY satisfying `WhirVerAirTrace pubIo cfg` (derived from `WhirVerAir` polynomial constraints,
`PhaseProgLut(1024)`, `s_DagAuth` + `s_E`, and `LogUp-GKR` bus balance), there ALWAYS exists a
concrete witness tape `tape : FsmTape` and finite step count `steps : Nat` such that the executable
`WhirVerFsm` interpreter accepts:
`runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true`! -/
theorem whirVerAir_sound {pubIo : PubIoMap} {cfg : WhirVerConfig}
    (T : WhirVerAirTrace pubIo cfg) :
    ∃ (tape : FsmTape) (steps : Nat),
      runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true := by
  have htblLe : cfg.phaseTable.size ≤ phaseLutSize := by
    have h := T.cfgValid
    unfold WhirVerConfig.isValid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  let edges := T.fsmRows.map fun e => (e.1, e.2.1)
  have hnosink : ∀ e ∈ edges, e.1 ≠ FsmExecVertex.halt := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    have hst : u.st < cfg.phaseTable.size := (T.fsmRows_valid _ hmem).1.hst_lt
    intro heq
    have hst_eq : u.st = fsmHaltSentinel := congrArg FsmExecVertex.st heq
    unfold fsmHaltSentinel pcHaltSentinel phaseLutSize at *; omega
  have hne : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges FsmExecVertex.init FsmExecVertex.halt
      (le_refl _) hne hnosink T.fsm_flow_init T.fsm_flow_halt T.fsm_flow_mid
  classical
  have hrow_ex : ∀ (i : Nat) (hi : i + 1 < path.length),
      ∃ w : MacroRow Goldilocks, (path[i], path[i + 1], w) ∈ T.fsmRows := by
    intro i hi
    rcases List.mem_map.mp (hpath i hi) with ⟨⟨u, v, w⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨w, hmem⟩
  let rowAt (i : Nat) : MacroRow Goldilocks :=
    if hi : i + 1 < path.length then Classical.choose (hrow_ex i hi) else fun _ _ => 0
  have hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.fsmRows := fun i hi => by
    simp only [rowAt, hi, ↓reduceDIte]
    exact Classical.choose_spec (hrow_ex i hi)
  have hlen_ge2 : 2 ≤ path.length := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps =>
      cases ps with
      | nil => exact absurd ((Option.some.inj hhead).symm.trans (Option.some.inj hlast)) hne
      | cons _ _ => simp
  have hpath0 : path[0]'(by omega) = FsmExecVertex.init := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps => exact Option.some.inj hhead
  have hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = FsmExecVertex.halt := fun hi => by
    have h1 : path.getLast? = some (path[path.length - 1]'hi) := by
      rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem hi]
    exact Option.some.inj (h1.symm.trans hlast)
  refine ⟨whirVerTape T rowAt, path.length - 2, ?_⟩
  unfold runWhirVerFsm
  have h0 := whirVer_run_from (fun i hi => (T.fsmRows_valid _ (hrowAt_mem i hi)).1.hst_lt)
    hpathLast (whirVerAir_step_sim T htblLe path rowAt hrowAt_mem)
    (path.length - 2) 0 (by omega) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [hpath0]; rfl)
  have hst0 :
      ({ step := (path[0]'(by omega)).step, st := (path[0]'(by omega)).st,
         idx := (path[0]'(by omega)).idx, j := (path[0]'(by omega)).j,
         a0 := (path[0]'(by omega)).a0, a1 := (path[0]'(by omega)).a1,
         e := (path[0]'(by omega)).e, y := (path[0]'(by omega)).y,
         mem := whirVerMemAfter path rowAt 0 } : FsmState) = FsmState.init := by
    rw [hpath0, whirVerMemAfter_zero]
    rfl
  rw [hst0] at h0
  exact h0

/-! ### 5.5 Top-Level Path I Compositional Soundness Theorems (`Hop 4` / `Hop 4a` / `Hop 4b` → `Hop 3`) -/

/-- **Compositional `Hop 4` → `Hop 3` Bound Soundness (`hop4_air_implies_verifyBoundHop3Transparent`):**
Composes `whirVerAir_sound` (`WhirVerAirTrace` → accepting `runWhirVerFsm`) with an explicit
schedule-refinement hypothesis `hScheduleSound` stating that accepting execution of `cfg`
certifies a valid `Hop 3` `F9 04` envelope for `(hop3Params, hop3Cfg, innerVk, claim, hop3Vk)`,
and unpacks the resulting `verifyBoundHop3TransparentForProgWith` acceptance into `root_0` equality
plus unmodified `Cryptix.CertiWHIR.verifyTransparentMultiWith`.

**Scope:** Proves the `WhirVerAir` trace → `WhirVerFsm` → unpacked `Hop 3` WHIR composition;
proving `hScheduleSound` for the concrete compiled `WhirVerTables` schedule and extracting `T`
from a raw verified `Hop 4` proof remain explicit proof boundaries. -/
theorem hop4_air_implies_verifyBoundHop3Transparent
    {H : WhirHashOracle} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64}
    (T : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg)
    (hScheduleSound : ∀ tape maxSteps,
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64With H hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith H hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64With H hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      verifyBoundHop3TransparentForProgWith H hop3Cfg hop3Params innerVk claim hop3Env = true ∧
      unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H hop3Params
        (hop3PubIoBytes innerVk claim)
        (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody = true := by
  obtain ⟨tape, steps, hrun⟩ := whirVerAir_sound T
  obtain ⟨hvk, hop3Env, hhop3⟩ := hScheduleSound tape (steps + 1) hrun
  unfold verifyBoundHop3TransparentForProgWith at hhop3
  rcases Option.isSome_iff_exists.mp hhop3 with ⟨_, hrun3⟩
  by_cases hg : hop3Params.mode != .transparent || !hop3Params.shapeValid ||
      hop3Params.numCols != 20 || !hop3Cfg.isValid
  · simp [hg] at hrun3
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun3
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨⟨airSection, whirBody⟩, hunp, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨outer, hair, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨whirRoot0, hroot, hrun3⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun3
  simp only [hreq, Bool.false_eq_true, ↓reduceIte] at hrun3
  by_cases hwhir : !(Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody)
  · simp [hwhir] at hrun3
  simp only [bne_iff_ne, Bool.not_eq_true', Decidable.not_not] at hreq hwhir
  refine ⟨hvk, hop3Env, airSection, whirBody, outer, ?_, hunp, hair, ?_, ?_⟩
  · unfold verifyBoundHop3TransparentForProgWith
    simp [hg, hunp, hair, hroot, hreq, hwhir]
  · rw [hroot, hreq]
  · cases hw : Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody <;>
      simp_all

/-- **Compositional `Hop 4` → `Cryptix.CertiWHIR.verifyTransparentMulti` Soundness:**
Specializes `hop4_air_implies_verifyBoundHop3Transparent` to `blake2bWhirOracle`, conditioned on
an extracted `WhirVerAirTrace` `T` and schedule-refinement hypothesis `hScheduleSound`. -/
theorem hop4_air_implies_verifyTransparentMulti
    {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64}
    (T : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg)
    (hScheduleSound : ∀ tape maxSteps,
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨hvk, _, _, whirBody, outer, _, _, _, _, hwhir⟩ :=
    hop4_air_implies_verifyBoundHop3Transparent (H := blake2bWhirOracle) T hScheduleSound
  exact ⟨hvk, whirBody, outer.zWhir, outer.targets, hwhir⟩

/-- **Compositional 2-Hop Bridge Soundness (`Hop 4b m_4=23 ZK → Hop 4a m=24 Trans → Hop 3`, `#1295`/`#1298`):**
Composes `whirVerAir_sound` on `T4b` (binding BOTH `hop3Vk` on `TAG_PUB_IO(8..11)` AND `hop4aVk` on
`TAG_PUB_IO(12..15)` via `hop4PubIoMapOpt`) with explicit schedule-refinement hypotheses
`h4bSound` (supplying the accepted `Hop 4a` proof and its extracted `WhirVerAirTrace` `T4a`) and
`h4aSound` to yield `Cryptix.CertiWHIR.verifyTransparentMulti` acceptance at `Hop 3`. -/
theorem hop4_bridge_zk_implies_verifyTransparentMulti
    {preset : Hop4Preset} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg4b cfg4a : WhirVerConfig} {innerVk claim hop3Vk hop4aVk : Digest64}
    (T4b : WhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b)
    (h4bSound : ∀ tape maxSteps,
      runWhirVerFsm cfg4b.phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      ∃ (hop4aEnv : ByteArray) (_ : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg4a),
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true)
    (h4aSound : ∀ tape maxSteps,
      runWhirVerFsm cfg4a.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg4a.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (∃ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨tape4b, steps4b, hrun4b⟩ := whirVerAir_sound T4b
  obtain ⟨h3vk, h4avk, hop4aEnv, T4a, h4aAccept⟩ := h4bSound tape4b (steps4b + 1) hrun4b
  obtain ⟨_, hop3Body, zWhir, targets, h3whir⟩ :=
    hop4_air_implies_verifyTransparentMulti T4a h4aSound
  exact ⟨h3vk, h4avk, ⟨hop4aEnv, h4aAccept⟩, hop3Body, zWhir, targets, h3whir⟩

end Cryptix.CertiWHIR.Exec.Hop4AirSound
