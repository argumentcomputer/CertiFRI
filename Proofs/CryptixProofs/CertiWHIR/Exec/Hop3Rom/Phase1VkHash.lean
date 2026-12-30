import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkAuth

/-!
# `Hop 3` Phase 1 `DOM_V7_VK` Preimage Hashing & Combined Auth Certification (`Phase1VkHash`)

Machine-level `ExecLeadsP` Hoare-logic proofs for the exact `PROG_VERIFY_BATCH_V7`
Phase 1 verifying-key preimage streaming (`p1_vk_hash`, `839` instrs, `469e747` PC `3624..4463`),
and its composition with Option 1A `DOM_V7_VK_AUTH` (`p1_vk_auth`, `378` instrs, `4463..4841`):

- `emitP1VhHeader` (`43` instrs, `+0..+43`): `sub_b2_init(16)`, `[5u64, 1u8, 3u64, n_circ]`, `t[0] = 0`.
- `emitP1VhS2wCc` (`106` instrs, `+51..+157`): exact `s2_w = lookupGroups lkpLen gsize * 5` and
  `constraint_count = zero_len + s2_w`.
- `emitP1VhCircHeader` (`152` instrs, `+157..+309`): 12 per-circuit header fields.
- `emitP1VhNodes` (`95` instrs, `+309..+404`): streams all `node_len` AST nodes.
- `emitP1VhZeros` (`72` instrs, `+404..+476`): streams `zero_len` + `encMany encU32 zeros`.
- `emitP1VhLookups` (`144` instrs, `+476..+620`): streams `lkp_len` + all `(mult, arg_len, args)`.
- `exec_emitPhase1VkHash` (`3624..4463`): proves `DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta)`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Exact `469e747` Instruction Emitters (`p1_vk_hash`, `839` instrs, `3624..4463`) -/

/-- Header of `p1_vk_hash` (`43` instrs, `entryPc .. entryPc + 43`):
`sub_b2_init(DOM_V7_VK=16)`, push `[5u64, 1u8, 3u64, n_circ]`, `t[0] = 0`. -/
def emitP1VhHeader (pcs : Hop3B2SubPcs) : List VmInstr :=
  ([insMoviNat 16] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.initPc]) ++
  emitB2PushValImm 5 pcs.pushValPc ++
  emitB2PushByteImm 1 pcs.pushBytePc ++
  emitB2PushValImm 3 pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0))

@[simp] theorem emitP1VhHeader_length (pcs : Hop3B2SubPcs) :
    (emitP1VhHeader pcs).length = 43 := by
  simp only [emitP1VhHeader, List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitB2PushValImm_length, emitB2PushByteImm_length,
    emitB2PushValAddr_length]

/-- Per-circuit `s2_w` and `constraint_count` computation (`106` instrs, `s2wPc .. s2wPc + 106`). -/
def emitP1VhS2wCc (s2wPc : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  let divPc := s2wPc + 33
  let s2okPc := s2wPc + 81
  ([insMoviNat 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1)) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_LEN ++ emitBeqImm 0 s2okPc) ++
  ([insSubi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_GSIZE ++ emitStoreR0Abs (Hop3ProdRam.t 4)) ++
  -- `p1_vh_div` (`s2wPc + 33 .. s2wPc + 81`, `48` instrs):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ emitStoreR0Abs Ram.ARG0 ++
   emitLoadAbs (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG1 ++ [insJal pcs.ltBoolPc]) ++
  (emitLoadAbs Ram.RET0 ++ emitBneImmSkip 0 s2okPc (s2wPc + 58)) ++
  (emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++
   [insSubR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++ [insJmp divPc]) ++
  -- `p1_vh_s2ok` (`s2wPc + 81 .. s2wPc + 106`, `25` instrs):
  (emitLoadAbs (Hop3ProdRam.t 1) ++ [insScaleR0 5 0] ++ emitStoreR0Abs (Hop3ProdRam.t 1)) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.ZERO_LEN ++ [insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 2))

@[simp] theorem emitP1VhS2wCc_length (s2wPc : Nat) (pcs : Hop3B2SubPcs) :
    (emitP1VhS2wCc s2wPc pcs).length = 106 := by
  simp only [emitP1VhS2wCc, List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitLoadAbs_len, emitBeqImm_len, emitBneImmSkip_len, emitLoadCm]

/-- Per-circuit 12-field header push (`152` instrs, `+157..+309`). -/
def emitP1VhCircHeader (pcs : Hop3B2SubPcs) : List VmInstr :=
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.MAIN_W ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_W ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_LEN ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  emitB2PushValAddr (Hop3ProdRam.t 1) pcs.pushValPc ++
  emitB2PushValImm 20 pcs.pushValPc ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_GSIZE ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  emitB2PushValAddr (Hop3ProdRam.t 2) pcs.pushValPc ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.MAX_DEG ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_PREF ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.USER_MAX ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushU32Pc]) ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.NODE_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  emitB2PushValAddr (Hop3ProdRam.t 3) pcs.pushValPc ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.NODE_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 4))

@[simp] theorem emitP1VhCircHeader_length (pcs : Hop3B2SubPcs) :
    (emitP1VhCircHeader pcs).length = 152 := by
  simp only [emitP1VhCircHeader, List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitLoadAbs_len, emitB2PushValAddr_length, emitB2PushValImm_length, emitLoadCm]

/-- Per-circuit AST node streaming loop (`95` instrs, `ndStart .. ndStart + 95`). -/
def emitP1VhNodes (ndStart : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  let ndLoop := ndStart + 5
  let vhn0 := ndStart + 54
  let vhn1 := ndStart + 63
  let vhn2 := ndStart + 83
  let vhnNxt := ndStart + 88
  let ndDone := ndStart + 95
  (emitSetReg 1 0 ++ [insMoviNat 0, insExt5FromR0, insStoreMem (Hop3ProdRam.t 5)]) ++
  -- `p1_vh_nd` (`ndStart + 5 .. ndStart + 24`, `19` instrs):
  (emitSetReg 1 0 ++ [insLoadMem (Hop3ProdRam.t 3), insMovFromR0 2, insLoadMem (Hop3ProdRam.t 5),
    insBeq 2 ndDone, insMovFromR0 2, insLoadMem (Hop3ProdRam.t 4), insAddR 2, insMovFromR0 1,
    insLoadMem Hop3ProdRam.nodeMeta]) ++
  (emitSetReg 1 0 ++ [insStoreMem (Hop3ProdRam.t 6), insExt5GetLimb 0, insExt5FromR0,
    insStoreMem (Hop3ProdRam.t 7), insStoreMem Ram.ARG0, insJal pcs.pushBytePc]) ++
  -- Dispatch (`ndStart + 24 .. ndStart + 41`, `17` instrs):
  (emitSetReg 1 0 ++ [insLoadMem (Hop3ProdRam.t 7), insBeq 1 vhn0, insMovFromR0 2,
    insMoviNat 1, insBeq 2 vhn1, insMoviNat 2, insBeq 2 vhn2,
    insMoviNat 3, insBeq 2 vhnNxt, insMoviNat 4, insBeq 2 vhnNxt,
    insMoviNat 5, insBeq 2 vhnNxt, insMoviNat 9, insBeq 2 vhn2]) ++
  -- Tags 6,7,8 (`ndStart + 41 .. ndStart + 54`, `13` instrs):
  ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc] ++
   emitSetReg 1 0 ++
   [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc, insJmp vhnNxt]) ++
  -- Tag 0 (`ndStart + 54 .. ndStart + 63`, `9` instrs):
  ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insMovFromR0 1, insLoadMem Hop3ProdRam.constPool] ++
   emitSetReg 1 0 ++ [insStoreMem Ram.ARG0, insJal pcs.pushValPc, insJmp vhnNxt]) ++
  -- Tag 1 (`ndStart + 63 .. ndStart + 83`, `20` instrs):
  ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushBytePc] ++
   emitSetReg 1 0 ++
   [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushBytePc] ++
   emitSetReg 1 0 ++
   [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 3, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc, insJmp vhnNxt]) ++
  -- Tags 2, 9 (`ndStart + 83 .. ndStart + 88`, `5` instrs):
  [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc] ++
  -- `p1_vhn_nxt` (`ndStart + 88 .. ndStart + 95`, `7` instrs):
  (emitSetReg 1 0 ++ [insLoadMem (Hop3ProdRam.t 5), insAddi 1, insExt5FromR0, insStoreMem (Hop3ProdRam.t 5), insJmp ndLoop])

@[simp] theorem emitP1VhNodes_length (ndStart : Nat) (pcs : Hop3B2SubPcs) :
    (emitP1VhNodes ndStart pcs).length = 95 := by
  simp only [emitP1VhNodes, List.length_append, List.length_cons, List.length_nil,
    emitSetReg_ne0_len (by decide : (1 : Nat) ≠ 0)]

/-- Per-circuit `zeros` streaming loop (`72` instrs, `zStart .. zStart + 72`). -/
def emitP1VhZeros (zStart : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  let zLoop := zStart + 37
  let zDone := zStart + 72
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.ZERO_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  emitB2PushValAddr (Hop3ProdRam.t 3) pcs.pushValPc ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.ZERO_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 4)) ++
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 5)) ++
  -- `p1_vh_z` (`zStart + 37 .. zStart + 72`, `35` instrs):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insBeq 2 zDone]) ++
  (emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
   [insAddR 2, insAddi Hop3ProdRam.zeros, insMovFromR0 1, insLoadMem 0] ++
   emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushU32Pc]) ++
  (emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++ [insJmp zLoop])

@[simp] theorem emitP1VhZeros_length (zStart : Nat) (pcs : Hop3B2SubPcs) :
    (emitP1VhZeros zStart pcs).length = 72 := by
  simp only [emitP1VhZeros, List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitLoadAbs_len, emitB2PushValAddr_length, emitLoadCm]

/-- Per-circuit `lookups` streaming loop (`144` instrs, `lkStart .. lkStart + 144`). -/
def emitP1VhLookups (lkStart : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  let lkLoop := lkStart + 37
  let lkaLoop := lkStart + 99
  let lkaDone := lkStart + 134
  let lkDone := lkStart + 144
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  emitB2PushValAddr (Hop3ProdRam.t 3) pcs.pushValPc ++
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 4)) ++
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 5)) ++
  -- `p1_vh_lk` (`lkStart + 37 .. lkStart + 144`, `107` instrs):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insBeq 2 lkDone]) ++
  (emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
   [insAddR 2, insAddi Hop3ProdRam.lkpMeta, insMovFromR0 1, insLoadMem 0] ++
   emitStoreAbs (Hop3ProdRam.t 6)) ++
  ([insExt5GetLimb 0] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushU32Pc]) ++
  (emitLoadAbs (Hop3ProdRam.t 6) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
   emitB2PushValAddr (Hop3ProdRam.t 7) pcs.pushValPc) ++
  (emitLoadAbs (Hop3ProdRam.t 6) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 9)) ++
  -- `p1_vh_lka` (`lkStart + 99 .. lkStart + 134`, `35` instrs):
  (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++ [insBeq 2 lkaDone]) ++
  (emitLoadAbs (Hop3ProdRam.t 8) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++
   [insAddR 2, insAddi Hop3ProdRam.lkpArgs, insMovFromR0 1, insLoadMem 0] ++
   emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushU32Pc]) ++
  (emitLoadAbs (Hop3ProdRam.t 9) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++ [insJmp lkaLoop]) ++
  -- `p1_vh_lka_done` (`lkStart + 134 .. lkStart + 144`, `10` instrs):
  (emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++ [insJmp lkLoop])

@[simp] theorem emitP1VhLookups_length (lkStart : Nat) (pcs : Hop3B2SubPcs) :
    (emitP1VhLookups lkStart pcs).length = 144 := by
  simp only [emitP1VhLookups, List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitStoreAbs_len, emitLoadAbs_len, emitB2PushValAddr_length, emitLoadCm]

/-- Full Phase 1 `DOM_V7_VK` hashing emitter (`839` instrs, exact `469e747` PC `3624..4463`,
`p1_vh_done = entryPc + 630 = 4254`). -/
def emitPhase1VkHash (entryPc : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  let vhCircPc := entryPc + 43
  let vhDonePc := entryPc + 630
  emitP1VhHeader pcs ++
  (emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 vhDonePc]) ++
  emitP1VhS2wCc (entryPc + 51) pcs ++
  emitP1VhCircHeader pcs ++
  emitP1VhNodes (entryPc + 309) pcs ++
  emitP1VhZeros (entryPc + 404) pcs ++
  emitP1VhLookups (entryPc + 476) pcs ++
  (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp vhCircPc]) ++
  -- `p1_vh_done` (`entryPc + 630 .. entryPc + 839`, `209` instrs):
  ([insJal pcs.finPc] ++ emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
   emitReadB2Digest64 (Hop3ProdRam.t 0) Hop3ProdRam.v7VkDig)

private theorem emitLoadCm_len (circMetaBase ciAddr field : Nat) :
    (emitLoadCm circMetaBase ciAddr field).length = 6 := by
  simp only [emitLoadCm, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitPackR0123_len_vh (dstCell : Nat) :
    (emitPackR0123 dstCell).length = 10 := by
  simp only [emitPackR0123, List.length_append, List.length_cons, List.length_nil, emitStoreAbs_len]

private theorem emitReadB2Lane_len_vh (hAddr dstBase lane : Nat) :
    (emitReadB2Lane hAddr dstBase lane).length = 50 := by
  simp only [emitReadB2Lane, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitPackR0123_len_vh, emitStoreR0Abs_len]

private theorem emitReadB2Digest64_len_vh (hAddr dstBase : Nat) :
    (emitReadB2Digest64 hAddr dstBase).length = 200 := by
  simp only [emitReadB2Digest64, List.length_append, emitReadB2Lane_len_vh]

@[simp] theorem emitPhase1VkHash_length (e : Nat) (pcs : Hop3B2SubPcs) :
    (emitPhase1VkHash e pcs).length = 839 := by
  unfold emitPhase1VkHash; dsimp only
  simp only [emitP1VhHeader_length, emitP1VhS2wCc_length,
    emitP1VhCircHeader_length, emitP1VhNodes_length, emitP1VhZeros_length,
    emitP1VhLookups_length, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitReadB2Digest64_len_vh]

/-! ## 2. Pure Preimage Specification Helpers -/

/-- Exact per-node byte encoding in `v7VkDigestPreimage` (`Hop3Air.lean:251-262`). -/
def v7NodeBytes : Node Goldilocks → List UInt8
  | .const a => Wire.encU8 0 ++ Wire.encFelt a
  | .var col => Wire.encU8 1 ++ Wire.encU8 (v7SourceCode col.source)
      ++ Wire.encU8 (if col.next then 1 else 0) ++ Wire.encU32 col.index
  | .pub idx => Wire.encU8 2 ++ Wire.encU32 idx
  | .isFirstRow => Wire.encU8 3
  | .isLastRow => Wire.encU8 4
  | .isTransition => Wire.encU8 5
  | .add a b => Wire.encU8 6 ++ Wire.encU32 a ++ Wire.encU32 b
  | .sub a b => Wire.encU8 7 ++ Wire.encU32 a ++ Wire.encU32 b
  | .mul a b => Wire.encU8 8 ++ Wire.encU32 a ++ Wire.encU32 b
  | .neg a => Wire.encU8 9 ++ Wire.encU32 a

/-- Exact per-lookup byte encoding in `v7VkDigestPreimage`. -/
def v7LookupBytes (l : Lookup) : List UInt8 :=
  Wire.encU32 l.multiplicity ++ Wire.encU64 l.args.size ++ Wire.encMany Wire.encU32 l.args

/-- Exact per-circuit byte encoding in `v7VkDigestPreimage`. -/
def v7CircuitBytes (c : Circuit Goldilocks) (lkpPref userMax : Nat) : List UInt8 :=
  Wire.encU64 c.mainWidth ++ Wire.encU64 c.preprocessedWidth ++ Wire.encU64 c.preprocessedHeight ++
  Wire.encU64 c.graph.lookups.size ++ Wire.encU64 c.stage2Width ++ Wire.encU64 20 ++
  Wire.encU64 c.lookupGroupSize ++ Wire.encU64 c.constraintCount ++ Wire.encU64 c.maxConstraintDegree ++
  Wire.encU64 lkpPref ++ Wire.encU32 userMax ++ Wire.encU64 c.graph.nodes.size ++
  (c.graph.nodes.toList.flatMap v7NodeBytes) ++
  Wire.encU64 c.graph.zeros.size ++ Wire.encMany Wire.encU32 c.graph.zeros ++
  Wire.encU64 c.graph.lookups.size ++
  (c.graph.lookups.toList.flatMap v7LookupBytes)

private theorem encU8_len_vh (n : Nat) : (Wire.encU8 n).length = 1 := rfl
private theorem encU32_len_vh (n : Nat) : (Wire.encU32 n).length = 4 := rfl
private theorem encU64_len_vh (n : Nat) : (Wire.encU64 n).length = 8 := rfl
private theorem encFelt_len_vh (x : Goldilocks) : (Wire.encFelt x).length = 8 := rfl

theorem v7NodeBytes_length_le (nd : Node Goldilocks) : (v7NodeBytes nd).length ≤ 9 := by
  cases nd <;> simp only [v7NodeBytes, List.length_append, encU8_len_vh, encU32_len_vh, encFelt_len_vh] <;> omega

theorem v7LookupBytes_length_le {l : Lookup} (h : l.args.size ≤ Hop3ProdRam.maxLkpArgs) :
    (v7LookupBytes l).length ≤ 12 + 4 * Hop3ProdRam.maxLkpArgs := by
  have hM : ∀ xs : Array Nat, (Wire.encMany Wire.encU32 xs).length = 4 * xs.size := fun xs => by
    unfold Wire.encMany; rw [List.length_flatMap]
    have : ∀ l : List Nat, (l.map fun x => (Wire.encU32 x).length).sum = 4 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons _ t ih => rw [List.map_cons, List.sum_cons, List.length_cons, encU32_len_vh, ih]; omega
    simpa [Array.length_toList] using this xs.toList
  simp only [v7LookupBytes, List.length_append, encU32_len_vh, encU64_len_vh, hM]; omega

theorem v7VkDigestPreimage_eq_range (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta) :
    (v7VkDigestPreimage sys vkMeta).data.toList =
      Wire.encU64 5 ++ Wire.encU8 1 ++ Wire.encU64 3 ++ Wire.encU64 sys.circuits.size ++
      ((List.range sys.circuits.size).flatMap fun ci =>
        let c := sys.circuits.getD ci default
        v7CircuitBytes c (vkMeta.lookupPrefixLens.getD ci c.graph.nodes.size)
          (vkMeta.userMaxes.getD ci 0)) := by
  have hZip : ∀ (k : Nat) (hk : k ≤ sys.circuits.size),
      ((sys.circuits.toList.take k).zipIdx.flatMap fun (c, i) =>
        v7CircuitBytes c (vkMeta.lookupPrefixLens.getD i c.graph.nodes.size) (vkMeta.userMaxes.getD i 0)) =
      ((List.range k).flatMap fun ci =>
        let c := sys.circuits.getD ci default
        v7CircuitBytes c (vkMeta.lookupPrefixLens.getD ci c.graph.nodes.size) (vkMeta.userMaxes.getD ci 0)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have htk : sys.circuits.toList.take (k + 1) = sys.circuits.toList.take k ++ [sys.circuits[k]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
      have hlenTk : (sys.circuits.toList.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ sys.circuits.size)]
      have hgetD : sys.circuits.getD k default = sys.circuits[k]'(by omega) := by simp [Array.getD, show k < sys.circuits.size by omega]
      rw [htk, List.zipIdx_append, List.flatMap_append, ih (by omega), hlenTk, List.range_succ, List.flatMap_append]
      simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hgetD]
  have hAll := hZip sys.circuits.size (le_refl _)
  rw [List.take_of_length_le (by simp)] at hAll
  have hEqBody : (v7VkDigestPreimage sys vkMeta).data.toList =
      Wire.encU64 5 ++ Wire.encU8 1 ++ Wire.encU64 3 ++ Wire.encU64 sys.circuits.size ++
      (sys.circuits.toList.zipIdx.flatMap fun (c, i) =>
        v7CircuitBytes c (vkMeta.lookupPrefixLens.getD i c.graph.nodes.size)
          (vkMeta.userMaxes.getD i 0)) := by
    unfold v7VkDigestPreimage v7CircuitBytes v7NodeBytes v7LookupBytes
    rfl
  rw [hEqBody, hAll]

/-- Frame predicate: all app RAM addresses `≥ APP_BASE` outside the temporary scratch cells `t[0..9]`. -/
def VhAppFrame (a : Nat) : Prop :=
  StdRam.APP_BASE ≤ a ∧ ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)

/-- Frame predicate preserving `t[0]` (`ci`) as well as all non-scratch app RAM. -/
def VhCircFrame (a : Nat) : Prop :=
  StdRam.APP_BASE ≤ a ∧ ¬ (Hop3ProdRam.tBase + 1 ≤ a ∧ a < Hop3ProdRam.tBase + 10)

theorem hop3Phase1MemInv_congr {mem1 mem2 : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hAgree : MemAgreeOn (fun a => Hop3ProdRam.prepCommit ≤ a ∧ ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) mem1 mem2)
    (hP1 : Hop3Phase1MemInv mem1 sys vkMeta) :
    Hop3Phase1MemInv mem2 sys vkMeta := by
  have hA : ∀ a, Hop3ProdRam.tBase + 20 ≤ a → mem2 a = mem1 a := fun a ha =>
    hAgree a ⟨by unfold Hop3ProdRam.prepCommit Hop3ProdRam.tBase at *; omega,
      fun ⟨_, h2⟩ => by omega⟩
  have hPC : ∀ a, Hop3ProdRam.prepCommit ≤ a → a < Hop3ProdRam.prepCommit + 16 → mem2 a = mem1 a := fun a h1 h2 =>
    hAgree a ⟨h1, fun ⟨h3, _⟩ => by unfold Hop3ProdRam.prepCommit Hop3ProdRam.tBase at *; omega⟩
  have hF := hP1.fri_ok
  refine {
    fri_ok := ⟨by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.2.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.2.2.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.2.2.2.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.2.2.2.2.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.2.2.2.2.2.1,
      by rw [hAgree _ ⟨by decide, by decide⟩]; exact hF.2.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2⟩
    maxLogDeg_eq := hP1.maxLogDeg_eq
    ncirc_pos := hP1.ncirc_pos
    ncirc_le := hP1.ncirc_le
    prepIdx_size := hP1.prepIdx_size
    lkpPref_size := hP1.lkpPref_size
    userMax_size := hP1.userMax_size
    mem_nCirc := by rw [hAgree _ ⟨by decide, by decide⟩]; exact hP1.mem_nCirc
    circuits_ok := fun ci hci => by
      have hc := hP1.circuits_ok ci hci
      have hcm : ∀ off, mem2 (Hop3ProdRam.circMeta + 16 * ci + off) = mem1 (Hop3ProdRam.circMeta + 16 * ci + off) :=
        fun off => hA _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.tBase; omega)
      have hNo : circNodeOff mem2 ci = circNodeOff mem1 ci := by unfold circNodeOff; rw [hcm]
      have hZo : circZeroOff mem2 ci = circZeroOff mem1 ci := by unfold circZeroOff; rw [hcm]
      have hLo : circLkpOff mem2 ci = circLkpOff mem1 ci := by unfold circLkpOff; rw [hcm]
      refine {
        nodeOff_bound := by rw [hNo]; exact hc.nodeOff_bound
        zeroOff_bound := by rw [hZo]; exact hc.zeroOff_bound
        lkpOff_bound := by rw [hLo]; exact hc.lkpOff_bound
        mainW_pos := hc.mainW_pos, mainW_le := hc.mainW_le, prepW_le := hc.prepW_le
        maxDeg_lt := hc.maxDeg_lt, gsize_pos := hc.gsize_pos, gsize_le := hc.gsize_le
        lkpPref_le := hc.lkpPref_le, userMax_lt := hc.userMax_lt
        s2w_eq := hc.s2w_eq, s2w_le := hc.s2w_le, cc_eq := hc.cc_eq
        qd_le_blowup := hc.qd_le_blowup, qd_mul5_le := hc.qd_mul5_le
        prep_spec := by
          rcases hc.prep_spec with ⟨h1, h2, h3, h4, h5⟩ | ⟨plh, ridx, h1, h2, h3, h4, h5, h6, h7, h8⟩
          · exact Or.inl ⟨h1, h2, h3, by rw [hcm, h4], by rw [hcm, h5]⟩
          · exact Or.inr ⟨plh, ridx, h1, h2, h3, h4, h5, h6, by rw [hcm, h7], by rw [hcm, h8]⟩
        cm_mainW := by rw [hcm, hc.cm_mainW]
        cm_prepW := by rw [hcm, hc.cm_prepW]
        cm_prepH := by rw [hcm, hc.cm_prepH]
        cm_maxDeg := by rw [hcm, hc.cm_maxDeg]
        cm_gsize := by rw [hcm, hc.cm_gsize]
        cm_nodeOff := by rw [hNo, hcm, hc.cm_nodeOff]
        cm_nodeLen := by rw [hcm, hc.cm_nodeLen]
        cm_lkpPref := by rw [hcm, hc.cm_lkpPref]
        cm_zeroOff := by rw [hZo, hcm, hc.cm_zeroOff]
        cm_zeroLen := by rw [hcm, hc.cm_zeroLen]
        cm_lkpOff := by rw [hLo, hcm, hc.cm_lkpOff]
        cm_lkpLen := by rw [hcm, hc.cm_lkpLen]
        cm_userMax := by rw [hcm, hc.cm_userMax]
        cm_qd := by rw [hcm, hc.cm_qd]
        nodes_ok := fun i hi => by
          obtain ⟨deg, hnd⟩ := hc.nodes_ok i hi
          refine ⟨deg, ?_⟩
          rw [hNo, hA _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.tBase; omega)]
          unfold NodeCellOk at hnd ⊢
          refine ⟨hnd.1, hnd.2.1, ?_⟩
          cases hnd' : (sys.circuits[ci]'hci).graph.nodes[i]'hi with
          | const a =>
            rw [hnd'] at hnd
            rcases hnd.2.2 with ⟨hc0, cidx, hcidx, hc1, hcp⟩
            exact ⟨hc0, cidx, hcidx, hc1, by rw [hA _ (by unfold Hop3ProdRam.constPool Hop3ProdRam.tBase; omega), hcp]⟩
          | var col => rw [hnd'] at hnd; exact hnd.2.2
          | pub idx => rw [hnd'] at hnd; exact hnd.2.2
          | isFirstRow => rw [hnd'] at hnd; exact hnd.2.2
          | isLastRow => rw [hnd'] at hnd; exact hnd.2.2
          | isTransition => rw [hnd'] at hnd; exact hnd.2.2
          | add a b => rw [hnd'] at hnd; exact hnd.2.2
          | sub a b => rw [hnd'] at hnd; exact hnd.2.2
          | mul a b => rw [hnd'] at hnd; exact hnd.2.2
          | neg a => rw [hnd'] at hnd; exact hnd.2.2
        zeros_ok := fun i hi => by
          have ⟨h1, h2⟩ := hc.zeros_ok i hi
          exact ⟨h1, by rw [hZo, hA _ (by unfold Hop3ProdRam.zeros Hop3ProdRam.tBase; omega), h2]⟩
        lookups_ok := fun j hj => by
          obtain ⟨argOff, h1, h2, h3, h4, h5, h6⟩ := hc.lookups_ok j hj
          rw [hLo, hA _ (by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.tBase; omega)]
          exact ⟨argOff, h1, h2, h3, h4, h5, fun k hk =>
            ⟨(h6 k hk).1, by rw [hA _ (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.tBase; omega)]; exact (h6 k hk).2⟩⟩
      }
    prepCommit_ok := by
      have hp := hP1.prepCommit_ok
      cases hpc : sys.preprocessedCommit with
      | none =>
        rw [hpc] at hp; exact ⟨by rw [hAgree _ ⟨by decide, by decide⟩, hp.1], hp.2⟩
      | some pcDig =>
        rw [hpc] at hp
        exact ⟨by rw [hAgree _ ⟨by decide, by decide⟩, hp.1],
          fun w hw => by
            rw [hPC _ (by omega) (by omega), hPC _ (by omega) (by omega)]
            exact hp.2.1 w hw, hp.2.2⟩
  }

private theorem codeAt_peel_vh {prog : Array VmInstr} {base : Nat} {xs ys : List VmInstr} {nx ny : Nat}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem lt_ord_vh {n : Nat} (h : n < 40000) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem b2h_ord_mono_vh {a b c d e : Nat} (hle : b ≤ a + c)
    (hord : 8 * (a + d) + 8 < Goldilocks.order) (hce : c + e ≤ d) :
    8 * (b + e) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (by omega)) 8) hord

private theorem encFelt_ofNat_vh {n : Nat} (hn : n < Goldilocks.order) :
    Wire.encFelt (Goldilocks.ofNat n) = Wire.encU64 n := by
  unfold Wire.encFelt
  change Wire.encU64 (Goldilocks.ofNat n).toNat = _
  rw [gl_toNat_ofNat_of_lt hn]

/-! ## 3. Certified Sub-Section Hoare Triples for `p1_vk_hash` -/

section VkHashProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Helper: execute `emitLoadCm circMeta (t 0) field ++ emitStoreR0Abs ARG0 ++ [insJal pushValPc]` (`12` instrs). -/
private theorem exec_vh_pushCmVal {pc sp ci field val : Nat} {pcs : Hop3B2SubPcs} {bs : List UInt8}
    (hpcOrd : pc + 12 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hci : ci < Hop3ProdRam.maxCirc) (hvalOrd : val < Goldilocks.order)
    (hLen : bs.length + 8 < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) field ++
      emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 12)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem (Hop3ProdRam.circMeta + 16 * ci + field) = GoldilocksExt5.embed (Goldilocks.ofNat val) ∧
        field < 16 ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU64 val) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hT0, hCm, hFld, hhOrd, hInv⟩ hrun0
  have hlen : (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) field ++
      emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc]).length = 12 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len]
  have ⟨p1, hcJ, l1⟩ := codeAt_peel_vh hcode hlen (nx := 11) (ny := 1) rfl
  have ⟨hcCm, hcSt, _⟩ := codeAt_peel_vh p1 l1 (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hciToNat : (st0.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.maxCirc at hci; omega))
  obtain ⟨f0, st1, hf0, hs0, hpc1, ⟨_, _, hr0_1, hm1, _, _⟩, hrun1⟩ :=
    exec_emitLoadCm (lt_ord_vh (by decide)) hcCm fuel st0 hpc
      (by show 16 * (st0.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + field) < Goldilocks.order
          rw [hciToNat]; exact lt_ord_vh (by clear * - hci hFld; unfold Hop3ProdRam.circMeta Hop3ProdRam.maxCirc at *; omega)) hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq2, hrun2⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcSt f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, hq3, hrun3⟩ := exec_jal (pc := pc + 11) (by clear * - hSubs; have := hSubs.pushValOrd; omega) (codeAt_head hcJ) f1 st2 hpc2 trivial hrun2
  have hm3 : st3.r3 = Goldilocks.ofNat (pc + 12) ∧
      st3.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat val)) := by
    simp only [hq3, hq2, hr0_1, hm1, hciToNat,
        show 16 * ci + (Hop3ProdRam.circMeta + field) = Hop3ProdRam.circMeta + 16 * ci + field by clear * -; omega,
        hCm, GoldilocksExt5.embed, show pc + 11 + 1 = pc + 12 by clear * -; omega, and_self]
  have hInv3 : B2StreamInv tape st3.mem 16 bs :=
    b2StreamInv_congr_mem (fun a ha => by rw [hm3.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f3, st4, hf3, hs3, hpc4, ⟨hSP4, hB4, hInv4, hFr4⟩, hrun4⟩ :=
    exec_subB2PushVal (pc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc)
      (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc)
      (retPc := pc + 12) (sp := sp) (domId := 16) (a := Goldilocks.ofNat val) (bs := bs)
      hpcOrd hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) hLen
      hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f2 st3 hpc3 ⟨hm3.1, by rw [hm3.2, memWrite_ne (by decide), hSP], by rw [hm3.2, memWrite_same],
        by rw [hm3.2, memWrite_ne (by decide)]; exact hhOrd, hInv3⟩ hrun3
  rw [encFelt_ofNat_vh hvalOrd] at hInv4
  rw [hm3.2, memWrite_ne (by decide)] at hB4
  exact ⟨f3, st4, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega, hpc4,
    ⟨hSP4, hB4, hInv4, fun a ha => by
      rw [hFr4 a (appAddr_not_b2PushWordFootprint hspHi ha), hm3.2,
          memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega)]⟩, hrun4⟩

/-- Certified `emitP1VhHeader` (`43` instrs, `entryPc .. entryPc + 43`). -/
theorem exec_emitP1VhHeader {pc sp nCirc : Nat} {pcs : Hop3B2SubPcs}
    (hpcOrd : pc + 43 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hnCirc : nCirc ≤ Hop3ProdRam.maxCirc)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP1VhHeader pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 43)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat nCirc) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1000) + 8 < Goldilocks.order)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 ∧
        B2StreamInv tape st1.mem 16 (Wire.encU64 5 ++ Wire.encU8 1 ++ Wire.encU64 3 ++ Wire.encU64 nCirc) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hNC, hhOrd⟩ hrun0
  have hlen := emitP1VhHeader_length pcs
  unfold emitP1VhHeader at hcode hlen
  have ⟨p4, hcT0, l4⟩ := codeAt_peel_vh hcode hlen (nx := 37) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len])
  have ⟨p3, hcNC, l3⟩ := codeAt_peel_vh p4 l4 (nx := 28) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p2, hc3, l2⟩ := codeAt_peel_vh p3 l3 (nx := 21) (ny := 7) (emitB2PushValImm_length _ _)
  have ⟨p1, hc1, l1⟩ := codeAt_peel_vh p2 l2 (nx := 14) (ny := 7) (emitB2PushByteImm_length _ _)
  have ⟨hcInit, hc5, l0⟩ := codeAt_peel_vh p1 l1 (nx := 7) (ny := 7) (emitB2PushValImm_length _ _)
  have ⟨q1, hcInitJ, lq1⟩ := codeAt_peel_vh hcInit l0 (nx := 6) (ny := 1) rfl
  have ⟨hcInitM, hcInitS, _⟩ := codeAt_peel_vh q1 lq1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcT0M, hcT0S, _⟩ := codeAt_peel_vh hcT0 (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len]) (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  clear hcode hlen p4 l4 p3 l3 p2 l2 p1 l1 hcInit l0 q1 lq1 hcT0
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_moviNat 16 (codeAt_head hcInitM) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcInitS fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_jal (pc := pc + 6) (by clear * - hSubs; have := hSubs.initOrd; omega) (codeAt_head hcInitJ) fa1 sta1 hpca1 trivial hruna1
  have hma2 : sta2.r3 = Goldilocks.ofNat (pc + 7) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat 16)) := by
    simp only [hqa2, hqa1, hqa0, show pc + 6 + 1 = pc + 7 by clear * -; omega, and_self]
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨hInv0, hSP0, hB2N0, hFr0⟩, hrunb0⟩ :=
    exec_subB2Init_keepB2N (pc := pcs.initPc) (zeroBlkPc := pcs.zeroPc) (retPc := pc + 7) (sp := sp) (domId := 16)
      (by clear * - hpcOrd; omega) hSubs.initOrd hSubs.zeroOrd (by decide) hspLo (by clear * - hspHi; omega)
      hSubs.cZero hSubs.cInit fa2 sta2 hpca2
      ⟨hma2.1, by rw [hma2.2, memWrite_same], by rw [hma2.2, memWrite_ne (by decide), hSP]⟩ hruna2
  have hSP0' : stb0.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hSP0, hma2.2, memWrite_ne (by decide), hSP]
  have hApp0 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem stb0.mem := fun a ha => by
    rw [hFr0 a ⟨by clear * - ha; dsimp only [Ram.SP, StdRam.APP_BASE] at *; omega, appAddr_not_b2StreamFootprint ha,
        fun ⟨h1, h2⟩ => appAddr_not_callStack ha ⟨by clear * - hspLo h1; omega, h2⟩⟩,
        hma2.2, memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega)]
  have hB0 : (stb0.mem Ram.B2_NEXT_H).c0.toNat = (st0.mem Ram.B2_NEXT_H).c0.toNat := by
    rw [hB2N0, hma2.2, memWrite_ne (by decide)]
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨hSP1, hB1, hInv1, hFr1⟩, hrunc1⟩ :=
    exec_emitB2PushValImm (pc := pc + 7) (pushValPc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc)
      (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16) (v := 5)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega) (by decide)
      hc5 hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fb0 stb0 hpcb0 ⟨hSP0', b2h_ord_mono_vh (c := 0) (by omega) hhOrd (by decide), hInv0⟩ hrunb0
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, ⟨hSP2, hB2, hInv2, hFr2⟩, hrunc2⟩ :=
    exec_emitB2PushByteImm (pc := pc + 14) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16) (b := 1)
      (by clear * - hpcOrd; omega) hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) (by decide) (by decide)
      hc1 hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fc1 stc1 hpcc1 ⟨hSP1, b2h_ord_mono_vh (c := 208) (by clear * - hB0 hB1; omega) hhOrd (by decide), hInv1⟩ hrunc1
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hrunc3⟩ :=
    exec_emitB2PushValImm (pc := pc + 21) (pushValPc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc)
      (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16) (v := 3)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega) (by decide)
      hc3 hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fc2 stc2 hpcc2 ⟨hSP2, b2h_ord_mono_vh (c := 234) (by clear * - hB0 hB1 hB2; omega) hhOrd (by decide), hInv2⟩ hrunc2
  obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, ⟨hSP4, hB4, hInv4, hFr4⟩, hrunc4⟩ :=
    exec_emitB2PushValAddr (pc := pc + 28) (addr := Hop3ProdRam.nCirc) (pushValPc := pcs.pushValPc)
      (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega) (by decide)
      hcNC hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fc3 stc3 hpcc3 ⟨hSP3, b2h_ord_mono_vh (c := 442) (by clear * - hB0 hB1 hB2 hB3; omega) hhOrd (by decide), hInv3⟩ hrunc3
  have hApp4 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem stc4.mem := fun a ha => by
    rw [hFr4 a (appAddr_not_b2PushWordFootprint hspHi ha), hFr3 a (appAddr_not_b2PushWordFootprint hspHi ha),
        hFr2 a (appAddr_not_b2PushByteFootprint hspHi ha), hFr1 a (appAddr_not_b2PushWordFootprint hspHi ha), hApp0 a ha]
  have hNC3 : stc3.mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat nCirc) := by
    rw [hFr3 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)),
        hFr2 _ (appAddr_not_b2PushByteFootprint hspHi (by decide)),
        hFr1 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hApp0 _ (by decide), hNC]
  rw [hNC3] at hInv4
  dsimp only [GoldilocksExt5.embed] at hInv4
  rw [encFelt_ofNat_vh (lt_ord_vh (by clear * - hnCirc; unfold Hop3ProdRam.maxCirc at hnCirc; omega))] at hInv4
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ := exec_moviNat 0 (codeAt_head hcT0M) fc4 stc4 hpcc4 trivial hrunc4
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcT0S fd0 std0 hpcd0 trivial hrund0
  have hmd1 : std1.mem = memWrite stc4.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    simp only [hqd1, hqd0]
  refine ⟨fd1, std1,
    by clear * - hfa0 hfa1 hfa2 hfb0 hfc1 hfc2 hfc3 hfc4 hfd0 hfd1; omega,
    by clear * - hsa0 hsa1 hsa2 hsb0 hsc1 hsc2 hsc3 hsc4 hsd0 hsd1; omega,
    by clear * - hpcd1; omega,
    ⟨by rw [hmd1, memWrite_ne (by decide), hSP4],
     by rw [hmd1, memWrite_same],
     by rw [hmd1, memWrite_ne (by decide)]; clear * - hB0 hB1 hB2 hB3 hB4; omega,
     by have hInv' := b2StreamInv_congr_mem (m2 := std1.mem) (fun a ha => by
          rw [hmd1, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv4
        simp only [List.nil_append] at hInv'
        exact hInv',
     fun a ⟨haApp, haNe⟩ => by rw [hmd1, memWrite_ne haNe, hApp4 a haApp]⟩, hrund1⟩

/-- Certified `emitP1VhS2wCc` (`106` instrs, `s2wPc .. s2wPc + 106`):
computes `t[1] = c.stage2Width` and `t[2] = c.constraintCount` from `Hop3CircuitRamInv`,
preserving `B2StreamInv`, `SP`, `B2_NEXT_H`, and all RAM outside `{t[1..4], ARG0, ARG1, RET0}`. -/
theorem exec_emitP1VhS2wCc {s2wPc ci : Nat} {pcs : Hop3B2SubPcs}
    {fri : FriParams} {c : Circuit Goldilocks} {prepIdxOpt : Option Nat} {lkpPref userMax : Nat}
    (hpcOrd : s2wPc + 106 < Goldilocks.order)
    (hci : ci < Hop3ProdRam.maxCirc)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog s2wPc (emitP1VhS2wCc s2wPc pcs)) :
    ExecLeadsP prog pubIo memSize tape s2wPc (s2wPc + 106)
      (fun st =>
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax)
      (fun st0 st1 =>
        st1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat c.stage2Width) ∧
        st1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat c.constraintCount) ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
          a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hT0, hC⟩ hrun0
  have hlen := emitP1VhS2wCc_length s2wPc pcs
  unfold emitP1VhS2wCc at hcode hlen; dsimp only at hcode hlen
  have ⟨p8, hcCc, l8⟩ := codeAt_peel_vh hcode hlen (nx := 90) (ny := 16) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p7, hcSc5, l7⟩ := codeAt_peel_vh p8 l8 (nx := 81) (ny := 9) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p6, hcInc, l6⟩ := codeAt_peel_vh p7 l7 (nx := 71) (ny := 10) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p5, hcSub, l5⟩ := codeAt_peel_vh p6 l6 (nx := 58) (ny := 13) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p4, hcBne, l4⟩ := codeAt_peel_vh p5 l5 (nx := 50) (ny := 8) (by simp only [List.length_append, emitLoadAbs_len, emitBneImmSkip_len])
  have ⟨p3, hcLtCall, l3⟩ := codeAt_peel_vh p4 l4 (nx := 33) (ny := 17) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p2, hcGsz, l2⟩ := codeAt_peel_vh p3 l3 (nx := 22) (ny := 11) (by simp only [List.length_append, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p1, hcSub1, l1⟩ := codeAt_peel_vh p2 l2 (nx := 16) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len])
  have ⟨hcInit1, hcLkpLen, _⟩ := codeAt_peel_vh p1 l1 (nx := 6) (ny := 10) (by simp only [List.length_append, emitLoadCm_len, emitBeqImm_len])
  clear hcode hlen p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  let FP : Nat → Prop := fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
    a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4
  have hFP_t0 : FP (Hop3ProdRam.t 0) := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hFP_cm : ∀ off, FP (Hop3ProdRam.circMeta + 16 * ci + off) := fun off =>
    ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega,
     by unfold Hop3ProdRam.circMeta Ram.RET0; omega, by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
     by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
     by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
     by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩
  have hciToNat0 : (st0.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.maxCirc at hci; omega))
  -- Init `t[1] = 1`, load `CM_LKP_LEN`, check `== 0`:
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_moviNat 1 (codeAt_head hcInit1) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ :=
    exec_emitStoreR0Abs (lt_ord_vh (by decide)) (codeAt_reidx (s2wPc + 1) (codeAt_append_right hcInit1) (by simp)) fa0 sta0 hpca0 trivial hruna0
  have hma1 : sta1.mem = memWrite st0.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    simp only [hqa1, hqa0]
  have hciToNat1 : (sta1.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by rw [hma1, memWrite_ne (by decide), hciToNat0]
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, ⟨_, _, hr0a2, hma2, _, _⟩, hruna2⟩ :=
    exec_emitLoadCm (lt_ord_vh (by decide)) (codeAt_append_left hcLkpLen) fa1 sta1 hpca1
      (by show 16 * (sta1.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.LKP_LEN) < Goldilocks.order
          rw [hciToNat1]; exact lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.circMeta CmOff.LKP_LEN Hop3ProdRam.maxCirc at *; omega)) hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hruna3, hbr0⟩ :=
    exec_emitBeqImm_split (pc := s2wPc + 12) (val := 0) (target := s2wPc + 81) (by clear * - hpcOrd; omega)
      (codeAt_reidx (s2wPc + 12) (codeAt_append_right hcLkpLen) (by simp only [emitLoadCm_len])) hpca2 hruna2
  have hlkpLenLt : c.graph.lookups.size ≤ Hop3ProdRam.maxLookups := by have := hC.lkpOff_bound; omega
  have hr0a2' : sta2.r0 = Goldilocks.ofNat c.graph.lookups.size ∧ sta2.mem = sta1.mem := by
    rw [hr0a2, hma2, hciToNat1,
        show 16 * ci + (Hop3ProdRam.circMeta + CmOff.LKP_LEN) = Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_LEN by clear * -; omega,
        hma1, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.LKP_LEN Hop3ProdRam.t Hop3ProdRam.tBase; omega), hC.cm_lkpLen]
    exact ⟨rfl, rfl⟩
  -- Reach `s2wPc + 81` with `t[1] = lookupGroups c.graph.lookups.size c.lookupGroupSize`:
  have hAtS2Ok : ∃ fS stS, fS ≤ fa3 ∧ sta3.step ≤ stS.step ∧ stS.pc = s2wPc + 81 ∧
      stS.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (lookupGroups c.graph.lookups.size c.lookupGroupSize)) ∧
      MemAgreeOn FP st0.mem stS.mem ∧
      runMicroVmFuel prog pubIo memSize tape fS stS = some true := by
    rcases hbr0 with ⟨heq0, hsta3⟩ | ⟨hne0, hsta3⟩
    · rw [hr0a2'.1] at heq0
      have hl0 : c.graph.lookups.size = 0 := gl_ofNat_inj_of_lt
        (lt_ord_vh (by clear * - hlkpLenLt; unfold Hop3ProdRam.maxLookups at hlkpLenLt; omega))
        (lt_ord_vh (by decide)) heq0
      have hgrp : lookupGroups c.graph.lookups.size c.lookupGroupSize = 1 := by
        rw [lookupGroups_eq_div_succ hC.gsize_pos, hl0]; rfl
      refine ⟨fa3, sta3, le_refl _, le_refl _, by rw [hsta3],
        by rw [hsta3, hr0a2'.2, hma1, memWrite_same, hgrp],
        fun a ha => by rw [hsta3, hr0a2'.2, hma1, memWrite_ne ha.2.2.2.1], hruna3⟩
    · rw [hr0a2'.1] at hne0
      have hlPos : 0 < c.graph.lookups.size := by
        by_contra h0; have : c.graph.lookups.size = 0 := by clear * - h0; omega
        exact hne0 (by rw [this])
      have hma3 : sta3.mem = sta1.mem ∧ sta3.r0 = Goldilocks.ofNat c.graph.lookups.size := by
        rw [hsta3, hr0a2'.1, hr0a2'.2]; exact ⟨rfl, rfl⟩
      obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ := exec_subi 1 (codeAt_head hcSub1) fa3 sta3 (by rw [hsta3]) trivial hruna3
      obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ :=
        exec_emitStoreR0Abs (lt_ord_vh (by decide)) (codeAt_reidx (s2wPc + 17) (codeAt_append_right hcSub1) (by simp)) fb0 stb0 hpcb0 trivial hrunb0
      have hsubL : (Goldilocks.ofNat c.graph.lookups.size).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (c.graph.lookups.size - 1) := by
        have h1 : c.graph.lookups.size < Goldilocks.order := lt_ord_vh (by clear * - hlkpLenLt; unfold Hop3ProdRam.maxLookups at hlkpLenLt; omega)
        have h2 : 1 < Goldilocks.order := lt_ord_vh (by decide)
        have h3 : c.graph.lookups.size - 1 < Goldilocks.order := lt_ord_vh (by clear * - hlkpLenLt; unfold Hop3ProdRam.maxLookups at hlkpLenLt; omega)
        apply gl_eq_of_toNat_eq
        rw [gl_sub_toNat_of_le (by rw [gl_toNat_ofNat_of_lt h1, gl_toNat_ofNat_of_lt h2]; clear * - hlPos; omega),
            gl_toNat_ofNat_of_lt h1, gl_toNat_ofNat_of_lt h2, gl_toNat_ofNat_of_lt h3]
      have hmb1 : stb1.mem = memWrite sta1.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (c.graph.lookups.size - 1))) := by
        simp only [hqb1, hqb0, hma3.1, hma3.2, hsubL]
      have hciToNatB1 : (stb1.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by rw [hmb1, memWrite_ne (by decide), hciToNat1]
      obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, ⟨_, _, hr0b2, hmb2, _, _⟩, hrunb2⟩ :=
        exec_emitLoadCm (lt_ord_vh (by decide)) (codeAt_append_left hcGsz) fb1 stb1 hpcb1
          (by show 16 * (stb1.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.LKP_GSIZE) < Goldilocks.order
              rw [hciToNatB1]; exact lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.circMeta CmOff.LKP_GSIZE Hop3ProdRam.maxCirc at *; omega)) hrunb1
      obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ :=
        exec_emitStoreR0Abs (lt_ord_vh (by decide)) (codeAt_reidx (s2wPc + 28) (codeAt_append_right hcGsz) (by simp only [emitLoadCm_len])) fb2 stb2 hpcb2 trivial hrunb2
      have hmb3 : stb3.mem = memWrite stb1.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat c.lookupGroupSize)) := by
        have hgsz : stb1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE) =
            GoldilocksExt5.embed (Goldilocks.ofNat c.lookupGroupSize) := by
          rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.LKP_GSIZE Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hma1, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.LKP_GSIZE Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hC.cm_gsize]
        simp only [hqb3, hr0b2, hmb2, hciToNatB1,
            show 16 * ci + (Hop3ProdRam.circMeta + CmOff.LKP_GSIZE) = Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE by clear * -; omega,
            hgsz, GoldilocksExt5.embed]
      -- Division loop `s2wPc + 33 .. s2wPc + 81`:
      let g := c.lookupGroupSize
      have hgPos : 1 ≤ g := hC.gsize_pos
      have hgLe : g ≤ 8 := hC.gsize_le
      let DInv : VmState → Prop := fun st =>
        ∃ q r : Nat, q * g + r = c.graph.lookups.size - 1 ∧
          st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (q + 1)) ∧
          st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat r) ∧
          st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat g) ∧
          MemAgreeOn FP st0.mem st.mem
      let DDone : VmState → Prop := fun st =>
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (lookupGroups c.graph.lookups.size g)) ∧
        MemAgreeOn FP st0.mem st.mem
      -- Split `hcLtCall`, `hcSub`, `hcInc`:
      have ⟨lc3, hcLtJ, llc3⟩ := codeAt_peel_vh hcLtCall (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 16) (ny := 1) rfl
      have ⟨lc2, hcLtSt1, llc2⟩ := codeAt_peel_vh lc3 llc3 (nx := 11) (ny := 5) (emitStoreR0Abs_len _)
      have ⟨lc1, hcLtLd4, llc1⟩ := codeAt_peel_vh lc2 llc2 (nx := 8) (ny := 3) (emitLoadAbs_len _)
      have ⟨hcLtLd3, hcLtSt0, _⟩ := codeAt_peel_vh lc1 llc1 (nx := 3) (ny := 5) (emitStoreR0Abs_len _)
      have ⟨sb3, hcSubSt3, lsb3⟩ := codeAt_peel_vh hcSub (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
      have ⟨sb2, hcSubSub, lsb2⟩ := codeAt_peel_vh sb3 lsb3 (nx := 7) (ny := 1) rfl
      have ⟨sb1, hcSubLd3, lsb1⟩ := codeAt_peel_vh sb2 lsb2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
      have ⟨hcSubLd4, hcSubMv2, _⟩ := codeAt_peel_vh sb1 lsb1 (nx := 3) (ny := 1) rfl
      have ⟨in2, hcInJmp, lin2⟩ := codeAt_peel_vh hcInc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 9) (ny := 1) rfl
      have ⟨in1, hcInSt1, lin1⟩ := codeAt_peel_vh in2 lin2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
      have ⟨hcInLd1, hcInAdd1, _⟩ := codeAt_peel_vh in1 lin1 (nx := 3) (ny := 1) rfl
      have hDStep : ∀ (f : Nat) (st : VmState),
          st.pc = s2wPc + 33 → DInv st →
          runMicroVmFuel prog pubIo memSize tape f st = some true →
          (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = s2wPc + 81 ∧ DDone st' ∧
            runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
          (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = s2wPc + 33 ∧ DInv st' ∧
            (∀ stEnd, DDone stEnd → DDone stEnd) ∧
            runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
        intro f st hpcD ⟨q, r, hqr, hT1D, hT3D, hT4D, hFrD⟩ hrunD
        have hrLt : r < 40000 := by clear * - hqr hlkpLenLt; dsimp only [Hop3ProdRam.maxLookups] at hlkpLenLt; omega
        have hqLt : q < 40000 := by
          have : q ≤ q * g := Nat.le_mul_of_pos_right q hgPos
          clear * - this hqr hlkpLenLt; dsimp only [Hop3ProdRam.maxLookups] at hlkpLenLt; omega
        obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcLtLd3 f st hpcD trivial hrunD
        obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcLtSt0 fd0 std0 hpcd0 trivial hrund0
        obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, hqd2, hrund2⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcLtLd4 fd1 std1 hpcd1 trivial hrund1
        obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hqd3, hrund3⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcLtSt1 fd2 std2 hpcd2 trivial hrund2
        obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ := exec_jal (pc := s2wPc + 49) (by clear * - hSubs; have := hSubs.ltBoolOrd; omega) (codeAt_head hcLtJ) fd3 std3 hpcd3 trivial hrund3
        have hmd4 : std4.r3 = Goldilocks.ofNat (s2wPc + 50) ∧
            std4.mem = memWrite (memWrite st.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat r))) Ram.ARG1 (GoldilocksExt5.embed (Goldilocks.ofNat g)) := by
          have hm1 : std1.mem = memWrite st.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat r)) := by
            simp only [hqd1, hqd0, hT3D, GoldilocksExt5.embed]
          have hr0_2 : std2.r0 = Goldilocks.ofNat g := by
            rw [hqd2, hm1, memWrite_ne (by decide), hT4D]; rfl
          have hm2 : std2.mem = std1.mem := by rw [hqd2]
          simp only [hqd4, hqd3, hr0_2, hm2, hm1, show s2wPc + 49 + 1 = s2wPc + 50 by clear * -; omega, and_self]
        have hrToNat : (std4.mem Ram.ARG0).c0.toNat = r := by
          rw [hmd4.2, memWrite_ne (by decide), memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_vh hrLt)
        have hgToNat : (std4.mem Ram.ARG1).c0.toNat = g := by
          rw [hmd4.2, memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_vh (by clear * - hgLe; omega))
        obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, ⟨hmd5, _⟩, hrund5⟩ :=
          exec_subH3U32LtBool (pc := pcs.ltBoolPc) (retPc := s2wPc + 50)
            (by clear * - hpcOrd; omega) (by clear * - hSubs; have := hSubs.ltBoolOrd; omega) hSubs.cLtBool
            fd4 std4 hpcd4 ⟨hmd4.1, by rw [hrToNat]; clear * - hrLt; omega, by rw [hgToNat]; clear * - hgLe; omega⟩ hrund4
        rw [hrToNat, hgToNat] at hmd5
        obtain ⟨fd6, std6, hfd6, hsd6, hpcd6, hqd6, hrund6⟩ :=
          exec_emitLoadAbs (lt_ord_vh (by decide)) (codeAt_append_left hcBne) fd5 std5 hpcd5 trivial hrund5
        obtain ⟨fd7, std7, hfd7, hsd7, hrund7, hbrBne⟩ :=
          exec_emitBneImmSkip_split (pc := s2wPc + 53) (val := 0) (target := s2wPc + 81)
            (by clear * - hpcOrd; omega) (by clear * - hpcOrd; omega)
            (codeAt_reidx (s2wPc + 53) (codeAt_append_right hcBne) (by simp)) hpcd6 hrund6
        have hmD7 : std6.r0 = Goldilocks.ofNat (if r < g then 1 else 0) ∧ std6.mem = std5.mem := by
          simp only [hqd6, hmd5, memWrite_same, GoldilocksExt5.embed, and_self]
        rcases hbrBne with ⟨heq0, hstd7⟩ | ⟨hne0, hstd7⟩
        · -- `r ≥ g`: subtract `g`, increment `q`, loop!
          rw [hmD7.1] at heq0
          have hge : g ≤ r := by
            by_contra hlt
            have hlt' : r < g := by clear * - hlt; omega
            simp only [hlt', ↓reduceIte] at heq0
            exact absurd (gl_ofNat_inj_of_lt (lt_ord_vh (by decide)) (lt_ord_vh (by decide)) heq0) (by decide)
          have hmd7 : std7.mem = std5.mem := by rw [hstd7, hmD7.2]
          have hKeep5 : ∀ a, a ≠ Ram.ARG0 → a ≠ Ram.ARG1 → a ≠ Ram.RET0 → std7.mem a = st.mem a := fun a h0 h1 h2 => by
            rw [hmd7, hmd5, memWrite_ne h2, hmd4.2, memWrite_ne h1, memWrite_ne h0]
          obtain ⟨fe0, ste0, hfe0, hse0, hpce0, hqe0, hrune0⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcSubLd4 fd7 std7 (by rw [hstd7]) trivial hrund7
          obtain ⟨fe1, ste1, hfe1, hse1, hpce1, hqe1, hrune1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcSubMv2) fe0 ste0 hpce0 trivial hrune0
          obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcSubLd3 fe1 ste1 hpce1 trivial hrune1
          obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hqe3, hrune3⟩ := exec_subR 2 (by decide) (codeAt_head hcSubSub) fe2 ste2 hpce2 trivial hrune2
          obtain ⟨fe4, ste4, hfe4, hse4, hpce4, hqe4, hrune4⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcSubSt3 fe3 ste3 hpce3 trivial hrune3
          have hsubRG : (Goldilocks.ofNat r).sub (Goldilocks.ofNat g) = Goldilocks.ofNat (r - g) := by
            have h1 : r < Goldilocks.order := lt_ord_vh hrLt
            have h2 : g < Goldilocks.order := lt_ord_vh (by clear * - hgLe; omega)
            have h3 : r - g < Goldilocks.order := lt_ord_vh (by clear * - hrLt; omega)
            apply gl_eq_of_toNat_eq
            rw [gl_sub_toNat_of_le (by rw [gl_toNat_ofNat_of_lt h1, gl_toNat_ofNat_of_lt h2]; exact hge),
                gl_toNat_ofNat_of_lt h1, gl_toNat_ofNat_of_lt h2, gl_toNat_ofNat_of_lt h3]
          have hT4_7 : std7.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat g) := by
            rw [hKeep5 _ (by decide) (by decide) (by decide), hT4D]
          have hT3_7 : std7.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat r) := by
            rw [hKeep5 _ (by decide) (by decide) (by decide), hT3D]
          have hme4 : ste4.mem = memWrite std7.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (r - g))) := by
            simp only [hqe4, hqe3, hqe2, hqe1, hqe0, VmState.setReg, VmState.getReg,
              hT4_7, hT3_7, GoldilocksExt5.embed, hsubRG]
          obtain ⟨fe5, ste5, hfe5, hse5, hpce5, hqe5, hrune5⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcInLd1 fe4 ste4 hpce4 trivial hrune4
          obtain ⟨fe6, ste6, hfe6, hse6, hpce6, hqe6, hrune6⟩ := exec_addi 1 (codeAt_head hcInAdd1) fe5 ste5 hpce5 trivial hrune5
          obtain ⟨fe7, ste7, hfe7, hse7, hpce7, hqe7, hrune7⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcInSt1 fe6 ste6 hpce6 trivial hrune6
          obtain ⟨fe8, ste8, hfe8, hse8, hpce8, hqe8, hrune8⟩ := exec_jmp (pc := s2wPc + 80) (target := s2wPc + 33) (by clear * - hpcOrd; omega) (codeAt_head hcInJmp) fe7 ste7 hpce7 trivial hrune7
          have hT1_e4 : ste4.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (q + 1)) := by
            rw [hme4, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide), hT1D]
          have hme8 : ste8.mem = memWrite ste4.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat (q + 1 + 1))) := by
            simp only [hqe8, hqe7, hqe6, hqe5, hT1_e4, GoldilocksExt5.embed, gl_add_ofNat_eq]
          refine Or.inr ⟨fe8, ste8,
            by clear * - hfd0 hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfd7 hfe0 hfe1 hfe2 hfe3 hfe4 hfe5 hfe6 hfe7 hfe8; omega,
            by clear * - hsd0 hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7 hse0 hse1 hse2 hse3 hse4 hse5 hse6 hse7 hse8; omega,
            hpce8, ⟨q + 1, r - g, by have hmul : (q + 1) * g = q * g + g := Nat.succ_mul q g; clear * - hmul hqr hge; omega,
              by rw [hme8, memWrite_same],
              by rw [hme8, memWrite_ne (by decide), hme4, memWrite_same],
              by rw [hme8, memWrite_ne (by decide), hme4, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide), hT4D],
              fun a ha => by rw [hme8, memWrite_ne ha.2.2.2.1, hme4, memWrite_ne ha.2.2.2.2.2.1,
                hKeep5 a ha.1 ha.2.1 ha.2.2.1, hFrD a ha]⟩, fun _ h => h, hrune8⟩
        · -- `r < g`: `q = (lkpLen - 1) / g`, exit to `s2wPc + 81`!
          rw [hmD7.1] at hne0
          have hlt : r < g := by
            by_contra hge
            simp only [hge, ↓reduceIte] at hne0; exact hne0 rfl
          have hdiv : (c.graph.lookups.size - 1) / g = q := by
            rw [← hqr, Nat.mul_comm q g, Nat.mul_add_div hgPos, Nat.div_eq_of_lt hlt, Nat.add_zero]
          have hgrp : lookupGroups c.graph.lookups.size g = q + 1 := by
            have hne : c.graph.lookups.size ≠ 0 := by clear * - hlPos; omega
            rw [lookupGroups_eq_div_succ hgPos]; simp only [hne, ↓reduceIte, hdiv]
          have hmd7 : std7.mem = std5.mem := by rw [hstd7, hmD7.2]
          exact Or.inl ⟨fd7, std7, by clear * - hfd0 hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfd7; omega,
            by clear * - hsd0 hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7; omega, by rw [hstd7],
            ⟨by rw [hmd7, hmd5, memWrite_ne (by decide), hmd4.2, memWrite_ne (by decide), memWrite_ne (by decide), hT1D, hgrp],
             fun a ha => by rw [hmd7, hmd5, memWrite_ne ha.2.2.1, hmd4.2, memWrite_ne ha.2.1, memWrite_ne ha.1, hFrD a ha]⟩, hrund7⟩
      have hDInv0 : DInv stb3 :=
        ⟨0, c.graph.lookups.size - 1, by simp,
         by rw [hmb3, memWrite_ne (by decide), hmb1, memWrite_ne (by decide), hma1, memWrite_same],
         by rw [hmb3, memWrite_ne (by decide), hmb1, memWrite_same],
         by rw [hmb3, memWrite_same],
         fun a ha => by rw [hmb3, memWrite_ne ha.2.2.2.2.2.2, hmb1, memWrite_ne ha.2.2.2.2.2.1, hma1, memWrite_ne ha.2.2.2.1]⟩
      obtain ⟨fD, stD, hfD, hsD, hpcD, hDDone, hrunD⟩ :=
        execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
          (pcLoop := s2wPc + 33) (pcExit := s2wPc + 81) DInv (fun _ s => DDone s) hDStep fb3 stb3 hpcb3 hDInv0 hrunb3
      exact ⟨fD, stD, by clear * - hfb0 hfb1 hfb2 hfb3 hfD; omega,
        by clear * - hsb0 hsb1 hsb2 hsb3 hsD; omega, hpcD, hDDone.1, hDDone.2, hrunD⟩
  -- `p1_vh_s2ok` (`s2wPc + 81 .. s2wPc + 106`): `t[1] *= 5`, `t[2] = zero_len + t[1]`:
  obtain ⟨fS, stS, hfS, hsS, hpcS, hT1S, hFrS, hrunS⟩ := hAtS2Ok
  have ⟨s1, hcScSt, ls1⟩ := codeAt_peel_vh hcSc5 (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcScLd, hcScOp, _⟩ := codeAt_peel_vh s1 ls1 (nx := 3) (ny := 1) rfl
  have ⟨c3, hcCcSt, lc3⟩ := codeAt_peel_vh hcCc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 11) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨c2, hcCcAdd, lc2⟩ := codeAt_peel_vh c3 lc3 (nx := 10) (ny := 1) rfl
  have ⟨c1, hcCcLd1, lc1⟩ := codeAt_peel_vh c2 lc2 (nx := 7) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcCcCm, hcCcMv2, _⟩ := codeAt_peel_vh c1 lc1 (nx := 6) (ny := 1) rfl
  obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcScLd fS stS hpcS trivial hrunS
  obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_scaleR0 5 0 (codeAt_head hcScOp) fg0 stg0 hpcg0 trivial hrung0
  obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcScSt fg1 stg1 hpcg1 trivial hrung1
  have hsc5Eq : ((Goldilocks.ofNat 5).mul (Goldilocks.ofNat (lookupGroups c.graph.lookups.size c.lookupGroupSize))).add (Goldilocks.ofNat 0) =
      Goldilocks.ofNat c.stage2Width := by
    rw [gl_ofNat_zero, gl_add_zero, gl_mul_ofNat_eq, Nat.mul_comm, ← hC.s2w_eq]
  have hmg2 : stg2.mem = memWrite stS.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat c.stage2Width)) := by
    simp only [hqg2, hqg1, hqg0, hT1S, GoldilocksExt5.embed, hsc5Eq]
  have hciToNatG2 : (stg2.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hmg2, memWrite_ne (by decide), hFrS _ hFP_t0, hciToNat0]
  obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, ⟨_, _, hr0g3, hmg3, _, _⟩, hrung3⟩ :=
    exec_emitLoadCm (lt_ord_vh (by decide)) hcCcCm fg2 stg2 hpcg2
      (by show 16 * (stg2.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.ZERO_LEN) < Goldilocks.order
          rw [hciToNatG2]; exact lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.circMeta CmOff.ZERO_LEN Hop3ProdRam.maxCirc at *; omega)) hrung2
  obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcCcMv2) fg3 stg3 hpcg3 trivial hrung3
  obtain ⟨fg5, stg5, hfg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_emitLoadAbs (lt_ord_vh (by decide)) hcCcLd1 fg4 stg4 hpcg4 trivial hrung4
  obtain ⟨fg6, stg6, hfg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_addR 2 (by decide) (codeAt_head hcCcAdd) fg5 stg5 hpcg5 trivial hrung5
  obtain ⟨fg7, stg7, hfg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcCcSt fg6 stg6 hpcg6 trivial hrung6
  have hZL_g2 : stg2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_LEN) =
      GoldilocksExt5.embed (Goldilocks.ofNat c.graph.zeros.size) := by
    rw [hmg2, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.ZERO_LEN Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hFrS _ (hFP_cm CmOff.ZERO_LEN), hC.cm_zeroLen]
  have hmg7 : stg7.mem = memWrite stg2.mem (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat c.constraintCount)) := by
    have hr0g3' : stg3.r0 = Goldilocks.ofNat c.graph.zeros.size := by
      rw [hr0g3, hciToNatG2,
          show 16 * ci + (Hop3ProdRam.circMeta + CmOff.ZERO_LEN) = Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_LEN by clear * -; omega,
          hZL_g2]; rfl
    have hT1_g2 : stg2.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat c.stage2Width) := by
      rw [hmg2, memWrite_same]
    simp only [hqg7, hqg6, hqg5, hqg4, hr0g3', hmg3, hT1_g2, VmState.setReg, VmState.getReg,
      GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm c.stage2Width, ← hC.cc_eq]
  refine ⟨fg7, stg7,
    by clear * - hfa0 hfa1 hfa2 hfa3 hfS hfg0 hfg1 hfg2 hfg3 hfg4 hfg5 hfg6 hfg7; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsS hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7; omega,
    by clear * - hpcg7; omega,
    ⟨by rw [hmg7, memWrite_ne (by decide), hmg2, memWrite_same],
     by rw [hmg7, memWrite_same],
     fun a ha => by rw [hmg7, memWrite_ne ha.2.2.2.2.1, hmg2, memWrite_ne ha.2.2.2.1, hFrS a ha]⟩, hrung7⟩

/-- Helper: execute `emitLoadCm circMeta (t 0) field ++ emitStoreR0Abs dst` (`11` instrs). -/
private theorem exec_vh_loadCmTo {pc ci field dst val : Nat}
    (hci : ci < Hop3ProdRam.maxCirc) (hFld : field < 16) (hdst : dst < 40000)
    (hcode : CodeAt prog pc (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) field ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 11)
      (fun st =>
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem (Hop3ProdRam.circMeta + 16 * ci + field) = GoldilocksExt5.embed (Goldilocks.ofNat val))
      (fun st0 st1 =>
        st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (Goldilocks.ofNat val))) := by
  intro fuel st0 hpc ⟨hT0, hCm⟩ hrun0
  have hlen : (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) field ++ emitStoreR0Abs dst).length = 11 := by
    simp only [List.length_append, emitLoadCm_len, emitStoreR0Abs_len]
  have ⟨hcCm, hcSt, _⟩ := codeAt_peel_vh hcode hlen (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hciToNat : (st0.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.maxCirc at hci; omega))
  obtain ⟨f0, st1, hf0, hs0, hpc1, ⟨_, _, hr0_1, hm1, _, _⟩, hrun1⟩ :=
    exec_emitLoadCm (lt_ord_vh (by decide)) hcCm fuel st0 hpc
      (by show 16 * (st0.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + field) < Goldilocks.order
          rw [hciToNat]; exact lt_ord_vh (by clear * - hci hFld; unfold Hop3ProdRam.circMeta Hop3ProdRam.maxCirc at *; omega)) hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq2, hrun2⟩ := exec_emitStoreR0Abs (lt_ord_vh hdst) hcSt f0 st1 hpc1 trivial hrun1
  refine ⟨f1, st2, by clear * - hf0 hf1; omega, by clear * - hs0 hs1; omega, by clear * - hpc2; omega, ?_, hrun2⟩
  simp only [hq2, hr0_1, hm1, hciToNat,
      show 16 * ci + (Hop3ProdRam.circMeta + field) = Hop3ProdRam.circMeta + 16 * ci + field by clear * -; omega,
      hCm, GoldilocksExt5.embed]

/-- Certified `emitP1VhCircHeader` (`152` instrs, `+157..+309`): pushes the 12 circuit header
fields (`main_w .. node_len`) and sets `t[3] = node_len, t[4] = node_off`. -/
theorem exec_emitP1VhCircHeader {pc sp ci : Nat} {pcs : Hop3B2SubPcs}
    {fri : FriParams} {c : Circuit Goldilocks} {prepIdxOpt : Option Nat}
    {lkpPref userMax : Nat} {bs : List UInt8}
    (hpcOrd : pc + 152 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hci : ci < Hop3ProdRam.maxCirc) (hLen : bs.length + 92 < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP1VhCircHeader pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 152)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat c.stage2Width) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat c.constraintCount) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 2400) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs ∧
        Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax)
      (fun st0 st1 =>
        let chBytes :=
          Wire.encU64 c.mainWidth ++ Wire.encU64 c.preprocessedWidth ++ Wire.encU64 c.preprocessedHeight ++
          Wire.encU64 c.graph.lookups.size ++ Wire.encU64 c.stage2Width ++ Wire.encU64 20 ++
          Wire.encU64 c.lookupGroupSize ++ Wire.encU64 c.constraintCount ++ Wire.encU64 c.maxConstraintDegree ++
          Wire.encU64 lkpPref ++ Wire.encU32 userMax ++ Wire.encU64 c.graph.nodes.size
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.nodes.size) ∧
        (∃ hC : Hop3CircuitRamInv st0.mem fri ci c prepIdxOpt lkpPref userMax,
          st1.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat hC.nodeOff)) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 2400 ∧
        B2StreamInv tape st1.mem 16 (bs ++ chBytes) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hT0, hT1, hT2, hhOrd, hInv, hC⟩ hrun0
  have hlen := emitP1VhCircHeader_length pcs
  unfold emitP1VhCircHeader at hcode hlen
  have ⟨p13, hcNoff, l13⟩ := codeAt_peel_vh hcode hlen (nx := 141) (ny := 11) (by simp only [List.length_append, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p12, hcPNlen, l12⟩ := codeAt_peel_vh p13 l13 (nx := 132) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p11, hcNlen, l11⟩ := codeAt_peel_vh p12 l12 (nx := 121) (ny := 11) (by simp only [List.length_append, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p10, hcUM, l10⟩ := codeAt_peel_vh p11 l11 (nx := 109) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p9, hcLP, l9⟩ := codeAt_peel_vh p10 l10 (nx := 97) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p8, hcMD, l8⟩ := codeAt_peel_vh p9 l9 (nx := 85) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p7, hcCC, l7⟩ := codeAt_peel_vh p8 l8 (nx := 76) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p6, hcGS, l6⟩ := codeAt_peel_vh p7 l7 (nx := 64) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p5, hc20, l5⟩ := codeAt_peel_vh p6 l6 (nx := 57) (ny := 7) (emitB2PushValImm_length _ _)
  have ⟨p4, hcS2, l4⟩ := codeAt_peel_vh p5 l5 (nx := 48) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p3, hcLL, l3⟩ := codeAt_peel_vh p4 l4 (nx := 36) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨p2, hcPH, l2⟩ := codeAt_peel_vh p3 l3 (nx := 24) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  have ⟨hcMW, hcPW, _⟩ := codeAt_peel_vh p2 l2 (nx := 12) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len])
  clear hcode hlen p13 l13 p12 l12 p11 l11 p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2
  have hPhOrd : c.preprocessedHeight < Goldilocks.order := by
    rcases hC.prep_spec with ⟨h0, _⟩ | ⟨plh, _, _, hpow, _, hle, _⟩
    · rw [h0]; exact lt_ord_vh (by decide)
    · rw [hpow]; have : 2 ^ plh ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by clear * - hle; omega)
      rw [gl_order_val]; clear * - this; omega
  have hMWOrd : c.mainWidth < Goldilocks.order := lt_ord_vh (by have := hC.mainW_le; unfold Hop3ProdRam.maxWidth at this; omega)
  have hPWOrd : c.preprocessedWidth < Goldilocks.order := lt_ord_vh (by have := hC.prepW_le; unfold Hop3ProdRam.maxWidth at this; omega)
  have hLLOrd : c.graph.lookups.size < Goldilocks.order := lt_ord_vh (by have := hC.lkpOff_bound; unfold Hop3ProdRam.maxLookups at this; omega)
  have hS2Ord : c.stage2Width < Goldilocks.order := lt_ord_vh (by have := hC.s2w_le; unfold Hop3ProdRam.maxWidth at this; omega)
  have hGSOrd : c.lookupGroupSize < Goldilocks.order := lt_ord_vh (by have := hC.gsize_le; omega)
  have hCCOrd : c.constraintCount < Goldilocks.order := lt_ord_vh (by have h1 := hC.cc_eq; have h2 := hC.zeroOff_bound; have h3 := hC.s2w_le; unfold Hop3ProdRam.maxZeros at h2; unfold Hop3ProdRam.maxWidth at h3; omega)
  have hMDOrd : c.maxConstraintDegree < Goldilocks.order := lt_ord_vh (by have := hC.maxDeg_lt; omega)
  have hLPOrd : lkpPref < Goldilocks.order := lt_ord_vh (by have h1 := hC.lkpPref_le; have h2 := hC.nodeOff_bound; unfold Hop3ProdRam.maxNodes at h2; omega)
  have hNLOrd : c.graph.nodes.size < Goldilocks.order := lt_ord_vh (by have := hC.nodeOff_bound; unfold Hop3ProdRam.maxNodes at this; omega)
  have hcmApp : ∀ off, StdRam.APP_BASE ≤ Hop3ProdRam.circMeta + 16 * ci + off := fun _ => by unfold Hop3ProdRam.circMeta StdRam.APP_BASE; omega
  -- 1..4: `MAIN_W`, `PREP_W`, `PREP_H`, `LKP_LEN`:
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hSP1, hB1, hInv1, hFr1⟩, hrun1⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hMWOrd (by clear * - hLen; omega) hSubs hcMW
      fuel st0 hpc ⟨hSP, hT0, hC.cm_mainW, by decide, b2h_ord_mono_vh (c := 0) (by omega) hhOrd (by decide), hInv⟩ hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hSP2, hB2, hInv2, hFr2⟩, hrun2⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hPWOrd (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega) hSubs hcPW
      f1 st1 hpc1 ⟨hSP1, by rw [hFr1 _ (by decide), hT0], by rw [hFr1 _ (hcmApp _), hC.cm_prepW], by decide, b2h_ord_mono_vh (c := 208) hB1 hhOrd (by decide), hInv1⟩ hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hrun3⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hPhOrd (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega) hSubs hcPH
      f2 st2 hpc2 ⟨hSP2, by rw [hFr2 _ (by decide), hFr1 _ (by decide), hT0], by rw [hFr2 _ (hcmApp _), hFr1 _ (hcmApp _), hC.cm_prepH], by decide, b2h_ord_mono_vh (c := 416) (by clear * - hB1 hB2; omega) hhOrd (by decide), hInv2⟩ hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hSP4, hB4, hInv4, hFr4⟩, hrun4⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hLLOrd (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega) hSubs hcLL
      f3 st3 hpc3 ⟨hSP3, by rw [hFr3 _ (by decide), hFr2 _ (by decide), hFr1 _ (by decide), hT0], by rw [hFr3 _ (hcmApp _), hFr2 _ (hcmApp _), hFr1 _ (hcmApp _), hC.cm_lkpLen], by decide, b2h_ord_mono_vh (c := 624) (by clear * - hB1 hB2 hB3; omega) hhOrd (by decide), hInv3⟩ hrun3
  have hApp4 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st4.mem := fun a ha => by
    rw [hFr4 a ha, hFr3 a ha, hFr2 a ha, hFr1 a ha]
  have hB4' : (st4.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 832 := by clear * - hB1 hB2 hB3 hB4; omega
  -- 5..8: `s2_w (t[1])`, `20`, `LKP_GSIZE`, `cc (t[2])`:
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨hSP5, hB5, hInv5, hFr5⟩, hrun5⟩ :=
    exec_emitB2PushValAddr (pc := pc + 48) (addr := Hop3ProdRam.t 1) (pushValPc := pcs.pushValPc)
      (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega)
      hcS2 hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f4 st4 hpc4 ⟨hSP4, b2h_ord_mono_vh (c := 832) hB4' hhOrd (by decide), hInv4⟩ hrun4
  rw [hApp4 _ (by decide), hT1] at hInv5; dsimp only [GoldilocksExt5.embed] at hInv5; rw [encFelt_ofNat_vh hS2Ord] at hInv5
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hSP6, hB6, hInv6, hFr6⟩, hrun6⟩ :=
    exec_emitB2PushValImm (pc := pc + 57) (pushValPc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc)
      (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16) (v := 20)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega)
      hc20 hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f5 st5 hpc5 ⟨hSP5, b2h_ord_mono_vh (c := 1040) (by clear * - hB4' hB5; omega) hhOrd (by decide), hInv5⟩ hrun5
  have hApp6 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st6.mem := fun a ha => by
    rw [hFr6 a (appAddr_not_b2PushWordFootprint hspHi ha), hFr5 a (appAddr_not_b2PushWordFootprint hspHi ha), hApp4 a ha]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨hSP7, hB7, hInv7, hFr7⟩, hrun7⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hGSOrd
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega) hSubs hcGS
      f6 st6 hpc6 ⟨hSP6, by rw [hApp6 _ (by decide), hT0], by rw [hApp6 _ (hcmApp _), hC.cm_gsize], by decide, b2h_ord_mono_vh (c := 1248) (by clear * - hB4' hB5 hB6; omega) hhOrd (by decide), hInv6⟩ hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨hSP8, hB8, hInv8, hFr8⟩, hrun8⟩ :=
    exec_emitB2PushValAddr (pc := pc + 76) (addr := Hop3ProdRam.t 2) (pushValPc := pcs.pushValPc)
      (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega)
      hcCC hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f7 st7 hpc7 ⟨hSP7, b2h_ord_mono_vh (c := 1456) (by clear * - hB4' hB5 hB6 hB7; omega) hhOrd (by decide), hInv7⟩ hrun7
  rw [hFr7 _ (by decide), hApp6 _ (by decide), hT2] at hInv8; dsimp only [GoldilocksExt5.embed] at hInv8; rw [encFelt_ofNat_vh hCCOrd] at hInv8
  have hApp8 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st8.mem := fun a ha => by
    rw [hFr8 a (appAddr_not_b2PushWordFootprint hspHi ha), hFr7 a ha, hApp6 a ha]
  have hB8' : (st8.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1664 := by clear * - hB4' hB5 hB6 hB7 hB8; omega
  -- 9..11: `MAX_DEG`, `LKP_PREF`, `u32(USER_MAX)`:
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨hSP9, hB9, hInv9, hFr9⟩, hrun9⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hMDOrd
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega) hSubs hcMD
      f8 st8 hpc8 ⟨hSP8, by rw [hApp8 _ (by decide), hT0], by rw [hApp8 _ (hcmApp _), hC.cm_maxDeg], by decide, b2h_ord_mono_vh (c := 1664) hB8' hhOrd (by decide), hInv8⟩ hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨hSP10, hB10, hInv10, hFr10⟩, hrun10⟩ :=
    exec_vh_pushCmVal (by clear * - hpcOrd; omega) hspLo hspHi hci hLPOrd
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega) hSubs hcLP
      f9 st9 hpc9 ⟨hSP9, by rw [hFr9 _ (by decide), hApp8 _ (by decide), hT0], by rw [hFr9 _ (hcmApp _), hApp8 _ (hcmApp _), hC.cm_lkpPref], by decide, b2h_ord_mono_vh (c := 1872) (by clear * - hB8' hB9; omega) hhOrd (by decide), hInv9⟩ hrun9
  have hApp10 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st10.mem := fun a ha => by
    rw [hFr10 a ha, hFr9 a ha, hApp8 a ha]
  have hB10' : (st10.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 2080 := by clear * - hB8' hB9 hB10; omega
  -- `USER_MAX` via `sub_b2_push_u32_le`:
  have ⟨u1, hcUMJ, lu1⟩ := codeAt_peel_vh hcUM (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadCm_len, emitStoreR0Abs_len]) (nx := 11) (ny := 1) rfl
  have ⟨hcUMCm, hcUMSt, _⟩ := codeAt_peel_vh u1 lu1 (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hci10 : (st10.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hApp10 _ (by decide), hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.maxCirc at hci; omega))
  obtain ⟨fu0, stu0, hfu0, hsu0, hpcu0, ⟨_, _, hr0u0, hmu0, _, _⟩, hrunu0⟩ :=
    exec_emitLoadCm (lt_ord_vh (by decide)) hcUMCm f10 st10 hpc10
      (by show 16 * (st10.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.USER_MAX) < Goldilocks.order
          rw [hci10]; exact lt_ord_vh (by clear * - hci; unfold Hop3ProdRam.circMeta CmOff.USER_MAX Hop3ProdRam.maxCirc at *; omega)) hrun10
  obtain ⟨fu1, stu1, hfu1, hsu1, hpcu1, hqu1, hrunu1⟩ := exec_emitStoreR0Abs (lt_ord_vh (by decide)) hcUMSt fu0 stu0 hpcu0 trivial hrunu0
  obtain ⟨fu2, stu2, hfu2, hsu2, hpcu2, hqu2, hrunu2⟩ := exec_jal (pc := pc + 120) (by clear * - hSubs; have := hSubs.pushU32Ord; omega) (codeAt_head hcUMJ) fu1 stu1 hpcu1 trivial hrunu1
  have hmu2 : stu2.r3 = Goldilocks.ofNat (pc + 121) ∧
      stu2.mem = memWrite st10.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat userMax)) := by
    simp only [hqu2, hqu1, hr0u0, hmu0, hci10,
        show 16 * ci + (Hop3ProdRam.circMeta + CmOff.USER_MAX) = Hop3ProdRam.circMeta + 16 * ci + CmOff.USER_MAX by clear * -; omega,
        hApp10 _ (hcmApp _), hC.cm_userMax, GoldilocksExt5.embed,
        show pc + 120 + 1 = pc + 121 by clear * -; omega, and_self]
  have hInvU2 : B2StreamInv tape stu2.mem 16 _ :=
    b2StreamInv_congr_mem (fun a ha => by rw [hmu2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv10
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨hSP11, hB11, hInv11, hFr11⟩, hrun11⟩ :=
    exec_subB2PushU32Le (pc := pcs.pushU32Pc) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := pc + 121)
      (sp := sp) (domId := 16) (v := userMax) (by have := hC.userMax_lt; omega)
      (by simp only [List.length_append, encU64_len_vh]; clear * - hLen; omega)
      (by clear * - hpcOrd; omega) hSubs.pushU32Ord hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) hSubs.cPushU32 hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fu2 stu2 hpcu2 ⟨hmu2.1, by rw [hmu2.2, memWrite_ne (by decide), hSP10], by rw [hmu2.2, memWrite_same],
        by rw [hmu2.2, memWrite_ne (by decide)]; exact b2h_ord_mono_vh (c := 2080) hB10' hhOrd (by decide), hInvU2⟩ hrunu2
  have hApp11 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st11.mem := fun a ha => by
    rw [hFr11 a (appAddr_not_b2PushWordFootprint hspHi ha), hmu2.2,
        memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega), hApp10 a ha]
  have hB11' : (st11.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 2184 := by
    rw [hmu2.2, memWrite_ne (by decide)] at hB11; clear * - hB10' hB11; omega
  -- 12: `t[3] = NODE_LEN`, push `t[3]`, `t[4] = NODE_OFF`:
  obtain ⟨f12, st12, hf12, hs12, hpc12, hm12, hrun12⟩ :=
    exec_vh_loadCmTo hci (by decide) (by decide) hcNlen f11 st11 hpc11
      ⟨by rw [hApp11 _ (by decide), hT0], by rw [hApp11 _ (hcmApp _), hC.cm_nodeLen]⟩ hrun11
  have hInv12 : B2StreamInv tape st12.mem 16 _ :=
    b2StreamInv_congr_mem (fun a ha => by rw [hm12, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv11
  obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨hSP13, hB13, hInv13, hFr13⟩, hrun13⟩ :=
    exec_emitB2PushValAddr (pc := pc + 132) (addr := Hop3ProdRam.t 3) (pushValPc := pcs.pushValPc)
      (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
      (lt_ord_vh (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
      (by simp only [List.length_append, encU64_len_vh, encU32_len_vh]; clear * - hLen; omega)
      hcPNlen hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f12 st12 hpc12 ⟨by rw [hm12, memWrite_ne (by decide), hSP11], by rw [hm12, memWrite_ne (by decide)]; exact b2h_ord_mono_vh (c := 2184) hB11' hhOrd (by decide), hInv12⟩ hrun12
  rw [hm12, memWrite_same] at hInv13; dsimp only [GoldilocksExt5.embed] at hInv13; rw [encFelt_ofNat_vh hNLOrd] at hInv13
  obtain ⟨f14, st14, hf14, hs14, hpc14, hm14, hrun14⟩ :=
    exec_vh_loadCmTo hci (by decide) (by decide) hcNoff f13 st13 hpc13
      ⟨by rw [hFr13 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hm12, memWrite_ne (by decide), hApp11 _ (by decide), hT0],
       by rw [hFr13 _ (appAddr_not_b2PushWordFootprint hspHi (hcmApp _)), hm12, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.NODE_OFF Hop3ProdRam.t Hop3ProdRam.tBase; omega), hApp11 _ (hcmApp _), hC.cm_nodeOff]⟩ hrun13
  refine ⟨f14, st14,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hfu0 hfu1 hfu2 hf11 hf12 hf13 hf14; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hsu0 hsu1 hsu2 hs11 hs12 hs13 hs14; omega,
    by clear * - hpc14; omega,
    ⟨by rw [hm14, memWrite_ne (by decide), hSP13],
     by rw [hm14, memWrite_ne (by decide), hFr13 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hm12, memWrite_same],
     ⟨hC, by unfold Hop3CircuitRamInv.nodeOff; rw [hm14, memWrite_same]⟩,
     by rw [hm14, memWrite_ne (by decide)]; rw [hm12, memWrite_ne (by decide)] at hB13; clear * - hB11' hB13; omega,
     by have hInv' := b2StreamInv_congr_mem (m2 := st14.mem) (fun a ha => by
          rw [hm14, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv13
        simp only [List.append_assoc] at hInv' ⊢; exact hInv',
     fun a ⟨haApp, ha3, ha4⟩ => by
       rw [hm14, memWrite_ne ha4, hFr13 a (appAddr_not_b2PushWordFootprint hspHi haApp),
           hm12, memWrite_ne ha3, hApp11 a haApp]⟩, hrun14⟩

end VkHashProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
