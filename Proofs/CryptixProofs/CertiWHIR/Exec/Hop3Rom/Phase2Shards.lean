import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkHashFinal

/-!
# `Hop 3` Phase 2 Per-Shard Preamble Decoding & Soundness Guards (`Phase2Shards`)

Certifies the three inner per-shard loops of `PROG_VERIFY_BATCH_V7` Phase 2
(`whir-prover/src/hop3_v7_aggr_air.rs:3156-3315`, production bytecode):

1. `emitP2ActLoop` (`96` instrs): reads `active[0..n_circ] ∈ {0, 1}`, enforces `n_act ≥ 1`,
   and enforces **`Admissible.fixedActiveOk`** (`p2_act_zero`: `active[ci] = 0 → CM_PREP_H = 0`).
2. `emitP2LdLoop` (`214` instrs): reads `log_degrees[0..n_act]`, enforcing all 4 P0/P1
   soundness guards (`k ≤ 32`, `lfp ≤ k`, `k + lb ≤ 32`, `k + lb + Nat.log2 c.quotientDegree ≤ 32`)
   and preprocessed-height equality (`prep_h > 0 → 2^k = prep_h`).
3. `emitP2ClLoop` (`200` instrs): reads `claims[0..n_claims]` and saves row lengths and offsets
   alongside `CLAIM_VALS[vcur0 .. vcur1]` (`vcur1 ≤ 512`), ruling out mod-`p` wraparound via
   bounded `memSize` OOB trapping.

Each saved offset points to the exact start of its row in the value table.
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

/-! ### Phase 2 Subroutine Address Bundle -/

structure Hop3Phase2SubPcs where
  failPc        : Nat
  assertU32LtPc : Nat
  log2Pow2Pc    : Nat
  readDig16Pc   : Nat
  b2            : Hop3B2SubPcs

structure Hop3Phase2SubsCode (prog : Array VmInstr) (pcs : Hop3Phase2SubPcs) : Prop where
  failTrap      : FailTrap prog pcs.failPc
  assertOrd     : pcs.assertU32LtPc < Goldilocks.order
  log2Ord       : pcs.log2Pow2Pc + 71 < Goldilocks.order
  readDigOrd    : pcs.readDig16Pc + 75 < Goldilocks.order
  cAssertU32Lt  : CodeAt prog pcs.assertU32LtPc (emitSubAssertU32Lt pcs.failPc)
  cLog2Pow2     : CodeAt prog pcs.log2Pow2Pc (emitSubH3Log2Pow2 pcs.log2Pow2Pc pcs.failPc)
  cReadDig16    : CodeAt prog pcs.readDig16Pc (emitSubH3ReadDigest16 pcs.readDig16Pc pcs.failPc)
  cB2           : Hop3B2SubsCode prog pcs.b2

/-! ### Pure Active-Index & P0/P1 Shape Predicates -/

def activeIndices (active : Array Bool) : List Nat :=
  (List.range active.size).filter fun ci => active.getD ci false

theorem activeIndices_push (a : Array Bool) (b : Bool) :
    activeIndices (a.push b) =
      if b then activeIndices a ++ [a.size] else activeIndices a := by
  unfold activeIndices
  rw [Array.size_push, List.range_succ, List.filter_append]
  have hpref : (List.range a.size).filter (fun ci => (a.push b).getD ci false) =
      (List.range a.size).filter (fun ci => a.getD ci false) := by
    apply List.filter_congr
    intro ci hci
    have hlt : ci < a.size := List.mem_range.mp hci
    simp [Array.getD, hlt, Array.size_push, show ci < a.size + 1 by omega, Array.getElem_push_lt]
  have hlast : (a.push b).getD a.size false = b := by
    simp [Array.getD, Array.size_push, Array.getElem_push_eq]
  rw [hpref]
  simp only [List.filter_cons, List.filter_nil, hlast]
  cases b <;> simp

def P2ActOk (sys : System Goldilocks Digest64) (active : Array Bool) : Prop :=
  active.size = sys.circuits.size ∧
  0 < (activeIndices active).length ∧
  ∀ ci (_hci : ci < sys.circuits.size),
    active.getD ci false = false → Admissible.hasFixed sys ci = false

def P2LogDegsOk (sys : System Goldilocks Digest64) (active : Array Bool) (logDegs : Array Nat) : Prop :=
  logDegs.size = (activeIndices active).length ∧
  ∀ pos (hp : pos < logDegs.size) (hpa : pos < (activeIndices active).length),
    let ci := (activeIndices active)[pos]'hpa
    ∃ (hci : ci < sys.circuits.size),
      let k := logDegs[pos]'hp
      let c := sys.circuits[ci]'hci
      k ≤ 32 ∧
      sys.fri.logFinalPolyLen ≤ k ∧
      k + sys.fri.logBlowup ≤ 32 ∧
      k + sys.fri.logBlowup + Nat.log2 c.quotientDegree ≤ 32 ∧
      (c.preprocessedHeight > 0 → 2 ^ k = c.preprocessedHeight)

theorem fixedActiveOk_of_shards (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64)
    (hAll : ∀ s (hs : s < pre.headers.size), P2ActOk sys (pre.headers[s]'hs).active) :
    Admissible.fixedActiveOk sys pre = true := by
  unfold Admissible.fixedActiveOk
  rw [Array.all_eq_true]
  intro s hs
  rw [List.all_eq_true]
  intro ci hciMem
  have hci : ci < sys.circuits.size := List.mem_range.mp hciMem
  have ⟨_, _, hNoFix⟩ := hAll s hs
  cases hact : (pre.headers[s]'hs).active.getD ci false
  · simp [hNoFix ci hci hact]
  · simp

/-- Cumulative flat offset in `CLAIM_VALS` of claim row `i` within `claims`. -/
def claimValOffset (claims : Array (Array Goldilocks)) (i : Nat) : Nat :=
  ((claims.toList.take i).flatMap Array.toList).length

theorem claimValOffset_zero (claims : Array (Array Goldilocks)) :
    claimValOffset claims 0 = 0 := rfl

theorem claimValOffset_push_lt {cls : Array (Array Goldilocks)} {vals : Array Goldilocks}
    {i : Nat} (hi : i < cls.size) :
    claimValOffset (cls.push vals) i = claimValOffset cls i := by
  unfold claimValOffset
  rw [Array.toList_push, List.take_append_of_le_length (by rw [Array.length_toList]; omega)]

theorem claimValOffset_push_eq (cls : Array (Array Goldilocks)) (vals : Array Goldilocks) :
    claimValOffset (cls.push vals) cls.size = (cls.toList.flatMap Array.toList).length := by
  unfold claimValOffset
  rw [Array.toList_push, List.take_append_of_le_length (by rw [Array.length_toList]),
      List.take_of_length_le (by rw [Array.length_toList])]

theorem claimValOffset_append_lt {a b : Array (Array Goldilocks)} {i : Nat} (hi : i < a.size) :
    claimValOffset (a ++ b) i = claimValOffset a i := by
  unfold claimValOffset
  rw [Array.toList_append, List.take_append_of_le_length (by rw [Array.length_toList]; omega)]

theorem claimValOffset_append_ge {a b : Array (Array Goldilocks)} {i : Nat} (hi : a.size ≤ i) :
    claimValOffset (a ++ b) i =
      (a.toList.flatMap Array.toList).length + claimValOffset b (i - a.size) := by
  unfold claimValOffset
  rw [Array.toList_append, List.take_append,
      List.take_of_length_le (by rw [Array.length_toList]; exact hi),
      List.flatMap_append, List.length_append]
  simp only [Array.length_toList]

theorem claimValOffset_add_lt {claims : Array (Array Goldilocks)} {i j : Nat}
    (hi : i < claims.size) (hj : j < (claims[i]'hi).size) :
    claimValOffset claims i + j < (claims.toList.flatMap Array.toList).length := by
  have hsplit : claims.toList =
      claims.toList.take i ++ (claims[i]'hi) :: claims.toList.drop (i + 1) := by
    have h1 := List.take_append_drop i claims.toList
    have h2 : claims.toList.drop i = (claims[i]'hi) :: claims.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)]; rfl
    rw [← h2]; exact h1.symm
  unfold claimValOffset
  conv_rhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList]
  omega

theorem claimValOffset_add_size_le {claims : Array (Array Goldilocks)} {i : Nat}
    (hi : i < claims.size) :
    claimValOffset claims i + (claims[i]'hi).size ≤ (claims.toList.flatMap Array.toList).length := by
  have hsplit : claims.toList =
      claims.toList.take i ++ (claims[i]'hi) :: claims.toList.drop (i + 1) := by
    have h1 := List.take_append_drop i claims.toList
    have h2 : claims.toList.drop i = (claims[i]'hi) :: claims.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)]; rfl
    rw [← h2]; exact h1.symm
  unfold claimValOffset
  conv_rhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList]
  omega

theorem claimVals_getElem_at_offset {claims : Array (Array Goldilocks)} {i j : Nat}
    (hi : i < claims.size) (hj : j < (claims[i]'hi).size) :
    (claims.toList.flatMap Array.toList)[claimValOffset claims i + j]'(claimValOffset_add_lt hi hj) =
      (claims[i]'hi)[j]'hj := by
  have hsplit : claims.toList =
      claims.toList.take i ++ (claims[i]'hi) :: claims.toList.drop (i + 1) := by
    have h1 := List.take_append_drop i claims.toList
    have h2 : claims.toList.drop i = (claims[i]'hi) :: claims.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)]; rfl
    rw [← h2]; exact h1.symm
  have hflat : claims.toList.flatMap Array.toList =
      (claims.toList.take i).flatMap Array.toList ++
        ((claims[i]'hi).toList ++ (claims.toList.drop (i + 1)).flatMap Array.toList) := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
  simp only [hflat, claimValOffset]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by rw [Array.length_toList]; exact hj)]
  rfl

/-! ### Exact `469e747` Phase 2 Per-Shard Bytecode Emitters -/

/-- Exact `p2_act_loop .. p2_act_done` (`96` instrs, `hop3_v7_aggr_air.rs:3156-3190`). -/
def emitP2ActLoop (pc : Nat) (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  let zeroPc := pc + 23
  let incPc  := pc + 33
  let okPc   := pc + 42
  let donePc := pc + 77
  -- Guard (`8`):
  (emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insBeq 2 donePc]) ++
  -- Read & dispatch (`15`):
  ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
   emitBeqImm 0 zeroPc ++ emitBeqImm 1 incPc ++ [insJmp pcs.failPc]) ++
  -- `p2_act_zero` (`10`):
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.PREP_H ++
   emitBneImmFail 0 pcs.failPc ++ [insJmp okPc]) ++
  -- `p2_act_inc` (`9`):
  (emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 4)) ++
  -- `p2_act_ok` (`35`):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddR 2] ++
   emitStoreR0Abs (Hop3ProdRam.t 7) ++
   emitStoreR0IdxFrom Hop3ProdRam.hdrActive (Hop3ProdRam.t 7) (Hop3ProdRam.t 6) ++
   emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++ [insJmp pc]) ++
  -- `p2_act_done` (`19`):
  (emitLoadAbs (Hop3ProdRam.t 4) ++ emitBeqImm 0 pcs.failPc ++
   emitStoreR0IdxFrom Hop3ProdRam.hdrNAct (Hop3ProdRam.t 0) (Hop3ProdRam.t 4))

theorem emitP2ActLoop_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitP2ActLoop pc pcs).length = 96 := by
  simp [emitP2ActLoop, emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg,
    emitBeqImm, emitBneImmFail, emitLoadCm, emitStoreR0IdxFrom]

/-- Exact `p2_ld_loop` init through `p2_ld_done` (`214` instrs, `hop3_v7_aggr_air.rs:3198-3258`). -/
def emitP2LdLoop (pc : Nat) (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  let loopPc  := pc + 11
  let storePc := pc + 170
  let nxtPc   := pc + 204
  let donePc  := pc + 214
  -- Init `t[5] = 0, t[6] = 0` (`11`):
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 6)) ++
  -- Loop guard (`8`):
  (emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insBeq 2 donePc]) ++
  -- Active check (`23`):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddR 2] ++
   emitStoreR0Abs (Hop3ProdRam.t 7) ++
   emitLoadIdx Hop3ProdRam.hdrActive (Hop3ProdRam.t 7) ++ emitBeqImm 0 nxtPc) ++
  -- Read `k` & guards 1-3 (`67`):
  ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 8) 32 ++
   emitAssertLeAddr pcs.assertU32LtPc Hop3ProdRam.pLfp (Hop3ProdRam.t 8) ++
   emitLoadAbs Hop3ProdRam.pLb ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddR 2] ++
   emitStoreR0Abs (Hop3ProdRam.t 9) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 9) 32) ++
  -- Guard 4 (`k + lb + log2(qd) <= 32`) & prep_h check (`61`):
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.QD ++
   emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.log2Pow2Pc] ++
   emitLoadAbs Ram.RET0 ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++ [insAddR 2] ++
   emitStoreR0Abs (Hop3ProdRam.t 9) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 9) 32 ++
   emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.PREP_H ++ emitBeqImm 0 storePc ++
   emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.PREP_LOG_H ++ [insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 8) ++ [insBne 2 pcs.failPc]) ++
  -- `p2_ld_store` (`34`):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddR 2] ++
   emitStoreR0Abs (Hop3ProdRam.t 7) ++
   emitStoreR0IdxFrom Hop3ProdRam.hdrLogDeg (Hop3ProdRam.t 7) (Hop3ProdRam.t 8) ++
   emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6)) ++
  -- `p2_ld_nxt` (`10`):
  (emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++ [insJmp loopPc])

private theorem emitStoreR0IdxFrom_len_p2 (base idx val : Nat) :
    (emitStoreR0IdxFrom base idx val).length = 12 := by
  simp only [emitStoreR0IdxFrom, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitLoadIdx_len_p2 (base idx : Nat) :
    (emitLoadIdx base idx).length = 6 := by
  simp only [emitLoadIdx, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitLoadCm_len_p2 (cmBase ci off : Nat) :
    (emitLoadCm cmBase ci off).length = 6 := by
  simp only [emitLoadCm, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

theorem emitP2LdLoop_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitP2LdLoop pc pcs).length = 214 := by
  simp only [emitP2LdLoop, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitLoadIdx_len_p2,
    emitLoadCm_len_p2, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length, emitAssertLeAddr_length]

/-- Exact `p2_cl_loop` shard claims header through `p2_cl_done` (`200` instrs, `hop3_v7_aggr_air.rs:3261-3313`). -/
def emitP2ClLoop (pc : Nat) (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  let clLoopPc  := pc + 64
  let clvLoopPc := pc + 136
  let clvDonePc := pc + 181
  let clDonePc  := pc + 200
  -- Shard claims header (`64`):
  (emitStoreR0IdxFrom Hop3ProdRam.claimsOff (Hop3ProdRam.t 0) (Hop3ProdRam.t 1) ++
   [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++
   emitStoreR0IdxFrom Hop3ProdRam.claimsCnt (Hop3ProdRam.t 0) (Hop3ProdRam.t 5) ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++ [insAddR 2] ++
   emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxClaims ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 6)) ++
  -- `p2_cl_loop` body (`136`):
  ((emitLoadAbs (Hop3ProdRam.t 5) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++ [insBeq 2 clDonePc]) ++
   (emitStoreR0IdxFrom Hop3ProdRam.claimArgoff (Hop3ProdRam.t 1) (Hop3ProdRam.t 2) ++
    [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
    emitStoreR0IdxFrom Hop3ProdRam.claimArglen (Hop3ProdRam.t 1) (Hop3ProdRam.t 7) ++
    emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddR 2] ++
    emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxClaimVals ++
    [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 8)) ++
   (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 clvDonePc] ++
    [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
    emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
    emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
    emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
    [insJmp clvLoopPc]) ++
   (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
    emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
    [insJmp clLoopPc]))

theorem emitP2ClLoop_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitP2ClLoop pc pcs).length = 200 := by
  simp only [emitP2ClLoop, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length]

/-! ### Certified `ExecLeadsP` Proofs for the 3 Per-Shard Loops -/

section Phase2ShardProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

theorem exec_readWitScalar_ex {pc : Nat}
    (hget : prog[pc]? = some insReadWitScalar) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => ∃ v : Goldilocks,
        st1 = { st0 with step := st0.step + 1, pc := pc + 1, r0 := v }) := by
  intro fuel st0 hpc _ hrun
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_readWitScalar hget fuel st0 hpc trivial hrun
  exact ⟨f1, st1, hf1, hs1, hpc1, ⟨tape.witScalar st0.step, hq1⟩, hrun1⟩

private theorem getD_eq_getElem_p2 {α : Type*} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i]'h := by
  simp only [Array.getD, h, ↓reduceDIte]; rfl

theorem gl_add_comm_p2 (a b : Goldilocks) : a.add b = b.add a :=
  toZMod_injective (by simp [gl_toZMod_add, add_comm])

private theorem lt_ord_p2 {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem codeAt_peel_p2 {pc nx ny : Nat} {xs ys : List VmInstr}
    (hc : CodeAt prog pc (xs ++ ys)) (htot : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at htot; omega
  exact ⟨codeAt_append_left hc, hx ▸ codeAt_append_right hc, hx⟩

private theorem add_mod_le_cases {a b lim : Nat}
    (ha : a ≤ lim) (hb : b < Goldilocks.order) (_hlim : lim < 1024)
    (hsum : ((Goldilocks.ofNat a).add (Goldilocks.ofNat b)).toNat ≤ lim) :
    a + b ≤ lim ∨ Goldilocks.order - lim ≤ b := by
  have hord := gl_order_val
  by_cases hlt : a + b < Goldilocks.order
  · left
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt hlt] at hsum; exact hsum
  · right; omega

/-- **Certified `p2_act_loop .. p2_act_done` (`96` instrs):**
Reads `active[0..n_circ]`, enforces `active[ci] ∈ {0, 1}`, `n_act ≥ 1`, and
`Admissible.fixedActiveOk` (`active[ci] = false → hasFixed sys ci = false`)! -/
theorem exec_emitP2ActLoop {pc s : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hpcOrd : pc + 96 < Goldilocks.order)
    (hsLt : s < 8)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ActLoop pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 96)
      (fun st =>
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) ∧
        st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc)) ∧
        st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        Hop3Phase1MemInv st.mem sys vkMeta)
      (fun st0 st1 =>
        ∃ active : Array Bool,
          P2ActOk sys active ∧
          st1.mem (Hop3ProdRam.hdrNAct + s) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices active).length) ∧
          (∀ ci, ci < sys.circuits.size →
            st1.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci) =
              GoldilocksExt5.embed (Goldilocks.ofNat (if active.getD ci false then 1 else 0))) ∧
          MemAgreeOn (fun a =>
            a ≠ Hop3ProdRam.t 4 ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7 ∧
            a ≠ Hop3ProdRam.hdrNAct + s ∧
            ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧
               a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + sys.circuits.size)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hT0, hT3, hT4, hT5, hP1⟩ hrun0
  have hlen := emitP2ActLoop_length pc pcs
  unfold emitP2ActLoop at hcode hlen; dsimp only at hcode hlen
  have ⟨p4, hcDone, l4⟩ := codeAt_peel_p2 hcode hlen (nx := 77) (ny := 19) (by simp [emitLoadAbs, emitBeqImm, emitStoreR0IdxFrom, emitSetReg])
  have ⟨p3, hcOk, l3⟩ := codeAt_peel_p2 p4 l4 (nx := 42) (ny := 35) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg])
  have ⟨p2, hcInc, l2⟩ := codeAt_peel_p2 p3 l3 (nx := 33) (ny := 9) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨p1, hcZero, l1⟩ := codeAt_peel_p2 p2 l2 (nx := 23) (ny := 10) (by simp [emitLoadCm, emitLoadAbs, emitBneImmFail, emitSetReg])
  have ⟨hcGuard, hcDisp, _⟩ := codeAt_peel_p2 p1 l1 (nx := 8) (ny := 15) (by simp [emitStoreR0Abs, emitStoreAbs, emitBeqImm, emitSetReg])
  clear hcode hlen p4 l4 p3 l3 p2 l2 p1 l1
  have hncLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc := hP1.ncirc_le
  -- Peel sub-blocks:
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2 hcGuard (by simp [emitLoadAbs, emitSetReg]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd5, lg1⟩ := codeAt_peel_p2 g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLdNC, hcGMv2, _⟩ := codeAt_peel_p2 g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨d3, hcDJmpF, ld3⟩ := codeAt_peel_p2 hcDisp (by simp [emitStoreR0Abs, emitStoreAbs, emitBeqImm, emitSetReg]) (nx := 14) (ny := 1) rfl
  have ⟨d2, hcDBeq1, ld2⟩ := codeAt_peel_p2 d3 ld3 (nx := 10) (ny := 4) (emitBeqImm_len _ _)
  have ⟨d1, hcDBeq0, ld1⟩ := codeAt_peel_p2 d2 ld2 (nx := 6) (ny := 4) (emitBeqImm_len _ _)
  have ⟨hcDRd, hcDSt6, _⟩ := codeAt_peel_p2 d1 ld1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨z1, hcZJmp, lz1⟩ := codeAt_peel_p2 hcZero (by simp [emitLoadCm, emitLoadAbs, emitBneImmFail, emitSetReg]) (nx := 9) (ny := 1) rfl
  have ⟨hcZCm, hcZBne, _⟩ := codeAt_peel_p2 z1 lz1 (nx := 6) (ny := 3) (by simp [emitBneImmFail])
  have ⟨i1, hcISt4, li1⟩ := codeAt_peel_p2 hcInc (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcILd4, hcIAdd, _⟩ := codeAt_peel_p2 i1 li1 (nx := 3) (ny := 1) rfl
  have ⟨o8, hcOJmp, lo8⟩ := codeAt_peel_p2 hcOk (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg]) (nx := 34) (ny := 1) rfl
  have ⟨o7, hcOSt5, lo7⟩ := codeAt_peel_p2 o8 lo8 (nx := 29) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨o6, hcOAdd5, lo6⟩ := codeAt_peel_p2 o7 lo7 (nx := 28) (ny := 1) rfl
  have ⟨o5, hcOLd5b, lo5⟩ := codeAt_peel_p2 o6 lo6 (nx := 25) (ny := 3) (emitLoadAbs_len _)
  have ⟨o4, hcOStIdx, lo4⟩ := codeAt_peel_p2 o5 lo5 (nx := 13) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨o3, hcOSt7, lo3⟩ := codeAt_peel_p2 o4 lo4 (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨o2, hcOAddR, lo2⟩ := codeAt_peel_p2 o3 lo3 (nx := 7) (ny := 1) rfl
  have ⟨o1, hcOLd5a, lo1⟩ := codeAt_peel_p2 o2 lo2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcOLd3, hcOMv2, _⟩ := codeAt_peel_p2 o1 lo1 (nx := 3) (ny := 1) rfl
  have ⟨dn1, hcDnSt, ldn1⟩ := codeAt_peel_p2 hcDone (by simp [emitLoadAbs, emitBeqImm, emitStoreR0IdxFrom, emitSetReg]) (nx := 7) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨hcDnLd4, hcDnBeq0, _⟩ := codeAt_peel_p2 dn1 ldn1 (nx := 3) (ny := 4) (emitBeqImm_len _ _)
  clear hcGuard hcDisp hcZero hcInc hcOk hcDone g2 lg2 g1 lg1 d3 ld3 d2 ld2 d1 ld1 z1 lz1 i1 li1
    o8 lo8 o7 lo7 o6 lo6 o5 lo5 o4 lo4 o3 lo3 o2 lo2 o1 lo1 dn1 ldn1
  let ActFrame : Nat → Prop := fun a =>
    a ≠ Hop3ProdRam.t 4 ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7 ∧
    ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧
       a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + sys.circuits.size)
  let LInv : VmState → Prop := fun st =>
    ∃ (ci : Nat) (act : Array Bool) (hactSz : act.size = ci),
      ci ≤ sys.circuits.size ∧
      (∀ j (hj : j < ci), act[j]'(by omega) = false → Admissible.hasFixed sys j = false) ∧
      st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
      st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices act).length) ∧
      (∀ j (hj : j < ci),
        st.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + j) =
          GoldilocksExt5.embed (Goldilocks.ofNat (if act[j]'(by omega) then 1 else 0))) ∧
      MemAgreeOn ActFrame st0.mem st.mem
  let LDone : VmState → Prop := fun st =>
    ∃ (act : Array Bool) (hactSz : act.size = sys.circuits.size),
      (∀ j (hj : j < sys.circuits.size), act[j]'(by omega) = false → Admissible.hasFixed sys j = false) ∧
      st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices act).length) ∧
      (∀ j (hj : j < sys.circuits.size),
        st.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + j) =
          GoldilocksExt5.embed (Goldilocks.ofNat (if act[j]'(by omega) then 1 else 0))) ∧
      MemAgreeOn ActFrame st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc → LInv st → runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 77 ∧ LDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc ∧ LInv st' ∧
        (∀ sEnd, LDone sEnd → LDone sEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨ci, act, hactSz, hciLe, hNoFix, hT5L, hT4L, hActMem, hFrL⟩ hrunL
    have hNC : st.mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size) := by
      rw [hFrL _ ⟨by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.nCirc Hop3ProdRam.hdrActive; omega⟩, hP1.mem_nCirc]
    obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLdNC f st hpcL trivial hrunL
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) fg0 stg0 hpcg0 trivial hrung0
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLd5 fg1 stg1 hpcg1 trivial hrung1
    have hsg2Eq : stg2.r0 = Goldilocks.ofNat ci ∧ stg2.r2 = Goldilocks.ofNat sys.circuits.size ∧ stg2.mem = st.mem := by
      rw [hqg2, hqg1, hqg0]; simp [VmState.setReg, hT5L, hNC, GoldilocksExt5.embed]
    obtain ⟨fg3, stg3, hfg3, hsg3, hrung3, hbrG⟩ :=
      exec_beq_split (rs := 2) (target := pc + 77) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpcg2 hrung2
    rcases hbrG with ⟨hEqNC, hstg3⟩ | ⟨hNeNC, hstg3⟩
    · simp only [VmState.getReg, hsg2Eq.1, hsg2Eq.2.1] at hEqNC
      have hciEq : ci = sys.circuits.size :=
        gl_ofNat_inj_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega))
          (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega)) hEqNC
      subst hciEq
      have hmg3 : stg3.mem = st.mem := by rw [hstg3, hsg2Eq.2.2]
      exact Or.inl ⟨fg3, stg3, by clear * - hfg0 hfg1 hfg2 hfg3; omega, by clear * - hsg0 hsg1 hsg2 hsg3; omega,
        by rw [hstg3], ⟨act, hactSz, hNoFix, by rw [hmg3, hT4L], fun j hj => by rw [hmg3]; exact hActMem j hj,
          fun a ha => by rw [hmg3, hFrL a ha]⟩, hrung3⟩
    · simp only [VmState.getReg, hsg2Eq.1, hsg2Eq.2.1] at hNeNC
      have hciLt : ci < sys.circuits.size := by
        by_contra hge
        have hEq : ci = sys.circuits.size := by omega
        exact hNeNC (by rw [hEq])
      have hmg3 : stg3.mem = st.mem := by rw [hstg3, hsg2Eq.2.2]
      obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, ⟨v, hqd0⟩, hrund0⟩ := exec_readWitScalar_ex (codeAt_head hcDRd) fg3 stg3 (by rw [hstg3]) trivial hrung3
      obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcDSt6 fd0 std0 hpcd0 trivial hrund0
      have hsd1Eq : std1.r0 = v ∧ std1.mem = memWrite st.mem (Hop3ProdRam.t 6) (GoldilocksExt5.embed v) := by
        rw [hqd1, hqd0, hmg3]; exact ⟨rfl, rfl⟩
      obtain ⟨fd2, std2, hfd2, hsd2, hrund2, hbr0⟩ :=
        exec_emitBeqImm_split (pc := pc + 14) (val := 0) (target := pc + 23) (by clear * - hpcOrd; omega) hcDBeq0 hpcd1 hrund1
      -- Both branches (`v = 0` and `v = 1`) converge at `pc + 42` (`okPc`):
      have hAtOk : ∃ (b : Bool) (fOk : Nat) (stOk : VmState),
          fOk < fd1 ∧ std1.step < stOk.step ∧ stOk.pc = pc + 42 ∧
          (b = false → Admissible.hasFixed sys ci = false) ∧
          stOk.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat ((activeIndices act).length + if b then 1 else 0)) ∧
          stOk.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat (if b then 1 else 0)) ∧
          MemAgreeOn (fun a => a ≠ Hop3ProdRam.t 4 ∧ a ≠ Hop3ProdRam.t 6) st.mem stOk.mem ∧
          runMicroVmFuel prog pubIo memSize tape fOk stOk = some true := by
        rcases hbr0 with ⟨hv0, hstd2⟩ | ⟨hvNe0, hstd2⟩
        · -- `v = 0`: `p2_act_zero` checks `CM_PREP_H == 0`!
          rw [hsd1Eq.1] at hv0
          have hmd2 : std2.mem = std1.mem := by rw [hstd2]
          have hT5_2 : (std2.mem (Hop3ProdRam.t 5)).c0.toNat = ci := by
            rw [hmd2, hsd1Eq.2, memWrite_ne (by decide), hT5L]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega))
          obtain ⟨fz0, stz0, hfz0, hsz0, hpcz0, ⟨_, _, hr0z0, hmz0, _, _⟩, hrunz0⟩ :=
            exec_emitLoadCm (lt_ord_p2 (by decide)) hcZCm fd2 std2 (by rw [hstd2])
              (by show 16 * (std2.mem (Hop3ProdRam.t 5)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.PREP_H) < Goldilocks.order
                  rw [hT5_2]; exact lt_ord_p2 (by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.maxCirc at *; omega)) hrund2
          obtain ⟨fz1, stz1, hfz1, hsz1, hpcz1, ⟨hph0, hmz1⟩, hrunz1⟩ :=
            exec_emitBneImmFail (pc := pc + 29) (val := 0) (failPc := pcs.failPc) hSubs.failTrap hcZBne fz0 stz0 hpcz0 trivial hrunz0
          obtain ⟨fz2, stz2, hfz2, hsz2, hpcz2, hqz2, hrunz2⟩ :=
            exec_jmp (pc := pc + 32) (target := pc + 42) (by clear * - hpcOrd; omega) (codeAt_head hcZJmp) fz1 stz1 hpcz1 trivial hrunz1
          have hC := hP1.circuits_ok ci hciLt
          have hphMem : std2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) =
              GoldilocksExt5.embed (Goldilocks.ofNat (sys.circuits[ci]'hciLt).preprocessedHeight) := by
            rw [hmd2, hsd1Eq.2, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hFrL _ ⟨by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                  by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                  by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                  by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                  by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega⟩]
            exact hC.cm_prepH
          have hphEq0 : (sys.circuits[ci]'hciLt).preprocessedHeight = 0 := by
            rw [hr0z0, hT5_2, show 16 * ci + (Hop3ProdRam.circMeta + CmOff.PREP_H) = Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H by omega, hphMem] at hph0
            rcases hC.prep_spec with ⟨h0, _, _, _, _⟩ | ⟨pLH, _, _, hPow, _, hLe32, _, _, _, _⟩
            · exact h0
            · exfalso
              have hlt : 2 ^ pLH < Goldilocks.order := by
                have : 2 ^ pLH ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
                rw [gl_order_val]; omega
              have hZero := gl_ofNat_inj_of_lt (by rw [hPow]; exact hlt) (lt_ord_p2 (by decide)) hph0
              have hPos : 0 < 2 ^ pLH := Nat.pos_of_ne_zero (by positivity)
              omega
          have hNoFixCi : Admissible.hasFixed sys ci = false := by
            unfold Admissible.hasFixed
            have hgetD : sys.circuits.getD ci default = sys.circuits[ci]'hciLt := by simp [Array.getD, hciLt]
            rw [hgetD, hphEq0]
            rcases hC.prep_spec with ⟨_, _, hNone, _, _⟩ | ⟨pLH, _, _, hPow, _, _, _, _, _, _⟩
            · simp [hNone]
            · exfalso; have : 0 < 2 ^ pLH := Nat.pos_of_ne_zero (by positivity); omega
          have hmz2 : stz2.mem = std1.mem := by rw [hqz2, hmz1, hmz0, hmd2]
          exact ⟨false, fz2, stz2, by clear * - hfd2 hfz0 hfz1 hfz2; omega, by clear * - hsd2 hsz0 hsz1 hsz2; omega, hpcz2,
            fun _ => hNoFixCi,
            by rw [hmz2, hsd1Eq.2, memWrite_ne (by decide), hT4L]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero],
            by rw [hmz2, hsd1Eq.2, memWrite_same, hv0]; rfl,
            fun a ⟨_, hne6⟩ => by rw [hmz2, hsd1Eq.2, memWrite_ne hne6], hrunz2⟩
        · -- `v ≠ 0`: check `v == 1` (`p2_act_inc`), else jump to `fail`!
          obtain ⟨fd3, std3, hfd3, hsd3, hrund3, hbr1⟩ :=
            exec_emitBeqImm_split (pc := pc + 18) (val := 1) (target := pc + 33) (by clear * - hpcOrd; omega) hcDBeq1 (by rw [hstd2]) hrund2
          rcases hbr1 with ⟨hv1, hstd3⟩ | ⟨_, hstd3⟩
          · rw [hstd2, hsd1Eq.1] at hv1
            have hmd3 : std3.mem = std1.mem := by rw [hstd3, hstd2]
            obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, hqi0, hruni0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcILd4 fd3 std3 (by rw [hstd3]) trivial hrund3
            obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, hqi1, hruni1⟩ := exec_addi 1 (codeAt_head hcIAdd) fi0 sti0 hpci0 trivial hruni0
            obtain ⟨fi2, sti2, hfi2, hsi2, hpci2, hqi2, hruni2⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcISt4 fi1 sti1 hpci1 trivial hruni1
            have hmi2 : sti2.mem = memWrite std1.mem (Hop3ProdRam.t 4)
                (GoldilocksExt5.embed (Goldilocks.ofNat ((activeIndices act).length + 1))) := by
              rw [hqi2, hqi1, hqi0, hmd3, hsd1Eq.2, memWrite_ne (by decide), hT4L]
              simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
            exact ⟨true, fi2, sti2, by clear * - hfd2 hfd3 hfi0 hfi1 hfi2; omega, by clear * - hsd2 hsd3 hsi0 hsi1 hsi2; omega, by clear * - hpci2; omega,
              fun h => absurd h (by decide),
              by simp only [↓reduceIte, hmi2, memWrite_same],
              by rw [hmi2, memWrite_ne (by decide), hsd1Eq.2, memWrite_same, hv1]; rfl,
              fun a ⟨hne4, hne6⟩ => by rw [hmi2, memWrite_ne hne4, hsd1Eq.2, memWrite_ne hne6], hruni2⟩
          · obtain ⟨_, _, _, _, hpcF, _, hrunF⟩ := exec_jmp (pc := pc + 22) (target := pcs.failPc) hSubs.failTrap.lt_order (codeAt_head hcDJmpF) fd3 std3 (by rw [hstd3]) trivial hrund3
            exact absurd hrunF (hSubs.failTrap.never_accepts hpcF)
      obtain ⟨b, fOk, stOk, hfOk, hsOk, hpcOk, hNoFixB, hT4Ok, hT6Ok, hFrOk, hrunOk⟩ := hAtOk
      -- `p2_act_ok`: store `b` at `hdrActive[s*32 + ci]`, increment `t[5]`, jump `pc`!
      have hT3Ok : stOk.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc)) := by
        rw [hFrOk _ ⟨by decide, by decide⟩, hFrL _ ⟨by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega⟩, hT3]
      have hT5Ok : stOk.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hFrOk _ ⟨by decide, by decide⟩, hT5L]
      obtain ⟨fo0, sto0, hfo0, hso0, hpco0, hqo0, hruno0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcOLd3 fOk stOk hpcOk trivial hrunOk
      obtain ⟨fo1, sto1, hfo1, hso1, hpco1, hqo1, hruno1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcOMv2) fo0 sto0 hpco0 trivial hruno0
      obtain ⟨fo2, sto2, hfo2, hso2, hpco2, hqo2, hruno2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcOLd5a fo1 sto1 hpco1 trivial hruno1
      obtain ⟨fo3, sto3, hfo3, hso3, hpco3, hqo3, hruno3⟩ := exec_addR 2 (by decide) (codeAt_head hcOAddR) fo2 sto2 hpco2 trivial hruno2
      obtain ⟨fo4, sto4, hfo4, hso4, hpco4, hqo4, hruno4⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcOSt7 fo3 sto3 hpco3 trivial hruno3
      have hmo4 : sto4.mem = memWrite stOk.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc + ci))) := by
        rw [hqo4, hqo3, hqo2, hqo1, hqo0]
        simp [VmState.setReg, VmState.getReg, hT3Ok, hT5Ok, GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm]
      have hT7ToNat : (sto4.mem (Hop3ProdRam.t 7)).c0.toNat = s * Hop3ProdRam.maxCirc + ci := by
        rw [hmo4, memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at *; omega))
      obtain ⟨fo5, sto5, hfo5, hso5, hpco5, ⟨_, hmo5, _⟩, hruno5⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcOStIdx fo4 sto4 hpco4
          (by show (sto4.mem (Hop3ProdRam.t 7)).c0.toNat + Hop3ProdRam.hdrActive < Goldilocks.order
              rw [hT7ToNat]; exact lt_ord_p2 (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)) hruno4
      have hmo5' : sto5.mem = memWrite sto4.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci)
          (GoldilocksExt5.embed (Goldilocks.ofNat (if b then 1 else 0))) := by
        rw [hmo5, hT7ToNat, show s * Hop3ProdRam.maxCirc + ci + Hop3ProdRam.hdrActive = Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci by omega,
            hmo4, memWrite_ne (by decide), hT6Ok]; rfl
      obtain ⟨fo6, sto6, hfo6, hso6, hpco6, hqo6, hruno6⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcOLd5b fo5 sto5 hpco5 trivial hruno5
      obtain ⟨fo7, sto7, hfo7, hso7, hpco7, hqo7, hruno7⟩ := exec_addi 1 (codeAt_head hcOAdd5) fo6 sto6 hpco6 trivial hruno6
      obtain ⟨fo8, sto8, hfo8, hso8, hpco8, hqo8, hruno8⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcOSt5 fo7 sto7 hpco7 trivial hruno7
      obtain ⟨fo9, sto9, hfo9, hso9, hpco9, hqo9, hruno9⟩ :=
        exec_jmp (pc := pc + 76) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcOJmp) fo8 sto8 hpco8 trivial hruno8
      have hmo9 : sto9.mem = memWrite sto5.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat (ci + 1))) := by
        rw [hqo9, hqo8, hqo7, hqo6, hmo5', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega),
            hmo4, memWrite_ne (by decide), hT5Ok]
        simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hLenPush : (activeIndices (act.push b)).length = (activeIndices act).length + if b then 1 else 0 := by
        rw [activeIndices_push]; cases b <;> simp
      refine Or.inr ⟨fo9, sto9,
        by clear * - hfg0 hfg1 hfg2 hfg3 hfd0 hfd1 hfOk hfo0 hfo1 hfo2 hfo3 hfo4 hfo5 hfo6 hfo7 hfo8 hfo9; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsd0 hsd1 hsOk hso0 hso1 hso2 hso3 hso4 hso5 hso6 hso7 hso8 hso9; omega,
        hpco9, ⟨ci + 1, act.push b, by simp [hactSz], by omega, ?_,
          by rw [hmo9, memWrite_same],
          by rw [hLenPush, hmo9, memWrite_ne (by decide), hmo5', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega),
                 hmo4, memWrite_ne (by decide), hT4Ok],
          ?_, ?_⟩, fun _ h => h, hruno9⟩
      · intro j hj hjb
        by_cases hjlt : j < ci
        · rw [Array.getElem_push_lt (by omega)] at hjb; exact hNoFix j hjlt hjb
        · have hjEq : j = ci := by omega
          simp only [hjEq, show ci = act.size from hactSz.symm, Array.getElem_push_eq] at hjb
          rw [hjEq]; exact hNoFixB hjb
      · intro j hj
        by_cases hjlt : j < ci
        · rw [Array.getElem_push_lt (by omega), hmo9, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega),
              hmo5', memWrite_ne (by omega), hmo4, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega),
              hFrOk _ ⟨by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega,
                       by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega⟩]
          exact hActMem j hjlt
        · have hjEq : j = ci := by omega
          simp only [hjEq, show ci = act.size from hactSz.symm, Array.getElem_push_eq]
          rw [hactSz, hmo9, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega),
              hmo5', memWrite_same]
      · intro a ⟨hne4, hne5, hne6, hne7, hneAct⟩
        rw [hmo9, memWrite_ne hne5, hmo5', memWrite_ne (fun h => hneAct (by omega)),
            hmo4, memWrite_ne hne7, hFrOk a ⟨hne4, hne6⟩, hFrL a ⟨hne4, hne5, hne6, hne7, hneAct⟩]
  have hInv0 : LInv st0 :=
    ⟨0, #[], rfl, Nat.zero_le _, fun _ hj => by omega, hT5, hT4, fun _ hj => by omega, fun _ _ => rfl⟩
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨act, hactSz, hNoFix, hT4L, hActMem, hFrL⟩, hrunL⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc) (pcExit := pc + 77) LInv (fun _ s => LDone s) hStep fuel st0 hpc hInv0 hrun0
  -- `p2_act_done`: assert `n_act ≠ 0`, store `hdr_n_act[s] := n_act`!
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcDnLd4 fL stL hpcL trivial hrunL
  obtain ⟨fd1, std1, hfd1, hsd1, hrund1, hbrNz⟩ :=
    exec_emitBeqImm_split (pc := pc + 80) (val := 0) (target := pcs.failPc) hSubs.failTrap.lt_order hcDnBeq0 hpcd0 hrund0
  rcases hbrNz with ⟨_, hstd1⟩ | ⟨hne0, hstd1⟩
  · exact absurd hrund1 (hSubs.failTrap.never_accepts (by rw [hstd1]))
  · rw [hqd0, hT4L] at hne0
    have hPos : 0 < (activeIndices act).length := by
      by_contra h0
      have hEq0 : (activeIndices act).length = 0 := by omega
      exact hne0 (by rw [hEq0]; rfl)
    have hmd1 : std1.mem = stL.mem := by rw [hstd1, hqd0]
    have hT0_1 : std1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) := by
      rw [hmd1, hFrL _ ⟨by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega⟩, hT0]
    have hT0ToNat : (std1.mem (Hop3ProdRam.t 0)).c0.toNat = s := by
      rw [hT0_1]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega))
    obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, ⟨_, hmd2, _⟩, hrund2⟩ :=
      exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcDnSt fd1 std1 (by rw [hstd1])
        (by show (std1.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.hdrNAct < Goldilocks.order
            rw [hT0ToNat]; exact lt_ord_p2 (by unfold Hop3ProdRam.hdrNAct; omega)) hrund1
    have hmd2' : std2.mem = memWrite stL.mem (Hop3ProdRam.hdrNAct + s)
        (GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices act).length)) := by
      rw [hmd2, hT0ToNat, hmd1, Nat.add_comm s Hop3ProdRam.hdrNAct, hT4L]; rfl
    refine ⟨fd2, std2, by clear * - hfL hfd0 hfd1 hfd2; omega, by clear * - hsL hsd0 hsd1 hsd2; omega,
      by clear * - hpcd2; omega, ⟨act, ⟨hactSz, hPos, fun ci hci hf => by
        rw [getD_eq_getElem_p2 _ _ _ (by omega)] at hf; exact hNoFix ci hci hf⟩,
      by rw [hmd2', memWrite_same],
      fun ci hci => by
        rw [hmd2', memWrite_ne (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrNAct Hop3ProdRam.maxCirc at *; omega),
            getD_eq_getElem_p2 _ _ _ (by omega)]
        exact hActMem ci hci,
      fun a ⟨hne4, hne5, hne6, hne7, hneNA, hneAct⟩ => by
        rw [hmd2', memWrite_ne hneNA, hFrL a ⟨hne4, hne5, hne6, hne7, hneAct⟩]⟩, hrund2⟩

/-- Helper: execute the active-circuit log-degree read + 4 P0/P1 guards + `prep_h` check
(`128` instrs, `pc + 42 .. pc + 170`). Factored out of `exec_emitP2LdLoop` to keep contexts lean. -/
private theorem exec_p2_ld_active_guards {pc ci sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hpcOrd : pc + 170 < Goldilocks.order)
    (hciLt : ci < sys.circuits.size)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcG123 : CodeAt prog (pc + 42)
      ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 8) 32 ++
       emitAssertLeAddr pcs.assertU32LtPc Hop3ProdRam.pLfp (Hop3ProdRam.t 8) ++
       emitLoadAbs Hop3ProdRam.pLb ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddR 2] ++
       emitStoreR0Abs (Hop3ProdRam.t 9) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 9) 32))
    (hcG4Prep : CodeAt prog (pc + 109)
      (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.QD ++
       emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.log2Pow2Pc] ++
       emitLoadAbs Ram.RET0 ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++ [insAddR 2] ++
       emitStoreR0Abs (Hop3ProdRam.t 9) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 9) 32 ++
       emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.PREP_H ++ emitBeqImm 0 (pc + 170) ++
       emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 5) CmOff.PREP_LOG_H ++ [insMovFromR0 2] ++
       emitLoadAbs (Hop3ProdRam.t 8) ++ [insBne 2 pcs.failPc])) :
    ExecLeadsP prog pubIo memSize tape (pc + 42) (pc + 170)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        Hop3FriRamInv st.mem sys.fri ∧
        sys.circuits.size ≤ Hop3ProdRam.maxCirc ∧
        Hop3CircuitRamInv st.mem sys.fri ci (sys.circuits[ci]'hciLt)
          (sys.preprocessedIndices.getD ci none)
          (vkMeta.lookupPrefixLens.getD ci (sys.circuits[ci]'hciLt).graph.nodes.size)
          (vkMeta.userMaxes.getD ci 0))
      (fun st0 st1 =>
        ∃ k : Nat,
          k ≤ 32 ∧ sys.fri.logFinalPolyLen ≤ k ∧ k + sys.fri.logBlowup ≤ 32 ∧
          k + sys.fri.logBlowup + Nat.log2 (sys.circuits[ci]'hciLt).quotientDegree ≤ 32 ∧
          ((sys.circuits[ci]'hciLt).preprocessedHeight > 0 → 2 ^ k = (sys.circuits[ci]'hciLt).preprocessedHeight) ∧
          st1.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP0, hT50, hFri0, hncLe, hC0⟩ hrun0
  have ⟨a7, hcA3Le, la7⟩ := codeAt_peel_p2 hcG123 (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitAssertLeImm, emitAssertLtImm, emitAssertLeAddr, emitSetReg]) (nx := 52) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨a6, hcA3St9, la6⟩ := codeAt_peel_p2 a7 la7 (nx := 47) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨a5, hcA3Add, la5⟩ := codeAt_peel_p2 a6 la6 (nx := 46) (ny := 1) rfl
  have ⟨a4, hcA3Ld8, la4⟩ := codeAt_peel_p2 a5 la5 (nx := 43) (ny := 3) (emitLoadAbs_len _)
  have ⟨a3, hcA3Mv2, la3⟩ := codeAt_peel_p2 a4 la4 (nx := 42) (ny := 1) rfl
  have ⟨a2, hcA3LdLb, la2⟩ := codeAt_peel_p2 a3 la3 (nx := 39) (ny := 3) (emitLoadAbs_len _)
  have ⟨a1, hcA2Le, la1⟩ := codeAt_peel_p2 a2 la2 (nx := 21) (ny := 18) (emitAssertLeAddr_length _ _ _)
  have ⟨a0, hcA1Le, la0⟩ := codeAt_peel_p2 a1 la1 (nx := 6) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨hcARd, hcASt8, _⟩ := codeAt_peel_p2 a0 la0 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨b11, hcPBne, lb11⟩ := codeAt_peel_p2 hcG4Prep (by simp [emitLoadCm, emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitAssertLeImm, emitAssertLtImm, emitBeqImm, emitSetReg]) (nx := 60) (ny := 1) rfl
  have ⟨b10, hcPLd8, lb10⟩ := codeAt_peel_p2 b11 lb11 (nx := 57) (ny := 3) (emitLoadAbs_len _)
  have ⟨b9, hcPMv2, lb9⟩ := codeAt_peel_p2 b10 lb10 (nx := 56) (ny := 1) rfl
  have ⟨b8, hcPCmLog, lb8⟩ := codeAt_peel_p2 b9 lb9 (nx := 50) (ny := 6) (emitLoadCm_len_p2 _ _ _)
  have ⟨b7, hcPBeq0, lb7⟩ := codeAt_peel_p2 b8 lb8 (nx := 46) (ny := 4) (emitBeqImm_len _ _)
  have ⟨b6, hcPCmPh, lb6⟩ := codeAt_peel_p2 b7 lb7 (nx := 40) (ny := 6) (emitLoadCm_len_p2 _ _ _)
  have ⟨b5, hcQLe, lb5⟩ := codeAt_peel_p2 b6 lb6 (nx := 25) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨b4, hcQSt9, lb4⟩ := codeAt_peel_p2 b5 lb5 (nx := 20) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨b3, hcQAdd, lb3⟩ := codeAt_peel_p2 b4 lb4 (nx := 19) (ny := 1) rfl
  have ⟨b2, hcQLd9, lb2⟩ := codeAt_peel_p2 b3 lb3 (nx := 16) (ny := 3) (emitLoadAbs_len _)
  have ⟨b1, hcQMv2, lb1⟩ := codeAt_peel_p2 b2 lb2 (nx := 15) (ny := 1) rfl
  have ⟨b0, hcQLdRet, lb0⟩ := codeAt_peel_p2 b1 lb1 (nx := 12) (ny := 3) (emitLoadAbs_len _)
  have ⟨b0b, hcQJal, lb0b⟩ := codeAt_peel_p2 b0 lb0 (nx := 11) (ny := 1) rfl
  have ⟨hcQCmQd, hcQStA0, _⟩ := codeAt_peel_p2 b0b lb0b (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  clear hcG123 hcG4Prep a7 la7 a6 la6 a5 la5 a4 la4 a3 la3 a2 la2 a1 la1 a0 la0
    b11 lb11 b10 lb10 b9 lb9 b8 lb8 b7 lb7 b6 lb6 b5 lb5 b4 lb4 b3 lb3 b2 lb2 b1 lb1 b0 lb0 b0b lb0b
  obtain ⟨hFriLb, hFriLfp, _, _, _, _, _, _, _, hFriLbLe, hFriLfpLe, _⟩ := hFri0
  -- 1. Read `k` -> `t[8]`, assert `k ≤ 32`, `lfp ≤ k`, `k + lb ≤ 32`:
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, ⟨kv, hqa0⟩, hruna0⟩ := exec_readWitScalar_ex (codeAt_head hcARd) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcASt8 fa0 sta0 hpca0 trivial hruna0
  have hma1 : sta1.mem = memWrite st0.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed kv) := by rw [hqa1, hqa0]
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, ⟨hkLe32', hFra2⟩, hruna2⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcA1Le fa1 sta1 hpca1 trivial hruna1
  set k := kv.toNat
  have hkLe32 : k ≤ 32 := by rw [hma1, memWrite_same] at hkLe32'; exact hkLe32'
  have hkvEq : kv = Goldilocks.ofNat k := (gl_ofNat_toNat kv).symm
  have hT8_2 : sta2.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_same, hkvEq]
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨hlfpLeK', hFra3⟩, hruna3⟩ :=
    exec_emitAssertLeAddr hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcA2Le fa2 sta2 hpca2
      (by show (sta2.mem (Hop3ProdRam.t 8)).c0.toNat + 1 < 2 ^ 32
          rw [hT8_2]; dsimp only [GoldilocksExt5.embed]; rw [gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega))]; omega) hruna2
  have hLfpLeK : sys.fri.logFinalPolyLen ≤ k := by
    have hLfpMem : sta2.mem Hop3ProdRam.pLfp = GoldilocksExt5.embed (Goldilocks.ofNat sys.fri.logFinalPolyLen) := by
      rw [hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_ne (by decide), hFriLfp]
    rw [hLfpMem, hT8_2] at hlfpLeK'
    dsimp only [GoldilocksExt5.embed] at hlfpLeK'
    rw [gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega)), gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega))] at hlfpLeK'
    exact hlfpLeK'
  have hLbMem3 : sta3.mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat sys.fri.logBlowup) := by
    rw [hFra3 _ ⟨by decide, by decide⟩, hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_ne (by decide), hFriLb]
  have hT8_3 : sta3.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hFra3 _ ⟨by decide, by decide⟩, hT8_2]
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcA3LdLb fa3 sta3 hpca3 trivial hruna3
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcA3Mv2) fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcA3Ld8 fa5 sta5 hpca5 trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ := exec_addR 2 (by decide) (codeAt_head hcA3Add) fa6 sta6 hpca6 trivial hruna6
  obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, hqa8, hruna8⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcA3St9 fa7 sta7 hpca7 trivial hruna7
  have hma8 : sta8.mem = memWrite sta3.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed (Goldilocks.ofNat (k + sys.fri.logBlowup))) := by
    rw [hqa8, hqa7, hqa6, hqa5, hqa4]; simp [VmState.setReg, VmState.getReg, hLbMem3, hT8_3, GoldilocksExt5.embed, gl_add_ofNat_eq]
  obtain ⟨fa9, sta9, hfa9, hsa9, hpca9, ⟨hklbLe32', hFra9⟩, hruna9⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcA3Le fa8 sta8 hpca8 trivial hruna8
  have hklbLe32 : k + sys.fri.logBlowup ≤ 32 := by
    rw [hma8, memWrite_same] at hklbLe32'
    dsimp only [GoldilocksExt5.embed] at hklbLe32'
    rw [gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega))] at hklbLe32'
    exact hklbLe32'
  have hAppA9 : ∀ a, (a = 42 ∨ StdRam.APP_BASE ≤ a) → a ≠ Hop3ProdRam.t 8 → a ≠ Hop3ProdRam.t 9 → sta9.mem a = st0.mem a :=
    fun a ha h8 h9 => by
      rw [hFra9 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hma8, memWrite_ne h9,
          hFra3 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hFra2 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hma1, memWrite_ne h8]
  have hSP9 : sta9.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_ne (by decide),
        hFra3 _ ⟨by decide, by decide⟩, hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_ne (by decide), hSP0]
  -- 2. Guard 4 (`k + lb + log2(qd) <= 32`) & `prep_h` check:
  have hT5_9 : (sta9.mem (Hop3ProdRam.t 5)).c0.toNat = ci := by
    rw [hAppA9 _ (by decide) (by decide) (by decide), hT50]
    exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega))
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨_, _, hr0b0, hmb0, _, _⟩, hrunb0⟩ :=
    exec_emitLoadCm (lt_ord_p2 (by decide)) hcQCmQd fa9 sta9 hpca9
      (by show 16 * (sta9.mem (Hop3ProdRam.t 5)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.QD) < Goldilocks.order
          rw [hT5_9]; exact lt_ord_p2 (by unfold Hop3ProdRam.circMeta CmOff.QD Hop3ProdRam.maxCirc at *; omega)) hruna9
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcQStA0 fb0 stb0 hpcb0 trivial hrunb0
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ :=
    exec_jal (pc := pc + 120) (target := pcs.log2Pow2Pc) (by clear * - hSubs; have := hSubs.log2Ord; omega) (codeAt_head hcQJal) fb1 stb1 hpcb1 trivial hrunb1
  have hQdMem : sta9.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.QD) =
      GoldilocksExt5.embed (Goldilocks.ofNat (sys.circuits[ci]'hciLt).quotientDegree) := by
    rw [hAppA9 _ (by unfold Hop3ProdRam.circMeta CmOff.QD StdRam.APP_BASE; omega)
        (by unfold Hop3ProdRam.circMeta CmOff.QD Hop3ProdRam.t Hop3ProdRam.tBase; omega)
        (by unfold Hop3ProdRam.circMeta CmOff.QD Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
    exact hC0.cm_qd
  have hmb2 : stb2.r3 = Goldilocks.ofNat (pc + 121) ∧
      stb2.mem = memWrite sta9.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (sys.circuits[ci]'hciLt).quotientDegree)) := by
    rw [hqb2, hqb1, hr0b0, hmb0, hT5_9,
        show 16 * ci + (Hop3ProdRam.circMeta + CmOff.QD) = Hop3ProdRam.circMeta + 16 * ci + CmOff.QD by omega, hQdMem]; exact ⟨rfl, rfl⟩
  obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, ⟨logQd, hlogQdLt, hQdPow, hRet3, hSPb3, hFrb3⟩, hrunb3⟩ :=
    exec_subH3Log2Pow2 hSubs.failTrap (by clear * - hpcOrd; omega) hSubs.log2Ord hSubs.cLog2Pow2 fb2 stb2 hpcb2
      ⟨hmb2.1, sp, by rw [hmb2.2, memWrite_ne (by decide), hSP9], hspLo, hspHi⟩ hrunb2
  have hLogQdEq : logQd = Nat.log2 (sys.circuits[ci]'hciLt).quotientDegree := by
    rw [hmb2.2, memWrite_same] at hQdPow
    dsimp only [GoldilocksExt5.embed] at hQdPow
    rw [gl_toNat_ofNat_of_lt (lt_ord_p2 (by have := hC0.qd_mul5_le; unfold Hop3ProdRam.maxWidth at this; omega))] at hQdPow
    rw [hQdPow, Nat.log2_two_pow]
  have hT9_3 : stb3.mem (Hop3ProdRam.t 9) = GoldilocksExt5.embed (Goldilocks.ofNat (k + sys.fri.logBlowup)) := by
    rw [hFrb3 _ ⟨by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Ram.CALL_STACK_BASE; omega, by decide, by decide⟩,
        hmb2.2, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_same]
  obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, hqb4, hrunb4⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcQLdRet fb3 stb3 hpcb3 trivial hrunb3
  obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, hqb5, hrunb5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcQMv2) fb4 stb4 hpcb4 trivial hrunb4
  obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, hqb6, hrunb6⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcQLd9 fb5 stb5 hpcb5 trivial hrunb5
  obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, hqb7, hrunb7⟩ := exec_addR 2 (by decide) (codeAt_head hcQAdd) fb6 stb6 hpcb6 trivial hrunb6
  obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8, hqb8, hrunb8⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcQSt9 fb7 stb7 hpcb7 trivial hrunb7
  have hmb8 : stb8.mem = memWrite stb3.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed (Goldilocks.ofNat (k + sys.fri.logBlowup + logQd))) := by
    rw [hqb8, hqb7, hqb6, hqb5, hqb4]; simp [VmState.setReg, VmState.getReg, hRet3, hT9_3, GoldilocksExt5.embed, gl_add_ofNat_eq]
  obtain ⟨fb9, stb9, hfb9, hsb9, hpcb9, ⟨hklbqLe32', hFrb9⟩, hrunb9⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcQLe fb8 stb8 hpcb8 trivial hrunb8
  have hklbqLe32 : k + sys.fri.logBlowup + Nat.log2 (sys.circuits[ci]'hciLt).quotientDegree ≤ 32 := by
    rw [hmb8, memWrite_same] at hklbqLe32'
    dsimp only [GoldilocksExt5.embed] at hklbqLe32'
    rw [gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega)), hLogQdEq] at hklbqLe32'
    exact hklbqLe32'
  have hAppB9 : MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9) st0.mem stb9.mem :=
    fun a ⟨ha, h8, h9⟩ => by
      rw [hFrb9 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hmb8, memWrite_ne h9,
          hFrb3 a ⟨by unfold Ram.SP StdRam.APP_BASE at *; omega,
            by unfold Ram.CALL_STACK_BASE StdRam.APP_BASE at *; omega,
            by unfold StdRam.S0 StdRam.APP_BASE at *; omega,
            by unfold Ram.RET0 StdRam.APP_BASE at *; omega⟩,
          hmb2.2, memWrite_ne (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega), hAppA9 a ha h8 h9]
  have hSPb9 : stb9.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hFrb9 _ ⟨by decide, by decide⟩, hmb8, memWrite_ne (by decide), hSPb3, hmb2.2, memWrite_ne (by decide), hSP9]
  have hB2b9 : stb9.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hFrb9 _ ⟨by decide, by decide⟩, hmb8, memWrite_ne (by decide),
        hFrb3 _ ⟨by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE; omega, by decide, by decide⟩,
        hmb2.2, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_ne (by decide),
        hFra3 _ ⟨by decide, by decide⟩, hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_ne (by decide)]
  have hT8_b9 : stb9.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hFrb9 _ ⟨by decide, by decide⟩, hmb8, memWrite_ne (by decide),
        hFrb3 _ ⟨by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Ram.CALL_STACK_BASE; omega, by decide, by decide⟩,
        hmb2.2, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_ne (by decide), hT8_3]
  -- 3. Preprocessed-height check (`pc + 149 .. pc + 170`):
  have hT5_b9 : (stb9.mem (Hop3ProdRam.t 5)).c0.toNat = ci := by
    rw [hAppB9 _ ⟨by decide, by decide, by decide⟩, hT50]
    exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega))
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, ⟨_, _, hr0p0, hmp0, _, _⟩, hrunp0⟩ :=
    exec_emitLoadCm (lt_ord_p2 (by decide)) hcPCmPh fb9 stb9 hpcb9
      (by show 16 * (stb9.mem (Hop3ProdRam.t 5)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.PREP_H) < Goldilocks.order
          rw [hT5_b9]; exact lt_ord_p2 (by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.maxCirc at *; omega)) hrunb9
  obtain ⟨fp1, stp1, hfp1, hsp1, hrunp1, hbrPh⟩ :=
    exec_emitBeqImm_split (pc := pc + 155) (val := 0) (target := pc + 170) (by clear * - hpcOrd; omega) hcPBeq0 hpcp0 hrunp0
  have hPhMem9 : stb9.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) =
      GoldilocksExt5.embed (Goldilocks.ofNat (sys.circuits[ci]'hciLt).preprocessedHeight) := by
    rw [hAppB9 _ ⟨by unfold Hop3ProdRam.circMeta CmOff.PREP_H StdRam.APP_BASE; omega,
        by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega,
        by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hC0.cm_prepH
  rcases hbrPh with ⟨hphEq0, hstp1⟩ | ⟨_, hstp1⟩
  · have hmp1 : stp1.mem = stb9.mem := by rw [hstp1, hmp0]
    refine ⟨fp1, stp1,
      by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfb9 hfp0 hfp1; omega,
      by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsp0 hsp1; omega,
      by rw [hstp1], ⟨k, hkLe32, hLfpLeK, hklbLe32, hklbqLe32, ?_,
        by rw [hmp1, hT8_b9], by rw [hmp1, hSPb9], by rw [hmp1, hB2b9],
        fun a ha => by rw [hmp1, hAppB9 a ha]⟩, hrunp1⟩
    intro hPos
    rw [hr0p0, hT5_b9, show 16 * ci + (Hop3ProdRam.circMeta + CmOff.PREP_H) = Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H by omega, hPhMem9] at hphEq0
    rcases hC0.prep_spec with ⟨h0, _, _, _, _⟩ | ⟨pLH, _, _, hPow, _, hLe32, _, _, _, _⟩
    · omega
    · have hlt : 2 ^ pLH < Goldilocks.order := by
        have : 2 ^ pLH ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [gl_order_val]; omega
      have hZero := gl_ofNat_inj_of_lt (by rw [hPow]; exact hlt) (lt_ord_p2 (by decide)) hphEq0
      have hPos2 : 0 < 2 ^ pLH := Nat.pos_of_ne_zero (by positivity)
      omega
  · have hmp1 : stp1.mem = stb9.mem := by rw [hstp1, hmp0]
    obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, ⟨_, _, hr0p2, hmp2, _, _⟩, hrunp2⟩ :=
      exec_emitLoadCm (lt_ord_p2 (by decide)) hcPCmLog fp1 stp1 (by rw [hstp1])
        (by show 16 * (stp1.mem (Hop3ProdRam.t 5)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.PREP_LOG_H) < Goldilocks.order
            rw [hmp1, hT5_b9]; exact lt_ord_p2 (by unfold Hop3ProdRam.circMeta CmOff.PREP_LOG_H Hop3ProdRam.maxCirc at *; omega)) hrunp1
    obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, hqp3, hrunp3⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcPMv2) fp2 stp2 hpcp2 trivial hrunp2
    obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, hqp4, hrunp4⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcPLd8 fp3 stp3 hpcp3 trivial hrunp3
    obtain ⟨fp5, stp5, hfp5, hsp5, hrunp5, hbrEq⟩ :=
      exec_bne_split (rs := 2) (target := pcs.failPc) (by decide) hSubs.failTrap.lt_order (codeAt_head hcPBne) hpcp4 hrunp4
    rcases hbrEq with ⟨_, hstp5⟩ | ⟨hkEqPlh, hstp5⟩
    · exact absurd hrunp5 (hSubs.failTrap.never_accepts (by rw [hstp5]))
    · have hmp5 : stp5.mem = stb9.mem := by simp only [hstp5, hqp4, hqp3, hmp2, hmp1, VmState.setReg]
      refine ⟨fp5, stp5,
        by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfb9 hfp0 hfp1 hfp2 hfp3 hfp4 hfp5; omega,
        by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsp0 hsp1 hsp2 hsp3 hsp4 hsp5; omega,
        by rw [hstp5], ⟨k, hkLe32, hLfpLeK, hklbLe32, hklbqLe32, ?_,
          by rw [hmp5, hT8_b9], by rw [hmp5, hSPb9], by rw [hmp5, hB2b9],
          fun a ha => by rw [hmp5, hAppB9 a ha]⟩, hrunp5⟩
      intro hPos
      rcases hC0.prep_spec with ⟨h0, _, _, _, _⟩ | ⟨pLH, _, _, hPow, _, hLe32, _, _, _, hPlhMem⟩
      · omega
      · have hPlh9 : stb9.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat pLH) := by
          rw [hAppB9 _ ⟨by unfold Hop3ProdRam.circMeta CmOff.PREP_LOG_H StdRam.APP_BASE; omega,
              by unfold Hop3ProdRam.circMeta CmOff.PREP_LOG_H Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.circMeta CmOff.PREP_LOG_H Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
          exact hPlhMem
        rw [hqp4, hqp3] at hkEqPlh
        simp only [VmState.getReg, VmState.setReg, hr0p2, hmp2, hmp1, hT5_b9,
          show 16 * ci + (Hop3ProdRam.circMeta + CmOff.PREP_LOG_H) = Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H by omega,
          hPlh9, hT8_b9, GoldilocksExt5.embed] at hkEqPlh
        have hkEq : k = pLH := gl_ofNat_inj_of_lt (lt_ord_p2 (by omega)) (lt_ord_p2 (by omega)) hkEqPlh
        rw [hkEq, hPow]

/-- **Certified `p2_ld_loop` (`214` instrs):**
Reads `log_degrees[0..n_act]` for active circuits, enforcing all 4 P0/P1 soundness guards
(`k ≤ 32`, `lfp ≤ k`, `k + lb ≤ 32`, `k + lb + Nat.log2 c.quotientDegree ≤ 32`) and
preprocessed height equality (`prep_h > 0 → 2^k = prep_h`)! -/
theorem exec_emitP2LdLoop {pc s sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {active : Array Bool}
    (hpcOrd : pc + 214 < Goldilocks.order)
    (hsLt : s < 8)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hActSz : active.size = sys.circuits.size)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2LdLoop pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 214)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc)) ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        (∀ ci (hci : ci < sys.circuits.size),
          st.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci) =
            GoldilocksExt5.embed (Goldilocks.ofNat (if active[ci]'(by omega) then 1 else 0))))
      (fun st0 st1 =>
        ∃ logDegs : Array Nat,
          P2LogDegsOk sys active logDegs ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          (∀ pos (hp : pos < logDegs.size),
            st1.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
              GoldilocksExt5.embed (Goldilocks.ofNat (logDegs[pos]'hp))) ∧
          MemAgreeOn (fun a =>
            (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧
            a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7 ∧
            a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
            ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧
               a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices active).length)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hT3, hP1, hActMem⟩ hrun0
  have hlen := emitP2LdLoop_length pc pcs
  unfold emitP2LdLoop at hcode hlen; dsimp only at hcode hlen
  have ⟨p5, hcNxt, l5⟩ := codeAt_peel_p2 hcode hlen (nx := 204) (ny := 10) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨p4, hcStore, l4⟩ := codeAt_peel_p2 p5 l5 (nx := 170) (ny := 34) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg])
  have ⟨p3, hcG4Prep, l3⟩ := codeAt_peel_p2 p4 l4 (nx := 109) (ny := 61) (by simp [emitLoadCm, emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitAssertLeImm, emitAssertLtImm, emitBeqImm, emitSetReg])
  have ⟨p2, hcG123, l2⟩ := codeAt_peel_p2 p3 l3 (nx := 42) (ny := 67) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitAssertLeImm, emitAssertLtImm, emitAssertLeAddr, emitSetReg])
  have ⟨p1, hcChk, l1⟩ := codeAt_peel_p2 p2 l2 (nx := 19) (ny := 23) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitLoadIdx, emitBeqImm, emitSetReg])
  have ⟨hcInit, hcGuard, _⟩ := codeAt_peel_p2 p1 l1 (nx := 11) (ny := 8) (by simp [emitLoadAbs, emitSetReg])
  clear hcode hlen p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hncLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc := hP1.ncirc_le
  -- Init `t[5] = 0, t[6] = 0` (`11`):
  have ⟨in1, hcInSt6, lin1⟩ := codeAt_peel_p2 hcInit (by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcInM0, hcInSt5, _⟩ := codeAt_peel_p2 in1 lin1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, hqi0, hruni0⟩ := exec_moviNat 0 (codeAt_head hcInM0) fuel st0 hpc trivial hrun0
  obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, hqi1, hruni1⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcInSt5 fi0 sti0 hpci0 trivial hruni0
  obtain ⟨fi2, sti2, hfi2, hsi2, hpci2, hqi2, hruni2⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcInSt6 fi1 sti1 hpci1 trivial hruni1
  have hmi2 : sti2.mem = memWrite (memWrite st0.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hqi2, hqi1, hqi0]
  -- Peel loop sub-blocks:
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2 hcGuard (by simp [emitLoadAbs, emitSetReg]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd5, lg1⟩ := codeAt_peel_p2 g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLdNC, hcGMv2, _⟩ := codeAt_peel_p2 g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨c4, hcCBeq, lc4⟩ := codeAt_peel_p2 hcChk (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitLoadIdx, emitBeqImm, emitSetReg]) (nx := 19) (ny := 4) (emitBeqImm_len _ _)
  have ⟨c3, hcCLdI, lc3⟩ := codeAt_peel_p2 c4 lc4 (nx := 13) (ny := 6) (emitLoadIdx_len_p2 _ _)
  have ⟨c2, hcCSt7, lc2⟩ := codeAt_peel_p2 c3 lc3 (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨c1, hcCAdd, lc1⟩ := codeAt_peel_p2 c2 lc2 (nx := 7) (ny := 1) rfl
  have ⟨c0, hcCLd5, lc0⟩ := codeAt_peel_p2 c1 lc1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcCLd3, hcCMv2, _⟩ := codeAt_peel_p2 c0 lc0 (nx := 3) (ny := 1) rfl
  have ⟨s6, hcSSt6, ls6⟩ := codeAt_peel_p2 hcStore (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg]) (nx := 29) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨s5, hcSAdd6, ls5⟩ := codeAt_peel_p2 s6 ls6 (nx := 28) (ny := 1) rfl
  have ⟨s4, hcSLd6b, ls4⟩ := codeAt_peel_p2 s5 ls5 (nx := 25) (ny := 3) (emitLoadAbs_len _)
  have ⟨s3, hcSStIdx, ls3⟩ := codeAt_peel_p2 s4 ls4 (nx := 13) (ny := 12) (emitStoreR0IdxFrom_len_p2 _ _ _)
  have ⟨s2, hcSSt7, ls2⟩ := codeAt_peel_p2 s3 ls3 (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨s1, hcSAdd, ls1⟩ := codeAt_peel_p2 s2 ls2 (nx := 7) (ny := 1) rfl
  have ⟨s0, hcSLd6a, ls0⟩ := codeAt_peel_p2 s1 ls1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcSLd3, hcSMv2, _⟩ := codeAt_peel_p2 s0 ls0 (nx := 3) (ny := 1) rfl
  have ⟨n2, hcNJmp, ln2⟩ := codeAt_peel_p2 hcNxt (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 9) (ny := 1) rfl
  have ⟨n1, hcNSt5, ln1⟩ := codeAt_peel_p2 n2 ln2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcNLd5, hcNAdd, _⟩ := codeAt_peel_p2 n1 ln1 (nx := 3) (ny := 1) rfl
  clear hcInit hcGuard hcChk hcStore hcNxt in1 lin1 g2 lg2 g1 lg1 c4 lc4 c3 lc3 c2 lc2 c1 lc1 c0 lc0
    s6 ls6 s5 ls5 s4 ls4 s3 ls3 s2 ls2 s1 ls1 s0 ls0 n2 ln2 n1 ln1
  let LdFrame : Nat → Prop := fun a =>
    (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧
    a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7 ∧
    a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
    ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧
       a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices active).length)
  let actPref (ci : Nat) : List Nat := (List.range ci).filter fun j => active.getD j false
  have hRangeSplit : ∀ ci ≤ sys.circuits.size,
      List.range sys.circuits.size = List.range ci ++ List.range' ci (sys.circuits.size - ci) := fun ci hci => by
    rw [List.range_eq_range', List.range_eq_range']
    conv => lhs; rw [show sys.circuits.size = ci + (sys.circuits.size - ci) by omega]
    simpa only [Nat.zero_add, Nat.one_mul] using (List.range'_append (s := 0) (m := ci) (n := sys.circuits.size - ci) (step := 1)).symm
  have hActPrefLenLe : ∀ ci ≤ sys.circuits.size, (actPref ci).length ≤ (activeIndices active).length := fun ci hci => by
    have hsplit : activeIndices active = actPref ci ++ ((List.range' ci (sys.circuits.size - ci)).filter fun j => active.getD j false) := by
      unfold activeIndices actPref
      rw [hActSz, hRangeSplit ci hci, List.filter_append]
    rw [hsplit, List.length_append]; omega
  have hActPrefGet : ∀ ci (hci : ci ≤ sys.circuits.size) pos (hp : pos < (actPref ci).length),
      (actPref ci)[pos]'hp = (activeIndices active)[pos]'(by have := hActPrefLenLe ci hci; omega) := fun ci hci pos hp => by
    have hsplit : activeIndices active = actPref ci ++ ((List.range' ci (sys.circuits.size - ci)).filter fun j => active.getD j false) := by
      unfold activeIndices actPref
      rw [hActSz, hRangeSplit ci hci, List.filter_append]
    simp only [hsplit]
    exact (List.getElem_append_left hp).symm
  have hActPrefSucc : ∀ ci (hci : ci < sys.circuits.size),
      actPref (ci + 1) = if active[ci]'(by omega) then actPref ci ++ [ci] else actPref ci := fun ci hci => by
    unfold actPref; rw [List.range_succ, List.filter_append]
    have hgetD : active.getD ci false = active[ci]'(by omega) := by simp [Array.getD, hActSz, hci]
    simp only [List.filter_cons, List.filter_nil, hgetD]
    cases hb : active[ci]'(by omega) <;> simp
  let LInv : VmState → Prop := fun st =>
    ∃ (ci : Nat) (lds : Array Nat) (_hci : ci ≤ sys.circuits.size) (_hldsSz : lds.size = (actPref ci).length),
      (∀ pos (hp : pos < lds.size) (hpa : pos < (activeIndices active).length),
        let cj := (activeIndices active)[pos]'hpa
        ∃ (hcj : cj < sys.circuits.size),
          let k := lds[pos]'hp
          let c := sys.circuits[cj]'hcj
          k ≤ 32 ∧ sys.fri.logFinalPolyLen ≤ k ∧ k + sys.fri.logBlowup ≤ 32 ∧
          k + sys.fri.logBlowup + Nat.log2 c.quotientDegree ≤ 32 ∧
          (c.preprocessedHeight > 0 → 2 ^ k = c.preprocessedHeight)) ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
      st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat lds.size) ∧
      (∀ pos (hp : pos < lds.size),
        st.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
          GoldilocksExt5.embed (Goldilocks.ofNat (lds[pos]'hp))) ∧
      MemAgreeOn LdFrame st0.mem st.mem
  let LDone : VmState → Prop := fun st =>
    ∃ lds : Array Nat,
      P2LogDegsOk sys active lds ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      (∀ pos (hp : pos < lds.size),
        st.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
          GoldilocksExt5.embed (Goldilocks.ofNat (lds[pos]'hp))) ∧
      MemAgreeOn LdFrame st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 11 → LInv st → runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 214 ∧ LDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 11 ∧ LInv st' ∧
        (∀ sEnd, LDone sEnd → LDone sEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨ci, lds, hciLe, hldsSz, hldsOk, hSPL, hB2L, hT5L, hT6L, hLdMem, hFrL⟩ hrunL
    have hNC : st.mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size) := by
      rw [hFrL _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.nCirc Hop3ProdRam.hdrLogDeg; omega⟩, hP1.mem_nCirc]
    obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLdNC f st hpcL trivial hrunL
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) fg0 stg0 hpcg0 trivial hrung0
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLd5 fg1 stg1 hpcg1 trivial hrung1
    have hsg2Eq : stg2.r0 = Goldilocks.ofNat ci ∧ stg2.r2 = Goldilocks.ofNat sys.circuits.size ∧ stg2.mem = st.mem := by
      rw [hqg2, hqg1, hqg0]; simp [VmState.setReg, hT5L, hNC, GoldilocksExt5.embed]
    obtain ⟨fg3, stg3, hfg3, hsg3, hrung3, hbrG⟩ :=
      exec_beq_split (rs := 2) (target := pc + 214) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpcg2 hrung2
    rcases hbrG with ⟨hEqNC, hstg3⟩ | ⟨hNeNC, hstg3⟩
    · simp only [VmState.getReg, hsg2Eq.1, hsg2Eq.2.1] at hEqNC
      have hciEq : ci = sys.circuits.size :=
        gl_ofNat_inj_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega))
          (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at hncLe; omega)) hEqNC
      subst hciEq
      have hmg3 : stg3.mem = st.mem := by rw [hstg3, hsg2Eq.2.2]
      have hszEq : lds.size = (activeIndices active).length := by
        rw [hldsSz]; unfold actPref activeIndices; rw [hActSz]
      exact Or.inl ⟨fg3, stg3, by clear * - hfg0 hfg1 hfg2 hfg3; omega, by clear * - hsg0 hsg1 hsg2 hsg3; omega,
        by rw [hstg3], ⟨lds, ⟨hszEq, hldsOk⟩, by rw [hmg3, hSPL], by rw [hmg3, hB2L],
          fun pos hp => by rw [hmg3]; exact hLdMem pos hp, fun a ha => by rw [hmg3, hFrL a ha]⟩, hrung3⟩
    · simp only [VmState.getReg, hsg2Eq.1, hsg2Eq.2.1] at hNeNC
      have hciLt : ci < sys.circuits.size := by
        by_contra hge
        have hEq : ci = sys.circuits.size := by omega
        exact hNeNC (by rw [hEq])
      have hmg3 : stg3.mem = st.mem := by rw [hstg3, hsg2Eq.2.2]
      have hT3L : st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc)) := by
        rw [hFrL _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega⟩, hT3]
      obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, hqc0, hrunc0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcCLd3 fg3 stg3 (by rw [hstg3]) trivial hrung3
      obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, hqc1, hrunc1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcCMv2) fc0 stc0 hpcc0 trivial hrunc0
      obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcCLd5 fc1 stc1 hpcc1 trivial hrunc1
      obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, hqc3, hrunc3⟩ := exec_addR 2 (by decide) (codeAt_head hcCAdd) fc2 stc2 hpcc2 trivial hrunc2
      obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, hqc4, hrunc4⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcCSt7 fc3 stc3 hpcc3 trivial hrunc3
      have hmc4 : stc4.mem = memWrite st.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc + ci))) := by
        rw [hqc4, hqc3, hqc2, hqc1, hqc0, hmg3]
        simp [VmState.setReg, VmState.getReg, hT3L, hT5L, GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm]
      have hT7ToNat : (stc4.mem (Hop3ProdRam.t 7)).c0.toNat = s * Hop3ProdRam.maxCirc + ci := by
        rw [hmc4, memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at *; omega))
      obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, _, hr0c5, hmc5, _, _⟩, hrunc5⟩ :=
        exec_emitLoadIdx (lt_ord_p2 (by decide)) hcCLdI fc4 stc4 hpcc4
          (by show (stc4.mem (Hop3ProdRam.t 7)).c0.toNat + Hop3ProdRam.hdrActive < Goldilocks.order
              rw [hT7ToNat]; exact lt_ord_p2 (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)) hrunc4
      have hActVal : stc5.r0 = Goldilocks.ofNat (if active[ci]'(by omega) then 1 else 0) := by
        rw [hr0c5, hT7ToNat, show s * Hop3ProdRam.maxCirc + ci + Hop3ProdRam.hdrActive = Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci by omega,
            hmc4, memWrite_ne (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            hFrL _ ⟨by unfold Hop3ProdRam.hdrActive StdRam.APP_BASE; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc at *; omega⟩, hActMem ci hciLt]; rfl
      obtain ⟨fc6, stc6, hfc6, hsc6, hrunc6, hbrAct⟩ :=
        exec_emitBeqImm_split (pc := pc + 38) (val := 0) (target := pc + 204) (by clear * - hpcOrd; omega) hcCBeq hpcc5 hrunc5
      -- Both active (`pc + 42 .. pc + 204`) and inactive (`pc + 204`) converge at `pc + 204`:
      have hAtNxt : ∃ (lds' : Array Nat) (fN : Nat) (stN : VmState),
          fN ≤ fc6 ∧ stc6.step ≤ stN.step ∧ stN.pc = pc + 204 ∧
          lds'.size = (actPref (ci + 1)).length ∧
          (∀ pos (hp : pos < lds'.size) (hpa : pos < (activeIndices active).length),
            let cj := (activeIndices active)[pos]'hpa
            ∃ (hcj : cj < sys.circuits.size),
              let k := lds'[pos]'hp
              let c := sys.circuits[cj]'hcj
              k ≤ 32 ∧ sys.fri.logFinalPolyLen ≤ k ∧ k + sys.fri.logBlowup ≤ 32 ∧
              k + sys.fri.logBlowup + Nat.log2 c.quotientDegree ≤ 32 ∧
              (c.preprocessedHeight > 0 → 2 ^ k = c.preprocessedHeight)) ∧
          stN.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          stN.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          stN.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
          stN.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat lds'.size) ∧
          (∀ pos (hp : pos < lds'.size),
            stN.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
              GoldilocksExt5.embed (Goldilocks.ofNat (lds'[pos]'hp))) ∧
          MemAgreeOn LdFrame st0.mem stN.mem ∧
          runMicroVmFuel prog pubIo memSize tape fN stN = some true := by
        rcases hbrAct with ⟨hEq0, hstc6⟩ | ⟨hNe0, hstc6⟩
        · -- Inactive (`active[ci] = false`): skip directly to `pc + 204`!
          rw [hActVal] at hEq0
          have hActF : active[ci]'(by omega) = false := by
            cases hb : active[ci]'(by omega)
            · rfl
            · rw [hb] at hEq0; exact absurd (gl_ofNat_inj_of_lt (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hEq0) (by decide)
          have hmc6 : stc6.mem = stc4.mem := by rw [hstc6, hmc5]
          refine ⟨lds, fc6, stc6, le_refl _, le_refl _, by rw [hstc6],
            by rw [hActPrefSucc ci hciLt, hActF]; exact hldsSz, hldsOk,
            by rw [hmc6, hmc4, memWrite_ne (by decide), hSPL],
            by rw [hmc6, hmc4, memWrite_ne (by decide), hB2L],
            by rw [hmc6, hmc4, memWrite_ne (by decide), hT5L],
            by rw [hmc6, hmc4, memWrite_ne (by decide), hT6L],
            fun pos hp => by rw [hmc6, hmc4, memWrite_ne (by unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hLdMem pos hp,
            fun a ha => by rw [hmc6, hmc4, memWrite_ne ha.2.2.2.1, hFrL a ha], hrunc6⟩
        · -- Active (`active[ci] = true`): read `k`, check all 4 P0/P1 guards + prep_h, store `hdrLogDeg`!
          rw [hActVal] at hNe0
          have hActT : active[ci]'(by omega) = true := by
            cases hb : active[ci]'(by omega)
            · rw [hb] at hNe0; exact absurd rfl hNe0
            · rfl
          have hmc6 : stc6.mem = stc4.mem := by rw [hstc6, hmc5]
          have hAgC6 : MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a < Hop3ProdRam.tBase) st0.mem stc6.mem :=
            fun a ⟨ha1, ha2⟩ => by
              rw [hmc6, hmc4, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega),
                  hFrL a ⟨ha1, by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                    by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                    by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                    by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                    by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                    by unfold Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg at *; omega⟩]
          have hFriC6 : Hop3FriRamInv stc6.mem sys.fri := by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hrest⟩ := hP1.fri_ok
            exact ⟨by rw [hAgC6 _ ⟨by decide, by decide⟩, h1], by rw [hAgC6 _ ⟨by decide, by decide⟩, h2],
              by rw [hAgC6 _ ⟨by decide, by decide⟩, h3], by rw [hAgC6 _ ⟨by decide, by decide⟩, h4],
              by rw [hAgC6 _ ⟨by decide, by decide⟩, h5], by rw [hAgC6 _ ⟨by decide, by decide⟩, h6],
              by rw [hAgC6 _ ⟨by decide, by decide⟩, h7], by rw [hAgC6 _ ⟨by decide, by decide⟩, h8], hrest⟩
          have hC6 : Hop3CircuitRamInv stc6.mem sys.fri ci (sys.circuits[ci]'hciLt)
              (sys.preprocessedIndices.getD ci none)
              (vkMeta.lookupPrefixLens.getD ci (sys.circuits[ci]'hciLt).graph.nodes.size)
              (vkMeta.userMaxes.getD ci 0) := by
            have hC0 := hP1.circuits_ok ci hciLt
            have hEqCm : ∀ off < 16, stc6.mem (Hop3ProdRam.circMeta + 16 * ci + off) = st0.mem (Hop3ProdRam.circMeta + 16 * ci + off) :=
              fun off hoff => by
                rw [hmc6, hmc4, memWrite_ne (by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                    hFrL _ ⟨by unfold Hop3ProdRam.circMeta StdRam.APP_BASE; omega,
                      by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                      by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                      by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                      by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                      by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                      by unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc at *; omega⟩]
            have hEqPool : ∀ a, Hop3ProdRam.nodeMeta ≤ a → a < Hop3ProdRam.hdrActive → stc6.mem a = st0.mem a :=
              fun a h1 h2 => by
                rw [hmc6, hmc4, memWrite_ne (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase at *; omega),
                    hFrL a ⟨by unfold Hop3ProdRam.nodeMeta StdRam.APP_BASE at *; omega,
                      by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                      by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                      by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                      by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                      by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
                      by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg at *; omega⟩]
            have hNO : circNodeOff stc6.mem ci = circNodeOff st0.mem ci := by unfold circNodeOff; rw [hEqCm CmOff.NODE_OFF (by decide)]
            have hZO : circZeroOff stc6.mem ci = circZeroOff st0.mem ci := by unfold circZeroOff; rw [hEqCm CmOff.ZERO_OFF (by decide)]
            have hLO : circLkpOff stc6.mem ci = circLkpOff st0.mem ci := by unfold circLkpOff; rw [hEqCm CmOff.LKP_OFF (by decide)]
            exact {
              nodeOff_bound := hNO ▸ hC0.nodeOff_bound
              zeroOff_bound := hZO ▸ hC0.zeroOff_bound
              lkpOff_bound := hLO ▸ hC0.lkpOff_bound
              mainW_pos := hC0.mainW_pos, mainW_le := hC0.mainW_le, prepW_le := hC0.prepW_le
              maxDeg_lt := hC0.maxDeg_lt, gsize_pos := hC0.gsize_pos, gsize_le := hC0.gsize_le
              lkpPref_le := hC0.lkpPref_le, userMax_lt := hC0.userMax_lt, s2w_eq := hC0.s2w_eq
              s2w_le := hC0.s2w_le, cc_eq := hC0.cc_eq, qd_le_blowup := hC0.qd_le_blowup, qd_mul5_le := hC0.qd_mul5_le
              prep_spec := by
                rcases hC0.prep_spec with ⟨h1, h2, h3, h4, h5⟩ | ⟨pLH, ridx, h1, h2, h3, h4, h5, h6, h7, h8⟩
                · exact Or.inl ⟨h1, h2, h3, by rw [hEqCm _ (by decide), h4], by rw [hEqCm _ (by decide), h5]⟩
                · exact Or.inr ⟨pLH, ridx, h1, h2, h3, h4, h5, h6, by rw [hEqCm _ (by decide), h7], by rw [hEqCm _ (by decide), h8]⟩
              cm_mainW := by rw [hEqCm _ (by decide), hC0.cm_mainW]
              cm_prepW := by rw [hEqCm _ (by decide), hC0.cm_prepW]
              cm_prepH := by rw [hEqCm _ (by decide), hC0.cm_prepH]
              cm_maxDeg := by rw [hEqCm _ (by decide), hC0.cm_maxDeg]
              cm_gsize := by rw [hEqCm _ (by decide), hC0.cm_gsize]
              cm_nodeOff := by rw [hNO, hEqCm _ (by decide), hC0.cm_nodeOff]
              cm_nodeLen := by rw [hEqCm _ (by decide), hC0.cm_nodeLen]
              cm_lkpPref := by rw [hEqCm _ (by decide), hC0.cm_lkpPref]
              cm_zeroOff := by rw [hZO, hEqCm _ (by decide), hC0.cm_zeroOff]
              cm_zeroLen := by rw [hEqCm _ (by decide), hC0.cm_zeroLen]
              cm_lkpOff := by rw [hLO, hEqCm _ (by decide), hC0.cm_lkpOff]
              cm_lkpLen := by rw [hEqCm _ (by decide), hC0.cm_lkpLen]
              cm_userMax := by rw [hEqCm _ (by decide), hC0.cm_userMax]
              cm_qd := by rw [hEqCm _ (by decide), hC0.cm_qd]
              nodes_ok := fun i hi => by
                obtain ⟨deg, hN⟩ := hC0.nodes_ok i hi
                have hBound := hC0.nodeOff_bound
                have hCell : stc6.mem (Hop3ProdRam.nodeMeta + circNodeOff stc6.mem ci + i) =
                    st0.mem (Hop3ProdRam.nodeMeta + circNodeOff st0.mem ci + i) := by
                  rw [hNO]; exact hEqPool _ (by omega) (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxNodes at *; omega)
                refine ⟨deg, ?_⟩
                rw [hCell]
                unfold NodeCellOk at hN ⊢
                refine ⟨hN.1, hN.2.1, ?_⟩
                cases hnd : (sys.circuits[ci]'hciLt).graph.nodes[i]'hi with
                | const a =>
                  rw [hnd] at hN; obtain ⟨hc0, cidx, hcidx, hc1, hcp⟩ := hN.2.2
                  exact ⟨hc0, cidx, hcidx, hc1, by
                    rw [hEqPool _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.constPool; omega)
                      (by unfold Hop3ProdRam.constPool Hop3ProdRam.hdrActive Hop3ProdRam.maxConsts at *; omega)]; exact hcp⟩
                | var col => rw [hnd] at hN; exact hN.2.2
                | pub idx => rw [hnd] at hN; exact hN.2.2
                | isFirstRow => rw [hnd] at hN; exact hN.2.2
                | isLastRow => rw [hnd] at hN; exact hN.2.2
                | isTransition => rw [hnd] at hN; exact hN.2.2
                | add a b => rw [hnd] at hN; exact hN.2.2
                | sub a b => rw [hnd] at hN; exact hN.2.2
                | mul a b => rw [hnd] at hN; exact hN.2.2
                | neg a => rw [hnd] at hN; exact hN.2.2
              zeros_ok := fun i hi => by
                have hZ := hC0.zeros_ok i hi; have hBound := hC0.zeroOff_bound
                exact ⟨hZ.1, by rw [hZO, hEqPool _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.zeros; omega)
                  (by unfold Hop3ProdRam.zeros Hop3ProdRam.hdrActive Hop3ProdRam.maxZeros at *; omega), hZ.2]⟩
              lookups_ok := fun j hj => by
                obtain ⟨ao, hao, hm, hc0, hc1, hc2, hargs⟩ := hC0.lookups_ok j hj
                have hBound := hC0.lkpOff_bound
                refine ⟨ao, hao, hm, ?_, ?_, ?_, fun kk hkk => ?_⟩
                · rw [hLO, hEqPool _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.lkpMeta; omega)
                    (by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxLookups at *; omega)]; exact hc0
                · rw [hLO, hEqPool _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.lkpMeta; omega)
                    (by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxLookups at *; omega)]; exact hc1
                · rw [hLO, hEqPool _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.lkpMeta; omega)
                    (by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxLookups at *; omega)]; exact hc2
                · exact ⟨(hargs kk hkk).1, by rw [hEqPool _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.lkpArgs; omega)
                    (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.hdrActive Hop3ProdRam.maxLkpArgs at *; omega)]; exact (hargs kk hkk).2⟩ }
          obtain ⟨fS, stS, hfS, hsS, hpcS, ⟨k, hkLe32, hLfpLeK, hklbLe32, hklbqLe32, hPrepEq, hT8S, hSPS, hB2S, hAppS⟩, hrunS⟩ :=
            exec_p2_ld_active_guards (vkMeta := vkMeta) (by clear * - hpcOrd; omega) hciLt hspLo hspHi hSubs hcG123 hcG4Prep
              fc6 stc6 (by rw [hstc6])
              ⟨by rw [hmc6, hmc4, memWrite_ne (by decide), hSPL],
               by rw [hmc6, hmc4, memWrite_ne (by decide), hT5L], hFriC6, hncLe, hC6⟩ hrunc6
          have hAppSC : ∀ a, (a = 42 ∨ StdRam.APP_BASE ≤ a) → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 8 → a ≠ Hop3ProdRam.t 9 → stS.mem a = st.mem a :=
            fun a ha h7 h8 h9 => by rw [hAppS a ⟨ha, h8, h9⟩, hmc6, hmc4, memWrite_ne h7]
          -- `p2_ld_store` (`pc + 170 .. pc + 204`): write `hdrLogDeg[s*32 + pos] := k`, `t[6] += 1`:
          have hT3S : stS.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc)) := by
            rw [hAppSC _ (by decide) (by decide) (by decide) (by decide), hT3L]
          have hT6S : stS.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat lds.size) := by
            rw [hAppSC _ (by decide) (by decide) (by decide) (by decide), hT6L]
          have hB2S' : stS.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
            rw [hB2S, hmc6, hmc4, memWrite_ne (by decide), hB2L]
          have hldsLtMax : lds.size < Hop3ProdRam.maxCirc := by
            have h1 : (actPref ci).length ≤ ci := by unfold actPref; exact (List.length_filter_le _ _).trans (by simp)
            omega
          obtain ⟨fs0, sts0, hfs0, hss0, hpcs0, hqs0, hruns0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcSLd3 fS stS hpcS trivial hrunS
          obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, hqs1, hruns1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcSMv2) fs0 sts0 hpcs0 trivial hruns0
          obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, hqs2, hruns2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcSLd6a fs1 sts1 hpcs1 trivial hruns1
          obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, hqs3, hruns3⟩ := exec_addR 2 (by decide) (codeAt_head hcSAdd) fs2 sts2 hpcs2 trivial hruns2
          obtain ⟨fs4, sts4, hfs4, hss4, hpcs4, hqs4, hruns4⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSSt7 fs3 sts3 hpcs3 trivial hruns3
          have hms4 : sts4.mem = memWrite stS.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc + lds.size))) := by
            rw [hqs4, hqs3, hqs2, hqs1, hqs0]
            simp only [VmState.setReg, VmState.getReg, hT3S, hT6S, GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm]
          have hT7S : (sts4.mem (Hop3ProdRam.t 7)).c0.toNat = s * Hop3ProdRam.maxCirc + lds.size := by
            rw [hms4, memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxCirc at *; omega))
          obtain ⟨fs5, sts5, hfs5, hss5, hpcs5, ⟨_, hms5, _⟩, hruns5⟩ :=
            exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcSStIdx fs4 sts4 hpcs4
              (by show (sts4.mem (Hop3ProdRam.t 7)).c0.toNat + Hop3ProdRam.hdrLogDeg < Goldilocks.order
                  rw [hT7S]; exact lt_ord_p2 (by unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc at *; omega)) hruns4
          have hms5' : sts5.mem = memWrite sts4.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + lds.size)
              (GoldilocksExt5.embed (Goldilocks.ofNat k)) := by
            rw [hms5, hT7S, show s * Hop3ProdRam.maxCirc + lds.size + Hop3ProdRam.hdrLogDeg = Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + lds.size by omega,
                hms4, memWrite_ne (by decide), hT8S]; rfl
          obtain ⟨fs6, sts6, hfs6, hss6, hpcs6, hqs6, hruns6⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcSLd6b fs5 sts5 hpcs5 trivial hruns5
          obtain ⟨fs7, sts7, hfs7, hss7, hpcs7, hqs7, hruns7⟩ := exec_addi 1 (codeAt_head hcSAdd6) fs6 sts6 hpcs6 trivial hruns6
          obtain ⟨fs8, sts8, hfs8, hss8, hpcs8, hqs8, hruns8⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSSt6 fs7 sts7 hpcs7 trivial hruns7
          have hms8 : sts8.mem = memWrite sts5.mem (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat (lds.size + 1))) := by
            rw [hqs8, hqs7, hqs6, hms5', memWrite_ne (by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega),
                hms4, memWrite_ne (by decide), hT6S]
            simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
          have hszPush : (lds.push k).size = (actPref (ci + 1)).length := by
            simp only [Array.size_push, hActPrefSucc ci hciLt, hActT, ↓reduceIte, List.length_append, List.length_singleton, hldsSz]
          refine ⟨lds.push k, fs8, sts8,
            by clear * - hfS hfs0 hfs1 hfs2 hfs3 hfs4 hfs5 hfs6 hfs7 hfs8; omega,
            by clear * - hsS hss0 hss1 hss2 hss3 hss4 hss5 hss6 hss7 hss8; omega,
            hpcs8, hszPush, ?_,
            by rw [hms8, memWrite_ne (by decide), hms5', memWrite_ne (by clear * -; unfold Ram.SP Hop3ProdRam.hdrLogDeg; omega), hms4, memWrite_ne (by decide), hSPS],
            by rw [hms8, memWrite_ne (by decide), hms5', memWrite_ne (by clear * -; unfold Ram.B2_NEXT_H Hop3ProdRam.hdrLogDeg; omega), hms4, memWrite_ne (by decide), hB2S'],
            by rw [hms8, memWrite_ne (by decide), hms5', memWrite_ne (by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega), hms4, memWrite_ne (by decide), hAppSC _ (by decide) (by decide) (by decide) (by decide), hT5L],
            by rw [Array.size_push, hms8, memWrite_same], ?_, ?_, hruns8⟩
          · intro pos hp hpa
            by_cases hlt : pos < lds.size
            · simpa only [Array.getElem_push_lt hlt] using hldsOk pos hlt hpa
            · have hpEq : pos = lds.size := by rw [Array.size_push] at hp; omega
              subst hpEq
              have hIdxEq : (activeIndices active)[lds.size]'hpa = ci := by
                have h1 := hActPrefGet (ci + 1) (by omega) lds.size (by rw [← hszPush, Array.size_push]; omega)
                rw [← h1]
                simp only [hActPrefSucc ci hciLt, hActT, ↓reduceIte, hldsSz]
                simp
              simp only [hIdxEq, Array.getElem_push_eq]
              exact ⟨hciLt, hkLe32, hLfpLeK, hklbLe32, hklbqLe32, hPrepEq⟩
          · intro pos hp
            by_cases hlt : pos < lds.size
            · rw [Array.getElem_push_lt hlt, hms8, memWrite_ne (by clear * -; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                  hms5', memWrite_ne (by clear * - hlt; omega), hms4, memWrite_ne (by clear * -; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                  hAppSC _ (by clear * -; unfold Hop3ProdRam.hdrLogDeg StdRam.APP_BASE; omega)
                    (by clear * -; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                    (by clear * -; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                    (by clear * -; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
              exact hLdMem pos hlt
            · have hpEq : pos = lds.size := by rw [Array.size_push] at hp; omega
              subst hpEq; rw [Array.getElem_push_eq, hms8, memWrite_ne (by clear * -; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega), hms5', memWrite_same]
          · intro a ⟨haApp, h5, h6, h7, h8, h9, haLd⟩
            have hPosLtAct : lds.size < (activeIndices active).length := by
              have := hActPrefLenLe (ci + 1) (by omega); rw [← hszPush, Array.size_push] at this; omega
            rw [hms8, memWrite_ne h6, hms5', memWrite_ne (fun h => haLd (by clear * - h hPosLtAct; omega)), hms4, memWrite_ne h7,
                hAppSC a haApp h7 h8 h9, hFrL a ⟨haApp, h5, h6, h7, h8, h9, haLd⟩]
      obtain ⟨lds', fN, stN, hfN, hsN, hpcN, hszN, hokN, hSPN, hB2N, hT5N, hT6N, hLdN, hFrN, hrunN⟩ := hAtNxt
      -- `p2_ld_nxt` (`pc + 204 .. pc + 214`): `t[5] += 1`, `jmp pc + 11`!
      obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hqn0, hrunn0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcNLd5 fN stN hpcN trivial hrunN
      obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, hqn1, hrunn1⟩ := exec_addi 1 (codeAt_head hcNAdd) fn0 stn0 hpcn0 trivial hrunn0
      obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcNSt5 fn1 stn1 hpcn1 trivial hrunn1
      obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, hqn3, hrunn3⟩ :=
        exec_jmp (pc := pc + 213) (target := pc + 11) (by clear * - hpcOrd; omega) (codeAt_head hcNJmp) fn2 stn2 hpcn2 trivial hrunn2
      have hmn3 : stn3.mem = memWrite stN.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat (ci + 1))) := by
        rw [hqn3, hqn2, hqn1, hqn0, hT5N]; simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
      exact Or.inr ⟨fn3, stn3,
        by clear * - hfg0 hfg1 hfg2 hfg3 hfc0 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfN hfn0 hfn1 hfn2 hfn3; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsc0 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsN hsn0 hsn1 hsn2 hsn3; omega,
        hpcn3, ⟨ci + 1, lds', by omega, hszN, hokN,
          by rw [hmn3, memWrite_ne (by decide), hSPN],
          by rw [hmn3, memWrite_ne (by decide), hB2N],
          by rw [hmn3, memWrite_same],
          by rw [hmn3, memWrite_ne (by decide), hT6N],
          fun pos hp => by rw [hmn3, memWrite_ne (by unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hLdN pos hp,
          fun a ha => by rw [hmn3, memWrite_ne ha.2.1, hFrN a ha]⟩, fun _ h => h, hrunn3⟩
  have hInv0 : LInv sti2 :=
    ⟨0, #[], Nat.zero_le _, rfl, fun _ hp _ => by simp at hp,
      by rw [hmi2, memWrite_ne (by decide), memWrite_ne (by decide), hSP],
      by rw [hmi2, memWrite_ne (by decide), memWrite_ne (by decide)],
      by rw [hmi2, memWrite_ne (by decide), memWrite_same],
      by rw [hmi2, memWrite_same]; rfl,
      fun _ hp => by simp at hp,
      fun a ha => by rw [hmi2, memWrite_ne ha.2.2.1, memWrite_ne ha.2.1]⟩
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨lds, hOk, hSPL, hB2L, hLdL, hFrL⟩, hrunL⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 11) (pcExit := pc + 214) LInv (fun _ s => LDone s) hStep fi2 sti2 hpci2 hInv0 hruni2
  exact ⟨fL, stL, by clear * - hfi0 hfi1 hfi2 hfL; omega, by clear * - hsi0 hsi1 hsi2 hsL; omega,
    hpcL, ⟨lds, hOk, hSPL, hB2L, hLdL, hFrL⟩, hrunL⟩

/-- Helper: rules out mod-`p` wraparound on `p2_clv_loop` (`t[7] = clLen ≥ p - 512`) via OOB memory trap! -/
private theorem clv_wrap_impossible {pc clLen vcur0 : Nat}
    (hpcOrd : pc + 45 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hvcur0 : vcur0 ≤ Hop3ProdRam.maxClaimVals)
    (hBig : Goldilocks.order - Hop3ProdRam.maxClaimVals ≤ clLen)
    (hclOrd : clLen < Goldilocks.order)
    (hcClv : CodeAt prog pc
      (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (pc + 45)] ++
       [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
       emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
       emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
       emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++ [insJmp pc])) :
    ∀ (f j : Nat) (st : VmState),
      st.pc = pc → j ≤ memSize →
      st.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat clLen) →
      st.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat j) →
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + j)) →
      runMicroVmFuel prog pubIo memSize tape f st = some true → False := by
  have ⟨p11, hcJmp, l11⟩ := codeAt_peel_p2 hcClv (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg]) (nx := 44) (ny := 1) rfl
  have ⟨p10, hcSt8, l10⟩ := codeAt_peel_p2 p11 l11 (nx := 39) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p9, hcAdd8, l9⟩ := codeAt_peel_p2 p10 l10 (nx := 38) (ny := 1) rfl
  have ⟨p8, hcLd8b, l8⟩ := codeAt_peel_p2 p9 l9 (nx := 35) (ny := 3) (emitLoadAbs_len _)
  have ⟨p7, hcSt2, l7⟩ := codeAt_peel_p2 p8 l8 (nx := 30) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcAdd2, l6⟩ := codeAt_peel_p2 p7 l7 (nx := 29) (ny := 1) rfl
  have ⟨p5, hcLd2, l5⟩ := codeAt_peel_p2 p6 l6 (nx := 26) (ny := 3) (emitLoadAbs_len _)
  have ⟨p4, hcStIdx, l4⟩ := codeAt_peel_p2 p5 l5 (nx := 14) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨p3, hcSt9, l3⟩ := codeAt_peel_p2 p4 l4 (nx := 9) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p2, hcRd, l2⟩ := codeAt_peel_p2 p3 l3 (nx := 8) (ny := 1) rfl
  have ⟨p1, hcBeq, l1⟩ := codeAt_peel_p2 p2 l2 (nx := 7) (ny := 1) rfl
  have ⟨p0, hcLd8a, l0⟩ := codeAt_peel_p2 p1 l1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLd7, hcMv2, _⟩ := codeAt_peel_p2 p0 l0 (nx := 3) (ny := 1) rfl
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro j st hpc hjLe hT7 hT8 hT2 hrun
    have hord := gl_order_val
    obtain ⟨f0, st0, hf0, _, hpc0, hq0, hrun0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd7 f st hpc trivial hrun
    obtain ⟨f1, st1, hf1, _, hpc1, hq1, hrun1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2) f0 st0 hpc0 trivial hrun0
    obtain ⟨f2, st2, hf2, _, hpc2, hq2, hrun2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd8a f1 st1 hpc1 trivial hrun1
    obtain ⟨f3, st3, hf3, _, hrun3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 45) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcBeq) hpc2 hrun2
    rcases hbr with ⟨hEq, _⟩ | ⟨_, hst3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT7, hT8, GoldilocksExt5.embed] at hEq
      have hjEq := gl_ofNat_inj_of_lt (by unfold Hop3ProdRam.maxClaimVals at *; omega) hclOrd hEq
      unfold Hop3ProdRam.maxClaimVals at *; omega
    · have hm3 : st3.mem = st.mem := by simp only [hst3, hq2, hq1, hq0, VmState.setReg]
      obtain ⟨f4, st4, hf4, _, hpc4, ⟨v, hq4⟩, hrun4⟩ := exec_readWitScalar_ex (codeAt_head hcRd) f3 st3 (by rw [hst3]) trivial hrun3
      obtain ⟨f5, st5, hf5, _, hpc5, hq5, hrun5⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSt9 f4 st4 hpc4 trivial hrun4
      have hm5 : st5.mem = memWrite st.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed v) := by rw [hq5, hq4, hm3]
      have hT2_5 : (st5.mem (Hop3ProdRam.t 2)).c0.toNat = vcur0 + j := by
        rw [hm5, memWrite_ne (by decide), hT2]; exact gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxClaimVals at *; omega)
      obtain ⟨f6, st6, hf6, _, hpc6, ⟨hAddrLt, hm6, _⟩, hrun6⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcStIdx f5 st5 hpc5
          (by show (st5.mem (Hop3ProdRam.t 2)).c0.toNat + Hop3ProdRam.claimVals < Goldilocks.order
              rw [hT2_5]; unfold Hop3ProdRam.claimVals Hop3ProdRam.maxClaimVals at *; omega) hrun5
      rw [hT2_5] at hAddrLt
      have hj1Le : j + 1 ≤ memSize := by unfold Hop3ProdRam.claimVals at hAddrLt; omega
      have hneT : ∀ a, a = Hop3ProdRam.t 2 ∨ a = Hop3ProdRam.t 7 ∨ a = Hop3ProdRam.t 8 →
          a ≠ vcur0 + j + Hop3ProdRam.claimVals := fun a ha => by
        rcases ha with rfl | rfl | rfl <;> (unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega)
      obtain ⟨f7, st7, hf7, _, hpc7, hq7, hrun7⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd2 f6 st6 hpc6 trivial hrun6
      obtain ⟨f8, st8, hf8, _, hpc8, hq8, hrun8⟩ := exec_addi 1 (codeAt_head hcAdd2) f7 st7 hpc7 trivial hrun7
      obtain ⟨f9, st9, hf9, _, hpc9, hq9, hrun9⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSt2 f8 st8 hpc8 trivial hrun8
      obtain ⟨f10, st10, hf10, _, hpc10, hq10, hrun10⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd8b f9 st9 hpc9 trivial hrun9
      obtain ⟨f11, st11, hf11, _, hpc11, hq11, hrun11⟩ := exec_addi 1 (codeAt_head hcAdd8) f10 st10 hpc10 trivial hrun10
      obtain ⟨f12, st12, hf12, _, hpc12, hq12, hrun12⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSt8 f11 st11 hpc11 trivial hrun11
      obtain ⟨f13, st13, hf13, _, hpc13, hq13, hrun13⟩ :=
        exec_jmp (pc := pc + 44) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcJmp) f12 st12 hpc12 trivial hrun12
      have hm13 : st13.mem = memWrite (memWrite st6.mem (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (j + 1)))))
          (Hop3ProdRam.t 8) (GoldilocksExt5.embed (Goldilocks.ofNat (j + 1))) := by
        have hT2_6 : st6.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + j)) := by
          rw [hm6, hT2_5, memWrite_ne (hneT _ (Or.inl rfl)), hm5, memWrite_ne (by decide), hT2]
        have hT8_6 : st6.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat j) := by
          rw [hm6, hT2_5, memWrite_ne (hneT _ (Or.inr (Or.inr rfl))), hm5, memWrite_ne (by decide), hT8]
        rw [hq13, hq12, hq11, hq10, hq9, hq8, hq7]
        simp [hT2_6, hT8_6, memWrite_ne (show Hop3ProdRam.t 8 ≠ Hop3ProdRam.t 2 by decide),
          GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
      exact ih f13 (by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13; omega) (j + 1) st13 hpc13 hj1Le
        (by rw [hm13, memWrite_ne (by decide), memWrite_ne (by decide), hm6, hT2_5, memWrite_ne (hneT _ (Or.inr (Or.inl rfl))), hm5, memWrite_ne (by decide), hT7])
        (by rw [hm13, memWrite_same]) (by rw [hm13, memWrite_ne (by decide), memWrite_same]) hrun13

/-- Certified inner claim-values loop `p2_clv_loop` (`45` instrs) given `vcur0 + clLen ≤ maxClaimVals`. -/
private theorem exec_p2_clv_loop {pc clLen vcur0 : Nat}
    (hpcOrd : pc + 45 < Goldilocks.order)
    (hBound : vcur0 + clLen ≤ Hop3ProdRam.maxClaimVals)
    (hcClv : CodeAt prog pc
      (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (pc + 45)] ++
       [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
       emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
       emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
       emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++ [insJmp pc])) :
    ExecLeadsS prog pubIo memSize tape pc (pc + 45)
      (fun st =>
        st.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat clLen) ∧
        st.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur0))
      (fun st0 st1 =>
        ∃ (vals : Array Goldilocks) (hsz : vals.size = clLen),
          st1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + clLen)) ∧
          (∀ j (hj : j < clLen), st1.mem (Hop3ProdRam.claimVals + vcur0 + j) = GoldilocksExt5.embed (vals[j]'(by omega))) ∧
          MemAgreeOn (fun a =>
            a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
            ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + clLen)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hT7, hT8, hT2⟩ hrun0
  have ⟨p11, hcJmp, l11⟩ := codeAt_peel_p2 hcClv (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2]) (nx := 44) (ny := 1) rfl
  have ⟨p10, hcSt8, l10⟩ := codeAt_peel_p2 p11 l11 (nx := 39) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p9, hcAdd8, l9⟩ := codeAt_peel_p2 p10 l10 (nx := 38) (ny := 1) rfl
  have ⟨p8, hcLd8b, l8⟩ := codeAt_peel_p2 p9 l9 (nx := 35) (ny := 3) (emitLoadAbs_len _)
  have ⟨p7, hcSt2, l7⟩ := codeAt_peel_p2 p8 l8 (nx := 30) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcAdd2, l6⟩ := codeAt_peel_p2 p7 l7 (nx := 29) (ny := 1) rfl
  have ⟨p5, hcLd2, l5⟩ := codeAt_peel_p2 p6 l6 (nx := 26) (ny := 3) (emitLoadAbs_len _)
  have ⟨p4, hcStIdx, l4⟩ := codeAt_peel_p2 p5 l5 (nx := 14) (ny := 12) (emitStoreR0IdxFrom_len_p2 _ _ _)
  have ⟨p3, hcSt9, l3⟩ := codeAt_peel_p2 p4 l4 (nx := 9) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p2, hcRd, l2⟩ := codeAt_peel_p2 p3 l3 (nx := 8) (ny := 1) rfl
  have ⟨p1, hcBeq, l1⟩ := codeAt_peel_p2 p2 l2 (nx := 7) (ny := 1) rfl
  have ⟨p0, hcLd8a, l0⟩ := codeAt_peel_p2 p1 l1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLd7, hcMv2, _⟩ := codeAt_peel_p2 p0 l0 (nx := 3) (ny := 1) rfl
  let Fr : Nat → Prop := fun a =>
    a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
    ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + clLen)
  let Inv : VmState → Prop := fun st =>
    ∃ (j : Nat) (vals : Array Goldilocks) (hvalSz : vals.size = j),
      j ≤ clLen ∧
      st.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + j)) ∧
      (∀ k (hk : k < j), st.mem (Hop3ProdRam.claimVals + vcur0 + k) = GoldilocksExt5.embed (vals[k]'(by omega))) ∧
      MemAgreeOn Fr st0.mem st.mem
  let Done : VmState → Prop := fun st =>
    ∃ (vals : Array Goldilocks) (hvalSz : vals.size = clLen),
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + clLen)) ∧
      (∀ k (hk : k < clLen), st.mem (Hop3ProdRam.claimVals + vcur0 + k) = GoldilocksExt5.embed (vals[k]'(by omega))) ∧
      MemAgreeOn Fr st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = pc → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 45 ∧ Done st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc ∧ Inv st' ∧
        (∀ sEnd, Done sEnd → Done sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨j, vals, hvalSz, hjLe, hT8L, hT2L, hValMem, hFrL⟩ hrunL
    have hT7L : st.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat clLen) := by
      rw [hFrL _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩, hT7]
    obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd7 f st hpcL trivial hrunL
    obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2) f0 sta0 hpc0 trivial hruna0
    obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd8a f1 sta1 hpc1 trivial hruna1
    obtain ⟨f3, sta3, hf3, hs3, hruna3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 45) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcBeq) hpc2 hruna2
    rcases hbr with ⟨hEq, hsta3⟩ | ⟨hNe, hsta3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT7L, hT8L, GoldilocksExt5.embed] at hEq
      have hjEq : j = clLen := gl_ofNat_inj_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxClaimVals at *; omega))
        (lt_ord_p2 (by unfold Hop3ProdRam.maxClaimVals at *; omega)) hEq
      subst hjEq
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      exact Or.inl ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
        by rw [hsta3], ⟨vals, hvalSz, by rw [hm3, hT2L], fun k hk => by rw [hm3]; exact hValMem k hk,
          fun a ha => by rw [hm3, hFrL a ha]⟩, hruna3⟩
    · rw [hq2, hq1, hq0] at hNe
      simp only [VmState.getReg, VmState.setReg, hT7L, hT8L, GoldilocksExt5.embed] at hNe
      have hjLt : j < clLen := by
        by_contra hge
        have hEq : j = clLen := by omega
        exact hNe (by rw [hEq])
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      obtain ⟨f4, sta4, hf4, hs4, hpc4, ⟨v, hq4⟩, hruna4⟩ := exec_readWitScalar_ex (codeAt_head hcRd) f3 sta3 (by rw [hsta3]) trivial hruna3
      obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSt9 f4 sta4 hpc4 trivial hruna4
      have hm5 : sta5.mem = memWrite st.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed v) := by rw [hq5, hq4, hm3]
      have hT2_5 : (sta5.mem (Hop3ProdRam.t 2)).c0.toNat = vcur0 + j := by
        rw [hm5, memWrite_ne (by decide), hT2L]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxClaimVals at *; omega))
      obtain ⟨f6, sta6, hf6, hs6, hpc6, ⟨_, hm6, _⟩, hruna6⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcStIdx f5 sta5 hpc5
          (by show (sta5.mem (Hop3ProdRam.t 2)).c0.toNat + Hop3ProdRam.claimVals < Goldilocks.order
              rw [hT2_5]; exact lt_ord_p2 (by unfold Hop3ProdRam.claimVals Hop3ProdRam.maxClaimVals at *; omega)) hruna5
      have hm6' : sta6.mem = memWrite sta5.mem (Hop3ProdRam.claimVals + vcur0 + j) (GoldilocksExt5.embed v) := by
        rw [hm6, hT2_5, show vcur0 + j + Hop3ProdRam.claimVals = Hop3ProdRam.claimVals + vcur0 + j by omega, hm5, memWrite_same]; rfl
      obtain ⟨f7, sta7, hf7, hs7, hpc7, hq7, hruna7⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd2 f6 sta6 hpc6 trivial hruna6
      obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_addi 1 (codeAt_head hcAdd2) f7 sta7 hpc7 trivial hruna7
      obtain ⟨f9, sta9, hf9, hs9, hpc9, hq9, hruna9⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSt2 f8 sta8 hpc8 trivial hruna8
      obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcLd8b f9 sta9 hpc9 trivial hruna9
      obtain ⟨f11, sta11, hf11, hs11, hpc11, hq11, hruna11⟩ := exec_addi 1 (codeAt_head hcAdd8) f10 sta10 hpc10 trivial hruna10
      obtain ⟨f12, sta12, hf12, hs12, hpc12, hq12, hruna12⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcSt8 f11 sta11 hpc11 trivial hruna11
      obtain ⟨f13, sta13, hf13, hs13, hpc13, hq13, hruna13⟩ :=
        exec_jmp (pc := pc + 44) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcJmp) f12 sta12 hpc12 trivial hruna12
      have hm13 : sta13.mem = memWrite (memWrite sta6.mem (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (j + 1)))))
          (Hop3ProdRam.t 8) (GoldilocksExt5.embed (Goldilocks.ofNat (j + 1))) := by
        have hT2_6 : sta6.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + j)) := by
          rw [hm6', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega), hm5, memWrite_ne (by decide), hT2L]
        have hT8_6 : sta6.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat j) := by
          rw [hm6', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega), hm5, memWrite_ne (by decide), hT8L]
        rw [hq13, hq12, hq11, hq10, hq9, hq8, hq7]
        simp [hT2_6, hT8_6, memWrite_ne (show Hop3ProdRam.t 8 ≠ Hop3ProdRam.t 2 by decide),
          GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
      refine Or.inr ⟨f13, sta13,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13; omega,
        hpc13, ⟨j + 1, vals.push v, by simp [hvalSz], by omega,
          by rw [hm13, memWrite_same], by rw [hm13, memWrite_ne (by decide), memWrite_same], ?_, ?_⟩, fun _ h => h, hruna13⟩
      · intro k hk
        by_cases hklt : k < j
        · rw [Array.getElem_push_lt (by omega), hm13, memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hm6', memWrite_ne (by omega), hm5, memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
          exact hValMem k hklt
        · have hkEq : k = j := by omega
          simp only [hkEq, show j = vals.size from hvalSz.symm, Array.getElem_push_eq]
          rw [hvalSz, hm13,
              memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hm6', memWrite_same]
      · intro a ⟨h2, h8, h9, hcv⟩
        rw [hm13, memWrite_ne h8, memWrite_ne h2, hm6', memWrite_ne (fun h => hcv (by omega)), hm5, memWrite_ne h9, hFrL a ⟨h2, h8, h9, hcv⟩]
  have hInv0 : Inv st0 := ⟨0, #[], rfl, Nat.zero_le _, hT8, by simpa using hT2, fun _ hk => by omega, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := pc) (pcExit := pc + 45) Inv (fun _ s => Done s) hStep fuel st0 hpc hInv0 hrun0

/-- Helper: rules out mod-`p` wraparound on `p2_cl_loop` (`t[5] = nClaims ≥ p - 128`) via OOB memory trap! -/
private theorem cl_wrap_impossible {pc nClaims ccur0 : Nat} {pcs : Hop3Phase2SubPcs}
    (hpcOrd : pc + 136 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hccur0 : ccur0 ≤ Hop3ProdRam.maxClaims)
    (hBig : Goldilocks.order - Hop3ProdRam.maxClaims ≤ nClaims)
    (hnOrd : nClaims < Goldilocks.order)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcLoop : CodeAt prog pc
      ((emitLoadAbs (Hop3ProdRam.t 5) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++ [insBeq 2 (pc + 136)]) ++
       (emitStoreR0IdxFrom Hop3ProdRam.claimArgoff (Hop3ProdRam.t 1) (Hop3ProdRam.t 2) ++
        [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
        emitStoreR0IdxFrom Hop3ProdRam.claimArglen (Hop3ProdRam.t 1) (Hop3ProdRam.t 7) ++
        emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddR 2] ++
        emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxClaimVals ++
        [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 8)) ++
       (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (pc + 117)] ++
        [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
        emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
        emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
        emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++ [insJmp (pc + 72)]) ++
       (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
        emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++ [insJmp pc]))) :
    ∀ (f k vcur : Nat) (st : VmState),
      st.pc = pc → k ≤ memSize → vcur ≤ Hop3ProdRam.maxClaimVals →
      st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat nClaims) →
      st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat k) →
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + k)) →
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur) →
      runMicroVmFuel prog pubIo memSize tape f st = some true → False := by
  have ⟨p2, hcTail, l2⟩ := codeAt_peel_p2 hcLoop (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitAssertLeImm, emitAssertLtImm, emitSetReg]) (nx := 117) (ny := 19) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨p1, hcClv, l1⟩ := codeAt_peel_p2 p2 l2 (nx := 72) (ny := 45) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg])
  have ⟨hcGuard, hcHdr, _⟩ := codeAt_peel_p2 p1 l1 (nx := 8) (ny := 64) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitAssertLeImm, emitAssertLtImm, emitSetReg])
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2 hcGuard (by simp [emitLoadAbs, emitSetReg]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd6, lg1⟩ := codeAt_peel_p2 g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLd5, hcGMv2, _⟩ := codeAt_peel_p2 g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨h9, hcHSt8, lh9⟩ := codeAt_peel_p2 hcHdr (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitAssertLeImm, emitAssertLtImm, emitSetReg]) (nx := 59) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h8, hcHM0, lh8⟩ := codeAt_peel_p2 h9 lh9 (nx := 58) (ny := 1) rfl
  have ⟨h7, hcHLe, lh7⟩ := codeAt_peel_p2 h8 lh8 (nx := 43) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨h6, hcHStS0, lh6⟩ := codeAt_peel_p2 h7 lh7 (nx := 38) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h5, hcHAdd, lh5⟩ := codeAt_peel_p2 h6 lh6 (nx := 37) (ny := 1) rfl
  have ⟨h4, hcHLd7, lh4⟩ := codeAt_peel_p2 h5 lh5 (nx := 34) (ny := 3) (emitLoadAbs_len _)
  have ⟨h3, hcHMv2, lh3⟩ := codeAt_peel_p2 h4 lh4 (nx := 33) (ny := 1) rfl
  have ⟨h2, hcHLd2, lh2⟩ := codeAt_peel_p2 h3 lh3 (nx := 30) (ny := 3) (emitLoadAbs_len _)
  have ⟨h1, hcHStLen, lh1⟩ := codeAt_peel_p2 h2 lh2 (nx := 18) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨h0, hcHSt7, lh0⟩ := codeAt_peel_p2 h1 lh1 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcHStOff, hcHRd, _⟩ := codeAt_peel_p2 h0 lh0 (nx := 12) (ny := 1) rfl
  have ⟨t5, hcTJmp, lt5⟩ := codeAt_peel_p2 hcTail (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 18) (ny := 1) rfl
  have ⟨t4, hcTSt6, lt4⟩ := codeAt_peel_p2 t5 lt5 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨t3, hcTAdd6, lt3⟩ := codeAt_peel_p2 t4 lt4 (nx := 12) (ny := 1) rfl
  have ⟨t2, hcTLd6, lt2⟩ := codeAt_peel_p2 t3 lt3 (nx := 9) (ny := 3) (emitLoadAbs_len _)
  have ⟨t1, hcTSt1, lt1⟩ := codeAt_peel_p2 t2 lt2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcTLd1, hcTAdd1, _⟩ := codeAt_peel_p2 t1 lt1 (nx := 3) (ny := 1) rfl
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro k vcur st hpc hkLe hvcur hT5 hT6 hT1 hT2 hrun
    have hord := gl_order_val
    obtain ⟨f0, st0, hf0, _, hpc0, hq0, hrun0⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLd5 f st hpc trivial hrun
    obtain ⟨f1, st1, hf1, _, hpc1, hq1, hrun1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) f0 st0 hpc0 trivial hrun0
    obtain ⟨f2, st2, hf2, _, hpc2, hq2, hrun2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLd6 f1 st1 hpc1 trivial hrun1
    obtain ⟨f3, st3, hf3, _, hrun3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 136) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpc2 hrun2
    rcases hbr with ⟨hEq, _⟩ | ⟨_, hst3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT5, hT6, GoldilocksExt5.embed] at hEq
      have hkEq := gl_ofNat_inj_of_lt (by unfold Hop3ProdRam.maxClaims at *; omega) hnOrd hEq
      unfold Hop3ProdRam.maxClaims at *; omega
    · have hm3 : st3.mem = st.mem := by simp only [hst3, hq2, hq1, hq0, VmState.setReg]
      have hT1_3 : (st3.mem (Hop3ProdRam.t 1)).c0.toNat = ccur0 + k := by
        rw [hm3, hT1]; exact gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxClaims at *; omega)
      obtain ⟨f4, st4, hf4, _, hpc4, ⟨hAddrOffLt, hm4, _⟩, hrun4⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcHStOff f3 st3 (by rw [hst3])
          (by show (st3.mem (Hop3ProdRam.t 1)).c0.toNat + Hop3ProdRam.claimArgoff < Goldilocks.order
              rw [hT1_3]; unfold Hop3ProdRam.claimArgoff Hop3ProdRam.maxClaims at *; omega) hrun3
      rw [hT1_3] at hAddrOffLt
      have hk1Le : k + 1 ≤ memSize := by unfold Hop3ProdRam.claimArgoff at hAddrOffLt; omega
      have hneOff : ∀ a, a < 4000 → a ≠ ccur0 + k + Hop3ProdRam.claimArgoff := fun a ha => by
        unfold Hop3ProdRam.claimArgoff; omega
      obtain ⟨f5, st5, hf5, _, hpc5, ⟨clv, hq5⟩, hrun5⟩ := exec_readWitScalar_ex (codeAt_head hcHRd) f4 st4 hpc4 trivial hrun4
      obtain ⟨f6, st6, hf6, _, hpc6, hq6, hrun6⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcHSt7 f5 st5 hpc5 trivial hrun5
      have hm6 : st6.mem = memWrite st4.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed clv) := by rw [hq6, hq5]
      have hT1_6 : (st6.mem (Hop3ProdRam.t 1)).c0.toNat = ccur0 + k := by
        rw [hm6, memWrite_ne (by decide), hm4, hT1_3, memWrite_ne (hneOff _ (by decide)), hm3, hT1]
        exact gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxClaims at *; omega)
      obtain ⟨f7, st7, hf7, _, hpc7, ⟨_, hm7, _⟩, hrun7⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcHStLen f6 st6 hpc6
          (by show (st6.mem (Hop3ProdRam.t 1)).c0.toNat + Hop3ProdRam.claimArglen < Goldilocks.order
              rw [hT1_6]; unfold Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims at *; omega) hrun6
      have hneLen : ∀ a, a < 4000 → a ≠ ccur0 + k + Hop3ProdRam.claimArglen := fun a ha => by
        unfold Hop3ProdRam.claimArglen; omega
      have hKeep7 : ∀ a, a < 4000 → a ≠ Hop3ProdRam.t 7 → st7.mem a = st.mem a := fun a ha h7 => by
        rw [hm7, hT1_6, memWrite_ne (hneLen a ha), hm6, memWrite_ne h7, hm4, hT1_3, memWrite_ne (hneOff a ha), hm3]
      obtain ⟨f8, st8, hf8, _, hpc8, hq8, hrun8⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcHLd2 f7 st7 hpc7 trivial hrun7
      obtain ⟨f9, st9, hf9, _, hpc9, hq9, hrun9⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcHMv2) f8 st8 hpc8 trivial hrun8
      obtain ⟨f10, st10, hf10, _, hpc10, hq10, hrun10⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcHLd7 f9 st9 hpc9 trivial hrun9
      obtain ⟨f11, st11, hf11, _, hpc11, hq11, hrun11⟩ := exec_addR 2 (by decide) (codeAt_head hcHAdd) f10 st10 hpc10 trivial hrun10
      obtain ⟨f12, st12, hf12, _, hpc12, hq12, hrun12⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcHStS0 f11 st11 hpc11 trivial hrun11
      have hT7_7 : st7.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed clv := by
        rw [hm7, hT1_6, memWrite_ne (hneLen _ (by decide)), hm6, memWrite_same]
      have hT2_7 : st7.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur) := by
        rw [hKeep7 (Hop3ProdRam.t 2) (by decide) (by decide), hT2]
      have hm12 : st12.mem = memWrite st7.mem StdRam.S0 (GoldilocksExt5.embed (clv.add (Goldilocks.ofNat vcur))) := by
        rw [hq12, hq11, hq10, hq9, hq8]; simp [VmState.setReg, VmState.getReg, hT2_7, hT7_7, GoldilocksExt5.embed]
      obtain ⟨f13, st13, hf13, _, hpc13, ⟨hSumLe, hFr13⟩, hrun13⟩ :=
        exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcHLe f12 st12 hpc12 trivial hrun12
      obtain ⟨f14, st14, hf14, _, hpc14, hq14, hrun14⟩ := exec_moviNat 0 (codeAt_head hcHM0) f13 st13 hpc13 trivial hrun13
      obtain ⟨f15, st15, hf15, _, hpc15, hq15, hrun15⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcHSt8 f14 st14 hpc14 trivial hrun14
      have hm15 : st15.mem = memWrite st13.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hq15, hq14]
      have hKeep15 : ∀ a, 2500 ≤ a → a < 4000 → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 8 → st15.mem a = st.mem a := fun a h1 h2 h7 h8 => by
        rw [hm15, memWrite_ne h8, hFr13 a ⟨by unfold Ram.ARG0; omega, by unfold Ram.ARG1; omega⟩,
            hm12, memWrite_ne (by unfold StdRam.S0; omega), hKeep7 a h2 h7]
      have hT7_15 : st15.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat clv.toNat) := by
        rw [hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide), hT7_7, gl_ofNat_toNat]
      have hSumLe' : ((Goldilocks.ofNat vcur).add (Goldilocks.ofNat clv.toNat)).toNat ≤ Hop3ProdRam.maxClaimVals := by
        rw [hm12, memWrite_same] at hSumLe
        simpa only [GoldilocksExt5.embed, gl_ofNat_toNat, gl_add_comm_p2] using hSumLe
      have hcClv' : CodeAt prog (pc + 72)
          (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (pc + 72 + 45)] ++
           [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
           emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
           emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
           emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++ [insJmp (pc + 72)]) := by
        rw [show pc + 72 + 45 = pc + 117 by omega]; exact hcClv
      rcases add_mod_le_cases hvcur (gl_toNat_lt_order clv) (by decide) hSumLe' with hClOk | hClBig
      · obtain ⟨f16, st16, hf16, _, hpc16, ⟨_, _, hT2_16, _, hFr16⟩, hrun16⟩ :=
          exec_p2_clv_loop (pc := pc + 72) (clLen := clv.toNat) (vcur0 := vcur) (by clear * - hpcOrd; omega) hClOk hcClv' f15 st15 hpc15
            ⟨hT7_15, by rw [hm15, memWrite_same], by rw [hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT2]⟩ hrun15
        obtain ⟨f17, st17, hf17, _, hpc17, hq17, hrun17⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcTLd1 f16 st16 (by clear * - hpc16; omega) trivial hrun16
        obtain ⟨f18, st18, hf18, _, hpc18, hq18, hrun18⟩ := exec_addi 1 (codeAt_head hcTAdd1) f17 st17 hpc17 trivial hrun17
        obtain ⟨f19, st19, hf19, _, hpc19, hq19, hrun19⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcTSt1 f18 st18 hpc18 trivial hrun18
        obtain ⟨f20, st20, hf20, _, hpc20, hq20, hrun20⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcTLd6 f19 st19 hpc19 trivial hrun19
        obtain ⟨f21, st21, hf21, _, hpc21, hq21, hrun21⟩ := exec_addi 1 (codeAt_head hcTAdd6) f20 st20 hpc20 trivial hrun20
        obtain ⟨f22, st22, hf22, _, hpc22, hq22, hrun22⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcTSt6 f21 st21 hpc21 trivial hrun21
        obtain ⟨f23, st23, hf23, _, hpc23, hq23, hrun23⟩ :=
          exec_jmp (pc := pc + 135) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcTJmp) f22 st22 hpc22 trivial hrun22
        have hT1_16 : st16.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + k)) := by
          rw [hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
              hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT1]
        have hT6_16 : st16.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
          rw [hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
              hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT6]
        have hm23 : st23.mem = memWrite (memWrite st16.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + (k + 1)))))
            (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
          rw [hq23, hq22, hq21, hq20, hq19, hq18, hq17]
          simp [hT1_16, hT6_16, memWrite_ne (show Hop3ProdRam.t 6 ≠ Hop3ProdRam.t 1 by decide), GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
        exact ih f23 (by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23; omega)
          (k + 1) (vcur + clv.toNat) st23 hpc23 hk1Le hClOk
          (by rw [hm23, memWrite_ne (by decide), memWrite_ne (by decide),
                  hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
                  hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT5])
          (by rw [hm23, memWrite_same]) (by rw [hm23, memWrite_ne (by decide), memWrite_same])
          (by rw [hm23, memWrite_ne (by decide), memWrite_ne (by decide), hT2_16]) hrun23
      · exact clv_wrap_impossible (pc := pc + 72) (by clear * - hpcOrd; omega) hmemOrd hvcur hClBig (gl_toNat_lt_order clv) hcClv'
          f15 0 st15 hpc15 (Nat.zero_le _) hT7_15 (by rw [hm15, memWrite_same])
          (by rw [Nat.add_zero, hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT2]) hrun15

/-- Helper: certified inner claim-row reading loop (`136` instrs, `lpPc .. lpPc + 136`)
factored out of `exec_emitP2ClLoop` to keep elaboration fast and modular. -/
private theorem exec_p2_cl_loop_body {lpPc nClaims ccur0 vcur0 : Nat} {pcs : Hop3Phase2SubPcs}
    (hpcOrd : lpPc + 136 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hNcBound : ccur0 + nClaims ≤ Hop3ProdRam.maxClaims)
    (hvcur0 : vcur0 ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcLoopAll : CodeAt prog lpPc
      ((emitLoadAbs (Hop3ProdRam.t 5) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++ [insBeq 2 (lpPc + 136)]) ++
       (emitStoreR0IdxFrom Hop3ProdRam.claimArgoff (Hop3ProdRam.t 1) (Hop3ProdRam.t 2) ++
        [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
        emitStoreR0IdxFrom Hop3ProdRam.claimArglen (Hop3ProdRam.t 1) (Hop3ProdRam.t 7) ++
        emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddR 2] ++
        emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxClaimVals ++
        [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 8)) ++
       (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (lpPc + 117)] ++
        [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
        emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
        emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
        emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
        [insJmp (lpPc + 72)]) ++
       (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
        emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
        [insJmp lpPc]))) :
    ExecLeadsS prog pubIo memSize tape lpPc (lpPc + 136)
      (fun st =>
        st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat nClaims) ∧
        st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur0))
      (fun st0 st1 =>
        ∃ cls : Array (Array Goldilocks),
          cls.size = nClaims ∧
          vcur0 + (cls.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
          st1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + nClaims)) ∧
          st1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (cls.toList.flatMap Array.toList).length)) ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          (∀ i (_hi : i < cls.size),
            st1.mem (Hop3ProdRam.claimArgoff + ccur0 + i) =
              GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + claimValOffset cls i))) ∧
          (∀ i (hi : i < cls.size),
            st1.mem (Hop3ProdRam.claimArglen + ccur0 + i) =
              GoldilocksExt5.embed (Goldilocks.ofNat (cls[i]'hi).size)) ∧
          (∀ j (hj : j < (cls.toList.flatMap Array.toList).length),
            st1.mem (Hop3ProdRam.claimVals + vcur0 + j) =
              GoldilocksExt5.embed ((cls.toList.flatMap Array.toList)[j]'hj)) ∧
          MemAgreeOn (fun a =>
            (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧
            a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 6 ∧
            a ≠ Hop3ProdRam.t 7 ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
            ¬ (Hop3ProdRam.claimArgoff + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArgoff + ccur0 + nClaims) ∧
            ¬ (Hop3ProdRam.claimArglen + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArglen + ccur0 + nClaims) ∧
            ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + (cls.toList.flatMap Array.toList).length))
            st0.mem st1.mem) := by
  intro fuel st0 hpc0 ⟨hT50, hT60, hT10, hT20⟩ hrun0
  have ⟨p2, hcTail, l2⟩ := codeAt_peel_p2 hcLoopAll (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length]) (nx := 117) (ny := 19) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p1, hcClv, l1⟩ := codeAt_peel_p2 p2 l2 (nx := 72) (ny := 45) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2])
  have ⟨hcGuard, hcHdr, _⟩ := codeAt_peel_p2 p1 l1 (nx := 8) (ny := 64) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length])
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2 hcGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd6, lg1⟩ := codeAt_peel_p2 g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLd5, hcGMv2, _⟩ := codeAt_peel_p2 g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨h9, hcHSt8, lh9⟩ := codeAt_peel_p2 hcHdr (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length]) (nx := 59) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h8, hcHM0, lh8⟩ := codeAt_peel_p2 h9 lh9 (nx := 58) (ny := 1) rfl
  have ⟨h7, hcHLe, lh7⟩ := codeAt_peel_p2 h8 lh8 (nx := 43) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨h6, hcHStS0, lh6⟩ := codeAt_peel_p2 h7 lh7 (nx := 38) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h5, hcHAdd, lh5⟩ := codeAt_peel_p2 h6 lh6 (nx := 37) (ny := 1) rfl
  have ⟨h4, hcHLd7, lh4⟩ := codeAt_peel_p2 h5 lh5 (nx := 34) (ny := 3) (emitLoadAbs_len _)
  have ⟨h3, hcHMv2, lh3⟩ := codeAt_peel_p2 h4 lh4 (nx := 33) (ny := 1) rfl
  have ⟨h2, hcHLd2, lh2⟩ := codeAt_peel_p2 h3 lh3 (nx := 30) (ny := 3) (emitLoadAbs_len _)
  have ⟨h1, hcHStLen, lh1⟩ := codeAt_peel_p2 h2 lh2 (nx := 18) (ny := 12) (emitStoreR0IdxFrom_len_p2 _ _ _)
  have ⟨h0, hcHSt7, lh0⟩ := codeAt_peel_p2 h1 lh1 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcHStOff, hcHRd, _⟩ := codeAt_peel_p2 h0 lh0 (nx := 12) (ny := 1) rfl
  have ⟨t5, hcTJmp, lt5⟩ := codeAt_peel_p2 hcTail (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 18) (ny := 1) rfl
  have ⟨t4, hcTSt6, lt4⟩ := codeAt_peel_p2 t5 lt5 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨t3, hcTAdd6, lt3⟩ := codeAt_peel_p2 t4 lt4 (nx := 12) (ny := 1) rfl
  have ⟨t2, hcTLd6, lt2⟩ := codeAt_peel_p2 t3 lt3 (nx := 9) (ny := 3) (emitLoadAbs_len _)
  have ⟨t1, hcTSt1, lt1⟩ := codeAt_peel_p2 t2 lt2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcTLd1, hcTAdd1, _⟩ := codeAt_peel_p2 t1 lt1 (nx := 3) (ny := 1) rfl
  clear hcLoopAll p2 l2 p1 l1 hcGuard hcHdr hcTail g2 lg2 g1 lg1 h9 lh9 h8 lh8 h7 lh7 h6 lh6 h5 lh5 h4 lh4 h3 lh3 h2 lh2 h1 lh1 h0 lh0 t5 lt5 t4 lt4 t3 lt3 t2 lt2 t1 lt1
  let ClFrame (vLen : Nat) : Nat → Prop := fun a =>
    (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧
    a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 6 ∧
    a ≠ Hop3ProdRam.t 7 ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
    ¬ (Hop3ProdRam.claimArgoff + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArgoff + ccur0 + nClaims) ∧
    ¬ (Hop3ProdRam.claimArglen + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArglen + ccur0 + nClaims) ∧
    ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + vLen)
  let Inv : VmState → Prop := fun st =>
    ∃ (k : Nat) (cls : Array (Array Goldilocks)),
      k ≤ nClaims ∧ cls.size = k ∧
      vcur0 + (cls.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
      st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + k)) ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (cls.toList.flatMap Array.toList).length)) ∧
      st.mem Ram.SP = st0.mem Ram.SP ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      (∀ i (hi : i < cls.size),
        st.mem (Hop3ProdRam.claimArgoff + ccur0 + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + claimValOffset cls i))) ∧
      (∀ i (hi : i < cls.size),
        st.mem (Hop3ProdRam.claimArglen + ccur0 + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat (cls[i]'hi).size)) ∧
      (∀ j (hj : j < (cls.toList.flatMap Array.toList).length),
        st.mem (Hop3ProdRam.claimVals + vcur0 + j) = GoldilocksExt5.embed ((cls.toList.flatMap Array.toList)[j]'hj)) ∧
      MemAgreeOn (ClFrame (cls.toList.flatMap Array.toList).length) st0.mem st.mem
  let Done : VmState → Prop := fun st =>
    ∃ cls : Array (Array Goldilocks),
      cls.size = nClaims ∧
      vcur0 + (cls.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + nClaims)) ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (cls.toList.flatMap Array.toList).length)) ∧
      st.mem Ram.SP = st0.mem Ram.SP ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      (∀ i (hi : i < cls.size),
        st.mem (Hop3ProdRam.claimArgoff + ccur0 + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + claimValOffset cls i))) ∧
      (∀ i (hi : i < cls.size),
        st.mem (Hop3ProdRam.claimArglen + ccur0 + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat (cls[i]'hi).size)) ∧
      (∀ j (hj : j < (cls.toList.flatMap Array.toList).length),
        st.mem (Hop3ProdRam.claimVals + vcur0 + j) = GoldilocksExt5.embed ((cls.toList.flatMap Array.toList)[j]'hj)) ∧
      MemAgreeOn (ClFrame (cls.toList.flatMap Array.toList).length) st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = lpPc → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = lpPc + 136 ∧ Done st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = lpPc ∧ Inv st' ∧
        (∀ sEnd, Done sEnd → Done sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨k, cls, hkLe, hclsSz, hvLe, hT6L, hT1L, hT2L, hSPL, hB2L, hArgOffMem, hArgLenMem, hCvMem, hFrL⟩ hrunL
    set vLen := (cls.toList.flatMap Array.toList).length
    have hT5L : st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat nClaims) := by
      rw [hFrL _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩, hT50]
    obtain ⟨f0, stg0, hf0, hs0, hpc0', hq0, hrun0'⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLd5 f st hpcL trivial hrunL
    obtain ⟨f1, stg1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) f0 stg0 hpc0' trivial hrun0'
    obtain ⟨f2, stg2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcGLd6 f1 stg1 hpc1 trivial hrun1
    obtain ⟨f3, stg3, hf3, hs3, hrun3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := lpPc + 136) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpc2 hrun2
    rcases hbr with ⟨hEq, hstg3⟩ | ⟨hNe, hstg3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT5L, hT6L, GoldilocksExt5.embed] at hEq
      have hkEq : k = nClaims := gl_ofNat_inj_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxClaims at *; omega))
        (lt_ord_p2 (by unfold Hop3ProdRam.maxClaims at *; omega)) hEq
      subst hkEq
      have hm3 : stg3.mem = st.mem := by simp only [hstg3, hq2, hq1, hq0, VmState.setReg]
      exact Or.inl ⟨f3, stg3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
        by rw [hstg3], ⟨cls, hclsSz, hvLe, by rw [hm3, hT1L], by rw [hm3, hT2L], by rw [hm3, hSPL], by rw [hm3, hB2L],
          fun i hi => by rw [hm3]; exact hArgOffMem i hi,
          fun i hi => by rw [hm3]; exact hArgLenMem i hi,
          fun j hj => by rw [hm3]; exact hCvMem j hj, fun a ha => by rw [hm3, hFrL a ha]⟩, hrun3⟩
    · rw [hq2, hq1, hq0] at hNe
      simp only [VmState.getReg, VmState.setReg, hT5L, hT6L, GoldilocksExt5.embed] at hNe
      have hkLt : k < nClaims := by
        by_contra hge
        have hEq : k = nClaims := by omega
        exact hNe (by rw [hEq])
      have hm3 : stg3.mem = st.mem := by simp only [hstg3, hq2, hq1, hq0, VmState.setReg]
      have hT1_3 : (stg3.mem (Hop3ProdRam.t 1)).c0.toNat = ccur0 + k := by
        rw [hm3, hT1L]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxClaims at *; omega))
      obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hm4, _⟩, hrun4⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcHStOff f3 stg3 (by rw [hstg3])
          (by show (stg3.mem (Hop3ProdRam.t 1)).c0.toNat + Hop3ProdRam.claimArgoff < Goldilocks.order
              rw [hT1_3]; exact lt_ord_p2 (by unfold Hop3ProdRam.claimArgoff Hop3ProdRam.maxClaims at *; omega)) hrun3
      obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨clv, hq5⟩, hrun5⟩ := exec_readWitScalar_ex (codeAt_head hcHRd) f4 st4 hpc4 trivial hrun4
      obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcHSt7 f5 st5 hpc5 trivial hrun5
      have hm6 : st6.mem = memWrite st4.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed clv) := by rw [hq6, hq5]
      have hT1_6 : (st6.mem (Hop3ProdRam.t 1)).c0.toNat = ccur0 + k := by
        rw [hm6, memWrite_ne (by decide), hm4, hT1_3, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega), hm3, hT1L]
        exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by unfold Hop3ProdRam.maxClaims at *; omega))
      obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hm7, _⟩, hrun7⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcHStLen f6 st6 hpc6
          (by show (st6.mem (Hop3ProdRam.t 1)).c0.toNat + Hop3ProdRam.claimArglen < Goldilocks.order
              rw [hT1_6]; exact lt_ord_p2 (by unfold Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims at *; omega)) hrun6
      have hKeep7 : ∀ a, a ≠ Hop3ProdRam.t 7 → a ≠ ccur0 + k + Hop3ProdRam.claimArgoff → a ≠ ccur0 + k + Hop3ProdRam.claimArglen →
          st7.mem a = st.mem a := fun a h7 ho hl => by
        rw [hm7, hT1_6, memWrite_ne hl, hm6, memWrite_ne h7, hm4, hT1_3, memWrite_ne ho, hm3]
      obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcHLd2 f7 st7 hpc7 trivial hrun7
      obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcHMv2) f8 st8 hpc8 trivial hrun8
      obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcHLd7 f9 st9 hpc9 trivial hrun9
      obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ := exec_addR 2 (by decide) (codeAt_head hcHAdd) f10 st10 hpc10 trivial hrun10
      obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcHStS0 f11 st11 hpc11 trivial hrun11
      have hT7_7 : st7.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed clv := by
        rw [hm7, hT1_6, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega), hm6, memWrite_same]
      have hT2_7 : st7.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + vLen)) := by
        rw [hKeep7 (Hop3ProdRam.t 2) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)
          (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega), hT2L]
      have hm12 : st12.mem = memWrite st7.mem StdRam.S0 (GoldilocksExt5.embed (clv.add (Goldilocks.ofNat (vcur0 + vLen)))) := by
        rw [hq12, hq11, hq10, hq9, hq8]
        simp [VmState.setReg, VmState.getReg, hT2_7, hT7_7, GoldilocksExt5.embed]
      obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨hSumLe, hFr13⟩, hrun13⟩ :=
        exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcHLe f12 st12 hpc12 trivial hrun12
      obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ := exec_moviNat 0 (codeAt_head hcHM0) f13 st13 hpc13 trivial hrun13
      obtain ⟨f15, st15, hf15, hs15, hpc15, hq15, hrun15⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcHSt8 f14 st14 hpc14 trivial hrun14
      have hm15 : st15.mem = memWrite st13.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hq15, hq14]
      have hKeep15 : ∀ a, (a = 42 ∨ StdRam.APP_BASE ≤ a) → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 8 →
          a ≠ ccur0 + k + Hop3ProdRam.claimArgoff → a ≠ ccur0 + k + Hop3ProdRam.claimArglen → st15.mem a = st.mem a := fun a ha h7 h8 ho hl => by
        rw [hm15, memWrite_ne h8, hFr13 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
            hm12, memWrite_ne (by unfold StdRam.S0 StdRam.APP_BASE at *; omega), hKeep7 a h7 ho hl]
      have hT7_15 : st15.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat clv.toNat) := by
        rw [hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide), hT7_7, gl_ofNat_toNat]
      have hSumLe' : ((Goldilocks.ofNat (vcur0 + vLen)).add (Goldilocks.ofNat clv.toNat)).toNat ≤ Hop3ProdRam.maxClaimVals := by
        rw [hm12, memWrite_same] at hSumLe
        simpa only [GoldilocksExt5.embed, gl_ofNat_toNat, gl_add_comm_p2] using hSumLe
      have hcClv' : CodeAt prog (lpPc + 72)
          (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (lpPc + 72 + 45)] ++
           [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
           emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
           emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
           emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++ [insJmp (lpPc + 72)]) := by
        rw [show lpPc + 72 + 45 = lpPc + 117 by omega]; exact hcClv
      have hClOk : vcur0 + vLen + clv.toNat ≤ Hop3ProdRam.maxClaimVals := by
        rcases add_mod_le_cases hvLe (gl_toNat_lt_order clv) (by decide) hSumLe' with hOk | hBig
        · exact hOk
        · exfalso
          exact clv_wrap_impossible (pc := lpPc + 72) (by clear * - hpcOrd; omega) hmemOrd hvLe hBig (gl_toNat_lt_order clv) hcClv'
            f15 0 st15 hpc15 (Nat.zero_le _) hT7_15 (by rw [hm15, memWrite_same])
            (by rw [Nat.add_zero, hKeep15 _ (by decide) (by decide) (by decide)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega), hT2L]) hrun15
      obtain ⟨f16, st16, hf16, hs16, hpc16, ⟨vals, hvalSz, hT2_16, hValMem16, hFr16⟩, hrun16⟩ :=
        exec_p2_clv_loop (pc := lpPc + 72) (clLen := clv.toNat) (vcur0 := vcur0 + vLen) (by clear * - hpcOrd; omega) hClOk hcClv' f15 st15 hpc15
          ⟨hT7_15, by rw [hm15, memWrite_same],
           by rw [hKeep15 _ (by decide) (by decide) (by decide)
               (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)
               (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega), hT2L]⟩ hrun15
      obtain ⟨f17, st17, hf17, hs17, hpc17, hq17, hrun17⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcTLd1 f16 st16 (by clear * - hpc16; omega) trivial hrun16
      obtain ⟨f18, st18, hf18, hs18, hpc18, hq18, hrun18⟩ := exec_addi 1 (codeAt_head hcTAdd1) f17 st17 hpc17 trivial hrun17
      obtain ⟨f19, st19, hf19, hs19, hpc19, hq19, hrun19⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcTSt1 f18 st18 hpc18 trivial hrun18
      obtain ⟨f20, st20, hf20, hs20, hpc20, hq20, hrun20⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcTLd6 f19 st19 hpc19 trivial hrun19
      obtain ⟨f21, st21, hf21, hs21, hpc21, hq21, hrun21⟩ := exec_addi 1 (codeAt_head hcTAdd6) f20 st20 hpc20 trivial hrun20
      obtain ⟨f22, st22, hf22, hs22, hpc22, hq22, hrun22⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcTSt6 f21 st21 hpc21 trivial hrun21
      obtain ⟨f23, st23, hf23, hs23, hpc23, hq23, hrun23⟩ :=
        exec_jmp (pc := lpPc + 135) (target := lpPc) (by clear * - hpcOrd; omega) (codeAt_head hcTJmp) f22 st22 hpc22 trivial hrun22
      have hT1_16 : st16.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + k)) := by
        rw [hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
            hKeep15 _ (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)
              (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega), hT1L]
      have hT6_16 : st16.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
        rw [hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
            hKeep15 _ (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)
              (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega), hT6L]
      have hm23 : st23.mem = memWrite (memWrite st16.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + (k + 1)))))
          (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
        rw [hq23, hq22, hq21, hq20, hq19, hq18, hq17]
        simp [hT1_16, hT6_16, memWrite_ne (show Hop3ProdRam.t 6 ≠ Hop3ProdRam.t 1 by decide), GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
      have hFlatPush : (cls.push vals).toList.flatMap Array.toList = cls.toList.flatMap Array.toList ++ vals.toList := by
        simp [Array.toList_push, List.flatMap_append]
      have hLenPush : ((cls.push vals).toList.flatMap Array.toList).length = vLen + clv.toNat := by
        rw [hFlatPush, List.length_append, show vals.toList.length = clv.toNat by rw [Array.length_toList, hvalSz]]
      refine Or.inr ⟨f23, st23,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hs17 hs18 hs19 hs20 hs21 hs22 hs23; omega,
        hpc23, ⟨k + 1, cls.push vals, by omega, by simp [hclsSz], by rw [hLenPush]; omega,
          by rw [hm23, memWrite_same],
          by rw [hm23, memWrite_ne (by decide), memWrite_same],
          by rw [hLenPush, hm23, memWrite_ne (by decide), memWrite_ne (by decide), hT2_16, ← Nat.add_assoc],
          by rw [hm23, memWrite_ne (by decide), memWrite_ne (by decide),
                 hFr16 _ ⟨by decide, by decide, by decide, by unfold Ram.SP Hop3ProdRam.claimVals; omega⟩,
                 hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide),
                 hKeep7 _ (by decide) (by unfold Ram.SP Hop3ProdRam.claimArgoff; omega) (by unfold Ram.SP Hop3ProdRam.claimArglen; omega), hSPL],
          by rw [hm23, memWrite_ne (by decide), memWrite_ne (by decide),
                 hFr16 _ ⟨by decide, by decide, by decide, by unfold Ram.B2_NEXT_H Hop3ProdRam.claimVals; omega⟩,
                 hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide),
                 hKeep7 _ (by decide) (by unfold Ram.B2_NEXT_H Hop3ProdRam.claimArgoff; omega) (by unfold Ram.B2_NEXT_H Hop3ProdRam.claimArglen; omega), hB2L],
          ?_, ?_, ?_, ?_⟩, fun _ h => h, hrun23⟩
      · intro i hi
        have h1 : Hop3ProdRam.t 6 < Hop3ProdRam.claimArgoff := by decide
        have h2 : Hop3ProdRam.t 1 < Hop3ProdRam.claimArgoff := by decide
        have h3 : Hop3ProdRam.t 2 < Hop3ProdRam.claimArgoff := by decide
        have h4 : Hop3ProdRam.t 7 < Hop3ProdRam.claimArgoff := by decide
        have h5 : Hop3ProdRam.t 8 < Hop3ProdRam.claimArgoff := by decide
        have h6 : Hop3ProdRam.t 9 < Hop3ProdRam.claimArgoff := by decide
        have h7 : StdRam.APP_BASE ≤ Hop3ProdRam.claimArgoff := by decide
        have h8 : Hop3ProdRam.claimArgoff + Hop3ProdRam.maxClaims ≤ Hop3ProdRam.claimArglen := by decide
        have h9 : Hop3ProdRam.claimArgoff + Hop3ProdRam.maxClaims ≤ Hop3ProdRam.claimVals := by decide
        have hiBound : ccur0 + i < Hop3ProdRam.maxClaims := by clear * - hi hclsSz hkLt hNcBound; rw [Array.size_push] at hi; omega
        by_cases hilt : i < k
        · have hiCls : i < cls.size := by clear * - hilt hclsSz; omega
          rw [claimValOffset_push_lt hiCls,
              hm23, memWrite_ne (by clear * - h1; omega), memWrite_ne (by clear * - h2; omega),
              hFr16 _ ⟨by clear * - h3; omega, by clear * - h5; omega, by clear * - h6; omega,
                by clear * - h9 hiBound; omega⟩,
              hKeep15 _ (by clear * - h7; omega) (by clear * - h4; omega) (by clear * - h5; omega)
                (by clear * - hilt; omega) (by clear * - h8 hiBound; omega)]
          exact hArgOffMem i hiCls
        · have hiEq : i = cls.size := by clear * - hi hilt hclsSz; rw [Array.size_push] at hi; omega
          subst hiEq
          have ha0 : Ram.ARG0 < Hop3ProdRam.claimArgoff := by decide
          have ha1 : Ram.ARG1 < Hop3ProdRam.claimArgoff := by decide
          have hs0 : StdRam.S0 < Hop3ProdRam.claimArgoff := by decide
          rw [claimValOffset_push_eq,
              hm23, memWrite_ne (by clear * - h1; omega), memWrite_ne (by clear * - h2; omega),
              hFr16 _ ⟨by clear * - h3; omega, by clear * - h5; omega, by clear * - h6; omega,
                by clear * - h9 hiBound; omega⟩,
              hm15, memWrite_ne (by clear * - h5; omega),
              hFr13 _ ⟨by clear * - ha0; omega, by clear * - ha1; omega⟩,
              hm12, memWrite_ne (by clear * - hs0; omega),
              hm7, hT1_6, memWrite_ne (by clear * - h8 hiBound; omega),
              hm6, memWrite_ne (by clear * - h4; omega),
              hm4, hT1_3, show Hop3ProdRam.claimArgoff + ccur0 + cls.size = ccur0 + k + Hop3ProdRam.claimArgoff by clear * - hclsSz; omega,
              memWrite_same, hm3, hT2L]
          rfl
      · intro i hi
        have h1 : Hop3ProdRam.t 6 < Hop3ProdRam.claimArglen := by decide
        have h2 : Hop3ProdRam.t 1 < Hop3ProdRam.claimArglen := by decide
        have h3 : Hop3ProdRam.t 2 < Hop3ProdRam.claimArglen := by decide
        have h4 : Hop3ProdRam.t 7 < Hop3ProdRam.claimArglen := by decide
        have h5 : Hop3ProdRam.t 8 < Hop3ProdRam.claimArglen := by decide
        have h6 : Hop3ProdRam.t 9 < Hop3ProdRam.claimArglen := by decide
        have h7 : StdRam.APP_BASE ≤ Hop3ProdRam.claimArglen := by decide
        have h8 : Hop3ProdRam.claimArgoff + Hop3ProdRam.maxClaims ≤ Hop3ProdRam.claimArglen := by decide
        have h9 : Hop3ProdRam.claimArglen + Hop3ProdRam.maxClaims ≤ Hop3ProdRam.claimVals := by decide
        have hiBound : ccur0 + i < Hop3ProdRam.maxClaims := by clear * - hi hclsSz hkLt hNcBound; rw [Array.size_push] at hi; omega
        have hkBound : ccur0 + k < Hop3ProdRam.maxClaims := by clear * - hkLt hNcBound; omega
        by_cases hilt : i < k
        · have hiCls : i < cls.size := by clear * - hilt hclsSz; omega
          have hElem : (cls.push vals)[i]'hi = cls[i]'hiCls := Array.getElem_push_lt hiCls
          rw [hElem,
              hm23, memWrite_ne (by clear * - h1; omega), memWrite_ne (by clear * - h2; omega),
              hFr16 _ ⟨by clear * - h3; omega, by clear * - h5; omega, by clear * - h6; omega,
                by clear * - h9 hiBound; omega⟩,
              hKeep15 _ (by clear * - h7; omega) (by clear * - h4; omega) (by clear * - h5; omega)
                (by clear * - h8 hkBound; omega) (by clear * - hilt; omega)]
          exact hArgLenMem i hiCls
        · have hiEq : i = cls.size := by clear * - hi hilt hclsSz; rw [Array.size_push] at hi; omega
          subst hiEq
          have ha0 : Ram.ARG0 < Hop3ProdRam.claimArglen := by decide
          have ha1 : Ram.ARG1 < Hop3ProdRam.claimArglen := by decide
          have hs0 : StdRam.S0 < Hop3ProdRam.claimArglen := by decide
          have hElem : (cls.push vals)[cls.size]'hi = vals := Array.getElem_push_eq
          rw [hElem, hvalSz,
              hm23, memWrite_ne (by clear * - h1; omega), memWrite_ne (by clear * - h2; omega),
              hFr16 _ ⟨by clear * - h3; omega, by clear * - h5; omega, by clear * - h6; omega,
                by clear * - h9 hiBound; omega⟩,
              hm15, memWrite_ne (by clear * - h5; omega),
              hFr13 _ ⟨by clear * - ha0; omega, by clear * - ha1; omega⟩,
              hm12, memWrite_ne (by clear * - hs0; omega),
              hm7, hT1_6, show Hop3ProdRam.claimArglen + ccur0 + cls.size = ccur0 + k + Hop3ProdRam.claimArglen by clear * - hclsSz; omega,
              memWrite_same, hm6, memWrite_same, gl_ofNat_toNat]
          rfl
      · intro j hj
        by_cases hjlt : j < vLen
        · have hElem : ((cls.push vals).toList.flatMap Array.toList)[j]'hj = (cls.toList.flatMap Array.toList)[j]'hjlt := by
            simp only [hFlatPush]; exact List.getElem_append_left hjlt
          rw [hElem, hm23, memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hFr16 _ ⟨by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega, by omega⟩,
              hKeep15 _ (by unfold Hop3ProdRam.claimVals StdRam.APP_BASE; omega)
                (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                (by unfold Hop3ProdRam.claimVals Hop3ProdRam.claimArgoff Hop3ProdRam.maxClaims at *; omega)
                (by unfold Hop3ProdRam.claimVals Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims at *; omega)]
          exact hCvMem j hjlt
        · have hj2 : j - vLen < clv.toNat := by rw [hLenPush] at hj; omega
          have hElem : ((cls.push vals).toList.flatMap Array.toList)[j]'hj = vals[j - vLen]'(by omega) := by
            simp only [hFlatPush]; rw [List.getElem_append_right (by omega)]; rfl
          rw [hElem, hm23, memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              memWrite_ne (by unfold Hop3ProdRam.claimVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              show Hop3ProdRam.claimVals + vcur0 + j = Hop3ProdRam.claimVals + (vcur0 + vLen) + (j - vLen) by omega]
          exact hValMem16 (j - vLen) hj2
      · intro a ⟨haApp, h1, h2, h6, h7, h8, h9, hao, hal, hcv⟩
        rw [hLenPush] at hcv
        rw [hm23, memWrite_ne h6, memWrite_ne h1,
            hFr16 a ⟨h2, h8, h9, fun ⟨hlo, hhi⟩ => hcv ⟨by omega, by omega⟩⟩,
            hKeep15 a haApp h7 h8 (fun h => hao (by omega)) (fun h => hal (by omega)),
            hFrL a ⟨haApp, h1, h2, h6, h7, h8, h9, hao, hal, fun ⟨hlo, hhi⟩ => hcv ⟨hlo, by omega⟩⟩]
  have hInv0 : Inv st0 :=
    ⟨0, #[], Nat.zero_le _, rfl, by simpa using hvcur0, hT60,
      by simpa using hT10, by simpa using hT20, rfl, rfl,
      fun _ hi => by simp at hi, fun _ hi => by simp at hi, fun _ hj => by simp at hj,
      fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := lpPc) (pcExit := lpPc + 136) Inv (fun _ s => Done s) hStep fuel st0 hpc0 hInv0 hrun0

/-- **Certified `p2_cl_loop` (`200` instrs):**
Reads `claims` for shard `s`, advancing `claim_cur` (`t[1]`) and `claim_val_cur` (`t[2]`),
and storing `CLAIM_ARGOFF`, `CLAIM_ARGLEN`, and `CLAIM_VALS[vcur0 .. vcur1]` cleanly! -/
theorem exec_emitP2ClLoop {pc s ccur0 vcur0 : Nat} {pcs : Hop3Phase2SubPcs}
    (hpcOrd : pc + 200 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hsLt : s < 8)
    (hccur0 : ccur0 ≤ Hop3ProdRam.maxClaims)
    (hvcur0 : vcur0 ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ClLoop pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 200)
      (fun st =>
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur0))
      (fun st0 st1 =>
        ∃ claims : Array (Array Goldilocks),
          ccur0 + claims.size ≤ Hop3ProdRam.maxClaims ∧
          vcur0 + (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
          st1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + claims.size)) ∧
          st1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (claims.toList.flatMap Array.toList).length)) ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          st1.mem (Hop3ProdRam.claimsOff + s) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
          st1.mem (Hop3ProdRam.claimsCnt + s) = GoldilocksExt5.embed (Goldilocks.ofNat claims.size) ∧
          (∀ i (_hi : i < claims.size),
            st1.mem (Hop3ProdRam.claimArgoff + ccur0 + i) =
              GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + claimValOffset claims i))) ∧
          (∀ i (hi : i < claims.size),
            st1.mem (Hop3ProdRam.claimArglen + ccur0 + i) =
              GoldilocksExt5.embed (Goldilocks.ofNat (claims[i]'hi).size)) ∧
          (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
            st1.mem (Hop3ProdRam.claimVals + vcur0 + j) =
              GoldilocksExt5.embed ((claims.toList.flatMap Array.toList)[j]'hj)) ∧
          MemAgreeOn (fun a =>
            (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧
            a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧
            a ≠ Hop3ProdRam.t 7 ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
            a ≠ Hop3ProdRam.claimsOff + s ∧ a ≠ Hop3ProdRam.claimsCnt + s ∧
            ¬ (Hop3ProdRam.claimArgoff + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArgoff + ccur0 + claims.size) ∧
            ¬ (Hop3ProdRam.claimArglen + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArglen + ccur0 + claims.size) ∧
            ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + (claims.toList.flatMap Array.toList).length)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hT0, hT1, hT2⟩ hrun0
  have hlen := emitP2ClLoop_length pc pcs
  unfold emitP2ClLoop at hcode hlen; dsimp only at hcode hlen
  have ⟨hcShHdr, hcLoopAll, _⟩ := codeAt_peel_p2 hcode hlen (nx := 64) (ny := 136)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length])
  have ⟨sh9, hcShSt6, lsh9⟩ := codeAt_peel_p2 hcShHdr (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2, emitAssertLeImm_length]) (nx := 59) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨sh8, hcShM0, lsh8⟩ := codeAt_peel_p2 sh9 lsh9 (nx := 58) (ny := 1) rfl
  have ⟨sh7, hcShLe, lsh7⟩ := codeAt_peel_p2 sh8 lsh8 (nx := 43) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨sh6, hcShStS0, lsh6⟩ := codeAt_peel_p2 sh7 lsh7 (nx := 38) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨sh5, hcShAdd, lsh5⟩ := codeAt_peel_p2 sh6 lsh6 (nx := 37) (ny := 1) rfl
  have ⟨sh4, hcShLd5, lsh4⟩ := codeAt_peel_p2 sh5 lsh5 (nx := 34) (ny := 3) (emitLoadAbs_len _)
  have ⟨sh3, hcShMv2, lsh3⟩ := codeAt_peel_p2 sh4 lsh4 (nx := 33) (ny := 1) rfl
  have ⟨sh2, hcShLd1, lsh2⟩ := codeAt_peel_p2 sh3 lsh3 (nx := 30) (ny := 3) (emitLoadAbs_len _)
  have ⟨sh1, hcShStCnt, lsh1⟩ := codeAt_peel_p2 sh2 lsh2 (nx := 18) (ny := 12) (emitStoreR0IdxFrom_len_p2 _ _ _)
  have ⟨sh0, hcShSt5, lsh0⟩ := codeAt_peel_p2 sh1 lsh1 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcShStOff, hcShRd, _⟩ := codeAt_peel_p2 sh0 lsh0 (nx := 12) (ny := 1) rfl
  have hT0ToNat : (st0.mem (Hop3ProdRam.t 0)).c0.toNat = s := by rw [hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega))
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, ⟨_, hma0, _⟩, hruna0⟩ :=
    exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcShStOff fuel st0 hpc
      (by show (st0.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.claimsOff < Goldilocks.order
          rw [hT0ToNat]; exact lt_ord_p2 (by unfold Hop3ProdRam.claimsOff; omega)) hrun0
  have hma0' : sta0.mem = memWrite st0.mem (Hop3ProdRam.claimsOff + s) (GoldilocksExt5.embed (Goldilocks.ofNat ccur0)) := by
    rw [hma0, hT0ToNat, Nat.add_comm s Hop3ProdRam.claimsOff, hT1]; rfl
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨ncv, hqa1⟩, hruna1⟩ := exec_readWitScalar_ex (codeAt_head hcShRd) fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcShSt5 fa1 sta1 hpca1 trivial hruna1
  have hma2 : sta2.mem = memWrite sta0.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed ncv) := by rw [hqa2, hqa1]
  have hT0_2 : (sta2.mem (Hop3ProdRam.t 0)).c0.toNat = s := by
    rw [hma2, memWrite_ne (by decide), hma0', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega), hT0]
    exact gl_toNat_ofNat_of_lt (lt_ord_p2 (by omega))
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, hma3, _⟩, hruna3⟩ :=
    exec_emitStoreR0IdxFrom (lt_ord_p2 (by decide)) (lt_ord_p2 (by decide)) hcShStCnt fa2 sta2 hpca2
      (by show (sta2.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.claimsCnt < Goldilocks.order
          rw [hT0_2]; exact lt_ord_p2 (by unfold Hop3ProdRam.claimsCnt; omega)) hruna2
  have hma3' : sta3.mem = memWrite sta2.mem (Hop3ProdRam.claimsCnt + s) (GoldilocksExt5.embed ncv) := by
    rw [hma3, hT0_2, Nat.add_comm s Hop3ProdRam.claimsCnt, hma2, memWrite_same]; rfl
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcShLd1 fa3 sta3 hpca3 trivial hruna3
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcShMv2) fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_emitLoadAbs (lt_ord_p2 (by decide)) hcShLd5 fa5 sta5 hpca5 trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ := exec_addR 2 (by decide) (codeAt_head hcShAdd) fa6 sta6 hpca6 trivial hruna6
  obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, hqa8, hruna8⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcShStS0 fa7 sta7 hpca7 trivial hruna7
  have hT1_3 : sta3.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) := by
    rw [hma3', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega),
        hma2, memWrite_ne (by decide), hma0', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega), hT1]
  have hT5_3 : sta3.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed ncv := by
    rw [hma3', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega), hma2, memWrite_same]
  have hma8 : sta8.mem = memWrite sta3.mem StdRam.S0 (GoldilocksExt5.embed (ncv.add (Goldilocks.ofNat ccur0))) := by
    rw [hqa8, hqa7, hqa6, hqa5, hqa4]; simp [VmState.setReg, VmState.getReg, hT1_3, hT5_3, GoldilocksExt5.embed]
  obtain ⟨fa9, sta9, hfa9, hsa9, hpca9, ⟨hNcLe', hFra9⟩, hruna9⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2 (by decide)) (by decide) hSubs.cAssertU32Lt hcShLe fa8 sta8 hpca8 trivial hruna8
  obtain ⟨fa10, sta10, hfa10, hsa10, hpca10, hqa10, hruna10⟩ := exec_moviNat 0 (codeAt_head hcShM0) fa9 sta9 hpca9 trivial hruna9
  obtain ⟨fa11, sta11, hfa11, hsa11, hpca11, hqa11, hruna11⟩ := exec_emitStoreR0Abs (lt_ord_p2 (by decide)) hcShSt6 fa10 sta10 hpca10 trivial hruna10
  have hma11 : sta11.mem = memWrite sta9.mem (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hqa11, hqa10]
  have hApp11 : ∀ a, (a = 42 ∨ StdRam.APP_BASE ≤ a) → a ≠ Hop3ProdRam.t 5 → a ≠ Hop3ProdRam.t 6 →
      a ≠ Hop3ProdRam.claimsOff + s → a ≠ Hop3ProdRam.claimsCnt + s → sta11.mem a = st0.mem a := fun a ha h5 h6 hoff hcnt => by
    rw [hma11, memWrite_ne h6, hFra9 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
        hma8, memWrite_ne (by unfold StdRam.S0 StdRam.APP_BASE at *; omega),
        hma3', memWrite_ne hcnt, hma2, memWrite_ne h5, hma0', memWrite_ne hoff]
  have hT5_11 : sta11.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat ncv.toNat) := by
    rw [hma11, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_ne (by decide), hT5_3, gl_ofNat_toNat]
  have hNcLe'' : ((Goldilocks.ofNat ccur0).add (Goldilocks.ofNat ncv.toNat)).toNat ≤ Hop3ProdRam.maxClaims := by
    rw [hma8, memWrite_same] at hNcLe'
    simpa only [GoldilocksExt5.embed, gl_ofNat_toNat, gl_add_comm_p2] using hNcLe'
  have hcLoopAll' : CodeAt prog (pc + 64)
      ((emitLoadAbs (Hop3ProdRam.t 5) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++ [insBeq 2 (pc + 64 + 136)]) ++
       (emitStoreR0IdxFrom Hop3ProdRam.claimArgoff (Hop3ProdRam.t 1) (Hop3ProdRam.t 2) ++
        [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
        emitStoreR0IdxFrom Hop3ProdRam.claimArglen (Hop3ProdRam.t 1) (Hop3ProdRam.t 7) ++
        emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddR 2] ++
        emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxClaimVals ++
        [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 8)) ++
       (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 8) ++ [insBeq 2 (pc + 64 + 117)] ++
        [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
        emitStoreR0IdxFrom Hop3ProdRam.claimVals (Hop3ProdRam.t 2) (Hop3ProdRam.t 9) ++
        emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
        emitLoadAbs (Hop3ProdRam.t 8) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++ [insJmp (pc + 64 + 72)]) ++
       (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
        emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++ [insJmp (pc + 64)])) := by
    rw [show pc + 64 + 136 = pc + 200 by omega, show pc + 64 + 117 = pc + 181 by omega, show pc + 64 + 72 = pc + 136 by omega]
    exact hcLoopAll
  have hNcBound : ccur0 + ncv.toNat ≤ Hop3ProdRam.maxClaims := by
    rcases add_mod_le_cases hccur0 (gl_toNat_lt_order ncv) (by decide) hNcLe'' with hOk | hBig
    · exact hOk
    · exfalso
      exact cl_wrap_impossible (pc := pc + 64) (by clear * - hpcOrd; omega) hmemOrd hccur0 hBig (gl_toNat_lt_order ncv) hSubs hcLoopAll'
        fa11 0 vcur0 sta11 hpca11 (Nat.zero_le _) hvcur0 hT5_11 (by rw [hma11, memWrite_same])
        (by rw [Nat.add_zero, hApp11 _ (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega), hT1])
        (by rw [hApp11 _ (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega), hT2]) hruna11
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨cls, hclsSz, hvLe, hT1L, hT2L, hSPL, hB2L, hArgOffMem, hArgLenMem, hCvMem, hFrL⟩, hrunL⟩ :=
    exec_p2_cl_loop_body (lpPc := pc + 64) (nClaims := ncv.toNat) (ccur0 := ccur0) (vcur0 := vcur0)
      (by clear * - hpcOrd; omega) hmemOrd hNcBound hvcur0 hSubs hcLoopAll' fa11 sta11 hpca11
      ⟨hT5_11, by rw [hma11, memWrite_same],
       by rw [hApp11 _ (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega), hT1],
       by rw [hApp11 _ (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega), hT2]⟩ hruna11
  exact ⟨fL, stL, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfa10 hfa11 hfL; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsa10 hsa11 hsL; omega,
    by clear * - hpcL; omega,
    ⟨cls, by rw [hclsSz]; exact hNcBound, hvLe, by rw [hclsSz]; exact hT1L, hT2L,
      by rw [hSPL, hma11, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_ne (by decide),
             hma3', memWrite_ne (by unfold Ram.SP Hop3ProdRam.claimsCnt; omega), hma2, memWrite_ne (by decide),
             hma0', memWrite_ne (by unfold Ram.SP Hop3ProdRam.claimsOff; omega)],
      by rw [hB2L, hma11, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩, hma8, memWrite_ne (by decide),
             hma3', memWrite_ne (by unfold Ram.B2_NEXT_H Hop3ProdRam.claimsCnt; omega), hma2, memWrite_ne (by decide),
             hma0', memWrite_ne (by unfold Ram.B2_NEXT_H Hop3ProdRam.claimsOff; omega)],
      by rw [hFrL _ ⟨by unfold Hop3ProdRam.claimsOff StdRam.APP_BASE; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArgoff; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArglen; omega,
               by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimVals; omega⟩,
             hma11, memWrite_ne (by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega),
             hFra9 _ ⟨by unfold Hop3ProdRam.claimsOff Ram.ARG0; omega, by unfold Hop3ProdRam.claimsOff Ram.ARG1; omega⟩,
             hma8, memWrite_ne (by unfold Hop3ProdRam.claimsOff StdRam.S0; omega),
             hma3', memWrite_ne (by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimsCnt; omega),
             hma2, memWrite_ne (by unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega), hma0', memWrite_same],
      by rw [hclsSz, hFrL _ ⟨by unfold Hop3ProdRam.claimsCnt StdRam.APP_BASE; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.claimArgoff; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.claimArglen; omega,
               by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.claimVals; omega⟩,
             hma11, memWrite_ne (by unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega),
             hFra9 _ ⟨by unfold Hop3ProdRam.claimsCnt Ram.ARG0; omega, by unfold Hop3ProdRam.claimsCnt Ram.ARG1; omega⟩,
             hma8, memWrite_ne (by unfold Hop3ProdRam.claimsCnt StdRam.S0; omega), hma3', memWrite_same, gl_ofNat_toNat],
      hArgOffMem, hArgLenMem, hCvMem,
      fun a ⟨haApp, h1, h2, h5, h6, h7, h8, h9, hoff, hcnt, hao, hal, hcv⟩ => by
        rw [hFrL a ⟨haApp, h1, h2, h6, h7, h8, h9, by rw [← hclsSz]; exact hao, by rw [← hclsSz]; exact hal, hcv⟩,
            hApp11 a haApp h5 h6 hoff hcnt]⟩, hrunL⟩

/-- RAM occupied by the offsets, lengths and field cells of one shard. -/
def claimSliceRange (c v : Nat) (xs : Array (Array Goldilocks)) (a : Nat) : Prop :=
  (Hop3ProdRam.claimArgoff + c ≤ a ∧ a < Hop3ProdRam.claimArgoff + c + xs.size) ∨
  (Hop3ProdRam.claimArglen + c ≤ a ∧ a < Hop3ProdRam.claimArglen + c + xs.size) ∨
  (Hop3ProdRam.claimVals + v ≤ a ∧
    a < Hop3ProdRam.claimVals + v + (xs.toList.flatMap Array.toList).length)

/-- The Phase 3 reader uses each saved row length and offset. Flattened
values alone would lose all row boundaries, including empty claims. -/
def Hop3ClaimSlicesAt (m : Nat → GoldilocksExt5) (c v : Nat) (xs : Array (Array Goldilocks)) : Prop :=
  ∀ i (hi : i < xs.size),
    let row := xs[i]'hi
    ∃ off, v ≤ off ∧ off + row.size ≤ v + (xs.toList.flatMap Array.toList).length ∧
      m (Hop3ProdRam.claimArgoff + c + i) = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
      m (Hop3ProdRam.claimArglen + c + i) = GoldilocksExt5.embed (Goldilocks.ofNat row.size) ∧
      ∀ j (hj : j < row.size),
        m (Hop3ProdRam.claimVals + off + j) = GoldilocksExt5.embed (row[j]'hj)

theorem Hop3ClaimSlicesAt.congr {m m' : Nat → GoldilocksExt5}
    {c v : Nat} {xs : Array (Array Goldilocks)} (h : Hop3ClaimSlicesAt m c v xs)
    (frame : MemAgreeOn (claimSliceRange c v xs) m m') :
    Hop3ClaimSlicesAt m' c v xs := by
  intro i hi
  obtain ⟨off, lo, hi', start, size, vals⟩ := h i hi
  refine ⟨off, lo, hi', ?_, ?_, ?_⟩
  · exact (frame _ (.inl ⟨by omega, by omega⟩)).trans start
  · exact (frame _ (.inr (.inl ⟨by omega, by omega⟩))).trans size
  · intro j hj
    exact (frame _ (.inr (.inr ⟨by omega, by omega⟩))).trans (vals j hj)

/-- The canonical framing offsets determine a complete slice for every
row, including a row of length zero. Each value comes from the indexed
cell read by the framed claim authenticator. -/
theorem Hop3ClaimSlicesAt.of_layout {m : Nat → GoldilocksExt5} {c v : Nat}
    {xs : Array (Array Goldilocks)}
    (off : ∀ i (_hi : i < xs.size),
      m (Hop3ProdRam.claimArgoff+c+i) = GoldilocksExt5.embed (Goldilocks.ofNat (v+claimValOffset xs i)))
    (len : ∀ i (hi : i < xs.size),
      m (Hop3ProdRam.claimArglen+c+i) = GoldilocksExt5.embed (Goldilocks.ofNat (xs[i]'hi).size))
    (vals : ∀ j (hj : j < (xs.toList.flatMap Array.toList).length),
      m (Hop3ProdRam.claimVals+v+j) = GoldilocksExt5.embed ((xs.toList.flatMap Array.toList)[j]'hj)) :
    Hop3ClaimSlicesAt m c v xs := by
  intro i hi
  have bound := claimValOffset_add_size_le hi
  refine ⟨v+claimValOffset xs i,Nat.le_add_right _ _,by omega,off i hi,len i hi,?_⟩
  intro j hj
  have atJ := vals _ (claimValOffset_add_lt hi hj)
  rw [claimVals_getElem_at_offset hi hj] at atJ
  rw [show Hop3ProdRam.claimVals+(v+claimValOffset xs i)+j =
    Hop3ProdRam.claimVals+v+(claimValOffset xs i+j) by omega]
  exact atJ

/-- Preserve the slice interface used when observing each shard's rows. -/
theorem exec_emitP2ClLoop_with_slices {pc s ccur0 vcur0 : Nat} {pcs : Hop3Phase2SubPcs}
    (hpcOrd : pc + 200 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hsLt : s < 8)
    (hccur0 : ccur0 ≤ Hop3ProdRam.maxClaims)
    (hvcur0 : vcur0 ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ClLoop pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 200)
      (fun st =>
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur0))
      (fun st0 st1 =>
        ∃ claims : Array (Array Goldilocks),
          ccur0 + claims.size ≤ Hop3ProdRam.maxClaims ∧
          vcur0 + (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
          st1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + claims.size)) ∧
          st1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (claims.toList.flatMap Array.toList).length)) ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          st1.mem (Hop3ProdRam.claimsOff + s) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
          st1.mem (Hop3ProdRam.claimsCnt + s) = GoldilocksExt5.embed (Goldilocks.ofNat claims.size) ∧
          (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
            st1.mem (Hop3ProdRam.claimVals + vcur0 + j) =
              GoldilocksExt5.embed ((claims.toList.flatMap Array.toList)[j]'hj)) ∧
          Hop3ClaimSlicesAt st1.mem ccur0 vcur0 claims ∧
          MemAgreeOn (fun a =>
            (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧
            a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧
            a ≠ Hop3ProdRam.t 7 ∧ a ≠ Hop3ProdRam.t 8 ∧ a ≠ Hop3ProdRam.t 9 ∧
            a ≠ Hop3ProdRam.claimsOff + s ∧ a ≠ Hop3ProdRam.claimsCnt + s ∧
            ¬ (Hop3ProdRam.claimArgoff + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArgoff + ccur0 + claims.size) ∧
            ¬ (Hop3ProdRam.claimArglen + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArglen + ccur0 + claims.size) ∧
            ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + (claims.toList.flatMap Array.toList).length)) st0.mem st1.mem) := by
  intro fuel st hp init run
  obtain ⟨f,t,hf,ht,pt,⟨claims,cb,vb,c,v,stack,next,off,count,starts,lens,vals,frame⟩,rt⟩ :=
    exec_emitP2ClLoop hpcOrd hmemOrd hsLt hccur0 hvcur0 hSubs hcode fuel st hp init run
  exact ⟨f,t,hf,ht,pt,⟨claims,cb,vb,c,v,stack,next,off,count,vals,
    Hop3ClaimSlicesAt.of_layout starts lens vals,frame⟩,rt⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ClaimSlicesAt.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hop3ClaimSlicesAt.congr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ClaimSlicesAt.of_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hop3ClaimSlicesAt.of_layout

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitP2ClLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitP2ClLoop

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitP2ClLoop_with_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitP2ClLoop_with_slices

end Phase2ShardProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
