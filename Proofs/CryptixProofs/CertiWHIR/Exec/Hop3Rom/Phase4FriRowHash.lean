import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bCore
import Cryptix.Merkle.Blake2b8Way

/-!
# Certified `Hop 3` FRI Row Hashers (`sub_h3_hash_fri_row16`, `sub_h3_hash_fri_row8`, `sub_b2_hash_ext5_slice`)

Certifies all three `BLAKE2b-512` `GoldilocksExt5`-row hashers used by `PROG_VERIFY_BATCH_V7`
(`whir-prover/src/hop3_v7_aggr_air.rs:1170-1260` and `whir-prover/src/vm_stdlib.rs:1531-1755`):

1. `emitSubH3HashFriRow16` (`509` instrs, PC `18240..18749`): hashes `FRI_ROW[0..16]` directly
   via `OP_B2_FEED_VAL_PAIR` under `DOM_V7_MERKLE_LEAF = 10`.
2. `emitSubH3HashFriRow8` (`291` instrs, PC `18749..19040`): hashes `FRI_ROW[0..8]` directly
   via `OP_B2_FEED_VAL_PAIR` under `DOM_V7_MERKLE_LEAF = 10`.
3. `emitSubB2HashExt5Slice` (`330` instrs, PC `23579..23909`): general `Ext5`-slice hasher
   using `BLK_W[0..20]` + `OP_B2_FEED_VAL_PAIR` (called for `arity ∈ {2, 4}`).

All three are proved to store a handle `h` in `Ram.RET0` with exact RFC 7693 equality:
`tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7Ext5Hasher.hashRows row`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Pure `GoldilocksExt5` Row ↔ `pushValsBytes` Bridge -/

/-- Flatten a list of `GoldilocksExt5` elements into `5 * xs.length` base-field coordinates
`(c0, c1, c2, c3, c4)` in Plonky3 `as_basis_coefficients_slice` order. -/
def ext5ListToVals (xs : List GoldilocksExt5) : List Goldilocks :=
  xs.flatMap fun e => [e.c0, e.c1, e.c2, e.c3, e.c4]

theorem ext5ListToVals_nil : ext5ListToVals [] = [] := rfl

theorem ext5ListToVals_cons (e : GoldilocksExt5) (xs : List GoldilocksExt5) :
    ext5ListToVals (e :: xs) = e.c0 :: e.c1 :: e.c2 :: e.c3 :: e.c4 :: ext5ListToVals xs := rfl

theorem ext5ListToVals_length (xs : List GoldilocksExt5) :
    (ext5ListToVals xs).length = 5 * xs.length := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [ext5ListToVals_cons, List.length_cons, ih]; omega

theorem ext5ListToVals_getElem (xs : List GoldilocksExt5) (k : Nat) (hk : k < 5 * xs.length) :
    (ext5ListToVals xs)[k]'(by rw [ext5ListToVals_length]; exact hk) =
      ext5GetLimb (xs[k / 5]'(by omega)) (k % 5) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons e rest ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k' + 5 =>
      simp only [ext5ListToVals_cons, List.getElem_cons_succ]
      have hk' : k' < 5 * rest.length := by simp only [List.length_cons] at hk; omega
      have hdiv : (k' + 5) / 5 = k' / 5 + 1 := by omega
      have hmod : (k' + 5) % 5 = k' % 5 := by omega
      rw [ih k' hk']
      simp only [hdiv, hmod, List.getElem_cons_succ]

theorem ext5RowBytes_eq_pushValsBytes (row : Array GoldilocksExt5) :
    ext5RowBytes row = pushValsBytes (ext5ListToVals row.toList) := by
  unfold ext5RowBytes pushValsBytes
  have hemp : ByteArray.emptyWithCapacity (40 * row.size) = ByteArray.empty := rfl
  rw [hemp, ← Array.foldl_toList]
  have haux : ∀ (acc : ByteArray) (xs : List GoldilocksExt5),
      xs.foldl GoldilocksExt5.pushBytes acc = (ext5ListToVals xs).foldl Goldilocks.pushBytes acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.foldl_cons, ext5ListToVals_cons, GoldilocksExt5.pushBytes]
      exact ih _
  exact haux ByteArray.empty row.toList

theorem blake2bDomainH0_v7MerkleLeaf :
    blake2bDomainH0 10 = Blake2bDomain.v7MerkleLeaf.initState := rfl

theorem v7Ext5Hasher_hashRows_eq (row : Array GoldilocksExt5) :
    v7Ext5Hasher.hashRows row =
      Blake2b.hashWithInit (blake2bDomainH0 10) (pushValsBytes (ext5ListToVals row.toList)) := by
  unfold v7Ext5Hasher
  dsimp only
  rw [blake2bDomainH0_v7MerkleLeaf, blake2bDomain_hashBytes_eq, ext5RowBytes_eq_pushValsBytes]

private theorem chainBlocks_step_128 (h0 : Digest64) (bs : ByteArray) (b : Nat)
    (ht : 128 * (b + 1) < 2 ^ 32) :
    (chainBlocks h0 (fun i => bytesBlock bs (128 * i)) 0 0 0 (b + 1)).1 =
      Blake2b.compress
        (chainBlocks h0 (fun i => bytesBlock bs (128 * i)) 0 0 0 b).1
        (bytesBlock bs (128 * b)) (128 * (b + 1)).toUInt64 0 false := by
  rw [chainBlocks_split_last]
  have hct := chainBlocks_tLo h0 (fun i => bytesBlock bs (128 * i)) 0 b (by omega)
  rcases hcb : chainBlocks h0 (fun i => bytesBlock bs (128 * i)) 0 0 0 b with ⟨h1, t1, t2⟩
  rw [hcb] at hct
  simp only [Prod.mk.injEq] at hct
  rcases hct with ⟨rfl, rfl⟩
  dsimp only
  have h128 : (128 : UInt64) = (128 : Nat).toUInt64 := rfl
  rw [h128, addCounter_u32 (128 * b) 128 (by omega), Nat.zero_add]
  have hmul : 128 * b + 128 = 128 * (b + 1) := by omega
  simp [hmul]

/-! ## 2. Exact `469e747` Bytecode Emitters (`18240..19040`, `23579..23909`) -/

/-- Generalized `micro_vm::emit_b2_compress_init_clean`: supports immediate (`Sum.inl`)
or RAM-stored (`Sum.inr`) `tLo` and `dp`. -/
def emitB2CompressInitCleanOpt (hAddr : Nat) (tLo : Sum Nat Nat) (f0 isFirst : Bool)
    (dp : Sum Nat Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  (match dp with
   | .inl v => emitSetReg 3 v
   | .inr a => [insLoadMem a, insMovFromR0 3]) ++
  (match tLo with
   | .inl tv =>
     [insLoadMem hAddr] ++ emitSetReg 1 tv ++ emitSetReg 2 (if f0 then 1 else 0) ++ [insExt5GetLimb 0]
   | .inr ta =>
     [insLoadMem ta, insMovFromR0 2, insLoadMem hAddr, insMovToR0 2, insMovFromR0 1] ++
     emitSetReg 2 (if f0 then 1 else 0) ++ [insExt5GetLimb 0]) ++
  [insB2CompressInit isFirst]

@[simp] theorem emitB2CompressInitCleanOpt_length (hAddr : Nat) (tLo : Sum Nat Nat)
    (f0 isFirst : Bool) (dp : Sum Nat Nat) :
    (emitB2CompressInitCleanOpt hAddr tLo f0 isFirst dp).length =
      match tLo with | .inl _ => 11 | .inr _ => 13 := by
  cases tLo <;> cases dp <;> simp [emitB2CompressInitCleanOpt, emitSetReg]

/-- Single `OP_B2_FEED_VAL_PAIR` step of `emit_feed_ext5_vals_block` (`Ext5Src::ConstBase`). -/
def emitFeedExt5ConstPair (base valStart nPairs p : Nat) (curCell : Option Nat) (r1Zero : Bool) :
    List VmInstr × Option Nat × Bool :=
  let v0 := valStart + 2 * p
  let v1 := v0 + 1
  let c0 := v0 / 5
  let l0 := v0 % 5
  let c1 := v1 / 5
  let l1 := v1 % 5
  let loadCell (c : Nat) (r1z : Bool) : List VmInstr :=
    (if r1z then [] else emitSetReg 1 0) ++ [insLoadMem (base + c)]
  let tail : List VmInstr := if p + 1 < nPairs then [insAddi 1, insMovFromR0 3] else []
  if c0 == c1 then
    let pre := if curCell == some c0 then [] else loadCell c0 r1Zero
    let body := [insExt5GetLimb l0, insMovFromR0 1, insExt5GetLimb l1, insMovFromR0 2,
      insMovToR0 3, insB2FeedValPair]
    (pre ++ body ++ tail, some c0, false)
  else
    let pre0 := if curCell == some c0 then [] else loadCell c0 r1Zero
    let r1z1 := if curCell == some c0 then r1Zero else true
    let mid := [insExt5GetLimb 4, insMovFromR0 2] ++ loadCell c1 r1z1
    let body := [insMovToR0 2, insMovFromR0 1, insExt5GetLimb 0, insMovFromR0 2,
      insMovToR0 3, insB2FeedValPair]
    (pre0 ++ mid ++ body ++ tail, some c1, false)

/-- Recursive emitter matching `emit_feed_ext5_vals_block` (`ConstBase`) for `rem` remaining pairs. -/
def emitFeedExt5ValsConstGo (base valStart nPairs : Nat) :
    Nat → Option Nat → Bool → List VmInstr
  | 0, _, _ => []
  | rem + 1, curCell, r1Zero =>
    let p := nPairs - (rem + 1)
    let (ins, curCell', r1Zero') := emitFeedExt5ConstPair base valStart nPairs p curCell r1Zero
    ins ++ emitFeedExt5ValsConstGo base valStart nPairs rem curCell' r1Zero'

def emitFeedExt5ValsConstBlock (base valStart nPairs : Nat) (r1ZeroInit : Bool) : List VmInstr :=
  emitFeedExt5ValsConstGo base valStart nPairs nPairs none r1ZeroInit

/-- One full 16-Val (`128`-byte) block of `sub_h3_hash_fri_row16` or `sub_h3_hash_fri_row8`. -/
def emitFriRowFullBlock (b : Nat) (isLast : Bool) : List VmInstr :=
  let hSlot := if b % 2 == 0 then StdRam.S0 else StdRam.S1
  let hPrev := if b % 2 == 0 then StdRam.S1 else StdRam.S0
  (if b > 0 then emitSetReg 1 0 else []) ++
  emitAllocB2H ++
  [insExt5FromR0, insStoreMem hSlot, insScaleR0 8 0, insMovFromR0 3] ++
  emitFeedExt5ValsConstBlock Hop3ProdRam.friRow (16 * b) 8 true ++
  emitB2CompressInitCleanOpt hSlot (.inl (128 * (b + 1))) isLast (b == 0)
    (if b == 0 then .inl 10 else .inr hPrev)

/-- Final partial block (`b = 2`, 8 Vals + 8 zero Vals, `320` bytes) of `sub_h3_hash_fri_row8`. -/
def emitFriRow8LastBlock : List VmInstr :=
  emitSetReg 1 0 ++
  emitAllocB2H ++
  [insExt5FromR0, insStoreMem StdRam.S0, insScaleR0 8 0, insMovFromR0 3] ++
  emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 32 4 true ++
  ([insAddi 1, insMovFromR0 3] ++ emitSetReg 1 0 ++ emitSetReg 2 0 ++
   [insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3,
    insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3,
    insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3,
    insMovToR0 3, insB2FeedValPair]) ++
  emitB2CompressInitCleanOpt StdRam.S0 (.inl 320) true false (.inr StdRam.S1)

/-- Exact `hop3_v7_aggr_air::sub_h3_hash_fri_row16` (`509` instrs, PC `18240..18749`). -/
def emitSubH3HashFriRow16 : List VmInstr :=
  (emitSetReg 1 0 ++ [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15]) ++
  emitFriRowFullBlock 0 false ++
  emitFriRowFullBlock 1 false ++
  emitFriRowFullBlock 2 false ++
  emitFriRowFullBlock 3 false ++
  emitFriRowFullBlock 4 true ++
  (emitSetReg 1 0 ++ [insLoadMem StdRam.S0, insStoreMem Ram.RET0,
    insLoadMem StdRam.S15, insMovFromR0 3, insRet])

/-- Exact `hop3_v7_aggr_air::sub_h3_hash_fri_row8` (`291` instrs, PC `18749..19040`). -/
def emitSubH3HashFriRow8 : List VmInstr :=
  (emitSetReg 1 0 ++ [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15]) ++
  emitFriRowFullBlock 0 false ++
  emitFriRowFullBlock 1 false ++
  emitFriRow8LastBlock ++
  (emitSetReg 1 0 ++ [insLoadMem StdRam.S0, insStoreMem Ram.RET0,
    insLoadMem StdRam.S15, insMovFromR0 3, insRet])

private theorem emitFeed_len_0 : (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 0 8 true).length = 76 := by decide
private theorem emitFeed_len_1 : (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 16 8 true).length = 74 := by decide
private theorem emitFeed_len_2 : (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 32 8 true).length = 76 := by decide
private theorem emitFeed_len_3 : (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 48 8 true).length = 74 := by decide
private theorem emitFeed_len_4 : (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 64 8 true).length = 74 := by decide
private theorem emitFeed_len_8 : (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 32 4 true).length = 36 := by decide

@[simp] theorem emitFriRowFullBlock_length_0 : (emitFriRowFullBlock 0 false).length = 99 := by
  simp only [emitFriRowFullBlock, List.length_append, List.length_cons, List.length_nil,
    emitAllocB2H_length, emitB2CompressInitCleanOpt_length]; decide
@[simp] theorem emitFriRowFullBlock_length_1 : (emitFriRowFullBlock 1 false).length = 99 := by
  simp only [emitFriRowFullBlock, List.length_append, List.length_cons, List.length_nil,
    emitAllocB2H_length, emitB2CompressInitCleanOpt_length]; decide
@[simp] theorem emitFriRowFullBlock_length_2 : (emitFriRowFullBlock 2 false).length = 101 := by
  simp only [emitFriRowFullBlock, List.length_append, List.length_cons, List.length_nil,
    emitAllocB2H_length, emitB2CompressInitCleanOpt_length]; decide
@[simp] theorem emitFriRowFullBlock_length_3 : (emitFriRowFullBlock 3 false).length = 99 := by
  simp only [emitFriRowFullBlock, List.length_append, List.length_cons, List.length_nil,
    emitAllocB2H_length, emitB2CompressInitCleanOpt_length]; decide
@[simp] theorem emitFriRowFullBlock_length_4 : (emitFriRowFullBlock 4 true).length = 99 := by
  simp only [emitFriRowFullBlock, List.length_append, List.length_cons, List.length_nil,
    emitAllocB2H_length, emitB2CompressInitCleanOpt_length]; decide
@[simp] theorem emitFriRow8LastBlock_length : emitFriRow8LastBlock.length = 81 := by
  simp only [emitFriRow8LastBlock, List.length_append, List.length_cons, List.length_nil,
    emitSetReg_ne0_len (by decide : 1 ≠ 0), emitSetReg_ne0_len (by decide : 2 ≠ 0),
    emitAllocB2H_length, emitB2CompressInitCleanOpt_length, emitFeed_len_8]

@[simp] theorem emitSubH3HashFriRow16_length : emitSubH3HashFriRow16.length = 509 := by
  simp only [emitSubH3HashFriRow16, List.length_append, List.length_cons, List.length_nil,
    emitSetReg_ne0_len (by decide : 1 ≠ 0),
    emitFriRowFullBlock_length_0, emitFriRowFullBlock_length_1, emitFriRowFullBlock_length_2,
    emitFriRowFullBlock_length_3, emitFriRowFullBlock_length_4]

@[simp] theorem emitSubH3HashFriRow8_length : emitSubH3HashFriRow8.length = 291 := by
  simp only [emitSubH3HashFriRow8, List.length_append, List.length_cons, List.length_nil,
    emitSetReg_ne0_len (by decide : 1 ≠ 0),
    emitFriRowFullBlock_length_0, emitFriRowFullBlock_length_1, emitFriRow8LastBlock_length]

/-- One unrolled pair (`p ∈ 0..7`) in `sub_b2_hash_ext5_slice`'s block emitter. -/
def emitHesFeedPair (p : Nat) : List VmInstr :=
  (if p > 0 then emitSetReg 1 0 else []) ++
  [ insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2,
    insLoadMem (Ram.BLK_W + 2 * p), insMovFromR0 1,
    insMovToR0 3, insB2FeedValPair ] ++
  (if p < 7 then [insAddi 1, insMovFromR0 3] else [])

@[simp] theorem emitHesFeedPair_length (p : Nat) :
    (emitHesFeedPair p).length =
      (if p > 0 then 2 else 0) + 6 + (if p < 7 then 2 else 0) := by
  by_cases h1 : p > 0 <;> by_cases h2 : p < 7 <;> simp [emitHesFeedPair, emitSetReg, h1, h2]

/-- Exact `vm_stdlib::sub_b2_hash_ext5_slice` (`330` instrs, PC `23579..23909`). -/
def emitSubB2HashExt5Slice (entryPc : Nat) : List VmInstr :=
  let blkPc := entryPc + 18
  let refillDonePc := entryPc + 95
  let zpadPc := entryPc + 113
  let zpadDonePc := entryPc + 122
  let fullPc := entryPc + 135
  let emitPc := entryPc + 153
  let midContPc := entryPc + 261
  let shiftPc := entryPc + 274
  let compLastPc := entryPc + 294
  let lastContPc := entryPc + 310
  let donePc := entryPc + 323
  -- Prologue (`+0..+18`):
  (emitSetReg 1 0 ++
   [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15,
    insLoadMem Ram.ARG0, insStoreMem StdRam.S0,
    insLoadMem Ram.ARG1, insStoreMem StdRam.S1,
    insLoadMem Ram.ARG2, insStoreMem StdRam.S2,
    insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3,
    insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4, insStoreMem StdRam.S5]) ++
  -- `b2_hes_blk` / `b2_hes_refill` (`+18..+95`, `77` instrs):
  (emitSetReg 1 0 ++
   [insLoadMem StdRam.S2, insBeq 1 refillDonePc,
    insLoadMem StdRam.S5, insMovFromR0 2,
    insMoviNat 16, insBeq 2 fullPc, insMoviNat 17, insBeq 2 fullPc,
    insMoviNat 18, insBeq 2 fullPc, insMoviNat 19, insBeq 2 fullPc,
    insMoviNat 20, insBeq 2 fullPc,
    insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
    insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10,
    insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
    insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
    insMovToR0 2, insMovFromR0 1, insLoadMem 0,
    insExt5GetLimb 0, insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3] ++
   emitSetReg 1 0 ++
   [insStoreMem StdRam.S9,
    insLoadMem StdRam.S10, insMovFromR0 1,
    insMovToR0 2, insExt5FromR0, insStoreMem 0,
    insMovToR0 3, insExt5FromR0, insStoreMem 1] ++
   emitSetReg 1 0 ++
   [insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
    insLoadMem StdRam.S10, insMovFromR0 1,
    insMovToR0 2, insExt5FromR0, insStoreMem 2,
    insMovToR0 3, insExt5FromR0, insStoreMem 3] ++
   emitSetReg 1 0 ++
   [insLoadMem StdRam.S9, insExt5GetLimb 4, insMovFromR0 2,
    insLoadMem StdRam.S10, insMovFromR0 1,
    insMovToR0 2, insExt5FromR0, insStoreMem 4, insJmp blkPc]) ++
  -- `b2_hes_refill_done` (`+95..+113`, `18` instrs):
  ([insLoadMem StdRam.S5, insMovFromR0 2,
    insMoviNat 16, insBeq 2 fullPc, insMoviNat 17, insBeq 2 fullPc,
    insMoviNat 18, insBeq 2 fullPc, insMoviNat 19, insBeq 2 fullPc,
    insMoviNat 20, insBeq 2 fullPc] ++
   emitSetReg 3 16 ++
   [insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 0, insExt5FromR0]) ++
  -- `b2_hes_zpad` (`+113..+122`, `9` instrs):
  [insMovToR0 2, insBeq 3 zpadDonePc, insAddi Ram.BLK_W, insMovFromR0 1, insStoreMem 0,
   insMovToR0 2, insAddi 1, insMovFromR0 2, insJmp zpadPc] ++
  -- `b2_hes_zpad_done` (`+122..+135`, `13` instrs):
  (emitSetReg 1 0 ++
   [insLoadMem StdRam.S5, insScaleR0 8 0, insMovFromR0 2, insLoadMem StdRam.S4, insAddR 2,
    insExt5FromR0, insStoreMem StdRam.S4,
    insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8, insJmp emitPc]) ++
  -- `b2_hes_full` (`+135..+153`, `18` instrs):
  (emitSetReg 1 0 ++
   [insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
    insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8,
    insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 16, insBne 2 emitPc,
    insLoadMem StdRam.S2, insBne 1 emitPc,
    insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8]) ++
  -- `b2_hes_emit` (`+153..+241`, `88` instrs):
  (emitAllocB2H ++
   [insExt5FromR0, insStoreMem StdRam.S6, insScaleR0 8 0, insMovFromR0 3] ++
   emitHesFeedPair 0 ++ emitHesFeedPair 1 ++ emitHesFeedPair 2 ++ emitHesFeedPair 3 ++
   emitHesFeedPair 4 ++ emitHesFeedPair 5 ++ emitHesFeedPair 6 ++ emitHesFeedPair 7) ++
  -- Compress & shift/done (`+241..+323`, `82` instrs):
  (emitSetReg 1 0 ++
   [insLoadMem StdRam.S8, insBne 1 compLastPc, insLoadMem StdRam.S3, insBeq 1 midContPc] ++
   emitB2CompressInitClean StdRam.S6 StdRam.S4 false true StdRam.S0 ++ [insJmp shiftPc] ++
   emitB2CompressInitClean StdRam.S6 StdRam.S4 false false StdRam.S0 ++
   -- `b2_hes_shift` (`+274..+294`, `20` instrs):
   emitSetReg 1 0 ++
   [insLoadMem (Ram.BLK_W + 16), insStoreMem (Ram.BLK_W + 0),
    insLoadMem (Ram.BLK_W + 17), insStoreMem (Ram.BLK_W + 1),
    insLoadMem (Ram.BLK_W + 18), insStoreMem (Ram.BLK_W + 2),
    insLoadMem (Ram.BLK_W + 19), insStoreMem (Ram.BLK_W + 3),
    insLoadMem StdRam.S5, insSubi 16, insExt5FromR0, insStoreMem StdRam.S5,
    insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3,
    insLoadMem StdRam.S6, insStoreMem StdRam.S0, insJmp blkPc] ++
   -- `b2_hes_comp_last` (`+294..+323`, `29` instrs):
   [insLoadMem StdRam.S3, insBeq 1 lastContPc] ++
   emitB2CompressInitClean StdRam.S6 StdRam.S4 true true StdRam.S0 ++ [insJmp donePc] ++
   emitB2CompressInitClean StdRam.S6 StdRam.S4 true false StdRam.S0) ++
  -- `b2_hes_done` (`+323..+330`, `7` instrs):
  (emitSetReg 1 0 ++
   [insLoadMem StdRam.S6, insStoreMem Ram.RET0,
    insLoadMem StdRam.S15, insMovFromR0 3, insRet])

@[simp] theorem emitSubB2HashExt5Slice_length (e : Nat) :
    (emitSubB2HashExt5Slice e).length = 330 := by
  unfold emitSubB2HashExt5Slice
  simp only [List.length_append, List.length_cons, List.length_nil,
    emitAllocB2H_length, emitHesFeedPair_length, emitB2CompressInitClean_length,
    emitSetReg_ne0_len (by decide : 1 ≠ 0), emitSetReg_ne0_len (by decide : 3 ≠ 0)]
  decide

/-! ## 3. Machine-Level Hoare Proofs (`row16`, `row8`, `ext5_slice`) -/

section FriRowHashProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Memory footprint written by `sub_h3_hash_fri_row16` and `sub_h3_hash_fri_row8` (leaf!). -/
def FriRowHashFootprint (a : Nat) : Prop :=
  a = Ram.B2_NEXT_H ∨ a = Ram.RET0 ∨ a = StdRam.S0 ∨ a = StdRam.S1 ∨ a = StdRam.S15

/-- Memory footprint written by `sub_b2_hash_ext5_slice` (leaf!). -/
def HesFootprint (a : Nat) : Prop :=
  a = Ram.B2_NEXT_H ∨ a = Ram.RET0 ∨ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 20) ∨
  a = StdRam.S0 ∨ a = StdRam.S1 ∨ a = StdRam.S2 ∨ a = StdRam.S3 ∨ a = StdRam.S4 ∨
  a = StdRam.S5 ∨ a = StdRam.S6 ∨ a = StdRam.S8 ∨ a = StdRam.S9 ∨ a = StdRam.S10 ∨
  a = StdRam.S15

private theorem not_hes_b2 {a} (h : ¬ HesFootprint a) : a ≠ Ram.B2_NEXT_H := fun e => h (Or.inl e)
private theorem not_hes_ret0 {a} (h : ¬ HesFootprint a) : a ≠ Ram.RET0 := fun e => h (Or.inr (Or.inl e))
private theorem not_hes_blkw {a} (h : ¬ HesFootprint a) : ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 20) := fun e => h (Or.inr (Or.inr (Or.inl e)))
private theorem not_hes_s0 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S0 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))
private theorem not_hes_s1 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S1 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
private theorem not_hes_s2 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S2 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
private theorem not_hes_s3 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S3 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))
private theorem not_hes_s4 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S4 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))
private theorem not_hes_s5 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S5 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))))
private theorem not_hes_s6 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S6 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))))
private theorem not_hes_s8 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S8 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))))))
private theorem not_hes_s9 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S9 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))))))
private theorem not_hes_s10 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S10 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))))))))
private theorem not_hes_s15 {a} (h : ¬ HesFootprint a) : a ≠ StdRam.S15 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))))))))))

private theorem zero_add_frh {a : Nat} (ha : a < 65536) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]

private theorem ofNat_toNat_frh {a : Nat} (ha : a < 65536) :
    (Goldilocks.ofNat a).toNat = a :=
  gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)

private theorem gl_toNat_toUInt64_eq_val (a : Goldilocks) : a.toNat.toUInt64 = a.val := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change a.toNat.toUInt64.toNat = a.val.toNat
  simp [Nat.toUInt64, Goldilocks.toNat]

/-- Certified `emitB2CompressInitCleanOpt` for immediate `tLo = .inl tv`. -/
private def dpBound : Sum Nat Nat → Prop
  | .inl v => v < 65536
  | .inr a => a < 65536

private def dpEval (mem : Nat → GoldilocksExt5) : Sum Nat Nat → Nat
  | .inl v => v
  | .inr a => (mem a).c0.toNat

theorem exec_emitB2CompressInitCleanOpt_imm {pc hAddr tv : Nat} {f0 isFirst : Bool}
    {dp : Sum Nat Nat}
    (hh : hAddr < 65536) (htv : tv < 2 ^ 32) (hdp : dpBound dp)
    (hcode : CodeAt prog pc (emitB2CompressInitCleanOpt hAddr (.inl tv) f0 isFirst dp)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 11) (fun _ => True)
      (fun st0 st1 =>
        let h := (st0.mem hAddr).c0.toNat
        let dpVal := dpEval st0.mem dp
        (isFirst = true → dpVal < numBlake2bDomains) ∧
        tape.b2Table h =
          Blake2b.compress
            (if isFirst then blake2bDomainH0 dpVal else tape.b2Table dpVal)
            (packTableBlock tape.packTable h) tv.toUInt64 0 f0 ∧
        st1.mem = st0.mem) := by
  intro fuel st0 hpc _ hrun0
  have hcodeR : CodeAt prog pc (emitSetReg 1 0 ++
      (Sum.elim (emitSetReg 3) (fun a => [insLoadMem a, insMovFromR0 3]) dp ++
      ([insLoadMem hAddr] ++
       (emitSetReg 1 tv ++ (emitSetReg 2 (if f0 then 1 else 0) ++
        [insExt5GetLimb 0, insB2CompressInit isFirst]))))) := by
    cases dp <;> simpa only [emitB2CompressInitCleanOpt, Sum.elim_inl, Sum.elim_inr,
      List.append_assoc, List.cons_append, List.nil_append] using hcode
  have ⟨hc0, hr1⟩ := codeAt_split hcodeR (n := 2)
  have hdpLen : (Sum.elim (emitSetReg 3) (fun a => [insLoadMem a, insMovFromR0 3]) dp).length = 2 := by
    cases dp <;> simp [emitSetReg]
  have ⟨hcDp, hr2⟩ := codeAt_split hr1 (n := 2) hdpLen
  have ⟨hcLdH, hr3⟩ := codeAt_split (codeAt_reidx (pc + 4) hr2 (by omega)) (n := 1)
  have ⟨hcT, hr4⟩ := codeAt_split (codeAt_reidx (pc + 5) hr3 (by omega)) (n := 2)
  have ⟨hcF0, hcTail⟩ := codeAt_split (codeAt_reidx (pc + 7) hr4 (by omega)) (n := 2)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hc0 fuel st0 hpc trivial hrun0
  have hDpRun : ∃ f2 st2, f2 < f1 ∧ st1.step < st2.step ∧ st2.pc = pc + 4 ∧
      st2.r1 = Goldilocks.ofNat 0 ∧
      st2.r3 = Goldilocks.ofNat (dpEval st0.mem dp) ∧
      st2.mem = st0.mem ∧ runMicroVmFuel prog pubIo memSize tape f2 st2 = some true := by
    cases dp with
    | inl v =>
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitSetReg_ne0 (pc := pc + 2) (dst := 3) (val := v) (by decide) (by decide) hcDp f1 st1 hpc1 trivial hrun1
      exact ⟨fa, sta, hfa, hsa, hpca, by rw [hqa, hq1]; rfl, by rw [hqa]; rfl, by rw [hqa, hq1]; rfl, hruna⟩
    | inr a =>
      obtain ⟨fa, sta, hfa, hsa, hpca, ⟨_, hqa⟩, hruna⟩ := exec_loadMem (codeAt_head hcDp) f1 st1 hpc1 trivial hrun1
      obtain ⟨fb, stb, hfb, hsb, hpcb, hqb, hrunb⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcDp)) fa sta hpca trivial hruna
      exact ⟨fb, stb, by omega, by omega, by omega, by rw [hqb, hqa, hq1]; rfl,
        by rw [hqb, hqa, hq1]; simp [VmState.setReg, zero_add_frh hdp, dpEval, gl_ofNat_toNat],
        by rw [hqb, hqa, hq1]; rfl, hrunb⟩
  obtain ⟨f2, st2, hf2, hs2, hpc2, h2r1, h2r3, h2m, hrun2⟩ := hDpRun
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (codeAt_head hcLdH) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 5) (dst := 1) (val := tv) (by decide) (by decide) hcT f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 7) (dst := 2) (val := if f0 then 1 else 0) (by decide) (by decide) hcF0 f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_ext5GetLimb 0 (by decide) (codeAt_head hcTail) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, _, hdom, hcomp, hq7⟩, hrun7⟩ :=
    exec_b2CompressInit isFirst (codeAt_head (codeAt_tail hcTail)) f6 st6 hpc6 trivial hrun6
  have hst6 : st6.r0 = (st0.mem hAddr).c0 ∧ st6.r1 = Goldilocks.ofNat tv ∧
      st6.r2 = Goldilocks.ofNat (if f0 then 1 else 0) ∧
      st6.r3 = Goldilocks.ofNat (dpEval st0.mem dp) ∧
      st6.mem = st0.mem := by
    rw [hq6, hq5, hq4, hq3]
    simp [VmState.setReg, ext5GetLimb, h2r1, h2r3, h2m, zero_add_frh hh]
  have hf0Eq : (Goldilocks.ofNat (if f0 then 1 else 0) == Goldilocks.one) = f0 := by
    cases f0 <;> decide
  have htvNat : (Goldilocks.ofNat tv).toNat = tv :=
    gl_toNat_ofNat_of_lt (Nat.lt_trans htv gl_two32_lt_order)
  have hdpNat : (Goldilocks.ofNat (dpEval st0.mem dp)).toNat = dpEval st0.mem dp := by
    cases dp with
    | inl v => exact ofNat_toNat_frh hdp
    | inr a => exact gl_toNat_ofNat_of_lt (gl_toNat_lt_order _)
  simp only [hst6.1, hst6.2.1, hst6.2.2.1, hst6.2.2.2.1, hf0Eq, htvNat, hdpNat] at hdom hcomp
  exact ⟨f7, st7, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega, by clear * - hpc7; omega,
    ⟨hdom, hcomp, by rw [hq7, hst6.2.2.2.2]⟩, hrun7⟩

/-- Helper: execute `loadCell` (`(if r1z then [] else emitSetReg 1 0) ++ [insLoadMem (base + c)]`). -/
private theorem exec_loadCellConst {pc base c : Nat} {r1z : Bool}
    (hbc : base + c < 65536)
    (hcode : CodeAt prog pc ((if r1z then [] else emitSetReg 1 0) ++ [insLoadMem (base + c)])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + (if r1z then 1 else 3))
      (fun st => r1z = true → st.r1 = Goldilocks.ofNat 0)
      (fun st0 st1 =>
        st1.e = st0.mem (base + c) ∧ st1.r1 = Goldilocks.ofNat 0 ∧
        st1.r2 = st0.r2 ∧ st1.r3 = st0.r3 ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc hr1 hrun0
  cases r1z with
  | true =>
    simp only [↓reduceIte, List.nil_append] at hcode ⊢
    obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcode) fuel st0 hpc trivial hrun0
    exact ⟨f1, st1, hf1, hs1, hpc1, by rw [hq1, hr1 rfl, zero_add_frh hbc]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, hrun1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have ⟨hcS, hcL⟩ := codeAt_split hcode (n := 2)
    obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
      exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcS fuel st0 hpc trivial hrun0
    obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ := exec_loadMem (codeAt_head hcL) f1 st1 hpc1 trivial hrun1
    exact ⟨f2, st2, by omega, by omega, by omega,
      by rw [hq2, hq1]; simp [VmState.setReg, zero_add_frh hbc], hrun2⟩

/-- Helper: execute one pair of `emitFeedExt5ValsConstBlock`. -/
private theorem exec_emitFeedExt5ConstPair {pc base valStart nPairs p pid : Nat}
    {curCell : Option Nat} {r1Zero : Bool}
    (_hp : p < nPairs)
    (hbase : base + (valStart + 2 * p + 1) / 5 < 65536)
    (hpidOrd : pid + 1 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitFeedExt5ConstPair base valStart nPairs p curCell r1Zero).1) :
    let res := emitFeedExt5ConstPair base valStart nPairs p curCell r1Zero
    let v0 := valStart + 2 * p
    let v1 := v0 + 1
    ExecLeadsP prog pubIo memSize tape pc (pc + res.1.length)
      (fun st =>
        st.r3 = Goldilocks.ofNat pid ∧
        (∀ c, curCell = some c → st.e = st.mem (base + c)) ∧
        (r1Zero = true → st.r1 = Goldilocks.ofNat 0))
      (fun st0 st1 =>
        tape.packTable pid =
          ((ext5GetLimb (st0.mem (base + v0 / 5)) (v0 % 5)).val,
           (ext5GetLimb (st0.mem (base + v1 / 5)) (v1 % 5)).val) ∧
        st1.r3 = Goldilocks.ofNat (if p + 1 < nPairs then pid + 1 else pid) ∧
        (p + 1 = nPairs → st1.r0 = Goldilocks.ofNat pid) ∧
        (∀ c, res.2.1 = some c → st1.e = st0.mem (base + c)) ∧
        (res.2.2 = true → st1.r1 = Goldilocks.ofNat 0) ∧
        st1.mem = st0.mem) := by
  dsimp only
  intro fuel st0 hpc ⟨hr3, hcur, hr1z⟩ hrun0
  dsimp only [emitFeedExt5ConstPair] at hcode ⊢
  set v0 := valStart + 2 * p
  set v1 := v0 + 1
  set c0 := v0 / 5
  set l0 := v0 % 5
  set c1 := v1 / 5
  set l1 := v1 % 5
  have hl0 : l0 < 5 := Nat.mod_lt _ (by decide)
  have hl1 : l1 < 5 := Nat.mod_lt _ (by decide)
  have hbc0 : base + c0 < 65536 := by omega
  have hbc1 : base + c1 < 65536 := hbase
  have hpidNat : (Goldilocks.ofNat pid).toNat = pid := gl_toNat_ofNat_of_lt (by omega)
  have hTail : ∀ {pcT : Nat} {fT : Nat} {stT : VmState},
      CodeAt prog pcT (if p + 1 < nPairs then [insAddi 1, insMovFromR0 3] else []) →
      stT.pc = pcT → stT.r0 = Goldilocks.ofNat pid → stT.r3 = Goldilocks.ofNat pid →
      stT.e = st0.mem (base + c1) → stT.mem = st0.mem →
      runMicroVmFuel prog pubIo memSize tape fT stT = some true →
      ∃ fE stE, fE ≤ fT ∧ stT.step ≤ stE.step ∧
        stE.pc = pcT + (if p + 1 < nPairs then [insAddi 1, insMovFromR0 3] else []).length ∧
        stE.r3 = Goldilocks.ofNat (if p + 1 < nPairs then pid + 1 else pid) ∧
        (p + 1 = nPairs → stE.r0 = Goldilocks.ofNat pid) ∧
        stE.e = st0.mem (base + c1) ∧ stE.mem = st0.mem ∧
        runMicroVmFuel prog pubIo memSize tape fE stE = some true := by
    intro pcT fT stT hcT hpcT hr0T hr3T heT hmT hrunT
    by_cases hlt : p + 1 < nPairs
    · simp only [hlt, ↓reduceIte] at hcT ⊢
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ := exec_addi 1 (codeAt_head hcT) fT stT hpcT trivial hrunT
      obtain ⟨fb, stb, hfb, hsb, hpcb, hqb, hrunb⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcT)) fa sta hpca trivial hruna
      exact ⟨fb, stb, by omega, by omega, by simp [hpcb],
        by rw [hqb, hqa, hr0T]; simp [VmState.setReg, gl_add_ofNat_eq],
        fun heq => by omega, by rw [hqb, hqa, heT]; rfl, by rw [hqb, hqa, hmT]; rfl, hrunb⟩
    · simp only [hlt, ↓reduceIte, List.length_nil, Nat.add_zero]
      exact ⟨fT, stT, le_refl _, le_refl _, hpcT, hr3T, fun _ => hr0T, heT, hmT, hrunT⟩
  have hPre0 : ∀ {pcP : Nat} {rest : List VmInstr},
      CodeAt prog pcP ((if curCell == some c0 then [] else (if r1Zero then [] else emitSetReg 1 0) ++ [insLoadMem (base + c0)]) ++ rest) →
      pcP = pc →
      ∃ fA stA, fA ≤ fuel ∧ st0.step ≤ stA.step ∧
        stA.pc = pc + (if curCell == some c0 then [] else (if r1Zero then [] else emitSetReg 1 0) ++ [insLoadMem (base + c0)]).length ∧
        stA.e = st0.mem (base + c0) ∧ stA.r3 = Goldilocks.ofNat pid ∧
        ((if curCell == some c0 then r1Zero else true) = true → stA.r1 = Goldilocks.ofNat 0) ∧
        stA.mem = st0.mem ∧
        CodeAt prog (pc + (if curCell == some c0 then [] else (if r1Zero then [] else emitSetReg 1 0) ++ [insLoadMem (base + c0)]).length) rest ∧
        runMicroVmFuel prog pubIo memSize tape fA stA = some true := by
    intro pcP rest hcP hpcP; subst hpcP
    have hcRest := codeAt_append_right hcP
    by_cases hhit : curCell == some c0
    · simp only [hhit, ↓reduceIte, List.length_nil, Nat.add_zero] at hcRest ⊢
      exact ⟨fuel, st0, le_refl _, le_refl _, hpc, hcur c0 (beq_iff_eq.mp hhit), hr3, hr1z, rfl, hcRest, hrun0⟩
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hcP hcRest ⊢
      have hlenLC : ((if r1Zero then [] else emitSetReg 1 0) ++ [insLoadMem (base + c0)]).length = if r1Zero then 1 else 3 := by
        cases r1Zero <;> simp [emitSetReg]
      obtain ⟨fa, sta, hfa, hsa, hpca, ⟨hea, hr1a, _, hr3a, hma⟩, hruna⟩ :=
        exec_loadCellConst hbc0 (codeAt_append_left hcP) fuel st0 hpc hr1z hrun0
      rw [hlenLC] at hcRest ⊢
      exact ⟨fa, sta, le_of_lt hfa, le_of_lt hsa, hpca, hea, hr3a.trans hr3, fun _ => hr1a, hma, hcRest, hruna⟩
  by_cases hsame : c0 == c1
  · simp only [hsame, ↓reduceIte] at hcode ⊢
    have hcEq : c0 = c1 := beq_iff_eq.mp hsame
    have hcodeR : CodeAt prog pc ((if curCell == some c0 then [] else (if r1Zero then [] else emitSetReg 1 0) ++ [insLoadMem (base + c0)]) ++
        ([insExt5GetLimb l0, insMovFromR0 1, insExt5GetLimb l1, insMovFromR0 2, insMovToR0 3, insB2FeedValPair] ++
         (if p + 1 < nPairs then [insAddi 1, insMovFromR0 3] else []))) := by
      simpa only [List.append_assoc] using hcode
    obtain ⟨fA, stA, hfA, hsA, hpcA, heA, hr3A, _, hmA, hcRest, hrunA⟩ := hPre0 hcodeR rfl
    have ⟨hcB6, hcT⟩ := codeAt_split hcRest (n := 6)
    obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_ext5GetLimb l0 hl0 (codeAt_head hcB6) fA stA hpcA trivial hrunA
    obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcB6)) f1 st1 hpc1 trivial hrun1
    obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5GetLimb l1 hl1 (codeAt_head (codeAt_tail (codeAt_tail hcB6))) f2 st2 hpc2 trivial hrun2
    obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB6)))) f3 st3 hpc3 trivial hrun3
    obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB6))))) f4 st4 hpc4 trivial hrun4
    obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hpack, hq6⟩, hrun6⟩ := exec_b2FeedValPair (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB6)))))) f5 st5 hpc5 trivial hrun5
    have hst5 : st5.r0 = Goldilocks.ofNat pid ∧ st5.r1 = ext5GetLimb (st0.mem (base + c0)) l0 ∧
        st5.r2 = ext5GetLimb (st0.mem (base + c0)) l1 ∧ st5.r3 = Goldilocks.ofNat pid ∧
        st5.e = st0.mem (base + c0) ∧ st5.mem = st0.mem := by
      rw [hq5, hq4, hq3, hq2, hq1]; simp [VmState.setReg, VmState.getReg, heA, hr3A, hmA]
    simp only [hst5.1, hst5.2.1, hst5.2.2.1, hpidNat, gl_toNat_toUInt64_eq_val, hcEq] at hpack
    obtain ⟨fE, stE, hfE, hsE, hpcE, hr3E, hr0E, heE, hmE, hrunE⟩ :=
      hTail hcT (by clear * - hpc6; omega) (by rw [hq6, hst5.1]) (by rw [hq6, hst5.2.2.2.1])
        (by rw [hq6, hst5.2.2.2.2.1, hcEq]) (by rw [hq6, hst5.2.2.2.2.2]) hrun6
    refine ⟨fE, stE, by clear * - hfA hf1 hf2 hf3 hf4 hf5 hf6 hfE; omega,
      by clear * - hsA hs1 hs2 hs3 hs4 hs5 hs6 hsE; omega,
      by simp only [List.length_append, List.length_cons, List.length_nil] at hpcE ⊢; omega,
      ⟨by rwa [hcEq], hr3E, hr0E, fun c hc => by cases Option.some.inj hc; rwa [hcEq],
       fun hf => absurd hf (by decide), hmE⟩, hrunE⟩
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have h40 : l0 = 4 ∧ l1 = 0 ∧ c1 = c0 + 1 := by
      have hne : c0 ≠ c1 := fun h => hsame (beq_iff_eq.mpr h)
      omega
    have hcodeR : CodeAt prog pc ((if curCell == some c0 then [] else (if r1Zero then [] else emitSetReg 1 0) ++ [insLoadMem (base + c0)]) ++
        ([insExt5GetLimb 4, insMovFromR0 2] ++
         (((if (if curCell == some c0 then r1Zero else true) then [] else emitSetReg 1 0) ++ [insLoadMem (base + c1)]) ++
          ([insMovToR0 2, insMovFromR0 1, insExt5GetLimb 0, insMovFromR0 2, insMovToR0 3, insB2FeedValPair] ++
           (if p + 1 < nPairs then [insAddi 1, insMovFromR0 3] else []))))) := by
      simpa only [List.append_assoc] using hcode
    obtain ⟨fA, stA, hfA, hsA, hpcA, heA, hr3A, hr1A, hmA, hcRest, hrunA⟩ := hPre0 hcodeR rfl
    have ⟨hcL4, hr2⟩ := codeAt_split hcRest (n := 2)
    obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_ext5GetLimb 4 (by decide) (codeAt_head hcL4) fA stA hpcA trivial hrunA
    obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcL4)) f1 st1 hpc1 trivial hrun1
    have hst2 : st2.r2 = ext5GetLimb (st0.mem (base + c0)) 4 ∧ st2.r3 = Goldilocks.ofNat pid ∧
        ((if curCell == some c0 then r1Zero else true) = true → st2.r1 = Goldilocks.ofNat 0) ∧
        st2.mem = st0.mem := by
      rw [hq2, hq1]; exact ⟨by simp [VmState.setReg, heA], hr3A, hr1A, hmA⟩
    set r1z1 := if curCell == some c0 then r1Zero else true
    have hlenLC1 : ((if r1z1 then [] else emitSetReg 1 0) ++ [insLoadMem (base + c1)]).length = if r1z1 then 1 else 3 := by
      cases r1z1 <;> simp [emitSetReg]
    have ⟨hcLC1, hr3⟩ := codeAt_split hr2 (n := if r1z1 then 1 else 3) hlenLC1
    obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨he3, _, hr23, hr33, hm3⟩, hrun3⟩ :=
      exec_loadCellConst hbc1 hcLC1 f2 st2 hpc2 hst2.2.2.1 hrun2
    have ⟨hcB6, hcT⟩ := codeAt_split hr3 (n := 6)
    obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 2 (by decide) (codeAt_head hcB6) f3 st3 hpc3 trivial hrun3
    obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcB6)) f4 st4 hpc4 trivial hrun4
    obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcB6))) f5 st5 hpc5 trivial hrun5
    obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB6)))) f6 st6 hpc6 trivial hrun6
    obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB6))))) f7 st7 hpc7 trivial hrun7
    obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨hpack, hq9⟩, hrun9⟩ := exec_b2FeedValPair (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB6)))))) f8 st8 hpc8 trivial hrun8
    have hst8 : st8.r0 = Goldilocks.ofNat pid ∧ st8.r1 = ext5GetLimb (st0.mem (base + c0)) 4 ∧
        st8.r2 = ext5GetLimb (st0.mem (base + c1)) 0 ∧ st8.r3 = Goldilocks.ofNat pid ∧
        st8.e = st0.mem (base + c1) ∧ st8.mem = st0.mem := by
      rw [hq8, hq7, hq6, hq5, hq4]
      simp [VmState.setReg, VmState.getReg, he3, hr23, hr33, hm3, hst2.1, hst2.2.1, hst2.2.2.2]
    simp only [hst8.1, hst8.2.1, hst8.2.2.1, hpidNat, gl_toNat_toUInt64_eq_val] at hpack
    obtain ⟨fE, stE, hfE, hsE, hpcE, hr3E, hr0E, heE, hmE, hrunE⟩ :=
      hTail hcT (by clear * - hpc9; omega) (by rw [hq9, hst8.1]) (by rw [hq9, hst8.2.2.2.1])
        (by rw [hq9, hst8.2.2.2.2.1]) (by rw [hq9, hst8.2.2.2.2.2]) hrun9
    refine ⟨fE, stE, by clear * - hfA hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hfE; omega,
      by clear * - hsA hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hsE; omega,
      by simp only [List.length_append, List.length_cons, List.length_nil, hlenLC1] at hpcE ⊢; omega,
      ⟨by rw [h40.1, h40.2.1]; exact hpack, hr3E, hr0E,
       fun c hc => by cases Option.some.inj hc; exact heE,
       fun hf => absurd hf (by decide), hmE⟩, hrunE⟩

/-- Certified recursive loop `emitFeedExt5ValsConstGo` for ANY `rem ≤ nPairs`. -/
private theorem exec_emitFeedExt5ValsConstGo {pc base valStart nPairs rem pid0 : Nat}
    {curCell : Option Nat} {r1Zero : Bool}
    (hrem : rem ≤ nPairs) (hpos : 0 < rem)
    (hbase : base + (valStart + 2 * nPairs) / 5 < 65536)
    (hpidOrd : pid0 + nPairs < Goldilocks.order)
    (hcode : CodeAt prog pc (emitFeedExt5ValsConstGo base valStart nPairs rem curCell r1Zero)) :
    ExecLeadsP prog pubIo memSize tape pc
      (pc + (emitFeedExt5ValsConstGo base valStart nPairs rem curCell r1Zero).length)
      (fun st =>
        st.r3 = Goldilocks.ofNat (pid0 + (nPairs - rem)) ∧
        (∀ c, curCell = some c → st.e = st.mem (base + c)) ∧
        (r1Zero = true → st.r1 = Goldilocks.ofNat 0))
      (fun st0 st1 =>
        (∀ p, nPairs - rem ≤ p → p < nPairs →
          let v0 := valStart + 2 * p
          let v1 := v0 + 1
          tape.packTable (pid0 + p) =
            ((ext5GetLimb (st0.mem (base + v0 / 5)) (v0 % 5)).val,
             (ext5GetLimb (st0.mem (base + v1 / 5)) (v1 % 5)).val)) ∧
        st1.r0 = Goldilocks.ofNat (pid0 + (nPairs - 1)) ∧
        st1.r3 = Goldilocks.ofNat (pid0 + (nPairs - 1)) ∧
        st1.mem = st0.mem) := by
  induction rem generalizing pc curCell r1Zero with
  | zero => omega
  | succ r ih =>
    dsimp only
    intro fuel st0 hpc ⟨hr3, hcur, hr1z⟩ hrun0
    unfold emitFeedExt5ValsConstGo at hcode ⊢
    set p := nPairs - (r + 1)
    set res := emitFeedExt5ConstPair base valStart nPairs p curCell r1Zero
    have hpLt : p < nPairs := by omega
    obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hpack, hr31, hr01, hcur1, hr1z1, hm1⟩, hrun1⟩ :=
      exec_emitFeedExt5ConstPair hpLt (by omega) (by omega) (codeAt_append_left hcode)
        fuel st0 hpc ⟨hr3, hcur, hr1z⟩ hrun0
    cases r with
    | zero =>
      have hpEq : p + 1 = nPairs := by omega
      have hnotlt : ¬ (p + 1 < nPairs) := by omega
      simp only [emitFeedExt5ValsConstGo, List.append_nil]
      refine ⟨f1, st1, hf1, hs1, hpc1, ⟨?_, ?_, ?_, hm1⟩, hrun1⟩
      · intro q hq1 hq2
        have hqp : q = p := by omega
        subst hqp; exact hpack
      · rw [show nPairs - 1 = p by omega]; exact hr01 hpEq
      · rw [show nPairs - 1 = p by omega]; simpa [hnotlt] using hr31
    | succ r' =>
      have hpLt1 : p + 1 < nPairs := by omega
      have hpNext : nPairs - (r' + 1) = p + 1 := by omega
      obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hpacks, hr02, hr32, hm2⟩, hrun2⟩ :=
        ih (pc := pc + res.1.length) (curCell := res.2.1) (r1Zero := res.2.2)
          (by omega) (by omega) (codeAt_append_right hcode)
          f1 st1 hpc1 ⟨by rw [hpNext]; simpa [hpLt1, Nat.add_assoc] using hr31,
            fun c hc => by rw [hm1]; exact hcur1 c hc, hr1z1⟩ hrun1
      refine ⟨f2, st2, by omega, by omega, by rw [List.length_append, ← Nat.add_assoc]; exact hpc2,
        ⟨?_, hr02, hr32, hm2.trans hm1⟩, hrun2⟩
      intro q hq1 hq2
      by_cases hqp : q = p
      · subst hqp; exact hpack
      · have h2 := hpacks q (by omega) hq2; rwa [hm1] at h2

/-- Certified `emitFriRowFullBlock b isLast`: allocates one BLAKE2b handle (`+26`),
feeds 8 `Val` pairs directly from `FRI_ROW`, and compresses block `b` into `S0` (even `b`)
or `S1` (odd `b`). -/
private theorem exec_emitFriRowFullBlock {pc b : Nat} {isLast : Bool}
    {row : Array GoldilocksExt5} {mem0 : Nat → GoldilocksExt5}
    (hb : b < 5) (hrowLen : 16 * (b + 1) ≤ 5 * row.size)
    (hRowMem : ∀ i (hi : i < row.size), mem0 (Hop3ProdRam.friRow + i) = row[i]'hi)
    (hcode : CodeAt prog pc (emitFriRowFullBlock b isLast)) :
    let hSlot := if b % 2 == 0 then StdRam.S0 else StdRam.S1
    let hPrev := if b % 2 == 0 then StdRam.S1 else StdRam.S0
    let vals := ext5ListToVals row.toList
    ExecLeadsP prog pubIo memSize tape pc (pc + (emitFriRowFullBlock b isLast).length)
      (fun st =>
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        (b > 0 → tape.b2Table (st.mem hPrev).c0.toNat =
          (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 b).1) ∧
        MemAgreeOn (fun a => ¬ FriRowHashFootprint a) mem0 st.mem)
      (fun st0 st1 =>
        let hCur := (st0.mem Ram.B2_NEXT_H).c0
        let hPre := (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 b).1
        st1.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
        st1.mem hSlot = GoldilocksExt5.embed hCur ∧
        st1.mem StdRam.S15 = st0.mem StdRam.S15 ∧
        tape.b2Table hCur.toNat =
          Blake2b.compress hPre (bytesBlock (pushValsBytes vals) (128 * b)) (128 * (b + 1)).toUInt64 0 isLast ∧
        MemAgreeOn (fun a => ¬ FriRowHashFootprint a) mem0 st1.mem) := by
  dsimp only
  intro fuel st0 hpc ⟨hB2Ord, hPrevOk, hFr⟩ hrun0
  set hSlot := if b % 2 == 0 then StdRam.S0 else StdRam.S1
  set hPrev := if b % 2 == 0 then StdRam.S1 else StdRam.S0
  set vals := ext5ListToVals row.toList
  have hcodeR : CodeAt prog pc ((if b > 0 then emitSetReg 1 0 else []) ++
      (emitAllocB2H ++
       ([insExt5FromR0, insStoreMem hSlot, insScaleR0 8 0, insMovFromR0 3] ++
        (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow (16 * b) 8 true ++
         emitB2CompressInitCleanOpt hSlot (.inl (128 * (b + 1))) isLast (b == 0)
           (if b == 0 then .inl 10 else .inr hPrev))))) := by
    simpa only [emitFriRowFullBlock, List.append_assoc] using hcode
  have hlenR : (emitFriRowFullBlock b isLast).length =
      (if b > 0 then emitSetReg 1 0 else []).length + 8 + 4 +
      (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow (16 * b) 8 true).length + 11 := by
    simp only [emitFriRowFullBlock, List.length_append, List.length_cons, List.length_nil,
      emitAllocB2H_length, emitB2CompressInitCleanOpt_length]
  have hPre : ∃ fA stA, fA ≤ fuel ∧ st0.step ≤ stA.step ∧
      stA.pc = pc + (if b > 0 then emitSetReg 1 0 else []).length ∧ stA.mem = st0.mem ∧
      runMicroVmFuel prog pubIo memSize tape fA stA = some true := by
    by_cases hb0 : b > 0
    · simp only [hb0, ↓reduceIte] at hcodeR ⊢
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) (codeAt_append_left hcodeR) fuel st0 hpc trivial hrun0
      exact ⟨fa, sta, le_of_lt hfa, le_of_lt hsa, hpca, by rw [hqa]; rfl, hruna⟩
    · simp only [hb0, ↓reduceIte, List.length_nil, Nat.add_zero]
      exact ⟨fuel, st0, le_refl _, le_refl _, hpc, rfl, hrun0⟩
  obtain ⟨fA, stA, hfA, hsA, hpcA, hmA, hrunA⟩ := hPre
  have hr1 := codeAt_append_right hcodeR
  have ⟨hcAlloc, hr2⟩ := codeAt_split hr1 (n := 8)
  have ⟨hc4, hr3⟩ := codeAt_split hr2 (n := 4)
  have hcFeed := codeAt_append_left hr3
  have hcComp := codeAt_append_right hr3
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hr01, hr11, _, hm1⟩, hrun1⟩ :=
    exec_emitAllocB2H hcAlloc fA stA hpcA trivial hrunA
  set hCur := (st0.mem Ram.B2_NEXT_H).c0
  have hSlotLt : hSlot < 65536 := by dsimp only [hSlot]; split <;> decide
  have hPrevLt : hPrev < 65536 := by dsimp only [hPrev]; split <;> decide
  have hSlotNePrev : hSlot ≠ hPrev := by dsimp only [hSlot, hPrev]; split <;> decide
  have hSlotNeBN : hSlot ≠ Ram.B2_NEXT_H := by dsimp only [hSlot]; split <;> decide
  have hSlotNe15 : hSlot ≠ StdRam.S15 := by dsimp only [hSlot]; split <;> decide
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_ext5FromR0 (codeAt_head hc4) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_storeMem (codeAt_head (codeAt_tail hc4)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_scaleR0 8 0 (codeAt_head (codeAt_tail (codeAt_tail hc4))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4)))) f4 st4 hpc4 trivial hrun4
  have hst5 : st5.r1 = Goldilocks.ofNat 0 ∧ st5.r3 = Goldilocks.ofNat (8 * hCur.toNat) ∧
      st5.mem = memWrite (memWrite st0.mem Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
        hSlot (GoldilocksExt5.embed hCur) := by
    have hmul8 : ((Goldilocks.ofNat 8).mul hCur).add (Goldilocks.ofNat 0) = Goldilocks.ofNat (8 * hCur.toNat) := by
      rw [gl_ofNat_zero, gl_add_zero]
      conv_lhs => rw [← gl_ofNat_toNat hCur]
      exact gl_mul_ofNat_eq 8 hCur.toNat
    rw [hq5, hq4, hq3, hq2]; dsimp only [VmState.setReg]
    rw [hr01, hr11, hm1, hmA, zero_add_frh hSlotLt]
    exact ⟨rfl, hmul8, rfl⟩
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hpacks, _, _, hm6⟩, hrun6⟩ :=
    exec_emitFeedExt5ValsConstGo (base := Hop3ProdRam.friRow) (valStart := 16 * b) (nPairs := 8)
      (rem := 8) (pid0 := 8 * hCur.toNat) (curCell := none) (r1Zero := true)
      (le_refl _) (by decide) (by unfold Hop3ProdRam.friRow; omega) (by omega)
      hcFeed f5 st5 hpc5 ⟨by simp [hst5.2.1], (fun _ h => by cases h), fun _ => hst5.1⟩ hrun5
  have hdpLt : dpBound (if b == 0 then Sum.inl 10 else Sum.inr hPrev) := by
    cases hb0 : (b == 0) <;> simp [dpBound, hPrevLt]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hcomp, hm7⟩, hrun7⟩ :=
    exec_emitB2CompressInitCleanOpt_imm (hAddr := hSlot) (tv := 128 * (b + 1)) (f0 := isLast)
      (isFirst := b == 0) (dp := if b == 0 then .inl 10 else .inr hPrev)
      hSlotLt (by omega) hdpLt hcComp f6 st6 hpc6 trivial hrun6
  have hFr5 : MemAgreeOn (fun a => ¬ FriRowHashFootprint a) mem0 st5.mem := by
    intro a ha
    have hneSlot : a ≠ hSlot := fun heq => ha (by rw [heq]; dsimp only [hSlot]; split <;> simp [FriRowHashFootprint])
    have hneBN : a ≠ Ram.B2_NEXT_H := fun heq => ha (by simp [FriRowHashFootprint, heq])
    rw [hst5.2.2, memWrite_ne hneSlot, memWrite_ne hneBN, hFr a ha]
  have hPackBlock : packTableBlock tape.packTable hCur.toNat =
      bytesBlock (pushValsBytes vals) (128 * b) := by
    apply packTableBlock_eq_of_pairs
    intro p hp
    have hpp := hpacks p (by omega) hp
    rw [blockWord_pushValsBytes vals b (2 * p) (by omega),
        blockWord_pushValsBytes vals b (2 * p + 1) (by omega)]
    have hvl : vals.length = 5 * row.size := by
      simp only [vals, ext5ListToVals_length, Array.length_toList]
    have hlt0 : 16 * b + 2 * p < vals.length := by omega
    have hlt1 : 16 * b + (2 * p + 1) < vals.length := by omega
    simp only [hlt0, hlt1, ↓reduceDIte]
    have hge0 := ext5ListToVals_getElem row.toList (16 * b + 2 * p) (by rw [Array.length_toList]; omega)
    have hge1 := ext5ListToVals_getElem row.toList (16 * b + (2 * p + 1)) (by rw [Array.length_toList]; omega)
    have hnf0 : ¬ FriRowHashFootprint (Hop3ProdRam.friRow + (16 * b + 2 * p) / 5) := by
      unfold FriRowHashFootprint Hop3ProdRam.friRow Ram.B2_NEXT_H Ram.RET0 StdRam.S0 StdRam.S1 StdRam.S15; omega
    have hnf1 : ¬ FriRowHashFootprint (Hop3ProdRam.friRow + (16 * b + 2 * p + 1) / 5) := by
      unfold FriRowHashFootprint Hop3ProdRam.friRow Ram.B2_NEXT_H Ram.RET0 StdRam.S0 StdRam.S1 StdRam.S15; omega
    have hm0 : st5.mem (Hop3ProdRam.friRow + (16 * b + 2 * p) / 5) = row[(16 * b + 2 * p) / 5]'(by omega) := by
      rw [hFr5 _ hnf0]; exact hRowMem _ (by omega)
    have hm1' : st5.mem (Hop3ProdRam.friRow + (16 * b + 2 * p + 1) / 5) = row[(16 * b + 2 * p + 1) / 5]'(by omega) := by
      rw [hFr5 _ hnf1]; exact hRowMem _ (by omega)
    simp only [hm0, hm1'] at hpp
    rw [hge0, hge1]
    simpa only [vals, Array.getElem_toList, Nat.add_assoc] using hpp
  have hm7Eq : st7.mem = st5.mem := hm7.trans hm6
  have hS6Slot : (st6.mem hSlot).c0 = hCur := by
    rw [hm6, hst5.2.2, memWrite_same]; rfl
  have hCompEq : tape.b2Table hCur.toNat =
      Blake2b.compress
        (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 b).1
        (bytesBlock (pushValsBytes vals) (128 * b)) (128 * (b + 1)).toUInt64 0 isLast := by
    rw [hS6Slot, hPackBlock] at hcomp
    cases b with
    | zero => simpa [chainBlocks, dpEval] using hcomp
    | succ b' =>
      have hPrevEq : (st6.mem hPrev).c0 = (st0.mem hPrev).c0 := by
        rw [hm6, hst5.2.2, memWrite_ne hSlotNePrev.symm,
            memWrite_ne (by dsimp only [hPrev]; split <;> decide)]
      have hbz : (b' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero b')
      simpa only [hbz, Bool.false_eq_true, ↓reduceIte, dpEval,
        hPrevEq, hPrevOk (Nat.succ_pos b')] using hcomp
  refine ⟨f7, st7,
    by clear * - hfA hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega,
    by clear * - hsA hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega,
    by clear * - hpc7 hlenR; omega,
    ⟨?_, ?_, ?_, hCompEq, fun a ha => by rw [hm7Eq]; exact hFr5 a ha⟩, hrun7⟩
  · rw [hm7Eq, hst5.2.2, memWrite_ne hSlotNeBN.symm, memWrite_same]
  · rw [hm7Eq, hst5.2.2, memWrite_same]
  · rw [hm7Eq, hst5.2.2, memWrite_ne hSlotNe15.symm, memWrite_ne (by decide)]

/-- Certified `emitFriRow8LastBlock`: final block `b = 2` (8 Vals + 8 zero Vals, `320` bytes). -/
private theorem exec_emitFriRow8LastBlock {pc : Nat}
    {row : Array GoldilocksExt5} {mem0 : Nat → GoldilocksExt5}
    (hsz : row.size = 8)
    (hRowMem : ∀ i (hi : i < row.size), mem0 (Hop3ProdRam.friRow + i) = row[i]'hi)
    (hcode : CodeAt prog pc emitFriRow8LastBlock) :
    let vals := ext5ListToVals row.toList
    ExecLeadsP prog pubIo memSize tape pc (pc + 81)
      (fun st =>
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        tape.b2Table (st.mem StdRam.S1).c0.toNat =
          (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 2).1 ∧
        MemAgreeOn (fun a => ¬ FriRowHashFootprint a) mem0 st.mem)
      (fun st0 st1 =>
        let hCur := (st0.mem Ram.B2_NEXT_H).c0
        st1.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
        st1.mem StdRam.S0 = GoldilocksExt5.embed hCur ∧
        st1.mem StdRam.S15 = st0.mem StdRam.S15 ∧
        tape.b2Table hCur.toNat = v7Ext5Hasher.hashRows row ∧
        MemAgreeOn (fun a => ¬ FriRowHashFootprint a) mem0 st1.mem) := by
  dsimp only
  intro fuel st0 hpc ⟨hB2Ord, hPrev2, hFr⟩ hrun0
  set vals := ext5ListToVals row.toList
  have hcodeR : CodeAt prog pc (emitSetReg 1 0 ++
      (emitAllocB2H ++
       ([insExt5FromR0, insStoreMem StdRam.S0, insScaleR0 8 0, insMovFromR0 3] ++
        (emitFeedExt5ValsConstBlock Hop3ProdRam.friRow 32 4 true ++
         (([insAddi 1, insMovFromR0 3] ++ emitSetReg 1 0 ++ emitSetReg 2 0 ++
           [insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3,
            insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3,
            insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3,
            insMovToR0 3, insB2FeedValPair]) ++
          emitB2CompressInitCleanOpt StdRam.S0 (.inl 320) true false (.inr StdRam.S1)))))) := by
    simpa only [emitFriRow8LastBlock, List.append_assoc] using hcode
  have ⟨hcSR, r1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcAlloc, r2⟩ := codeAt_split r1 (n := 8)
  have ⟨hc4, r3⟩ := codeAt_split r2 (n := 4)
  have ⟨hcFeed, r4⟩ := codeAt_split r3 (n := 36) emitFeed_len_8
  have ⟨hcZ, hcComp⟩ := codeAt_split r4 (n := 20) (by simp [emitSetReg])
  obtain ⟨f0, stA, hf0, hs0, hpcA, hq0, hrunA⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hr01, hr11, _, hm1⟩, hrun1⟩ :=
    exec_emitAllocB2H hcAlloc f0 stA hpcA trivial hrunA
  set hCur := (st0.mem Ram.B2_NEXT_H).c0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_ext5FromR0 (codeAt_head hc4) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_storeMem (codeAt_head (codeAt_tail hc4)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_scaleR0 8 0 (codeAt_head (codeAt_tail (codeAt_tail hc4))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4)))) f4 st4 hpc4 trivial hrun4
  have hst5 : st5.r1 = Goldilocks.ofNat 0 ∧ st5.r3 = Goldilocks.ofNat (8 * hCur.toNat) ∧
      st5.mem = memWrite (memWrite st0.mem Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
        StdRam.S0 (GoldilocksExt5.embed hCur) := by
    have hmul8 : ((Goldilocks.ofNat 8).mul hCur).add (Goldilocks.ofNat 0) = Goldilocks.ofNat (8 * hCur.toNat) := by
      rw [gl_ofNat_zero, gl_add_zero]
      conv_lhs => rw [← gl_ofNat_toNat hCur]
      exact gl_mul_ofNat_eq 8 hCur.toNat
    rw [hq5, hq4, hq3, hq2]; dsimp only [VmState.setReg]
    rw [hr01, hr11, hm1, hq0, zero_add_frh (a := StdRam.S0) (by decide)]
    exact ⟨rfl, hmul8, rfl⟩
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hpacks, hr06, _, hm6⟩, hrun6⟩ :=
    exec_emitFeedExt5ValsConstGo (base := Hop3ProdRam.friRow) (valStart := 32) (nPairs := 4)
      (rem := 4) (pid0 := 8 * hCur.toNat) (curCell := none) (r1Zero := true)
      (le_refl _) (by decide) (by unfold Hop3ProdRam.friRow; omega) (by omega)
      hcFeed f5 st5 hpc5 ⟨by simp [hst5.2.1], (fun _ h => by cases h), fun _ => hst5.1⟩ hrun5
  -- Feed 4 zero pairs (`p = 4, 5, 6, 7`):
  have hcZR : CodeAt prog (pc + 2 + 8 + 4 + 36)
      ([insAddi 1, insMovFromR0 3] ++ (emitSetReg 1 0 ++ (emitSetReg 2 0 ++
       ([insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3] ++
        ([insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3] ++
         ([insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3] ++
          [insMovToR0 3, insB2FeedValPair])))))) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcZ
  have ⟨hcZAdd, zr1⟩ := codeAt_split hcZR (n := 2)
  have ⟨hcZS1, zr2⟩ := codeAt_split zr1 (n := 2)
  have ⟨hcZS2, zr3⟩ := codeAt_split zr2 (n := 2)
  have ⟨hcZ4, zr4⟩ := codeAt_split zr3 (n := 4)
  have ⟨hcZ5, zr5⟩ := codeAt_split zr4 (n := 4)
  have ⟨hcZ6, hcZ7⟩ := codeAt_split zr5 (n := 4)
  obtain ⟨fz0, stz0, hfz0, hsz0, hpcz0, hqz0, hrunz0⟩ := exec_addi 1 (codeAt_head hcZAdd) f6 st6 hpc6 trivial hrun6
  obtain ⟨fz1, stz1, hfz1, hsz1, hpcz1, hqz1, hrunz1⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcZAdd)) fz0 stz0 hpcz0 trivial hrunz0
  obtain ⟨fz2, stz2, hfz2, hsz2, hpcz2, hqz2, hrunz2⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcZS1 fz1 stz1 (by clear * - hpcz1; omega) trivial hrunz1
  obtain ⟨fz3, stz3, hfz3, hsz3, hpcz3, hqz3, hrunz3⟩ := exec_emitSetReg_ne0 (dst := 2) (val := 0) (by decide) (by decide) hcZS2 fz2 stz2 hpcz2 trivial hrunz2
  have hstz3 : stz3.r1 = Goldilocks.ofNat 0 ∧ stz3.r2 = Goldilocks.ofNat 0 ∧
      stz3.r3 = Goldilocks.ofNat (8 * hCur.toNat + 4) ∧ stz3.mem = st5.mem := by
    rw [hqz3, hqz2, hqz1, hqz0, hr06, hm6]
    simp [VmState.setReg, gl_add_ofNat_eq, Nat.add_assoc]
  have hZStep : ∀ {pcZ k : Nat} {fZ : Nat} {stZ : VmState},
      k < 7 →
      CodeAt prog pcZ [insMovToR0 3, insB2FeedValPair, insAddi 1, insMovFromR0 3] →
      stZ.pc = pcZ → stZ.r1 = Goldilocks.ofNat 0 → stZ.r2 = Goldilocks.ofNat 0 →
      stZ.r3 = Goldilocks.ofNat (8 * hCur.toNat + k) → stZ.mem = st5.mem →
      runMicroVmFuel prog pubIo memSize tape fZ stZ = some true →
      ∃ f' st', f' < fZ ∧ stZ.step < st'.step ∧ st'.pc = pcZ + 4 ∧
        tape.packTable (8 * hCur.toNat + k) = (0, 0) ∧
        st'.r1 = Goldilocks.ofNat 0 ∧ st'.r2 = Goldilocks.ofNat 0 ∧
        st'.r3 = Goldilocks.ofNat (8 * hCur.toNat + (k + 1)) ∧ st'.mem = st5.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro pcZ k fZ stZ hk hcZk hpcZ hr1Z hr2Z hr3Z hmZ hrunZ
    obtain ⟨g1, sg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcZk) fZ stZ hpcZ trivial hrunZ
    obtain ⟨g2, sg2, hg2, hsg2, hpcg2, ⟨hpk, hqg2⟩, hrung2⟩ := exec_b2FeedValPair (codeAt_head (codeAt_tail hcZk)) g1 sg1 hpcg1 trivial hrung1
    obtain ⟨g3, sg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcZk))) g2 sg2 hpcg2 trivial hrung2
    obtain ⟨g4, sg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcZk)))) g3 sg3 hpcg3 trivial hrung3
    have hpidN : (Goldilocks.ofNat (8 * hCur.toNat + k)).toNat = 8 * hCur.toNat + k :=
      gl_toNat_ofNat_of_lt (by omega)
    simp only [hqg1, VmState.getReg, hr1Z, hr2Z, hr3Z, hpidN, gl_ofNat_zero, gl_toNat_zero] at hpk
    exact ⟨g4, sg4, by omega, by omega, by omega, hpk,
      by rw [hqg4, hqg3, hqg2, hqg1]; simp [VmState.setReg, hr1Z],
      by rw [hqg4, hqg3, hqg2, hqg1]; simp [VmState.setReg, hr2Z],
      by rw [hqg4, hqg3, hqg2, hqg1]; simp [VmState.setReg, VmState.getReg, hr3Z, gl_add_ofNat_eq, Nat.add_assoc],
      by rw [hqg4, hqg3, hqg2, hqg1, hmZ]; rfl, hrung4⟩
  obtain ⟨fz4, stz4, hfz4, hsz4, hpcz4, hpk4, hr14, hr24, hr34, hm4, hrunz4⟩ :=
    hZStep (k := 4) (by decide) hcZ4 hpcz3 hstz3.1 hstz3.2.1 hstz3.2.2.1 hstz3.2.2.2 hrunz3
  obtain ⟨fz5, stz5, hfz5, hsz5, hpcz5, hpk5, hr15, hr25, hr35, hm5, hrunz5⟩ :=
    hZStep (k := 5) (by decide) hcZ5 hpcz4 hr14 hr24 hr34 hm4 hrunz4
  obtain ⟨fz6, stz6, hfz6, hsz6, hpcz6, hpk6, hr16, hr26, hr36, hm6', hrunz6⟩ :=
    hZStep (k := 6) (by decide) hcZ6 hpcz5 hr15 hr25 hr35 hm5 hrunz5
  obtain ⟨fz7a, stz7a, hfz7a, hsz7a, hpcz7a, hqz7a, hrunz7a⟩ := exec_movToR0 3 (by decide) (codeAt_head hcZ7) fz6 stz6 hpcz6 trivial hrunz6
  obtain ⟨fz7b, stz7b, hfz7b, hsz7b, hpcz7b, ⟨hpk7, hqz7b⟩, hrunz7b⟩ := exec_b2FeedValPair (codeAt_head (codeAt_tail hcZ7)) fz7a stz7a hpcz7a trivial hrunz7a
  have hpid7 : (Goldilocks.ofNat (8 * hCur.toNat + 7)).toNat = 8 * hCur.toNat + 7 :=
    gl_toNat_ofNat_of_lt (by omega)
  simp only [hqz7a, VmState.getReg, hr16, hr26, hr36, hpid7, gl_ofNat_zero, gl_toNat_zero] at hpk7
  have hm7b : stz7b.mem = st5.mem := by rw [hqz7b, hqz7a, hm6']
  obtain ⟨fC, stC, hfC, hsC, hpcC, ⟨_, hcomp, hmC⟩, hrunC⟩ :=
    exec_emitB2CompressInitCleanOpt_imm (hAddr := StdRam.S0) (tv := 320) (f0 := true)
      (isFirst := false) (dp := .inr StdRam.S1) (by decide) (by decide) (by simp [dpBound]; decide)
      hcComp fz7b stz7b (by clear * - hpcz7b; omega) trivial hrunz7b
  have hFr5 : MemAgreeOn (fun a => ¬ FriRowHashFootprint a) mem0 st5.mem := by
    intro a ha
    have hneS0 : a ≠ StdRam.S0 := fun heq => ha (by simp [FriRowHashFootprint, heq])
    have hneBN : a ≠ Ram.B2_NEXT_H := fun heq => ha (by simp [FriRowHashFootprint, heq])
    rw [hst5.2.2, memWrite_ne hneS0, memWrite_ne hneBN, hFr a ha]
  have hPackBlock : packTableBlock tape.packTable hCur.toNat =
      bytesBlock (pushValsBytes vals) (128 * 2) := by
    apply packTableBlock_eq_of_pairs
    intro p hp
    rw [blockWord_pushValsBytes vals 2 (2 * p) (by omega),
        blockWord_pushValsBytes vals 2 (2 * p + 1) (by omega)]
    have hvl : vals.length = 40 := by
      simp only [vals, ext5ListToVals_length, Array.length_toList, hsz]
    by_cases hp4 : p < 4
    · have hpp := hpacks p (by omega) hp4
      have hlt0 : 16 * 2 + 2 * p < vals.length := by omega
      have hlt1 : 16 * 2 + (2 * p + 1) < vals.length := by omega
      simp only [hlt0, hlt1, ↓reduceDIte]
      have hge0 := ext5ListToVals_getElem row.toList (16 * 2 + 2 * p) (by rw [Array.length_toList, hsz]; omega)
      have hge1 := ext5ListToVals_getElem row.toList (16 * 2 + (2 * p + 1)) (by rw [Array.length_toList, hsz]; omega)
      have hnf0 : ¬ FriRowHashFootprint (Hop3ProdRam.friRow + (32 + 2 * p) / 5) := by
        unfold FriRowHashFootprint Hop3ProdRam.friRow Ram.B2_NEXT_H Ram.RET0 StdRam.S0 StdRam.S1 StdRam.S15; omega
      have hnf1 : ¬ FriRowHashFootprint (Hop3ProdRam.friRow + (32 + 2 * p + 1) / 5) := by
        unfold FriRowHashFootprint Hop3ProdRam.friRow Ram.B2_NEXT_H Ram.RET0 StdRam.S0 StdRam.S1 StdRam.S15; omega
      have hm0 : st5.mem (Hop3ProdRam.friRow + (32 + 2 * p) / 5) = row[(32 + 2 * p) / 5]'(by omega) := by
        rw [hFr5 _ hnf0]; exact hRowMem _ (by omega)
      have hm1' : st5.mem (Hop3ProdRam.friRow + (32 + 2 * p + 1) / 5) = row[(32 + 2 * p + 1) / 5]'(by omega) := by
        rw [hFr5 _ hnf1]; exact hRowMem _ (by omega)
      simp only [hm0, hm1'] at hpp
      rw [hge0, hge1]
      simpa only [vals, Array.getElem_toList, show 16 * 2 + 2 * p = 32 + 2 * p by omega,
        show 16 * 2 + (2 * p + 1) = 32 + 2 * p + 1 by omega] using hpp
    · have hnot0 : ¬ (16 * 2 + 2 * p < vals.length) := by omega
      have hnot1 : ¬ (16 * 2 + (2 * p + 1) < vals.length) := by omega
      simp only [hnot0, hnot1, ↓reduceDIte]
      have hpc : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hpc with rfl | rfl | rfl | rfl
      · exact hpk4
      · exact hpk5
      · exact hpk6
      · exact hpk7
  have hFinal : tape.b2Table hCur.toNat = v7Ext5Hasher.hashRows row := by
    rw [v7Ext5Hasher_hashRows_eq]
    have hS0 : (stz7b.mem StdRam.S0).c0 = hCur := by rw [hm7b, hst5.2.2, memWrite_same]; rfl
    have hS1 : (stz7b.mem StdRam.S1).c0 = (st0.mem StdRam.S1).c0 := by
      rw [hm7b, hst5.2.2, memWrite_ne (by decide), memWrite_ne (by decide)]
    simp only [dpEval, hS0, hS1, hPrev2, hPackBlock] at hcomp
    have hszP : (pushValsBytes vals).size = 320 := by
      rw [pushValsBytes_size, ext5ListToVals_length, Array.length_toList, hsz]
    have hlazy := hashWithInit_from_lazy (blake2bDomainH0 10) (pushValsBytes vals) (by rw [hszP]; decide)
    have hnf2 : b2NumFull (pushValsBytes vals).size = 2 := by rw [hszP]; rfl
    rw [hnf2, hszP] at hlazy
    exact hcomp.trans hlazy
  have hmCEq : stC.mem = st5.mem := hmC.trans hm7b
  refine ⟨fC, stC,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hfz0 hfz1 hfz2 hfz3 hfz4 hfz5 hfz6 hfz7a hfz7b hfC; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hsz0 hsz1 hsz2 hsz3 hsz4 hsz5 hsz6 hsz7a hsz7b hsC; omega,
    by clear * - hpcC; omega,
    ⟨by rw [hmCEq, hst5.2.2, memWrite_ne (by decide), memWrite_same],
     by rw [hmCEq, hst5.2.2, memWrite_same],
     by rw [hmCEq, hst5.2.2, memWrite_ne (by decide), memWrite_ne (by decide)],
     hFinal, fun a ha => by rw [hmCEq]; exact hFr5 a ha⟩, hrunC⟩

/-- Helper for prologue & epilogue shared by `sub_h3_hash_fri_row16` and `sub_h3_hash_fri_row8`. -/
private theorem exec_friRowEpilogue {pc retPc : Nat}
    (hret : retPc < Goldilocks.order)
    (hcode : CodeAt prog pc (emitSetReg 1 0 ++ [insLoadMem StdRam.S0, insStoreMem Ram.RET0,
      insLoadMem StdRam.S15, insMovFromR0 3, insRet])) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
      (fun st0 st1 =>
        st1.r3 = Goldilocks.ofNat retPc ∧
        st1.mem = memWrite st0.mem Ram.RET0 (st0.mem StdRam.S0)) := by
  intro fuel st0 hpc hS15 hrun0
  have ⟨hcSR, hcT⟩ := codeAt_split hcode (n := 2)
  obtain ⟨f0, st1, hf0, hs0, hpc1, hq0, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, ⟨_, hq1⟩, hrun2⟩ := exec_loadMem (codeAt_head hcT) f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, ⟨_, hq2⟩, hrun3⟩ := exec_storeMem (codeAt_head (codeAt_tail hcT)) f1 st2 hpc2 trivial hrun2
  obtain ⟨f3, st4, hf3, hs3, hpc4, ⟨_, hq3⟩, hrun4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcT))) f2 st3 hpc3 trivial hrun3
  obtain ⟨f4, st5, hf4, hs4, hpc5, hq4, hrun5⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcT)))) f3 st4 hpc4 trivial hrun4
  have hst5 : st5.r3 = Goldilocks.ofNat retPc ∧
      st5.mem = memWrite st0.mem Ram.RET0 (st0.mem StdRam.S0) := by
    rw [hq4, hq3, hq2, hq1, hq0]
    simp [VmState.setReg, zero_add_frh (a := StdRam.S0) (by decide),
      zero_add_frh (a := Ram.RET0) (by decide), zero_add_frh (a := StdRam.S15) (by decide),
      memWrite_ne (show StdRam.S15 ≠ Ram.RET0 by decide), hS15, GoldilocksExt5.embed]
  obtain ⟨f5, st6, hf5, hs5, hpc6, hq5, hrun6⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcT))))) f4 st5 hpc5 hst5.1 hrun5
  exact ⟨f5, st6, by omega, by omega, hpc6, ⟨by rw [hq5, hst5.1], by rw [hq5, hst5.2]⟩, hrun6⟩

/-- **Certified `sub_h3_hash_fri_row16` (`509` instrs, PC `18240..18749`):**
ANY accepting call hashes `FRI_ROW[0..16]` under `DOM_V7_MERKLE_LEAF = 10` into `Ram.RET0`,
incrementing `B2_NEXT_H` by `130` and preserving all RAM outside `FriRowHashFootprint`. -/
theorem exec_subH3HashFriRow16 {pc retPc : Nat} {row : Array GoldilocksExt5}
    (hret : retPc < Goldilocks.order) (hsz : row.size = 16)
    (hcode : CodeAt prog pc emitSubH3HashFriRow16) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st =>
        st.r3 = Goldilocks.ofNat retPc ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 130) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < row.size), st.mem (Hop3ProdRam.friRow + i) = row[i]'hi))
      (fun st0 st1 =>
        let h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
        (st1.mem Ram.B2_NEXT_H).c0.toNat = h0 + 130 ∧
        (st1.mem Ram.RET0).c0.toNat = h0 + 104 ∧
        tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7Ext5Hasher.hashRows row ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ FriRowHashFootprint a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hB2Ord, hRow⟩ hrun0
  have hcodeR : CodeAt prog pc ((emitSetReg 1 0 ++ [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15]) ++
      (emitFriRowFullBlock 0 false ++ (emitFriRowFullBlock 1 false ++
       (emitFriRowFullBlock 2 false ++ (emitFriRowFullBlock 3 false ++
        (emitFriRowFullBlock 4 true ++
         (emitSetReg 1 0 ++ [insLoadMem StdRam.S0, insStoreMem Ram.RET0,
           insLoadMem StdRam.S15, insMovFromR0 3, insRet]))))))) := by
    simpa only [emitSubH3HashFriRow16, List.append_assoc] using hcode
  have ⟨hcPro, r1⟩ := codeAt_split hcodeR (n := 5) (by simp [emitSetReg])
  have ⟨hcB0, r2⟩ := codeAt_split r1 (n := 99)
  have ⟨hcB1, r3⟩ := codeAt_split r2 (n := 99)
  have ⟨hcB2, r4⟩ := codeAt_split r3 (n := 101)
  have ⟨hcB3, r5⟩ := codeAt_split r4 (n := 99)
  have ⟨hcB4, hcEpi⟩ := codeAt_split r5 (n := 99)
  have ⟨hcP0, hcP3⟩ := codeAt_split hcPro (n := 2)
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcP0 fuel st0 hpc trivial hrun0
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcP3) fp0 stp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcP3)) fp1 stp1 hpcp1 trivial hrunp1
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨_, hqp3⟩, hrunp3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcP3))) fp2 stp2 hpcp2 trivial hrunp2
  have hmp3 : stp3.mem = memWrite st0.mem StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)) := by
    rw [hqp3, hqp2, hqp1, hqp0]; simp [VmState.setReg, VmState.getReg, hr3, zero_add_frh (a := StdRam.S15) (by decide)]
  set h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
  set vals := ext5ListToVals row.toList
  have hAddNat : ∀ k ≤ 130, ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat k)).toNat = h0 + k := fun k hk => by
    rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]; omega),
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]
  have hAddOf : ∀ a b : Nat,
      ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat a)).add (Goldilocks.ofNat b) =
        (st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat (a + b)) := fun a b => by
    rw [← gl_add_ofNat_eq]
    apply toZMod_injective; simp only [gl_toZMod_add]; ring
  have hP3BN : (stp3.mem Ram.B2_NEXT_H).c0 = (st0.mem Ram.B2_NEXT_H).c0 := by
    rw [hmp3, memWrite_ne (by decide)]
  have hP315 : stp3.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) := by
    rw [hmp3, memWrite_same]
  have hFrP3 : MemAgreeOn (fun a => ¬ FriRowHashFootprint a) st0.mem stp3.mem := fun a ha => by
    rw [hmp3, memWrite_ne (fun h => ha (by simp [FriRowHashFootprint, h]))]
  -- Block 0 (`b = 0`):
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨hb0BN, hb0S, hb015, hb0Dig, hb0Fr⟩, hrunb0⟩ :=
    exec_emitFriRowFullBlock (b := 0) (isLast := false) (by decide) (by omega) hRow hcB0
      fp3 stp3 (by clear * - hpcp3; omega) ⟨by rw [hP3BN]; omega, fun h => by omega, hFrP3⟩ hrunp3
  simp only [emitFriRowFullBlock_length_0] at hpcb0
  simp only [show (0 % 2 == 0) = true by decide, ↓reduceIte] at hb0S
  rw [hP3BN] at hb0BN hb0S hb0Dig
  have hb0Chain : tape.b2Table (stb0.mem StdRam.S0).c0.toNat =
      (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 1).1 := by
    rw [hb0S]; dsimp only [GoldilocksExt5.embed]; rw [hb0Dig, chainBlocks_step_128 _ _ 0 (by decide)]
  -- Block 1 (`b = 1`):
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, ⟨hb1BN, hb1S, hb115, hb1Dig, hb1Fr⟩, hrunb1⟩ :=
    exec_emitFriRowFullBlock (b := 1) (isLast := false) (by decide) (by omega) hRow hcB1
      fb0 stb0 hpcb0 ⟨by rw [hb0BN]; dsimp only [GoldilocksExt5.embed]; rw [hAddNat 26 (by decide)]; omega,
        fun _ => hb0Chain, hb0Fr⟩ hrunb0
  simp only [emitFriRowFullBlock_length_1] at hpcb1
  simp only [show (1 % 2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hb1S
  rw [hb0BN] at hb1BN hb1S hb1Dig; dsimp only [GoldilocksExt5.embed] at hb1BN hb1S hb1Dig
  rw [hAddOf 26 26] at hb1BN
  have hb1Chain : tape.b2Table (stb1.mem StdRam.S1).c0.toNat =
      (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 2).1 := by
    rw [hb1S]; dsimp only [GoldilocksExt5.embed]; rw [hb1Dig, chainBlocks_step_128 _ _ 1 (by decide)]
  -- Block 2 (`b = 2`):
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, ⟨hb2BN, hb2S, hb215, hb2Dig, hb2Fr⟩, hrunb2⟩ :=
    exec_emitFriRowFullBlock (b := 2) (isLast := false) (by decide) (by omega) hRow hcB2
      fb1 stb1 hpcb1 ⟨by rw [hb1BN]; dsimp only [GoldilocksExt5.embed]; rw [hAddNat 52 (by decide)]; omega,
        fun _ => hb1Chain, hb1Fr⟩ hrunb1
  simp only [emitFriRowFullBlock_length_2] at hpcb2
  simp only [show (2 % 2 == 0) = true by decide, ↓reduceIte] at hb2S
  rw [hb1BN] at hb2BN hb2S hb2Dig; dsimp only [GoldilocksExt5.embed] at hb2BN hb2S hb2Dig
  rw [hAddOf 52 26] at hb2BN
  have hb2Chain : tape.b2Table (stb2.mem StdRam.S0).c0.toNat =
      (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 3).1 := by
    rw [hb2S]; dsimp only [GoldilocksExt5.embed]; rw [hb2Dig, chainBlocks_step_128 _ _ 2 (by decide)]
  -- Block 3 (`b = 3`):
  obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, ⟨hb3BN, hb3S, hb315, hb3Dig, hb3Fr⟩, hrunb3⟩ :=
    exec_emitFriRowFullBlock (b := 3) (isLast := false) (by decide) (by omega) hRow hcB3
      fb2 stb2 hpcb2 ⟨by rw [hb2BN]; dsimp only [GoldilocksExt5.embed]; rw [hAddNat 78 (by decide)]; omega,
        fun _ => hb2Chain, hb2Fr⟩ hrunb2
  simp only [emitFriRowFullBlock_length_3] at hpcb3
  simp only [show (3 % 2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hb3S
  rw [hb2BN] at hb3BN hb3S hb3Dig; dsimp only [GoldilocksExt5.embed] at hb3BN hb3S hb3Dig
  rw [hAddOf 78 26] at hb3BN
  have hb3Chain : tape.b2Table (stb3.mem StdRam.S1).c0.toNat =
      (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 4).1 := by
    rw [hb3S]; dsimp only [GoldilocksExt5.embed]; rw [hb3Dig, chainBlocks_step_128 _ _ 3 (by decide)]
  -- Block 4 (`b = 4`, final):
  obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨hb4BN, hb4S, hb415, hb4Dig, hb4Fr⟩, hrunb4⟩ :=
    exec_emitFriRowFullBlock (b := 4) (isLast := true) (by decide) (by omega) hRow hcB4
      fb3 stb3 hpcb3 ⟨by rw [hb3BN]; dsimp only [GoldilocksExt5.embed]; rw [hAddNat 104 (by decide)]; omega,
        fun _ => hb3Chain, hb3Fr⟩ hrunb3
  simp only [emitFriRowFullBlock_length_4] at hpcb4
  simp only [show (4 % 2 == 0) = true by decide, ↓reduceIte] at hb4S
  rw [hb3BN] at hb4BN hb4S hb4Dig; dsimp only [GoldilocksExt5.embed] at hb4BN hb4S hb4Dig
  rw [hAddOf 104 26] at hb4BN
  have hS15End : stb4.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) :=
    hb415.trans (hb315.trans (hb215.trans (hb115.trans (hb015.trans hP315))))
  -- Epilogue:
  obtain ⟨fE, stE, hfE, hsE, hpcE, ⟨hr3E, hmE⟩, hrunE⟩ :=
    exec_friRowEpilogue hret hcEpi fb4 stb4 hpcb4 hS15End hrunb4
  have hFinal : tape.b2Table (stE.mem Ram.RET0).c0.toNat = v7Ext5Hasher.hashRows row := by
    rw [v7Ext5Hasher_hashRows_eq, hmE, memWrite_same, hb4S]; dsimp only [GoldilocksExt5.embed]
    have hszP : (pushValsBytes vals).size = 640 := by
      rw [pushValsBytes_size, ext5ListToVals_length, Array.length_toList, hsz]
    have hlazy := hashWithInit_from_lazy (blake2bDomainH0 10) (pushValsBytes vals) (by rw [hszP]; decide)
    have hnf4 : b2NumFull (pushValsBytes vals).size = 4 := by rw [hszP]; rfl
    rw [hnf4, hszP] at hlazy
    exact hb4Dig.trans hlazy
  refine ⟨fE, stE,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfb0 hfb1 hfb2 hfb3 hfb4 hfE; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsb0 hsb1 hsb2 hsb3 hsb4 hsE; omega,
    hpcE, ⟨?_, ?_, hFinal, hr3E.trans hr3.symm, ?_⟩, hrunE⟩
  · rw [hmE, memWrite_ne (by decide), hb4BN]; dsimp only [GoldilocksExt5.embed]; exact hAddNat 130 (by decide)
  · rw [hmE, memWrite_same, hb4S]; dsimp only [GoldilocksExt5.embed]; exact hAddNat 104 (by decide)
  · intro a ha
    rw [hmE, memWrite_ne (fun h => ha (by simp [FriRowHashFootprint, h])), hb4Fr a ha]

/-- **Certified `sub_h3_hash_fri_row8` (`291` instrs, PC `18749..19040`):**
ANY accepting call hashes `FRI_ROW[0..8]` under `DOM_V7_MERKLE_LEAF = 10` into `Ram.RET0`,
incrementing `B2_NEXT_H` by `78` and preserving all RAM outside `FriRowHashFootprint`. -/
theorem exec_subH3HashFriRow8 {pc retPc : Nat} {row : Array GoldilocksExt5}
    (hret : retPc < Goldilocks.order) (hsz : row.size = 8)
    (hcode : CodeAt prog pc emitSubH3HashFriRow8) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st =>
        st.r3 = Goldilocks.ofNat retPc ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 78) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < row.size), st.mem (Hop3ProdRam.friRow + i) = row[i]'hi))
      (fun st0 st1 =>
        let h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
        (st1.mem Ram.B2_NEXT_H).c0.toNat = h0 + 78 ∧
        (st1.mem Ram.RET0).c0.toNat = h0 + 52 ∧
        tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7Ext5Hasher.hashRows row ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ FriRowHashFootprint a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hB2Ord, hRow⟩ hrun0
  have hcodeR : CodeAt prog pc ((emitSetReg 1 0 ++ [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15]) ++
      (emitFriRowFullBlock 0 false ++ (emitFriRowFullBlock 1 false ++
       (emitFriRow8LastBlock ++
        (emitSetReg 1 0 ++ [insLoadMem StdRam.S0, insStoreMem Ram.RET0,
          insLoadMem StdRam.S15, insMovFromR0 3, insRet]))))) := by
    simpa only [emitSubH3HashFriRow8, List.append_assoc] using hcode
  have ⟨hcPro, r1⟩ := codeAt_split hcodeR (n := 5) (by simp [emitSetReg])
  have ⟨hcB0, r2⟩ := codeAt_split r1 (n := 99)
  have ⟨hcB1, r3⟩ := codeAt_split r2 (n := 99)
  have ⟨hcB2, hcEpi⟩ := codeAt_split r3 (n := 81)
  have ⟨hcP0, hcP3⟩ := codeAt_split hcPro (n := 2)
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcP0 fuel st0 hpc trivial hrun0
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcP3) fp0 stp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcP3)) fp1 stp1 hpcp1 trivial hrunp1
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨_, hqp3⟩, hrunp3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcP3))) fp2 stp2 hpcp2 trivial hrunp2
  have hmp3 : stp3.mem = memWrite st0.mem StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)) := by
    rw [hqp3, hqp2, hqp1, hqp0]; simp [VmState.setReg, VmState.getReg, hr3, zero_add_frh (a := StdRam.S15) (by decide)]
  set h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
  set vals := ext5ListToVals row.toList
  have hAddNat : ∀ k ≤ 78, ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat k)).toNat = h0 + k := fun k hk => by
    rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]; omega),
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]
  have hAddOf : ∀ a b : Nat,
      ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat a)).add (Goldilocks.ofNat b) =
        (st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat (a + b)) := fun a b => by
    rw [← gl_add_ofNat_eq]
    apply toZMod_injective; simp only [gl_toZMod_add]; ring
  have hP3BN : (stp3.mem Ram.B2_NEXT_H).c0 = (st0.mem Ram.B2_NEXT_H).c0 := by
    rw [hmp3, memWrite_ne (by decide)]
  have hP315 : stp3.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) := by
    rw [hmp3, memWrite_same]
  have hFrP3 : MemAgreeOn (fun a => ¬ FriRowHashFootprint a) st0.mem stp3.mem := fun a ha => by
    rw [hmp3, memWrite_ne (fun h => ha (by simp [FriRowHashFootprint, h]))]
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨hb0BN, hb0S, hb015, hb0Dig, hb0Fr⟩, hrunb0⟩ :=
    exec_emitFriRowFullBlock (b := 0) (isLast := false) (by decide) (by omega) hRow hcB0
      fp3 stp3 (by clear * - hpcp3; omega) ⟨by rw [hP3BN]; omega, fun h => by omega, hFrP3⟩ hrunp3
  simp only [emitFriRowFullBlock_length_0] at hpcb0
  simp only [show (0 % 2 == 0) = true by decide, ↓reduceIte] at hb0S
  rw [hP3BN] at hb0BN hb0S hb0Dig
  have hb0Chain : tape.b2Table (stb0.mem StdRam.S0).c0.toNat =
      (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 1).1 := by
    rw [hb0S]; dsimp only [GoldilocksExt5.embed]; rw [hb0Dig, chainBlocks_step_128 _ _ 0 (by decide)]
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, ⟨hb1BN, hb1S, hb115, hb1Dig, hb1Fr⟩, hrunb1⟩ :=
    exec_emitFriRowFullBlock (b := 1) (isLast := false) (by decide) (by omega) hRow hcB1
      fb0 stb0 hpcb0 ⟨by rw [hb0BN]; dsimp only [GoldilocksExt5.embed]; rw [hAddNat 26 (by decide)]; omega,
        fun _ => hb0Chain, hb0Fr⟩ hrunb0
  simp only [emitFriRowFullBlock_length_1] at hpcb1
  simp only [show (1 % 2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hb1S
  rw [hb0BN] at hb1BN hb1S hb1Dig; dsimp only [GoldilocksExt5.embed] at hb1BN hb1S hb1Dig
  rw [hAddOf 26 26] at hb1BN
  have hb1Chain : tape.b2Table (stb1.mem StdRam.S1).c0.toNat =
      (chainBlocks (blake2bDomainH0 10) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 2).1 := by
    rw [hb1S]; dsimp only [GoldilocksExt5.embed]; rw [hb1Dig, chainBlocks_step_128 _ _ 1 (by decide)]
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, ⟨hb2BN, hb2S, hb215, hb2Dig, hb2Fr⟩, hrunb2⟩ :=
    exec_emitFriRow8LastBlock hsz hRow hcB2 fb1 stb1 hpcb1
      ⟨by rw [hb1BN]; dsimp only [GoldilocksExt5.embed]; rw [hAddNat 52 (by decide)]; omega,
       hb1Chain, hb1Fr⟩ hrunb1
  rw [hb1BN] at hb2BN hb2S hb2Dig; dsimp only [GoldilocksExt5.embed] at hb2BN hb2S hb2Dig
  rw [hAddOf 52 26] at hb2BN
  have hS15End : stb2.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) :=
    hb215.trans (hb115.trans (hb015.trans hP315))
  obtain ⟨fE, stE, hfE, hsE, hpcE, ⟨hr3E, hmE⟩, hrunE⟩ :=
    exec_friRowEpilogue hret hcEpi fb2 stb2 hpcb2 hS15End hrunb2
  refine ⟨fE, stE,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfb0 hfb1 hfb2 hfE; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsb0 hsb1 hsb2 hsE; omega,
    hpcE, ⟨?_, ?_, ?_, hr3E.trans hr3.symm, ?_⟩, hrunE⟩
  · rw [hmE, memWrite_ne (by decide), hb2BN]; dsimp only [GoldilocksExt5.embed]; exact hAddNat 78 (by decide)
  · rw [hmE, memWrite_same, hb2S]; dsimp only [GoldilocksExt5.embed]; exact hAddNat 52 (by decide)
  · rw [hmE, memWrite_same, hb2S]; exact hb2Dig
  · intro a ha
    rw [hmE, memWrite_ne (fun h => ha (by simp [FriRowHashFootprint, h])), hb2Fr a ha]

/-! ### `sub_b2_hash_ext5_slice` (`330` instrs, PC `23579..23909`) -/

/-- Helper: 5-way range check `bufLen ∈ {16..20}` jumping to `fullPc`. -/
private theorem exec_hes_check16to20 {pc fullPc bufLen : Nat}
    (hfull : fullPc < Goldilocks.order) (hbl : bufLen ≤ 20)
    (hcode : CodeAt prog pc
      [insMoviNat 16, insBeq 2 fullPc, insMoviNat 17, insBeq 2 fullPc,
       insMoviNat 18, insBeq 2 fullPc, insMoviNat 19, insBeq 2 fullPc,
       insMoviNat 20, insBeq 2 fullPc]) :
    ExecLeadsP prog pubIo memSize tape pc (if 16 ≤ bufLen then fullPc else pc + 10)
      (fun st => st.r2 = Goldilocks.ofNat bufLen)
      (fun st0 st1 => st1.r1 = st0.r1 ∧ st1.r2 = st0.r2 ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc hr2 hrun0
  have hStep : ∀ {pcK v : Nat} {fK : Nat} {stK : VmState},
      v ≤ 20 → CodeAt prog pcK [insMoviNat v, insBeq 2 fullPc] →
      stK.pc = pcK → stK.r2 = Goldilocks.ofNat bufLen →
      runMicroVmFuel prog pubIo memSize tape fK stK = some true →
      ∃ f' st', f' < fK ∧ stK.step < st'.step ∧
        st'.pc = (if bufLen = v then fullPc else pcK + 2) ∧
        st'.r1 = stK.r1 ∧ st'.r2 = stK.r2 ∧ st'.mem = stK.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro pcK v fK stK hv hcK hpcK hr2K hrunK
    obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_moviNat v (codeAt_head hcK) fK stK hpcK trivial hrunK
    obtain ⟨f2, st2, hf2, hs2, hrun2, hbr⟩ :=
      exec_beq_split (rs := 2) (target := fullPc) (by decide) hfull (codeAt_head (codeAt_tail hcK)) hpc1 hrun1
    rcases hbr with ⟨heq, hst2⟩ | ⟨hne, hst2⟩
    · rw [hq1] at heq; simp only [VmState.getReg, hr2K] at heq
      have hbv : bufLen = v := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; omega) heq).symm
      exact ⟨f2, st2, by omega, by omega, by rw [hst2]; simp only [hbv, ↓reduceIte],
        by rw [hst2, hq1], by rw [hst2, hq1], by rw [hst2, hq1], hrun2⟩
    · rw [hq1] at hne; simp only [VmState.getReg, hr2K] at hne
      have hbv : bufLen ≠ v := fun h => hne (by rw [h])
      exact ⟨f2, st2, by omega, by omega, by rw [hst2]; simp only [hbv, ↓reduceIte],
        by rw [hst2, hq1], by rw [hst2, hq1], by rw [hst2, hq1], hrun2⟩
  have hcodeR : CodeAt prog pc ([insMoviNat 16, insBeq 2 fullPc] ++
      ([insMoviNat 17, insBeq 2 fullPc] ++ ([insMoviNat 18, insBeq 2 fullPc] ++
       ([insMoviNat 19, insBeq 2 fullPc] ++ [insMoviNat 20, insBeq 2 fullPc])))) := hcode
  have ⟨c16, r1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨c17, r2⟩ := codeAt_split r1 (n := 2)
  have ⟨c18, r3⟩ := codeAt_split r2 (n := 2)
  have ⟨c19, c20⟩ := codeAt_split r3 (n := 2)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hr11, hr21, hm1, hrun1⟩ := hStep (by decide) c16 hpc hr2 hrun0
  by_cases h16 : bufLen = 16
  · simp only [h16, ↓reduceIte] at hpc1; simp only [show 16 ≤ bufLen by omega, ↓reduceIte]
    exact ⟨f1, st1, hf1, hs1, hpc1, ⟨hr11, hr21, hm1⟩, hrun1⟩
  simp only [h16, ↓reduceIte] at hpc1
  obtain ⟨f2, st2, hf2, hs2, hpc2, hr12, hr22, hm2, hrun2⟩ := hStep (by decide) c17 hpc1 (hr21.trans hr2) hrun1
  by_cases h17 : bufLen = 17
  · simp only [h17, ↓reduceIte] at hpc2; simp only [show 16 ≤ bufLen by omega, ↓reduceIte]
    exact ⟨f2, st2, by omega, by omega, hpc2, ⟨hr12.trans hr11, hr22.trans hr21, hm2.trans hm1⟩, hrun2⟩
  simp only [h17, ↓reduceIte] at hpc2
  obtain ⟨f3, st3, hf3, hs3, hpc3, hr13, hr23, hm3, hrun3⟩ := hStep (by decide) c18 hpc2 (hr22.trans (hr21.trans hr2)) hrun2
  by_cases h18 : bufLen = 18
  · simp only [h18, ↓reduceIte] at hpc3; simp only [show 16 ≤ bufLen by omega, ↓reduceIte]
    exact ⟨f3, st3, by omega, by omega, hpc3,
      ⟨hr13.trans (hr12.trans hr11), hr23.trans (hr22.trans hr21), hm3.trans (hm2.trans hm1)⟩, hrun3⟩
  simp only [h18, ↓reduceIte] at hpc3
  obtain ⟨f4, st4, hf4, hs4, hpc4, hr14, hr24, hm4, hrun4⟩ := hStep (by decide) c19 hpc3 (hr23.trans (hr22.trans (hr21.trans hr2))) hrun3
  by_cases h19 : bufLen = 19
  · simp only [h19, ↓reduceIte] at hpc4; simp only [show 16 ≤ bufLen by omega, ↓reduceIte]
    exact ⟨f4, st4, by omega, by omega, hpc4,
      ⟨hr14.trans (hr13.trans (hr12.trans hr11)), hr24.trans (hr23.trans (hr22.trans hr21)),
       hm4.trans (hm3.trans (hm2.trans hm1))⟩, hrun4⟩
  simp only [h19, ↓reduceIte] at hpc4
  obtain ⟨f5, st5, hf5, hs5, hpc5, hr15, hr25, hm5, hrun5⟩ := hStep (by decide) c20 hpc4 (hr24.trans (hr23.trans (hr22.trans (hr21.trans hr2)))) hrun4
  by_cases h20 : bufLen = 20
  · simp only [h20, ↓reduceIte] at hpc5; simp only [show 16 ≤ bufLen by omega, ↓reduceIte]
    exact ⟨f5, st5, by omega, by omega, hpc5,
      ⟨hr15.trans (hr14.trans (hr13.trans (hr12.trans hr11))),
       hr25.trans (hr24.trans (hr23.trans (hr22.trans hr21))),
       hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))⟩, hrun5⟩
  · simp only [h20, ↓reduceIte] at hpc5; simp only [show ¬ (16 ≤ bufLen) by omega, ↓reduceIte]
    exact ⟨f5, st5, by omega, by omega, by clear * - hpc5; omega,
      ⟨hr15.trans (hr14.trans (hr13.trans (hr12.trans hr11))),
       hr25.trans (hr24.trans (hr23.trans (hr22.trans hr21))),
       hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))⟩, hrun5⟩

/-- Helper: execute one unrolled `emitHesFeedPair p` (`p < 8`). -/
private theorem exec_emitHesFeedPair {pc p pid : Nat}
    (hp : p < 8) (hpidOrd : pid + 1 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitHesFeedPair p)) :
    ExecLeadsP prog pubIo memSize tape pc
      (pc + ((if p > 0 then 2 else 0) + 6 + (if p < 7 then 2 else 0)))
      (fun st => (p = 0 → st.r1 = Goldilocks.ofNat 0) ∧ st.r3 = Goldilocks.ofNat pid)
      (fun st0 st1 =>
        tape.packTable pid =
          ((st0.mem (Ram.BLK_W + 2 * p)).c0.val, (st0.mem (Ram.BLK_W + 2 * p + 1)).c0.val) ∧
        st1.r3 = Goldilocks.ofNat (if p < 7 then pid + 1 else pid) ∧
        st1.mem = st0.mem) := by
  intro fuel st0 hpc ⟨hr10, hr3⟩ hrun0
  have hcodeR : CodeAt prog pc ((if p > 0 then emitSetReg 1 0 else []) ++
      ([insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2,
        insLoadMem (Ram.BLK_W + 2 * p), insMovFromR0 1,
        insMovToR0 3, insB2FeedValPair] ++
       (if p < 7 then [insAddi 1, insMovFromR0 3] else []))) := by
    simpa only [emitHesFeedPair, List.append_assoc] using hcode
  set pcM := pc + (if p > 0 then 2 else 0)
  have hPre : ∃ fm stm, fm ≤ fuel ∧ st0.step ≤ stm.step ∧ stm.pc = pcM ∧
      stm.r1 = Goldilocks.ofNat 0 ∧ stm.r3 = Goldilocks.ofNat pid ∧ stm.mem = st0.mem ∧
      CodeAt prog pcM ([insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2,
        insLoadMem (Ram.BLK_W + 2 * p), insMovFromR0 1,
        insMovToR0 3, insB2FeedValPair] ++
       (if p < 7 then [insAddi 1, insMovFromR0 3] else [])) ∧
      runMicroVmFuel prog pubIo memSize tape fm stm = some true := by
    by_cases hp0 : p > 0
    · simp only [hp0, ↓reduceIte] at hcodeR ⊢
      have ⟨hcS, hcRest⟩ := codeAt_split hcodeR (n := 2)
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcS fuel st0 hpc trivial hrun0
      have hpcM : pcM = pc + 2 := by simp [pcM, hp0]
      exact ⟨fa, sta, le_of_lt hfa, le_of_lt hsa, by omega, by rw [hqa]; rfl,
        by rw [hqa]; exact hr3, by rw [hqa]; rfl, by simpa only [hpcM] using hcRest, hruna⟩
    · have hpz : p = 0 := by omega
      have hpcM : pcM = pc := by simp [pcM, hp0]
      exact ⟨fuel, st0, le_refl _, le_refl _, by omega, hr10 hpz, hr3, rfl,
        by simpa only [hp0, ↓reduceIte, List.nil_append, hpcM] using hcodeR, hrun0⟩
  obtain ⟨fm, stm, hfm, hsm, hpcm, hmR1, hmR3, hmMem, hcMid, hrunm⟩ := hPre
  have ⟨hc6, hcEnd⟩ := codeAt_split hcMid (n := 6)
  have hA0 := zero_add_frh (a := Ram.BLK_W + 2 * p) (by unfold Ram.BLK_W; omega)
  have hA1 := zero_add_frh (a := Ram.BLK_W + 2 * p + 1) (by unfold Ram.BLK_W; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hc6) fm stm hpcm trivial hrunm
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc6)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hc6))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc6)))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6))))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hpack, hq6⟩, hrun6⟩ := exec_b2FeedValPair (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6)))))) f5 st5 hpc5 trivial hrun5
  have hst5 : st5.r0 = Goldilocks.ofNat pid ∧ st5.r1 = (st0.mem (Ram.BLK_W + 2 * p)).c0 ∧
      st5.r2 = (st0.mem (Ram.BLK_W + 2 * p + 1)).c0 ∧ st5.r3 = Goldilocks.ofNat pid ∧
      st5.mem = st0.mem := by
    rw [hq5, hq4, hq3, hq2, hq1]; simp [VmState.setReg, VmState.getReg, hmR1, hmR3, hmMem, hA0, hA1]
  have hpidN : (Goldilocks.ofNat pid).toNat = pid := gl_toNat_ofNat_of_lt (by omega)
  simp only [hst5.1, hst5.2.1, hst5.2.2.1, hpidN, gl_toNat_toUInt64_eq_val] at hpack
  by_cases hp7 : p < 7
  · simp only [hp7, ↓reduceIte] at hcEnd ⊢
    obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_addi 1 (codeAt_head hcEnd) f6 st6 (by clear * - hpc6; omega) trivial hrun6
    obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcEnd)) f7 st7 hpc7 trivial hrun7
    exact ⟨f8, st8, by clear * - hfm hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8; omega,
      by clear * - hsm hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8; omega,
      by clear * - hpc8; dsimp only [pcM] at hpc8; by_cases hp0 : p > 0 <;> simp only [hp0, ↓reduceIte] at hpc8 ⊢ <;> omega,
      ⟨hpack, by rw [hq8, hq7, hq6, hst5.1]; simp [VmState.setReg, gl_add_ofNat_eq],
       by rw [hq8, hq7, hq6, hst5.2.2.2.2]; rfl⟩, hrun8⟩
  · simp only [hp7, ↓reduceIte]
    exact ⟨f6, st6, by clear * - hfm hf1 hf2 hf3 hf4 hf5 hf6; omega,
      by clear * - hsm hs1 hs2 hs3 hs4 hs5 hs6; omega,
      by clear * - hpc6; dsimp only [pcM] at hpc6; by_cases hp0 : p > 0 <;> simp only [hp0, ↓reduceIte] at hpc6 ⊢ <;> omega,
      ⟨hpack, by rw [hq6, hst5.2.2.2.1], by rw [hq6, hst5.2.2.2.2]⟩, hrun6⟩

/-- Helper: execute one unpack iteration (`pc + 34 .. pc + 95`, jumping back to `pc + 18`). -/
private theorem exec_hes_unpack_one {pc base unpacked bufLen rem : Nat} {elem : GoldilocksExt5}
    (hpcOrd : pc + 330 < Goldilocks.order)
    (hblLt : bufLen < 16) (hremPos : 0 < rem) (_hremOrd : rem < Goldilocks.order)
    (hptrOrd : base + unpacked + 1 < Goldilocks.order)
    (hcUpd17 : CodeAt prog (pc + 34)
      [insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
       insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10,
       insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
       insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1])
    (hcLd7 : CodeAt prog (pc + 51)
      [insMovToR0 2, insMovFromR0 1, insLoadMem 0,
       insExt5GetLimb 0, insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3])
    (hcSR1 : CodeAt prog (pc + 58) (emitSetReg 1 0))
    (hcSt01 : CodeAt prog (pc + 60)
      [insStoreMem StdRam.S9, insLoadMem StdRam.S10, insMovFromR0 1,
       insMovToR0 2, insExt5FromR0, insStoreMem 0,
       insMovToR0 3, insExt5FromR0, insStoreMem 1])
    (hcSR2 : CodeAt prog (pc + 69) (emitSetReg 1 0))
    (hcSt23 : CodeAt prog (pc + 71)
      [insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
       insLoadMem StdRam.S10, insMovFromR0 1,
       insMovToR0 2, insExt5FromR0, insStoreMem 2,
       insMovToR0 3, insExt5FromR0, insStoreMem 3])
    (hcSR3 : CodeAt prog (pc + 84) (emitSetReg 1 0))
    (hcSt4 : CodeAt prog (pc + 86)
      [insLoadMem StdRam.S9, insExt5GetLimb 4, insMovFromR0 2,
       insLoadMem StdRam.S10, insMovFromR0 1,
       insMovToR0 2, insExt5FromR0, insStoreMem 4, insJmp (pc + 18)])
    (hptrDisj : ¬ HesFootprint (base + unpacked)) :
    ExecLeadsP prog pubIo memSize tape (pc + 34) (pc + 18)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧ st.r2 = Goldilocks.ofNat bufLen ∧
        st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unpacked)) ∧
        st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat rem) ∧
        st.mem (base + unpacked) = elem)
      (fun st0 st1 =>
        st1.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + (unpacked + 1))) ∧
        st1.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (rem - 1)) ∧
        st1.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat (bufLen + 5)) ∧
        st1.mem (Ram.BLK_W + (bufLen + 0)) = GoldilocksExt5.embed elem.c0 ∧
        st1.mem (Ram.BLK_W + (bufLen + 1)) = GoldilocksExt5.embed elem.c1 ∧
        st1.mem (Ram.BLK_W + (bufLen + 2)) = GoldilocksExt5.embed elem.c2 ∧
        st1.mem (Ram.BLK_W + (bufLen + 3)) = GoldilocksExt5.embed elem.c3 ∧
        st1.mem (Ram.BLK_W + (bufLen + 4)) = GoldilocksExt5.embed elem.c4 ∧
        MemAgreeOn (fun a => a ≠ StdRam.S5 ∧ a ≠ StdRam.S10 ∧ a ≠ StdRam.S2 ∧ a ≠ StdRam.S1 ∧ a ≠ StdRam.S9 ∧
          ¬ (Ram.BLK_W + bufLen ≤ a ∧ a < Ram.BLK_W + bufLen + 5)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr2, hS1, hS2, hElem⟩ hrun0
  have ⟨hcU1, hcU2⟩ := codeAt_split (show CodeAt prog (pc + 34)
      ([insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
        insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10] ++
       [insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
        insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1])
      from hcUpd17) (n := 8)
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_movToR0 2 (by decide) (codeAt_head hcU1) fuel st0 hpc trivial hrun0
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_addi 5 (codeAt_head (codeAt_tail hcU1)) fb1 stb1 hpcb1 trivial hrunb1
  obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcU1))) fb2 stb2 hpcb2 trivial hrunb2
  obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨_, hqb4⟩, hrunb4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcU1)))) fb3 stb3 hpcb3 trivial hrunb3
  have hcU1b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcU1)))
  obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, hqb5, hrunb5⟩ := exec_movToR0 2 (by decide) (codeAt_head hcU1b) fb4 stb4 hpcb4 trivial hrunb4
  obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, hqb6, hrunb6⟩ := exec_addi Ram.BLK_W (codeAt_head (codeAt_tail hcU1b)) fb5 stb5 hpcb5 trivial hrunb5
  obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, hqb7, hrunb7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcU1b))) fb6 stb6 hpcb6 trivial hrunb6
  obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8, ⟨_, hqb8⟩, hrunb8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcU1b)))) fb7 stb7 hpcb7 trivial hrunb7
  have hstb8 : stb8.r1 = Goldilocks.ofNat 0 ∧
      stb8.mem = memWrite (memWrite st0.mem StdRam.S5 (GoldilocksExt5.embed (Goldilocks.ofNat (bufLen + 5))))
        StdRam.S10 (GoldilocksExt5.embed (Goldilocks.ofNat (bufLen + Ram.BLK_W))) := by
    rw [hqb8, hqb7, hqb6, hqb5, hqb4, hqb3, hqb2, hqb1]
    simp only [VmState.getReg, hr1, hr2, zero_add_frh (a := StdRam.S5) (by decide),
      zero_add_frh (a := StdRam.S10) (by decide)]
    rw [gl_add_ofNat_eq, gl_add_ofNat_eq]
    exact ⟨trivial, rfl⟩
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head hcU2) fb8 stb8 (by clear * - hpcb8; omega) trivial hrunb8
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_subi 1 (codeAt_head (codeAt_tail hcU2)) fc1 stc1 hpcc1 trivial hrunc1
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, hqc3, hrunc3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcU2))) fc2 stc2 hpcc2 trivial hrunc2
  obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, ⟨_, hqc4⟩, hrunc4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcU2)))) fc3 stc3 hpcc3 trivial hrunc3
  have hcU2b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcU2)))
  obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, hqc5⟩, hrunc5⟩ := exec_loadMem (codeAt_head hcU2b) fc4 stc4 hpcc4 trivial hrunc4
  obtain ⟨fc6, stc6, hfc6, hsc6, hpcc6, hqc6, hrunc6⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcU2b)) fc5 stc5 hpcc5 trivial hrunc5
  obtain ⟨fc7, stc7, hfc7, hsc7, hpcc7, hqc7, hrunc7⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcU2b))) fc6 stc6 hpcc6 trivial hrunc6
  obtain ⟨fc8, stc8, hfc8, hsc8, hpcc8, hqc8, hrunc8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcU2b)))) fc7 stc7 hpcc7 trivial hrunc7
  obtain ⟨fc9, stc9, hfc9, hsc9, hpcc9, ⟨_, hqc9⟩, hrunc9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcU2b))))) fc8 stc8 hpcc8 trivial hrunc8
  have hsub1 : (Goldilocks.ofNat rem).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (rem - 1) := by
    apply toZMod_injective; rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    have hrem1 : (rem - 1) + 1 = rem := by omega
    conv_lhs => rw [← hrem1, Nat.cast_add, Nat.cast_one]
    ring
  have hstc9 : stc9.r2 = Goldilocks.ofNat (base + unpacked) ∧
      stc9.mem = memWrite (memWrite stb8.mem StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat (rem - 1))))
        StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat (base + (unpacked + 1)))) := by
    have hS28 : stb8.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat rem) := by
      rw [hstb8.2, memWrite_ne (by decide), memWrite_ne (by decide), hS2]
    have hS18 : stb8.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unpacked)) := by
      rw [hstb8.2, memWrite_ne (by decide), memWrite_ne (by decide), hS1]
    rw [hqc9, hqc8, hqc7, hqc6, hqc5, hqc4, hqc3, hqc2, hqc1]
    simp only [VmState.setReg, hstb8.1, zero_add_frh (a := StdRam.S1) (by decide),
      zero_add_frh (a := StdRam.S2) (by decide), memWrite_ne (show StdRam.S1 ≠ StdRam.S2 by decide),
      hS18, hS28, GoldilocksExt5.embed, hsub1]
    rw [gl_add_ofNat_eq, Nat.add_assoc]
    exact ⟨trivial, rfl⟩
  have hElemMem : stc9.mem (base + unpacked) = elem := by
    have hne : base + unpacked ≠ StdRam.S1 ∧ base + unpacked ≠ StdRam.S2 ∧
        base + unpacked ≠ StdRam.S10 ∧ base + unpacked ≠ StdRam.S5 := by
      unfold HesFootprint at hptrDisj
      exact ⟨fun h => hptrDisj (by simp [h]), fun h => hptrDisj (by simp [h]),
        fun h => hptrDisj (by simp [h]), fun h => hptrDisj (by simp [h])⟩
    rw [hstc9.2, memWrite_ne hne.1, memWrite_ne hne.2.1, hstb8.2, memWrite_ne hne.2.2.1,
        memWrite_ne hne.2.2.2, hElem]
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_movToR0 2 (by decide) (codeAt_head hcLd7) fc9 stc9 (by clear * - hpcc9; omega) trivial hrunc9
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, hqd2, hrund2⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcLd7)) fd1 std1 hpcd1 trivial hrund1
  obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, ⟨_, hqd3⟩, hrund3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcLd7))) fd2 std2 hpcd2 trivial hrund2
  have hptr0 : ((Goldilocks.ofNat (base + unpacked)).add (Goldilocks.ofNat 0)).toNat = base + unpacked := by
    rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by omega)]
  obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcLd7)))) fd3 std3 hpcd3 trivial hrund3
  have hcLd7b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcLd7)))
  obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, hqd5, hrund5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcLd7b) fd4 std4 hpcd4 trivial hrund4
  obtain ⟨fd6, std6, hfd6, hsd6, hpcd6, hqd6, hrund6⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail hcLd7b)) fd5 std5 hpcd5 trivial hrund5
  obtain ⟨fd7, std7, hfd7, hsd7, hpcd7, hqd7, hrund7⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcLd7b))) fd6 std6 hpcd6 trivial hrund6
  obtain ⟨fd8, std8, hfd8, hsd8, hpcd8, hqd8, hrund8⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1 fd7 std7 (by clear * - hpcd7; omega) trivial hrund7
  have hstd8 : std8.r1 = Goldilocks.ofNat 0 ∧ std8.r2 = elem.c0 ∧ std8.r3 = elem.c1 ∧
      std8.e = elem ∧ std8.mem = stc9.mem := by
    rw [hqd8, hqd7, hqd6, hqd5, hqd4, hqd3, hqd2, hqd1]
    simp only [VmState.setReg, VmState.getReg, hstc9.1, hptr0, hElemMem, ext5GetLimb, and_self]
  obtain ⟨fe1, ste1, hfe1, hse1, hpce1, ⟨_, hqe1⟩, hrune1⟩ := exec_storeMem (codeAt_head hcSt01) fd8 std8 hpcd8 trivial hrund8
  obtain ⟨fe2, ste2, hfe2, hse2, hpce2, ⟨_, hqe2⟩, hrune2⟩ := exec_loadMem (codeAt_head (codeAt_tail hcSt01)) fe1 ste1 hpce1 trivial hrune1
  obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hqe3, hrune3⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSt01))) fe2 ste2 hpce2 trivial hrune2
  obtain ⟨fe4, ste4, hfe4, hse4, hpce4, hqe4, hrune4⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSt01)))) fe3 ste3 hpce3 trivial hrune3
  have hcSt01b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSt01)))
  obtain ⟨fe5, ste5, hfe5, hse5, hpce5, hqe5, hrune5⟩ := exec_ext5FromR0 (codeAt_head hcSt01b) fe4 ste4 hpce4 trivial hrune4
  obtain ⟨fe6, ste6, hfe6, hse6, hpce6, ⟨_, hqe6⟩, hrune6⟩ := exec_storeMem (codeAt_head (codeAt_tail hcSt01b)) fe5 ste5 hpce5 trivial hrune5
  obtain ⟨fe7, ste7, hfe7, hse7, hpce7, hqe7, hrune7⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSt01b))) fe6 ste6 hpce6 trivial hrune6
  obtain ⟨fe8, ste8, hfe8, hse8, hpce8, hqe8, hrune8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSt01b)))) fe7 ste7 hpce7 trivial hrune7
  obtain ⟨fe9, ste9, hfe9, hse9, hpce9, ⟨_, hqe9⟩, hrune9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSt01b))))) fe8 ste8 hpce8 trivial hrune8
  have hS10AtC9 : stc9.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat (bufLen + Ram.BLK_W)) := by
    rw [hstc9.2, memWrite_ne (by decide), memWrite_ne (by decide), hstb8.2, memWrite_same]
  have hBwOff : ∀ d < 5, ((Goldilocks.ofNat (bufLen + Ram.BLK_W)).add (Goldilocks.ofNat d)).toNat = Ram.BLK_W + (bufLen + d) := fun d hd => by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega)]; omega
  have hste9 : ste9.mem =
      memWrite (memWrite (memWrite stc9.mem StdRam.S9 elem)
        (Ram.BLK_W + (bufLen + 0)) (GoldilocksExt5.embed elem.c0))
        (Ram.BLK_W + (bufLen + 1)) (GoldilocksExt5.embed elem.c1) := by
    rw [hqe9, hqe8, hqe7, hqe6, hqe5, hqe4, hqe3, hqe2, hqe1]
    simp only [VmState.setReg, VmState.getReg, hstd8.1, hstd8.2.1, hstd8.2.2.1, hstd8.2.2.2.1, hstd8.2.2.2.2,
      zero_add_frh (a := StdRam.S9) (by decide), zero_add_frh (a := StdRam.S10) (by decide),
      memWrite_ne (show StdRam.S10 ≠ StdRam.S9 by decide), hS10AtC9, GoldilocksExt5.embed,
      hBwOff 0 (by decide), hBwOff 1 (by decide)]
  obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR2 fe9 ste9 (by clear * - hpce9; omega) trivial hrune9
  have ⟨hc23a, hc23b⟩ := codeAt_split (show CodeAt prog (pc + 71)
      ([insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
        insLoadMem StdRam.S10, insMovFromR0 1] ++
       [insMovToR0 2, insExt5FromR0, insStoreMem 2, insMovToR0 3, insExt5FromR0, insStoreMem 3])
      from hcSt23) (n := 7)
  obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hc23a) fg0 stg0 hpcg0 trivial hrung0
  obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5GetLimb 2 (by decide) (codeAt_head (codeAt_tail hc23a)) fg1 stg1 hpcg1 trivial hrung1
  obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hc23a))) fg2 stg2 hpcg2 trivial hrung2
  obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_ext5GetLimb 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc23a)))) fg3 stg3 hpcg3 trivial hrung3
  have hc23a2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc23a)))
  obtain ⟨fg5, stg5, hfg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_movFromR0 3 (by decide) (codeAt_head hc23a2) fg4 stg4 hpcg4 trivial hrung4
  obtain ⟨fg6, stg6, hfg6, hsg6, hpcg6, ⟨_, hqg6⟩, hrung6⟩ := exec_loadMem (codeAt_head (codeAt_tail hc23a2)) fg5 stg5 hpcg5 trivial hrung5
  obtain ⟨fg7, stg7, hfg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hc23a2))) fg6 stg6 hpcg6 trivial hrung6
  obtain ⟨fg8, stg8, hfg8, hsg8, hpcg8, hqg8, hrung8⟩ := exec_movToR0 2 (by decide) (codeAt_head hc23b) fg7 stg7 (by clear * - hpcg7; omega) trivial hrung7
  obtain ⟨fg9, stg9, hfg9, hsg9, hpcg9, hqg9, hrung9⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc23b)) fg8 stg8 hpcg8 trivial hrung8
  obtain ⟨fg10, stg10, hfg10, hsg10, hpcg10, ⟨_, hqg10⟩, hrung10⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc23b))) fg9 stg9 hpcg9 trivial hrung9
  obtain ⟨fg11, stg11, hfg11, hsg11, hpcg11, hqg11, hrung11⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc23b)))) fg10 stg10 hpcg10 trivial hrung10
  obtain ⟨fg12, stg12, hfg12, hsg12, hpcg12, hqg12, hrung12⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc23b))))) fg11 stg11 hpcg11 trivial hrung11
  obtain ⟨fg13, stg13, hfg13, hsg13, hpcg13, ⟨_, hqg13⟩, hrung13⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc23b)))))) fg12 stg12 hpcg12 trivial hrung12
  have hS9AtE9 : ste9.mem StdRam.S9 = elem := by
    rw [hste9, memWrite_ne (by unfold Ram.BLK_W StdRam.S9; omega),
        memWrite_ne (by unfold Ram.BLK_W StdRam.S9; omega), memWrite_same]
  have hS10AtE9 : ste9.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat (bufLen + Ram.BLK_W)) := by
    rw [hste9, memWrite_ne (by unfold Ram.BLK_W StdRam.S10; omega),
        memWrite_ne (by unfold Ram.BLK_W StdRam.S10; omega), memWrite_ne (by decide), hS10AtC9]
  have hstg7 : stg7.r1 = Goldilocks.ofNat (bufLen + Ram.BLK_W) ∧
      stg7.r2 = elem.c2 ∧ stg7.r3 = elem.c3 ∧ stg7.mem = ste9.mem := by
    rw [hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, hqg0]
    simp only [VmState.setReg, zero_add_frh (a := StdRam.S9) (by decide),
      zero_add_frh (a := StdRam.S10) (by decide), hS9AtE9, hS10AtE9, ext5GetLimb, GoldilocksExt5.embed, and_self]
  have hstg13 : stg13.mem =
      memWrite (memWrite ste9.mem (Ram.BLK_W + (bufLen + 2)) (GoldilocksExt5.embed elem.c2))
        (Ram.BLK_W + (bufLen + 3)) (GoldilocksExt5.embed elem.c3) := by
    rw [hqg13, hqg12, hqg11, hqg10, hqg9, hqg8]
    simp only [VmState.getReg, hstg7.1, hstg7.2.1, hstg7.2.2.1, hstg7.2.2.2,
      hBwOff 2 (by decide), hBwOff 3 (by decide)]
  obtain ⟨fh0, sth0, hfh0, hsh0, hpch0, hqh0, hrunh0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR3 fg13 stg13 (by clear * - hpcg13; omega) trivial hrung13
  obtain ⟨fh1, sth1, hfh1, hsh1, hpch1, ⟨_, hqh1⟩, hrunh1⟩ := exec_loadMem (codeAt_head hcSt4) fh0 sth0 hpch0 trivial hrunh0
  obtain ⟨fh2, sth2, hfh2, hsh2, hpch2, hqh2, hrunh2⟩ := exec_ext5GetLimb 4 (by decide) (codeAt_head (codeAt_tail hcSt4)) fh1 sth1 hpch1 trivial hrunh1
  obtain ⟨fh3, sth3, hfh3, hsh3, hpch3, hqh3, hrunh3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSt4))) fh2 sth2 hpch2 trivial hrunh2
  obtain ⟨fh4, sth4, hfh4, hsh4, hpch4, ⟨_, hqh4⟩, hrunh4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSt4)))) fh3 sth3 hpch3 trivial hrunh3
  have hcSt4b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSt4)))
  obtain ⟨fh5, sth5, hfh5, hsh5, hpch5, hqh5, hrunh5⟩ := exec_movFromR0 1 (by decide) (codeAt_head hcSt4b) fh4 sth4 hpch4 trivial hrunh4
  obtain ⟨fh6, sth6, hfh6, hsh6, hpch6, hqh6, hrunh6⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcSt4b)) fh5 sth5 hpch5 trivial hrunh5
  obtain ⟨fh7, sth7, hfh7, hsh7, hpch7, hqh7, hrunh7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcSt4b))) fh6 sth6 hpch6 trivial hrunh6
  obtain ⟨fh8, sth8, hfh8, hsh8, hpch8, ⟨_, hqh8⟩, hrunh8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSt4b)))) fh7 sth7 hpch7 trivial hrunh7
  obtain ⟨fh9, sth9, hfh9, hsh9, hpch9, hqh9, hrunh9⟩ :=
    exec_jmp (target := pc + 18) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSt4b))))) fh8 sth8 hpch8 trivial hrunh8
  have hS9AtG13 : stg13.mem StdRam.S9 = elem := by
    rw [hstg13, memWrite_ne (by unfold Ram.BLK_W StdRam.S9; omega),
        memWrite_ne (by unfold Ram.BLK_W StdRam.S9; omega), hS9AtE9]
  have hS10AtG13 : stg13.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat (bufLen + Ram.BLK_W)) := by
    rw [hstg13, memWrite_ne (by unfold Ram.BLK_W StdRam.S10; omega),
        memWrite_ne (by unfold Ram.BLK_W StdRam.S10; omega), hS10AtE9]
  have hsth5 : sth5.r1 = Goldilocks.ofNat (bufLen + Ram.BLK_W) ∧
      sth5.r2 = elem.c4 ∧ sth5.mem = stg13.mem := by
    rw [hqh5, hqh4, hqh3, hqh2, hqh1, hqh0]
    simp only [VmState.setReg, zero_add_frh (a := StdRam.S9) (by decide),
      zero_add_frh (a := StdRam.S10) (by decide), hS9AtG13, hS10AtG13, ext5GetLimb, GoldilocksExt5.embed, and_self]
  have hsth9 : sth9.mem =
      memWrite stg13.mem (Ram.BLK_W + (bufLen + 4)) (GoldilocksExt5.embed elem.c4) := by
    rw [hqh9, hqh8, hqh7, hqh6]
    simp only [VmState.getReg, hsth5.1, hsth5.2.1, hsth5.2.2, hBwOff 4 (by decide)]
  refine ⟨fh9, sth9,
    by clear * - hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfc7 hfc8 hfc9 hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfd7 hfd8 hfe1 hfe2 hfe3 hfe4 hfe5 hfe6 hfe7 hfe8 hfe9 hfg0 hfg1 hfg2 hfg3 hfg4 hfg5 hfg6 hfg7 hfg8 hfg9 hfg10 hfg11 hfg12 hfg13 hfh0 hfh1 hfh2 hfh3 hfh4 hfh5 hfh6 hfh7 hfh8 hfh9; omega,
    by clear * - hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsc7 hsc8 hsc9 hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7 hsd8 hse1 hse2 hse3 hse4 hse5 hse6 hse7 hse8 hse9 hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsg10 hsg11 hsg12 hsg13 hsh0 hsh1 hsh2 hsh3 hsh4 hsh5 hsh6 hsh7 hsh8 hsh9; omega,
    hpch9, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrunh9⟩
  · rw [hsth9, memWrite_ne (by unfold Ram.BLK_W StdRam.S1; omega), hstg13,
        memWrite_ne (by unfold Ram.BLK_W StdRam.S1; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S1; omega),
        hste9, memWrite_ne (by unfold Ram.BLK_W StdRam.S1; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S1; omega),
        memWrite_ne (by decide), hstc9.2, memWrite_same]
  · rw [hsth9, memWrite_ne (by unfold Ram.BLK_W StdRam.S2; omega), hstg13,
        memWrite_ne (by unfold Ram.BLK_W StdRam.S2; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S2; omega),
        hste9, memWrite_ne (by unfold Ram.BLK_W StdRam.S2; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S2; omega),
        memWrite_ne (by decide), hstc9.2, memWrite_ne (by decide), memWrite_same]
  · rw [hsth9, memWrite_ne (by unfold Ram.BLK_W StdRam.S5; omega), hstg13,
        memWrite_ne (by unfold Ram.BLK_W StdRam.S5; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S5; omega),
        hste9, memWrite_ne (by unfold Ram.BLK_W StdRam.S5; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S5; omega),
        memWrite_ne (by decide), hstc9.2, memWrite_ne (by decide), memWrite_ne (by decide),
        hstb8.2, memWrite_ne (by decide), memWrite_same]
  · rw [hsth9, memWrite_ne (by omega), hstg13, memWrite_ne (by omega), memWrite_ne (by omega),
        hste9, memWrite_ne (by omega), memWrite_same]
  · rw [hsth9, memWrite_ne (by omega), hstg13, memWrite_ne (by omega), memWrite_ne (by omega),
        hste9, memWrite_same]
  · rw [hsth9, memWrite_ne (by omega), hstg13, memWrite_ne (by omega), memWrite_same]
  · rw [hsth9, memWrite_ne (by omega), hstg13, memWrite_same]
  · rw [hsth9, memWrite_same]
  · intro a ⟨h5, h10, h2, h1, h9, hbw⟩
    rw [hsth9, memWrite_ne (by omega), hstg13, memWrite_ne (by omega), memWrite_ne (by omega),
        hste9, memWrite_ne (by omega), memWrite_ne (by omega), memWrite_ne h9,
        hstc9.2, memWrite_ne h1, memWrite_ne h2, hstb8.2, memWrite_ne h10, memWrite_ne h5]

/-- Helper: execute `b2_hes_refill` loop (`pc + 18 .. pc + 95`), exiting either to `pc + 95`
(`rem = 0, bufLen < 16`) or to `pc + 135` (`16 ≤ bufLen ≤ 20`). -/
private theorem exec_hes_refill {pc base blkIdx : Nat} {elems : List GoldilocksExt5}
    {mem0 : Nat → GoldilocksExt5} {stS0 stS3 stS4 stS15 stBN : GoldilocksExt5}
    (hpcOrd : pc + 330 < Goldilocks.order)
    (hlen : 40 * elems.length < 2 ^ 32)
    (hbaseOrd : base + elems.length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < elems.length, ¬ HesFootprint (base + i))
    (hElems : ∀ i (hi : i < elems.length), mem0 (base + i) = elems[i]'hi)
    (hcRefill : CodeAt prog (pc + 18)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S2, insBeq 1 (pc + 95),
        insLoadMem StdRam.S5, insMovFromR0 2,
        insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
        insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
        insMoviNat 20, insBeq 2 (pc + 135),
        insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
        insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10,
        insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
        insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
        insMovToR0 2, insMovFromR0 1, insLoadMem 0,
        insExt5GetLimb 0, insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3] ++
       emitSetReg 1 0 ++
       [insStoreMem StdRam.S9,
        insLoadMem StdRam.S10, insMovFromR0 1,
        insMovToR0 2, insExt5FromR0, insStoreMem 0,
        insMovToR0 3, insExt5FromR0, insStoreMem 1] ++
       emitSetReg 1 0 ++
       [insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
        insLoadMem StdRam.S10, insMovFromR0 1,
        insMovToR0 2, insExt5FromR0, insStoreMem 2,
        insMovToR0 3, insExt5FromR0, insStoreMem 3] ++
       emitSetReg 1 0 ++
       [insLoadMem StdRam.S9, insExt5GetLimb 4, insMovFromR0 2,
        insLoadMem StdRam.S10, insMovFromR0 1,
        insMovToR0 2, insExt5FromR0, insStoreMem 4, insJmp (pc + 18)])) :
    let vals := ext5ListToVals elems
    let RInv : VmState → Prop := fun st =>
      ∃ unpacked bufLen : Nat,
        unpacked ≤ elems.length ∧ bufLen ≤ 20 ∧ 16 * blkIdx + bufLen = 5 * unpacked ∧
        st.mem StdRam.S0 = stS0 ∧ st.mem StdRam.S3 = stS3 ∧ st.mem StdRam.S4 = stS4 ∧
        st.mem StdRam.S15 = stS15 ∧ st.mem Ram.B2_NEXT_H = stBN ∧
        st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unpacked)) ∧
        st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (elems.length - unpacked)) ∧
        st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bufLen) ∧
        (∀ j < bufLen, (st.mem (Ram.BLK_W + j)).c0 = vals.getD (16 * blkIdx + j) Goldilocks.zero) ∧
        MemAgreeOn (fun a => ¬ HesFootprint a) mem0 st.mem
    let RDone : VmState → Prop := fun st =>
      ∃ unpacked bufLen : Nat,
        unpacked ≤ elems.length ∧ bufLen ≤ 20 ∧ 16 * blkIdx + bufLen = 5 * unpacked ∧
        ((st.pc = pc + 95 ∧ unpacked = elems.length ∧ st.r1 = Goldilocks.ofNat 0) ∨
         (st.pc = pc + 135 ∧ 16 ≤ bufLen)) ∧
        st.mem StdRam.S0 = stS0 ∧ st.mem StdRam.S3 = stS3 ∧ st.mem StdRam.S4 = stS4 ∧
        st.mem StdRam.S15 = stS15 ∧ st.mem Ram.B2_NEXT_H = stBN ∧
        st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unpacked)) ∧
        st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (elems.length - unpacked)) ∧
        st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bufLen) ∧
        (∀ j < bufLen, (st.mem (Ram.BLK_W + j)).c0 = vals.getD (16 * blkIdx + j) Goldilocks.zero) ∧
        MemAgreeOn (fun a => ¬ HesFootprint a) mem0 st.mem
    ∀ (f0 : Nat) (st0 : VmState), st0.pc = pc + 18 → RInv st0 →
      runMicroVmFuel prog pubIo memSize tape f0 st0 = some true →
      ∃ f1 st1, f1 < f0 ∧ st0.step < st1.step ∧ RDone st1 ∧
        runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  dsimp only
  set vals := ext5ListToVals elems
  have hcodeR : CodeAt prog (pc + 18) (emitSetReg 1 0 ++
      ([insLoadMem StdRam.S2, insBeq 1 (pc + 95), insLoadMem StdRam.S5, insMovFromR0 2] ++
       ([insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
         insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
         insMoviNat 20, insBeq 2 (pc + 135)] ++
        ([insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
          insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10,
          insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
          insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1] ++
         ([insMovToR0 2, insMovFromR0 1, insLoadMem 0,
           insExt5GetLimb 0, insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3] ++
          (emitSetReg 1 0 ++
           ([insStoreMem StdRam.S9, insLoadMem StdRam.S10, insMovFromR0 1,
             insMovToR0 2, insExt5FromR0, insStoreMem 0,
             insMovToR0 3, insExt5FromR0, insStoreMem 1] ++
            (emitSetReg 1 0 ++
             ([insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
               insLoadMem StdRam.S10, insMovFromR0 1,
               insMovToR0 2, insExt5FromR0, insStoreMem 2,
               insMovToR0 3, insExt5FromR0, insStoreMem 3] ++
              (emitSetReg 1 0 ++
               [insLoadMem StdRam.S9, insExt5GetLimb 4, insMovFromR0 2,
                insLoadMem StdRam.S10, insMovFromR0 1,
                insMovToR0 2, insExt5FromR0, insStoreMem 4, insJmp (pc + 18)])))))))))) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcRefill
  have ⟨hcSR0, r1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcHdr4, r2⟩ := codeAt_split r1 (n := 4)
  have ⟨hcChk10, r3⟩ := codeAt_split r2 (n := 10)
  have ⟨hcUpd17, r4⟩ := codeAt_split (codeAt_reidx (pc + 34) r3 (by omega)) (n := 17)
  have ⟨hcLd7, r5⟩ := codeAt_split (codeAt_reidx (pc + 51) r4 (by omega)) (n := 7)
  have ⟨hcSR1, r6⟩ := codeAt_split (codeAt_reidx (pc + 58) r5 (by omega)) (n := 2)
  have ⟨hcSt01, r7⟩ := codeAt_split (codeAt_reidx (pc + 60) r6 (by omega)) (n := 9)
  have ⟨hcSR2, r8⟩ := codeAt_split (codeAt_reidx (pc + 69) r7 (by omega)) (n := 2)
  have ⟨hcSt23, r9⟩ := codeAt_split (codeAt_reidx (pc + 71) r8 (by omega)) (n := 13)
  have ⟨hcSR3, hcSt4'⟩ := codeAt_split (codeAt_reidx (pc + 84) r9 (by omega)) (n := 2)
  have hcSt4 := codeAt_reidx (pc + 86) hcSt4' (by omega)
  clear hcRefill hcodeR r1 r2 r3 r4 r5 r6 r7 r8 r9 hcSt4'
  intro f0
  induction f0 using Nat.strong_induction_on with
  | ind f0 ih =>
    intro st0 hpc0 ⟨unpacked, bufLen, hunpLe, hblLe, heq5, hS0, hS3, hS4, hS15, hBN, hS1, hS2, hS5, hBuf, hFr⟩ hrun0
    obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ :=
      exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR0 f0 st0 hpc0 trivial hrun0
    obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcHdr4) fa0 sta0 hpca0 trivial hruna0
    obtain ⟨fa2, sta2, hfa2, hsa2, hruna2, hbrRem⟩ :=
      exec_beq_split (rs := 1) (target := pc + 95) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail hcHdr4)) hpca1 hruna1
    have hsta1 : sta1.r0 = Goldilocks.ofNat (elems.length - unpacked) ∧ sta1.r1 = Goldilocks.ofNat 0 ∧ sta1.mem = st0.mem := by
      rw [hqa1, hqa0]; simp [VmState.setReg, zero_add_frh (a := StdRam.S2) (by decide), hS2, GoldilocksExt5.embed]
    rcases hbrRem with ⟨hremZ, hsta2⟩ | ⟨hremNz, hsta2⟩
    · simp only [VmState.getReg, hsta1.1, hsta1.2.1] at hremZ
      have hrz : elems.length - unpacked = 0 :=
        gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hremZ
      have hma2 : sta2.mem = st0.mem := by rw [hsta2, hsta1.2.2]
      exact ⟨fa2, sta2, by omega, by omega,
        ⟨unpacked, bufLen, hunpLe, hblLe, heq5, Or.inl ⟨by rw [hsta2], by omega, by rw [hsta2, hsta1.2.1]⟩,
         by rw [hma2, hS0], by rw [hma2, hS3], by rw [hma2, hS4], by rw [hma2, hS15], by rw [hma2, hBN],
         by rw [hma2, hS1], by rw [hma2, hS2], by rw [hma2, hS5],
         fun j hj => by rw [hma2]; exact hBuf j hj, fun a ha => by rw [hma2, hFr a ha]⟩, hruna2⟩
    · simp only [VmState.getReg, hsta1.1, hsta1.2.1] at hremNz
      have hunpLt : unpacked < elems.length := by
        by_contra hge; have hz : elems.length - unpacked = 0 := by omega
        exact hremNz (by rw [hz])
      obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, hqa3⟩, hruna3⟩ :=
        exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcHdr4))) fa2 sta2 (by rw [hsta2]) trivial hruna2
      obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ :=
        exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcHdr4)))) fa3 sta3 hpca3 trivial hruna3
      have hsta4 : sta4.r1 = Goldilocks.ofNat 0 ∧ sta4.r2 = Goldilocks.ofNat bufLen ∧ sta4.mem = st0.mem := by
        rw [hqa4, hqa3, hsta2]; simp [VmState.setReg, hsta1.2.1, hsta1.2.2, zero_add_frh (a := StdRam.S5) (by decide), hS5, GoldilocksExt5.embed]
      obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, ⟨hr15, hr25, hm5⟩, hruna5⟩ :=
        exec_hes_check16to20 (by clear * - hpcOrd; omega) hblLe hcChk10 fa4 sta4 (by clear * - hpca4; omega) hsta4.2.1 hruna4
      have hma5 : sta5.mem = st0.mem := hm5.trans hsta4.2.2
      by_cases hbl16 : 16 ≤ bufLen
      · simp only [hbl16, ↓reduceIte] at hpca5
        exact ⟨fa5, sta5, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5; omega,
          by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5; omega,
          ⟨unpacked, bufLen, hunpLe, hblLe, heq5, Or.inr ⟨hpca5, hbl16⟩,
           by rw [hma5, hS0], by rw [hma5, hS3], by rw [hma5, hS4], by rw [hma5, hS15], by rw [hma5, hBN],
           by rw [hma5, hS1], by rw [hma5, hS2], by rw [hma5, hS5],
           fun j hj => by rw [hma5]; exact hBuf j hj, fun a ha => by rw [hma5, hFr a ha]⟩, hruna5⟩
      · simp only [hbl16, ↓reduceIte] at hpca5
        have hblLt16 : bufLen < 16 := by omega
        set elem := elems[unpacked]'hunpLt
        obtain ⟨fu, stu, hfu, hsu, hpcu, ⟨huS1, huS2, huS5, hu0, hu1, hu2, hu3, hu4, huFr⟩, hrunu⟩ :=
          exec_hes_unpack_one (base := base) (unpacked := unpacked) (bufLen := bufLen)
            (rem := elems.length - unpacked) (elem := elem)
            hpcOrd hblLt16 (by omega) (by rw [gl_order_val]; omega) (by omega)
            hcUpd17 hcLd7 hcSR1 hcSt01 hcSR2 hcSt23 hcSR3 hcSt4 (hbaseDisj unpacked hunpLt)
            fa5 sta5 (by clear * - hpca5; omega)
            ⟨hr15.trans hsta4.1, hr25.trans hsta4.2.1, by rw [hma5, hS1], by rw [hma5, hS2],
             by rw [hma5, hFr _ (hbaseDisj unpacked hunpLt), hElems unpacked hunpLt]⟩ hruna5
        have hKeepU : ∀ a, a ≠ StdRam.S5 → a ≠ StdRam.S10 → a ≠ StdRam.S2 → a ≠ StdRam.S1 → a ≠ StdRam.S9 →
            ¬ (Ram.BLK_W + bufLen ≤ a ∧ a < Ram.BLK_W + bufLen + 5) → stu.mem a = st0.mem a :=
          fun a h5 h10 h2 h1 h9 hbw => (huFr a ⟨h5, h10, h2, h1, h9, hbw⟩).trans (by rw [hma5])
        have hNotBw : ∀ x, x < Ram.BLK_W ∨ Ram.BLK_W + 20 ≤ x →
            ¬ (Ram.BLK_W + bufLen ≤ x ∧ x < Ram.BLK_W + bufLen + 5) := by omega
        have hS0U : stu.mem StdRam.S0 = stS0 := by
          rw [hKeepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (hNotBw _ (by decide)), hS0]
        have hS3U : stu.mem StdRam.S3 = stS3 := by
          rw [hKeepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (hNotBw _ (by decide)), hS3]
        have hS4U : stu.mem StdRam.S4 = stS4 := by
          rw [hKeepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (hNotBw _ (by decide)), hS4]
        have hS15U : stu.mem StdRam.S15 = stS15 := by
          rw [hKeepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (hNotBw _ (by decide)), hS15]
        have hBNU : stu.mem Ram.B2_NEXT_H = stBN := by
          rw [hKeepU _ (by decide) (by decide) (by decide) (by decide) (by decide) (hNotBw _ (by decide)), hBN]
        have hBufU : ∀ j < bufLen + 5, (stu.mem (Ram.BLK_W + j)).c0 = vals.getD (16 * blkIdx + j) Goldilocks.zero := by
          intro j hj
          by_cases hjb : j < bufLen
          · rw [hKeepU (Ram.BLK_W + j) (by unfold Ram.BLK_W StdRam.S5; omega)
                  (by unfold Ram.BLK_W StdRam.S10; omega) (by unfold Ram.BLK_W StdRam.S2; omega)
                  (by unfold Ram.BLK_W StdRam.S1; omega) (by unfold Ram.BLK_W StdRam.S9; omega) (by omega)]
            exact hBuf j hjb
          · have hltV : 16 * blkIdx + j < vals.length := by rw [ext5ListToVals_length]; omega
            have hge := ext5ListToVals_getElem elems (16 * blkIdx + j) (by omega)
            rw [List.getD_eq_getElem _ _ hltV, hge]
            have hdiv : (16 * blkIdx + j) / 5 = unpacked := by omega
            have hmod : (16 * blkIdx + j) % 5 = j - bufLen := by omega
            rw [Nat.add_zero] at hu0
            have hjc : j = bufLen ∨ j = bufLen + 1 ∨ j = bufLen + 2 ∨ j = bufLen + 3 ∨ j = bufLen + 4 := by omega
            rcases hjc with rfl | rfl | rfl | rfl | rfl
            · rw [hu0]; simp only [GoldilocksExt5.embed, hdiv, hmod, Nat.sub_self, ext5GetLimb, elem]
            · rw [hu1]; simp only [GoldilocksExt5.embed, hdiv, hmod, show bufLen + 1 - bufLen = 1 by omega, ext5GetLimb, elem]
            · rw [hu2]; simp only [GoldilocksExt5.embed, hdiv, hmod, show bufLen + 2 - bufLen = 2 by omega, ext5GetLimb, elem]
            · rw [hu3]; simp only [GoldilocksExt5.embed, hdiv, hmod, show bufLen + 3 - bufLen = 3 by omega, ext5GetLimb, elem]
            · rw [hu4]; simp only [GoldilocksExt5.embed, hdiv, hmod, show bufLen + 4 - bufLen = 4 by omega, ext5GetLimb, elem]
        have hFrU : MemAgreeOn (fun a => ¬ HesFootprint a) mem0 stu.mem := fun a ha => by
          have hnb := not_hes_blkw ha
          rw [hKeepU a (not_hes_s5 ha) (not_hes_s10 ha) (not_hes_s2 ha) (not_hes_s1 ha) (not_hes_s9 ha)
                (fun h => hnb ⟨by omega, by omega⟩), hFr a ha]
        obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hDone, hrunEnd⟩ :=
          ih fu (by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfu; omega) stu hpcu
          ⟨unpacked + 1, bufLen + 5, by omega, by omega, by omega,
           hS0U, hS3U, hS4U, hS15U, hBNU, huS1,
           by simpa only [show elems.length - unpacked - 1 = elems.length - (unpacked + 1) by omega] using huS2,
           huS5, hBufU, hFrU⟩ hrunu
        exact ⟨fEnd, stEnd, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfu hfEnd; omega,
          by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsu hsEnd; omega, hDone, hrunEnd⟩

/-- Helper: execute `b2_hes_zpad` loop (`pc + 113 .. pc + 122`), zeroing `BLK_W[idx..15]`. -/
private theorem exec_hes_zpad {pc : Nat} (hpcOrd : pc + 330 < Goldilocks.order)
    (hcZpad : CodeAt prog (pc + 113)
      [insMovToR0 2, insBeq 3 (pc + 122), insAddi Ram.BLK_W, insMovFromR0 1, insStoreMem 0,
       insMovToR0 2, insAddi 1, insMovFromR0 2, insJmp (pc + 113)]) :
    ∀ (f0 : Nat) (st0 : VmState) (idx : Nat),
      st0.pc = pc + 113 → idx ≤ 16 →
      st0.r2 = Goldilocks.ofNat idx → st0.r3 = Goldilocks.ofNat 16 → st0.e = GoldilocksExt5.zero →
      runMicroVmFuel prog pubIo memSize tape f0 st0 = some true →
      ∃ f1 st1, f1 < f0 ∧ st0.step < st1.step ∧ st1.pc = pc + 122 ∧
        (∀ j, idx ≤ j → j < 16 → st1.mem (Ram.BLK_W + j) = GoldilocksExt5.zero) ∧
        MemAgreeOn (fun a => ¬ (Ram.BLK_W + idx ≤ a ∧ a < Ram.BLK_W + 16)) st0.mem st1.mem ∧
        runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  intro f0
  induction f0 using Nat.strong_induction_on with
  | ind f0 ih =>
    intro st0 idx hpc0 hidx hr2 hr3 he hrun0
    obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_movToR0 2 (by decide) (codeAt_head hcZpad) f0 st0 hpc0 trivial hrun0
    obtain ⟨f2, st2, hf2, hs2, hrun2, hbr⟩ :=
      exec_beq_split (rs := 3) (target := pc + 122) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail hcZpad)) hpc1 hrun1
    rcases hbr with ⟨heq, hst2⟩ | ⟨hne, hst2⟩
    · rw [hq1] at heq; simp only [VmState.getReg, hr2, hr3] at heq
      have h16 : idx = 16 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) heq
      have hm2 : st2.mem = st0.mem := by rw [hst2, hq1]
      exact ⟨f2, st2, by omega, by omega, by rw [hst2], fun j h1 h2 => by omega,
        fun a _ => by rw [hm2], hrun2⟩
    · rw [hq1] at hne; simp only [VmState.getReg, hr2, hr3] at hne
      have hlt : idx < 16 := by
        by_contra hge; have h16 : idx = 16 := by omega
        exact hne (by rw [h16])
      have hcT := codeAt_tail (codeAt_tail hcZpad)
      obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_addi Ram.BLK_W (codeAt_head hcT) f2 st2 (by rw [hst2]) trivial hrun2
      obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcT)) f3 st3 hpc3 trivial hrun3
      obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcT))) f4 st4 hpc4 trivial hrun4
      obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcT)))) f5 st5 hpc5 trivial hrun5
      have hcT2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcT)))
      obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_addi 1 (codeAt_head hcT2) f6 st6 hpc6 trivial hrun6
      obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcT2)) f7 st7 hpc7 trivial hrun7
      obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
        exec_jmp (target := pc + 113) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail (codeAt_tail hcT2))) f8 st8 hpc8 trivial hrun8
      have haddr : (((Goldilocks.ofNat idx).add (Goldilocks.ofNat Ram.BLK_W)).add (Goldilocks.ofNat 0)).toNat = Ram.BLK_W + idx := by
        rw [gl_ofNat_zero, gl_add_zero, gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega)]; omega
      have hst5 : st5.r2 = Goldilocks.ofNat idx ∧ st5.r3 = Goldilocks.ofNat 16 ∧
          st5.e = GoldilocksExt5.zero ∧ st5.mem = memWrite st0.mem (Ram.BLK_W + idx) GoldilocksExt5.zero := by
        rw [hq5, hq4, hq3, hst2, hq1]
        simp only [VmState.setReg, VmState.getReg, hr2, hr3, he, haddr, and_self]
      have hst9 : st9.r2 = Goldilocks.ofNat (idx + 1) ∧ st9.r3 = Goldilocks.ofNat 16 ∧
          st9.e = GoldilocksExt5.zero ∧ st9.mem = memWrite st0.mem (Ram.BLK_W + idx) GoldilocksExt5.zero := by
        rw [hq9, hq8, hq7, hq6]
        simp only [VmState.setReg, VmState.getReg, hst5.1, hst5.2.1, hst5.2.2.1, hst5.2.2.2, gl_add_ofNat_eq, and_self]
      obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpcEnd, hZEnd, hFrEnd, hrunEnd⟩ :=
        ih f9 (by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9; omega) st9 (idx + 1) hpc9 (by omega)
          hst9.1 hst9.2.1 hst9.2.2.1 hrun9
      refine ⟨fEnd, stEnd, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hfEnd; omega,
        by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hsEnd; omega, hpcEnd, ?_, ?_, hrunEnd⟩
      · intro j hj1 hj2
        by_cases hje : j = idx
        · subst hje; rw [hFrEnd _ (by omega), hst9.2.2.2, memWrite_same]
        · exact hZEnd j (by omega) hj2
      · intro a ha
        rw [hFrEnd a (by omega), hst9.2.2.2, memWrite_ne (by omega)]

/-- Helper: execute `b2_hes_emit` (`pc + 153 .. pc + 241`), allocating `hCur` into `S6` and
feeding `BLK_W[0..15]` into `packTable[8*hCur + 0..7]`. -/
private theorem exec_hes_emit8 {pc : Nat}
    (hcEmit : CodeAt prog (pc + 153)
      (emitAllocB2H ++
       [insExt5FromR0, insStoreMem StdRam.S6, insScaleR0 8 0, insMovFromR0 3] ++
       emitHesFeedPair 0 ++ emitHesFeedPair 1 ++ emitHesFeedPair 2 ++ emitHesFeedPair 3 ++
       emitHesFeedPair 4 ++ emitHesFeedPair 5 ++ emitHesFeedPair 6 ++ emitHesFeedPair 7)) :
    ExecLeadsP prog pubIo memSize tape (pc + 153) (pc + 241)
      (fun st => 8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order)
      (fun st0 st1 =>
        let hCur := (st0.mem Ram.B2_NEXT_H).c0
        (∀ p < 8, tape.packTable (8 * hCur.toNat + p) =
          ((st0.mem (Ram.BLK_W + 2 * p)).c0.val, (st0.mem (Ram.BLK_W + 2 * p + 1)).c0.val)) ∧
        st1.mem = memWrite (memWrite st0.mem Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
          StdRam.S6 (GoldilocksExt5.embed hCur)) := by
  intro fuel st0 hpc hB2Ord hrun0
  have hcodeR : CodeAt prog (pc + 153) (emitAllocB2H ++
      ([insExt5FromR0, insStoreMem StdRam.S6, insScaleR0 8 0, insMovFromR0 3] ++
       (emitHesFeedPair 0 ++ (emitHesFeedPair 1 ++ (emitHesFeedPair 2 ++ (emitHesFeedPair 3 ++
        (emitHesFeedPair 4 ++ (emitHesFeedPair 5 ++ (emitHesFeedPair 6 ++ emitHesFeedPair 7))))))))) := by
    simpa only [List.append_assoc] using hcEmit
  have ⟨hcAlloc, r1⟩ := codeAt_split hcodeR (n := 8)
  have ⟨hc4, r2⟩ := codeAt_split r1 (n := 4)
  have ⟨hcP0, r3⟩ := codeAt_split r2 (n := 8)
  have ⟨hcP1, r4⟩ := codeAt_split r3 (n := 10)
  have ⟨hcP2, r5⟩ := codeAt_split r4 (n := 10)
  have ⟨hcP3, r6⟩ := codeAt_split r5 (n := 10)
  have ⟨hcP4, r7⟩ := codeAt_split r6 (n := 10)
  have ⟨hcP5, r8⟩ := codeAt_split r7 (n := 10)
  have ⟨hcP6, hcP7⟩ := codeAt_split r8 (n := 10)
  obtain ⟨f0, stA, hf0, hs0, hpcA, ⟨hr0A, hr1A, _, hmA⟩, hrunA⟩ := exec_emitAllocB2H hcAlloc fuel st0 hpc trivial hrun0
  set hCur := (st0.mem Ram.B2_NEXT_H).c0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_ext5FromR0 (codeAt_head hc4) f0 stA hpcA trivial hrunA
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ := exec_storeMem (codeAt_head (codeAt_tail hc4)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_scaleR0 8 0 (codeAt_head (codeAt_tail (codeAt_tail hc4))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4)))) f3 st3 hpc3 trivial hrun3
  have hst4 : st4.r1 = Goldilocks.ofNat 0 ∧ st4.r3 = Goldilocks.ofNat (8 * hCur.toNat) ∧
      st4.mem = memWrite (memWrite st0.mem Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
        StdRam.S6 (GoldilocksExt5.embed hCur) := by
    have hmul8 : ((Goldilocks.ofNat 8).mul hCur).add (Goldilocks.ofNat 0) = Goldilocks.ofNat (8 * hCur.toNat) := by
      rw [gl_ofNat_zero, gl_add_zero]
      conv_lhs => rw [← gl_ofNat_toNat hCur]
      exact gl_mul_ofNat_eq 8 hCur.toNat
    rw [hq4, hq3, hq2, hq1]; dsimp only [VmState.setReg]
    rw [hr0A, hr1A, hmA, zero_add_frh (a := StdRam.S6) (by decide)]
    exact ⟨rfl, hmul8, rfl⟩
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, ⟨hpk0, hr30, hmp0⟩, hrunp0⟩ := exec_emitHesFeedPair (p := 0) (pid := 8 * hCur.toNat + 0) (by decide) (by omega) hcP0 f4 st4 (by clear * - hpc4; omega) ⟨fun _ => hst4.1, hst4.2.1⟩ hrun4
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, ⟨hpk1, hr31, hmp1⟩, hrunp1⟩ := exec_emitHesFeedPair (p := 1) (pid := 8 * hCur.toNat + 1) (by decide) (by omega) hcP1 fp0 stp0 (by clear * - hpcp0; simp at hpcp0; omega) ⟨fun h => by omega, hr30⟩ hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, ⟨hpk2, hr32, hmp2⟩, hrunp2⟩ := exec_emitHesFeedPair (p := 2) (pid := 8 * hCur.toNat + 2) (by decide) (by omega) hcP2 fp1 stp1 (by clear * - hpcp1; simp at hpcp1; omega) ⟨fun h => by omega, hr31⟩ hrunp1
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨hpk3, hr33, hmp3⟩, hrunp3⟩ := exec_emitHesFeedPair (p := 3) (pid := 8 * hCur.toNat + 3) (by decide) (by omega) hcP3 fp2 stp2 (by clear * - hpcp2; simp at hpcp2; omega) ⟨fun h => by omega, hr32⟩ hrunp2
  obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, ⟨hpk4, hr34, hmp4⟩, hrunp4⟩ := exec_emitHesFeedPair (p := 4) (pid := 8 * hCur.toNat + 4) (by decide) (by omega) hcP4 fp3 stp3 (by clear * - hpcp3; simp at hpcp3; omega) ⟨fun h => by omega, hr33⟩ hrunp3
  obtain ⟨fp5, stp5, hfp5, hsp5, hpcp5, ⟨hpk5, hr35, hmp5⟩, hrunp5⟩ := exec_emitHesFeedPair (p := 5) (pid := 8 * hCur.toNat + 5) (by decide) (by omega) hcP5 fp4 stp4 (by clear * - hpcp4; simp at hpcp4; omega) ⟨fun h => by omega, hr34⟩ hrunp4
  obtain ⟨fp6, stp6, hfp6, hsp6, hpcp6, ⟨hpk6, hr36, hmp6⟩, hrunp6⟩ := exec_emitHesFeedPair (p := 6) (pid := 8 * hCur.toNat + 6) (by decide) (by omega) hcP6 fp5 stp5 (by clear * - hpcp5; simp at hpcp5; omega) ⟨fun h => by omega, hr35⟩ hrunp5
  obtain ⟨fp7, stp7, hfp7, hsp7, hpcp7, ⟨hpk7, _, hmp7⟩, hrunp7⟩ := exec_emitHesFeedPair (p := 7) (pid := 8 * hCur.toNat + 7) (by decide) (by omega) hcP7 fp6 stp6 (by clear * - hpcp6; simp at hpcp6; omega) ⟨fun h => by omega, hr36⟩ hrunp6
  have hmemEq : ∀ p < 8, st4.mem (Ram.BLK_W + 2 * p) = st0.mem (Ram.BLK_W + 2 * p) ∧
      st4.mem (Ram.BLK_W + 2 * p + 1) = st0.mem (Ram.BLK_W + 2 * p + 1) := fun p hp => by
    rw [hst4.2.2]
    exact ⟨by rw [memWrite_ne (by unfold Ram.BLK_W StdRam.S6; omega), memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega)],
      by rw [memWrite_ne (by unfold Ram.BLK_W StdRam.S6; omega), memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega)]⟩
  have hmpAll : stp7.mem = st4.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans (hmp1.trans hmp0))))))
  refine ⟨fp7, stp7,
    by clear * - hf0 hf1 hf2 hf3 hf4 hfp0 hfp1 hfp2 hfp3 hfp4 hfp5 hfp6 hfp7; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hsp0 hsp1 hsp2 hsp3 hsp4 hsp5 hsp6 hsp7; omega,
    by clear * - hpcp7; simp at hpcp7; omega, ⟨?_, hmpAll.trans hst4.2.2⟩, hrunp7⟩
  intro p hp
  have hpc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hpk0, (hmemEq 0 (by decide)).1, (hmemEq 0 (by decide)).2]
  · rw [hpk1, hmp0, (hmemEq 1 (by decide)).1, (hmemEq 1 (by decide)).2]
  · rw [hpk2, hmp1, hmp0, (hmemEq 2 (by decide)).1, (hmemEq 2 (by decide)).2]
  · rw [hpk3, hmp2, hmp1, hmp0, (hmemEq 3 (by decide)).1, (hmemEq 3 (by decide)).2]
  · rw [hpk4, hmp3, hmp2, hmp1, hmp0, (hmemEq 4 (by decide)).1, (hmemEq 4 (by decide)).2]
  · rw [hpk5, hmp4, hmp3, hmp2, hmp1, hmp0, (hmemEq 5 (by decide)).1, (hmemEq 5 (by decide)).2]
  · rw [hpk6, hmp5, hmp4, hmp3, hmp2, hmp1, hmp0, (hmemEq 6 (by decide)).1, (hmemEq 6 (by decide)).2]
  · rw [hpk7, hmp6, hmp5, hmp4, hmp3, hmp2, hmp1, hmp0, (hmemEq 7 (by decide)).1, (hmemEq 7 (by decide)).2]

/-- Helper: execute `b2_hes_shift` (`pc + 274 .. pc + 294`), shifting `BLK_W[16..19] -> BLK_W[0..3]`
and updating `S5 -= 16`, `S3 = 0`, `S0 = S6`, jumping to `pc + 18`. -/
private theorem exec_hes_shift {pc bufLen : Nat}
    (hpcOrd : pc + 330 < Goldilocks.order) (hbl : 16 ≤ bufLen ∧ bufLen ≤ 20)
    (hcShift : CodeAt prog (pc + 274)
      (emitSetReg 1 0 ++
       [insLoadMem (Ram.BLK_W + 16), insStoreMem (Ram.BLK_W + 0),
        insLoadMem (Ram.BLK_W + 17), insStoreMem (Ram.BLK_W + 1),
        insLoadMem (Ram.BLK_W + 18), insStoreMem (Ram.BLK_W + 2),
        insLoadMem (Ram.BLK_W + 19), insStoreMem (Ram.BLK_W + 3),
        insLoadMem StdRam.S5, insSubi 16, insExt5FromR0, insStoreMem StdRam.S5,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3,
        insLoadMem StdRam.S6, insStoreMem StdRam.S0, insJmp (pc + 18)])) :
    ExecLeadsP prog pubIo memSize tape (pc + 274) (pc + 18)
      (fun st => st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bufLen))
      (fun st0 st1 =>
        (∀ j < 4, st1.mem (Ram.BLK_W + j) = st0.mem (Ram.BLK_W + 16 + j)) ∧
        st1.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat (bufLen - 16)) ∧
        st1.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem StdRam.S0 = st0.mem StdRam.S6 ∧
        MemAgreeOn (fun a => ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 4) ∧
          a ≠ StdRam.S5 ∧ a ≠ StdRam.S3 ∧ a ≠ StdRam.S0) st0.mem st1.mem) := by
  intro fuel st0 hpc hS5 hrun0
  have hcodeR : CodeAt prog (pc + 274) (emitSetReg 1 0 ++
      ([insLoadMem (Ram.BLK_W + 16), insStoreMem (Ram.BLK_W + 0),
        insLoadMem (Ram.BLK_W + 17), insStoreMem (Ram.BLK_W + 1),
        insLoadMem (Ram.BLK_W + 18), insStoreMem (Ram.BLK_W + 2),
        insLoadMem (Ram.BLK_W + 19), insStoreMem (Ram.BLK_W + 3)] ++
       [insLoadMem StdRam.S5, insSubi 16, insExt5FromR0, insStoreMem StdRam.S5,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3,
        insLoadMem StdRam.S6, insStoreMem StdRam.S0, insJmp (pc + 18)])) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcShift
  have ⟨hcSR, r1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcCpy, hcEnd⟩ := codeAt_split r1 (n := 8)
  obtain ⟨f0, stA, hf0, hs0, hpcA, hq0, hrunA⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcCpy) f0 stA hpcA trivial hrunA
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ := exec_storeMem (codeAt_head (codeAt_tail hcCpy)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcCpy))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcCpy)))) f3 st3 hpc3 trivial hrun3
  have hcCpy2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcCpy)))
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_loadMem (codeAt_head hcCpy2) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ := exec_storeMem (codeAt_head (codeAt_tail hcCpy2)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcCpy2))) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨_, hq8⟩, hrun8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcCpy2)))) f7 st7 hpc7 trivial hrun7
  have hst8 : st8.r1 = Goldilocks.ofNat 0 ∧
      st8.mem = memWrite (memWrite (memWrite (memWrite st0.mem
        (Ram.BLK_W + 0) (st0.mem (Ram.BLK_W + 16)))
        (Ram.BLK_W + 1) (st0.mem (Ram.BLK_W + 17)))
        (Ram.BLK_W + 2) (st0.mem (Ram.BLK_W + 18)))
        (Ram.BLK_W + 3) (st0.mem (Ram.BLK_W + 19)) := by
    rw [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, hq0]
    simp only [VmState.setReg, zero_add_frh (a := Ram.BLK_W + 0) (by decide),
      zero_add_frh (a := Ram.BLK_W + 1) (by decide), zero_add_frh (a := Ram.BLK_W + 2) (by decide),
      zero_add_frh (a := Ram.BLK_W + 3) (by decide), zero_add_frh (a := Ram.BLK_W + 16) (by decide),
      zero_add_frh (a := Ram.BLK_W + 17) (by decide), zero_add_frh (a := Ram.BLK_W + 18) (by decide),
      zero_add_frh (a := Ram.BLK_W + 19) (by decide),
      memWrite_ne (show Ram.BLK_W + 17 ≠ Ram.BLK_W + 0 by decide),
      memWrite_ne (show Ram.BLK_W + 18 ≠ Ram.BLK_W + 1 by decide),
      memWrite_ne (show Ram.BLK_W + 18 ≠ Ram.BLK_W + 0 by decide),
      memWrite_ne (show Ram.BLK_W + 19 ≠ Ram.BLK_W + 2 by decide),
      memWrite_ne (show Ram.BLK_W + 19 ≠ Ram.BLK_W + 1 by decide),
      memWrite_ne (show Ram.BLK_W + 19 ≠ Ram.BLK_W + 0 by decide), and_self]
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcEnd) f8 st8 (by clear * - hpc8; omega) trivial hrun8
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_subi 16 (codeAt_head (codeAt_tail hcEnd)) fa1 sta1 hpca1 trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcEnd))) fa2 sta2 hpca2 trivial hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, ⟨_, hqa4⟩, hruna4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcEnd)))) fa3 sta3 hpca3 trivial hruna3
  have hcEnd2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcEnd)))
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_moviNat 0 (codeAt_head hcEnd2) fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcEnd2)) fa5 sta5 hpca5 trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, ⟨_, hqa7⟩, hruna7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcEnd2))) fa6 sta6 hpca6 trivial hruna6
  obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, ⟨_, hqa8⟩, hruna8⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcEnd2)))) fa7 sta7 hpca7 trivial hruna7
  obtain ⟨fa9, sta9, hfa9, hsa9, hpca9, ⟨_, hqa9⟩, hruna9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcEnd2))))) fa8 sta8 hpca8 trivial hruna8
  obtain ⟨fa10, sta10, hfa10, hsa10, hpca10, hqa10, hruna10⟩ :=
    exec_jmp (target := pc + 18) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcEnd2)))))) fa9 sta9 hpca9 trivial hruna9
  have hsub16 : (Goldilocks.ofNat bufLen).sub (Goldilocks.ofNat 16) = Goldilocks.ofNat (bufLen - 16) := by
    apply toZMod_injective; rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    have hbl16 : (bufLen - 16) + 16 = bufLen := by omega
    conv_lhs => rw [← hbl16, Nat.cast_add]
    ring
  have hma10 : sta10.mem =
      memWrite (memWrite (memWrite st8.mem StdRam.S5 (GoldilocksExt5.embed (Goldilocks.ofNat (bufLen - 16))))
        StdRam.S3 (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        StdRam.S0 (st0.mem StdRam.S6) := by
    have hS58 : st8.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bufLen) := by
      rw [hst8.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS5]
    have hS68 : st8.mem StdRam.S6 = st0.mem StdRam.S6 := by
      rw [hst8.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]
    rw [hqa10, hqa9, hqa8, hqa7, hqa6, hqa5, hqa4, hqa3, hqa2, hqa1]
    simp only [hst8.1, zero_add_frh (a := StdRam.S5) (by decide), zero_add_frh (a := StdRam.S3) (by decide),
      zero_add_frh (a := StdRam.S6) (by decide), zero_add_frh (a := StdRam.S0) (by decide),
      hS58, GoldilocksExt5.embed, hsub16,
      memWrite_ne (show StdRam.S6 ≠ StdRam.S3 by decide), memWrite_ne (show StdRam.S6 ≠ StdRam.S5 by decide), hS68]
  refine ⟨fa10, sta10,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfa10; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsa10; omega,
    hpca10, ⟨?_, ?_, ?_, ?_, ?_⟩, hruna10⟩
  · intro j hj
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjc with rfl | rfl | rfl | rfl <;>
      simp [hma10, hst8.2, memWrite, Ram.BLK_W, StdRam.S0, StdRam.S3, StdRam.S5]
  · rw [hma10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · rw [hma10, memWrite_ne (by decide), memWrite_same]
  · rw [hma10, memWrite_same]
  · intro a ⟨hbw, h5, h3, h0⟩
    rw [hma10, memWrite_ne h0, memWrite_ne h3, memWrite_ne h5, hst8.2,
        memWrite_ne (by omega), memWrite_ne (by omega), memWrite_ne (by omega), memWrite_ne (by omega)]

/-- Helper: execute `b2_hes_full` (`pc + 135 .. pc + 153`), updating `S4 += 128` and `S8 = isLast`. -/
private theorem exec_hes_full {pc blkIdx bl1 rem : Nat}
    (hpcOrd : pc + 330 < Goldilocks.order) (hbl : 16 ≤ bl1 ∧ bl1 ≤ 20) (hremOrd : rem < Goldilocks.order)
    (hcFull : CodeAt prog (pc + 135)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8,
        insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 16, insBne 2 (pc + 153),
        insLoadMem StdRam.S2, insBne 1 (pc + 153),
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8])) :
    ExecLeadsP prog pubIo memSize tape (pc + 135) (pc + 153)
      (fun st =>
        st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)) ∧
        st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bl1) ∧
        st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat rem))
      (fun st0 st1 =>
        let isLast : Bool := decide (bl1 = 16 ∧ rem = 0)
        st1.mem = memWrite (memWrite st0.mem
          StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat (128 * (blkIdx + 1)))))
          StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat (if isLast then 1 else 0)))) := by
  intro fuel st0 hpc ⟨hS4, hS5, hS2⟩ hrun0
  have ⟨hcFSR, hcF16⟩ := codeAt_split hcFull (n := 2)
  have ⟨hcFa, hcFb⟩ := codeAt_split (show CodeAt prog (pc + 135 + 2)
      ([insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8] ++
       [insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 16, insBne 2 (pc + 153),
        insLoadMem StdRam.S2, insBne 1 (pc + 153),
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8]) from hcF16) (n := 7)
  obtain ⟨g0, sg0, hg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcFSR fuel st0 hpc trivial hrun0
  obtain ⟨g1, sg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hcFa) g0 sg0 hpcg0 trivial hrung0
  obtain ⟨g2, sg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_addi 128 (codeAt_head (codeAt_tail hcFa)) g1 sg1 hpcg1 trivial hrung1
  obtain ⟨g3, sg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcFa))) g2 sg2 hpcg2 trivial hrung2
  obtain ⟨g4, sg4, hg4, hsg4, hpcg4, ⟨_, hqg4⟩, hrung4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFa)))) g3 sg3 hpcg3 trivial hrung3
  have hcFa2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFa)))
  obtain ⟨g5, sg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_moviNat 0 (codeAt_head hcFa2) g4 sg4 hpcg4 trivial hrung4
  obtain ⟨g6, sg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcFa2)) g5 sg5 hpcg5 trivial hrung5
  obtain ⟨g7, sg7, hg7, hsg7, hpcg7, ⟨_, hqg7⟩, hrung7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcFa2))) g6 sg6 hpcg6 trivial hrung6
  have h128 : (Goldilocks.ofNat (128 * blkIdx)).add (Goldilocks.ofNat 128) = Goldilocks.ofNat (128 * (blkIdx + 1)) := by
    rw [gl_add_ofNat_eq, show 128 * blkIdx + 128 = 128 * (blkIdx + 1) by omega]
  have hsg7Eq : sg7.r1 = Goldilocks.ofNat 0 ∧
      sg7.mem = memWrite (memWrite st0.mem StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat (128 * (blkIdx + 1)))))
        StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, hqg0]
    simp only [VmState.setReg, zero_add_frh (a := StdRam.S4) (by decide),
      zero_add_frh (a := StdRam.S8) (by decide), hS4, GoldilocksExt5.embed, h128, and_self]
  obtain ⟨g8, sg8, hg8, hsg8, hpcg8, ⟨_, hqg8⟩, hrung8⟩ := exec_loadMem (codeAt_head hcFb) g7 sg7 (by clear * - hpcg7; omega) trivial hrung7
  obtain ⟨g9, sg9, hg9, hsg9, hpcg9, hqg9, hrung9⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcFb)) g8 sg8 hpcg8 trivial hrung8
  obtain ⟨g10, sg10, hg10, hsg10, hpcg10, hqg10, hrung10⟩ := exec_moviNat 16 (codeAt_head (codeAt_tail (codeAt_tail hcFb))) g9 sg9 hpcg9 trivial hrung9
  obtain ⟨g11, sg11, hg11, hsg11, hrung11, hbr16⟩ :=
    exec_bne_split (rs := 2) (target := pc + 153) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFb)))) hpcg10 hrung10
  have hsg10Eq : sg10.r0 = Goldilocks.ofNat 16 ∧ sg10.r1 = Goldilocks.ofNat 0 ∧
      sg10.r2 = Goldilocks.ofNat bl1 ∧ sg10.mem = sg7.mem := by
    rw [hqg10, hqg9, hqg8]
    simp only [VmState.setReg, hsg7Eq.1, hsg7Eq.2, zero_add_frh (a := StdRam.S5) (by decide),
      memWrite_ne (show StdRam.S5 ≠ StdRam.S8 by decide), memWrite_ne (show StdRam.S5 ≠ StdRam.S4 by decide),
      hS5, GoldilocksExt5.embed, and_self]
  rcases hbr16 with ⟨hne16, hsg11Eq⟩ | ⟨heq16, hsg11Eq⟩
  · simp only [VmState.getReg, hsg10Eq.1, hsg10Eq.2.2.1] at hne16
    have hblNe : bl1 ≠ 16 := fun h => hne16 (by rw [h])
    have hDecF : decide (bl1 = 16 ∧ rem = 0) = false := by simp [hblNe]
    refine ⟨g11, sg11, by clear * - hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11; omega,
      by clear * - hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsg10 hsg11; omega, by rw [hsg11Eq], ?_, hrung11⟩
    dsimp only; simp only [hDecF, Bool.false_eq_true, ↓reduceIte]
    rw [hsg11Eq, hsg10Eq.2.2.2, hsg7Eq.2]
  · simp only [VmState.getReg, hsg10Eq.1, hsg10Eq.2.2.1] at heq16
    have hblEq : bl1 = 16 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq16).symm
    have hcFb2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFb)))
    obtain ⟨g12, sg12, hg12, hsg12, hpcg12, ⟨_, hqg12⟩, hrung12⟩ := exec_loadMem (codeAt_head hcFb2) g11 sg11 (by rw [hsg11Eq]) trivial hrung11
    obtain ⟨g13, sg13, hg13, hsg13, hrung13, hbrRem⟩ :=
      exec_bne_split (rs := 1) (target := pc + 153) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail hcFb2)) hpcg12 hrung12
    have hsg12Eq : sg12.r0 = Goldilocks.ofNat rem ∧ sg12.r1 = Goldilocks.ofNat 0 ∧ sg12.mem = sg7.mem := by
      rw [hqg12, hsg11Eq]
      simp only [hsg10Eq.2.1, hsg10Eq.2.2.2, hsg7Eq.2, zero_add_frh (a := StdRam.S2) (by decide),
        memWrite_ne (show StdRam.S2 ≠ StdRam.S8 by decide), memWrite_ne (show StdRam.S2 ≠ StdRam.S4 by decide),
        hS2, GoldilocksExt5.embed, and_self]
    rcases hbrRem with ⟨hremNz, hsg13Eq⟩ | ⟨hremZ, hsg13Eq⟩
    · simp only [VmState.getReg, hsg12Eq.1, hsg12Eq.2.1] at hremNz
      have hremNe : rem ≠ 0 := fun h => hremNz (by rw [h])
      have hDecF : decide (bl1 = 16 ∧ rem = 0) = false := by simp [hremNe]
      refine ⟨g13, sg13, by clear * - hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12 hg13; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsg10 hsg11 hsg12 hsg13; omega, by rw [hsg13Eq], ?_, hrung13⟩
      dsimp only; simp only [hDecF, Bool.false_eq_true, ↓reduceIte]
      rw [hsg13Eq, hsg12Eq.2.2, hsg7Eq.2]
    · simp only [VmState.getReg, hsg12Eq.1, hsg12Eq.2.1] at hremZ
      have hremEq : rem = 0 := gl_ofNat_inj_of_lt hremOrd (by rw [gl_order_val]; decide) hremZ
      have hDecT : decide (bl1 = 16 ∧ rem = 0) = true := by simp [hblEq, hremEq]
      have hcFb3 := codeAt_tail (codeAt_tail hcFb2)
      obtain ⟨g14, sg14, hg14, hsg14, hpcg14, hqg14, hrung14⟩ := exec_moviNat 1 (codeAt_head hcFb3) g13 sg13 (by rw [hsg13Eq]) trivial hrung13
      obtain ⟨g15, sg15, hg15, hsg15, hpcg15, hqg15, hrung15⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcFb3)) g14 sg14 hpcg14 trivial hrung14
      obtain ⟨g16, sg16, hg16, hsg16, hpcg16, ⟨_, hqg16⟩, hrung16⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcFb3))) g15 sg15 hpcg15 trivial hrung15
      refine ⟨g16, sg16, by clear * - hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12 hg13 hg14 hg15 hg16; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsg10 hsg11 hsg12 hsg13 hsg14 hsg15 hsg16; omega,
        by clear * - hpcg16; omega, ?_, hrung16⟩
      dsimp only; simp only [hDecT, ↓reduceIte]
      funext a
      rw [hqg16, hqg15, hqg14, hsg13Eq]
      simp only [hsg12Eq.2.1, hsg12Eq.2.2, hsg7Eq.2, zero_add_frh (a := StdRam.S8) (by decide)]
      by_cases ha : a = StdRam.S8
      · subst ha; simp [memWrite_same]
      · simp [memWrite_ne ha]

/-- Helper: execute `b2_hes_zpad_done` (`pc + 122 .. pc + 135`, jumping to `pc + 153`). -/
private theorem exec_hes_zdone {pc blkIdx bl1 totBytes : Nat}
    (hpcOrd : pc + 330 < Goldilocks.order) (hsum : 128 * blkIdx + 8 * bl1 = totBytes)
    (hcZdone : CodeAt prog (pc + 122)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S5, insScaleR0 8 0, insMovFromR0 2, insLoadMem StdRam.S4, insAddR 2,
        insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8, insJmp (pc + 153)])) :
    ExecLeadsP prog pubIo memSize tape (pc + 122) (pc + 153)
      (fun st =>
        st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)) ∧
        st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bl1))
      (fun st0 st1 =>
        st1.mem = memWrite (memWrite st0.mem
          StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat totBytes)))
          StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat 1))) := by
  intro fuel st0 hpc ⟨hS4, hS5⟩ hrun0
  have ⟨hcZSR, hcZ11⟩ := codeAt_split hcZdone (n := 2)
  obtain ⟨e0, se0, he0, hse0, hpce0, hqe0, hrune0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcZSR fuel st0 hpc trivial hrun0
  obtain ⟨e1, se1, he1, hse1, hpce1, ⟨_, hqe1⟩, hrune1⟩ := exec_loadMem (codeAt_head hcZ11) e0 se0 hpce0 trivial hrune0
  obtain ⟨e2, se2, he2, hse2, hpce2, hqe2, hrune2⟩ := exec_scaleR0 8 0 (codeAt_head (codeAt_tail hcZ11)) e1 se1 hpce1 trivial hrune1
  obtain ⟨e3, se3, he3, hse3, hpce3, hqe3, hrune3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcZ11))) e2 se2 hpce2 trivial hrune2
  obtain ⟨e4, se4, he4, hse4, hpce4, ⟨_, hqe4⟩, hrune4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcZ11)))) e3 se3 hpce3 trivial hrune3
  have hcZ11b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcZ11)))
  obtain ⟨e5, se5, he5, hse5, hpce5, hqe5, hrune5⟩ := exec_addR 2 (by decide) (codeAt_head hcZ11b) e4 se4 hpce4 trivial hrune4
  obtain ⟨e6, se6, he6, hse6, hpce6, hqe6, hrune6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcZ11b)) e5 se5 hpce5 trivial hrune5
  obtain ⟨e7, se7, he7, hse7, hpce7, ⟨_, hqe7⟩, hrune7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcZ11b))) e6 se6 hpce6 trivial hrune6
  obtain ⟨e8, se8, he8, hse8, hpce8, hqe8, hrune8⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcZ11b)))) e7 se7 hpce7 trivial hrune7
  have hcZ11c := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcZ11b)))
  obtain ⟨e9, se9, he9, hse9, hpce9, hqe9, hrune9⟩ := exec_ext5FromR0 (codeAt_head hcZ11c) e8 se8 hpce8 trivial hrune8
  obtain ⟨e10, se10, he10, hse10, hpce10, ⟨_, hqe10⟩, hrune10⟩ := exec_storeMem (codeAt_head (codeAt_tail hcZ11c)) e9 se9 hpce9 trivial hrune9
  obtain ⟨e11, se11, he11, hse11, hpce11, hqe11, hrune11⟩ :=
    exec_jmp (target := pc + 153) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail (codeAt_tail hcZ11c))) e10 se10 hpce10 trivial hrune10
  have hSumT : (Goldilocks.ofNat (128 * blkIdx)).add (((Goldilocks.ofNat 8).mul (Goldilocks.ofNat bl1)).add (Goldilocks.ofNat 0)) =
      Goldilocks.ofNat totBytes := by
    rw [gl_ofNat_zero, gl_add_zero, gl_mul_ofNat_eq, gl_add_ofNat_eq, hsum]
  have hse4Eq : se4.r0 = Goldilocks.ofNat (128 * blkIdx) ∧ se4.r1 = Goldilocks.ofNat 0 ∧
      se4.r2 = ((Goldilocks.ofNat 8).mul (Goldilocks.ofNat bl1)).add (Goldilocks.ofNat 0) ∧
      se4.mem = st0.mem := by
    rw [hqe4, hqe3, hqe2, hqe1, hqe0]
    simp only [VmState.setReg, zero_add_frh (a := StdRam.S5) (by decide),
      zero_add_frh (a := StdRam.S4) (by decide), hS5, hS4, GoldilocksExt5.embed, and_self]
  have hse7Eq : se7.r1 = Goldilocks.ofNat 0 ∧
      se7.mem = memWrite st0.mem StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat totBytes)) := by
    rw [hqe7, hqe6, hqe5]
    simp only [VmState.getReg, hse4Eq.1, hse4Eq.2.1, hse4Eq.2.2.1, hse4Eq.2.2.2,
      zero_add_frh (a := StdRam.S4) (by decide), hSumT, and_self]
  refine ⟨e11, se11,
    by clear * - he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11; omega,
    by clear * - hse0 hse1 hse2 hse3 hse4 hse5 hse6 hse7 hse8 hse9 hse10 hse11; omega, hpce11, ?_, hrune11⟩
  rw [hqe11, hqe10, hqe9, hqe8]
  simp only [hse7Eq.1, hse7Eq.2, zero_add_frh (a := StdRam.S8) (by decide)]

/-- Helper: execute `b2_hes_refill_done` + optional `zpad` + `full`/`zdone` (`pc + 95 -> pc + 153`). -/
private theorem exec_hes_refill_done_to_emit {pc blkIdx bl1 rem totBytes : Nat}
    (hpcOrd : pc + 330 < Goldilocks.order) (hblLe : bl1 ≤ 20) (hremOrd : rem < Goldilocks.order)
    (hsum : bl1 < 16 → 128 * blkIdx + 8 * bl1 = totBytes)
    (hcRefDone : CodeAt prog (pc + 95)
      ([insLoadMem StdRam.S5, insMovFromR0 2,
        insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
        insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
        insMoviNat 20, insBeq 2 (pc + 135)] ++
       emitSetReg 3 16 ++
       [insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 0, insExt5FromR0]))
    (hcZpad : CodeAt prog (pc + 113)
      [insMovToR0 2, insBeq 3 (pc + 122), insAddi Ram.BLK_W, insMovFromR0 1, insStoreMem 0,
       insMovToR0 2, insAddi 1, insMovFromR0 2, insJmp (pc + 113)])
    (hcZdone : CodeAt prog (pc + 122)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S5, insScaleR0 8 0, insMovFromR0 2, insLoadMem StdRam.S4, insAddR 2,
        insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8, insJmp (pc + 153)]))
    (hcFull : CodeAt prog (pc + 135)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8,
        insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 16, insBne 2 (pc + 153),
        insLoadMem StdRam.S2, insBne 1 (pc + 153),
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8])) :
    ExecLeadsP prog pubIo memSize tape (pc + 95) (pc + 153)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧
        st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)) ∧
        st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bl1) ∧
        st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat rem))
      (fun st0 st1 =>
        let isLast : Bool := if 16 ≤ bl1 then decide (bl1 = 16 ∧ rem = 0) else true
        let tBytes : Nat := if 16 ≤ bl1 then 128 * (blkIdx + 1) else totBytes
        st1.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat tBytes) ∧
        st1.mem StdRam.S8 = GoldilocksExt5.embed (Goldilocks.ofNat (if isLast then 1 else 0)) ∧
        (bl1 < 16 → ∀ j, bl1 ≤ j → j < 16 → st1.mem (Ram.BLK_W + j) = GoldilocksExt5.zero) ∧
        MemAgreeOn (fun a => a ≠ StdRam.S4 ∧ a ≠ StdRam.S8 ∧
          ¬ (bl1 < 16 ∧ Ram.BLK_W + bl1 ≤ a ∧ a < Ram.BLK_W + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1Z, hS4, hS5, hS2⟩ hrun0
  have hcRD : CodeAt prog (pc + 95) ([insLoadMem StdRam.S5, insMovFromR0 2] ++
      ([insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
        insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
        insMoviNat 20, insBeq 2 (pc + 135)] ++
       (emitSetReg 3 16 ++ [insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 0, insExt5FromR0]))) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcRefDone
  have ⟨hcRD2, rd1⟩ := codeAt_split hcRD (n := 2)
  have ⟨hcRD10, rd2⟩ := codeAt_split rd1 (n := 10)
  have ⟨hcRD3, hcRD4⟩ := codeAt_split rd2 (n := 2)
  obtain ⟨d0, sd0, hd0, hsd0, hpcd0, ⟨_, hqd0⟩, hrund0⟩ := exec_loadMem (codeAt_head hcRD2) fuel st0 hpc trivial hrun0
  obtain ⟨d1, sd1, hd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcRD2)) d0 sd0 hpcd0 trivial hrund0
  have hsd1Eq : sd1.r1 = Goldilocks.ofNat 0 ∧ sd1.r2 = Goldilocks.ofNat bl1 ∧ sd1.mem = st0.mem := by
    rw [hqd1, hqd0]; simp only [VmState.setReg, hr1Z, zero_add_frh (a := StdRam.S5) (by decide), hS5, GoldilocksExt5.embed, and_self]
  obtain ⟨d2, sd2, hd2, hsd2, hpcd2, ⟨hr12, _, hm2⟩, hrund2⟩ :=
    exec_hes_check16to20 (by clear * - hpcOrd; omega) hblLe hcRD10 d1 sd1 hpcd1 hsd1Eq.2.1 hrund1
  have hmd2 : sd2.mem = st0.mem := hm2.trans hsd1Eq.2.2
  by_cases hbl16 : 16 ≤ bl1
  · simp only [hbl16, ↓reduceIte] at hpcd2
    obtain ⟨fE, stE, hfE, hsE, hpcE, hmE, hrunE⟩ :=
      exec_hes_full hpcOrd ⟨hbl16, hblLe⟩ hremOrd hcFull d2 sd2 hpcd2
        ⟨by rw [hmd2, hS4], by rw [hmd2, hS5], by rw [hmd2, hS2]⟩ hrund2
    refine ⟨fE, stE, by clear * - hd0 hd1 hd2 hfE; omega, by clear * - hsd0 hsd1 hsd2 hsE; omega, hpcE, ?_, hrunE⟩
    dsimp only; simp only [hbl16, ↓reduceIte]
    refine ⟨by rw [hmE, memWrite_ne (by decide), memWrite_same],
      by rw [hmE, memWrite_same], fun h => by omega, fun a ⟨h4, h8, _⟩ => by rw [hmE, memWrite_ne h8, memWrite_ne h4, hmd2]⟩
  · simp only [hbl16, ↓reduceIte] at hpcd2
    have hblLt : bl1 < 16 := by omega
    obtain ⟨d3, sd3, hd3, hsd3, hpcd3, hqd3, hrund3⟩ :=
      exec_emitSetReg_ne0 (dst := 3) (val := 16) (by decide) (by decide) hcRD3 d2 sd2 (by clear * - hpcd2; omega) trivial hrund2
    obtain ⟨d4, sd4, hd4, hsd4, hpcd4, ⟨_, hqd4⟩, hrund4⟩ := exec_loadMem (codeAt_head hcRD4) d3 sd3 hpcd3 trivial hrund3
    obtain ⟨d5, sd5, hd5, hsd5, hpcd5, hqd5, hrund5⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcRD4)) d4 sd4 hpcd4 trivial hrund4
    obtain ⟨d6, sd6, hd6, hsd6, hpcd6, hqd6, hrund6⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail hcRD4))) d5 sd5 hpcd5 trivial hrund5
    obtain ⟨d7, sd7, hd7, hsd7, hpcd7, hqd7, hrund7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcRD4)))) d6 sd6 hpcd6 trivial hrund6
    have hsd7Eq : sd7.r2 = Goldilocks.ofNat bl1 ∧ sd7.r3 = Goldilocks.ofNat 16 ∧
        sd7.e = GoldilocksExt5.zero ∧ sd7.mem = st0.mem := by
      have hS5c : (GoldilocksExt5.embed (Goldilocks.ofNat bl1)).c0 = Goldilocks.ofNat bl1 := rfl
      have hEmb0 : GoldilocksExt5.embed (Goldilocks.ofNat 0) = GoldilocksExt5.zero := rfl
      rw [hqd7, hqd6, hqd5, hqd4, hqd3]
      simp only [VmState.setReg, hr12, hsd1Eq.1, hmd2, zero_add_frh (a := StdRam.S5) (by decide), hS5,
        hS5c, hEmb0, and_self]
    obtain ⟨dz, stz, hdz, hsz, hpcz, hZpad, hZFr, hrunz⟩ :=
      exec_hes_zpad hpcOrd hcZpad d7 sd7 bl1 (by clear * - hpcd7; omega) (by omega) hsd7Eq.1 hsd7Eq.2.1 hsd7Eq.2.2.1 hrund7
    obtain ⟨fE, stE, hfE, hsE, hpcE, hmE, hrunE⟩ :=
      exec_hes_zdone hpcOrd (hsum hblLt) hcZdone dz stz hpcz
        ⟨by rw [hZFr _ (by unfold Ram.BLK_W StdRam.S4; omega), hsd7Eq.2.2.2, hS4],
         by rw [hZFr _ (by unfold Ram.BLK_W StdRam.S5; omega), hsd7Eq.2.2.2, hS5]⟩ hrunz
    refine ⟨fE, stE, by clear * - hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hdz hfE; omega,
      by clear * - hsd0 hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7 hsz hsE; omega, hpcE, ?_, hrunE⟩
    dsimp only; simp only [hbl16, ↓reduceIte]
    refine ⟨by rw [hmE, memWrite_ne (by decide), memWrite_same],
      by rw [hmE, memWrite_same],
      fun _ j hj1 hj2 => by rw [hmE, memWrite_ne (by unfold Ram.BLK_W StdRam.S8; omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S4; omega), hZpad j hj1 hj2],
      fun a ⟨h4, h8, hbw⟩ => by rw [hmE, memWrite_ne h8, memWrite_ne h4, hZFr a (fun h => hbw ⟨hblLt, h⟩), hsd7Eq.2.2.2]⟩

/-- Helper: execute `sub_b2_hash_ext5_slice` prologue (`pc + 0 .. pc + 18`). -/
private theorem exec_hes_prologue {pc retPc domId base numElems : Nat}
    (hcPro : CodeAt prog pc
      (emitSetReg 1 0 ++
       [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15,
        insLoadMem Ram.ARG0, insStoreMem StdRam.S0,
        insLoadMem Ram.ARG1, insStoreMem StdRam.S1,
        insLoadMem Ram.ARG2, insStoreMem StdRam.S2,
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4, insStoreMem StdRam.S5])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 18)
      (fun st =>
        st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat numElems))
      (fun st0 st1 =>
        st1.mem =
          memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite st0.mem
            StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
            StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat domId)))
            StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat base)))
            StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat numElems)))
            StdRam.S3 (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
            StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
            StdRam.S5 (GoldilocksExt5.embed (Goldilocks.ofNat 0))) := by
  intro fuel st0 hpc ⟨hr3, hArg0, hArg1, hArg2⟩ hrun0
  have ⟨hcP0, hcP16⟩ := codeAt_split hcPro (n := 2)
  have ⟨hcPa, hcPb⟩ := codeAt_split (show CodeAt prog (pc + 2)
      ([insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15,
        insLoadMem Ram.ARG0, insStoreMem StdRam.S0,
        insLoadMem Ram.ARG1, insStoreMem StdRam.S1,
        insLoadMem Ram.ARG2, insStoreMem StdRam.S2] ++
       [insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4, insStoreMem StdRam.S5]) from hcP16) (n := 9)
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcP0 fuel st0 hpc trivial hrun0
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcPa) fp0 stp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcPa)) fp1 stp1 hpcp1 trivial hrunp1
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨_, hqp3⟩, hrunp3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPa))) fp2 stp2 hpcp2 trivial hrunp2
  obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, ⟨_, hqp4⟩, hrunp4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPa)))) fp3 stp3 hpcp3 trivial hrunp3
  have hcPa2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPa)))
  obtain ⟨fp5, stp5, hfp5, hsp5, hpcp5, ⟨_, hqp5⟩, hrunp5⟩ := exec_storeMem (codeAt_head hcPa2) fp4 stp4 hpcp4 trivial hrunp4
  have hstp5 : stp5.r1 = Goldilocks.ofNat 0 ∧
      stp5.mem = memWrite (memWrite st0.mem StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
        StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat domId)) := by
    rw [hqp5, hqp4, hqp3, hqp2, hqp1, hqp0]
    simp only [VmState.setReg, VmState.getReg, hr3, zero_add_frh (a := StdRam.S15) (by decide),
      zero_add_frh (a := Ram.ARG0) (by decide), zero_add_frh (a := StdRam.S0) (by decide),
      memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide), hArg0, and_self]
  obtain ⟨fp6, stp6, hfp6, hsp6, hpcp6, ⟨_, hqp6⟩, hrunp6⟩ := exec_loadMem (codeAt_head (codeAt_tail hcPa2)) fp5 stp5 hpcp5 trivial hrunp5
  obtain ⟨fp7, stp7, hfp7, hsp7, hpcp7, ⟨_, hqp7⟩, hrunp7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPa2))) fp6 stp6 hpcp6 trivial hrunp6
  obtain ⟨fp8, stp8, hfp8, hsp8, hpcp8, ⟨_, hqp8⟩, hrunp8⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPa2)))) fp7 stp7 hpcp7 trivial hrunp7
  obtain ⟨fp9, stp9, hfp9, hsp9, hpcp9, ⟨_, hqp9⟩, hrunp9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPa2))))) fp8 stp8 hpcp8 trivial hrunp8
  have hstp9 : stp9.r1 = Goldilocks.ofNat 0 ∧
      stp9.mem = memWrite (memWrite stp5.mem StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat base)))
        StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat numElems)) := by
    have hA1 : stp5.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) := by
      rw [hstp5.2, memWrite_ne (by decide), memWrite_ne (by decide), hArg1]
    have hA2 : stp5.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat numElems) := by
      rw [hstp5.2, memWrite_ne (by decide), memWrite_ne (by decide), hArg2]
    rw [hqp9, hqp8, hqp7, hqp6]
    simp only [hstp5.1, zero_add_frh (a := Ram.ARG1) (by decide), zero_add_frh (a := StdRam.S1) (by decide),
      zero_add_frh (a := Ram.ARG2) (by decide), zero_add_frh (a := StdRam.S2) (by decide),
      memWrite_ne (show Ram.ARG2 ≠ StdRam.S1 by decide), hA1, hA2, and_self]
  obtain ⟨fp10, stp10, hfp10, hsp10, hpcp10, hqp10, hrunp10⟩ := exec_moviNat 1 (codeAt_head hcPb) fp9 stp9 (by clear * - hpcp9; omega) trivial hrunp9
  obtain ⟨fp11, stp11, hfp11, hsp11, hpcp11, hqp11, hrunp11⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcPb)) fp10 stp10 hpcp10 trivial hrunp10
  obtain ⟨fp12, stp12, hfp12, hsp12, hpcp12, ⟨_, hqp12⟩, hrunp12⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPb))) fp11 stp11 hpcp11 trivial hrunp11
  obtain ⟨fp13, stp13, hfp13, hsp13, hpcp13, hqp13, hrunp13⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPb)))) fp12 stp12 hpcp12 trivial hrunp12
  have hcPb2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPb)))
  obtain ⟨fp14, stp14, hfp14, hsp14, hpcp14, hqp14, hrunp14⟩ := exec_ext5FromR0 (codeAt_head hcPb2) fp13 stp13 hpcp13 trivial hrunp13
  obtain ⟨fp15, stp15, hfp15, hsp15, hpcp15, ⟨_, hqp15⟩, hrunp15⟩ := exec_storeMem (codeAt_head (codeAt_tail hcPb2)) fp14 stp14 hpcp14 trivial hrunp14
  obtain ⟨fp16, stp16, hfp16, hsp16, hpcp16, ⟨_, hqp16⟩, hrunp16⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPb2))) fp15 stp15 hpcp15 trivial hrunp15
  have hstp12 : stp12.r1 = Goldilocks.ofNat 0 ∧
      stp12.mem = memWrite stp9.mem StdRam.S3 (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    rw [hqp12, hqp11, hqp10]
    simp only [hstp9.1, zero_add_frh (a := StdRam.S3) (by decide), and_self]
  refine ⟨fp16, stp16,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfp4 hfp5 hfp6 hfp7 hfp8 hfp9 hfp10 hfp11 hfp12 hfp13 hfp14 hfp15 hfp16; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsp4 hsp5 hsp6 hsp7 hsp8 hsp9 hsp10 hsp11 hsp12 hsp13 hsp14 hsp15 hsp16; omega,
    by clear * - hpcp16; omega, ?_, hrunp16⟩
  rw [hqp16, hqp15, hqp14, hqp13]
  simp only [hstp12.1, hstp12.2, hstp9.2, hstp5.2, zero_add_frh (a := StdRam.S4) (by decide),
    zero_add_frh (a := StdRam.S5) (by decide)]

/-- Helper: execute `sub_b2_hash_ext5_slice` epilogue (`pc + 323 .. pc + 330 -> retPc`). -/
private theorem exec_hes_epilogue {pc retPc : Nat} (hret : retPc < Goldilocks.order)
    (hcDone : CodeAt prog (pc + 323)
      (emitSetReg 1 0 ++ [insLoadMem StdRam.S6, insStoreMem Ram.RET0,
        insLoadMem StdRam.S15, insMovFromR0 3, insRet])) :
    ExecLeadsP prog pubIo memSize tape (pc + 323) retPc
      (fun st => st.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
      (fun st0 st1 =>
        st1.r3 = Goldilocks.ofNat retPc ∧
        st1.mem = memWrite st0.mem Ram.RET0 (st0.mem StdRam.S6)) := by
  intro fuel st0 hpc hS15 hrun0
  have ⟨hcDSR, hcDT⟩ := codeAt_split hcDone (n := 2)
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcDSR fuel st0 hpc trivial hrun0
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, ⟨_, hqd1⟩, hrund1⟩ := exec_loadMem (codeAt_head hcDT) fd0 std0 hpcd0 trivial hrund0
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, ⟨_, hqd2⟩, hrund2⟩ := exec_storeMem (codeAt_head (codeAt_tail hcDT)) fd1 std1 hpcd1 trivial hrund1
  obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, ⟨_, hqd3⟩, hrund3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcDT))) fd2 std2 hpcd2 trivial hrund2
  obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcDT)))) fd3 std3 hpcd3 trivial hrund3
  have hsd4Eq : std4.r3 = Goldilocks.ofNat retPc ∧
      std4.mem = memWrite st0.mem Ram.RET0 (st0.mem StdRam.S6) := by
    rw [hqd4, hqd3, hqd2, hqd1, hqd0]
    simp only [VmState.setReg, zero_add_frh (a := StdRam.S6) (by decide),
      zero_add_frh (a := Ram.RET0) (by decide), zero_add_frh (a := StdRam.S15) (by decide),
      memWrite_ne (show StdRam.S15 ≠ Ram.RET0 by decide), hS15, GoldilocksExt5.embed, and_self]
  obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, hqd5, hrund5⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcDT))))) fd4 std4 hpcd4 hsd4Eq.1 hrund4
  exact ⟨fd5, std5, by clear * - hfd0 hfd1 hfd2 hfd3 hfd4 hfd5; omega,
    by clear * - hsd0 hsd1 hsd2 hsd3 hsd4 hsd5; omega, hpcd5, ⟨by rw [hqd5, hsd4Eq.1], by rw [hqd5, hsd4Eq.2]⟩, hrund5⟩

/-- Helper: execute `b2_hes_compress` mid-block branch (`pc + 241 -> pc + 274`) when `S8 = 0`. -/
private theorem exec_hes_compress_mid {pc domId blkIdx : Nat} {vals : List Goldilocks} {hCur : Goldilocks}
    (hpcOrd : pc + 330 < Goldilocks.order) (hdom : domId < numBlake2bDomains)
    (htLt : 128 * (blkIdx + 1) < 2 ^ 32)
    (hcCSR : CodeAt prog (pc + 241) (emitSetReg 1 0))
    (hcCHdr : CodeAt prog (pc + 243)
      [insLoadMem StdRam.S8, insBne 1 (pc + 294), insLoadMem StdRam.S3, insBeq 1 (pc + 261)])
    (hcMidF : CodeAt prog (pc + 247) (emitB2CompressInitClean StdRam.S6 StdRam.S4 false true StdRam.S0))
    (hcMidJ : CodeAt prog (pc + 260) [insJmp (pc + 274)])
    (hcMidC : CodeAt prog (pc + 261) (emitB2CompressInitClean StdRam.S6 StdRam.S4 false false StdRam.S0)) :
    ExecLeadsP prog pubIo memSize tape (pc + 241) (pc + 274)
      (fun st =>
        st.mem StdRam.S8 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat (if blkIdx = 0 then 1 else 0)) ∧
        st.mem StdRam.S6 = GoldilocksExt5.embed hCur ∧
        st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * (blkIdx + 1))) ∧
        (if blkIdx = 0 then st.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId)
         else tape.b2Table (st.mem StdRam.S0).c0.toNat =
           (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 blkIdx).1) ∧
        packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * blkIdx))
      (fun st0 st1 =>
        st1.mem = st0.mem ∧
        tape.b2Table hCur.toNat =
          (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 (blkIdx + 1)).1) := by
  intro fuel st0 hpc ⟨hS8, hS3, hS6, hS4, hS0, hPackBlk⟩ hrun0
  obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, hqc0, hrunc0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcCSR fuel st0 hpc trivial hrun0
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head hcCHdr) fc0 stc0 hpcc0 trivial hrunc0
  obtain ⟨fc2, stc2, hfc2, hsc2, hrunc2, hbrLast⟩ :=
    exec_bne_split (rs := 1) (target := pc + 294) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail hcCHdr)) hpcc1 hrunc1
  have hstc1 : stc1.r0 = Goldilocks.ofNat 0 ∧ stc1.r1 = Goldilocks.ofNat 0 ∧ stc1.mem = st0.mem := by
    rw [hqc1, hqc0]; simp only [VmState.setReg, zero_add_frh (a := StdRam.S8) (by decide), hS8, GoldilocksExt5.embed, and_self]
  rcases hbrLast with ⟨hbad, _⟩ | ⟨_, hstc2⟩
  · simp only [VmState.getReg, hstc1.1, hstc1.2.1] at hbad; exact absurd hbad (by decide)
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨_, hqc3⟩, hrunc3⟩ :=
    exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcCHdr))) fc2 stc2 (by rw [hstc2]) trivial hrunc2
  obtain ⟨fc4, stc4, hfc4, hsc4, hrunc4, hbrFirst⟩ :=
    exec_beq_split (rs := 1) (target := pc + 261) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcCHdr)))) hpcc3 hrunc3
  have hstc3 : stc3.r0 = Goldilocks.ofNat (if blkIdx = 0 then 1 else 0) ∧ stc3.r1 = Goldilocks.ofNat 0 ∧ stc3.mem = st0.mem := by
    rw [hqc3, hstc2]; simp only [hstc1.2.1, hstc1.2.2, zero_add_frh (a := StdRam.S3) (by decide), hS3, GoldilocksExt5.embed, and_self]
  have htNat : (Goldilocks.ofNat (128 * (blkIdx + 1))).toNat = 128 * (blkIdx + 1) :=
    gl_toNat_ofNat_of_lt (Nat.lt_trans htLt gl_two32_lt_order)
  rcases hbrFirst with ⟨heq0, hstc4⟩ | ⟨hne0, hstc4⟩
  · simp only [VmState.getReg, hstc3.1, hstc3.2.1] at heq0
    have hbz : blkIdx ≠ 0 := by intro hz; subst hz; exact absurd heq0 (by decide)
    obtain ⟨g0, sg0, hg0, hsg0, hpcg0, ⟨_, _, hcomp, hmg0⟩, hrung0⟩ :=
      exec_emitB2CompressInitClean (by decide) (by decide) (by decide) hcMidC fc4 stc4 (by rw [hstc4]) trivial hrunc4
    have hm4 : stc4.mem = st0.mem := by rw [hstc4, hstc3.2.2]
    rw [hm4, hS6, hS4] at hcomp
    have hS0B : tape.b2Table (st0.mem StdRam.S0).c0.toNat =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 blkIdx).1 := by
      simpa [hbz] using hS0
    simp only [GoldilocksExt5.embed, Bool.false_eq_true, ↓reduceIte, hPackBlk, htNat, hS0B] at hcomp
    exact ⟨g0, sg0, by clear * - hfc0 hfc1 hfc2 hfc3 hfc4 hg0; omega,
      by clear * - hsc0 hsc1 hsc2 hsc3 hsc4 hsg0; omega, hpcg0,
      ⟨hmg0.trans hm4, hcomp.trans (chainBlocks_step_128 _ _ blkIdx (by omega)).symm⟩, hrung0⟩
  · simp only [VmState.getReg, hstc3.1, hstc3.2.1] at hne0
    have hbz : blkIdx = 0 := by by_contra hne; exact hne0 (by simp [hne])
    obtain ⟨g0, sg0, hg0, hsg0, hpcg0, ⟨_, _, hcomp, hmg0⟩, hrung0⟩ :=
      exec_emitB2CompressInitClean (by decide) (by decide) (by decide) hcMidF fc4 stc4 (by rw [hstc4]) trivial hrunc4
    obtain ⟨g1, sg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ :=
      exec_jmp (target := pc + 274) (by clear * - hpcOrd; omega) (codeAt_head hcMidJ) g0 sg0 hpcg0 trivial hrung0
    have hm4 : stc4.mem = st0.mem := by rw [hstc4, hstc3.2.2]
    rw [hm4, hS6, hS4] at hcomp
    have hS0Z : st0.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) := by simpa [hbz] using hS0
    have hdomN : (Goldilocks.ofNat domId).toNat = domId :=
      gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold numBlake2bDomains at hdom; omega)
    simp only [hS0Z, GoldilocksExt5.embed, ↓reduceIte, hPackBlk, htNat, hdomN] at hcomp
    refine ⟨g1, sg1, by clear * - hfc0 hfc1 hfc2 hfc3 hfc4 hg0 hg1; omega,
      by clear * - hsc0 hsc1 hsc2 hsc3 hsc4 hsg0 hsg1; omega, hpcg1, ⟨by rw [hqg1, hmg0, hm4], ?_⟩, hrung1⟩
    rw [hbz] at hcomp ⊢
    exact hcomp.trans (chainBlocks_step_128 _ _ 0 (by decide)).symm

/-- Helper: execute `b2_hes_compress` final-block branch (`pc + 241 -> pc + 323`) when `S8 = 1`. -/
private theorem exec_hes_compress_last {pc domId numElems : Nat} {vals : List Goldilocks} {hCur : Goldilocks}
    (hpcOrd : pc + 330 < Goldilocks.order) (hdom : domId < numBlake2bDomains)
    (hlen : 40 * numElems < 2 ^ 32) (hPValSz : (pushValsBytes vals).size = 40 * numElems)
    (hcCSR : CodeAt prog (pc + 241) (emitSetReg 1 0))
    (hcCHdr : CodeAt prog (pc + 243)
      [insLoadMem StdRam.S8, insBne 1 (pc + 294), insLoadMem StdRam.S3, insBeq 1 (pc + 261)])
    (hcLastH : CodeAt prog (pc + 294) [insLoadMem StdRam.S3, insBeq 1 (pc + 310)])
    (hcLastF : CodeAt prog (pc + 296) (emitB2CompressInitClean StdRam.S6 StdRam.S4 true true StdRam.S0))
    (hcLastJ : CodeAt prog (pc + 309) [insJmp (pc + 323)])
    (hcLastC : CodeAt prog (pc + 310) (emitB2CompressInitClean StdRam.S6 StdRam.S4 true false StdRam.S0)) :
    let nf := b2NumFull (40 * numElems)
    ExecLeadsP prog pubIo memSize tape (pc + 241) (pc + 323)
      (fun st =>
        st.mem StdRam.S8 = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        st.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat (if nf = 0 then 1 else 0)) ∧
        st.mem StdRam.S6 = GoldilocksExt5.embed hCur ∧
        st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (40 * numElems)) ∧
        (if nf = 0 then st.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId)
         else tape.b2Table (st.mem StdRam.S0).c0.toNat =
           (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 nf).1) ∧
        packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * nf))
      (fun st0 st1 =>
        st1.mem = st0.mem ∧
        tape.b2Table hCur.toNat = Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals)) := by
  dsimp only
  set nf := b2NumFull (40 * numElems)
  intro fuel st0 hpc ⟨hS8, hS3, hS6, hS4, hS0, hPackBlk⟩ hrun0
  obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, hqc0, hrunc0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcCSR fuel st0 hpc trivial hrun0
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head hcCHdr) fc0 stc0 hpcc0 trivial hrunc0
  obtain ⟨fc2, stc2, hfc2, hsc2, hrunc2, hbrLast⟩ :=
    exec_bne_split (rs := 1) (target := pc + 294) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail hcCHdr)) hpcc1 hrunc1
  have hstc1 : stc1.r0 = Goldilocks.ofNat 1 ∧ stc1.r1 = Goldilocks.ofNat 0 ∧ stc1.mem = st0.mem := by
    rw [hqc1, hqc0]; simp only [VmState.setReg, zero_add_frh (a := StdRam.S8) (by decide), hS8, GoldilocksExt5.embed, and_self]
  rcases hbrLast with ⟨_, hstc2⟩ | ⟨hbad, _⟩
  · obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨_, hqc3⟩, hrunc3⟩ := exec_loadMem (codeAt_head hcLastH) fc2 stc2 (by rw [hstc2]) trivial hrunc2
    obtain ⟨fc4, stc4, hfc4, hsc4, hrunc4, hbrFirst⟩ :=
      exec_beq_split (rs := 1) (target := pc + 310) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail hcLastH)) hpcc3 hrunc3
    have hstc3 : stc3.r0 = Goldilocks.ofNat (if nf = 0 then 1 else 0) ∧ stc3.r1 = Goldilocks.ofNat 0 ∧ stc3.mem = st0.mem := by
      rw [hqc3, hstc2]; simp only [hstc1.2.1, hstc1.2.2, zero_add_frh (a := StdRam.S3) (by decide), hS3, GoldilocksExt5.embed, and_self]
    have hLazy := hashWithInit_from_lazy (blake2bDomainH0 domId) (pushValsBytes vals) (by rw [hPValSz]; exact hlen)
    rw [hPValSz] at hLazy
    have htNat : (Goldilocks.ofNat (40 * numElems)).toNat = 40 * numElems :=
      gl_toNat_ofNat_of_lt (Nat.lt_trans hlen gl_two32_lt_order)
    rcases hbrFirst with ⟨heq0, hstc4⟩ | ⟨hne0, hstc4⟩
    · simp only [VmState.getReg, hstc3.1, hstc3.2.1] at heq0
      have hbz : nf ≠ 0 := by intro hz; rw [hz] at heq0; exact absurd heq0 (by decide)
      obtain ⟨g0, sg0, hg0, hsg0, hpcg0, ⟨_, _, hcomp, hmg0⟩, hrung0⟩ :=
        exec_emitB2CompressInitClean (by decide) (by decide) (by decide) hcLastC fc4 stc4 (by rw [hstc4]) trivial hrunc4
      have hm4 : stc4.mem = st0.mem := by rw [hstc4, hstc3.2.2]
      rw [hm4, hS6, hS4] at hcomp
      have hS0B : tape.b2Table (st0.mem StdRam.S0).c0.toNat =
          (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 nf).1 := by
        simpa [hbz] using hS0
      simp only [GoldilocksExt5.embed, Bool.false_eq_true, ↓reduceIte, hPackBlk, htNat, hS0B] at hcomp
      exact ⟨g0, sg0, by clear * - hfc0 hfc1 hfc2 hfc3 hfc4 hg0; omega,
        by clear * - hsc0 hsc1 hsc2 hsc3 hsc4 hsg0; omega, hpcg0, ⟨hmg0.trans hm4, hcomp.trans hLazy⟩, hrung0⟩
    · simp only [VmState.getReg, hstc3.1, hstc3.2.1] at hne0
      have hbz : nf = 0 := by by_contra hne; exact hne0 (by simp [hne])
      obtain ⟨g0, sg0, hg0, hsg0, hpcg0, ⟨_, _, hcomp, hmg0⟩, hrung0⟩ :=
        exec_emitB2CompressInitClean (by decide) (by decide) (by decide) hcLastF fc4 stc4 (by rw [hstc4]) trivial hrunc4
      obtain ⟨g1, sg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ :=
        exec_jmp (target := pc + 323) (by clear * - hpcOrd; omega) (codeAt_head hcLastJ) g0 sg0 hpcg0 trivial hrung0
      have hm4 : stc4.mem = st0.mem := by rw [hstc4, hstc3.2.2]
      rw [hm4, hS6, hS4] at hcomp
      have hS0Z : st0.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) := by simpa [hbz] using hS0
      have hdomN : (Goldilocks.ofNat domId).toNat = domId :=
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold numBlake2bDomains at hdom; omega)
      simp only [hS0Z, GoldilocksExt5.embed, ↓reduceIte, hPackBlk, htNat, hdomN] at hcomp
      have hLazy0 : Blake2b.compress (blake2bDomainH0 domId) (bytesBlock (pushValsBytes vals) (128 * 0))
          (40 * numElems).toUInt64 0 true =
          Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals) := by
        simpa [nf, hbz, chainBlocks] using hLazy
      rw [hbz] at hcomp
      exact ⟨g1, sg1, by clear * - hfc0 hfc1 hfc2 hfc3 hfc4 hg0 hg1; omega,
        by clear * - hsc0 hsc1 hsc2 hsc3 hsc4 hsg0 hsg1; omega, hpcg1, ⟨by rw [hqg1, hmg0, hm4], hcomp.trans hLazy0⟩, hrung1⟩
  · simp only [VmState.getReg, hstc1.1, hstc1.2.1] at hbad; exact absurd hbad (by decide)

/-- Helper: Step A + Step B of `b2_hes_blk` (`pc + 18 -> pc + 153`), producing the exact block words
and `isLast` / `tBytes` metadata at `b2_hes_emit`. -/
private theorem exec_hes_blk_to_emit {pc base blkIdx unpacked bufLen : Nat} {elems : List GoldilocksExt5}
    {mem0 : Nat → GoldilocksExt5}
    (hpcOrd : pc + 330 < Goldilocks.order) (hlen : 40 * elems.length < 2 ^ 32)
    (hbaseOrd : base + elems.length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < elems.length, ¬ HesFootprint (base + i))
    (hElems : ∀ i (hi : i < elems.length), mem0 (base + i) = elems[i]'hi)
    (hblkLe : blkIdx ≤ b2NumFull (40 * elems.length))
    (hunpLe : unpacked ≤ elems.length) (hblLe : bufLen ≤ 20) (heq5 : 16 * blkIdx + bufLen = 5 * unpacked)
    (hcRefill : CodeAt prog (pc + 18)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S2, insBeq 1 (pc + 95),
        insLoadMem StdRam.S5, insMovFromR0 2,
        insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
        insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
        insMoviNat 20, insBeq 2 (pc + 135),
        insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
        insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10,
        insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
        insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
        insMovToR0 2, insMovFromR0 1, insLoadMem 0,
        insExt5GetLimb 0, insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3] ++
       emitSetReg 1 0 ++
       [insStoreMem StdRam.S9,
        insLoadMem StdRam.S10, insMovFromR0 1,
        insMovToR0 2, insExt5FromR0, insStoreMem 0,
        insMovToR0 3, insExt5FromR0, insStoreMem 1] ++
       emitSetReg 1 0 ++
       [insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
        insLoadMem StdRam.S10, insMovFromR0 1,
        insMovToR0 2, insExt5FromR0, insStoreMem 2,
        insMovToR0 3, insExt5FromR0, insStoreMem 3] ++
       emitSetReg 1 0 ++
       [insLoadMem StdRam.S9, insExt5GetLimb 4, insMovFromR0 2,
        insLoadMem StdRam.S10, insMovFromR0 1,
        insMovToR0 2, insExt5FromR0, insStoreMem 4, insJmp (pc + 18)]))
    (hcRefDone : CodeAt prog (pc + 95)
      ([insLoadMem StdRam.S5, insMovFromR0 2,
        insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
        insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
        insMoviNat 20, insBeq 2 (pc + 135)] ++
       emitSetReg 3 16 ++
       [insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 0, insExt5FromR0]))
    (hcZpad : CodeAt prog (pc + 113)
      [insMovToR0 2, insBeq 3 (pc + 122), insAddi Ram.BLK_W, insMovFromR0 1, insStoreMem 0,
       insMovToR0 2, insAddi 1, insMovFromR0 2, insJmp (pc + 113)])
    (hcZdone : CodeAt prog (pc + 122)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S5, insScaleR0 8 0, insMovFromR0 2, insLoadMem StdRam.S4, insAddR 2,
        insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8, insJmp (pc + 153)]))
    (hcFull : CodeAt prog (pc + 135)
      (emitSetReg 1 0 ++
       [insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8,
        insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 16, insBne 2 (pc + 153),
        insLoadMem StdRam.S2, insBne 1 (pc + 153),
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8])) :
    let vals := ext5ListToVals elems
    let nf := b2NumFull (40 * elems.length)
    ∀ (fb : Nat) (st : VmState), st.pc = pc + 18 →
      st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unpacked)) →
      st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (elems.length - unpacked)) →
      st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)) →
      st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bufLen) →
      (∀ j < bufLen, (st.mem (Ram.BLK_W + j)).c0 = vals.getD (16 * blkIdx + j) Goldilocks.zero) →
      MemAgreeOn (fun a => ¬ HesFootprint a) mem0 st.mem →
      runMicroVmFuel prog pubIo memSize tape fb st = some true →
      ∃ (fE : Nat) (stE : VmState) (unp1 bl1 : Nat) (isLast : Bool) (tBytes : Nat),
        fE < fb ∧ st.step < stE.step ∧ stE.pc = pc + 153 ∧
        unp1 ≤ elems.length ∧ bl1 ≤ 20 ∧ 16 * blkIdx + bl1 = 5 * unp1 ∧
        (isLast = true → blkIdx = nf ∧ tBytes = 40 * elems.length) ∧
        (isLast = false → blkIdx < nf ∧ 16 ≤ bl1 ∧ tBytes = 128 * (blkIdx + 1)) ∧
        stE.mem StdRam.S0 = st.mem StdRam.S0 ∧ stE.mem StdRam.S3 = st.mem StdRam.S3 ∧
        stE.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat tBytes) ∧
        stE.mem StdRam.S15 = st.mem StdRam.S15 ∧ stE.mem Ram.B2_NEXT_H = st.mem Ram.B2_NEXT_H ∧
        stE.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unp1)) ∧
        stE.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (elems.length - unp1)) ∧
        stE.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bl1) ∧
        stE.mem StdRam.S8 = GoldilocksExt5.embed (Goldilocks.ofNat (if isLast then 1 else 0)) ∧
        (∀ w < 16, (stE.mem (Ram.BLK_W + w)).c0.val = blockWord (bytesBlock (pushValsBytes vals) (128 * blkIdx)) w) ∧
        (isLast = false → ∀ j < bl1, (stE.mem (Ram.BLK_W + j)).c0 = vals.getD (16 * blkIdx + j) Goldilocks.zero) ∧
        MemAgreeOn (fun a => ¬ HesFootprint a) mem0 stE.mem ∧
        runMicroVmFuel prog pubIo memSize tape fE stE = some true := by
  dsimp only
  set vals := ext5ListToVals elems
  set nf := b2NumFull (40 * elems.length)
  have hValsLen : vals.length = 5 * elems.length := ext5ListToVals_length elems
  intro fb st hpcB hS1 hS2 hS4 hS5 hBuf hFr hrunB
  obtain ⟨fr1, str1, hfr1, hsr1, ⟨unp1, bl1, hunp1Le, hbl1Le, heq51, hRBranch,
    hr1S0, hr1S3, hr1S4, hr1S15, hr1BN, hr1S1, hr1S2, hr1S5, hr1Buf, hr1Fr⟩, hrunr1⟩ :=
    exec_hes_refill hpcOrd hlen hbaseOrd hbaseDisj hElems hcRefill fb st hpcB
      ⟨unpacked, bufLen, hunpLe, hblLe, heq5, rfl, rfl, rfl, rfl, rfl, hS1, hS2, hS5, hBuf, hFr⟩ hrunB
  rcases hRBranch with ⟨hpc95, hunpEq, hr1Z⟩ | ⟨hpc135, hbl16⟩
  · obtain ⟨fE, stE, hfE, hsE, hpcE, ⟨hES4, hES8, hEZpad, hEKeep⟩, hrunE⟩ :=
      exec_hes_refill_done_to_emit (blkIdx := blkIdx) (bl1 := bl1) (rem := elems.length - unp1)
        (totBytes := 40 * elems.length) hpcOrd hbl1Le (by rw [gl_order_val]; omega)
        (fun _ => by omega) hcRefDone hcZpad hcZdone hcFull fr1 str1 hpc95
        ⟨hr1Z, hr1S4.trans hS4, hr1S5, hr1S2⟩ hrunr1
    have hKeep : ∀ a, a ≠ StdRam.S4 → a ≠ StdRam.S8 →
        ¬ (bl1 < 16 ∧ Ram.BLK_W + bl1 ≤ a ∧ a < Ram.BLK_W + 16) → stE.mem a = str1.mem a :=
      fun a h4 h8 hbw => hEKeep a ⟨h4, h8, hbw⟩
    have hNotBw : ∀ x, x < Ram.BLK_W ∨ Ram.BLK_W + 16 ≤ x →
        ¬ (bl1 < 16 ∧ Ram.BLK_W + bl1 ≤ x ∧ x < Ram.BLK_W + 16) := by omega
    by_cases hbl16 : 16 ≤ bl1
    · simp only [hbl16, ↓reduceIte] at hES4 hES8
      refine ⟨fE, stE, unp1, bl1, decide (bl1 = 16 ∧ elems.length - unp1 = 0), 128 * (blkIdx + 1),
        by omega, by omega, hpcE, hunp1Le, hbl1Le, heq51, ?_, ?_,
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S0],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S3], hES4,
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S15],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1BN],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S1],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S2],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S5], hES8, ?_,
        fun _ j hj => by rw [hKeep _ (by unfold Ram.BLK_W StdRam.S4; omega) (by unfold Ram.BLK_W StdRam.S8; omega) (by omega)]; exact hr1Buf j hj,
        fun a ha => by rw [hKeep a (not_hes_s4 ha) (not_hes_s8 ha) (fun h => not_hes_blkw ha ⟨by omega, by omega⟩), hr1Fr a ha],
        hrunE⟩
      · intro hT; simp only [decide_eq_true_eq] at hT
        refine ⟨?_, by omega⟩
        by_cases hz : elems.length = 0 <;> simp [nf, b2NumFull, hz] at hblkLe ⊢ <;> omega
      · intro hF; simp only [decide_eq_false_iff_not, not_and] at hF
        have hblGt : 16 < bl1 := by
          by_contra hle; have h16 : bl1 = 16 := by omega
          exact hF h16 (by omega)
        refine ⟨?_, hbl16, rfl⟩
        by_cases hz : elems.length = 0 <;> simp [nf, b2NumFull, hz] at hblkLe ⊢ <;> omega
      · intro w hw
        rw [blockWord_pushValsBytes vals blkIdx w hw]
        have hlt : 16 * blkIdx + w < vals.length := by omega
        simp only [hlt, ↓reduceDIte]
        rw [hKeep _ (by unfold Ram.BLK_W StdRam.S4; omega) (by unfold Ram.BLK_W StdRam.S8; omega) (by omega),
            hr1Buf w (by omega), List.getD_eq_getElem _ _ hlt]
    · simp only [hbl16, ↓reduceIte] at hES4 hES8
      have hblLt : bl1 < 16 := by omega
      refine ⟨fE, stE, unp1, bl1, true, 40 * elems.length, by omega, by omega, hpcE, hunp1Le, hbl1Le, heq51,
        fun _ => ⟨by by_cases hz : elems.length = 0 <;> simp [nf, b2NumFull, hz] at hblkLe ⊢ <;> omega, rfl⟩,
        fun h => absurd h (by decide),
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S0],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S3], hES4,
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S15],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1BN],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S1],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S2],
        by rw [hKeep _ (by decide) (by decide) (hNotBw _ (by decide)), hr1S5], hES8, ?_,
        fun h => absurd h (by decide),
        fun a ha => by rw [hKeep a (not_hes_s4 ha) (not_hes_s8 ha) (fun h => not_hes_blkw ha ⟨by omega, by omega⟩), hr1Fr a ha],
        hrunE⟩
      intro w hw
      rw [blockWord_pushValsBytes vals blkIdx w hw]
      by_cases hwb : w < bl1
      · have hlt : 16 * blkIdx + w < vals.length := by omega
        simp only [hlt, ↓reduceDIte]
        rw [hKeep _ (by unfold Ram.BLK_W StdRam.S4; omega) (by unfold Ram.BLK_W StdRam.S8; omega) (by omega),
            hr1Buf w hwb, List.getD_eq_getElem _ _ hlt]
      · have hnot : ¬ (16 * blkIdx + w < vals.length) := by omega
        simp only [hnot, ↓reduceDIte, hEZpad hblLt w (by omega) hw]; rfl
  · obtain ⟨fE, stE, hfE, hsE, hpcE, hmE, hrunE⟩ :=
      exec_hes_full (blkIdx := blkIdx) (bl1 := bl1) (rem := elems.length - unp1)
        hpcOrd ⟨hbl16, hbl1Le⟩ (by rw [gl_order_val]; omega) hcFull fr1 str1 hpc135
        ⟨hr1S4.trans hS4, hr1S5, hr1S2⟩ hrunr1
    have hKeep : ∀ a, a ≠ StdRam.S4 → a ≠ StdRam.S8 → stE.mem a = str1.mem a :=
      fun a h4 h8 => by rw [hmE, memWrite_ne h8, memWrite_ne h4]
    refine ⟨fE, stE, unp1, bl1, decide (bl1 = 16 ∧ elems.length - unp1 = 0), 128 * (blkIdx + 1),
      by omega, by omega, hpcE, hunp1Le, hbl1Le, heq51, ?_, ?_,
      by rw [hKeep _ (by decide) (by decide), hr1S0],
      by rw [hKeep _ (by decide) (by decide), hr1S3],
      by rw [hmE, memWrite_ne (by decide), memWrite_same],
      by rw [hKeep _ (by decide) (by decide), hr1S15],
      by rw [hKeep _ (by decide) (by decide), hr1BN],
      by rw [hKeep _ (by decide) (by decide), hr1S1],
      by rw [hKeep _ (by decide) (by decide), hr1S2],
      by rw [hKeep _ (by decide) (by decide), hr1S5],
      by rw [hmE, memWrite_same], ?_,
      fun _ j hj => by rw [hKeep _ (by unfold Ram.BLK_W StdRam.S4; omega) (by unfold Ram.BLK_W StdRam.S8; omega)]; exact hr1Buf j hj,
      fun a ha => by rw [hKeep a (not_hes_s4 ha) (not_hes_s8 ha), hr1Fr a ha],
      hrunE⟩
    · intro hT; simp only [decide_eq_true_eq] at hT
      refine ⟨?_, by omega⟩
      by_cases hz : elems.length = 0 <;> simp [nf, b2NumFull, hz] at hblkLe ⊢ <;> omega
    · intro hF; simp only [decide_eq_false_iff_not, not_and] at hF
      have hmore : 16 < bl1 ∨ unp1 < elems.length := by
        by_cases h16 : bl1 = 16
        · right; have := hF h16; omega
        · left; omega
      refine ⟨?_, hbl16, rfl⟩
      by_cases hz : elems.length = 0 <;> simp [nf, b2NumFull, hz] at hblkLe ⊢ <;> omega
    · intro w hw
      rw [blockWord_pushValsBytes vals blkIdx w hw]
      have hlt : 16 * blkIdx + w < vals.length := by omega
      simp only [hlt, ↓reduceDIte]
      rw [hKeep _ (by unfold Ram.BLK_W StdRam.S4; omega) (by unfold Ram.BLK_W StdRam.S8; omega),
          hr1Buf w (by omega), List.getD_eq_getElem _ _ hlt]

/-- **Certified `sub_b2_hash_ext5_slice` (`330` instrs, PC `23579..23909`, leaf, with exact handle bound):**
ANY accepting call with `ARG0 = domId`, `ARG1 = base`, `ARG2 = elems.length` and
`mem[base + i] = elems[i]` computes the exact RFC 7693 digest into `Ram.RET0`, advancing
`B2_NEXT_H` by `26 * (b2NumFull (40 * elems.length) + 1)` and preserving all RAM outside `HesFootprint`! -/
theorem exec_subB2HashExt5Slice_with_bound {pc retPc domId base : Nat} {elems : List GoldilocksExt5}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 330 < Goldilocks.order)
    (hdom : domId < numBlake2bDomains)
    (hlen : 40 * elems.length < 2 ^ 32)
    (hbaseOrd : base + elems.length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < elems.length, ¬ HesFootprint (base + i))
    (hcode : CodeAt prog pc (emitSubB2HashExt5Slice pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st =>
        st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat elems.length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * (b2NumFull (40 * elems.length) + 1)) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < elems.length), st.mem (base + i) = elems[i]'hi))
      (fun st0 st1 =>
        let h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
        let nf := b2NumFull (40 * elems.length)
        (st1.mem Ram.B2_NEXT_H).c0.toNat = h0 + 26 * (nf + 1) ∧
        (st1.mem Ram.RET0).c0.toNat = h0 + 26 * nf ∧
        tape.b2Table (st1.mem Ram.RET0).c0.toNat =
          Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes (ext5ListToVals elems)) ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ HesFootprint a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hArg0, hArg1, hArg2, hB2Ord, hElems⟩ hrun0
  set vals := ext5ListToVals elems
  set nf := b2NumFull (40 * elems.length)
  set h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
  have hValsLen : vals.length = 5 * elems.length := ext5ListToVals_length elems
  have hPValSz : (pushValsBytes vals).size = 40 * elems.length := by
    rw [pushValsBytes_size, hValsLen]; omega
  -- Split `emitSubB2HashExt5Slice pc` into clean blocks:
  have hcodeR : CodeAt prog pc (
      (emitSetReg 1 0 ++
       [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15,
        insLoadMem Ram.ARG0, insStoreMem StdRam.S0,
        insLoadMem Ram.ARG1, insStoreMem StdRam.S1,
        insLoadMem Ram.ARG2, insStoreMem StdRam.S2,
        insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3,
        insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4, insStoreMem StdRam.S5]) ++
      ((emitSetReg 1 0 ++
        [insLoadMem StdRam.S2, insBeq 1 (pc + 95),
         insLoadMem StdRam.S5, insMovFromR0 2,
         insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
         insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
         insMoviNat 20, insBeq 2 (pc + 135),
         insMovToR0 2, insAddi 5, insExt5FromR0, insStoreMem StdRam.S5,
         insMovToR0 2, insAddi Ram.BLK_W, insExt5FromR0, insStoreMem StdRam.S10,
         insLoadMem StdRam.S2, insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
         insLoadMem StdRam.S1, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
         insMovToR0 2, insMovFromR0 1, insLoadMem 0,
         insExt5GetLimb 0, insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3] ++
        emitSetReg 1 0 ++
        [insStoreMem StdRam.S9,
         insLoadMem StdRam.S10, insMovFromR0 1,
         insMovToR0 2, insExt5FromR0, insStoreMem 0,
         insMovToR0 3, insExt5FromR0, insStoreMem 1] ++
        emitSetReg 1 0 ++
        [insLoadMem StdRam.S9, insExt5GetLimb 2, insMovFromR0 2, insExt5GetLimb 3, insMovFromR0 3,
         insLoadMem StdRam.S10, insMovFromR0 1,
         insMovToR0 2, insExt5FromR0, insStoreMem 2,
         insMovToR0 3, insExt5FromR0, insStoreMem 3] ++
        emitSetReg 1 0 ++
        [insLoadMem StdRam.S9, insExt5GetLimb 4, insMovFromR0 2,
         insLoadMem StdRam.S10, insMovFromR0 1,
         insMovToR0 2, insExt5FromR0, insStoreMem 4, insJmp (pc + 18)]) ++
       (([insLoadMem StdRam.S5, insMovFromR0 2,
          insMoviNat 16, insBeq 2 (pc + 135), insMoviNat 17, insBeq 2 (pc + 135),
          insMoviNat 18, insBeq 2 (pc + 135), insMoviNat 19, insBeq 2 (pc + 135),
          insMoviNat 20, insBeq 2 (pc + 135)] ++
         emitSetReg 3 16 ++
         [insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 0, insExt5FromR0]) ++
        ([insMovToR0 2, insBeq 3 (pc + 122), insAddi Ram.BLK_W, insMovFromR0 1, insStoreMem 0,
          insMovToR0 2, insAddi 1, insMovFromR0 2, insJmp (pc + 113)] ++
         ((emitSetReg 1 0 ++
           [insLoadMem StdRam.S5, insScaleR0 8 0, insMovFromR0 2, insLoadMem StdRam.S4, insAddR 2,
            insExt5FromR0, insStoreMem StdRam.S4,
            insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8, insJmp (pc + 153)]) ++
          ((emitSetReg 1 0 ++
            [insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
             insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8,
             insLoadMem StdRam.S5, insMovFromR0 2, insMoviNat 16, insBne 2 (pc + 153),
             insLoadMem StdRam.S2, insBne 1 (pc + 153),
             insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S8]) ++
           ((emitAllocB2H ++
             [insExt5FromR0, insStoreMem StdRam.S6, insScaleR0 8 0, insMovFromR0 3] ++
             emitHesFeedPair 0 ++ emitHesFeedPair 1 ++ emitHesFeedPair 2 ++ emitHesFeedPair 3 ++
             emitHesFeedPair 4 ++ emitHesFeedPair 5 ++ emitHesFeedPair 6 ++ emitHesFeedPair 7) ++
            ((emitSetReg 1 0 ++ [insLoadMem StdRam.S8, insBne 1 (pc + 294), insLoadMem StdRam.S3, insBeq 1 (pc + 261)] ++
              emitB2CompressInitClean StdRam.S6 StdRam.S4 false true StdRam.S0 ++ [insJmp (pc + 274)] ++
              emitB2CompressInitClean StdRam.S6 StdRam.S4 false false StdRam.S0 ++
              (emitSetReg 1 0 ++
               [insLoadMem (Ram.BLK_W + 16), insStoreMem (Ram.BLK_W + 0),
                insLoadMem (Ram.BLK_W + 17), insStoreMem (Ram.BLK_W + 1),
                insLoadMem (Ram.BLK_W + 18), insStoreMem (Ram.BLK_W + 2),
                insLoadMem (Ram.BLK_W + 19), insStoreMem (Ram.BLK_W + 3),
                insLoadMem StdRam.S5, insSubi 16, insExt5FromR0, insStoreMem StdRam.S5,
                insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3,
                insLoadMem StdRam.S6, insStoreMem StdRam.S0, insJmp (pc + 18)]) ++
              [insLoadMem StdRam.S3, insBeq 1 (pc + 310)] ++
              emitB2CompressInitClean StdRam.S6 StdRam.S4 true true StdRam.S0 ++ [insJmp (pc + 323)] ++
              emitB2CompressInitClean StdRam.S6 StdRam.S4 true false StdRam.S0) ++
             (emitSetReg 1 0 ++ [insLoadMem StdRam.S6, insStoreMem Ram.RET0,
               insLoadMem StdRam.S15, insMovFromR0 3, insRet]))))))))) := by
    simpa only [emitSubB2HashExt5Slice, List.append_assoc] using hcode
  have ⟨hcPro, r1⟩ := codeAt_split hcodeR (n := 18) (by simp [emitSetReg])
  have ⟨hcRefill, r2⟩ := codeAt_split r1 (n := 77) (by simp [emitSetReg])
  have ⟨hcRefDone, r3⟩ := codeAt_split (codeAt_reidx (pc + 95) r2 (by omega)) (n := 18) (by simp [emitSetReg])
  have ⟨hcZpad, r4⟩ := codeAt_split (codeAt_reidx (pc + 113) r3 (by omega)) (n := 9) (by simp)
  have ⟨hcZdone, r5⟩ := codeAt_split (codeAt_reidx (pc + 122) r4 (by omega)) (n := 13) (by simp [emitSetReg])
  have ⟨hcFull, r6⟩ := codeAt_split (codeAt_reidx (pc + 135) r5 (by omega)) (n := 18) (by simp [emitSetReg])
  have ⟨hcEmit, r7⟩ := codeAt_split (codeAt_reidx (pc + 153) r6 (by omega)) (n := 88) (by simp [emitAllocB2H_length, emitHesFeedPair_length])
  have ⟨hcCompAll, hcDone⟩ := codeAt_split (codeAt_reidx (pc + 241) r7 (by omega)) (n := 82)
    (by simp [emitSetReg, emitB2CompressInitClean_length])
  have hcDone' := codeAt_reidx (pc + 323) hcDone (by omega)
  clear hcode hcodeR r1 r2 r3 r4 r5 r6 r7 hcDone
  have hcCompR : CodeAt prog (pc + 241) (emitSetReg 1 0 ++
      ([insLoadMem StdRam.S8, insBne 1 (pc + 294), insLoadMem StdRam.S3, insBeq 1 (pc + 261)] ++
       (emitB2CompressInitClean StdRam.S6 StdRam.S4 false true StdRam.S0 ++
        ([insJmp (pc + 274)] ++
         (emitB2CompressInitClean StdRam.S6 StdRam.S4 false false StdRam.S0 ++
          ((emitSetReg 1 0 ++
            [insLoadMem (Ram.BLK_W + 16), insStoreMem (Ram.BLK_W + 0),
             insLoadMem (Ram.BLK_W + 17), insStoreMem (Ram.BLK_W + 1),
             insLoadMem (Ram.BLK_W + 18), insStoreMem (Ram.BLK_W + 2),
             insLoadMem (Ram.BLK_W + 19), insStoreMem (Ram.BLK_W + 3),
             insLoadMem StdRam.S5, insSubi 16, insExt5FromR0, insStoreMem StdRam.S5,
             insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3,
             insLoadMem StdRam.S6, insStoreMem StdRam.S0, insJmp (pc + 18)]) ++
           ([insLoadMem StdRam.S3, insBeq 1 (pc + 310)] ++
            (emitB2CompressInitClean StdRam.S6 StdRam.S4 true true StdRam.S0 ++
             ([insJmp (pc + 323)] ++
              emitB2CompressInitClean StdRam.S6 StdRam.S4 true false StdRam.S0))))))))) := by
    simpa only [List.append_assoc] using hcCompAll
  have ⟨hcCSR, cr1⟩ := codeAt_split hcCompR (n := 2)
  have ⟨hcCHdr, cr2⟩ := codeAt_split cr1 (n := 4)
  have ⟨hcMidF, cr3⟩ := codeAt_split (codeAt_reidx (pc + 247) cr2 (by omega)) (n := 13)
  have ⟨hcMidJ, cr4⟩ := codeAt_split (codeAt_reidx (pc + 260) cr3 (by omega)) (n := 1)
  have ⟨hcMidC, cr5⟩ := codeAt_split (codeAt_reidx (pc + 261) cr4 (by omega)) (n := 13)
  have ⟨hcShift, cr6⟩ := codeAt_split (codeAt_reidx (pc + 274) cr5 (by omega)) (n := 20) (by simp [emitSetReg])
  have ⟨hcLastH, cr7⟩ := codeAt_split (codeAt_reidx (pc + 294) cr6 (by omega)) (n := 2)
  have ⟨hcLastF, cr8⟩ := codeAt_split (codeAt_reidx (pc + 296) cr7 (by omega)) (n := 13)
  have ⟨hcLastJ, hcLastC⟩ := codeAt_split (codeAt_reidx (pc + 309) cr8 (by omega)) (n := 1)
  have hcLastC' := codeAt_reidx (pc + 310) hcLastC (by omega)
  clear hcCompAll hcCompR cr1 cr2 cr3 cr4 cr5 cr6 cr7 cr8 hcLastC
  -- 1. Execute prologue (`+0..+18`):
  obtain ⟨fp16, stp16, hfp16, hsp16, hpcp16, hmp16, hrunp16⟩ :=
    exec_hes_prologue hcPro fuel st0 hpc ⟨hr3, hArg0, hArg1, hArg2⟩ hrun0
  -- 2. Outer block loop `b2_hes_blk` (`pc + 18` -> `pc + 323`):
  let BlkInv : VmState → Prop := fun st =>
    ∃ blkIdx unpacked bufLen : Nat,
      blkIdx ≤ nf ∧ unpacked ≤ elems.length ∧ bufLen ≤ 20 ∧ 16 * blkIdx + bufLen = 5 * unpacked ∧
      st.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + unpacked)) ∧
      st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (elems.length - unpacked)) ∧
      st.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat (if blkIdx = 0 then 1 else 0)) ∧
      st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)) ∧
      st.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bufLen) ∧
      (if blkIdx = 0 then st.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId)
       else tape.b2Table (st.mem StdRam.S0).c0.toNat =
         (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 blkIdx).1) ∧
      (st.mem Ram.B2_NEXT_H).c0 = (st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat (26 * blkIdx)) ∧
      (∀ j < bufLen, (st.mem (Ram.BLK_W + j)).c0 = vals.getD (16 * blkIdx + j) Goldilocks.zero) ∧
      MemAgreeOn (fun a => ¬ HesFootprint a) st0.mem st.mem
  let BlkDone : VmState → Prop := fun st =>
    (st.mem Ram.B2_NEXT_H).c0.toNat = h0 + 26 * (nf + 1) ∧
    (st.mem StdRam.S6).c0.toNat = h0 + 26 * nf ∧
    st.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
    tape.b2Table (st.mem StdRam.S6).c0.toNat =
      Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals) ∧
    MemAgreeOn (fun a => ¬ HesFootprint a) st0.mem st.mem
  have hAddH0 : ∀ k ≤ 26 * (nf + 1),
      ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat k)).toNat = h0 + k := fun k hk => by
    have hB2' : 8 * (h0 + 26 * (nf + 1)) + 8 < Goldilocks.order := hB2Ord
    have hkOrd : k < Goldilocks.order := by rw [gl_order_val] at hB2' ⊢; omega
    have hsumOrd : h0 + k < Goldilocks.order := by rw [gl_order_val] at hB2' ⊢; omega
    rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt hkOrd]; exact hsumOrd),
        gl_toNat_ofNat_of_lt hkOrd]
  have hAddAssocH : ∀ a b : Nat,
      ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat a)).add (Goldilocks.ofNat b) =
        (st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat (a + b)) := fun a b => by
    rw [← gl_add_ofNat_eq]; apply toZMod_injective; simp only [gl_toZMod_add]; ring
  have hBlkStep : ∀ (fb : Nat) (st : VmState), st.pc = pc + 18 → BlkInv st →
      runMicroVmFuel prog pubIo memSize tape fb st = some true →
      (∃ f' st', f' ≤ fb ∧ st.step ≤ st'.step ∧ st'.pc = pc + 323 ∧ BlkDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < fb ∧ st.step < st'.step ∧ st'.pc = pc + 18 ∧ BlkInv st' ∧
        (∀ sEnd, BlkDone sEnd → BlkDone sEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro fb st hpcB ⟨blkIdx, unpacked, bufLen, hblkLe, hunpLe, hblLe, heq5,
      hS15, hS1, hS2, hS3, hS4, hS5, hS0, hBN, hBuf, hFr⟩ hrunB
    obtain ⟨fE, stE, unp1, bl1, isLast, tBytes, hfE, hsE, hpcE, hunp1Le, hbl1Le, heq51,
      hLastInfo, hMidInfo, hES0, hES3, hES4, hES15, hEBN, hES1, hES2, hES5, hES8,
      hEBlk, hEBufAll, hEFr, hrunE⟩ :=
      exec_hes_blk_to_emit hpcOrd hlen hbaseOrd hbaseDisj hElems hblkLe hunpLe hblLe heq5
        hcRefill hcRefDone hcZpad hcZdone hcFull fb st hpcB hS1 hS2 hS4 hS5 hBuf hFr hrunB
    set hCur := (st.mem Ram.B2_NEXT_H).c0
    have hCurNat : hCur.toNat = h0 + 26 * blkIdx := by
      rw [hBN]; exact hAddH0 (26 * blkIdx) (by omega)
    have hEmitPre : 8 * ((stE.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order := by
      rw [hEBN]; change 8 * (hCur.toNat + 26) + 8 < Goldilocks.order; rw [hCurNat]; omega
    obtain ⟨fM, stM, hfM, hsM, hpcM, ⟨hPacks, hmM⟩, hrunM⟩ :=
      exec_hes_emit8 hcEmit fE stE hpcE hEmitPre hrunE
    have hPackBlk : packTableBlock tape.packTable hCur.toNat =
        bytesBlock (pushValsBytes vals) (128 * blkIdx) := by
      apply packTableBlock_eq_of_pairs
      intro p hp
      have hp1 := hPacks p hp; rw [hEBN] at hp1
      rw [hp1, Nat.add_assoc, hEBlk (2 * p) (by omega), hEBlk (2 * p + 1) (by omega)]
    have hMKeep : ∀ a, a ≠ StdRam.S6 → a ≠ Ram.B2_NEXT_H → stM.mem a = stE.mem a := fun a h6 hb => by
      rw [hmM, memWrite_ne h6, memWrite_ne hb]
    have hMS6 : stM.mem StdRam.S6 = GoldilocksExt5.embed hCur := by rw [hmM, memWrite_same, hEBN]
    have hMBN : stM.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) := by
      rw [hmM, memWrite_ne (by decide), memWrite_same, hEBN]
    cases isLast with
    | false =>
      have hMid := hMidInfo rfl
      have htLt : 128 * (blkIdx + 1) < 2 ^ 32 := by
        have hblkNf : blkIdx < b2NumFull (40 * elems.length) := hMid.1
        unfold b2NumFull at hblkNf; split at hblkNf <;> omega
      obtain ⟨fSh, stSh, hfSh, hsSh, hpcSh, ⟨hmSh, hChainNext⟩, hrunSh⟩ :=
        exec_hes_compress_mid (vals := vals) (hCur := hCur) hpcOrd hdom htLt
          hcCSR hcCHdr hcMidF hcMidJ hcMidC fM stM hpcM
          ⟨by rw [hMKeep _ (by decide) (by decide), hES8]; rfl,
           by rw [hMKeep _ (by decide) (by decide), hES3, hS3], hMS6,
           by rw [hMKeep _ (by decide) (by decide), hES4, hMid.2.2],
           by rw [hMKeep _ (by decide) (by decide), hES0]; exact hS0, hPackBlk⟩ hrunM
      have hShPre : stSh.mem StdRam.S5 = GoldilocksExt5.embed (Goldilocks.ofNat bl1) := by
        rw [hmSh, hMKeep _ (by decide) (by decide), hES5]
      obtain ⟨fN, stN, hfN, hsN, hpcN, ⟨hShBuf, hNS5, hNS3, hNS0, hNFr⟩, hrunN⟩ :=
        exec_hes_shift hpcOrd ⟨hMid.2.1, hbl1Le⟩ hcShift fSh stSh hpcSh hShPre hrunSh
      refine Or.inr ⟨fN, stN,
        by clear * - hfE hfM hfSh hfN; omega, by clear * - hsE hsM hsSh hsN; omega, hpcN,
        ⟨blkIdx + 1, unp1, bl1 - 16, by omega, hunp1Le, by omega, by omega,
         by rw [hNFr _ ⟨by decide, by decide, by decide, by decide⟩, hmSh, hMKeep _ (by decide) (by decide), hES15, hS15],
         by rw [hNFr _ ⟨by decide, by decide, by decide, by decide⟩, hmSh, hMKeep _ (by decide) (by decide), hES1],
         by rw [hNFr _ ⟨by decide, by decide, by decide, by decide⟩, hmSh, hMKeep _ (by decide) (by decide), hES2],
         by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hNS3,
         by rw [hNFr _ ⟨by decide, by decide, by decide, by decide⟩, hmSh, hMKeep _ (by decide) (by decide), hES4, hMid.2.2],
         hNS5,
         by simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [hNS0, hmSh, hMS6]; exact hChainNext,
         by rw [hNFr _ ⟨by decide, by decide, by decide, by decide⟩, hmSh, hMBN]; dsimp only [GoldilocksExt5.embed]; rw [hBN, hAddAssocH, show 26 * blkIdx + 26 = 26 * (blkIdx + 1) by omega],
         fun j hj => by
           rw [hShBuf j (by omega), hmSh, hMKeep _ (by unfold Ram.BLK_W StdRam.S6; omega) (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega)]
           have hb := hEBufAll rfl (16 + j) (by omega)
           simpa only [show Ram.BLK_W + (16 + j) = Ram.BLK_W + 16 + j by omega,
             show 16 * (blkIdx + 1) + j = 16 * blkIdx + (16 + j) by omega] using hb,
         fun a ha => by
           rw [hNFr a ⟨fun h => not_hes_blkw ha ⟨h.1, by omega⟩, not_hes_s5 ha, not_hes_s3 ha, not_hes_s0 ha⟩,
               hmSh, hMKeep a (not_hes_s6 ha) (not_hes_b2 ha), hEFr a ha]⟩,
        fun _ h => h, hrunN⟩
    | true =>
      have hLast := hLastInfo rfl
      obtain ⟨fD, stD, hfD, hsD, hpcD, ⟨hmD, hFinalDig⟩, hrunD⟩ :=
        exec_hes_compress_last (numElems := elems.length) (vals := vals) (hCur := hCur)
          hpcOrd hdom hlen hPValSz hcCSR hcCHdr hcLastH hcLastF hcLastJ hcLastC' fM stM hpcM
          ⟨by rw [hMKeep _ (by decide) (by decide), hES8]; rfl,
           by rw [hMKeep _ (by decide) (by decide), hES3, hS3, hLast.1], hMS6,
           by rw [hMKeep _ (by decide) (by decide), hES4, hLast.2],
           by rw [hMKeep _ (by decide) (by decide), hES0, ← hLast.1]; exact hS0,
           by rw [← hLast.1]; exact hPackBlk⟩ hrunM
      refine Or.inl ⟨fD, stD, by clear * - hfE hfM hfD; omega, by clear * - hsE hsM hsD; omega, hpcD,
        ⟨?_, ?_, ?_, ?_, ?_⟩, hrunD⟩
      · rw [hmD, hMBN]; dsimp only [GoldilocksExt5.embed]; rw [hBN, hAddAssocH, hLast.1]
        rw [show 26 * nf + 26 = 26 * (nf + 1) by omega]; exact hAddH0 _ (le_refl _)
      · rw [hmD, hMS6]; dsimp only [GoldilocksExt5.embed]; rw [hCurNat, hLast.1]
      · rw [hmD, hMKeep _ (by decide) (by decide), hES15, hS15]
      · rw [hmD, hMS6]; exact hFinalDig
      · intro a ha
        rw [hmD, hMKeep a (not_hes_s6 ha) (not_hes_b2 ha), hEFr a ha]
  -- 3. Establish initial `BlkInv` at `stp16`, run `execLeadsS_while`, then epilogue (`+323..+330`):
  have hBlk0 : BlkInv stp16 := by
    refine ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => by omega, ?_⟩
    · rw [hmp16]; simp [memWrite, StdRam.S15, StdRam.S0, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4, StdRam.S5]
    · rw [hmp16]; simp [memWrite, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4, StdRam.S5]
    · rw [hmp16]; simp [memWrite, StdRam.S2, StdRam.S3, StdRam.S4, StdRam.S5]
    · rw [hmp16]; simp [memWrite, StdRam.S3, StdRam.S4, StdRam.S5]
    · rw [hmp16]; simp [memWrite, StdRam.S4, StdRam.S5]
    · rw [hmp16]; simp [memWrite]
    · simp only [↓reduceIte]; rw [hmp16]; simp [memWrite, StdRam.S0, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4, StdRam.S5]
    · rw [hmp16, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
          memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]
      simp [gl_ofNat_zero, gl_add_zero]
    · intro a ha
      rw [hmp16, memWrite_ne (not_hes_s5 ha), memWrite_ne (not_hes_s4 ha), memWrite_ne (not_hes_s3 ha),
          memWrite_ne (not_hes_s2 ha), memWrite_ne (not_hes_s1 ha), memWrite_ne (not_hes_s0 ha),
          memWrite_ne (not_hes_s15 ha)]
  obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpcEnd, ⟨hEndBN, hEndS6, hEnd15, hEndDig, hEndFr⟩, hrunEnd⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 18) (pcExit := pc + 323) BlkInv (fun _ s => BlkDone s)
      hBlkStep fp16 stp16 hpcp16 hBlk0 hrunp16
  obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, ⟨hr3End, hmdEnd⟩, hrund5⟩ :=
    exec_hes_epilogue hret hcDone' fEnd stEnd hpcEnd hEnd15 hrunEnd
  refine ⟨fd5, std5, by clear * - hfp16 hfEnd hfd5; omega, by clear * - hsp16 hsEnd hsd5; omega,
    hpcd5, ⟨?_, ?_, ?_, by rw [hr3End, hr3], ?_⟩, hrund5⟩
  · rw [hmdEnd, memWrite_ne (by decide), hEndBN]
  · rw [hmdEnd, memWrite_same, hEndS6]
  · rw [hmdEnd, memWrite_same]; exact hEndDig
  · intro a ha
    rw [hmdEnd, memWrite_ne (not_hes_ret0 ha), hEndFr a ha]

/-- **Certified `sub_b2_hash_ext5_slice` (`330` instrs, PC `23579..23909`) specialized to
`DOM_V7_MERKLE_LEAF = 10`:** proves exact equality with `v7Ext5Hasher.hashRows row`! -/
theorem exec_subB2HashExt5Slice_v7MerkleLeaf {pc retPc base : Nat} {row : Array GoldilocksExt5}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 330 < Goldilocks.order)
    (hlen : 40 * row.size < 2 ^ 32)
    (hbaseOrd : base + row.size + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < row.size, ¬ HesFootprint (base + i))
    (hcode : CodeAt prog pc (emitSubB2HashExt5Slice pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st =>
        st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat 10) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat row.size) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * (b2NumFull (40 * row.size) + 1)) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < row.size), st.mem (base + i) = row[i]'hi))
      (fun st0 st1 =>
        let h0 := (st0.mem Ram.B2_NEXT_H).c0.toNat
        let nf := b2NumFull (40 * row.size)
        (st1.mem Ram.B2_NEXT_H).c0.toNat = h0 + 26 * (nf + 1) ∧
        (st1.mem Ram.RET0).c0.toNat = h0 + 26 * nf ∧
        tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7Ext5Hasher.hashRows row ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ HesFootprint a) st0.mem st1.mem) := by
  have h := exec_subB2HashExt5Slice_with_bound (prog := prog) (pubIo := pubIo) (memSize := memSize)
    (tape := tape) (pc := pc) (retPc := retPc) (domId := 10) (base := base) (elems := row.toList)
    hret hpcOrd (by decide) (by simpa using hlen) (by simpa using hbaseOrd)
    (by simpa using hbaseDisj) hcode
  exact execLeadsP_conseq h
    (fun st hst => by simpa only [Array.length_toList, Array.getElem_toList] using hst)
    (fun st0 st1 _ ⟨h1, h2, h3, h4, h5⟩ => by
      simp only [Array.length_toList] at h1 h2
      rw [← v7Ext5Hasher_hashRows_eq] at h3
      exact ⟨h1, h2, h3, h4, h5⟩)

end FriRowHashProofs

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subH3HashFriRow16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subH3HashFriRow16

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subH3HashFriRow8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subH3HashFriRow8

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2HashExt5Slice_with_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2HashExt5Slice_with_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2HashExt5Slice_v7MerkleLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2HashExt5Slice_v7MerkleLeaf

end Cryptix.CertiWHIR.Exec.Hop3Rom

