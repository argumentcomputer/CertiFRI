import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Core

/-!
# `Hop 3` Micro-VM Certified Arithmetic, Comparison & Witness-Reader Subroutines

Machine-level `ExecLeadsP` / `ExecLeadsS` Hoare-logic proofs for the exact `vm_stdlib` and
`hop3_v7_aggr_air` arithmetic, comparison, bit-shift, and witness-digest subroutines used across
Phases 1–5 of `PROG_VERIFY_BATCH_V7`:

1. `emitStdlibInit` (`exec_emitStdlibInit`): startup prologue initializing `B2_NEXT_H`, `SP`,
   `CONST_ONE`, `CONST_INV2`, `CONST_THREE`, `CONST_TWO32`, `CONST_MAX_U32`, `CH_OUT_POS`,
   `CH_DIRTY`, `CH_PEND_LEN`.
2. `emitSubAssertU32Lt` (`exec_subAssertU32Lt`): leaf subroutine asserting
   `0 ≤ a < b < 2^32` (preserving all RAM and `r3`), plus certified macros
   `emitAssertLtImm`, `emitAssertLeImm`, `emitAssertLtAddr`, `emitAssertLeAddr`.
3. `emitSubH3U32LtBool` (`exec_subH3U32LtBool`): leaf boolean comparator returning
   `RET0 = if a < b then 1 else 0` for `a, b < 2^32`.
4. `emitSubH3Log2Pow2` (`exec_subH3Log2Pow2`): proves `∃ k < 64, x = 2^k ∧ RET0 = k`.
5. `emitSubH3ReadDigest16` (`exec_subH3ReadDigest16`): reads 16 `u32`-range-checked witness
   scalars into RAM, establishing `∃ d : Digest64, DigestLimbsAt mem dst d`.
6. `emitSubExt5Inv` (`exec_subExt5Inv`): proves `e ≠ 0 ∧ RET0 = e⁻¹` in `GoldilocksExt5`.
7. `emitSubExt5Pow2` (`exec_subExt5Pow2`) & `emitSubValPow` (`exec_subValPow`): exact
   repeated-squaring and binary-exponentiation specs.
8. `emitSubH3Shr` (`exec_subH3Shr`): exact right-shift `val / 2^shift` via byte-chunking
   plus bit-stepping.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-- `2⁻¹ mod p` in Goldilocks (`0x7FFF_FFFF_8000_0001`). -/
def inv2U64 : Nat := 0x7FFF_FFFF_8000_0001

theorem inv2U64_mul_two :
    (Goldilocks.ofNat inv2U64).mul (Goldilocks.ofNat 2) = Goldilocks.one := by
  apply toZMod_injective
  rw [gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat, gl_toZMod_one, ← Nat.cast_mul, ← Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff']
  norm_num [inv2U64, Goldilocks.order]

/-! ## 0. Fast `O(1)` Emitter Length Lemmas (Zero Kernel `ofNat` Reduction!) -/

@[simp] theorem emitSetReg_ne0_len {d v : Nat} (hd : d ≠ 0) : (emitSetReg d v).length = 2 := by
  simp [emitSetReg, beq_false_of_ne hd]

@[simp] theorem emitLoadAbs_len (a : Nat) : (emitLoadAbs a).length = 3 := by
  simp [emitLoadAbs, emitSetReg]

@[simp] theorem emitStoreAbs_len (a : Nat) : (emitStoreAbs a).length = 3 := by
  simp [emitStoreAbs, emitSetReg]

@[simp] theorem emitStoreR0Abs_len (a : Nat) : (emitStoreR0Abs a).length = 5 := by
  simp [emitStoreR0Abs, emitStoreAbs_len]

@[simp] theorem emitBneImmFail_len (v f : Nat) : (emitBneImmFail v f).length = 3 := by
  simp [emitBneImmFail]

@[simp] theorem emitBeqImm_len (v t : Nat) : (emitBeqImm v t).length = 4 := by
  simp [emitBeqImm]

@[simp] theorem emitBneImmSkip_len (v t s : Nat) : (emitBneImmSkip v t s).length = 5 := by
  simp [emitBneImmSkip]

@[simp] theorem emitPushRa_len : emitPushRa.length = 14 := by
  simp [emitPushRa]

@[simp] theorem emitPopRaAndRet_len : emitPopRaAndRet.length = 10 := by
  simp [emitPopRaAndRet]

@[simp] theorem emitAssertExt5Zero_len (f : Nat) : (emitAssertExt5Zero f).length = 12 := by
  simp [emitAssertExt5Zero]

/-! ## 1. Exact Instruction Emitters -/

/-- Exact `vm_stdlib::emit_stdlib_init` (`emit_prologue` + stdlib constants, `59` instrs). -/
def emitStdlibInit (romB2Start : Nat) : List VmInstr :=
  [insMoviNat romB2Start] ++ emitStoreR0Abs Ram.B2_NEXT_H ++
  [insMoviNat Ram.CALL_STACK_BASE] ++ emitStoreR0Abs Ram.SP ++
  [insMoviNat 1] ++ emitStoreR0Abs Ram.CONST_ONE ++
  [insMoviNat inv2U64] ++ emitStoreR0Abs Ram.CONST_INV2 ++
  [insMoviNat 3] ++ emitStoreR0Abs Ram.CONST_THREE ++
  [insMoviNat (2 ^ 32)] ++ emitStoreR0Abs StdRam.CONST_TWO32 ++
  [insMoviNat (2 ^ 32 - 1)] ++ emitStoreR0Abs StdRam.CONST_MAX_U32 ++
  [insMoviNat 8] ++ emitStoreR0Abs Ram.CH_OUT_POS ++
  [insMoviNat 0] ++ emitStoreR0Abs Ram.CH_DIRTY ++
  emitStoreR0Abs Ram.CH_PEND_LEN

@[simp] theorem emitStdlibInit_length (s : Nat) : (emitStdlibInit s).length = 59 := by
  simp [emitStdlibInit]

/-- Exact `vm_stdlib::emit_sub_assert_u32_lt` (`19` instrs; leaf subroutine preserving `r3`). -/
def emitSubAssertU32Lt (failPc : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [insLoadMem Ram.ARG0, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc,
   insLoadMem Ram.ARG1, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc,
   insLoadMem Ram.ARG0, insMovFromR0 2, insLoadMem Ram.ARG1,
   insSubi 1, insSubR 2, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc,
   insRet]

@[simp] theorem emitSubAssertU32Lt_length (f : Nat) : (emitSubAssertU32Lt f).length = 19 := by
  simp [emitSubAssertU32Lt, emitSetReg]

/-- Exact `hop3_v7_aggr_air::emit_assert_lt_imm` (`15` instrs). -/
def emitAssertLtImm (subAssertPc aAddr limit : Nat) : List VmInstr :=
  emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0 ++
  [insMoviNat limit] ++ emitStoreR0Abs Ram.ARG1 ++
  [insJal subAssertPc]

@[simp] theorem emitAssertLtImm_length (s a l : Nat) : (emitAssertLtImm s a l).length = 15 := by
  simp [emitAssertLtImm]

/-- Exact `hop3_v7_aggr_air::emit_assert_le_imm` (`15` instrs). -/
def emitAssertLeImm (subAssertPc aAddr limit : Nat) : List VmInstr :=
  emitAssertLtImm subAssertPc aAddr (limit + 1)

@[simp] theorem emitAssertLeImm_length (s a l : Nat) : (emitAssertLeImm s a l).length = 15 := by
  simp [emitAssertLeImm]

/-- Exact `hop3_v7_aggr_air::emit_assert_lt_addr` (`17` instrs). -/
def emitAssertLtAddr (subAssertPc aAddr bAddr : Nat) : List VmInstr :=
  emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0 ++
  emitLoadAbs bAddr ++ emitStoreR0Abs Ram.ARG1 ++
  [insJal subAssertPc]

@[simp] theorem emitAssertLtAddr_length (s a b : Nat) : (emitAssertLtAddr s a b).length = 17 := by
  simp [emitAssertLtAddr]

/-- Exact `hop3_v7_aggr_air::emit_assert_le_addr` (`18` instrs). -/
def emitAssertLeAddr (subAssertPc aAddr bAddr : Nat) : List VmInstr :=
  emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0 ++
  emitLoadAbs bAddr ++ [insAddi 1] ++ emitStoreR0Abs Ram.ARG1 ++
  [insJal subAssertPc]

@[simp] theorem emitAssertLeAddr_length (s a b : Nat) : (emitAssertLeAddr s a b).length = 18 := by
  simp [emitAssertLeAddr]

/-- Exact `hop3_v7_aggr_air::sub_h3_u32_lt_bool` (`21` instrs; leaf subroutine). -/
def emitSubH3U32LtBool (entryPc : Nat) : List VmInstr :=
  let falsePc := entryPc + 15
  emitSetReg 1 0 ++
  [insLoadMem Ram.ARG1, insMovFromR0 2, insLoadMem Ram.ARG0, insSubR 2,
   insSplitU64 splitModeU32, insMoviNat 0, insBeq 1 falsePc] ++
  emitSetReg 1 0 ++ [insMoviNat 1, insExt5FromR0, insStoreMem Ram.RET0, insRet] ++
  emitSetReg 1 0 ++ [insMoviNat 0, insExt5FromR0, insStoreMem Ram.RET0, insRet]

@[simp] theorem emitSubH3U32LtBool_length (e : Nat) : (emitSubH3U32LtBool e).length = 21 := by
  simp [emitSubH3U32LtBool, emitSetReg]

/-- Exact `hop3_v7_aggr_air::sub_h3_log2_pow2` (`71` instrs). -/
def emitSubH3Log2Pow2 (entryPc failPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 32
  let hit1Pc := entryPc + 57
  emitPushRa ++
  emitLoadAbs Ram.ARG0 ++
  emitBeqImm 0 failPc ++
  emitStoreR0Abs StdRam.S0 ++
  [insMoviNat 0] ++ emitStoreR0Abs Ram.RET0 ++
  -- `loopPc` (`entryPc + 32`):
  emitLoadAbs StdRam.S0 ++
  [insSplitU64 splitModeBit] ++
  emitBneImmSkip 0 hit1Pc (loopPc + 9) ++
  [insMovToR0 1] ++ emitStoreR0Abs StdRam.S0 ++
  emitLoadAbs Ram.RET0 ++ [insAddi 1] ++ emitStoreR0Abs Ram.RET0 ++
  [insJmp loopPc] ++
  -- `hit1Pc` (`entryPc + 57`):
  [insMovToR0 1] ++ emitBneImmFail 0 failPc ++
  emitPopRaAndRet

@[simp] theorem emitSubH3Log2Pow2_length (e f : Nat) : (emitSubH3Log2Pow2 e f).length = 71 := by
  simp [emitSubH3Log2Pow2]

/-- Exact `hop3_v7_aggr_air::sub_h3_read_digest16` (`75` instrs). -/
def emitSubH3ReadDigest16 (entryPc failPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 28
  let donePc := entryPc + 65
  emitPushRa ++
  emitLoadAbs Ram.ARG0 ++ emitStoreR0Abs Ram.STD_S6 ++
  [insMoviNat 16] ++ emitStoreR0Abs Ram.STD_S7 ++
  -- `loopPc` (`entryPc + 28`):
  emitLoadAbs Ram.STD_S7 ++
  emitBeqImm 0 donePc ++
  [insSubi 1] ++ emitStoreR0Abs Ram.STD_S7 ++
  [insReadWitScalar, insSplitU64 splitModeU32, insMovFromR0 3, insMovToR0 1] ++
  emitBneImmFail 0 failPc ++
  emitLoadAbs Ram.STD_S6 ++
  [insMovFromR0 1, insMovToR0 3, insExt5FromR0, insStoreMem 0] ++
  emitLoadAbs Ram.STD_S6 ++ [insAddi 1] ++ emitStoreR0Abs Ram.STD_S6 ++
  [insJmp loopPc] ++
  -- `donePc` (`entryPc + 65`):
  emitPopRaAndRet

@[simp] theorem emitSubH3ReadDigest16_length (e f : Nat) :
    (emitSubH3ReadDigest16 e f).length = 75 := by
  simp [emitSubH3ReadDigest16]

/-- Exact `vm_stdlib::emit_sub_ext5_inv` (`20` instrs; leaf subroutine). -/
def emitSubExt5Inv (failPc : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [insStoreMem StdRam.S0, insReadWitExt5, insStoreMem Ram.RET0,
   insExt5MulMem StdRam.S0, insExt5SubMem Ram.CONST_ONE] ++
  emitAssertExt5Zero failPc ++
  [insRet]

@[simp] theorem emitSubExt5Inv_length (f : Nat) : (emitSubExt5Inv f).length = 20 := by
  simp [emitSubExt5Inv, emitSetReg]

/-- Exact `vm_stdlib::emit_sub_ext5_pow2` (`61` instrs). -/
def emitSubExt5Pow2 (entryPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 28
  let donePc := entryPc + 51
  emitPushRa ++
  emitLoadAbs Ram.ARG0 ++ emitStoreAbs Ram.RET0 ++
  emitLoadAbs Ram.ARG1 ++ emitStoreR0Abs StdRam.S0 ++
  -- `loopPc` (`entryPc + 28`):
  emitLoadAbs StdRam.S0 ++
  emitBeqImm 0 donePc ++
  [insSubi 1] ++ emitStoreR0Abs StdRam.S0 ++
  emitLoadAbs Ram.RET0 ++
  emitSetReg 1 Ram.RET0 ++ [insExt5MulMem 0] ++
  emitStoreAbs Ram.RET0 ++
  [insJmp loopPc] ++
  -- `donePc` (`entryPc + 51`):
  emitPopRaAndRet

@[simp] theorem emitSubExt5Pow2_length (e : Nat) : (emitSubExt5Pow2 e).length = 61 := by
  simp [emitSubExt5Pow2, emitSetReg]

/-- Exact `vm_stdlib::emit_sub_val_pow` (`90` instrs). -/
def emitSubValPow (entryPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 36
  let sqPc := entryPc + 69
  let donePc := entryPc + 80
  emitPushRa ++
  [insMoviNat 1] ++ emitStoreR0Abs Ram.RET0 ++
  emitLoadAbs Ram.ARG0 ++ emitStoreR0Abs StdRam.S0 ++
  emitLoadAbs Ram.ARG1 ++ emitStoreR0Abs StdRam.S1 ++
  -- `loopPc` (`entryPc + 36`):
  emitLoadAbs StdRam.S1 ++
  emitBeqImm 0 donePc ++
  [insSplitU64 splitModeBit, insMovFromR0 2, insMovToR0 1] ++
  emitStoreR0Abs StdRam.S1 ++
  [insMovToR0 2] ++
  emitBeqImm 0 sqPc ++
  emitLoadAbs StdRam.S0 ++ [insMovFromR0 2] ++
  emitLoadAbs Ram.RET0 ++ [insMulR 2] ++ emitStoreR0Abs Ram.RET0 ++
  -- `sqPc` (`entryPc + 69`):
  emitLoadAbs StdRam.S0 ++ [insMovFromR0 2, insMulR 2] ++ emitStoreR0Abs StdRam.S0 ++
  [insJmp loopPc] ++
  -- `donePc` (`entryPc + 80`):
  emitPopRaAndRet

@[simp] theorem emitSubValPow_length (e : Nat) : (emitSubValPow e).length = 90 := by
  simp [emitSubValPow]

/-- Exact `hop3_v7_aggr_air::sub_h3_shr` (`31` instrs; leaf subroutine). -/
def emitSubH3Shr (entryPc : Nat) : List VmInstr :=
  let bytesPc := entryPc + 5
  let loopPc := entryPc + 18
  let donePc := entryPc + 29
  emitSetReg 1 0 ++
  [insLoadMem Ram.ARG1, insMovFromR0 2, insLoadMem Ram.ARG0] ++
  -- `bytesPc` (`entryPc + 5`):
  [insMovToR0 2, insSubi 8, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 loopPc,
   insMovToR0 2, insSubi 8, insMovFromR0 2, insExt5GetLimb 0, insSplitU64 splitModeByte,
   insMovToR0 1, insExt5FromR0, insJmp bytesPc] ++
  -- `loopPc` (`entryPc + 18`):
  emitSetReg 1 0 ++
  [insMovToR0 2, insBeq 1 donePc, insSubi 1, insMovFromR0 2, insExt5GetLimb 0,
   insSplitU64 splitModeBit, insMovToR0 1, insExt5FromR0, insJmp loopPc] ++
  -- `donePc` (`entryPc + 29`):
  [insStoreMem Ram.RET0, insRet]

@[simp] theorem emitSubH3Shr_length (e : Nat) : (emitSubH3Shr e).length = 31 := by
  simp [emitSubH3Shr, emitSetReg]

/-! ## 2. Pure Mathematical Specifications -/

/-- Exact repeated squaring `x^(2^k)` in `GoldilocksExt5`. -/
def ext5Pow2 (x : GoldilocksExt5) : Nat → GoldilocksExt5
  | 0 => x
  | k + 1 => ext5Pow2 (x.mul x) k

/-- Exact base-field exponentiation `base^exp` in `Goldilocks`. -/
def glPow (base : Goldilocks) : Nat → Goldilocks
  | 0 => Goldilocks.one
  | n + 1 => (glPow base n).mul base

@[simp] theorem glPow_zero (b : Goldilocks) : glPow b 0 = Goldilocks.one := rfl
@[simp] theorem glPow_succ (b : Goldilocks) (n : Nat) : glPow b (n + 1) = (glPow b n).mul b := rfl

private theorem gl_mul_one_eq (a : Goldilocks) : a.mul Goldilocks.one = a := by
  apply toZMod_injective
  simp only [gl_toZMod_mul, gl_toZMod_one, mul_one]

private theorem gl_mul_assoc_eq (a b c : Goldilocks) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply toZMod_injective
  simp only [gl_toZMod_mul]
  exact mul_assoc _ _ _

private theorem gl_mul_comm_eq (a b : Goldilocks) : a.mul b = b.mul a := by
  apply toZMod_injective
  simp only [gl_toZMod_mul]
  exact mul_comm _ _

theorem glPow_add (b : Goldilocks) (m n : Nat) :
    glPow b (m + n) = (glPow b m).mul (glPow b n) := by
  induction n with
  | zero => simp [gl_mul_one_eq]
  | succ n ih =>
    rw [← Nat.add_assoc, glPow_succ, glPow_succ, ih, gl_mul_assoc_eq]

theorem glPow_two_mul (b : Goldilocks) (n : Nat) :
    glPow b (2 * n) = glPow (b.mul b) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, glPow_succ, glPow_succ, glPow_succ, ih, gl_mul_assoc_eq]

theorem glPow_mul_step (acc base : Goldilocks) (e : Nat) :
    acc.mul (glPow base e) =
      (if e % 2 = 0 then acc else acc.mul base).mul (glPow (base.mul base) (e / 2)) := by
  have hdiv : e = 2 * (e / 2) + e % 2 := by omega
  by_cases hm : e % 2 = 0
  · simp only [hm, ↓reduceIte]
    conv_lhs => rw [hdiv, hm, Nat.add_zero, glPow_two_mul]
  · have hm1 : e % 2 = 1 := by omega
    simp only [hm, ↓reduceIte]
    conv_lhs => rw [hdiv, hm1, glPow_succ, glPow_two_mul]
    rw [gl_mul_comm_eq (glPow (base.mul base) (e / 2)) base, ← gl_mul_assoc_eq]

/-- Pack 16 `u32` limbs `f 0 .. f 15` (`< 2^32`) into a `Digest64`. -/
def digest64OfLimbs16 (f : Nat → Nat) : Digest64 :=
  let word (w : Nat) : UInt64 :=
    (f (2 * w)).toUInt64 ||| ((f (2 * w + 1)).toUInt64 <<< 32)
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7⟩

private theorem nat_lor_mul_pow2 (k a b : Nat) (ha : a < 2 ^ k) :
    (a ||| (2 ^ k * b)) = a + 2 ^ k * b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [h2]
    have hmod : (a ||| 2 * (2 ^ k * b)) % 2 = a % 2 := by
      have h0 : (a ||| 2 * (2 ^ k * b)).testBit 0 = a.testBit 0 := by
        simp [Nat.testBit_zero]
      simp only [Nat.testBit_zero, decide_eq_decide] at h0
      omega
    have hdiv : (a ||| 2 * (2 ^ k * b)) / 2 = (a / 2) ||| (2 ^ k * b) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two, Nat.testBit_lor, Nat.testBit_lor,
          ← Nat.testBit_div_two, ← Nat.testBit_div_two, Nat.mul_div_right _ (by decide)]
    have hih := ih (a / 2) (by rw [Nat.pow_succ] at ha; omega)
    omega

theorem digest64OfLimbs16_word_toNat {f : Nat → Nat} (hf : ∀ i < 16, f i < 2 ^ 32)
    (w : Nat) (hw : w < 8) :
    ((digest64Words (digest64OfLimbs16 f)).getD w 0).toNat =
      f (2 * w) + 2 ^ 32 * f (2 * w + 1) := by
  have hlo : f (2 * w) < 2 ^ 32 := hf (2 * w) (by omega)
  have hhi : f (2 * w + 1) < 2 ^ 32 := hf (2 * w + 1) (by omega)
  have hpack : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 →
      (a.toUInt64 ||| (b.toUInt64 <<< 32)).toNat = a + 2 ^ 32 * b := by
    intro a b ha hb
    have hnat : ∀ x : Nat, x < 2 ^ 32 → x.toUInt64.toNat = x := fun x hx => by
      simp [Nat.toUInt64]; omega
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    have hshift : (b.toUInt64 <<< 32).toNat = 2 ^ 32 * b := by
      rw [UInt64.toNat_shiftLeft, hnat b hb, h32, Nat.shiftLeft_eq]
      have hmul : b * 2 ^ 32 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hmul, Nat.mul_comm]
    rw [UInt64.toNat_or, hnat a ha, hshift]
    exact nat_lor_mul_pow2 32 a b ha
  have hw_c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
  rcases hw_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [digest64Words, digest64OfLimbs16, Array.getD] using hpack _ _ hlo hhi

theorem digestLimbsAt_of_limbs16 {mem : Nat → GoldilocksExt5} {base : Nat} {f : Nat → Nat}
    (hf : ∀ i < 16, f i < 2 ^ 32)
    (hmem : ∀ i < 16, (mem (base + i)).c0 = Goldilocks.ofNat (f i)) :
    DigestLimbsAt mem base (digest64OfLimbs16 f) := by
  intro w hw
  have hwt := digest64OfLimbs16_word_toNat hf w hw
  have hlo : f (2 * w) < 2 ^ 32 := hf (2 * w) (by omega)
  have hmod : (f (2 * w) + 2 ^ 32 * f (2 * w + 1)) % 2 ^ 32 = f (2 * w) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hdiv : (f (2 * w) + 2 ^ 32 * f (2 * w + 1)) / 2 ^ 32 = f (2 * w + 1) := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [hwt, hmod, hdiv]
  have hm0 := hmem (2 * w) (by omega)
  have hm1 := hmem (2 * w + 1) (by omega)
  rw [← Nat.add_assoc] at hm1
  exact ⟨hm0, hm1⟩

/-! ## 3. Certified Hoare-Logic Specifications -/

section SubSpecs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Peel the first block `a` off a right-associated `CodeAt prog pc (a ++ b)` in `O(1)` time. -/
theorem codeAt_split {prog : Array VmInstr} {pc n : Nat} {a b : List VmInstr}
    (h : CodeAt prog pc (a ++ b)) (hn : a.length = n := by simp) :
    CodeAt prog pc a ∧ CodeAt prog (pc + n) b :=
  ⟨codeAt_append_left h, hn ▸ codeAt_append_right h⟩

/-- Re-index `CodeAt prog pc₁ c` to `CodeAt prog pc₂ c` along `pc₁ = pc₂`. -/
theorem codeAt_reidx {prog : Array VmInstr} {pc₁ : Nat} (pc₂ : Nat) {c : List VmInstr}
    (h : CodeAt prog pc₁ c) (heq : pc₁ = pc₂) : CodeAt prog pc₂ c :=
  heq ▸ h

private theorem zero_add_addr_toNat {a : Nat} (ha : a < Goldilocks.order) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt ha]

private theorem exec_moviStoreR0 {pc val addr : Nat}
    (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc ([insMoviNat val] ++ emitStoreR0Abs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 6, pc := pc + 6,
        r0 := Goldilocks.ofNat val, r1 := Goldilocks.ofNat addr,
        e := GoldilocksExt5.embed (Goldilocks.ofNat val),
        mem := memWrite st0.mem addr (GoldilocksExt5.embed (Goldilocks.ofNat val)) }) := by
  have h0 := exec_moviNat (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    val (codeAt_head hcode)
  have h1 := exec_emitStoreR0Abs (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    hord (by simpa using codeAt_append_right hcode)
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; subst hq1; rfl

/-- Certified `emit_stdlib_init`: initializes all 10 runtime constants in RAM cleanly. -/
theorem exec_emitStdlibInit {pc romB2Start : Nat}
    (hcode : CodeAt prog pc (emitStdlibInit romB2Start)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 59) (fun _ => True)
      (fun st0 st1 =>
        st1.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat romB2Start) ∧
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE) ∧
        st1.mem Ram.CONST_ONE = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        st1.mem Ram.CONST_INV2 = GoldilocksExt5.embed (Goldilocks.ofNat inv2U64) ∧
        st1.mem Ram.CONST_THREE = GoldilocksExt5.embed (Goldilocks.ofNat 3) ∧
        st1.mem StdRam.CONST_TWO32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32)) ∧
        st1.mem StdRam.CONST_MAX_U32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32 - 1)) ∧
        st1.mem Ram.CH_OUT_POS = GoldilocksExt5.embed (Goldilocks.ofNat 8) ∧
        st1.mem Ram.CH_DIRTY = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.CH_PEND_LEN = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        MemAgreeOn (fun a => a ≠ Ram.B2_NEXT_H ∧ a ≠ Ram.SP ∧ a ≠ Ram.CONST_ONE ∧
          a ≠ Ram.CONST_INV2 ∧ a ≠ Ram.CONST_THREE ∧ a ≠ StdRam.CONST_TWO32 ∧
          a ≠ StdRam.CONST_MAX_U32 ∧ a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.CH_DIRTY ∧
          a ≠ Ram.CH_PEND_LEN) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsp : emitStdlibInit romB2Start =
      (([insMoviNat romB2Start] ++ emitStoreR0Abs Ram.B2_NEXT_H) ++
       ([insMoviNat Ram.CALL_STACK_BASE] ++ emitStoreR0Abs Ram.SP) ++
       ([insMoviNat 1] ++ emitStoreR0Abs Ram.CONST_ONE) ++
       ([insMoviNat inv2U64] ++ emitStoreR0Abs Ram.CONST_INV2) ++
       ([insMoviNat 3] ++ emitStoreR0Abs Ram.CONST_THREE)) ++
      (([insMoviNat (2 ^ 32)] ++ emitStoreR0Abs StdRam.CONST_TWO32) ++
       ([insMoviNat (2 ^ 32 - 1)] ++ emitStoreR0Abs StdRam.CONST_MAX_U32) ++
       ([insMoviNat 8] ++ emitStoreR0Abs Ram.CH_OUT_POS) ++
       ([insMoviNat 0] ++ emitStoreR0Abs Ram.CH_DIRTY) ++
       emitStoreR0Abs Ram.CH_PEND_LEN) := by
    simp [emitStdlibInit, List.append_assoc]
  rw [hsp] at hcode
  have hL := codeAt_append_left hcode
  have hR := codeAt_append_right hcode
  have hlen6 : ∀ v a, ([insMoviNat v] ++ emitStoreR0Abs a).length = 6 := fun _ _ => by simp
  have hc0 := codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left hL)))
  have hc1 := codeAt_append_right (codeAt_append_left (codeAt_append_left (codeAt_append_left hL)))
  have hc2 := codeAt_append_right (codeAt_append_left (codeAt_append_left hL))
  have hc3 := codeAt_append_right (codeAt_append_left hL)
  have hc4 := codeAt_append_right hL
  have hc5 := codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left hR)))
  have hc6 := codeAt_append_right (codeAt_append_left (codeAt_append_left (codeAt_append_left hR)))
  have hc7 := codeAt_append_right (codeAt_append_left (codeAt_append_left hR))
  have hc8 := codeAt_append_right (codeAt_append_left hR)
  have hc9 := codeAt_append_right hR
  have hlt : ∀ a, a < 300 → a < Goldilocks.order := fun _ ha => by rw [gl_order_val]; omega
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_moviStoreR0 (pc := pc) (addr := Ram.B2_NEXT_H) (hlt _ (by decide)) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_moviStoreR0 (pc := pc + 6) (addr := Ram.SP) (hlt _ (by decide)) (by rw [hlen6] at hc1; exact hc1)
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_moviStoreR0 (pc := pc + 12) (addr := Ram.CONST_ONE) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc2; exact hc2) f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_moviStoreR0 (pc := pc + 18) (addr := Ram.CONST_INV2) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc3; exact hc3) f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_moviStoreR0 (pc := pc + 24) (addr := Ram.CONST_THREE) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc4; exact hc4) f4 st4 (by omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_moviStoreR0 (pc := pc + 30) (addr := StdRam.CONST_TWO32) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc5; exact hc5) f5 st5 (by omega) trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_moviStoreR0 (pc := pc + 36) (addr := StdRam.CONST_MAX_U32) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc6; exact hc6) f6 st6 (by omega) trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_moviStoreR0 (pc := pc + 42) (addr := Ram.CH_OUT_POS) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc7; exact hc7) f7 st7 (by omega) trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
    exec_moviStoreR0 (pc := pc + 48) (addr := Ram.CH_DIRTY) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc8; exact hc8) f8 st8 (by omega) trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
    exec_emitStoreR0Abs (pc := pc + 54) (addr := Ram.CH_PEND_LEN) (hlt _ (by decide))
      (by simp only [List.length_append, hlen6] at hc9; exact hc9) f9 st9 (by omega) trivial hrun9
  have hm5 : st5.mem =
      memWrite (memWrite (memWrite (memWrite (memWrite st0.mem
        Ram.B2_NEXT_H (GoldilocksExt5.embed (Goldilocks.ofNat romB2Start)))
        Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE)))
        Ram.CONST_ONE (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        Ram.CONST_INV2 (GoldilocksExt5.embed (Goldilocks.ofNat inv2U64)))
        Ram.CONST_THREE (GoldilocksExt5.embed (Goldilocks.ofNat 3)) := by
    rw [hq5, hq4, hq3, hq2, hq1]
  have hm10 : st10.mem =
      memWrite (memWrite (memWrite (memWrite (memWrite st5.mem
        StdRam.CONST_TWO32 (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32))))
        StdRam.CONST_MAX_U32 (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32 - 1))))
        Ram.CH_OUT_POS (GoldilocksExt5.embed (Goldilocks.ofNat 8)))
        Ram.CH_DIRTY (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.CH_PEND_LEN (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hq10, hq9, hq8, hq7, hq6]
  refine ⟨f10, st10, by omega, by omega, by omega, ?_, hrun10⟩
  dsimp only
  rw [hm10, hm5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [memWrite, Ram.B2_NEXT_H, Ram.SP, Ram.CONST_ONE, Ram.CONST_INV2, Ram.CONST_THREE,
      StdRam.CONST_TWO32, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, Ram.SP, Ram.CONST_ONE, Ram.CONST_INV2, Ram.CONST_THREE,
      StdRam.CONST_TWO32, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, Ram.CONST_ONE, Ram.CONST_INV2, Ram.CONST_THREE,
      StdRam.CONST_TWO32, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, Ram.CONST_INV2, Ram.CONST_THREE,
      StdRam.CONST_TWO32, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, Ram.CONST_THREE,
      StdRam.CONST_TWO32, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, StdRam.CONST_TWO32, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, StdRam.CONST_MAX_U32, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, Ram.CH_OUT_POS, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite, Ram.CH_DIRTY, Ram.CH_PEND_LEN]
  · simp [memWrite]
  · intro a ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simp only [memWrite_ne h9, memWrite_ne h8, memWrite_ne h7, memWrite_ne h6, memWrite_ne h5,
      memWrite_ne h4, memWrite_ne h3, memWrite_ne h2, memWrite_ne h1, memWrite_ne h0]

/-- **Certified `sub_assert_u32_lt`:**
ANY accepting call to `sub_assert_u32_lt` (with `r3 = retPc`) enforces strictly
`0 ≤ (mem ARG0).c0.toNat < (mem ARG1).c0.toNat < 2^32`, returns to `retPc`, and preserves ALL RAM
and `r3`! -/
theorem exec_subAssertU32Lt {pc failPc retPc : Nat}
    (hf : FailTrap prog failPc) (hret : retPc < Goldilocks.order)
    (hcode : CodeAt prog pc (emitSubAssertU32Lt failPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc)
      (fun st0 st1 =>
        (st0.mem Ram.ARG0).c0.toNat < (st0.mem Ram.ARG1).c0.toNat ∧
        (st0.mem Ram.ARG1).c0.toNat < 2 ^ 32 ∧
        st1.mem = st0.mem ∧ st1.r3 = st0.r3) := by
  intro fuel st0 hpc hr3 hrun0
  have hlen : (emitSubAssertU32Lt failPc).length = 19 := rfl
  have hc0 : CodeAt prog pc (emitSetReg 1 0) := codeAt_append_left hcode
  have hget : ∀ k (hk : k < 17), prog[pc + 2 + k]? =
      some ([insLoadMem Ram.ARG0, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc,
             insLoadMem Ram.ARG1, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc,
             insLoadMem Ram.ARG0, insMovFromR0 2, insLoadMem Ram.ARG1,
             insSubi 1, insSubR 2, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc,
             insRet][k]'hk) := by
    intro k hk
    have h := codeAt_append_right hcode k hk
    simpa [emitSetReg, Nat.add_assoc] using h
  have hArg0 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.ARG0)).toNat = Ram.ARG0 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hArg1 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.ARG1)).toNat = Ram.ARG1 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_loadMem (hget 0 (by decide)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_splitU64_u32 (hget 1 (by decide)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_moviNat 0 (hget 2 (by decide)) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨heqA, hq5⟩, hrun5⟩ :=
    exec_bne_fail (rs := 1) (by decide) hf (hget 3 (by decide)) f4 st4 hpc4 trivial hrun4
  have hALt : (st0.mem Ram.ARG0).c0.toNat < 2 ^ 32 := by
    rw [hq4, hq3, hq2, hq1] at heqA
    simp only [VmState.getReg, VmState.setReg, hArg0] at heqA
    have hdiv : (st0.mem Ram.ARG0).c0.toNat / 2 ^ 32 = 0 := by
      have hlt : (st0.mem Ram.ARG0).c0.toNat / 2 ^ 32 < Goldilocks.order := by
        have := gl_toNat_lt_order (st0.mem Ram.ARG0).c0; rw [gl_order_val] at *; omega
      exact (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) hlt heqA).symm
    omega
  have hs5_eq : st5.r1 = Goldilocks.ofNat 0 ∧ st5.mem = st0.mem ∧ st5.r3 = st0.r3 := by
    have hdiv0 : (st0.mem Ram.ARG0).c0.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt hALt
    have hs4 : st4.r1 = Goldilocks.ofNat 0 ∧ st4.mem = st0.mem ∧ st4.r3 = st0.r3 := by
      rw [hq4, hq3, hq2, hq1]; simp only [VmState.setReg, hArg0, hdiv0, and_self]
    rw [hq5, hs4.1, hs4.2.1, hs4.2.2]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ :=
    exec_loadMem (hget 4 (by decide)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_splitU64_u32 (hget 5 (by decide)) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_moviNat 0 (hget 6 (by decide)) f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨heqB, hq9⟩, hrun9⟩ :=
    exec_bne_fail (rs := 1) (by decide) hf (hget 7 (by decide)) f8 st8 hpc8 trivial hrun8
  have hBLt : (st0.mem Ram.ARG1).c0.toNat < 2 ^ 32 := by
    rw [hq8, hq7, hq6] at heqB
    simp only [VmState.getReg, hs5_eq.1, hs5_eq.2.1, hArg1] at heqB
    have hdiv : (st0.mem Ram.ARG1).c0.toNat / 2 ^ 32 = 0 := by
      have hlt : (st0.mem Ram.ARG1).c0.toNat / 2 ^ 32 < Goldilocks.order := by
        have := gl_toNat_lt_order (st0.mem Ram.ARG1).c0; rw [gl_order_val] at *; omega
      exact (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) hlt heqB).symm
    omega
  have hs9_eq : st9.r1 = Goldilocks.ofNat 0 ∧ st9.mem = st0.mem ∧ st9.r3 = st0.r3 := by
    have hdiv0 : (st0.mem Ram.ARG1).c0.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt hBLt
    have hs8 : st8.r1 = Goldilocks.ofNat 0 ∧ st8.mem = st0.mem ∧ st8.r3 = st0.r3 := by
      rw [hq8, hq7, hq6]; simp only [hs5_eq.1, hs5_eq.2.1, hs5_eq.2.2, hArg1, hdiv0, and_self]
    rw [hq9, hs8.1, hs8.2.1, hs8.2.2]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ :=
    exec_loadMem (hget 8 (by decide)) f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ :=
    exec_movFromR0 2 (by decide) (hget 9 (by decide)) f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, ⟨_, hq12⟩, hrun12⟩ :=
    exec_loadMem (hget 10 (by decide)) f11 st11 hpc11 trivial hrun11
  have hs12_eq : st12.r0 = (st0.mem Ram.ARG1).c0 ∧ st12.r2 = (st0.mem Ram.ARG0).c0 ∧
      st12.mem = st0.mem ∧ st12.r3 = st0.r3 := by
    rw [hq12, hq11, hq10]
    simp [VmState.setReg, hs9_eq.1, hs9_eq.2.1, hs9_eq.2.2, hArg0, hArg1]
  obtain ⟨f13, st13, hf13, hs13, hpc13, hq13, hrun13⟩ :=
    exec_subi 1 (hget 11 (by decide)) f12 st12 hpc12 trivial hrun12
  obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ :=
    exec_subR 2 (by decide) (hget 12 (by decide)) f13 st13 hpc13 trivial hrun13
  obtain ⟨f15, st15, hf15, hs15, hpc15, hq15, hrun15⟩ :=
    exec_splitU64_u32 (hget 13 (by decide)) f14 st14 hpc14 trivial hrun14
  obtain ⟨f16, st16, hf16, hs16, hpc16, hq16, hrun16⟩ :=
    exec_moviNat 0 (hget 14 (by decide)) f15 st15 hpc15 trivial hrun15
  obtain ⟨f17, st17, hf17, hs17, hpc17, ⟨heqD, hq17⟩, hrun17⟩ :=
    exec_bne_fail (rs := 1) (by decide) hf (hget 15 (by decide)) f16 st16 hpc16 trivial hrun16
  have hAB : (st0.mem Ram.ARG0).c0.toNat < (st0.mem Ram.ARG1).c0.toNat := by
    rw [hq16, hq15, hq14, hq13] at heqD
    simp only [VmState.getReg, hs12_eq.1, hs12_eq.2.1] at heqD
    set a := (st0.mem Ram.ARG0).c0
    set b := (st0.mem Ram.ARG1).c0
    have hdiv0 : ((b.sub (Goldilocks.ofNat 1)).sub a).toNat / 2 ^ 32 = 0 := by
      have hlt : ((b.sub (Goldilocks.ofNat 1)).sub a).toNat / 2 ^ 32 < Goldilocks.order := by
        have := gl_toNat_lt_order ((b.sub (Goldilocks.ofNat 1)).sub a); rw [gl_order_val] at *; omega
      exact (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) hlt heqD).symm
    have hsubEq : (b.sub (Goldilocks.ofNat 1)).sub a = b.sub (a.add (Goldilocks.ofNat 1)) := by
      apply toZMod_injective
      simp only [gl_toZMod_sub, gl_toZMod_add]; ring
    rw [hsubEq] at hdiv0
    by_cases hA1 : a.toNat + 1 < 2 ^ 32
    · have ha1 : (a.add (Goldilocks.ofNat 1)).toNat = a.toNat + 1 := by
        rw [gl_add_toNat_of_lt]
        · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
        · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), gl_order_val]; omega
      have hle := (gl_sub_div_two32_eq_zero_iff (a := b) (b := a.add (Goldilocks.ofNat 1))
        hBLt (by omega)).mp hdiv0
      omega
    · -- `a.toNat = 2^32 - 1`: then `a + 1 = 2^32`, while `b < 2^32`, so `b - (a + 1)` wraps to `p + b - 2^32 ≥ 2^64 - 2^33`, contradicting `div 2^32 = 0`!
      have ha1 : (a.add (Goldilocks.ofNat 1)).toNat = a.toNat + 1 := by
        rw [gl_add_toNat_of_lt]
        · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
        · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), gl_order_val]; omega
      have hwrap : (b.sub (a.add (Goldilocks.ofNat 1))).toNat =
          Goldilocks.order + b.toNat - (a.toNat + 1) := by
        rw [gl_sub_toNat_of_lt (by omega), ha1]
      rw [hwrap, gl_order_val] at hdiv0
      omega
  have hs17_eq : st17.mem = st0.mem ∧ st17.r3 = Goldilocks.ofNat retPc := by
    rw [hq17, hq16, hq15, hq14, hq13, hs12_eq.2.2.1, hs12_eq.2.2.2, hr3]; exact ⟨rfl, rfl⟩
  obtain ⟨f18, st18, hf18, hs18, hpc18, hq18, hrun18⟩ :=
    exec_ret hret (hget 16 (by decide)) f17 st17 hpc17 hs17_eq.2 hrun17
  have hm18 : st18.mem = st0.mem ∧ st18.r3 = st0.r3 := by
    rw [hq18, hs17_eq.1, hs17_eq.2, hr3]; exact ⟨rfl, rfl⟩
  exact ⟨f18, st18, by omega, by omega, hpc18, ⟨hAB, hBLt, hm18.1, hm18.2⟩, hrun18⟩

/-- Certified macro `emitAssertLtImm`: enforces `(mem aAddr).c0.toNat < limit` (`< 2^32`),
clobbering ONLY `ARG0, ARG1`. -/
theorem exec_emitAssertLtImm {pc subAssertPc aAddr limit failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hret : pc + 15 < Goldilocks.order) (haOrd : aAddr < Goldilocks.order)
    (hlim : limit < 2 ^ 32)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc (emitAssertLtImm subAssertPc aAddr limit)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 15) (fun _ => True)
      (fun st0 st1 =>
        (st0.mem aAddr).c0.toNat < limit ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsp : emitAssertLtImm subAssertPc aAddr limit =
      (emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0) ++
      (([insMoviNat limit] ++ emitStoreR0Abs Ram.ARG1) ++ [insJal subAssertPc]) := by
    simp [emitAssertLtImm, List.append_assoc]
  rw [hsp] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  have hL3 : (emitLoadAbs aAddr).length = 3 := emitLoadAbs_len _
  have hS5 : (emitStoreR0Abs Ram.ARG0).length = 5 := emitStoreR0Abs_len _
  have hM6 : ([insMoviNat limit] ++ emitStoreR0Abs Ram.ARG1).length = 6 := by simp
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs haOrd (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_emitStoreR0Abs (pc := pc + 3) (addr := Ram.ARG0) (by rw [gl_order_val]; decide)
      (by have h := codeAt_append_right hA; rw [hL3] at h; exact h) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_moviStoreR0 (pc := pc + 8) (addr := Ram.ARG1) (by rw [gl_order_val]; decide)
      (by have h := codeAt_append_left hB; simp only [List.length_append, hL3, hS5] at h; exact h)
      f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_jal (pc := pc + 14) hsub
      (by have h := codeAt_head (codeAt_append_right hB)
          simp only [List.length_append, hL3, hS5, hM6] at h; exact h)
      f3 st3 (by omega) trivial hrun3
  have hm4 : st4.mem = memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (st0.mem aAddr).c0))
      Ram.ARG1 (GoldilocksExt5.embed (Goldilocks.ofNat limit)) ∧
      st4.r3 = Goldilocks.ofNat (pc + 15) := by
    rw [hq4, hq3, hq2, hq1]; exact ⟨rfl, rfl⟩
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨hLt, _, hm5, _⟩, hrun5⟩ :=
    exec_subAssertU32Lt hf hret hcSub f4 st4 hpc4 hm4.2 hrun4
  rw [hm4.1] at hLt
  have hArg0Eq : (memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (st0.mem aAddr).c0))
      Ram.ARG1 (GoldilocksExt5.embed (Goldilocks.ofNat limit)) Ram.ARG0).c0 = (st0.mem aAddr).c0 := by
    rw [memWrite_ne (by decide), memWrite_same]; rfl
  have hArg1Eq : (memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (st0.mem aAddr).c0))
      Ram.ARG1 (GoldilocksExt5.embed (Goldilocks.ofNat limit)) Ram.ARG1).c0.toNat = limit := by
    rw [memWrite_same]; exact gl_toNat_ofNat_of_lt (Nat.lt_trans hlim gl_two32_lt_order)
  rw [hArg0Eq, hArg1Eq] at hLt
  refine ⟨f5, st5, by omega, by omega, hpc5, ⟨hLt, ?_⟩, hrun5⟩
  intro a ⟨ha0, ha1⟩
  rw [hm5, hm4.1, memWrite_ne ha1, memWrite_ne ha0]

/-- Certified macro `emitAssertLeImm`: enforces `(mem aAddr).c0.toNat ≤ limit` (`limit + 1 < 2^32`). -/
theorem exec_emitAssertLeImm {pc subAssertPc aAddr limit failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hret : pc + 15 < Goldilocks.order) (haOrd : aAddr < Goldilocks.order)
    (hlim : limit + 1 < 2 ^ 32)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc (emitAssertLeImm subAssertPc aAddr limit)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 15) (fun _ => True)
      (fun st0 st1 =>
        (st0.mem aAddr).c0.toNat ≤ limit ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  have h := exec_emitAssertLtImm (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    hf hsub hret haOrd hlim hcSub hcode
  intro fuel st0 hpc _ hrun0
  obtain ⟨f', st', hf', hs', hpc', ⟨hlt, hfr⟩, hrun'⟩ := h fuel st0 hpc trivial hrun0
  exact ⟨f', st', hf', hs', hpc', ⟨by omega, hfr⟩, hrun'⟩

/-- Certified macro `emitAssertLtAddr`: enforces `(mem aAddr).c0.toNat < (mem bAddr).c0.toNat < 2^32`. -/
theorem exec_emitAssertLtAddr {pc subAssertPc aAddr bAddr failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hret : pc + 17 < Goldilocks.order)
    (haOrd : aAddr < Goldilocks.order) (hbOrd : bAddr < Goldilocks.order)
    (hbNeArg0 : bAddr ≠ Ram.ARG0)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc (emitAssertLtAddr subAssertPc aAddr bAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 17) (fun _ => True)
      (fun st0 st1 =>
        (st0.mem aAddr).c0.toNat < (st0.mem bAddr).c0.toNat ∧
        (st0.mem bAddr).c0.toNat < 2 ^ 32 ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsp : emitAssertLtAddr subAssertPc aAddr bAddr =
      (emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0) ++
      ((emitLoadAbs bAddr ++ emitStoreR0Abs Ram.ARG1) ++ [insJal subAssertPc]) := by
    simp [emitAssertLtAddr, List.append_assoc]
  rw [hsp] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  have hBA := codeAt_append_left hB
  have hL3a : (emitLoadAbs aAddr).length = 3 := emitLoadAbs_len _
  have hL3b : (emitLoadAbs bAddr).length = 3 := emitLoadAbs_len _
  have hS5 : ∀ x, (emitStoreR0Abs x).length = 5 := emitStoreR0Abs_len
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs haOrd (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_emitStoreR0Abs (pc := pc + 3) (addr := Ram.ARG0) (by rw [gl_order_val]; decide)
      (by have h := codeAt_append_right hA; rw [hL3a] at h; exact h) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitLoadAbs (pc := pc + 8) hbOrd
      (by have h := codeAt_append_left hBA; simp only [List.length_append, hL3a, hS5] at h; exact h)
      f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitStoreR0Abs (pc := pc + 11) (addr := Ram.ARG1) (by rw [gl_order_val]; decide)
      (by have h := codeAt_append_right hBA; simp only [List.length_append, hL3a, hL3b, hS5] at h; exact h)
      f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_jal (pc := pc + 16) hsub
      (by have h := codeAt_head (codeAt_append_right hB)
          simp only [List.length_append, hL3a, hL3b, hS5] at h; exact h)
      f4 st4 (by omega) trivial hrun4
  have hm5 : st5.mem = memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (st0.mem aAddr).c0))
      Ram.ARG1 (GoldilocksExt5.embed (st0.mem bAddr).c0) ∧
      st5.r3 = Goldilocks.ofNat (pc + 17) := by
    rw [hq5, hq4, hq3, hq2, hq1]; simp [memWrite_ne hbNeArg0, Nat.add_assoc]
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hLt, hBLt, hm6, _⟩, hrun6⟩ :=
    exec_subAssertU32Lt hf hret hcSub f5 st5 hpc5 hm5.2 hrun5
  rw [hm5.1, memWrite_ne (show Ram.ARG0 ≠ Ram.ARG1 by decide), memWrite_same, memWrite_same] at hLt
  rw [hm5.1, memWrite_same] at hBLt
  refine ⟨f6, st6, by omega, by omega, hpc6, ⟨hLt, hBLt, ?_⟩, hrun6⟩
  intro a ⟨ha0, ha1⟩
  rw [hm6, hm5.1, memWrite_ne ha1, memWrite_ne ha0]

/-- Certified macro `emitAssertLeAddr`: enforces `(mem aAddr).c0.toNat ≤ (mem bAddr).c0.toNat`
(when `(mem bAddr).c0.toNat + 1 < 2^32`). -/
theorem exec_emitAssertLeAddr {pc subAssertPc aAddr bAddr failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hret : pc + 18 < Goldilocks.order)
    (haOrd : aAddr < Goldilocks.order) (hbOrd : bAddr < Goldilocks.order)
    (hbNeArg0 : bAddr ≠ Ram.ARG0)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc (emitAssertLeAddr subAssertPc aAddr bAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 18)
      (fun st => (st.mem bAddr).c0.toNat + 1 < 2 ^ 32)
      (fun st0 st1 =>
        (st0.mem aAddr).c0.toNat ≤ (st0.mem bAddr).c0.toNat ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc hbLt hrun0
  have hsp : emitAssertLeAddr subAssertPc aAddr bAddr =
      (emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0) ++
      ((emitLoadAbs bAddr ++ [insAddi 1] ++ emitStoreR0Abs Ram.ARG1) ++ [insJal subAssertPc]) := by
    simp [emitAssertLeAddr, List.append_assoc]
  rw [hsp] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  have ⟨hcLdB, hcAdd1, hcSt1⟩ := codeAt_concat_three (codeAt_append_left hB)
  have hL3a : (emitLoadAbs aAddr).length = 3 := emitLoadAbs_len _
  have hL3b : (emitLoadAbs bAddr).length = 3 := emitLoadAbs_len _
  have hS5 : ∀ x, (emitStoreR0Abs x).length = 5 := emitStoreR0Abs_len
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs haOrd (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_emitStoreR0Abs (pc := pc + 3) (addr := Ram.ARG0) (by rw [gl_order_val]; decide)
      (by have h := codeAt_append_right hA; rw [hL3a] at h; exact h) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitLoadAbs (pc := pc + 8) hbOrd
      (by simp only [List.length_append, hL3a, hS5] at hcLdB; exact hcLdB)
      f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_addi (pc := pc + 11) 1
      (by have h := codeAt_head hcAdd1; simp only [List.length_append, hL3a, hL3b, hS5] at h; exact h)
      f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_emitStoreR0Abs (pc := pc + 12) (addr := Ram.ARG1) (by rw [gl_order_val]; decide)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hL3a, hL3b, hS5] at hcSt1; exact hcSt1)
      f4 st4 (by omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_jal (pc := pc + 17) hsub
      (by have h := codeAt_head (codeAt_append_right hB)
          simp only [List.length_append, List.length_cons, List.length_nil, hL3a, hL3b, hS5] at h; exact h)
      f5 st5 (by omega) trivial hrun5
  have hb1 : ((st0.mem bAddr).c0.add (Goldilocks.ofNat 1)).toNat = (st0.mem bAddr).c0.toNat + 1 := by
    rw [gl_add_toNat_of_lt]
    · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
    · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), gl_order_val]; omega
  have hm6 : st6.mem = memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (st0.mem aAddr).c0))
      Ram.ARG1 (GoldilocksExt5.embed ((st0.mem bAddr).c0.add (Goldilocks.ofNat 1))) ∧
      st6.r3 = Goldilocks.ofNat (pc + 18) := by
    rw [hq6, hq5, hq4, hq3, hq2, hq1]; simp [memWrite_ne hbNeArg0, Nat.add_assoc]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨hLt, _, hm7, _⟩, hrun7⟩ :=
    exec_subAssertU32Lt hf hret hcSub f6 st6 hpc6 hm6.2 hrun6
  rw [hm6.1, memWrite_ne (show Ram.ARG0 ≠ Ram.ARG1 by decide), memWrite_same, memWrite_same] at hLt
  simp only [GoldilocksExt5.embed, hb1] at hLt
  refine ⟨f7, st7, by omega, by omega, hpc7, ⟨by omega, ?_⟩, hrun7⟩
  intro a ⟨ha0, ha1⟩
  rw [hm7, hm6.1, memWrite_ne ha1, memWrite_ne ha0]

/-- **Certified `sub_h3_u32_lt_bool`:**
For `a = (mem ARG0).c0.toNat < 2^32` and `b = (mem ARG1).c0.toNat < 2^32`, returns
`RET0 = embed(if a < b then 1 else 0)` and preserves all other RAM cells and `r3`! -/
theorem exec_subH3U32LtBool {pc retPc : Nat}
    (hret : retPc < Goldilocks.order) (hfp : pc + 15 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitSubH3U32LtBool pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        (st.mem Ram.ARG0).c0.toNat < 2 ^ 32 ∧ (st.mem Ram.ARG1).c0.toNat < 2 ^ 32)
      (fun st0 st1 =>
        let res := if (st0.mem Ram.ARG0).c0.toNat < (st0.mem Ram.ARG1).c0.toNat then 1 else 0
        st1.mem = memWrite st0.mem Ram.RET0 (GoldilocksExt5.embed (Goldilocks.ofNat res)) ∧
        st1.r3 = st0.r3) := by
  intro fuel st0 hpc ⟨hr3, hA, hB⟩ hrun0
  have hArg0 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.ARG0)).toNat = Ram.ARG0 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hArg1 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.ARG1)).toNat = Ram.ARG1 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hRet0 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.RET0)).toNat = Ram.RET0 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hcSet0 : CodeAt prog pc (emitSetReg 1 0) :=
    codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left hcode))))
  have hc : ∀ k (hk : k < 21), prog[pc + k]? = some ((emitSubH3U32LtBool pc)[k]'hk) :=
    fun k hk => hcode k hk
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSet0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_loadMem (hc 2 (by decide)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide) (hc 3 (by decide)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ :=
    exec_loadMem (hc 4 (by decide)) f3 st3 hpc3 trivial hrun3
  have hs4_eq : st4.r0 = (st0.mem Ram.ARG0).c0 ∧ st4.r2 = (st0.mem Ram.ARG1).c0 ∧
      st4.mem = st0.mem ∧ st4.r3 = st0.r3 := by
    rw [hq4, hq3, hq2, hq1]; simp [VmState.setReg, hArg0, hArg1]
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_subR 2 (by decide) (hc 5 (by decide)) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_splitU64_u32 (hc 6 (by decide)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_moviNat 0 (hc 7 (by decide)) f6 st6 hpc6 trivial hrun6
  have hs7_eq : st7.r0 = Goldilocks.ofNat 0 ∧
      st7.r1 = Goldilocks.ofNat (((st0.mem Ram.ARG0).c0.sub (st0.mem Ram.ARG1).c0).toNat / 2 ^ 32) ∧
      st7.mem = st0.mem ∧ st7.r3 = st0.r3 := by
    rw [hq7, hq6, hq5]; simp [VmState.getReg, hs4_eq.1, hs4_eq.2.1, hs4_eq.2.2.1, hs4_eq.2.2.2]
  obtain ⟨f8, st8, hf8, hs8, hrun8, hbr⟩ :=
    exec_beq_split (rs := 1) (by decide) hfp (hc 8 (by decide)) hpc7 hrun7
  have hdivLt : ((st0.mem Ram.ARG0).c0.sub (st0.mem Ram.ARG1).c0).toNat / 2 ^ 32 < Goldilocks.order := by
    have := gl_toNat_lt_order ((st0.mem Ram.ARG0).c0.sub (st0.mem Ram.ARG1).c0); rw [gl_order_val] at *; omega
  rcases hbr with ⟨heq0, hst8⟩ | ⟨hne0, hst8⟩
  · -- Branch taken to `pc + 15`: `hi32 = 0`, so `b ≤ a` (`¬ a < b`), writes `0`.
    rw [hs7_eq.1, VmState.getReg, hs7_eq.2.1] at heq0
    have hdiv0 : ((st0.mem Ram.ARG0).c0.sub (st0.mem Ram.ARG1).c0).toNat / 2 ^ 32 = 0 :=
      (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) hdivLt heq0).symm
    have hge : (st0.mem Ram.ARG1).c0.toNat ≤ (st0.mem Ram.ARG0).c0.toNat :=
      (gl_sub_div_two32_eq_zero_iff hA hB).mp hdiv0
    have hnotLt : ¬ ((st0.mem Ram.ARG0).c0.toNat < (st0.mem Ram.ARG1).c0.toNat) := by omega
    obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
      exec_moviNat 0 (hc 15 (by decide)) f8 st8 (by rw [hst8]) trivial hrun8
    obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
      exec_movFromR0 1 (by decide) (hc 16 (by decide)) f9 st9 hpc9 trivial hrun9
    obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ :=
      exec_moviNat 0 (hc 17 (by decide)) f10 st10 hpc10 trivial hrun10
    obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ :=
      exec_ext5FromR0 (hc 18 (by decide)) f11 st11 hpc11 trivial hrun11
    have hs12_eq : st12.r1 = Goldilocks.ofNat 0 ∧ st12.e = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st12.mem = st0.mem ∧ st12.r3 = Goldilocks.ofNat retPc := by
      rw [hq12, hq11, hq10, hq9, hst8]; simp [VmState.setReg, hs7_eq.2.2.1, hs7_eq.2.2.2, hr3]
    obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨_, hq13⟩, hrun13⟩ :=
      exec_storeMem (hc 19 (by decide)) f12 st12 hpc12 trivial hrun12
    obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ :=
      exec_ret hret (hc 20 (by decide)) f13 st13 hpc13 (by rw [hq13, hs12_eq.2.2.2]) hrun13
    refine ⟨f14, st14, by omega, by omega, hpc14, ?_, hrun14⟩
    simp only [hnotLt, ↓reduceIte]
    rw [hq14, hq13, hs12_eq.1, hs12_eq.2.1, hs12_eq.2.2.1, hs12_eq.2.2.2, hRet0, hr3]
    exact ⟨rfl, rfl⟩
  · -- Fallthrough at `pc + 9`: `hi32 ≠ 0`, so `a < b`, writes `1`.
    rw [hs7_eq.1, VmState.getReg, hs7_eq.2.1] at hne0
    have hdivNe : ((st0.mem Ram.ARG0).c0.sub (st0.mem Ram.ARG1).c0).toNat / 2 ^ 32 ≠ 0 := by
      intro h0; exact hne0 (by rw [h0])
    have hlt : (st0.mem Ram.ARG0).c0.toNat < (st0.mem Ram.ARG1).c0.toNat := by
      by_contra hge
      exact hdivNe ((gl_sub_div_two32_eq_zero_iff hA hB).mpr (by omega))
    obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
      exec_moviNat 0 (hc 9 (by decide)) f8 st8 (by rw [hst8]) trivial hrun8
    obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
      exec_movFromR0 1 (by decide) (hc 10 (by decide)) f9 st9 hpc9 trivial hrun9
    obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ :=
      exec_moviNat 1 (hc 11 (by decide)) f10 st10 hpc10 trivial hrun10
    obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ :=
      exec_ext5FromR0 (hc 12 (by decide)) f11 st11 hpc11 trivial hrun11
    have hs12_eq : st12.r1 = Goldilocks.ofNat 0 ∧ st12.e = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        st12.mem = st0.mem ∧ st12.r3 = Goldilocks.ofNat retPc := by
      rw [hq12, hq11, hq10, hq9, hst8]; simp [VmState.setReg, hs7_eq.2.2.1, hs7_eq.2.2.2, hr3]
    obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨_, hq13⟩, hrun13⟩ :=
      exec_storeMem (hc 13 (by decide)) f12 st12 hpc12 trivial hrun12
    obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ :=
      exec_ret hret (hc 14 (by decide)) f13 st13 hpc13 (by rw [hq13, hs12_eq.2.2.2]) hrun13
    refine ⟨f14, st14, by omega, by omega, hpc14, ?_, hrun14⟩
    simp only [hlt, ↓reduceIte]
    rw [hq14, hq13, hs12_eq.1, hs12_eq.2.1, hs12_eq.2.2.1, hs12_eq.2.2.2, hRet0, hr3]
    exact ⟨rfl, rfl⟩

/-- **Certified `sub_h3_log2_pow2`:**
ANY accepting call to `sub_h3_log2_pow2` (with `r3 = retPc` and valid call-stack pointer `sp`)
proves `∃ k < 64, (mem ARG0).c0.toNat = 2 ^ k` (so `x > 0` is an exact power of 2!) and writes
`RET0 = embed(k)`, preserving RAM outside `{SP, sp, S0, RET0}`! -/
theorem exec_subH3Log2Pow2 {pc failPc retPc : Nat}
    (hf : FailTrap prog failPc) (hret : retPc < Goldilocks.order)
    (hpcOrd : pc + 71 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitSubH3Log2Pow2 pc failPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        ∃ sp : Nat, st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Ram.CALL_STACK_BASE ≤ sp ∧ sp + 1 < Ram.CALL_STACK_BASE + 32)
      (fun st0 st1 =>
        ∃ k < 64,
          (st0.mem Ram.ARG0).c0.toNat = 2 ^ k ∧
          st1.mem Ram.RET0 = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) ∧
            a ≠ StdRam.S0 ∧ a ≠ Ram.RET0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, sp, hsp, hspLo, hspHi⟩ hrun0
  have hlt : ∀ a, a < 300 → a < Goldilocks.order := fun _ ha => by rw [gl_order_val]; omega
  -- Decompose `emitSubH3Log2Pow2` into right-nested blocks in `O(1)` (zero `List.getElem` simp!).
  have hcodeR : CodeAt prog pc (emitPushRa ++ (emitLoadAbs Ram.ARG0 ++ (emitBeqImm 0 failPc ++
      (emitStoreR0Abs StdRam.S0 ++ (([insMoviNat 0] ++ emitStoreR0Abs Ram.RET0) ++
      ((emitLoadAbs StdRam.S0 ++ ([insSplitU64 splitModeBit] ++
        (emitBneImmSkip 0 (pc + 57) (pc + 32 + 9) ++ ([insMovToR0 1] ++
        (emitStoreR0Abs StdRam.S0 ++ (emitLoadAbs Ram.RET0 ++ ([insAddi 1] ++
        (emitStoreR0Abs Ram.RET0 ++ [insJmp (pc + 32)])))))))) ++
      ([insMovToR0 1] ++ (emitBneImmFail 0 failPc ++ emitPopRaAndRet)))))))) := by
    simpa only [emitSubH3Log2Pow2, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcLdArg, hr2⟩ := codeAt_split hr1 (n := 3)
  have ⟨hcBeq0, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 17) hr2 (by omega)) (n := 4)
  have ⟨hcStS0, hr4⟩ := codeAt_split (codeAt_reidx (pc + 21) hr3' (by omega)) (n := 5)
  have ⟨hcInitR, hr5⟩ := codeAt_split (codeAt_reidx (pc + 26) hr4 (by omega)) (n := 6)
  have ⟨hcLoopAll, hr6⟩ := codeAt_split (codeAt_reidx (pc + 32) hr5 (by omega)) (n := 25)
  have ⟨hcHitMv, hr7⟩ := codeAt_split (codeAt_reidx (pc + 57) hr6 (by omega)) (n := 1)
  have ⟨hcHitBne, hcPopRaw⟩ := codeAt_split (codeAt_reidx (pc + 58) hr7 (by omega)) (n := 3)
  have hcPop := codeAt_reidx (pc + 61) hcPopRaw (by omega)
  have ⟨hcLdS0, hl1⟩ := codeAt_split hcLoopAll (n := 3)
  have ⟨hcSplB, hl2⟩ := codeAt_split (codeAt_reidx (pc + 35) hl1 (by omega)) (n := 1)
  have ⟨hcBne, hl3⟩ := codeAt_split (codeAt_reidx (pc + 36) hl2 (by omega)) (n := 5)
  have ⟨hcMv1B, hl4⟩ := codeAt_split (codeAt_reidx (pc + 41) hl3 (by omega)) (n := 1)
  have ⟨hcStS0', hl5⟩ := codeAt_split (codeAt_reidx (pc + 42) hl4 (by omega)) (n := 5)
  have ⟨hcLdRet, hl6⟩ := codeAt_split (codeAt_reidx (pc + 47) hl5 (by omega)) (n := 3)
  have ⟨hcAdd1B, hl7⟩ := codeAt_split (codeAt_reidx (pc + 50) hl6 (by omega)) (n := 1)
  have ⟨hcStRet, hcJmpB⟩ := codeAt_split (codeAt_reidx (pc + 51) hl7 (by omega)) (n := 5)
  -- Execute prologue (`pc .. pc + 32`):
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', hsp'Lo, hsp'Hi, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have h := hsp'.symm.trans hsp
    have hc0 := congrArg GoldilocksExt5.c0 h
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using hc0)
  subst sp'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_emitLoadAbs (pc := pc + 14) (addr := Ram.ARG0) (hlt _ (by decide)) hcLdArg f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hne0, hq3⟩, hrun3⟩ :=
    exec_emitBeqImm_fail (pc := pc + 17) hf hcBeq0 f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitStoreR0Abs (pc := pc + 21) (addr := StdRam.S0) (hlt _ (by decide)) hcStS0 f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_moviStoreR0 (pc := pc + 26) (addr := Ram.RET0) (hlt _ (by decide)) hcInitR f4 st4 hpc4 trivial hrun4
  have hst1Arg : st1.mem Ram.ARG0 = st0.mem Ram.ARG0 := by
    rw [hm1, memWrite_ne (by unfold Ram.ARG0 Ram.CALL_STACK_BASE at *; omega), memWrite_ne (by decide)]
  have hx0Ne : (st0.mem Ram.ARG0).c0.toNat ≠ 0 := by
    rw [hq2, hst1Arg] at hne0
    intro hz; apply hne0
    rw [← gl_ofNat_toNat (st0.mem Ram.ARG0).c0, hz]
  have hs3_eq : st3.r0 = (st0.mem Ram.ARG0).c0 ∧ st3.mem = st1.mem := by
    rw [hq3, hq2]; dsimp only; rw [hst1Arg]; exact ⟨rfl, rfl⟩
  have hm5_eq : st5.mem =
      memWrite (memWrite (memWrite (memWrite st0.mem
        Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
        sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
        StdRam.S0 (GoldilocksExt5.embed (st0.mem Ram.ARG0).c0))
        Ram.RET0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hq5]; dsimp only; rw [hq4]; dsimp only; rw [hs3_eq.1, hs3_eq.2, hm1, hr3]
  -- Loop invariant at `loopPc = pc + 32`:
  let Inv : VmState → Prop := fun st =>
    ∃ cur acc : Nat,
      cur > 0 ∧ cur < Goldilocks.order ∧ acc < 64 ∧
      (st0.mem Ram.ARG0).c0.toNat = cur * 2 ^ acc ∧
      st.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat cur) ∧
      st.mem Ram.RET0 = GoldilocksExt5.embed (Goldilocks.ofNat acc) ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (st.mem sp).c0 = Goldilocks.ofNat retPc ∧
      MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) ∧
        a ≠ StdRam.S0 ∧ a ≠ Ram.RET0) st0.mem st.mem
  let PostLoop : VmState → Prop := fun st =>
    ∃ k < 64,
      (st0.mem Ram.ARG0).c0.toNat = 2 ^ k ∧
      st.mem Ram.RET0 = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (st.mem sp).c0 = Goldilocks.ofNat retPc ∧
      MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) ∧
        a ≠ StdRam.S0 ∧ a ≠ Ram.RET0) st0.mem st.mem
  -- One step of the loop (`pc + 32` -> either `pc + 32` with `Inv` or `pc + 61` with `PostLoop`):
  have hloopStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 32 → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        f' < f ∧ st.step < st'.step ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
        ((st'.pc = pc + 32 ∧ Inv st') ∨ (st'.pc = pc + 61 ∧ PostLoop st')) := by
    intro f st hpcL ⟨cur, acc, hcurPos, hcurOrd, haccLt, hprod, hS0, hRet, hSP, hSpRet, hFr⟩ hrunL
    obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
      exec_emitLoadAbs (pc := pc + 32) (addr := StdRam.S0) (hlt _ (by decide)) hcLdS0 f st hpcL trivial hrunL
    obtain ⟨fb, stb, hfb, hsb, hpcb, hqb, hrunb⟩ :=
      exec_splitU64_bit (codeAt_head hcSplB) fa sta hpca trivial hruna
    have hcurNat : (st.mem StdRam.S0).c0.toNat = cur := by
      rw [hS0]; exact gl_toNat_ofNat_of_lt hcurOrd
    have hstb_eq : stb.r0 = Goldilocks.ofNat (cur % 2) ∧ stb.r1 = Goldilocks.ofNat (cur / 2) ∧
        stb.mem = st.mem := by
      rw [hqb, hqa]; simp [hcurNat]
    obtain ⟨fc, stc, hfc, hsc, hrunc, hbr⟩ :=
      exec_emitBneImmSkip_split (pc := pc + 36) (val := 0) (target := pc + 57)
        (by omega) (by omega) (by simpa [Nat.add_assoc] using hcBne) hpcb hrunb
    rcases hbr with ⟨hbit0, hstc⟩ | ⟨hbit1, hstc⟩
    · -- Even bit (`cur % 2 = 0`): `cur' = cur / 2`, `acc' = acc + 1`, jump back to `pc + 32`.
      rw [hstb_eq.1] at hbit0
      have hmod0 : cur % 2 = 0 :=
        gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hbit0
      have hcur2Pos : cur / 2 > 0 := by omega
      have hcur2Eq : cur * 2 ^ acc = (cur / 2) * 2 ^ (acc + 1) := by
        have hcur2 : cur = (cur / 2) * 2 := by omega
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (cur / 2) (2 ^ acc),
            Nat.mul_assoc, ← hcur2, Nat.mul_comm]
      have hacc1Lt : acc + 1 < 64 := by
        by_contra hge
        have hpow : 2 ^ 64 ≤ 2 ^ (acc + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hge64 : 2 ^ 64 ≤ (st0.mem Ram.ARG0).c0.toNat := by
          rw [hprod, hcur2Eq]
          calc 2 ^ 64 ≤ 2 ^ (acc + 1) := hpow
            _ = 1 * 2 ^ (acc + 1) := (Nat.one_mul _).symm
            _ ≤ (cur / 2) * 2 ^ (acc + 1) := Nat.mul_le_mul_right _ hcur2Pos
        have hltp := gl_toNat_lt_order (st0.mem Ram.ARG0).c0
        rw [gl_order_val] at hltp; omega
      obtain ⟨fd, std, hfd, hsd, hpcd, hqd, hrund⟩ :=
        exec_movToR0 1 (by decide) (codeAt_head hcMv1B) fc stc (by rw [hstc]) trivial hrunc
      have hsd_eq : std.r0 = Goldilocks.ofNat (cur / 2) ∧ std.mem = st.mem := by
        rw [hqd, hstc]; exact ⟨hstb_eq.2.1, hstb_eq.2.2⟩
      obtain ⟨fe, ste, hfe, hse, hpce, hqe, hrune⟩ :=
        exec_emitStoreR0Abs (pc := pc + 42) (addr := StdRam.S0) (hlt _ (by decide)) hcStS0' fd std hpcd trivial hrund
      have hme_eq : ste.mem = memWrite st.mem StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat (cur / 2))) := by
        rw [hqe]; dsimp only; rw [hsd_eq.1, hsd_eq.2]
      obtain ⟨ff, stf, hff, hsf, hpcf, hqf, hrunf⟩ :=
        exec_emitLoadAbs (pc := pc + 47) (addr := Ram.RET0) (hlt _ (by decide)) hcLdRet fe ste hpce trivial hrune
      obtain ⟨fg, stg, hfg, hsg, hpcg, hqg, hrung⟩ :=
        exec_addi 1 (codeAt_head hcAdd1B) ff stf hpcf trivial hrunf
      have hsg_eq : stg.r0 = Goldilocks.ofNat (acc + 1) ∧ stg.mem = ste.mem := by
        rw [hqg, hqf]; dsimp only
        refine ⟨?_, rfl⟩
        rw [hme_eq, memWrite_ne (by decide), hRet]
        exact gl_add_ofNat_eq acc 1
      obtain ⟨fh, sth, hfh, hsh, hpch, hqh, hrunh⟩ :=
        exec_emitStoreR0Abs (pc := pc + 51) (addr := Ram.RET0) (hlt _ (by decide)) hcStRet fg stg hpcg trivial hrung
      have hpc32Ord : pc + 32 < Goldilocks.order :=
        Nat.lt_trans (Nat.add_lt_add_left (by decide : 32 < 71) pc) hpcOrd
      obtain ⟨fi, sti, hfi, hsi, hpci, hqi, hruni⟩ :=
        exec_jmp (pc := pc + 56) (target := pc + 32) hpc32Ord
          (codeAt_head (codeAt_reidx (pc + 56) hcJmpB (by clear * -; omega)))
          fh sth (by clear * - hpch; omega) trivial hrunh
      have hmi : sti.mem = memWrite (memWrite st.mem StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat (cur / 2))))
          Ram.RET0 (GoldilocksExt5.embed (Goldilocks.ofNat (acc + 1))) := by
        rw [hqi]; dsimp only; rw [hqh]; dsimp only; rw [hsg_eq.1, hsg_eq.2, hme_eq]
      refine ⟨fi, sti, by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi; omega,
        by clear * - hsa hsb hsc hsd hse hsf hsg hsh hsi; omega, hruni, Or.inl ⟨hpci, ?_⟩⟩
      refine ⟨cur / 2, acc + 1, hcur2Pos, by clear * - hcurOrd; omega, hacc1Lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hprod, hcur2Eq]
      · rw [hmi, memWrite_ne (by decide), memWrite_same]
      · rw [hmi, memWrite_same]
      · rw [hmi, memWrite_ne (by decide), memWrite_ne (by decide), hSP]
      · rw [hmi, memWrite_ne (by unfold Ram.RET0 Ram.CALL_STACK_BASE at *; omega),
            memWrite_ne (by unfold StdRam.S0 Ram.CALL_STACK_BASE at *; omega), hSpRet]
      · intro a ha
        rw [hmi, memWrite_ne ha.2.2.2, memWrite_ne ha.2.2.1, hFr a ha]
    · -- Odd bit (`cur % 2 = 1`): jump to `hit1Pc = pc + 57`, assert `cur / 2 == 0` -> `pc + 61`!
      rw [hstb_eq.1] at hbit1
      have hmod1 : cur % 2 = 1 := by
        have hne : cur % 2 ≠ 0 := fun hz => hbit1 (by rw [hz])
        omega
      obtain ⟨fd, std, hfd, hsd, hpcd, hqd, hrund⟩ :=
        exec_movToR0 1 (by decide) (codeAt_head hcHitMv) fc stc (by rw [hstc]) trivial hrunc
      obtain ⟨fe, ste, hfe, hse, hpce, ⟨hq0, hqe⟩, hrune⟩ :=
        exec_emitBneImmFail (pc := pc + 58) hf hcHitBne fd std hpcd trivial hrund
      rw [hqd, hstc] at hq0
      simp only [VmState.getReg, hstb_eq.2.1] at hq0
      have hdiv0 : cur / 2 = 0 :=
        gl_ofNat_inj_of_lt (by omega) (by rw [gl_order_val]; decide) hq0
      have hcur1 : cur = 1 := by omega
      have hme : ste.mem = st.mem := by rw [hqe, hqd, hstc, hstb_eq.2.2]
      refine ⟨fe, ste, by omega, by omega, hrune, Or.inr ⟨hpce, ?_⟩⟩
      refine ⟨acc, haccLt, ?_, by rw [hme]; exact hRet, by rw [hme]; exact hSP,
        by rw [hme]; exact hSpRet, by rw [hme]; exact hFr⟩
      rw [hprod, hcur1, Nat.one_mul]
  have hInv5 : Inv st5 := by
    refine ⟨(st0.mem Ram.ARG0).c0.toNat, 0, by omega, gl_toNat_lt_order (st0.mem Ram.ARG0).c0, by decide,
      by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm5_eq, memWrite_ne (by decide), memWrite_same, gl_ofNat_toNat]
    · rw [hm5_eq, memWrite_same]
    · rw [hm5_eq, memWrite_ne (by decide), memWrite_ne (by decide),
          memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
    · rw [hm5_eq, memWrite_ne (by unfold Ram.RET0 Ram.CALL_STACK_BASE at *; omega),
          memWrite_ne (by unfold StdRam.S0 Ram.CALL_STACK_BASE at *; omega), memWrite_same]; rfl
    · intro a ⟨haSP, haStk, haS0, haRet⟩
      have haNeSp : a ≠ sp := fun heq => haStk (by omega)
      rw [hm5_eq, memWrite_ne haRet, memWrite_ne haS0, memWrite_ne haNeSp, memWrite_ne haSP]
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨k, hk64, hxPow, hRet6, hSP6, hSpRet6, hFr6⟩, hrun6⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 32) (pcExit := pc + 61) Inv (fun _ st => PostLoop st)
      (fun f st hpcL hI hrunL => by
        obtain ⟨f', st', hf', hs', hrun', hcase⟩ := hloopStep f st hpcL hI hrunL
        rcases hcase with ⟨hpc', hI'⟩ | ⟨hpc', hP'⟩
        · exact Or.inr ⟨f', st', hf', hs', hpc', hI', fun _ h => h, hrun'⟩
        · exact Or.inl ⟨f', st', Nat.le_of_lt hf', Nat.le_of_lt hs', hpc', hP', hrun'⟩)
      f5 st5 hpc5 hInv5 hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨sp2, hsp2Ord, hsp2, hm7⟩, hrun7⟩ :=
    exec_emitPopRaAndRet (pc := pc + 61) (retPc := retPc) hret hcPop f6 st6 hpc6
      ⟨sp, hSP6, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hSpRet6,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun6
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP6)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  refine ⟨f7, st7, by omega, by omega, hpc7, ⟨k, hk64, hxPow, ?_, ?_, ?_⟩, hrun7⟩
  · rw [hm7, memWrite_ne (by decide), hRet6]
  · rw [hm7, memWrite_same, hsp]
  · intro a ha
    rw [hm7, memWrite_ne ha.1, hFr6 a ha]

/-- **Certified `sub_h3_read_digest16`:**
Reads 16 `u32`-range-checked scalars from `wit_s` into `mem[dst .. dst + 15]`, proving
`∃ d : Digest64, DigestLimbsAt st1.mem dst d` and preserving RAM outside
`{SP, stack[sp], STD_S6, STD_S7, dst .. dst + 15}`! -/
theorem exec_subH3ReadDigest16 {pc failPc retPc dst : Nat}
    (hf : FailTrap prog failPc) (hret : retPc < Goldilocks.order)
    (hpcOrd : pc + 75 < Goldilocks.order) (hdstOrd : dst + 16 < Goldilocks.order)
    (hdstDisj : ¬ (dst ≤ Ram.SP ∧ Ram.SP < dst + 16) ∧
      ¬ (dst ≤ Ram.STD_S6 ∧ Ram.STD_S6 < dst + 16) ∧
      ¬ (dst ≤ Ram.STD_S7 ∧ Ram.STD_S7 < dst + 16) ∧
      ∀ a, Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32 → ¬ (dst ≤ a ∧ a < dst + 16))
    (hcode : CodeAt prog pc (emitSubH3ReadDigest16 pc failPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        (st.mem Ram.ARG0).c0 = Goldilocks.ofNat dst ∧
        ∃ sp : Nat, st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Ram.CALL_STACK_BASE ≤ sp ∧ sp + 1 < Ram.CALL_STACK_BASE + 32)
      (fun st0 st1 =>
        ∃ d : Digest64,
          DigestLimbsAt st1.mem dst d ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          MemAgreeOn (fun a => a ≠ Ram.SP ∧
            ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) ∧
            a ≠ Ram.STD_S6 ∧ a ≠ Ram.STD_S7 ∧ ¬ (dst ≤ a ∧ a < dst + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hArgDst, sp, hsp, hspLo, hspHi⟩ hrun0
  have hlt : ∀ a, a < 300 → a < Goldilocks.order := fun _ ha => by rw [gl_order_val]; omega
  -- Decompose `emitSubH3ReadDigest16` in `O(1)` via right-associated `codeAt_split`.
  have hcodeR : CodeAt prog pc (emitPushRa ++ (emitLoadAbs Ram.ARG0 ++ (emitStoreR0Abs Ram.STD_S6 ++
      (([insMoviNat 16] ++ emitStoreR0Abs Ram.STD_S7) ++
      ((emitLoadAbs Ram.STD_S7 ++ (emitBeqImm 0 (pc + 65) ++ ([insSubi 1] ++
        (emitStoreR0Abs Ram.STD_S7 ++ ([insReadWitScalar, insSplitU64 splitModeU32, insMovFromR0 3, insMovToR0 1] ++
        (emitBneImmFail 0 failPc ++ (emitLoadAbs Ram.STD_S6 ++
        ([insMovFromR0 1, insMovToR0 3, insExt5FromR0, insStoreMem 0] ++
        (emitLoadAbs Ram.STD_S6 ++ ([insAddi 1] ++
        (emitStoreR0Abs Ram.STD_S6 ++ [insJmp (pc + 28)]))))))))))) ++
      emitPopRaAndRet))))) := by
    simpa only [emitSubH3ReadDigest16, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcLdA, hr2⟩ := codeAt_split hr1 (n := 3)
  have ⟨hcStS6, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 17) hr2 (by omega)) (n := 5)
  have ⟨hcInit7, hr4⟩ := codeAt_split (codeAt_reidx (pc + 22) hr3' (by omega)) (n := 6)
  have ⟨hcLoopAll, hcPopRaw⟩ := codeAt_split (codeAt_reidx (pc + 28) hr4 (by omega)) (n := 37)
  have hcPop := codeAt_reidx (pc + 65) hcPopRaw (by omega)
  have ⟨hcLd7, hl1⟩ := codeAt_split hcLoopAll (n := 3)
  have ⟨hcBeq, hl2⟩ := codeAt_split (codeAt_reidx (pc + 31) hl1 (by omega)) (n := 4)
  have ⟨hcSub1B, hl3⟩ := codeAt_split (codeAt_reidx (pc + 35) hl2 (by omega)) (n := 1)
  have ⟨hcSt7, hl4⟩ := codeAt_split (codeAt_reidx (pc + 36) hl3 (by omega)) (n := 5)
  have ⟨hcWit4, hl5⟩ := codeAt_split (codeAt_reidx (pc + 41) hl4 (by omega)) (n := 4)
  have ⟨hcBne, hl6⟩ := codeAt_split (codeAt_reidx (pc + 45) hl5 (by omega)) (n := 3)
  have ⟨hcLd6a, hl7⟩ := codeAt_split (codeAt_reidx (pc + 48) hl6 (by omega)) (n := 3)
  have ⟨hcSt4, hl8⟩ := codeAt_split (codeAt_reidx (pc + 51) hl7 (by omega)) (n := 4)
  have ⟨hcLd6b, hl9⟩ := codeAt_split (codeAt_reidx (pc + 55) hl8 (by omega)) (n := 3)
  have ⟨hcAdd1B, hl10⟩ := codeAt_split (codeAt_reidx (pc + 58) hl9 (by omega)) (n := 1)
  have ⟨hcSt6, hcJmpB⟩ := codeAt_split (codeAt_reidx (pc + 59) hl10 (by omega)) (n := 5)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', hsp'Lo, hsp'Hi, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_emitLoadAbs (pc := pc + 14) (addr := Ram.ARG0) (hlt _ (by decide)) hcLdA f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitStoreR0Abs (pc := pc + 17) (addr := Ram.STD_S6) (hlt _ (by decide)) hcStS6 f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_moviStoreR0 (pc := pc + 22) (addr := Ram.STD_S7) (hlt _ (by decide)) hcInit7 f3 st3 hpc3 trivial hrun3
  have hst1Arg : st1.mem Ram.ARG0 = st0.mem Ram.ARG0 := by
    rw [hm1, memWrite_ne (by unfold Ram.ARG0 Ram.CALL_STACK_BASE at *; omega), memWrite_ne (by decide)]
  have hm3 : st3.mem = memWrite st1.mem Ram.STD_S6 (GoldilocksExt5.embed (Goldilocks.ofNat dst)) := by
    rw [hq3]; dsimp only; rw [hq2]; dsimp only; rw [hst1Arg, hArgDst]
  have hm4_eq : st4.mem =
      memWrite (memWrite (memWrite (memWrite st0.mem
        Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
        sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
        Ram.STD_S6 (GoldilocksExt5.embed (Goldilocks.ofNat dst)))
        Ram.STD_S7 (GoldilocksExt5.embed (Goldilocks.ofNat 16)) := by
    rw [hq4]; dsimp only; rw [hm3, hm1, hr3]
  let FramePred : Nat → Prop := fun a =>
    a ≠ Ram.SP ∧ ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) ∧
    a ≠ Ram.STD_S6 ∧ a ≠ Ram.STD_S7 ∧ ¬ (dst ≤ a ∧ a < dst + 16)
  let Inv : VmState → Prop := fun st =>
    ∃ (done : Nat) (limbs : Nat → Nat),
      done ≤ 16 ∧
      (∀ i < done, limbs i < 2 ^ 32 ∧ (st.mem (dst + i)).c0 = Goldilocks.ofNat (limbs i)) ∧
      st.mem Ram.STD_S6 = GoldilocksExt5.embed (Goldilocks.ofNat (dst + done)) ∧
      st.mem Ram.STD_S7 = GoldilocksExt5.embed (Goldilocks.ofNat (16 - done)) ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (st.mem sp).c0 = Goldilocks.ofNat retPc ∧
      MemAgreeOn FramePred st0.mem st.mem
  let PostLoop : VmState → Prop := fun st =>
    ∃ d : Digest64,
      DigestLimbsAt st.mem dst d ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (st.mem sp).c0 = Goldilocks.ofNat retPc ∧
      MemAgreeOn FramePred st0.mem st.mem
  have hloopStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 28 → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        f' < f ∧ st.step < st'.step ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
        ((st'.pc = pc + 28 ∧ Inv st') ∨ (st'.pc = pc + 65 ∧ PostLoop st')) := by
    intro f st hpcL ⟨done, limbs, hdoneLe, hLimbs, hS6, hS7, hSP, hSpRet, hFr⟩ hrunL
    obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
      exec_emitLoadAbs (pc := pc + 28) (addr := Ram.STD_S7) (hlt _ (by decide)) hcLd7 f st hpcL trivial hrunL
    obtain ⟨fb, stb, hfb, hsb, hrunb, hbr⟩ :=
      exec_emitBeqImm_split (pc := pc + 31) (val := 0) (target := pc + 65)
        (by omega) hcBeq hpca hruna
    rcases hbr with ⟨hrem0, hstb⟩ | ⟨hremNe0, hstb⟩
    · -- `16 - done == 0`, so `done = 16`, jump to `donePc = pc + 65`!
      rw [hqa, hS7] at hrem0
      have h16 : 16 - done = 0 :=
        gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hrem0
      have hdone16 : done = 16 := by omega
      subst hdone16
      have hmb : stb.mem = st.mem := by rw [hstb, hqa]
      let f16 : Nat → Nat := fun i => if h : i < 16 then limbs i else 0
      have hf16 : ∀ i < 16, f16 i < 2 ^ 32 := fun i hi => by
        simp only [f16, hi, ↓reduceDIte]; exact (hLimbs i hi).1
      have hmem16 : ∀ i < 16, (stb.mem (dst + i)).c0 = Goldilocks.ofNat (f16 i) := fun i hi => by
        rw [hmb]; simp only [f16, hi, ↓reduceDIte]; exact (hLimbs i hi).2
      refine ⟨fb, stb, by omega, by omega, hrunb, Or.inr ⟨by rw [hstb], ?_⟩⟩
      exact ⟨digest64OfLimbs16 f16, digestLimbsAt_of_limbs16 hf16 hmem16,
        by rw [hmb]; exact hSP, by rw [hmb]; exact hSpRet, by rw [hmb]; exact hFr⟩
    · -- `done < 16`: read 1 witness scalar, assert `hi32 == 0`, store `lo32` at `dst + done`, loop!
      rw [hqa, hS7] at hremNe0
      have hdoneLt : done < 16 := by
        by_contra hge
        have h0 : 16 - done = 0 := by omega
        exact hremNe0 (by rw [h0]; rfl)
      obtain ⟨fc, stc, hfc, hsc, hpcc, hqc, hrunc⟩ :=
        exec_subi 1 (codeAt_head hcSub1B) fb stb (by rw [hstb]) trivial hrunb
      obtain ⟨fd, std, hfd, hsd, hpcd, hqd, hrund⟩ :=
        exec_emitStoreR0Abs (pc := pc + 36) (addr := Ram.STD_S7) (hlt _ (by decide)) hcSt7 fc stc hpcc trivial hrunc
      have hsub1 : (Goldilocks.ofNat (16 - done)).sub (Goldilocks.ofNat 1) =
          Goldilocks.ofNat (16 - (done + 1)) := by
        apply toZMod_injective
        rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
        have hEq : (16 - (done + 1)) + 1 = 16 - done := by omega
        rw [← hEq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hmd : std.mem = memWrite st.mem Ram.STD_S7
          (GoldilocksExt5.embed (Goldilocks.ofNat (16 - (done + 1)))) := by
        have hcr : stc.r0 = Goldilocks.ofNat (16 - (done + 1)) ∧ stc.mem = st.mem := by
          rw [hqc, hstb, hqa, hS7]; exact ⟨hsub1, rfl⟩
        rw [hqd, hcr.1, hcr.2]
      obtain ⟨fe, ste, hfe, hse, hpce, hqe, hrune⟩ :=
        exec_readWitScalar (codeAt_head hcWit4) fd std hpcd trivial hrund
      set wNat := (tape.witScalar std.step).toNat
      obtain ⟨ff, stf, hff, hsf, hpcf, hqf, hrunf⟩ :=
        exec_splitU64_u32 (codeAt_head (codeAt_tail hcWit4)) fe ste hpce trivial hrune
      obtain ⟨fg, stg, hfg, hsg, hpcg, hqg, hrung⟩ :=
        exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcWit4))) ff stf hpcf trivial hrunf
      obtain ⟨fh, sth, hfh, hsh, hpch, hqh, hrunh⟩ :=
        exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcWit4)))) fg stg hpcg trivial hrung
      have hsh_eq : sth.r0 = Goldilocks.ofNat (wNat / 2 ^ 32) ∧
          sth.r3 = Goldilocks.ofNat (wNat % 2 ^ 32) ∧ sth.mem = std.mem := by
        rw [hqh, hqg, hqf, hqe]; simp [VmState.setReg, VmState.getReg, wNat]
      obtain ⟨fi, sti, hfi, hsi, hpci, ⟨hhi0, hqi⟩, hruni⟩ :=
        exec_emitBneImmFail (pc := pc + 45) hf hcBne fh sth hpch trivial hrunh
      have hwLoLt : wNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      obtain ⟨fj, stj, hfj, hsj, hpcj, hqj, hrunj⟩ :=
        exec_emitLoadAbs (pc := pc + 48) (addr := Ram.STD_S6) (hlt _ (by decide)) hcLd6a fi sti hpci trivial hruni
      obtain ⟨fk, stk, hfk, hsk, hpck, hqk, hrunk⟩ :=
        exec_movFromR0 1 (by decide) (codeAt_head hcSt4) fj stj hpcj trivial hrunj
      obtain ⟨fl, stl, hfl, hsl, hpcl, hql, hrunl⟩ :=
        exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail hcSt4)) fk stk hpck trivial hrunk
      obtain ⟨fm, stm, hfm, hsm, hpcm, hqm, hrunm⟩ :=
        exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcSt4))) fl stl hpcl trivial hrunl
      have hsm_eq : stm.r1 = Goldilocks.ofNat (dst + done) ∧
          stm.e = GoldilocksExt5.embed (Goldilocks.ofNat (wNat % 2 ^ 32)) ∧
          stm.mem = std.mem := by
        have hsk_eq : stk.r1 = Goldilocks.ofNat (dst + done) ∧
            stk.r3 = Goldilocks.ofNat (wNat % 2 ^ 32) ∧ stk.mem = std.mem := by
          rw [hqk, hqj, hqi]
          simp [VmState.setReg, GoldilocksExt5.embed, hsh_eq.2.1, hsh_eq.2.2, hmd,
            memWrite_ne (show Ram.STD_S6 ≠ Ram.STD_S7 by decide), hS6]
        rw [hqm, hql]; simp [VmState.getReg, hsk_eq.1, hsk_eq.2.1, hsk_eq.2.2]
      obtain ⟨fn, stn, hfn, hsn, hpcn, ⟨_, hqn⟩, hrunn⟩ :=
        exec_storeMem (pc := pc + 54) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSt4))))
          fm stm (by clear * - hpcm; omega) trivial hrunm
      have hdstAdd0 : ((Goldilocks.ofNat (dst + done)).add (Goldilocks.ofNat 0)).toNat = dst + done := by
        rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by clear * - hdstOrd hdoneLt; omega)]
      have hmn : stn.mem = memWrite std.mem (dst + done)
          (GoldilocksExt5.embed (Goldilocks.ofNat (wNat % 2 ^ 32))) := by
        rw [hqn]; dsimp only; rw [hsm_eq.1, hsm_eq.2.1, hsm_eq.2.2, hdstAdd0]
      obtain ⟨fo, sto, hfo, hso, hpco, hqo, hruno⟩ :=
        exec_emitLoadAbs (pc := pc + 55) (addr := Ram.STD_S6) (hlt _ (by decide)) hcLd6b fn stn hpcn trivial hrunn
      obtain ⟨fp, stp, hfp, hsp', hpcp, hqp, hrunp⟩ :=
        exec_addi 1 (codeAt_head hcAdd1B) fo sto hpco trivial hruno
      have hDstNe6 : dst + done ≠ Ram.STD_S6 := fun heq => hdstDisj.2.1 ⟨by omega, by omega⟩
      have hDstNe7 : dst + done ≠ Ram.STD_S7 := fun heq => hdstDisj.2.2.1 ⟨by omega, by omega⟩
      have hDstNeSP : dst + done ≠ Ram.SP := fun heq => hdstDisj.1 ⟨by omega, by omega⟩
      have hDstNeSp : dst + done ≠ sp := fun heq =>
        hdstDisj.2.2.2 sp ⟨hspLo, by omega⟩ ⟨by omega, by omega⟩
      have hsp_eq : stp.r0 = Goldilocks.ofNat (dst + (done + 1)) ∧ stp.mem = stn.mem := by
        rw [hqp, hqo]; dsimp only
        refine ⟨?_, rfl⟩
        rw [hmn, memWrite_ne hDstNe6.symm, hmd, memWrite_ne (show Ram.STD_S6 ≠ Ram.STD_S7 by decide), hS6]
        dsimp only [GoldilocksExt5.embed]
        simpa [Nat.add_assoc] using gl_add_ofNat_eq (dst + done) 1
      obtain ⟨fq, stq, hfq, hsq, hpcq, hqq, hrunq⟩ :=
        exec_emitStoreR0Abs (pc := pc + 59) (addr := Ram.STD_S6) (hlt _ (by decide)) hcSt6 fp stp hpcp trivial hrunp
      have hpc28Ord : pc + 28 < Goldilocks.order :=
        Nat.lt_trans (Nat.add_lt_add_left (by decide : 28 < 75) pc) hpcOrd
      obtain ⟨fr, str, hfr, hsr, hpcr, hqr, hrunr⟩ :=
        exec_jmp (pc := pc + 64) (target := pc + 28) hpc28Ord
          (codeAt_head (codeAt_reidx (pc + 64) hcJmpB (by clear * -; omega)))
          fq stq (by clear * - hpcq; omega) trivial hrunq
      have hmr : str.mem = memWrite (memWrite (memWrite st.mem
          Ram.STD_S7 (GoldilocksExt5.embed (Goldilocks.ofNat (16 - (done + 1)))))
          (dst + done) (GoldilocksExt5.embed (Goldilocks.ofNat (wNat % 2 ^ 32))))
          Ram.STD_S6 (GoldilocksExt5.embed (Goldilocks.ofNat (dst + (done + 1)))) := by
        rw [hqr]; dsimp only; rw [hqq]; dsimp only; rw [hsp_eq.1, hsp_eq.2, hmn, hmd]
      let limbs' : Nat → Nat := fun i => if i = done then wNat % 2 ^ 32 else limbs i
      refine ⟨fr, str,
        by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfl hfm hfn hfo hfp hfq hfr; omega,
        by clear * - hsa hsb hsc hsd hse hsf hsg hsh hsi hsj hsk hsl hsm hsn hso hsp' hsq hsr; omega,
        hrunr, Or.inl ⟨hpcr, ?_⟩⟩
      refine ⟨done + 1, limbs', by clear * - hdoneLt; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hid : i = done
        · subst hid
          refine ⟨by simp only [limbs', ↓reduceIte]; exact hwLoLt, ?_⟩
          rw [hmr, memWrite_ne hDstNe6, memWrite_same]
          simp only [limbs', ↓reduceIte]; rfl
        · have hiLt : i < done := by omega
          have hDiNe6 : dst + i ≠ Ram.STD_S6 := fun heq => hdstDisj.2.1 ⟨by omega, by omega⟩
          have hDiNe7 : dst + i ≠ Ram.STD_S7 := fun heq => hdstDisj.2.2.1 ⟨by omega, by omega⟩
          refine ⟨by simp only [limbs', hid, ↓reduceIte]; exact (hLimbs i hiLt).1, ?_⟩
          rw [hmr, memWrite_ne hDiNe6, memWrite_ne (by omega), memWrite_ne hDiNe7]
          simp only [limbs', hid, ↓reduceIte]; exact (hLimbs i hiLt).2
      · rw [hmr, memWrite_same]
      · rw [hmr, memWrite_ne (by decide), memWrite_ne hDstNe7.symm, memWrite_same]
      · rw [hmr, memWrite_ne (by decide), memWrite_ne hDstNeSP.symm, memWrite_ne (by decide), hSP]
      · rw [hmr, memWrite_ne (by unfold Ram.STD_S6 Ram.CALL_STACK_BASE at *; omega),
            memWrite_ne hDstNeSp.symm,
            memWrite_ne (by unfold Ram.STD_S7 Ram.CALL_STACK_BASE at *; omega), hSpRet]
      · intro a ha
        have haNeD : a ≠ dst + done := fun heq => ha.2.2.2.2 ⟨by omega, by omega⟩
        rw [hmr, memWrite_ne ha.2.2.1, memWrite_ne haNeD, memWrite_ne ha.2.2.2.1, hFr a ha]
  have hInv4 : Inv st4 := by
    refine ⟨0, fun _ => 0, by decide, fun i hi => by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm4_eq, memWrite_ne (by decide), memWrite_same]; simp
    · rw [hm4_eq, memWrite_same]
    · rw [hm4_eq, memWrite_ne (by decide), memWrite_ne (by decide),
          memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
    · rw [hm4_eq, memWrite_ne (by unfold Ram.STD_S7 Ram.CALL_STACK_BASE at *; omega),
          memWrite_ne (by unfold Ram.STD_S6 Ram.CALL_STACK_BASE at *; omega), memWrite_same]; rfl
    · intro a ha
      have haNeSp : a ≠ sp := fun heq => ha.2.1 ⟨by omega, by omega⟩
      rw [hm4_eq, memWrite_ne ha.2.2.2.1, memWrite_ne ha.2.2.1, memWrite_ne haNeSp, memWrite_ne ha.1]
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨d, hDig, hSP5, hSpRet5, hFr5⟩, hrun5⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 28) (pcExit := pc + 65) Inv (fun _ st => PostLoop st)
      (fun f st hpcL hI hrunL => by
        obtain ⟨f', st', hf', hs', hrun', hcase⟩ := hloopStep f st hpcL hI hrunL
        rcases hcase with ⟨hpc', hI'⟩ | ⟨hpc', hP'⟩
        · exact Or.inr ⟨f', st', hf', hs', hpc', hI', fun _ h => h, hrun'⟩
        · exact Or.inl ⟨f', st', Nat.le_of_lt hf', Nat.le_of_lt hs', hpc', hP', hrun'⟩)
      f4 st4 hpc4 hInv4 hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨sp2, hsp2Ord, hsp2, hm6⟩, hrun6⟩ :=
    exec_emitPopRaAndRet (pc := pc + 65) (retPc := retPc) hret hcPop f5 st5 hpc5
      ⟨sp, hSP5, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hSpRet5,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun5
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP5)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  refine ⟨f6, st6, by omega, by omega, hpc6, ⟨d, ?_, ?_, ?_⟩, hrun6⟩
  · intro w hw
    have h0Ne : dst + 2 * w ≠ Ram.SP := fun heq => hdstDisj.1 ⟨by omega, by omega⟩
    have h1Ne : dst + 2 * w + 1 ≠ Ram.SP := fun heq => hdstDisj.1 ⟨by omega, by omega⟩
    rw [hm6, memWrite_ne h0Ne, memWrite_ne h1Ne]
    exact hDig w hw
  · rw [hm6, memWrite_same, hsp]
  · intro a ha; rw [hm6, memWrite_ne ha.1, hFr5 a ha]

/-- **Certified `sub_ext5_inv`:**
ANY accepting call to `sub_ext5_inv` (with `r3 = retPc` and `mem[CONST_ONE] = embed(1)`)
proves `st0.e ≠ 0` and writes `RET0 = st0.e.inv`, preserving RAM outside `{S0, RET0}` and `r3`! -/
theorem exec_subExt5Inv {pc failPc retPc : Nat}
    (hf : FailTrap prog failPc) (hret : retPc < Goldilocks.order)
    (hcode : CodeAt prog pc (emitSubExt5Inv failPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.CONST_ONE = GoldilocksExt5.one)
      (fun st0 st1 =>
        st0.e ≠ GoldilocksExt5.zero ∧
        (st1.mem Ram.RET0).mul st0.e = GoldilocksExt5.one ∧
        st1.mem Ram.RET0 = st0.e.inv ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => a ≠ StdRam.S0 ∧ a ≠ Ram.RET0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hOne⟩ hrun0
  have hS0 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat StdRam.S0)).toNat = StdRam.S0 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hRet0 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.RET0)).toNat = Ram.RET0 :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hC1 : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.CONST_ONE)).toNat = Ram.CONST_ONE :=
    zero_add_addr_toNat (by rw [gl_order_val]; decide)
  have hcodeR : CodeAt prog pc (emitSetReg 1 0 ++
      ([insStoreMem StdRam.S0, insReadWitExt5, insStoreMem Ram.RET0,
        insExt5MulMem StdRam.S0, insExt5SubMem Ram.CONST_ONE] ++
      (emitAssertExt5Zero failPc ++ [insRet]))) := by
    simpa only [emitSubExt5Inv, List.append_assoc] using hcode
  have ⟨hcSet, hr1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcMid5, hr2⟩ := codeAt_split hr1 (n := 5)
  have ⟨hcAz, hcRetB⟩ := codeAt_split (codeAt_reidx (pc + 7) hr2 (by omega)) (n := 12)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSet fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_storeMem (codeAt_head hcMid5) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_readWitExt5 (codeAt_head (codeAt_tail hcMid5)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ :=
    exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcMid5))) f3 st3 hpc3 trivial hrun3
  set w := tape.witExt5 st2.step
  have hs4_eq : st4.r1 = Goldilocks.ofNat 0 ∧ st4.e = w ∧ st4.r3 = st0.r3 ∧
      st4.mem = memWrite (memWrite st0.mem StdRam.S0 st0.e) Ram.RET0 w := by
    rw [hq4, hq3, hq2, hq1]; simp [VmState.setReg, hS0, hRet0]
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ :=
    exec_ext5MulMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMid5)))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ :=
    exec_ext5SubMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid5))))) f5 st5 hpc5 trivial hrun5
  have hs6_eq : st6.e = (w.mul st0.e).sub GoldilocksExt5.one ∧
      st6.mem = st4.mem ∧ st6.r3 = st0.r3 := by
    have hms0 : st4.mem StdRam.S0 = st0.e := by
      rw [hs4_eq.2.2.2, memWrite_ne (by decide), memWrite_same]
    have hmc1 : st4.mem Ram.CONST_ONE = GoldilocksExt5.one := by
      rw [hs4_eq.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hOne]
    rw [hq6, hq5]
    simp [hs4_eq.1, hs4_eq.2.1, hs4_eq.2.2.1, hS0, hC1, hms0, hmc1]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨he0, hm7, _, hr37⟩, hrun7⟩ :=
    exec_emitAssertExt5Zero (pc := pc + 7) hf hcAz f6 st6 (by omega) trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_ret hret (codeAt_head (codeAt_reidx (pc + 19) hcRetB (by omega))) f7 st7 hpc7
      (by dsimp only; rw [hr37, hs6_eq.2.2, hr3]) hrun7
  rw [hs6_eq.1] at he0
  have hmul1 : w.mul st0.e = GoldilocksExt5.one := by
    apply toModel_injective
    have hm := congrArg GoldilocksExt5.toModel he0
    rw [ext5_toModel_sub, ext5_toModel_zero, ext5_toModel_one] at hm
    rw [ext5_toModel_one]
    exact sub_eq_zero.mp hm
  have hne0 : st0.e ≠ GoldilocksExt5.zero := by
    intro hz
    have hm := congrArg GoldilocksExt5.toModel hmul1
    rw [ext5_toModel_mul, hz, ext5_toModel_zero, mul_zero, ext5_toModel_one] at hm
    exact zero_ne_one hm
  have hinvEq : w = st0.e.inv := by
    apply toModel_injective
    have hm := congrArg GoldilocksExt5.toModel hmul1
    rw [ext5_toModel_mul, ext5_toModel_one] at hm
    have hinvM : st0.e.inv.toModel = (st0.e.toModel)⁻¹ := GoldilocksExt5.toModel_inv st0.e
    rw [hinvM]
    exact eq_inv_of_mul_eq_one_left hm
  refine ⟨f8, st8, by omega, by omega, hpc8, ?_, hrun8⟩
  have hm8 : st8.mem = memWrite (memWrite st0.mem StdRam.S0 st0.e) Ram.RET0 w := by
    rw [hq8, hm7, hs6_eq.2.1, hs4_eq.2.2.2]
  have hret8 : st8.mem Ram.RET0 = w := by rw [hm8, memWrite_same]
  refine ⟨hne0, by rw [hret8]; exact hmul1, by rw [hret8]; exact hinvEq,
    by rw [hq8, hr37, hs6_eq.2.2], ?_⟩
  intro a ⟨haS0, haR0⟩
  rw [hm8, memWrite_ne haR0, memWrite_ne haS0]

end SubSpecs

end Cryptix.CertiWHIR.Exec.Hop3Rom
