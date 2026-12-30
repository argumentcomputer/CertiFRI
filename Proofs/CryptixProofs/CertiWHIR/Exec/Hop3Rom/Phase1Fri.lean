import CryptixProofs.CertiWHIR.Exec.Hop3Rom.ArithSubs

/-!
# `Hop 3` Startup Tables (`init_roots`, `init_pow2`) & Phase 1 FRI / `CDHZ25` Floor Certification

Machine-level `ExecLeadsP` / `ExecLeadsS` Hoare-logic proofs for the exact `PROG_VERIFY_BATCH_V7`
startup constants, 33-entry Goldilocks two-adic root & power-of-2 tables, public statement reader,
and Phase 1 FRI parameter decoder + strict `CDHZ25` 128-bit PQ floor (`pc = 0..232`, `479..1160`):

1. `emitInitConsts` (`19` instrs, `59..78`): initializes `constX`, `constInv7 = 7⁻¹`, `constNegInv2 = -(2⁻¹)`.
2. `emitInitRoots` (`76` instrs, `78..154`): populates `twoAdicRoots[0..=32]` = `Goldilocks.twoAdicGenerator k`
   and `invTwoAdicRoots[0..=32]` = `(Goldilocks.twoAdicGenerator k).inv` by repeated squaring from `k = 32`.
3. `emitInitPow2` (`78` instrs, `154..232`): populates `pow2U64[0..=32]` = `2^k` and
   `invPow2[0..=32]` = `(2^k)⁻¹` in Goldilocks.
4. `emitPhase1FriParams` (`289` instrs, `871..1160`): decodes `(lb, lfp, mla, nq, cpow, qpow)`
   from `wit_s`, computes `pLogFinH = lfp + lb ≤ 32` and `pFinPolyLen = 2^lfp ≤ 256`, and
   unconditionally certifies **`meetsCdhz25FloorHop3 0 fri = true`**!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Goldilocks Two-Adic Root & Power-of-2 Algebraic Identities -/

/-- Exact generator `7⁻¹` in Goldilocks. -/
def inv7Gl : Goldilocks := Goldilocks.generator.inv

/-- Exact `-2⁻¹` in Goldilocks. -/
def negInv2Gl : Goldilocks := (Goldilocks.ofNat inv2U64).neg

/-- Exact `ω_32 = Goldilocks.twoAdicGenerator 32` and its inverse `ω_32⁻¹`. -/
def omega32Gl : Goldilocks := Goldilocks.twoAdicGenerator 32
def invOmega32Gl : Goldilocks := omega32Gl.inv

theorem inv7Gl_mul_seven : inv7Gl.mul Goldilocks.generator = Goldilocks.one := by
  apply toZMod_injective
  rw [gl_toZMod_mul, inv7Gl, gl_toZMod_inv, gl_toZMod_one]
  exact inv_mul_cancel₀ (fun h => absurd ((toZMod_eq_zero_iff _).mp h) (by decide))

theorem twoAdicGenerator_sq (k : Nat) (hk : k < 32) :
    (Goldilocks.twoAdicGenerator (k + 1)).mul (Goldilocks.twoAdicGenerator (k + 1)) =
      Goldilocks.twoAdicGenerator k := by
  match k with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | 12 => decide | 13 => decide | 14 => decide | 15 => decide
  | 16 => decide | 17 => decide | 18 => decide | 19 => decide
  | 20 => decide | 21 => decide | 22 => decide | 23 => decide
  | 24 => decide | 25 => decide | 26 => decide | 27 => decide
  | 28 => decide | 29 => decide | 30 => decide | 31 => decide
  | n + 32 => omega

theorem twoAdicGenerator_inv_mul (k : Nat) (hk : k ≤ 32) :
    (Goldilocks.twoAdicGenerator k).inv.mul (Goldilocks.twoAdicGenerator k) = Goldilocks.one := by
  have hne : Goldilocks.twoAdicGenerator k ≠ Goldilocks.zero := by
    match k with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
    | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | 16 => decide | 17 => decide | 18 => decide | 19 => decide
    | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide
    | 28 => decide | 29 => decide | 30 => decide | 31 => decide
    | 32 => decide | n + 33 => omega
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_inv, gl_toZMod_one]
  exact inv_mul_cancel₀ (fun h => hne ((toZMod_eq_zero_iff _).mp h))

theorem twoAdicGenerator_inv_sq (k : Nat) (hk : k < 32) :
    (Goldilocks.twoAdicGenerator (k + 1)).inv.mul (Goldilocks.twoAdicGenerator (k + 1)).inv =
      (Goldilocks.twoAdicGenerator k).inv := by
  have h1 := congrArg Goldilocks.toZMod (twoAdicGenerator_inv_mul (k + 1) (by omega))
  have h2 := congrArg Goldilocks.toZMod (twoAdicGenerator_inv_mul k (by omega))
  have hsq := congrArg Goldilocks.toZMod (twoAdicGenerator_sq k hk)
  apply toZMod_injective
  simp only [gl_toZMod_mul, gl_toZMod_one] at h1 h2 hsq ⊢
  have hne : Goldilocks.toZMod (Goldilocks.twoAdicGenerator k) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h2; exact zero_ne_one h2
  apply mul_right_cancel₀ hne
  rw [h2, ← hsq]
  calc
    (Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1)).inv *
      Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1)).inv) *
      (Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1)) *
      Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1)))
      = (Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1)).inv *
          Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1))) *
        (Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1)).inv *
          Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1))) := by ring
    _ = 1 * 1 := by rw [h1]
    _ = 1 := one_mul 1

theorem glPow_inv2_mul_pow2 (k : Nat) :
    (glPow (Goldilocks.ofNat inv2U64) k).mul (Goldilocks.ofNat (2 ^ k)) = Goldilocks.one := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [glPow_succ, Nat.pow_succ, ← gl_mul_ofNat_eq]
    have h1 := congrArg Goldilocks.toZMod ih
    have h2 := congrArg Goldilocks.toZMod inv2U64_mul_two
    apply toZMod_injective
    simp only [gl_toZMod_mul, gl_toZMod_one] at h1 h2 ⊢
    calc
      (Goldilocks.toZMod (glPow (Goldilocks.ofNat inv2U64) k) * Goldilocks.toZMod (Goldilocks.ofNat inv2U64)) *
        (Goldilocks.toZMod (Goldilocks.ofNat (2 ^ k)) * Goldilocks.toZMod (Goldilocks.ofNat 2))
        = (Goldilocks.toZMod (glPow (Goldilocks.ofNat inv2U64) k) * Goldilocks.toZMod (Goldilocks.ofNat (2 ^ k))) *
          (Goldilocks.toZMod (Goldilocks.ofNat inv2U64) * Goldilocks.toZMod (Goldilocks.ofNat 2)) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1

/-! ## 2. Exact Instruction Emitters (`59..232` & `871..1160`) -/

/-- Exact `hop3_v7_aggr_air::build_prog_verify_batch_v7` fixed constants (`19` instrs, `59..78`). -/
def emitInitConsts : List VmInstr :=
  [insMoviNat 1, insExt5FromR0, insMoviNat 0, insExt5MulXAddR0] ++
  emitStoreAbs Hop3ProdRam.constX ++
  [insMovi inv7Gl] ++ emitStoreR0Abs Hop3ProdRam.constInv7 ++
  [insMovi negInv2Gl] ++ emitStoreR0Abs Hop3ProdRam.constNegInv2

@[simp] theorem emitInitConsts_length : emitInitConsts.length = 19 := by
  simp [emitInitConsts]

/-- Exact `init_roots` table builder (`76` instrs, `78..154`, loop at `entryPc + 18`, exit at `entryPc + 76`). -/
def emitInitRoots (entryPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 18
  let donePc := entryPc + 76
  [insMovi omega32Gl] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
  [insMovi invOmega32Gl] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
  [insMoviNat 33] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
  -- `loopPc` (`entryPc + 18`):
  emitLoadAbs (Hop3ProdRam.t 2) ++
  emitBeqImm 0 donePc ++
  [insSubi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
  emitStoreR0IdxFrom Hop3ProdRam.twoAdicRoots (Hop3ProdRam.t 2) (Hop3ProdRam.t 0) ++
  emitStoreR0IdxFrom Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 2) (Hop3ProdRam.t 1) ++
  emitLoadAbs (Hop3ProdRam.t 0) ++ [insMovFromR0 2, insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
  emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2, insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
  [insJmp loopPc]

@[simp] theorem emitInitRoots_length (e : Nat) : (emitInitRoots e).length = 76 := by
  simp [emitInitRoots, emitStoreR0IdxFrom]

/-- Exact `init_pow2` table builder (`78` instrs, `154..232`, loop at `entryPc + 17`, exit at `entryPc + 78`). -/
def emitInitPow2 (entryPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 17
  let donePc := entryPc + 78
  [insMoviNat 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
  emitStoreR0Abs (Hop3ProdRam.t 1) ++
  [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
  -- `loopPc` (`entryPc + 17`):
  emitLoadAbs (Hop3ProdRam.t 2) ++
  emitBeqImm 33 donePc ++
  emitStoreR0IdxFrom Hop3ProdRam.pow2U64 (Hop3ProdRam.t 2) (Hop3ProdRam.t 0) ++
  emitStoreR0IdxFrom Hop3ProdRam.invPow2 (Hop3ProdRam.t 2) (Hop3ProdRam.t 1) ++
  emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
  emitSetReg 2 inv2U64 ++ emitLoadAbs (Hop3ProdRam.t 1) ++ [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
  emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
  [insJmp loopPc]

@[simp] theorem emitInitPow2_length (e : Nat) : (emitInitPow2 e).length = 78 := by
  simp [emitInitPow2, emitStoreR0IdxFrom]

/-- Exact `hop3_v7_aggr_air::emit_phase1_system_vk` strict `CDHZ25` floor branch (`94` instrs,
`entryPc + 195 .. entryPc + 289`). -/
def emitPhase1Cdhz25 (entryPc subAssertPc failPc : Nat) : List VmInstr :=
  (emitLoadAbs Hop3ProdRam.pCpow ++ emitBneImmFail 0 failPc) ++
  (emitLoadAbs Hop3ProdRam.pQpow ++ emitBneImmFail 28 failPc) ++
  (emitLoadAbs Hop3ProdRam.pLfp ++ emitBneImmFail 8 failPc) ++
  (emitLoadAbs Hop3ProdRam.pLb ++ (emitBeqImm 3 (entryPc + 225) ++ (emitBeqImm 4 (entryPc + 254) ++ [insJmp failPc]))) ++
  -- `cdhzLb3` (`entryPc + 225`):
  (emitLoadAbs Hop3ProdRam.pMla ++ (emitBeqImm 3 (entryPc + 237) ++ (emitBeqImm 4 (entryPc + 237) ++ [insJmp failPc]))) ++
  -- `cdhzLb3Nq` (`entryPc + 237`):
  ([insMoviNat 187] ++ emitStoreR0Abs Ram.ARG0 ++ emitLoadAbs Hop3ProdRam.pNq ++ [insAddi 1] ++ emitStoreR0Abs Ram.ARG1 ++ [insJal subAssertPc]) ++
  [insJmp (entryPc + 289)] ++
  -- `cdhzLb4` (`entryPc + 254`):
  (emitLoadAbs Hop3ProdRam.pMla ++ (emitBeqImm 3 (entryPc + 266) ++ (emitBeqImm 4 (entryPc + 273) ++ [insJmp failPc]))) ++
  -- `cdhzLb4M3` (`entryPc + 266`):
  (emitLoadAbs Hop3ProdRam.pNq ++ emitBeqImm 136 (entryPc + 289)) ++
  -- `cdhzLb4M4` (`entryPc + 273`):
  ([insMoviNat 142] ++ emitStoreR0Abs Ram.ARG0 ++ emitLoadAbs Hop3ProdRam.pNq ++ [insAddi 1] ++ emitStoreR0Abs Ram.ARG1 ++ [insJal subAssertPc])

@[simp] theorem emitPhase1Cdhz25_length (e s f : Nat) :
    (emitPhase1Cdhz25 e s f).length = 94 := by
  simp only [emitPhase1Cdhz25, List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitLoadAbs_len, emitBeqImm_len, emitBneImmFail_len]

/-- Exact `hop3_v7_aggr_air::emit_phase1_system_vk` FRI parameter decoding + strict `CDHZ25` floor
(`289` instrs, `871..1160`, `cdhz_lb3 = entryPc + 225`, `cdhz_ok = entryPc + 289`). -/
def emitPhase1FriParams (entryPc subAssertPc failPc : Nat) : List VmInstr :=
  -- `p_lb` (`28`): `1 <= lb < 33`
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.pLb ++
   emitAssertLtImm subAssertPc Hop3ProdRam.pLb 33) ++
  (emitLoadAbs Hop3ProdRam.pLb ++ emitBeqImm 0 failPc) ++
  -- `p_lfp` (`21`): `lfp < 17`
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.pLfp ++
   emitAssertLtImm subAssertPc Hop3ProdRam.pLfp 17) ++
  -- `p_log_fin_h = lfp + lb <= 32` (`28`)
  (emitLoadAbs Hop3ProdRam.pLb ++ [insMovFromR0 2] ++ emitLoadAbs Hop3ProdRam.pLfp ++
   [insAddR 2] ++ emitStoreR0Abs Hop3ProdRam.pLogFinH ++
   emitAssertLeImm subAssertPc Hop3ProdRam.pLogFinH 32) ++
  -- `p_fin_poly_len = pow2_u64[lfp] <= 256` (`26`)
  (emitLoadIdx Hop3ProdRam.pow2U64 Hop3ProdRam.pLfp ++
   emitStoreR0Abs Hop3ProdRam.pFinPolyLen ++
   emitAssertLeImm subAssertPc Hop3ProdRam.pFinPolyLen Hop3ProdRam.maxFinalPoly) ++
  -- `p_mla` (`25`): `1 <= mla <= 4`
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.pMla ++
   emitBeqImm 0 failPc ++ emitAssertLeImm subAssertPc Hop3ProdRam.pMla 4) ++
  -- `p_nq` (`25`): `1 <= nq <= 200`
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.pNq ++
   emitBeqImm 0 failPc ++ emitAssertLeImm subAssertPc Hop3ProdRam.pNq Hop3ProdRam.maxQueries) ++
  -- `p_cpow` (`21`): `cpow <= 32`
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.pCpow ++
   emitAssertLeImm subAssertPc Hop3ProdRam.pCpow 32) ++
  -- `p_qpow` (`21`): `qpow <= 32`
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.pQpow ++
   emitAssertLeImm subAssertPc Hop3ProdRam.pQpow 32) ++
  -- Strict `CDHZ25` floor (`94` instrs, `entryPc + 195 .. entryPc + 289`):
  emitPhase1Cdhz25 entryPc subAssertPc failPc

@[simp] theorem emitPhase1FriParams_length (e s f : Nat) :
    (emitPhase1FriParams e s f).length = 289 := by
  simp only [emitPhase1FriParams, emitPhase1Cdhz25_length, List.length_append, List.length_cons,
    List.length_nil, emitStoreR0Abs_len, emitLoadAbs_len, emitAssertLtImm_length,
    emitAssertLeImm_length, emitBeqImm_len, emitLoadIdx]

/-! ## 3. Certified Startup & Table-Invariant Hoare Triples -/

/-- Exact RAM invariant for the 33-entry startup tables (`twoAdicRoots`, `invTwoAdicRoots`,
`pow2U64`, `invPow2`) and algebraic constants (`constX`, `constInv7`, `constNegInv2`). -/
def Hop3TablesInv (mem : Nat → GoldilocksExt5) : Prop :=
  mem Hop3ProdRam.constX = ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
  mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl ∧
  mem Hop3ProdRam.constNegInv2 = GoldilocksExt5.embed negInv2Gl ∧
  (∀ k ≤ 32, mem (Hop3ProdRam.twoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k)) ∧
  (∀ k ≤ 32, mem (Hop3ProdRam.invTwoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv) ∧
  (∀ k ≤ 32, mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))) ∧
  (∀ k ≤ 32, mem (Hop3ProdRam.invPow2 + k) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) k))

/-- Exact RAM invariant for decoded Phase 1 FRI parameters (`pLb..pFinPolyLen`). -/
def Hop3FriRamInv (mem : Nat → GoldilocksExt5) (fri : FriParams) : Prop :=
  mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat fri.logBlowup) ∧
  mem Hop3ProdRam.pLfp = GoldilocksExt5.embed (Goldilocks.ofNat fri.logFinalPolyLen) ∧
  mem Hop3ProdRam.pMla = GoldilocksExt5.embed (Goldilocks.ofNat fri.maxLogArity) ∧
  mem Hop3ProdRam.pNq = GoldilocksExt5.embed (Goldilocks.ofNat fri.numQueries) ∧
  mem Hop3ProdRam.pCpow = GoldilocksExt5.embed (Goldilocks.ofNat fri.commitPowBits) ∧
  mem Hop3ProdRam.pQpow = GoldilocksExt5.embed (Goldilocks.ofNat fri.queryPowBits) ∧
  mem Hop3ProdRam.pLogFinH = GoldilocksExt5.embed (Goldilocks.ofNat (fri.logFinalPolyLen + fri.logBlowup)) ∧
  mem Hop3ProdRam.pFinPolyLen = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ fri.logFinalPolyLen)) ∧
  1 ≤ fri.logBlowup ∧ fri.logBlowup ≤ 32 ∧
  fri.logFinalPolyLen ≤ 16 ∧
  fri.logFinalPolyLen + fri.logBlowup ≤ 32 ∧
  2 ^ fri.logFinalPolyLen ≤ Hop3ProdRam.maxFinalPoly ∧
  1 ≤ fri.maxLogArity ∧ fri.maxLogArity ≤ 4 ∧
  1 ≤ fri.numQueries ∧ fri.numQueries ≤ Hop3ProdRam.maxQueries ∧
  fri.commitPowBits ≤ 32 ∧ fri.queryPowBits ≤ 32 ∧
  meetsCdhz25FloorHop3 0 fri = true

section Phase1FriProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem gl_lt_order_of_lt_40000 {n : Nat} (h : n < 40000) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem codeAt_peel_f {base : Nat} {xs ys : List VmInstr} {nx ny : Nat}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

/-- **Certified `emitInitConsts` (`19` instrs, `59..78`):**
Stores `X`, `7⁻¹`, and `-2⁻¹` into `constX`, `constInv7`, `constNegInv2`. -/
theorem exec_emitInitConsts {pc : Nat}
    (hcode : CodeAt prog pc emitInitConsts) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 19) (fun _ => True)
      (fun st0 st1 =>
        st1.mem Hop3ProdRam.constX =
          ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
        st1.mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl ∧
        st1.mem Hop3ProdRam.constNegInv2 = GoldilocksExt5.embed negInv2Gl ∧
        MemAgreeOn (fun a => a ≠ Hop3ProdRam.constX ∧ a ≠ Hop3ProdRam.constInv7 ∧
          a ≠ Hop3ProdRam.constNegInv2) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hcodeR : CodeAt prog pc (([insMoviNat 1, insExt5FromR0, insMoviNat 0, insExt5MulXAddR0] ++
      emitStoreAbs Hop3ProdRam.constX) ++
      (([insMovi inv7Gl] ++ emitStoreR0Abs Hop3ProdRam.constInv7) ++
       ([insMovi negInv2Gl] ++ emitStoreR0Abs Hop3ProdRam.constNegInv2))) := by
    simpa only [emitInitConsts, List.append_assoc] using hcode
  have ⟨hcA, hcBC⟩ := codeAt_split hcodeR (n := 7) (by simp)
  have ⟨hcA4, hcStX⟩ := codeAt_split hcA (n := 4) (by simp)
  have ⟨hcB, hcC⟩ := codeAt_split hcBC (n := 6) (by simp)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_moviNat 1 (codeAt_head hcA4) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcA4)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail hcA4))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA4)))) f3 st3 hpc3
      (by rw [hq3, hq2, hq1]; rfl) hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_emitStoreAbs (gl_lt_order_of_lt_40000 (by decide)) hcStX f4 st4 (by clear * - hpc4; omega) trivial hrun4
  have hst5 : st5.mem = memWrite st0.mem Hop3ProdRam.constX
      ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [hq5, hq4, hq3, hq2, hq1]; rfl
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movi inv7Gl (codeAt_head hcB) f5 st5 (by clear * - hpc5; omega) trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide))
      (codeAt_reidx (pc + 8) (codeAt_append_right hcB) (by simp))
      f6 st6 (by clear * - hpc6; omega) trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_movi negInv2Gl (codeAt_head hcC) f7 st7 (by clear * - hpc7; omega) trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide))
      (codeAt_reidx (pc + 14) (codeAt_append_right hcC) (by simp))
      f8 st8 (by clear * - hpc8; omega) trivial hrun8
  have hm9 : st9.mem = memWrite (memWrite (memWrite st0.mem
      Hop3ProdRam.constX ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
      Hop3ProdRam.constInv7 (GoldilocksExt5.embed inv7Gl))
      Hop3ProdRam.constNegInv2 (GoldilocksExt5.embed negInv2Gl) := by
    rw [hq9, hq8, hq7, hq6, hst5]
  refine ⟨f9, st9, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9; omega, by clear * - hpc9; omega,
    ⟨by rw [hm9, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
     by rw [hm9, memWrite_ne (by decide), memWrite_same],
     by rw [hm9, memWrite_same],
     fun a ⟨h1, h2, h3⟩ => by rw [hm9, memWrite_ne h3, memWrite_ne h2, memWrite_ne h1]⟩, hrun9⟩

/-- **Certified `emitInitRoots` (`76` instrs, `78..154`):**
Populates `twoAdicRoots[0..=32] = Goldilocks.twoAdicGenerator k` and
`invTwoAdicRoots[0..=32] = (Goldilocks.twoAdicGenerator k).inv`, clobbering ONLY
`twoAdicRoots[0..32]`, `invTwoAdicRoots[0..32]`, and `t[0..2]`. -/
theorem exec_emitInitRoots {pc : Nat}
    (hpcOrd : pc + 76 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitInitRoots pc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 76) (fun _ => True)
      (fun st0 st1 =>
        (∀ k ≤ 32, st1.mem (Hop3ProdRam.twoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k)) ∧
        (∀ k ≤ 32, st1.mem (Hop3ProdRam.invTwoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv) ∧
        MemAgreeOn (fun a =>
          ¬ (Hop3ProdRam.twoAdicRoots ≤ a ∧ a < Hop3ProdRam.twoAdicRoots + 33) ∧
          ¬ (Hop3ProdRam.invTwoAdicRoots ≤ a ∧ a < Hop3ProdRam.invTwoAdicRoots + 33) ∧
          a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hlen := emitInitRoots_length pc
  unfold emitInitRoots at hcode hlen; dsimp only at hcode hlen
  have ⟨p15, hcJmp, l15⟩ := codeAt_peel_f hcode hlen (nx := 75) (ny := 1) rfl
  have ⟨p14, hcStT1b, l14⟩ := codeAt_peel_f p15 l15 (nx := 70) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p13, hcMul1, l13⟩ := codeAt_peel_f p14 l14 (nx := 68) (ny := 2) rfl
  have ⟨p12, hcLdT1, l12⟩ := codeAt_peel_f p13 l13 (nx := 65) (ny := 3) (emitLoadAbs_len _)
  have ⟨p11, hcStT0b, l11⟩ := codeAt_peel_f p12 l12 (nx := 60) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p10, hcMul0, l10⟩ := codeAt_peel_f p11 l11 (nx := 58) (ny := 2) rfl
  have ⟨p9, hcLdT0, l9⟩ := codeAt_peel_f p10 l10 (nx := 55) (ny := 3) (emitLoadAbs_len _)
  have ⟨p8, hcStIR, l8⟩ := codeAt_peel_f p9 l9 (nx := 43) (ny := 12) (by simp [emitStoreR0IdxFrom])
  have ⟨p7, hcStR, l7⟩ := codeAt_peel_f p8 l8 (nx := 31) (ny := 12) (by simp [emitStoreR0IdxFrom])
  have ⟨p6, hcStT2b, l6⟩ := codeAt_peel_f p7 l7 (nx := 26) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p5, hcSub1, l5⟩ := codeAt_peel_f p6 l6 (nx := 25) (ny := 1) rfl
  have ⟨p4, hcBeq, l4⟩ := codeAt_peel_f p5 l5 (nx := 21) (ny := 4) (emitBeqImm_len _ _)
  have ⟨p3, hcLdT2, l3⟩ := codeAt_peel_f p4 l4 (nx := 18) (ny := 3) (emitLoadAbs_len _)
  have ⟨p2b, hcInit2S, l2b⟩ := codeAt_peel_f p3 l3 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p2, hcInit2M, l2⟩ := codeAt_peel_f p2b l2b (nx := 12) (ny := 1) rfl
  have ⟨p1b, hcInit1S, l1b⟩ := codeAt_peel_f p2 l2 (nx := 7) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p1, hcInit1M, l1⟩ := codeAt_peel_f p1b l1b (nx := 6) (ny := 1) rfl
  have ⟨hcInit0M, hcInit0S, _⟩ := codeAt_peel_f p1 l1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  clear hcode hlen p15 l15 p14 l14 p13 l13 p12 l12 p11 l11 p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2b l2b p2 l2 p1b l1b p1 l1
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_movi omega32Gl (codeAt_head hcInit0M) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcInit0S f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_movi invOmega32Gl (codeAt_head hcInit1M) f1 sta1 (by clear * - hpc1; omega) trivial hruna1
  obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hruna3⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcInit1S f2 sta2 (by clear * - hpc2; omega) trivial hruna2
  obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ := exec_moviNat 33 (codeAt_head hcInit2M) f3 sta3 (by clear * - hpc3; omega) trivial hruna3
  obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcInit2S f4 sta4 (by clear * - hpc4; omega) trivial hruna4
  have hma5 : sta5.mem = memWrite (memWrite (memWrite st0.mem
      (Hop3ProdRam.t 0) (GoldilocksExt5.embed omega32Gl))
      (Hop3ProdRam.t 1) (GoldilocksExt5.embed invOmega32Gl))
      (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat 33)) := by
    rw [hq5, hq4, hq3, hq2, hq1, hq0]
  let FramePred : Nat → Prop := fun a =>
    ¬ (Hop3ProdRam.twoAdicRoots ≤ a ∧ a < Hop3ProdRam.twoAdicRoots + 33) ∧
    ¬ (Hop3ProdRam.invTwoAdicRoots ≤ a ∧ a < Hop3ProdRam.invTwoAdicRoots + 33) ∧
    a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2
  let Inv : VmState → Prop := fun st =>
    ∃ rem : Nat, rem ≤ 33 ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat rem) ∧
      (rem > 0 → st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (rem - 1))) ∧
      (rem > 0 → st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (rem - 1)).inv) ∧
      (∀ k, rem ≤ k → k ≤ 32 → st.mem (Hop3ProdRam.twoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k)) ∧
      (∀ k, rem ≤ k → k ≤ 32 → st.mem (Hop3ProdRam.invTwoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv) ∧
      MemAgreeOn FramePred st0.mem st.mem
  let Post : VmState → Prop := fun st =>
    (∀ k ≤ 32, st.mem (Hop3ProdRam.twoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k)) ∧
    (∀ k ≤ 32, st.mem (Hop3ProdRam.invTwoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv) ∧
    MemAgreeOn FramePred st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 18 → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 76 ∧ Post st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 18 ∧ Inv st' ∧
        (∀ stEnd, Post stEnd → Post stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨rem, hremLe, hT2, hT0, hT1, hRs, hIRs, hFr⟩ hrunL
    obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ :=
      exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT2 f st hpcL trivial hrunL
    obtain ⟨fb1, stb1, hfb1, hsb1, hrunb1, hbr⟩ :=
      exec_emitBeqImm_split (pc := pc + 21) (val := 0) (target := pc + 76) hpcOrd hcBeq hpcb0 hrunb0
    rcases hbr with ⟨hrem0, hstb1⟩ | ⟨hremNe0, hstb1⟩
    · rw [hqb0, hT2] at hrem0
      have hr0 : rem = 0 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hrem0
      subst hr0
      have hmb1 : stb1.mem = st.mem := by rw [hstb1, hqb0]
      exact Or.inl ⟨fb1, stb1, by omega, by omega, by rw [hstb1],
        ⟨fun k hk => by rw [hmb1]; exact hRs k (Nat.zero_le k) hk,
         fun k hk => by rw [hmb1]; exact hIRs k (Nat.zero_le k) hk,
         fun a ha => by rw [hmb1, hFr a ha]⟩, hrunb1⟩
    · rw [hqb0, hT2] at hremNe0
      dsimp only [GoldilocksExt5.embed] at hremNe0
      change Goldilocks.ofNat rem ≠ Goldilocks.ofNat 0 at hremNe0
      have hremPos : rem > 0 := by
        by_contra h0
        have hEq : rem = 0 := by clear * - h0; omega
        exact hremNe0 (by rw [hEq])
      set k := rem - 1
      have hkLe : k ≤ 32 := by omega
      have hremEq : rem = k + 1 := by omega
      obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ :=
        exec_subi 1 (codeAt_head hcSub1) fb1 stb1 (by rw [hstb1]) trivial hrunb1
      obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ :=
        exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcStT2b fb2 stb2 (by clear * - hpcb2; omega) trivial hrunb2
      have hsubK : (Goldilocks.ofNat rem).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat k := by
        have hremO : rem < Goldilocks.order := gl_lt_order_of_lt_40000 (by omega)
        have h1O : 1 < Goldilocks.order := gl_lt_order_of_lt_40000 (by decide)
        have hkO : k < Goldilocks.order := gl_lt_order_of_lt_40000 (by omega)
        apply gl_eq_of_toNat_eq
        rw [gl_sub_toNat_of_le (by rw [gl_toNat_ofNat_of_lt hremO, gl_toNat_ofNat_of_lt h1O]; omega),
            gl_toNat_ofNat_of_lt hremO, gl_toNat_ofNat_of_lt h1O, gl_toNat_ofNat_of_lt hkO]
      have hmb3 : stb3.mem = memWrite st.mem (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat k)) := by
        rw [hqb3, hqb2, hstb1, hqb0, hT2]; simp only [GoldilocksExt5.embed, hsubK]
      have hkToNat : (stb3.mem (Hop3ProdRam.t 2)).c0.toNat = k := by
        rw [hmb3, memWrite_same]; exact gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by omega))
      obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨_, hmb4, _⟩, hrunb4⟩ :=
        exec_emitStoreR0IdxFrom (gl_lt_order_of_lt_40000 (by decide)) (gl_lt_order_of_lt_40000 (by decide))
          hcStR fb3 stb3 (by clear * - hpcb3; omega)
          (by dsimp only; rw [hkToNat]; exact gl_lt_order_of_lt_40000 (by unfold Hop3ProdRam.twoAdicRoots; omega)) hrunb3
      rw [hkToNat, show k + Hop3ProdRam.twoAdicRoots = Hop3ProdRam.twoAdicRoots + k by omega] at hmb4
      have hmb4' : stb4.mem = memWrite stb3.mem (Hop3ProdRam.twoAdicRoots + k)
          (GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k)) := by
        rw [hmb4, hmb3, memWrite_ne (by decide), hT0 hremPos]; rfl
      have hRNeT2 : Hop3ProdRam.twoAdicRoots + k ≠ Hop3ProdRam.t 2 := by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hRNeT1 : Hop3ProdRam.twoAdicRoots + k ≠ Hop3ProdRam.t 1 := by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hRNeT0 : Hop3ProdRam.twoAdicRoots + k ≠ Hop3ProdRam.t 0 := by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hIRNeT2 : Hop3ProdRam.invTwoAdicRoots + k ≠ Hop3ProdRam.t 2 := by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hIRNeT1 : Hop3ProdRam.invTwoAdicRoots + k ≠ Hop3ProdRam.t 1 := by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hIRNeT0 : Hop3ProdRam.invTwoAdicRoots + k ≠ Hop3ProdRam.t 0 := by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hkToNat4 : (stb4.mem (Hop3ProdRam.t 2)).c0.toNat = k := by rw [hmb4', memWrite_ne hRNeT2.symm, hkToNat]
      obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, ⟨_, hmb5, _⟩, hrunb5⟩ :=
        exec_emitStoreR0IdxFrom (gl_lt_order_of_lt_40000 (by decide)) (gl_lt_order_of_lt_40000 (by decide))
          hcStIR fb4 stb4 (by clear * - hpcb4; omega)
          (by dsimp only; rw [hkToNat4]; exact gl_lt_order_of_lt_40000 (by unfold Hop3ProdRam.invTwoAdicRoots; omega)) hrunb4
      rw [hkToNat4, show k + Hop3ProdRam.invTwoAdicRoots = Hop3ProdRam.invTwoAdicRoots + k by omega] at hmb5
      have hmb5' : stb5.mem = memWrite stb4.mem (Hop3ProdRam.invTwoAdicRoots + k)
          (GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv) := by
        rw [hmb5, hmb4', memWrite_ne hRNeT1.symm, hmb3, memWrite_ne (by decide), hT1 hremPos]; rfl
      -- Square `t[0]` and `t[1]`, then `jmp loopPc`:
      obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, hqb6, hrunb6⟩ :=
        exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT0 fb5 stb5 (by clear * - hpcb5; omega) trivial hrunb5
      obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, hqb7, hrunb7⟩ :=
        exec_movFromR0 2 (by decide) (codeAt_head hcMul0) fb6 stb6 hpcb6 trivial hrunb6
      obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8, hqb8, hrunb8⟩ :=
        exec_mulR 2 (by decide) (codeAt_head (codeAt_tail hcMul0)) fb7 stb7 hpcb7 trivial hrunb7
      obtain ⟨fb9, stb9, hfb9, hsb9, hpcb9, hqb9, hrunb9⟩ :=
        exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcStT0b fb8 stb8 (by clear * - hpcb8; omega) trivial hrunb8
      have hT0_5 : stb5.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k) := by
        rw [hmb5', memWrite_ne hIRNeT0.symm, hmb4', memWrite_ne hRNeT0.symm, hmb3, memWrite_ne (by decide), hT0 hremPos]
      have hmb9 : stb9.mem = memWrite stb5.mem (Hop3ProdRam.t 0)
          (GoldilocksExt5.embed ((Goldilocks.twoAdicGenerator k).mul (Goldilocks.twoAdicGenerator k))) := by
        rw [hqb9, hqb8, hqb7, hqb6]; simp only [VmState.setReg, VmState.getReg, hT0_5]; rfl
      obtain ⟨fb10, stb10, hfb10, hsb10, hpcb10, hqb10, hrunb10⟩ :=
        exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT1 fb9 stb9 (by clear * - hpcb9; omega) trivial hrunb9
      obtain ⟨fb11, stb11, hfb11, hsb11, hpcb11, hqb11, hrunb11⟩ :=
        exec_movFromR0 2 (by decide) (codeAt_head hcMul1) fb10 stb10 hpcb10 trivial hrunb10
      obtain ⟨fb12, stb12, hfb12, hsb12, hpcb12, hqb12, hrunb12⟩ :=
        exec_mulR 2 (by decide) (codeAt_head (codeAt_tail hcMul1)) fb11 stb11 hpcb11 trivial hrunb11
      obtain ⟨fb13, stb13, hfb13, hsb13, hpcb13, hqb13, hrunb13⟩ :=
        exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcStT1b fb12 stb12 (by clear * - hpcb12; omega) trivial hrunb12
      obtain ⟨fb14, stb14, hfb14, hsb14, hpcb14, hqb14, hrunb14⟩ :=
        exec_jmp (pc := pc + 75) (target := pc + 18) (by clear * - hpcOrd; omega)
          (codeAt_head hcJmp) fb13 stb13 (by clear * - hpcb13; omega) trivial hrunb13
      have hT1_9 : stb9.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv := by
        rw [hmb9, memWrite_ne (by decide), hmb5', memWrite_ne hIRNeT1.symm, hmb4', memWrite_ne hRNeT1.symm,
            hmb3, memWrite_ne (by decide), hT1 hremPos]
      have hmb14 : stb14.mem = memWrite stb9.mem (Hop3ProdRam.t 1)
          (GoldilocksExt5.embed ((Goldilocks.twoAdicGenerator k).inv.mul (Goldilocks.twoAdicGenerator k).inv)) := by
        rw [hqb14, hqb13, hqb12, hqb11, hqb10]; simp only [VmState.setReg, VmState.getReg, hT1_9]; rfl
      refine Or.inr ⟨fb14, stb14,
        by clear * - hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfb9 hfb10 hfb11 hfb12 hfb13 hfb14; omega,
        by clear * - hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsb10 hsb11 hsb12 hsb13 hsb14; omega,
        hpcb14, ⟨k, by omega,
          by rw [hmb14, memWrite_ne (by decide), hmb9, memWrite_ne (by decide), hmb5', memWrite_ne hIRNeT2.symm,
                 hmb4', memWrite_ne hRNeT2.symm, hmb3, memWrite_same],
          fun hkPos => by
            rw [hmb14, memWrite_ne (by decide), hmb9, memWrite_same]
            have h1 : (k - 1) + 1 = k := by omega
            have hsq := twoAdicGenerator_sq (k - 1) (by omega)
            rw [h1] at hsq; rw [hsq],
          fun hkPos => by
            rw [hmb14, memWrite_same]
            have h1 : (k - 1) + 1 = k := by omega
            have hsq := twoAdicGenerator_inv_sq (k - 1) (by omega)
            rw [h1] at hsq; rw [hsq],
          fun j hj1 hj2 => by
            rw [hmb14, memWrite_ne (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb9, memWrite_ne (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb5', memWrite_ne (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.invTwoAdicRoots; omega), hmb4']
            by_cases hjk : j = k
            · subst hjk; rw [memWrite_same]
            · rw [memWrite_ne (by omega), hmb3,
                  memWrite_ne (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
              exact hRs j (by omega) hj2,
          fun j hj1 hj2 => by
            rw [hmb14, memWrite_ne (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb9, memWrite_ne (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega), hmb5']
            by_cases hjk : j = k
            · subst hjk; rw [memWrite_same]
            · rw [memWrite_ne (by omega), hmb4',
                  memWrite_ne (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.invTwoAdicRoots; omega), hmb3,
                  memWrite_ne (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
              exact hIRs j (by omega) hj2,
          fun a ha => by
            rw [hmb14, memWrite_ne ha.2.2.2.1, hmb9, memWrite_ne ha.2.2.1,
                hmb5', memWrite_ne (fun h => ha.2.1 ⟨by omega, by omega⟩),
                hmb4', memWrite_ne (fun h => ha.1 ⟨by omega, by omega⟩),
                hmb3, memWrite_ne ha.2.2.2.2, hFr a ha]⟩,
        fun _ h => h, hrunb14⟩
  have hInv0 : Inv sta5 := by
    refine ⟨33, le_refl 33, by rw [hma5, memWrite_same],
      fun _ => by rw [hma5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]; rfl,
      fun _ => by rw [hma5, memWrite_ne (by decide), memWrite_same]; rfl,
      fun _ h1 h2 => by omega, fun _ h1 h2 => by omega,
      fun a ha => by rw [hma5, memWrite_ne ha.2.2.2.2, memWrite_ne ha.2.2.2.1, memWrite_ne ha.2.2.1]⟩
  obtain ⟨fE, stE, hfE, hsE, hpcE, hPost, hrunE⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 18) (pcExit := pc + 76) Inv (fun _ s => Post s) hStep f5 sta5
      (by clear * - hpc5; omega) hInv0 hruna5
  exact ⟨fE, stE, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hfE; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hsE; omega, hpcE, hPost, hrunE⟩

/-- **Certified `emitInitPow2` (`78` instrs, `154..232`):**
Populates `pow2U64[0..=32] = 2^k` and `invPow2[0..=32] = (2⁻¹)^k`, clobbering ONLY
`pow2U64[0..32]`, `invPow2[0..32]`, and `t[0..2]`. -/
theorem exec_emitInitPow2 {pc : Nat}
    (hpcOrd : pc + 78 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitInitPow2 pc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 78) (fun _ => True)
      (fun st0 st1 =>
        (∀ k ≤ 32, st1.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))) ∧
        (∀ k ≤ 32, st1.mem (Hop3ProdRam.invPow2 + k) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) k)) ∧
        MemAgreeOn (fun a =>
          ¬ (Hop3ProdRam.pow2U64 ≤ a ∧ a < Hop3ProdRam.pow2U64 + 33) ∧
          ¬ (Hop3ProdRam.invPow2 ≤ a ∧ a < Hop3ProdRam.invPow2 + 33) ∧
          a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hlen := emitInitPow2_length pc
  unfold emitInitPow2 at hcode hlen; dsimp only at hcode hlen
  have ⟨p15, hcJmp, l15⟩ := codeAt_peel_f hcode hlen (nx := 77) (ny := 1) rfl
  have ⟨p14, hcStT2b, l14⟩ := codeAt_peel_f p15 l15 (nx := 72) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p13, hcAdd1, l13⟩ := codeAt_peel_f p14 l14 (nx := 71) (ny := 1) rfl
  have ⟨p12, hcLdT2b, l12⟩ := codeAt_peel_f p13 l13 (nx := 68) (ny := 3) (emitLoadAbs_len _)
  have ⟨p11, hcStT1b, l11⟩ := codeAt_peel_f p12 l12 (nx := 63) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p10, hcMul1, l10⟩ := codeAt_peel_f p11 l11 (nx := 62) (ny := 1) rfl
  have ⟨p9, hcLdT1, l9⟩ := codeAt_peel_f p10 l10 (nx := 59) (ny := 3) (emitLoadAbs_len _)
  have ⟨p8, hcSet2, l8⟩ := codeAt_peel_f p9 l9 (nx := 57) (ny := 2) (emitSetReg_ne0_len (by decide))
  have ⟨p7, hcStT0b, l7⟩ := codeAt_peel_f p8 l8 (nx := 52) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcSc2, l6⟩ := codeAt_peel_f p7 l7 (nx := 51) (ny := 1) rfl
  have ⟨p5, hcLdT0, l5⟩ := codeAt_peel_f p6 l6 (nx := 48) (ny := 3) (emitLoadAbs_len _)
  have ⟨p4, hcStIP, l4⟩ := codeAt_peel_f p5 l5 (nx := 36) (ny := 12) (by simp [emitStoreR0IdxFrom])
  have ⟨p3, hcStP, l3⟩ := codeAt_peel_f p4 l4 (nx := 24) (ny := 12) (by simp [emitStoreR0IdxFrom])
  have ⟨p2, hcBeq, l2⟩ := codeAt_peel_f p3 l3 (nx := 20) (ny := 4) (emitBeqImm_len _ _)
  have ⟨p1, hcLdT2, l1⟩ := codeAt_peel_f p2 l2 (nx := 17) (ny := 3) (emitLoadAbs_len _)
  have ⟨p0b, hcInit2S, l0b⟩ := codeAt_peel_f p1 l1 (nx := 12) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p0, hcInit2M, l0⟩ := codeAt_peel_f p0b l0b (nx := 11) (ny := 1) rfl
  have ⟨p00, hcInit1, l00⟩ := codeAt_peel_f p0 l0 (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcInit0M, hcInit0S, _⟩ := codeAt_peel_f p00 l00 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  clear hcode hlen p15 l15 p14 l14 p13 l13 p12 l12 p11 l11 p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1 p0b l0b p0 l0 p00 l00
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_moviNat 1 (codeAt_head hcInit0M) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcInit0S f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcInit1 f1 sta1 (by clear * - hpc1; omega) trivial hruna1
  obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hruna3⟩ := exec_moviNat 0 (codeAt_head hcInit2M) f2 sta2 (by clear * - hpc2; omega) trivial hruna2
  obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcInit2S f3 sta3 (by clear * - hpc3; omega) trivial hruna3
  have hma4 : sta4.mem = memWrite (memWrite (memWrite st0.mem
      (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
      (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
      (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hq4, hq3, hq2, hq1, hq0]
  let FramePred : Nat → Prop := fun a =>
    ¬ (Hop3ProdRam.pow2U64 ≤ a ∧ a < Hop3ProdRam.pow2U64 + 33) ∧
    ¬ (Hop3ProdRam.invPow2 ≤ a ∧ a < Hop3ProdRam.invPow2 + 33) ∧
    a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2
  let Inv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ 33 ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) k) ∧
      (∀ j < k, st.mem (Hop3ProdRam.pow2U64 + j) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j))) ∧
      (∀ j < k, st.mem (Hop3ProdRam.invPow2 + j) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) j)) ∧
      MemAgreeOn FramePred st0.mem st.mem
  let Post : VmState → Prop := fun st =>
    (∀ j ≤ 32, st.mem (Hop3ProdRam.pow2U64 + j) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j))) ∧
    (∀ j ≤ 32, st.mem (Hop3ProdRam.invPow2 + j) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) j)) ∧
    MemAgreeOn FramePred st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 17 → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 78 ∧ Post st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 17 ∧ Inv st' ∧
        (∀ stEnd, Post stEnd → Post stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨k, hkLe, hT2, hT0, hT1, hPs, hIPs, hFr⟩ hrunL
    obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ :=
      exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT2 f st hpcL trivial hrunL
    obtain ⟨fb1, stb1, hfb1, hsb1, hrunb1, hbr⟩ :=
      exec_emitBeqImm_split (pc := pc + 20) (val := 33) (target := pc + 78) hpcOrd hcBeq hpcb0 hrunb0
    rcases hbr with ⟨hk33, hstb1⟩ | ⟨hkNe33, hstb1⟩
    · rw [hqb0, hT2] at hk33
      have h33 : k = 33 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hk33
      subst h33
      have hmb1 : stb1.mem = st.mem := by rw [hstb1, hqb0]
      exact Or.inl ⟨fb1, stb1, by omega, by omega, by rw [hstb1],
        ⟨fun j hj => by rw [hmb1]; exact hPs j (by omega),
         fun j hj => by rw [hmb1]; exact hIPs j (by omega),
         fun a ha => by rw [hmb1, hFr a ha]⟩, hrunb1⟩
    · rw [hqb0, hT2] at hkNe33
      change Goldilocks.ofNat k ≠ Goldilocks.ofNat 33 at hkNe33
      have hkLt : k < 33 := by
        by_contra hge
        have hEq : k = 33 := by clear * - hkLe hge; omega
        exact hkNe33 (by rw [hEq])
      have hmb1 : stb1.mem = st.mem := by rw [hstb1, hqb0]
      have hkToNat : (stb1.mem (Hop3ProdRam.t 2)).c0.toNat = k := by
        rw [hmb1, hT2]; exact gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by omega))
      obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, ⟨_, hmb2, _⟩, hrunb2⟩ :=
        exec_emitStoreR0IdxFrom (gl_lt_order_of_lt_40000 (by decide)) (gl_lt_order_of_lt_40000 (by decide))
          hcStP fb1 stb1 (by rw [hstb1])
          (by dsimp only; rw [hkToNat]; exact gl_lt_order_of_lt_40000 (by unfold Hop3ProdRam.pow2U64; omega)) hrunb1
      rw [hkToNat, show k + Hop3ProdRam.pow2U64 = Hop3ProdRam.pow2U64 + k by omega] at hmb2
      have hmb2' : stb2.mem = memWrite st.mem (Hop3ProdRam.pow2U64 + k)
          (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))) := by rw [hmb2, hmb1, hT0]; rfl
      have hPNeT2 : Hop3ProdRam.pow2U64 + k ≠ Hop3ProdRam.t 2 := by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hPNeT1 : Hop3ProdRam.pow2U64 + k ≠ Hop3ProdRam.t 1 := by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hPNeT0 : Hop3ProdRam.pow2U64 + k ≠ Hop3ProdRam.t 0 := by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hIPNeT2 : Hop3ProdRam.invPow2 + k ≠ Hop3ProdRam.t 2 := by unfold Hop3ProdRam.invPow2 Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hIPNeT1 : Hop3ProdRam.invPow2 + k ≠ Hop3ProdRam.t 1 := by unfold Hop3ProdRam.invPow2 Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hIPNeT0 : Hop3ProdRam.invPow2 + k ≠ Hop3ProdRam.t 0 := by unfold Hop3ProdRam.invPow2 Hop3ProdRam.t Hop3ProdRam.tBase; omega
      have hkToNat2 : (stb2.mem (Hop3ProdRam.t 2)).c0.toNat = k := by rw [hmb2', memWrite_ne hPNeT2.symm, ← hmb1, hkToNat]
      obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, ⟨_, hmb3, _⟩, hrunb3⟩ :=
        exec_emitStoreR0IdxFrom (gl_lt_order_of_lt_40000 (by decide)) (gl_lt_order_of_lt_40000 (by decide))
          hcStIP fb2 stb2 (by clear * - hpcb2; omega)
          (by dsimp only; rw [hkToNat2]; exact gl_lt_order_of_lt_40000 (by unfold Hop3ProdRam.invPow2; omega)) hrunb2
      rw [hkToNat2, show k + Hop3ProdRam.invPow2 = Hop3ProdRam.invPow2 + k by omega] at hmb3
      have hmb3' : stb3.mem = memWrite stb2.mem (Hop3ProdRam.invPow2 + k)
          (GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) k)) := by
        rw [hmb3, hmb2', memWrite_ne hPNeT1.symm, hT1]; rfl
      -- `t[0] *= 2`, `t[1] *= inv2`, `t[2] += 1`, `jmp loopPc`:
      obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, hqb4, hrunb4⟩ :=
        exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT0 fb3 stb3 (by clear * - hpcb3; omega) trivial hrunb3
      obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, hqb5, hrunb5⟩ :=
        exec_scaleR0 2 0 (codeAt_head hcSc2) fb4 stb4 hpcb4 trivial hrunb4
      obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, hqb6, hrunb6⟩ :=
        exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcStT0b fb5 stb5 hpcb5 trivial hrunb5
      have hsc2Eq : ((Goldilocks.ofNat 2).mul (Goldilocks.ofNat (2 ^ k))).add (Goldilocks.ofNat 0) =
          Goldilocks.ofNat (2 ^ (k + 1)) := by
        rw [gl_ofNat_zero, gl_add_zero, gl_mul_ofNat_eq, Nat.pow_succ, Nat.mul_comm]
      have hT0_3 : stb3.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)) := by
        rw [hmb3', memWrite_ne hIPNeT0.symm, hmb2', memWrite_ne hPNeT0.symm, hT0]
      have hmb6 : stb6.mem = memWrite stb3.mem (Hop3ProdRam.t 0)
          (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ (k + 1)))) := by
        rw [hqb6, hqb5, hqb4]; simp only [hT0_3, GoldilocksExt5.embed, hsc2Eq]
      obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, hqb7, hrunb7⟩ :=
        exec_emitSetReg_ne0 (dst := 2) (val := inv2U64) (by decide) (by decide) hcSet2 fb6 stb6 (by clear * - hpcb6; omega) trivial hrunb6
      obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8, hqb8, hrunb8⟩ :=
        exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT1 fb7 stb7 hpcb7 trivial hrunb7
      obtain ⟨fb9, stb9, hfb9, hsb9, hpcb9, hqb9, hrunb9⟩ :=
        exec_mulR 2 (by decide) (codeAt_head hcMul1) fb8 stb8 hpcb8 trivial hrunb8
      obtain ⟨fb10, stb10, hfb10, hsb10, hpcb10, hqb10, hrunb10⟩ :=
        exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcStT1b fb9 stb9 hpcb9 trivial hrunb9
      have hT1_6 : stb6.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) k) := by
        rw [hmb6, memWrite_ne (by decide), hmb3', memWrite_ne hIPNeT1.symm, hmb2', memWrite_ne hPNeT1.symm, hT1]
      have hmb10 : stb10.mem = memWrite stb6.mem (Hop3ProdRam.t 1)
          (GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) (k + 1))) := by
        rw [hqb10, hqb9, hqb8, hqb7]; simp only [VmState.setReg, VmState.getReg, hT1_6, glPow_succ]; rfl
      obtain ⟨fb11, stb11, hfb11, hsb11, hpcb11, hqb11, hrunb11⟩ :=
        exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLdT2b fb10 stb10 (by clear * - hpcb10; omega) trivial hrunb10
      obtain ⟨fb12, stb12, hfb12, hsb12, hpcb12, hqb12, hrunb12⟩ :=
        exec_addi 1 (codeAt_head hcAdd1) fb11 stb11 hpcb11 trivial hrunb11
      obtain ⟨fb13, stb13, hfb13, hsb13, hpcb13, hqb13, hrunb13⟩ :=
        exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcStT2b fb12 stb12 hpcb12 trivial hrunb12
      obtain ⟨fb14, stb14, hfb14, hsb14, hpcb14, hqb14, hrunb14⟩ :=
        exec_jmp (pc := pc + 77) (target := pc + 17) (by clear * - hpcOrd; omega)
          (codeAt_head hcJmp) fb13 stb13 (by clear * - hpcb13; omega) trivial hrunb13
      have hT2_10 : stb10.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
        rw [hmb10, memWrite_ne (by decide), hmb6, memWrite_ne (by decide),
            hmb3', memWrite_ne hIPNeT2.symm, hmb2', memWrite_ne hPNeT2.symm, hT2]
      have hmb14 : stb14.mem = memWrite stb10.mem (Hop3ProdRam.t 2)
          (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
        rw [hqb14, hqb13, hqb12, hqb11]; simp only [hT2_10, GoldilocksExt5.embed, gl_add_ofNat_eq]
      refine Or.inr ⟨fb14, stb14,
        by clear * - hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfb9 hfb10 hfb11 hfb12 hfb13 hfb14; omega,
        by clear * - hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsb10 hsb11 hsb12 hsb13 hsb14; omega,
        hpcb14, ⟨k + 1, by omega,
          by rw [hmb14, memWrite_same],
          by rw [hmb14, memWrite_ne (by decide), hmb10, memWrite_ne (by decide), hmb6, memWrite_same],
          by rw [hmb14, memWrite_ne (by decide), hmb10, memWrite_same],
          fun j hj => by
            rw [hmb14, memWrite_ne (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb10, memWrite_ne (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb6, memWrite_ne (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb3', memWrite_ne (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.invPow2; omega), hmb2']
            by_cases hjk : j = k
            · subst hjk; rw [memWrite_same]
            · rw [memWrite_ne (by omega)]; exact hPs j (by omega),
          fun j hj => by
            rw [hmb14, memWrite_ne (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb10, memWrite_ne (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmb6, memWrite_ne (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.t Hop3ProdRam.tBase; omega), hmb3']
            by_cases hjk : j = k
            · subst hjk; rw [memWrite_same]
            · rw [memWrite_ne (by omega), hmb2',
                  memWrite_ne (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.invPow2; omega)]
              exact hIPs j (by omega),
          fun a ha => by
            rw [hmb14, memWrite_ne ha.2.2.2.2, hmb10, memWrite_ne ha.2.2.2.1, hmb6, memWrite_ne ha.2.2.1,
                hmb3', memWrite_ne (fun h => ha.2.1 ⟨by omega, by omega⟩),
                hmb2', memWrite_ne (fun h => ha.1 ⟨by omega, by omega⟩), hFr a ha]⟩,
        fun _ h => h, hrunb14⟩
  have hInv0 : Inv sta4 := by
    refine ⟨0, by decide, by rw [hma4, memWrite_same],
      by rw [hma4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]; rfl,
      by rw [hma4, memWrite_ne (by decide), memWrite_same]; rfl,
      fun _ h => by omega, fun _ h => by omega,
      fun a ha => by rw [hma4, memWrite_ne ha.2.2.2.2, memWrite_ne ha.2.2.2.1, memWrite_ne ha.2.2.1]⟩
  obtain ⟨fE, stE, hfE, hsE, hpcE, hPost, hrunE⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 17) (pcExit := pc + 78) Inv (fun _ s => Post s) hStep f4 sta4
      (by clear * - hpc4; omega) hInv0 hruna4
  exact ⟨fE, stE, by clear * - hf0 hf1 hf2 hf3 hf4 hfE; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hsE; omega, hpcE, hPost, hrunE⟩

/-- Helper: execute `movi lim; store_r0_abs ARG0; load_abs pNq; addi 1; store_r0_abs ARG1; jal subAssertPc`
(`16` instrs) to prove `lim ≤ (mem pNq).c0.toNat`. -/
private theorem exec_cdhz_assert_ge {pc lim subAssertPc failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hpcOrd : pc + 16 < Goldilocks.order) (hlim : lim < 2 ^ 32)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc ([insMoviNat lim] ++ emitStoreR0Abs Ram.ARG0 ++
      emitLoadAbs Hop3ProdRam.pNq ++ [insAddi 1] ++ emitStoreR0Abs Ram.ARG1 ++ [insJal subAssertPc])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 16)
      (fun st => (st.mem Hop3ProdRam.pNq).c0.toNat ≤ Hop3ProdRam.maxQueries)
      (fun st0 st1 =>
        lim ≤ (st0.mem Hop3ProdRam.pNq).c0.toNat ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc hNqLe hrun0
  have hcodeR : CodeAt prog pc (([insMoviNat lim] ++ emitStoreR0Abs Ram.ARG0) ++
      (emitLoadAbs Hop3ProdRam.pNq ++ ([insAddi 1] ++ (emitStoreR0Abs Ram.ARG1 ++ [insJal subAssertPc])))) := by
    simpa only [List.append_assoc] using hcode
  have ⟨hcA, r1⟩ := codeAt_split hcodeR (n := 6) (by simp)
  have ⟨hcLd, r2⟩ := codeAt_split r1 (n := 3) (by simp)
  have ⟨hcAdd, r3⟩ := codeAt_split (codeAt_reidx (pc + 9) r2 (by omega)) (n := 1) (by simp)
  have ⟨hcSt1, hcJal⟩ := codeAt_split (codeAt_reidx (pc + 10) r3 (by omega)) (n := 5) (by simp)
  obtain ⟨f0, st1, hf0, hs0, hpc1, hq0, hrun1⟩ := exec_moviNat lim (codeAt_head hcA) fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq1, hrun2⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide))
      (codeAt_reidx (pc + 1) (codeAt_append_right hcA) (by simp)) f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, hq2, hrun3⟩ :=
    exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLd f1 st2 (by omega) trivial hrun2
  obtain ⟨f3, st4, hf3, hs3, hpc4, hq3, hrun4⟩ := exec_addi 1 (codeAt_head hcAdd) f2 st3 hpc3 trivial hrun3
  obtain ⟨f4, st5, hf4, hs4, hpc5, hq4, hrun5⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) hcSt1 f3 st4 (by omega) trivial hrun4
  obtain ⟨f5, st6, hf5, hs5, hpc6, hq5, hrun6⟩ :=
    exec_jal (pc := pc + 15) hsub (codeAt_head (codeAt_reidx (pc + 15) hcJal (by omega))) f4 st5 (by omega) trivial hrun5
  have hst6 : st6.r3 = Goldilocks.ofNat (pc + 16) ∧
      st6.mem = memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat lim)))
        Ram.ARG1 (GoldilocksExt5.embed ((st0.mem Hop3ProdRam.pNq).c0.add (Goldilocks.ofNat 1))) := by
    rw [hq5, hq4, hq3, hq2, hq1, hq0]
    simp [memWrite_ne (show Hop3ProdRam.pNq ≠ Ram.ARG0 by decide)]
  obtain ⟨f6, st7, hf6, hs6, hpc7, ⟨hlt, _, hm7, _⟩, hrun7⟩ :=
    exec_subAssertU32Lt hf hpcOrd hcSub f5 st6 hpc6 hst6.1 hrun6
  rw [hst6.2, memWrite_same, memWrite_ne (by decide), memWrite_same] at hlt
  dsimp only [GoldilocksExt5.embed] at hlt
  have hlimNat : (Goldilocks.ofNat lim).toNat = lim := gl_toNat_ofNat_of_lt (Nat.lt_trans hlim gl_two32_lt_order)
  have hnqAdd : ((st0.mem Hop3ProdRam.pNq).c0.add (Goldilocks.ofNat 1)).toNat = (st0.mem Hop3ProdRam.pNq).c0.toNat + 1 := by
    rw [gl_add_toNat_of_lt]
    · rw [gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by decide))]
    · rw [gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by decide)), gl_order_val]; unfold Hop3ProdRam.maxQueries at hNqLe; omega
  rw [hlimNat, hnqAdd] at hlt
  refine ⟨f6, st7, by omega, by omega, hpc7, ⟨by omega, fun a ⟨ha0, ha1⟩ => ?_⟩, hrun7⟩
  rw [hm7, hst6.2, memWrite_ne ha1, memWrite_ne ha0]

/-- Helper: certify the `CDHZ25` floor branch block (`pc + 195 .. pc + 289`, `94` instrs). -/
private theorem exec_phase1_cdhz25_floor {pc subAssertPc failPc : Nat}
    {lb lfp mla nq cpow qpow : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hpcOrd : pc + 289 < Goldilocks.order)
    (hlb : lb ≤ 32) (hlfp : lfp ≤ 16) (hmla : mla ≤ 4)
    (hnq : nq ≤ Hop3ProdRam.maxQueries) (hcpow : cpow ≤ 32) (hqpow : qpow ≤ 32)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcCdhz : CodeAt prog (pc + 195) (emitPhase1Cdhz25 pc subAssertPc failPc)) :
    ExecLeadsP prog pubIo memSize tape (pc + 195) (pc + 289)
      (fun st =>
        st.mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat lb) ∧
        st.mem Hop3ProdRam.pLfp = GoldilocksExt5.embed (Goldilocks.ofNat lfp) ∧
        st.mem Hop3ProdRam.pMla = GoldilocksExt5.embed (Goldilocks.ofNat mla) ∧
        st.mem Hop3ProdRam.pNq = GoldilocksExt5.embed (Goldilocks.ofNat nq) ∧
        st.mem Hop3ProdRam.pCpow = GoldilocksExt5.embed (Goldilocks.ofNat cpow) ∧
        st.mem Hop3ProdRam.pQpow = GoldilocksExt5.embed (Goldilocks.ofNat qpow))
      (fun st0 st1 =>
        let fri : FriParams := {
          logBlowup := lb, logFinalPolyLen := lfp, maxLogArity := mla,
          numQueries := nq, commitPowBits := cpow, queryPowBits := qpow }
        meetsCdhz25FloorHop3 0 fri = true ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hLb, hLfp, hMla, hNq, hCpow, hQpow⟩ hrun0
  have hlen := emitPhase1Cdhz25_length pc subAssertPc failPc
  unfold emitPhase1Cdhz25 at hcCdhz hlen
  have ⟨p8, hcLb4M4', l8⟩ := codeAt_peel_f hcCdhz hlen (nx := 78) (ny := 16) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitLoadAbs_len])
  have ⟨p7, hcLb4M3, l7⟩ := codeAt_peel_f p8 l8 (nx := 71) (ny := 7) (by simp only [List.length_append, emitLoadAbs_len, emitBeqImm_len])
  have ⟨p6, hcLb4M, l6⟩ := codeAt_peel_f p7 l7 (nx := 59) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitBeqImm_len])
  have ⟨p5, hcLb3Jmp, l5⟩ := codeAt_peel_f p6 l6 (nx := 58) (ny := 1) rfl
  have ⟨p4, hcLb3Nq, l4⟩ := codeAt_peel_f p5 l5 (nx := 42) (ny := 16) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitLoadAbs_len])
  have ⟨p3, hcLb3M, l3⟩ := codeAt_peel_f p4 l4 (nx := 30) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitBeqImm_len])
  have ⟨p2, hcLb, l2⟩ := codeAt_peel_f p3 l3 (nx := 18) (ny := 12) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitBeqImm_len])
  have ⟨p1, hcL, l1⟩ := codeAt_peel_f p2 l2 (nx := 12) (ny := 6) (by simp only [List.length_append, emitLoadAbs_len, emitBneImmFail_len])
  have ⟨hcC, hcQ, _⟩ := codeAt_peel_f p1 l1 (nx := 6) (ny := 6) (by simp only [List.length_append, emitLoadAbs_len, emitBneImmFail_len])
  have hcQ := codeAt_reidx (pc + 201) hcQ (by clear * -; omega)
  have hcL := codeAt_reidx (pc + 207) hcL (by clear * -; omega)
  have hcLb := codeAt_reidx (pc + 213) hcLb (by clear * -; omega)
  have hcLb3M := codeAt_reidx (pc + 225) hcLb3M (by clear * -; omega)
  have hcLb3Nq := codeAt_reidx (pc + 237) hcLb3Nq (by clear * -; omega)
  have hcLb3Jmp := codeAt_reidx (pc + 253) hcLb3Jmp (by clear * -; omega)
  have hcLb4M := codeAt_reidx (pc + 254) hcLb4M (by clear * -; omega)
  have hcLb4M3 := codeAt_reidx (pc + 266) hcLb4M3 (by clear * -; omega)
  have hcLb4M4' := codeAt_reidx (pc + 273) hcLb4M4' (by clear * -; omega)
  clear hcCdhz hlen p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  -- Check `cpow == 0`, `qpow == 28`, `lfp == 8`:
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_append_left hcC) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨hcp0, hqa1⟩, hruna1⟩ := exec_emitBneImmFail hf (codeAt_reidx (pc + 198) (codeAt_append_right hcC) (by simp)) fa0 sta0 hpca0 trivial hruna0
  have hcpEq : cpow = 0 := by rw [hqa0, hCpow] at hcp0; exact gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hcp0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_append_left hcQ) fa1 sta1 (by omega) trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨hqp28, hqa3⟩, hruna3⟩ := exec_emitBneImmFail hf (codeAt_reidx (pc + 204) (codeAt_append_right hcQ) (by simp)) fa2 sta2 hpca2 trivial hruna2
  have hqpEq : qpow = 28 := by rw [hqa2, hqa1, hqa0, hQpow] at hqp28; exact gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hqp28
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_append_left hcL) fa3 sta3 (by omega) trivial hruna3
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, ⟨hlfp8, hqa5⟩, hruna5⟩ := exec_emitBneImmFail hf (codeAt_reidx (pc + 210) (codeAt_append_right hcL) (by simp)) fa4 sta4 hpca4 trivial hruna4
  have hlfpEq : lfp = 8 := by rw [hqa4, hqa3, hqa2, hqa1, hqa0, hLfp] at hlfp8; exact gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hlfp8
  have hma5 : sta5.mem = st0.mem := by rw [hqa5, hqa4, hqa3, hqa2, hqa1, hqa0]
  -- Dispatch `lb == 3` vs `lb == 4`:
  have ⟨hcLbLd, hcLbBr⟩ := codeAt_split hcLb (n := 3) (by simp)
  have ⟨hcLbEq3, hcLbBr2⟩ := codeAt_split (codeAt_reidx (pc + 216) hcLbBr (by omega)) (n := 4) (by simp)
  have ⟨hcLbEq4, hcLbFail⟩ := codeAt_split (codeAt_reidx (pc + 220) hcLbBr2 (by omega)) (n := 4) (by simp)
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLbLd fa5 sta5 (by omega) trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hruna7, hbrLb3⟩ := exec_emitBeqImm_split (by omega) hcLbEq3 hpca6 hruna6
  have hNqNat : (st0.mem Hop3ProdRam.pNq).c0.toNat = nq := by rw [hNq]; exact gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by unfold Hop3ProdRam.maxQueries at hnq; omega))
  rcases hbrLb3 with ⟨hlb3, hsta7⟩ | ⟨_, hsta7⟩
  · -- Branch `lb == 3`:
    rw [hqa6, hma5, hLb] at hlb3
    have hlbEq : lb = 3 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hlb3
    have hma7 : sta7.mem = st0.mem := by rw [hsta7, hqa6, hma5]
    have ⟨hcM3Ld, hcM3Br⟩ := codeAt_split hcLb3M (n := 3) (by simp)
    have ⟨hcM3Eq3, hcM3Br2⟩ := codeAt_split (codeAt_reidx (pc + 228) hcM3Br (by omega)) (n := 4) (by simp)
    have ⟨hcM3Eq4, hcM3Fail⟩ := codeAt_split (codeAt_reidx (pc + 232) hcM3Br2 (by omega)) (n := 4) (by simp)
    obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcM3Ld fa7 sta7 (by rw [hsta7]) trivial hruna7
    obtain ⟨fb1, stb1, hfb1, hsb1, hrunb1, hbrM3⟩ := exec_emitBeqImm_split (by omega) hcM3Eq3 hpcb0 hrunb0
    have hAtNq : ∃ fbN stbN, fbN < fb0 ∧ stb0.step < stbN.step ∧ stbN.pc = pc + 237 ∧
        (mla = 3 ∨ mla = 4) ∧ stbN.mem = st0.mem ∧
        runMicroVmFuel prog pubIo memSize tape fbN stbN = some true := by
      rcases hbrM3 with ⟨hm3, hstb1⟩ | ⟨_, hstb1⟩
      · rw [hqb0, hma7, hMla] at hm3
        exact ⟨fb1, stb1, hfb1, hsb1, by rw [hstb1], Or.inl (gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hm3), by rw [hstb1, hqb0, hma7], hrunb1⟩
      · obtain ⟨fb2, stb2, hfb2, hsb2, hrunb2, hbrM4⟩ := exec_emitBeqImm_split (by omega) hcM3Eq4 (by rw [hstb1]) hrunb1
        rcases hbrM4 with ⟨hm4, hstb2⟩ | ⟨_, hstb2⟩
        · rw [hstb1, hqb0, hma7, hMla] at hm4
          exact ⟨fb2, stb2, by omega, by omega, by rw [hstb2], Or.inr (gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hm4), by rw [hstb2, hstb1, hqb0, hma7], hrunb2⟩
        · obtain ⟨fb3, stb3, _, _, hpcb3, _, hrunb3⟩ := exec_jmp hf.lt_order (codeAt_head (codeAt_reidx (pc + 236) hcM3Fail (by omega))) fb2 stb2 (by rw [hstb2]) trivial hrunb2
          exact False.elim (hf.never_accepts hpcb3 hrunb3)
    obtain ⟨fbN, stbN, hfbN, hsbN, hpcbN, hmla34, hmbN, hrunbN⟩ := hAtNq
    obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨hnq187, hfr4⟩, hrunb4⟩ :=
      exec_cdhz_assert_ge hf hsub (by omega) (by decide) hcSub hcLb3Nq fbN stbN hpcbN (by dsimp only; rw [hmbN, hNqNat]; exact hnq) hrunbN
    obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, hqb5, hrunb5⟩ :=
      exec_jmp hpcOrd (codeAt_head hcLb3Jmp) fb4 stb4 hpcb4 trivial hrunb4
    rw [hmbN, hNqNat] at hnq187
    refine ⟨fb5, stb5, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfb0 hfbN hfb4 hfb5; omega,
      by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsb0 hsbN hsb4 hsb5; omega, hpcb5, ⟨?_, ?_⟩, hrunb5⟩
    · unfold meetsCdhz25FloorHop3; rcases hmla34 with rfl | rfl <;> simp [hcpEq, hqpEq, hlfpEq, hlbEq, hnq187]
    · intro a ha; rw [hqb5, hfr4 a ha, hmbN]
  · -- Branch `lb == 4`:
    obtain ⟨fa8, sta8, hfa8, hsa8, hruna8, hbrLb4⟩ := exec_emitBeqImm_split (by omega) hcLbEq4 (by rw [hsta7]) hruna7
    rcases hbrLb4 with ⟨hlb4, hsta8⟩ | ⟨_, hsta8⟩
    · rw [hsta7, hqa6, hma5, hLb] at hlb4
      have hlbEq : lb = 4 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hlb4
      have hma8 : sta8.mem = st0.mem := by rw [hsta8, hsta7, hqa6, hma5]
      have ⟨hcM4Ld, hcM4Br⟩ := codeAt_split hcLb4M (n := 3) (by simp)
      have ⟨hcM4Eq3, hcM4Br2⟩ := codeAt_split (codeAt_reidx (pc + 257) hcM4Br (by omega)) (n := 4) (by simp)
      have ⟨hcM4Eq4, hcM4Fail⟩ := codeAt_split (codeAt_reidx (pc + 261) hcM4Br2 (by omega)) (n := 4) (by simp)
      obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcM4Ld fa8 sta8 (by rw [hsta8]) trivial hruna8
      obtain ⟨fb1, stb1, hfb1, hsb1, hrunb1, hbrM3⟩ := exec_emitBeqImm_split (by omega) hcM4Eq3 hpcb0 hrunb0
      rcases hbrM3 with ⟨hm3, hstb1⟩ | ⟨_, hstb1⟩
      · rw [hqb0, hma8, hMla] at hm3
        have hmlaEq : mla = 3 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hm3
        have hmb1 : stb1.mem = st0.mem := by rw [hstb1, hqb0, hma8]
        obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_append_left hcLb4M3) fb1 stb1 (by rw [hstb1]) trivial hrunb1
        obtain ⟨fb3, stb3, hfb3, hsb3, hrunb3, hbr136⟩ := exec_emitBeqImm_split hpcOrd (codeAt_reidx (pc + 269) (codeAt_append_right hcLb4M3) (by simp)) hpcb2 hrunb2
        rcases hbr136 with ⟨h136, hstb3⟩ | ⟨_, hstb3⟩
        · rw [hqb2, hmb1, hNq] at h136
          have hnqEq : nq = 136 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by unfold Hop3ProdRam.maxQueries at hnq; omega)) (gl_lt_order_of_lt_40000 (by decide)) h136
          refine ⟨fb3, stb3, by omega, by omega, by rw [hstb3], ⟨?_, fun a _ => by rw [hstb3, hqb2, hmb1]⟩, hrunb3⟩
          unfold meetsCdhz25FloorHop3; simp [hcpEq, hqpEq, hlfpEq, hlbEq, hmlaEq, hnqEq]
        · have hmb3 : stb3.mem = st0.mem := by rw [hstb3, hqb2, hmb1]
          obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨hnq142, hfr4⟩, hrunb4⟩ :=
            exec_cdhz_assert_ge hf hsub hpcOrd (by decide) hcSub hcLb4M4' fb3 stb3 (by rw [hstb3]) (by dsimp only; rw [hmb3, hNqNat]; exact hnq) hrunb3
          rw [hmb3, hNqNat] at hnq142
          refine ⟨fb4, stb4, by omega, by omega, hpcb4, ⟨?_, fun a ha => by rw [hfr4 a ha, hmb3]⟩, hrunb4⟩
          unfold meetsCdhz25FloorHop3; simp [hcpEq, hqpEq, hlfpEq, hlbEq, hmlaEq, hnq142]
      · obtain ⟨fb2, stb2, hfb2, hsb2, hrunb2, hbrM4⟩ := exec_emitBeqImm_split (by omega) hcM4Eq4 (by rw [hstb1]) hrunb1
        rcases hbrM4 with ⟨hm4, hstb2⟩ | ⟨_, hstb2⟩
        · rw [hstb1, hqb0, hma8, hMla] at hm4
          have hmlaEq : mla = 4 := gl_ofNat_inj_of_lt (gl_lt_order_of_lt_40000 (by omega)) (gl_lt_order_of_lt_40000 (by decide)) hm4
          have hmb2 : stb2.mem = st0.mem := by rw [hstb2, hstb1, hqb0, hma8]
          obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, ⟨hnq142, hfr3⟩, hrunb3⟩ :=
            exec_cdhz_assert_ge hf hsub hpcOrd (by decide) hcSub hcLb4M4' fb2 stb2 (by rw [hstb2]) (by dsimp only; rw [hmb2, hNqNat]; exact hnq) hrunb2
          rw [hmb2, hNqNat] at hnq142
          refine ⟨fb3, stb3, by omega, by omega, hpcb3, ⟨?_, fun a ha => by rw [hfr3 a ha, hmb2]⟩, hrunb3⟩
          unfold meetsCdhz25FloorHop3; simp [hcpEq, hqpEq, hlfpEq, hlbEq, hmlaEq, hnq142]
        · obtain ⟨fb3, stb3, _, _, hpcb3, _, hrunb3⟩ := exec_jmp hf.lt_order (codeAt_head (codeAt_reidx (pc + 265) hcM4Fail (by omega))) fb2 stb2 (by rw [hstb2]) trivial hrunb2
          exact False.elim (hf.never_accepts hpcb3 hrunb3)
    · obtain ⟨fa9, sta9, _, _, hpca9, _, hruna9⟩ := exec_jmp hf.lt_order (codeAt_head (codeAt_reidx (pc + 224) hcLbFail (by omega))) fa8 sta8 (by rw [hsta8]) trivial hruna8
      exact False.elim (hf.never_accepts hpca9 hruna9)

/-- Helper: execute `[insReadWitScalar] ++ emitStoreR0Abs dst ++ emitAssertLtImm subAssertPc dst lim` (`21` instrs). -/
private theorem exec_readWitLtImm {pc dst lim subAssertPc failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hpcOrd : pc + 21 < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hdstNe : dst ≠ Ram.ARG0 ∧ dst ≠ Ram.ARG1) (hlim : lim < 2 ^ 32)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc ([insReadWitScalar] ++ emitStoreR0Abs dst ++ emitAssertLtImm subAssertPc dst lim)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 21) (fun _ => True)
      (fun st0 st1 =>
        ∃ v : Nat, v < lim ∧
          st1.mem dst = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
          MemAgreeOn (fun a => a ≠ dst ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hcodeR : CodeAt prog pc ([insReadWitScalar] ++ (emitStoreR0Abs dst ++ emitAssertLtImm subAssertPc dst lim)) := by
    simpa only [List.append_assoc] using hcode
  have ⟨hcW, r1⟩ := codeAt_split hcodeR (n := 1) (by simp)
  have ⟨hcSt, hcAs⟩ := codeAt_split r1 (n := 5) (by simp)
  obtain ⟨f0, st1, hf0, hs0, hpc1, hq0, hrun1⟩ := exec_readWitScalar (codeAt_head hcW) fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq1, hrun2⟩ := exec_emitStoreR0Abs hdst hcSt f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, ⟨hlt, hfr⟩, hrun3⟩ :=
    exec_emitAssertLtImm hf hsub hpcOrd hdst hlim hcSub (codeAt_reidx (pc + 6) hcAs (by omega)) f1 st2 (by omega) trivial hrun2
  set v := (tape.witScalar st0.step).toNat
  have hm2 : st2.mem = memWrite st0.mem dst (GoldilocksExt5.embed (Goldilocks.ofNat v)) := by
    rw [hq1, hq0]; dsimp only [v]; rw [gl_ofNat_toNat]
  rw [hm2, memWrite_same] at hlt
  have hvLt : v < lim := by
    dsimp only [GoldilocksExt5.embed] at hlt
    rwa [gl_toNat_ofNat_of_lt (gl_toNat_lt_order (tape.witScalar st0.step))] at hlt
  refine ⟨f2, st3, by omega, by omega, hpc3, ⟨v, hvLt, ?_, ?_⟩, hrun3⟩
  · rw [hfr dst hdstNe, hm2, memWrite_same]
  · intro a ⟨haD, ha0, ha1⟩; rw [hfr a ⟨ha0, ha1⟩, hm2, memWrite_ne haD]

/-- Helper: execute `[insReadWitScalar] ++ emitStoreR0Abs dst ++ emitBeqImm 0 failPc ++ emitAssertLeImm subAssertPc dst lim` (`25` instrs). -/
private theorem exec_readWitPosLeImm {pc dst lim subAssertPc failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hpcOrd : pc + 25 < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hdstNe : dst ≠ Ram.ARG0 ∧ dst ≠ Ram.ARG1) (hlim : lim + 1 < 2 ^ 32)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc ([insReadWitScalar] ++ emitStoreR0Abs dst ++ emitBeqImm 0 failPc ++
      emitAssertLeImm subAssertPc dst lim)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 25) (fun _ => True)
      (fun st0 st1 =>
        ∃ v : Nat, 1 ≤ v ∧ v ≤ lim ∧
          st1.mem dst = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
          MemAgreeOn (fun a => a ≠ dst ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hcodeR : CodeAt prog pc ([insReadWitScalar] ++ (emitStoreR0Abs dst ++
      (emitBeqImm 0 failPc ++ emitAssertLeImm subAssertPc dst lim))) := by
    simpa only [List.append_assoc] using hcode
  have ⟨hcW, r1⟩ := codeAt_split hcodeR (n := 1) (by simp)
  have ⟨hcSt, r2⟩ := codeAt_split r1 (n := 5) (by simp)
  have ⟨hcBeq, hcAs⟩ := codeAt_split (codeAt_reidx (pc + 6) r2 (by omega)) (n := 4) (by simp)
  obtain ⟨f0, st1, hf0, hs0, hpc1, hq0, hrun1⟩ := exec_readWitScalar (codeAt_head hcW) fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq1, hrun2⟩ := exec_emitStoreR0Abs hdst hcSt f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, ⟨hne0, hq2⟩, hrun3⟩ := exec_emitBeqImm_fail hf hcBeq f1 st2 (by omega) trivial hrun2
  obtain ⟨f3, st4, hf3, hs3, hpc4, ⟨hle, hfr⟩, hrun4⟩ :=
    exec_emitAssertLeImm hf hsub hpcOrd hdst hlim hcSub (codeAt_reidx (pc + 10) hcAs (by omega)) f2 st3 (by omega) trivial hrun3
  set v := (tape.witScalar st0.step).toNat
  have hm3 : st3.mem = memWrite st0.mem dst (GoldilocksExt5.embed (Goldilocks.ofNat v)) := by
    rw [hq2, hq1, hq0]; dsimp only [v]; rw [gl_ofNat_toNat]
  rw [hm3, memWrite_same] at hle
  have hvLe : v ≤ lim := by
    dsimp only [GoldilocksExt5.embed] at hle
    rwa [gl_toNat_ofNat_of_lt (gl_toNat_lt_order (tape.witScalar st0.step))] at hle
  have hvPos : 1 ≤ v := by
    rw [hq1, hq0] at hne0
    by_contra h0; have hv0 : v = 0 := by omega
    have : tape.witScalar st0.step = Goldilocks.ofNat 0 := by
      apply gl_eq_of_toNat_eq; rw [gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by decide))]; exact hv0
    exact hne0 this
  refine ⟨f3, st4, by omega, by omega, hpc4, ⟨v, hvPos, hvLe, ?_, ?_⟩, hrun4⟩
  · rw [hfr dst hdstNe, hm3, memWrite_same]
  · intro a ⟨haD, ha0, ha1⟩; rw [hfr a ⟨ha0, ha1⟩, hm3, memWrite_ne haD]

/-- **Certified Phase 1 FRI Parameter Decoder & `CDHZ25` Floor (`289` instrs, `871..1160`):**
ANY accepting execution of `emitPhase1FriParams` (given `pow2U64[0..=32]` in RAM) decodes a
concrete `fri : FriParams` establishing `Hop3FriRamInv st1.mem fri` — in particular
**`meetsCdhz25FloorHop3 0 fri = true`** unconditionally! -/
theorem exec_emitPhase1FriParams {pc subAssertPc failPc : Nat}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hpcOrd : pc + 289 < Goldilocks.order)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog pc (emitPhase1FriParams pc subAssertPc failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 289)
      (fun st => ∀ k ≤ 32, st.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)))
      (fun st0 st1 =>
        ∃ fri : FriParams,
          Hop3FriRamInv st1.mem fri ∧
          MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧
            ¬ (Hop3ProdRam.pLb ≤ a ∧ a ≤ Hop3ProdRam.pFinPolyLen)) st0.mem st1.mem) := by
  intro fuel st0 hpc hPow2 hrun0
  have hlen := emitPhase1FriParams_length pc subAssertPc failPc
  unfold emitPhase1FriParams at hcode hlen
  have ⟨p8, hcCdhz', l8⟩ := codeAt_peel_f hcode hlen (nx := 195) (ny := 94) (emitPhase1Cdhz25_length _ _ _)
  have ⟨p7, hcQpow, l7⟩ := codeAt_peel_f p8 l8 (nx := 174) (ny := 21) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitAssertLeImm_length])
  have ⟨p6, hcCpow, l6⟩ := codeAt_peel_f p7 l7 (nx := 153) (ny := 21) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitAssertLeImm_length])
  have ⟨p5, hcNq, l5⟩ := codeAt_peel_f p6 l6 (nx := 128) (ny := 25) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length])
  have ⟨p4, hcMla, l4⟩ := codeAt_peel_f p5 l5 (nx := 103) (ny := 25) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length])
  have ⟨p3, hcFpl, l3⟩ := codeAt_peel_f p4 l4 (nx := 77) (ny := 26) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadIdx, emitLoadAbs_len, emitStoreR0Abs_len, emitAssertLeImm_length])
  have ⟨p2, hcLfh, l2⟩ := codeAt_peel_f p3 l3 (nx := 49) (ny := 28) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitAssertLeImm_length])
  have ⟨p1, hcLfp, l1⟩ := codeAt_peel_f p2 l2 (nx := 28) (ny := 21) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitAssertLtImm_length])
  have ⟨hcLb1, hcLb2, _⟩ := codeAt_peel_f p1 l1 (nx := 21) (ny := 7) (by simp only [List.length_append, emitLoadAbs_len, emitBeqImm_len])
  clear hcode hlen p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  -- 1. `lb` (`1 ≤ lb ≤ 32`):
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨lb, hlbLt, hLb1, hFr1⟩, hrun1⟩ :=
    exec_readWitLtImm hf hsub (by omega) (gl_lt_order_of_lt_40000 (by decide)) ⟨by decide, by decide⟩
      (by decide) hcSub hcLb1 fuel st0 hpc trivial hrun0
  obtain ⟨f2a, st2a, hf2a, hs2a, hpc2a, hq2a, hrun2a⟩ :=
    exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_append_left hcLb2) f1 st1 hpc1 trivial hrun1
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hlbNe0, hq2⟩, hrun2⟩ :=
    exec_emitBeqImm_fail hf (codeAt_reidx (pc + 24) (codeAt_append_right hcLb2) (by simp)) f2a st2a hpc2a trivial hrun2a
  have hlbPos : 1 ≤ lb := by
    rw [hq2a, hLb1] at hlbNe0
    change Goldilocks.ofNat lb ≠ Goldilocks.ofNat 0 at hlbNe0
    by_contra h0
    have hEq : lb = 0 := by clear * - h0; omega
    exact hlbNe0 (by rw [hEq])
  have hm2 : st2.mem = st1.mem := by rw [hq2, hq2a]
  -- 2. `lfp` (`lfp < 17`):
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨lfp, hlfpLt, hLfp3, hFr3⟩, hrun3⟩ :=
    exec_readWitLtImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) ⟨by decide, by decide⟩
      (by decide) hcSub hcLfp f2 st2 (by clear * - hpc2; omega) trivial hrun2
  -- 3. `pLogFinH = lfp + lb ≤ 32`:
  have hLfhLen : (emitLoadAbs Hop3ProdRam.pLb ++ [insMovFromR0 2] ++ emitLoadAbs Hop3ProdRam.pLfp ++
      [insAddR 2] ++ emitStoreR0Abs Hop3ProdRam.pLogFinH ++ emitAssertLeImm subAssertPc Hop3ProdRam.pLogFinH 32).length = 28 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitAssertLeImm_length]
  have ⟨u5, hcLfh6, lu5⟩ := codeAt_peel_f hcLfh hLfhLen (nx := 13) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨u4, hcLfh5, lu4⟩ := codeAt_peel_f u5 lu5 (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨u3, hcLfh4, lu3⟩ := codeAt_peel_f u4 lu4 (nx := 7) (ny := 1) rfl
  have ⟨u2, hcLfh3, lu2⟩ := codeAt_peel_f u3 lu3 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLfh1, hcLfh2, _⟩ := codeAt_peel_f u2 lu2 (nx := 3) (ny := 1) rfl
  clear hcLfh hLfhLen u5 lu5 u4 lu4 u3 lu3 u2 lu2
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) hcLfh1 f3 st3 hpc3 trivial hrun3
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcLfh2) fa0 sta0 (by clear * - hpca0; omega) trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_emitLoadAbs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_reidx (pc + 53) hcLfh3 (by clear * -; omega)) fa1 sta1 (by clear * - hpca1; omega) trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_reidx (pc + 56) hcLfh4 (by clear * -; omega))) fa2 sta2 (by clear * - hpca2; omega) trivial hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_reidx (pc + 57) hcLfh5 (by clear * -; omega)) fa3 sta3 (by clear * - hpca3; omega) trivial hruna3
  have hLb3 : st3.mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat lb) := by
    rw [hFr3 Hop3ProdRam.pLb ⟨by decide, by decide, by decide⟩, hm2, hLb1]
  have hma4 : sta4.mem = memWrite st3.mem Hop3ProdRam.pLogFinH (GoldilocksExt5.embed (Goldilocks.ofNat (lfp + lb))) := by
    rw [hqa4, hqa3, hqa2, hqa1, hqa0]; simp only [VmState.setReg, VmState.getReg, hLb3, hLfp3]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq]
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hlfhLe, hFr4⟩, hrun4⟩ :=
    exec_emitAssertLeImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) (by decide) hcSub
      (codeAt_reidx (pc + 62) hcLfh6 (by clear * -; omega)) fa4 sta4 (by clear * - hpca4; omega) trivial hruna4
  rw [hma4, memWrite_same] at hlfhLe
  have hlfpLbLe : lfp + lb ≤ 32 := by
    dsimp only [GoldilocksExt5.embed] at hlfhLe
    rwa [gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by clear * - hlbLt hlfpLt; omega))] at hlfhLe
  -- 4. `pFinPolyLen = pow2U64[lfp] ≤ 256`:
  have hFplLen : (emitLoadIdx Hop3ProdRam.pow2U64 Hop3ProdRam.pLfp ++ emitStoreR0Abs Hop3ProdRam.pFinPolyLen ++
      emitAssertLeImm subAssertPc Hop3ProdRam.pFinPolyLen Hop3ProdRam.maxFinalPoly).length = 26 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadIdx, emitLoadAbs_len, emitStoreR0Abs_len, emitAssertLeImm_length]
  have ⟨v1, hcFpl3, lv1⟩ := codeAt_peel_f hcFpl hFplLen (nx := 11) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨hcFpl1, hcFpl2, _⟩ := codeAt_peel_f v1 lv1 (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  clear hcFpl hFplLen v1 lv1
  have hLfp4 : st4.mem Hop3ProdRam.pLfp = GoldilocksExt5.embed (Goldilocks.ofNat lfp) := by
    rw [hFr4 Hop3ProdRam.pLfp ⟨by decide, by decide⟩, hma4, memWrite_ne (by decide), hLfp3]
  have hPow2_4 : st4.mem (Hop3ProdRam.pow2U64 + lfp) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ lfp)) := by
    rw [hFr4 _ ⟨by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Ram.ARG0]; omega, by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Ram.ARG1]; omega⟩,
        hma4, memWrite_ne (by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Hop3ProdRam.pLogFinH]; omega),
        hFr3 _ ⟨by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Hop3ProdRam.pLfp]; omega, by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Ram.ARG0]; omega, by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Ram.ARG1]; omega⟩,
        hm2, hFr1 _ ⟨by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Hop3ProdRam.pLb]; omega, by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Ram.ARG0]; omega, by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64, Ram.ARG1]; omega⟩]
    exact hPow2 lfp (by clear * - hlfpLt; omega)
  have hlfpToNat4 : (st4.mem Hop3ProdRam.pLfp).c0.toNat = lfp := by
    rw [hLfp4]; exact gl_toNat_ofNat_of_lt (gl_lt_order_of_lt_40000 (by clear * - hlfpLt; omega))
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨_, _, hr0b0, hmb0, _, _⟩, hrunb0⟩ :=
    exec_emitLoadIdx (gl_lt_order_of_lt_40000 (by decide)) hcFpl1 f4 st4 hpc4
      (by dsimp only; rw [hlfpToNat4]; exact gl_lt_order_of_lt_40000 (by clear * - hlfpLt; dsimp only [Hop3ProdRam.pow2U64]; omega)) hrun4
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ :=
    exec_emitStoreR0Abs (gl_lt_order_of_lt_40000 (by decide)) (codeAt_reidx (pc + 83) hcFpl2 (by clear * -; omega)) fb0 stb0 (by clear * - hpcb0; omega) trivial hrunb0
  have hmb1 : stb1.mem = memWrite st4.mem Hop3ProdRam.pFinPolyLen (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ lfp))) := by
    rw [hqb1, hr0b0, hmb0, hlfpToNat4, show lfp + Hop3ProdRam.pow2U64 = Hop3ProdRam.pow2U64 + lfp by clear * -; omega, hPow2_4]; rfl
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨hfplLe, hFr5⟩, hrun5⟩ :=
    exec_emitAssertLeImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) (by decide) hcSub
      (codeAt_reidx (pc + 88) hcFpl3 (by clear * -; omega)) fb1 stb1 (by clear * - hpcb1; omega) trivial hrunb1
  rw [hmb1, memWrite_same] at hfplLe
  have hfplBound : 2 ^ lfp ≤ Hop3ProdRam.maxFinalPoly := by
    dsimp only [GoldilocksExt5.embed] at hfplLe
    have h2lt : 2 ^ lfp < Goldilocks.order := by
      have : 2 ^ lfp ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by clear * - hlfpLt; omega)
      rw [gl_order_val]; clear * - this; omega
    rwa [gl_toNat_ofNat_of_lt h2lt] at hfplLe
  -- 5-8. `mla`, `nq`, `cpow`, `qpow`:
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨mla, hmlaPos, hmlaLe, hMla6, hFr6⟩, hrun6⟩ :=
    exec_readWitPosLeImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) ⟨by decide, by decide⟩
      (by decide) hcSub hcMla f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨nq, hnqPos, hnqLe, hNq7, hFr7⟩, hrun7⟩ :=
    exec_readWitPosLeImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) ⟨by decide, by decide⟩
      (by decide) hcSub hcNq f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨cpow, hcpowLt, hCpow8, hFr8⟩, hrun8⟩ :=
    exec_readWitLtImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) ⟨by decide, by decide⟩
      (by decide) hcSub hcCpow f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨qpow, hqpowLt, hQpow9, hFr9⟩, hrun9⟩ :=
    exec_readWitLtImm hf hsub (by clear * - hpcOrd; omega) (gl_lt_order_of_lt_40000 (by decide)) ⟨by decide, by decide⟩
      (by decide) hcSub hcQpow f8 st8 hpc8 trivial hrun8
  -- Collect frame up to `st9`:
  have hFr09 : MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧
      ¬ (Hop3ProdRam.pLb ≤ a ∧ a ≤ Hop3ProdRam.pFinPolyLen)) st0.mem st9.mem := by
    intro a ⟨ha0, ha1, haP⟩
    have hne : ∀ x, Hop3ProdRam.pLb ≤ x → x ≤ Hop3ProdRam.pFinPolyLen → a ≠ x := fun x h1 h2 heq => haP ⟨heq ▸ h1, heq ▸ h2⟩
    rw [hFr9 a ⟨hne _ (by decide) (by decide), ha0, ha1⟩,
        hFr8 a ⟨hne _ (by decide) (by decide), ha0, ha1⟩,
        hFr7 a ⟨hne _ (by decide) (by decide), ha0, ha1⟩,
        hFr6 a ⟨hne _ (by decide) (by decide), ha0, ha1⟩,
        hFr5 a ⟨ha0, ha1⟩, hmb1, memWrite_ne (hne _ (by decide) (by decide)),
        hFr4 a ⟨ha0, ha1⟩, hma4, memWrite_ne (hne _ (by decide) (by decide)),
        hFr3 a ⟨hne _ (by decide) (by decide), ha0, ha1⟩, hm2,
        hFr1 a ⟨hne _ (by decide) (by decide), ha0, ha1⟩]
  have hLb9 : st9.mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat lb) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hFr8 _ ⟨by decide, by decide, by decide⟩,
        hFr7 _ ⟨by decide, by decide, by decide⟩, hFr6 _ ⟨by decide, by decide, by decide⟩,
        hFr5 _ ⟨by decide, by decide⟩, hmb1, memWrite_ne (by decide),
        hFr4 _ ⟨by decide, by decide⟩, hma4, memWrite_ne (by decide), hLb3]
  have hLfp9 : st9.mem Hop3ProdRam.pLfp = GoldilocksExt5.embed (Goldilocks.ofNat lfp) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hFr8 _ ⟨by decide, by decide, by decide⟩,
        hFr7 _ ⟨by decide, by decide, by decide⟩, hFr6 _ ⟨by decide, by decide, by decide⟩,
        hFr5 _ ⟨by decide, by decide⟩, hmb1, memWrite_ne (by decide), hLfp4]
  have hMla9 : st9.mem Hop3ProdRam.pMla = GoldilocksExt5.embed (Goldilocks.ofNat mla) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hFr8 _ ⟨by decide, by decide, by decide⟩,
        hFr7 _ ⟨by decide, by decide, by decide⟩, hMla6]
  have hNq9 : st9.mem Hop3ProdRam.pNq = GoldilocksExt5.embed (Goldilocks.ofNat nq) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hFr8 _ ⟨by decide, by decide, by decide⟩, hNq7]
  have hCpow9 : st9.mem Hop3ProdRam.pCpow = GoldilocksExt5.embed (Goldilocks.ofNat cpow) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hCpow8]
  have hLfh9 : st9.mem Hop3ProdRam.pLogFinH = GoldilocksExt5.embed (Goldilocks.ofNat (lfp + lb)) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hFr8 _ ⟨by decide, by decide, by decide⟩,
        hFr7 _ ⟨by decide, by decide, by decide⟩, hFr6 _ ⟨by decide, by decide, by decide⟩,
        hFr5 _ ⟨by decide, by decide⟩, hmb1, memWrite_ne (by decide),
        hFr4 _ ⟨by decide, by decide⟩, hma4, memWrite_same]
  have hFpl9 : st9.mem Hop3ProdRam.pFinPolyLen = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ lfp)) := by
    rw [hFr9 _ ⟨by decide, by decide, by decide⟩, hFr8 _ ⟨by decide, by decide, by decide⟩,
        hFr7 _ ⟨by decide, by decide, by decide⟩, hFr6 _ ⟨by decide, by decide, by decide⟩,
        hFr5 _ ⟨by decide, by decide⟩, hmb1, memWrite_same]
  -- 9. Strict `CDHZ25` floor (`pc + 195 .. pc + 289`):
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨hCdhz, hFr10⟩, hrun10⟩ :=
    exec_phase1_cdhz25_floor hf hsub hpcOrd (by omega) (by omega) hmlaLe hnqLe (by omega) (by omega)
      hcSub hcCdhz' f9 st9 hpc9 ⟨hLb9, hLfp9, hMla9, hNq9, hCpow9, hQpow9⟩ hrun9
  let fri : FriParams := {
    logBlowup := lb, logFinalPolyLen := lfp, maxLogArity := mla,
    numQueries := nq, commitPowBits := cpow, queryPowBits := qpow }
  refine ⟨f10, st10,
    by clear * - hf1 hf2a hf2 hf3 hfa0 hfa1 hfa2 hfa3 hfa4 hf4 hfb0 hfb1 hf5 hf6 hf7 hf8 hf9 hf10; omega,
    by clear * - hs1 hs2a hs2 hs3 hsa0 hsa1 hsa2 hsa3 hsa4 hs4 hsb0 hsb1 hs5 hs6 hs7 hs8 hs9 hs10; omega,
    hpc10, ⟨fri, ?_, fun a ha => by rw [hFr10 a ⟨ha.1, ha.2.1⟩, hFr09 a ha]⟩, hrun10⟩
  dsimp only [Hop3FriRamInv, fri]
  exact ⟨by rw [hFr10 _ ⟨by decide, by decide⟩, hLb9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hLfp9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hMla9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hNq9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hCpow9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hQpow9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hLfh9],
    by rw [hFr10 _ ⟨by decide, by decide⟩, hFpl9],
    hlbPos, by clear * - hlbLt; omega, by clear * - hlfpLt; omega, hlfpLbLe, hfplBound, hmlaPos, hmlaLe, hnqPos, hnqLe,
    by clear * - hcpowLt; omega, by clear * - hqpowLt; omega, hCdhz⟩

end Phase1FriProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
