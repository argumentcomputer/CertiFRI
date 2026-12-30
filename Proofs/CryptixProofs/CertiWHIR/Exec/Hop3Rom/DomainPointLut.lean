import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Fri
import Cryptix.CertiWHIR.Multilinear

/-!
# `Hop 3` `4×256` Domain-Point LUTs & Exact `sub_h3_domain_point` Soundness (`DomainPointLut`)

Certifies the `4×256` byte-LUT domain-point engine of `PROG_VERIFY_BATCH_V7`
(`whir-prover/src/hop3_v7_aggr_air.rs:915-1026, 7397-7516`, exact `469e747` bytecode):

1. **Pure Algebraic `4×256` LUT Theorem (`dpLutVal_prod_eq_powBase_bitRev` & `_inv`):**
   For EVERY `bits ≤ 32` and `idx < 2 ^ bits`:
   ```
   dp_t[0][b0] * dp_t[1][b1] * dp_t[2][b2] * dp_t[3][b3]
     = powBase (Goldilocks.twoAdicGenerator bits) (bitRev idx bits)
   ```
   and identically for `dp_it` with `(Goldilocks.twoAdicGenerator bits).inv`!
   Leverages the exact two-adic generator tower identity `ω_h^{2^{h - 1 - m}} = ω_{m + 1}`
   (independent of `h`!).
2. **`emitInitDp` (`247` instrs, `232..479`) & `exec_emitInitDp`:**
   Starting from `twoAdicRoots[0..=32]` & `invTwoAdicRoots[0..=32]` (from `Phase1Fri`),
   proves that `init_dp_k`/`init_dp_j`/`init_dp_m` populates all `4 × 256` entries of `dp_t`
   and `dp_it` to exact `dpLutVal`.
3. **`emitSubH3DomainPoint` (`123` instrs, `17815..17938`) & `emitSubH3DomainPointFwd` (`89` instrs, `17938..18027`):**
   Proves that ANY accepting execution strictly enforces **`bits ≤ 32 ∧ idx < 2 ^ bits`**
   fail-closed AND returns exact `RET0 = ω_{bits}^{bitrev(idx, bits)}` (and
   `RET1 = (ω_{bits}⁻¹)^{bitrev(idx, bits)}` for `sub_h3_domain_point`) while preserving
   all memory outside `{RET0, RET1, S14, S15}`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Pure Algebraic `4×256` Byte-LUT Equivalence to `ω_h^{bitrev(idx, h)}` -/

/-- Partial `2^j`-entry LUT value for byte chunk `k ∈ {0..3}` built iteratively by `init_dp_j`:
`dpLutStep rootAt k j b = ∏_{r=0..j-1} rootAt(8*k + r + 1)^{bit_r(b)}`. -/
def dpLutStep (rootAt : Nat → Goldilocks) (k : Nat) : Nat → Nat → Goldilocks
  | 0, _ => Goldilocks.one
  | j + 1, b =>
    let prev := dpLutStep rootAt k j (b % 2 ^ j)
    if (b / 2 ^ j) % 2 = 1 then prev.mul (rootAt (8 * k + j + 1)) else prev

/-- Final `256`-entry byte LUT value `dp_t[k][b]` (or `dp_it[k][b]`). -/
def dpLutVal (rootAt : Nat → Goldilocks) (k b : Nat) : Goldilocks :=
  dpLutStep rootAt k 8 b

theorem dpLutStep_zero_idx (rootAt : Nat → Goldilocks) (k j : Nat) :
    dpLutStep rootAt k j 0 = Goldilocks.one := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [dpLutStep, Nat.zero_mod, Nat.zero_div]
    exact ih

theorem dpLutStep_lt (rootAt : Nat → Goldilocks) (k j m : Nat) (hm : m < 2 ^ j) :
    dpLutStep rootAt k (j + 1) m = dpLutStep rootAt k j m := by
  have h01 : (0 : Nat) ≠ 1 := by decide
  simp only [dpLutStep, Nat.mod_eq_of_lt hm, Nat.div_eq_of_lt hm, Nat.zero_mod, h01, ↓reduceIte]

theorem dpLutStep_add (rootAt : Nat → Goldilocks) (k j m : Nat) (hm : m < 2 ^ j) :
    dpLutStep rootAt k (j + 1) (m + 2 ^ j) =
      (dpLutStep rootAt k j m).mul (rootAt (8 * k + j + 1)) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hmod : (m + 2 ^ j) % 2 ^ j = m := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  have hdiv : (m + 2 ^ j) / 2 ^ j = 1 := by
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hm]
  simp only [dpLutStep, hmod, hdiv, Nat.one_mod, ↓reduceIte]

theorem dpLutStep_mod (rootAt : Nat → Goldilocks) (k j b : Nat) :
    dpLutStep rootAt k j (b % 2 ^ j) = dpLutStep rootAt k j b := by
  induction j generalizing b with
  | zero => rfl
  | succ j _ =>
    have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
    have hmod : b % 2 ^ (j + 1) % 2 ^ j = b % 2 ^ j := by
      rw [hpow, Nat.mul_comm, Nat.mod_mul_left_mod]
    have hdiv : (b % 2 ^ (j + 1)) / 2 ^ j % 2 = b / 2 ^ j % 2 := by
      rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
    simp only [dpLutStep, hmod, hdiv]

private theorem gl_mul_one_dp (x : Goldilocks) : x.mul Goldilocks.one = x := by
  apply toZMod_injective; simp [gl_toZMod_mul, gl_toZMod_one]

private theorem glPow_mul_dp (x : Goldilocks) (a b : Nat) :
    glPow x (a * b) = glPow (glPow x a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, glPow_add, ih, glPow_succ]

/-- `glPow` matches `Cryptix.CertiWHIR.powBase` (`fieldPow`) identically on `Goldilocks`! -/
theorem glPow_eq_powBase (x : Goldilocks) (n : Nat) :
    glPow x n = powBase x n := by
  have hbits : ∀ (b m : Nat), m < 2 ^ b → fieldPowBits x b m = glPow x m := by
    intro b
    induction b with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0; rfl
    | succ b ih =>
      intro m hm
      unfold fieldPowBits
      have hm2 : m / 2 < 2 ^ b := by rw [Nat.pow_succ] at hm; omega
      rw [ih (m / 2) hm2]
      have hmul : ∀ a c : Goldilocks, (a * c : Goldilocks) = a.mul c := fun _ _ => rfl
      by_cases he : m % 2 = 0
      · simp only [he, ↓reduceIte, hmul, ← glPow_add, show m / 2 + m / 2 = m by omega]
      · simp only [he, ↓reduceIte, hmul, ← glPow_add, ← glPow_succ, show m / 2 + m / 2 + 1 = m by omega]
  unfold powBase fieldPow
  have hltLog2 : n < 2 ^ (Nat.log2 n + 1) := by
    by_cases h0 : n = 0
    · subst h0; decide
    · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
  exact (hbits (Nat.log2 n + 1) n hltLog2).symm

/-- Generic two-adic squaring tower identity: if `r(k + 1)^2 = r(k)` for `k < 32`,
then `r(h)^{2^{h - 1 - m}} = r(m + 1)` for all `m < h ≤ 32`! -/
theorem tower_pow2_eq {r : Nat → Goldilocks}
    (hsq : ∀ k < 32, (r (k + 1)).mul (r (k + 1)) = r k)
    {h m : Nat} (hm : m < h) (hh : h ≤ 32) :
    glPow (r h) (2 ^ (h - 1 - m)) = r (m + 1) := by
  have hd : ∀ d h, d ≤ h → h ≤ 32 → glPow (r h) (2 ^ d) = r (h - d) := by
    intro d
    induction d with
    | zero =>
      intro h _ _
      simp only [Nat.pow_zero, Nat.sub_zero, glPow_succ, glPow_zero, gl_one_mul]
    | succ d ih =>
      intro h hdh hh32
      rw [Nat.pow_succ, glPow_mul_dp, ih h (by omega) hh32]
      have hsub : h - d = (h - (d + 1)) + 1 := by omega
      rw [hsub]
      simp only [glPow_succ, glPow_zero, gl_one_mul]
      exact hsq (h - (d + 1)) (by omega)
  have h1 := hd (h - 1 - m) h (by omega) hh
  rw [show h - (h - 1 - m) = m + 1 by omega] at h1
  exact h1

/-- Linear recurrence characterization of `Cryptix.CertiWHIR.bitRev`. -/
theorem bitRev_go_eq (rem acc val : Nat) :
    bitRev.go rem acc val = acc * 2 ^ rem + bitRev.go rem 0 val := by
  induction rem generalizing acc val with
  | zero => simp [bitRev.go]
  | succ r ih =>
    unfold bitRev.go
    rw [ih, ih (acc := (0 <<< 1) ||| (val &&& 1))]
    have hbit : val &&& 1 = val % 2 := Nat.and_one_is_mod val
    have h0 : (0 <<< 1) ||| (val &&& 1) = val % 2 := by
      rw [Nat.zero_shiftLeft, Nat.zero_or, hbit]
    have hacc : (acc <<< 1) ||| (val &&& 1) = acc * 2 + val % 2 := by
      rw [Nat.shiftLeft_eq, Nat.pow_one, hbit]
      rcases Nat.mod_two_eq_zero_or_one val with h | h
      · rw [h, Nat.or_zero, Nat.add_zero]
      · rw [h]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ i =>
          have h1b : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          rw [h1b, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
          congr 1; omega
    rw [h0, hacc, Nat.pow_succ]
    ring

theorem bitRev_zero (val : Nat) : bitRev val 0 = 0 := rfl

theorem bitRev_succ (val rem : Nat) :
    bitRev val (rem + 1) = (val % 2) * 2 ^ rem + bitRev (val / 2) rem := by
  unfold bitRev
  conv_lhs => unfold bitRev.go
  rw [bitRev_go_eq]
  have h0 : (0 <<< 1) ||| (val &&& 1) = val % 2 := by
    rw [Nat.zero_shiftLeft, Nat.zero_or, Nat.and_one_is_mod]
  have hsh : val >>> 1 = val / 2 := Nat.shiftRight_eq_div_pow val 1
  rw [h0, hsh]

/-- Bit-level product formula: `glPow (r bits) (bitRev idx bits)` equals the product over
`m = 0..31` of `r(m + 1)^{bit_m(idx)}` whenever `bits ≤ 32` and `idx < 2 ^ bits`! -/
private def bitProd (r : Nat → Goldilocks) (off : Nat) : Nat → Nat → Goldilocks
  | 0, _ => Goldilocks.one
  | n + 1, idx =>
    let rest := bitProd r (off + 1) n (idx / 2)
    if idx % 2 = 1 then (r (off + 1)).mul rest else rest

private theorem bitProd_split (r : Nat → Goldilocks) (off a b idx : Nat) :
    bitProd r off (a + b) idx =
      (bitProd r off a idx).mul (bitProd r (off + a) b (idx / 2 ^ a)) := by
  induction a generalizing off idx with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.div_one, bitProd, gl_one_mul]
  | succ a ih =>
    rw [Nat.succ_add]
    conv_lhs => unfold bitProd
    conv_rhs => arg 1; unfold bitProd
    rw [ih (off + 1) (idx / 2), Nat.div_div_eq_div_mul,
        show off + 1 + a = off + (a + 1) by omega,
        show 2 * 2 ^ a = 2 ^ (a + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    dsimp only
    split
    · apply toZMod_injective; simp only [gl_toZMod_mul]; ring
    · rfl

private theorem bitProd_zero (r : Nat → Goldilocks) (off n : Nat) :
    bitProd r off n 0 = Goldilocks.one := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [bitProd, ih]

private theorem bitProd_eq_dpLutStep (r : Nat → Goldilocks) (k j idx : Nat) :
    bitProd r (8 * k) j idx = dpLutStep r k j (idx % 2 ^ j) := by
  induction j generalizing idx with
  | zero => rfl
  | succ j ih =>
    have hsplit := bitProd_split r (8 * k) j 1 idx
    rw [hsplit]
    have h1 : bitProd r (8 * k + j) 1 (idx / 2 ^ j) =
        if (idx / 2 ^ j) % 2 = 1 then r (8 * k + j + 1) else Goldilocks.one := by
      simp only [bitProd, gl_mul_one_dp]
    rw [h1, ih idx]
    have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
    have hmod : idx % 2 ^ (j + 1) % 2 ^ j = idx % 2 ^ j := by rw [hpow, Nat.mul_comm, Nat.mod_mul_left_mod]
    have hdiv : (idx % 2 ^ (j + 1)) / 2 ^ j % 2 = (idx / 2 ^ j) % 2 := by
      rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
    simp only [dpLutStep, hmod, hdiv]
    split
    · rfl
    · rw [gl_mul_one_dp]

private theorem bitProd_eq_glPow_bitRev {r : Nat → Goldilocks}
    (hsq : ∀ k < 32, (r (k + 1)).mul (r (k + 1)) = r k)
    {bits off : Nat} (hb : off + bits ≤ 32) (idx : Nat) :
    bitProd r off bits idx = glPow (r (off + bits)) (bitRev idx bits) := by
  induction bits generalizing off idx with
  | zero =>
    simp [bitProd, bitRev_zero]
  | succ bits ih =>
    unfold bitProd
    rw [bitRev_succ, glPow_add, ih (off := off + 1) (by omega) (idx / 2),
        show off + 1 + bits = off + (bits + 1) by omega]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
    · have h01 : (0 : Nat) ≠ 1 := by decide
      simp only [h0, h01, ↓reduceIte, Nat.zero_mul, glPow_zero, gl_one_mul]
    · simp only [h1, ↓reduceIte, Nat.one_mul]
      have hpow := tower_pow2_eq hsq (h := off + (bits + 1)) (m := off) (by omega) (by omega)
      rw [show off + (bits + 1) - 1 - off = bits by omega] at hpow
      rw [hpow]

/-- **Master Pure Algebraic `4×256` LUT Identity (Generic for ANY Two-Adic Tower):**
For EVERY `bits ≤ 32` and `idx < 2 ^ bits`:
`dpLutVal r 0 b0 * dpLutVal r 1 b1 * dpLutVal r 2 b2 * dpLutVal r 3 b3 = powBase (r bits) (bitRev idx bits)`! -/
theorem dpLutVal_prod_eq_powBase_bitRev_of_sq {r : Nat → Goldilocks}
    (hsq : ∀ k < 32, (r (k + 1)).mul (r (k + 1)) = r k)
    {bits idx : Nat} (hb : bits ≤ 32) (hidx : idx < 2 ^ bits) :
    (((dpLutVal r 0 (idx % 256)).mul
      (dpLutVal r 1 ((idx / 256) % 256))).mul
      (dpLutVal r 2 ((idx / 65536) % 256))).mul
      (dpLutVal r 3 ((idx / 16777216) % 256)) =
      powBase (r bits) (bitRev idx bits) := by
  rw [← glPow_eq_powBase]
  have h32 : bitProd r 0 32 idx = glPow (r bits) (bitRev idx bits) := by
    have hsp := bitProd_split r 0 bits (32 - bits) idx
    rw [show bits + (32 - bits) = 32 by omega] at hsp
    rw [hsp, Nat.div_eq_of_lt hidx, bitProd_zero, gl_mul_one_dp,
        bitProd_eq_glPow_bitRev hsq (off := 0) (by omega) idx, Nat.zero_add]
  rw [← h32]
  have h1 := bitProd_split r 0 8 24 idx
  have h2 := bitProd_split r 8 8 16 (idx / 256)
  have h3 := bitProd_split r 16 8 8 (idx / 65536)
  have hd1 : idx / 256 / 2 ^ 8 = idx / 65536 := by rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.div_div_eq_div_mul]; rfl
  have hd2 : idx / 65536 / 2 ^ 8 = idx / 16777216 := by rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.div_div_eq_div_mul]; rfl
  rw [show (32 : Nat) = 8 + 24 by decide, h1,
      show (24 : Nat) = 8 + 16 by decide, show (0 : Nat) + 8 = 8 by decide, show 2 ^ 8 = 256 by decide, h2,
      show (16 : Nat) = 8 + 8 by decide, show (8 : Nat) + 8 = 16 by decide, hd1, h3,
      show (16 : Nat) + 8 = 24 by decide, hd2]
  have e0 := bitProd_eq_dpLutStep r 0 8 idx
  have e1 := bitProd_eq_dpLutStep r 1 8 (idx / 256)
  have e2 := bitProd_eq_dpLutStep r 2 8 (idx / 65536)
  have e3 := bitProd_eq_dpLutStep r 3 8 (idx / 16777216)
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 by decide, show 8 * 3 = 24 by decide,
    show 2 ^ 8 = 256 by decide] at e0 e1 e2 e3
  unfold dpLutVal
  rw [e0, e1, e2, e3]
  apply toZMod_injective; simp only [gl_toZMod_mul]; ring

/-- **Forward `4×256` LUT Theorem (`dp_t` == `ω_{bits}^{bitrev(idx, bits)}`):** -/
theorem dpLutVal_fwd_prod_eq {bits idx : Nat} (hb : bits ≤ 32) (hidx : idx < 2 ^ bits) :
    (((dpLutVal Goldilocks.twoAdicGenerator 0 (idx % 256)).mul
      (dpLutVal Goldilocks.twoAdicGenerator 1 ((idx / 256) % 256))).mul
      (dpLutVal Goldilocks.twoAdicGenerator 2 ((idx / 65536) % 256))).mul
      (dpLutVal Goldilocks.twoAdicGenerator 3 ((idx / 16777216) % 256)) =
      powBase (Goldilocks.twoAdicGenerator bits) (bitRev idx bits) :=
  dpLutVal_prod_eq_powBase_bitRev_of_sq (r := Goldilocks.twoAdicGenerator) twoAdicGenerator_sq hb hidx

/-- **Inverse `4×256` LUT Theorem (`dp_it` == `(ω_{bits}⁻¹)^{bitrev(idx, bits)}`):** -/
theorem dpLutVal_inv_prod_eq {bits idx : Nat} (hb : bits ≤ 32) (hidx : idx < 2 ^ bits) :
    (((dpLutVal (fun k => (Goldilocks.twoAdicGenerator k).inv) 0 (idx % 256)).mul
      (dpLutVal (fun k => (Goldilocks.twoAdicGenerator k).inv) 1 ((idx / 256) % 256))).mul
      (dpLutVal (fun k => (Goldilocks.twoAdicGenerator k).inv) 2 ((idx / 65536) % 256))).mul
      (dpLutVal (fun k => (Goldilocks.twoAdicGenerator k).inv) 3 ((idx / 16777216) % 256)) =
      powBase (Goldilocks.twoAdicGenerator bits).inv (bitRev idx bits) :=
  dpLutVal_prod_eq_powBase_bitRev_of_sq (r := fun k => (Goldilocks.twoAdicGenerator k).inv) twoAdicGenerator_inv_sq hb hidx

/-- RAM invariant for the populated `4×256` domain-point byte LUTs `dp_t` and `dp_it`. -/
def Hop3DpLutRamInv (mem : Nat → GoldilocksExt5) : Prop :=
  (∀ k < 4, ∀ b < 256,
    mem (Hop3ProdRam.dpT0 + 256 * k + b) =
      GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k b)) ∧
  (∀ k < 4, ∀ b < 256,
    mem (Hop3ProdRam.dpIt0 + 256 * k + b) =
      GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k b))

/-! ## 2. Exact `469e747` Bytecode Emitters (`init_dp`, `sub_h3_domain_point`, `sub_h3_domain_point_fwd`) -/

/-- Exact `init_dp` startup LUT builder (`247` instrs, `232..479`, `hop3_v7_aggr_air.rs:7400-7516`). -/
def emitInitDp (pc : Nat) : List VmInstr :=
  let kLoop := pc + 18
  let jLoop := pc + 51
  let mLoop := pc + 100
  let mDone := pc + 200
  let jDone := pc + 219
  let kDone := pc + 247
  -- Outer init (`18`):
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
   [insMoviNat Hop3ProdRam.dpT0] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
   [insMoviNat Hop3ProdRam.dpIt0] ++ emitStoreR0Abs (Hop3ProdRam.t 2)) ++
  -- `init_dp_k` (`33`):
  (emitLoadAbs (Hop3ProdRam.t 0) ++ emitBeqImm 4 kDone ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0] ++
   emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0] ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++
   [insMoviNat 1] ++ emitStoreR0Abs (Hop3ProdRam.t 4)) ++
  -- `init_dp_j` (`49`):
  (emitLoadAbs (Hop3ProdRam.t 3) ++ emitBeqImm 8 jDone ++
   emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 8 1, insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
   emitLoadIdx Hop3ProdRam.twoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++
   emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 7)) ++
  -- `init_dp_m` (`100`):
  (emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insBeq 2 mDone] ++
   -- `dp_t[k][m + step] = dp_t[k][m] * root` (`41`):
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
   [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
   [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
   [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
   -- `dp_it[k][m + step] = dp_it[k][m] * inv_root` (`41`):
   emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
   [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++
   [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
   emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
   [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
   -- `m++` (`10`):
   emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++ [insJmp mLoop]) ++
  -- `init_dp_md` (`19`):
  (emitLoadAbs (Hop3ProdRam.t 4) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
   emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp jLoop]) ++
  -- `init_dp_jd` (`28`):
  (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 256] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
   emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 256] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
   emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp kLoop])

private theorem emitLoadIdx_len (base idxAddr : Nat) :
    (emitLoadIdx base idxAddr).length = 6 := by
  simp only [emitLoadIdx, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

@[simp] theorem emitInitDp_length (pc : Nat) : (emitInitDp pc).length = 247 := by
  unfold emitInitDp; dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitLoadIdx_len]

/-- Shared body of `sub_h3_domain_point` (`withInv = true`, `123` instrs) and
`sub_h3_domain_point_fwd` (`withInv = false`, `89` instrs), matching `hop3_v7_aggr_air.rs:923-1025`! -/
def emitSubH3DomainPointBody (pc failPc : Nat) (withInv : Bool) : List VmInstr :=
  let okPc := pc + 38
  let lutMul (limb tbl : Nat) : List VmInstr :=
    emitSetReg 1 0 ++ [insLoadMem StdRam.S14, insExt5GetLimb limb, insMovFromR0 1, insLoadMem tbl, insMulR 2, insMovFromR0 2]
  -- Prologue & fail-closed range validation (`bits ≤ 32 ∧ idx < 2^bits`, `38` instrs):
  (emitSetReg 1 0 ++ [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15] ++
   [insLoadMem Ram.ARG0, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc] ++
   [insLoadMem Ram.ARG0, insMovFromR0 2, insMoviNat 32, insSubR 2, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc] ++
   [insLoadMem Ram.ARG1, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc] ++
   [insLoadMem Ram.ARG0, insMovFromR0 2, insMoviNat 32, insBeq 2 okPc] ++
   [insMovToR0 2, insMovFromR0 1, insLoadMem Hop3ProdRam.pow2U64, insSubi 1, insMovFromR0 3] ++
   emitSetReg 1 0 ++
   [insLoadMem Ram.ARG1, insMovFromR0 2, insMovToR0 3, insSubR 2, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 failPc]) ++
  -- Split `idx` into 4 bytes in `S14 = [b3, b2, b1, b0, 0]` (`15` instrs):
  [insLoadMem Ram.ARG1, insSplitU64 splitModeByte, insExt5FromR0,
   insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
   insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
   insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
   insMoviNat 0, insBne 1 failPc, insStoreMem StdRam.S14] ++
  -- Forward LUT product -> `RET0` (`33` instrs):
  ([insExt5GetLimb 3, insMovFromR0 1, insLoadMem Hop3ProdRam.dpT0, insMovFromR0 2] ++
   lutMul 2 Hop3ProdRam.dpT1 ++ lutMul 1 Hop3ProdRam.dpT2 ++ lutMul 0 Hop3ProdRam.dpT3 ++
   emitSetReg 1 0 ++ [insMovToR0 2, insExt5FromR0, insStoreMem Ram.RET0]) ++
  -- Optional inverse LUT product -> `RET1` (`34` instrs):
  (if withInv then
    [insLoadMem StdRam.S14, insExt5GetLimb 3, insMovFromR0 1, insLoadMem Hop3ProdRam.dpIt0, insMovFromR0 2] ++
    lutMul 2 Hop3ProdRam.dpIt1 ++ lutMul 1 Hop3ProdRam.dpIt2 ++ lutMul 0 Hop3ProdRam.dpIt3 ++
    emitSetReg 1 0 ++ [insMovToR0 2, insExt5FromR0, insStoreMem Ram.RET1]
   else []) ++
  -- Epilogue (`3` instrs):
  [insLoadMem StdRam.S15, insMovFromR0 3, insRet]

def emitSubH3DomainPoint (pc failPc : Nat) : List VmInstr :=
  emitSubH3DomainPointBody pc failPc true

def emitSubH3DomainPointFwd (pc failPc : Nat) : List VmInstr :=
  emitSubH3DomainPointBody pc failPc false

@[simp] theorem emitSubH3DomainPoint_length (pc failPc : Nat) :
    (emitSubH3DomainPoint pc failPc).length = 123 := by
  simp [emitSubH3DomainPoint, emitSubH3DomainPointBody, emitSetReg]

@[simp] theorem emitSubH3DomainPointFwd_length (pc failPc : Nat) :
    (emitSubH3DomainPointFwd pc failPc).length = 89 := by
  simp [emitSubH3DomainPointFwd, emitSubH3DomainPointBody, emitSetReg]

/-! ## 3. Machine-Level Hoare Proofs (`exec_emitInitDp`, `exec_subH3DomainPoint*`) -/

section DomainPointProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem lt_ord_dp {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem zero_add_dp {a : Nat} (ha : a < 65536) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_add_ofNat_eq, Nat.zero_add, gl_toNat_ofNat_of_lt (lt_ord_dp ha)]

private theorem codeAt_join_dp {pc : Nat} {xs ys : List VmInstr}
    (hx : CodeAt prog pc xs) (hy : CodeAt prog (pc + xs.length) ys) :
    CodeAt prog pc (xs ++ ys) := by
  intro i hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have h1 := hy (i - xs.length) (by rw [List.length_append] at hi; omega)
    rw [show pc + xs.length + (i - xs.length) = pc + i by omega] at h1
    exact h1

private theorem codeAt_peel_dp {pc nx ny : Nat} {xs ys : List VmInstr}
    (h : CodeAt prog pc (xs ++ ys)) (hlen : (xs ++ ys).length = nx + ny) (hy : ys.length = ny) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hlen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem exec_dp_lut_prod {pc t0 t1 t2 t3 dst : Nat}
    {b0 b1 b2 b3 : Nat} {r : Nat → Goldilocks}
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (ht0 : t0 + 256 < 65536) (ht1 : t1 + 256 < 65536) (ht2 : t2 + 256 < 65536) (ht3 : t3 + 256 < 65536)
    (hdst : dst < 65536)
    (hcode : CodeAt prog pc
      ([insExt5GetLimb 3, insMovFromR0 1, insLoadMem t0, insMovFromR0 2] ++
       (emitSetReg 1 0 ++ [insLoadMem StdRam.S14, insExt5GetLimb 2, insMovFromR0 1, insLoadMem t1, insMulR 2, insMovFromR0 2]) ++
       (emitSetReg 1 0 ++ [insLoadMem StdRam.S14, insExt5GetLimb 1, insMovFromR0 1, insLoadMem t2, insMulR 2, insMovFromR0 2]) ++
       (emitSetReg 1 0 ++ [insLoadMem StdRam.S14, insExt5GetLimb 0, insMovFromR0 1, insLoadMem t3, insMulR 2, insMovFromR0 2]) ++
       emitSetReg 1 0 ++ [insMovToR0 2, insExt5FromR0, insStoreMem dst])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 33)
      (fun st =>
        st.e = ⟨Goldilocks.ofNat b3, Goldilocks.ofNat b2, Goldilocks.ofNat b1, Goldilocks.ofNat b0, Goldilocks.zero⟩ ∧
        st.mem StdRam.S14 = ⟨Goldilocks.ofNat b3, Goldilocks.ofNat b2, Goldilocks.ofNat b1, Goldilocks.ofNat b0, Goldilocks.zero⟩ ∧
        st.mem (t0 + b0) = GoldilocksExt5.embed (dpLutVal r 0 b0) ∧
        st.mem (t1 + b1) = GoldilocksExt5.embed (dpLutVal r 1 b1) ∧
        st.mem (t2 + b2) = GoldilocksExt5.embed (dpLutVal r 2 b2) ∧
        st.mem (t3 + b3) = GoldilocksExt5.embed (dpLutVal r 3 b3))
      (fun st0 st1 =>
        st1.r1 = Goldilocks.ofNat 0 ∧
        st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed
          ((((dpLutVal r 0 b0).mul (dpLutVal r 1 b1)).mul (dpLutVal r 2 b2)).mul (dpLutVal r 3 b3)))) := by
  intro fuel st0 hpc ⟨hE, hS14, hT0, hT1, hT2, hT3⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p4, hcSt, l4⟩ := codeAt_peel_dp hcode (by simp [emitSetReg]) (nx := 30) (ny := 3) rfl
  have ⟨p3, hcSR3, l3⟩ := codeAt_peel_dp p4 l4 (nx := 28) (ny := 2) hSR
  have ⟨p2, hcL3, l2⟩ := codeAt_peel_dp p3 l3 (nx := 20) (ny := 8) (by simp [emitSetReg])
  have ⟨p1, hcL2, l1⟩ := codeAt_peel_dp p2 l2 (nx := 12) (ny := 8) (by simp [emitSetReg])
  have ⟨hcL0, hcL1, _⟩ := codeAt_peel_dp p1 l1 (nx := 4) (ny := 8) (by simp [emitSetReg])
  clear hcode p4 l4 p3 l3 p2 l2 p1 l1
  -- Chunk 0 (`b0`, `4` instrs):
  obtain ⟨f0, st1, hf0, hs0, hpc1, hq1, hrun1⟩ := exec_ext5GetLimb 3 (by decide) (codeAt_head hcL0) fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq2, hrun2⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcL0)) f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcL0))) f1 st2 hpc2 trivial hrun2
  obtain ⟨f3, st4, hf3, hs3, hpc4, hq4, hrun4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcL0)))) f2 st3 hpc3 trivial hrun3
  have ha0 : ((Goldilocks.ofNat b0).add (Goldilocks.ofNat t0)).toNat = t0 + b0 := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (lt_ord_dp (by omega)), Nat.add_comm]
  have hst4 : st4.r2 = dpLutVal r 0 b0 ∧ st4.mem = st0.mem := by
    simp only [hq4, hq3, hq2, hq1, VmState.setReg, hE, ext5GetLimb, ha0, hT0, GoldilocksExt5.embed, and_self]
  -- Helper for one `lutMul` chunk (`8` instrs):
  have hChunk : ∀ {pcC limb tbl bk : Nat} {acc fk : Goldilocks} {fC : Nat} {stC : VmState},
      bk < 256 → tbl + 256 < 65536 → limb < 5 →
      CodeAt prog pcC (emitSetReg 1 0 ++ [insLoadMem StdRam.S14, insExt5GetLimb limb, insMovFromR0 1, insLoadMem tbl, insMulR 2, insMovFromR0 2]) →
      stC.pc = pcC → stC.r2 = acc → stC.mem = st0.mem →
      ext5GetLimb (st0.mem StdRam.S14) limb = Goldilocks.ofNat bk →
      st0.mem (tbl + bk) = GoldilocksExt5.embed fk →
      runMicroVmFuel prog pubIo memSize tape fC stC = some true →
      ∃ f' st', f' < fC ∧ stC.step < st'.step ∧ st'.pc = pcC + 8 ∧
        st'.r2 = acc.mul fk ∧ st'.mem = st0.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro pcC limb tbl bk acc fk fC stC hbk htbl hlimb hc hpcC hr2 hm hlimbEq hTbl hrunC
    have ⟨hcSR, hcTail, _⟩ := codeAt_peel_dp hc (by simp [emitSetReg]) (nx := 2) (ny := 6) rfl
    obtain ⟨g0, sg0, hg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fC stC hpcC trivial hrunC
    obtain ⟨g1, sg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hcTail) g0 sg0 hpcg0 trivial hrung0
    obtain ⟨g2, sg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5GetLimb limb hlimb (codeAt_head (codeAt_tail hcTail)) g1 sg1 hpcg1 trivial hrung1
    obtain ⟨g3, sg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcTail))) g2 sg2 hpcg2 trivial hrung2
    obtain ⟨g4, sg4, hg4, hsg4, hpcg4, ⟨_, hqg4⟩, hrung4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcTail)))) g3 sg3 hpcg3 trivial hrung3
    obtain ⟨g5, sg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcTail))))) g4 sg4 hpcg4 trivial hrung4
    obtain ⟨g6, sg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcTail)))))) g5 sg5 hpcg5 trivial hrung5
    have haK : ((Goldilocks.ofNat bk).add (Goldilocks.ofNat tbl)).toNat = tbl + bk := by
      rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (lt_ord_dp (by omega)), Nat.add_comm]
    have hmulC : fk.mul acc = acc.mul fk := by apply toZMod_injective; simp only [gl_toZMod_mul]; ring
    exact ⟨g6, sg6, by clear * - hg0 hg1 hg2 hg3 hg4 hg5 hg6; omega,
      by clear * - hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6; omega, by clear * - hpcg6; omega,
      by simp only [hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, hqg0, VmState.setReg, VmState.getReg,
           zero_add_dp (a := StdRam.S14) (by decide), hm, hlimbEq, haK, hTbl, GoldilocksExt5.embed, hr2, hmulC],
      by simp only [hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, hqg0, VmState.setReg, hm], hrung6⟩
  obtain ⟨f5, st5, hf5, hs5, hpc5, hr2_5, hm5, hrun5⟩ :=
    hChunk hb1 ht1 (by decide) hcL1 (by clear * - hpc4; omega) hst4.1 hst4.2 (by rw [hS14]; rfl) hT1 hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hr2_6, hm6, hrun6⟩ :=
    hChunk hb2 ht2 (by decide) hcL2 (by clear * - hpc5; omega) hr2_5 hm5 (by rw [hS14]; rfl) hT2 hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hr2_7, hm7, hrun7⟩ :=
    hChunk hb3 ht3 (by decide) hcL3 (by clear * - hpc6; omega) hr2_6 hm6 (by rw [hS14]; rfl) hT3 hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR3 f7 st7 (by clear * - hpc7; omega) trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_movToR0 2 (by decide) (codeAt_head hcSt) f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcSt)) f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨_, hq11⟩, hrun11⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcSt))) f10 st10 hpc10 trivial hrun10
  exact ⟨f11, st11,
    by clear * - hf0 hf1 hf2 hf3 hf5 hf6 hf7 hf8 hf9 hf10 hf11; omega,
    by clear * - hs0 hs1 hs2 hs3 hs5 hs6 hs7 hs8 hs9 hs10 hs11; omega,
    by clear * - hpc11; omega,
    ⟨by simp only [hq11, hq10, hq9, hq8, VmState.setReg],
     by simp only [hq11, hq10, hq9, hq8, VmState.setReg, VmState.getReg, zero_add_dp hdst, hm7, hr2_7]⟩, hrun11⟩

/-- **Certified `sub_h3_domain_point` (`123` instrs) & `sub_h3_domain_point_fwd` (`89` instrs):**
From `Hop3Pow2RamInv` (from `Phase1Fri.exec_emitInitPow2`) and `Hop3DpLutRamInv` (from `exec_emitInitDp`),
ANY accepting execution enforces **`bits ≤ 32 ∧ idx < 2 ^ bits`** fail-closed and writes:
- `RET0 = embed (powBase (Goldilocks.twoAdicGenerator bits) (bitRev idx bits))`,
- (if `withInv = true`) `RET1 = embed (powBase (Goldilocks.twoAdicGenerator bits).inv (bitRev idx bits))`,
preserving `mem` outside `{RET0, RET1, S14, S15}`! -/
theorem exec_subH3DomainPointBody {pc failPc retPc : Nat} {withInv : Bool}
    (hFail : FailTrap prog failPc)
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + (if withInv then 123 else 89) < Goldilocks.order)
    (hcode : CodeAt prog pc (emitSubH3DomainPointBody pc failPc withInv)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st =>
        st.r3 = Goldilocks.ofNat retPc ∧
        (∀ k ≤ 32, st.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))) ∧
        Hop3DpLutRamInv st.mem)
      (fun st0 st1 =>
        let bits := (st0.mem Ram.ARG0).c0.toNat
        let idx  := (st0.mem Ram.ARG1).c0.toNat
        bits ≤ 32 ∧ idx < 2 ^ bits ∧
        st1.mem Ram.RET0 = GoldilocksExt5.embed (powBase (Goldilocks.twoAdicGenerator bits) (bitRev idx bits)) ∧
        (withInv = true →
          st1.mem Ram.RET1 = GoldilocksExt5.embed (powBase (Goldilocks.twoAdicGenerator bits).inv (bitRev idx bits))) ∧
        MemAgreeOn (fun a => a ≠ Ram.RET0 ∧ a ≠ Ram.RET1 ∧ a ≠ StdRam.S14 ∧ a ≠ StdRam.S15) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hPow2, hDpLut⟩ hrun0
  have hlen : (emitSubH3DomainPointBody pc failPc withInv).length = (if withInv then 120 else 86) + 3 := by
    cases withInv <;> simp [emitSubH3DomainPointBody, emitSetReg]
  unfold emitSubH3DomainPointBody at hcode hlen; dsimp only at hcode hlen
  have ⟨p3, hcRet, l3⟩ := codeAt_peel_dp hcode hlen (nx := if withInv then 120 else 86) (ny := 3) rfl
  rw [show (if withInv then 120 else 86) = 86 + (if withInv then 34 else 0) by cases withInv <;> decide] at l3
  have ⟨p2, hcInv, l2⟩ := codeAt_peel_dp p3 l3 (nx := 86) (ny := if withInv then 34 else 0) (by cases withInv <;> simp [emitSetReg])
  have ⟨p1, hcFwd, l1⟩ := codeAt_peel_dp p2 l2 (nx := 53) (ny := 33) (by simp [emitSetReg])
  have ⟨hcVal, hcSpl, _⟩ := codeAt_peel_dp p1 l1 (nx := 38) (ny := 15) rfl
  clear hcode hlen p3 l3 p2 l2 p1 l1
  -- 1. Peel validation block (`38` = `5 + 4 + 7 + 4 + 4 + 5 + 2 + 7`):
  have ⟨v6, hcL7, lv6⟩ := codeAt_peel_dp hcVal (by simp [emitSetReg]) (nx := 31) (ny := 7) rfl
  have ⟨v5, hcLSR, lv5⟩ := codeAt_peel_dp v6 lv6 (nx := 29) (ny := 2) (by simp [emitSetReg])
  have ⟨v4, hcL5, lv4⟩ := codeAt_peel_dp v5 lv5 (nx := 24) (ny := 5) rfl
  have ⟨v3, hcV32, lv3⟩ := codeAt_peel_dp v4 lv4 (nx := 20) (ny := 4) rfl
  have ⟨v2, hcVIdx32, lv2⟩ := codeAt_peel_dp v3 lv3 (nx := 16) (ny := 4) rfl
  have ⟨v1, hcVLe32, lv1⟩ := codeAt_peel_dp v2 lv2 (nx := 9) (ny := 7) rfl
  have ⟨hcVPro, hcVBits32, _⟩ := codeAt_peel_dp v1 lv1 (nx := 5) (ny := 4) rfl
  clear hcVal v6 lv6 v5 lv5 v4 lv4 v3 lv3 v2 lv2 v1 lv1
  -- Save RA in `S15`:
  have ⟨hcProSR, hcPro3, _⟩ := codeAt_peel_dp hcVPro (by simp [emitSetReg]) (nx := 2) (ny := 3) rfl
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcProSR fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcPro3) fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcPro3)) fa1 sta1 hpca1 trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, hqa3⟩, hruna3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPro3))) fa2 sta2 hpca2 trivial hruna2
  have hsta3 : sta3.r1 = Goldilocks.ofNat 0 ∧
      sta3.mem = memWrite st0.mem StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)) := by
    simp only [hqa3, hqa2, hqa1, hqa0, VmState.setReg, VmState.getReg, hr3, zero_add_dp (a := StdRam.S15) (by decide), and_self]
  set bits := (st0.mem Ram.ARG0).c0.toNat
  set idx  := (st0.mem Ram.ARG1).c0.toNat
  -- Check `bits < 2^32`:
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨_, hqb0⟩, hrunb0⟩ := exec_loadMem (codeAt_head hcVBits32) fa3 sta3 (by clear * - hpca3; omega) trivial hruna3
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_splitU64_u32 (codeAt_head (codeAt_tail hcVBits32)) fb0 stb0 hpcb0 trivial hrunb0
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail hcVBits32))) fb1 stb1 hpcb1 trivial hrunb1
  obtain ⟨fb3, stb3, hfb3, hsb3, hrunb3, hbrB32⟩ :=
    exec_bne_split (rs := 1) (target := failPc) (by decide) hFail.lt_order (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcVBits32)))) hpcb2 hrunb2
  rcases hbrB32 with ⟨_, hstb3⟩ | ⟨hEqB32, hstb3⟩
  · exact absurd hrunb3 (hFail.never_accepts (by rw [hstb3]))
  have hbits32 : bits < 2 ^ 32 := by
    simp only [hqb2, hqb1, hqb0, VmState.getReg, hsta3.1, hsta3.2, zero_add_dp (a := Ram.ARG0) (by decide),
      memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide)] at hEqB32
    have hdiv0 := gl_ofNat_inj_of_lt (lt_ord_dp (by decide))
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (gl_toNat_lt_order _)) hEqB32
    have : bits / 2 ^ 32 = 0 := hdiv0.symm
    omega
  have hstb3Eq : stb3.r1 = Goldilocks.ofNat 0 ∧ stb3.mem = sta3.mem := by
    refine ⟨?_, by simp only [hstb3, hqb2, hqb1, hqb0]⟩
    have hr1b : stb3.r1 = stb2.r1 := by simp only [hstb3]
    rw [hr1b]; change stb2.getReg 1 = Goldilocks.ofNat 0; rw [← hEqB32, hqb2]
  -- Check `bits ≤ 32`:
  obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, ⟨_, hqc0⟩, hrunc0⟩ := exec_loadMem (codeAt_head hcVLe32) fb3 stb3 (by rw [hstb3]) trivial hrunb3
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, hqc1, hrunc1⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcVLe32)) fc0 stc0 hpcc0 trivial hrunc0
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_moviNat 32 (codeAt_head (codeAt_tail (codeAt_tail hcVLe32))) fc1 stc1 hpcc1 trivial hrunc1
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, hqc3, hrunc3⟩ := exec_subR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcVLe32)))) fc2 stc2 hpcc2 trivial hrunc2
  have hcVLe32b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcVLe32)))
  obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, hqc4, hrunc4⟩ := exec_splitU64_u32 (codeAt_head hcVLe32b) fc3 stc3 hpcc3 trivial hrunc3
  obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, hqc5, hrunc5⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail hcVLe32b)) fc4 stc4 hpcc4 trivial hrunc4
  obtain ⟨fc6, stc6, hfc6, hsc6, hrunc6, hbrLe32⟩ :=
    exec_bne_split (rs := 1) (target := failPc) (by decide) hFail.lt_order (codeAt_head (codeAt_tail (codeAt_tail hcVLe32b))) hpcc5 hrunc5
  rcases hbrLe32 with ⟨_, hstc6⟩ | ⟨hEqLe32, hstc6⟩
  · exact absurd hrunc6 (hFail.never_accepts (by rw [hstc6]))
  have hbitsLe32 : bits ≤ 32 := by
    have hdiff0 : ((Goldilocks.ofNat 32).sub (st0.mem Ram.ARG0).c0).toNat / 2 ^ 32 = 0 := by
      simp only [hqc5, hqc4, hqc3, hqc2, hqc1, hqc0, VmState.getReg, VmState.setReg, hstb3Eq.1, hstb3Eq.2, hsta3.2,
        zero_add_dp (a := Ram.ARG0) (by decide), memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide)] at hEqLe32
      exact (gl_ofNat_inj_of_lt (lt_ord_dp (by decide))
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (gl_toNat_lt_order _)) hEqLe32).symm
    have hle := (gl_sub_div_two32_eq_zero_iff
      (a := Goldilocks.ofNat 32) (b := (st0.mem Ram.ARG0).c0)
      (by rw [gl_toNat_ofNat_of_lt (lt_ord_dp (by decide))]; decide) hbits32).mp hdiff0
    rw [gl_toNat_ofNat_of_lt (lt_ord_dp (by decide))] at hle
    exact hle
  have hstc6Eq : stc6.r1 = Goldilocks.ofNat 0 ∧ stc6.mem = sta3.mem := by
    refine ⟨?_, by simp only [hstc6, hqc5, hqc4, hqc3, hqc2, hqc1, hqc0, VmState.setReg, hstb3Eq.2]⟩
    have hr1c : stc6.r1 = stc5.r1 := by simp only [hstc6]
    rw [hr1c]; change stc5.getReg 1 = Goldilocks.ofNat 0; rw [← hEqLe32, hqc5]
  -- Check `idx < 2^32`:
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, ⟨_, hqd0⟩, hrund0⟩ := exec_loadMem (codeAt_head hcVIdx32) fc6 stc6 (by rw [hstc6]) trivial hrunc6
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_splitU64_u32 (codeAt_head (codeAt_tail hcVIdx32)) fd0 std0 hpcd0 trivial hrund0
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, hqd2, hrund2⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail hcVIdx32))) fd1 std1 hpcd1 trivial hrund1
  obtain ⟨fd3, std3, hfd3, hsd3, hrund3, hbrI32⟩ :=
    exec_bne_split (rs := 1) (target := failPc) (by decide) hFail.lt_order (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcVIdx32)))) hpcd2 hrund2
  rcases hbrI32 with ⟨_, hstd3⟩ | ⟨hEqI32, hstd3⟩
  · exact absurd hrund3 (hFail.never_accepts (by rw [hstd3]))
  have hidx32 : idx < 2 ^ 32 := by
    simp only [hqd2, hqd1, hqd0, VmState.getReg, hstc6Eq.1, hstc6Eq.2, hsta3.2,
      zero_add_dp (a := Ram.ARG1) (by decide), memWrite_ne (show Ram.ARG1 ≠ StdRam.S15 by decide)] at hEqI32
    have hdiv0 := gl_ofNat_inj_of_lt (lt_ord_dp (by decide))
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (gl_toNat_lt_order _)) hEqI32
    have : idx / 2 ^ 32 = 0 := hdiv0.symm
    omega
  have hstd3Eq : std3.r1 = Goldilocks.ofNat 0 ∧ std3.mem = sta3.mem := by
    refine ⟨?_, by simp only [hstd3, hqd2, hqd1, hqd0, hstc6Eq.2]⟩
    have hr1d : std3.r1 = std2.r1 := by simp only [hstd3]
    rw [hr1d]; change std2.getReg 1 = Goldilocks.ofNat 0; rw [← hEqI32, hqd2]
  -- Check `bits == 32 ∨ idx < 2 ^ bits` (`pc + 20 .. pc + 38`):
  obtain ⟨fe0, ste0, hfe0, hse0, hpce0, ⟨_, hqe0⟩, hrune0⟩ := exec_loadMem (codeAt_head hcV32) fd3 std3 (by rw [hstd3]) trivial hrund3
  obtain ⟨fe1, ste1, hfe1, hse1, hpce1, hqe1, hrune1⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcV32)) fe0 ste0 hpce0 trivial hrune0
  obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_moviNat 32 (codeAt_head (codeAt_tail (codeAt_tail hcV32))) fe1 ste1 hpce1 trivial hrune1
  obtain ⟨fe3, ste3, hfe3, hse3, hrune3, hbr32⟩ :=
    exec_beq_split (rs := 2) (target := pc + 38) (by decide) (by clear * - hpcOrd; cases withInv <;> simp at hpcOrd <;> omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcV32)))) hpce2 hrune2
  have hAtOk : ∃ fOk stOk, fOk ≤ fe3 ∧ ste3.step ≤ stOk.step ∧ stOk.pc = pc + 38 ∧
      idx < 2 ^ bits ∧ stOk.r1 = Goldilocks.ofNat 0 ∧ stOk.mem = sta3.mem ∧
      runMicroVmFuel prog pubIo memSize tape fOk stOk = some true := by
    rcases hbr32 with ⟨hEq32, hste3⟩ | ⟨hNe32, hste3⟩
    · simp only [hqe2, hqe1, hqe0, VmState.getReg, VmState.setReg, hstd3Eq.1, hstd3Eq.2, hsta3.2,
        zero_add_dp (a := Ram.ARG0) (by decide), memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide)] at hEq32
      have hb32 : bits = 32 := (gl_ofNat_inj_of_lt (lt_ord_dp (by decide)) (lt_ord_dp (by omega))
        (by rw [gl_ofNat_toNat]; exact hEq32)).symm
      exact ⟨fe3, ste3, le_refl _, le_refl _, by rw [hste3], by rw [hb32]; exact hidx32,
        by simp only [hste3, hqe2, hqe1, hqe0, VmState.setReg, hstd3Eq.1],
        by simp only [hste3, hqe2, hqe1, hqe0, VmState.setReg, hstd3Eq.2], hrune3⟩
    · simp only [hqe2, hqe1, hqe0, VmState.getReg, VmState.setReg, hstd3Eq.1, hstd3Eq.2, hsta3.2,
        zero_add_dp (a := Ram.ARG0) (by decide), memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide)] at hNe32
      have hbLt32 : bits < 32 := by
        by_contra hge
        have : bits = 32 := by omega
        exact hNe32 (by rw [← gl_ofNat_toNat (st0.mem Ram.ARG0).c0]; change Goldilocks.ofNat 32 = Goldilocks.ofNat bits; rw [this])
      have hste3Eq : ste3.r2 = Goldilocks.ofNat bits ∧ ste3.mem = sta3.mem := by
        refine ⟨?_, by simp only [hste3, hqe2, hqe1, hqe0, VmState.setReg, hstd3Eq.2]⟩
        simp only [hste3, hqe2, hqe1, hqe0, VmState.setReg, hstd3Eq.1, hstd3Eq.2, hsta3.2,
          zero_add_dp (a := Ram.ARG0) (by decide), memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide)]
        exact (gl_ofNat_toNat _).symm
      obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_movToR0 2 (by decide) (codeAt_head hcL5) fe3 ste3 (by rw [hste3]) trivial hrune3
      obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcL5)) fg0 stg0 hpcg0 trivial hrung0
      obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, ⟨_, hqg2⟩, hrung2⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcL5))) fg1 stg1 hpcg1 trivial hrung1
      obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_subi 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcL5)))) fg2 stg2 hpcg2 trivial hrung2
      obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcL5))))) fg3 stg3 hpcg3 trivial hrung3
      have hPow2Pos : 1 ≤ 2 ^ bits := Nat.one_le_pow _ _ (by decide)
      have hPow2Lt32 : 2 ^ bits < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hbLt32
      have hPow2Ord : 2 ^ bits < Goldilocks.order := Nat.lt_trans hPow2Lt32 gl_two32_lt_order
      have hSub1 : (Goldilocks.ofNat (2 ^ bits)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (2 ^ bits - 1) := by
        apply toZMod_injective
        rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
        have hcast : ((2 ^ bits - 1 : Nat) : ZMod Goldilocks.order) + ((1 : Nat) : ZMod Goldilocks.order) =
            ((2 ^ bits : Nat) : ZMod Goldilocks.order) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hPow2Pos]
        rw [← hcast]; ring
      have hAddrP2 : ((Goldilocks.ofNat bits).add (Goldilocks.ofNat Hop3ProdRam.pow2U64)).toNat = Hop3ProdRam.pow2U64 + bits := by
        rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (lt_ord_dp (by unfold Hop3ProdRam.pow2U64; omega)), Nat.add_comm]
      have hstg4 : stg4.r3 = Goldilocks.ofNat (2 ^ bits - 1) ∧ stg4.mem = sta3.mem := by
        simp only [hqg4, hqg3, hqg2, hqg1, hqg0, VmState.setReg, VmState.getReg, hste3Eq.1, hste3Eq.2, hsta3.2,
          hAddrP2, memWrite_ne (show Hop3ProdRam.pow2U64 + bits ≠ StdRam.S15 by unfold Hop3ProdRam.pow2U64 StdRam.S15; omega),
          hPow2 bits hbitsLe32, GoldilocksExt5.embed, hSub1, and_self]
      obtain ⟨fh0, sth0, hfh0, hsh0, hpch0, hqh0, hrunh0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcLSR fg4 stg4 (by clear * - hpcg4; omega) trivial hrung4
      obtain ⟨fh1, sth1, hfh1, hsh1, hpch1, ⟨_, hqh1⟩, hrunh1⟩ := exec_loadMem (codeAt_head hcL7) fh0 sth0 hpch0 trivial hrunh0
      obtain ⟨fh2, sth2, hfh2, hsh2, hpch2, hqh2, hrunh2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcL7)) fh1 sth1 hpch1 trivial hrunh1
      obtain ⟨fh3, sth3, hfh3, hsh3, hpch3, hqh3, hrunh3⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcL7))) fh2 sth2 hpch2 trivial hrunh2
      obtain ⟨fh4, sth4, hfh4, hsh4, hpch4, hqh4, hrunh4⟩ := exec_subR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcL7)))) fh3 sth3 hpch3 trivial hrunh3
      have hcL7b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcL7)))
      obtain ⟨fh5, sth5, hfh5, hsh5, hpch5, hqh5, hrunh5⟩ := exec_splitU64_u32 (codeAt_head hcL7b) fh4 sth4 hpch4 trivial hrunh4
      obtain ⟨fh6, sth6, hfh6, hsh6, hpch6, hqh6, hrunh6⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail hcL7b)) fh5 sth5 hpch5 trivial hrunh5
      obtain ⟨fh7, sth7, hfh7, hsh7, hrunh7, hbrIdx⟩ :=
        exec_bne_split (rs := 1) (target := failPc) (by decide) hFail.lt_order (codeAt_head (codeAt_tail (codeAt_tail hcL7b))) hpch6 hrunh6
      rcases hbrIdx with ⟨_, hsth7⟩ | ⟨hEqIdx, hsth7⟩
      · exact absurd hrunh7 (hFail.never_accepts (by rw [hsth7]))
      have hidxLt : idx < 2 ^ bits := by
        have hdiv0 : ((Goldilocks.ofNat (2 ^ bits - 1)).sub (st0.mem Ram.ARG1).c0).toNat / 2 ^ 32 = 0 := by
          simp only [hqh6, hqh5, hqh4, hqh3, hqh2, hqh1, hqh0, VmState.setReg, VmState.getReg, hstg4.1, hstg4.2, hsta3.2,
            zero_add_dp (a := Ram.ARG1) (by decide), memWrite_ne (show Ram.ARG1 ≠ StdRam.S15 by decide)] at hEqIdx
          exact (gl_ofNat_inj_of_lt (lt_ord_dp (by decide))
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (gl_toNat_lt_order _)) hEqIdx).symm
        have hle := (gl_sub_div_two32_eq_zero_iff
          (a := Goldilocks.ofNat (2 ^ bits - 1)) (b := (st0.mem Ram.ARG1).c0)
          (by rw [gl_toNat_ofNat_of_lt (by omega)]; omega) hidx32).mp hdiv0
        rw [gl_toNat_ofNat_of_lt (by omega)] at hle
        omega
      have hr1h7 : sth7.r1 = Goldilocks.ofNat 0 := by
        have h1 : sth7.r1 = sth6.r1 := by simp only [hsth7]
        rw [h1]; change sth6.getReg 1 = Goldilocks.ofNat 0; rw [← hEqIdx, hqh6]
      exact ⟨fh7, sth7,
        by clear * - hfg0 hfg1 hfg2 hfg3 hfg4 hfh0 hfh1 hfh2 hfh3 hfh4 hfh5 hfh6 hfh7; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsg4 hsh0 hsh1 hsh2 hsh3 hsh4 hsh5 hsh6 hsh7; omega,
        by rw [hsth7], hidxLt, hr1h7,
        by simp only [hsth7, hqh6, hqh5, hqh4, hqh3, hqh2, hqh1, hqh0, VmState.setReg, hstg4.2], hrunh7⟩
  obtain ⟨fOk, stOk, hfOk, hsOk, hpcOk, hidxLt, hr1Ok, hmOk, hrunOk⟩ := hAtOk
  -- 2. Split `idx` into 4 bytes in `S14 = [b3, b2, b1, b0, 0]` (`pc + 38 .. pc + 53`, `15` instrs):
  have ⟨hcS7, hcS8⟩ := codeAt_split (show CodeAt prog (pc + 38)
    ([insLoadMem Ram.ARG1, insSplitU64 splitModeByte, insExt5FromR0,
      insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0, insMovToR0 1] ++
     [insSplitU64 splitModeByte, insExt5MulXAddR0, insMovToR0 1,
      insSplitU64 splitModeByte, insExt5MulXAddR0, insMoviNat 0, insBne 1 failPc, insStoreMem StdRam.S14])
    from hcSpl) (n := 7) rfl
  obtain ⟨fs0, sts0, hfs0, hss0, hpcs0, ⟨_, hqs0⟩, hruns0⟩ := exec_loadMem (codeAt_head hcS7) fOk stOk hpcOk trivial hrunOk
  obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, hqs1, hruns1⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcS7)) fs0 sts0 hpcs0 trivial hruns0
  obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, hqs2, hruns2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcS7))) fs1 sts1 hpcs1 trivial hruns1
  obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, hqs3, hruns3⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcS7)))) fs2 sts2 hpcs2 trivial hruns2
  have hcS7b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcS7)))
  obtain ⟨fs4, sts4, hfs4, hss4, hpcs4, hqs4, hruns4⟩ := exec_splitU64_byte (codeAt_head hcS7b) fs3 sts3 hpcs3 trivial hruns3
  have hsts4 : sts4.r0 = Goldilocks.ofNat ((idx / 256) % 256) ∧ sts4.r1 = Goldilocks.ofNat (idx / 65536) ∧
      sts4.e = GoldilocksExt5.embed (Goldilocks.ofNat (idx % 256)) ∧ sts4.mem = sta3.mem := by
    simp only [hqs4, hqs3, hqs2, hqs1, hqs0, VmState.getReg, hr1Ok, hmOk, hsta3.2,
      zero_add_dp (a := Ram.ARG1) (by decide), memWrite_ne (show Ram.ARG1 ≠ StdRam.S15 by decide)]
    change Goldilocks.ofNat ((Goldilocks.ofNat (idx / 256)).toNat % 256) = Goldilocks.ofNat (idx / 256 % 256) ∧
      Goldilocks.ofNat ((Goldilocks.ofNat (idx / 256)).toNat / 256) = Goldilocks.ofNat (idx / 65536) ∧
      GoldilocksExt5.embed (Goldilocks.ofNat (idx % 256)) = GoldilocksExt5.embed (Goldilocks.ofNat (idx % 256)) ∧
      True
    rw [gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx32) gl_two32_lt_order),
        Nat.div_div_eq_div_mul]
    exact ⟨rfl, rfl, rfl, trivial⟩
  obtain ⟨fs5, sts5, hfs5, hss5, hpcs5, hqs5, hruns5⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail hcS7b)) fs4 sts4 hpcs4 (by show sts4.e.c4 = Goldilocks.zero; rw [hsts4.2.2.1]; rfl) hruns4
  obtain ⟨fs6, sts6, hfs6, hss6, hpcs6, hqs6, hruns6⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcS7b))) fs5 sts5 hpcs5 trivial hruns5
  obtain ⟨fs7, sts7, hfs7, hss7, hpcs7, hqs7, hruns7⟩ := exec_splitU64_byte (codeAt_head hcS8) fs6 sts6 (by clear * - hpcs6; omega) trivial hruns6
  have hsts7 : sts7.r0 = Goldilocks.ofNat ((idx / 65536) % 256) ∧ sts7.r1 = Goldilocks.ofNat (idx / 16777216) ∧
      sts7.e = ⟨Goldilocks.ofNat ((idx / 256) % 256), Goldilocks.ofNat (idx % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      sts7.mem = sta3.mem := by
    simp only [hqs7, hqs6, hqs5, VmState.getReg, hsts4.1, hsts4.2.1, hsts4.2.2.1, hsts4.2.2.2, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx32) gl_two32_lt_order),
      Nat.div_div_eq_div_mul, show 65536 * 256 = 16777216 by decide, and_self]
  obtain ⟨fs8, sts8, hfs8, hss8, hpcs8, hqs8, hruns8⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail hcS8)) fs7 sts7 hpcs7 (by show sts7.e.c4 = Goldilocks.zero; rw [hsts7.2.2.1]) hruns7
  obtain ⟨fs9, sts9, hfs9, hss9, hpcs9, hqs9, hruns9⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcS8))) fs8 sts8 hpcs8 trivial hruns8
  obtain ⟨fs10, sts10, hfs10, hss10, hpcs10, hqs10, hruns10⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcS8)))) fs9 sts9 hpcs9 trivial hruns9
  have hcS8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcS8)))
  have hsts10 : sts10.r0 = Goldilocks.ofNat ((idx / 16777216) % 256) ∧ sts10.r1 = Goldilocks.ofNat 0 ∧
      sts10.e = ⟨Goldilocks.ofNat ((idx / 65536) % 256), Goldilocks.ofNat ((idx / 256) % 256),
        Goldilocks.ofNat (idx % 256), Goldilocks.zero, Goldilocks.zero⟩ ∧ sts10.mem = sta3.mem := by
    simp only [hqs10, hqs9, hqs8, VmState.getReg, hsts7.1, hsts7.2.1, hsts7.2.2.1, hsts7.2.2.2,
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx32) gl_two32_lt_order),
      Nat.div_div_eq_div_mul, show 16777216 * 256 = 2 ^ 32 by decide, Nat.div_eq_of_lt hidx32, and_self]
  obtain ⟨fs11, sts11, hfs11, hss11, hpcs11, hqs11, hruns11⟩ :=
    exec_ext5MulXAddR0 (codeAt_head hcS8b) fs10 sts10 hpcs10 (by show sts10.e.c4 = Goldilocks.zero; rw [hsts10.2.2.1]) hruns10
  obtain ⟨fs12, sts12, hfs12, hss12, hpcs12, hqs12, hruns12⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail hcS8b)) fs11 sts11 hpcs11 trivial hruns11
  obtain ⟨fs13, sts13, hfs13, hss13, hruns13, hbrQ3⟩ :=
    exec_bne_split (rs := 1) (target := failPc) (by decide) hFail.lt_order (codeAt_head (codeAt_tail (codeAt_tail hcS8b))) hpcs12 hruns12
  rcases hbrQ3 with ⟨_, hsts13⟩ | ⟨_, hsts13⟩
  · exact absurd hruns13 (hFail.never_accepts (by rw [hsts13]))
  obtain ⟨fs14, sts14, hfs14, hss14, hpcs14, ⟨_, hqs14⟩, hruns14⟩ :=
    exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcS8b)))) fs13 sts13 (by rw [hsts13]) trivial hruns13
  set bytesCell : GoldilocksExt5 :=
    ⟨Goldilocks.ofNat ((idx / 16777216) % 256), Goldilocks.ofNat ((idx / 65536) % 256),
     Goldilocks.ofNat ((idx / 256) % 256), Goldilocks.ofNat (idx % 256), Goldilocks.zero⟩
  have hsts14 : sts14.e = bytesCell ∧ sts14.mem = memWrite sta3.mem StdRam.S14 bytesCell := by
    simp only [hqs14, hsts13, hqs12, hqs11, hsts10.1, hsts10.2.1, hsts10.2.2.1, hsts10.2.2.2,
      zero_add_dp (a := StdRam.S14) (by decide), bytesCell, and_self]
  -- 3. Forward LUT product -> `RET0` (`pc + 53 .. pc + 86`):
  have hb0 : idx % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : (idx / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : (idx / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : (idx / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hDpAt14 : ∀ a, StdRam.APP_BASE ≤ a → sts14.mem a = st0.mem a := fun a ha => by
    rw [hsts14.2, memWrite_ne (by unfold StdRam.S14 StdRam.APP_BASE at *; omega),
        hsta3.2, memWrite_ne (by unfold StdRam.S15 StdRam.APP_BASE at *; omega)]
  obtain ⟨ff, stf, hff, hsf, hpcf, ⟨hr1f, hmf⟩, hrunf⟩ :=
    exec_dp_lut_prod (pc := pc + 53) (t0 := Hop3ProdRam.dpT0) (t1 := Hop3ProdRam.dpT1)
      (t2 := Hop3ProdRam.dpT2) (t3 := Hop3ProdRam.dpT3) (dst := Ram.RET0)
      (r := Goldilocks.twoAdicGenerator) hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide) (by decide)
      hcFwd fs14 sts14 (by clear * - hpcs14; omega)
      ⟨hsts14.1, by rw [hsts14.2, memWrite_same],
       by rw [hDpAt14 _ (by unfold Hop3ProdRam.dpT0 StdRam.APP_BASE; omega)]; exact hDpLut.1 0 (by decide) _ hb0,
       by rw [hDpAt14 _ (by unfold Hop3ProdRam.dpT1 StdRam.APP_BASE; omega)]; exact hDpLut.1 1 (by decide) _ hb1,
       by rw [hDpAt14 _ (by unfold Hop3ProdRam.dpT2 StdRam.APP_BASE; omega)]; exact hDpLut.1 2 (by decide) _ hb2,
       by rw [hDpAt14 _ (by unfold Hop3ProdRam.dpT3 StdRam.APP_BASE; omega)]; exact hDpLut.1 3 (by decide) _ hb3⟩ hruns14
  -- 4. Optional inverse LUT product (`pc + 86 .. pc + 120`) + epilogue (`3` instrs):
  cases withInv with
  | false =>
    obtain ⟨fr0, str0, hfr0, hsr0, hpcr0, ⟨_, hqr0⟩, hrunr0⟩ := exec_loadMem (codeAt_head hcRet) ff stf hpcf trivial hrunf
    obtain ⟨fr1, str1, hfr1, hsr1, hpcr1, hqr1, hrunr1⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcRet)) fr0 str0 hpcr0 trivial hrunr0
    have hRa : str1.r3 = Goldilocks.ofNat retPc ∧ str1.mem = stf.mem := by
      simp only [hqr1, hqr0, VmState.setReg, hr1f, zero_add_dp (a := StdRam.S15) (by decide),
        hmf, memWrite_ne (show StdRam.S15 ≠ Ram.RET0 by decide),
        hsts14.2, memWrite_ne (show StdRam.S15 ≠ StdRam.S14 by decide), hsta3.2, memWrite_same,
        GoldilocksExt5.embed, and_self]
    obtain ⟨fr2, str2, hfr2, hsr2, hpcr2, hqr2, hrunr2⟩ :=
      exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail hcRet))) fr1 str1 hpcr1 hRa.1 hrunr1
    have hme : str2.mem = stf.mem := by rw [hqr2, hRa.2]
    exact ⟨fr2, str2,
      by clear * - hfa0 hfa1 hfa2 hfa3 hfb0 hfb1 hfb2 hfb3 hfc0 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfd0 hfd1 hfd2 hfd3 hfe0 hfe1 hfe2 hfe3 hfOk hfs0 hfs1 hfs2 hfs3 hfs4 hfs5 hfs6 hfs7 hfs8 hfs9 hfs10 hfs11 hfs12 hfs13 hfs14 hff hfr0 hfr1 hfr2; omega,
      by clear * - hsa0 hsa1 hsa2 hsa3 hsb0 hsb1 hsb2 hsb3 hsc0 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsd0 hsd1 hsd2 hsd3 hse0 hse1 hse2 hse3 hsOk hss0 hss1 hss2 hss3 hss4 hss5 hss6 hss7 hss8 hss9 hss10 hss11 hss12 hss13 hss14 hsf hsr0 hsr1 hsr2; omega,
      hpcr2, ⟨hbitsLe32, hidxLt,
        by rw [hme, hmf, memWrite_same, dpLutVal_fwd_prod_eq hbitsLe32 hidxLt],
        fun h => absurd h (by decide),
        fun a ⟨h1, _, h3, h4⟩ => by rw [hme, hmf, memWrite_ne h1, hsts14.2, memWrite_ne h3, hsta3.2, memWrite_ne h4]⟩, hrunr2⟩
  | true =>
    obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, ⟨_, hqi0⟩, hruni0⟩ := exec_loadMem (codeAt_head hcInv) ff stf hpcf trivial hrunf
    have hsti0 : sti0.e = bytesCell ∧ sti0.mem = stf.mem := by
      simp only [hqi0, hr1f, zero_add_dp (a := StdRam.S14) (by decide), hmf,
        memWrite_ne (show StdRam.S14 ≠ Ram.RET0 by decide), hsts14.2, memWrite_same, and_self]
    obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, ⟨hr1i, hmi⟩, hruni1⟩ :=
      exec_dp_lut_prod (pc := pc + 87) (t0 := Hop3ProdRam.dpIt0) (t1 := Hop3ProdRam.dpIt1)
        (t2 := Hop3ProdRam.dpIt2) (t3 := Hop3ProdRam.dpIt3) (dst := Ram.RET1)
        (r := fun k => (Goldilocks.twoAdicGenerator k).inv) hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (codeAt_tail hcInv) fi0 sti0 hpci0
        ⟨hsti0.1, by rw [hsti0.2, hmf, memWrite_ne (by decide), hsts14.2, memWrite_same],
         by rw [hsti0.2, hmf, memWrite_ne (by unfold Hop3ProdRam.dpIt0 Ram.RET0; omega), hDpAt14 _ (by unfold Hop3ProdRam.dpIt0 StdRam.APP_BASE; omega)]; exact hDpLut.2 0 (by decide) _ hb0,
         by rw [hsti0.2, hmf, memWrite_ne (by unfold Hop3ProdRam.dpIt1 Ram.RET0; omega), hDpAt14 _ (by unfold Hop3ProdRam.dpIt1 StdRam.APP_BASE; omega)]; exact hDpLut.2 1 (by decide) _ hb1,
         by rw [hsti0.2, hmf, memWrite_ne (by unfold Hop3ProdRam.dpIt2 Ram.RET0; omega), hDpAt14 _ (by unfold Hop3ProdRam.dpIt2 StdRam.APP_BASE; omega)]; exact hDpLut.2 2 (by decide) _ hb2,
         by rw [hsti0.2, hmf, memWrite_ne (by unfold Hop3ProdRam.dpIt3 Ram.RET0; omega), hDpAt14 _ (by unfold Hop3ProdRam.dpIt3 StdRam.APP_BASE; omega)]; exact hDpLut.2 3 (by decide) _ hb3⟩ hruni0
    obtain ⟨fr0, str0, hfr0, hsr0, hpcr0, ⟨_, hqr0⟩, hrunr0⟩ := exec_loadMem (codeAt_head hcRet) fi1 sti1 (by clear * - hpci1; simp only [↓reduceIte]; omega) trivial hruni1
    obtain ⟨fr1, str1, hfr1, hsr1, hpcr1, hqr1, hrunr1⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcRet)) fr0 str0 hpcr0 trivial hrunr0
    have hRa : str1.r3 = Goldilocks.ofNat retPc ∧ str1.mem = sti1.mem := by
      simp only [hqr1, hqr0, VmState.setReg, hr1i, zero_add_dp (a := StdRam.S15) (by decide),
        hmi, memWrite_ne (show StdRam.S15 ≠ Ram.RET1 by decide), hsti0.2,
        hmf, memWrite_ne (show StdRam.S15 ≠ Ram.RET0 by decide),
        hsts14.2, memWrite_ne (show StdRam.S15 ≠ StdRam.S14 by decide), hsta3.2, memWrite_same,
        GoldilocksExt5.embed, and_self]
    obtain ⟨fr2, str2, hfr2, hsr2, hpcr2, hqr2, hrunr2⟩ :=
      exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail hcRet))) fr1 str1 hpcr1 hRa.1 hrunr1
    have hme : str2.mem = sti1.mem := by rw [hqr2, hRa.2]
    exact ⟨fr2, str2,
      by clear * - hfa0 hfa1 hfa2 hfa3 hfb0 hfb1 hfb2 hfb3 hfc0 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfd0 hfd1 hfd2 hfd3 hfe0 hfe1 hfe2 hfe3 hfOk hfs0 hfs1 hfs2 hfs3 hfs4 hfs5 hfs6 hfs7 hfs8 hfs9 hfs10 hfs11 hfs12 hfs13 hfs14 hff hfi0 hfi1 hfr0 hfr1 hfr2; omega,
      by clear * - hsa0 hsa1 hsa2 hsa3 hsb0 hsb1 hsb2 hsb3 hsc0 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsd0 hsd1 hsd2 hsd3 hse0 hse1 hse2 hse3 hsOk hss0 hss1 hss2 hss3 hss4 hss5 hss6 hss7 hss8 hss9 hss10 hss11 hss12 hss13 hss14 hsf hsi0 hsi1 hsr0 hsr1 hsr2; omega,
      hpcr2, ⟨hbitsLe32, hidxLt,
        by rw [hme, hmi, memWrite_ne (by decide), hsti0.2, hmf, memWrite_same, dpLutVal_fwd_prod_eq hbitsLe32 hidxLt],
        fun _ => by rw [hme, hmi, memWrite_same, dpLutVal_inv_prod_eq hbitsLe32 hidxLt],
        fun a ⟨h1, h2, h3, h4⟩ => by rw [hme, hmi, memWrite_ne h2, hsti0.2, hmf, memWrite_ne h1, hsts14.2, memWrite_ne h3, hsta3.2, memWrite_ne h4]⟩, hrunr2⟩

private def DpFrame (a : Nat) : Prop :=
  ¬ (Hop3ProdRam.dpT0 ≤ a ∧ a < Hop3ProdRam.dpT0 + 1024) ∧
  ¬ (Hop3ProdRam.dpIt0 ≤ a ∧ a < Hop3ProdRam.dpIt0 + 1024) ∧
  ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)

private theorem exec_dp_writeBlock {pcB baseAddr mulAddr baseVal mVal stepVal : Nat}
    {valM mulF : Goldilocks}
    (hba : baseAddr < 65536) (hma : mulAddr < 65536) (hsum : baseVal + mVal + stepVal < 65536)
    (hne8 : baseAddr ≠ Hop3ProdRam.t 8)
    (hc : CodeAt prog pcB (
      emitLoadAbs baseAddr ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs mulAddr ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs baseAddr ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0])) :
    ExecLeadsP prog pubIo memSize tape pcB (pcB + 41)
      (fun st =>
        st.mem baseAddr = GoldilocksExt5.embed (Goldilocks.ofNat baseVal) ∧
        st.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat mVal) ∧
        st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat stepVal) ∧
        st.mem mulAddr = GoldilocksExt5.embed mulF ∧
        st.mem (baseVal + mVal) = GoldilocksExt5.embed valM)
      (fun stB st' =>
        st'.mem = memWrite (memWrite stB.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed (valM.mul mulF)))
          (baseVal + mVal + stepVal) (GoldilocksExt5.embed (valM.mul mulF))) := by
  intro fB stB hpcB ⟨hB, h7, h4, hM, hVM⟩ hrunB
  have hcSplit : CodeAt prog pcB (
      (emitLoadAbs baseAddr ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
       [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs mulAddr ++
       [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8)) ++
      (emitLoadAbs baseAddr ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
       [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
       emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0])) := by
    simpa only [List.append_assoc] using hc
  have ⟨hcL, hcR⟩ := codeAt_split hcSplit (n := 20) (by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨l4, hcSt8, ll4⟩ := codeAt_peel_dp hcL (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 15) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨l3, hcMul, ll3⟩ := codeAt_peel_dp l4 ll4 (nx := 14) (ny := 1) rfl
  have ⟨l2, hcLdM, ll2⟩ := codeAt_peel_dp l3 ll3 (nx := 11) (ny := 3) (emitLoadAbs_len _)
  have ⟨l1, hc4a, ll1⟩ := codeAt_peel_dp l2 ll2 (nx := 7) (ny := 4) rfl
  have ⟨l0, hcLd7a, ll0⟩ := codeAt_peel_dp l1 ll1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLdBa, hcMv2a, _⟩ := codeAt_peel_dp l0 ll0 (nx := 3) (ny := 1) rfl
  obtain ⟨u0, su0, hu0, hsu0, hpcu0, hqu0, hrunu0⟩ := exec_emitLoadAbs (lt_ord_dp hba) hcLdBa fB stB hpcB trivial hrunB
  obtain ⟨u1, su1, hu1, hsu1, hpcu1, hqu1, hrunu1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2a) u0 su0 hpcu0 trivial hrunu0
  obtain ⟨u2, su2, hu2, hsu2, hpcu2, hqu2, hrunu2⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcLd7a u1 su1 hpcu1 trivial hrunu1
  obtain ⟨u3, su3, hu3, hsu3, hpcu3, hqu3, hrunu3⟩ := exec_addR 2 (by decide) (codeAt_head hc4a) u2 su2 hpcu2 trivial hrunu2
  obtain ⟨u4, su4, hu4, hsu4, hpcu4, hqu4, hrunu4⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hc4a)) u3 su3 hpcu3 trivial hrunu3
  obtain ⟨u5, su5, hu5, hsu5, hpcu5, ⟨_, hqu5⟩, hrunu5⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hc4a))) u4 su4 hpcu4 trivial hrunu4
  obtain ⟨u6, su6, hu6, hsu6, hpcu6, hqu6, hrunu6⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4a)))) u5 su5 hpcu5 trivial hrunu5
  obtain ⟨u7, su7, hu7, hsu7, hpcu7, hqu7, hrunu7⟩ := exec_emitLoadAbs (lt_ord_dp hma) hcLdM u6 su6 (by clear * - hpcu6; omega) trivial hrunu6
  obtain ⟨u8, su8, hu8, hsu8, hpcu8, hqu8, hrunu8⟩ := exec_mulR 2 (by decide) (codeAt_head hcMul) u7 su7 hpcu7 trivial hrunu7
  obtain ⟨u9, su9, hu9, hsu9, hpcu9, hqu9, hrunu9⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcSt8 u8 su8 hpcu8 trivial hrunu8
  have haBMn : (((Goldilocks.ofNat mVal).add (Goldilocks.ofNat baseVal)).add (Goldilocks.ofNat 0)).toNat = baseVal + mVal := by
    rw [gl_ofNat_zero, gl_add_zero, gl_add_ofNat_eq, Nat.add_comm, gl_toNat_ofNat_of_lt (lt_ord_dp (by omega))]
  have hmulC : mulF.mul valM = valM.mul mulF := by apply toZMod_injective; simp only [gl_toZMod_mul]; ring
  have hsu5Eq : su5.r0 = valM ∧ su5.mem = stB.mem := by
    simp only [hqu5, hqu4, hqu3, hqu2, hqu1, hqu0, VmState.setReg, VmState.getReg, hB, h7, haBMn, hVM, GoldilocksExt5.embed, and_self]
  have hmu9 : su9.mem = memWrite stB.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed (valM.mul mulF)) := by
    simp only [hqu9, hqu8, hqu7, hqu6, VmState.setReg, VmState.getReg, hsu5Eq.1, hsu5Eq.2, hM, GoldilocksExt5.embed, hmulC]
  have ⟨r5, hc4b, lr5⟩ := codeAt_peel_dp hcR (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 17) (ny := 4) rfl
  have ⟨r4, hcLd8, lr4⟩ := codeAt_peel_dp r5 lr5 (nx := 14) (ny := 3) (emitLoadAbs_len _)
  have ⟨r3, hcAdd2, lr3⟩ := codeAt_peel_dp r4 lr4 (nx := 12) (ny := 2) rfl
  have ⟨r2, hcLd4, lr2⟩ := codeAt_peel_dp r3 lr3 (nx := 9) (ny := 3) (emitLoadAbs_len _)
  have ⟨r1, hcAdd1, lr1⟩ := codeAt_peel_dp r2 lr2 (nx := 7) (ny := 2) rfl
  have ⟨r0, hcLd7b, lr0⟩ := codeAt_peel_dp r1 lr1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLdBb, hcMv2b, _⟩ := codeAt_peel_dp r0 lr0 (nx := 3) (ny := 1) rfl
  obtain ⟨v0, sv0, hv0, hsv0, hpcv0, hqv0, hrunv0⟩ := exec_emitLoadAbs (lt_ord_dp hba) hcLdBb u9 su9 (by clear * - hpcu9; omega) trivial hrunu9
  obtain ⟨v1, sv1, hv1, hsv1, hpcv1, hqv1, hrunv1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2b) v0 sv0 hpcv0 trivial hrunv0
  obtain ⟨v2, sv2, hv2, hsv2, hpcv2, hqv2, hrunv2⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcLd7b v1 sv1 hpcv1 trivial hrunv1
  obtain ⟨v3, sv3, hv3, hsv3, hpcv3, hqv3, hrunv3⟩ := exec_addR 2 (by decide) (codeAt_head hcAdd1) v2 sv2 hpcv2 trivial hrunv2
  obtain ⟨v4, sv4, hv4, hsv4, hpcv4, hqv4, hrunv4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcAdd1)) v3 sv3 hpcv3 trivial hrunv3
  have hsv4Eq : sv4.r2 = (Goldilocks.ofNat mVal).add (Goldilocks.ofNat baseVal) ∧ sv4.mem = su9.mem := by
    simp only [hqv4, hqv3, hqv2, hqv1, hqv0, VmState.setReg, VmState.getReg, hmu9,
      memWrite_ne hne8, memWrite_ne (show Hop3ProdRam.t 7 ≠ Hop3ProdRam.t 8 by decide), hB, h7, GoldilocksExt5.embed, and_self]
  obtain ⟨v5, sv5, hv5, hsv5, hpcv5, hqv5, hrunv5⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcLd4 v4 sv4 (by clear * - hpcv4; omega) trivial hrunv4
  obtain ⟨v6, sv6, hv6, hsv6, hpcv6, hqv6, hrunv6⟩ := exec_addR 2 (by decide) (codeAt_head hcAdd2) v5 sv5 hpcv5 trivial hrunv5
  obtain ⟨v7, sv7, hv7, hsv7, hpcv7, hqv7, hrunv7⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcAdd2)) v6 sv6 hpcv6 trivial hrunv6
  have hsv7Eq : sv7.r2 = (Goldilocks.ofNat stepVal).add ((Goldilocks.ofNat mVal).add (Goldilocks.ofNat baseVal)) ∧ sv7.mem = su9.mem := by
    simp only [hqv7, hqv6, hqv5, VmState.setReg, VmState.getReg, hsv4Eq.1, hsv4Eq.2, hmu9,
      memWrite_ne (show Hop3ProdRam.t 4 ≠ Hop3ProdRam.t 8 by decide), h4, GoldilocksExt5.embed, and_self]
  obtain ⟨v8, sv8, hv8, hsv8, hpcv8, hqv8, hrunv8⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcLd8 v7 sv7 (by clear * - hpcv7; omega) trivial hrunv7
  obtain ⟨v9, sv9, hv9, hsv9, hpcv9, hqv9, hrunv9⟩ := exec_ext5FromR0 (codeAt_head hc4b) v8 sv8 hpcv8 trivial hrunv8
  obtain ⟨v10, sv10, hv10, hsv10, hpcv10, hqv10, hrunv10⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hc4b)) v9 sv9 hpcv9 trivial hrunv9
  obtain ⟨v11, sv11, hv11, hsv11, hpcv11, hqv11, hrunv11⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hc4b))) v10 sv10 hpcv10 trivial hrunv10
  obtain ⟨v12, sv12, hv12, hsv12, hpcv12, ⟨_, hqv12⟩, hrunv12⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4b)))) v11 sv11 hpcv11 trivial hrunv11
  have haBMS : (((Goldilocks.ofNat stepVal).add ((Goldilocks.ofNat mVal).add (Goldilocks.ofNat baseVal))).add (Goldilocks.ofNat 0)).toNat =
      baseVal + mVal + stepVal := by
    rw [gl_ofNat_zero, gl_add_zero, gl_add_ofNat_eq, gl_add_ofNat_eq,
        gl_toNat_ofNat_of_lt (lt_ord_dp (n := stepVal + (mVal + baseVal)) (by clear * - hsum; omega))]; omega
  exact ⟨v12, sv12,
    by clear * - hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv12; omega,
    by clear * - hsu0 hsu1 hsu2 hsu3 hsu4 hsu5 hsu6 hsu7 hsu8 hsu9 hsv0 hsv1 hsv2 hsv3 hsv4 hsv5 hsv6 hsv7 hsv8 hsv9 hsv10 hsv11 hsv12; omega,
    by clear * - hpcv12; omega,
    by simp only [hqv12, hqv11, hqv10, hqv9, hqv8, VmState.setReg, VmState.getReg, hsv7Eq.1, hsv7Eq.2,
         hmu9, memWrite_same, GoldilocksExt5.embed, haBMS], hrunv12⟩

private theorem exec_dp_inc9 {pcI addr delta oldV : Nat}
    (ha : addr < 65536)
    (hc : CodeAt prog pcI (emitLoadAbs addr ++ [insAddi delta] ++ emitStoreR0Abs addr)) :
    ExecLeadsP prog pubIo memSize tape pcI (pcI + 9)
      (fun st => st.mem addr = GoldilocksExt5.embed (Goldilocks.ofNat oldV))
      (fun stI st' => st'.mem = memWrite stI.mem addr (GoldilocksExt5.embed (Goldilocks.ofNat (oldV + delta)))) := by
  intro fI stI hpcI hM hrunI
  have ⟨p0, hcSt, l0⟩ := codeAt_peel_dp hc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcLd, hcAdd, _⟩ := codeAt_peel_dp p0 l0 (nx := 3) (ny := 1) rfl
  obtain ⟨w0, sw0, hw0, hsw0, hpcw0, hqw0, hrunw0⟩ := exec_emitLoadAbs (lt_ord_dp ha) hcLd fI stI hpcI trivial hrunI
  obtain ⟨w1, sw1, hw1, hsw1, hpcw1, hqw1, hrunw1⟩ := exec_addi delta (codeAt_head hcAdd) w0 sw0 hpcw0 trivial hrunw0
  obtain ⟨w2, sw2, hw2, hsw2, hpcw2, hqw2, hrunw2⟩ := exec_emitStoreR0Abs (lt_ord_dp ha) hcSt w1 sw1 hpcw1 trivial hrunw1
  exact ⟨w2, sw2, by clear * - hw0 hw1 hw2; omega, by clear * - hsw0 hsw1 hsw2; omega, by clear * - hpcw2; omega,
    by simp only [hqw2, hqw1, hqw0, hM, GoldilocksExt5.embed, gl_add_ofNat_eq], hrunw2⟩

private theorem exec_dp_set1 {pcS addr baseV : Nat}
    (ha : addr < 65536) (hb : baseV < 65536)
    (hc : CodeAt prog pcS (emitLoadAbs addr ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0])) :
    ExecLeadsP prog pubIo memSize tape pcS (pcS + 7)
      (fun st => st.mem addr = GoldilocksExt5.embed (Goldilocks.ofNat baseV))
      (fun stS st' => st'.mem = memWrite stS.mem baseV (GoldilocksExt5.embed Goldilocks.one)) := by
  intro fS stS hpcS hM hrunS
  have ⟨hcL, hc4, _⟩ := codeAt_peel_dp hc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 3) (ny := 4) rfl
  obtain ⟨x0, sx0, hx0, hsx0, hpcx0, hqx0, hrunx0⟩ := exec_emitLoadAbs (lt_ord_dp ha) hcL fS stS hpcS trivial hrunS
  obtain ⟨x1, sx1, hx1, hsx1, hpcx1, hqx1, hrunx1⟩ := exec_movFromR0 1 (by decide) (codeAt_head hc4) x0 sx0 hpcx0 trivial hrunx0
  obtain ⟨x2, sx2, hx2, hsx2, hpcx2, hqx2, hrunx2⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail hc4)) x1 sx1 hpcx1 trivial hrunx1
  obtain ⟨x3, sx3, hx3, hsx3, hpcx3, hqx3, hrunx3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc4))) x2 sx2 hpcx2 trivial hrunx2
  obtain ⟨x4, sx4, hx4, hsx4, hpcx4, ⟨_, hqx4⟩, hrunx4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4)))) x3 sx3 hpcx3 trivial hrunx3
  have ha0 : ((Goldilocks.ofNat baseV).add (Goldilocks.ofNat 0)).toNat = baseV := by
    rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (lt_ord_dp hb)]
  exact ⟨x4, sx4, by clear * - hx0 hx1 hx2 hx3 hx4; omega, by clear * - hsx0 hsx1 hsx2 hsx3 hsx4; omega,
    by clear * - hpcx4; omega,
    by simp only [hqx4, hqx3, hqx2, hqx1, hqx0, VmState.setReg, hM, GoldilocksExt5.embed, ha0]; rfl, hrunx4⟩

private theorem exec_dp_mLoop {pcM k j : Nat}
    (hpcOrd : pcM + 100 < Goldilocks.order) (hkLt : k < 4) (hjLt : j < 8)
    (hcMLoop : CodeAt prog pcM (
      emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insBeq 2 (pcM + 100)] ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++ [insJmp pcM])) :
    ExecLeadsS prog pubIo memSize tape pcM (pcM + 100)
      (fun sm =>
        sm.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
        sm.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
        sm.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
        sm.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
        sm.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j)) ∧
        sm.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)) ∧
        sm.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)).inv ∧
        sm.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ b < 2 ^ j,
          sm.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep Goldilocks.twoAdicGenerator k j b) ∧
          sm.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep (fun i => (Goldilocks.twoAdicGenerator i).inv) k j b)) ∧
        (∀ k' < k, ∀ b < 256,
          sm.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
          sm.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)))
      (fun sm0 sm1 =>
        sm1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
        sm1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
        sm1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
        sm1.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
        sm1.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j)) ∧
        (∀ b < 2 ^ (j + 1),
          sm1.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep Goldilocks.twoAdicGenerator k (j + 1) b) ∧
          sm1.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep (fun i => (Goldilocks.twoAdicGenerator i).inv) k (j + 1) b)) ∧
        (∀ k' < k, ∀ b < 256,
          sm1.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
          sm1.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
        MemAgreeOn DpFrame sm0.mem sm1.mem) := by
  intro fuel sm0 hpcM0 ⟨hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hCur0, hPrev0⟩ hrun0
  have hcMR : CodeAt prog pcM (
      (emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insBeq 2 (pcM + 100)]) ++
      ((emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
        [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
        [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
        emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
        [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
        emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0]) ++
       ((emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
         [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++
         [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
         emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
         [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
         emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0]) ++
        ((emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 7)) ++ [insJmp pcM])))) := by
    simpa only [List.append_assoc] using hcMLoop
  have ⟨hcMGuard, mr1⟩ := codeAt_split hcMR (n := 8) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨hcMT, mr2⟩ := codeAt_split mr1 (n := 41) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨hcMIt, mr3⟩ := codeAt_split (codeAt_reidx (pcM + 49) mr2 (by clear * -; omega)) (n := 41) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨hcMInc, hcMJmpR⟩ := codeAt_split (codeAt_reidx (pcM + 90) mr3 (by clear * -; omega)) (n := 9) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have hcMJmp := codeAt_reidx (pcM + 99) hcMJmpR (by clear * -; omega)
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_dp hcMGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd7, lg1⟩ := codeAt_peel_dp g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLd4, hcGMv2, _⟩ := codeAt_peel_dp g1 lg1 (nx := 3) (ny := 1) rfl
  clear hcMLoop hcMR mr1 mr2 mr3 hcMJmpR hcMGuard g2 lg2 g1 lg1
  have hStepLe128 : 2 ^ j ≤ 128 := by
    change 2 ^ j ≤ 2 ^ 7; exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have h2j1Le256 : 2 ^ (j + 1) ≤ 256 := by
    change 2 ^ (j + 1) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  let MInv : VmState → Prop := fun sm =>
    ∃ m : Nat, m ≤ 2 ^ j ∧
      sm.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      sm.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
      sm.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
      sm.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
      sm.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j)) ∧
      sm.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)) ∧
      sm.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)).inv ∧
      sm.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat m) ∧
      (∀ b < 2 ^ j + m,
        sm.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep Goldilocks.twoAdicGenerator k (j + 1) b) ∧
        sm.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep (fun i => (Goldilocks.twoAdicGenerator i).inv) k (j + 1) b)) ∧
      (∀ k' < k, ∀ b < 256,
        sm.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
        sm.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
      MemAgreeOn DpFrame sm0.mem sm.mem
  let MDone : VmState → Prop := fun sm =>
    sm.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
    sm.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
    sm.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
    sm.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
    sm.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j)) ∧
    (∀ b < 2 ^ (j + 1),
      sm.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep Goldilocks.twoAdicGenerator k (j + 1) b) ∧
      sm.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep (fun i => (Goldilocks.twoAdicGenerator i).inv) k (j + 1) b)) ∧
    (∀ k' < k, ∀ b < 256,
      sm.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
      sm.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
    MemAgreeOn DpFrame sm0.mem sm.mem
  have hMStep : ∀ (fm : Nat) (sm : VmState), sm.pc = pcM → MInv sm →
      runMicroVmFuel prog pubIo memSize tape fm sm = some true →
      (∃ f' s', f' ≤ fm ∧ sm.step ≤ s'.step ∧ s'.pc = pcM + 100 ∧ MDone s' ∧
        runMicroVmFuel prog pubIo memSize tape f' s' = some true) ∨
      (∃ f' s', f' < fm ∧ sm.step < s'.step ∧ s'.pc = pcM ∧ MInv s' ∧
        (∀ sEnd, MDone sEnd → MDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' s' = some true) := by
    intro fm sm hpcM ⟨m, hmLe, hmT0, hmT1, hmT2, hmT3, hmT4, hmT5, hmT6, hmT7, hmCur, hmPrev, hmFr⟩ hrunM
    obtain ⟨fm0, stm0, hfm0, hsm0, hpcm0, hqm0, hrunm0⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcGLd4 fm sm hpcM trivial hrunM
    obtain ⟨fm1, stm1, hfm1, hsm1, hpcm1, hqm1, hrunm1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) fm0 stm0 hpcm0 trivial hrunm0
    obtain ⟨fm2, stm2, hfm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcGLd7 fm1 stm1 hpcm1 trivial hrunm1
    obtain ⟨fm3, stm3, hfm3, hsm3, hrunm3, hbrM⟩ :=
      exec_beq_split (rs := 2) (target := pcM + 100) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpcm2 hrunm2
    rcases hbrM with ⟨hmEq, hstm3⟩ | ⟨hmNe, hstm3⟩
    · simp only [hqm2, hqm1, hqm0, VmState.setReg, VmState.getReg, hmT4, hmT7, GoldilocksExt5.embed] at hmEq
      have hmeq : m = 2 ^ j := gl_ofNat_inj_of_lt (lt_ord_dp (by omega)) (lt_ord_dp (by omega)) hmEq
      subst hmeq
      have h2j : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      have hm3 : stm3.mem = sm.mem := by simp only [hstm3, hqm2, hqm1, hqm0, VmState.setReg]
      exact Or.inl ⟨fm3, stm3, by clear * - hfm0 hfm1 hfm2 hfm3; omega, by clear * - hsm0 hsm1 hsm2 hsm3; omega,
        by rw [hstm3], ⟨by rw [hm3, hmT0], by rw [hm3, hmT1], by rw [hm3, hmT2], by rw [hm3, hmT3], by rw [hm3, hmT4],
          fun b hb => by rw [hm3]; exact hmCur b (by omega),
          fun k' hk' b hb => by rw [hm3]; exact hmPrev k' hk' b hb,
          fun a ha => by rw [hm3, hmFr a ha]⟩, hrunm3⟩
    · simp only [hqm2, hqm1, hqm0, VmState.setReg, VmState.getReg, hmT4, hmT7, GoldilocksExt5.embed] at hmNe
      have hmLt : m < 2 ^ j := by
        by_contra hge
        have hme : m = 2 ^ j := by omega
        exact hmNe (congrArg Goldilocks.ofNat hme)
      have hm3 : stm3.mem = sm.mem := by simp only [hstm3, hqm2, hqm1, hqm0, VmState.setReg]
      have hValT : sm.mem (Hop3ProdRam.dpT0 + 256 * k + m) = GoldilocksExt5.embed (dpLutStep Goldilocks.twoAdicGenerator k j m) := by
        have h := (hmCur m (by omega)).1; rw [dpLutStep_lt _ _ _ _ hmLt] at h; exact h
      have hValIt : sm.mem (Hop3ProdRam.dpIt0 + 256 * k + m) = GoldilocksExt5.embed (dpLutStep (fun i => (Goldilocks.twoAdicGenerator i).inv) k j m) := by
        have h := (hmCur m (by omega)).2; rw [dpLutStep_lt _ _ _ _ hmLt] at h; exact h
      obtain ⟨fw1, stw1, hfw1, hsw1, hpcw1, hmw1, hrunw1⟩ :=
        exec_dp_writeBlock (baseVal := Hop3ProdRam.dpT0 + 256 * k) (mVal := m) (stepVal := 2 ^ j)
          (by decide) (by decide) (by unfold Hop3ProdRam.dpT0; omega) (by decide) hcMT
          fm3 stm3 (by rw [hstm3])
          ⟨by rw [hm3, hmT1], by rw [hm3, hmT7], by rw [hm3, hmT4], by rw [hm3, hmT5], by rw [hm3, hValT]⟩ hrunm3
      obtain ⟨fw2, stw2, hfw2, hsw2, hpcw2, hmw2, hrunw2⟩ :=
        exec_dp_writeBlock (baseVal := Hop3ProdRam.dpIt0 + 256 * k) (mVal := m) (stepVal := 2 ^ j)
          (by decide) (by decide) (by unfold Hop3ProdRam.dpIt0; omega) (by decide) hcMIt
          fw1 stw1 (by clear * - hpcw1; omega)
          ⟨by rw [hmw1, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), memWrite_ne (by decide), hm3, hmT2],
           by rw [hmw1, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), memWrite_ne (by decide), hm3, hmT7],
           by rw [hmw1, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), memWrite_ne (by decide), hm3, hmT4],
           by rw [hmw1, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), memWrite_ne (by decide), hm3, hmT6],
           by rw [hmw1, memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega), memWrite_ne (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega), hm3, hValIt]⟩ hrunw1
      obtain ⟨fw3, stw3, hfw3, hsw3, hpcw3, hmw3, hrunw3⟩ :=
        exec_dp_inc9 (oldV := m) (by decide) hcMInc fw2 stw2 (by clear * - hpcw2; omega)
          (by dsimp only; rw [hmw2, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), memWrite_ne (by decide),
                  hmw1, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), memWrite_ne (by decide), hm3, hmT7]) hrunw2
      obtain ⟨fw4, stw4, hfw4, hsw4, hpcw4, hqw4, hrunw4⟩ :=
        exec_jmp (pc := pcM + 99) (target := pcM) (by clear * - hpcOrd; omega) (codeAt_head hcMJmp) fw3 stw3 (by clear * - hpcw3; omega) trivial hrunw3
      have hKeepM : ∀ a, a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 8 →
          a ≠ Hop3ProdRam.dpT0 + 256 * k + m + 2 ^ j → a ≠ Hop3ProdRam.dpIt0 + 256 * k + m + 2 ^ j →
          stw4.mem a = sm.mem a := fun a h1 h2 h3 h4 => by
        rw [hqw4, hmw3, memWrite_ne h1, hmw2, memWrite_ne h4, memWrite_ne h2, hmw1, memWrite_ne h3, memWrite_ne h2, hm3]
      refine Or.inr ⟨fw4, stw4,
        by clear * - hfm0 hfm1 hfm2 hfm3 hfw1 hfw2 hfw3 hfw4; omega,
        by clear * - hsm0 hsm1 hsm2 hsm3 hsw1 hsw2 hsw3 hsw4; omega,
        hpcw4, ⟨m + 1, by omega,
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT0],
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT1],
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT2],
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT3],
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT4],
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT5],
          by rw [hKeepM _ (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), hmT6],
          by rw [hqw4, hmw3, memWrite_same], ?_, ?_, ?_⟩, fun _ h => h, hrunw4⟩
      · intro b hb
        by_cases hbeq : b = 2 ^ j + m
        · subst hbeq
          refine ⟨?_, ?_⟩
          · rw [hqw4, hmw3, memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmw2, memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega),
                memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmw1, show Hop3ProdRam.dpT0 + 256 * k + (2 ^ j + m) = Hop3ProdRam.dpT0 + 256 * k + m + 2 ^ j by omega,
                memWrite_same, show 2 ^ j + m = m + 2 ^ j by omega, dpLutStep_add _ _ _ _ hmLt]
          · rw [hqw4, hmw3, memWrite_ne (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmw2, show Hop3ProdRam.dpIt0 + 256 * k + (2 ^ j + m) = Hop3ProdRam.dpIt0 + 256 * k + m + 2 ^ j by omega,
                memWrite_same, show 2 ^ j + m = m + 2 ^ j by omega, dpLutStep_add _ _ _ _ hmLt]
        · refine ⟨?_, ?_⟩
          · rw [hKeepM _ (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                (by omega) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega)]
            exact (hmCur b (by omega)).1
          · rw [hKeepM _ (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega) (by omega)]
            exact (hmCur b (by omega)).2
      · intro k' hk' b hb
        refine ⟨?_, ?_⟩
        · rw [hKeepM _ (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
              (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
              (by omega) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega)]
          exact (hmPrev k' hk' b hb).1
        · rw [hKeepM _ (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
              (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
              (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega) (by omega)]
          exact (hmPrev k' hk' b hb).2
      · intro a ⟨h1, h2, h3⟩
        rw [hKeepM a (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
            (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
            (fun h => h1 (by rw [h]; omega)) (fun h => h2 (by rw [h]; omega)), hmFr a ⟨h1, h2, h3⟩]
  have hMInv0 : MInv sm0 :=
    ⟨0, Nat.zero_le _, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7,
     fun b hb => by
       have hbl : b < 2 ^ j := by omega
       exact ⟨by rw [dpLutStep_lt _ _ _ _ hbl]; exact (hCur0 b hbl).1,
              by rw [dpLutStep_lt _ _ _ _ hbl]; exact (hCur0 b hbl).2⟩,
     hPrev0, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := pcM) (pcExit := pcM + 100) MInv (fun _ s => MDone s) hMStep fuel sm0 hpcM0 hMInv0 hrun0

private theorem exec_dp_jLoop {pcJ k : Nat}
    (hpcOrd : pcJ + 168 < Goldilocks.order) (hkLt : k < 4)
    (hcJLoop : CodeAt prog pcJ (
      emitLoadAbs (Hop3ProdRam.t 3) ++ emitBeqImm 8 (pcJ + 168) ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 8 1, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
      emitLoadIdx Hop3ProdRam.twoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++
      emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 7)))
    (hcMLoop : CodeAt prog (pcJ + 49) (
      emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insBeq 2 (pcJ + 49 + 100)] ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++ [insJmp (pcJ + 49)]))
    (hcMd : CodeAt prog (pcJ + 149) (
      emitLoadAbs (Hop3ProdRam.t 4) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp pcJ])) :
    ExecLeadsS prog pubIo memSize tape pcJ (pcJ + 168)
      (fun sj =>
        (∀ i ≤ 32, sj.mem (Hop3ProdRam.twoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i)) ∧
        (∀ i ≤ 32, sj.mem (Hop3ProdRam.invTwoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i).inv) ∧
        sj.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
        sj.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
        sj.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
        sj.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        sj.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        sj.mem (Hop3ProdRam.dpT0 + 256 * k) = GoldilocksExt5.embed Goldilocks.one ∧
        sj.mem (Hop3ProdRam.dpIt0 + 256 * k) = GoldilocksExt5.embed Goldilocks.one ∧
        (∀ k' < k, ∀ b < 256,
          sj.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
          sj.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)))
      (fun sj0 sj1 =>
        sj1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
        sj1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
        sj1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
        (∀ b < 256,
          sj1.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k b) ∧
          sj1.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k b)) ∧
        (∀ k' < k, ∀ b < 256,
          sj1.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
          sj1.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
        MemAgreeOn DpFrame sj0.mem sj1.mem) := by
  intro fuel sj0 hpcJ0 ⟨hRoots, hInvRoots, hT0, hT1, hT2, hT3, hT4, hDp0, hDpI0, hPrev0⟩ hrun0
  have hLenJ : (emitLoadAbs (Hop3ProdRam.t 3) ++ emitBeqImm 8 (pcJ + 168) ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 8 1, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
      emitLoadIdx Hop3ProdRam.twoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++
      emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 7)).length = 49 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitLoadIdx_len]
  have hLenMd : (emitLoadAbs (Hop3ProdRam.t 4) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp pcJ]).length = 19 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]
  have ⟨j8, hcJSt7, lj8⟩ := codeAt_peel_dp hcJLoop hLenJ (nx := 44) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨j7, hcJM7, lj7⟩ := codeAt_peel_dp j8 lj8 (nx := 43) (ny := 1) rfl
  have ⟨j6, hcJSt6, lj6⟩ := codeAt_peel_dp j7 lj7 (nx := 38) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨j5, hcJLI, lj5⟩ := codeAt_peel_dp j6 lj6 (nx := 32) (ny := 6) (emitLoadIdx_len _ _)
  have ⟨j4, hcJSt5, lj4⟩ := codeAt_peel_dp j5 lj5 (nx := 27) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨j3, hcJLR, lj3⟩ := codeAt_peel_dp j4 lj4 (nx := 21) (ny := 6) (emitLoadIdx_len _ _)
  have ⟨j2, hcJSt9, lj2⟩ := codeAt_peel_dp j3 lj3 (nx := 16) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨j1c, hcQIAdd, lj1c⟩ := codeAt_peel_dp j2 lj2 (nx := 15) (ny := 1) rfl
  have ⟨j1b, hcQILd3, lj1b⟩ := codeAt_peel_dp j1c lj1c (nx := 12) (ny := 3) (emitLoadAbs_len _)
  have ⟨j1a, hcQIScMv, lj1a⟩ := codeAt_peel_dp j1b lj1b (nx := 10) (ny := 2) rfl
  have ⟨j1, hcQILd0, lj1⟩ := codeAt_peel_dp j1a lj1a (nx := 7) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcJLd3, hcJBeq, _⟩ := codeAt_peel_dp j1 lj1 (nx := 3) (ny := 4) (emitBeqImm_len _ _)
  have ⟨md2, hcMdJmp, lmd2⟩ := codeAt_peel_dp hcMd hLenMd (nx := 18) (ny := 1) rfl
  have ⟨md1, hcMdSt3s, lmd1⟩ := codeAt_peel_dp md2 lmd2 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨md0b, hcMdAdd3, lmd0b⟩ := codeAt_peel_dp md1 lmd1 (nx := 12) (ny := 1) rfl
  have ⟨md0a, hcMdLd3, lmd0a⟩ := codeAt_peel_dp md0b lmd0b (nx := 9) (ny := 3) (emitLoadAbs_len _)
  have ⟨md0, hcMdSt4s, lmd0⟩ := codeAt_peel_dp md0a lmd0a (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcMdLd4, hcMdSc4, _⟩ := codeAt_peel_dp md0 lmd0 (nx := 3) (ny := 1) rfl
  clear hcJLoop hcMd hLenJ hLenMd j8 lj8 j7 lj7 j6 lj6 j5 lj5 j4 lj4 j3 lj3 j2 lj2 j1c lj1c j1b lj1b j1a lj1a j1 lj1 md2 lmd2 md1 lmd1 md0b lmd0b md0a lmd0a md0 lmd0
  let JInv : VmState → Prop := fun sj =>
    ∃ j : Nat, j ≤ 8 ∧
      sj.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      sj.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
      sj.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
      sj.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
      sj.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ j)) ∧
      (∀ b < 2 ^ j,
        sj.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep Goldilocks.twoAdicGenerator k j b) ∧
        sj.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutStep (fun i => (Goldilocks.twoAdicGenerator i).inv) k j b)) ∧
      (∀ k' < k, ∀ b < 256,
        sj.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
        sj.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
      MemAgreeOn DpFrame sj0.mem sj.mem
  let JDone : VmState → Prop := fun sj =>
    sj.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
    sj.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
    sj.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
    (∀ b < 256,
      sj.mem (Hop3ProdRam.dpT0 + 256 * k + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k b) ∧
      sj.mem (Hop3ProdRam.dpIt0 + 256 * k + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k b)) ∧
    (∀ k' < k, ∀ b < 256,
      sj.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
      sj.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
    MemAgreeOn DpFrame sj0.mem sj.mem
  have hJStep : ∀ (fj : Nat) (sj : VmState), sj.pc = pcJ → JInv sj →
      runMicroVmFuel prog pubIo memSize tape fj sj = some true →
      (∃ f' s', f' ≤ fj ∧ sj.step ≤ s'.step ∧ s'.pc = pcJ + 168 ∧ JDone s' ∧
        runMicroVmFuel prog pubIo memSize tape f' s' = some true) ∨
      (∃ f' s', f' < fj ∧ sj.step < s'.step ∧ s'.pc = pcJ ∧ JInv s' ∧
        (∀ sEnd, JDone sEnd → JDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' s' = some true) := by
    intro fj sj hpcJ ⟨j, hjLe, hjT0, hjT1, hjT2, hjT3, hjT4, hjCur, hjPrev, hjFr⟩ hrunJ
    obtain ⟨fj0, stj0, hfj0, hsj0, hpcj0, hqj0, hrunj0⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcJLd3 fj sj hpcJ trivial hrunJ
    obtain ⟨fj1, stj1, hfj1, hsj1, hrunj1, hbrJ⟩ :=
      exec_emitBeqImm_split (pc := pcJ + 3) (val := 8) (target := pcJ + 168) (by clear * - hpcOrd; omega) hcJBeq hpcj0 hrunj0
    rcases hbrJ with ⟨hjEq8, hstj1⟩ | ⟨hjNe8, hstj1⟩
    · simp only [hqj0, hjT3, GoldilocksExt5.embed] at hjEq8
      have hj8 : j = 8 := gl_ofNat_inj_of_lt (lt_ord_dp (n := j) (by omega)) (lt_ord_dp (by decide)) hjEq8
      subst hj8
      have hmJ : stj1.mem = sj.mem := by simp only [hstj1, hqj0]
      exact Or.inl ⟨fj1, stj1, by clear * - hfj0 hfj1; omega, by clear * - hsj0 hsj1; omega,
        by rw [hstj1], ⟨by rw [hmJ, hjT0], by rw [hmJ, hjT1], by rw [hmJ, hjT2],
          fun b hb => by rw [hmJ]; exact hjCur b hb,
          fun k' hk' b hb => by rw [hmJ]; exact hjPrev k' hk' b hb,
          fun a ha => by rw [hmJ, hjFr a ha]⟩, hrunj1⟩
    · simp only [hqj0, hjT3, GoldilocksExt5.embed] at hjNe8
      have hjLt : j < 8 := by
        by_contra hge
        have hje : j = 8 := by omega
        exact hjNe8 (congrArg Goldilocks.ofNat hje)
      have hmJ1 : stj1.mem = sj.mem := by simp only [hstj1, hqj0]
      have h2jLe128 : 2 ^ j ≤ 128 := by
        change 2 ^ j ≤ 2 ^ 7; exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      have h2j1Le256 : 2 ^ (j + 1) ≤ 256 := by
        change 2 ^ (j + 1) ≤ 2 ^ 8; exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcQILd0 fj1 stj1 (by rw [hstj1]) trivial hrunj1
      obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_scaleR0 8 1 (codeAt_head hcQIScMv) fp0 stp0 hpcp0 trivial hrunp0
      obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcQIScMv)) fp1 stp1 hpcp1 trivial hrunp1
      obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, hqp3, hrunp3⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcQILd3 fp2 stp2 hpcp2 trivial hrunp2
      obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, hqp4, hrunp4⟩ := exec_addR 2 (by decide) (codeAt_head hcQIAdd) fp3 stp3 hpcp3 trivial hrunp3
      obtain ⟨fp5, stp5, hfp5, hsp5, hpcp5, hqp5, hrunp5⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcJSt9 fp4 stp4 hpcp4 trivial hrunp4
      have hmp5 : stp5.mem = memWrite sj.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed (Goldilocks.ofNat (8 * k + j + 1))) := by
        simp only [hqp5, hqp4, hqp3, hqp2, hqp1, hqp0, VmState.setReg, VmState.getReg, hmJ1, hjT0, hjT3,
          GoldilocksExt5.embed, gl_mul_ofNat_eq, gl_add_ofNat_eq, show j + (8 * k + 1) = 8 * k + j + 1 by omega]
      have hT9_5 : (stp5.mem (Hop3ProdRam.t 9)).c0.toNat = 8 * k + j + 1 := by
        rw [hmp5, memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_dp (by omega))
      obtain ⟨fp6, stp6, hfp6, hsp6, hpcp6, ⟨_, _, hr0p6, hmp6, _, _⟩, hrunp6⟩ :=
        exec_emitLoadIdx (lt_ord_dp (by decide)) hcJLR fp5 stp5 hpcp5
          (by show (stp5.mem (Hop3ProdRam.t 9)).c0.toNat + Hop3ProdRam.twoAdicRoots < Goldilocks.order
              rw [hT9_5]; exact lt_ord_dp (by unfold Hop3ProdRam.twoAdicRoots; omega)) hrunp5
      obtain ⟨fp7, stp7, hfp7, hsp7, hpcp7, hqp7, hrunp7⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcJSt5 fp6 stp6 hpcp6 trivial hrunp6
      have hmp7 : stp7.mem = memWrite stp5.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1))) := by
        have hR : stp5.mem (Hop3ProdRam.twoAdicRoots + (8 * k + j + 1)) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)) := by
          rw [hmp5, memWrite_ne (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hjFr _ ⟨by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpT0; omega,
                by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpIt0; omega,
                by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.tBase; omega⟩]
          exact hRoots (8 * k + j + 1) (by omega)
        simp only [hqp7, hmp6, hr0p6, hT9_5, show 8 * k + j + 1 + Hop3ProdRam.twoAdicRoots = Hop3ProdRam.twoAdicRoots + (8 * k + j + 1) by omega, hR, GoldilocksExt5.embed]
      have hT9_7 : (stp7.mem (Hop3ProdRam.t 9)).c0.toNat = 8 * k + j + 1 := by
        rw [hmp7, memWrite_ne (by decide), hT9_5]
      obtain ⟨fp8, stp8, hfp8, hsp8, hpcp8, ⟨_, _, hr0p8, hmp8, _, _⟩, hrunp8⟩ :=
        exec_emitLoadIdx (lt_ord_dp (by decide)) hcJLI fp7 stp7 hpcp7
          (by show (stp7.mem (Hop3ProdRam.t 9)).c0.toNat + Hop3ProdRam.invTwoAdicRoots < Goldilocks.order
              rw [hT9_7]; exact lt_ord_dp (by unfold Hop3ProdRam.invTwoAdicRoots; omega)) hrunp7
      obtain ⟨fp9, stp9, hfp9, hsp9, hpcp9, hqp9, hrunp9⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcJSt6 fp8 stp8 hpcp8 trivial hrunp8
      obtain ⟨fp10, stp10, hfp10, hsp10, hpcp10, hqp10, hrunp10⟩ := exec_moviNat 0 (codeAt_head hcJM7) fp9 stp9 hpcp9 trivial hrunp9
      obtain ⟨fp11, stp11, hfp11, hsp11, hpcp11, hqp11, hrunp11⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcJSt7 fp10 stp10 hpcp10 trivial hrunp10
      have hmp11 : stp11.mem = memWrite (memWrite (memWrite (memWrite sj.mem
          (Hop3ProdRam.t 9) (GoldilocksExt5.embed (Goldilocks.ofNat (8 * k + j + 1))))
          (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1))))
          (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)).inv))
          (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
        have hIR : stp7.mem (Hop3ProdRam.invTwoAdicRoots + (8 * k + j + 1)) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)).inv := by
          rw [hmp7, memWrite_ne (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hmp5, memWrite_ne (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              hjFr _ ⟨by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpT0; omega,
                by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpIt0; omega,
                by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.tBase; omega⟩]
          exact hInvRoots (8 * k + j + 1) (by omega)
        have hmp9 : stp9.mem = memWrite stp7.mem (Hop3ProdRam.t 6)
            (GoldilocksExt5.embed (Goldilocks.twoAdicGenerator (8 * k + j + 1)).inv) := by
          simp only [hqp9, hmp8, hr0p8, hT9_7,
            show 8 * k + j + 1 + Hop3ProdRam.invTwoAdicRoots = Hop3ProdRam.invTwoAdicRoots + (8 * k + j + 1) by omega,
            hIR, GoldilocksExt5.embed]
        simp only [hqp11, hqp10, hmp9, hmp7, hmp5]
      have hKeep11 : ∀ a, a ≠ Hop3ProdRam.t 5 → a ≠ Hop3ProdRam.t 6 → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 9 →
          stp11.mem a = sj.mem a := fun a h5 h6 h7 h9 => by
        rw [hmp11, memWrite_ne h7, memWrite_ne h6, memWrite_ne h5, memWrite_ne h9]
      obtain ⟨fM, stM, hfM, hsM, hpcM, ⟨hmT0, hmT1, hmT2, hmT3, hmT4, hmCur, hmPrev, hmFr⟩, hrunM⟩ :=
        exec_dp_mLoop (pcM := pcJ + 49) (k := k) (j := j) (by clear * - hpcOrd; omega) hkLt hjLt hcMLoop
          fp11 stp11 (by clear * - hpcp11; omega)
          ⟨by rw [hKeep11 _ (by decide) (by decide) (by decide) (by decide), hjT0],
           by rw [hKeep11 _ (by decide) (by decide) (by decide) (by decide), hjT1],
           by rw [hKeep11 _ (by decide) (by decide) (by decide) (by decide), hjT2],
           by rw [hKeep11 _ (by decide) (by decide) (by decide) (by decide), hjT3],
           by rw [hKeep11 _ (by decide) (by decide) (by decide) (by decide), hjT4],
           by rw [hmp11, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
           by rw [hmp11, memWrite_ne (by decide), memWrite_same],
           by rw [hmp11, memWrite_same],
           fun b hb =>
             ⟨by rw [hKeep11 (Hop3ProdRam.dpT0 + 256 * k + b) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hjCur b hb).1,
              by rw [hKeep11 (Hop3ProdRam.dpIt0 + 256 * k + b) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hjCur b hb).2⟩,
           fun k' hk' b hb =>
             ⟨by rw [hKeep11 (Hop3ProdRam.dpT0 + 256 * k' + b) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hjPrev k' hk' b hb).1,
              by rw [hKeep11 (Hop3ProdRam.dpIt0 + 256 * k' + b) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                     (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hjPrev k' hk' b hb).2⟩⟩ hrunp11
      obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcMdLd4 fM stM (by clear * - hpcM; omega) trivial hrunM
      obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_scaleR0 2 0 (codeAt_head hcMdSc4) fd0 std0 hpcd0 trivial hrund0
      obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, hqd2, hrund2⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcMdSt4s fd1 std1 hpcd1 trivial hrund1
      have hmd2 : std2.mem = memWrite stM.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ (j + 1)))) := by
        simp only [hqd2, hqd1, hqd0, hmT4, GoldilocksExt5.embed, gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.add_zero,
          show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
      obtain ⟨fd3a, std3a, hfd3a, hsd3a, hpcd3a, hqd3a, hrund3a⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcMdLd3 fd2 std2 hpcd2 trivial hrund2
      obtain ⟨fd3b, std3b, hfd3b, hsd3b, hpcd3b, hqd3b, hrund3b⟩ := exec_addi 1 (codeAt_head hcMdAdd3) fd3a std3a hpcd3a trivial hrund3a
      obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hqd3, hrund3⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcMdSt3s fd3b std3b hpcd3b trivial hrund3b
      have hmd3 : std3.mem = memWrite std2.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (j + 1))) := by
        have hT3_2 : std2.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) := by rw [hmd2, memWrite_ne (by decide), hmT3]
        simp only [hqd3, hqd3b, hqd3a, hT3_2, GoldilocksExt5.embed, gl_add_ofNat_eq]
      obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ :=
        exec_jmp (pc := pcJ + 167) (target := pcJ) (by clear * - hpcOrd; omega) (codeAt_head hcMdJmp) fd3 std3 (by clear * - hpcd3; omega) trivial hrund3
      have hKeepMd : ∀ a, a ≠ Hop3ProdRam.t 3 → a ≠ Hop3ProdRam.t 4 → std4.mem a = stM.mem a := fun a h3 h4 => by
        rw [hqd4, hmd3, memWrite_ne h3, hmd2, memWrite_ne h4]
      exact Or.inr ⟨fd4, std4,
        by clear * - hfj0 hfj1 hfp0 hfp1 hfp2 hfp3 hfp4 hfp5 hfp6 hfp7 hfp8 hfp9 hfp10 hfp11 hfM hfd0 hfd1 hfd2 hfd3a hfd3b hfd3 hfd4; omega,
        by clear * - hsj0 hsj1 hsp0 hsp1 hsp2 hsp3 hsp4 hsp5 hsp6 hsp7 hsp8 hsp9 hsp10 hsp11 hsM hsd0 hsd1 hsd2 hsd3a hsd3b hsd3 hsd4; omega,
        hpcd4, ⟨j + 1, by omega,
          by rw [hKeepMd _ (by decide) (by decide), hmT0],
          by rw [hKeepMd _ (by decide) (by decide), hmT1],
          by rw [hKeepMd _ (by decide) (by decide), hmT2],
          by rw [hqd4, hmd3, memWrite_same],
          by rw [hqd4, hmd3, memWrite_ne (by decide), hmd2, memWrite_same],
          fun b hb => ⟨by rw [hKeepMd (Hop3ProdRam.dpT0 + 256 * k + b) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hmCur b hb).1,
            by rw [hKeepMd (Hop3ProdRam.dpIt0 + 256 * k + b) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hmCur b hb).2⟩,
          fun k' hk' b hb => ⟨by rw [hKeepMd (Hop3ProdRam.dpT0 + 256 * k' + b) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hmPrev k' hk' b hb).1,
            by rw [hKeepMd (Hop3ProdRam.dpIt0 + 256 * k' + b) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact (hmPrev k' hk' b hb).2⟩,
          fun a ⟨h1, h2, h3⟩ => by
            rw [hKeepMd a (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
                (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
                hmFr a ⟨h1, h2, h3⟩,
                hKeep11 a (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
                (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
                (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
                (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)), hjFr a ⟨h1, h2, h3⟩]⟩,
        fun _ h => h, hrund4⟩
  have hJInv0 : JInv sj0 :=
    ⟨0, Nat.zero_le _, hT0, hT1, hT2, hT3, hT4,
     fun b hb => by
       have hb0 : b = 0 := by omega
       subst hb0
       exact ⟨by rw [Nat.add_zero, hDp0]; rfl, by rw [Nat.add_zero, hDpI0]; rfl⟩,
     hPrev0, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := pcJ) (pcExit := pcJ + 168) JInv (fun _ s => JDone s) hJStep fuel sj0 hpcJ0 hJInv0 hrun0

/-- **Certified `init_dp` (`247` instrs, `232..479`):**
Starting from `twoAdicRoots[0..=32]` & `invTwoAdicRoots[0..=32]` (populated by `exec_emitInitRoots`),
populates the entire `4 × 256` `Hop3DpLutRamInv` table (`dp_t` & `dp_it`) while preserving
all memory outside `dp_t[0..1024)`, `dp_it[0..1024)`, and `t[0..10)`. -/
theorem exec_emitInitDp {pc : Nat}
    (hpcOrd : pc + 247 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitInitDp pc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 247)
      (fun st =>
        (∀ i ≤ 32, st.mem (Hop3ProdRam.twoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i)) ∧
        (∀ i ≤ 32, st.mem (Hop3ProdRam.invTwoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i).inv))
      (fun st0 st1 =>
        Hop3DpLutRamInv st1.mem ∧
        MemAgreeOn (fun a =>
          ¬ (Hop3ProdRam.dpT0 ≤ a ∧ a < Hop3ProdRam.dpT0 + 1024) ∧
          ¬ (Hop3ProdRam.dpIt0 ≤ a ∧ a < Hop3ProdRam.dpIt0 + 1024) ∧
          ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hRoots, hInvRoots⟩ hrun0
  have hlen := emitInitDp_length pc
  unfold emitInitDp at hcode hlen; dsimp only at hcode hlen
  have hLenJd : (emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 256] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 256] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp (pc + 18)]).length = 28 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]
  have hLenMd : (emitLoadAbs (Hop3ProdRam.t 4) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp (pc + 51)]).length = 19 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]
  have hLenM : (emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insBeq 2 (pc + 200)] ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++ [insJmp (pc + 100)]).length = 100 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]
  have hLenJ : (emitLoadAbs (Hop3ProdRam.t 3) ++ emitBeqImm 8 (pc + 219) ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 8 1, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
      emitLoadIdx Hop3ProdRam.twoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++
      emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 7)).length = 49 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitLoadIdx_len]
  have hLenK : (emitLoadAbs (Hop3ProdRam.t 0) ++ emitBeqImm 4 (pc + 247) ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0] ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++
      [insMoviNat 1] ++ emitStoreR0Abs (Hop3ProdRam.t 4)).length = 33 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len]
  have hLenI : ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
      [insMoviNat Hop3ProdRam.dpT0] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
      [insMoviNat Hop3ProdRam.dpIt0] ++ emitStoreR0Abs (Hop3ProdRam.t 2)).length = 18 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len]
  have ⟨p4, hcJd, l4⟩ := codeAt_peel_dp hcode hlen (nx := 219) (ny := 28) hLenJd
  have ⟨p3, hcMd0, l3⟩ := codeAt_peel_dp p4 l4 (nx := 200) (ny := 19) hLenMd
  have ⟨p2, hcMLoop0, l2⟩ := codeAt_peel_dp p3 l3 (nx := 100) (ny := 100) hLenM
  have ⟨p1, hcJLoop0, l1⟩ := codeAt_peel_dp p2 l2 (nx := 51) (ny := 49) hLenJ
  have ⟨hcInit, hcKLoop, _⟩ := codeAt_peel_dp p1 l1 (nx := 18) (ny := 33) hLenK
  have hcJLoop : CodeAt prog (pc + 51) (
      emitLoadAbs (Hop3ProdRam.t 3) ++ emitBeqImm 8 (pc + 51 + 168) ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 8 1, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
      emitLoadIdx Hop3ProdRam.twoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 5) ++
      emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 9) ++ emitStoreR0Abs (Hop3ProdRam.t 6) ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 7)) := by
    rw [show pc + 51 + 168 = pc + 219 by omega]; exact hcJLoop0
  have hcMLoop : CodeAt prog (pc + 51 + 49) (
      emitLoadAbs (Hop3ProdRam.t 4) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++ [insBeq 2 (pc + 51 + 49 + 100)] ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 6) ++
      [insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
      emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 7) ++
      [insAddR 2, insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 4) ++ [insAddR 2, insMovFromR0 2] ++
      emitLoadAbs (Hop3ProdRam.t 8) ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      emitLoadAbs (Hop3ProdRam.t 7) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++ [insJmp (pc + 51 + 49)]) := by
    rw [show pc + 51 + 49 = pc + 100 by omega, show pc + 100 + 100 = pc + 200 by omega]; exact hcMLoop0
  have hcMd := codeAt_reidx (pc + 51 + 149) hcMd0 (by clear * -; omega)
  have ⟨i4, hcISt2, li4⟩ := codeAt_peel_dp hcInit hLenI (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨i3, hcIM2, li3⟩ := codeAt_peel_dp i4 li4 (nx := 12) (ny := 1) rfl
  have ⟨i2, hcISt1, li2⟩ := codeAt_peel_dp i3 li3 (nx := 7) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨i1, hcIM1, li1⟩ := codeAt_peel_dp i2 li2 (nx := 6) (ny := 1) rfl
  have ⟨hcIM0, hcISt0, _⟩ := codeAt_peel_dp i1 li1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨k6, hcKSt4, lk6⟩ := codeAt_peel_dp hcKLoop hLenK (nx := 28) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨k5, hcKM4, lk5⟩ := codeAt_peel_dp k6 lk6 (nx := 27) (ny := 1) rfl
  have ⟨k4, hcKSt3, lk4⟩ := codeAt_peel_dp k5 lk5 (nx := 22) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨k3, hcKM3, lk3⟩ := codeAt_peel_dp k4 lk4 (nx := 21) (ny := 1) rfl
  have ⟨k2b, hcKIt0s, lk2b⟩ := codeAt_peel_dp k3 lk3 (nx := 17) (ny := 4) rfl
  have ⟨k2, hcKIt0l, lk2⟩ := codeAt_peel_dp k2b lk2b (nx := 14) (ny := 3) (emitLoadAbs_len _)
  have ⟨k1b, hcKT0s, lk1b⟩ := codeAt_peel_dp k2 lk2 (nx := 10) (ny := 4) rfl
  have ⟨k1, hcKT0l, lk1⟩ := codeAt_peel_dp k1b lk1b (nx := 7) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcKLd0, hcKBeq, _⟩ := codeAt_peel_dp k1 lk1 (nx := 3) (ny := 4) (emitBeqImm_len _ _)
  have hcKT0 : CodeAt prog (pc + 18 + 7) (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0]) :=
    codeAt_join_dp hcKT0l (by rw [emitLoadAbs_len]; exact codeAt_reidx (pc + 18 + 7 + 3) hcKT0s (by clear * -; omega))
  have hcKIt0 : CodeAt prog (pc + 18 + 14) (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 1, insMoviNat 1, insExt5FromR0, insStoreMem 0]) :=
    codeAt_join_dp hcKIt0l (by rw [emitLoadAbs_len]; exact codeAt_reidx (pc + 18 + 14 + 3) hcKIt0s (by clear * -; omega))
  have ⟨jd3, hcJdJmp, ljd3⟩ := codeAt_peel_dp hcJd hLenJd (nx := 27) (ny := 1) rfl
  have ⟨jd2b, hcJd0st, ljd2b⟩ := codeAt_peel_dp jd3 ljd3 (nx := 22) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨jd2a, hcJd0ad, ljd2a⟩ := codeAt_peel_dp jd2b ljd2b (nx := 21) (ny := 1) rfl
  have ⟨jd2, hcJd0ld, ljd2⟩ := codeAt_peel_dp jd2a ljd2a (nx := 18) (ny := 3) (emitLoadAbs_len _)
  have ⟨jd1b, hcJd2st, ljd1b⟩ := codeAt_peel_dp jd2 ljd2 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨jd1a, hcJd2ad, ljd1a⟩ := codeAt_peel_dp jd1b ljd1b (nx := 12) (ny := 1) rfl
  have ⟨hcJd1, hcJd2ld, _⟩ := codeAt_peel_dp jd1a ljd1a (nx := 9) (ny := 3) (emitLoadAbs_len _)
  have hcJd2 : CodeAt prog (pc + 219 + 9) (emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddi 256] ++ emitStoreR0Abs (Hop3ProdRam.t 2)) :=
    codeAt_join_dp (codeAt_join_dp hcJd2ld (by rw [emitLoadAbs_len]; exact codeAt_reidx (pc + 219 + 9 + 3) hcJd2ad (by clear * -; omega)))
      (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]; exact codeAt_reidx (pc + 219 + 9 + 4) hcJd2st (by clear * -; omega))
  have hcJd0 : CodeAt prog (pc + 219 + 18) (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0)) :=
    codeAt_join_dp (codeAt_join_dp hcJd0ld (by rw [emitLoadAbs_len]; exact codeAt_reidx (pc + 219 + 18 + 3) hcJd0ad (by clear * -; omega)))
      (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]; exact codeAt_reidx (pc + 219 + 18 + 4) hcJd0st (by clear * -; omega))
  clear hcode hlen p4 l4 p3 l3 p2 l2 p1 l1 hcMd0 hcMLoop0 hcJLoop0 hcInit hcKLoop hcJd hLenJd hLenMd hLenM hLenJ hLenK hLenI
    i4 li4 i3 li3 i2 li2 i1 li1 k6 lk6 k5 lk5 k4 lk4 k3 lk3 k2b lk2b k2 lk2 k1b lk1b k1 lk1 hcKT0s hcKT0l hcKIt0s hcKIt0l
    jd3 ljd3 jd2b ljd2b jd2a ljd2a jd2 ljd2 jd1b ljd1b jd1a ljd1a hcJd0st hcJd0ad hcJd0ld hcJd2st hcJd2ad hcJd2ld
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_moviNat 0 (codeAt_head hcIM0) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcISt0 fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_moviNat Hop3ProdRam.dpT0 (codeAt_head hcIM1) fa1 sta1 hpca1 trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcISt1 fa2 sta2 hpca2 trivial hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_moviNat Hop3ProdRam.dpIt0 (codeAt_head hcIM2) fa3 sta3 hpca3 trivial hruna3
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcISt2 fa4 sta4 hpca4 trivial hruna4
  have hma5 : sta5.mem = memWrite (memWrite (memWrite st0.mem
      (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat Hop3ProdRam.dpT0)))
      (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat Hop3ProdRam.dpIt0)) := by
    simp only [hqa5, hqa4, hqa3, hqa2, hqa1, hqa0]
  let KInv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ 4 ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpT0 + 256 * k)) ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.dpIt0 + 256 * k)) ∧
      (∀ k' < k, ∀ b < 256,
        st.mem (Hop3ProdRam.dpT0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal Goldilocks.twoAdicGenerator k' b) ∧
        st.mem (Hop3ProdRam.dpIt0 + 256 * k' + b) = GoldilocksExt5.embed (dpLutVal (fun i => (Goldilocks.twoAdicGenerator i).inv) k' b)) ∧
      MemAgreeOn DpFrame st0.mem st.mem
  let KDone : VmState → Prop := fun st =>
    Hop3DpLutRamInv st.mem ∧ MemAgreeOn DpFrame st0.mem st.mem
  have hKStep : ∀ (f : Nat) (st : VmState), st.pc = pc + 18 → KInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 247 ∧ KDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 18 ∧ KInv st' ∧
        (∀ sEnd, KDone sEnd → KDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcK ⟨k, hkLe, hT0, hT1, hT2, hPrevK, hFrK⟩ hrunK
    obtain ⟨fk0, stk0, hfk0, hsk0, hpck0, hqk0, hrunk0⟩ := exec_emitLoadAbs (lt_ord_dp (by decide)) hcKLd0 f st hpcK trivial hrunK
    obtain ⟨fk1, stk1, hfk1, hsk1, hrunk1, hbrK⟩ :=
      exec_emitBeqImm_split (pc := pc + 21) (val := 4) (target := pc + 247) (by clear * - hpcOrd; omega) hcKBeq hpck0 hrunk0
    rcases hbrK with ⟨hkEq4, hstk1⟩ | ⟨hkNe4, hstk1⟩
    · simp only [hqk0, hT0, GoldilocksExt5.embed] at hkEq4
      have hk4 : k = 4 := gl_ofNat_inj_of_lt (lt_ord_dp (by omega)) (lt_ord_dp (by decide)) hkEq4
      subst hk4
      have hm1 : stk1.mem = st.mem := by simp only [hstk1, hqk0]
      exact Or.inl ⟨fk1, stk1, by clear * - hfk0 hfk1; omega, by clear * - hsk0 hsk1; omega,
        by rw [hstk1], ⟨⟨fun k' hk' b hb => by rw [hm1]; exact (hPrevK k' hk' b hb).1,
          fun k' hk' b hb => by rw [hm1]; exact (hPrevK k' hk' b hb).2⟩,
          fun a ha => by rw [hm1, hFrK a ha]⟩, hrunk1⟩
    · simp only [hqk0, hT0, GoldilocksExt5.embed] at hkNe4
      have hkLt : k < 4 := by
        by_contra hge
        have hke : k = 4 := by omega
        exact hkNe4 (congrArg Goldilocks.ofNat hke)
      have hm1 : stk1.mem = st.mem := by simp only [hstk1, hqk0]
      obtain ⟨fk2, stk2, hfk2, hsk2, hpck2, hmk2, hrunk2⟩ :=
        exec_dp_set1 (baseV := Hop3ProdRam.dpT0 + 256 * k) (by decide) (by unfold Hop3ProdRam.dpT0; omega) hcKT0 fk1 stk1
          (by rw [hstk1]) (by dsimp only; rw [hm1, hT1]) hrunk1
      obtain ⟨fk3, stk3, hfk3, hsk3, hpck3, hmk3, hrunk3⟩ :=
        exec_dp_set1 (baseV := Hop3ProdRam.dpIt0 + 256 * k) (by decide) (by unfold Hop3ProdRam.dpIt0; omega) hcKIt0 fk2 stk2 (by clear * - hpck2; omega)
          (by dsimp only; rw [hmk2, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), hm1, hT2]) hrunk2
      obtain ⟨fk4, stk4, hfk4, hsk4, hpck4, hqk4, hrunk4⟩ := exec_moviNat 0 (codeAt_head hcKM3) fk3 stk3 hpck3 trivial hrunk3
      obtain ⟨fk5, stk5, hfk5, hsk5, hpck5, hqk5, hrunk5⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcKSt3 fk4 stk4 hpck4 trivial hrunk4
      obtain ⟨fk6, stk6, hfk6, hsk6, hpck6, hqk6, hrunk6⟩ := exec_moviNat 1 (codeAt_head hcKM4) fk5 stk5 hpck5 trivial hrunk5
      obtain ⟨fk7, stk7, hfk7, hsk7, hpck7, hqk7, hrunk7⟩ := exec_emitStoreR0Abs (lt_ord_dp (by decide)) hcKSt4 fk6 stk6 hpck6 trivial hrunk6
      have hmk7 : stk7.mem = memWrite (memWrite (memWrite (memWrite st.mem
          (Hop3ProdRam.dpT0 + 256 * k) (GoldilocksExt5.embed Goldilocks.one))
          (Hop3ProdRam.dpIt0 + 256 * k) (GoldilocksExt5.embed Goldilocks.one))
          (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
          (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
        simp only [hqk7, hqk6, hqk5, hqk4, hmk3, hmk2, hm1]
      have hFr7 : MemAgreeOn DpFrame st0.mem stk7.mem := fun a ⟨h1, h2, h3⟩ => by
        rw [hmk7, memWrite_ne (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => h2 (by rw [h]; omega)), memWrite_ne (fun h => h1 (by rw [h]; omega)),
            hFrK a ⟨h1, h2, h3⟩]
      obtain ⟨fJ, stJ, hfJ, hsJ, hpcJ, ⟨hjT0, hjT1, hjT2, hjCur, hjPrev, hjFr⟩, hrunJ⟩ :=
        exec_dp_jLoop (pcJ := pc + 51) (k := k) (by clear * - hpcOrd; omega) hkLt hcJLoop hcMLoop hcMd
          fk7 stk7 (by clear * - hpck7; omega)
          ⟨fun i hi => by rw [hFr7 _ ⟨by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpT0; omega,
              by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpIt0; omega,
              by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.tBase; omega⟩]; exact hRoots i hi,
           fun i hi => by rw [hFr7 _ ⟨by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpT0; omega,
              by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpIt0; omega,
              by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.tBase; omega⟩]; exact hInvRoots i hi,
           by rw [hmk7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), hT0],
           by rw [hmk7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), hT1],
           by rw [hmk7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpIt0; omega), memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.dpT0; omega), hT2],
           by rw [hmk7, memWrite_ne (by decide), memWrite_same],
           by rw [hmk7, memWrite_same],
           by rw [hmk7, memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                  memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                  memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega), memWrite_same],
           by rw [hmk7, memWrite_ne (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                  memWrite_ne (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega), memWrite_same],
           fun k' hk' b hb =>
             ⟨by rw [hmk7, memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                     memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                     memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega),
                     memWrite_ne (by omega)]; exact (hPrevK k' hk' b hb).1,
              by rw [hmk7, memWrite_ne (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                     memWrite_ne (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                     memWrite_ne (by omega),
                     memWrite_ne (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.dpIt0; omega)]; exact (hPrevK k' hk' b hb).2⟩⟩ hrunk7
      obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hmn0, hrunn0⟩ :=
        exec_dp_inc9 (oldV := Hop3ProdRam.dpT0 + 256 * k) (by decide) hcJd1 fJ stJ (by clear * - hpcJ; omega) hjT1 hrunJ
      obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, hmn1, hrunn1⟩ :=
        exec_dp_inc9 (oldV := Hop3ProdRam.dpIt0 + 256 * k) (by decide) hcJd2 fn0 stn0 (by clear * - hpcn0; omega) (by dsimp only; rw [hmn0, memWrite_ne (by decide), hjT2]) hrunn0
      obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hmn2, hrunn2⟩ :=
        exec_dp_inc9 (oldV := k) (by decide) hcJd0 fn1 stn1 (by clear * - hpcn1; omega) (by dsimp only; rw [hmn1, memWrite_ne (by decide), hmn0, memWrite_ne (by decide), hjT0]) hrunn1
      obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, hqn3, hrunn3⟩ :=
        exec_jmp (pc := pc + 246) (target := pc + 18) (by clear * - hpcOrd; omega) (codeAt_head hcJdJmp) fn2 stn2 (by clear * - hpcn2; omega) trivial hrunn2
      have hKeepJd : ∀ a, a ≠ Hop3ProdRam.t 0 → a ≠ Hop3ProdRam.t 1 → a ≠ Hop3ProdRam.t 2 → stn3.mem a = stJ.mem a := fun a h0 h1 h2 => by
        rw [hqn3, hmn2, memWrite_ne h0, hmn1, memWrite_ne h2, hmn0, memWrite_ne h1]
      exact Or.inr ⟨fn3, stn3,
        by clear * - hfk0 hfk1 hfk2 hfk3 hfk4 hfk5 hfk6 hfk7 hfJ hfn0 hfn1 hfn2 hfn3; omega,
        by clear * - hsk0 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsJ hsn0 hsn1 hsn2 hsn3; omega,
        hpcn3, ⟨k + 1, by omega,
          by rw [hqn3, hmn2, memWrite_same],
          by rw [hqn3, hmn2, memWrite_ne (by decide), hmn1, memWrite_ne (by decide), hmn0, memWrite_same, show Hop3ProdRam.dpT0 + 256 * k + 256 = Hop3ProdRam.dpT0 + 256 * (k + 1) by omega],
          by rw [hqn3, hmn2, memWrite_ne (by decide), hmn1, memWrite_same, show Hop3ProdRam.dpIt0 + 256 * k + 256 = Hop3ProdRam.dpIt0 + 256 * (k + 1) by omega],
          fun k' hk' b hb => by
            have hT := hKeepJd (Hop3ProdRam.dpT0 + 256 * k' + b) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            have hI := hKeepJd (Hop3ProdRam.dpIt0 + 256 * k' + b) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega) (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            rw [hT, hI]
            by_cases hklt : k' < k
            · exact hjPrev k' hklt b hb
            · have hkeq : k' = k := by omega
              subst hkeq; exact hjCur b hb,
          fun a ⟨h1, h2, h3⟩ => by
            rw [hKeepJd a (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
                (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
                (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
                hjFr a ⟨h1, h2, h3⟩, hFr7 a ⟨h1, h2, h3⟩]⟩,
        fun _ h => h, hrunn3⟩
  have hKInv0 : KInv sta5 :=
    ⟨0, Nat.zero_le _,
      by rw [hma5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
      by rw [hma5, memWrite_ne (by decide), memWrite_same, Nat.mul_zero, Nat.add_zero],
      by rw [hma5, memWrite_same, Nat.mul_zero, Nat.add_zero],
      fun _ hk => by omega,
      fun a ⟨_, _, h3⟩ => by
        rw [hma5, memWrite_ne (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => h3 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))]⟩
  obtain ⟨fE, stE, hfE, hsE, hpcE, hRes, hrunE⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 18) (pcExit := pc + 247) KInv (fun _ s => KDone s) hKStep fa5 sta5 hpca5 hKInv0 hruna5
  exact ⟨fE, stE,
    by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfE; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsE; omega,
    hpcE, hRes, hrunE⟩

end DomainPointProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
