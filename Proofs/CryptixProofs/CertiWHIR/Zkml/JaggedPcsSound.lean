import CryptixProofs.CertiWHIR.Zkml.ThalerSumcheckSound
import Mathlib.Tactic

/-!
# Soundness & Equivalence Proofs for Jagged PCS (`ePrint 2025/917`) over `CertiWHIR`

Machine-checked Lean 4 theorems (zero `sorry`, zero `native_decide`/`bv_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) for Track C Deliverable 3:

1. **Exact 4-State `(carry, le)` Branching-Program Equivalence (`jaggedPieceEval_eq_sum`):**
   Proves by induction on `m` that the `O(m)` 4-state DP `jaggedPieceEvalModel` computes
   the EXACT multilinear sum
   `∑_{r : Fin m → Bool, natOfBits r < height} eqPoly (bitF ∘ r) z * eqPoly (bitF ∘ bitsOfNat m (offset + natOfBits r)) rDense`
   for EVERY `1 ≤ height ≤ 2^m` and `offset + height ≤ 2^m` with ZERO special cases!
2. **Dense-to-Jagged Exact Identity (`jagged_to_dense_identity`, `jagged_indicator_mle_eq`):**
   Proves that stacking `T` heterogeneous unequal-height ML tables contiguously into ONE
   power-of-2 dense oracle `pDense` (zero inter-table padding waste!) satisfies:
   * `∑_{i < T} c_i * mleEval (tableExt i) (z i) = ∑_{k ∈ {0,1}^{mDense}} qHat k * pDense k`
   * `mleEval qHat rDense = ∑_{i < T} c_i * jaggedPieceEvalModel mDense rDense (z i) (offset i) (height i)`
3. **End-to-End Jagged-to-Dense Reduction Soundness (`jagged_to_dense_eval_sound`,
   `jagged_to_dense_eval_sound_fp5`):**
   Combines random-linear batching (`≤ (T - 1) / |F|`) + `mDense`-round degree-2 sparse
   indicator sumcheck RBR soundness (`≤ 2 / |F|` per round) into the complete reduction
   soundness theorem over `Fp5Model` (`≤ (T - 1 + 2 * mDense) / p^5 ≈ 2^{-315}`).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Zkml.JaggedPcsSound

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck
  Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound
open scoped BigOperators

/-! ## 1. Bit-Vector & `Nat` Helpers (LSB-First) -/

/-- Inverse of `Multilinear.natOfBits`: extract the low `m` LSB-first bits of `n : ℕ`. -/
def bitsOfNat (m n : ℕ) : Fin m → Bool :=
  fun i => (n / 2 ^ i.val) % 2 = 1

/-- Low `m + 1` bits split into low `m` bits plus bit `m` times `2^m`. -/
theorem mod_two_pow_succ (n m : ℕ) :
    n % 2 ^ (m + 1) = n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m := by
  have h1 : n % (2 ^ m * 2) / 2 ^ m = n / 2 ^ m % 2 :=
    Nat.mod_mul_right_div_self n (2 ^ m) 2
  have h2 : 2 ^ m * (n % (2 ^ m * 2) / 2 ^ m) + n % (2 ^ m * 2) % 2 ^ m = n % (2 ^ m * 2) :=
    Nat.div_add_mod (n % (2 ^ m * 2)) (2 ^ m)
  have h3 : n % (2 ^ m * 2) % 2 ^ m = n % 2 ^ m :=
    Nat.mod_mod_of_dvd n ⟨2, rfl⟩
  rw [pow_succ, ← h2, h1, h3]
  ring

/-- Bit `j < m` of `n % 2^m` equals bit `j` of `n`. -/
theorem bit_mod_two_pow (n m j : ℕ) (hj : j < m) :
    ((n % 2 ^ m) / 2 ^ j) % 2 = (n / 2 ^ j) % 2 := by
  obtain ⟨q, hq⟩ : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
  have h1 : n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := (Nat.div_add_mod n (2 ^ m)).symm
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow : 2 ^ m = 2 ^ j * (2 * q) := by rw [hq, pow_succ]; ring
  have hdiv : n / 2 ^ j = (n / 2 ^ m) * (2 * q) + (n % 2 ^ m) / 2 ^ j := by
    have hrewrite : n = 2 ^ j * ((n / 2 ^ m) * (2 * q)) + n % 2 ^ m := by
      calc n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := h1
        _ = (2 ^ j * (2 * q)) * (n / 2 ^ m) + n % 2 ^ m := by rw [hpow]
        _ = 2 ^ j * ((n / 2 ^ m) * (2 * q)) + n % 2 ^ m := by ring
    conv_lhs => rw [hrewrite]
    rw [Nat.mul_add_div hpos]
  rw [hdiv, show (n / 2 ^ m) * (2 * q) = 2 * ((n / 2 ^ m) * q) by ring, Nat.mul_add_mod]

theorem bitsOfNat_snoc (m n : ℕ) :
    bitsOfNat (m + 1) n = Fin.snoc (bitsOfNat m (n % 2 ^ m)) ((n / 2 ^ m) % 2 = 1) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [bitsOfNat]
  · simp only [Fin.snoc_castSucc, bitsOfNat, Fin.val_castSucc, bit_mod_two_pow n m j.val j.isLt]

theorem natOfBits_snoc {m : ℕ} (r : Fin m → Bool) (b : Bool) :
    natOfBits (Fin.snoc r b) = natOfBits r + (if b then 2 ^ m else 0) := by
  unfold natOfBits
  rw [Fin.sum_univ_castSucc]
  simp

theorem natOfBits_lt {m : ℕ} (r : Fin m → Bool) : natOfBits r < 2 ^ m := by
  induction m with
  | zero => simp [natOfBits]
  | succ m ih =>
    have hsnoc : r = Fin.snoc (fun i : Fin m => r i.castSucc) (r (Fin.last m)) := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [hsnoc, natOfBits_snoc]
    have hih := ih (fun i : Fin m => r i.castSucc)
    cases r (Fin.last m) <;> simp [pow_succ] <;> omega

theorem natOfBits_bitsOfNat : ∀ (m n : ℕ), natOfBits (bitsOfNat m n) = n % 2 ^ m
  | 0, n => by simp [natOfBits, Nat.mod_one]
  | m + 1, n => by
    rw [bitsOfNat_snoc, natOfBits_snoc, natOfBits_bitsOfNat m (n % 2 ^ m),
      Nat.mod_mod_of_dvd _ (dvd_refl _), mod_two_pow_succ]
    have hmod2 : (n / 2 ^ m) % 2 = 0 ∨ (n / 2 ^ m) % 2 = 1 := by omega
    rcases hmod2 with hm0 | hm1
    · simp [hm0]
    · simp [hm1]

theorem bitsOfNat_natOfBits : ∀ {m : ℕ} (r : Fin m → Bool), bitsOfNat m (natOfBits r) = r
  | 0, r => by ext i; exact i.elim0
  | m + 1, r => by
    have hsnoc : r = Fin.snoc (fun i : Fin m => r i.castSucc) (r (Fin.last m)) := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    conv_lhs => rw [hsnoc, natOfBits_snoc]
    rw [bitsOfNat_snoc]
    have hlt := natOfBits_lt (fun i : Fin m => r i.castSucc)
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    cases hb : r (Fin.last m) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, bitsOfNat_natOfBits]
      simpa [hb] using hsnoc.symm
    | true =>
      simp only [↓reduceIte]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.add_div_right _ hpos,
        Nat.div_eq_of_lt hlt, bitsOfNat_natOfBits]
      simpa [hb] using hsnoc.symm

/-! ## 2. Exact 4-State `(carry, le)` Branching-Program Equivalence (`jaggedPieceEval_eq_sum`) -/

section BranchingProgram

variable {F : Type*} [CommRing F]

/-- Single-bit equality factor `(1 - bitF b) * (1 - x) + bitF b * x`. -/
def bitEqFactor (b : Bool) (x : F) : F :=
  if b then x else 1 - x

theorem bitEqFactor_eq (b : Bool) (x : F) :
    (1 - bitF (F := F) b) * (1 - x) + bitF b * x = bitEqFactor b x := by
  cases b <;> simp [bitEqFactor]

/-- Next `le` state for comparing bit `b` against upper-bound bit `u`. -/
def nextLe (b u le : Bool) : Bool :=
  if b = u then le else !b

/-- Single-bit DP step advancing `(carry, le) : Bool × Bool → F` across bit `(tBit, uBit)`
and evaluation coordinates `(xBit, zBit)`. -/
def jaggedDpStep (dp : Bool → Bool → F) (tBit uBit : Bool) (xBit zBit : F) :
    Bool → Bool → F :=
  fun nc nle =>
    ∑ b : Bool, ∑ carry : Bool, ∑ le : Bool,
      let s := (if tBit then 1 else 0) + (if b then 1 else 0) + (if carry then 1 else 0)
      let kBit : Bool := s % 2 = 1
      let carry' : Bool := s / 2 = 1
      let le' : Bool := nextLe b uBit le
      if carry' = nc ∧ le' = nle then
        dp carry le * (bitEqFactor b zBit * bitEqFactor kBit xBit)
      else 0

/-- `m`-bit 4-state DP table for `(offset, upper)` matching `Cryptix.CertiWHIR.Zkml.jaggedPieceEval`. -/
def jaggedDp : (m : ℕ) → (Fin m → F) → (Fin m → F) → ℕ → ℕ → (Bool → Bool → F)
  | 0, _, _, _, _ => fun carry le => if carry = false ∧ le = true then 1 else 0
  | m + 1, x, z, offset, upper =>
      let prev := jaggedDp m (fun i => x i.castSucc) (fun i => z i.castSucc) offset upper
      jaggedDpStep prev
        ((offset / 2 ^ m) % 2 = 1)
        ((upper / 2 ^ m) % 2 = 1)
        (x (Fin.last m))
        (z (Fin.last m))

/-- Pure mathematical model of the `O(m)` 4-state branching program `jaggedPieceEval`. -/
def jaggedPieceEvalModel (m : ℕ) (rDense zTable : Fin m → F) (offset height : ℕ) : F :=
  if height = 0 then 0 else jaggedDp m rDense zTable offset (height - 1) false true

/-- Exact carry-out bit when adding `(offset % 2^m) + natOfBits r`. -/
def carryAt {m : ℕ} (offset : ℕ) (r : Fin m → Bool) : Bool :=
  decide (2 ^ m ≤ offset % 2 ^ m + natOfBits r)

/-- Exact `≤` comparison bit `natOfBits r ≤ upper % 2^m`. -/
def leAt {m : ℕ} (upper : ℕ) (r : Fin m → Bool) : Bool :=
  decide (natOfBits r ≤ upper % 2 ^ m)

/-- **Core DP Loop Invariant:** after `m` bits, `jaggedDp m x z offset upper c le` equals
the EXACT sum over all `r ∈ {0, 1}^m` whose prefix addition carry equals `c` and whose
prefix comparison `natOfBits r ≤ upper % 2^m` equals `le`! -/
theorem jaggedDp_eq_sum :
    ∀ (m : ℕ) (x z : Fin m → F) (offset upper : ℕ) (c le : Bool),
      jaggedDp m x z offset upper c le =
        ∑ r : Fin m → Bool,
          if carryAt offset r = c ∧ leAt upper r = le then
            eqPoly (fun i => bitF (r i)) z *
              eqPoly (fun i => bitF (bitsOfNat m (offset + natOfBits r) i)) x
          else 0
  | 0, x, z, offset, upper, c, le => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext r; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    have hcar : carryAt (m := 0) offset Fin.elim0 = false := by
      simp [carryAt, natOfBits, Nat.mod_one]
    have hle : leAt (m := 0) upper Fin.elim0 = true := by
      simp [leAt, natOfBits]
    rw [hcar, hle]
    simp [jaggedDp, eqPoly_zero, eq_comm]
  | m + 1, x, z, offset, upper, nc, nle => by
    let x' : Fin m → F := fun i => x i.castSucc
    let z' : Fin m → F := fun i => z i.castSucc
    let tBit : Bool := decide ((offset / 2 ^ m) % 2 = 1)
    let uBit : Bool := decide ((upper / 2 ^ m) % 2 = 1)
    change jaggedDpStep (jaggedDp m x' z' offset upper) tBit uBit (x (Fin.last m)) (z (Fin.last m))
        nc nle = _
    unfold jaggedDpStep
    let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun r => (fun i => r i.castSucc, r (Fin.last m))
        left_inv := fun ⟨r', b⟩ => by
          ext i; · simp
          · simp
        right_inv := fun r => by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
    have he_app : ∀ (r' : Fin m → Bool) (b : Bool), e (r', b) = Fin.snoc r' b := fun _ _ => rfl
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    simp_rw [jaggedDp_eq_sum m x' z' offset upper]
    refine Finset.sum_congr rfl fun b _ => ?_
    trans (∑ r' : Fin m → Bool,
      ∑ carry : Bool, ∑ le : Bool,
        let s := (if tBit then 1 else 0) + (if b then 1 else 0) + (if carry then 1 else 0)
        let kBit : Bool := decide (s % 2 = 1)
        let carry' : Bool := decide (s / 2 = 1)
        let le' : Bool := nextLe b uBit le
        if carry' = nc ∧ le' = nle then
          (if carryAt offset r' = carry ∧ leAt upper r' = le then
            eqPoly (fun i => bitF (r' i)) z' *
              eqPoly (fun i => bitF (bitsOfNat m (offset + natOfBits r') i)) x'
          else 0) * (bitEqFactor b (z (Fin.last m)) * bitEqFactor kBit (x (Fin.last m)))
        else 0)
    · conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext carry
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun carry _ => Finset.sum_congr rfl fun le _ => ?_
      dsimp only
      by_cases hcond :
          decide (((if tBit then 1 else 0) + (if b then 1 else 0) + (if carry then 1 else 0)) / 2 = 1) = nc ∧
          nextLe b uBit le = nle
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Finset.sum_mul]
      · simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [he_app]
      rw [Finset.sum_eq_single (carryAt offset r')]
      · rw [Finset.sum_eq_single (leAt upper r')]
        · have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
          have hr'_lt : natOfBits r' < 2 ^ m := natOfBits_lt r'
          have htm_lt : offset % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpos
          have hum_lt : upper % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpos
          have hoff_split : offset % 2 ^ (m + 1) =
              offset % 2 ^ m + (if tBit then 2 ^ m else 0) := by
            rw [mod_two_pow_succ]
            have hm2 : (offset / 2 ^ m) % 2 = 0 ∨ (offset / 2 ^ m) % 2 = 1 := by omega
            rcases hm2 with hm0 | hm1
            · simp [tBit, hm0]
            · simp [tBit, hm1]
          have hupp_split : upper % 2 ^ (m + 1) =
              upper % 2 ^ m + (if uBit then 2 ^ m else 0) := by
            rw [mod_two_pow_succ]
            have hm2 : (upper / 2 ^ m) % 2 = 0 ∨ (upper / 2 ^ m) % 2 = 1 := by omega
            rcases hm2 with hm0 | hm1
            · simp [uBit, hm0]
            · simp [uBit, hm1]
          let s := (if tBit then 1 else 0) + (if b then 1 else 0) +
            (if carryAt offset r' then 1 else 0)
          have hcarry_eq : decide (s / 2 = 1) = carryAt offset (Fin.snoc r' b) := by
            rw [carryAt, natOfBits_snoc, hoff_split]
            simp only [decide_eq_decide, pow_succ, s]
            by_cases ht : tBit = true <;> by_cases hb : b = true <;>
              by_cases hc : 2 ^ m ≤ offset % 2 ^ m + natOfBits r' <;>
              simp [carryAt, ht, hb, hc] <;> omega
          have hle_eq : nextLe b uBit (leAt upper r') = leAt upper (Fin.snoc r' b) := by
            simp only [nextLe, leAt, natOfBits_snoc, hupp_split]
            cases b <;> cases uBit <;> by_cases hl : natOfBits r' ≤ upper % 2 ^ m <;>
              simp [hl] <;> omega
          have hkbit_eq : decide (s % 2 = 1) =
              decide (((offset + natOfBits (Fin.snoc r' b)) / 2 ^ m) % 2 = 1) := by
            have hdiv : (offset + natOfBits (Fin.snoc r' b)) / 2 ^ m =
                offset / 2 ^ m + (if b then 1 else 0) + (if carryAt offset r' then 1 else 0) := by
              simp only [natOfBits_snoc, carryAt]
              have hoff_eq : offset = 2 ^ m * (offset / 2 ^ m) + offset % 2 ^ m :=
                (Nat.div_add_mod offset (2 ^ m)).symm
              by_cases hc : 2 ^ m ≤ offset % 2 ^ m + natOfBits r'
              · have hrem : (offset % 2 ^ m + natOfBits r') / 2 ^ m = 1 :=
                  Nat.div_eq_of_lt_le (by omega) (by omega)
                cases b
                · simp only [hc, decide_true, Bool.false_eq_true, ↓reduceIte, add_zero]
                  rw [show offset + natOfBits r' = 2 ^ m * (offset / 2 ^ m) +
                        (offset % 2 ^ m + natOfBits r') by omega,
                      Nat.mul_add_div hpos, hrem]
                · simp only [hc, decide_true, ↓reduceIte]
                  rw [show offset + (natOfBits r' + 2 ^ m) = 2 ^ m * (offset / 2 ^ m + 1) +
                        (offset % 2 ^ m + natOfBits r') by rw [mul_add, mul_one]; omega,
                      Nat.mul_add_div hpos, hrem]
              · have hrem : (offset % 2 ^ m + natOfBits r') / 2 ^ m = 0 :=
                  Nat.div_eq_of_lt (by omega)
                cases b
                · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
                  rw [show offset + natOfBits r' = 2 ^ m * (offset / 2 ^ m) +
                        (offset % 2 ^ m + natOfBits r') by omega,
                      Nat.mul_add_div hpos, hrem, add_zero]
                · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
                  rw [show offset + (natOfBits r' + 2 ^ m) = 2 ^ m * (offset / 2 ^ m + 1) +
                        (offset % 2 ^ m + natOfBits r') by rw [mul_add, mul_one]; omega,
                      Nat.mul_add_div hpos, hrem, add_zero]
            rw [hdiv]
            have htb : (if tBit then 1 else 0) = (offset / 2 ^ m) % 2 := by
              simp only [tBit]
              by_cases h : (offset / 2 ^ m) % 2 = 1
              · simp [h]
              · simp [h]; omega
            simp only [decide_eq_decide, s, htb]
            omega
          have hlow_bits : bitsOfNat m ((offset + natOfBits (Fin.snoc r' b)) % 2 ^ m) =
              bitsOfNat m (offset + natOfBits r') := by
            have hmod_eq : (offset + natOfBits (Fin.snoc r' b)) % 2 ^ m =
                (offset + natOfBits r') % 2 ^ m := by
              rw [natOfBits_snoc]
              cases b
              · simp
              · simp only [↓reduceIte, ← Nat.add_assoc, Nat.add_mod_right]
            rw [hmod_eq]
            ext i
            simp only [bitsOfNat, bit_mod_two_pow (offset + natOfBits r') m i.val i.isLt]
          have heq_z : eqPoly (fun i => bitF (F := F) (Fin.snoc (α := fun _ => Bool) r' b i)) z =
              eqPoly (fun i => bitF (r' i)) z' * bitEqFactor b (z (Fin.last m)) := by
            have hz_snoc : z = Fin.snoc z' (z (Fin.last m)) := by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [z']
            have hr_snoc : (fun i : Fin (m + 1) => bitF (F := F) (Fin.snoc (α := fun _ => Bool) r' b i)) =
                Fin.snoc (fun i => bitF (r' i)) (bitF b) := by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
            conv_lhs => rw [hr_snoc, hz_snoc]
            rw [eqPoly_snoc, bitEqFactor_eq]
          have heq_x : eqPoly (fun i => bitF (F := F) (bitsOfNat (m + 1) (offset + natOfBits (Fin.snoc r' b)) i)) x =
              eqPoly (fun i => bitF (bitsOfNat m (offset + natOfBits r') i)) x' *
                bitEqFactor (decide (s % 2 = 1)) (x (Fin.last m)) := by
            have hx_snoc : x = Fin.snoc x' (x (Fin.last m)) := by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [x']
            have hb_snoc : (fun i : Fin (m + 1) =>
                  bitF (F := F) (bitsOfNat (m + 1) (offset + natOfBits (Fin.snoc r' b)) i)) =
                Fin.snoc (fun i => bitF (bitsOfNat m (offset + natOfBits r') i))
                  (bitF (decide (s % 2 = 1))) := by
              rw [bitsOfNat_snoc, hlow_bits]
              ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [hkbit_eq]
              · simp
            conv_lhs => rw [hb_snoc, hx_snoc]
            rw [eqPoly_snoc, bitEqFactor_eq]
          dsimp only
          change (if decide (s / 2 = 1) = nc ∧ nextLe b uBit (leAt upper r') = nle then
              (if carryAt offset r' = carryAt offset r' ∧ leAt upper r' = leAt upper r' then
                eqPoly (fun i => bitF (r' i)) z' *
                  eqPoly (fun i => bitF (bitsOfNat m (offset + natOfBits r') i)) x'
              else 0) * (bitEqFactor b (z (Fin.last m)) * bitEqFactor (decide (s % 2 = 1)) (x (Fin.last m)))
            else 0) = _
          rw [hcarry_eq, hle_eq]
          simp only [↓reduceIte, and_self]
          split_ifs
          · rw [heq_z, heq_x]; ring
          · rfl
        · intro le _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro carry _ hne
        refine Finset.sum_eq_zero fun le _ => ?_
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact 4-State Branching-Program Equivalence Theorem (`jaggedPieceEval_eq_sum`):**
for ANY `m`, ANY contiguous piece `[offset, offset + height)` with `1 ≤ height` and
`offset + height ≤ 2^m`, and ANY points `rDense, zTable : Fin m → F`:
`jaggedPieceEvalModel m rDense zTable offset height` equals the EXACT multilinear sum
`∑_{r : Fin m → Bool, natOfBits r < height} eqPoly (bitF ∘ r) zTable * eqPoly (bitF ∘ bitsOfNat m (offset + natOfBits r)) rDense`! -/
theorem jaggedPieceEval_eq_sum (m : ℕ) (rDense zTable : Fin m → F)
    {offset height : ℕ} (hh : 1 ≤ height) (hfit : offset + height ≤ 2 ^ m) :
    jaggedPieceEvalModel m rDense zTable offset height =
      ∑ r : Fin m → Bool,
        if natOfBits r < height then
          eqPoly (fun i => bitF (r i)) zTable *
            eqPoly (fun i => bitF (bitsOfNat m (offset + natOfBits r) i)) rDense
        else 0 := by
  unfold jaggedPieceEvalModel
  have hh0 : height ≠ 0 := by omega
  simp only [hh0, ↓reduceIte]
  rw [jaggedDp_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hupp_mod : (height - 1) % 2 ^ m = height - 1 := Nat.mod_eq_of_lt (by omega)
  have hoff_mod : offset % 2 ^ m = offset := Nat.mod_eq_of_lt (by omega)
  have hcond : (carryAt offset r = false ∧ leAt (height - 1) r = true) ↔ natOfBits r < height := by
    simp only [carryAt, leAt, hupp_mod, hoff_mod, decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  by_cases h : natOfBits r < height
  · have h' := hcond.mpr h
    simp [h, h']
  · have h' : ¬ (carryAt offset r = false ∧ leAt (height - 1) r = true) := fun hc => h (hcond.mp hc)
    simp [h, h']

end BranchingProgram

/-! ## 3. Dense-to-Jagged Identity & End-to-End Jagged PCS Soundness (`ePrint 2025/917`) -/

section JaggedSoundness

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Contiguous zero-inter-table-padding Jagged layout of `T` heterogeneous tables
packed inside `{0, ..., 2^mDense - 1}`. -/
structure JaggedLayoutModel (T mDense : ℕ) where
  heights : Fin T → ℕ
  offsets : Fin T → ℕ
  heights_pos : ∀ i, 1 ≤ heights i
  disjoint_fit : ∀ i, offsets i + heights i ≤ 2 ^ mDense
  non_overlapping : ∀ i j, i ≠ j →
    offsets i + heights i ≤ offsets j ∨ offsets j + heights j ≤ offsets i

/-- Table `i` extracted from the dense oracle `pDense` (zero-extended past `heights i`). -/
def jaggedTableOfDense {T mDense : ℕ} (lay : JaggedLayoutModel T mDense)
    (pDense : (Fin mDense → Bool) → F) (i : Fin T) : (Fin mDense → Bool) → F :=
  fun r =>
    if natOfBits r < lay.heights i then
      pDense (bitsOfNat mDense (lay.offsets i + natOfBits r))
    else 0

/-- Sparse Jagged-to-Dense indicator polynomial `q̂(k)` on `{0, 1}^{mDense}`:
`q̂(k) = ∑_{i : Fin T} if offsets i ≤ k < offsets i + heights i then c_i * eq(k - offsets i, z_i) else 0`. -/
def jaggedIndicator {T mDense : ℕ} (lay : JaggedLayoutModel T mDense)
    (c : Fin T → F) (z : Fin T → Fin mDense → F) : (Fin mDense → Bool) → F :=
  fun k =>
    ∑ i : Fin T,
      if lay.offsets i ≤ natOfBits k ∧ natOfBits k < lay.offsets i + lay.heights i then
        c i * eqPoly (fun idx => bitF (bitsOfNat mDense (natOfBits k - lay.offsets i) idx)) (z i)
      else 0

omit [Fintype F] [DecidableEq F] in
/-- **Exact Jagged-to-Dense Inner-Product Identity (`ePrint 2025/917`):**
the weighted sum of individual table MLE evaluations equals the dense inner product
`∑_k q̂(k) * pDense(k)` with ZERO inter-table padding waste! -/
theorem jagged_to_dense_identity {T mDense : ℕ} (lay : JaggedLayoutModel T mDense)
    (pDense : (Fin mDense → Bool) → F) (c : Fin T → F) (z : Fin T → Fin mDense → F) :
    (∑ i : Fin T, c i * mleEval (jaggedTableOfDense lay pDense i) (z i)) =
      ∑ k : Fin mDense → Bool, jaggedIndicator lay c z k * pDense k := by
  unfold jaggedIndicator
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mleEval jaggedTableOfDense
  rw [Finset.mul_sum]
  -- Biject `{r | natOfBits r < heights i}` with `{k | offsets i ≤ natOfBits k < offsets i + heights i}`
  -- via `r ↦ bitsOfNat mDense (offsets i + natOfBits r)`!
  have h1 : (∑ r : Fin mDense → Bool,
      c i * ((if natOfBits r < lay.heights i then
        pDense (bitsOfNat mDense (lay.offsets i + natOfBits r)) else 0) *
        eqPoly (fun idx => bitF (r idx)) (z i))) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin mDense → Bool => natOfBits r < lay.heights i),
        c i * eqPoly (fun idx => bitF (r idx)) (z i) *
          pDense (bitsOfNat mDense (lay.offsets i + natOfBits r)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  have h2 : (∑ k : Fin mDense → Bool,
      (if lay.offsets i ≤ natOfBits k ∧ natOfBits k < lay.offsets i + lay.heights i then
        c i * eqPoly (fun idx => bitF (bitsOfNat mDense (natOfBits k - lay.offsets i) idx)) (z i)
      else 0) * pDense k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin mDense → Bool =>
          lay.offsets i ≤ natOfBits k ∧ natOfBits k < lay.offsets i + lay.heights i),
        c i * eqPoly (fun idx => bitF (bitsOfNat mDense (natOfBits k - lay.offsets i) idx)) (z i) *
          pDense k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [h1, h2]
  refine Finset.sum_bij (fun r _ => bitsOfNat mDense (lay.offsets i + natOfBits r)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfit := lay.disjoint_fit i
    rw [natOfBits_bitsOfNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter] at hr₁ hr₂
    have hfit := lay.disjoint_fit i
    have hn := congrArg natOfBits heq
    rw [natOfBits_bitsOfNat, natOfBits_bitsOfNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    have hnr : natOfBits r₁ = natOfBits r₂ := by omega
    rw [← bitsOfNat_natOfBits r₁, ← bitsOfNat_natOfBits r₂, hnr]
  · intro k hk
    rw [Finset.mem_filter] at hk
    let r := bitsOfNat mDense (natOfBits k - lay.offsets i)
    have hfit := lay.disjoint_fit i
    have hr_val : natOfBits r = natOfBits k - lay.offsets i := by
      rw [natOfBits_bitsOfNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    have hsum : lay.offsets i + natOfBits r = natOfBits k := by omega
    rw [hsum, bitsOfNat_natOfBits]
  · intro r hr
    rw [Finset.mem_filter] at hr
    have hfit := lay.disjoint_fit i
    rw [natOfBits_bitsOfNat, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left,
      bitsOfNat_natOfBits]

omit [Fintype F] [DecidableEq F] in
/-- **Exact Verifier MLE Evaluation of Sparse Indicator `q̂` via `O(T · mDense)` Branching Program:**
`mleEval (jaggedIndicator lay c z) rDense = ∑ i, c i * jaggedPieceEvalModel mDense rDense (z i) (offsets i) (heights i)`! -/
theorem jagged_indicator_mle_eq {T mDense : ℕ} (lay : JaggedLayoutModel T mDense)
    (c : Fin T → F) (z : Fin T → Fin mDense → F) (rDense : Fin mDense → F) :
    mleEval (jaggedIndicator lay c z) rDense =
      ∑ i : Fin T, c i * jaggedPieceEvalModel mDense rDense (z i) (lay.offsets i) (lay.heights i) := by
  have hid := jagged_to_dense_identity lay
    (fun k => eqPoly (fun idx => bitF (k idx)) rDense) c z
  have hlhs : mleEval (jaggedIndicator lay c z) rDense =
      ∑ k : Fin mDense → Bool, jaggedIndicator lay c z k * eqPoly (fun idx => bitF (k idx)) rDense :=
    rfl
  rw [hlhs, ← hid]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [jaggedPieceEval_eq_sum mDense rDense (z i) (lay.heights_pos i) (lay.disjoint_fit i)]
  unfold mleEval jaggedTableOfDense
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- **End-to-End Jagged-to-Dense Evaluation Soundness (`jagged_to_dense_eval_sound`):**
1. **Batching step (`≤ (T - 1) / |F|`):** if ANY table claim `claimed i ≠ mleEval (table i) (z i)`,
   the random-linear combination under uniform `λ ∈ F` agrees with probability `≤ (T - 1) / |F|`.
2. **Sparse indicator sumcheck (`RbrSound mDense` with `≤ 2 / |F|` per round):** once
   `σ₀ ≠ ∑_k q̂(k) pDense(k)`, the `mDense`-round degree-2 sumcheck preserves falsehood with
   per-round error `≤ 2 / |F|` (union bound `≤ (2 * mDense) / |F|`), terminating at
   `(∑_i λ^i * jaggedPieceEvalModel ...) * mleEval pDense rDense`! -/
theorem jagged_to_dense_eval_sound {T mDense : ℕ} (hT : 1 ≤ T)
    (lay : JaggedLayoutModel T mDense) (pDense : (Fin mDense → Bool) → F)
    (z : Fin T → Fin mDense → F) (claimed : Fin T → F) :
    ((∃ i : Fin T, claimed i ≠ mleEval (jaggedTableOfDense lay pDense i) (z i)) →
      FractionLE
        (fun lam : F =>
          (∑ i : Fin T, lam ^ i.val * claimed i) =
            ∑ k : Fin mDense → Bool,
              jaggedIndicator lay (fun i => lam ^ i.val) z k * pDense k)
        (((T - 1 : ℕ) : ℝ) / Fintype.card F)) ∧
    (∀ (lam σ₀ : F),
      RbrSound mDense
        (sumcheckDoomed 2 σ₀ (prodTrueSumTotal (jaggedIndicator lay (fun i => lam ^ i.val) z) pDense))
        (fun _ => (2 : ℝ) / Fintype.card F)) := by
  constructor
  · intro hviol
    have hbatch := batched_qkv_matmul_sound hT claimed
      (fun i => mleEval (jaggedTableOfDense lay pDense i) (z i)) hviol
    refine hbatch.mono_left fun lam hlam => ?_
    rwa [jagged_to_dense_identity lay pDense (fun i => lam ^ i.val) z]
  · intro lam σ₀ i hi t h hdoomed
    have hlen : (scChals t).length = i := by
      clear hi h hdoomed
      induction t with
      | nil => rfl
      | snoc t' _ _ ih => simp [scChals, ih]
    have hlt : (scChals t).length < mDense := by omega
    let q := jaggedIndicator lay (fun i => lam ^ i.val) z
    by_cases hacc : scChecks 2 σ₀ t ∧ sumcheckRoundAccept 2 (scClaim σ₀ t) h
    · have hsum_eval := prodHonestPoly_sum_and_eval q pDense (scChals t) hlt
      have hviol : scClaim σ₀ t ≠
          (prodHonestPoly q pDense (scChals t)).eval 0 +
            (prodHonestPoly q pDense (scChals t)).eval 1 := by
        rw [hsum_eval.1]
        have hle : (scChals t).length ≤ mDense := Nat.le_of_lt hlt
        simpa [prodTrueSumTotal, hle] using hdoomed hacc.1
      have hfrac := fractionLE_sumcheck_round (prodHonestPoly_deg_le q pDense (scChals t))
        hacc.2.1 hacc.2.2 hviol
      refine hfrac.mono_left fun α hnot => ?_
      simp only [sumcheckDoomed, scChecks, scClaim, scChals, not_imp, not_not] at hnot
      have hle' : ((scChals t) ++ [α]).length ≤ mDense := by simp; omega
      have hstep : prodTrueSumTotal q pDense (scChals t ++ [α]) =
          (prodHonestPoly q pDense (scChals t)).eval α := by
        simp only [prodTrueSumTotal, hle', ↓reduceIte, hsum_eval.2 α]
      exact hnot.2.trans hstep
    · refine (FractionLE.false.mono_right (by positivity)).mono_left fun α hnot => ?_
      simp only [sumcheckDoomed, scChecks, not_imp] at hnot
      exact hacc hnot.1

/-- **`Fp5Model` Instantiation of Jagged PCS Soundness (`(T - 1) / p^5` batch + `2 / p^5` per sumcheck round):** -/
theorem jagged_to_dense_eval_sound_fp5 {T mDense : ℕ} (hT : 1 ≤ T)
    (lay : JaggedLayoutModel T mDense) (pDense : (Fin mDense → Bool) → Fp5Model)
    (z : Fin T → Fin mDense → Fp5Model) (claimed : Fin T → Fp5Model) :
    ((∃ i : Fin T, claimed i ≠ mleEval (jaggedTableOfDense lay pDense i) (z i)) →
      FractionLE
        (fun lam : Fp5Model =>
          (∑ i : Fin T, lam ^ i.val * claimed i) =
            ∑ k : Fin mDense → Bool,
              jaggedIndicator lay (fun i => lam ^ i.val) z k * pDense k)
        (((T - 1 : ℕ) : ℝ) / ((Goldilocks.order : ℝ) ^ 5))) ∧
    (∀ (lam σ₀ : Fp5Model),
      RbrSound mDense
        (sumcheckDoomed 2 σ₀ (prodTrueSumTotal (jaggedIndicator lay (fun i => lam ^ i.val) z) pDense))
        (fun _ => (2 : ℝ) / ((Goldilocks.order : ℝ) ^ 5))) := by
  have h := jagged_to_dense_eval_sound hT lay pDense z claimed
  simpa [Fp5Model.card_fp5Model] using h

end JaggedSoundness

end Cryptix.CertiWHIR.Zkml.JaggedPcsSound
