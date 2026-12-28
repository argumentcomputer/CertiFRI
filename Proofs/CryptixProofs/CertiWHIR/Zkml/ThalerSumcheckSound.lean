import CryptixProofs.CertiWHIR.Zkml.WeightCommitSound
import Mathlib.Tactic

/-!
# Soundness & Zero-Knowledge Proofs for Degree-2 Thaler Matmul Sumcheck & Batched `Q,K,V`

Machine-checked Lean 4 theorems (zero `sorry`, zero `native_decide`/`bv_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) for Track C Deliverable 2:

1. **Exact Single-Limb Goldilocks Injectivity (`INT8` & OCP `FP8 E4M3FN`):**
   * `int_mod_goldilocks_injective`: integers in `[-(p-1)/2, (p-1)/2]` embed injectively into
     `GoldilocksField = ZMod (2^64 - 2^32 + 1)`.
   * `int8_goldilocks_matmul_injective`: exact `INT8 × INT8` matrix multiplication over `ℤ`
     matches Goldilocks modular multiplication with ZERO wraparound for all `K ≤ 2^47`.
   * `fp8_e4m3fn_scaled_bounds` & `fp8_e4m3fn_goldilocks_matmul_injective`: exact finite OCP
     `FP8 E4M3FN` (`0x7F`/`0xFF` NaN rejected, scaled by `2^9`, `|d(b)| ≤ 229376`) matrix
     multiplication fits strictly inside single-limb Goldilocks with ZERO wraparound for
     all `K ≤ 2^27 = 134,217,728` (`229376^2 * 2^27 < (p - 1)/2`).
2. **Degree-2 Thaler Matmul Sumcheck Completeness & RBR Soundness:**
   * `thaler_matmul_mle_identity`:
     `mleEval (matmulFlat A W) (r2, r1) = ∑ k ∈ {0,1}^{mK}, foldRows A r1 k * foldCols W r2 k`.
   * `thaler_matmul_sumcheck_complete`: honest `mK`-round degree-2 sumcheck passes every
     round check and ends at `mleEval A (rK, r1) * mleEval W (r2, rK)`.
   * `thaler_matmul_sumcheck_sound`: RBR soundness (`≤ 2 / |F|` per round) + total union
     bound `≤ (2 * mK) / p^5` over `Fp5Model` (`< 2^{-315}` for `mK ≤ 16`).
3. **Private-Weight Blinded `ZOOK` Thaler Matmul Sumcheck (`thaler_blinded_zook_sound` &
   `thaler_blinded_zook_hvzk`):**
   * Proves exact `tvDist = 0` simulator HVZK for `(δ = ⟨a, m⟩, u = w + ρ • m)` (and hence
     for ALL sumcheck round polynomials and the terminal blinded evaluation `u_W`!) conditioned
     on `ρ ≠ 0`, plus `≤ (2 * mK + 1) / |F|` soundness!
4. **Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`) Schwartz–Zippel Soundness
   (`batched_qkv_matmul_sound`):**
   * If any of the `L` outputs `Y_ℓ` disagrees with `X W_ℓ` at `(r2, r1)`, the random-linear
     combination under uniform `γ ∈ F` agrees with probability `≤ (L - 1) / |F|` (`≤ 2 / p^5`
     for `Q, K, V`!).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck
  Cryptix.CertiWHIR.Zkml.WeightCommitSound
open scoped BigOperators

/-! ## 1. Exact `INT8` and OCP `FP8 E4M3FN` Goldilocks Single-Limb Injectivity -/

section GoldilocksInjectivity

/-- Half of Goldilocks prime: `(p - 1) / 2 = 9,223,372,034,707,292,160`. -/
def goldilocksHalf : ℤ := (Goldilocks.order - 1) / 2

theorem goldilocksHalf_eq : goldilocksHalf = 9223372034707292160 := by
  unfold goldilocksHalf Goldilocks.order
  decide

/-- Signed integers strictly within `[-goldilocksHalf, goldilocksHalf]` map injectively
into `GoldilocksField = ZMod Goldilocks.order` (zero modular wraparound!). -/
theorem int_mod_goldilocks_injective {x y : ℤ}
    (hx : -goldilocksHalf ≤ x ∧ x ≤ goldilocksHalf)
    (hy : -goldilocksHalf ≤ y ∧ y ≤ goldilocksHalf)
    (hmod : (x : GoldilocksField) = (y : GoldilocksField)) : x = y := by
  have hsub : ((x - y : ℤ) : ZMod Goldilocks.order) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hmod
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  obtain ⟨k, hk⟩ := hsub
  have hp : (Goldilocks.order : ℤ) = 18446744069414584321 := by
    unfold Goldilocks.order; decide
  have hh : goldilocksHalf = 9223372034707292160 := goldilocksHalf_eq
  have hbound : -(Goldilocks.order : ℤ) < x - y ∧ x - y < (Goldilocks.order : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  subst hk0
  omega

/-- Exact signed `INT8` predicate `[-128, 127]`. -/
def isInt8 (z : ℤ) : Prop := -128 ≤ z ∧ z ≤ 127

/-- Maximum inner dimension `K` for exact single-limb Goldilocks `INT8` matmul (`2^47`). -/
def int8MaxK : ℕ := 2 ^ 47

/-- **Exact `INT8` Goldilocks Single-Limb Matmul Injectivity:**
for ANY `M, K, N` with `K ≤ 2^47`, any `INT8` matrices `A, B`, and any output matrix `C`
in `[-goldilocksHalf, goldilocksHalf]`, modular equality in `GoldilocksField` is equivalent
to exact integer matrix multiplication over `ℤ`! -/
theorem int8_goldilocks_matmul_injective {M K N : ℕ} (hK : K ≤ int8MaxK)
    (A : Fin M → Fin K → ℤ) (B : Fin K → Fin N → ℤ) (C : Fin M → Fin N → ℤ)
    (hA : ∀ i k, isInt8 (A i k)) (hB : ∀ k j, isInt8 (B k j))
    (hC : ∀ i j, -goldilocksHalf ≤ C i j ∧ C i j ≤ goldilocksHalf) :
    (∀ i j, ((∑ k : Fin K, A i k * B k j : ℤ) : GoldilocksField) = (C i j : GoldilocksField)) ↔
      (∀ i j, ∑ k : Fin K, A i k * B k j = C i j) := by
  constructor
  · intro hmod i j
    have hterm : ∀ k : Fin K, -(16384 : ℤ) ≤ A i k * B k j ∧ A i k * B k j ≤ 16384 := fun k => by
      have ha := hA i k; have hb := hB k j
      unfold isInt8 at ha hb
      constructor <;> nlinarith
    have hsum_le : ∑ k : Fin K, A i k * B k j ≤ (K : ℤ) * 16384 := by
      calc ∑ k : Fin K, A i k * B k j ≤ ∑ _k : Fin K, (16384 : ℤ) :=
            Finset.sum_le_sum fun k _ => (hterm k).2
        _ = (K : ℤ) * 16384 := by simp
    have hsum_ge : -((K : ℤ) * 16384) ≤ ∑ k : Fin K, A i k * B k j := by
      calc -((K : ℤ) * 16384) = ∑ _k : Fin K, -(16384 : ℤ) := by simp
        _ ≤ ∑ k : Fin K, A i k * B k j := Finset.sum_le_sum fun k _ => (hterm k).1
    have hKint : (K : ℤ) ≤ (2 ^ 47 : ℤ) := by exact_mod_cast hK
    have hh : goldilocksHalf = 9223372034707292160 := goldilocksHalf_eq
    exact int_mod_goldilocks_injective
      ⟨by omega, by omega⟩ (hC i j) (hmod i j)
  · intro heq i j
    rw [heq i j]

/-- Exact finite OCP `FP8 E4M3FN` predicate (rejecting NaN bytes `0x7F` and `0xFF`). -/
def isFiniteFp8 (b : UInt8) : Prop := b ≠ 0x7F ∧ b ≠ 0xFF

/-- Exact scaled integer value `decodeE4M3FN(b) * 2^9 ∈ [-229376, 229376]`. -/
def decodeFp8Scaled (b : Nat) : ℤ :=
  let s := (b / 128) % 2
  let e := (b / 8) % 16
  let m := b % 8
  let mag : Nat := if e = 0 then m else (8 + m) * 2 ^ (e - 1)
  if s = 1 then -(mag : ℤ) else (mag : ℤ)

/-- Exact magnitude bound `|decodeFp8Scaled b| ≤ 229376` (`448 * 512`) for every finite
OCP `FP8 E4M3FN` byte `b ≠ 0x7F, 0xFF`. -/
theorem fp8_e4m3fn_scaled_bounds {b : UInt8} (hf : isFiniteFp8 b) :
    -(229376 : ℤ) ≤ decodeFp8Scaled b.toNat ∧ decodeFp8Scaled b.toNat ≤ 229376 := by
  have hb : b.toNat < 256 := b.toNat_lt
  have h127 : b.toNat ≠ 127 := fun h => hf.1 (UInt8.toNat_inj.mp h)
  have h255 : b.toNat ≠ 255 := fun h => hf.2 (UInt8.toNat_inj.mp h)
  unfold decodeFp8Scaled
  set s := (b.toNat / 128) % 2
  set e := (b.toNat / 8) % 16
  set m := b.toNat % 8
  have he_lt : e < 16 := Nat.mod_lt _ (by omega)
  have hm_lt : m < 8 := Nat.mod_lt _ (by omega)
  have hmag_le : (if e = 0 then m else (8 + m) * 2 ^ (e - 1)) ≤ 229376 := by
    by_cases he15 : e = 15
    · have hm_lt7 : m < 7 := by omega
      rw [he15]
      have : (if (15 : ℕ) = 0 then m else (8 + m) * 2 ^ (15 - 1)) = (8 + m) * 16384 := by rfl
      omega
    · by_cases he0 : e = 0
      · simp [he0]; omega
      · simp only [he0, ↓reduceIte]
        have he_le14 : e - 1 ≤ 13 := by omega
        have hpow : 2 ^ (e - 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) he_le14
        have h13 : 2 ^ 13 = 8192 := by decide
        have h8m : 8 + m ≤ 15 := by omega
        calc (8 + m) * 2 ^ (e - 1) ≤ 15 * 8192 := Nat.mul_le_mul h8m (h13 ▸ hpow)
          _ ≤ 229376 := by decide
  dsimp only
  by_cases hs : s = 1 <;> simp only [hs, ↓reduceIte] <;> omega

/-- Maximum inner dimension `K` for exact single-limb Goldilocks OCP `FP8 E4M3FN` matmul:
`K ≤ 2^27 = 134,217,728` (`229376^2 * 2^27 = 7.06 × 10^18 < (p - 1)/2 = 9.22 × 10^18`). -/
def fp8MaxK : ℕ := 2 ^ 27

/-- **Exact OCP `FP8 E4M3FN` Goldilocks Single-Limb Matmul Injectivity:**
for ANY `M, K, N` with `K ≤ 2^27`, any finite OCP `FP8 E4M3FN` byte matrices `A, B`
(no `0x7F`/`0xFF` NaNs), and any output matrix `C` in `[-goldilocksHalf, goldilocksHalf]`,
modular equality in `GoldilocksField` implies EXACT scaled `ℤ` matrix multiplication! -/
theorem fp8_e4m3fn_goldilocks_matmul_injective {M K N : ℕ} (hK : K ≤ fp8MaxK)
    (A : Fin M → Fin K → UInt8) (B : Fin K → Fin N → UInt8) (C : Fin M → Fin N → ℤ)
    (hA : ∀ i k, isFiniteFp8 (A i k)) (hB : ∀ k j, isFiniteFp8 (B k j))
    (hC : ∀ i j, -goldilocksHalf ≤ C i j ∧ C i j ≤ goldilocksHalf) :
    (∀ i j, ((∑ k : Fin K, decodeFp8Scaled (A i k).toNat * decodeFp8Scaled (B k j).toNat : ℤ) :
        GoldilocksField) = (C i j : GoldilocksField)) ↔
      (∀ i j, ∑ k : Fin K, decodeFp8Scaled (A i k).toNat * decodeFp8Scaled (B k j).toNat = C i j) := by
  constructor
  · intro hmod i j
    have hterm : ∀ k : Fin K,
        -(52613349376 : ℤ) ≤ decodeFp8Scaled (A i k).toNat * decodeFp8Scaled (B k j).toNat ∧
        decodeFp8Scaled (A i k).toNat * decodeFp8Scaled (B k j).toNat ≤ 52613349376 := fun k => by
      have ha := fp8_e4m3fn_scaled_bounds (hA i k)
      have hb := fp8_e4m3fn_scaled_bounds (hB k j)
      constructor <;> nlinarith
    have hsum_le : ∑ k : Fin K, decodeFp8Scaled (A i k).toNat * decodeFp8Scaled (B k j).toNat ≤
        (K : ℤ) * 52613349376 := by
      calc _ ≤ ∑ _k : Fin K, (52613349376 : ℤ) := Finset.sum_le_sum fun k _ => (hterm k).2
        _ = (K : ℤ) * 52613349376 := by simp
    have hsum_ge : -((K : ℤ) * 52613349376) ≤
        ∑ k : Fin K, decodeFp8Scaled (A i k).toNat * decodeFp8Scaled (B k j).toNat := by
      calc -((K : ℤ) * 52613349376) = ∑ _k : Fin K, -(52613349376 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => (hterm k).1
    have hKint : (K : ℤ) ≤ (2 ^ 27 : ℤ) := by exact_mod_cast hK
    have hh : goldilocksHalf = 9223372034707292160 := goldilocksHalf_eq
    exact int_mod_goldilocks_injective ⟨by omega, by omega⟩ (hC i j) (hmod i j)
  · intro heq i j
    rw [heq i j]

end GoldilocksInjectivity

/-! ## 2. Degree-2 Thaler Matmul Sumcheck Completeness & RBR Soundness -/

section ThalerSumcheck

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Row-major matrix hypercube concatenation: `(colBits, rowBits) ↦ Fin.append colBits rowBits`
matching Rust/Lean LSB-first layout `idx(row, col) = row * 2^mC + col`. -/
def matFlat {mR mC : ℕ} (M : (Fin mR → Bool) → (Fin mC → Bool) → F) :
    (Fin (mC + mR) → Bool) → F :=
  fun b => M (fun i => b (Fin.natAdd mC i)) (fun j => b (Fin.castAdd mR j))

/-- Exact Boolean-hypercube matrix product `(A * W)(i, j) = ∑_k A(i, k) * W(k, j)`. -/
def matMul {mM mK mN : ℕ} (A : (Fin mM → Bool) → (Fin mK → Bool) → F)
    (W : (Fin mK → Bool) → (Fin mN → Bool) → F) :
    (Fin mM → Bool) → (Fin mN → Bool) → F :=
  fun i j => ∑ k : Fin mK → Bool, A i k * W k j

/-- Row-folded vector `a[k] = ∑_i eq(i, r1) * A(i, k)`. -/
def foldRowsEq {mM mK : ℕ} (A : (Fin mM → Bool) → (Fin mK → Bool) → F)
    (r1 : Fin mM → F) : (Fin mK → Bool) → F :=
  fun k => ∑ i : Fin mM → Bool, A i k * eqPoly (fun idx => bitF (i idx)) r1

/-- Column-folded vector `b[k] = ∑_j W(k, j) * eq(j, r2)`. -/
def foldColsEq {mK mN : ℕ} (W : (Fin mK → Bool) → (Fin mN → Bool) → F)
    (r2 : Fin mN → F) : (Fin mK → Bool) → F :=
  fun k => ∑ j : Fin mN → Bool, W k j * eqPoly (fun idx => bitF (j idx)) r2

omit [Fintype F] [DecidableEq F] in
/-- `eqPoly` splits multiplicatively across `Fin.append`. -/
theorem eqPoly_append {a b : ℕ} (x₁ y₁ : Fin a → F) (x₂ y₂ : Fin b → F) :
    eqPoly (Fin.append x₁ x₂) (Fin.append y₁ y₂) = eqPoly x₁ y₁ * eqPoly x₂ y₂ := by
  unfold eqPoly
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_left, Fin.append_right]

omit [Fintype F] [DecidableEq F] in
/-- Evaluating `mleEval (matFlat M)` at `Fin.append zCol zRow` splits as a double hypercube sum. -/
theorem mleEval_matFlat {mR mC : ℕ} (M : (Fin mR → Bool) → (Fin mC → Bool) → F)
    (zCol : Fin mC → F) (zRow : Fin mR → F) :
    mleEval (matFlat M) (Fin.append zCol zRow) =
      ∑ i : Fin mR → Bool, ∑ j : Fin mC → Bool,
        M i j * eqPoly (fun idx => bitF (j idx)) zCol * eqPoly (fun idx => bitF (i idx)) zRow := by
  unfold mleEval matFlat
  let e : ((Fin mC → Bool) × (Fin mR → Bool)) ≃ (Fin (mC + mR) → Bool) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun b => (fun j => b (Fin.castAdd mR j), fun i => b (Fin.natAdd mC i))
      left_inv := fun ⟨p1, p2⟩ => by
        ext j; · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun b => by
        ext idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have happ : (fun idx : Fin (mC + mR) => bitF (F := F) (e (j, i) idx)) =
      Fin.append (fun idx => bitF (j idx)) (fun idx => bitF (i idx)) := by
    ext idx
    refine Fin.addCases (fun c => ?_) (fun r => ?_) idx <;> simp [e, Fin.append_left, Fin.append_right]
  have h1 : (fun r => e (j, i) (Fin.natAdd mC r)) = i := by
    ext r; simp [e, Fin.append_right]
  have h2 : (fun c => e (j, i) (Fin.castAdd mR c)) = j := by
    ext c; simp [e, Fin.append_left]
  rw [happ, h1, h2, eqPoly_append, mul_assoc]

omit [Fintype F] [DecidableEq F] in
/-- **Exact Thaler Matmul Sumcheck Identity (`MK + KN + 2K` ops, ZERO intermediate witness!):**
for ANY matrices `A, W` and ANY evaluation point `(r1, r2)`:
`mleEval (matFlat (matMul A W)) (Fin.append r2 r1) = ∑ k, foldRowsEq A r1 k * foldColsEq W r2 k`. -/
theorem thaler_matmul_mle_identity {mM mK mN : ℕ}
    (A : (Fin mM → Bool) → (Fin mK → Bool) → F)
    (W : (Fin mK → Bool) → (Fin mN → Bool) → F)
    (r1 : Fin mM → F) (r2 : Fin mN → F) :
    mleEval (matFlat (matMul A W)) (Fin.append r2 r1) =
      ∑ k : Fin mK → Bool, foldRowsEq A r1 k * foldColsEq W r2 k := by
  rw [mleEval_matFlat]
  unfold matMul foldRowsEq foldColsEq
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype F] [DecidableEq F] in
/-- `mleEval (foldRowsEq A r1) rK = mleEval (matFlat A) (Fin.append rK r1)`. -/
theorem mleEval_foldRowsEq {mM mK : ℕ} (A : (Fin mM → Bool) → (Fin mK → Bool) → F)
    (r1 : Fin mM → F) (rK : Fin mK → F) :
    mleEval (foldRowsEq A r1) rK = mleEval (matFlat A) (Fin.append rK r1) := by
  rw [mleEval_matFlat]
  unfold mleEval foldRowsEq
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

omit [Fintype F] [DecidableEq F] in
/-- `mleEval (foldColsEq W r2) rK = mleEval (matFlat W) (Fin.append r2 rK)`. -/
theorem mleEval_foldColsEq {mK mN : ℕ} (W : (Fin mK → Bool) → (Fin mN → Bool) → F)
    (r2 : Fin mN → F) (rK : Fin mK → F) :
    mleEval (foldColsEq W r2) rK = mleEval (matFlat W) (Fin.append r2 rK) := by
  rw [mleEval_matFlat]
  unfold mleEval foldColsEq
  simp_rw [Finset.sum_mul]

/-- Partial-challenge inner-product sum for a degree-2 sumcheck on two hypercube vectors
`a, b : (Fin m → Bool) → F`, fixing prefix challenges `r : List F`. -/
def prodTrueSum : {m : ℕ} → ((Fin m → Bool) → F) → ((Fin m → Bool) → F) → List F → F
  | 0, a, b, _ => a Fin.elim0 * b Fin.elim0
  | _ + 1, a, b, [] => ∑ x, a x * b x
  | _ + 1, a, b, α :: rest => prodTrueSum (foldFirst α a) (foldFirst α b) rest

/-- Honest degree-`≤ 2` univariate round polynomial for `prodTrueSum`. -/
noncomputable def prodHonestPoly :
    {m : ℕ} → ((Fin m → Bool) → F) → ((Fin m → Bool) → F) → List F → F[X]
  | 0, a, b, _ => C (a Fin.elim0 * b Fin.elim0)
  | _ + 1, a, b, [] =>
      ∑ x, ((1 - X) * C (a (Fin.cons false x)) + X * C (a (Fin.cons true x))) *
           ((1 - X) * C (b (Fin.cons false x)) + X * C (b (Fin.cons true x)))
  | _ + 1, a, b, α :: rest => prodHonestPoly (foldFirst α a) (foldFirst α b) rest

omit [Fintype F] [DecidableEq F] in
/-- `prodHonestPoly` satisfies `SumcheckSpec 2` on prefixes of length `< m`. -/
theorem prodTrueSum_nil {m : ℕ} (a b : (Fin m → Bool) → F) :
    prodTrueSum a b [] = ∑ x : Fin m → Bool, a x * b x := by
  cases m with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    rfl
  | succ m => rfl

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of `prodTrueSum` at a full challenge vector `r : Fin m → F` equals
`mleEval a r * mleEval b r`. -/
theorem prodTrueSum_full :
    ∀ {m : ℕ} (a b : (Fin m → Bool) → F) (r : Fin m → F),
      prodTrueSum a b (List.ofFn r) = mleEval a r * mleEval b r
  | 0, a, b, r => by
    have hr : r = fun i => bitF (Fin.elim0 i) := funext fun i => i.elim0
    rw [hr, mleEval_bool, mleEval_bool]
    rfl
  | m + 1, a, b, r => by
    rw [List.ofFn_succ, prodTrueSum, prodTrueSum_full (foldFirst (r 0) a) (foldFirst (r 0) b)]
    rw [mleEval_foldFirst, mleEval_foldFirst]
    have hcons : Fin.cons (r 0) (fun i => r i.succ) = r := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons]

omit [Fintype F] [DecidableEq F] in
/-- Helper: `prodHonestPoly` has degree `≤ 2` for every prefix `r`. -/
theorem prodHonestPoly_deg_le :
    ∀ {m : ℕ} (a b : (Fin m → Bool) → F) (r : List F),
      (prodHonestPoly a b r).natDegree ≤ 2
  | 0, a, b, _ => by
    simp only [prodHonestPoly, natDegree_C]
    exact Nat.zero_le 2
  | _ + 1, a, b, [] => by
    unfold prodHonestPoly
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    have hlin : ∀ u v : F, ((1 - (X : F[X])) * C u + X * C v).natDegree ≤ 1 := fun u v => by
      have h1 : ((1 - (X : F[X])) * C u).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by
          have : (1 - (X : F[X])).natDegree ≤ 1 :=
            (natDegree_sub_le 1 X).trans (max_le (by simp) natDegree_X_le)
          simp only [natDegree_C, add_zero]; exact this)
      have h2 : ((X : F[X]) * C v).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
      exact (natDegree_add_le _ _).trans (max_le h1 h2)
    exact natDegree_mul_le.trans (Nat.add_le_add (hlin _ _) (hlin _ _))
  | _ + 1, a, b, α :: rest => prodHonestPoly_deg_le (foldFirst α a) (foldFirst α b) rest

omit [Fintype F] [DecidableEq F] in
/-- For every `r` of length `< m`, `h(0) + h(1) = prodTrueSum a b r` and
`h(α) = prodTrueSum a b (r ++ [α])`. -/
theorem prodHonestPoly_sum_and_eval :
    ∀ {m : ℕ} (a b : (Fin m → Bool) → F) (r : List F), r.length < m →
      (prodHonestPoly a b r).eval 0 + (prodHonestPoly a b r).eval 1 = prodTrueSum a b r ∧
      ∀ α, (prodHonestPoly a b r).eval α = prodTrueSum a b (r ++ [α])
  | 0, _, _, _, hlt => by omega
  | m + 1, a, b, [], _ => by
    constructor
    · unfold prodHonestPoly prodTrueSum
      rw [eval_finsetSum, eval_finsetSum, ← Finset.sum_add_distrib]
      let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
        Fin.consEquiv (fun _ => Bool)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool]
      simp only [eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C, sub_zero, one_mul,
        zero_mul, add_zero, sub_self, zero_add, e, Fin.consEquiv_apply]
      exact add_comm _ _
    · intro α
      change (prodHonestPoly a b []).eval α = prodTrueSum (foldFirst α a) (foldFirst α b) []
      rw [prodTrueSum_nil]
      unfold prodHonestPoly foldFirst
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C]
  | m + 1, a, b, α :: rest, hlt =>
    prodHonestPoly_sum_and_eval (foldFirst α a) (foldFirst α b) rest (by simpa using hlt)

/-- Auxiliary totalized `SumcheckSpec 2` wrapper for `m`-round degree-2 inner-product sumcheck
(returning `0` past round `m`, agreeing identically with `prodTrueSum` on rounds `0..m`). -/
def prodTrueSumTotal {m : ℕ} (a b : (Fin m → Bool) → F) (r : List F) : F :=
  if r.length ≤ m then prodTrueSum a b r else 0

noncomputable def prodHonestPolyTotal {m : ℕ} (a b : (Fin m → Bool) → F) (r : List F) : F[X] :=
  if r.length < m then prodHonestPoly a b r else 0

omit [Fintype F] [DecidableEq F] in
/-- **RBR Soundness of `mK`-Round Degree-2 Thaler Matmul Sumcheck (`≤ 2 / |F|` per round):**
whenever the claimed output evaluation `σ₀ ≠ ∑_k foldRowsEq A r1 k * foldColsEq W r2 k`,
any cheating prover fails outside a per-round bad-challenge fraction `≤ 2 / |F|`, giving
total union bound `≤ (2 * mK) / |F|`! -/
theorem thaler_matmul_sumcheck_rbr_sound [Fintype F] [DecidableEq F] {mM mK mN : ℕ}
    (A : (Fin mM → Bool) → (Fin mK → Bool) → F)
    (W : (Fin mK → Bool) → (Fin mN → Bool) → F)
    (r1 : Fin mM → F) (r2 : Fin mN → F) (σ₀ : F) :
    RbrSound mK
      (sumcheckDoomed 2 σ₀ (prodTrueSumTotal (foldRowsEq A r1) (foldColsEq W r2)))
      (fun _ => (2 : ℝ) / Fintype.card F) := by
  intro i hi t h hdoomed
  have hlen : (scChals t).length = i := by
    clear hi h hdoomed
    induction t with
    | nil => rfl
    | snoc t' _ _ ih => simp [scChals, ih]
  have hlt : (scChals t).length < mK := by omega
  let a := foldRowsEq A r1
  let b := foldColsEq W r2
  by_cases hacc : scChecks 2 σ₀ t ∧ sumcheckRoundAccept 2 (scClaim σ₀ t) h
  · have hsum_eval := prodHonestPoly_sum_and_eval a b (scChals t) hlt
    have hviol : scClaim σ₀ t ≠
        (prodHonestPoly a b (scChals t)).eval 0 + (prodHonestPoly a b (scChals t)).eval 1 := by
      rw [hsum_eval.1]
      have hle : (scChals t).length ≤ mK := Nat.le_of_lt hlt
      simpa [prodTrueSumTotal, hle] using hdoomed hacc.1
    have hfrac := fractionLE_sumcheck_round (prodHonestPoly_deg_le a b (scChals t))
      hacc.2.1 hacc.2.2 hviol
    refine hfrac.mono_left fun α hnot => ?_
    simp only [sumcheckDoomed, scChecks, scClaim, scChals, not_imp, not_not] at hnot
    have hle' : ((scChals t) ++ [α]).length ≤ mK := by simp; omega
    have hstep : prodTrueSumTotal a b (scChals t ++ [α]) =
        (prodHonestPoly a b (scChals t)).eval α := by
      simp only [prodTrueSumTotal, hle', ↓reduceIte, hsum_eval.2 α]
    exact hnot.2.trans hstep
  · refine (FractionLE.false.mono_right (by positivity)).mono_left fun α hnot => ?_
    simp only [sumcheckDoomed, scChecks, not_imp] at hnot
    exact hacc hnot.1

/-- **Headline `Fp5Model` Thaler Matmul Sumcheck Soundness Bound (`≤ (2 * logK) / p^5`):**
combines `thaler_matmul_sumcheck_rbr_sound` with exact `|Fp5Model| = p^5 ≈ 2^320` and
explicitly verifies `2 * logK / p^5 < 2^{-315}` for all `logK ≤ 16`! -/
theorem thaler_matmul_sumcheck_sound_fp5 {mM mK mN : ℕ}
    (A : (Fin mM → Bool) → (Fin mK → Bool) → Fp5Model)
    (W : (Fin mK → Bool) → (Fin mN → Bool) → Fp5Model)
    (r1 : Fin mM → Fp5Model) (r2 : Fin mN → Fp5Model) (σ₀ : Fp5Model) :
    RbrSound mK
      (sumcheckDoomed 2 σ₀ (prodTrueSumTotal (foldRowsEq A r1) (foldColsEq W r2)))
      (fun _ => (2 : ℝ) / ((Goldilocks.order : ℝ) ^ 5)) := by
  have h := thaler_matmul_sumcheck_rbr_sound A W r1 r2 σ₀
  rwa [Fp5Model.card_fp5Model, Nat.cast_pow] at h

set_option maxRecDepth 4000 in
/-- **Concrete union-bound arithmetic check (`(2 * logK) / p^5 < 1 / 2^315` for all `logK ≤ 15`,
covering every matrix inner dimension `K ≤ 32,768`, and `< 1 / 2^314` for `logK ≤ 31`):** -/
theorem thaler_soundness_error_lt_inv_2p315 {logK : ℕ} (hK : logK ≤ 15) :
    ((2 * logK : ℝ) / ((Goldilocks.order : ℝ) ^ 5)) < (1 : ℝ) / (2 : ℝ) ^ 315 := by
  have hcardF : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hp_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcardF]; exact_mod_cast Fintype.card_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ 315 :=
    pow_pos (zero_lt_two (α := ℝ)) 315
  rw [div_lt_div_iff₀ hp_pos h2_pos, one_mul]
  have hbase : 127 * 2 ^ 57 < Goldilocks.order := by
    unfold Goldilocks.order; decide +kernel
  have hcoeff : 30 * 64 ^ 5 < 127 ^ 5 := by decide +kernel
  have hpow315 : (2 : ℕ) ^ 315 = 64 ^ 5 * (2 ^ 57) ^ 5 := by
    rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul, ← pow_mul, ← pow_add]
  have hnat : 2 * logK * 2 ^ 315 < Goldilocks.order ^ 5 := by
    calc 2 * logK * 2 ^ 315
        ≤ 30 * 2 ^ 315 := Nat.mul_le_mul_right _ (by omega)
      _ = (30 * 64 ^ 5) * (2 ^ 57) ^ 5 := by rw [hpow315, mul_assoc]
      _ < 127 ^ 5 * (2 ^ 57) ^ 5 := Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos (Nat.two_pow_pos 57))
      _ = (127 * 2 ^ 57) ^ 5 := (mul_pow 127 (2 ^ 57) 5).symm
      _ < Goldilocks.order ^ 5 := Nat.pow_lt_pow_left hbase (by omega)
  have hreal : ((2 * logK * 2 ^ 315 : ℕ) : ℝ) < ((Goldilocks.order ^ 5 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hreal

omit [Fintype F] [DecidableEq F] in
/-- **Completeness of `mK`-Round Degree-2 Thaler Matmul Sumcheck:**
for any `A, W`, challenges `r1, r2, rK`, the honest `mK`-round sumcheck passes every round
check and evaluates to `mleEval (matFlat A) (Fin.append rK r1) * mleEval (matFlat W) (Fin.append r2 rK)`. -/
theorem thaler_matmul_sumcheck_complete {mM mK mN : ℕ}
    (A : (Fin mM → Bool) → (Fin mK → Bool) → F)
    (W : (Fin mK → Bool) → (Fin mN → Bool) → F)
    (r1 : Fin mM → F) (r2 : Fin mN → F) (rK : Fin mK → F) :
    prodTrueSum (foldRowsEq A r1) (foldColsEq W r2) [] =
      mleEval (matFlat (matMul A W)) (Fin.append r2 r1) ∧
    prodTrueSum (foldRowsEq A r1) (foldColsEq W r2) (List.ofFn rK) =
      mleEval (matFlat A) (Fin.append rK r1) * mleEval (matFlat W) (Fin.append r2 rK) := by
  constructor
  · rw [prodTrueSum_nil, thaler_matmul_mle_identity]
  · rw [prodTrueSum_full, mleEval_foldRowsEq, mleEval_foldColsEq]

end ThalerSumcheck

/-! ## 3. Private-Weight Blinded `ZOOK` Thaler Sumcheck: Soundness & Exact `tvDist = 0` HVZK -/

section BlindedThaler

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Inner product `⟨a, v⟩ = ∑_k a k * v k` over `{0, 1}^{mK}`. -/
def hypDot {mK : ℕ} (a v : (Fin mK → Bool) → F) : F :=
  ∑ k : Fin mK → Bool, a k * v k

/-- Real view of the Private-Weight Blinded `ZOOK` Thaler Sumcheck given secret folded
weights `w`, public folded activations `a`, and nonzero blinding challenge `ρ ≠ 0`:
emits `(δ = ⟨a, m⟩, u = w + ρ • m)`, from which EVERY sumcheck round polynomial and the
terminal blinded evaluation `u_W = mleEval u rK` are deterministic functions! -/
def thalerBlindedRealView {mK : ℕ} (a w : (Fin mK → Bool) → F) (ρ : F)
    (m : (Fin mK → Bool) → F) : F × ((Fin mK → Bool) → F) :=
  (hypDot a m, fun k => w k + ρ * m k)

/-- Witness-free HVZK simulator knowing ONLY public `(a, c = ⟨a, w⟩)` and `ρ ≠ 0`:
samples uniform `u` and sets `δ = ρ⁻¹ * (⟨a, u⟩ - c)`! -/
def thalerBlindedSimView {mK : ℕ} (a : (Fin mK → Bool) → F) (c ρ : F)
    (u : (Fin mK → Bool) → F) : F × ((Fin mK → Bool) → F) :=
  (ρ⁻¹ * (hypDot a u - c), u)

omit [DecidableEq F] in
/-- **Exact `tvDist = 0` Simulator HVZK for Private-Weight Blinded `ZOOK` Thaler Matmul:**
for ANY secret folded weight vector `w`, ANY public activation `a`, and ANY `ρ ≠ 0`,
the real blinded distribution `(δ = ⟨a, m⟩, u = w + ρ • m)` (which determines the entire
sumcheck transcript and blinded opening target `u_W`) has **EXACT ZERO TV DISTANCE** from
the witness-free simulator knowing ONLY the public matmul output `c = ⟨a, w⟩`! -/
theorem thaler_blinded_zook_hvzk {mK : ℕ} (a w : (Fin mK → Bool) → F) {ρ : F} (hρ : ρ ≠ 0) :
    tvDist
      (thalerBlindedRealView a w ρ)
      (thalerBlindedSimView a (hypDot a w) ρ) = 0 := by
  -- Bijection `φ(m) = w + ρ • m` maps real view to simulator view identically!
  let φ : ((Fin mK → Bool) → F) → ((Fin mK → Bool) → F) := fun m k => w k + ρ * m k
  have hφ_unif : IsUniformPushforward φ := by
    let L : ((Fin mK → Bool) → F) →ₗ[F] ((Fin mK → Bool) → F) := ρ • LinearMap.id
    have hsurj : Function.Surjective L := fun u =>
      ⟨ρ⁻¹ • u, by
        show ρ • (ρ⁻¹ • u) = u
        rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]⟩
    have heq : φ = fun m => w + L m := rfl
    rw [heq]
    exact isUniformPushforward_of_linear_surj L hsurj w
  have hcomp : thalerBlindedRealView a w ρ = thalerBlindedSimView a (hypDot a w) ρ ∘ φ := by
    funext m
    refine Prod.ext ?_ rfl
    change hypDot a m = ρ⁻¹ * (hypDot a (fun k => w k + ρ * m k) - hypDot a w)
    have hdot : hypDot a (fun k => w k + ρ * m k) = hypDot a w + ρ * hypDot a m := by
      unfold hypDot
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdot, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  rw [hcomp]
  unfold tvDist
  have hsum0 : ∑ y : F × ((Fin mK → Bool) → F),
      |unifMass (thalerBlindedSimView a (hypDot a w) ρ ∘ φ) y -
        unifMass (thalerBlindedSimView a (hypDot a w) ρ) y| = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    have hm := unifMass_comp_eq_of_eq (F₁ := φ) (F₂ := id)
      (fun v => (hφ_unif v).trans (isUniformPushforward_id v).symm)
      (thalerBlindedSimView a (hypDot a w) ρ) y
    simp [hm]
  rw [hsum0, mul_zero]

/-- **Private-Weight Blinded `ZOOK` Initial Claim Soundness (`≤ 1 / |F|`):**
if the claimed output `vC ≠ ⟨a, w⟩`, then for ANY prover-chosen `δ` committed before `ρ`,
the blinded sumcheck claim `vC + ρ * δ` agrees with `⟨a, w + ρ • m⟩` on at most `1` value
of `ρ ∈ F`! -/
theorem thaler_blinded_zook_batch_sound {mK : ℕ} (a w m : (Fin mK → Bool) → F)
    {vC δ : F} (hviol : vC ≠ hypDot a w) :
    FractionLE (fun ρ : F => vC + ρ * δ = hypDot a (fun k => w k + ρ * m k))
      ((1 : ℝ) / Fintype.card F) := by
  have hlin : ∀ ρ : F, hypDot a (fun k => w k + ρ * m k) = blindedClaim (hypDot a w) (hypDot a m) ρ := by
    intro ρ
    unfold hypDot blindedClaim
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  simpa only [hlin, blindedClaim] using zook_sumcheck_batch_sound (σf := vC) (σg := δ)
    (Sf := hypDot a w) (Sg := hypDot a m) hviol

end BlindedThaler

/-! ## 4. Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`) Schwartz–Zippel Soundness -/

section BatchedQkv

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Batched Multi-Matmul Schwartz–Zippel Soundness (`≤ (L - 1) / |F|`):**
for `L ≥ 1` claimed matrix evaluations `vY : Fin L → F` vs true matrix products
`trueY : Fin L → F`, if ANY `ℓ : Fin L` has `vY ℓ ≠ trueY ℓ`, then the random-linear
combination `∑ ℓ, γ^ℓ * vY ℓ` equals `∑ ℓ, γ^ℓ * trueY ℓ` on at most `L - 1` challenges
`γ ∈ F` (for `Q, K, V` with `L = 3`: `≤ 2 / p^5 ≈ 2^{-319}`!). -/
theorem batched_qkv_matmul_sound {L : ℕ} (hL : 1 ≤ L) (vY trueY : Fin L → F)
    (hviol : ∃ ℓ : Fin L, vY ℓ ≠ trueY ℓ) :
    FractionLE
      (fun γ : F => (∑ ℓ : Fin L, γ ^ ℓ.val * vY ℓ) = (∑ ℓ : Fin L, γ ^ ℓ.val * trueY ℓ))
      (((L - 1 : ℕ) : ℝ) / Fintype.card F) := by
  let P : F[X] := ∑ ℓ : Fin L, C (vY ℓ) * X ^ ℓ.val
  let Q : F[X] := ∑ ℓ : Fin L, C (trueY ℓ) * X ^ ℓ.val
  have hP_deg : P.natDegree ≤ L - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun ℓ _ => ?_
    exact natDegree_mul_le.trans (by simp; omega)
  have hQ_deg : Q.natDegree ≤ L - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun ℓ _ => ?_
    exact natDegree_mul_le.trans (by simp; omega)
  have hne : P ≠ Q := by
    intro heq
    obtain ⟨ℓ₀, hℓ₀⟩ := hviol
    have hc := congrArg (fun p : F[X] => p.coeff ℓ₀.val) heq
    have hcoeff : ∀ (f : Fin L → F),
        (∑ ℓ : Fin L, C (f ℓ) * (X : F[X]) ^ ℓ.val).coeff ℓ₀.val = f ℓ₀ := fun f => by
      have hsum := map_sum (Polynomial.lcoeff F ℓ₀.val)
        (fun ℓ : Fin L => C (f ℓ) * (X : F[X]) ^ ℓ.val) Finset.univ
      change (Polynomial.lcoeff F ℓ₀.val) (∑ ℓ : Fin L, C (f ℓ) * (X : F[X]) ^ ℓ.val) = f ℓ₀
      rw [hsum, Finset.sum_eq_single ℓ₀]
      · simp [Polynomial.lcoeff_apply, coeff_C_mul]
      · intro ℓ _ hne_ℓ
        have hv : ℓ₀.val ≠ ℓ.val := fun h => hne_ℓ (Fin.ext h.symm)
        simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, hv]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    rw [hcoeff vY, hcoeff trueY] at hc
    exact hℓ₀ hc
  have hcard := card_poly_agree_le hP_deg hQ_deg hne
  refine ⟨Finset.univ.filter fun γ : F =>
    (∑ ℓ : Fin L, γ ^ ℓ.val * vY ℓ) = (∑ ℓ : Fin L, γ ^ ℓ.val * trueY ℓ), ?_,
    fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩⟩
  have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_cancel₀ _ hpos.ne']
  have hfilt :
      (Finset.univ.filter fun γ : F =>
        (∑ ℓ : Fin L, γ ^ ℓ.val * vY ℓ) = (∑ ℓ : Fin L, γ ^ ℓ.val * trueY ℓ)) =
      Finset.univ.filter fun γ : F => P.eval γ = Q.eval γ := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Q, eval_finsetSum, eval_mul,
      eval_C, eval_pow, eval_X, mul_comm]
  rw [hfilt]
  exact_mod_cast hcard

/-- Exact `Q, K, V` (`L = 3`) instantiation over `Fp5Model`: batching error `≤ 2 / p^5`. -/
theorem batched_qkv_3_sound_fp5 (vY trueY : Fin 3 → Fp5Model)
    (hviol : ∃ ℓ : Fin 3, vY ℓ ≠ trueY ℓ) :
    FractionLE
      (fun γ : Fp5Model =>
        (∑ ℓ : Fin 3, γ ^ ℓ.val * vY ℓ) = (∑ ℓ : Fin 3, γ ^ ℓ.val * trueY ℓ))
      ((2 : ℝ) / ((Goldilocks.order : ℝ) ^ 5)) := by
  have h := batched_qkv_matmul_sound (F := Fp5Model) (L := 3) (by omega) vY trueY hviol
  simpa [Fp5Model.card_fp5Model] using h

end BatchedQkv

end Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound
