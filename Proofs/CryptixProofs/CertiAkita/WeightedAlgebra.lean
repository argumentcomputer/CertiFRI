import CryptixProofs.CertiAkita.BlindedHopWeightedAir

/-!
# Round-zero WHIR weight with a sparse upper-half opening

The coefficient ordering is fixed by the actual LSB-first sampler.
Both the initial scalar and the scalar at the folded endpoint refer to
the same weight. The proof applies to arbitrary field-valued weights.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open scoped Classical


def bits (m n : ℕ) : Fin m → Bool := fun i => n.testBit i.val

theorem natOfBits_bits {m n : ℕ} (h : n < 2^m) : natOfBits (bits m n) = n := by
  induction m generalizing n with
  | zero =>
    rw [natOfBits_zero]
    symm; simpa using h
  | succ m ih =>
    have e : bits (m+1) n = Fin.cons (n.testBit 0) (bits m (n/2)) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [bits]
      · intro j
        simp [bits,Nat.testBit_succ]
    rw [e,natOfBits_cons,ih (by rw [pow_succ] at h; omega),Nat.testBit_zero]
    split <;> simp_all <;> omega

/-- The sparse MSB functional, with the lower half occupying the first
2^m coefficients of the original polynomial. -/
def high (m : ℕ) (w : Array GoldilocksExt5) (P : Fp5Model[X]) : Fp5Model :=
  ∑ j : Fin w.size, w[j].toModel * P.coeff (2^m+j.val)

/-- The actual Boolean-cube indicator for each upper-half coefficient. -/
def sparse (m : ℕ) (w : Array GoldilocksExt5) (b : Fin (m+1) → Bool) : Fp5Model :=
  ∑ j : Fin w.size, if bits (m+1) (2^m+j.val) = b then w[j].toModel else 0

theorem sparse_dot {m : ℕ} (w : Array GoldilocksExt5) (h : w.size ≤ 2^m) (P : Fp5Model[X]) :
    whirClaimSum (sparse m w) (polyTable (m+1) P) = high m w P := by
  unfold whirClaimSum sparse high
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, polyTable]
  rw [natOfBits_bits (by rw [pow_succ]; omega : 2^m+j.val < 2^(m+1))]

theorem sparse_eval (m : ℕ) (w : Array GoldilocksExt5) (z : Fin (m+1) → Fp5Model) :
    Multilinear.mleEval (sparse m w) z =
      ∑ j : Fin w.size, w[j].toModel *
        eqPoly (fun i => bitF (bits (m+1) (2^m+j.val) i)) z := by
  unfold Multilinear.mleEval sparse
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem eq_bits {m : ℕ} (pt : Array GoldilocksExt5) (h : pt.size = m) (k : ℕ) :
    eqPointBitWeight pt k = eqPoly (fun i => bitF (bits m k i)) (Qrom.arrayToFinExt5 m pt) := by
  subst m
  unfold eqPointBitWeight eqPoly
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Qrom.arrayToFinExt5, getElem!_pos, i.isLt, eqBitModel, bits]
  cases k.testBit i.val <;> simp

theorem sparse_exec {m : ℕ} (hm : m ≤ 64) {w z : Array GoldilocksExt5}
    (sz : z.size = m+1) {r : GoldilocksExt5} (h : evalMsbSparseWeight w z = some r) :
    r.toModel = Multilinear.mleEval (sparse m w) (Qrom.arrayToFinExt5 (m+1) z) := by
  obtain ⟨_,_,e⟩ := evalMsbSparseWeight_eq_msb_mle w z (by omega) r h
  rw [e, sparse_eval, sz, Nat.add_sub_cancel]
  simp_rw [eq_bits z sz]

variable {m : ℕ}

/-- Combined first-round weight. The OOD points use the standard
WHIR tensor basis. Only the MSB-half contribution is new. -/
def initialWeight (x : Fin (m+1) → Fp5Model) (w : Array GoldilocksExt5)
    (β ξ z₀ z₁ : Fp5Model) :=
  fun b : Fin (m+1) → Bool => whirWeight0 x ξ z₀ z₁ b + β * sparse m w b

def base (x : Fin (m+1) → Fp5Model) (P : Fp5Model[X]) :=
  Multilinear.mleEval (polyTable (m+1) P) x

/-- The true right hand side before sum-check. -/
theorem initial_dot (x : Fin (m+1) → Fp5Model) (w : Array GoldilocksExt5) (hw : w.size ≤ 2^m)
    (β ξ z₀ z₁ : Fp5Model) (P : Fp5Model[X]) (hp : P.degree < (2^(m+1) : ℕ)) :
    whirClaimSum (initialWeight x w β ξ z₀ z₁) (polyTable (m+1) P) =
      base x P + β * high m w P + ξ * P.eval z₀ + ξ^2 * P.eval z₁ := by
  have e : whirClaimSum (initialWeight x w β ξ z₀ z₁) (polyTable (m+1) P) =
      whirClaimSum (whirWeight0 x ξ z₀ z₁) (polyTable (m+1) P) +
      β * whirClaimSum (sparse m w) (polyTable (m+1) P) := by
    simp only [initialWeight, whirClaimSum, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [e, whirClaimSum_whirWeight0 _ _ _ _ hp, sparse_dot w hw, base]
  ring

/-- Endpoint of the same weight, with the sparse component supplied
by the actual executor. -/
theorem initial_endpoint (x : Fin (m+1) → Fp5Model) (w z : Array GoldilocksExt5)
    (hm : m ≤ 64) (sz : z.size = m+1) (r : GoldilocksExt5)
    (exec : evalMsbSparseWeight w z = some r) (β ξ z₀ z₁ : Fp5Model) :
    let s := Qrom.arrayToFinExt5 (m+1) z
    Multilinear.mleEval (initialWeight x w β ξ z₀ z₁) s =
      (eqPoly x s + β * r.toModel) +
        ξ * ∏ j, (1 - s j + s j * z₀ ^ 2 ^ j.val) +
        ξ ^ 2 * ∏ j, (1 - s j + s j * z₁ ^ 2 ^ j.val) := by
  dsimp only
  unfold initialWeight
  rw [mleEval_add, mleEval_smul, mleEval_whirWeight0, sparse_exec hm sz exec]
  ring

theorem high_linear {n : ℕ} (m : ℕ) (w : Array GoldilocksExt5)
    (s : Fin n → Fp5Model) (v : Fin n → Fp5Model[X]) :
    high m w (∑ i, C (s i) * v i) = ∑ i, s i * high m w (v i) := by
  simp only [high, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem base_linear {n : ℕ} (x : Fin (m+1) → Fp5Model)
    (s : Fin n → Fp5Model) (v : Fin n → Fp5Model[X]) :
    base x (∑ i, C (s i) * v i) = ∑ i, s i * base x (v i) :=
  congrFun (polyTable_linear_comb s v) x

end Cryptix.CertiAkita.BlindedHop.Weighted
