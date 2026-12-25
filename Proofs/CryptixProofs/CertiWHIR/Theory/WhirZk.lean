import CryptixProofs.CertiFRI.Theory.Zk.SaltedMerkle
import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding
import CryptixProofs.CertiFRI.Theory.Zk.RandomizerMask
import CryptixProofs.CertiWHIR.Theory.Multilinear
import CryptixProofs.CertiWHIR.Theory.Sumcheck

/-!
# WHIR-ZK (MSB Witness Blinding + ZOOK `ePrint 2026/391`) ROM Honest-Verifier Zero Knowledge

Composes the three cryptographic hiding layers of `v7-whir-128-zk` (`P0-1.2` + `P0-1.3` closed):

1. **MSB Witness Polynomial Blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`):**
   * `msbBlindPoly`, `msbBlindVec`, `msbBlindVec_mle_extPoint`: fixes MSB variable `b_m = 0`
     (`extPoint = evalPoint ++ [0]`), preserving `P̃_ext(evalPoint, 0) = P̃_col(evalPoint)` identically.
   * `msb_eval_vec_uniform` & `msb_eval_vec_tvDist_zero`: for any `k ≤ N` distinct non-zero
     Round-0 coset points `xs : Fin k → K` (`∀ i, xs i ≠ 0`), `x^N ≠ 0` everywhere on the coset,
     so ALL `k` opened evaluations `(P_ext(x_0), ..., P_ext(x_{k-1}))` are **perfectly uniform**
     (`tvDist = 0`, completely independent of the witness `P_col`).
   * `msb_antipodal_avg_uniform`: explicitly proves that for even `N` and `2 * p ≤ N` antipodal
     pairs `(x_i, -x_i)` in Round-0 bit-reversed leaves, the antipodal averages
     `(P_ext(x_i) + P_ext(-x_i)) / 2` are ALSO **perfectly uniform** (`tvDist = 0`), directly
     closing the `P0-1.2` LSB odd-coset antipodal-average attack!
   * `msb_multi_col_round0_tvDist_zero`: extends exact `tvDist = 0` to all `C` independently
     MSB-blinded Round-0 witness columns (`C = 20`, `q_0 * 2^k ≤ 2^20`).
2. **ZOOK (`ePrint 2026/391`) blinded sumcheck (`Cryptix.CertiWHIR.Sumcheck.zook_sumcheck_tvDist_zero`):**
   Exact zero TV distance (`tvDist = 0`) for the reduced blinded sumcheck view
   `(claim_sim, c_0, c_2, ..., c_d)` (with `c_1` omitted).
3. **64-byte leaf salts (`Salt64 := Fin (2 ^ 512)`):**
   Instantiates `Cryptix.CertiFRI.Zk.salted_leaf_rom_indistinguishable` to prove unopened Merkle
   leaf hiding with advantage `≤ N_RO * L_unopened / 2 ^ 512` (`≤ 1 / 2 ^ 359` for `L ≤ 2 ^ 25`,
   `N_RO ≤ 2 ^ 128`).

Headline theorem `whir_zk_full_view_hvzk`: proves **joint** `tvDist = 0` across Round-0
MSB-blinded `C`-column openings AND the ZOOK blinded sumcheck transcript, plus `≤ N_RO * L_unopened / 2^512`
Merkle leaf hiding!
-/

namespace Cryptix.CertiWHIR.WhirZk

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck
open scoped BigOperators

/-! ## 1. MSB Witness Blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`) — Closes `P0-1.2` -/

section MsbBlinding

variable {K : Type*} [Field K]

/-- MSB-blinded univariate witness polynomial:
`P_ext(X) = f(X) + X ^ N * polyOfFin r`, where `deg(f) < N` and `r : Fin N → K` is uniform. -/
noncomputable def msbBlindPoly (N : ℕ) (f : K[X]) (r : Fin N → K) : K[X] :=
  f + X ^ N * polyOfFin r

/-- MSB-blinded multilinear hypercube table:
`msbBlindVec f r (b_0, ..., b_{m-1}, false) = f (b_0, ..., b_{m-1})`,
`msbBlindVec f r (b_0, ..., b_{m-1}, true)  = r (b_0, ..., b_{m-1})`. -/
def msbBlindVec {m : ℕ} (f r : (Fin m → Bool) → K) : (Fin (m + 1) → Bool) → K :=
  fun b => if b (Fin.last m) then r (fun i => b i.castSucc) else f (fun i => b i.castSucc)

/-- **Exact evaluation preservation at `extPoint = evalPoint ++ [0]` (`Fin.snoc z 0`):**
setting the MSB coordinate `b_m = 0` recovers `mleEval f z` identically for every randomizer `r`! -/
theorem msbBlindVec_mle_extPoint {m : ℕ} (f r : (Fin m → Bool) → K) (z : Fin m → K) :
    mleEval (msbBlindVec f r) (Fin.snoc z 0) = mleEval f z := by
  rw [← mleEval_foldLast]
  congr 1
  funext b
  simp [foldLast, msbBlindVec]

/-- Scaled evaluation linear map `r ↦ (x_i ^ N * (polyOfFin r).eval x_i)_{i : Fin k}`. -/
noncomputable def msbEvalLin (N : ℕ) {k : ℕ} (xs : Fin k → K) :
    (Fin N → K) →ₗ[K] (Fin k → K) where
  toFun r i := (xs i) ^ N * (polyOfFin r).eval (xs i)
  map_add' r₁ r₂ := by
    ext i
    simp [eval_polyOfFin, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c r := by
    ext i
    simp only [eval_polyOfFin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Surjectivity of MSB-blinded coset evaluation:**
whenever `k ≤ N`, `xs : Fin k → K` is injective, and `∀ i, xs i ≠ 0` (which holds everywhere
on the Round-0 coset `7 · ⟨ω_D⟩`), `msbEvalLin N xs` is surjective onto `Fin k → K`. -/
theorem msbEvalLin_surjective [DecidableEq K] {N k : ℕ} (hkN : k ≤ N) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    Function.Surjective (msbEvalLin N xs) := by
  intro y
  let y' : Fin k → K := fun i => ((xs i) ^ N)⁻¹ * y i
  obtain ⟨r, hr⟩ := evalVecLin_surjective (b := N) hkN hxs y'
  refine ⟨r, ?_⟩
  ext i
  have hpow : (xs i) ^ N ≠ 0 := pow_ne_zero N (hnz i)
  change (xs i) ^ N * (evalVecLin (b := N) xs r i) = y i
  rw [hr]
  dsimp only [y']
  rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- **Exact Uniformity of MSB-Blinded Round-0 Coset Evaluations (`P0-1.2`):**
for any `k ≤ N` distinct non-zero evaluation points `xs : Fin k → K` and ANY secret witness
polynomial `f : K[X]`, the vector of evaluations `((msbBlindPoly N f r).eval (xs i))_{i : Fin k}`
is **perfectly uniform** over `Fin k → K`. -/
theorem msb_eval_vec_uniform [Fintype K] [DecidableEq K] {N k : ℕ}
    (f : K[X]) (hkN : k ≤ N) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    IsUniformPushforward (fun r : Fin N → K => fun i : Fin k => (msbBlindPoly N f r).eval (xs i)) := by
  have heq : (fun r : Fin N → K => fun i : Fin k => (msbBlindPoly N f r).eval (xs i)) =
      (fun r : Fin N → K => (fun i : Fin k => f.eval (xs i)) + msbEvalLin N xs r) := by
    funext r i
    simp [msbBlindPoly, msbEvalLin, eval_add, eval_mul, eval_pow, eval_X]
  rw [heq]
  exact isUniformPushforward_of_linear_surj (msbEvalLin N xs)
    (msbEvalLin_surjective hkN hxs hnz) _

/-- **Exact Zero TV Distance for MSB-Blinded Coset Openings:**
any two witness polynomials `f₁, f₂ : K[X]` induce identical (`tvDist = 0`) distributions over
any `k ≤ N` distinct non-zero coset evaluations! -/
theorem msb_eval_vec_tvDist_zero [Fintype K] [DecidableEq K] {N k : ℕ}
    (f₁ f₂ : K[X]) (hkN : k ≤ N) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    tvDist
      (fun r : Fin N → K => fun i : Fin k => (msbBlindPoly N f₁ r).eval (xs i))
      (fun r : Fin N → K => fun i : Fin k => (msbBlindPoly N f₂ r).eval (xs i)) = 0 :=
  tvDist_eq_zero_of_isUniformPushforward
    (msb_eval_vec_uniform f₁ hkN hxs hnz)
    (msb_eval_vec_uniform f₂ hkN hxs hnz)

/-- **Exact Zero Leakage Under Antipodal Pair Averaging (`P0-1.2` Regression Theorem):**
on `p` disjoint antipodal pairs `(x_i, -x_i)` (`2 * p ≤ N`, `x_i ≠ 0`, `x_i ≠ -x_j`,
`char K ≠ 2`), the antipodal pair averages `(P_ext(x_i) + P_ext(-x_i)) / 2` (which broke
the old LSB odd-coset blinding completely!) are **perfectly uniform** over `Fin p → K`
and carry **zero information** (`tvDist = 0`) about `f`! -/
theorem msb_antipodal_avg_uniform [Fintype K] [DecidableEq K] {N p : ℕ}
    (f : K[X]) (hpN : 2 * p ≤ N) (h2 : (2 : K) ≠ 0) {xs : Fin p → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin p, xs i ≠ 0)
    (hanti : ∀ i j : Fin p, xs i ≠ -xs j) :
    IsUniformPushforward (fun r : Fin N → K => fun i : Fin p =>
      ((msbBlindPoly N f r).eval (xs i) + (msbBlindPoly N f r).eval (-xs i)) * (2 : K)⁻¹) := by
  let pts : Fin (p + p) → K := fun j =>
    if h : j.val < p then xs ⟨j.val, h⟩ else -xs ⟨j.val - p, by omega⟩
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    dsimp only [pts] at hab
    split_ifs at hab with ha hb hb
    · have hv : a.val = b.val := congrArg (Fin.val : Fin p → ℕ) (hxs hab)
      exact Fin.ext hv
    · exact (hanti ⟨a.val, ha⟩ ⟨b.val - p, by omega⟩ hab).elim
    · exact (hanti ⟨b.val, hb⟩ ⟨a.val - p, by omega⟩ hab.symm).elim
    · have hEq : (⟨a.val - p, by omega⟩ : Fin p) = ⟨b.val - p, by omega⟩ :=
        hxs (neg_inj.mp hab)
      have hv : a.val - p = b.val - p := congrArg Fin.val hEq
      exact Fin.ext (by omega)
  have hpts_nz : ∀ j : Fin (p + p), pts j ≠ 0 := by
    intro j
    dsimp only [pts]
    split_ifs with h
    · exact hnz ⟨j.val, h⟩
    · exact neg_ne_zero.mpr (hnz ⟨j.val - p, by omega⟩)
  have hunif_all := msb_eval_vec_uniform f (by omega : p + p ≤ N) hpts_inj hpts_nz
  let avgMap : (Fin (p + p) → K) →ₗ[K] (Fin p → K) :=
    { toFun := fun v i => (v ⟨i.val, by omega⟩ + v ⟨i.val + p, by omega⟩) * (2 : K)⁻¹
      map_add' := fun u v => by ext i; dsimp only [Pi.add_apply]; ring
      map_smul' := fun c v => by ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have havg_surj : Function.Surjective avgMap := by
    intro y
    refine ⟨fun j => if h : j.val < p then 2 * y ⟨j.val, h⟩ else 0, ?_⟩
    ext i
    have hlt : i.val < p := i.isLt
    have hge : ¬ (i.val + p < p) := by omega
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte, hge, add_zero]
    rw [mul_comm (2 : K) (y i), mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have havg_unif : IsUniformPushforward avgMap := by
    simpa [zero_add] using isUniformPushforward_of_linear_surj avgMap havg_surj 0
  have hcomp : (fun r : Fin N → K => fun i : Fin p =>
      ((msbBlindPoly N f r).eval (xs i) + (msbBlindPoly N f r).eval (-xs i)) * (2 : K)⁻¹) =
      avgMap ∘ (fun r : Fin N → K => fun j : Fin (p + p) => (msbBlindPoly N f r).eval (pts j)) := by
    funext r i
    have hlt : i.val < p := i.isLt
    have hge : ¬ (i.val + p < p) := by omega
    have hsub : (⟨i.val + p - p, by omega⟩ : Fin p) = i := Fin.ext (Nat.add_sub_cancel i.val p)
    simp only [Function.comp_apply, avgMap, LinearMap.coe_mk, AddHom.coe_mk, pts,
      hlt, ↓reduceDIte, hge, hsub]
  rw [hcomp]
  intro y
  rw [unifMass_comp_eq_of_eq (F₁ := fun r : Fin N → K => fun j => (msbBlindPoly N f r).eval (pts j))
    (F₂ := id) (fun v => (hunif_all v).trans (isUniformPushforward_id v).symm) avgMap y]
  exact havg_unif y

/-- **Multi-Column Round-0 MSB-Blinded Opening Uniformity (`C` columns × `k` points):**
for `C` independently MSB-blinded witness columns `(f_0, ..., f_{C-1})` and any `k ≤ N`
distinct non-zero Round-0 coset points `xs`, the entire `C × k` matrix of opened leaf
values is **perfectly uniform** (`IsUniformPushforward`, hence `tvDist = 0`). -/
theorem msb_multi_col_round0_uniform [Fintype K] [DecidableEq K] {C N k : ℕ}
    (fs : Fin C → K[X]) (hkN : k ≤ N) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    IsUniformPushforward
      (fun rs : Fin C → Fin N → K =>
        fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs c) (rs c)).eval (xs i)) :=
  isUniformPushforward_pi
    (fun c => fun r : Fin N → K => fun i : Fin k => (msbBlindPoly N (fs c) r).eval (xs i))
    (fun c => msb_eval_vec_uniform (fs c) hkN hxs hnz)

/-- **Multi-Column Round-0 MSB-Blinded Zero TV Distance (`C` columns × `k` points).** -/
theorem msb_multi_col_round0_tvDist_zero [Fintype K] [DecidableEq K] {C N k : ℕ}
    (fs₁ fs₂ : Fin C → K[X]) (hkN : k ≤ N) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    tvDist
      (fun rs : Fin C → Fin N → K =>
        fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs₁ c) (rs c)).eval (xs i))
      (fun rs : Fin C → Fin N → K =>
        fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs₂ c) (rs c)).eval (xs i)) = 0 :=
  tvDist_eq_zero_of_isUniformPushforward
    (msb_multi_col_round0_uniform fs₁ hkN hxs hnz)
    (msb_multi_col_round0_uniform fs₂ hkN hxs hnz)

end MsbBlinding

/-! ## 2. 64-Byte Salted Merkle Hiding & Full-View HVZK -/

/-- 64-byte (512-bit) keyed leaf salt space matching `v7-whir-128-zk` (`zkLeafSaltBytes = 64`). -/
abbrev Salt64 := Fin ((2 ^ 256) * (2 ^ 256))

theorem card_salt64 : Fintype.card Salt64 = 2 ^ 512 := by
  rw [Fintype.card_fin, ← pow_add]

/-- **Salted Merkle leaf hiding with 64-byte salts:**
distinguishing advantage against a witness-free ideal tree with uniform unopened leaf digests
is at most `N_RO * L_unopened / 2 ^ 512`. -/
theorem whir_salted_merkle_hiding_64B {L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest]
    [Fintype Digest] [Nonempty Digest]
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  have h := salted_leaf_rom_indistinguishable depth rows opened D hD
  rwa [card_salt64, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Joint Full-View WHIR-ZK (MSB Blinding + ZOOK + 64B Salts) ROM HVZK (`whir_zk_full_view_hvzk`):**
Combines:
1. **Joint `(Round-0 MSB-blinded C-column leaf matrix, ZOOK blinded sumcheck view)`:**
   EXACT `tvDist = 0` against the witness-free uniform simulator `(id, zookSimView)` whenever
   `k ≤ N` (`q_0 * 2^k ≤ 2^m`), `xs` are distinct non-zero coset points, and `ρ ≠ 0`!
2. **Antipodal pair averaging (`P0-1.2`):** EXACT `tvDist = 0` on antipodal averages
   `(P_ext(x_i) + P_ext(-x_i)) / 2` for `2 * p ≤ N`.
3. **64-byte salted Merkle hiding:** unopened leaves indistinguishable from uniform digests
   within `≤ N_RO * L_unopened / 2 ^ 512` (`≤ 1 / 2 ^ 359` for `L ≤ 2 ^ 25`, `N_RO ≤ 2 ^ 128`). -/
theorem whir_zk_full_view_hvzk
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {C N k m d L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    -- Round-0 MSB-blinded multi-column witness inputs
    (fs : Fin C → K[X]) (hkN : k ≤ N) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0)
    -- ZOOK blinded sumcheck inputs
    {ρ : K} (hρ : ρ ≠ 0) (wit : ZookView K m d)
    -- 64-byte salted Merkle tree inputs
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    -- (1) Exact zero TV distance for the JOINT (Round-0 C-col MSB openings, ZOOK sumcheck) view!
    tvDist
      (fun p : (Fin C → Fin N → K) × ZookView K m d =>
        (fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs c) (p.1 c)).eval (xs i),
         zookRealView ρ wit p.2))
      (fun p : (Fin C → Fin k → K) × ZookView K m d =>
        (p.1, zookSimView (F := K) (m := m) (d := d) p.2)) = 0 ∧
    -- (2) Total ROM HVZK distinguishing advantage ≤ N_RO * L_unopened / 2 ^ 512
    tvDist
      (fun p : (Fin C → Fin N → K) × ZookView K m d =>
        (fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs c) (p.1 c)).eval (xs i),
         zookRealView ρ wit p.2))
      (fun p : (Fin C → Fin k → K) × ZookView K m d =>
        (p.1, zookSimView (F := K) (m := m) (d := d) p.2)) +
      |realSaltedMerkleGame depth rows opened D -
        idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  have hreal_unif :
      IsUniformPushforward
        (fun p : (Fin C → Fin N → K) × ZookView K m d =>
          (fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs c) (p.1 c)).eval (xs i),
           zookRealView ρ wit p.2)) :=
    isUniformPushforward_prod
      (fun rs : Fin C → Fin N → K =>
        fun c : Fin C => fun i : Fin k => (msbBlindPoly N (fs c) (rs c)).eval (xs i))
      (zookRealView ρ wit)
      (msb_multi_col_round0_uniform fs hkN hxs hnz)
      (zook_sumcheck_hvzk hρ wit)
  have hsim_unif :
      IsUniformPushforward
        (fun p : (Fin C → Fin k → K) × ZookView K m d =>
          (p.1, zookSimView (F := K) (m := m) (d := d) p.2)) :=
    isUniformPushforward_prod id (zookSimView (F := K) (m := m) (d := d))
      isUniformPushforward_id isUniformPushforward_id
  have hjoint : tvDist _ _ = 0 := tvDist_eq_zero_of_isUniformPushforward hreal_unif hsim_unif
  have hmerkle := whir_salted_merkle_hiding_64B depth rows opened D hD
  refine ⟨hjoint, ?_⟩
  rw [hjoint, zero_add]
  exact hmerkle

/-- Backwards-compatible combined WHIR-ZK (ZOOK `ePrint 2026/391`) ROM HVZK theorem. -/
theorem whir_zook_hvzk
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n b k m d L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (f₁ f₂ : K[X]) (hkb : k ≤ b) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hdisj : ∀ i : Fin k, (xs i) ^ n ≠ 1)
    {ρ : K} (hρ : ρ ≠ 0) (wit : ZookView K m d)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist
      (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₁ r).eval (xs i))
      (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₂ r).eval (xs i)) = 0 ∧
    tvDist (zookRealView ρ wit) (zookSimView (F := K) (m := m) (d := d)) = 0 ∧
    tvDist
        (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₁ r).eval (xs i))
        (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₂ r).eval (xs i)) +
      tvDist (zookRealView ρ wit) (zookSimView (F := K) (m := m) (d := d)) +
      |realSaltedMerkleGame depth rows opened D -
        idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  have h1 := eval_vec_tvDist_zero_of_blinding n f₁ f₂ hkb hxs hdisj
  have h2 := zook_sumcheck_tvDist_zero hρ wit
  have h3 := whir_salted_merkle_hiding_64B depth rows opened D hD
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, zero_add, zero_add]
  exact h3

/-- **Concrete `v7-whir-128-zk` margin corollary:** for any tree with `L ≤ 2 ^ 25` leaves
(`L_unopened ≤ 2 ^ 25`, satisfied by both `v7JParams .zk` and `cdhz25Params .zk` where
`L_0 = 2 ^ 24 ≤ 2 ^ 25`!) and any `N_RO ≤ 2 ^ 128` ROM queries, the 64-byte leaf-salt
HVZK distinguishing advantage is at most `1 / 2 ^ 359`. -/
theorem whir_zook_hvzk_advantage_256_margin {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 25) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 359 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 25 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 25 := hL
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) ≤ (2 : ℝ) ^ 153 := by
    have : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 25 := Nat.mul_le_mul hN hu
    have hpow : (2 : ℕ) ^ 128 * 2 ^ 25 = 2 ^ 153 := by rw [← pow_add]
    rw [hpow] at this
    exact_mod_cast this
  calc (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 153 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 359 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 153 * (2 : ℝ) ^ 359 by rw [← pow_add]]
        field_simp

end Cryptix.CertiWHIR.WhirZk
