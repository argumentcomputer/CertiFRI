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

/-! ## 3. Base-Field (`K₀ ↪ K`) MSB Blinding & Full-`2N` `g_ext` Protocol HVZK (`P1-1.B`) -/

section BaseFieldFull2NHvzk

/-- Index bijection `Fin N ⊕ Fin N ≃ Fin (2 * N)` splitting a `2N`-coefficient MSB-blinded
polynomial into its lower witness half (`0..N-1`) and upper randomizer half (`N..2N-1`). -/
def finSumEquivTwoMul (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨N + b.val, by omega⟩
  invFun j :=
    if h : j.val < N then .inl ⟨j.val, h⟩
    else .inr ⟨j.val - N, by omega⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr b =>
      have hge : ¬ (N + b.val < N) := by omega
      simp [hge]
  right_inv j := by
    by_cases h : j.val < N
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

/-- Lift a base-field MSB-blinded witness column `(f, r) : (Fin N → K₀) × (Fin N → K₀)`
into a length-`2 * N` coefficient vector over the extension field `K` via `ι : K₀ →+* K`. -/
def msbLiftCoeffs {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K)
    {N : ℕ} (f r : Fin N → K₀) : Fin (2 * N) → K :=
  fun j => if h : j.val < N then ι (f ⟨j.val, h⟩) else ι (r ⟨j.val - N, by omega⟩)

/-- Exact evaluation preservation at `Fin.snoc z 0` (`evalPoint ++ [0]`) when witness and
MSB randomizer live in the base field `K₀` and are embedded into extension field `K` via `ι`. -/
theorem msbBlindVecBase_mle_extPoint {K₀ K : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {m : ℕ} (f r : (Fin m → Bool) → K₀) (z : Fin m → K) :
    mleEval (fun b => ι (msbBlindVec f r b)) (Fin.snoc z 0) =
      mleEval (fun b => ι (f b)) z := by
  have heq : (fun b => ι (msbBlindVec f r b)) = msbBlindVec (fun b => ι (f b)) (fun b => ι (r b)) := by
    funext b
    unfold msbBlindVec
    split_ifs <;> rfl
  rw [heq]
  exact msbBlindVec_mle_extPoint (fun b => ι (f b)) (fun b => ι (r b)) z

/-- Evaluating the `2N`-coefficient extension-field lift `polyOfFin (msbLiftCoeffs ι f r)` at an
embedded base-field coset point `ι x` equals `ι ((msbBlindPoly N (polyOfFin f) r).eval x)`. -/
theorem eval_polyOfFin_msbLiftCoeffs {K₀ K : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {N : ℕ} (f r : Fin N → K₀) (x : K₀) :
    (polyOfFin (msbLiftCoeffs ι f r)).eval (ι x) =
      ι ((msbBlindPoly N (polyOfFin f) r).eval x) := by
  rw [eval_polyOfFin]
  rw [← Equiv.sum_comp (finSumEquivTwoMul N)]
  rw [Fintype.sum_sum_type]
  have hlo : ∑ a : Fin N, msbLiftCoeffs ι f r (finSumEquivTwoMul N (.inl a)) *
        (ι x) ^ (finSumEquivTwoMul N (.inl a)).val =
      ι ((polyOfFin f).eval x) := by
    rw [eval_polyOfFin, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [finSumEquivTwoMul, msbLiftCoeffs, a.isLt]
  have hhi : ∑ b : Fin N, msbLiftCoeffs ι f r (finSumEquivTwoMul N (.inr b)) *
        (ι x) ^ (finSumEquivTwoMul N (.inr b)).val =
      ι (x ^ N * (polyOfFin r).eval x) := by
    rw [eval_polyOfFin, map_mul, map_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hge : ¬ (N + b.val < N) := by omega
    simp only [finSumEquivTwoMul, Equiv.coe_fn_mk, msbLiftCoeffs, hge, ↓reduceDIte,
      Nat.add_sub_cancel_left, pow_add, map_mul, map_pow]
    ring
  rw [hlo, hhi, ← map_add]
  simp [msbBlindPoly, eval_add, eval_mul, eval_pow, eval_X]

/-- Full `2N`-coefficient virtual combined polynomial
`h_ext = (∑ c, γ^c * P_{c,ext}) + ρ * g_ext : Fin (2 * N) → K`, matching `ZookMsb.lean`
and `zook.rs` with base-field MSB witness randomizers `rs : Fin C → Fin N → K₀` and
full `2N`-coefficient extension-field ZOOK masking polynomial `g : Fin (2 * N) → K`. -/
def combinedVirtualPoly {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K)
    {C N : ℕ} (fs rs : Fin C → Fin N → K₀) (g : Fin (2 * N) → K) (γ ρ : K) :
    Fin (2 * N) → K :=
  fun j => (∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j) + ρ * g j

/-- Affine scaling bijection `g ↦ W + ρ • g` on `Fin (2 * N) → K` for any `ρ ≠ 0`. -/
noncomputable def affineScaleEquiv {K : Type*} [Field K] {M : ℕ}
    (W : Fin M → K) {ρ : K} (hρ : ρ ≠ 0) :
    (Fin M → K) ≃ (Fin M → K) where
  toFun g j := W j + ρ * g j
  invFun h j := ρ⁻¹ * (h j - W j)
  left_inv g := by
    funext j
    simp only [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  right_inv h := by
    funext j
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul, add_sub_cancel]

/-- **Joint Base-Field Round-0 + Full-`2N` Combined Polynomial Uniformity (`P1-1.B` Core):**
For `C` base-field witness columns `fs : Fin C → Fin N → K₀` blinded by independent uniform
base-field MSB halves `rs : Fin C → Fin N → K₀` and masked by a full `2N`-coefficient uniform
extension-field polynomial `g : Fin (2 * N) → K`, whenever `k₀ ≤ N`, `xs : Fin k₀ → K₀` are
distinct non-zero base-field coset points, and `ρ ≠ 0`, the joint pair
`(Round-0 base-field witness leaf matrix in K₀^{C × k₀}, full 2N combined polynomial h_ext in K^{2N})`
is **perfectly uniform** (`IsUniformPushforward`)! -/
theorem msb_baseField_and_combinedVirtualPoly_uniform
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (fs : Fin C → Fin N → K₀) (hkN : k₀ ≤ N)
    {xs : Fin k₀ → K₀} (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (γ : K) {ρ : K} (hρ : ρ ≠ 0) :
    IsUniformPushforward
      (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
        (fun c : Fin C => fun i : Fin k₀ =>
            (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
         combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
  refine isUniformPushforward_fiberwise
    (fun rs : Fin C → Fin N → K₀ =>
      fun c : Fin C => fun i : Fin k₀ =>
        (msbBlindPoly N (polyOfFin (fs c)) (rs c)).eval (xs i))
    (fun rs g => combinedVirtualPoly ι fs rs g γ ρ)
    (msb_multi_col_round0_uniform (fun c => polyOfFin (fs c)) hkN hxs hnz)
    (fun rs => ?_)
  let W : Fin (2 * N) → K := fun j => ∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j
  exact isUniformPushforward_of_equiv (affineScaleEquiv W hρ)

/-- Witness-free deterministic algebraic transcript reconstruction from `(r0Wit, hExt)` and the
public batched claim `tW`:
1. `r0Wit : Fin C → Fin k₀ → K₀` — Round-0 base-field witness leaves;
2. `r0Mask : Fin k₀ → K` — Round-0 `g_ext` leaves reconstructed via
   `ρ⁻¹ * (h_ext(ι x_i) - ∑ γ^c ι(r0Wit c i))`;
3. `maskTarget : K` — `⟨wTarget, g_ext⟩` reconstructed via `ρ⁻¹ * (⟨wTarget, h_ext⟩ - tW)`;
4. `rest : RestView` — arbitrary deterministic downstream view of `h_ext` (Round-0 OOD
   evaluations, ALL sumchecks, ALL Round-`1..R-1` folded commitments/OODs/leaves, and the
   final residual polynomial!). -/
noncomputable def fullZkAlgebraicView
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (xs : Fin k₀ → K₀) (wTarget : Fin (2 * N) → K) (tW γ ρ : K)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (p : (Fin C → Fin k₀ → K₀) × (Fin (2 * N) → K)) :
    (Fin C → Fin k₀ → K₀) × (Fin k₀ → K) × K × RestView :=
  ( p.1,
    fun i => ρ⁻¹ * ((polyOfFin p.2).eval (ι (xs i)) -
      ∑ c : Fin C, γ ^ c.val * ι (p.1 c i)),
    ρ⁻¹ * ((∑ j : Fin (2 * N), wTarget j * p.2 j) - tW),
    round1ToR p.2 )

/-- Real prover's full algebraic view from `(rs, g)`:
`(Round-0 base-field witness leaves, Round-0 g_ext leaves, maskTarget = ⟨wTarget, g_ext⟩,
  round1ToR (h_ext))`. -/
noncomputable def realZkAlgebraicView
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (fs : Fin C → Fin N → K₀) (xs : Fin k₀ → K₀) (wTarget : Fin (2 * N) → K) (γ ρ : K)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K)) :
    (Fin C → Fin k₀ → K₀) × (Fin k₀ → K) × K × RestView :=
  ( fun c : Fin C => fun i : Fin k₀ =>
      (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
    fun i : Fin k₀ => (polyOfFin p.2).eval (ι (xs i)),
    ∑ j : Fin (2 * N), wTarget j * p.2 j,
    round1ToR (combinedVirtualPoly ι fs p.1 p.2 γ ρ) )

/-- **Exact Factorization Identity (`realZkAlgebraicView = fullZkAlgebraicView ∘ baseAndH`):**
Whenever `wTarget` is supported on the lower witness half (`b_m = 0`, i.e., `j ≥ N → wTarget j = 0`),
`tW = ∑ c, γ^c * ∑ j < N, wTarget j * ι(fs c j)` is the public batched target claim, and `ρ ≠ 0`,
the real prover's full algebraic view (base-field Round-0 witness leaves, extension-field
Round-0 `g_ext` leaves, `maskTarget`, and ALL downstream Round-`0..R` views of `h_ext`) equals
`fullZkAlgebraicView` composed with `(r0Wit, hExt)` identically! -/
theorem realZkAlgebraicView_eq_comp
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (fs : Fin C → Fin N → K₀) (xs : Fin k₀ → K₀) (wTarget : Fin (2 * N) → K)
    (hwLo : ∀ j : Fin (2 * N), N ≤ j.val → wTarget j = 0)
    (tW γ : K)
    (htW : tW = ∑ c : Fin C, γ ^ c.val *
      ∑ a : Fin N, wTarget ⟨a.val, by omega⟩ * ι (fs c a))
    {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → K) → RestView) :
    realZkAlgebraicView ι fs xs wTarget γ ρ round1ToR =
      fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR ∘
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C => fun i : Fin k₀ =>
              (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
  funext ⟨rs, g⟩
  simp only [realZkAlgebraicView, fullZkAlgebraicView, Function.comp_apply, Prod.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_⟩
  · funext i
    have hpoly : (polyOfFin (combinedVirtualPoly ι fs rs g γ ρ)).eval (ι (xs i)) =
        (∑ c : Fin C, γ ^ c.val * ι ((msbBlindPoly N (polyOfFin (fs c)) (rs c)).eval (xs i))) +
          ρ * (polyOfFin g).eval (ι (xs i)) := by
      simp_rw [← eval_polyOfFin_msbLiftCoeffs ι (fs _) (rs _) (xs i)]
      simp only [eval_polyOfFin, combinedVirtualPoly]
      have hterm : ∀ j : Fin (2 * N),
          ((∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j) + ρ * g j) *
              (ι (xs i)) ^ j.val =
            (∑ c : Fin C, γ ^ c.val * (msbLiftCoeffs ι (fs c) (rs c) j * (ι (xs i)) ^ j.val)) +
              ρ * (g j * (ι (xs i)) ^ j.val) := fun j => by
        rw [add_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun c _ => by ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]
    rw [hpoly, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  · have hdot : (∑ j : Fin (2 * N), wTarget j * combinedVirtualPoly ι fs rs g γ ρ j) =
        tW + ρ * (∑ j : Fin (2 * N), wTarget j * g j) := by
      simp only [combinedVirtualPoly]
      have hterm : ∀ j : Fin (2 * N),
          wTarget j * ((∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j) + ρ * g j) =
            (∑ c : Fin C, γ ^ c.val * (wTarget j * msbLiftCoeffs ι (fs c) (rs c) j)) +
              ρ * (wTarget j * g j) := fun j => by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun c _ => by ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, htW]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (finSumEquivTwoMul N), Fintype.sum_sum_type]
      have hhi0 : ∑ b : Fin N, wTarget (finSumEquivTwoMul N (.inr b)) *
            msbLiftCoeffs ι (fs c) (rs c) (finSumEquivTwoMul N (.inr b)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hge : N ≤ (finSumEquivTwoMul N (.inr b)).val := by
          simp [finSumEquivTwoMul]
        rw [hwLo _ hge, zero_mul]
      rw [hhi0, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [finSumEquivTwoMul, msbLiftCoeffs, a.isLt]
    rw [hdot, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]

/-- **Base-Field (`K₀ ↪ K`) + Full-`2N` `g_ext` WHIR-ZK Full-Protocol HVZK (`P1-1.B` CLOSED!):**
Matches executable `ZookMsb.lean` & `zook.rs` 1-to-1:
1. Witness columns `fs : Fin C → Fin N → K₀` are MSB-blinded over the **base field `K₀`**
   (`P_{c,rnd} ∈ K₀^N`) and opened at `k₀ ≤ N` distinct non-zero base-field coset points `xs`.
2. The ZOOK masking polynomial `g_ext : Fin (2 * N) → K` has full length `2 * N` over `K`.
3. For **ANY** deterministic downstream Round-`0..R` view `round1ToR : (Fin (2 * N) → K) → RestView`
   of the virtual polynomial `h_ext = (∑ γ^c P_{c,ext}) + ρ · g_ext` (covering Round-0 OODs,
   ALL sumcheck rounds, ALL Round-`1..R-1` folded commitments/OODs/leaves, and the final residual
   polynomial), the ENTIRE algebraic view `(r0WitLeaves ∈ K₀^{C × k₀}, r0MaskLeaves ∈ K^{k₀},
   maskTarget ∈ K, round1ToR(h_ext))` has **EXACT `tvDist = 0`** against the witness-free
   simulator `fullZkAlgebraicView` fed uniform `(uWit, uH)`!
4. Combined with `64 B` salted Merkle trees, total ROM HVZK distinguishing advantage is
   `≤ N_RO * L_unopened / 2 ^ 512` (`≤ 1 / 2 ^ 359` for `L ≤ 2 ^ 25`, `N_RO ≤ 2 ^ 128`). -/
theorem whir_zk_baseField_full_2N_hvzk
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C N k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    -- Base-field witness columns & Round-0 base-field coset points
    (fs : Fin C → Fin N → K₀) (hkN : k₀ ≤ N)
    {xs : Fin k₀ → K₀} (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    -- Lower-half target weight `wTarget` (e.g. `eqPoly (Fin.snoc evalPoint 0)`) & public target `tW`
    (wTarget : Fin (2 * N) → K)
    (hwLo : ∀ j : Fin (2 * N), N ≤ j.val → wTarget j = 0)
    (tW γ : K)
    (htW : tW = ∑ c : Fin C, γ ^ c.val *
      ∑ a : Fin N, wTarget ⟨a.val, by omega⟩ * ι (fs c a))
    {ρ : K} (hρ : ρ ≠ 0)
    -- Arbitrary deterministic Round-0 OOD + sumcheck + Round-1..R + residual view of `h_ext`
    (round1ToR : (Fin (2 * N) → K) → RestView)
    -- 64-byte salted Merkle tree inputs
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    -- (1) Exact `tvDist = 0` for the FULL base-field + `2N` `g_ext` + Round-`0..R` algebraic view!
    tvDist
      (realZkAlgebraicView ι fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR) = 0 ∧
    -- (2) Total ROM HVZK distinguishing advantage ≤ N_RO * L_unopened / 2 ^ 512
    tvDist
      (realZkAlgebraicView ι fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR) +
      |realSaltedMerkleGame depth rows opened D -
        idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  have hunif := msb_baseField_and_combinedVirtualPoly_uniform ι fs hkN hxs hnz γ hρ
  have hmass : ∀ y : (Fin C → Fin k₀ → K₀) × (Fin (2 * N) → K),
      unifMass
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C => fun i : Fin k₀ =>
              (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) y =
      unifMass (id : (Fin C → Fin k₀ → K₀) × (Fin (2 * N) → K) → _) y := fun y =>
    (hunif y).trans (isUniformPushforward_id y).symm
  have hcomp := realZkAlgebraicView_eq_comp ι fs xs wTarget hwLo tW γ htW hρ round1ToR
  have htv : tvDist
      (realZkAlgebraicView ι fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR) = 0 := by
    rw [hcomp]
    exact tvDist_comp_eq_zero_of_eq hmass (fullZkAlgebraicView ι xs wTarget tW γ ρ round1ToR)
  have hmerkle := whir_salted_merkle_hiding_64B depth rows opened D hD
  refine ⟨htv, ?_⟩
  rw [htv, zero_add]
  exact hmerkle

end BaseFieldFull2NHvzk

end Cryptix.CertiWHIR.WhirZk
