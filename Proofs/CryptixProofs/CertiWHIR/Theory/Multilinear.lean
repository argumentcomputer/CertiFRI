import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Multilinear Polynomials, Odd-Characteristic Folding, and Tensor Evaluation Isomorphism

Pure algebraic foundation for WHIR over any commutative ring / field `F` (in particular
odd-characteristic fields such as `Goldilocks` and `GoldilocksExt5` / `Fp5Model`, where
variable folding is `(1 - α) * a + α * b`, NOT characteristic-2 `a + α * (a + b)`):

1. **Equality polynomial & multilinear extension (`eqPoly`, `mleEval`):**
   * `bitF b := if b then 1 else 0`
   * `eqPoly x y := ∏ i, ((1 - x i) * (1 - y i) + x i * y i)`
   * `eqPoly_bool_eq`: Kronecker delta on `{0, 1}^m`
   * `mleEval f z := ∑ b, f b * eqPoly (bitF ∘ b) z`
   * `mleEval_bool`, `mleEval_eq_of_bool_eq` (uniqueness of multilinear extension),
     `mleEval_eqPoly` (reproducing property), linearity (`mleEval_add`, `mleEval_smul`,
     `mleEval_zero`, `mleEval_const`).
2. **Odd-characteristic variable folding & commutativity:**
   * `foldFirst α f b := (1 - α) * f (Fin.cons false b) + α * f (Fin.cons true b)`
   * `foldLast α f b := (1 - α) * f (Fin.snoc b false) + α * f (Fin.snoc b true)`
   * `foldAt k α f`: fold arbitrary coordinate `k : Fin (m + 1)`
   * `foldMany`: iterated `k`-variable (`2^k`-ary) odd-characteristic folding
   * `mleEval_foldFirst`, `mleEval_foldLast`, `mleEval_foldMany`
   * `foldFirst_eq_affine`: `(1 - α) * a + α * b = a + α * (b - a)`
   * `foldFirst_foldFirst_comm` & `mleEval_fold_comm`: folding commutativity theorem!
3. **Univariate-to-multilinear tensor evaluation isomorphism:**
   * `natOfBits b := ∑ i, if b i then 2 ^ i.val else 0` (bijection `(Fin m → Bool) ≃ Fin (2^m)`)
   * `tensorPoint ζ i := ζ ^ (2 ^ i.val)`
   * `polyOfHypercube f := ∑ b, Polynomial.C (f b) * Polynomial.X ^ natOfBits b`
   * `eqPoly_tensorPoint_eq`: `eqPoly (bitF ∘ b) (tensorPoint ζ) = ζ ^ natOfBits b`
   * `eval_eq_mleEval_tensorPoint`: **`f(ζ) = mleEval f̃ (ζ, ζ², …, ζ^{2^{m-1}})`**.
-/

namespace Cryptix.CertiWHIR.Multilinear

open Polynomial Finset
open scoped BigOperators

section Basic

variable {F : Type*} [CommRing F]

/-- Boolean bit embedded into a ring: `false ↦ 0`, `true ↦ 1`. -/
def bitF (b : Bool) : F := if b then 1 else 0

@[simp] theorem bitF_false : bitF (F := F) false = 0 := rfl
@[simp] theorem bitF_true : bitF (F := F) true = 1 := rfl

/-- The multilinear equality polynomial `eq(x, y) = ∏ i, ((1 - x_i)(1 - y_i) + x_i y_i)`. -/
def eqPoly {m : ℕ} (x y : Fin m → F) : F :=
  ∏ i : Fin m, ((1 - x i) * (1 - y i) + x i * y i)

/-- The multilinear extension of a Boolean hypercube function `f : (Fin m → Bool) → F`
evaluated at `z : Fin m → F`. -/
def mleEval {m : ℕ} (f : (Fin m → Bool) → F) (z : Fin m → F) : F :=
  ∑ b : Fin m → Bool, f b * eqPoly (fun i => bitF (b i)) z

theorem eqPoly_zero (x y : Fin 0 → F) : eqPoly x y = 1 := by
  simp [eqPoly]

theorem eqPoly_cons {m : ℕ} (x₀ y₀ : F) (x y : Fin m → F) :
    eqPoly (Fin.cons x₀ x) (Fin.cons y₀ y) =
      ((1 - x₀) * (1 - y₀) + x₀ * y₀) * eqPoly x y := by
  unfold eqPoly
  rw [Fin.prod_univ_succ]
  simp

theorem eqPoly_snoc {m : ℕ} (x y : Fin m → F) (x₀ y₀ : F) :
    eqPoly (Fin.snoc x x₀) (Fin.snoc y y₀) =
      eqPoly x y * ((1 - x₀) * (1 - y₀) + x₀ * y₀) := by
  unfold eqPoly
  rw [Fin.prod_univ_castSucc]
  simp

theorem eqPoly_comm {m : ℕ} (x y : Fin m → F) : eqPoly x y = eqPoly y x := by
  unfold eqPoly
  refine Finset.prod_congr rfl fun i _ => by ring

theorem eqPoly_bool_single (b c : Bool) :
    (1 - bitF (F := F) b) * (1 - bitF c) + bitF b * bitF c = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp

/-- `eqPoly` acts as the Kronecker delta on `{0, 1}^m`. -/
theorem eqPoly_bool_eq {m : ℕ} (b c : Fin m → Bool) :
    eqPoly (fun i => bitF (F := F) (b i)) (fun i => bitF (c i)) =
      if b = c then 1 else 0 := by
  unfold eqPoly
  by_cases hbc : b = c
  · subst hbc
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => by simp [eqPoly_bool_single]
  · rw [ite_eq_right hbc]
    have hex : ∃ i : Fin m, b i ≠ c i := by
      by_contra hall
      push Not at hall
      exact hbc (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [eqPoly_bool_single, hi]

/-- Exact interpolation: `mleEval f` agrees with `f` on every Boolean hypercube point. -/
theorem mleEval_bool {m : ℕ} (f : (Fin m → Bool) → F) (c : Fin m → Bool) :
    mleEval f (fun i => bitF (c i)) = f c := by
  unfold mleEval
  rw [Finset.sum_eq_single c]
  · simp [eqPoly_bool_eq]
  · intro b _ hbc
    simp [eqPoly_bool_eq, hbc]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem mleEval_zero {m : ℕ} (z : Fin m → F) : mleEval (fun _ => (0 : F)) z = 0 := by
  simp [mleEval]

theorem mleEval_add {m : ℕ} (f g : (Fin m → Bool) → F) (z : Fin m → F) :
    mleEval (fun b => f b + g b) z = mleEval f z + mleEval g z := by
  simp [mleEval, add_mul, Finset.sum_add_distrib]

theorem mleEval_smul {m : ℕ} (c : F) (f : (Fin m → Bool) → F) (z : Fin m → F) :
    mleEval (fun b => c * f b) z = c * mleEval f z := by
  simp [mleEval, mul_assoc, Finset.mul_sum]

theorem mleEval_sub {m : ℕ} (f g : (Fin m → Bool) → F) (z : Fin m → F) :
    mleEval (fun b => f b - g b) z = mleEval f z - mleEval g z := by
  simp [mleEval, sub_mul, Finset.sum_sub_distrib]

theorem mleEval_linear {m : ℕ} (a b : F) (f g : (Fin m → Bool) → F) (z : Fin m → F) :
    mleEval (fun x => a * f x + b * g x) z = a * mleEval f z + b * mleEval g z := by
  rw [mleEval_add, mleEval_smul, mleEval_smul]

theorem sum_eqPoly_bool {m : ℕ} (z : Fin m → F) :
    ∑ b : Fin m → Bool, eqPoly (fun i => bitF (b i)) z = 1 := by
  induction m with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b; simp [funext_iff]
    rw [huniv, Finset.sum_singleton, eqPoly_zero]
  | succ m ih =>
    let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit : ∀ (bit : Bool) (b : Fin m → Bool),
        eqPoly (fun i => bitF (e (bit, b) i)) z =
          ((1 - bitF bit) * (1 - z 0) + bitF bit * z 0) *
            eqPoly (fun i => bitF (b i)) (z ∘ Fin.succ) := by
      intro bit b
      have h1 : (fun i : Fin (m + 1) => bitF (F := F) (e (bit, b) i)) =
          Fin.cons (bitF (F := F) bit) (fun i => bitF (F := F) (b i)) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      have h2 : z = Fin.cons (z 0) (z ∘ Fin.succ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      conv_lhs => rw [h1, h2]
      exact eqPoly_cons _ _ _ _
    simp_rw [hsplit, ← Finset.mul_sum, ih (z ∘ Fin.succ), mul_one]
    simp only [bitF_true, bitF_false]
    ring

theorem mleEval_const {m : ℕ} (c : F) (z : Fin m → F) :
    mleEval (fun _ => c) z = c := by
  unfold mleEval
  rw [← Finset.mul_sum, sum_eqPoly_bool, mul_one]

/-- A function `p : (Fin m → F) → F` is multilinear if it is affine in every coordinate. -/
def IsMultilinear {m : ℕ} (p : (Fin m → F) → F) : Prop :=
  ∀ (z : Fin m → F) (k : Fin m) (α : F),
    p (Function.update z k α) =
      (1 - α) * p (Function.update z k 0) + α * p (Function.update z k 1)

theorem eqPoly_isMultilinear {m : ℕ} (w : Fin m → F) :
    IsMultilinear (fun z => eqPoly w z) := by
  intro z k α
  unfold eqPoly
  have hprod : ∀ t : F,
      ∏ i : Fin m, ((1 - w i) * (1 - Function.update z k t i) +
          w i * Function.update z k t i) =
        ((1 - w k) * (1 - t) + w k * t) *
          ∏ i ∈ Finset.univ.erase k, ((1 - w i) * (1 - z i) + w i * z i) := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hne]
  dsimp only
  rw [hprod α, hprod 0, hprod 1]
  ring

theorem mleEval_isMultilinear {m : ℕ} (f : (Fin m → Bool) → F) :
    IsMultilinear (mleEval f) := by
  intro z k α
  unfold mleEval
  have hlin : ∀ b : Fin m → Bool,
      eqPoly (fun i => bitF (b i)) (Function.update z k α) =
        (1 - α) * eqPoly (fun i => bitF (b i)) (Function.update z k 0) +
          α * eqPoly (fun i => bitF (b i)) (Function.update z k 1) :=
    fun b => eqPoly_isMultilinear (fun i => bitF (b i)) z k α
  simp_rw [hlin, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring

/-- **Uniqueness of the multilinear extension:** any multilinear function agreeing with `f`
on `{0, 1}^m` equals `mleEval f` everywhere on `F^m`. -/
theorem mleEval_eq_of_bool_eq {m : ℕ} {p : (Fin m → F) → F} (hp : IsMultilinear p)
    (f : (Fin m → Bool) → F) (hbool : ∀ b : Fin m → Bool, p (fun i => bitF (b i)) = f b) :
    ∀ z : Fin m → F, p z = mleEval f z := by
  classical
  by_cases h01 : (0 : F) = 1
  · have : Subsingleton F := subsingleton_of_zero_eq_one h01
    intro z; exact Subsingleton.elim _ _
  have hagree : ∀ (k : ℕ) (z : Fin m → F),
      (∀ i : Fin m, k ≤ i.val → z i = 0 ∨ z i = 1) → p z = mleEval f z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      let b : Fin m → Bool := fun i => decide (z i = 1)
      have hz_eq : z = fun i => bitF (b i) := by
        ext i
        rcases hz i (Nat.zero_le _) with h0 | h1
        · simp [b, h0, h01]
        · simp [b, h1]
      rw [hz_eq, mleEval_bool, hbool]
    | succ k ih =>
      intro z hz
      by_cases hk : k < m
      · let idx : Fin m := ⟨k, hk⟩
        have hstep : ∀ (q : (Fin m → F) → F), IsMultilinear q →
            q z = (1 - z idx) * q (Function.update z idx 0) +
              z idx * q (Function.update z idx 1) := fun q hq => by
          have := hq z idx (z idx)
          rwa [Function.update_eq_self] at this
        have h0 : ∀ i : Fin m, k ≤ i.val →
            Function.update z idx 0 i = 0 ∨ Function.update z idx 0 i = 1 := by
          intro i hi
          by_cases hie : i = idx
          · left; simp [hie]
          · rw [Function.update_of_ne hie]
            exact hz i (by
              have : i.val ≠ k := fun h => hie (Fin.ext h)
              omega)
        have h1 : ∀ i : Fin m, k ≤ i.val →
            Function.update z idx 1 i = 0 ∨ Function.update z idx 1 i = 1 := by
          intro i hi
          by_cases hie : i = idx
          · right; simp [hie]
          · rw [Function.update_of_ne hie]
            exact hz i (by
              have : i.val ≠ k := fun h => hie (Fin.ext h)
              omega)
        rw [hstep p hp, hstep (mleEval f) (mleEval_isMultilinear f),
          ih _ h0, ih _ h1]
      · exact ih z fun i hi => hz i (by omega)
  intro z
  exact hagree m z fun i hi => absurd i.isLt (not_lt.mpr hi)

/-- Reproducing property: the MLE of `b ↦ eq(b, w)` is `eq(·, w)`. -/
theorem mleEval_eqPoly {m : ℕ} (w z : Fin m → F) :
    mleEval (fun b => eqPoly (fun i => bitF (b i)) w) z = eqPoly w z := by
  symm
  refine mleEval_eq_of_bool_eq (eqPoly_isMultilinear w) _ ?_ z
  intro b
  exact eqPoly_comm w _

end Basic

/-! ## Odd-Characteristic Variable Folding and Commutativity -/

section Folding

variable {F : Type*} [CommRing F]

/-- Odd-characteristic fold of the first coordinate (`Fin.cons`):
`(1 - α) * f(0, b) + α * f(1, b)`. (NOT characteristic-2 `a + α * (a + b)`!) -/
def foldFirst {m : ℕ} (α : F) (f : (Fin (m + 1) → Bool) → F) : (Fin m → Bool) → F :=
  fun b => (1 - α) * f (Fin.cons false b) + α * f (Fin.cons true b)

/-- Odd-characteristic fold of the last coordinate (`Fin.snoc`):
`(1 - α) * f(b, 0) + α * f(b, 1)`. -/
def foldLast {m : ℕ} (α : F) (f : (Fin (m + 1) → Bool) → F) : (Fin m → Bool) → F :=
  fun b => (1 - α) * f (Fin.snoc b false) + α * f (Fin.snoc b true)

/-- Odd-characteristic fold of an arbitrary coordinate `k : Fin (m + 1)`. -/
def foldAt {m : ℕ} (k : Fin (m + 1)) (α : F) (f : (Fin (m + 1) → Bool) → F) :
    (Fin m → Bool) → F :=
  fun b => (1 - α) * f (k.insertNth false b) + α * f (k.insertNth true b)

/-- Odd-characteristic fold equals the affine line `a + α * (b - a)` used in proximity gaps. -/
theorem foldFirst_eq_affine (α a b : F) :
    (1 - α) * a + α * b = a + α * (b - a) := by
  ring

/-- Folding the first variable commutes with `mleEval`. -/
theorem mleEval_foldFirst {m : ℕ} (α : F) (f : (Fin (m + 1) → Bool) → F) (z : Fin m → F) :
    mleEval (foldFirst α f) z = mleEval f (Fin.cons α z) := by
  unfold mleEval foldFirst
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcons : ∀ (bit : Bool) (b : Fin m → Bool),
      (fun i : Fin (m + 1) => bitF (F := F) (e (bit, b) i)) =
        Fin.cons (bitF (F := F) bit) (fun i => bitF (F := F) (b i)) := by
    intro bit b; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  simp_rw [hcons, eqPoly_cons, bitF_true, bitF_false]
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ((1 - α) * f (Fin.cons false b) + α * f (Fin.cons true b)) *
      eqPoly (fun i => bitF (b i)) z =
    f (Fin.cons true b) * (α * eqPoly (fun i => bitF (b i)) z) +
      f (Fin.cons false b) * ((1 - α) * eqPoly (fun i => bitF (b i)) z)
  ring

/-- Folding the last variable commutes with `mleEval`. -/
theorem mleEval_foldLast {m : ℕ} (α : F) (f : (Fin (m + 1) → Bool) → F) (z : Fin m → F) :
    mleEval (foldLast α f) z = mleEval f (Fin.snoc z α) := by
  unfold mleEval foldLast
  let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun b => (Fin.init b, b (Fin.last m))
      left_inv := fun ⟨b, bit⟩ => by
        refine Prod.ext ?_ (by simp)
        ext i; simp [Fin.init]
      right_inv := fun b => Fin.snoc_init_self b }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  have hsnoc : ∀ (bit : Bool),
      (fun i : Fin (m + 1) => bitF (F := F) (e (b, bit) i)) =
        Fin.snoc (fun i => bitF (F := F) (b i)) (bitF (F := F) bit) := by
    intro bit; ext i; refine Fin.lastCases ?_ ?_ i <;> simp [e]
  dsimp only [e, Equiv.coe_fn_mk] at hsnoc ⊢
  simp_rw [hsnoc, eqPoly_snoc, bitF_true, bitF_false]
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  ring

/-- Folding the first variable and then the new first variable equals folding the second
variable first (swapping coordinates `0` and `1`) and then the first variable. -/
theorem foldFirst_foldFirst_comm {m : ℕ} (α β : F) (f : (Fin (m + 2) → Bool) → F)
    (b : Fin m → Bool) :
    foldFirst β (foldFirst α f) b =
      foldFirst α (foldFirst β (fun x => f (Fin.cons (x 1) (Fin.cons (x 0) (fun i => x i.succ.succ))))) b := by
  simp only [foldFirst, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  ring

/-- General folding commutativity on `mleEval`: binding `0 ↦ α` then `1 ↦ β` gives the
same polynomial as binding `1 ↦ β` then `0 ↦ α`. -/
theorem mleEval_fold_comm {m : ℕ} (α β : F) (f : (Fin (m + 2) → Bool) → F) (z : Fin m → F) :
    mleEval (foldFirst β (foldFirst α f)) z =
      mleEval (foldFirst α (foldFirst β
        (fun x => f (Fin.cons (x 1) (Fin.cons (x 0) (fun i => x i.succ.succ)))))) z := by
  congr 1
  funext b
  exact foldFirst_foldFirst_comm α β f b

/-- Iterated `k`-variable (`2^k`-ary) odd-characteristic folding from the back:
folds the last `k` variables using challenges `r : Fin k → F` (`r (Fin.last _)` folded first).
Since `m + (k + 1)` is definitionally `(m + k) + 1`, this requires zero index casts. -/
def foldMany {m : ℕ} : (k : ℕ) → (Fin k → F) →
    ((Fin (m + k) → Bool) → F) → ((Fin m → Bool) → F)
  | 0, _, f => f
  | k + 1, r, f => foldMany k (Fin.init r) (foldLast (r (Fin.last k)) f)

/-- **Iterated folding commutes with `mleEval`:**
folding the last `k` variables with `r : Fin k → F` and evaluating at `z : Fin m → F`
equals evaluating the original MLE at `Fin.append z r`. -/
theorem mleEval_foldMany {m : ℕ} : ∀ (k : ℕ) (r : Fin k → F)
    (f : (Fin (m + k) → Bool) → F) (z : Fin m → F),
    mleEval (foldMany k r f) z = mleEval f (Fin.append z r)
  | 0, r, f, z => by
    simp only [foldMany]
    congr 1
    ext i
    have hi : i = Fin.castAdd 0 i := rfl
    conv_rhs => rw [hi, Fin.append_left]
  | k + 1, r, f, z => by
    rw [foldMany, mleEval_foldMany k (Fin.init r) _ z, mleEval_foldLast]
    congr 1
    ext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      have : Fin.last (m + k) = Fin.natAdd m (Fin.last k) := by ext; simp
      rw [this, Fin.append_right]
    · intro j
      rw [Fin.snoc_castSucc]
      refine Fin.addCases ?_ ?_ j
      · intro jm
        have h1 : (Fin.castAdd k jm).castSucc = Fin.castAdd (k + 1) jm := by ext; simp
        rw [Fin.append_left, h1, Fin.append_left]
      · intro jk
        have h1 : (Fin.natAdd m jk).castSucc = Fin.natAdd m jk.castSucc := by ext; simp
        rw [Fin.append_right, h1, Fin.append_right, Fin.init]

end Folding

/-! ## Univariate-to-Multilinear Tensor Evaluation Isomorphism -/

section TensorIso

variable {F : Type*} [CommRing F]

/-- Little-endian binary encoding of a hypercube point `b : Fin m → Bool`. -/
def natOfBits {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ i.val else 0

theorem natOfBits_zero (b : Fin 0 → Bool) : natOfBits b = 0 := by
  simp [natOfBits]

theorem natOfBits_cons {m : ℕ} (bit : Bool) (b : Fin m → Bool) :
    natOfBits (Fin.cons bit b : Fin (m + 1) → Bool) =
      (if bit then 1 else 0) + 2 * natOfBits b := by
  unfold natOfBits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, Fin.cons_succ, Fin.val_succ, pow_succ']
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

theorem natOfBits_lt {m : ℕ} (b : Fin m → Bool) : natOfBits b < 2 ^ m := by
  induction m with
  | zero => simp [natOfBits]
  | succ m ih =>
    have hb : b = Fin.cons (b 0) (b ∘ Fin.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hb, natOfBits_cons, pow_succ']
    have := ih (b ∘ Fin.succ)
    cases b 0 <;> simp <;> omega

theorem natOfBits_injective {m : ℕ} : Function.Injective (natOfBits (m := m)) := by
  induction m with
  | zero =>
    intro b₁ b₂ _
    ext i; exact Fin.elim0 i
  | succ m ih =>
    intro b₁ b₂ h
    have h1 : b₁ = Fin.cons (b₁ 0) (b₁ ∘ Fin.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    have h2 : b₂ = Fin.cons (b₂ 0) (b₂ ∘ Fin.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [h1, h2, natOfBits_cons, natOfBits_cons] at h
    have hbit : b₁ 0 = b₂ 0 := by
      cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0 <;> rw [hb1, hb2] at h <;> simp at h ⊢ <;> omega
    have htail : natOfBits (b₁ ∘ Fin.succ) = natOfBits (b₂ ∘ Fin.succ) := by
      rw [hbit] at h; omega
    have ht := ih htail
    rw [h1, h2, hbit, ht]

/-- The tensor evaluation point `(ζ, ζ², ζ⁴, …, ζ^{2^{m-1}})`. -/
def tensorPoint {m : ℕ} (ζ : F) : Fin m → F :=
  fun i => ζ ^ (2 ^ i.val)

/-- Univariate polynomial of degree `< 2^m` whose coefficient at index `natOfBits b` is `f b`. -/
noncomputable def polyOfHypercube {m : ℕ} (f : (Fin m → Bool) → F) : F[X] :=
  ∑ b : Fin m → Bool, C (f b) * X ^ natOfBits b

/-- The monomial/tensor multilinear basis `∏ i, (if b i then z i else 1)`. -/
def tensorBasis {m : ℕ} (b : Fin m → Bool) (z : Fin m → F) : F :=
  ∏ i : Fin m, if b i then z i else 1

/-- Evaluation of the multilinear polynomial with monomial coefficients `c : (Fin m → Bool) → F`
at `z : Fin m → F`: `∑ b, c b * ∏_{b_i = 1} z_i`. -/
def tensorEval {m : ℕ} (c : (Fin m → Bool) → F) (z : Fin m → F) : F :=
  ∑ b : Fin m → Bool, c b * tensorBasis b z

theorem tensorBasis_isMultilinear {m : ℕ} (b : Fin m → Bool) :
    IsMultilinear (fun z : Fin m → F => tensorBasis b z) := by
  intro z k α
  unfold tensorBasis
  have hprod : ∀ t : F,
      ∏ i : Fin m, (if b i then Function.update z k t i else 1) =
        (if b k then t else 1) * ∏ i ∈ Finset.univ.erase k, (if b i then z i else 1) := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  dsimp only
  rw [hprod α, hprod 0, hprod 1]
  cases b k with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring
  | true => simp only [↓reduceIte]; ring

theorem tensorEval_isMultilinear {m : ℕ} (c : (Fin m → Bool) → F) :
    IsMultilinear (tensorEval c) := by
  intro z k α
  unfold tensorEval
  have hlin : ∀ b : Fin m → Bool,
      tensorBasis b (Function.update z k α) =
        (1 - α) * tensorBasis b (Function.update z k 0) +
          α * tensorBasis b (Function.update z k 1) :=
    fun b => tensorBasis_isMultilinear b z k α
  simp_rw [hlin, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring

/-- On `tensorPoint ζ`, `tensorBasis b` equals the monomial `ζ ^ natOfBits b`. -/
theorem tensorBasis_tensorPoint_eq {m : ℕ} (b : Fin m → Bool) (ζ : F) :
    tensorBasis b (tensorPoint ζ) = ζ ^ natOfBits b := by
  unfold tensorBasis natOfBits tensorPoint
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : b i <;> simp

/-- **Univariate-to-Multilinear Tensor Evaluation Isomorphism (monomial form):**
`(polyOfHypercube c).eval ζ = tensorEval c (ζ, ζ², …, ζ^{2^{m-1}})`. -/
theorem eval_eq_tensorEval_tensorPoint {m : ℕ} (c : (Fin m → Bool) → F) (ζ : F) :
    (polyOfHypercube c).eval ζ = tensorEval c (tensorPoint ζ) := by
  unfold polyOfHypercube tensorEval
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, tensorBasis_tensorPoint_eq]

/-- **Univariate-to-Multilinear Tensor Evaluation Isomorphism (MLE / Lagrange form):**
if `f b = tensorEval c (bitF ∘ b)` are the hypercube evaluations of the multilinear
polynomial with monomial coefficients `c`, then
`(polyOfHypercube c).eval ζ = mleEval f (ζ, ζ², …, ζ^{2^{m-1}})`. -/
theorem eval_eq_mleEval_tensorPoint {m : ℕ} (c : (Fin m → Bool) → F) (ζ : F) :
    (polyOfHypercube c).eval ζ =
      mleEval (fun b => tensorEval c (fun i => bitF (b i))) (tensorPoint ζ) := by
  rw [eval_eq_tensorEval_tensorPoint]
  exact mleEval_eq_of_bool_eq (tensorEval_isMultilinear c) _ (fun _ => rfl) (tensorPoint ζ)

/-- Degree bound for `polyOfHypercube f`: `natDegree < 2^m`. -/
theorem natDegree_polyOfHypercube_lt {m : ℕ} (f : (Fin m → Bool) → F) :
    (polyOfHypercube f).natDegree < 2 ^ m := by
  unfold polyOfHypercube
  have hbound : ∀ b ∈ (Finset.univ : Finset (Fin m → Bool)),
      (C (f b) * X ^ natOfBits b).natDegree ≤ 2 ^ m - 1 := by
    intro b _
    calc (C (f b) * X ^ natOfBits b).natDegree
        ≤ (C (f b)).natDegree + (X ^ natOfBits b).natDegree := natDegree_mul_le
      _ ≤ 0 + natOfBits b := add_le_add (by simp) (natDegree_X_pow_le _)
      _ = natOfBits b := zero_add _
      _ ≤ 2 ^ m - 1 := Nat.le_sub_one_of_lt (natOfBits_lt b)
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ hbound) (by omega)

end TensorIso

end Cryptix.CertiWHIR.Multilinear
