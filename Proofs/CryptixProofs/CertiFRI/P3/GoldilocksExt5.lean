import Mathlib.RingTheory.AdjoinRoot
import Cryptix.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.P3.Goldilocks
import CryptixProofs.CertiFRI.P3.GoldilocksExt3
import CryptixProofs.CertiFRI.Exec.SoundnessUnconditional
import CryptixProofs.CertiFRI.Exec.Extract
import CryptixProofs.CertiFRI.Exec.Binding

/-!
# Formal verification of Goldilocks quintic binomial extension `Fp5` (`X^5 - 3`)

This file proves, strictly in Lean's kernel without `sorry`, `axiom`,
`native_decide`, or `bv_decide`, that `Cryptix.CertiFRI.P3.GoldilocksExt5` faithfully
implements the quintic binomial extension field
`Fp5Model ≃+* GF(p)[X] / (X^5 - 3)` of order `p^5 = (2^64 - 2^32 + 1)^5 ≈ 2^320`,
and instantiates the unconditional executable verifier soundness, knowledge
soundness, and binding theorems over `Goldilocks` / `GoldilocksExt5`:

* `Fp5Model.quinticBinomial_irreducible`: `X^5 - C 3 ∈ (ZMod Goldilocks.order)[X]`
  is irreducible, proved via the Kummer criterion (`3^((p-1)/5) = ζ ≠ 1` verified
  by kernel-checked 64-bit binary exponentiation, so `3` is not a 5th power in
  `GF(p)`, and any nontrivial factor would force `3` to be a 5th power).
* `Fp5Model` with `Field Fp5Model` (using Frobenius `adjugate` and `norm`) and
  `card_fp5Model : Fintype.card Fp5Model = Goldilocks.order ^ 5`.
* `goldilocksExt5_refines`: `Refines GoldilocksExt5 Fp5Model` (including
  exact Frobenius adjugate/norm inversion).
* `goldilocksExt5_fieldModel`: `Exec.FieldModel Goldilocks GoldilocksExt5 Fp5Model`.
* `goldilocksExt5_wellFormed`: `Exec.WellFormed goldilocksExt5_fieldModel params shape`
  for every shape with `logMaxHeight params.logBlowup shape ≤ 32`.
* `Exec.goldilocksExt5_soundness_uniqueDecoding`,
  `Exec.goldilocksExt5_knowledge_soundness`, and
  `Exec.goldilocksExt5_binding`: concrete, zero-`sorry` security theorems for
  `Fri.verify` over `Goldilocks` / `GoldilocksExt5` with explicit field size
  `Goldilocks.order ^ 5` (`≈ 2^320`).
-/

namespace Cryptix.CertiFRI.P3

open Polynomial

/-- Mathematical model of the quintic binomial extension
`GF(p)[X] / (X^5 - 3)` in basis `(1, X, X^2, X^3, X^4)`. -/
@[ext]
structure Fp5Model where
  c0 : GoldilocksField
  c1 : GoldilocksField
  c2 : GoldilocksField
  c3 : GoldilocksField
  c4 : GoldilocksField
  deriving DecidableEq

namespace Fp5Model

def zero : Fp5Model := ⟨0, 0, 0, 0, 0⟩
def one : Fp5Model := ⟨1, 0, 0, 0, 0⟩
def xElem : Fp5Model := ⟨0, 1, 0, 0, 0⟩
def embed (a : GoldilocksField) : Fp5Model := ⟨a, 0, 0, 0, 0⟩

def add (a b : Fp5Model) : Fp5Model :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def sub (a b : Fp5Model) : Fp5Model :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩

def neg (a : Fp5Model) : Fp5Model :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩

/-- Multiplication modulo `X^5 - 3` (`X^(5 + k) = 3 * X^k`). -/
def mul (a b : Fp5Model) : Fp5Model :=
  ⟨a.c0 * b.c0 + 3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 3 * (a.c3 * b.c4 + a.c4 * b.c3),
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + 3 * (a.c4 * b.c4),
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

instance : Zero Fp5Model := ⟨zero⟩
instance : One Fp5Model := ⟨one⟩
instance : Add Fp5Model := ⟨add⟩
instance : Sub Fp5Model := ⟨sub⟩
instance : Neg Fp5Model := ⟨neg⟩
instance : Mul Fp5Model := ⟨mul⟩

@[simp] theorem zero_c0 : (0 : Fp5Model).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Fp5Model).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Fp5Model).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Fp5Model).c3 = 0 := rfl
@[simp] theorem zero_c4 : (0 : Fp5Model).c4 = 0 := rfl
@[simp] theorem one_c0 : (1 : Fp5Model).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Fp5Model).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Fp5Model).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Fp5Model).c3 = 0 := rfl
@[simp] theorem one_c4 : (1 : Fp5Model).c4 = 0 := rfl
@[simp] theorem add_c0 (a b : Fp5Model) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Fp5Model) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Fp5Model) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem add_c3 (a b : Fp5Model) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem add_c4 (a b : Fp5Model) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] theorem sub_c0 (a b : Fp5Model) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Fp5Model) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : Fp5Model) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem sub_c3 (a b : Fp5Model) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem sub_c4 (a b : Fp5Model) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] theorem neg_c0 (a : Fp5Model) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Fp5Model) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Fp5Model) : (-a).c2 = -a.c2 := rfl
@[simp] theorem neg_c3 (a : Fp5Model) : (-a).c3 = -a.c3 := rfl
@[simp] theorem neg_c4 (a : Fp5Model) : (-a).c4 = -a.c4 := rfl
@[simp] theorem mul_c0 (a b : Fp5Model) :
    (a * b).c0 = a.c0 * b.c0 + 3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1) := rfl
@[simp] theorem mul_c1 (a b : Fp5Model) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2) := rfl
@[simp] theorem mul_c2 (a b : Fp5Model) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 3 * (a.c3 * b.c4 + a.c4 * b.c3) := rfl
@[simp] theorem mul_c3 (a b : Fp5Model) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + 3 * (a.c4 * b.c4) := rfl
@[simp] theorem mul_c4 (a b : Fp5Model) :
    (a * b).c4 = a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 := rfl

/-- The quintic binomial `X^5 - C 3 ∈ (ZMod Goldilocks.order)[X]`. -/
noncomputable def quinticBinomial : Polynomial GoldilocksField :=
  X ^ 5 - C (3 : GoldilocksField)

theorem natDegree_quinticBinomial : quinticBinomial.natDegree = 5 := by
  unfold quinticBinomial
  exact Polynomial.natDegree_X_pow_sub_C (a := (3 : GoldilocksField))

theorem monic_quinticBinomial : quinticBinomial.Monic := by
  unfold quinticBinomial
  exact Polynomial.monic_X_pow_sub_C (3 : GoldilocksField) (by decide)

theorem quinticBinomial_ne_zero : quinticBinomial ≠ 0 :=
  monic_quinticBinomial.ne_zero

private noncomputable def toPoly (a : Fp5Model) : Polynomial GoldilocksField :=
  C a.c0 + C a.c1 * X + C a.c2 * X ^ 2 + C a.c3 * X ^ 3 + C a.c4 * X ^ 4

private theorem coeff_toPoly (a : Fp5Model) (n : ℕ) :
    (toPoly a).coeff n =
      match n with
      | 0 => a.c0
      | 1 => a.c1
      | 2 => a.c2
      | 3 => a.c3
      | 4 => a.c4
      | _ => 0 := by
  unfold toPoly
  rcases n with _ | _ | _ | _ | _ | n <;>
    simp [Polynomial.coeff_C, Polynomial.coeff_X]

private theorem degree_toPoly_lt (a : Fp5Model) : (toPoly a).degree < 5 :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun n hn => by
    rw [coeff_toPoly]
    match n, hn with
    | n + 5, _ => rfl

private noncomputable def toQuot (a : Fp5Model) : AdjoinRoot quinticBinomial :=
  AdjoinRoot.mk quinticBinomial (toPoly a)

private theorem toQuot_injective : Function.Injective toQuot := by
  intro a b h
  rw [toQuot, toQuot, AdjoinRoot.mk_eq_mk] at h
  have hdeg : (toPoly a - toPoly b).degree < quinticBinomial.degree := by
    have hq : quinticBinomial.degree = 5 := by
      rw [Polynomial.degree_eq_natDegree quinticBinomial_ne_zero, natDegree_quinticBinomial]
      rfl
    rw [hq]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_toPoly_lt a) (degree_toPoly_lt b))
  have hzero : toPoly a - toPoly b = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  have heq : toPoly a = toPoly b := sub_eq_zero.mp hzero
  ext
  · simpa [coeff_toPoly] using congrArg (fun p => p.coeff 0) heq
  · simpa [coeff_toPoly] using congrArg (fun p => p.coeff 1) heq
  · simpa [coeff_toPoly] using congrArg (fun p => p.coeff 2) heq
  · simpa [coeff_toPoly] using congrArg (fun p => p.coeff 3) heq
  · simpa [coeff_toPoly] using congrArg (fun p => p.coeff 4) heq

private theorem toQuot_eq_sum (a : Fp5Model) :
    toQuot a =
      AdjoinRoot.of quinticBinomial a.c0 +
      AdjoinRoot.of quinticBinomial a.c1 * AdjoinRoot.root quinticBinomial +
      AdjoinRoot.of quinticBinomial a.c2 * AdjoinRoot.root quinticBinomial ^ 2 +
      AdjoinRoot.of quinticBinomial a.c3 * AdjoinRoot.root quinticBinomial ^ 3 +
      AdjoinRoot.of quinticBinomial a.c4 * AdjoinRoot.root quinticBinomial ^ 4 := by
  simp only [toQuot, toPoly, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private theorem toQuot_zero : toQuot 0 = 0 := by
  rw [toQuot_eq_sum]; simp

private theorem toQuot_one : toQuot 1 = 1 := by
  rw [toQuot_eq_sum]; simp

private theorem toQuot_add (a b : Fp5Model) : toQuot (a + b) = toQuot a + toQuot b := by
  simp only [toQuot_eq_sum, add_c0, add_c1, add_c2, add_c3, add_c4, map_add]
  ring

private theorem mul_poly_aux {R : Type*} [CommRing R] (r : R) (hr5 : r ^ 5 = 3)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    (a0 * b0 + 3 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)) +
      (a0 * b1 + a1 * b0 + 3 * (a2 * b4 + a3 * b3 + a4 * b2)) * r +
      (a0 * b2 + a1 * b1 + a2 * b0 + 3 * (a3 * b4 + a4 * b3)) * r ^ 2 +
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 3 * (a4 * b4)) * r ^ 3 +
      (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * r ^ 4 =
    (a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4) *
      (b0 + b1 * r + b2 * r ^ 2 + b3 * r ^ 3 + b4 * r ^ 4) := by
  linear_combination
    -(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 +
      (a2 * b4 + a3 * b3 + a4 * b2) * r +
      (a3 * b4 + a4 * b3) * r ^ 2 +
      (a4 * b4) * r ^ 3) * hr5

private theorem toQuot_mul (a b : Fp5Model) : toQuot (a * b) = toQuot a * toQuot b := by
  have hr5 : (AdjoinRoot.root quinticBinomial) ^ 5 = 3 := by
    have h : (X ^ 5 - C (3 : GoldilocksField)).eval₂ (AdjoinRoot.of quinticBinomial)
        (AdjoinRoot.root quinticBinomial) = 0 := AdjoinRoot.eval₂_root quinticBinomial
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
    exact sub_eq_zero.mp h
  rw [toQuot_eq_sum, toQuot_eq_sum, toQuot_eq_sum]
  simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, map_add, map_mul, map_ofNat]
  exact mul_poly_aux (AdjoinRoot.root quinticBinomial) hr5
    (AdjoinRoot.of quinticBinomial a.c0) (AdjoinRoot.of quinticBinomial a.c1)
    (AdjoinRoot.of quinticBinomial a.c2) (AdjoinRoot.of quinticBinomial a.c3)
    (AdjoinRoot.of quinticBinomial a.c4) (AdjoinRoot.of quinticBinomial b.c0)
    (AdjoinRoot.of quinticBinomial b.c1) (AdjoinRoot.of quinticBinomial b.c2)
    (AdjoinRoot.of quinticBinomial b.c3) (AdjoinRoot.of quinticBinomial b.c4)

instance : CommRing Fp5Model where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := toQuot_injective (by simp only [toQuot_mul, mul_assoc])
  one_mul a := toQuot_injective (by simp only [toQuot_mul, toQuot_one, one_mul])
  mul_one a := toQuot_injective (by simp only [toQuot_mul, toQuot_one, mul_one])
  left_distrib a b c := toQuot_injective (by simp only [toQuot_mul, toQuot_add, left_distrib])
  right_distrib a b c := toQuot_injective (by simp only [toQuot_mul, toQuot_add, right_distrib])
  zero_mul a := toQuot_injective (by simp only [toQuot_mul, toQuot_zero, zero_mul])
  mul_zero a := toQuot_injective (by simp only [toQuot_mul, toQuot_zero, mul_zero])
  mul_comm a b := toQuot_injective (by simp only [toQuot_mul, mul_comm])

instance : Nontrivial Fp5Model :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrArg Fp5Model.c0 h)⟩⟩

/-- Equivalence with 5-tuples over `ZMod Goldilocks.order`, giving `Fintype` and
cardinality `p^5`. -/
def equivFive :
    Fp5Model ≃
      GoldilocksField × GoldilocksField × GoldilocksField × GoldilocksField × GoldilocksField where
  toFun a := (a.c0, a.c1, a.c2, a.c3, a.c4)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv a := by cases a; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

private theorem card_five_zmod (p : ℕ) [NeZero p] :
    Fintype.card (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) = p ^ 5 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

noncomputable instance : Fintype Fp5Model :=
  Fintype.ofEquiv _ equivFive.symm

theorem card_fp5Model : Fintype.card Fp5Model = Goldilocks.order ^ 5 :=
  (Fintype.card_congr equivFive).trans (card_five_zmod Goldilocks.order)

/-- Ring homomorphism embedding `ZMod Goldilocks.order` into `Fp5Model`. -/
def embedHom : GoldilocksField →+* Fp5Model where
  toFun := embed
  map_one' := rfl
  map_mul' a b := by ext <;> simp [embed]
  map_zero' := rfl
  map_add' a b := by ext <;> simp [embed]

@[simp] theorem embedHom_apply (a : GoldilocksField) : embedHom a = embed a := rfl
@[simp] theorem embed_c0 (a : GoldilocksField) : (embed a).c0 = a := rfl
@[simp] theorem embed_c1 (a : GoldilocksField) : (embed a).c1 = 0 := rfl
@[simp] theorem embed_c2 (a : GoldilocksField) : (embed a).c2 = 0 := rfl
@[simp] theorem embed_c3 (a : GoldilocksField) : (embed a).c3 = 0 := rfl
@[simp] theorem embed_c4 (a : GoldilocksField) : (embed a).c4 = 0 := rfl

theorem embedHom_injective : Function.Injective embedHom := fun _ _ h =>
  congrArg Fp5Model.c0 h

theorem xElem_sq : xElem ^ 2 = ⟨0, 0, 1, 0, 0⟩ := by
  rw [sq]
  ext <;> simp [xElem]

theorem xElem_cube : xElem ^ 3 = ⟨0, 0, 0, 1, 0⟩ := by
  rw [pow_succ, xElem_sq]
  ext <;> simp [xElem]

theorem xElem_pow4 : xElem ^ 4 = ⟨0, 0, 0, 0, 1⟩ := by
  rw [pow_succ, xElem_cube]
  ext <;> simp [xElem]

theorem xElem_pow5 : xElem ^ 5 = embed 3 := by
  rw [pow_succ, xElem_pow4]
  ext <;> simp [xElem, embed]

theorem xElem_pow5_sub_three : xElem ^ 5 - embedHom 3 = 0 := by
  rw [xElem_pow5, embedHom_apply, sub_self]

/-! ## Primitive 5th root of unity `ζ` and Frobenius endomorphisms -/

/-- Primitive 5th root of unity `ζ = 3^((p - 1) / 5) mod p` in `GoldilocksField`. -/
def zeta1 : GoldilocksField := ((1041288259238279555 : ℕ) : GoldilocksField)
/-- `ζ^2` in `GoldilocksField`. -/
def zeta2 : GoldilocksField := ((15820824984080659046 : ℕ) : GoldilocksField)
/-- `ζ^3` in `GoldilocksField`. -/
def zeta3 : GoldilocksField := ((211587555138949697 : ℕ) : GoldilocksField)
/-- `ζ^4` in `GoldilocksField`. -/
def zeta4 : GoldilocksField := ((1373043270956696022 : ℕ) : GoldilocksField)

private theorem zmod_eq_of_mod_eq {a b : ℕ}
    (h : a % Goldilocks.order = b % Goldilocks.order) :
    (a : GoldilocksField) = (b : GoldilocksField) := by
  rw [← ZMod.natCast_mod a Goldilocks.order, h, ZMod.natCast_mod]

private theorem zmod_ne_one_of_lt {x : ℕ} (hx : x < Goldilocks.order) (h1 : x ≠ 1) :
    (x : GoldilocksField) ≠ 1 := by
  have hm : 1 < Goldilocks.order := by unfold Goldilocks.order; decide
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm] at hval
  exact h1 hval

theorem zeta2_eq : zeta2 = zeta1 ^ 2 := by
  unfold zeta2 zeta1
  rw [sq, ← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

theorem zeta3_eq : zeta3 = zeta1 ^ 3 := by
  rw [pow_succ, ← zeta2_eq]
  unfold zeta3 zeta2 zeta1
  rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

theorem zeta4_eq : zeta4 = zeta1 ^ 4 := by
  rw [pow_succ, ← zeta3_eq]
  unfold zeta4 zeta3 zeta1
  rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

theorem zeta1_pow_five : zeta1 ^ 5 = 1 := by
  rw [pow_succ, ← zeta4_eq]
  unfold zeta4 zeta1
  rw [← Nat.cast_mul, ← Nat.cast_one]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

theorem zeta_sum_eq_zero : 1 + zeta1 + zeta2 + zeta3 + zeta4 = 0 := by
  unfold zeta1 zeta2 zeta3 zeta4
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,
    ← Nat.cast_zero]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

theorem zeta1_ne_one : zeta1 ≠ 1 :=
  zmod_ne_one_of_lt (by unfold Goldilocks.order; decide) (by decide)

theorem zeta2_ne_one : zeta2 ≠ 1 :=
  zmod_ne_one_of_lt (by unfold Goldilocks.order; decide) (by decide)

theorem zeta3_ne_one : zeta3 ≠ 1 :=
  zmod_ne_one_of_lt (by unfold Goldilocks.order; decide) (by decide)

theorem zeta4_ne_one : zeta4 ≠ 1 :=
  zmod_ne_one_of_lt (by unfold Goldilocks.order; decide) (by decide)

/-- Frobenius automorphism `σ_1`, mapping `X ↦ ζ * X`. -/
def frob1 (a : Fp5Model) : Fp5Model :=
  ⟨a.c0, a.c1 * zeta1, a.c2 * zeta2, a.c3 * zeta3, a.c4 * zeta4⟩

/-- Second Frobenius power `σ_2`, mapping `X ↦ ζ^2 * X`. -/
def frob2 (a : Fp5Model) : Fp5Model :=
  ⟨a.c0, a.c1 * zeta2, a.c2 * zeta4, a.c3 * zeta1, a.c4 * zeta3⟩

/-- Third Frobenius power `σ_3`, mapping `X ↦ ζ^3 * X`. -/
def frob3 (a : Fp5Model) : Fp5Model :=
  ⟨a.c0, a.c1 * zeta3, a.c2 * zeta1, a.c3 * zeta4, a.c4 * zeta2⟩

/-- Fourth Frobenius power `σ_4`, mapping `X ↦ ζ^4 * X`. -/
def frob4 (a : Fp5Model) : Fp5Model :=
  ⟨a.c0, a.c1 * zeta4, a.c2 * zeta3, a.c3 * zeta2, a.c4 * zeta1⟩

private theorem frob_mul_aux0 {R : Type*} [CommRing R] (z : R) (hz5 : z ^ 5 = 1)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    a0 * b0 + 3 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) =
    a0 * b0 + 3 * ((a1 * z) * (b4 * z ^ 4) + (a2 * z ^ 2) * (b3 * z ^ 3) +
      (a3 * z ^ 3) * (b2 * z ^ 2) + (a4 * z ^ 4) * (b1 * z)) := by
  linear_combination -(3 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)) * hz5

private theorem frob_mul_aux1 {R : Type*} [CommRing R] (z : R) (hz5 : z ^ 5 = 1)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    (a0 * b1 + a1 * b0 + 3 * (a2 * b4 + a3 * b3 + a4 * b2)) * z =
    a0 * (b1 * z) + (a1 * z) * b0 + 3 * ((a2 * z ^ 2) * (b4 * z ^ 4) +
      (a3 * z ^ 3) * (b3 * z ^ 3) + (a4 * z ^ 4) * (b2 * z ^ 2)) := by
  linear_combination -(3 * z * (a2 * b4 + a3 * b3 + a4 * b2)) * hz5

private theorem frob_mul_aux2 {R : Type*} [CommRing R] (z : R) (hz5 : z ^ 5 = 1)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    (a0 * b2 + a1 * b1 + a2 * b0 + 3 * (a3 * b4 + a4 * b3)) * z ^ 2 =
    a0 * (b2 * z ^ 2) + (a1 * z) * (b1 * z) + (a2 * z ^ 2) * b0 +
      3 * ((a3 * z ^ 3) * (b4 * z ^ 4) + (a4 * z ^ 4) * (b3 * z ^ 3)) := by
  linear_combination -(3 * z ^ 2 * (a3 * b4 + a4 * b3)) * hz5

private theorem frob_mul_aux3 {R : Type*} [CommRing R] (z : R) (hz5 : z ^ 5 = 1)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 3 * (a4 * b4)) * z ^ 3 =
    a0 * (b3 * z ^ 3) + (a1 * z) * (b2 * z ^ 2) + (a2 * z ^ 2) * (b1 * z) +
      (a3 * z ^ 3) * b0 + 3 * ((a4 * z ^ 4) * (b4 * z ^ 4)) := by
  linear_combination -(3 * z ^ 3 * (a4 * b4)) * hz5

private theorem frob_mul_aux4 {R : Type*} [CommRing R] (z : R)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * z ^ 4 =
    a0 * (b4 * z ^ 4) + (a1 * z) * (b3 * z ^ 3) + (a2 * z ^ 2) * (b2 * z ^ 2) +
      (a3 * z ^ 3) * (b1 * z) + (a4 * z ^ 4) * b0 := by
  ring

/-- `frob1` as a ring endomorphism of `Fp5Model`. -/
def frob1Hom : Fp5Model →+* Fp5Model where
  toFun := frob1
  map_one' := by
    refine Fp5Model.ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [frob1, one_c0]
    · dsimp only [frob1, one_c1]; exact zero_mul zeta1
    · dsimp only [frob1, one_c2]; exact zero_mul zeta2
    · dsimp only [frob1, one_c3]; exact zero_mul zeta3
    · dsimp only [frob1, one_c4]; exact zero_mul zeta4
  map_mul' a b := by
    refine Fp5Model.ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [frob1]
      rw [mul_c0, mul_c0, zeta2_eq, zeta3_eq, zeta4_eq]
      exact frob_mul_aux0 zeta1 zeta1_pow_five a.c0 a.c1 a.c2 a.c3 a.c4 b.c0 b.c1 b.c2 b.c3 b.c4
    · dsimp only [frob1]
      rw [mul_c1, mul_c1, zeta2_eq, zeta3_eq, zeta4_eq]
      exact frob_mul_aux1 zeta1 zeta1_pow_five a.c0 a.c1 a.c2 a.c3 a.c4 b.c0 b.c1 b.c2 b.c3 b.c4
    · dsimp only [frob1]
      rw [mul_c2, mul_c2, zeta2_eq, zeta3_eq, zeta4_eq]
      exact frob_mul_aux2 zeta1 zeta1_pow_five a.c0 a.c1 a.c2 a.c3 a.c4 b.c0 b.c1 b.c2 b.c3 b.c4
    · dsimp only [frob1]
      rw [mul_c3, mul_c3, zeta2_eq, zeta3_eq, zeta4_eq]
      exact frob_mul_aux3 zeta1 zeta1_pow_five a.c0 a.c1 a.c2 a.c3 a.c4 b.c0 b.c1 b.c2 b.c3 b.c4
    · dsimp only [frob1]
      rw [mul_c4, mul_c4, zeta2_eq, zeta3_eq, zeta4_eq]
      exact frob_mul_aux4 zeta1 a.c0 a.c1 a.c2 a.c3 a.c4 b.c0 b.c1 b.c2 b.c3 b.c4
  map_zero' := by
    refine Fp5Model.ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [frob1, zero_c0]
    · dsimp only [frob1, zero_c1]; exact zero_mul zeta1
    · dsimp only [frob1, zero_c2]; exact zero_mul zeta2
    · dsimp only [frob1, zero_c3]; exact zero_mul zeta3
    · dsimp only [frob1, zero_c4]; exact zero_mul zeta4
  map_add' a b := by
    refine Fp5Model.ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [frob1]; rw [add_c0, add_c0]
    · dsimp only [frob1]; rw [add_c1, add_c1]; exact add_mul a.c1 b.c1 zeta1
    · dsimp only [frob1]; rw [add_c2, add_c2]; exact add_mul a.c2 b.c2 zeta2
    · dsimp only [frob1]; rw [add_c3, add_c3]; exact add_mul a.c3 b.c3 zeta3
    · dsimp only [frob1]; rw [add_c4, add_c4]; exact add_mul a.c4 b.c4 zeta4

@[simp] theorem frob1Hom_apply (a : Fp5Model) : frob1Hom a = frob1 a := rfl

private theorem zeta_mul_11 : zeta1 * zeta1 = zeta2 := by
  unfold zeta1 zeta2; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_12 : zeta1 * zeta2 = zeta3 := by
  unfold zeta1 zeta2 zeta3; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_13 : zeta1 * zeta3 = zeta4 := by
  unfold zeta1 zeta3 zeta4; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_14 : zeta1 * zeta4 = 1 := by
  unfold zeta1 zeta4; rw [← Nat.cast_mul, ← Nat.cast_one]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_22 : zeta2 * zeta2 = zeta4 := by
  unfold zeta2 zeta4; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_23 : zeta2 * zeta3 = 1 := by
  unfold zeta2 zeta3; rw [← Nat.cast_mul, ← Nat.cast_one]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_24 : zeta2 * zeta4 = zeta1 := by
  unfold zeta1 zeta2 zeta4; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_33 : zeta3 * zeta3 = zeta1 := by
  unfold zeta1 zeta3; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_34 : zeta3 * zeta4 = zeta2 := by
  unfold zeta2 zeta3 zeta4; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

private theorem zeta_mul_44 : zeta4 * zeta4 = zeta3 := by
  unfold zeta3 zeta4; rw [← Nat.cast_mul]
  exact zmod_eq_of_mod_eq (by unfold Goldilocks.order; decide)

theorem frob1_frob1 (a : Fp5Model) : frob1 (frob1 a) = frob2 a := by
  cases a
  unfold frob1 frob2
  rw [mul_assoc, zeta_mul_11, mul_assoc, zeta_mul_22, mul_assoc, zeta_mul_33, mul_assoc, zeta_mul_44]

theorem frob1_frob2 (a : Fp5Model) : frob1 (frob2 a) = frob3 a := by
  cases a
  unfold frob1 frob2 frob3
  rw [mul_assoc, mul_comm zeta2 zeta1, zeta_mul_12, mul_assoc, mul_comm zeta4 zeta2, zeta_mul_24,
    mul_assoc, zeta_mul_13, mul_assoc, zeta_mul_34]

theorem frob1_frob3 (a : Fp5Model) : frob1 (frob3 a) = frob4 a := by
  cases a
  unfold frob1 frob3 frob4
  rw [mul_assoc, mul_comm zeta3 zeta1, zeta_mul_13, mul_assoc, zeta_mul_12,
    mul_assoc, mul_comm zeta4 zeta3, zeta_mul_34, mul_assoc, zeta_mul_24]

theorem frob1_frob4 (a : Fp5Model) : frob1 (frob4 a) = a := by
  cases a
  unfold frob1 frob4
  rw [mul_assoc, mul_comm zeta4 zeta1, zeta_mul_14, mul_one,
    mul_assoc, mul_comm zeta3 zeta2, zeta_mul_23, mul_one,
    mul_assoc, zeta_mul_23, mul_one, mul_assoc, zeta_mul_14, mul_one]

theorem frob4_frob1 (a : Fp5Model) : frob4 (frob1 a) = a := by
  cases a
  unfold frob1 frob4
  rw [mul_assoc, zeta_mul_14, mul_one, mul_assoc, zeta_mul_23, mul_one,
    mul_assoc, mul_comm zeta3 zeta2, zeta_mul_23, mul_one,
    mul_assoc, mul_comm zeta4 zeta1, zeta_mul_14, mul_one]

/-- Galois adjugate `adj(a) = (σ_1 a * σ_2 a) * (σ_3 a * σ_4 a)`. -/
def adjugate (a : Fp5Model) : Fp5Model :=
  (frob1 a * frob2 a) * (frob3 a * frob4 a)

/-- Field norm `N(a) = (a * adjugate a).c0 ∈ GF(p)`. -/
def norm (a : Fp5Model) : GoldilocksField :=
  (a * a.adjugate).c0

-- Work with an arbitrary fixed point before substituting the five-factor
-- product. This keeps projections of the product out of kernel reduction.
private theorem fixed_embed (u : Fp5Model) (hfix : frob1 u = u) :
    u = embedHom u.c0 := by
  have hkill : ∀ (x z : GoldilocksField), x * z = x → z ≠ 1 → x = 0 := by
    intro x z hxz hz
    have h0 : x * (z - 1) = 0 := by rw [mul_sub, mul_one, hxz, sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hz)
  refine Fp5Model.ext ?_ ?_ ?_ ?_ ?_
  · simp only [embedHom_apply, embed_c0]
  · simp only [embedHom_apply, embed_c1]
    exact hkill u.c1 zeta1 (congrArg Fp5Model.c1 hfix) zeta1_ne_one
  · simp only [embedHom_apply, embed_c2]
    exact hkill u.c2 zeta2 (congrArg Fp5Model.c2 hfix) zeta2_ne_one
  · simp only [embedHom_apply, embed_c3]
    exact hkill u.c3 zeta3 (congrArg Fp5Model.c3 hfix) zeta3_ne_one
  · simp only [embedHom_apply, embed_c4]
    exact hkill u.c4 zeta4 (congrArg Fp5Model.c4 hfix) zeta4_ne_one

private theorem frob1_mul (x y : Fp5Model) :
    frob1 (x * y) = frob1 x * frob1 y :=
  map_mul frob1Hom x y

private theorem orbit_rotate {R : Type*} [CommMonoid R] (a b c d e : R) :
    b * ((c * d) * (e * a)) = a * ((b * c) * (d * e)) := by
  rw [← mul_assoc (c * d) e a, ← mul_assoc b _ a, mul_comm _ a]
  simp only [mul_assoc]

private theorem adjugate_fixed (a : Fp5Model) :
    frob1 (a * a.adjugate) = a * a.adjugate := by
  simp only [adjugate, frob1_mul, frob1_frob1, frob1_frob2, frob1_frob3, frob1_frob4]
  exact orbit_rotate a (frob1 a) (frob2 a) (frob3 a) (frob4 a)

/-- Fundamental norm identity: `a * adjugate a = embed (norm a)` identically. -/
theorem mul_adjugate (a : Fp5Model) : a * a.adjugate = embedHom a.norm :=
  fixed_embed (a * a.adjugate) (adjugate_fixed a)

/-! ## Irreducibility of `X^5 - C 3` over `ZMod Goldilocks.order` -/

/-- Squaring table `3^(2^k) mod p` for `k = 0, …, 63`, certified by `sqTable3_ok`. -/
private def sqTable3 : List ℕ :=
  [3, 9, 81, 6561, 43046721, 1853020188851841, 14989904921294933319, 15603345547385675601,
   11546913548084982662, 17617808610985773321, 119335054707477198, 3391110596555015753,
   8341483128410463827, 7744919080698191634, 17644052632992645646, 16430476626875540783,
   16308584925594871395, 15697639173754959365, 14629595880617159230, 5300729106779086337,
   8599371146948711838, 8521415655920431463, 5075615548788684479, 14578900155134581045,
   17141312059034455916, 13302363109304327076, 4259115528505668268, 5773917587496049531,
   13818282401382069190, 7245807187424229107, 8596503892943177111, 13040389672829193201,
   1643121187803021037, 12794375341713897157, 8539282534864688669, 3258521986171758224,
   6087320386064309230, 15378201730310878466, 6083934308333728057, 5334779904511280990,
   859631714223369651, 11163182328344879540, 15670612084550582593, 17391379882995225183,
   14447001327139599363, 10985859058719109242, 11323404062434317259, 15946673181848784781,
   6425090253001482840, 7290012521637838003, 11471195101391114379, 6225605497618822970,
   7850422027210640549, 10635983558531263043, 12465874452134707941, 1829891405076017399,
   4753453627489885159, 4261559542052889318, 14328976852558588658, 1240541394321779454,
   11706031195027422106, 18316770132979899918, 9850240176471407210, 13040389672829193201]

private theorem sqTable3_ok : checkSqTable Goldilocks.order 3 sqTable3 = true := rfl
private theorem sqTable3_len : sqTable3.length = 64 := rfl

private theorem pow3_div5_nat :
    mulByBits Goldilocks.order ((Goldilocks.order - 1) / 5) sqTable3 1 =
      1041288259238279555 := rfl

/-- `3 ^ ((p - 1) / 5) = ζ` in `GoldilocksField`. -/
theorem three_pow_div5 :
    (3 : GoldilocksField) ^ ((Goldilocks.order - 1) / 5) = zeta1 := by
  have h := mulByBits_spec Goldilocks.order sqTable3 3 ((Goldilocks.order - 1) / 5) 1
    sqTable3_ok (sqTable3_len ▸ (by unfold Goldilocks.order; decide))
  rw [pow3_div5_nat] at h
  simpa [zeta1] using h.symm

private theorem three_ne_zero : (3 : GoldilocksField) ≠ 0 := by
  intro h
  have hdvd : Goldilocks.order ∣ 3 := (ZMod.natCast_eq_zero_iff 3 Goldilocks.order).mp (by simpa using h)
  have hle : Goldilocks.order ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  unfold Goldilocks.order at hle
  omega

/-- `3` is not a 5th power in `GoldilocksField`. -/
theorem three_not_fifth_power (x : GoldilocksField) : x ^ 5 ≠ 3 := by
  intro hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hx
    exact three_ne_zero hx.symm
  have hfermat : x ^ (Goldilocks.order - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hdiv5 : 5 * ((Goldilocks.order - 1) / 5) = Goldilocks.order - 1 := by
    unfold Goldilocks.order; decide
  have h1 : (3 : GoldilocksField) ^ ((Goldilocks.order - 1) / 5) = 1 := by
    rw [← hx, ← pow_mul, hdiv5, hfermat]
  rw [three_pow_div5] at h1
  exact zeta1_ne_one h1

private theorem prod_five_linear {R : Type*} [CommRing R] (u v z : R)
    (hz : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) :
    (u - v) * (u - z * v) * (u - z ^ 2 * v) * (u - z ^ 3 * v) * (u - z ^ 4 * v) =
      u ^ 5 - v ^ 5 := by
  linear_combination
    (-u ^ 4 * v + (z + z ^ 3) * u ^ 3 * v ^ 2 - (z ^ 3 + z ^ 5) * u ^ 2 * v ^ 3 +
      z ^ 6 * u * v ^ 4 + (1 - z + z ^ 5 - z ^ 6) * v ^ 5) * hz

private theorem monic_prod_linear {L : Type*} [Field L] (s : List L) :
    (s.map (fun r => X - C r)).prod.Monic := by
  induction s with
  | nil => simp [Polynomial.monic_one]
  | cons r t ih =>
    simpa only [List.map_cons, List.prod_cons] using (Polynomial.monic_X_sub_C r).mul ih

private theorem natDegree_prod_linear {L : Type*} [Field L] (s : List L) :
    (s.map (fun r => X - C r)).prod.natDegree = s.length := by
  induction s with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (monic_prod_linear t).ne_zero,
      Polynomial.natDegree_X_sub_C, ih]
    omega

private theorem eval_zero_prod_linear_pow5 {L : Type*} [Field L] (c : L) (s : List L)
    (hs : ∀ r ∈ s, r ^ 5 = c) :
    ((s.map (fun r => X - C r)).prod.eval 0) ^ 5 = (-c) ^ s.length := by
  induction s with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, eval_mul, eval_sub, eval_X,
      eval_C, zero_sub, mul_pow]
    have hr : r ^ 5 = c := hs r (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x ^ 5 = c := fun x hx => hs x (List.mem_cons_of_mem r hx)
    rw [ih ht, show (-r) ^ 5 = -(r ^ 5) by ring, hr, pow_succ']

private theorem dvd_prod_linear {L : Type*} [Field L] :
    ∀ (l : List L) (p : Polynomial L), p.Monic →
      p ∣ (l.map (fun r => X - C r)).prod →
      ∃ s : List L, s.Sublist l ∧ p = (s.map (fun r => X - C r)).prod
  | [], p, hp, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    have hp1 : p = 1 := by
      have hdeg : p.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      have hlc : p.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg] using hp.leadingCoeff
      rw [hlc, C_1]
    exact ⟨[], List.Sublist.slnil, by simp [hp1]⟩
  | r :: t, p, hp, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    by_cases hr : p.eval r = 0
    · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq_monic : q.Monic := (Polynomial.monic_X_sub_C r).of_mul_monic_left (hq ▸ hp)
      obtain ⟨u, hu⟩ := hdvd
      rw [hq, mul_assoc] at hu
      have hq_dvd : q ∣ (t.map (fun r => X - C r)).prod :=
        ⟨u, mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) hu⟩
      obtain ⟨s', hs'_sub, hs'_eq⟩ := dvd_prod_linear t q hq_monic hq_dvd
      exact ⟨r :: s', List.Sublist.cons_cons r hs'_sub, by simp [hq, hs'_eq]⟩
    · obtain ⟨u, hu⟩ := hdvd
      have hu_eval : u.eval r = 0 := by
        have he := congrArg (Polynomial.eval r) hu
        simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hr
      obtain ⟨u', hu'⟩ := Polynomial.dvd_iff_isRoot.mpr hu_eval
      rw [hu', mul_left_comm] at hu
      have hp_dvd : p ∣ (t.map (fun r => X - C r)).prod :=
        ⟨u', mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) hu⟩
      obtain ⟨s', hs'_sub, hs'_eq⟩ := dvd_prod_linear t p hp hp_dvd
      exact ⟨s', List.Sublist.cons r hs'_sub, hs'_eq⟩

/-- **Irreducibility of `X^5 - C 3` over `ZMod Goldilocks.order`.** -/
theorem quinticBinomial_irreducible : Irreducible quinticBinomial := by
  have hnu : ¬ IsUnit quinticBinomial := by
    intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_quinticBinomial] at hd
    omega
  refine ⟨hnu, ?_⟩
  intro f g hfg
  have hf0 : f ≠ 0 := by rintro rfl; exact quinticBinomial_ne_zero (by simpa using hfg)
  have hg0 : g ≠ 0 := by rintro rfl; exact quinticBinomial_ne_zero (by simpa using hfg)
  have hdeg : f.natDegree + g.natDegree = 5 := by
    rw [← natDegree_mul hf0 hg0, ← hfg, natDegree_quinticBinomial]
  by_cases hf0d : f.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hf0, hf0d]; rfl)
  · by_cases hg0d : g.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, hg0d]; rfl)
    · exfalso
      -- Normalize `f` to a monic factor `f'` of `quinticBinomial` with `1 ≤ f'.natDegree ≤ 4`.
      set f' : Polynomial GoldilocksField := C f.leadingCoeff⁻¹ * f
      have hf'_monic : f'.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
        (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0))
      have hf'_deg : f'.natDegree = f.natDegree := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0))]
      have hf'_dvd : f' ∣ quinticBinomial := by
        refine ⟨C f.leadingCoeff * g, ?_⟩
        rw [hfg]
        simp only [f']
        have hlc : C f.leadingCoeff⁻¹ * C f.leadingCoeff = (1 : Polynomial GoldilocksField) := by
          rw [← C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0), C_1]
        linear_combination -(f * g) * hlc
      -- Adjoin a root `α` of an irreducible factor `q` of `quinticBinomial`.
      obtain ⟨q, hq_irr, hq_dvd⟩ :=
        WfDvdMonoid.exists_irreducible_factor hnu quinticBinomial_ne_zero
      have : Fact (Irreducible q) := ⟨hq_irr⟩
      let L := AdjoinRoot q
      let ι : GoldilocksField →+* L := AdjoinRoot.of q
      let α : L := AdjoinRoot.root q
      let z : L := ι zeta1
      have hα5 : α ^ 5 = ι 3 := by
        obtain ⟨k, hk⟩ := hq_dvd
        have h0 : quinticBinomial.eval₂ ι α = 0 := by
          rw [hk, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
        simp only [quinticBinomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
        exact sub_eq_zero.mp h0
      have hz5 : z ^ 5 = 1 := by
        show (ι zeta1) ^ 5 = 1
        rw [← map_pow, zeta1_pow_five, map_one]
      have hzsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
        show 1 + ι zeta1 + ι zeta1 ^ 2 + ι zeta1 ^ 3 + ι zeta1 ^ 4 = 0
        have : (1 : L) + ι zeta1 + ι zeta1 ^ 2 + ι zeta1 ^ 3 + ι zeta1 ^ 4 =
            ι (1 + zeta1 + zeta2 + zeta3 + zeta4) := by
          simp only [map_add, map_one, map_pow, zeta2_eq, zeta3_eq, zeta4_eq]
        rw [this, zeta_sum_eq_zero, map_zero]
      -- Factor `quinticBinomial.map ι` into 5 linear factors over `L`.
      set roots : List L := [α, z * α, z ^ 2 * α, z ^ 3 * α, z ^ 4 * α]
      have hsplit : quinticBinomial.map ι = (roots.map (fun r => X - C r)).prod := by
        have hczsum : (1 : Polynomial L) + C z + (C z) ^ 2 + (C z) ^ 3 + (C z) ^ 4 = 0 := by
          have : (1 : Polynomial L) + C z + (C z) ^ 2 + (C z) ^ 3 + (C z) ^ 4 =
              C (1 + z + z ^ 2 + z ^ 3 + z ^ 4) := by
            simp only [map_add, map_one, map_pow]
          rw [this, hzsum, map_zero]
        have hfac := prod_five_linear (X : Polynomial L) (C α) (C z) hczsum
        simp only [quinticBinomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, ← hα5, roots, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        rw [map_pow C α 5, ← hfac]
        simp only [map_mul, map_pow]
        ring
      have hfdvdL : f'.map ι ∣ (roots.map (fun r => X - C r)).prod := by
        rw [← hsplit]
        exact Polynomial.map_dvd ι hf'_dvd
      obtain ⟨s, hs_sub, hs_eq⟩ := dvd_prod_linear roots (f'.map ι) (hf'_monic.map ι) hfdvdL
      have hs_len : s.length = f.natDegree := by
        have h1 := congrArg Polynomial.natDegree hs_eq
        rw [natDegree_prod_linear, Polynomial.natDegree_map_eq_of_injective ι.injective, hf'_deg] at h1
        exact h1.symm
      have hs_pow5 : ∀ r ∈ s, r ^ 5 = ι 3 := by
        intro r hr
        have hmem := hs_sub.subset hr
        simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact hα5
        · rw [mul_pow, hz5, one_mul, hα5]
        · rw [mul_pow, ← pow_mul, mul_comm 2 5, pow_mul, hz5, one_pow, one_mul, hα5]
        · rw [mul_pow, ← pow_mul, mul_comm 3 5, pow_mul, hz5, one_pow, one_mul, hα5]
        · rw [mul_pow, ← pow_mul, mul_comm 4 5, pow_mul, hz5, one_pow, one_mul, hα5]
      have hevalL : (ι (f'.eval 0)) ^ 5 = (-ι 3) ^ s.length := by
        have h0 : (f'.map ι).eval 0 = ι (f'.eval 0) := by
          rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
        rw [← h0, hs_eq]
        exact eval_zero_prod_linear_pow5 (ι 3) s hs_pow5
      have heval : (f'.eval 0) ^ 5 = (-3 : GoldilocksField) ^ s.length := by
        apply ι.injective
        rw [map_pow, hevalL, map_pow, map_neg]
      set u : GoldilocksField := (-1) ^ s.length * f'.eval 0
      have hu : u ^ 5 = (3 : GoldilocksField) ^ s.length := by
        have hneg1 : ((-1 : GoldilocksField) ^ s.length) ^ 5 = (-1) ^ s.length := by
          rw [← pow_mul, mul_comm s.length 5, pow_mul]
          norm_num
        dsimp only [u]
        rw [mul_pow, heval, hneg1, ← mul_pow]
        norm_num
      have hd_lo : 1 ≤ s.length := by omega
      have hd_hi : s.length ≤ 4 := by omega
      interval_cases hlen : s.length
      · exact three_not_fifth_power u (by simpa [hlen] using hu)
      · refine three_not_fifth_power (u ^ 3 / 3) ?_
        have hu2 : u ^ 5 = 3 ^ 2 := by simpa [hlen] using hu
        rw [div_pow, ← pow_mul, show 3 * 5 = 5 * 3 by decide, pow_mul, hu2]
        field_simp [three_ne_zero]
      · refine three_not_fifth_power (u ^ 2 / 3) ?_
        have hu3 : u ^ 5 = 3 ^ 3 := by simpa [hlen] using hu
        rw [div_pow, ← pow_mul, show 2 * 5 = 5 * 2 by decide, pow_mul, hu3]
        field_simp [three_ne_zero]
      · refine three_not_fifth_power (3 / u) ?_
        have hu4 : u ^ 5 = 3 ^ 4 := by simpa [hlen] using hu
        have hu0 : u ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide)] at hu4
          exact pow_ne_zero 4 three_ne_zero hu4.symm
        rw [div_pow, hu4]
        field_simp [three_ne_zero]

/-! ## `Field Fp5Model` via `AdjoinRoot quinticBinomial` and Frobenius norm -/

private instance : Fact (Irreducible quinticBinomial) := ⟨quinticBinomial_irreducible⟩

private noncomputable def adjoinLift : AdjoinRoot quinticBinomial →+* Fp5Model :=
  AdjoinRoot.lift embedHom xElem (by
    simp only [quinticBinomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact xElem_pow5_sub_three)

private theorem adjoinLift_bijective : Function.Bijective adjoinLift := by
  refine ⟨adjoinLift.injective, fun a => ?_⟩
  refine ⟨AdjoinRoot.mk quinticBinomial
    (C a.c0 + C a.c1 * X + C a.c2 * X ^ 2 + C a.c3 * X ^ 3 + C a.c4 * X ^ 4), ?_⟩
  simp only [adjoinLift, AdjoinRoot.lift_mk, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    embedHom_apply, xElem_sq, xElem_cube, xElem_pow4]
  ext <;> simp [xElem, embed]

/-- Ring isomorphism `AdjoinRoot (X^5 - C 3) ≃+* Fp5Model`. -/
noncomputable def adjoinEquiv : AdjoinRoot quinticBinomial ≃+* Fp5Model :=
  RingEquiv.ofBijective adjoinLift adjoinLift_bijective

instance : IsDomain Fp5Model :=
  adjoinEquiv.symm.toMulEquiv.isDomain (AdjoinRoot quinticBinomial)

private theorem frob1_ne_zero {a : Fp5Model} (ha : a ≠ 0) : frob1 a ≠ 0 := by
  intro h
  have := congrArg frob4 h
  rw [frob4_frob1] at this
  exact ha (this.trans (by ext <;> simp [frob4]))

/-- Every nonzero element of `Fp5Model` has nonzero norm. -/
theorem norm_ne_zero_of_ne_zero {a : Fp5Model} (ha : a ≠ 0) : a.norm ≠ 0 := by
  intro hn
  have h0 : a * a.adjugate = 0 := by
    rw [mul_adjugate, hn, map_zero]
  have h1 : frob1 a ≠ 0 := frob1_ne_zero ha
  have h2 : frob2 a ≠ 0 := by rw [← frob1_frob1]; exact frob1_ne_zero h1
  have h3 : frob3 a ≠ 0 := by rw [← frob1_frob2]; exact frob1_ne_zero h2
  have h4 : frob4 a ≠ 0 := by rw [← frob1_frob3]; exact frob1_ne_zero h3
  have hprod : a * a.adjugate ≠ 0 := by
    unfold adjugate
    exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4))
  exact hprod h0

theorem norm_eq_zero_iff (a : Fp5Model) : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro hn
    by_contra ha
    exact norm_ne_zero_of_ne_zero ha hn
  · rintro rfl
    simp [norm]

/-- Exact Frobenius adjugate/norm inverse on `Fp5Model`, mapping `0` to `0`. -/
def inv (a : Fp5Model) : Fp5Model :=
  if a.norm = 0 then 0 else embedHom a.norm⁻¹ * a.adjugate

instance : Inv Fp5Model := ⟨inv⟩

noncomputable instance : Field Fp5Model where
  inv_zero := by change inv 0 = 0; simp [inv, norm]
  mul_inv_cancel a ha := by
    have hn : a.norm ≠ 0 := norm_ne_zero_of_ne_zero ha
    change a * inv a = 1
    unfold inv
    rw [ite_eq_right hn, mul_left_comm, mul_adjugate, ← map_mul, inv_mul_cancel₀ hn, map_one]
  zpow := fun n a => match n with
    | Int.ofNat k => a ^ k
    | Int.negSucc k => (a ^ (k + 1))⁻¹
  zpow_zero' a := pow_zero a
  zpow_succ' n a := pow_succ a n
  zpow_neg' _ _ := rfl
  nnqsmul := _
  qsmul := _

end Fp5Model

/-! ## Refinement `Refines GoldilocksExt5 Fp5Model` and `Exec.FieldModel` -/

namespace GoldilocksExt5

/-- Abstraction map from executable `GoldilocksExt5` to `Fp5Model`. -/
def toModel (a : GoldilocksExt5) : Fp5Model :=
  ⟨Goldilocks.toZMod a.c0, Goldilocks.toZMod a.c1, Goldilocks.toZMod a.c2,
   Goldilocks.toZMod a.c3, Goldilocks.toZMod a.c4⟩

private theorem goldilocks_toZMod_ofNat (n : ℕ) :
    Goldilocks.toZMod (Goldilocks.ofNat n) = (n : GoldilocksField) := by
  unfold Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64]
  have hlt : n % Goldilocks.order < 2 ^ 64 := by
    have h1 := Nat.mod_lt n (by unfold Goldilocks.order; decide : 0 < Goldilocks.order)
    have h2 : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
    omega
  have hto : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order := by
    show (n % Goldilocks.order) % 2 ^ 64 = n % Goldilocks.order
    exact Nat.mod_eq_of_lt hlt
  rw [hto, ZMod.natCast_mod]

private theorem toZMod_w : Goldilocks.toZMod GoldilocksExt5.w = 3 := by
  simpa [GoldilocksExt5.w] using goldilocks_toZMod_ofNat 3

private theorem toZMod_zeta1 : Goldilocks.toZMod GoldilocksExt5.zeta1 = Fp5Model.zeta1 :=
  goldilocks_toZMod_ofNat 1041288259238279555

private theorem toZMod_zeta2 : Goldilocks.toZMod GoldilocksExt5.zeta2 = Fp5Model.zeta2 :=
  goldilocks_toZMod_ofNat 15820824984080659046

private theorem toZMod_zeta3 : Goldilocks.toZMod GoldilocksExt5.zeta3 = Fp5Model.zeta3 :=
  goldilocks_toZMod_ofNat 211587555138949697

private theorem toZMod_zeta4 : Goldilocks.toZMod GoldilocksExt5.zeta4 = Fp5Model.zeta4 :=
  goldilocks_toZMod_ofNat 1373043270956696022

theorem toModel_zero : toModel (0 : GoldilocksExt5) = 0 := by
  ext <;> exact Goldilocks.toZMod_zero

theorem toModel_one : toModel (1 : GoldilocksExt5) = 1 := by
  ext
  · exact Goldilocks.toZMod_one
  · exact Goldilocks.toZMod_zero
  · exact Goldilocks.toZMod_zero
  · exact Goldilocks.toZMod_zero
  · exact Goldilocks.toZMod_zero

theorem toModel_add (a b : GoldilocksExt5) : toModel (a + b) = toModel a + toModel b := by
  ext <;> exact Goldilocks.toZMod_add _ _

theorem toModel_sub (a b : GoldilocksExt5) : toModel (a - b) = toModel a - toModel b := by
  ext <;> exact Goldilocks.toZMod_sub _ _

theorem toModel_neg (a : GoldilocksExt5) : toModel (-a) = -toModel a := by
  ext <;> exact Goldilocks.toZMod_neg _

private theorem goldilocks_toZMod_add (a b : Goldilocks) :
    Goldilocks.toZMod (a.add b) = Goldilocks.toZMod a + Goldilocks.toZMod b :=
  Goldilocks.toZMod_add a b

private theorem goldilocks_toZMod_mul (a b : Goldilocks) :
    Goldilocks.toZMod (a.mul b) = Goldilocks.toZMod a * Goldilocks.toZMod b :=
  Goldilocks.toZMod_mul a b

private theorem goldilocks_toZMod_inv (a : Goldilocks) :
    Goldilocks.toZMod a.inv = (Goldilocks.toZMod a)⁻¹ :=
  Goldilocks.toZMod_inv a

/-- Multiplication in `GoldilocksExt5` refines `Fp5Model` multiplication. -/
theorem toModel_mul (a b : GoldilocksExt5) : toModel (a * b) = toModel a * toModel b := by
  show toModel (GoldilocksExt5.mul a b) = toModel a * toModel b
  unfold GoldilocksExt5.mul toModel
  dsimp only
  ext <;>
    simp only [goldilocks_toZMod_add, goldilocks_toZMod_mul, toZMod_w,
      Fp5Model.mul_c0, Fp5Model.mul_c1, Fp5Model.mul_c2, Fp5Model.mul_c3, Fp5Model.mul_c4]

theorem toModel_frob1 (a : GoldilocksExt5) :
    toModel a.frob1 = (toModel a).frob1 := by
  unfold GoldilocksExt5.frob1 Fp5Model.frob1 toModel
  ext <;> simp only [goldilocks_toZMod_mul, toZMod_zeta1, toZMod_zeta2, toZMod_zeta3, toZMod_zeta4]

theorem toModel_frob2 (a : GoldilocksExt5) :
    toModel a.frob2 = (toModel a).frob2 := by
  unfold GoldilocksExt5.frob2 Fp5Model.frob2 toModel
  ext <;> simp only [goldilocks_toZMod_mul, toZMod_zeta1, toZMod_zeta2, toZMod_zeta3, toZMod_zeta4]

theorem toModel_frob3 (a : GoldilocksExt5) :
    toModel a.frob3 = (toModel a).frob3 := by
  unfold GoldilocksExt5.frob3 Fp5Model.frob3 toModel
  ext <;> simp only [goldilocks_toZMod_mul, toZMod_zeta1, toZMod_zeta2, toZMod_zeta3, toZMod_zeta4]

theorem toModel_frob4 (a : GoldilocksExt5) :
    toModel a.frob4 = (toModel a).frob4 := by
  unfold GoldilocksExt5.frob4 Fp5Model.frob4 toModel
  ext <;> simp only [goldilocks_toZMod_mul, toZMod_zeta1, toZMod_zeta2, toZMod_zeta3, toZMod_zeta4]

theorem toModel_adjugate (a : GoldilocksExt5) :
    toModel a.adjugate = (toModel a).adjugate := by
  unfold GoldilocksExt5.adjugate Fp5Model.adjugate
  change toModel ((a.frob1 * a.frob2) * (a.frob3 * a.frob4)) = _
  rw [toModel_mul, toModel_mul, toModel_mul, toModel_frob1, toModel_frob2, toModel_frob3,
    toModel_frob4]

theorem toModel_norm (a : GoldilocksExt5) :
    Goldilocks.toZMod a.norm = (toModel a).norm := by
  unfold GoldilocksExt5.norm Fp5Model.norm
  have hmul : toModel (a.mul a.adjugate) = toModel a * (toModel a).adjugate := by
    change toModel (a * a.adjugate) = _
    rw [toModel_mul, toModel_adjugate]
  have hc0 := congrArg Fp5Model.c0 hmul
  exact hc0

/-- Exact Frobenius adjugate/norm inversion in `GoldilocksExt5` refines `Fp5Model.inv`. -/
theorem toModel_inv (a : GoldilocksExt5) : toModel a⁻¹ = (toModel a)⁻¹ := by
  show toModel (GoldilocksExt5.inv a) = Fp5Model.inv (toModel a)
  unfold GoldilocksExt5.inv GoldilocksExt5.inv? Fp5Model.inv
  dsimp only
  set adj := a.adjugate
  set n := (a.mul adj).c0
  have hn_eq : Goldilocks.toZMod n = (toModel a).norm := toModel_norm a
  have hbeq : (n == Goldilocks.zero) = true ↔ (toModel a).norm = 0 := by
    have hz : Goldilocks.zero.toZMod = 0 := Goldilocks.toZMod_zero
    rw [Goldilocks.beq_iff_toZMod, hn_eq, hz]
  by_cases h0 : (toModel a).norm = 0
  · rw [ite_eq_left (hbeq.mpr h0), ite_eq_left h0, Option.getD_none]
    exact toModel_zero
  · have hfalse : ¬ (n == Goldilocks.zero) = true := mt hbeq.mp h0
    rw [ite_eq_right hfalse, ite_eq_right h0, Option.getD_some]
    have hadj : toModel adj = (toModel a).adjugate := toModel_adjugate a
    have hc0 : Goldilocks.toZMod adj.c0 = (toModel a).adjugate.c0 := by rw [← hadj]; rfl
    have hc1 : Goldilocks.toZMod adj.c1 = (toModel a).adjugate.c1 := by rw [← hadj]; rfl
    have hc2 : Goldilocks.toZMod adj.c2 = (toModel a).adjugate.c2 := by rw [← hadj]; rfl
    have hc3 : Goldilocks.toZMod adj.c3 = (toModel a).adjugate.c3 := by rw [← hadj]; rfl
    have hc4 : Goldilocks.toZMod adj.c4 = (toModel a).adjugate.c4 := by rw [← hadj]; rfl
    have hinvN : Goldilocks.toZMod n.inv = (toModel a).norm⁻¹ := by
      rw [goldilocks_toZMod_inv, hn_eq]
    ext
    · simp only [toModel, goldilocks_toZMod_mul, hc0, hinvN, Fp5Model.mul_c0,
        Fp5Model.embedHom_apply, Fp5Model.embed_c0, Fp5Model.embed_c1, Fp5Model.embed_c2,
        Fp5Model.embed_c3, Fp5Model.embed_c4]
      ring
    · simp only [toModel, goldilocks_toZMod_mul, hc1, hinvN, Fp5Model.mul_c1,
        Fp5Model.embedHom_apply, Fp5Model.embed_c0, Fp5Model.embed_c1, Fp5Model.embed_c2,
        Fp5Model.embed_c3, Fp5Model.embed_c4]
      ring
    · simp only [toModel, goldilocks_toZMod_mul, hc2, hinvN, Fp5Model.mul_c2,
        Fp5Model.embedHom_apply, Fp5Model.embed_c0, Fp5Model.embed_c1, Fp5Model.embed_c2,
        Fp5Model.embed_c3, Fp5Model.embed_c4]
      ring
    · simp only [toModel, goldilocks_toZMod_mul, hc3, hinvN, Fp5Model.mul_c3,
        Fp5Model.embedHom_apply, Fp5Model.embed_c0, Fp5Model.embed_c1, Fp5Model.embed_c2,
        Fp5Model.embed_c3, Fp5Model.embed_c4]
      ring
    · simp only [toModel, goldilocks_toZMod_mul, hc4, hinvN, Fp5Model.mul_c4,
        Fp5Model.embedHom_apply, Fp5Model.embed_c0, Fp5Model.embed_c1, Fp5Model.embed_c2,
        Fp5Model.embed_c3, Fp5Model.embed_c4]
      ring

theorem beq_iff_toModel (a b : GoldilocksExt5) :
    (a == b) = true ↔ toModel a = toModel b := by
  change decide (a = b) = true ↔ toModel a = toModel b
  rw [decide_eq_true_eq]
  constructor
  · intro h; rw [h]
  · intro h
    cases a with | mk a0 a1 a2 a3 a4 =>
    cases b with | mk b0 b1 b2 b3 b4 =>
    have h0 := (Goldilocks.beq_iff_toZMod a0 b0).mpr (congrArg Fp5Model.c0 h)
    have h1 := (Goldilocks.beq_iff_toZMod a1 b1).mpr (congrArg Fp5Model.c1 h)
    have h2 := (Goldilocks.beq_iff_toZMod a2 b2).mpr (congrArg Fp5Model.c2 h)
    have h3 := (Goldilocks.beq_iff_toZMod a3 b3).mpr (congrArg Fp5Model.c3 h)
    have h4 := (Goldilocks.beq_iff_toZMod a4 b4).mpr (congrArg Fp5Model.c4 h)
    change decide (a0 = b0) = true at h0
    change decide (a1 = b1) = true at h1
    change decide (a2 = b2) = true at h2
    change decide (a3 = b3) = true at h3
    change decide (a4 = b4) = true at h4
    rw [decide_eq_true_eq] at h0 h1 h2 h3 h4
    subst h0; subst h1; subst h2; subst h3; subst h4
    rfl

end GoldilocksExt5

/-- **Refinement of executable `GoldilocksExt5` to `Fp5Model`.** -/
def goldilocksExt5_refines : Refines GoldilocksExt5 Fp5Model where
  toModel := GoldilocksExt5.toModel
  map_zero := GoldilocksExt5.toModel_zero
  map_one := GoldilocksExt5.toModel_one
  map_add := GoldilocksExt5.toModel_add
  map_sub := GoldilocksExt5.toModel_sub
  map_mul := GoldilocksExt5.toModel_mul
  map_neg := GoldilocksExt5.toModel_neg
  map_inv := GoldilocksExt5.toModel_inv
  beq_iff := GoldilocksExt5.beq_iff_toModel

/-- Refinement of executable `Goldilocks` into the base subfield of `Fp5Model`. -/
def goldilocksBase_refines_fp5 : Refines Goldilocks Fp5Model where
  toModel a := Fp5Model.embedHom (Goldilocks.toZMod a)
  map_zero := by rw [Goldilocks.toZMod_zero, map_zero]
  map_one := by rw [Goldilocks.toZMod_one, map_one]
  map_add a b := by rw [Goldilocks.toZMod_add, map_add]
  map_sub a b := by rw [Goldilocks.toZMod_sub, map_sub]
  map_mul a b := by rw [Goldilocks.toZMod_mul, map_mul]
  map_neg a := by rw [Goldilocks.toZMod_neg, map_neg]
  map_inv a := by rw [Goldilocks.toZMod_inv, map_inv₀]
  beq_iff a b := by
    rw [Goldilocks.beq_iff_toZMod]
    exact Fp5Model.embedHom_injective.eq_iff.symm

private def zmodToGoldilocks5 (x : GoldilocksField) : Goldilocks :=
  ⟨x.val.toUInt64, by
    have hx : x.val < Goldilocks.order := x.val_lt
    have hp_lt : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
    have hto : x.val.toUInt64.toNat = x.val := by
      show x.val % 2 ^ 64 = x.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.lt_iff_toNat_lt, hto]
    exact hx⟩

private theorem toZMod_zmodToGoldilocks5 (x : GoldilocksField) :
    Goldilocks.toZMod (zmodToGoldilocks5 x) = x := by
  unfold Goldilocks.toZMod zmodToGoldilocks5
  dsimp only
  have hx : x.val < Goldilocks.order := x.val_lt
  have hp_lt : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
  have hto : x.val.toUInt64.toNat = x.val := by
    show x.val % 2 ^ 64 = x.val
    exact Nat.mod_eq_of_lt (by omega)
  rw [hto, ZMod.natCast_zmod_val]

/-- **Complete `Exec.FieldModel` for `Goldilocks` and `GoldilocksExt5` over `Fp5Model`.** -/
def goldilocksExt5_fieldModel : Exec.FieldModel Goldilocks GoldilocksExt5 Fp5Model where
  base := goldilocksBase_refines_fp5
  ext := goldilocksExt5_refines
  embed a := by
    change GoldilocksExt5.toModel
        ⟨a, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ =
      Fp5Model.embedHom (Goldilocks.toZMod a)
    ext
    · rfl
    · exact Goldilocks.toZMod_zero
    · exact Goldilocks.toZMod_zero
    · exact Goldilocks.toZMod_zero
    · exact Goldilocks.toZMod_zero
  surj y :=
    ⟨⟨zmodToGoldilocks5 y.c0, zmodToGoldilocks5 y.c1, zmodToGoldilocks5 y.c2,
      zmodToGoldilocks5 y.c3, zmodToGoldilocks5 y.c4⟩, by
      ext <;> exact toZMod_zmodToGoldilocks5 _⟩
  leafWidth := 5
  leafEnc y :=
    #[Fp5Model.embed y.c0, Fp5Model.embed y.c1, Fp5Model.embed y.c2,
      Fp5Model.embed y.c3, Fp5Model.embed y.c4]
  leafDec a :=
    a.getD 0 0 + a.getD 1 0 * Fp5Model.xElem +
      a.getD 2 0 * (Fp5Model.xElem * Fp5Model.xElem) +
      a.getD 3 0 * (Fp5Model.xElem * Fp5Model.xElem * Fp5Model.xElem) +
      a.getD 4 0 * (Fp5Model.xElem * Fp5Model.xElem * Fp5Model.xElem * Fp5Model.xElem)
  leafEnc_size _ := rfl
  leafDec_enc y := by
    change Fp5Model.embed y.c0 + Fp5Model.embed y.c1 * Fp5Model.xElem +
        Fp5Model.embed y.c2 * (Fp5Model.xElem * Fp5Model.xElem) +
        Fp5Model.embed y.c3 * (Fp5Model.xElem * Fp5Model.xElem * Fp5Model.xElem) +
        Fp5Model.embed y.c4 * (Fp5Model.xElem * Fp5Model.xElem * Fp5Model.xElem * Fp5Model.xElem) = y
    ext <;> simp [Fp5Model.embed, Fp5Model.xElem]
  leafDec_empty := by simp
  leafEnc_ext e := by
    simp only [ExtensionOps.toBasis, GoldilocksExt5.toBasis, List.map_toArray, List.map_cons,
      List.map_nil]
    rfl

/-- **Complete `Exec.WellFormed` for `Goldilocks` / `GoldilocksExt5` on every
shape whose first domain has log-size `≤ 32`.** -/
theorem goldilocksExt5_wellFormed (params : FriParams) (shape : Fri.ClaimShape)
    (hlog : Fri.logMaxHeight params.logBlowup shape ≤ 32) :
    Exec.WellFormed goldilocksExt5_fieldModel params shape where
  prim :=
    (goldilocks_twoAdicGenerator_isPrimitiveRoot _ hlog).map_of_injective
      Fp5Model.embedHom_injective
  shift_ne := fun h => by
    change Fp5Model.embedHom Goldilocks.generator.toZMod = 0 at h
    exact goldilocks_cosetShift_ne_zero
      (Fp5Model.embedHom_injective (h.trans (map_zero Fp5Model.embedHom).symm))

/-! ## Unconditional executable verifier soundness over `Goldilocks` / `GoldilocksExt5` -/

namespace Exec

open Oracle OracleComp Fri
open PcsRbr (ClaimsFail)

/-- **Unconditional soundness of `Fri.verify` over Goldilocks quintic binomial
`Fp5` (`X^5 - 3`, `|K| = p^5 ≈ 2^320`), up to the unique-decoding radius.** -/
theorem goldilocksExt5_soundness_uniqueDecoding {D : Type} [DecidableEq D] [Inhabited D]
    [Fintype D] (params : FriParams) (shape : ClaimShape)
    (hlog : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ params.logBlowup ≤ 1) {εmax : ℝ}
    (hα : ((claimRefs params.logBlowup shape).length : ℝ) *
        ((1 + δ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) /
        ((Goldilocks.order : ℝ) ^ 5) ≤ εmax)
    (hβ : ((1 + δ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) /
        ((Goldilocks.order : ℝ) ^ 5) / 2 ^ params.commitPowBits ≤ εmax)
    (hq : (1 - δ) ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) {A : Type*}
    {adv : OracleComp (Exec.OracleAnswer (D := D) goldilocksExt5_fieldModel params shape
      (goldilocksExt5_wellFormed params shape hlog)) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → Exec.Attempt Goldilocks GoldilocksExt5 D) :
    prob (fun res l =>
        (∃ f : ∀ x, Exec.OracleAnswer (D := D) goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog) x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            Exec.accepts goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog) f (attempt res.1) = true) ∧
        ClaimsFail (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).ldt
          (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).shift
          (1 - δ)
          ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).claims
            (Exec.view goldilocksExt5_fieldModel params shape
              (firstMessage (attempt res.1).commitments
                (attempt res.1).points (attempt res.1).values))
            (committedRow l)))
      (Exec.experiment goldilocksExt5_fieldModel params shape
        (goldilocksExt5_wellFormed params shape hlog) adv attempt) [] ≤
      (Q + ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds + 2) +
          (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).verifierQueries) * εmax +
        ((max ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).batches +
          (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds) 3 + 3 : ℕ) : ℝ) *
          (Q + ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds + 2) +
            (Exec.modelParams goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog)).verifierQueries) ^ 2 /
          (4 * Fintype.card D) := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]
    push_cast
    rfl
  exact Cryptix.CertiFRI.Exec.soundness_uniqueDecoding goldilocksExt5_fieldModel params shape
    (goldilocksExt5_wellFormed params shape hlog) hheight hδ hrate
    (by rwa [hcard]) (by rwa [hcard]) hq hadv attempt

/-- **Knowledge soundness of `Fri.verify` over Goldilocks quintic binomial `Fp5`.** -/
theorem goldilocksExt5_knowledge_soundness {D : Type} [DecidableEq D] [Inhabited D]
    [Fintype D] (params : FriParams) (shape : ClaimShape)
    (hlog : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ params.logBlowup ≤ 1)
    (hmargin : ∀ j ≤ numRounds params shape,
      (Exec.modelParams goldilocksExt5_fieldModel params shape
        (goldilocksExt5_wellFormed params shape hlog)).numClaims j ≠ 0 →
      2 * δ + (1 / 2) ^ params.logBlowup +
        3 / 2 ^ (logMaxHeight params.logBlowup shape - j) ≤ 1)
    {εmax : ℝ}
    (hα : ((claimRefs params.logBlowup shape).length : ℝ) *
        ((1 + δ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) /
        ((Goldilocks.order : ℝ) ^ 5) ≤ εmax)
    (hβ : ((1 + δ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) /
        ((Goldilocks.order : ℝ) ^ 5) / 2 ^ params.commitPowBits ≤ εmax)
    (hq : (1 - δ) ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) {A : Type*}
    {adv : OracleComp (Exec.OracleAnswer (D := D) goldilocksExt5_fieldModel params shape
      (goldilocksExt5_wellFormed params shape hlog)) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → Exec.Attempt Goldilocks GoldilocksExt5 D) :
    prob (fun res l =>
        (∃ f : ∀ x, Exec.OracleAnswer (D := D) goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog) x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            Exec.accepts goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog) f (attempt res.1) = true) ∧
        ∃ c ∈ claimRefs params.logBlowup shape,
          (Exec.extractColumn goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog) (1 - δ)
              (attempt res.1).commitments l c).eval
              (goldilocksExt5_fieldModel.ext.toModel ((attempt res.1).points.getD c.pointIdx 0)) ≠
            goldilocksExt5_fieldModel.ext.toModel ((attempt res.1).values.getD c.valueIdx 0))
      (Exec.experiment goldilocksExt5_fieldModel params shape
        (goldilocksExt5_wellFormed params shape hlog) adv attempt) [] ≤
      (Q + ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds + 2) +
          (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).verifierQueries) * εmax +
        ((max ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).batches +
          (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds) 3 + 3 : ℕ) : ℝ) *
          (Q + ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds + 2) +
            (Exec.modelParams goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog)).verifierQueries) ^ 2 /
          (4 * Fintype.card D) := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]
    push_cast
    rfl
  exact Cryptix.CertiFRI.Exec.knowledge_soundness_of_rate goldilocksExt5_fieldModel params shape
    (goldilocksExt5_wellFormed params shape hlog) hheight hδ hrate hmargin
    (by rwa [hcard]) (by rwa [hcard]) hq hadv attempt

/-- **Binding of the commitment scheme over Goldilocks quintic binomial `Fp5`.** -/
theorem goldilocksExt5_binding {D : Type} [DecidableEq D] [Inhabited D]
    [Fintype D] (params : FriParams) (shape : ClaimShape)
    (hlog : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ params.logBlowup ≤ 1)
    (hmargin : ∀ j ≤ numRounds params shape,
      (Exec.modelParams goldilocksExt5_fieldModel params shape
        (goldilocksExt5_wellFormed params shape hlog)).numClaims j ≠ 0 →
      2 * δ + (1 / 2) ^ params.logBlowup +
        3 / 2 ^ (logMaxHeight params.logBlowup shape - j) ≤ 1)
    {εmax : ℝ}
    (hα : ((claimRefs params.logBlowup shape).length : ℝ) *
        ((1 + δ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) /
        ((Goldilocks.order : ℝ) ^ 5) ≤ εmax)
    (hβ : ((1 + δ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) /
        ((Goldilocks.order : ℝ) ^ 5) / 2 ^ params.commitPowBits ≤ εmax)
    (hq : (1 - δ) ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) {A : Type*}
    {adv : OracleComp (Exec.OracleAnswer (D := D) goldilocksExt5_fieldModel params shape
      (goldilocksExt5_wellFormed params shape hlog)) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt₁ attempt₂ : A → Exec.Attempt Goldilocks GoldilocksExt5 D) :
    prob (fun res l =>
        Exec.Accepted goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog) (attempt₁ res.1) l ∧
          Exec.Accepted goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog) (attempt₂ res.1) l ∧
          Exec.Conflict goldilocksExt5_fieldModel params shape (attempt₁ res.1) (attempt₂ res.1))
      (Exec.experiment₂ goldilocksExt5_fieldModel params shape
        (goldilocksExt5_wellFormed params shape hlog) adv attempt₁ attempt₂) [] ≤
      2 * ((Q + 2 * (((Exec.modelParams goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog)).rounds + 2) +
            (Exec.modelParams goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog)).verifierQueries)) * εmax +
        ((max ((Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).batches +
          (Exec.modelParams goldilocksExt5_fieldModel params shape
            (goldilocksExt5_wellFormed params shape hlog)).rounds) 3 + 3 : ℕ) : ℝ) *
          (Q + 2 * (((Exec.modelParams goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog)).rounds + 2) +
            (Exec.modelParams goldilocksExt5_fieldModel params shape
              (goldilocksExt5_wellFormed params shape hlog)).verifierQueries)) ^ 2 /
          (4 * Fintype.card D)) := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]
    push_cast
    rfl
  exact Cryptix.CertiFRI.Exec.binding_of_rate goldilocksExt5_fieldModel params shape
    (goldilocksExt5_wellFormed params shape hlog) hheight hδ hrate hmargin
    (by rwa [hcard]) (by rwa [hcard]) hq hadv attempt₁ attempt₂

end Exec

end Cryptix.CertiFRI.P3
