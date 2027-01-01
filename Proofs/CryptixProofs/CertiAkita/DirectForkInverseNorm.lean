import CryptixProofs.CertiAkita.DirectForkInverseRing

/-!
# Correctness of recursive inversion for cancellable ring inputs

The reflected factor preserves cancellation. Their product is
fixed by reflection and is therefore the expansion of its even
part. Cancellation descends through that expansion. The recursion
ends with ordinary base-field inversion at dimension one.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Norm

open QuadField (p F K L scalar)
variable {n : ℕ}

def Regular (x : Poly p n) : Prop :=
  ∀ z : Poly p n, Poly.mul x z = (fun _ => 0) → z = (fun _ => 0)

private theorem no_fixed_minus {a : F} (same : -a = a) : a = 0 := by
  have h := congrArg scalar same
  rw [QuadField.scalar_neg] at h
  have eq : (2 : K) * scalar a = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h
  apply QuadField.scalar_injective
  rw [QuadField.scalar_zero]
  exact (mul_eq_zero.mp eq).resolve_left (by decide +kernel)

theorem expand_even (x : Poly p (n*2)) (fixed : reflect x = x) :
    expand (evenPart x) = x := by
  funext j
  by_cases lo : j.val%2 = 0
  · rw [expand,ite_eq_left lo,evenPart]
    exact congrArg x (Fin.ext (by dsimp only;omega))
  · have eq := congrFun fixed j
    rw [reflect,ite_eq_right lo] at eq
    rw [expand,ite_eq_right lo,no_fixed_minus eq]

theorem expand_norm (x : Poly p (n*2)) :
    expand (norm x) = Poly.mul x (reflect x) := by
  rw [norm,QuadProduct.multiply_eq,Poly.mul_comm]
  apply expand_even
  rw [reflect_mul,reflect_reflect,Poly.mul_comm]

theorem Regular.reflect_regular {x : Poly p (n*2)} (ok : Regular x) : Regular (reflect x) := by
  intro z zero
  have eq := congrArg reflect zero
  rw [reflect_mul,reflect_reflect,reflect_zero] at eq
  rw [← reflect_reflect z,ok _ eq,reflect_zero]

theorem Regular.norm_regular {x : Poly p (n*2)} (ok : Regular x) : Regular (norm x) := by
  intro z zero
  have eq := congrArg expand zero
  rw [expand_mul,expand_norm,expand_zero,Poly.mul_assoc] at eq
  apply expand_injective
  rw [expand_zero]
  exact ok.reflect_regular _ (ok _ eq)

private theorem invert_scalar {a : F} (live : a ≠ 0) : a * a^(p-2) = 1 := by
  have ne : scalar a ≠ 0 := fun eq => live (QuadField.scalar_injective eq)
  apply QuadField.scalar_injective
  rw [QuadField.scalar_mul,QuadField.scalar_one]
  change scalar a * (scalar a)^(p-2) = 1
  rw [← pow_succ',show p-2+1 = p-1 by decide]
  exact ZMod.pow_card_sub_one_eq_one ne

private theorem scalar_product (x y : Poly p 1) (eq : x 0 * y 0 = 1) :
    Poly.mul x y = Poly.one := by
  have mono (v : Poly p 1) : v = Poly.mono 0 (v 0) := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [mono x,mono y,Poly.mul_mono (by decide) (by decide),ite_eq_left (by decide),eq]
  rfl

private theorem scalar_case (x : Poly p 1) (ok : Regular x) :
    Poly.mul x (candidate 0 x).get = Poly.one := by
  have ne : x 0 ≠ 0 := by
    intro zero
    have vanish : x = fun _ => 0 := by
      funext i
      rw [Subsingleton.elim i 0,zero]
    have eq := ok Poly.one ((Poly.mul_one x).trans vanish)
    exact (by decide +kernel : (1 : F) ≠ 0) (congrFun eq 0)
  apply scalar_product
  rw [candidate,QuadProduct.get_vector]
  exact invert_scalar ne

private theorem reassemble (x : Poly p (n*2)) (y : Poly p n)
    (prev : Poly.mul (norm x) y = Poly.one) :
    Poly.mul x (QuadProduct.multiply (reflect x) (expand y)).get = Poly.one := by
  rw [QuadProduct.multiply_eq,Poly.mul_comm _ (reflect x),← Poly.mul_assoc,
    ← expand_norm,← expand_mul,prev,expand_one]

theorem candidate_product (k : ℕ) (x : Poly p (2^k)) (ok : Regular x) :
    Poly.mul x (candidate k x).get = Poly.one := by
  induction k with
  | zero => exact scalar_case x ok
  | succ k ih =>
    have prev := ih _ (Regular.norm_regular (n:=2^k) ok)
    rw [candidate]
    exact reassemble (n:=2^k) x _ prev

end Cryptix.CertiAkita.Direct.Fork.Norm
