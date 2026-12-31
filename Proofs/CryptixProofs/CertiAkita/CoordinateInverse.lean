import CryptixProofs.CertiAkita.CoordinatePower

/-!
# Correctness of executable inversion on the challenge support

The fourth Frobenius equality gives a one-sided identity after
multiplying by the difference once more. The integer determinant
argument cancels this final factor on the checked coefficient range.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Polynomial Matrix Fp128 Fp128.Coordinate

theorem unit_value : represent (Poly.one : Poly q 64) = 1 := by
  rw [represent,encode,Finset.sum_eq_single 0]
  · rw [Fin.val_zero,pow_zero,mul_one]
    change quotient (C (1:K)) = 1
    rw [map_one,map_one]
  · intro i _ ne
    have z : vec (Poly.one : Poly q 64) i = 0 := by
      unfold vec Poly.one Poly.mono
      rw [ite_eq_right (fun e : i.val = 0 => ne (Fin.ext e))]
      rfl
    rw [z,map_zero,zero_mul]
  · simp

theorem power_value (x : Coordinate.Word) (n : ℕ) :
    represent (Coordinate.power x n).get = represent x.get ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [Coordinate.power,pow_zero,unit_get,unit_value]
    | succ n =>
      have step := ih ((n+1)/2) (by omega)
      rw [Coordinate.power]
      dsimp only
      split
      · next even =>
        rw [product_get,represent_mul,step,←pow_add]
        congr 1
        omega
      · next odd =>
        rw [product_get,represent_mul,product_get,represent_mul,step,←pow_add,←pow_succ]
        congr 1
        omega

theorem extra (x : Coordinate.Word) :
    Poly.mul x.get (Poly.mul (inverse x).get x.get) = x.get := by
  apply faithful
  rw [represent_mul,represent_mul,inverse,power_value,←pow_succ,←pow_succ',
    show exponent + 1 + 1 = q^4 by decide +kernel,fixed]

theorem vec_sub (a b : Coordinate.Word) : vec (sub a b).get = vec a.get - vec b.get := by
  funext i
  rw [vec,sub_get]
  rfl

theorem invert {a b : Coordinate.Word}
    (ha : Sparse.Valid a) (hb : Sparse.Valid b) (ne : a ≠ b) :
    Poly.mul (inverse (sub a b)).get (sub a b).get = Poly.one := by
  let u := sub a b
  let y := Poly.mul (inverse u).get u.get
  have eq : shift (residue (diff a b)) *ᵥ (vec y - vec Poly.one) = 0 := by
    rw [image ha hb,←vec_sub,Matrix.mulVec_sub,←mul,←mul,Poly.mul_one]
    exact sub_eq_zero.mpr (congrArg vec (extra u))
  exact vec_injective (sub_eq_zero.mp (cancel (nonzero ha hb ne) (small ha hb) eq))

theorem invert_embedded {a b : Coordinate.Word}
    (ha : Sparse.Valid a) (hb : Sparse.Valid b) (ne : a ≠ b) :
    Poly.mul (Poly.embed 8 (inverse (sub a b)).get) (Poly.embed 8 (sub a b).get) =
      Poly.one := by
  rw [←Poly.embed_mul (by decide : 0 < 8),invert ha hb ne,Poly.embed_one (by decide)]

end Cryptix.CertiAkita.Separation
