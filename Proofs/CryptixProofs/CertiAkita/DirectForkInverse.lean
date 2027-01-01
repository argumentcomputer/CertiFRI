import CryptixProofs.CertiAkita.DirectForkInverseNorm
import CryptixProofs.CertiAkita.QuadShellCancel

/-!
# Total checked inversion of distinct valid shell differences

Cancellation on the 256-dimensional carrier is already proved for
distinct valid challenges. Applying that result to the embedded
base-field product supplies the exact precondition of the norm
recursion. The executable check is both necessary and sufficient
for the returned value to be the multiplicative inverse.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F K L scalar)
open QuadShell (Challenge Valid)
open QuadProduct (lift multiply)
open QuadPartial (liftCarrier)
open QuadTrace (convolution)

private theorem carrier_product (x y : Poly p 256) :
    liftCarrier (lift (Poly.mul x y)) = convolution (liftCarrier (lift x)) (liftCarrier (lift y)) := by
  rw [Poly.mul_comm,QuadProduct.mul_convolution]
  funext j
  have eq := QuadPartial.weighted_convolution (lift x) (lift y) 1 j
  simp only [one_mul] at eq
  exact eq

theorem delta_regular {c d : Challenge} (hc : Valid c) (hd : Valid d) (ne : c ≠ d) :
    Norm.Regular (delta c d) := by
  intro z zero
  have add : Poly.add (delta c d) d.get = c.get := by
    funext i
    apply QuadField.scalar_injective
    rw [Poly.add,delta,QuadField.scalar_add,QuadField.scalar_sub,sub_add_cancel]
  have same : Poly.mul c.get z = Poly.mul d.get z := by
    rw [← add,Poly.add_mul,zero]
    funext k
    rw [Poly.add,Fin.zero_add]
  have embedded : liftCarrier (lift z) = 0 := by
    apply QuadShell.cancel hc hd ne
    rw [← carrier_product,← carrier_product,same]
  funext i
  apply QuadField.scalar_injective
  apply (algebraMap K L).injective
  rw [QuadField.scalar_zero,map_zero]
  exact congrFun embedded i

private theorem vector_one {n : ℕ} {x : Poly p n} {k : Vector F n}
    (ok : Poly.mul x k.get = Poly.one) :
    multiply k.get x = Vector.ofFn (unitPoly n) := by
  have point := (QuadProduct.multiply_eq k.get x).trans ok
  apply Vector.ext
  intro i hi
  exact (congrFun point ⟨i,hi⟩).trans (QuadProduct.get_vector (unitPoly n) ⟨i,hi⟩).symm

private theorem check_accept {x : Poly p 256} {k : Challenge}
    (ok : Poly.mul x k.get = Poly.one) : checked x k = some k := by
  have good : multiply k.get x = Vector.ofFn one := vector_one ok
  rw [checked,ite_eq_left good]

private theorem product_of_checked {x : Poly p 256} {k : Challenge}
    (ok : multiply k.get x = Vector.ofFn one) : Poly.mul x k.get = Poly.one := by
  have eq : (multiply k.get x).get = (Vector.ofFn one).get :=
    congrArg (fun u : Challenge => u.get) ok
  rw [QuadProduct.multiply_eq] at eq
  exact eq.trans (funext (QuadProduct.get_vector one))

theorem inverse_product {c d k : Challenge} (ok : inverse? c d = some k) :
    Poly.mul (delta c d) k.get = Poly.one :=
  product_of_checked (inverse_spec ok)

theorem inverse_of_regular {c d : Challenge} (ok : Norm.Regular (delta c d)) :
    ∃ k : Challenge, inverse? c d = some k := by
  let k : Challenge := Norm.candidate 8 (delta c d)
  have eq : Poly.mul (delta c d) k.get = Poly.one :=
    Norm.candidate_product 8 (delta c d) ok
  exact ⟨k,check_accept eq⟩

theorem inverse_total {c d : Challenge} (hc : Valid c) (hd : Valid d) (ne : c ≠ d) :
    ∃ k : Challenge, inverse? c d = some k :=
  inverse_of_regular (delta_regular hc hd ne)

private theorem regular_of_product {n : ℕ} {x y : Poly p n}
    (unit : Poly.mul x y = Poly.one) : Norm.Regular x := by
  intro z zero
  rw [← Poly.one_mul z,← unit,Poly.mul_comm x y,Poly.mul_assoc,zero,Poly.mul_zero]

private theorem product_unique {n : ℕ} {x y z : Poly p n}
    (left : Poly.mul x y = Poly.one) (right : Poly.mul x z = Poly.one) : y = z := by
  calc
    y = Poly.mul Poly.one y := (Poly.one_mul _).symm
    _ = Poly.mul (Poly.mul z x) y := by rw [Poly.mul_comm z x,right]
    _ = z := by rw [Poly.mul_assoc,left,Poly.mul_one]

/-- On arbitrary inputs, a successful result is exactly the unique
vector passing the independent product check. -/
theorem inverse_iff {c d k : Challenge} :
    inverse? c d = some k ↔ multiply k.get (delta c d) = Vector.ofFn one := by
  refine ⟨inverse_spec,?_⟩
  intro pass
  have mul := product_of_checked pass
  obtain ⟨v,run⟩ := inverse_of_regular (c:=c) (d:=d) (regular_of_product mul)
  have same := product_unique (inverse_product run) mul
  have vectors : v = k := by
    apply Vector.ext
    exact fun i hi => congrFun same ⟨i,hi⟩
  exact run.trans (congrArg some vectors)

theorem inverse_self (c : Challenge) : inverse? c c = none := by
  cases result : inverse? c c with
  | none => rfl
  | some k =>
    have mul := inverse_product result
    have zero : delta c c = (fun _ => 0) := by funext i;rw [delta,Fin.sub_self]
    rw [zero,Poly.zero_mul] at mul
    exact False.elim ((by decide +kernel : (0 : F) ≠ 1) (congrFun mul 0))

theorem inverse_none_iff {c d : Challenge} (hc : Valid c) (hd : Valid d) :
    inverse? c d = none ↔ c = d := by
  constructor
  · intro miss
    by_contra ne
    obtain ⟨k,ok⟩ := inverse_total hc hd ne
    rw [miss] at ok
    cases ok
  · rintro rfl
    exact inverse_self _

end Cryptix.CertiAkita.Direct.Fork
