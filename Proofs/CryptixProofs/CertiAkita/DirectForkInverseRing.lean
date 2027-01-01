import Cryptix.CertiAkita.DirectForkInverse
import Cryptix.CertiAkita.RingLaws
import CryptixProofs.CertiAkita.QuadProductRing

/-!
# Ring maps used by the binary norm

The reflection X ↦ −X respects the negacyclic wrap in every even
dimension. Expanding a half-size polynomial by X ↦ X² preserves
products and the constant one, and has a left inverse on coefficients.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Norm

open QuadField (p F K L scalar)
variable {n : ℕ}

private theorem extend_mul {m : ℕ} (op : Poly p n → Poly p m)
    (zero : op (fun _ => 0) = fun _ => 0)
    (add : ∀ x y, op (Poly.add x y) = Poly.add (op x) (op y))
    (terms : ∀ i j, i < n → j < n → ∀ a b : F,
      op (Poly.mul (Poly.mono i a) (Poly.mono j b)) =
        Poly.mul (op (Poly.mono i a)) (op (Poly.mono j b))) (x y : Poly p n) :
    op (Poly.mul x y) = Poly.mul (op x) (op y) := by
  refine Poly.mono_induction (fun z => op (Poly.mul z y) = Poly.mul (op z) (op y))
    ?_ ?_ ?_ x
  · rw [Poly.zero_mul,zero,Poly.zero_mul]
  · intro a b ha hb
    rw [Poly.add_mul,add,ha,hb,add,Poly.add_mul]
  · intro i hi a
    refine Poly.mono_induction (fun z => op (Poly.mul (Poly.mono i a) z) =
      Poly.mul (op (Poly.mono i a)) (op z)) ?_ ?_ ?_ y
    · rw [Poly.mul_zero,zero,Poly.mul_zero]
    · intro b c hb hc
      rw [Poly.mul_add,add,hb,hc,add,Poly.mul_add]
    · exact fun j hj b => terms i j hi hj a b

private def sign (i : ℕ) (a : F) := if i%2 = 0 then a else -a

private theorem sign_mul (i j k : ℕ) (parity : k%2 = (i+j)%2) (a b : F) :
    sign k (a*b) = sign i a * sign j b := by
  apply QuadField.scalar_injective
  unfold sign
  split_ifs <;> first | omega | simp only [QuadField.scalar_mul,QuadField.scalar_neg,
    neg_mul,mul_neg,neg_neg]

private theorem sign_neg (i : ℕ) (a : F) : sign i (-a) = -sign i a := by
  unfold sign
  split <;> rfl

private theorem reflect_mono (d i : ℕ) (a : F) :
    reflect (n:=d) (Poly.mono i a) = Poly.mono i (sign i a) := by
  funext k
  by_cases same : k.val = i
  · subst i
    simp [reflect,Poly.mono,sign]
  · simp [reflect,Poly.mono,same]

theorem reflect_zero : reflect (n:=n) (fun _ => 0) = fun _ => 0 := by
  funext i
  simp [reflect]

theorem reflect_reflect (x : Poly p n) : reflect (reflect x) = x := by
  funext i
  unfold reflect
  split
  · rfl
  · apply QuadField.scalar_injective
    simp

theorem reflect_mul (x y : Poly p (n*2)) :
    reflect (Poly.mul x y) = Poly.mul (reflect x) (reflect y) := by
  refine extend_mul reflect reflect_zero ?_ ?_ x y
  · intro a b
    funext k
    simp only [Poly.add,reflect]
    split
    · rfl
    · apply QuadField.scalar_injective
      simp only [QuadField.scalar_add,QuadField.scalar_neg]
      ring
  · intro i j hi hj a b
    rw [reflect_mono,reflect_mono,Poly.mul_mono hi hj,Poly.mul_mono hi hj]
    split
    · rw [reflect_mono,sign_mul i j _ rfl]
    · rw [reflect_mono,sign_neg,sign_mul i j _ (by omega)]

theorem even_expand (x : Poly p n) : evenPart (expand x) = x := by
  funext i
  simp only [evenPart,expand,show 2*i.val%2 = 0 by omega,ite_true]
  exact congrArg x (Fin.ext (by dsimp only;omega))

theorem expand_injective : Function.Injective (expand (n:=n)) := by
  intro x y eq
  rw [← even_expand x,eq,even_expand]

theorem expand_zero : expand (n:=n) (fun _ => 0) = fun _ => 0 := by
  funext i
  simp [expand]

private theorem expand_mono (d i : ℕ) (a : F) :
    expand (n:=d) (Poly.mono i a) = Poly.mono (2*i) a := by
  funext k
  simp only [expand,Poly.mono]
  split_ifs <;> first | rfl | omega

theorem expand_one : expand (n:=n) Poly.one = Poly.one := by
  rw [Poly.one,expand_mono]
  rfl

theorem expand_mul (x y : Poly p n) :
    expand (Poly.mul x y) = Poly.mul (expand x) (expand y) := by
  refine extend_mul expand expand_zero ?_ ?_ x y
  · intro a b
    funext k
    simp only [expand,Poly.add]
    split <;> simp
  · intro i j hi hj a b
    rw [expand_mono,expand_mono,Poly.mul_mono hi hj,
      Poly.mul_mono (by omega : 2*i < n*2) (by omega : 2*j < n*2)]
    by_cases early : i+j < n
    · rw [ite_eq_left early,ite_eq_left (by omega),expand_mono,Nat.mul_add]
    · rw [ite_eq_right early,ite_eq_right (by omega),expand_mono,
        show 2*(i+j-n) = 2*i+2*j-n*2 by omega]

end Cryptix.CertiAkita.Direct.Fork.Norm
