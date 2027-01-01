import CryptixProofs.CertiAkita.DirectTraceBinding

/-!
# Nondegenerate selector and honest transition

A selector pair can vanish together at at most one field element.
The argument evaluates the packing identity on the four constant
digits, so it also covers head coordinates equal to zero or one.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

open Cryptix.CertiFRI.Oracle (FractionLE)
open scoped Classical

def livePoly (x y : E) :=
  selectorPoly (weights x y) (slots (Array.replicate 1024 1) 0)

theorem livePoly_eval (x y t : E) :
    (livePoly x y).eval (model t) =
      pair (mix (weights x y) t) (slots (Array.replicate 1024 1) 0) := by
  simp only [livePoly,selectorPoly,Polynomial.eval_mul,Polynomial.eval_add,line_eval,
    Polynomial.eval_C,pair,mix]

theorem livePoly_ne (x y : E) : livePoly x y ≠ 0 := by
  let ones : Array F := Array.replicate 1024 1
  have one (j : Fin 4) : raw ones 0 j = 1 := by
    have idx : address 0 j.val < 1024 := by unfold address;omega
    simp only [raw,ones,Array.getD_eq_getD_getElem?,Array.getElem?_replicate,idx,ite_true,
      Option.getD_some]
  have total : (∑ j : Fin 4, quarterWeight x y j * model (embed (raw ones 0 j))) = 1 := by
    simp only [one,QuadField.model_embed,QuadField.scalar_one,map_one,mul_one,quarterWeight,
      Fin.sum_univ_four,QuadCube.basis_cons,show ∀ i, basis [] i = 1 by intro i;rfl]
    norm_num
    ring
  intro zero
  have l := livePoly_eval x y 0
  have r := livePoly_eval x y 1
  simp only [zero,Polynomial.eval_zero,mix,affine_zero,affine_one] at l r
  rw [← selector_eq,← l,← r,star_zero,add_zero] at total
  exact zero_ne_one total

set_option exponentiation.threshold 512

theorem rejection_rate (x y : E) :
    FractionLE (fun d => ∃ t, QuadDraw.draw? d = some t ∧
      (mix (weights x y) t).low = 0 ∧ (mix (weights x y) t).high = 0) (1/2^280) := by
  have rate := QuadDraw.root_rate (livePoly x y) 1 (selector_degree ..) (livePoly_ne x y)
  rw [Nat.cast_one] at rate
  apply rate.mono_left
  rintro d ⟨t,draw,lo,hi⟩
  refine ⟨t,draw,?_⟩
  rw [livePoly_eval,pair,lo,hi,QuadField.model_zero,zero_mul,zero_mul,zero_add]

theorem honest_finish {z : Ticket} {v : Array F} {d : Digest64} {t : E}
    (poly : sent z.m z.prev.value = honest z.r v)
    (draw : QuadDraw.draw? d = some t)
    (live : (mix (weights z.r.x z.r.y) t).low ≠ 0 ∨
      (mix (weights z.r.x z.r.y) t).high ≠ 0) :
    ∃ c, finish? z.prev z.r z.m d = some c ∧ Correct v c := by
  refine ⟨⟨z.prev.cm,z.r.z t,mix (weights z.r.x z.r.y) t,z.m.eval z.prev.value t,d⟩,?_,?_⟩
  · simp only [finish?,draw,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left live,Option.pure_def]
  · rw [Correct]
    exact (sent_eval z.m z.prev.value t).symm.trans ((congrArg (fun p : Polynomial L => p.eval (model t)) poly).trans (honest_eval ..))

end Cryptix.CertiAkita.Direct.TraceLine
