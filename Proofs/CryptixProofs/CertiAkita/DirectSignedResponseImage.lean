import CryptixProofs.CertiAkita.DirectSignedResponse

/-!
# The response image is the physical setup action over the base field

The 1,024-coefficient row reads consecutive setup blocks at offset
zero. The matrix acts on the recovered signed coefficients before the
canonical inclusion into the quadratic challenge field.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape shape Ranged)
open QuadField (scalar p)
open QuadSuccessor (balanced sum3 span)

open QuadTrace (convolution convolutionTerm)
open QuadProduct (lift)

variable {m : ℕ}

def signedAction (s : Array F) (z : Fin m → Fin 1024 → K) (j : Fin 1024) : K :=
  ∑ i : Fin m, convolution (z i) (lift (QuadCompress.matrix s 1024 m 0 i)) j

theorem signedAction_eq (s : Array F) (z : Fin m → Fin 1024 → K) (j : Fin 1024) :
    signedAction s z j = scalar (Poly.action (QuadCompress.matrix s 1024 m)
      (fun i k => z i k) 0 j) :=
  (QuadMatrixCommit.action_field (QuadCompress.matrix s 1024 m) (fun i k => z i k) j).symm

theorem responseImage_base (s : Array F) (z : Fin m → Fin 1024 → K) (x : ResponseTensor m)
    (agree : ∀ i k, x i k = algebraMap K L (z i k)) (j : Fin 1024) :
    responseImage s x j = algebraMap K L (signedAction s z j) := by
  rw [responseImage,signedAction,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have mat (k : Fin 1024) : model (QuadField.embed s[1024*i.val+k.val]!) =
      algebraMap K L (lift (QuadCompress.matrix s 1024 m 0 i) k) := by
    rw [lift,QuadField.model_embed,QuadCompress.matrix_eq,Nat.mul_comm i.val]
    by_cases ok : 1024*i.val+k.val < s.size
    · rw [getElem!_pos s _ ok,Array.getElem_eq_getD 0]
    · rw [getElem!_neg s _ ok,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega)]
      rfl
  rw [convolution,convolution,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold convolutionTerm
  split <;> simp only [agree,mat,map_neg,map_mul]

theorem signedAction₁ (h : Header) (s u : Array F) (j : Fin 1024) :
    responseImage s (totalZ₁ (shape .first h.x.profile) h u) j =
      algebraMap K L (signedAction s (signedZ₁ h.x.profile u) j) :=
  responseImage_base s _ _ (totalZ₁_at h u) j

theorem signedAction₂ (a : Profile) (s u : Array F) (j : Fin 1024) :
    responseImage s (totalZ₂ (shape .second a) u) j =
      algebraMap K L (signedAction s (signedZ₂ u) j) :=
  responseImage_base s _ _ (totalZ₂_at a u) j

theorem response_action₁ (h : Header) (c : Claims) (s u : Array F)
    (ok : (Instance.source h c s).MatrixHolds u) (j : Fin 1024) :
    algebraMap K L (signedAction s (signedZ₁ h.x.profile u) j) =
      imageTotal₁ (shape .first h.x.profile) h u (fun g => imageRows₁ h g j) :=
  (signedAction₁ h s u j).symm.trans ((response_equations₁ h c s u ok).1 j)

theorem response_action₂ (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : (Instance.carried h c s).MatrixHolds u) (j : Fin 1024) :
    algebraMap K L (signedAction s (signedZ₂ u) j) =
      imageTotal₂ (shape .second h.a) u (fun g => imageRows₂ h g j) :=
  (signedAction₂ h.a s u j).symm.trans ((response_equations₂ h c s u ok).1 j)

end Cryptix.CertiAkita.Direct.Product.Fold
