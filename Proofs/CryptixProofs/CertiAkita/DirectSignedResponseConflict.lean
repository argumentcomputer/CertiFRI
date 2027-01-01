import CryptixProofs.CertiAkita.DirectSignedResponseHonest
import CryptixProofs.CertiAkita.DirectSignedResponseImage

/-!
# Binding the recovered response on each physical signed tape

An equality of actions yields either the honest response itself or
a bounded disagreement on the setup matrix of that tape. At the
second tape the first array only needs its weak radius-eight bound.
The alternative remains explicit in the conclusion.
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

open ExtractRegistry (Bounded)
open QuadSuccessor (Columns RowConflict)

def signedColumns {m : ℕ} (z : Fin m → Fin 1024 → K) : Columns 1024 m :=
  fun i k => z i k

theorem signedColumns_injective {m : ℕ} :
    Function.Injective (signedColumns (m:=m)) := by
  intro z y eq
  funext i k
  exact congrFun (congrFun eq i) k

theorem signedColumns_action {m : ℕ} (s : Array F) (z : Fin m → Fin 1024 → K) (j : Fin 1024) :
    scalar (Poly.action (QuadCompress.matrix s 1024 m) (signedColumns z) 0 j) =
      signedAction s z j :=
  (signedAction_eq s z j).symm

private theorem signed_or_conflict {m : ℕ} (s : Array F) (x y : Fin m → Fin 1024 → K)
    (radius : ℕ) (short : ∀ i k, (x i k - y i k).valMinAbs.natAbs ≤ radius)
    (same : signedAction s x = signedAction s y) :
    x = y ∨ RowConflict (QuadCompress.matrix s 1024 m)
      (signedColumns x) (signedColumns y) radius := by
  by_cases agree : x = y
  · exact .inl agree
  · refine .inr ⟨fun equal => agree (signedColumns_injective equal),?_,short⟩
    funext j
    apply QuadField.scalar_injective
    rw [signedColumns_action,signedColumns_action,same]

def ResponseConflict₁ (h : Header) (s cells u : Array F) :=
  RowConflict (QuadMatrixCommit.matrix s 1024 h.x.profile.width)
    (signedColumns (signedZ₁ h.x.profile u)) (signedColumns (honest₁ h cells))
    (32768*span + h.x.profile.width*64*32768)

def ResponseConflict₂ (h : Second.Header) (s u v : Array F) :=
  RowConflict (ExtractRegistry.matrix (shape .first h.a) s)
    (signedColumns (signedZ₂ v)) (signedColumns (honest₂ h u))
    (8*span5 + Second.blocks h.a*64*8)

theorem honest_or_conflict₁ (h : Header) (s cells u : Array F)
    (ok : Ranged (shape .first h.x.profile) u)
    (same : signedAction s (signedZ₁ h.x.profile u) = signedAction s (honest₁ h cells)) :
    signedZ₁ h.x.profile u = honest₁ h cells ∨ ResponseConflict₁ h s cells u := by
  rw [ResponseConflict₁,QuadMatrixCommit.matrix_eq]
  exact signed_or_conflict s _ _ _ (signed_honest₁_exact h cells u ok) same

theorem honest_or_conflict₂ (h : Second.Header) (s u v : Array F)
    (weak : Bounded 8 u) (range : Ranged (shape .second h.a) v)
    (same : signedAction s (signedZ₂ v) = signedAction s (honest₂ h u)) :
    signedZ₂ v = honest₂ h u ∨ ResponseConflict₂ h s u v :=
  signed_or_conflict s _ _ _ (signed_honest₂_exact h u v weak range) same

theorem honest_or_conflict₂_of_range (h : Second.Header) (s u v : Array F)
    (size : u.size = (shape .first h.a).active)
    (ok : Ranged (shape .first h.a) u) (range : Ranged (shape .second h.a) v)
    (same : signedAction s (signedZ₂ v) = signedAction s (honest₂ h u)) :
    signedZ₂ v = honest₂ h u ∨ ResponseConflict₂ h s u v :=
  honest_or_conflict₂ h s u v (ranged_bounded size ok) range same

end Cryptix.CertiAkita.Direct.Product.Fold
