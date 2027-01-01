import CryptixProofs.CertiAkita.DirectTailScalarPlanes

/-!
# The live packed-tail commitment is the second registry commitment

The two public setup matrices agree on every retained column.
All contributions from omitted columns vanish before either of
the two binary compression steps. The original setup and terminal
row are identical, with no resampling and no change of commitment.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open QuadField (p scalar)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (planes outer)
open DigitCheck (shape)
open Product.Fold (carrierCells carrierFold signedAction)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)

private theorem trim_sum {m n : ℕ} (room : m ≤ n) (f : Fin m → K) (g : Fin n → K)
    (early : ∀ i, f i = g (i.castLE room)) (late : ∀ i : Fin n, m ≤ i.val → g i = 0) :
    (∑ i, f i) = ∑ j, g j := by
  have inj : Function.Injective (Fin.castLE room) := by
    intro i j eq
    exact Fin.ext (congrArg (fun k : Fin n => k.val) eq)
  refine Fintype.sum_of_injective (Fin.castLE room) inj f g ?_ early
  intro i miss
  apply late
  exact Nat.le_of_not_lt fun lt => miss ⟨⟨i.val,lt⟩,rfl⟩

private theorem no_term (x y : Fin 256 → F) (zero : ∀ k, x k = 0) (i : Fin 256) :
    convolution (lift x) (lift y) i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold convolutionTerm
  split <;> simp only [lift,zero,QuadField.scalar_zero,zero_mul,neg_zero]

private theorem trim_action (s : Array F) {m n : ℕ} (room : 8*m ≤ 8*n)
    (x : Columns 256 (8*m)) (y : Columns 256 (8*n))
    (early : ∀ j k, y (j.castLE room) k = x j k)
    (late : ∀ j : Fin (8*n), 8*m ≤ j.val → ∀ k, y j k = 0) (i : Fin 256) :
    Poly.action (QuadMatrixCommit.matrix s 256 n) y 0 i =
    Poly.action (QuadMatrixCommit.matrix s 256 m) x 0 i := by
  apply QuadField.scalar_injective
  rw [QuadMatrixCommit.action_field,QuadMatrixCommit.action_field]
  symm
  refine trim_sum room _ _ ?_ ?_
  · intro j
    rw [show y (j.castLE room) = x j from funext (early j)]
    rfl
  · intro j skip
    exact no_term _ _ (late j skip) _

private theorem trim_outer (s : Array F) {m n : ℕ} (room : 8*(16*m) ≤ 8*(16*n))
    (x y : Array F)
    (early : ∀ j k, planes y n (j.castLE room) k = planes x m j k)
    (late : ∀ j : Fin (8*(16*n)), 8*(16*m) ≤ j.val → ∀ k, planes y n j k = 0) :
    outer s y n = outer s x m := by
  apply Vector.ext
  intro k hk
  let i : Fin 256 := ⟨k,hk⟩
  exact (Poly.Packed.row_correct (QuadMatrixCommit.matrix s 256 (16*n)) (planes y n) 0 i).trans
    ((trim_action s room (planes x m) (planes y n) early late i).trans
      (Poly.Packed.row_correct (QuadMatrixCommit.matrix s 256 (16*m)) (planes x m) 0 i).symm)

theorem outer_eq (a : Profile) (s v : Array F) (size : v.size = Second.active a) :
    outer s (ExtractRegistry.images (shape .second a) s v)
      (ExtractRegistry.blocks (shape .second a)) =
    outer s (liveImages a s v) (blocks a) :=
  trim_outer s (plane_room a) _ _ (plane_at a s v size) (plane_zero a s v size)

theorem commit_eq (a : Profile) (s v : Array F) (size : v.size = Second.active a) :
    ExtractRegistry.commit (shape .second a) s v = liveCommit a s v :=
  congrArg (QuadCompress.compress s) (outer_eq a s v size)

end Cryptix.CertiAkita.Direct.Tail
