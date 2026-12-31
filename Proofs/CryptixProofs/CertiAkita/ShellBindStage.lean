import CryptixProofs.CertiAkita.ShellBindHeight

/-!
# Honest comparison and compatibility with the existing matrix relation

When the public images come from supplied digits the honest folded
response provides one of the two replies. The second result below
specializes the general integer witness to any of the existing one-row
matrix views, retaining the original stage and coefficient bound.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

open OuterAir.Paired.Pinned
open CommitBinding (Stage)

variable {p : Profile} {h m n r radius : ℕ} {A : RingMatrix q (h*p.d) r n}
  {ds : Recover.Digests m} {z : Packed (h*p.d) n} {xs : Vector (Packed (h*p.d) n) m}

theorem against_honest (positive : 0 < h) (room : 2*radius < q)
    (small : ∀ i, Digits radius (xs.get i))
    (hit : boundedCheck p h (foldHeight p m radius) A (Recover.publicImages A xs) ds z = true) :
    z = Recover.fold p h ds xs ∨
      validate A (2*foldHeight p m radius) (difference z (Recover.fold p h ds xs)) = true := by
  have yes := honest_bounded positive room small A ds
  exact (same_challenge hit yes).imp_right (validate_iff ..).mpr

def asStage (t : Stage) (w : Witness t.dimension t.width) : MatrixWitness.Witness :=
  ⟨t,fun j k => (w.get j).get k⟩

theorem stage_difference (t : Stage) (x y : Packed t.dimension t.width) :
    asStage t (difference x y) =
      MatrixWitness.difference t (Recover.read x) (Recover.read y) :=
  congrArg (MatrixWitness.Witness.mk t) (funext fun j => funext fun k => difference_at x y j k)

theorem stage_iff (s : CommitBinding.Setup) (t : Stage) (w : Witness t.dimension t.width) :
    validate (MatrixWitness.view s t) (MatrixWitness.limit t) w = true ↔
      MatrixWitness.Relation s (asStage t w) := by
  have eq : MatrixWitness.residues (asStage t w) = Recover.read (residues w) :=
    funext fun j => funext fun k => (residues_at w j k).symm
  rw [validate_iff,Relation,MatrixWitness.Relation,eq]
  constructor
  · rintro ⟨nz,bound,ne,zero⟩
    exact ⟨nz,bound,ne,congrFun zero 0⟩
  · rintro ⟨nz,bound,ne,zero⟩
    refine ⟨nz,bound,ne,?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact zero

end Cryptix.CertiAkita.Fp128.UnitShell.Bind
