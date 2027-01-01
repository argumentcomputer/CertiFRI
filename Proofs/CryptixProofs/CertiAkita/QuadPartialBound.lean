import CryptixProofs.CertiAkita.QuadPartialBoundRing

/-!
# Honest folded response bounds for both p275 profiles

The bound holds for every vector of valid challenges, including
arbitrarily correlated or repeated digest inputs to the sampler.
At width 2048 the maximum is exactly 2³², so the endpoint is included.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open Cryptix.CertiBlake2b (Digest64)
open QuadRoot (Profile)
open QuadField (F scalar)
open QuadProduct (lift)
open QuadTrace (convolution)

def ValidChallenges (a : Profile) (c : Challenges a) : Prop :=
  ∀ b, ∃ v : QuadShell.Challenge, QuadShell.Valid v ∧ c b = lift v.get

def draws (a : Profile) (d : Fin a.width → Digest64) : Challenges a :=
  fun b => lift (QuadShell.draw (d b)).get

theorem draws_valid (a : Profile) (d : Fin a.width → Digest64) :
    ValidChallenges a (draws a d) :=
  fun b => ⟨_,QuadShell.draw_valid (d b),rfl⟩

theorem block_height (a : Profile) (cells : Array F) (b : Fin a.width)
    (j : Fin (8*a.width)) (k : Fin 1024) :
    (blockDigits a cells b j k).valMinAbs.natAbs ≤ 32768 := by
  have bound := QuadMatrixCommit.digits_bound (w := a.width) cells (b.val*a.width) j k
  change (scalar (QuadMatrixCommit.digits cells 1024 a.width (b.val*a.width) j k)).valMinAbs.natAbs ≤ 32768
  omega

theorem Z_bound (a : Profile) (cells : Array F) (c : Challenges a)
    (valid : ValidChallenges a c) (j : Fin (8*a.width)) (k : Fin 1024) :
    (Z a cells c j k).valMinAbs.natAbs ≤ a.width*64*32768 := by
  rw [Z]
  refine (center_sum _).trans ?_
  calc
    _ ≤ ∑ _b : Fin a.width, (64*32768 : ℕ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      obtain ⟨v,ok,eq⟩ := valid b
      rw [eq]
      exact stride_height ok _ (block_height a cells b j) k
    _ = _ := by simp [Nat.mul_assoc]

theorem width_bound (a : Profile) : a.width*64*32768 ≤ 2^32 := by
  cases a <;> decide +kernel

theorem Z_small (a : Profile) (cells : Array F) (c : Challenges a)
    (valid : ValidChallenges a c) (j : Fin (8*a.width)) (k : Fin 1024) :
    (Z a cells c j k).valMinAbs.natAbs ≤ 2^32 :=
  (Z_bound a cells c valid j k).trans (width_bound a)

theorem draw_bound (a : Profile) (cells : Array F) (d : Fin a.width → Digest64)
    (j : Fin (8*a.width)) (k : Fin 1024) :
    (Z a cells (draws a d) j k).valMinAbs.natAbs ≤ a.width*64*32768 ∧
    a.width*64*32768 ≤ 2^32 :=
  ⟨Z_bound a cells _ (draws_valid a d) j k,width_bound a⟩

end Cryptix.CertiAkita.QuadPartial
