import CryptixProofs.CertiAkita.QuadPartialResponseRing

/-!
# Honest first-fold relations for the direct p275 commitment

Z keeps every one of the eight digit planes. The two identities use
one challenge per block, embedded at X⁴ in the 1024-dimensional row
and coefficientwise in the 256-dimensional partial. The public image
on the right is the actual packed inner computation. No property of
the sampled challenges is needed for these algebraic identities.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (F K L scalar)
open QuadTrace (convolution)
open QuadProduct (lift)
open QuadMatrixCommit (matrix digits slot row_eq action_field digits_recompose)

abbrev Response (a : Profile) := Fin (8*a.width) → Fin 1024 → K

def blockDigits (a : Profile) (cells : Array F) (b : Fin a.width) : Response a :=
  fun j => lift (digits cells 1024 a.width (b.val*a.width) j)

def Z (a : Profile) (cells : Array F) (c : Challenges a) : Response a :=
  fun j k => ∑ b : Fin a.width, convolution (iota (c b)) (blockDigits a cells b j) k

def G (a : Profile) (z : Response a) : Source a :=
  fun pos k => ∑ i : Fin 8, (65536 : K)^i.val * z (slot pos i) k

def A (setup : Array F) (a : Profile) (z : Response a) (k : Fin 1024) : K :=
  ∑ j : Fin (8*a.width), convolution (z j) (lift (matrix setup 1024 a.width 0 j)) k

def T (setup cells : Array F) (a : Profile) (b : Fin a.width) (k : Fin 1024) : K :=
  scalar (QuadMatrixCommit.inner setup cells a.width b.val)[k.val]

theorem G_block (a : Profile) (cells : Array F) (b : Fin a.width) :
    G a (blockDigits a cells b) = block a cells b := by
  funext pos k
  exact digits_recompose cells (b.val*a.width) pos k

theorem A_block (setup cells : Array F) (a : Profile) (b : Fin a.width) :
    A setup a (blockDigits a cells b) = T setup cells a b := by
  funext k
  rw [T,QuadMatrixCommit.inner,row_eq,action_field]
  rfl

attribute [local irreducible] blockDigits convolution iota

theorem G_Z (a : Profile) (cells : Array F) (c : Challenges a) :
    G a (Z a cells c) = folded a cells c := by
  funext pos k
  unfold G Z
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,folded]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulSource,← G_block]
  exact (sum_scaled_right (iota (c b)) (fun i : Fin 8 => blockDigits a cells b (slot pos i))
    (fun i => 65536^i.val) k).symm

theorem A_Z (setup cells : Array F) (a : Profile) (c : Challenges a) :
    A setup a (Z a cells c) =
      fun k => ∑ b : Fin a.width, convolution (iota (c b)) (T setup cells a b) k := by
  funext k
  unfold A Z
  simp only [sum_left,convolution_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← A_block]
  exact (sum_right (iota (c b)) (fun j => convolution (blockDigits a cells b j)
    (lift (matrix setup 1024 a.width 0 j))) k).symm

theorem contract_Z (a : Profile) (cells : Array F) (point : List L) (c : Challenges a) :
    contract a point (G a (Z a cells c)) =
      fun j => ∑ b : Fin a.width, convolution (liftCarrier (c b)) (e a cells point b) j := by
  rw [G_Z,fold_eq]

structure FirstFold (setup cells : Array F) (a : Profile) (point : List L)
    (c : Challenges a) (z : Response a) : Prop where
  image : A setup a z =
    fun k => ∑ b : Fin a.width, convolution (iota (c b)) (T setup cells a b) k
  partials : contract a point (G a z) =
    fun j => ∑ b : Fin a.width, convolution (liftCarrier (c b)) (e a cells point b) j

theorem first_fold (setup cells : Array F) (a : Profile) (point : List L) (c : Challenges a) :
    FirstFold setup cells a point c (Z a cells c) :=
  ⟨A_Z setup cells a c,contract_Z a cells point c⟩

end Cryptix.CertiAkita.QuadPartial
