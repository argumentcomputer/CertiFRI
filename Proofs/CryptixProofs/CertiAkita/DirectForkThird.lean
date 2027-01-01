import CryptixProofs.CertiAkita.DirectForkRelations
import CryptixProofs.CertiAkita.DirectForkPaths
import CryptixProofs.CertiAkita.DirectTailSignPrior

/-!
# Backward recovery of the preceding packed evaluation

Stability of the two image tables and their verified equations
fix all images and quadratic partials of the reconstructed column.
The remaining arithmetic checks here are canonical encoding of
the anchor F path, the radius of the recovered column and padding.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)

open Direct.Tail (partials reconstruct pointSize correct_iff)
open Direct.Tail.Sign (Prior)

variable {a : Profile} {s u v : Array F} {c : Claim} {x : Response a}
    {ys : Index a → Response a}

structure Family (a : Profile) (s : Array F) (c : Claim) (u : Array F)
    (x : Response a) (ys : Index a → Response a) : Prop where
  neighbors : Neighbors x ys
  anchor : Validated a s c u x
  replies : ∀ i, Validated a s c u (ys i)

structure Boundary (a : Profile) (s : Array F) (c : Claim) (u : Array F) : Prop where
  length : c.point.length = pointSize a
  path : (pathF a u).Equations s c.cm
  direct : model c.value = reconstruct a c (decodedE u)
  canonical : normal a u = true

theorem Family.images_eq (same : Family a s c u x ys)
    (read : collect? x ys = some (row v)) (b : Index a) (j : Fin 1024) :
    decodedT a u b.val j =
      algebraMap K L (scalar (Direct.Tail.blockProduct s v b.val j)) := by
  have eq := image_exact (collect_iff.mp read b) same.anchor.1 (same.replies b).1
  rw [← imageValue_eq,← on_block s v b j,eq]
  rfl

theorem Family.partials_eq (same : Family a s c u x ys) (len : c.point.length = pointSize a)
    (read : collect? x ys = some (row v)) (b : Index a) :
    decodedE u b.val = partials v c b.val := by
  have wide : 16 ≤ c.point.length := len.symm ▸ (Direct.Tail.blocks_room a).2.2.1
  have valid := (same.neighbors b).2
  have eq := partial_exact valid.1 valid.2 (collect_iff.mp read b)
    same.anchor.2 (same.replies b).2
  exact eq.symm.trans (on_partial v c wide b)

theorem third_sound (base : Boundary a s c u) (same : Family a s c u x ys)
    (ok : third? a x ys = some v) :
    Prior a s v c ∧ TraceLine.Correct v c := by
  obtain ⟨_,size,short,read⟩ := carried_iff.mp ok
  have cm := image_commit_checked a s u v size base.path (same.images_eq read) base.canonical
  have len : v.size = (DigitCheck.shape .second a).active :=
    size.trans (DigitCheck.second_shape a).2.2.2.1.symm
  refine ⟨⟨len,short,cm⟩,(correct_iff a v c base.length size).mpr ?_⟩
  rw [base.direct,reconstruct,reconstruct]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Direct.Tail.blockTotal,same.partials_eq base.length read b]

theorem full_size (a : Profile) : Second.active a ≤ width a * 256 * 1024 := by
  cases a <;> decide +kernel

theorem third_complete (same : Neighbors x ys) (base : Honest x (row v))
    (others : ∀ i, Honest (ys i) (row v))
    (size : v.size = Second.active a) (short : ExtractRegistry.Bounded 8 v) :
    third? a x ys = some v :=
  carried_iff.mpr ⟨full_size a,size,short,collect_exact same.ready base others⟩

theorem unavailable_iff (same : Neighbors x ys) :
    third? a x ys = none ↔
      ∃ t, collect? x ys = some t ∧
        let z := flatten (width a) 256 (Second.active a) t
        (¬ExtractRegistry.Bounded 8 z ∨ t ≠ row z) := by
  obtain ⟨t,collected⟩ := same.total
  have size := flatten_size _ _ _ t (full_size a)
  rw [third?,carried?,collected,Option.bind_some]
  constructor
  · intro no
    refine ⟨t,rfl,?_⟩
    dsimp only
    by_contra h
    push Not at h
    have yes := accept_iff.mpr ⟨full_size a,size,h⟩
    rw [no] at yes
    contradiction
  · rintro ⟨b,eq,bad⟩
    have key := Option.some.inj eq
    subst b
    cases hit : accept (Second.active a) 8 t with
    | none => rfl
    | some z =>
      obtain ⟨room,sz,short,cells⟩ := accept_iff.mp hit
      have actual : flatten (width a) 256 (Second.active a) t = z := by
        rw [cells]
        exact flatten_eq _ _ _ z sz room
      dsimp only at bad
      rw [actual] at bad
      exact False.elim (bad.elim (fun f => f short) (fun f => f cells))

end Cryptix.CertiAkita.Direct.Fork.Tail
