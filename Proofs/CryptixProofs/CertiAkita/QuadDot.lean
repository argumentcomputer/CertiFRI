import CryptixProofs.CertiAkita.QuadDotMoment
import CryptixProofs.CertiAkita.QuadSignFlags

/-!
# Decomposing the full quadratic link claim

The public matrix dot product equals the integer moment evaluation
plus the power batch of the actual 704 signed probes. This identity
holds for any candidate base-field table. It assumes no bound on the
centered entries, reports or moments.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadDot

open QuadField (K L model)
open QuadWire (Channel Header)
open QuadWeight (flag sign)
open LinkLift (evalAt)
open LinkAxis (Axes)

def reports (H : Channel) (h : Header) (X : Base h.nv) : Fin 704 → K :=
  QuadSign.actual X (QuadSign.flags H h.seed h.nv)

private theorem rotate {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (f : I → J → T → L) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

attribute [local irreducible] flag sign QuadSign.sign LinkLift.evalAt LinkLift.kernel

theorem probe_sum (H : Channel) (h : Header) (X : Base h.nv) (w : L) :
    (∑ i, ∑ j, embedded X i j *
      ∑ k : Fin 704, w^(k.val+1) *
        (sign (flag H h.seed 0 i.val k) * sign (flag H h.seed 1 j.val k))) =
    ∑ k : Fin 704, w^(k.val+1) * algebraMap K L (reports H h X k) := by
  simp only [Finset.mul_sum]
  rw [rotate]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = w^(k.val+1) * algebraMap K L (QuadSign.probe X
    (fun i => flag H h.seed 0 i.val k) (fun j => flag H h.seed 1 j.val k))
  rw [QuadSign.probe,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,QuadSign.map_sign,QuadSign.map_sign,embedded,
    mul_assoc (algebraMap K L (X i j))]
  exact mul_left_comm ..

theorem dot_scaled (H : Channel) (h : Header) (a : Axes) (X : Base h.nv) :
    QuadCube.dot h.nv (embedded X) (QuadWeight.kernel H h a) =
      LinkSign.mix (evalAt (moments X a) (model h.r) (model h.s))
        (fun k => algebraMap K L (reports H h X k)) (model h.w) := by
  rw [QuadCube.dot,LinkSign.mix,← weighted_scaled]
  simp only [QuadWeight.kernel,mul_add,Finset.sum_add_distrib,probe_sum,weighted]

theorem dot_eq (H : Channel) (h : Header) (a : Axes) (X : Base h.nv) :
    QuadCube.dot h.nv (embedded X) (QuadWeight.kernel H h a) =
      LinkSign.mix (4 * evalAt (unscaled X a) (model h.r) (model h.s))
        (fun k => algebraMap K L (reports H h X k)) (model h.w) := by
  rw [dot_scaled,moments_eq]

theorem dot_centered (H : Channel) (h : Header) (a : Axes) (X : Base h.nv) :
    QuadCube.dot h.nv (embedded X) (QuadWeight.kernel H h a) =
      QuadBatch.eval (moments X a) (QuadBatch.centered (reports H h X))
        (model h.r) (model h.s) (model h.w) := by
  rw [dot_scaled,QuadBatch.eval_centered]

end Cryptix.CertiAkita.QuadDot
