import CryptixProofs.CertiAkita.DirectTailZCompare
import CryptixProofs.CertiAkita.DirectTailDecode
import CryptixProofs.CertiAkita.DirectTailSystem

/-!
# From the unbatched image and carrier equations to the true partials

The image comparison requires the complete predecessor products.
If the stored response is honest, its carrier projection gives the
same signed sum for the decoded and true partials. Equality of the
individual partials is a separate obligation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable sum)
open Product (bank cell corner)
open Product.Fold (Pick Row selectRow responseRow responseZ responseMap response_at
  ResponseTensor limbWeight)

open QuadField (scalar)
open QuadSuccessor (Columns)
open Product.Fold (responseImage responseImage_base signedColumns signedAction signedColumns_action
  imageLift)
open Product.Physical.Pair (SharedRow)
open ExtractRegistry (Bounded)
open QuadTrace (convolution)

open QuadPartial (liftCarrier)

theorem response_from_image (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    (images : ∀ b : Fin (blocks h.a), ∀ k, decodedT h.a u b.val k =
      algebraMap K L (scalar (blockProduct s v b.val k)))
    (image : ∀ j, responseImage s (rawZ u) j =
      ∑ b : Fin (blocks h.a), convolution (imageLift (ch b.val)) (decodedT h.a u b.val) j) :
    responseImage s (rawZ u) = responseImage s (honestZ h.a v ch) := by
  funext j
  rw [image,honest_image]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [funext (images b)]

theorem response_folded (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    {radius : ℕ} (room : 256*1024 ≤ s.size)
    (small : ∀ i, Sum.magnitude u i ≤ radius) (short : Bounded 8 v)
    (valid : ∀ b : Fin (blocks h.a), QuadShell.Valid (ch b.val))
    (canon : Canonical h.a s v u) (ok : System h s ch u) :
    rawZ u = honestZ h.a v ch ∨ ZConflict h s v u ch radius :=
  response_compare h s v u ch room small short valid
    (response_from_image h s v u ch (decoded_image canon) ok.image)

theorem response_partials (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    (len : h.prev.point.length = pointSize h.a) (same : rawZ u = honestZ h.a v ch)
    (ok : System h s ch u) (j : Fin 256) :
    (∑ b : Fin (blocks h.a), convolution (liftCarrier (laneValues h.a ch b)) (decodedE u b.val) j) =
    ∑ b : Fin (blocks h.a), convolution (liftCarrier (laneValues h.a ch b)) (partials v h.prev b.val) j := by
  rw [← ok.partials,same]
  exact honest_contract h.a v h.prev (laneValues h.a ch) len j

theorem response_or_dispute (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    {radius : ℕ} (room : 256*1024 ≤ s.size)
    (small : ∀ i, Sum.magnitude u i ≤ radius) (short : Bounded 8 v)
    (valid : ∀ b : Fin (blocks h.a), QuadShell.Valid (ch b.val))
    (len : h.prev.point.length = pointSize h.a)
    (canon : Canonical h.a s v u) (ok : System h s ch u) :
    (∀ j : Fin 256,
      (∑ b : Fin (blocks h.a), convolution (liftCarrier (laneValues h.a ch b)) (decodedE u b.val) j) =
      ∑ b : Fin (blocks h.a), convolution (liftCarrier (laneValues h.a ch b)) (partials v h.prev b.val) j)
      ∨ ZConflict h s v u ch radius :=
  (response_folded h s v u ch room small short valid canon ok).imp_left
    (fun equal => response_partials h s v u ch len equal ok)

theorem correct_of_partials (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    (len : h.prev.point.length = pointSize h.a) (size : v.size = Second.active h.a)
    (ok : System h s ch u)
    (agree : ∀ b : Fin (blocks h.a), decodedE u b.val = partials v h.prev b.val) :
    TraceLine.Correct v h.prev := by
  apply (correct_iff h.a v h.prev len size).mpr
  rw [ok.direct,reconstruct,reconstruct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [blockTotal,blockTotal,agree b]

end Cryptix.CertiAkita.Direct.Tail.Rows
