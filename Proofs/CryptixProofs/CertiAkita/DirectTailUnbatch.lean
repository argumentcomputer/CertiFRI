import CryptixProofs.CertiAkita.DirectTailZ
import CryptixProofs.CertiAkita.DirectTailPathValue
import CryptixProofs.CertiAkita.DirectTailMixedWeights
import CryptixProofs.CertiAkita.DirectTailGrid

/-!
# Separating the 1,889 linear equations of the energy fold

Once the degree-1,889 energy term has been removed, each probe
reads one row of the same transcript. The coordinates of the
response, both paths and both sets of images are evaluated on a
single witness. No digit or sign premise enters the equivalence.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable Grid grid powers rowDot rotate scalar scale sum)
open Product (bank cell corner)
open Product.Fold (Row Pick selectRow unpack assembleT)
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open Product.Fold (binary Probe available public_at want separates responseMap responseImage imageLift)

variable (h : Header) (s : Array F) (ch : ℕ → QuadShell.Challenge) (u : Array F)

def weight (w : ℕ → L) (xs : List E) :=
  zWeight w h s xs + (mixWeight w h ch (grid xs) - pathWeight w h.a s (grid xs)) +
  binary w s (bits h.a xs)

private theorem joined
    (f : Header → (ℕ → QuadShell.Challenge) → Array E → Grid → E)
    (g : Profile → Array F → Array E → Grid → E)
    (k : Header → Array F → (ℕ → QuadShell.Challenge) → Array E → Grid → E)
    (u₁ : (ℕ → L) → Header → (ℕ → QuadShell.Challenge) → Grid → L)
    (u₂ : (ℕ → L) → Profile → Array F → Grid → L)
    (eq : ∀ h s ch l t, k h s ch l t = f h ch l t - g h.a s l t)
    (p : ∀ w h ch t, Pick w 0 (fun a => f h ch (bank a) t) (u₁ w h ch t))
    (q : ∀ w a s t, Pick w 0 (fun x => g a s (bank x) t) (u₂ w a s t))
    (w : ℕ → L) (h : Header) (s : Array F) (ch : ℕ → QuadShell.Challenge) (t : Grid) :
    Pick w 0 (fun a => k h s ch (bank a) t) (u₁ w h ch t - u₂ w h.a s t) := by
  simp only [eq]
  exact (p w h ch t).sub (q w h.a s t)

theorem pick_images (w : ℕ → L) (g : Grid) :
    Pick w 0 (fun a => imageTerms h s ch (bank a) g)
      (mixWeight w h ch g - pathWeight w h.a s g) :=
  joined mix paths imageTerms mixWeight pathWeight split_images pick_mix pick_paths w h s ch g

theorem pick_weight (w : ℕ → L) (xs : List E) :
    Pick w 0 (fun a => evaluateWith h s ch a xs) (weight h s ch w xs) :=
  ((pick_response w h s xs).add (pick_images h s ch w (grid xs))).add
    (Pick.binary w s (bits h.a xs))

theorem pick_total (w : ℕ → L) (p : Probe w) :
    p.read (Sum.weighted h s ch u) = total h.a u (weight h s ch w) := by
  unfold Sum.weighted total
  rw [Probe.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Probe.times,(pick_weight h s ch w _).read]

theorem pick_residual (r : Row) (p : Probe (selectRow r)) :
    p.read (Sum.residual h s ch u) = total h.a u (weight h s ch (selectRow r)) -
      want h.prev.value h.prev.cm h.opening r := by
  rw [← public_at,← pick_total _ _ _ _ _ p,
    ← (Pick.leading (selectRow r) h.prev.value h.prev.cm h.opening).read p,← map_sub]
  rfl

theorem separate :
    Sum.MatrixHolds h s ch u ↔ ∀ r : Row, total h.a u (weight h s ch (selectRow r)) =
      want h.prev.value h.prev.cm h.opening r := by
  have zero : Sum.MatrixHolds h s ch u ↔ ∀ a, Sum.residual h s ch u a = 0 := by
    simp only [Sum.MatrixHolds,Sum.residual,sub_eq_zero]
  rw [zero,separates _ (Sum.residual_degree h s ch u)]
  refine forall_congr' fun r => ?_
  constructor
  · intro same
    obtain ⟨p⟩ := available (selectRow r)
    exact sub_eq_zero.mp ((pick_residual h s ch u r p).symm.trans (same p))
  · intro same p
    rw [pick_residual,same,sub_self]

private theorem regroup (z m p b : L) : z + (m-p) + b = z + m + (b-p) := by ring

private theorem split_total
    (z : (ℕ → L) → Header → Array F → List E → L)
    (m : (ℕ → L) → Header → (ℕ → QuadShell.Challenge) → Grid → L)
    (p : (ℕ → L) → Profile → Array F → Grid → L)
    (b : (ℕ → L) → Array F → (ℕ → E) → L) (w : ℕ → L) :
    total h.a u (fun xs => z w h s xs + (m w h ch (grid xs) - p w h.a s (grid xs)) +
      b w s (bits h.a xs)) =
    total h.a u (z w h s) + total h.a u (fun xs => m w h ch (grid xs)) +
    total h.a u (fun xs => b w s (bits h.a xs) - p w h.a s (grid xs)) := by
  rw [total_add,total_add,total_sub,total_sub]
  exact regroup _ _ _ _

theorem parts (w : ℕ → L) :
    total h.a u (weight h s ch w) =
    total h.a u (zWeight w h s) +
    total h.a u (fun xs => mixWeight w h ch (grid xs)) +
    total h.a u (fun xs => binary w s (bits h.a xs) - pathWeight w h.a s (grid xs)) :=
  split_total h s ch u zWeight mixWeight pathWeight binary w

end Cryptix.CertiAkita.Direct.Tail.Rows
