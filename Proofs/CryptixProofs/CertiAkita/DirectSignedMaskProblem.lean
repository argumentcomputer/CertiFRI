import CryptixProofs.CertiAkita.DirectSignedMaskDifference

/-!
# A single-lane bound for unequal registered partials

A comparison is registered per seed from all addresses outside the
current signed tape. The measured output may choose the seed. If
the registered partials differ but their folded rows match, the
selected lane agrees with a prediction from the masked view.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.SignedMask

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open DigitCheck (Edge)
open QuadShell (Challenge)
open Qrom (Prover probability xor)
open scoped Classical

open QuadField (K L)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (liftCarrier)

open Cryptix.CertiFRI.Qrom (measProb_mono)

namespace Problem

variable (p : Problem)

theorem others_masked (e : Edge) (d : Digest64) (H : Hash) (pick : Pick)
    (b : Fin p.n) (sel : pick (rest e H) d = b.castLE p.bound) :
    p.others e d (mask e pick H) b = p.others e d H b := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have ne : i.castLE p.bound ≠ pick (rest e H) d := by
    rw [sel]
    intro eq
    exact (Finset.mem_erase.mp hi).1 (Fin.ext (congrArg (fun k : Fin 1024 => k.val) eq))
  rw [draw,mask_other e pick H d _ ne,draw]

theorem hit (e : Edge) (d : Digest64) (H : Hash) (pick : Pick)
    (b : Fin p.n) (live : p.diff b ≠ 0)
    (sel : pick (rest e H) d = b.castLE p.bound)
    (agree : p.Folded e d H) :
    draw e H d (pick (rest e H) d) = p.predicted e d (mask e pick H) b := by
  rw [sel]
  apply p.predicted_eq live
  have h := p.solves b agree
  exact ⟨h.1,by rw [p.others_masked e d H pick b sel]; exact h.2⟩

def index : Fin 1024 :=
  if h : p.saved ≠ p.actual then (p.choose h).castLE p.bound else 0

def prediction (e : Edge) (d : Digest64) (H : Hash) : Challenge :=
  if h : p.saved ≠ p.actual then p.predicted e d H (p.choose h)
  else Vector.replicate 256 0

end Problem

abbrev Register := Hash → Digest64 → Problem

def pick (register : Register) : Pick := fun G d => (register G d).index

def target (e : Edge) (register : Register) (G : Hash) : Target :=
  fun d _ => (register (rest e G) d).prediction e d G

def Bad (e : Edge) (register : Register) (d : Digest64) (H : Hash) : Prop :=
  let p := register (rest e H) d
  p.saved ≠ p.actual ∧ p.Folded e d H

theorem predicts (e : Edge) (register : Register) (d : Digest64) (H : Hash)
    (bad : Bad e register d H) :
    let i := pick register (rest e H) d
    draw e H d i = target e register (mask e (pick register) H) d i := by
  let p := register (rest e H) d
  have ne : p.saved ≠ p.actual := bad.1
  have sel : pick register (rest e H) d = (p.choose ne).castLE p.bound := by
    change p.index = _
    rw [Problem.index,dite_eq_left ne]
  dsimp only [target]
  rw [rest_mask]
  change _ = p.prediction e d _
  rw [Problem.prediction,dite_eq_left ne]
  exact p.hit e d H (pick register) _ (p.chosen ne) sel bad.2

variable {W : Type} [Fintype W]

private theorem enlarge (C : Prover Space Digest64 W) (Q : ℕ)
    {P R : W → Hash → Prop} (imp : ∀ w H, P w H → R w H) :
    probability C xor Q P ≤ probability C xor Q R := by
  unfold probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => measProb_mono ?_ _) (by positivity)
  exact fun _ h => imp _ H h

theorem bad_bound (e : Edge) (register : Register)
    (seed : W → Hash → Digest64) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H => Bad e register (seed w (rest e H)) H) ≤ QuadLane.price Q := by
  refine le_trans ?_ (masked_bound e (pick register) (target e register) seed C Q)
  exact enlarge C Q fun _ H h => predicts e register _ H h

end Cryptix.CertiAkita.Direct.SignedMask
