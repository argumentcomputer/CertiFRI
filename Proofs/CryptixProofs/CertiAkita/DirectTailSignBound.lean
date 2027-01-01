import CryptixProofs.CertiAkita.DirectTailSignBoundSwap
import CryptixProofs.CertiAkita.InputEquiv

/-!
# Predicting an inconsistent carrier row on PLane03

A claim pair is fixed per seed by the oracle outside PLane03. The
measured output can select its seed after the prover has queried
the entire oracle coherently. Relabeling addresses preserves the
query count and acceptance probability, so the direct single-lane
price applies without a factor for the number of tail blocks.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open QuadShell (Challenge)
open SignedMask (Problem Register)
open scoped Classical

open QuadTrace (convolution)
open QuadPartial (liftCarrier)

def draw (G : Hash) (d : Digest64) (i : Fin 1024) : Challenge :=
  QuadShell.draw (G (laneAddress d i.val))

def Folded (p : Problem) (d : Digest64) (G : Hash) : Prop :=
  ∀ j, (∑ b : Fin p.n, convolution
    (liftCarrier (QuadProduct.lift (draw G d (b.castLE p.bound)).get)) (p.saved b) j) =
      ∑ b : Fin p.n, convolution
        (liftCarrier (QuadProduct.lift (draw G d (b.castLE p.bound)).get)) (p.actual b) j

def Bad (B : Register) (d : Digest64) (G : Hash) : Prop :=
  let p := B (rest G) d
  p.saved ≠ p.actual ∧ Folded p d G

theorem draw_swap (G : Hash) (d : Digest64) (i : Fin 1024) :
    draw (G ∘ swap) d i = SignedMask.draw .first G d i := by
  rw [draw,Function.comp_apply,swap_lane,SignedMask.draw]

theorem folded_swap (p : Problem) (d : Digest64) (G : Hash) :
    Folded p d (G ∘ swap) = p.Folded .first d G := by
  simp only [Folded,SignedMask.Problem.Folded,draw_swap]

theorem bad_swap (B : Register) (d : Digest64) (G : Hash) :
    Bad B d (G ∘ swap) = SignedMask.Bad .first (fun H => B (H ∘ swap)) d G := by
  unfold Bad SignedMask.Bad
  rw [rest_eq]
  simp only [folded_swap]

theorem bad_bound {W : Type} [Fintype W] (B : Register) (seed : W → Hash → Digest64)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w G => Bad B (seed w (rest G)) G) ≤ QuadLane.price Q := by
  rw [Qrom.InputEquiv.probability_eq swap]
  simp only [rest_eq,bad_swap]
  exact SignedMask.bad_bound .first (fun G => B (G ∘ swap)) (fun w G => seed w (G ∘ swap))
    (Qrom.InputEquiv.simulator swap C) Q

end Cryptix.CertiAkita.Direct.Tail.Sign
