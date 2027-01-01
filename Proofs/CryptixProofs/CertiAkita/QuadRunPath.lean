import CryptixProofs.CertiAkita.QuadRun
import CryptixProofs.CertiAkita.LinkMaskAmbient

/-!
# A measured quadratic request selects the chain in the shared oracle

Condition only on the complement of the seed, binding, step and
round-draw addresses. In particular, the policy can see the three
post-report draws. The selection function needs no oracle answers
from the link.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadCheck (Packet)
open QuadKernel (Checked)
open QuadPath (channel place policy outside Marked)
open QuadColumn (Source matrix)
open LinkDigest (Space)
open LinkPath (Hash)
open WideAir (Public)
open Qrom (Prover probability xor)
open scoped Classical

def RoundError (X : Source) (A : WhirHashOracle) (x : Public) (p : QuadPath.Input)
    (H : Hash) := Marked (policy X A x (outside H)) p (H ∘ place)

variable {X : Source} {A : WhirHashOracle} {x : Public} {b : Packet} {H : Hash}
    {o : OuterAirTransparentResult} {c : Checked} {a : LinkAxis.Axes}

theorem Run.round_error (r : Run A x b H o c a) (opening : Matches X o c)
    (miss : ¬Initial X H o c a) : RoundError X A x (pick A x b) H := by
  rw [RoundError,r.chosen]
  have select := QuadPath.policy_eq X r.header r.air r.dim r.axes
  refine QuadPath.found r.header select rfl rfl ?_ (QuadCube.degree _ r.header.selected _ _)
    r.rounds (r.final opening)
  change QuadField.model (QuadWire.initial c.header) ≠
    QuadCube.cube (QuadCube.product c.header.nv
      (QuadDot.embedded (matrix X o.root0 c.header.nv))
      (QuadWeight.kernel (channel H) c.header a)) c.header.nv []
  rw [QuadCube.total _ r.header.selected]
  exact miss

theorem round_bound {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle)
    (x : Public) (choose : W → QuadPath.Input) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w => RoundError X A x (choose w)) ≤ QuadPath.cost Q := by
  apply Qrom.Restriction.ambient_bound place C Q _ _ (.inr (((),Digest64.zero),0))
  intro G U inst B read
  have on (F : QuadPath.Full) : Qrom.Restriction.splice place F G ∘ place = F :=
    funext (Qrom.Restriction.splice_on place F G)
  have off (F : QuadPath.Full) : outside (Qrom.Restriction.splice place F G) = G :=
    funext fun z => Qrom.Restriction.splice_off place F G z.1 z.2
  simp only [RoundError,on,off]
  exact QuadPath.marked_bound (policy X A x G) (choose ∘ read) B Q

end Cryptix.CertiAkita.QuadGame
