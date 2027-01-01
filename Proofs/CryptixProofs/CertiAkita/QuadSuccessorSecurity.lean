import CryptixProofs.CertiAkita.QuadSuccessorCases

/-!
# One-oracle reduction for the hidden first successor

The continuation, references and adaptive read are explicit inputs.
This separates the three computational obligations from the column
and lane costs. It does not bound the first three probabilities.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)
open LinkPath (Hash)
open QuadFold (Issue Run point lanes)
open QuadPartial (e T recover liftCarrier contract G)
open QuadTrace (convolution)
open Cryptix.CertiWHIR (WhirHashOracle)
open WideAir (Public)
open Cryptix.CertiFRI.P3 (Digest64)
open QuadRootSplit (roots)
open QuadLane (rest)
open QuadFold (Table TableOpens Problem Book Policy issue base Failure LinkFault Predicted selected)

open LinkDigest (Space)
open Qrom (Prover probability xor)
open scoped Classical

namespace Game

variable {W : Type} [Fintype W] (g : Game W)
    (C : Prover Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)

theorem residual_bound : probability C xor Q g.Residual ≤ QuadFold.cost Q := by
  have link : probability C xor Q
      (fun w => LinkFault g.refs.policy g.air g.statement (g.bytes w)) ≤ QuadDraw.cost Q :=
    QuadRootSplit.joint g.refs.policy.source g.air g.statement
      (fun w => (base (g.bytes w)).link) C Q
  have hits := QuadFold.predicted_bound g.air g.statement g.refs.book g.bytes C Q
  exact (Qrom.probability_split C xor Q _ _ _ (fun _ _ h => h)).trans (add_le_add link hits)

theorem reduction :
    probability C xor Q g.Wrong ≤
      probability C xor Q g.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.Disagreement + QuadFold.cost Q := by
  let missing := fun w H => g.Unanchored w H ∨ g.Missing w H
  let unresolved := fun w H => missing w H ∨ g.Disagreement w H
  have first := Qrom.probability_split C xor Q missing g.Unanchored g.Missing (fun _ _ h => h)
  have second := (Qrom.probability_split C xor Q unresolved missing g.Disagreement
    (fun _ _ h => h)).trans (add_le_add first le_rfl)
  exact (Qrom.probability_split C xor Q _ _ _ g.split).trans
    (add_le_add second (g.residual_bound C Q))

theorem explicit_reduction (cap : Q+36 ≤ 2^64) :
    probability C xor Q g.Wrong ≤
      probability C xor Q g.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.Disagreement + (5/128) * (((Q+36 : ℕ) : ℝ)/2^128)^2 :=
  (g.reduction C Q).trans (add_le_add le_rfl (QuadFold.cost_le Q cap))

end Game
end Cryptix.CertiAkita.QuadSuccessor
