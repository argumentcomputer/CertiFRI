import CryptixProofs.CertiAkita.QuadSuccessorSecurity
import CryptixProofs.CertiAkita.QuadSuccessorProbeSecurity

/-!
# Substituting the equality-weight range probes in the first reduction

An ideal evaluation of five residuals is sufficient in place of
checking every alphabet membership directly, up to the explicit
view disagreement and marked-draw cost. Authenticating the evaluations
and the auxiliary values is still an obligation of the continuation.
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
open Nibble (Probes)
open Qrom (Prover xor probability)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

namespace Game

variable {W : Type} (g : Game W) (p : Probes W)

/-- Exact equations and commitment check on the raw vector, skipping
the full scan of signed and binary digits. -/
structure Raw (w : W) (H : Hash) (k : Key) (s : Array F) (out : Issue) : Prop where
  read : g.read w H = some (p.digits w H)
  profile : p.profile w = k.profile
  payload : g.payload w H = QuadProduct.encodeRow (Next.commit s k.profile (p.digits w H))
  equations : Equations s k out H (unpack k.profile (p.digits w H))
  probes : p.Passed w H

def MissingRaw (w : W) (H : Hash) : Prop :=
  ∃ out k s, g.Issued w H out k ∧ Anchored g.refs s k out H ∧ ¬ g.Raw p w H k s out

theorem missing_cases (w : W) (H : Hash) (bad : g.Missing w H) :
    g.MissingRaw p w H ∨ p.FalsePass w H := by
  obtain ⟨out,k,s,issued,anchor,none⟩ := bad
  by_cases h : g.Raw p w H k s out
  case neg => exact .inl ⟨out,k,s,issued,anchor,h⟩
  right
  refine ⟨h.probes,?_⟩
  rw [h.profile]
  rintro ⟨x,parsed⟩
  have eq : unpack k.profile (p.digits w H) = x := by
    rw [((read_iff ..).mp parsed).1,unpack_pack]
  apply none
  exact ⟨_,h.read,⟨_,Next.commit_iff.mpr ⟨anchor.setup.size,⟨x,parsed⟩,rfl⟩,
    (QuadRoot.parse_iff ..).mpr h.payload⟩,x,parsed,eq ▸ h.equations⟩

variable [Fintype W] (C : Prover Space Digest64 W) (Q : ℕ)

theorem range_reduction (cap : Q+36 ≤ 2^64) :
    probability C xor Q g.Wrong ≤
      probability C xor Q g.Unanchored + probability C xor Q (g.MissingRaw p) +
      probability C xor Q (fun w H => p.Passed w H ∧ ¬ p.Aligned w H) +
      probability C xor Q g.Disagreement +
      (5/128 + 1/2^19) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  have miss := Qrom.probability_split C xor Q _ _ _ (g.missing_cases p)
  have probe := p.reduction C Q
  have price := Probes.price_le Q
  have base := g.explicit_reduction C Q cap
  rw [add_mul]
  linarith only [base,miss,probe,price]

end Game
end Cryptix.CertiAkita.QuadSuccessor
