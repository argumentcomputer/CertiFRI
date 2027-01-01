import CryptixProofs.CertiAkita.LinkCoinPolicy
import CryptixProofs.CertiAkita.LinkCoinBudget

/-!
# Query prices of the four failures on one ambient oracle

For the mixer and signs the parent input already fixes the comparison.
For the report test the mixer and sign rows come from the complementary
oracle. For the quadratic rounds all non-round samplers are fixed on
that complement. Every bound starts with the same measured prover.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Space place Full)
open LinkPath (Source Hash)
open WideAir (Public)
open LinkCheck (Packet)
open Qrom (Prover probability xor)
open Qrom.Chain (price)
open Qrom.Restriction (Extra splice)
open scoped Classical
set_option exponentiation.threshold 512

variable {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle) (x : Public)
    (bytes : W → Packet) (C : Prover Space Digest64 W) (Q : ℕ)

theorem gold_bound :
    probability C xor Q (fun w => GoldError X A x (bytes w)) ≤
      price Q 2 (19/2^300) :=
  first_bound goldStream (MixerBad X A x) (LinkPath.pick A x ∘ bytes) C Q
    (by positivity) (mixer_bad_rate X A x)

theorem sign_bound :
    probability C xor Q (fun w => SignError X A x (bytes w)) ≤
      price Q 2 (1/2^290) :=
  first_bound signStream (SignBad X A x) (LinkPath.pick A x ∘ bytes) C Q
    (by positivity) (sign_bad_rate X A x)

def conditioned (G : Side postStream) :=
  let H := fill postStream.embed G
  After X A x (goldStream.view H) (signStream.view H)

theorem conditioned_eq (H : Hash) :
    conditioned X A x (prior postStream H) =
      After X A x (goldStream.view H) (signStream.view H) := by
  exact congrArg₂ (After X A x)
    (view_fixed postStream.embed H goldStream gold_off_post)
    (view_fixed postStream.embed H signStream sign_off_post)

theorem report_bound :
    probability C xor Q (fun w => ReportError X A x (bytes w)) ≤
      price Q 3 (16*834/2^128) := by
  have bound := second_bound postStream (conditioned X A x) (LinkPath.pick A x ∘ bytes)
    C Q (ε := 16*834/2^128) (by positivity)
      (fun G s b => after_rate X A x _ _ s b)
  simp only [conditioned_eq] at bound
  exact bound

private theorem on_path (F : Full) (G : Extra place → Digest64) :
    splice place F G ∘ place = F := funext (Qrom.Restriction.splice_on place F G)

private theorem off_path (F : Full) (G : Extra place → Digest64) :
    LinkPath.outside place (splice place F G) = G :=
  funext fun z => Qrom.Restriction.splice_off place F G z.1 z.2

private theorem mono {D : Type} [Fintype D] [DecidableEq D]
    (B : Prover D Digest64 W) {P R : W → (D → Digest64) → Prop}
    (imp : ∀ w H, P w H → R w H) : probability B xor Q P ≤ probability B xor Q R := by
  unfold probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun H _ =>
    Cryptix.CertiFRI.Qrom.measProb_mono (fun a h => imp a.2.2 H h) _

theorem sum_bound :
    probability C xor Q (fun w => SumError X A x (bytes w)) ≤ LinkPath.cost Q := by
  apply Qrom.Restriction.ambient_bound place C Q _ _ (.inr (((),Digest64.zero),0))
  intro G U inst B read
  refine le_trans ?_ (LinkPath.marked_bound (fixed X A x G)
    (LinkPath.pick A x ∘ bytes ∘ read) B Q)
  apply mono
  intro w H bad
  have hit := marked bad
  rw [on_path,off_path] at hit
  exact hit

end Cryptix.CertiAkita.LinkCoin
