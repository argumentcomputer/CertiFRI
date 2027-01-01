import CryptixProofs.CertiAkita.QuadRunCases
import CryptixProofs.CertiAkita.QuadDrawBudget

/-!
# One-oracle reduction for the p275 quadratic link

For an arbitrary source fixed before the experiment, a packet giving
an incorrect column or an out-of-range scaled cell must incur either
an incorrect opening or one of the four priced events. The hash
oracle covers all seven link domains. The AIR oracle is fixed.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadCheck (Packet reduceWith)
open QuadKernel (Checked)
open QuadPath (channel d0 d1 boundKey postView postPrior)
open QuadColumn (Source matrix)
open QuadField (K)
open LinkDigest (Space toDigest)
open LinkPath (Hash)
open LinkCoin (goldStream signStream gold golds golds_eq_map fields)
open WideAir (Public)
open Qrom (Prover probability xor)
open scoped Classical

set_option exponentiation.threshold 512

def Failure (X : Source) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash) :=
  ∃ o c, reduceWith A (channel H) x b = some (o,c) ∧ ¬ Correct X o c

def OpeningError (X : Source) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash) :=
  ∃ o c, reduceWith A (channel H) x b = some (o,c) ∧ ¬ Matches X o c

theorem failure_cases {X : Source} {A : WhirHashOracle} {x : Public} {b : Packet} {H : Hash}
    (failed : Failure X A x b H) :
    OpeningError X A x b H ∨
      ((ReportError X A x (pick A x b) H ∨ RoundError X A x (pick A x b) H) ∨
        GoldError X A x (pick A x b) H) ∨ SignError X A x (pick A x b) H := by
  obtain ⟨o,c,yes,bad⟩ := failed
  by_cases opening : Matches X o c
  · right
    obtain ⟨a,r⟩ := run yes
    by_cases initial : Initial X H o c a
    · rcases r.cases initial bad with report | gold | signs
      · exact .inl (.inl (.inl report))
      · exact .inl (.inr gold)
      · exact .inr signs
    · exact .inl (.inl (.inr (r.round_error opening initial)))
  · exact .inl ⟨o,c,yes,opening⟩

variable {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle) (x : Public)
    (bytes : W → Packet) (C : Prover Space Digest64 W) (Q : ℕ)

theorem gold_bound (choose : W → QuadPath.Input) :
    probability C xor Q (fun w => GoldError X A x (choose w)) ≤
      Qrom.Chain.price Q 2 (19/2^300) :=
  QuadPath.first_bound goldStream _ choose C Q (by positivity) (QuadColumn.mixer_bad_rate X A x)

private theorem union {P R : W → Hash → Prop} {p r : ℝ}
    (a : probability C xor Q P ≤ p) (b : probability C xor Q R ≤ r) :
    probability C xor Q (fun w H => P w H ∨ R w H) ≤ p+r :=
  (Qrom.probability_split C xor Q _ P R (fun _ _ h => h)).trans (add_le_add a b)

theorem reduction :
    probability C xor Q (fun w => Failure X A x (bytes w)) ≤
      probability C xor Q (fun w => OpeningError X A x (bytes w)) + QuadDraw.cost Q := by
  let choose := pick A x ∘ bytes
  have rounds := round_bound X A x choose C Q
  rw [QuadPath.cost,QuadPath.roundCost,QuadPath.density,← mul_assoc] at rounds
  have header := union C Q (QuadFault.post_bound X A x choose C Q) rounds
  have total := union C Q (union C Q header (gold_bound X A x C Q choose))
    (QuadSign.probes_bound X A x choose C Q)
  exact (Qrom.probability_split C xor Q _ _ _ (fun _ _ => failure_cases)).trans
    (add_le_add le_rfl total)

theorem explicit_reduction (small : Q+36 ≤ 2^64) :
    probability C xor Q (fun w => Failure X A x (bytes w)) ≤
      probability C xor Q (fun w => OpeningError X A x (bytes w)) +
        (((Q+36 : ℕ) : ℝ)/2^128)^2/32 :=
  (reduction X A x bytes C Q).trans (add_le_add le_rfl (QuadDraw.cost_le Q small))

end Cryptix.CertiAkita.QuadGame
