import CryptixProofs.CertiAkita.LinkCoinPrices
import CryptixProofs.CertiAkita.LinkCoinSplit

/-!
# All linked challenges on one 512-bit random function

The measurement chooses the four sections of the submitted packet.
For a fixed commitment interpretation, a failed column conclusion
requires either an opening error or one of four priced events. All
probabilities concern that same prover and that same oracle. There
is no independence assumption on the submitted reports or nonce.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Space)
open LinkPath (Source Hash)
open WideAir (Public)
open LinkCheck (Packet)
open Qrom (Prover probability xor probability_split)
open scoped Classical
set_option exponentiation.threshold 512

variable {X : Source} {A : WhirHashOracle} {x : Public} {b : Packet} {H : Hash}

theorem failure_cases (bad : Failure X A x b H) :
    OpeningError X A x b H ∨ SumError X A x b H ∨ GoldError X A x b H ∨
      SignError X A x b H ∨ ReportError X A x b H := by
  obtain ⟨o,t,c,⟨a,run⟩,failed⟩ := bad
  by_cases wrong : LinkPath.OpeningError X o t
  · exact .inl ⟨o,t,c,⟨a,run⟩,wrong⟩
  right
  by_cases miss : LinkCombined.SumcheckMiss t (LinkPath.matrix X o.pcs.root t)
      (LinkCombined.atWeight t a (probes (signStream.view H) t))
  · exact .inl ⟨o,t,c,a,run,miss⟩
  exact .inr (split run X failed wrong miss)

variable {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle) (x : Public)
    (bytes : W → Packet) (C : Prover Space Digest64 W) (Q : ℕ)

private theorem union {P R : W → Hash → Prop} {p r : ℝ}
    (a : probability C xor Q P ≤ p) (b : probability C xor Q R ≤ r) :
    probability C xor Q (fun w H => P w H ∨ R w H) ≤ p+r :=
  (probability_split C xor Q _ P R (fun _ _ h => h)).trans (add_le_add a b)

theorem reduction :
    probability C xor Q (fun w => Failure X A x (bytes w)) ≤
      probability C xor Q (fun w => OpeningError X A x (bytes w)) + cost Q := by
  have sample := union C Q (gold_bound X A x bytes C Q)
    (union C Q (sign_bound X A x bytes C Q) (report_bound X A x bytes C Q))
  have rest := union C Q (sum_bound X A x bytes C Q) sample
  exact (probability_split C xor Q _ _ _ (fun _ _ => failure_cases)).trans (add_le_add le_rfl rest)

theorem explicit_reduction (small : Q+36 ≤ 2^64) :
    probability C xor Q (fun w => Failure X A x (bytes w)) ≤
      probability C xor Q (fun w => OpeningError X A x (bytes w)) +
        ((Q+36 : ℕ):ℝ)^2 / 2^107 :=
  (reduction X A x bytes C Q).trans (add_le_add le_rfl (cost_le Q small))

end Cryptix.CertiAkita.LinkCoin
