import CryptixProofs.CertiAkita.LinkPathBound
import CryptixProofs.CertiAkita.LinkDigestSpace

/-!
# A single bounded space of personalized 512-bit digest queries

One application uses at most 32 rounds. The verifier query allowance
in this estimate is for recording a selected chain after the prover
measurement. All other verifier and extraction costs remain separate.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Space place blake)
open LinkCheck (Packet)
open WideAir (Public)
open Qrom (probability Prover xor)
open scoped Classical
set_option exponentiation.threshold 512

abbrev Hash := Space → Digest64

def run (H : Hash) (A : WhirHashOracle) (x : Public) (b : Packet) :=
  verify (H ∘ place) A x b

theorem run_blake (A : WhirHashOracle) (x : Public) (b : Packet) :
    run blake A x b = b.run A x := by
  rw [run,LinkDigest.place_hash,concrete]

variable {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle)
  (x : Public) (bytes : W → Packet) (C : Prover Space Digest64 W) (Q : ℕ)

theorem price_sum :
    probability C xor Q (fun w H => SumError X A x (bytes w) (H ∘ place)) ≤ cost Q :=
  ambient_sum Q place C (fun _ => ⟨X,A,x,bytes⟩)

theorem price_columns :
    probability C xor Q (fun w H => Failure X A x (bytes w) (H ∘ place)) ≤
      probability C xor Q (fun w H => Residual X A x (bytes w) (H ∘ place)) + cost Q :=
  ambient_reduction Q place C (fun _ => ⟨X,A,x,bytes⟩)

theorem price_columns_explicit (small : Q+36 ≤ 2^64) :
    probability C xor Q (fun w H => Failure X A x (bytes w) (H ∘ place)) ≤
      probability C xor Q (fun w H => Residual X A x (bytes w) (H ∘ place)) +
        (((Q+36 : ℕ):ℝ)^2 / 2^108 + 286720 / 2^512) := by
  rw [← cost_eq Q small]
  exact price_columns X A x bytes C Q

end Cryptix.CertiAkita.LinkPath
