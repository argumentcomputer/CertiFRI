import CryptixProofs.CertiAkita.V7WireAbort
import CryptixProofs.CertiAkita.V7WireMeter

/-!
# Physical query curve with a live-batch residual

The term for any failed rejection sampler is bounded simultaneously.
A physical v7 estimate for the live batch is still needed. The
allowance `N` is explicit and may include additional verifier calls.
There is no substitution of the bank-model verifier charge for a count
of physical calls.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open OuterAir
open Meter (Cost Word)
open Meter.Compile.APQ2 (Processor)

set_option exponentiation.threshold 2048

def share (N : ℕ) := ((N:ℝ)/2^128)^2

theorem share_small {N : ℕ} (cap : N ≤ 2^64) : share N ≤ 1/2^128 := by
  have h : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  calc
    _ ≤ ((2:ℝ)^64/2^128)^2 := by unfold share; gcongr
    _ = _ := by norm_num

theorem price_abort {N : ℕ} (positive : 1 ≤ N) : (1:ℝ)/2^1402 ≤ 1/256 * share N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast positive
  calc
    _ ≤ 1/256 * ((1:ℝ)/2^128)^2 := by norm_num
    _ ≤ _ := by unfold share;gcongr

theorem price_outer {Q N : ℕ} (cost : Q+101 ≤ N) :
    Pinned.target Q ≤ share N := by unfold Pinned.target share;gcongr

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) (Q : ℕ)

def LiveLimit (ε : ℝ) :=
  ∀ (U : Type) [Fintype U] (attempt : U → Option Sponge.Attempt)
    (A : Qrom.Prover (Right sys extra) Reply U),
    Qrom.probability A Qrom.xor Q (live_missing sys extra outside b vk attempt) ≤ ε

theorem with_abort {N : ℕ} (cost : Q+101 ≤ N)
    (live : LiveLimit sys extra b vk outside Q (193/256 * share N)) :
    InnerLimit sys b vk extra outside Q (194/256 * share N) := by
  intro U _ attempt A
  have a := price_abort (N := N) (by omega)
  exact (live_split sys extra outside A Q b vk attempt).trans
    ((add_le_add (live U attempt A) a).trans_eq (by ring))

variable (permit : Public.Statement → Bool) {s : FirstFold.Setup} {ctx : Reply → OuterGkr.Context}
  {table : Public.Resolver} (B : Processor) (A : Strategy sys extra)
  (attempt : Output sys extra → Option Sponge.Attempt)

theorem conditional (body : B.Realizes (Public.extract s ctx table))
    (assigned : Public.Assigned permit s table)
    {cap : Cost} (fit : (Port.cost B A).Fits cap) {N : ℕ}
    (cost : A.calls+101 ≤ N) (bound : N ≤ 2^64)
    (paid : Meter.Matrix.Limit (format sys extra) s cap (41/256 * share N))
    (live : LiveLimit sys extra b vk outside A.calls (193/256 * share N)) :
    A.probability Qrom.xor (attemptBad sys b vk permit s ctx Port.frame attempt extra outside) ≤
      share N ∧ share N ≤ 1/2^128 := by
  have guard := with_abort sys extra b vk outside A.calls cost live
  have reduction := with_inner sys extra B body A fit paid b vk permit attempt outside assigned guard
  refine ⟨reduction.trans ?_,share_small bound⟩
  have h := mul_le_mul_of_nonneg_left (price_outer cost) (by positivity : (0:ℝ) ≤ 21/256)
  exact (add_le_add (add_le_add le_rfl h) le_rfl).trans_eq (by ring)

end Cryptix.CertiAkita.V7.WireHash
