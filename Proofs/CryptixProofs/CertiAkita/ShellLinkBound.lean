import CryptixProofs.CertiAkita.ShellLinkTrace
import CryptixProofs.CertiAkita.ShellLinkProgress

/-!
# Shell comparison at an adaptively hashed parent

One prover may superpose complete messages with lanes of all derived
child addresses. Both kinds of scalar queries share one oracle.
A failure is either a repeated link from distinct recorded messages
or a touched message whose selected child satisfies that message's
test. The bound covers the union over the adaptive verifier trace.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellLink

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open scoped Classical

set_option exponentiation.threshold 512

variable {α M W : Type} [Fintype M] [DecidableEq M] [Fintype W]
  (p : Plan) (level : M → Level p) (test : M → Stream → Prop)
  (verifier : W → Program p M α) (A : Qrom.Prover (Scalar p M) Digest64 W) (Q Nv : ℕ)

private theorem cost :
    8 * ((2*Q+1+Nv : ℕ) : ℝ)^2 * (1 / 2^265) + 2 * (Nv:ℝ) / 2^512 ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  push_cast
  have qpos : 0 ≤ (Q:ℝ) := Nat.cast_nonneg _
  have vpos : 0 ≤ (Nv:ℝ) := Nat.cast_nonneg _
  have pair := mul_nonneg qpos vpos
  nlinarith

theorem bound (rate : ∀ m, FractionLE (test m) (1/2^265))
    (budget : ∀ w, (verifier w).QueryBound Nv) (range : 2*Q+1+Nv ≤ 2^247) :
    Qrom.probability A Qrom.xor Q (issue p level test verifier) ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  let base : X p M := .inr (⟨0,by cases p <;> simp [Plan.levels]⟩,Digest64.zero)
  have invol (d : Digest64) : Function.Involutive (Qrom.xor d) :=
    fun v => (Qrom.xor d).symm_apply_apply v
  let sim := Qrom.VectorOracle.simulator A Qrom.xor Digest64.zero
  let E := fun w (G : X p M → Stream) => issue p level test verifier w (Function.uncurry G)
  have transfer := Qrom.VectorOracle.probability_eq A Qrom.xor Digest64.zero Qrom.xor_blank invol Q E
  have h := Qrom.database_bound (fun s => widen p (verifier s.2.2)) (fun s G => E s.2.2 G)
    sim (Qrom.VectorOracle.operation Qrom.xor) base (fun _ => Digest64.zero)
    (fun u => funext fun i => Qrom.xor_blank (u i)) (2*Q) Nv
    (fun s => widen_cost p _ (budget s.2.2))
    (fun _ _ fail _ recd => recorded_bad p level test recd fail)
    (progress_small p level test rate _ range)
  have inj : Function.Injective (fun d : Digest64 => fun _ : Fin (2^64) => d) :=
    fun _ _ he => congrFun he 0
  have card := Fintype.card_le_of_injective _ inj
  rw [Qrom.digest_card] at card
  exact (transfer.trans_le h).trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast card : (2:ℝ)^512 ≤ Fintype.card Stream))).trans (cost Q Nv))

theorem covered (P : W → Oracle p M → Prop)
    (included : ∀ w H, P w H → issue p level test verifier w H)
    (rate : ∀ m, FractionLE (test m) (1/2^265))
    (budget : ∀ w, (verifier w).QueryBound Nv) (range : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q P ≤ 17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  refine le_trans ?_ (bound p level test verifier A Q Nv rate budget (by omega))
  unfold Qrom.probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => ?_
  exact Cryptix.CertiFRI.Qrom.measProb_mono (fun a h => included a.2.2 H h) _

end Cryptix.CertiAkita.Shallow.ShellLink
