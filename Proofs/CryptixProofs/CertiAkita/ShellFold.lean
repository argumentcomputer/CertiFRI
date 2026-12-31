import CryptixProofs.CertiAkita.ShellLinear
import CryptixProofs.CertiAkita.Shallow
import CryptixProofs.CertiAkita.VectorOracle

/-!
# Linear fold soundness for one adaptively selected shell site

A site is a level and a transcript digest. Each lane uses the existing
Shallow input and BLAKE2b personalization. The adversary has indexed
quantum access to every lane of every site, and selects a site only
after its queries. The linear coefficients and target must be fixed at
each site before the oracle is sampled.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open Separation.Shell (Blocks equation)
open scoped Classical
set_option exponentiation.threshold 512

abbrev Site (p : Plan) := Fin p.levels.length × Digest64
abbrev Lane (p : Plan) := Site p × Fin (2^64)

def address (p : Plan) : Lane p ≃ Key p where
  toFun k := (k.1.1,k.2,k.1.2)
  invFun k := ((k.1,k.2.2),k.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem lane_injective (p : Plan) : Function.Injective (input p ∘ address p) :=
  fun _ _ h => (address p).injective (input_injective p h)

def atSite (p : Plan) (x : Site p) : Profile := p.levels.get x.1

theorem deployed (p : Plan) (k : Lane p) :
    draw (atSite p k.1) (blake p (address p k)) = challenge p (address p k) := rfl

structure Test (p : Profile) where
  size : ℕ
  fits : size ≤ 2^64
  coefficients : Blocks p size
  target : Poly q p.d

def Test.holds {p : Profile} (t : Test p) (ds : Fin (2^64) → Digest64) :=
  equation p t.coefficients t.target (ds ∘ Fin.castLE t.fits)

theorem Test.rate {p : Profile} (t : Test p) : FractionLE t.holds (1/(2:ℝ)^265) := by
  have inj : Function.Injective (Fin.castLE t.fits) := by
    intro i j h
    have eq := congrArg (fun k : Fin (2^64) => k.val) h
    exact Fin.ext eq
  have h := (Separation.Shell.rate p t.coefficients t.target).comap
    (Balanced.precomp_injective inj)
  exact h.mono_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) p.min_bits))

variable {W : Type} [Fintype W] (p : Plan)
  (tests : ∀ x : Site p, Test (atSite p x)) (output : W → Site p)
  (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

def collision (w : W) (H : Lane p → Digest64) :=
  (tests (output w)).holds (fun i => H (output w,i))

private theorem cost (n : ℕ) :
    16 * ((2*n+2 : ℕ) : ℝ)^2 * (1 / 2^265) + 2 / 2^512 ≤
      33/256 * (((n+1:ℕ):ℝ) / 2^128)^2 := by
  push_cast
  have nonneg : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  nlinarith

theorem fold_bound :
    Qrom.probability A Qrom.xor Q (collision p tests output) ≤
      33/256 * (((Q+1:ℕ):ℝ) / 2^128)^2 := by
  let base : Site p := (⟨0,by cases p <;> simp [Plan.levels]⟩,Digest64.zero)
  have invol (d : Digest64) : Function.Involutive (Qrom.xor d) :=
    fun v => (Qrom.xor d).symm_apply_apply v
  have h := Qrom.vector_query_bound output (fun x => (tests x).holds)
    (fun x => (tests x).rate) (by positivity) A Qrom.xor base Digest64.zero Qrom.xor_blank invol Q
  have inj : Function.Injective (fun d : Digest64 => fun _ : Fin (2^64) => d) :=
    fun _ _ he => congrFun he 0
  have card := Fintype.card_le_of_injective _ inj
  rw [Qrom.digest_card] at card
  exact (h.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast card : (2:ℝ)^512 ≤ Fintype.card (Fin (2^64) → Digest64))))).trans (cost Q)

theorem fold_at_64 (budget : Q+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (collision p tests output) ≤ 1/2^130 := by
  have limit : ((Q+1:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast budget
  refine (fold_bound p tests output A Q).trans ?_
  calc
    _ ≤ 33/256 * ((2:ℝ)^64 / 2^128)^2 := by gcongr
    _ ≤ _ := by norm_num

end Cryptix.CertiAkita.Shallow
