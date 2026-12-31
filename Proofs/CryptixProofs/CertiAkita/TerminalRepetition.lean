import Cryptix.CertiAkita.TerminalRequest
import CryptixProofs.CertiAkita.TerminalDraw
import CryptixProofs.CertiAkita.VectorOracle

/-!
# Adaptive terminal soundness with separately indexed word queries

A terminal statement and a single nonce determine the same key in
every slot. The adversary sees a word oracle and can query arbitrary
slot indices coherently. Only the analysis groups the answers into a
vector. A missing weak opening restricts each slot to at most half
of the original word space.
-/

noncomputable section

namespace Cryptix.CertiAkita.TerminalBatch

open Cryptix.CertiFRI.Oracle TerminalExtract
open scoped Classical
set_option exponentiation.threshold 512

/-- Uniform counting on the entire function space. -/
private theorem product_rate {Y : Type} [Fintype Y] (p : Y → Prop)
    (rate : FractionLE p (1/2)) (k : ℕ) :
    FractionLE (fun v : Fin k → Y => ∀ i, p (v i)) (1 / 2^k) := by
  obtain ⟨s,hs,covers⟩ := rate
  refine ⟨Fintype.piFinset (fun _ : Fin k => s), ?_, ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hs k
    simpa only [mul_pow, div_pow, one_pow] using h
  · intro v hv
    exact Fintype.mem_piFinset.mpr fun i => covers _ (hv i)

variable {q : ℕ} [NeZero q]

/-- This equation connects the executable decoder to the certified
support bound on all 256 possible block positions. -/
theorem check_eq (st : Statement q) (w : Word) (z : Response q) :
    check st w z = TerminalExtract.check st (OracleReplay.Tagged.finalChallenge st w) z := rfl

def rare (st : Statement q) {k : ℕ} (answers : Fin k → Word) : Prop :=
  (¬ ∃ o, WeakOpening st o) ∧
    ∀ i, possible st (OracleReplay.Tagged.finalChallenge st (answers i))

theorem rare_rate (st : Statement q) (half : Fin q) (hh : half+half = 1)
    (width : st.params.count ≤ 256) (k : ℕ) :
    FractionLE (fun answers : Fin k → Word => rare st answers) (1 / 2^k) := by
  by_cases haveOpening : ∃ o, WeakOpening st o
  · exact (FractionLE.false.mono_left fun _ h => h.1 haveOpening).mono_right (by positivity)
  have rate := OracleReplay.Tagged.missing_word_rate st width half hh haveOpening
  exact (product_rate _ rate k).mono_left fun _ h => h.2

/-- The terminal error budget includes the two-query simulation overhead
and the recording cost of the simulated vector query. -/
def error (k Q : ℕ) : ℝ :=
  16 * ((2*Q+2 : ℕ) : ℝ)^2 * (1 / 2^k) + 2 / (Fintype.card (Fin k → Word) : ℝ)

theorem error_128 (Q : ℕ) {k : ℕ} (hk : 264 ≤ k) :
    error k Q ≤ (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  let n := ((Q+1 : ℕ) : ℝ)
  have one : 1 ≤ n := by unfold n; exact_mod_cast Nat.succ_pos Q
  have sq : 1 ≤ n^2 := one_le_pow₀ one
  have eq : ((2*Q+2 : ℕ) : ℝ) = 2*n := by unfold n; push_cast; ring
  have card : (2:ℝ)^512 ≤ Fintype.card (Fin k → Word) := by
    rw [Fintype.card_fun,Fintype.card_fin,OracleReplay.Tagged.word_card]
    exact_mod_cast (show (2:ℕ)^512 ≤ (2^512)^k by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)^512)
        (by omega : 1 ≤ k))
  unfold error
  rw [eq]
  calc
    _ ≤ 16*(2*n)^2 * (1/2^264) + 2/2^512 * n^2 := by
      refine add_le_add ?_ (le_trans ?_ (le_mul_of_one_le_right (by positivity) sq))
      · exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)) (by positivity)
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) card
    _ = (64*(1/2^264) + 2/2^512) * n^2 := by ring
    _ ≤ (1/(2^128)^2/2) * n^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg n)
    _ = (n/2^128)^2/2 := by ring

variable (p : Params q) (tries k : ℕ)

def defaultKey : Key p tries :=
  (((0,0),(0,0,fun _ => 0),0,(0,0),fun _ => (0,0),0,fun _ => (0,0,0),0),
    fun _ => (0,0),fun _ => (0,0),(0,0,fun _ => 0),0)

theorem adaptive_bound {W : Type} [Fintype W]
    (select : W → Key p tries) (half : Fin q) (hh : half+half = 1) (width : 2^p.tail ≤ 256)
    (A : Qrom.Prover (Key p tries × Fin k) Word W)
    (op : Word → Equiv.Perm Word) (hop : ∀ u, op u (0,0) = u)
    (inv : ∀ u, Function.Involutive (op u)) (Q : ℕ) :
    Qrom.probability A op Q (fun w H =>
      rare (statement p tries (select w)) (fun i => H (select w,i))) ≤ error k Q := by
  have bound (x : Key p tries) : (statement p tries x).params.count ≤ 256 := by
    simpa only [statement,Statement.params,Params.count,List.length_ofFn] using width
  exact Qrom.vector_query_bound select (fun x => rare (statement p tries x))
    (fun x => rare_rate _ half hh (bound x) k) (by positivity)
    A op (defaultKey p tries) (0,0) hop inv Q

end Cryptix.CertiAkita.TerminalBatch
