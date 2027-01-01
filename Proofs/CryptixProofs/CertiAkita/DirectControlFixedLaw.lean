import CryptixProofs.CertiAkita.DirectControlRetry

/-!
# The family of circuits indexed by classical randomness

The mean uses a uniform digest to compare distributions. The
fixed circuit acts directly on the tape entry at each step.
The two experiments agree before applying any event test.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_prod)

theorem split_wait {I Y : Type} [Fintype Y] {m q : ℕ} (pos : 0 < m)
    (S : Law ((I × Fin m) × Digest64) (Option Y))
    (has : Can q S) (mean : Can q (meanStep S)) (R : ℕ) :
    ∃ (T : Law I (Option (Fin m → Y))) (U : Law (I × Coins R) (Option (Fin m → Y))),
      Can (R*q) T ∧ Can (R*q) U ∧
      (∀ i H f, avg (fun t => U (i,t) H f) = T i H f) ∧
      ∀ i H (miss : Fin m → ℝ) (take : Fin m → Y → ℝ),
        (∀ j f, meanStep S (i,j) H f = miss j * f none + ∑ y, take j y * f (some y)) →
        ∀ ys, T i H (fun out => if out = some ys then 1 else 0) =
          wait miss (fun j => take j (ys j)) R := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ m =>
    refine ⟨_,_,Loop.can_program (meanStep S) mean R,Loop.withCoins_can S has R,
      Loop.withCoins_avg S has R,?_⟩
    intro i H miss take
    exact Loop.hit _ mean R i H miss take

variable {W : Type} {a : Profile} {seed : Selector W} {P : W → Hash → Prop} {q : ℕ}
    (j : Judge a seed P q)
variable [Fintype W] (C : Strategy W)

include j in
theorem split_family (R : ℕ) :
    ∃ (T : Law (Ticket a) (Option (Replies W a)))
      (U : Law (Ticket a × Coins R) (Option (Replies W a))),
      Can (R*(C.calls+q)) T ∧ Can (R*(C.calls+q)) U ∧
      (∀ i H f, avg (fun t => U (i,t) H f) = T i H f) ∧ RunFamily C seed P R T := by
  obtain ⟨S,one,mean,rates⟩ := split_step j C
  obtain ⟨T,U,can,ready,same,measure⟩ :=
    split_wait (Fork.Tail.live_width a).1 S one mean R
  refine ⟨T,U,can,ready,same,?_⟩
  intro H d zs
  refine Eq.trans ?_ (measure (ticket a H d) H (miss C seed P H d) (take C seed P H d)
    (rates H d) zs)
  apply congrArg (T (ticket a H d) H)
  funext z
  by_cases e : z = some zs
  · exact (ite_eq_left e).trans (ite_eq_left e).symm
  · exact (ite_eq_right e).trans (ite_eq_right e).symm

include j in
theorem compile_family (R : ℕ) :
    ∃ T : Law (Ticket a) (Option (Replies W a)),
      Can (R*(C.calls+q)) T ∧ RunFamily C seed P R T := by
  obtain ⟨T,_,can,_,_,rates⟩ := split_family j C R
  exact ⟨T,can,rates⟩

end Cryptix.CertiAkita.Direct.Control
