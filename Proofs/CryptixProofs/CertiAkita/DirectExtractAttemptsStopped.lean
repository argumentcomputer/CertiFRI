import CryptixProofs.CertiAkita.DirectExtractAttemptsFailures

/-!
# A physical branch witness at the shared stopping time

The exact transcript keeps the failed draws instead of replacing
their callbacks by average query traffic. A positive-mass success
history is charged for every failure before the terminal success on
each coordinate. The same global resource cap holds for arbitrary
histories, including those which stop without any successful output.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Attempts

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy keyWidth refreshTicks)
open Extract (Site Draw Replies)
open Shallow.ShellAdvantage.Shared (Delays count)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg)

variable {W : Type} [Fintype W] (v : Site) (A : Strategy W) (C : Callback W)
    (H : Hash) {R : ℕ} (d : Delays v.width R) (w : W) (zs : Replies W v)
    (bad : Misses W v d)

/-- The full operational record. The final attempt on each coordinate
is the retained answer. Earlier trials can have any measured word. -/
def attempts : History W v where
  used i := (d i).val + 1
  attempts i := Fin.lastCases (zs i) (bad i)

theorem stopped (nz : paths v A C H d w zs bad ≠ 0) :
    count d ≤ R ∧ C.result w H = true ∧
      ∀ i, passes v C H i (zs i) ∧ ∀ j, ¬passes v C H i (bad i j) := by
  unfold paths at nz
  split at nz
  · next room =>
    have first := left_ne_zero_of_mul nz
    rw [initial_eq] at first
    have h := Extract.anchor_ok A.prover A.calls C.pass H w first
    refine ⟨room,by rw [C.result_eq];exact h,?_⟩
    intro i
    have term := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) i (Finset.mem_univ i)
    constructor
    · by_contra miss
      have ok := right_ne_zero_of_mul term
      rw [accepted,ite_eq_right miss] at ok
      exact ok rfl
    · intro j yes
      have earlier := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul term) j (Finset.mem_univ j)
      rw [failed,ite_eq_left yes] at earlier
      exact earlier rfl
  · exact (nz rfl).elim

theorem charged (nz : paths v A C H d w zs bad ≠ 0) :
    let z := attempts v d zs bad
    (session v A C H w z).Fits (reserve v A C R) ∧
    (session v A C H w z).calls =
      A.calls + (C.trail w H).log.length +
      (v.width + ∑ i, ∑ j, (A.calls + active v C H z i j)) ∧
    (session v A C H w z).time =
      (anchor A C w H).time + 1 +
      (Meter.bits W + (cacheCost v).time + ∑ i, ∑ j, (candidate v A C H z i j).time) := by
  obtain ⟨cap,run,_⟩ := stopped v A C H d w zs bad nz
  let z := attempts v d zs bad
  refine ⟨fits v A C H w z cap,?_,?_⟩
  · rw [exact_calls,ite_eq_left run]
  · rw [session,ite_eq_left run]
    rfl

/-- Keep only physical runs on which all attempted callbacks, the
independent preparations and the cache window are within their shared cap. -/
def certified (R : ℕ) :=
  avg fun G : Hash => ∑ d : Delays v.width R, ∑ w, ∑ zs, ∑ bad : Misses W v d,
    if (session v A C G w (attempts v d zs bad)).Fits (reserve v A C R)
    then paths v A C G d w zs bad else 0

theorem certified_eq (R : ℕ) : certified v A C R = collected v A C R := by
  rw [certified,expanded]
  apply congrArg avg
  funext G
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun zs _ => Finset.sum_congr rfl fun bad _ => ?_
  split
  · rfl
  · next no =>
    exact Eq.symm (Classical.byContradiction fun nz =>
      no (charged v A C G d w zs bad nz).1)

theorem shared (pos : 0 < R) :
    A.probability Qrom.xor C.pass ≤ certified v A C R +
      (Extract.loss + 1/(R:ℝ))*Extract.occupied A.prover A.calls v C.pass := by
  rw [certified_eq]
  exact operational v A C R pos

/-- Both folds pay for one original digest per axis when each is
visited once. No challenge is prefetched per retry. -/
theorem direct_window (a : Profile) (x y : Digest64) :
    let n := (cacheCost ⟨.first,a,x⟩).calls + (cacheCost ⟨.second,a,y⟩).calls
    n = if a = .c30 then 1280 else 640 := by
  change a.width + Second.blocks a = if a = .c30 then 1280 else 640
  cases a <;> decide +kernel

end Cryptix.CertiAkita.Direct.Attempts
