import CryptixProofs.CertiAkita.QuadSuccessorSumPolynomial

/-!
# One marked draw for a false sum-check

A false batch of initial claims can agree with the true batch
only at a root of a nonzero polynomial. An incorrect running
claim can become correct only at an intersection of different
round polynomials. The work predicate is part of the draw.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

variable {n : ℕ}

def Hit (t : Table n) (s : Stage) (b : E) (c : Cursor) (terms : List E) (x : E) : Prop :=
  match terms with
  | [] => ¬ Matching s.initial (applyTable s.phase t) s.target ∧ Correct s t x (beginAt s x) n
  | a :: hi => ∃ k, c.point.length+(k+1) = n ∧ ¬ Correct s t b c (k+1) ∧
      Correct s t b (advance c a hi x) k

def Mark (t : Table n) (s : Stage) (b : E) (c : Cursor) (terms : List E) (d : Digest64) :=
  ∃ x, QuadDraw.draw? d = some x ∧ Hit t s b c terms x

set_option exponentiation.threshold 512

theorem mix_rate (t : Table n) (s : Stage) (b : E) (c : Cursor) (size : s.target.length = n) :
    FractionLE (Mark t s b c []) (9/2^280) := by
  by_cases eq : mixPoly (supplied s) = mixPoly (expected s t)
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 9/2^280)).mono_left
    rintro d ⟨x,_,hit⟩
    exact hit.1 (fun j => congrFun (mix_injective eq) j)
  · have deg (v) : (mixPoly v).natDegree ≤ 9 := (mix_degree v).trans (by decide)
    have rate := QuadDraw.collision_rate _ _ 9 (deg _) (deg _) eq
    rw [Nat.cast_ofNat] at rate
    apply rate.mono_left
    rintro d ⟨x,hx,hit⟩
    exact ⟨x,hx,(start_correct _ _ _ size).mp hit.2⟩

theorem round_rate (t : Table n) (s : Stage) (b : E) (c : Cursor)
    (a : E) (hi : List E) (count : (a::hi).length = s.phase.degree) :
    FractionLE (Mark t s b c (a::hi)) (9/2^280) := by
  by_cases has : ∃ x, Hit t s b c (a::hi) x
  · obtain ⟨x,k,len,wrong,_⟩ := has
    obtain ⟨f,deg,ev⟩ := round_degree s t b (c.point.map model) k []
    simp only [List.append_nil] at ev
    have ne : sent c a hi ≠ f := by
      intro eq
      apply wrong
      rw [Correct,← sent_ends c a hi,eq,ev,ev,cube]
    have max : s.phase.degree ≤ 9 := by cases s.phase <;> decide
    have degree : (sent c a hi).natDegree ≤ 9 :=
      (sent_degree c a hi).trans (count.trans_le max)
    have bound := QuadDraw.collision_rate _ _ 9 degree (deg.trans max) ne
    rw [Nat.cast_ofNat] at bound
    apply bound.mono_left
    rintro d ⟨r,read,j,jlen,_,ok⟩
    obtain rfl : j = k := by omega
    refine ⟨r,read,?_⟩
    rw [sent_eval,ev]
    simpa only [Correct,advance,List.map_append,List.map_cons,List.map_nil] using ok
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 9/2^280)).mono_left
    rintro d ⟨x,_,hit⟩
    exact has ⟨x,hit⟩

theorem marked_rate (t : Table n) (s : Stage) (b : E) (c : Cursor) (terms : List E)
    (size : s.target.length = n) (count : terms.length = 0 ∨ terms.length = s.phase.degree) :
    FractionLE (Mark t s b c terms) (9/2^280) := by
  cases terms with
  | nil => exact mix_rate t s b c size
  | cons a hi => exact round_rate t s b c a hi (count.resolve_left (by simp))

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
