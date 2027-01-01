import CryptixProofs.CertiAkita.QuadCubeData
import CryptixProofs.CertiAkita.QuadDraw
import Cryptix.CertiAkita.QuadWire

/-!
# A false-to-true transition in the quadratic sumcheck

The missing linear coefficient is determined by the two endpoints.
The comparison polynomial at a fixed prefix can therefore agree
with an incorrect round on at most two extension elements.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadRound

open QuadField (E L model)
open QuadCube (LowDegree cube)
open Polynomial (C X)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

structure Target where
  n : ℕ
  initial : E
  table : List L → L

structure Cursor where
  point : List L
  value : E

def beginAt (t : Target) : Cursor := ⟨[],t.initial⟩

def step (s : Cursor) (a b r : E) : Cursor :=
  ⟨s.point ++ [model r],QuadWire.update s.value a b r⟩

def Wrong (t : Target) (s : Cursor) (remaining : ℕ) :=
  model s.value ≠ cube t.table remaining s.point

def Hit (t : Target) (s : Cursor) (a b r : E) :=
  LowDegree t.n t.table ∧ ∃ j, s.point.length + (j+1) = t.n ∧
    Wrong t s (j+1) ∧ ¬Wrong t (step s a b r) j

def poly (s : Cursor) (a b : E) : Polynomial L :=
  C (model a) + X * (C (model s.value - model a - model a - model b) + X * C (model b))

theorem eval (s : Cursor) (a b r : E) :
    (poly s a b).eval (model r) = model (step s a b r).value := by
  simp only [poly,step,QuadWire.update,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,QuadField.model_add,QuadField.model_mul,QuadField.model_sub]

theorem ends (s : Cursor) (a b : E) :
    (poly s a b).eval 0 + (poly s a b).eval 1 = model s.value := by
  simp [poly]

theorem degree (s : Cursor) (a b : E) : (poly s a b).natDegree ≤ 2 := by
  unfold poly
  compute_degree!

set_option exponentiation.threshold 512

theorem hit_rate (t : Target) (s : Cursor) (a b : E) :
    FractionLE (fun d : Digest64 => ∃ r, QuadDraw.draw? d = some r ∧ Hit t s a b r)
      (2 / 2^280) := by
  by_cases has : ∃ r, Hit t s a b r
  · obtain ⟨_,good,j,len,wrong,_⟩ := has
    obtain ⟨q,deg,ev⟩ := good s.point j len
    have ne : poly s a b ≠ q := by
      intro same
      apply wrong
      rw [← ends s a b,same,ev,ev,cube]
    have rate := QuadDraw.collision_rate _ _ 2 (degree s a b) deg ne
    rw [Nat.cast_ofNat] at rate
    apply rate.mono_left
    rintro d ⟨r,read,_,j',he,_,correct⟩
    obtain rfl : j' = j := by omega
    refine ⟨r,read,?_⟩
    rw [eval,ev]
    exact not_ne_iff.mp correct
  · refine (FractionLE.false.mono_left ?_).mono_right (by positivity)
    rintro d ⟨x,_,hit⟩
    exact has ⟨x,hit⟩

end Cryptix.CertiAkita.QuadRound
