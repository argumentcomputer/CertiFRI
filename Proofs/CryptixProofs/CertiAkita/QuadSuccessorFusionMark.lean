import CryptixProofs.CertiAkita.QuadSuccessorFusionAddress

/-!
# Price of a marked batching or product query

The polynomial at the batching message has degree at most 1893.
The actual product rounds have degree at most two. A prior packet
determines a single instance and successor vector in the fixed
experiment.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space payload put put_size put_inj)
open Fp128 (le le_size)
open Qrom (Prover probability xor)
open RangeSum (PacketData)
open scoped Classical

open QuadRound (Wrong Target Cursor Hit beginAt step)
open OracleReplay (trace)
open RangeSum (Program)

structure Trial where
  problem : Instance
  vector : Array F

abbrev Directory := Prior → Option Trial

def Trial.goal (t : Trial) (α : E) := t.problem.test t.vector (model α)

def Trial.Bad (t : Trial) (first : Bool) (α claim : E) (xs : List L)
    (low high : E) (x : E) : Prop :=
  if first then
    t.vector.size ≤ t.problem.Width ∧ ¬t.problem.Holds t.vector ∧
      ¬Wrong (t.goal x) (beginAt (t.goal x)) (t.goal x).n
  else Hit (t.goal α) ⟨xs,claim⟩ low high x

def Trial.Miss (t : Trial) (z : KeyData) (d : Digest64) : Prop :=
  ∃ x, QuadDraw.draw? d = some x ∧ t.Bad z.first z.alpha z.claim z.point z.low z.high x

def marked (D : Directory) (q : Space) (d : Digest64) :=
  ∃ z t, addr z = q ∧ D z.prior = some t ∧ t.Miss z d

set_option exponentiation.threshold 512

theorem Trial.rate (t : Trial) (z : KeyData) :
    FractionLE (t.Miss z) (1893/2^280) := by
  cases mode : z.first with
  | false =>
    have bound := QuadRound.hit_rate (t.goal z.alpha) ⟨z.point,z.claim⟩ z.low z.high
    unfold Miss
    simp only [Bad,mode,Bool.false_eq_true,ite_false]
    exact bound.mono_right (by norm_num : (2:ℝ)/2^280 ≤ 1893/2^280)
  | true =>
    by_cases possible : t.vector.size ≤ t.problem.Width ∧ ¬t.problem.Holds t.vector
    · apply (t.problem.false_batch t.vector possible.1 possible.2).mono_left
      rintro d ⟨x,draw,wrong⟩
      rw [Bad,mode,ite_eq_left rfl] at wrong
      exact ⟨x,draw,(t.problem.evaluates _ _ possible.1).mp
        ((t.problem.initial _ possible.1 _).mp wrong.2.2)⟩
    · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1893/2^280)).mono_left
      rintro d ⟨x,_,wrong⟩
      rw [Bad,mode,ite_eq_left rfl] at wrong
      exact possible ⟨wrong.1,wrong.2.1⟩

theorem rate (D : Directory) (q : Space) :
    FractionLE (marked D q) (1893/2^280) := by
  by_cases has : ∃ z t, addr z = q ∧ D z.prior = some t
  · obtain ⟨z,t,rfl,eq⟩ := has
    apply (t.rate z).mono_left
    rintro d ⟨w,s,same,which,hit⟩
    obtain ⟨prior,first,alpha,claim,point,low,high⟩ := recover_data same
    rw [prior,eq] at which
    cases Option.some.inj which
    unfold Trial.Miss at hit
    rwa [first,alpha,claim,point,low,high] at hit
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1893/2^280)).mono_left
    rintro d ⟨z,t,eq,h,_⟩
    exact has ⟨z,t,eq,h⟩

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
