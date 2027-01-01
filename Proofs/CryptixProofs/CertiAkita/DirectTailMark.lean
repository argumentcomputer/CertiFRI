import CryptixProofs.CertiAkita.DirectProductQrom
import CryptixProofs.CertiAkita.DirectTailDegreeBounds
import CryptixProofs.CertiAkita.DirectTailProgramCore
import CryptixProofs.CertiAkita.DirectTailWire

/-!
# Physical marked answers in the packed tail

A fixed profile and the entire framed query recover the header,
including the preceding packed claim. This lets one bound the
fraction of marked answers at each physical address even when
the prover chooses its message after seeing oracle answers.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

abbrev Lanes := Header → ℕ → QuadShell.Challenge

def Intersection (h : Header) (s : Array F) (ch : Lanes) (u : Array F) (q : Query) (x : E) :=
  if q.start then
    ¬Sum.Holds h s (ch h) u ∧
      ¬Wrong (Sum.goal h s (ch h) u x) (beginAt (Sum.goal h s (ch h) u x)) (Tail.variables h.a)
  else Hit (Sum.goal h s (ch h) u q.alpha) (cursor q.cursor) q.low q.high x

def risk (h : Header) (s : Array F) (ch : Lanes) (u : Array F) (q : Query) (d : Digest64) :=
  ∃ x, QuadDraw.draw? d = some x ∧ Intersection h s ch u q x

def marked (a : Profile) (s : Array F) (ch : Lanes) (V : Register)
    (z : Space) (d : Digest64) :=
  ∃ (q : Query) (good : live q) (h : Header), addr q good = z ∧
    header? a h.prev h.bytes = some h ∧ q.pre = h.prior ∧ risk h s ch (V h.next) q d

theorem risk_rate (h : Header) (s : Array F) (ch : Lanes) (u : Array F) (q : Query) :
    FractionLE (risk h s ch u q) (1893/2^280) := by
  by_cases first : q.start = true
  · by_cases possible : Sum.Holds h s (ch h) u
    · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1893/2^280)).mono_left
      rintro d ⟨x,_,hit⟩
      rw [Intersection,ite_eq_left first] at hit
      exact hit.1 possible
    · apply (Sum.false_batch h s (ch h) u possible).mono_left
      rintro d ⟨x,draw,hit⟩
      rw [Intersection,ite_eq_left first] at hit
      exact ⟨x,draw,hit.2⟩
  · have bound := QuadRound.hit_rate (Sum.goal h s (ch h) u q.alpha)
      (cursor q.cursor) q.low q.high
    unfold risk
    simp only [Intersection,ite_eq_right first]
    exact bound.mono_right (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 1893) (by positivity))

theorem rate (a : Profile) (s : Array F) (ch : Lanes) (V : Register) (z : Space) :
    FractionLE (marked a s ch V z) (1893/2^280) := by
  by_cases found : ∃ (q : Query) (good : live q) (h : Header), addr q good = z ∧
      header? a h.prev h.bytes = some h ∧ q.pre = h.prior
  · obtain ⟨q,good,h,rfl,ok,pre⟩ := found
    apply (risk_rate h s ch (V h.next) q).mono_left
    rintro d ⟨r,hr,k,same,other,key,hit⟩
    obtain rfl := recover same
    have eq := prior_inj ok other (pre.symm.trans key)
    rwa [← eq] at hit
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1893/2^280)).mono_left
    rintro d ⟨q,ok,h,same,read,pre,_⟩
    exact found ⟨q,ok,h,same,read,pre⟩

end Cryptix.CertiAkita.Direct.Tail.Replay
