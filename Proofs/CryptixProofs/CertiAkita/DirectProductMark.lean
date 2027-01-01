import CryptixProofs.CertiAkita.DirectProductPrior

/-!
# Product challenge intersections in the complete digest space

A marked answer either cancels a nonzero batched residual or moves
a false partial sum to a correct one. The physical key determines
the test. No independence of the prover output and the oracle is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadSuccessor.Radix16
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open QuadRound (Hit step)

def cursor (c : Cursor) : QuadRound.Cursor := ⟨c.point.map model,c.claim⟩

theorem cursor_advance (c : Cursor) (a b x : E) :
    cursor (advance c a b x) = step (cursor c) a b x := by
  simp only [advance,cursor,step,List.map_append,List.map_cons,List.map_nil]
  rfl

def Intersection (p : Instance) (u : Array F) (q : Query) (x : E) :=
  if q.start then
    u.size = p.layout.active ∧ ¬p.Holds u ∧
      ¬Wrong (p.goal u x) (beginAt (p.goal u x)) (p.layout.n+2)
  else Hit (p.goal u q.alpha) (cursor q.cursor) q.low q.high x

def risk (p : Instance) (u : Array F) (q : Query) (d : Digest64) : Prop :=
  ∃ x, QuadDraw.draw? d = some x ∧ Intersection p u q x

def marked (x : Input) (G : Hash) (e : Edge) (V : TraceLine.Register)
    (z : Space) (d : Digest64) :=
  ∃ (q : Query) (live : q.live e) (p : Instance) (sc : ByteArray),
    addr e q live = z ∧ Registered x G e p sc ∧ q.pre = p.pre sc ∧ risk p (V p.image) q d

set_option exponentiation.threshold 512

theorem risk_rate (p : Instance) (u : Array F) (q : Query)
    (len : p.claims.point.length = p.layout.n) : FractionLE (risk p u q) (1893/2^280) := by
  by_cases first : q.start = true
  · by_cases possible : u.size = p.layout.active ∧ ¬p.Holds u
    · apply (p.false_batch u possible.1 len possible.2).mono_left
      rintro d ⟨x,draw,hit⟩
      rw [Intersection,ite_eq_left first] at hit
      exact ⟨x,draw,hit.2.2⟩
    · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1893/2^280)).mono_left
      rintro d ⟨x,_,hit⟩
      rw [Intersection,ite_eq_left first] at hit
      exact possible ⟨hit.1,hit.2.1⟩
  · have bound := QuadRound.hit_rate (p.goal u q.alpha) (cursor q.cursor) q.low q.high
    unfold risk
    simp only [Intersection,ite_eq_right first]
    exact bound.mono_right (by norm_num : (2:ℝ)/2^280 ≤ 1893/2^280)

theorem rate (x : Input) (G : Hash) (e : Edge) (V : TraceLine.Register) (z : Space) :
    FractionLE (marked x G e V z) (1893 / 2^280) := by
  by_cases found : ∃ (q : Query) (live : q.live e) (p : Instance) (sc : ByteArray),
      addr e q live = z ∧ Registered x G e p sc ∧ q.pre = p.pre sc
  · obtain ⟨q,live,p,sc,rfl,hp,pre⟩ := found
    apply (risk_rate p (V p.image) q hp.count).mono_left
    rintro d ⟨r,ok,t,bs,same,ht,pt,hit⟩
    obtain rfl := (recover same).1
    have eq := prior_unique hp ht (pre.symm.trans pt)
    rwa [← eq] at hit
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1893/2^280)).mono_left
    rintro d ⟨q,ok,p,sc,same,hp,pre,_⟩
    exact found ⟨q,ok,p,sc,same,hp,pre⟩

end Cryptix.CertiAkita.Direct.Product
