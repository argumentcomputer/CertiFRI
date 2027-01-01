import CryptixProofs.CertiAkita.DirectRangeDigits
import CryptixProofs.CertiAkita.QuadSuccessorProbe

/-!
# One set of marked physical inputs for probes and both sum-checks

The registry is indexed by the layout and the 256-byte commitment.
The selected vector is identical in all three tests. The set of marks
is independent of any measured proof and contains the actual work
predicate on each draw.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadField (p F K L E scalar model)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)
open LinkDigest (Space blake)
open Reduction (RangeContext Stage Cursor Phase Claims)
open scoped Classical

open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (rangePoint sumDraw sumRounds stage? reduce? sumSize span stride
  weight mix applyGate values? update)
open OracleReplay (trace trace_bind)
open TraceLine (Hash)

open QuadSuccessor.Radix16
open QuadSuccessor.Nibble (Table value Live Clear)
open QuadSuccessor (negativeBit)

abbrev Register := Shape → Image → Array F

def Hit (s : Shape) (u : Array F) (draw : Draw) (x : E) : Prop :=
  match draw with
  | .point xs =>
      Live (errors s u) (xs.map model) ∧
      ¬Live (errors s u) (xs.map model ++ [model x])
  | .sum _ a b c ts => RangeSum.Hit (grid s u a.phase) (spec a) b (state c) ts x

def Risk (s : Shape) (u : Array F) (draw : Draw) (d : Digest64) :=
  ∃ x, QuadDraw.draw? d = some x ∧ Hit s u draw x

def marked (V : Register) (z : Space) (d : Digest64) :=
  ∃ (s : Shape) (q : Query) (ok : q.Live s), addr s q ok = z ∧ Risk s (V s q.h.next) q.draw d

set_option exponentiation.threshold 512

theorem risk_rate (s : Shape) (u : Array F) (draw : Draw) (fits : draw.Fits s.n) :
    FractionLE (Risk s u draw) (9/2^280) := by
  cases draw with
  | point xs =>
    let v : QuadSuccessor.Nibble.View := ⟨s.n,errors s u,xs.map model⟩
    have small := QuadSuccessor.Nibble.rate v
    refine (small.mono_right (by norm_num : (1:ℝ)/2^280 ≤ 9/2^280)).mono_left ?_
    rintro d ⟨x,read,before,after⟩
    exact ⟨show (xs.map model).length < s.n by rw [List.length_map];exact fits,
      before,x,read,after⟩
  | sum prev a b c ts =>
    obtain ⟨_,len,_,count⟩ := fits
    have fit : ts.length = 0 ∨ ts.length = (spec a).phase.degree := by
      change _ ∨ ts.length = (phase a.phase).degree
      rwa [same_degree]
    exact RangeSum.marked_rate (grid s u a.phase) (spec a) b (state c) ts len fit

theorem marked_rate (V : Register) (z : Space) : FractionLE (marked V z) (9/2^280) := by
  by_cases found : ∃ (s : Shape) (q : Query) (ok : q.Live s), addr s q ok = z
  · obtain ⟨s,q,ok,rfl⟩ := found
    apply (risk_rate s (V s q.h.next) q.draw ok.2.2).mono_left
    rintro d ⟨t,r,hr,eq,hit⟩
    obtain ⟨rfl,row,same⟩ := addr_inj eq
    rwa [row,same] at hit
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 9/2^280)).mono_left
    rintro d ⟨s,q,ok,eq,_⟩
    exact found ⟨s,q,ok,eq⟩

variable {V : Register} {H : Hash} {s : Shape} {α β : Type}

def Clean (V : Register) (H : Hash) (v : Program α) :=
  ∀ z d, (z,d) ∈ trace H v → ¬marked V z d

theorem Clean.ask {q : Query} {k : E → Program α} {x : α}
    (clean : Clean V H (DigitCheck.ask s q k)) (ok : (DigitCheck.ask s q k).run H = some x) :
    ∃ t, (k t).run H = some x ∧ Clean V H (k t) ∧ ¬Hit s (V s q.h.next) q.draw t := by
  by_cases live : q.Live s
  · rw [DigitCheck.ask,dite_eq_left live,OracleComp.run_queryBind] at ok
    unfold Clean at clean
    rw [DigitCheck.ask,dite_eq_left live,trace] at clean
    cases draw : QuadDraw.draw? (H (addr s q live)) with
    | none => rw [draw] at ok;cases ok
    | some t =>
      simp only [draw] at ok clean
      exact ⟨t,ok,fun z d mem => clean _ _ (List.mem_cons_of_mem _ mem),
        fun hit => clean _ _ List.mem_cons_self ⟨s,q,live,rfl,t,draw,hit⟩⟩
  · rw [DigitCheck.ask,dite_eq_right live,OracleComp.run_pure] at ok
    contradiction

theorem Clean.bind {v : Program α} {k : α → Program β} {x : β}
    (clean : Clean V H (andThen? v k)) (ok : (andThen? v k).run H = some x) :
    ∃ a, v.run H = some a ∧ Clean V H v ∧ (k a).run H = some x ∧ Clean V H (k a) := by
  rw [run_next] at ok
  obtain ⟨a,va,ka⟩ := Option.bind_eq_some_iff.mp ok
  unfold Clean andThen? at clean
  rw [trace_bind,va] at clean
  exact ⟨a,va,fun z d mem => clean z d (List.mem_append_left _ mem),ka,
    fun z d mem => clean z d (List.mem_append_right _ mem)⟩

end Cryptix.CertiAkita.Direct.DigitCheck
