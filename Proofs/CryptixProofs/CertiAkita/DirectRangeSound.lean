import CryptixProofs.CertiAkita.DirectRangeMark

/-!
# From five authenticated evaluations to all digit bounds

Read the sum-checks backwards, first linking the digit table to its
squares and then testing the square table for the signed alphabet.
The point sampler prices any loss of a nonzero residual along its
actual oracle path. No adaptive prover is assumed to sample honestly.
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

variable {s : Shape} {V : Register} {H : Hash} {h : RangeContext} {raw : ByteArray}
  {a : Stage} {b : E} {off n : Nat} {c stop : Cursor} {last : Claims}

theorem clean_point {xs tau : List E} (len : xs.length + n = s.n)
    (clean : Clean V H (collect s h n xs)) (yes : (collect s h n xs).run H = some tau)
    (zero : ∀ j, value (errors s (V s h.next)) j (tau.map model) = 0) :
    ¬Live (errors s (V s h.next)) (xs.map model) := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = tau := Option.some.inj yes
    rintro ⟨j,ys,width,ne⟩
    rw [List.length_map] at width
    have empty : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [eq,empty,List.append_nil] at ne
    exact ne (zero j)
  | succ n ih =>
    rw [collect] at clean yes
    obtain ⟨x,rest,safe,avoid⟩ := clean.ask yes
    have good := ih (xs:=xs++[x]) (by simp;omega) safe rest
    rw [List.map_append,List.map_cons,List.map_nil] at good
    exact fun live => avoid ⟨live,good⟩

def TrueAt (s : Shape) (u : Array F) (a : Stage) (b : E) (c : Cursor) (n : Nat) :=
  RangeSum.Correct (spec a) (grid s u a.phase) b (state c) n

theorem clean_steps (len : c.point.length + n = s.n)
    (clean : Clean V H (steps s h raw a b n off c))
    (yes : (steps s h raw a b n off c).run H = some stop)
    (correct : TrueAt s (V s h.next) a b stop 0) :
    TrueAt s (V s h.next) a b c n := by
  induction n generalizing off c with
  | zero =>
    have eq : c = stop := Option.some.inj yes
    rwa [eq]
  | succ n ih =>
    rw [steps] at clean yes
    split at yes
    · next v hi rv rh =>
      rw [rv,rh] at clean
      obtain ⟨r,rest,safe,avoid⟩ := clean.ask yes
      have good := ih (c:=advance c v hi r) (by simp [advance];omega) safe rest
      rw [TrueAt,same_update] at good
      by_contra wrong
      exact avoid ⟨n,len,wrong,good⟩
    · cases yes

theorem finish_correct {u : Array F} (yes : finish raw off a b c = some last)
    (good : RangeSum.Matching last.values (grid s u a.phase) last.point) : TrueAt s u a b c 0 := by
  obtain ⟨v,_,yes⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨_,pass,done⟩ := Option.bind_eq_some_iff.mp yes
  obtain rfl := Option.some.inj done
  have eq : c.claim = weight a.target c.point * mix b (applyGate a.phase v) := by
    unfold guard at pass
    split at pass
    · assumption
    · cases pass
  have matched (j : Fin 5) : model (v j) = value (grid s u a.phase) j (c.point.map model) := good j
  have same (w : Reduction.Values) : mix b w = RangeSum.mix b w := rfl
  simp only [TrueAt,RangeSum.Correct,state,spec,QuadCube.cube,RangeSum.body,eq,
    same,same_weight,same_gate,QuadField.model_mul,RangeSum.model_weight,RangeSum.model_mix,
    RangeSum.model_gate,matched]

theorem clean_stage (clean : Clean V H (stage s h raw off a))
    (yes : (stage s h raw off a).run H = some last)
    (good : RangeSum.Matching last.values (grid s (V s h.next) a.phase) last.point) :
    RangeSum.Matching a.initial
      (RangeSum.applyTable (phase a.phase) (grid s (V s h.next) a.phase)) a.target := by
  unfold stage at clean yes
  obtain ⟨r,run,clean,avoid⟩ := clean.ask yes
  obtain ⟨c,stepsOk,safe,finishOk,_⟩ := clean.bind run
  rw [OracleComp.run_pure] at finishOk
  have done := finish_correct finishOk good
  have start := clean_steps (c:=beginAt a r) (by simp [beginAt]) safe stepsOk done
  by_contra wrong
  exact avoid ⟨wrong,start⟩

theorem clean_run (clean : Clean V H (run s h raw))
    (yes : (run s h raw).run H = some last)
    (size : (V s h.next).size = s.active)
    (opened : Opened s (V s h.next) last) : Ranged s (V s h.next) := by
  unfold run at clean yes
  split at yes
  · next valid =>
    rw [ite_eq_left valid] at clean
    obtain ⟨tau,point,pointSafe,checks,checksSafe⟩ := clean.bind yes
    obtain ⟨mid,first,firstSafe,second,secondSafe⟩ := checksSafe.bind checks
    have link := clean_stage (a:=⟨.square,mid.point,mid.values⟩) secondSafe second opened
    have root := clean_stage (a:=⟨.range,tau,fun _ => 0⟩) firstSafe first link
    have zero : ∀ j, value (errors s (V s h.next)) j (tau.map model) = 0 :=
      fun j => (root j).symm
    have no := clean_point (xs:=[]) (Nat.zero_add _) pointSafe point zero
    apply (clear_iff size).mp
    exact Classical.byContradiction fun bad => no ((QuadSuccessor.Nibble.live_iff _).mpr bad)
  · cases yes

end Cryptix.CertiAkita.Direct.DigitCheck
