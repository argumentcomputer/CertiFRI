import CryptixProofs.CertiAkita.DirectTailMark

/-!
# Backward propagation through the actual energy product transcript

Opening the last value at the replayed point forces both the
projected linear equations and the field sum of squares, unless an
actual answer hits the marked set. A separate weak lift premise
turns the field statement into an integer norm bound.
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


variable {a : Profile} {h : Header} {s : Array F} {ch : Lanes} {V : Register} {H : Hash}
    {raw : ByteArray} {α : Type}

def Clean (a : Profile) (s : Array F) (ch : Lanes) (V : Register) (H : Hash)
    (p : Program α) := ∀ z d, (z,d) ∈ trace H p → ¬marked a s ch V z d

theorem Clean.ask {q : Query} {k : E → Program α} {out : α}
    (canon : header? a h.prev h.bytes = some h)
    (pre : q.pre = h.prior) (clean : Clean a s ch V H (Replay.ask q k))
    (yes : (Replay.ask q k).run H = some out) :
    ∃ r, (k r).run H = some out ∧ Clean a s ch V H (k r) ∧
      ¬Intersection h s ch (V h.next) q r := by
  by_cases good : live q
  · rw [Replay.ask,dite_eq_left good,OracleComp.run_queryBind] at yes
    unfold Clean at clean
    rw [Replay.ask,dite_eq_left good,trace] at clean
    cases hit : QuadDraw.draw? (H (addr q good)) with
    | none => rw [hit] at yes;cases yes
    | some r =>
      simp only [hit] at yes clean
      exact ⟨r,yes,fun z d mem => clean z d (List.mem_cons_of_mem _ mem),
        fun bad => clean _ _ List.mem_cons_self ⟨q,good,h,rfl,canon,pre,r,hit,bad⟩⟩
  · rw [Replay.ask,dite_eq_right good,OracleComp.run_pure] at yes
    contradiction

theorem clean_walk {b : E} {off k : ℕ} {c last : Cursor}
    (canon : header? a h.prev h.bytes = some h)
    (len : c.point.length+k = Tail.variables h.a)
    (safe : Clean a s ch V H (walk h.prior raw b k off c))
    (ok : (walk h.prior raw b k off c).run H = some last)
    (endOk : ¬Wrong (Sum.goal h s (ch h) (V h.next) b) (cursor last) 0) :
    ¬Wrong (Sum.goal h s (ch h) (V h.next) b) (cursor c) k := by
  induction k generalizing c off with
  | zero =>
    have eq : c = last := Option.some.inj ok
    rwa [eq]
  | succ k ih =>
    rw [walk] at safe ok
    split at ok
    · next lo hi rl rh =>
      rw [rl,rh] at safe
      obtain ⟨r,step,clean,avoid⟩ := safe.ask canon rfl ok
      have rest := ih (c:=Tail.advance c lo hi r) (by simp [Tail.advance];omega) clean step
      rw [show Tail.advance c lo hi r = Product.advance c lo hi r from rfl,cursor_advance] at rest
      intro wrong
      exact avoid ⟨Sum.low h s (ch h) (V h.next) b,k,by simp only [cursor,List.length_map,Sum.goal,len],wrong,rest⟩
    · cases ok

def Opened (u : Array F) (p : Pending) := model p.value = TraceLine.flat u p.point

theorem flat_eq (h : Header) (v : Array F) (xs : List E) (len : xs.length = Tail.variables h.a) :
    TraceLine.flat v xs = QuadSuccessor.Radix16.Fusion.eval (Sum.column h v) (xs.map model) := by
  unfold TraceLine.flat QuadSuccessor.Radix16.Fusion.eval
  rw [len]
  rfl

theorem clean_pass {p : Pending} (canon : header? a h.prev h.bytes = some h)
    (clean : Clean a s ch V H (program h s (ch h) raw))
    (yes : (program h s (ch h) raw).run H = some p)
    (opened : Opened (V p.cm) p) : Sum.Holds h s (ch h) (V h.next) := by
  rw [program] at clean yes
  split at yes
  case isFalse => cases yes
  next cond =>
    rw [ite_eq_left cond] at clean
    obtain ⟨b,run,safe,avoid⟩ := clean.ask canon rfl yes
    rw [run_next] at run
    obtain ⟨last,steps,finishOk⟩ := Option.bind_eq_some_iff.mp run
    rw [OracleComp.run_pure] at finishOk
    obtain ⟨y,_,finishOk⟩ := Option.bind_eq_some_iff.mp finishOk
    obtain ⟨_,len,finishOk⟩ := Option.bind_eq_some_iff.mp finishOk
    obtain ⟨_,checked,result⟩ := Option.bind_eq_some_iff.mp finishOk
    obtain rfl := Option.some.inj result
    have count : last.point.length = Tail.variables h.a := by
      unfold guard at len
      split at len
      · assumption
      · cases len
    have final : ¬Wrong (Sum.goal h s (ch h) (V h.next) b) (cursor last) 0 := by
      apply not_ne_iff.mpr
      apply Sum.endpoint h s (ch h) (V h.next) b last.point y last.claim
      · rw [← flat_eq h _ _ count]
        exact opened
      · unfold guard at checked
        split at checked
        · assumption
        · cases checked
    unfold Clean andThen? at safe
    rw [OracleReplay.trace_bind,steps] at safe
    have cleanSteps : Clean a s ch V H
        (walk h.prior raw b (Tail.variables h.a) (headerBytes+4) ⟨[],target h b⟩) :=
      fun z d mem => safe z d (List.mem_append_left _ mem)
    have start := clean_walk canon (by simp) cleanSteps steps final
    exact of_not_not fun wrong => avoid ⟨wrong,start⟩

end Cryptix.CertiAkita.Direct.Tail.Replay
