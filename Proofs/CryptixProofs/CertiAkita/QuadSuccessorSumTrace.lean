import CryptixProofs.CertiAkita.QuadSuccessorSumProgram

/-!
# Tracing a false claim at its actual keyed draw

The one interpreted range vector fixes the true input table for
both stages. The marked-answer set is a function of a single query
address and answer. Its size does not depend on a guess for the
measured output or the omitted linear coefficient.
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

open OracleReplay (trace trace_bind)

def grid (R : Register) (a : Profile) (row : Row) (s : Stage) :=
  input s.phase a (R a row)

def event (R : Register) (a : Profile) (row : Row) (s : Stage) (b : E)
    (c : Cursor) (terms : List E) :=
  Mark (grid R a row s) s b c terms

def bad (R : Register) (z : Space) (d : Digest64) :=
  ∃ (q : Query) (h : q.live), addr q h = z ∧
    event R q.header.profile q.header.row q.stage q.beta q.cursor q.terms d

set_option exponentiation.threshold 512

theorem rate (R : Register) (z : Space) : FractionLE (bad R z) (9/2^280) := by
  by_cases found : ∃ (q : Query) (h : q.live), addr q h = z
  · obtain ⟨q,h,rfl⟩ := found
    have sparse : FractionLE
        (event R q.header.profile q.header.row q.stage q.beta q.cursor q.terms) (9/2^280) :=
      marked_rate _ _ _ _ _ h.2.1 h.2.2.2.1
    apply sparse.mono_left
    rintro d ⟨r,hr,eq,hit⟩
    obtain ⟨a,row,s,b,c,terms⟩ := addr_inj eq
    rwa [a,row,s,b,c,terms] at hit
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 9/2^280)).mono_left
    rintro d ⟨q,h,eq,_⟩
    exact found ⟨q,h,eq⟩

def Clean (R : Register) (H : Hash) {α : Type} (prog : Program α) :=
  ∀ z d, (z,d) ∈ trace H prog → ¬ bad R z d

variable {R : Register} {H : Hash} {α β : Type}

theorem Clean.bind {c : Program α} {k : Option α → Program β}
    (ok : Clean R H (c.bind k)) : Clean R H c ∧ Clean R H (k (c.run H)) := by
  unfold Clean at *
  rw [trace_bind] at ok
  exact ⟨fun z d mem => ok z d (List.mem_append_left _ mem),
    fun z d mem => ok z d (List.mem_append_right _ mem)⟩

theorem Clean.probe {q : Query} {k : E → Program α} {y : α}
    (clean : Clean R H (probe q k)) (run : (probe q k).run H = some y) :
    ∃ x, (k x).run H = some y ∧ Clean R H (k x) ∧
      ¬ Hit (grid R q.header.profile q.header.row q.stage) q.stage q.beta q.cursor q.terms x := by
  by_cases h : q.live
  case neg =>
    rw [RangeSum.probe,dite_eq_right h,OracleComp.run_pure] at run
    contradiction
  rw [RangeSum.probe,dite_eq_left h,OracleComp.run_queryBind] at run
  unfold Clean at clean
  rw [RangeSum.probe,dite_eq_left h,trace] at clean
  cases hit : QuadDraw.draw? (H (addr q h)) with
  | none => rw [hit] at run;cases run
  | some x =>
    simp only [hit] at clean run
    refine ⟨x,run,fun z d mem => clean z d (List.mem_cons_of_mem _ mem),?_⟩
    exact fun falseHit => clean _ _ List.mem_cons_self ⟨q,h,rfl,x,hit,falseHit⟩

theorem clean_steps {h : Header} {raw : ByteArray} {s : Stage} {b : E} {n off : ℕ}
    {c endAt : Cursor} (len : c.point.length+n = dimension h.profile)
    (clean : Clean R H (steps h raw s b n off c))
    (run : (steps h raw s b n off c).run H = some endAt)
    (last : Correct s (grid R h.profile h.row s) b endAt 0) :
    Correct s (grid R h.profile h.row s) b c n := by
  induction n generalizing off c with
  | zero =>
    have eq : c = endAt := Option.some.inj run
    rwa [eq]
  | succ n ih =>
    rw [steps] at run clean
    split at run
    · next a hi ra rh =>
      rw [ra,rh] at clean
      obtain ⟨r,step,safe,absent⟩ := Clean.probe clean run
      have good := ih (c:=advance c a hi r) (by simp [advance];omega) safe step
      by_contra wrong
      exact absent ⟨n,len,wrong,good⟩
    · cases run

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
