import CryptixProofs.CertiAkita.V7Rounds
import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Pinned v7 transcript changes on a standard quantum oracle

The verifier emits a classical query trace. An oracle key may decode
to a complete prior transcript and the next message. An answer may
reject. Only successfully decoded answers contribute to the round
bound, so an exactly uniform total map to field elements is unnecessary.

The event below is the existence of a recorded transcript leaving
the certified state. Connecting this event to acceptance of an invalid
statement requires a physical transcript decoder and a terminal
argument. No assertion about an arbitrary accepted proof is assumed.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recording

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec.Stark
open OracleReplay (trace)
open scoped Classical

variable {X Y W α : Type} {fslots slots width : ℕ}

abbrev T (fslots slots width : ℕ) := Transcript Msg (fun _ => Coins fslots slots width)

structure Reader (X Y : Type) (fslots slots width : ℕ) where
  key : X → Option (Σ i, T fslots slots width i × Msg)
  answer : X → Y → Option (Coins fslots slots width)

variable (d : Reader X Y fslots slots width)

def Fair [Fintype Y] :=
  ∀ (x : X) (P : Coins fslots slots width → Prop) (e : ℝ), FractionLE P e →
    FractionLE (fun y => ∃ c, d.answer x y = some c ∧ P c) e

inductive Recorded (log : List (X × Y)) : {i : ℕ} → T fslots slots width i → Prop
  | nil : Recorded log .nil
  | more {i : ℕ} {t : T fslots slots width i} {m : Msg} {c : Coins fslots slots width}
      (prev : Recorded log t) {x : X} {y : Y} (mem : (x,y) ∈ log)
      (entry : d.key x = some ⟨i,t,m⟩) (value : d.answer x y = some c) :
      Recorded log (t.snoc m c)

variable (s : Schedule) (sys : System5) (variant : Variant5) (b : Bounds) (r : ℕ)

def mark (x : X) (y : Y) : Prop :=
  ∃ (i : ℕ) (t : T fslots slots width i) (m : Msg) (c : Coins fslots slots width), d.key x = some ⟨i,t,m⟩ ∧
    d.answer x y = some c ∧ i < r ∧ doomed s sys variant b i t ∧
    ¬ doomed s sys variant b (i+1) (t.snoc m c)

theorem witnessed {log : List (X × Y)} {i : ℕ} {t : T fslots slots width i}
    (recorded : Recorded d log t) (cap : i ≤ r) (hit : ¬ doomed s sys variant b i t) :
    ∃ x y, (x,y) ∈ log ∧ mark d s sys variant b r x y := by
  induction recorded with
  | nil => exact (hit sdoomedPinnedL_nil).elim
  | @more i t m c prev x y mem entry value ih =>
    by_cases old : doomed s sys variant b i t
    · exact ⟨x,y,mem,i,t,m,c,entry,value,cap,old,hit⟩
    · exact ih (Nat.le_of_succ_le cap) old

variable [Fintype Y] (fair : Fair d) (ad : s.Admits sys.fri)
  (degree : sys.maxLogDegree ≤ s.maximum) (cert : RoundBudget sys b)
  (f : 32 ≤ fslots) (q : sys.fri.numQueries+1 ≤ slots) (w : 32 ≤ width)

include fair ad degree cert f q w in
theorem rate (x : X) : FractionLE (mark d s sys variant b r x) allowance := by
  by_cases possible : ∃ y, mark d s sys variant b r x y
  · obtain ⟨_,i,t,m,_,entry,_,inside,old,_⟩ := possible
    have rare := batch ad degree cert f q w variant r i inside t m old
    refine (fair x _ _ rare).mono_left ?_
    rintro y ⟨j,u,n,c,read,hc,_,_,bad⟩
    cases Option.some.inj (entry.symm.trans read)
    exact ⟨c,hc,bad⟩
  · exact (FractionLE.false.mono_left (fun y h => possible ⟨y,h⟩)).mono_right
      (by unfold allowance;positivity)

variable (verifier : W → OracleComp (fun _ : X => Y) α)

def escape (w : W) (H : X → Y) :=
  ∃ i ≤ r, ∃ t : T fslots slots width i, Recorded d (trace H (verifier w)) t ∧
    ¬ doomed s sys variant b i t

variable [Fintype X] [DecidableEq X] [DecidableEq Y] [Nonempty Y] [Fintype W]
  (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
  (blank : ∀ u, op u y₀ = u) (Q Nv : ℕ) (cost : ∀ z, (verifier z).QueryBound Nv)

include fair ad degree cert f q w blank cost x₀

theorem recorded_bound :
    Qrom.probability A op Q (escape d s sys variant b r verifier) ≤
      16 * ((Q+1+Nv:ℕ):ℝ)^2 * allowance + 2 * (Nv:ℝ) / Fintype.card Y := by
  refine Qrom.trace_bound verifier _ (rate d s sys variant b r fair ad degree cert f q w)
    (by unfold allowance;positivity) A op x₀ y₀ blank Q Nv _ cost ?_
  rintro z H ⟨_,le,t,read,bad⟩
  exact witnessed d s sys variant b r read le bad

end Cryptix.CertiAkita.V7.Recording
