import CryptixProofs.CertiAkita.DirectForkAdaptive
import CryptixProofs.CertiAkita.DirectExtractAttemptsBatch

/-!
# One cached physical digest per selected PLane03 block

The address family is fixed by the measured seed. The cache stores
complete 512-bit oracle answers, not only decoded challenges. Its
trace has one entry per actual block, with no padding to a fixed
maximum profile.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail.Budget

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (xor)
open ExtractMeter (Strategy keyWidth refreshTicks Refresh)
open Meter (Step Cost)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind trace_length_le)
open Shallow.ShellAdvantage.Shared (count)
open scoped Classical

abbrev Program (α : Type) := OracleComp (fun _ : Space => Digest64) α

def prefetch (d : Digest64) : ℕ → Program (Array Digest64)
  | 0 => .pure #[]
  | n+1 => .queryBind (Direct.Tail.laneAddress d n) fun y =>
      (prefetch d n).bind fun tab => .pure (tab.push y)

theorem prefetch_bound (d : Digest64) (n : ℕ) : (prefetch d n).QueryBound n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [prefetch,OracleComp.queryBound_queryBind_succ]
    exact fun _ => ih.bind (m:=0) (fun _ => trivial)

theorem prefetch_count (d : Digest64) (H : Hash) (n : ℕ) :
    (trace H (prefetch d n)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefetch,trace,trace_bind,trace,List.append_nil,List.length_cons,ih]

theorem prefetch_run (d : Digest64) (H : Hash) (n : ℕ) :
    let out := (prefetch d n).run H
    out.size = n ∧ ∀ i, i < n → out[i]! = H (Direct.Tail.laneAddress d i) := by
  induction n with
  | zero => exact ⟨rfl,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨size,old⟩ := ih
    rw [prefetch,OracleComp.run_queryBind,OracleComp.run_bind,OracleComp.run_pure]
    dsimp only
    refine ⟨by rw [Array.size_push,size],?_⟩
    intro i hi
    by_cases early : i < n
    · have live : i < ((prefetch d n).run H).size := early.trans_eq size.symm
      rw [getElem!_pos _ _ (by rw [Array.size_push];omega),Array.getElem_push_lt live,
        ← getElem!_pos ((prefetch d n).run H) i live]
      exact old i early
    · rw [show i = ((prefetch d n).run H).size by omega,
        getElem!_pos _ _ (by rw [Array.size_push];omega),Array.getElem_push_eq,size]

variable {a : Profile} (H : Hash) (d : Digest64) (i : Index a) (y : Digest64)

def saved : Digest64 := ((prefetch d (width a)).run H)[i.val]!

theorem saved_eq : saved H d i = H (addr d i) :=
  (prefetch_run d H (width a)).2 i.val i.isLt

def correction : Refresh := ⟨addr d i,saved H d i,y⟩

theorem correction_eq : correction H d i y = ExtractMeter.fetch H (addr d i) y := by
  rw [correction,ExtractMeter.fetch,saved_eq,Qrom.xor_blank]

def changed := !(Attempts.same y (saved H d i))

theorem changed_iff :
    changed H d i y = true ↔ QuadShell.draw y ≠ QuadShell.draw (H (addr d i)) := by
  rw [changed,saved_eq,ne_eq,← Attempts.same_iff]
  cases Attempts.same y (H (addr d i)) <;> decide

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget
