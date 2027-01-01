import CryptixProofs.CertiAkita.DirectControlRowsCheck

/-!
# Zero-query evidence from the measured tail family

The controller output contains an anchor, all retained replies and
the cached digests. This check needs only the observed work words.
It visits the live lanes in order and returns the first qualifying
row, normalized to its bounded nonzero difference and a zero row.
If no lane qualifies the output is absent.
-/

namespace Cryptix.CertiAkita.Direct.Control.Rows

open QuadField (F scalar)
open QuadSuccessor (Columns)
open DigitCheck (shape)
open Product.Physical
open Tail (blocks)
open Tail.Sign (OneScore OneProgram)
open Tail.Rows (pathF pathH PathDisagreement HConflict)
open Fork.Tail (Index Changed)
open TraceLine (Hash)

variable {W : Type}

def scan (a : Profile) (s : Array F) (read : W → Array F) (z : Fork.Tail.Output W a) :=
  let anchor := read z.1
  (List.finRange (Fork.Tail.width a)).findSome? fun i =>
    lane a s anchor (read (z.2.1 i).2)

def program (a : Profile) (s : Array F) (read : W → Array F) :
    OneProgram (Fork.Tail.Output W a) :=
  fun z => .pure (Pair.normalize (scan a s read z))

theorem bound (a : Profile) (s : Array F) (read : W → Array F) (z : Fork.Tail.Output W a) :
    (program a s read z).QueryBound 0 := by trivial

theorem trace_empty (a : Profile) (s : Array F) (read : W → Array F)
    (z : Fork.Tail.Output W a) (H : Hash) :
    OracleReplay.trace H (program a s read z) = [] := rfl

theorem run (a : Profile) (s : Array F) (read : W → Array F)
    (z : Fork.Tail.Output W a) (H : Hash) :
    (program a s read z).run H = Pair.normalize (scan a s read z) := by
  rw [program,Cryptix.CertiFRI.Oracle.OracleComp.run_pure]

theorem lane_counts (a : Profile) :
    ((List.finRange (Fork.Tail.width a)).length * 6 = 270 ∧ a ≠ .c30) ∨
      ((List.finRange (Fork.Tail.width a)).length * 6 = 414 ∧ a = .c30) := by
  rw [List.length_finRange]
  cases a <;> decide +kernel

variable {a : Profile} {s : Array F}

theorem scan_none (pin : QuadSetup.Receipt a.capacity s)
    (read : W → Array F) (z : Fork.Tail.Output W a) :
    scan a s read z = none ↔ ¬∃ i, Changed a s (read z.1) (read (z.2.1 i).2) := by
  unfold scan
  rw [List.findSome?_eq_none_iff]
  simp only [lane_none pin,List.mem_finRange,true_implies,not_exists]

theorem scan_some (read : W → Array F) (z : Fork.Tail.Output W a) {o : Pair.Output}
    (found : scan a s read z = some o) :
    ∃ i, lane a s (read z.1) (read (z.2.1 i).2) = some o := by
  obtain ⟨i,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact ⟨i,hit⟩

theorem fits (a : Profile) (s : Array F) (read : W → Array F)
    (z : Fork.Tail.Output W a) (H : Hash) :
    Pair.Wire.Fits ((program a s read z).run H) := by
  rw [run,Pair.normalize_fits]
  cases found : scan a s read z with
  | none => trivial
  | some o =>
    obtain ⟨i,hit⟩ := scan_some read z found
    exact candidates_fit a (read z.1) (read (z.2.1 i).2) o (List.mem_of_find?_eq_some hit)

theorem representable (a : Profile) (s : Array F) (read : W → Array F)
    (z : Fork.Tail.Output W a) (H : Hash) :
    ∃ bits, Pair.witnessFormat.code ((program a s read z).run H) = some bits :=
  (Pair.witness_representable _).mpr (fits a s read z H)

theorem score_iff (pin : QuadSetup.Receipt a.capacity s) (read : W → Array F)
    (z : Fork.Tail.Output W a) (H : Hash) :
    score a s H ((program a s read z).run H) ↔
      ∃ i, Changed a s (read z.1) (read (z.2.1 i).2) := by
  rw [run,score]
  cases found : scan a s read z with
  | none =>
    exact iff_of_false (fun h => h) ((scan_none pin read z).mp found)
  | some o =>
    obtain ⟨i,hit⟩ := scan_some read z found
    have good := (normalize_iff a s o).mpr (lane_some pin hit)
    have changed : Changed a s (read z.1) (read (z.2.1 i).2) := by
      by_contra no
      rw [(lane_none pin _ _).mpr no] at hit
      cases hit
    exact iff_of_true good ⟨i,changed⟩

theorem scored (pin : QuadSetup.Receipt a.capacity s) (read : W → Array F)
    (z : Fork.Tail.Output W a) (H : Hash)
    (hit : ∃ i, Changed a s (read z.1) (read (z.2.1 i).2)) :
    score a s H ((program a s read z).run H) :=
  (score_iff pin read z H).mpr hit

theorem packed (pin : QuadSetup.Receipt a.capacity s) (read : W → Array F)
    (d : Cryptix.CertiBlake2b.Digest64) (H : Hash) (w : W) (zs : Fork.Tail.Replies W a) :
    score a s H ((program a s read (Fork.Tail.pack a d H w zs)).run H) ↔
      ∃ i, Changed a s (read w) (read (zs i).2) :=
  score_iff pin read _ H

end Cryptix.CertiAkita.Direct.Control.Rows
