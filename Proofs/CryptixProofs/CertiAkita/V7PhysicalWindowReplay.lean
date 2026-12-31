import CryptixProofs.CertiAkita.V7PhysicalWindowBuffer

/-!
# Reduction of a physical sampler abort to a failed 320-word window

This proof is pointwise for any answer function. Buffered reads and
counter wrap are handled by the cursor. The initial state may depend
on the entire oracle. No fresh-state assumption enters the reduction.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open HonestRunOracle V7Sample

variable (H : Hash)

def rawWord : ℕ → V7Challenger → UInt64
  | 0,c => ((word c).run H).2
  | n+1,c => rawWord n ((word c).run H).1

def input (n : ℕ) (c : V7Challenger) : V7Sample.Tape n :=
  fun i => rawWord H i.val c

theorem raw_flush (k : ℕ) (c : V7Challenger) :
    rawWord H k ((flush c).run H) = rawWord H k c := by
  cases k <;> rw [rawWord,rawWord,read_flushed]

variable {α : Type} {r i : UInt64} {d : Digest64} {n : ℕ}
  {c : V7Challenger} {w : Rd (Option α)}

theorem scan_input (bound : Within n w) (c : V7Challenger) :
    sample w (input H n c) = ((scan w c).run H).2 := by
  induction bound generalizing c with
  | done =>
    rw [scan,run_pure,sample]
    cases List.ofFn _ <;> rfl
  | read k ih =>
    rw [scan,run_bind,sample,List.ofFn_succ,feed]
    exact ih _ _

theorem extension_input (c : V7Challenger) :
    ((extensionCall c).run H).2 = ext 64 (input H 320 c) :=
  (scan_input H (V7Sample.extension_bound 64) c).symm

variable {H}

theorem Cursor.word_eq (h : Cursor H r d i n c) (k : ℕ) :
    rawWord H k c = (chunk H r d i (n+k)).getD ((n+k)%8) 0 := by
  induction k generalizing c n with
  | zero => exact h.read.1
  | succ k ih =>
    rw [rawWord,ih h.next,show n+1+k=n+(k+1) by omega]

theorem Buffered.window_eq (h : Buffered H c) :
    ∃ (r : UInt64) (d : Digest64) (i : UInt64) (j : Fin 8), input H 320 c = window H r d i j := by
  obtain ⟨r,d,i,j,atStart⟩ := h.begin
  refine ⟨r,d,i,j,?_⟩
  funext k
  rw [input,←raw_flush H k.val c,atStart.word_eq,window_word]
  rfl

theorem Buffered.scan (h : Buffered H c) (bound : Within n w) :
    Buffered H ((Physical.scan w c).run H).1 := by
  induction bound generalizing c with
  | done => exact h
  | read k ih =>
    rw [Physical.scan,run_bind]
    exact ih _ h.word

theorem Buffered.extension (h : Buffered H c) :
    Buffered H ((extensionCall c).run H).1 :=
  h.scan (V7Sample.extension_bound 64)

theorem extension_failed (H : Hash) (h : Buffered H c)
    (fail : ((extensionCall c).run H).2 = none) : Exhausted H := by
  obtain ⟨r,d,i,j,eq⟩ := h.window_eq
  exact ⟨r,d,i,j,by rw [←eq,←extension_input,fail]⟩

theorem extension_live (safe : ¬ Exhausted H) (h : Buffered H c) :
    ∃ x, ((extensionCall c).run H).2 = some x :=
  Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr fun fail =>
    safe (extension_failed H h fail))

end Cryptix.CertiAkita.V7.Physical
