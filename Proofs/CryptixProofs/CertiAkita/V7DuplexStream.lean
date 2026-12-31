import CryptixProofs.CertiAkita.V7SampleBits
import Cryptix.CertiWHIR.Hop3Air

/-!
# The ordered batch-challenger stream

Track each attempted extension by its first physical word. Consumption
includes every rejected word, even when a coordinate exhausts its fuel.
Once a batch fails, further calls leave the challenger fixed. Overlapping
lookahead windows below index one shared stream. No extra hash queries
are required to discard words or pad individual slots.
-/

namespace Cryptix.CertiAkita.V7Duplex

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiWHIR.Hop3Air
open V7Sample
open Cryptix.CertiFRI.P3.HonestRunOracle

variable {α β : Type} {n : ℕ} {w : Rd α}

/-- Actual number of words examined, including exhausted coordinates. -/
def reads : Rd α → V7Challenger → ℕ
  | .done _,_ => 0
  | .read k,c => reads (k c.sampleU64.2) c.sampleU64.1 + 1
  | .absorb _ _,_ => 0

theorem read_state (h : Within n w) {c c' : V7Challenger} {x : α}
    (run : drive w c = some (c',x)) :
    reads w c ≤ n ∧ after (reads w c) c = c' := by
  induction h generalizing c with
  | done a =>
    rw [drive] at run
    cases run
    exact ⟨Nat.zero_le _,rfl⟩
  | read next ih =>
    obtain ⟨small,eq⟩ := ih c.sampleU64.2 (c := c.sampleU64.1) run
    rw [reads,after]
    exact ⟨Nat.succ_le_succ small,eq⟩

private theorem read_bind (w : Rd α) (f : α → Rd β) (c : V7Challenger) :
    reads (w.bind f) c = reads w c +
      ((drive w c).map fun p => reads (f p.2) p.1).getD 0 := by
  induction w generalizing c with
  | done a => exact (Nat.zero_add _).symm
  | read k ih =>
    rw [Rd.bind,reads,reads,drive,ih]
    omega
  | absorb => rfl

def used (c : V7Challenger) := reads (extension 64) c

theorem used_bounds (c : V7Challenger) : 5 ≤ used c ∧ used c ≤ 320 := by
  refine ⟨?_,(read_state (extension_bound 64) (drive_extension 64 c)).1⟩
  have pos (s : V7Challenger) : 1 ≤ reads (rejRd 64) s := by
    rw [show (64 : ℕ) = 63+1 from rfl,rejRd,reads]
    omega
  have bind (f : Option Goldilocks → Rd (Option GoldilocksExt5)) (s : V7Challenger)
      (m : ℕ) (tail : ∀ a t, m ≤ reads (f a) t) :
      1+m ≤ reads ((rejRd 64).bind f) s := by
    rw [read_bind,drive_base,Option.map_some,Option.getD_some]
    exact Nat.add_le_add (pos s) (tail _ _)
  exact bind _ _ 4 fun _ _ => bind _ _ 3 fun _ _ => bind _ _ 2 fun _ _ =>
    bind _ _ 1 fun _ _ => bind _ _ 0 fun _ _ => Nat.zero_le _

theorem used_state (c : V7Challenger) :
    after (used c) c = (V7Challenger.sampleExt5Aux 64 c).1 :=
  (read_state (extension_bound 64) (drive_extension 64 c)).2

abbrev State := V7BatchChState

def next (c : State) := (v7BatchChallenger.sampleExt c).2

def step (c : State) (i : ℕ) := next^[i] c

def cursor (c : State) : ℕ → ℕ
  | 0 => 0
  | i+1 => cursor c i + if (step c i).ok then used (step c i).inner else 0

theorem step_succ (c : State) (i : ℕ) : step c (i+1) = next (step c i) :=
  Function.iterate_succ_apply' ..

theorem step_tail (c : State) (i : ℕ) : step c (i+1) = step (next c) i :=
  Function.iterate_succ_apply ..

theorem next_state (c : State) :
    (next c).inner = after (if c.ok then used c.inner else 0) c.inner := by
  cases live : c.ok
  · simp only [next,v7BatchChallenger,live,Bool.not_false,ite_true,Bool.false_eq_true,
      ite_false,after]
  · simp only [next,v7BatchChallenger,live,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true,used_state]
    generalize V7Challenger.sampleExt5Aux 64 c.inner = pair
    rcases pair with ⟨s,_|x⟩ <;> rfl

theorem cursor_state (c : State) (i : ℕ) :
    (step c i).inner = after (cursor c i) c.inner := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [step_succ,next_state,cursor,after_add,← ih]

theorem cursor_le (c : State) (i : ℕ) : cursor c i ≤ 320*i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have bound := (used_bounds (step c i).inner).2
    rw [cursor]
    split <;> omega

def field (s : State) : Option Fp5Model :=
  if s.ok then (V7Challenger.sampleExt5Aux 64 s.inner).2.map GoldilocksExt5.toModel
  else none

theorem field_step (s : State) :
    field s = if (next s).ok then some (v7BatchChallenger.sampleExt s).1.toModel else none := by
  cases live : s.ok
  · simp [field,next,v7BatchChallenger,live]
  · simp only [field,next,v7BatchChallenger,live,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true]
    generalize V7Challenger.sampleExt5Aux 64 s.inner = pair
    rcases pair with ⟨t,_|x⟩ <;> rfl

theorem next_live {c : State} (h : (next c).ok = true) : c.ok = true := by
  cases live : c.ok
  · simp [next,v7BatchChallenger,live] at h
  · rfl

theorem live_before {c : State} {i j : ℕ} (h : (step c j).ok = true) (le : i ≤ j) :
    (step c i).ok = true := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact h
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · rwa [eq]
    · rw [step_succ] at h
      exact ih (next_live h) (Nat.le_of_lt_succ lt)

theorem cursor_strict {c : State} {i : ℕ} (h : (step c i).ok = true) :
    cursor c i + 5 ≤ cursor c (i+1) := by
  rw [cursor,ite_eq_left h]
  exact Nat.add_le_add_left (used_bounds _).1 _

/-- The lookahead begins at the next unread word. It may overlap
later windows. Each draw uses only its actual rejection prefix. -/
def window (c : State) (pool : Blocks (40*n)) (i : Fin n) : Tape 320 :=
  fun j => words pool ⟨cursor c i.val + j.val,by have := cursor_le c i.val;omega⟩

theorem window_eq {c : State} (start : Boundary c.inner) (i : Fin n) :
    window c (physical (40*n) c.inner) i = stream 320 (step c i.val).inner := by
  funext j
  rw [window,physical_words start,stream,stream]
  exact (word_after (cursor c i.val) j.val c.inner).trans
    (congrArg (wordAt j.val) (cursor_state c i.val).symm)

theorem replay {c : State} (start : Boundary c.inner) (i : Fin n) :
    field (step c i.val) =
      if (step c i.val).ok then
        (ext 64 (window c (physical (40*n) c.inner) i)).map GoldilocksExt5.toModel
      else none := by
  rw [field,window_eq start]
  have same := ext_replay 64 (step c i.val).inner
  rw [same]

end Cryptix.CertiAkita.V7Duplex
