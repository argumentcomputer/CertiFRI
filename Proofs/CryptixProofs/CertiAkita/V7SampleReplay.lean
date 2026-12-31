import Cryptix.CertiFRI.P3.V7Transcript
import CryptixProofs.CertiFRI.P3.HonestRunOracleSampler

/-!
# Sequential replay of the v7 rejection samplers

A base draw consumes the first canonical word or its whole budget.
An extension draw makes five calls, including after a failed component.
The resulting reader reproduces both the value and the final state of
the real challenger. The finite tape below contains consecutive words,
with no padding or skipping between coordinates.
-/

namespace Cryptix.CertiAkita.V7Sample

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.HonestRunOracle

def join (a b c d e : Option Goldilocks) : Option GoldilocksExt5 :=
  match a,b,c,d,e with
  | some x,some y,some z,some u,some v => some ⟨x,y,z,u,v⟩
  | _,_,_,_,_ => none

def extension (n : ℕ) : Rd (Option GoldilocksExt5) :=
  (rejRd n).bind fun a =>
  (rejRd n).bind fun b =>
  (rejRd n).bind fun c =>
  (rejRd n).bind fun d =>
  (rejRd n).bind fun e =>
    .done (join a b c d e)

variable {α β : Type} {n m : ℕ} {w : Rd α}

/-- A bound on consecutive word reads, with no intervening observations. -/
inductive Within : ℕ → Rd α → Prop
  | done {n : ℕ} (a : α) : Within n (.done a)
  | read {n : ℕ} {k : UInt64 → Rd α} (next : ∀ x, Within n (k x)) :
      Within (n+1) (.read k)

theorem Within.weaken (h : Within n w) (le : n ≤ m) : Within m w := by
  induction h generalizing m with
  | done a => exact .done a
  | read next ih =>
    cases m with
    | zero => omega
    | succ m => exact .read fun x => ih x (by omega)

theorem Within.bind (h : Within n w) {f : α → Rd β} (cont : ∀ x, Within m (f x)) :
    Within (n+m) (w.bind f) := by
  induction h with
  | done a => exact (cont a).weaken (Nat.le_add_left _ _)
  | read next ih =>
    rw [Nat.succ_add]
    exact .read ih

theorem base_bound (n : ℕ) : Within n (rejRd n) := by
  induction n with
  | zero => exact .done none
  | succ n ih =>
    rw [rejRd]
    apply Within.read
    intro x
    cases Goldilocks.ofCanonical? x with
    | some a => exact .done (some a)
    | none => exact ih

theorem extension_bound (n : ℕ) : Within (5*n) (extension n) := by
  rw [show 5*n = n+(n+(n+(n+(n+0)))) by omega]
  exact (base_bound n).bind fun _ => (base_bound n).bind fun _ =>
    (base_bound n).bind fun _ => (base_bound n).bind fun _ =>
      (base_bound n).bind fun _ => .done _

/-- Execute a word reader on the concrete v7 challenger. Unsupported
absorption requests fail separately from rejection exhaustion. -/
def drive : Rd α → V7Challenger → Option (V7Challenger × α)
  | .done a,c => some (c,a)
  | .read k,c => drive (k c.sampleU64.2) c.sampleU64.1
  | .absorb _ _,_ => none

theorem drive_bind (w : Rd α) (f : α → Rd β) (c : V7Challenger) :
    drive (w.bind f) c = (drive w c).bind fun r => drive (f r.2) r.1 := by
  induction w generalizing c with
  | done a => rfl
  | read k ih => exact ih _ _
  | absorb => rfl

theorem drive_base (n : ℕ) (c : V7Challenger) :
    drive (rejRd n) c = some (V7Challenger.sampleBaseAux n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [rejRd,drive,V7Challenger.sampleBaseAux]
    dsimp only
    cases Goldilocks.ofCanonical? c.sampleU64.2 with
    | some a => rfl
    | none => exact ih _

theorem drive_extension (n : ℕ) (c : V7Challenger) :
    drive (extension n) c = some (V7Challenger.sampleExt5Aux n c) := by
  simp only [extension,drive_bind,drive_base,Option.bind_some,drive,
    V7Challenger.sampleExt5Aux]
  split
  · simp only [*,join]
  · rename_i fail
    unfold join
    split
    · exfalso
      apply fail <;> assumption
    · rfl

/-- Exactly the successive physical words. This deterministic sequence
has no attached uniformity assumption. -/
def wordAt : ℕ → V7Challenger → UInt64
  | 0,c => c.sampleU64.2
  | i+1,c => wordAt i c.sampleU64.1

abbrev Tape (m : ℕ) := Fin m → UInt64

def stream (n : ℕ) (c : V7Challenger) : Tape n := fun i => wordAt i.val c

theorem Within.complete (h : Within n w) (xs : Tape n) :
    ∃ a, feed (List.ofFn xs) w = .done a := by
  induction h with
  | done a =>
    refine ⟨a,?_⟩
    cases List.ofFn xs <;> rfl
  | read next ih =>
    rw [List.ofFn_succ,feed]
    exact ih (xs 0) _

theorem Within.replay (h : Within n w) {c c' : V7Challenger} {a : α}
    (read : drive w c = some (c',a)) :
    feed (List.ofFn (stream n c)) w = .done a := by
  induction h generalizing c with
  | done x =>
    rw [drive] at read
    cases read
    cases List.ofFn (stream _ c') <;> rfl
  | read next ih =>
    rw [List.ofFn_succ,feed]
    exact ih c.sampleU64.2 (c := c.sampleU64.1) read

/-- A bounded reader is always done at this point. The fallback
case cannot be reached by either of the samplers. -/
def sample (r : Rd (Option α)) (xs : Tape n) : Option α :=
  match feed (List.ofFn xs) r with
  | .done a => a
  | _ => none

def base (n : ℕ) (xs : Tape n) := sample (rejRd n) xs
def ext (n : ℕ) (xs : Tape (5*n)) := sample (extension n) xs

theorem base_replay (n : ℕ) (c : V7Challenger) :
    base n (stream n c) = (V7Challenger.sampleBaseAux n c).2 := by
  rw [base,sample,(base_bound n).replay (drive_base n c)]

theorem ext_replay (n : ℕ) (c : V7Challenger) :
    ext n (stream (5*n) c) = (V7Challenger.sampleExt5Aux n c).2 := by
  rw [ext,sample,(extension_bound n).replay (drive_extension n c)]
  rfl

end Cryptix.CertiAkita.V7Sample
