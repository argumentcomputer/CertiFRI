import CryptixProofs.CertiAkita.DirectControlSerialLaw

/-!
# A serial controller for a nonempty family of lanes

A successful reply extends the retained list. A miss leaves it
unchanged. Once the list is complete the remaining preparations
use lane zero and ignore their outcomes, so every run has exactly
the same number of oracle queries. Only a full list is returned.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Loop

open TraceLine (Hash)
open scoped Classical

variable {I Y : Type} {m q : ℕ}

def position (m : ℕ) (acc : List Y) : Fin (m+1) :=
  if h : acc.length < m+1 then ⟨acc.length,h⟩ else 0

def update (m : ℕ) (acc : List Y) (reply : Option Y) : List Y :=
  if acc.length < m+1 then
    match reply with
    | none => acc
    | some y => acc ++ [y]
  else acc

def finish (n : ℕ) (acc : List Y) : Option (Fin n → Y) :=
  if h : acc.length = n then some (fun i => acc.get (i.cast h.symm)) else none

theorem finish_ofFn {n : ℕ} (ys : Fin n → Y) : finish n (List.ofFn ys) = some ys := by
  rw [finish,dite_eq_left (show (List.ofFn ys).length = n from List.length_ofFn)]
  apply congrArg some
  funext i
  rw [List.get_ofFn]
  rfl

theorem finish_iff {n : ℕ} (acc : List Y) (ys : Fin n → Y) :
    finish n acc = some ys ↔ acc = List.ofFn ys := by
  constructor
  · intro yes
    unfold finish at yes
    split at yes
    · next fit =>
      subst n
      obtain rfl := Option.some.inj yes
      exact (List.ofFn_get acc).symm
    · cases yes
  · rintro rfl
    exact finish_ofFn ys

variable (step : Law (I × Fin (m+1)) (Option Y))

def run : ℕ → Law (I × List Y) (List Y)
  | 0 => pureLaw Prod.snd
  | R+1 => fun state H f =>
    step (state.1,position m state.2) H fun reply =>
      run R (state.1,update m state.2 reply) H f

def program (R : ℕ) : Law I (Option (Fin (m+1) → Y)) :=
  fun i H f => run step R (i,[]) H (f ∘ finish (m+1))

private theorem reindex {A B C : Type} {law : Law A B} (ok : Can q law) (index : C → A) :
    Can q (fun x H f => law (index x) H f) :=
  ok.map index (fun _ y => y)

theorem can_run (has : Can q step) (R : ℕ) : Can (R*q) (run step R) := by
  induction R with
  | zero => exact pure_can _ Prod.snd
  | succ R ih =>
    have next := reindex has (fun s : I × List Y => (s.1,position m s.2))
    have rest := reindex ih (fun p : (I × List Y) × Option Y =>
      (p.1.1,update m p.1.2 p.2))
    rw [Nat.succ_mul,Nat.add_comm]
    exact next.thenDo rest

theorem can_program (has : Can q step) (R : ℕ) : Can (R*q) (program step R) :=
  (can_run step has R).map (fun i => (i,[])) (fun _ => finish (m+1))

end Cryptix.CertiAkita.Direct.Control.Loop
