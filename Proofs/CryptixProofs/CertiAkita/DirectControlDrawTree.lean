import CryptixProofs.CertiAkita.MeterBits

/-!
# Preparing a uniform register with two-level Hadamards

At a node of height n+1 the first gate splits one occupied basis
label into the roots of two disjoint subtrees. Preparing the subtrees
in sequence uses exactly one mix for each additional occupied label.
No gate changes amplitudes outside the supplied embedding.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Draw

open Cryptix.CertiFRI.Qrom (QState)
open Meter
open scoped Classical

variable {S : Type} {n : ℕ}

def prepend (b : Bool) : Word n ↪ Word (n+1) where
  toFun x := Fin.cases b x
  inj' := by
    intro x y same
    funext i
    exact congrFun same i.succ

theorem split_word (x : Word (n+1)) : ∃ b y, x = prepend b y := by
  refine ⟨x 0,fun i => x i.succ,?_⟩
  funext i
  cases i using Fin.cases <;> rfl

theorem tails_eq {b c : Bool} {x y : Word n} (same : prepend b x = prepend c y) :
    x = y := funext fun j => congrFun same j.succ

theorem apart (e : Word (n+1) ↪ S) (x y : Word n) :
    e (prepend false x) ≠ e (prepend true y) := by
  intro same
  have no : false = true := congrFun (e.injective same) 0
  contradiction

def origin : (n : ℕ) → Word n
  | 0 => fun _ => false
  | k+1 => prepend false (origin k)

def fork (e : Word (n+1) ↪ S) : Gate S :=
  .mix (e (prepend false (origin n))) (e (prepend true (origin n))) (apart e _ _)

def tree : (n : ℕ) → (Word n ↪ S) → List (Gate S)
  | 0,_ => []
  | n+1,e => fork e :: (tree n ((prepend false).trans e) ++ tree n ((prepend true).trans e))

theorem tree_count (n : ℕ) (e : Word n ↪ S) : (tree n e).length + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tree,List.length_cons,List.length_append,pow_succ]
    have h := ih ((prepend false).trans e)
    have k := ih ((prepend true).trans e)
    omega

theorem run_cons (g : Gate S) (gs : List (Gate S)) (ψ : QState S) :
    Block.run (g :: gs) ψ = Block.run gs (g.run ψ) := rfl

theorem tree_outside (n : ℕ) (e : Word n ↪ S) (ψ : QState S) (t : S)
    (away : ∀ x, t ≠ e x) : Block.run (tree n e) ψ t = ψ t := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [tree,run_cons,Block.append,
      ih ((prepend true).trans e) _ (fun x => away (prepend true x)),
      ih ((prepend false).trans e) _ (fun x => away (prepend false x))]
    rw [fork,Gate.run,Gate.hadamard,ite_eq_right (away _),ite_eq_right (away _)]

def amplitude : ℕ → ℂ → ℂ
  | 0,c => c
  | k+1,c => amplitude k (c / (Real.sqrt 2 : ℝ))

theorem fork_value (e : Word (n+1) ↪ S) (ψ : QState S) (c : ℂ)
    (start : ∀ x, ψ (e x) = if x = origin (n+1) then c else 0) (b : Bool) (y : Word n) :
    (fork e).run ψ (e (prepend b y)) =
      if y = origin n then c / (Real.sqrt 2 : ℝ) else 0 := by
  have left : ψ (e (prepend false (origin n))) = c := by
    rw [start,origin,ite_eq_left rfl]
  have right : ψ (e (prepend true (origin n))) = 0 := by
    rw [start,origin,ite_eq_right (fun h => apart e _ _ (congrArg e h.symm))]
  rw [fork,Gate.run,Gate.hadamard,left,right,add_zero,sub_zero]
  by_cases same : y = origin n
  · subst y
    cases b
    · rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (apart e _ _).symm,ite_eq_left rfl,ite_eq_left rfl]
  · have other (a : Bool) : e (prepend b y) ≠ e (prepend a (origin n)) :=
      fun h => same (tails_eq (e.injective h))
    rw [ite_eq_right (other false),ite_eq_right (other true),start,origin,
      ite_eq_right (fun h => same (tails_eq h)),ite_eq_right same]

theorem tree_value (n : ℕ) (e : Word n ↪ S) (ψ : QState S) (c : ℂ)
    (start : ∀ x, ψ (e x) = if x = origin n then c else 0) (x : Word n) :
    Block.run (tree n e) ψ (e x) = amplitude n c := by
  induction n generalizing ψ c with
  | zero =>
    have h : x = origin 0 := funext fun i => Fin.elim0 i
    exact (start x).trans (ite_eq_left h)
  | succ n ih =>
    rw [tree,run_cons,Block.append,amplitude]
    obtain ⟨b,y,rfl⟩ := split_word x
    cases b with
    | false =>
      rw [tree_outside _ ((prepend true).trans e) _ _ (fun j => apart e y j)]
      exact ih ((prepend false).trans e) _ _ (fork_value e ψ c start false) y
    | true =>
      refine ih ((prepend true).trans e) _ _ ?_ y
      intro j
      exact (tree_outside n ((prepend false).trans e) ((fork e).run ψ)
        (e (prepend true j)) (fun i => (apart e i j).symm)).trans
          (fork_value e ψ c start true j)

end Cryptix.CertiAkita.Direct.Control.Draw
