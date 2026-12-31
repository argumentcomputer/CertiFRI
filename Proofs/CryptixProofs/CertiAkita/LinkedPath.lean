import CryptixProofs.CertiAkita.LinkedStreamBound

/-!
# Recorded hash chains ending at a selected challenge stream

A chain lists the most recent absorption first. The previous-state
field points to the preceding absorption's digest. Until a digest
clash, a prescribed length and final digest determine the entire
recorded chain. The test may inspect the whole chain of inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {M : Type} {k : ℕ}

abbrev Row (k : ℕ) := Linked.Stream k
abbrev Key (M : Type) := Linked.X M Unit
abbrev DB (M : Type) (k : ℕ) := Linked.DB M Unit k

def level (_ : M) := ()

def last (d : Digest64) : Key M := .inr ((),d)

variable (prev : M → Digest64)

def path (D : DB M k) : List M → Digest64 → Prop
  | [],_ => True
  | m :: ms,d => ∃ u, D (.inl m) = some u ∧ u 0 = d ∧ path D ms (prev m)

variable {prev} {D E : DB M k}

theorem mono (grow : ∀ x u, D x = some u → E x = some u) {ms : List M} {d : Digest64}
    (ok : path prev D ms d) : path prev E ms d := by
  induction ms generalizing d with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨u,read,hit,rest⟩ := ok
    exact ⟨u,grow _ _ read,hit,ih rest⟩

theorem unique (clean : ¬ Linked.clash level D) {ms ns : List M} {d : Digest64}
    (len : ms.length = ns.length) (left : path prev D ms d) (right : path prev D ns d) :
    ms = ns := by
  induction ms generalizing ns d with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons m ms ih =>
    cases ns with
    | nil => simp at len
    | cons n ns =>
      obtain ⟨u,hm,hd,tail⟩ := left
      obtain ⟨v,hn,he,rest⟩ := right
      have same : Linked.child level m u = Linked.child level n v :=
        Prod.ext rfl (hd.trans he.symm)
      cases Linked.unique_parent clean hm hn same
      rw [ih (Nat.succ.inj len) tail rest]

variable [DecidableEq M]

theorem ignore_child {ms : List M} {d : Digest64} (j : Linked.Site Unit) (v : Row k)
    (ok : path prev (Function.update D (.inr j) (some v)) ms d) : path prev D ms d := by
  induction ms generalizing d with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨u,read,hit,rest⟩ := ok
    rw [Function.update_of_ne (by simp)] at read
    exact ⟨u,read,hit,ih rest⟩

def source (prev : M → Digest64) : Key M → Digest64
  | .inl m => prev m
  | .inr s => s.2

def used (prev : M → Digest64) (D : DB M k) (u : Row k) :=
  ∃ j v, D j = some v ∧ (u 0 = source prev j ∨ u 0 = v 0)

/-- A late parent can alter a witnessed chain only when its digest
was already referenced by the child or by a later parent. -/
theorem ignore_parent (m : M) (u : Row k) (unseen : ¬used prev D u)
    {ms : List M} {d : Digest64} (skip : u 0 ≠ d)
    (ok : path prev (Function.update D (.inl m) (some u)) ms d) : path prev D ms d := by
  induction ms generalizing d with
  | nil => trivial
  | cons n ns ih =>
    obtain ⟨v,read,hit,rest⟩ := ok
    by_cases eq : n = m
    · subst n
      rw [Function.update_self,Option.some.injEq] at read
      exact False.elim (skip ((congrArg (fun x : Row k => x 0) read).trans hit))
    · rw [Function.update_of_ne (by simp [eq])] at read
      have ne : u 0 ≠ prev n := fun same => unseen ⟨.inl n,v,read,.inl same⟩
      exact ⟨v,read,hit,ih ne rest⟩

end Cryptix.CertiAkita.Qrom.Chain
