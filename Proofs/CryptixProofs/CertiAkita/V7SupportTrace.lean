import CryptixProofs.CertiAkita.V7SupportProgram

/-!
# From query support to observed traces and bounded keys

These lemmas connect every branch of a computation with the actual
ordered execution and the lazy log, including repeated queries.
A generic support predicate refines the existing finite bound without
changing the original computation or replacing failed lookups.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)
open scoped Classical
open OracleComp

section Programs

variable {X : Type} {Y : X → Type} {α : Type*} {P : X → Prop}

theorem Only.log [DecidableEq X] {u : OracleComp Y α} (safe : Only P u)
    {l l' : Log Y} {a : α} (outcome : Outcome u l a l') (old : ∀ e ∈ l, P e.1) :
    ∀ e ∈ l', P e.1 := by
  induction u generalizing l with
  | pure a => rwa [(outcome_pure.mp outcome).2]
  | queryBind q k ih =>
    obtain ⟨v,mid,first,rest⟩ := outcome_queryBind.mp outcome
    apply ih v (safe.2 v) rest
    rcases outcome_query.mp first with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact old
    · intro e mem
      rcases List.mem_append.mp mem with h | h
      · exact old e h
      · cases List.mem_singleton.mp h
        exact safe.1

theorem Only.lookup [DecidableEq X] {u : OracleComp Y α} (safe : Only P u)
    {l : Log Y} {a : α} (outcome : Outcome u [] a l)
    {q : X} {v : Y q} (entry : l.dlookup q = some v) : P q :=
  safe.log outcome (by simp) _ (List.of_mem_dlookup (Option.mem_def.mpr entry))

theorem Only.trace {V α : Type} {u : OracleComp (fun _ : X => V) α} (safe : Only P u)
    {H : X → V} {q : X} {v : V} (mem : (q,v) ∈ OracleReplay.trace H u) :
    P q ∧ H q = v := by
  induction u with
  | pure => cases mem
  | queryBind x k ih =>
    rw [OracleReplay.trace,List.mem_cons] at mem
    rcases mem with e|e
    · cases e
      exact ⟨safe.1,rfl⟩
    · exact ih (H x) (safe.2 _) e

end Programs

section Refine

variable {F E D K : Type} {nr ns w : ℕ} {α : Type*} {p : Logical F E D K → Prop}
  {s c r : ℕ}

abbrev Restricted (p : Logical F E D K → Prop) (s c r : ℕ) :=
  { x : BoundedSpongeQuery F E D K s c r // p x.val }

def restricted (p : Logical F E D K → Prop) (s c r : ℕ) (q : Logical F E D K) :
    Option (Restricted p s c r) :=
  if h : InSpongeQueryBound s c r q ∧ p q then some ⟨⟨q,h.1⟩,h.2⟩ else none

theorem restricted_iff (q : Logical F E D K) :
    (restricted p s c r q).isSome = true ↔ InSpongeQueryBound s c r q ∧ p q := by
  unfold restricted
  split <;> simp [*]

theorem Only.restrict {u : OracleComp (STAnsSponge F E D K nr ns w) α} (safe : Only p u)
    {f : ∀ x, STAnsSponge F E D K nr ns w x}
    (dom : CompInDomain (concreteEncQuery F E D K s c r) u f) :
    CompInDomain (restricted p s c r) u f := by
  induction u with
  | pure => trivial
  | queryBind q k ih =>
    refine ⟨(restricted_iff q).mpr ⟨?_,safe.1⟩,ih _ (safe.2 _) dom.2⟩
    have found := dom.1
    unfold concreteEncQuery at found
    split at found
    · assumption
    · cases found

theorem Only.compiled [Field K] [Inhabited D] {V : Type}
    (br : SpongeDbBridge F E D K nr ns w (BoundedSpongeQuery F E D K s c r) V)
    {u : OracleComp (STAnsSponge F E D K nr ns w) α} (safe : Only p u) :
    Only (fun x => p x.val) (br.compileComp (concreteEncQuery F E D K s c r) u) := by
  induction u with
  | pure => trivial
  | queryBind q k ih =>
    rw [SpongeDbBridge.compileComp]
    cases enc : concreteEncQuery F E D K s c r q with
    | none => exact ih _ (safe.2 _)
    | some x =>
      refine ⟨?_,fun _ => ih _ (safe.2 _)⟩
      unfold concreteEncQuery at enc
      split at enc
      · cases enc
        exact safe.1
      · cases enc

end Refine

end Cryptix.CertiAkita.V7.Support
