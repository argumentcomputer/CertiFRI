import CryptixProofs.CertiAkita.V7WirePartition

/-!
# An explicit residual for the full-message v7 transcript

The inner event below uses the actual batch challenger with its
variable-stride draws and the same byte function as both Merkle
backends. The measured output also selects the APQ2 packet. The
APQ2 reduction leaves the inner probability explicit. Its matrix
predicate refers to the original prover on the whole oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

open OuterAir
variable (sys : System5) (b : BatchBounds) (vk : Digest64)
  (permit : Public.Statement → Bool) (s : FirstFold.Setup)
  (ctx : Reply → OuterGkr.Context) (table : Public.Resolver)
  {W : Type} (packet : W → ByteArray) (attempt : W → Option Sponge.Attempt)

def missing (w : W) (H : Table) :=
  ∃ a, attempt w = some a ∧ Profile.covered sys b a = true ∧
    execute (Profile.capped sys) vk a H = true ∧ ¬ Checked.Good sys a

def failure (w : W) (H : Table) :=
  ∃ a, attempt w = some a ∧
    (Public.real permit s ctx (packet w)).run (publicPart H) = true ∧
    Profile.covered sys b a = true ∧ execute (Profile.capped sys) vk a H = true ∧
    ¬ (Checked.Good sys a ∧ ∃ g, Public.Relation s ctx (Public.label (packet w)) g)

def witness (w : W) (H : Table) :=
  Public.found s ctx table packet w (publicPart H)

theorem cases (w : W) (H : Table) (bad : failure sys b vk permit s ctx packet attempt w H) :
    Public.unsound permit s ctx packet w (publicPart H) ∨ missing sys b vk attempt w H := by
  obtain ⟨a,read,ok,fit,yes,fail⟩ := bad
  by_cases valid : Checked.Good sys a
  · exact .inl ⟨ok,fun g => fail ⟨valid,g⟩⟩
  · exact .inr ⟨a,read,fit,yes,valid⟩

variable [Fintype W] (extra : ℕ) (outside : Table) (Q : ℕ)

theorem outer_bound {D : Type} [Fintype D] [DecidableEq D] (e : Public.Domain ↪ D)
    (A : Qrom.Prover D Reply W) (assigned : Public.Assigned permit s table) :
    Qrom.probability A Qrom.xor Q (fun w H => Public.unsound permit s ctx packet w (H ∘ e)) ≤
      Qrom.probability A Qrom.xor Q (fun w H => Public.found s ctx table packet w (H ∘ e)) +
        21/256 * Pinned.target Q := by
  let x : Public.Domain := .inl (Public.fallback,OuterAir.Key.blank 9)
  refine Qrom.Restriction.transfer e A Qrom.xor Q
    (Public.unsound permit s ctx packet) (Public.found s ctx table packet) _ x ?_
  intro U _ read M
  exact Public.relation_bound permit s ctx table (packet ∘ read) M Q assigned

theorem full_bytes (A : Qrom.Prover (Box (limit (Profile.capped sys) extra)) Reply W)
    (assigned : Public.Assigned permit s table) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      failure sys b vk permit s ctx packet attempt w (extend outside H)) ≤
    Qrom.probability A Qrom.xor Q (fun w H => witness s ctx table packet w (extend outside H)) +
      21/256 * Pinned.target Q +
    Qrom.probability A Qrom.xor Q (fun w H => missing sys b vk attempt w (extend outside H)) := by
  have compare := outer_bound permit s ctx table packet Q (outer (Profile.capped sys) extra) A assigned
  unfold witness
  simp only [outside_independent]
  refine (Qrom.probability_split A Qrom.xor Q _ _ _ ?_).trans (add_le_add compare le_rfl)
  intro w H h
  have split := cases sys b vk permit s ctx packet attempt w (extend outside H) h
  rwa [outside_independent] at split

abbrev Domain := Full (Profile.capped sys) extra
abbrev Right := Rest (Profile.capped sys) extra

def inner (w : W) (G : Right sys extra → Reply) :=
  missing sys b vk attempt w (only (Profile.capped sys) extra outside G)

def attemptBad (w : W) (H : Domain sys extra → Reply) :=
  failure sys b vk permit s ctx packet attempt w (oracle (Profile.capped sys) extra outside H)

omit [Fintype W] in
theorem missing_only (w : W) (H : Domain sys extra → Reply) :
    missing sys b vk attempt w (oracle (Profile.capped sys) extra outside H) ↔
      inner sys b vk attempt extra outside w (H ∘ Sum.inr) := by
  simp only [inner,missing,execute_inner]

theorem actual (A : Qrom.Prover (Domain sys extra) Reply W)
    (assigned : Public.Assigned permit s table) :
    Qrom.probability A Qrom.xor Q (attemptBad sys b vk permit s ctx packet attempt extra outside) ≤
      Qrom.probability A Qrom.xor Q (fun w H => Public.found s ctx table packet w (H ∘ Sum.inl)) +
        21/256 * Pinned.target Q +
      Qrom.probability A Qrom.xor Q (fun w H => inner sys b vk attempt extra outside w (H ∘ Sum.inr)) := by
  let e : Public.Domain ↪ Domain sys extra := ⟨Sum.inl,Sum.inl_injective⟩
  have compare := outer_bound permit s ctx table packet Q e A assigned
  refine (Qrom.probability_split A Qrom.xor Q _ _ _ ?_).trans (add_le_add compare le_rfl)
  intro w H h
  have split := cases sys b vk permit s ctx packet attempt w _ h
  rw [public_oracle,missing_only] at split
  exact split

end Cryptix.CertiAkita.V7.WireHash
