import CryptixProofs.CertiAkita.V7Joint

/-!
# Tagged v7 and APQ2 game with a single total information budget

The simulated prover performs one call on each domain for every
tagged call. No additional factor of two is introduced in Q. The
remaining success probability is that of the specified signed matrix
witness script, using the outer part of the same oracle. A numerical
conclusion requires a separate computational advantage bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Combined

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open OuterAir OuterAir.Paired OuterGkr
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical Cryptix.CertiAkita.V7.Sponge

private theorem pair_bound {X Z Y U : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype U]
    [DecidableEq X] [DecidableEq Z] (P : U → (X → Y) → (Z → Y) → Prop) (R : U → (X → Y) → Prop)
    (A : Qrom.Prover (X ⊕ Z) Y U) (op : Y → Equiv.Perm Y) (x : X) (z : Z) (Q : ℕ) (c : ℝ)
    (h : let a := Qrom.JointSingle.simulator A x z
         a.probability₂ op Q (fun u H G => P u.2.2 H G) ≤
         a.probability₂ op Q (fun u H _ => R u.2.2 H) + c) :
    Qrom.probability A op Q (fun u H => P u (H ∘ Sum.inl) (H ∘ Sum.inr)) ≤
      Qrom.probability A op Q (fun u H => R u (H ∘ Sum.inl)) + c := by
  rw [Qrom.JointSingle.probability_eq A op x z,Qrom.JointSingle.probability_eq A op x z]
  exact h

scoped instance tags (sys : System5) (b : BatchBounds) : DecidableEq (Domain sys b) := by
  let _ : DecidableEq Public.Domain := inferInstance
  let _ : DecidableEq (Checked.Index sys b) := inferInstance
  exact inferInstanceAs (DecidableEq (Public.Domain ⊕ Checked.Index sys b))

variable (sys : System5) (b : BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {W : Type} [Fintype W]
  (permit : Public.Statement → Bool) (s : Setup) (ctx : Digest64 → Context)
  (table : Public.Resolver) (packet : W → ByteArray) (attempt : W → Option Sponge.Attempt)
  (A : Qrom.Prover (Domain sys b) Digest64 W) (Q : ℕ)
  (assigned : Public.Assigned permit s table)
  (prepared : Profile.prepared sys b = true) (key : FixedKey.check (Profile.capped sys) b = true)

def total (queries : ℕ) := checks queries (Checked.usage sys b)
def share (queries : ℕ) := curve queries (Checked.usage sys b)

include assigned prepared key

theorem reduction (limit : total sys b Q ≤ 2^128) :
    Qrom.probability A Qrom.xor Q (bad sys b init permit s ctx packet attempt) ≤
      Qrom.probability A Qrom.xor Q (witness sys b s ctx table packet) +
        215/256 * share sys b Q := by
  let x₀ : Public.Domain := .inl (Public.fallback,OuterAir.Key.blank 9)
  let z₀ := Checked.blank sys b
  let T := Domain sys b × Digest64 × W
  let inner := fun u : T => attempt u.2.2
  let outer := fun u : T => packet u.2.2
  let sim := Qrom.JointSingle.simulator A x₀ z₀
  have range : Q+1+Checked.usage sys b ≤ 2^128 := by
    unfold total checks at limit
    omega
  have bound := joint sys b init permit s ctx table outer inner sim Q assigned prepared key range
  have h := pair_bound (fails sys b init permit s ctx packet attempt)
    (Public.found s ctx table packet) A Qrom.xor x₀ z₀ Q (215/256 * share sys b Q) bound
  unfold bad witness
  exact h

theorem capped (limit : total sys b Q ≤ 2^64)
    (paid : Qrom.probability A Qrom.xor Q (witness sys b s ctx table packet) ≤
      41/256 * share sys b Q) :
    Qrom.probability A Qrom.xor Q (bad sys b init permit s ctx packet attempt) ≤
      share sys b Q ∧ share sys b Q ≤ 1/2^128 := by
  constructor
  · refine (reduction sys b init permit s ctx table packet attempt A Q assigned prepared key
      (limit.trans (by decide))).trans ?_
    exact (add_le_add paid le_rfl).trans_eq (by ring)
  · have bound : (total sys b Q:ℝ) ≤ 2^64 := by exact_mod_cast limit
    change ((total sys b Q:ℝ)/2^128)^2 ≤ _
    calc
      _ ≤ ((2:ℝ)^64/2^128)^2 := by gcongr
      _ = _ := by norm_num

end Cryptix.CertiAkita.V7.Combined
