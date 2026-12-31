import CryptixProofs.CertiAkita.V7LiveBound

/-!
# A scalar oracle for the mutable Merkle and chain experiment

Merkle replies and parent outputs use lane zero. Terminal counter
queries use the lane specified in their address. The scalar simulation
preserves the final measurement and makes exactly Q prover calls.
The extra V calls are the supplied verifier recording program.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.LiveRows

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open RowLog (Log Query Collision Distinct)
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 1024

open WireHash (Reply)
open LiveChain (Domain)

abbrev Address (A M : Type) (k : ℕ) := A ⊕ Chain.Address M k

def lane {A M : Type} {k : ℕ} : Address A M k ↪ Domain A M × Fin (k+1) where
  toFun
    | .inl a => (.inl a,0)
    | .inr (.inl m) => (.inr (.inl m),0)
    | .inr (.inr (j,i)) => (.inr (.inr j),i)
  inj' := by
    rintro (a|m|⟨j,i⟩) (b|t|⟨l,r⟩) h <;> simp_all

def scalar {A M : Type} {k : ℕ} (H : Domain A M → Row k) : Address A M k → Reply :=
  Function.uncurry H ∘ lane

def price (Q V : ℕ) (ε : ℝ) :=
  let N := Q+1+V
  max (8 * enter N ε) (20 * leave N) * (N:ℝ)^2 + 2*(V:ℝ)/2^512

variable {A M W : Type} [Fintype A] [Fintype M] [Fintype W] [DecidableEq A] [DecidableEq M]
    {k : ℕ} (label : A ↪ Query) (prev : M → Reply) (n : ℕ)
    (test : DrawPins.Rows → List M → Row k → Prop)
    {roots : M → List Digest64} {ε : ℝ} (cert : Certified test roots ε)
    {α : Type} (comp : W → Oracle.OracleComp (fun _ : Domain A M => Row k) α)
    (P : W → (Address A M k → Reply) → Prop)
include cert

theorem scalar_bound (B : Prover (Address A M k) Reply W) (Q V : ℕ)
    (cost : ∀ w, (comp w).QueryBound V)
    (hit : witnesses comp (fun w H => P w (scalar H)) (bad label prev n test)) :
    probability B xor Q P ≤ price Q V ε := by
  let C := InputEmbed.simulator lane B
  let read := fun u : Fin (k+1) × Reply × W => u.2.2
  have h := InputEmbed.probability_eq lane B xor Q P
  have shape := VectorSingle.probability_eq C xor Q (fun w H => P w (scalar H))
  have scored := bound label prev n test cert (comp ∘ read)
    (fun u H => P (read u) (scalar H)) (VectorSingle.simulator C) Q V
    (fun u => cost (read u)) (fun u => hit (read u))
  exact h.trans_le (shape.trans_le scored)

end Cryptix.CertiAkita.V7.LiveRows
