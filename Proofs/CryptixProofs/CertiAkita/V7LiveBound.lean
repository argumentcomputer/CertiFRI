import CryptixProofs.CertiAkita.V7LiveStability

/-!
# Quantum bounds with a mutable Merkle interpretation

The two tables are projections of a single compressed oracle.
Recording a new Merkle reply can create a collision, invalidate a
test, or restore it. Both changes are accounted for, including
the case of a previously incomplete row. The final readout still
requires a verifier trace witnessing the marked database predicate.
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

variable {A M : Type} [Fintype A] [Fintype M] {k : ℕ}
  (label : A ↪ Query) (prev : M → WireHash.Reply) (n : ℕ)
  (test : DrawPins.Rows → List M → Row k → Prop)

def bad := LiveChain.bad (clash label) prev n (applyRows label test)

structure Certified (roots : M → List Digest64) (ε : ℝ) : Prop where
  small : ∀ m, (roots m).length ≤ 2
  localTest : Local roots test
  positive : 0 ≤ ε
  price : ∀ c ms, FractionLE (test c ms) ε

def enter (N : ℕ) (ε : ℝ) :=
  max (N / (2:ℝ)^512 + 4*(N:ℝ)/2^512) (max ε (2*(N:ℝ)/2^512))

def leave (N : ℕ) := 4*(N:ℝ)/2^512

variable [DecidableEq A] [DecidableEq M] {roots : M → List Digest64} {ε : ℝ}
  (cert : Certified test roots ε)
include cert

theorem changes (N : ℕ) :
    MutableProgress (bad label prev n test) N (enter N ε) (leave N) :=
  LiveChain.progress _ _ _ _ (progress label N) cert.positive (by positivity)
    (fun _ _ _ ms _ => cert.price _ ms)
    (stable roots label prev n test cert.small cert.localTest N)

variable {W : Type} [Fintype W] {α : Type}
  (comp : W → Oracle.OracleComp (fun _ : LiveChain.Domain A M => Row k) α)
  (P : W → (LiveChain.Domain A M → Row k) → Prop)

theorem bound (B : Prover (LiveChain.Domain A M) (Row k) W)
    (Q V : ℕ) (cost : ∀ w, (comp w).QueryBound V)
    (hit : witnesses comp P (bad label prev n test)) :
    let N := Q+1+V
    probability B (VectorOracle.operation xor) Q P ≤
      max (8 * enter N ε) (20 * leave N) * (N:ℝ)^2 + 2*(V:ℝ)/2^512 := by
  let zero : Row k := fun _ => Cryptix.CertiBlake2b.Digest64.zero
  let x : LiveChain.Domain A M := .inr (Chain.last Cryptix.CertiBlake2b.Digest64.zero)
  have blank (u : Row k) : VectorOracle.operation xor u zero = u := funext fun i => xor_blank (u i)
  have mass := mutable_database_bound comp P B (VectorOracle.operation xor) x zero blank Q V
    cost hit (changes label prev n test cert _)
  have room : Fintype.card WireHash.Reply ≤ Fintype.card (Row k) :=
    Fintype.card_le_of_injective (fun d : WireHash.Reply => fun _ : Fin (k+1) => d)
      (fun _ _ h => congrFun h 0)
  have h : (2:ℝ)^512 ≤ Fintype.card (Row k) := by
    change Fintype.card Cryptix.CertiBlake2b.Digest64 ≤ _ at room
    rw [digest_card] at room
    exact_mod_cast room
  exact mass.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) h))

end Cryptix.CertiAkita.V7.LiveRows
