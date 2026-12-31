import CryptixProofs.CertiAkita.LinkedPathProgress

/-!
# A scalar QROM bound for a selected absorption chain

The verifier reads each parent digest and the terminal counter stream.
The recorded path need only be present on the event being bounded.
The two changes of query representation do not add prover calls.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

set_option exponentiation.threshold 512

variable {M : Type} {k : ℕ} (prev : M → Digest64)
  (n : ℕ) (test : List M → Row k → Prop)

abbrev Address (M : Type) (k : ℕ) := Linked.Address M Unit k
abbrev Oracle (M : Type) (k : ℕ) := Address M k → Digest64
abbrev Program (M : Type) (k : ℕ) := OracleComp (fun _ : Key M => Row k)

def scalar (T : Key M → Row k) : Oracle M k := Function.uncurry T ∘ Linked.lane

def price (Q V : ℕ) (ε : ℝ) :=
  let N := Q+1+V
  8 * ((N:ℝ)^2) * max ε (2*(N:ℝ)/2^512) + 2*(V:ℝ)/2^512

variable {W α : Type} [Fintype W] [Fintype M] [DecidableEq M]
  (comp : W → Program M k α) (P : W → Oracle M k → Prop)
  (A : Prover (Address M k) Digest64 W) (Q V : ℕ) {ε : ℝ}

theorem bound (positive : 0 ≤ ε) (rare : ∀ ms, ms.length = n → FractionLE (test ms) ε)
    (cost : ∀ w, (comp w).QueryBound V)
    (hit : witnesses comp (fun w H => P w (scalar H)) (bad prev n test)) :
    probability A xor Q P ≤ price Q V ε := by
  let zero := fun _ : Fin (k+1) => Digest64.zero
  let point : Key M := last Digest64.zero
  have blank (u : Row k) : VectorOracle.operation xor u zero = u :=
    funext fun i => xor_blank (u i)
  let B := InputEmbed.simulator Linked.lane A
  let view := fun w (T : Key M → Row k) => P w (scalar T)
  have embed := InputEmbed.probability_eq Linked.lane A xor Q P
  have vector := VectorSingle.probability_eq B xor Q view
  let read := fun u : Fin (k+1) × Digest64 × W => u.2.2
  have priceDB := database_bound (comp ∘ read) (fun u T => view (read u) T)
    (VectorSingle.simulator B) (VectorOracle.operation xor) point zero blank Q V
    (fun u => cost (read u)) (fun u H => hit (read u) H) (progress prev n test positive rare _)
  have space : Fintype.card Digest64 ≤ Fintype.card (Row k) :=
    Fintype.card_le_of_injective (fun d : Digest64 => fun _ : Fin (k+1) => d)
      (fun _ _ e => congrFun e 0)
  rw [digest_card] at space
  have room : (2:ℝ)^512 ≤ Fintype.card (Row k) := by exact_mod_cast space
  exact embed.trans_le (vector.trans_le (priceDB.trans
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) room))))

end Cryptix.CertiAkita.Qrom.Chain
