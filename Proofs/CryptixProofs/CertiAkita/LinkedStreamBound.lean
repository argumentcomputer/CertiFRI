import CryptixProofs.CertiAkita.LinkedProgress
import CryptixProofs.CertiAkita.VectorSingle
import CryptixProofs.CertiAkita.InputEmbed

/-!
# Adaptively selected message followed by a digest-indexed stream

The prover can query either role in any order, including in superposition.
A vector call simulates one scalar call. After measurement, two more
vector reads record the parent and its selected child. A single
database estimate covers all choices of the measured parent.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Linked

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

set_option exponentiation.threshold 512

variable {M I W : Type} {k : ℕ} (level : M → I)
  (test : M → Stream k → Prop) (pick : W → Option M)

abbrev Address (M I : Type) (k : ℕ) := M ⊕ (Site I × Fin (k+1))

def check (w : W) : OracleComp (fun _ : X M I => Stream k) Unit :=
  match pick w with
  | none => .pure ()
  | some m => .queryBind (.inl m) fun u =>
    .queryBind (.inr (child level m u)) fun _ => .pure ()

def event (w : W) (H : X M I → Stream k) :=
  ∃ m, pick w = some m ∧ test m (H (.inr (child level m (H (.inl m)))))

theorem budget (w : W) :
    (check (k := k) level pick w).QueryBound 2 := by
  rw [check]
  split
  · exact OracleComp.queryBound_pure ..
  · exact fun _ _ => OracleComp.queryBound_pure ..

theorem recorded : witnesses (check level pick) (event level test pick) (bad level test) := by
  rintro w H ⟨m,selected,yes⟩ D seen
  simp only [check,selected,OracleReplay.trace] at seen
  refine .inr ⟨m,H (.inl m),_,seen _ _ (List.mem_cons_self ..),?_,yes⟩
  exact seen _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def price (Q : ℕ) (ε : ℝ) :=
  8 * ((Q+3 : ℕ):ℝ)^2 * max ε (((Q+3 : ℕ):ℝ)/2^512) + 4/2^512

variable [Fintype M] [Fintype I] [Fintype W] [DecidableEq M] [DecidableEq I]
  (base : I) (Q : ℕ) {ε : ℝ} (nonneg : 0 ≤ ε) (rare : ∀ m, FractionLE (test m) ε)

include base nonneg rare in
theorem vector (A : Prover (X M I) (Stream k) W) :
    probability A (VectorOracle.operation xor) Q (event level test pick) ≤ price Q ε := by
  let zero := fun _ : Fin (k+1) => Digest64.zero
  let point : X M I := .inr (base,Digest64.zero)
  have blank (u : Stream k) : VectorOracle.operation xor u zero = u :=
    funext fun i => xor_blank (u i)
  have h := database_bound (check level pick) (event level test pick) A
    (VectorOracle.operation xor) point zero blank Q 2 (budget level pick)
    (recorded level test pick) (progress_max level test nonneg rare _)
  have room : Fintype.card Digest64 ≤ Fintype.card (Stream k) :=
    Fintype.card_le_of_injective (fun d : Digest64 => fun _ : Fin (k+1) => d)
      (fun _ _ eq => congrFun eq 0)
  rw [digest_card] at room
  have wide : (2:ℝ)^512 ≤ Fintype.card (Stream k) := by exact_mod_cast room
  unfold price
  rw [show (4:ℝ) = 2 * (2:ℝ) by norm_num]
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) wide))

def hit (w : W) (H : Address M I k → Digest64) :=
  ∃ m, pick w = some m ∧ test m (fun i => H (.inr ((level m,H (.inl m)),i)))

def lane : Address M I k ↪ (X M I × Fin (k+1)) where
  toFun
    | .inl m => (.inl m,0)
    | .inr (s,i) => (.inr s,i)
  inj' := by
    rintro (m|⟨s,i⟩) (n|⟨t,j⟩) h <;> simp_all

include base nonneg rare in
theorem scalar (A : Prover (Address M I k) Digest64 W) :
    probability A xor Q (hit level test pick) ≤ price Q ε := by
  let B := InputEmbed.simulator lane A
  let C := VectorSingle.simulator B
  have h := InputEmbed.probability_eq lane A xor Q (hit level test pick)
  have changeBasis := VectorSingle.probability_eq B xor Q (event level test pick)
  have step := vector level test (fun s : Fin (k+1) × Digest64 × W => pick s.2.2)
    base Q nonneg rare C
  exact h.trans_le (changeBasis.trans_le step)

end Cryptix.CertiAkita.Qrom.Linked
