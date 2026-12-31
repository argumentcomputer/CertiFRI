import CryptixProofs.CertiAkita.V7Checked
import CryptixProofs.CertiAkita.PairedPublicRelation
import CryptixProofs.CertiAkita.JointSingle
import CryptixProofs.CertiAkita.JointBounds

/-!
# The v7 witness and APQ2 consistency checks on one measured output

The domains here are the independent-block v7 sponge model and the
statement-scoped APQ2 oracle. A prover may query either domain at each
step in superposition. The same output determines the full inner batch
and the outer frame. Only the oracle functions are independent.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Combined

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open OuterAir OuterAir.Paired OuterGkr
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical Cryptix.CertiAkita.V7.Sponge

private theorem average {T : Type} [Fintype T] [Nonempty T] (f g : T → ℝ) (c : ℝ)
    (each : ∀ x, f x ≤ g x + c) :
    1/(Fintype.card T:ℝ) * ∑ x, f x ≤ 1/(Fintype.card T:ℝ) * ∑ x, g x + c := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => each x)
    (by positivity : 0 ≤ 1/(Fintype.card T:ℝ))).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add,
    ←mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

variable (sys : System5) (b : BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)

abbrev Domain := Public.Domain ⊕ Checked.Index sys b
abbrev Hash := Domain sys b → Digest64
abbrev Inner := Checked.Index sys b → Digest64

variable {W : Type}
  (permit : Public.Statement → Bool) (s : Setup) (ctx : Digest64 → Context)
  (table : Public.Resolver) (packet : W → ByteArray) (attempt : W → Option Sponge.Attempt)

def fails (w : W) (H : Public.Hash) (G : Inner sys b) :=
  ∃ a, attempt w = some a ∧
    (Public.real permit s ctx (packet w)).run H = true ∧
    Checked.Accepted sys b init a G ∧
    ¬ (Checked.Good sys a ∧ ∃ g, Public.Relation s ctx (Public.label (packet w)) g)

def bad (w : W) (H : Hash sys b) :=
  fails sys b init permit s ctx packet attempt w (H ∘ Sum.inl) (H ∘ Sum.inr)

def witness (w : W) (H : Hash sys b) :=
  Public.found s ctx table packet w (H ∘ Sum.inl)

theorem split (w : W) (H : Public.Hash) (G : Inner sys b)
    (fail : fails sys b init permit s ctx packet attempt w H G) :
    Public.unsound permit s ctx packet w H ∨ Checked.bad sys b init attempt w G := by
  obtain ⟨a,parse,outer,inner,bad⟩ := fail
  by_cases good : Checked.Good sys a
  · exact .inl ⟨outer,fun valid => bad ⟨good,valid⟩⟩
  · exact .inr ⟨a,parse,inner,good⟩

variable [Fintype W]
  (A : Qrom.Joint Public.Domain (Checked.Index sys b) Digest64 W) (Q : ℕ)

theorem outer_bound (assigned : Public.Assigned permit s table) :
    A.probability₂ Qrom.xor Q (fun w H _ => Public.unsound permit s ctx packet w H) ≤
      A.probability₂ Qrom.xor Q (fun w H _ => Public.found s ctx table packet w H) +
        21/256 * Pinned.target Q := by
  unfold Qrom.Joint.probability₂
  refine average _ _ _ fun G => ?_
  have h := Public.relation_bound permit s ctx table
    (fun w : Checked.Index sys b × Digest64 × W => packet w.2.2)
    (A.left Qrom.xor G) Q assigned
  exact h

theorem inner_bound (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (limit : Q+1+Checked.usage sys b ≤ 2^128) :
    A.probability₂ Qrom.xor Q (fun w _ G => Checked.bad sys b init attempt w G) ≤
      194/256 * (((Q+Checked.usage sys b+1:ℕ):ℝ)/2^128)^2 := by
  refine A.right_bound _ _ _ fun H => ?_
  have h := Checked.witness sys b init (fun w : Public.Domain × Digest64 × W => attempt w.2.2)
    (A.right Qrom.xor Q H) Q prepared key limit
  exact h

def checks (n : ℕ) := Q + n + 101

def curve (n : ℕ) := (((checks Q n : ℕ):ℝ)/2^128)^2

theorem price (n : ℕ) :
    21/256 * Pinned.target Q + 194/256 * (((Q+n+1:ℕ):ℝ)/2^128)^2 ≤
      215/256 * curve Q n := by
  have x : Pinned.target Q ≤ curve Q n := by unfold Pinned.target curve checks;gcongr;omega
  have y : (((Q+n+1:ℕ):ℝ)/2^128)^2 ≤ curve Q n := by unfold curve checks;gcongr;omega
  linarith only [x,y]

theorem joint (assigned : Public.Assigned permit s table)
    (prepared : Profile.prepared sys b = true) (key : FixedKey.check (Profile.capped sys) b = true)
    (limit : Q+1+Checked.usage sys b ≤ 2^128) :
    A.probability₂ Qrom.xor Q (fails sys b init permit s ctx packet attempt) ≤
      A.probability₂ Qrom.xor Q (fun w H _ => Public.found s ctx table packet w H) +
      215/256 * curve Q (Checked.usage sys b) := by
  have outer := outer_bound sys b permit s ctx table packet A Q assigned
  have inner := inner_bound sys b init attempt A Q prepared key limit
  refine (A.probability₂_split _ _ _ _ _ (split sys b init permit s ctx packet attempt)).trans
    ((add_le_add outer inner).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (price Q _)

end Cryptix.CertiAkita.V7.Combined
