import CryptixProofs.CertiAkita.PairedPublicReplay
import CryptixProofs.CertiAkita.PairedPublicExtract

/-!
# One-oracle APQ2 security for adaptive frames

A resolver names a public reference grid for every statement. The
verifier operates on the actual frame. Disagreement with the supplied
commitment is a separate event, unless the application authenticates
the commitment. There is no periodicity or compactness hypothesis.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Fp128
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open Pinned.MatrixWitness (Witness Success)
open scoped Classical

variable (s : Setup) (context : Digest64 → OuterGkr.Context) (table : Resolver)

/-- Receipt of the same frame, exact opening and both accepted responses. -/
def Recovered (bs : ByteArray) (H : Hash) : Prop :=
  ∃ st b, parse? bs = some (st,b) ∧ matchesTable s table st ∧
    Paired.Consistent s (context st.claim) (table st) b
      (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st)

variable {W : Type} (frame : W → ByteArray)

def bad (w : W) (H : Hash) :=
  (program s context (frame w)).run H = true ∧ ¬Recovered s context table (frame w) H

def mismatch (w : W) (H : Hash) :=
  (program s context (frame w)).run H = true ∧ ¬matchesTable s table (label (frame w))

def within (w : W) (H : Hash) :=
  bad s context table frame w H ∧ matchesTable s table (label (frame w))

def found (w : W) (H : Hash) :=
  Success s ((extract s context table (frame w)).run H)

theorem split (w : W) (H : Hash) (h : bad s context table frame w H) :
    mismatch s context table frame w H ∨ within s context table frame w H := by
  by_cases auth : matchesTable s table (label (frame w))
  · exact .inr ⟨h,auth⟩
  · exact .inl ⟨h.1,auth⟩

theorem to_family (w : W) (H : Hash) (h : within s context table frame w H) :
    Family.failure s (contextOf context) table (label ∘ frame) (packet s table ∘ frame) w H := by
  obtain ⟨⟨pass,fail⟩,auth⟩ := h
  have ok := pass
  rw [program_run] at ok
  obtain ⟨st,b,read,_⟩ := (verify_iff ..).mp ok
  rw [label,read] at auth
  change matchesTable s table st at auth
  rw [at_label s context _ H read,show st.cm = _ from auth] at pass
  simp only [Family.failure,Function.comp_apply,label,packet,read,Option.map_some,
    Option.getD_some,ite_eq_left auth]
  exact ⟨pass,fun e => fail ⟨st,b,read,auth,e⟩⟩

theorem found_eq : found s context table frame =
    Family.found s (contextOf context) table (label ∘ frame) (packet s table ∘ frame) := by
  funext w H
  rw [found,extract_eq]
  rfl

variable [Fintype W] (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

theorem mono {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    {P R : W → (X → Y) → Prop} (h : ∀ w H, P w H → R w H) :
    Qrom.probability A op Q P ≤ Qrom.probability A op Q R := by
  unfold Qrom.probability
  have nn : 0 ≤ 1/(Fintype.card (X → Y):ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) nn
  apply Cryptix.CertiFRI.Qrom.measProb_mono
  exact fun a => h a.2.2 H

theorem authenticated :
    Qrom.probability A Qrom.xor Q (within s context table frame) ≤
      Qrom.probability A Qrom.xor Q (found s context table frame) +
        21/256 * Pinned.target Q := by
  rw [found_eq]
  exact (mono A Qrom.xor Q (to_family s context table frame)).trans
    (Family.reduction s (contextOf context) table _ _ fallback A Q)

theorem reduction :
    Qrom.probability A Qrom.xor Q (bad s context table frame) ≤
      Qrom.probability A Qrom.xor Q (mismatch s context table frame) +
        Qrom.probability A Qrom.xor Q (found s context table frame) +
          21/256 * Pinned.target Q := by
  rw [add_assoc]
  exact (Qrom.probability_split _ _ _ _ _ _ (split s context table frame)).trans
    (add_le_add le_rfl (authenticated s context table frame A Q))

end Cryptix.CertiAkita.OuterAir.Paired.Public
