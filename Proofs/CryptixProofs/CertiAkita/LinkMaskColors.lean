import CryptixProofs.CertiAkita.LinkMaskOverlay
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Enough colorings to isolate the terminal digest

A coloring fails when the terminal is not red, or when it is red
together with at least one earlier digest. Earlier digests may repeat.
The final digest must be absent from the earlier list.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


def Plenty {A : Type} [Fintype A] (P : A → Prop) : Prop :=
  FractionLE (fun a => ¬ P a) (127/128)

variable {A : Type} [Fintype A] {P R : A → Prop}

theorem Plenty.mono (h : Plenty P) (imp : ∀ a, P a → R a) : Plenty R :=
  FractionLE.mono_left h fun a ha => mt (imp a) ha

protected theorem Plenty.true : Plenty (fun _ : A => True) :=
  (FractionLE.false.mono_right (by norm_num : (0 : ℝ) ≤ 127/128)).mono_left
    fun _ no => no trivial

theorem Plenty.mass (h : Plenty P) :
    (Fintype.card A : ℝ) ≤ 128 * ((Finset.univ.filter P).card : ℝ) := by
  unfold Plenty at h
  have bound := h.card_filter_le
  have split : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter (fun a => ¬ P a)).card : ℝ) = Fintype.card A := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := P)).trans
      Finset.card_univ
  linarith only [split,bound]

def separates (prior : List Digest64) (target : Digest64) (color : Color) : Prop :=
  color target = 0 ∧ ∀ d ∈ prior, color d ≠ 0

theorem nonred_rate (d : Digest64) :
    FractionLE (fun c : Color => c d ≠ 0) (63/64) := by
  have rate : FractionLE (fun a : Fin 64 => a ≠ 0) (63/64) := by
    refine ⟨Finset.univ.erase 0,?_,fun a ha => Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    norm_num
  exact rate.comap (Balanced.eval d)

theorem both_red_rate {target d : Digest64} (ne : target ≠ d) :
    FractionLE (fun c : Color => c target = 0 ∧ c d = 0) (1/4096) := by
  let pair : Bool → Digest64 := fun b => if b then d else target
  have inj : Function.Injective pair := by
    intro a b
    cases a <;> cases b <;> simp [pair,ne,ne.symm]
  have rate : FractionLE (fun f : Bool → Fin 64 => f = fun _ => 0) (1/4096) := by
    refine ⟨{fun _ => 0},?_,fun _ h => Finset.mem_singleton.mpr h⟩
    rw [Finset.card_singleton,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    norm_num
  apply (rate.comap (Balanced.precomp_injective inj)).mono_left
  rintro c ⟨red,other⟩
  funext b
  cases b
  · exact red
  · exact other

theorem separates_plenty {prior : List Digest64} {target : Digest64}
    (short : prior.length ≤ 31) (fresh : target ∉ prior) : Plenty (separates prior target) := by
  have repeats : FractionLE (fun c : Color => ∃ d ∈ prior, c target = 0 ∧ c d = 0)
      (prior.length * (1/4096 : ℝ)) :=
    FractionLE.exists_mem_list prior (fun d hd => both_red_rate (target := target) (d := d)
      (fun eq => fresh (by rw [eq]; exact hd)))
  have loss : (63/64 : ℝ) + prior.length * (1/4096 : ℝ) ≤ 127/128 := by
    have n : (prior.length : ℝ) ≤ 31 := by exact_mod_cast short
    linarith only [n]
  unfold Plenty
  apply (((nonred_rate target).or repeats).mono_right loss).mono_left
  intro c fail
  by_cases red : c target = 0
  · right
    by_contra absent
    exact fail ⟨red,fun d hd color => absent ⟨d,hd,red,color⟩⟩
  · exact .inl red

end Cryptix.CertiAkita.Qrom.Chain
