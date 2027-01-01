import CryptixProofs.CertiAkita.LinkSignBatch
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Two-stage analytic range bound

A fixed matrix is probed by independent rank-one signs. Both lists
of probe values are batched with one independent field element.
Reports and the two constant terms may depend arbitrarily on the sign
draws. This bound concerns the product distribution itself.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


open Cryptix.CertiFRI.Oracle

theorem conditional_rate {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop)
    {ε : ℝ} (each : ∀ a, FractionLE (P a) ε) :
    FractionLE (fun u : A × B => P u.1 u.2) ε := by
  classical
  choose S size hit using each
  let fibers := fun a => (S a).image (Prod.mk a)
  have count (a : A) : ((fibers a).card : ℝ) ≤ ε * Fintype.card B :=
    (Nat.cast_le.mpr (show (fibers a).card ≤ (S a).card from Finset.card_image_le)).trans
      (size a)
  refine ⟨Finset.univ.biUnion fibers,?_,?_⟩
  · have bound : ((Finset.univ.biUnion fibers).card : ℝ) ≤ ∑ a, ((fibers a).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine bound.trans ((Finset.sum_le_sum fun a _ => count a).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
    ring
  · rintro ⟨a,b⟩ ok
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨b,hit a b ok,rfl⟩⟩

variable {I J L : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  [Field L] [Fintype L]

abbrev Signs (I J : Type) := Fin 704 → Draw I J

def Miss (φ : K →+* L) (X : I → J → K) (report : Signs I J → Fin 704 → ℤ)
    (c d : Signs I J → L) (u : Signs I J × L) : Prop :=
  Bad X ∧ (∀ i, (report u.1 i).natAbs ≤ 2^83) ∧
    mix (c u.1) (φ ∘ claimed (report u.1)) u.2 =
      mix (d u.1) (φ ∘ observed X u.1) u.2

theorem joint_rate (φ : K →+* L) (X : I → J → K) (report : Signs I J → Fin 704 → ℤ)
    (c d : Signs I J → L) :
    FractionLE (Miss φ X report c d) (1/2^290 + 704 / (Fintype.card L : ℝ)) := by
  let collision := fun a : Signs I J => fun w : L =>
    Wrong X a (report a) ∧ mix (c a) (φ ∘ claimed (report a)) w =
      mix (d a) (φ ∘ observed X a) w
  have power : ∀ a, FractionLE (collision a) (704 / (Fintype.card L : ℝ)) := by
    intro a
    by_cases wrong : Wrong X a (report a)
    · exact (probe_extension_rate φ X a (report a) (c a) (d a) wrong).mono_left fun _ h => h.2
    · exact (FractionLE.false.mono_left (q := collision a) fun _ h => wrong h.1).mono_right
        (by positivity)
  have signs : FractionLE (fun u : Signs I J × L =>
      Bad X ∧ ∀ i, Good X (u.1 i)) (1/2^290) := (false_accept_704 X).comap Balanced.fst
  apply (signs.or (conditional_rate collision power)).mono_left
  rintro ⟨a,w⟩ ⟨bad,bounded,same⟩
  by_cases wrong : Wrong X a (report a)
  · exact .inr ⟨wrong,same⟩
  · exact .inl ⟨bad,correct_good bounded wrong⟩

end Cryptix.CertiAkita.LinkSign
