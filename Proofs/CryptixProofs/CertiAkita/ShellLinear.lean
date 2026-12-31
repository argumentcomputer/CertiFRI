import CryptixProofs.CertiAkita.ShellCancel
import CryptixProofs.CertiAkita.ShellLift
import CryptixProofs.CertiAkita.ShellProfile

/-!
# A vector of actual shell draws in a linear folding equation

For a nonzero block, fixing every other digest leaves at most one
successful slot at the selected index. The event can fix an arbitrary
target polynomial. There is no claim that the entire digest is unique.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation.Shell

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open scoped Classical

variable (p : Profile)

theorem separate {z : Poly q p.d} (ne : z ≠ fun _ => 0) {d e : Digest64}
    (eq : Poly.mul (draw p d).get z = Poly.mul (draw p e).get z) :
    slot p d = slot p e := by
  by_contra different
  obtain ⟨a,nz,small,lift⟩ := shell_difference p d e different
  exact ne (unique p nz small lift eq)

theorem one_slot {P : Digest64 → Prop}
    (det : ∀ d e, P d → P e → slot p d = slot p e) :
    FractionLE P (1 / (2:ℝ)^p.k) := by
  by_cases h : ∃ d, P d
  · obtain ⟨d,hd⟩ := h
    refine (draw_rate_bits p (draw p d)).mono_left fun e he => ?_
    rw [draw,draw,det e d he hd]
  · exact (FractionLE.false.mono_left fun d hd => h ⟨d,hd⟩).mono_right (by positivity)

private theorem sections {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    (i : I) (P : (I → D) → Prop) {r : ℝ}
    (pointwise : ∀ t : {j : I // j ≠ i} → D,
      FractionLE (fun d => P ((Equiv.piSplitAt i fun _ => D).symm (d,t))) r) :
    FractionLE P r := by
  let e := (Equiv.piSplitAt i fun _ => D).symm
  refine ⟨Finset.univ.filter P,?_,fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  rw [← Finset.sum_boole,←Equiv.sum_comp e,Fintype.sum_prod_type_right]
  refine (Finset.sum_le_sum fun t _ => (pointwise t).sum_ite_le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Fintype.card_congr e,
    Fintype.card_prod,Nat.cast_mul]
  ring

variable {n : ℕ}
abbrev Blocks (p : Profile) (n : ℕ) := Fin n → Poly q p.d

def fold (a : Blocks p n) (ds : Fin n → Digest64) : Fin p.d → K :=
  ∑ i, vec (Poly.mul (draw p (ds i)).get (a i))

def equation (a : Blocks p n) (y : Poly q p.d) (ds : Fin n → Digest64) :=
  (∃ i, a i ≠ fun _ => 0) ∧ fold p a ds = vec y

theorem isolate (a : Blocks p n) {ds es : Fin n → Digest64}
    (i : Fin n) (ne : a i ≠ fun _ => 0)
    (eq : fold p a ds = fold p a es) (same : ∀ j, j ≠ i → ds j = es j) :
    slot p (ds i) = slot p (es i) := by
  unfold fold at eq
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ←Finset.sum_erase_add _ (fun j => vec (Poly.mul (draw p (es j)).get (a j))) (Finset.mem_univ i)] at eq
  have rest :
      ∑ j ∈ Finset.univ.erase i, vec (Poly.mul (draw p (ds j)).get (a j)) =
      ∑ j ∈ Finset.univ.erase i, vec (Poly.mul (draw p (es j)).get (a j)) := by
    exact Finset.sum_congr rfl fun j hj => by rw [same j (Finset.mem_erase.mp hj).1]
  rw [rest] at eq
  have samev : vec (Poly.mul (draw p (ds i)).get (a i)) =
      vec (Poly.mul (draw p (es i)).get (a i)) := add_left_cancel eq
  exact separate p ne samev

theorem rate (a : Blocks p n) (y : Poly q p.d) :
    FractionLE (equation p a y) (1/(2:ℝ)^p.k) := by
  by_cases nz : ∃ i, a i ≠ fun _ => 0
  · obtain ⟨i,ne⟩ := nz
    refine sections i _ fun t => one_slot p ?_
    intro d e hd he
    have eq := isolate p a i ne (hd.2.trans he.2.symm) (by
      intro j h
      simp [Equiv.piSplitAt_symm_apply,h])
    simpa only [Equiv.piSplitAt_symm_apply,dite_true] using eq
  · exact (FractionLE.false.mono_left fun _ h => nz h.1).mono_right (by positivity)

end Cryptix.CertiAkita.Separation.Shell
