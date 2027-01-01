import CryptixProofs.CertiAkita.QuadPostDraw
import CryptixProofs.CertiAkita.QuadPostProduct

/-!
# One-work, three-coordinate post-report rate

A fixed bad first coordinate has at most 126 field values.
For every other first coordinate, the second bad set has at
most four values. The final bad set may depend on both earlier
coordinates. All first-coordinate successes paid for the 24-bit
work predicate. Neither of the later coordinates repeats that test.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p F E L model)
open scoped Classical

set_option exponentiation.threshold 512


def Limited {U : Type} (P : U → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset U, s.card ≤ n ∧ ∀ x, P x → x ∈ s

theorem Limited.roots {U : Type} [Field U] (f : Polynomial U) (n : ℕ)
    (degree : f.natDegree ≤ n) (ne : f ≠ 0) :
    Limited (fun x => f.eval x = 0) n := by
  refine ⟨f.roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans degree),?_⟩
  intro x hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr hx)

theorem Limited.mono {U : Type} {P R : U → Prop} {n : ℕ}
    (h : Limited P n) (imp : ∀ x, R x → P x) : Limited R n := by
  obtain ⟨s,size,hit⟩ := h
  exact ⟨s,size,fun x ok => hit x (imp x ok)⟩

theorem Limited.collision {U : Type} [Field U] (f g : Polynomial U) (n : ℕ)
    (df : f.natDegree ≤ n) (dg : g.natDegree ≤ n) (ne : f ≠ g) :
    Limited (fun x => f.eval x = g.eval x) n := by
  have bound := (Polynomial.natDegree_sub_le f g).trans (max_le df dg)
  apply (Limited.roots (f-g) n bound (sub_ne_zero.mpr ne)).mono
  intro x eq
  rw [Polynomial.eval_sub,eq,sub_self]

theorem Limited.draw {P : L → Prop} {n : ℕ} (h : Limited P n) :
    FractionLE (Through draw? (P ∘ model)) ((n : ℝ)/2^280) := by
  obtain ⟨s,size,hit⟩ := h
  apply (draw_rate s n size).mono_left
  rintro d ⟨x,ok,bad⟩
  exact ⟨x,ok,hit _ bad⟩

theorem Limited.plain {P : L → Prop} {n : ℕ} (h : Limited P n) :
    FractionLE (Through plain? (P ∘ model)) ((n : ℝ)/2^256) := by
  obtain ⟨s,size,hit⟩ := h
  apply (plain_rate s n size).mono_left
  rintro d ⟨x,ok,bad⟩
  exact ⟨x,ok,hit _ bad⟩

private def order (D : Type) : (Fin 3 → D) ≃ D × D × D where
  toFun v := (v 0,v 1,v 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem post_rate (P : L → Prop) (R : L → L → Prop) (W : L → L → L → Prop)
    (first : Limited P 126) (second : ∀ r, ¬ P r → Limited (R r) 4)
    (third : ∀ r s, ¬ P r → ¬ R r s → Limited (W r s) 704) :
    FractionLE (fun v => ∃ r s w, post? v = some (r,s,w) ∧
      (P (model r) ∨ R (model r) (model s) ∨ W (model r) (model s) (model w)))
      (834/2^280) := by
  have count := triple_rate draw? plain? (P ∘ model)
    (fun r => R (model r) ∘ model) (fun r s => W (model r) (model s) ∘ model)
    (β := ((4 : ℕ) : ℝ)/2^256) (γ := ((704 : ℕ) : ℝ)/2^256)
    (by positivity) (by positivity) work_rate first.draw
    (fun r hr => (second _ hr).plain) (fun r s hr hs => (third _ _ hr hs).plain)
  have total : ((126 : ℕ) : ℝ)/2^280 + 1/2^24 *
      (((4 : ℕ) : ℝ)/2^256 + ((704 : ℕ) : ℝ)/2^256) = 834/2^280 := by
    norm_num
  apply ((count.mono_right total.le).comap
    (Cryptix.CertiFRI.Oracle.Balanced.of_equiv (order Digest64))).mono_left
  rintro v ⟨r,s,w,read,bad⟩
  obtain ⟨hr,hs,hw⟩ := (post_iff v r s w).mp read
  exact ⟨r,s,w,hr,hs,hw,bad⟩

end Cryptix.CertiAkita.QuadDraw
