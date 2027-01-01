import CryptixProofs.CertiAkita.QuadDrawRate

/-! # Polynomial root tests in the full digest space -/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p F E L model)
open scoped Classical

set_option exponentiation.threshold 512

theorem root_rate (f : Polynomial L) (n : ℕ) (degree : f.natDegree ≤ n) (ne : f ≠ 0) :
    FractionLE (fun d => ∃ x, draw? d = some x ∧ f.eval (model x) = 0)
      ((n : ℝ)/2^280) := by
  have card : f.roots.toFinset.card ≤ n :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans degree)
  apply (draw_rate f.roots.toFinset n card).mono_left
  rintro d ⟨x,read,zero⟩
  exact ⟨x,read,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr zero)⟩

theorem collision_rate (f g : Polynomial L) (n : ℕ) (df : f.natDegree ≤ n)
    (dg : g.natDegree ≤ n) (ne : f ≠ g) :
    FractionLE (fun d => ∃ x, draw? d = some x ∧ f.eval (model x) = g.eval (model x))
      ((n : ℝ)/2^280) := by
  have degree := (Polynomial.natDegree_sub_le f g).trans (max_le df dg)
  apply (root_rate (f-g) n degree (sub_ne_zero.mpr ne)).mono_left
  rintro d ⟨x,read,same⟩
  exact ⟨x,read,by rw [Polynomial.eval_sub,same,sub_self]⟩

end Cryptix.CertiAkita.QuadDraw
