import CryptixProofs.CertiAkita.QuadDrawSlots
import CryptixProofs.CertiAkita.QuadDrawCount
import CryptixProofs.CertiAkita.QuadField

/-! # Joint work and field-element rate at a prescribed set -/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p F E L model)
open scoped Classical

set_option exponentiation.threshold 512

private theorem pair_card (m n : ℕ) :
    Fintype.card (Fin (2^m) × Fin (2^n)) = 2^(m+n) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_add]

theorem spare_card : Fintype.card Spare = 2^232 :=
  pair_card 104 128

private def restore (u : L × Spare) := join (QuadField.equiv.symm u.1,u.2)

private theorem restore_model (x : E) (t : Spare) : restore (model x,t) = join (x,t) :=
  congrArg (fun y => join (y,t)) (QuadField.equiv.symm_apply_apply x)

theorem draw_rate (s : Finset L) (n : ℕ) (small : s.card ≤ n) :
    FractionLE (fun d => ∃ x, draw? d = some x ∧ model x ∈ s) ((n : ℝ)/2^280) := by
  refine count (U := L) (V := Spare) spare_card restore s n small _ ?_
  rintro d ⟨x,read,mem⟩
  obtain ⟨t,eq⟩ := cover d x read
  exact ⟨model x,mem,t,(restore_model x t).trans eq⟩

end Cryptix.CertiAkita.QuadDraw
