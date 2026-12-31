import CryptixProofs.CertiAkita.V7CoeffBound

/-!
# Three layout-8 curve-list profiles

The integer premises express both sides of the rounded agreement
threshold. The ceiling variants discharge these premises over the
reals and can be applied directly at each degree in the FRI schedule.
The exceptional 136-query profile has its own threshold and degree.
-/

namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI.CurveListCAProof
open Cryptix.CertiFRI.P3.Exec (curveListRatioBound)

variable {n d A B p q R L : ℕ}

theorem coeff_lb3 (hd : 256 ≤ d) (hn : n = 8*d)
    (lo : 215*n ≤ 512*A) (hi : 512*(A-1) < 215*n) (le : A ≤ n) (pos : 1 ≤ A) :
    curveListCoeff n d A ≤ curveListRatioBound 8 5 16 * d :=
  coeff hd (by decide) hn (by decide) lo hi le pos (by decide) (by decide)

theorem coeff_lb4 (hd : 256 ≤ d) (hn : n = 16*d)
    (lo : 5*n ≤ 16*A) (hi : 16*(A-1) < 5*n) (le : A ≤ n) (pos : 1 ≤ A) :
    curveListCoeff n d A ≤ curveListRatioBound 16 4 20 * d :=
  coeff hd (by decide) hn (by decide) lo hi le pos (by decide) (by decide)

theorem coeff_ep1 (hd : 256 ≤ d) (hn : n = 16*d)
    (lo : 19*n ≤ 64*A) (hi : 64*(A-1) < 19*n) (le : A ≤ n) (pos : 1 ≤ A) :
    curveListCoeff n d A ≤ curveListRatioBound 16 5 23 * d :=
  coeff hd (by decide) hn (by decide) lo hi le pos (by decide) (by decide)

theorem ceil_facts (hn : 0 < n) (hp : 0 < p) (ratio : p ≤ q) :
    let a := ⌈((p : ℝ)/q)*(n : ℝ)⌉₊
    p*n ≤ q*a ∧ q*(a-1) < p*n ∧ a ≤ n ∧ 1 ≤ a := by
  intro a
  have hq : 0 < q := hp.trans_le ratio
  have qr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have pos : 0 < a := Nat.ceil_pos.mpr (by positivity)
  have bounds := (Nat.ceil_eq_iff (R := ℝ) pos.ne').mp
    (show ⌈((p : ℝ)/q)*(n : ℝ)⌉₊ = a from rfl)
  rw [div_mul_eq_mul_div,lt_div_iff₀ qr,div_le_iff₀ qr] at bounds
  refine ⟨?_,?_,Nat.ceil_le.mpr ?_,pos⟩
  · rw [Nat.mul_comm q a]
    exact_mod_cast bounds.2
  · rw [Nat.mul_comm q (a-1)]
    exact_mod_cast bounds.1
  · rw [div_mul_eq_mul_div,div_le_iff₀ qr,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ratio) (Nat.cast_nonneg _)

theorem coeff_ceil (hd : 256 ≤ d) (hB : 0 < B) (hn : n = B*d)
    (hp : 0 < p) (ratio : p ≤ q)
    (hR : 2*q^2 < R*(B*p^2-q^2)) (hL : R*(p*B*256+q) ≤ (L+1)*q*(256-1)) :
    curveListCoeff n d ⌈((p : ℝ)/q)*(n : ℝ)⌉₊ ≤ curveListRatioBound B R L * d := by
  have hnpos : 0 < n := by rw [hn];positivity
  obtain ⟨lo,hi,le,pos⟩ := ceil_facts hnpos hp ratio
  exact coeff hd hB hn (hp.trans_le ratio) lo hi le pos hR hL

theorem coeff_lb3_ceil (hd : 256 ≤ d) (hn : n = 8*d) :
    curveListCoeff n d ⌈((215 : ℝ)/512)*(n : ℝ)⌉₊ ≤ curveListRatioBound 8 5 16 * d := by
  simpa only [Nat.cast_ofNat] using coeff_ceil (p := 215) (q := 512) (R := 5) (L := 16)
    hd (by decide) hn (by decide) (by decide) (by decide) (by decide)

theorem coeff_lb4_ceil (hd : 256 ≤ d) (hn : n = 16*d) :
    curveListCoeff n d ⌈((5 : ℝ)/16)*(n : ℝ)⌉₊ ≤ curveListRatioBound 16 4 20 * d := by
  simpa only [Nat.cast_ofNat] using coeff_ceil (p := 5) (q := 16) (R := 4) (L := 20)
    hd (by decide) hn (by decide) (by decide) (by decide) (by decide)

theorem coeff_ep1_ceil (hd : 256 ≤ d) (hn : n = 16*d) :
    curveListCoeff n d ⌈((19 : ℝ)/64)*(n : ℝ)⌉₊ ≤ curveListRatioBound 16 5 23 * d := by
  simpa only [Nat.cast_ofNat] using coeff_ceil (p := 19) (q := 64) (R := 5) (L := 23)
    hd (by decide) hn (by decide) (by decide) (by decide) (by decide)

end Cryptix.CertiAkita.V7
