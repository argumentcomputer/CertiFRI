import CryptixProofs.CertiAkita.V7Coeff

/-!
# Layout-8 curve coefficient regression checks

The locks include the CertiFRI definitions used at the call site, the
integer and real-ceiling statements, and the values at the minimum degree.
-/

open Cryptix.CertiAkita Cryptix.CertiFRI.CurveListCAProof
  Cryptix.CertiFRI.P3.Exec

namespace Cryptix.CertiAkita.V7

/-- All three multiplicity and Y-degree bounds are attained at d = 256. -/
theorem boundary :
    (⌈(215:ℝ)/512 * 2048⌉₊ = 860 ∧ gsMult 2048 256 860 = 5 ∧ gsDegY 2048 256 860 = 16) ∧
    (⌈(5:ℝ)/16 * 4096⌉₊ = 1280 ∧ gsMult 4096 256 1280 = 4 ∧ gsDegY 4096 256 1280 = 20) ∧
    (⌈(19:ℝ)/64 * 4096⌉₊ = 1216 ∧ gsMult 4096 256 1216 = 5 ∧ gsDegY 4096 256 1216 = 23) := by
  refine ⟨⟨?_,by decide,by decide⟩,⟨?_,by decide,by decide⟩,⟨?_,by decide,by decide⟩⟩ <;>
    rw [Nat.ceil_eq_iff (by decide)] <;> norm_num

theorem ratio_values :
    curveListRatioBound 8 5 16 = 16275648 ∧ curveListRatioBound 16 4 20 = 39448200 ∧
      curveListRatioBound 16 5 23 = 92798514 := by decide

end Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiFRI.CurveListCAProof.gsMult : ℕ → ℕ → ℕ → ℕ :=
fun n d A => 2 * (d - 1) * n / (A ^ 2 - n * (d - 1)) + 1
-/
#guard_msgs (whitespace := lax) in
#print gsMult

/--
info: def Cryptix.CertiFRI.CurveListCAProof.gsDegX : ℕ → ℕ → ℕ → ℕ :=
fun n d A => gsMult n d A * A - 1
-/
#guard_msgs (whitespace := lax) in
#print gsDegX

/--
info: def Cryptix.CertiFRI.CurveListCAProof.gsDegY : ℕ → ℕ → ℕ → ℕ :=
fun n d A => if d ≤ 1 then 0 else gsDegX n d A / (d - 1)
-/
#guard_msgs (whitespace := lax) in
#print gsDegY

/--
info: def Cryptix.CertiFRI.CurveListCAProof.curveListCoeff : ℕ → ℕ → ℕ → ℕ :=
fun n d A =>
  if d = 0 then n
  else
    if d = 1 then n * (n / A + 1)
    else
      have r := gsMult n d A;
      have D_X := gsDegX n d A;
      have L_Y := gsDegY n d A;
      have D_Z1 := (r + 1) * L_Y;
      have B3 := (L_Y ^ 2 + 4 * L_Y + 4 + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1;
      have B4 := (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y);
      max ((2 * L_Y + 1) * D_X) (2 * D_Z1 + L_Y * max B3 B4)
-/
#guard_msgs (whitespace := lax) in
#print curveListCoeff

/--
info: def Cryptix.CertiFRI.P3.Exec.curveListRatioBound : ℕ → ℕ → ℕ → ℕ :=
fun B Rmax Lmax =>
  have Zmax := (Rmax + 1) * Lmax;
  have B3c := (Lmax ^ 2 + 4 * Lmax + 4 + 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1)) * Zmax;
  have B4c := (4 * Lmax + 2) * Zmax + B * (Zmax + Lmax);
  max (B * (B + 1)) (max ((2 * Lmax + 1) * Rmax * B) (2 * Zmax + Lmax * max B3c B4c))
-/
#guard_msgs (whitespace := lax) in
#print curveListRatioBound

/--
info: @V7.multiplicity : ∀ {n d A B p q R : ℕ},
  0 < d → 0 < B → n = B * d → p * n ≤ q * A → 2 * q ^ 2 < R * (B * p ^ 2 - q ^ 2) → gsMult n d A ≤ R
-/
#guard_msgs (whitespace := lax) in
#check @V7.multiplicity

/--
info: @V7.y_numerator : ∀ {n d A B p q R L : ℕ},
  256 ≤ d →
    n = B * d →
      0 < q → q * (A - 1) < p * n → 1 ≤ A → R * (p * B * 256 + q) ≤ (L + 1) * q * (256 - 1) → R * A ≤ (L + 1) * (d - 1)
-/
#guard_msgs (whitespace := lax) in
#check @V7.y_numerator

/--
info: @V7.degree_y : ∀ {n d A B p q R L : ℕ},
  256 ≤ d →
    n = B * d →
      0 < q →
        q * (A - 1) < p * n →
          1 ≤ A → gsMult n d A ≤ R → R * (p * B * 256 + q) ≤ (L + 1) * q * (256 - 1) → gsDegY n d A ≤ L
-/
#guard_msgs (whitespace := lax) in
#check @V7.degree_y

/--
info: @V7.assemble : ∀ {n d A B R L : ℕ},
  2 ≤ d → n = B * d → A ≤ n → gsMult n d A ≤ R → gsDegY n d A ≤ L → curveListCoeff n d A ≤ curveListRatioBound B R L * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.assemble

/--
info: @V7.coeff : ∀ {n d A B p q R L : ℕ},
  256 ≤ d →
    0 < B →
      n = B * d →
        0 < q →
          p * n ≤ q * A →
            q * (A - 1) < p * n →
              A ≤ n →
                1 ≤ A →
                  2 * q ^ 2 < R * (B * p ^ 2 - q ^ 2) →
                    R * (p * B * 256 + q) ≤ (L + 1) * q * (256 - 1) →
                      curveListCoeff n d A ≤ curveListRatioBound B R L * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff

/--
info: @V7.coeff_lb3 : ∀ {n d A : ℕ},
  256 ≤ d →
    n = 8 * d →
      215 * n ≤ 512 * A →
        512 * (A - 1) < 215 * n → A ≤ n → 1 ≤ A → curveListCoeff n d A ≤ curveListRatioBound 8 5 16 * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_lb3

/--
info: @V7.coeff_lb4 : ∀ {n d A : ℕ},
  256 ≤ d →
    n = 16 * d →
      5 * n ≤ 16 * A → 16 * (A - 1) < 5 * n → A ≤ n → 1 ≤ A → curveListCoeff n d A ≤ curveListRatioBound 16 4 20 * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_lb4

/--
info: @V7.coeff_ep1 : ∀ {n d A : ℕ},
  256 ≤ d →
    n = 16 * d →
      19 * n ≤ 64 * A → 64 * (A - 1) < 19 * n → A ≤ n → 1 ≤ A → curveListCoeff n d A ≤ curveListRatioBound 16 5 23 * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_ep1

/--
info: @V7.ceil_facts : ∀ {n p q : ℕ},
  0 < n →
    0 < p →
      p ≤ q →
        have a := ⌈↑p / ↑q * ↑n⌉₊;
        p * n ≤ q * a ∧ q * (a - 1) < p * n ∧ a ≤ n ∧ 1 ≤ a
-/
#guard_msgs (whitespace := lax) in
#check @V7.ceil_facts

/--
info: @V7.coeff_ceil : ∀ {n d B p q R L : ℕ},
  256 ≤ d →
    0 < B →
      n = B * d →
        0 < p →
          p ≤ q →
            2 * q ^ 2 < R * (B * p ^ 2 - q ^ 2) →
              R * (p * B * 256 + q) ≤ (L + 1) * q * (256 - 1) →
                curveListCoeff n d ⌈↑p / ↑q * ↑n⌉₊ ≤ curveListRatioBound B R L * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_ceil

/--
info: @V7.coeff_lb3_ceil : ∀ {n d : ℕ},
  256 ≤ d → n = 8 * d → curveListCoeff n d ⌈215 / 512 * ↑n⌉₊ ≤ curveListRatioBound 8 5 16 * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_lb3_ceil

/--
info: @V7.coeff_lb4_ceil : ∀ {n d : ℕ},
  256 ≤ d → n = 16 * d → curveListCoeff n d ⌈5 / 16 * ↑n⌉₊ ≤ curveListRatioBound 16 4 20 * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_lb4_ceil

/--
info: @V7.coeff_ep1_ceil : ∀ {n d : ℕ},
  256 ≤ d → n = 16 * d → curveListCoeff n d ⌈19 / 64 * ↑n⌉₊ ≤ curveListRatioBound 16 5 23 * d
-/
#guard_msgs (whitespace := lax) in
#check @V7.coeff_ep1_ceil

/--
info: V7.boundary : (⌈215 / 512 * 2048⌉₊ = 860 ∧ gsMult 2048 256 860 = 5 ∧ gsDegY 2048 256 860 = 16) ∧
  (⌈5 / 16 * 4096⌉₊ = 1280 ∧ gsMult 4096 256 1280 = 4 ∧ gsDegY 4096 256 1280 = 20) ∧
    ⌈19 / 64 * 4096⌉₊ = 1216 ∧ gsMult 4096 256 1216 = 5 ∧ gsDegY 4096 256 1216 = 23
-/
#guard_msgs (whitespace := lax) in
#check @V7.boundary

/--
info: V7.ratio_values : curveListRatioBound 8 5 16 = 16275648 ∧
  curveListRatioBound 16 4 20 = 39448200 ∧ curveListRatioBound 16 5 23 = 92798514
-/
#guard_msgs (whitespace := lax) in
#check @V7.ratio_values

/--
info: 'Cryptix.CertiAkita.V7.multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.multiplicity

/--
info: 'Cryptix.CertiAkita.V7.y_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.y_numerator

/--
info: 'Cryptix.CertiAkita.V7.degree_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.degree_y

/--
info: 'Cryptix.CertiAkita.V7.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.assemble

/--
info: 'Cryptix.CertiAkita.V7.coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff

/--
info: 'Cryptix.CertiAkita.V7.coeff_lb3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_lb3

/--
info: 'Cryptix.CertiAkita.V7.coeff_lb4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_lb4

/--
info: 'Cryptix.CertiAkita.V7.coeff_ep1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_ep1

/--
info: 'Cryptix.CertiAkita.V7.ceil_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.ceil_facts

/--
info: 'Cryptix.CertiAkita.V7.coeff_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_ceil

/--
info: 'Cryptix.CertiAkita.V7.coeff_lb3_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_lb3_ceil

/--
info: 'Cryptix.CertiAkita.V7.coeff_lb4_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_lb4_ceil

/--
info: 'Cryptix.CertiAkita.V7.coeff_ep1_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.coeff_ep1_ceil

/--
info: 'Cryptix.CertiAkita.V7.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.boundary

/--
info: 'Cryptix.CertiAkita.V7.ratio_values' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.ratio_values
