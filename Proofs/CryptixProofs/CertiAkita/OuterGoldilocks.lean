import Cryptix.CertiAkita.OuterGoldilocks
import CryptixProofs.CertiAkita.Fp128Prime
import CryptixProofs.CertiFRI.P3.GoldilocksWord

/-!
# Soundness and completeness of the Goldilocks multiplication row

The low and high gates fix the product and its reduction. A single
unsigned 64-bit product fits in the outer field. Canonicality of both
the quotient and remainder gives the same guarantee on the reduction
side. The proof transfers the resulting integer identity to the native
Goldilocks implementation.
-/

namespace Cryptix.CertiAkita.OuterGoldilocks

open Fp128 Cryptix.CertiFRI.P3
open scoped Fin.CommRing

/-- Even the largest unsigned 64-bit product fits before reduction.
This bound concerns one product, with no accumulation. -/
theorem product_lt_q {x y : ℕ} (hx : x < 2^64) (hy : y < 2^64) : x * y < q :=
  (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)).trans_lt (by decide +kernel)

theorem reduction_lt_q {a b : ℕ} (ha : a < p) (hb : b < p) : a*p + b < q := by
  unfold p Goldilocks.order q at *
  omega

private theorem fp_add (a b : ℕ) : fp a + fp b = fp (a+b) := by
  apply Fin.ext
  simp [fp, Fin.val_add]

private theorem fp_mul (a b : ℕ) : fp a * fp b = fp (a*b) := by
  apply Fin.ext
  simp [fp, Fin.val_mul]

private theorem fp_eq {a b : ℕ} (ha : a < q) (hb : b < q) : fp a = fp b ↔ a = b := by
  simp only [fp, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

namespace Limb

def Ranged (x : Limb) := x.lo.val < chunk ∧ x.hi.val < chunk

theorem cells_iff (x : Limb) : x.cells.all inRange = true ↔ x.Ranged := by
  simp [Ranged, cells, inRange]

theorem pack_eq (x : Limb) : x.pack = fp x.value := by
  rw [pack, value, ← fp_add, ← fp_mul]
  simp [fp]

theorem lt {x : Limb} (h : x.Ranged) : x.value < radix := by
  unfold value radix chunk
  unfold Ranged chunk at h
  omega

theorem make {n : ℕ} (hn : n < radix) :
    (ofNat n).Ranged ∧ (ofNat n).value = n := by
  have lo := Nat.mod_lt n (show 0 < chunk by decide)
  have hi : n / chunk < chunk := (Nat.div_lt_iff_lt_mul (by decide : 0 < chunk)).mpr hn
  have small : chunk < q := by decide
  simp only [ofNat, Ranged, value, fp, Fin.val_ofNat,
    Nat.mod_eq_of_lt (lo.trans small), Nat.mod_eq_of_lt (hi.trans small)]
  exact ⟨⟨lo, hi⟩, Nat.mod_add_div _ _⟩

theorem unique {x : Limb} (h : x.Ranged) : ofNat x.value = x := by
  have lo : x.value % chunk = x.lo.val := by
    rw [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1]
  have hi : x.value / chunk = x.hi.val := by
    rw [value, Nat.add_mul_div_left _ _ (by decide : 0 < chunk), Nat.div_eq_of_lt h.1, zero_add]
  simp [ofNat, lo, hi, fp]

end Limb

namespace Word

theorem pack_eq (x : Word) : x.pack = fp x.value := by
  rw [pack, value, Limb.pack_eq, Limb.pack_eq, fp_mul, fp_add]

private theorem bit (x : F) : x * (x - 1) = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    simpa only [sub_eq_zero] using Fp128.mul_eq_zero _ _ h
  · rintro (rfl | rfl) <;> simp

private theorem gates_zero (x : Word) (h : x.overflow = 0)
    (hi : x.hi.Ranged) (hn : x.next.Ranged) :
    x.gates.all (· == 0) = true ↔ x.hi.value+1 = x.next.value := by
  simp [gates, h, sub_eq_zero]
  rw [Limb.pack_eq, Limb.pack_eq, ← show fp 1 = 1 from rfl, fp_add]
  exact fp_eq ((Nat.succ_le_of_lt (Limb.lt hi)).trans_lt (by decide : radix < q))
    ((Limb.lt hn).trans (by decide : radix < q))

private theorem gates_one (x : Word) (h : x.overflow = 1) (hl : x.lo.Ranged)
    (hi : x.hi.Ranged) (hn : x.next.Ranged) :
    x.gates.all (· == 0) = true ↔
      x.lo.value = 0 ∧ x.hi.value+1 = x.next.value+radix := by
  simp [gates, h, sub_eq_zero]
  have hr : radix < q := by decide
  have plus : x.next.value + radix < q :=
    (Nat.add_lt_add_right (Limb.lt hn) radix).trans (by decide : radix + radix < q)
  rw [Limb.pack_eq, Limb.pack_eq, Limb.pack_eq, ← show fp 0 = 0 from rfl,
    ← show fp 1 = 1 from rfl, fp_add, fp_add]
  exact and_congr (fp_eq ((Limb.lt hl).trans hr) (by decide))
    (fp_eq ((Nat.succ_le_of_lt (Limb.lt hi)).trans_lt hr) plus)

theorem check_iff (x : Word) : x.check = true ↔
    x.lo.Ranged ∧ x.hi.Ranged ∧ x.next.Ranged ∧
    ((x.overflow = 0 ∧ x.hi.value+1 = x.next.value) ∨
      (x.overflow = 1 ∧ x.lo.value = 0 ∧ x.hi.value+1 = x.next.value + radix)) := by
  simp only [check, cells, List.all_append, Bool.and_eq_true, Limb.cells_iff, and_assoc]
  refine and_congr_right fun hl => and_congr_right fun hi => and_congr_right fun hn => ?_
  constructor
  · intro h
    have first : x.overflow * (x.overflow - 1) = 0 :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    rcases (bit _).mp first with hz | ho
    · exact .inl ⟨hz, (gates_zero x hz hi hn).mp h⟩
    · exact .inr ⟨ho, (gates_one x ho hl hi hn).mp h⟩
  · rintro (⟨hz,h⟩ | ⟨ho,h⟩)
    · exact (gates_zero x hz hi hn).mpr h
    · exact (gates_one x ho hl hi hn).mpr h

theorem lt {x : Word} (h : x.check = true) : x.value < p := by
  obtain ⟨hl, hi, hn, cases⟩ := (check_iff x).mp h
  have L := Limb.lt hl
  have H := Limb.lt hi
  have N := Limb.lt hn
  unfold value p Goldilocks.order
  unfold radix at *
  omega

theorem make {n : ℕ} (hn : n < p) :
    (ofNat n).check = true ∧ (ofNat n).value = n := by
  have lo := Nat.mod_lt n (by decide : 0 < radix)
  have hi : n / radix < radix := by
    unfold p Goldilocks.order at hn
    unfold radix
    omega
  have nxt := Nat.mod_lt (n / radix + 1) (by decide : 0 < radix)
  obtain ⟨hl, el⟩ := Limb.make lo
  obtain ⟨hh, eh⟩ := Limb.make hi
  obtain ⟨hs, es⟩ := Limb.make nxt
  simp only [check_iff, value, ofNat, el, eh, es]
  refine ⟨⟨hl, hh, hs, ?_⟩, Nat.mod_add_div _ _⟩
  unfold p Goldilocks.order at hn
  unfold radix at *
  by_cases h : n / 2^32 + 1 < 2^32
  · exact .inl ⟨by rw [Nat.div_eq_of_lt h]; rfl, (Nat.mod_eq_of_lt h).symm⟩
  · refine .inr ⟨?_, by omega, by omega⟩
    rw [show (n / 2^32 + 1) / 2^32 = 1 by omega]
    rfl

theorem unique {x : Word} (h : x.check = true) : ofNat x.value = x := by
  obtain ⟨hl, hi, hn, cases⟩ := (check_iff x).mp h
  have lo : x.value % radix = x.lo.value := by
    rw [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Limb.lt hl)]
  have top : x.value / radix = x.hi.value := by
    rw [value, Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt (Limb.lt hl),
      zero_add]
  have nh := Limb.lt hn
  have next : (x.hi.value + 1) % radix = x.next.value := by
    unfold radix at *
    omega
  have flag : fp ((x.hi.value + 1) / radix) = x.overflow := by
    rcases cases with ⟨hz, eq⟩ | ⟨ho, _, eq⟩
    · rw [eq, Nat.div_eq_of_lt nh, hz]
      rfl
    · rw [eq, ho, Nat.add_div_right _ (by decide : 0 < radix), Nat.div_eq_of_lt nh]
      rfl
  rw [ofNat]
  dsimp only
  rw [lo, top, next, flag, Limb.unique hl, Limb.unique hi, Limb.unique hn]

end Word

/-- Equality of the packed product and reduction makes the two low
limbs agree modulo B. The low reduction is below 2B. Their difference
is therefore at least −B, and the bias makes the carry nonnegative. -/
private theorem carry_spec {x y a b : ℕ} (eq : x*y = a*p + b) :
    carryNat x y a b < radix ∧
    x % radix * (y % radix) + radix =
      a % radix + b % radix + radix * carryNat x y a b := by
  have pos : 0 < radix := by decide
  have prod := Nat.mul_le_mul (Nat.le_pred_of_lt (Nat.mod_lt x pos))
    (Nat.le_pred_of_lt (Nat.mod_lt y pos))
  have small : x % radix * (y % radix) + radix < radix * radix :=
    (Nat.add_le_add_right prod radix).trans_lt (by decide +kernel)
  have low : (x % radix * (y % radix)) % radix = (a % radix + b % radix) % radix := by
    rw [← Nat.mul_mod, eq, Nat.add_mod (a*p), Nat.mul_mod a p, show p % radix = 1 by decide,
      Nat.mul_one, Nat.mod_mod]
  unfold carryNat
  unfold radix at *
  omega

namespace Row

/-- The two residuals recompose to precisely the reduction equation
in the outer field. The low carry cancels between the two limbs. -/
theorem residual (r : Row) :
    r.x.pack * r.y.pack - (r.quotient.pack * fp p + r.remainder.pack) =
      r.low + fp radix * r.high := by
  have order : fp p = 1 + fp radix * fp (radix-1) := by decide +kernel
  rw [order]
  simp only [low, high, Word.pack]
  ring

private theorem product_iff (r : Row) (hx : r.x.check = true) (hy : r.y.check = true)
    (ha : r.quotient.check = true) (hb : r.remainder.check = true) :
    r.low + fp radix * r.high = 0 ↔
      r.x.value * r.y.value = r.quotient.value * p + r.remainder.value := by
  have hp : p < 2^64 := by decide
  rw [← residual, sub_eq_zero, Word.pack_eq, Word.pack_eq, Word.pack_eq, Word.pack_eq,
    fp_mul, fp_mul, fp_add]
  exact fp_eq (product_lt_q ((Word.lt hx).trans hp) ((Word.lt hy).trans hp))
    (reduction_lt_q (Word.lt ha) (Word.lt hb))

private theorem low_iff (r : Row) (hx : r.x.check = true) (hy : r.y.check = true)
    (ha : r.quotient.check = true) (hb : r.remainder.check = true) (hc : r.carry.Ranged) :
    r.low = 0 ↔ r.x.value % radix * (r.y.value % radix) + radix =
      r.quotient.value % radix + r.remainder.value % radix + radix * r.carry.value := by
  have lo (x : Word) (h : x.check = true) : x.value % radix = x.lo.value := by
    rw [Word.value, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Limb.lt ((Word.check_iff x).mp h).1)]
  have hd (x : Word) (h : x.check = true) := Limb.lt ((Word.check_iff x).mp h).1
  rw [lo _ hx, lo _ hy, lo _ ha, lo _ hb]
  simp only [low, sub_eq_zero, Limb.pack_eq, fp_mul, fp_add]
  apply fp_eq
  · have prod := Nat.mul_le_mul (hd _ hx).le (hd _ hy).le
    unfold radix q at *
    omega
  · have qa := hd _ ha
    have rb := hd _ hb
    have carry := Limb.lt hc
    unfold radix q at *
    omega

/-- Exact characterization of a passing row. In particular the
carry is determined by the four words and is bounded by 32 bits. -/
theorem arithmetic_iff (r : Row) :
    r.check = true ↔ r.x.check = true ∧ r.y.check = true ∧
      r.quotient.check = true ∧ r.remainder.check = true ∧ r.carry.Ranged ∧
      r.x.value * r.y.value = r.quotient.value * p + r.remainder.value ∧
      r.carry.value = carryNat r.x.value r.y.value r.quotient.value r.remainder.value := by
  rw [check_iff, Limb.cells_iff]
  refine and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun ha =>
    and_congr_right fun hb => and_congr_right fun hc => ?_
  constructor
  · rintro ⟨hl, hh⟩
    have eq := (product_iff r hx hy ha hb).mp (by rw [hl, hh, mul_zero, add_zero])
    have lo := (low_iff r hx hy ha hb hc).mp hl
    refine ⟨eq, ?_⟩
    rw [carryNat, lo, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < radix)]
  · rintro ⟨eq, carry⟩
    have hl := (low_iff r hx hy ha hb hc).mpr (by rw [carry]; exact (carry_spec eq).2)
    have both := (product_iff r hx hy ha hb).mpr eq
    rw [hl, zero_add] at both
    exact ⟨hl, (Fp128.mul_eq_zero _ _ both).resolve_left (by decide)⟩

theorem sound {r : Row} (h : r.check = true) :
    r.x.value < p ∧ r.y.value < p ∧ r.quotient.value < p ∧ r.remainder.value < p ∧
    r.carry.value < radix ∧ r.quotient.value = r.x.value * r.y.value / p ∧
    r.remainder.value = (r.x.value * r.y.value) % p := by
  obtain ⟨hx, hy, ha, hb, hc, eq, _⟩ := (arithmetic_iff r).mp h
  refine ⟨Word.lt hx, Word.lt hy, Word.lt ha, Word.lt hb, Limb.lt hc, ?_, ?_⟩
  · rw [eq, Nat.mul_comm _ p, Nat.mul_add_div (by decide : 0 < p),
      Nat.div_eq_of_lt (Word.lt hb), Nat.add_zero]
  · rw [eq, Nat.mul_comm _ p, Nat.mul_add_mod, Nat.mod_eq_of_lt (Word.lt hb)]

end Row

theorem witness_complete (x y : Goldilocks) :
    (witness x y).check = true ∧ (witness x y).x.value = x.toNat ∧
    (witness x y).y.value = y.toNat ∧ (witness x y).remainder.value = (x*y).toNat := by
  let a := x.toNat * y.toNat / p
  let b := (x*y).toNat
  have hx : x.toNat < p := x.toNat_lt_order
  have hy : y.toNat < p := y.toNat_lt_order
  have ha : a < p := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < p)).mpr
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hx.le)
      (Nat.mul_lt_mul_of_pos_left hy (by decide : 0 < p))
  have eq : x.toNat * y.toNat = a * p + b := by
    unfold a b p
    rw [Goldilocks.toNat_mul, Nat.mul_comm (_ / _), Nat.div_add_mod]
  obtain ⟨cx, vx⟩ := Word.make hx
  obtain ⟨cy, vy⟩ := Word.make hy
  obtain ⟨ca, va⟩ := Word.make ha
  obtain ⟨cb, vb⟩ := Word.make (show b < p from (x*y).toNat_lt_order)
  obtain ⟨cc, vc⟩ := Limb.make (carry_spec eq).1
  refine ⟨?_, vx, vy, vb⟩
  rw [Row.arithmetic_iff]
  refine ⟨cx, cy, ca, cb, cc, ?_, ?_⟩
  · exact (congrArg₂ (· * ·) vx vy).trans
      (eq.trans (congrArg₂ (fun s t => s*p+t) va vb).symm)
  · change (Limb.ofNat (carryNat x.toNat y.toNat a b)).value =
      carryNat (Word.ofNat x.toNat).value (Word.ofNat y.toNat).value
        (Word.ofNat a).value (Word.ofNat b).value
    rw [vx, vy, va, vb, vc]

/-- A satisfying row is the exact trace generated by the two native
Goldilocks inputs, down to all auxiliary range and carry columns. -/
theorem native_iff (r : Row) : r.check = true ↔ ∃ x y, r = witness x y := by
  constructor
  · intro h
    obtain ⟨hx, hy, ha, hb, hc, _, carry⟩ := (Row.arithmetic_iff r).mp h
    obtain ⟨lx, ly, _, _, _, quot, rem⟩ := Row.sound h
    obtain ⟨x, ex⟩ := Goldilocks.exists_toNat_eq lx
    obtain ⟨y, ey⟩ := Goldilocks.exists_toNat_eq ly
    refine ⟨x, y, ?_⟩
    simp only [witness, Goldilocks.toNat_mul, ex, ey, ← quot, ← rem, ← carry,
      Word.unique hx, Word.unique hy, Word.unique ha, Word.unique hb, Limb.unique hc]
  · rintro ⟨x, y, rfl⟩
    exact (witness_complete x y).1

/-- Once the input words are fixed, all witness cells are unique. -/
theorem fixed_inputs (r : Row) (x y : Goldilocks) (hx : r.x.value = x.toNat)
    (hy : r.y.value = y.toNat) : r.check = true ↔ r = witness x y := by
  rw [native_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    obtain ⟨_, va, vb, _⟩ := witness_complete a b
    rw [Goldilocks.toNat_injective (va.symm.trans hx), Goldilocks.toNat_injective (vb.symm.trans hy)]
  · exact fun h => ⟨x, y, h⟩

theorem native_product {r : Row} (h : r.check = true) (x y : Goldilocks)
    (hx : r.x.value = x.toNat) (hy : r.y.value = y.toNat) :
    r.remainder.value = (x*y).toNat := by
  rw [(fixed_inputs r x y hx hy).mp h]
  exact (witness_complete x y).2.2.2

end Cryptix.CertiAkita.OuterGoldilocks
