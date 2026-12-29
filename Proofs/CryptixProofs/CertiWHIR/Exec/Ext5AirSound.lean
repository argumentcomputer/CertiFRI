import Cryptix.CertiWHIR.Ext5Air
import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.Theory.Stark.Balance
import CryptixProofs.CertiWHIR.Theory.Sumcheck

/-!
# Soundness & Refinement Proofs for `Cryptix.CertiWHIR.Ext5Air` & Binary/`4`-Ary GKR Rational LogUp

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 refinement proofs connecting
`Cryptix.CertiWHIR.Ext5Air` directly to `GoldilocksExt5` / `Fp5Model` and `GoldilocksField`:

1. **Global Selector Partition (`globalSelector_partition`):**
   `G1..G4` enforce mutual exclusion of `(s_G, s_B, s_E, s_T)` on every base-field macro-row.
2. **`Ext5ArithChip` Exact Refinement (`ext5Fma_refines_mul_add`, `ext5ArithChip_row_sound`):**
   Every macro-row satisfying `ext5ArithResiduals = 0` computes 3 exact `GoldilocksExt5` FMAs
   `out_k = a_k * b_k + d_k` in `Fp[X] / (X^5 - 3)`, enforces Boolean `bus_en[k]` vanishing
   outside `s_E = 1`, and enforces intra-row chaining when `chain_mode = 1`.
3. **Inversion, 14-Mul Split-Karatsuba `quintMul`, & Canonical `< p` Check:**
   - `ext5Inv_gadget_sound`: `a * b = 1 ⇒ a ≠ 0 ∧ b = a⁻¹` in `GoldilocksExt5` & `Fp5Model`.
   - `quintMul_eq_direct` & `quintMul_eq_coordMul`: exact identity between 14-mul Karatsuba
     `quintMul`, direct `Ext5[Y] / (Y^5 - 3)` product, and `Cryptix.CertiFRI.Stark.coordMul`.
   - `quintMulFmaSlots_valid`: all 14 FMA slots satisfy `slot.out = slot.a * slot.b + slot.d`.
   - `canonGoldilocks_iff_lt_order` & `canonGoldilocks_fma_sound`:
     `lo32 * (1 - ((2^32 - 1) - hi32) * inv_diff) = 0 ↔ lo32 + 2^32 * hi32 < p`.
4. **General Binary AND `4`-Ary GKR Rational-LogUp Soundness Bridge:**
   - `gkr_tree_rational_sum` (binary) & `gkr4_tree_rational_sum` (`4`-ary, matching
     `whir-d2-interface-spec.md` §4.3 `gate4Ary`): if `den_0 ≠ 0` at the root, then every leaf
     denominator `den_L i ≠ 0` and `num_0 / den_0 = ∑_i num_L i / den_L i`.
   - `leafOfOne_rat`, `leafOfTwo_rat`, `leafOfThree_rat`, `gate4Ary_refines`: exact fractional
     sum semantics.
   - `busFingerprint_toModel_eq_fpPoly`: exact equivalence between `busFingerprint` and `fpPoly`.
   - `gkr_logup_schwartz_zippel_sound`: explicit `FractionLE` bounds `2*N / p^5` (on `α_lu`) and
     `2*N*L / p^5` (on `β_bus`) whenever the LogUp bus multiset is not `Balanced`.
   - `balanced_mem_of_positive_query`: when `Balanced` holds and positive queries have count
     `0 < q < p` while supplies come exclusively from a set `T`, every queried tuple lies in `T`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Ext5AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model Cryptix.CertiWHIR.Ext5Air
open scoped BigOperators

/-! ## 1. Clean Homomorphism Bridges for `Goldilocks` & `GoldilocksExt5` -/

theorem gl_toZMod_zero : Goldilocks.toZMod Goldilocks.zero = 0 := Goldilocks.toZMod_zero
theorem gl_toZMod_one : Goldilocks.toZMod Goldilocks.one = 1 := Goldilocks.toZMod_one
theorem gl_toZMod_add (a b : Goldilocks) :
    Goldilocks.toZMod (a.add b) = Goldilocks.toZMod a + Goldilocks.toZMod b := Goldilocks.toZMod_add a b
theorem gl_toZMod_sub (a b : Goldilocks) :
    Goldilocks.toZMod (a.sub b) = Goldilocks.toZMod a - Goldilocks.toZMod b := Goldilocks.toZMod_sub a b
theorem gl_toZMod_mul (a b : Goldilocks) :
    Goldilocks.toZMod (a.mul b) = Goldilocks.toZMod a * Goldilocks.toZMod b := Goldilocks.toZMod_mul a b
theorem gl_toZMod_neg (a : Goldilocks) :
    Goldilocks.toZMod a.neg = -Goldilocks.toZMod a := Goldilocks.toZMod_neg a
theorem gl_toZMod_inv (a : Goldilocks) :
    Goldilocks.toZMod a.inv = (Goldilocks.toZMod a)⁻¹ := Goldilocks.toZMod_inv a

theorem ext5_toModel_zero : GoldilocksExt5.toModel GoldilocksExt5.zero = 0 := GoldilocksExt5.toModel_zero
theorem ext5_toModel_one : GoldilocksExt5.toModel GoldilocksExt5.one = 1 := GoldilocksExt5.toModel_one
theorem ext5_toModel_add (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.add b) = GoldilocksExt5.toModel a + GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_add a b
theorem ext5_toModel_sub (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.sub b) = GoldilocksExt5.toModel a - GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_sub a b
theorem ext5_toModel_mul (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.mul b) = GoldilocksExt5.toModel a * GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_mul a b
theorem ext5_toModel_neg (a : GoldilocksExt5) :
    GoldilocksExt5.toModel a.neg = -GoldilocksExt5.toModel a :=
  GoldilocksExt5.toModel_neg a

theorem toZMod_eq_zero_iff (a : Goldilocks) :
    Goldilocks.toZMod a = 0 ↔ a = Goldilocks.zero := by
  constructor
  · intro h
    have hbeq := (Goldilocks.beq_iff_toZMod a Goldilocks.zero).mpr (h.trans gl_toZMod_zero.symm)
    exact decide_eq_true_eq.mp hbeq
  · rintro rfl; exact gl_toZMod_zero

theorem toZMod_eq_one_iff (a : Goldilocks) :
    Goldilocks.toZMod a = 1 ↔ a = Goldilocks.one := by
  constructor
  · intro h
    have hbeq := (Goldilocks.beq_iff_toZMod a Goldilocks.one).mpr (h.trans gl_toZMod_one.symm)
    exact decide_eq_true_eq.mp hbeq
  · rintro rfl; exact gl_toZMod_one

theorem toZMod_injective : Function.Injective Goldilocks.toZMod := by
  intro a b h
  exact decide_eq_true_eq.mp ((Goldilocks.beq_iff_toZMod a b).mpr h)

theorem toModel_injective : Function.Injective GoldilocksExt5.toModel := by
  intro a b h
  exact decide_eq_true_eq.mp ((GoldilocksExt5.beq_iff_toModel a b).mpr h)

theorem toZMod_ofNat (n : Nat) :
    Goldilocks.toZMod (Goldilocks.ofNat n) = (n : GoldilocksField) := by
  unfold Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64]
  have hp : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
  have hmod : n % Goldilocks.order < Goldilocks.order :=
    Nat.mod_lt n (by unfold Goldilocks.order; decide)
  have hto : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order := by
    show (n % Goldilocks.order) % 2 ^ 64 = n % Goldilocks.order
    exact Nat.mod_eq_of_lt (lt_trans hmod hp)
  rw [hto, ZMod.natCast_mod]

theorem toZMod_threeF :
    Goldilocks.toZMod (threeF (EF := Goldilocks)) = (3 : GoldilocksField) := by
  unfold threeF
  rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_one]
  ring

theorem toModel_threeF :
    GoldilocksExt5.toModel (threeF (EF := GoldilocksExt5)) = (3 : Fp5Model) := by
  unfold threeF
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_one]
  ring

theorem toModel_embed (a : Goldilocks) :
    GoldilocksExt5.toModel (GoldilocksExt5.embed a) = Fp5Model.embed (Goldilocks.toZMod a) := by
  ext
  · rfl
  · exact gl_toZMod_zero
  · exact gl_toZMod_zero
  · exact gl_toZMod_zero
  · exact gl_toZMod_zero

theorem toModel_ext5OfNat (n : Nat) :
    GoldilocksExt5.toModel (ext5OfNat n) = (n : Fp5Model) := by
  unfold ext5OfNat
  rw [toModel_embed, toZMod_ofNat]
  exact map_natCast Fp5Model.embedHom n

/-! ## 2. Global Selector Partition (`G1..G4`) -/

private theorem two_ne_zero_gl : (2 : GoldilocksField) ≠ 0 := by decide
private theorem three_ne_zero_gl : (3 : GoldilocksField) ≠ 0 := by decide

private theorem gl_mul_sub_one_eq_zero {x : Goldilocks} (h : x * (x - 1) = Goldilocks.zero) :
    Goldilocks.toZMod x = 0 ∨ Goldilocks.toZMod x = 1 := by
  have hz : Goldilocks.toZMod x * (Goldilocks.toZMod x - 1) = 0 := by
    have := congrArg Goldilocks.toZMod h
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero] at this
    exact this
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Global selector constraints `(G1..G5)` partition every base-field macro-row into
EXACTLY ONE of the 5 disjoint modes:
- `s_G = 1` (`BLAKE2b` `G`-call),
- `s_B_init = 1` (`B2Init`),
- `s_E = 1` (`Ext5ArithChip`),
- `s_B_fin = 1` (`B2Fin`),
- `s_T = 1` (`s_Lut` / `MsgSchedule` / `Driver`). -/
theorem globalSelector_partition (w : MacroRow Goldilocks)
    (h : ∀ r ∈ globalSelectorResiduals w, r = Goldilocks.zero) :
    let sG := selG w
    let sBI := selBInit w
    let sE := selE w
    let sBF := selBFin w
    let sT := selT w
    (sG = 1 ∧ sBI = 0 ∧ sE = 0 ∧ sBF = 0 ∧ sT = 0) ∨
    (sG = 0 ∧ sBI = 1 ∧ sE = 0 ∧ sBF = 0 ∧ sT = 0) ∨
    (sG = 0 ∧ sBI = 0 ∧ sE = 1 ∧ sBF = 0 ∧ sT = 0) ∨
    (sG = 0 ∧ sBI = 0 ∧ sE = 0 ∧ sBF = 1 ∧ sT = 0) ∨
    (sG = 0 ∧ sBI = 0 ∧ sE = 0 ∧ sBF = 0 ∧ sT = 1) := by
  have h1 : selG w * (selG w - 1) = Goldilocks.zero := h _ (by simp [globalSelectorResiduals])
  have h2 : selBInit w * (selBInit w - 1) = Goldilocks.zero := h _ (by simp [globalSelectorResiduals])
  have h3 : selE w * (selE w - 1) = Goldilocks.zero := h _ (by simp [globalSelectorResiduals])
  have h4 : selBFin w * (selBFin w - 1) = Goldilocks.zero := h _ (by simp [globalSelectorResiduals])
  have h5 : (selG w + selBInit w + selE w + selBFin w) *
      (selG w + selBInit w + selE w + selBFin w - 1) = Goldilocks.zero :=
    h _ (by simp [globalSelectorResiduals])
  have hbG := gl_mul_sub_one_eq_zero h1
  have hbBI := gl_mul_sub_one_eq_zero h2
  have hbE := gl_mul_sub_one_eq_zero h3
  have hbBF := gl_mul_sub_one_eq_zero h4
  have h4_ne : (4 : GoldilocksField) ≠ 0 := by decide
  have hz5 : (Goldilocks.toZMod (selG w) + Goldilocks.toZMod (selBInit w) +
      Goldilocks.toZMod (selE w) + Goldilocks.toZMod (selBFin w)) *
      (Goldilocks.toZMod (selG w) + Goldilocks.toZMod (selBInit w) +
      Goldilocks.toZMod (selE w) + Goldilocks.toZMod (selBFin w) - 1) = 0 := by
    have := congrArg Goldilocks.toZMod h5
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
      Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_one, gl_toZMod_zero] at this
    exact this
  have hT : Goldilocks.toZMod (selT w) =
      1 - Goldilocks.toZMod (selG w) - Goldilocks.toZMod (selBInit w) -
      Goldilocks.toZMod (selE w) - Goldilocks.toZMod (selBFin w) := by
    unfold selT
    rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_sub, Goldilocks.toZMod_sub,
      Goldilocks.toZMod_sub, Goldilocks.toZMod_one]
  have hbad2 : (2 : GoldilocksField) * (2 - 1) ≠ 0 := by
    intro h0; exact two_ne_zero_gl (by linear_combination h0)
  have hbad3 : (3 : GoldilocksField) * (3 - 1) ≠ 0 := by
    intro h0
    have h6 : (3 : GoldilocksField) * (2 : GoldilocksField) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h6 with h30 | h20
    · exact three_ne_zero_gl h30
    · exact two_ne_zero_gl h20
  have hbad4 : (4 : GoldilocksField) * (4 - 1) ≠ 0 := by
    intro h0
    have h12 : (4 : GoldilocksField) * (3 : GoldilocksField) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h12 with h40 | h30
    · exact h4_ne h40
    · exact three_ne_zero_gl h30
  rcases hbG with hG | hG <;> rcases hbBI with hBI | hBI <;>
    rcases hbE with hE | hE <;> rcases hbBF with hBF | hBF
  · right; right; right; right
    exact ⟨(toZMod_eq_zero_iff _).mp hG, (toZMod_eq_zero_iff _).mp hBI,
      (toZMod_eq_zero_iff _).mp hE, (toZMod_eq_zero_iff _).mp hBF,
      (toZMod_eq_one_iff _).mp (by rw [hT, hG, hBI, hE, hBF]; ring)⟩
  · right; right; right; left
    exact ⟨(toZMod_eq_zero_iff _).mp hG, (toZMod_eq_zero_iff _).mp hBI,
      (toZMod_eq_zero_iff _).mp hE, (toZMod_eq_one_iff _).mp hBF,
      (toZMod_eq_zero_iff _).mp (by rw [hT, hG, hBI, hE, hBF]; ring)⟩
  · right; right; left
    exact ⟨(toZMod_eq_zero_iff _).mp hG, (toZMod_eq_zero_iff _).mp hBI,
      (toZMod_eq_one_iff _).mp hE, (toZMod_eq_zero_iff _).mp hBF,
      (toZMod_eq_zero_iff _).mp (by rw [hT, hG, hBI, hE, hBF]; ring)⟩
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad2 (by linear_combination hz5)
  · right; left
    exact ⟨(toZMod_eq_zero_iff _).mp hG, (toZMod_eq_one_iff _).mp hBI,
      (toZMod_eq_zero_iff _).mp hE, (toZMod_eq_zero_iff _).mp hBF,
      (toZMod_eq_zero_iff _).mp (by rw [hT, hG, hBI, hE, hBF]; ring)⟩
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad2 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad2 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad3 (by linear_combination hz5)
  · left
    exact ⟨(toZMod_eq_one_iff _).mp hG, (toZMod_eq_zero_iff _).mp hBI,
      (toZMod_eq_zero_iff _).mp hE, (toZMod_eq_zero_iff _).mp hBF,
      (toZMod_eq_zero_iff _).mp (by rw [hT, hG, hBI, hE, hBF]; ring)⟩
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad2 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad2 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad3 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad2 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad3 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad3 (by linear_combination hz5)
  · exfalso; rw [hG, hBI, hE, hBF] at hz5; exact hbad4 (by linear_combination hz5)

private theorem fin13_sum_eq (b : Fin 13 → Nat) :
    ∑ i : Fin 13, b i =
      b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 + b 10 + b 11 + b 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change b 0 + (b 1 + (b 2 + (b 3 + (b 4 + (b 5 + (b 6 + (b 7 + (b 8 + (b 9 + (b 10 + (b 11 + b 12))))))))))) = _
  omega

private theorem fin13_le_sum (b : Fin 13 → Nat) (k : Fin 13) :
    b k ≤ b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 + b 10 + b 11 + b 12 := by
  rw [← fin13_sum_eq b]
  exact Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

private theorem fin13_pair_le_sum (b : Fin 13 → Nat) {j k : Fin 13} (hne : j ≠ k) :
    b j + b k ≤ b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 + b 10 + b 11 + b 12 := by
  rw [← fin13_sum_eq b]
  have hpair : b j + b k = ∑ i ∈ ({j, k} : Finset (Fin 13)), b i := by
    rw [Finset.sum_pair hne]
  rw [hpair]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Flat 1-level one-hot `s_T` sub-selector partition (`W[3][3..15]`, 13 flags, §7.1):
whenever `s_T = 1` and `sTSubSelectorResiduals w` vanish, either all 13 sub-selectors are `0`
(so `selSubLut w = 1`) or EXACTLY ONE `k : Fin 13` has `selTSub w k = 1` (and `selSubLut w = 0`)! -/
theorem sTSubSelector_partition (w : MacroRow Goldilocks) (hsT : selT w = 1)
    (h : ∀ r ∈ sTSubSelectorResiduals w, r = Goldilocks.zero) :
    (selSubLut w = 1 ∧ ∀ k : Fin 13, selTSub w k = 0) ∨
    (selSubLut w = 0 ∧ ∃! k : Fin 13, selTSub w k = 1 ∧ ∀ j : Fin 13, j ≠ k → selTSub w j = 0) := by
  have hsum0 : selT w * selTSubSum w * (selTSubSum w - 1) = Goldilocks.zero :=
    h _ (by simp [sTSubSelectorResiduals])
  have hbool : ∀ k : Fin 13, ∃ b : Nat, b ≤ 1 ∧ Goldilocks.toZMod (selTSub w k) = (b : GoldilocksField) := by
    intro k
    have hk : selT w * selTSub w k * (selTSub w k - 1) = Goldilocks.zero :=
      h _ (by
        unfold sTSubSelectorResiduals
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
    have hz := congrArg Goldilocks.toZMod hk
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
      Goldilocks.toZMod_one, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsT, one_mul] at hz
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact ⟨0, by decide, by simpa using h0⟩
    · exact ⟨1, by decide, by simpa using sub_eq_zero.mp h1⟩
  choose b hb_le hb_eq using hbool
  set sN : Nat := b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 + b 10 + b 11 + b 12
  have hS_nat : Goldilocks.toZMod (selTSubSum w) = (sN : GoldilocksField) := by
    unfold selTSubSum
    simp only [Goldilocks.toZMod_add]
    have e0 : Goldilocks.toZMod (w 3 3) = (b 0 : GoldilocksField) := hb_eq 0
    have e1 : Goldilocks.toZMod (w 3 4) = (b 1 : GoldilocksField) := hb_eq 1
    have e2 : Goldilocks.toZMod (w 3 5) = (b 2 : GoldilocksField) := hb_eq 2
    have e3 : Goldilocks.toZMod (w 3 6) = (b 3 : GoldilocksField) := hb_eq 3
    have e4 : Goldilocks.toZMod (w 3 7) = (b 4 : GoldilocksField) := hb_eq 4
    have e5 : Goldilocks.toZMod (w 3 8) = (b 5 : GoldilocksField) := hb_eq 5
    have e6 : Goldilocks.toZMod (w 3 9) = (b 6 : GoldilocksField) := hb_eq 6
    have e7 : Goldilocks.toZMod (w 3 10) = (b 7 : GoldilocksField) := hb_eq 7
    have e8 : Goldilocks.toZMod (w 3 11) = (b 8 : GoldilocksField) := hb_eq 8
    have e9 : Goldilocks.toZMod (w 3 12) = (b 9 : GoldilocksField) := hb_eq 9
    have e10 : Goldilocks.toZMod (w 3 13) = (b 10 : GoldilocksField) := hb_eq 10
    have e11 : Goldilocks.toZMod (w 3 14) = (b 11 : GoldilocksField) := hb_eq 11
    have e12 : Goldilocks.toZMod (w 3 15) = (b 12 : GoldilocksField) := hb_eq 12
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    dsimp only [sN]; push_cast; ring
  have hS_le : sN ≤ 13 := by
    have := hb_le 0; have := hb_le 1; have := hb_le 2; have := hb_le 3
    have := hb_le 4; have := hb_le 5; have := hb_le 6; have := hb_le 7
    have := hb_le 8; have := hb_le 9; have := hb_le 10; have := hb_le 11; have := hb_le 12
    omega
  have hzS := congrArg Goldilocks.toZMod hsum0
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
    Goldilocks.toZMod_one, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsT, one_mul, hS_nat] at hzS
  have hp16 : 16 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hS_01 : sN = 0 ∨ sN = 1 := by
    rcases mul_eq_zero.mp hzS with h0 | h1
    · left
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      exact hv
    · right
      have h1' : (sN : GoldilocksField) = ((1 : Nat) : GoldilocksField) := by
        simpa using sub_eq_zero.mp h1
      have hv := congrArg ZMod.val h1'
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
  have hLut : Goldilocks.toZMod (selSubLut w) = 1 - Goldilocks.toZMod (selTSubSum w) := by
    unfold selSubLut; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one]
  rcases hS_01 with hS0 | hS1
  · left
    refine ⟨(toZMod_eq_one_iff _).mp (by rw [hLut, hS_nat, hS0]; simp), fun k => ?_⟩
    have hbk0 : b k = 0 := by have := fin13_le_sum b k; omega
    exact (toZMod_eq_zero_iff _).mp (by rw [hb_eq k, hbk0]; simp)
  · right
    have hLut0 : selSubLut w = 0 := (toZMod_eq_zero_iff _).mp (by rw [hLut, hS_nat, hS1]; simp)
    refine ⟨hLut0, ?_⟩
    have hex : ∃ k : Fin 13, b k = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ k : Fin 13, b k = 0 := fun k => by have := hb_le k; have := hnone k; omega
      have := h0 0; have := h0 1; have := h0 2; have := h0 3
      have := h0 4; have := h0 5; have := h0 6; have := h0 7
      have := h0 8; have := h0 9; have := h0 10; have := h0 11; have := h0 12
      omega
    obtain ⟨k, hbk⟩ := hex
    have hother : ∀ j : Fin 13, j ≠ k → b j = 0 := by
      intro j hne
      have hle := fin13_pair_le_sum b hne
      omega
    refine ⟨k, ⟨(toZMod_eq_one_iff _).mp (by rw [hb_eq k, hbk]; simp),
      fun j hne => (toZMod_eq_zero_iff _).mp (by rw [hb_eq j, hother j hne]; simp)⟩, ?_⟩
    intro k' hk'
    by_contra hne
    have hk'0 := hother k' hne
    have h1 := (toZMod_eq_one_iff _).mpr hk'.1
    rw [hb_eq k', hk'0, Nat.cast_zero] at h1
    exact zero_ne_one h1

/-! ## 3. `Ext5ArithChip` Exact Refinement to `GoldilocksExt5` / `Fp5Model` -/

private theorem fma_coord_eq {x y : Goldilocks} (h : (1 : Goldilocks) * (x - y) = Goldilocks.zero) :
    Goldilocks.toZMod x = Goldilocks.toZMod y := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, one_mul, Goldilocks.toZMod_sub,
    gl_toZMod_zero] at hz
  exact sub_eq_zero.mp hz

/-- Exact refinement of one `Ext5ArithChip` FMA bank: when `sE = 1` and all 5 coordinate
residuals vanish over `Goldilocks`, `ext5OfCoords out = ext5OfCoords a * ext5OfCoords b + ext5OfCoords d`
in `GoldilocksExt5`. -/
theorem ext5Fma_refines_mul_add (a b d out : Fin 5 → Goldilocks)
    (h : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks) a b d out, r = Goldilocks.zero) :
    ext5OfCoords out = ext5OfCoords a * ext5OfCoords b + ext5OfCoords d := by
  unfold ext5FmaBankResiduals at h
  dsimp only at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨r0, r1, r2, r3, r4⟩ := h
  have h0 := fma_coord_eq r0
  have h1 := fma_coord_eq r1
  have h2 := fma_coord_eq r2
  have h3 := fma_coord_eq r3
  have h4 := fma_coord_eq r4
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_threeF] at h0 h1 h2 h3 h4
  apply toModel_injective
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul]
  ext
  · change Goldilocks.toZMod (out 0) = _
    simp only [GoldilocksExt5.toModel, ext5OfCoords, Fp5Model.add_c0, Fp5Model.mul_c0]
    rw [h0]; ring
  · change Goldilocks.toZMod (out 1) = _
    simp only [GoldilocksExt5.toModel, ext5OfCoords, Fp5Model.add_c1, Fp5Model.mul_c1]
    rw [h1]; ring
  · change Goldilocks.toZMod (out 2) = _
    simp only [GoldilocksExt5.toModel, ext5OfCoords, Fp5Model.add_c2, Fp5Model.mul_c2]
    rw [h2]; ring
  · change Goldilocks.toZMod (out 3) = _
    simp only [GoldilocksExt5.toModel, ext5OfCoords, Fp5Model.add_c3, Fp5Model.mul_c3]
    rw [h3]; ring
  · change Goldilocks.toZMod (out 4) = _
    simp only [GoldilocksExt5.toModel, ext5OfCoords, Fp5Model.add_c4, Fp5Model.mul_c4]
    rw [h4]; ring

/-- **Complete `Ext5ArithChip` macro-row soundness theorem:**
Whenever all `ext5ArithResiduals w` vanish on a base-field macro-row `w : MacroRow Goldilocks`:
1. Every `bus_en[k]` is Boolean (`0` or `1`), and vanishes whenever `selE w = 0`.
2. Whenever `selE w = 1`:
   - All 3 parallel FMA banks `k ∈ {0, 1, 2}` satisfy exact `GoldilocksExt5` FMA
     `out_k = a_k * b_k + d_k`.
   - `chain_mode ∈ {0, 1}`, and if `chain_mode = 1` then `a_1 = out_0` and `a_2 = out_1`. -/
theorem ext5ArithChip_row_sound (w : MacroRow Goldilocks)
    (h : ∀ r ∈ ext5ArithResiduals w, r = Goldilocks.zero) :
    (∀ k : Fin 3,
      (ext5BusEn w k = 0 ∨ ext5BusEn w k = 1) ∧
      (selE w = 0 → ext5BusEn w k = 0)) ∧
    (selE w = 1 →
      (∀ k : Fin 3,
        ext5OfCoords (ext5Out w k) =
          ext5OfCoords (ext5A w k) * ext5OfCoords (ext5B w k) + ext5OfCoords (ext5D w k)) ∧
      (ext5ChainMode w = 0 ∨ ext5ChainMode w = 1) ∧
      (ext5ChainMode w = 1 →
        ext5OfCoords (ext5A w 1) = ext5OfCoords (ext5Out w 0) ∧
        ext5OfCoords (ext5A w 2) = ext5OfCoords (ext5Out w 1))) := by
  have hmem : ∀ {xs ys : List Goldilocks}, (∀ r ∈ xs ++ ys, r = Goldilocks.zero) →
      (∀ r ∈ xs, r = Goldilocks.zero) ∧ (∀ r ∈ ys, r = Goldilocks.zero) := fun hxy =>
    ⟨fun r hr => hxy r (List.mem_append_left _ hr),
     fun r hr => hxy r (List.mem_append_right _ hr)⟩
  unfold ext5ArithResiduals at h
  dsimp only at h
  -- Left-associated `++`: `((((fma0 ++ fma1) ++ fma2) ++ ctrl) ++ chain01) ++ chain12`
  obtain ⟨hpre1, hch12⟩ := hmem h
  obtain ⟨hpre2, hch01⟩ := hmem hpre1
  obtain ⟨hpre3, hctrl⟩ := hmem hpre2
  obtain ⟨hpre4, hf2⟩ := hmem hpre3
  obtain ⟨hf0, hf1⟩ := hmem hpre4
  have hbool : ∀ x : Goldilocks, x * (x - 1) = Goldilocks.zero → x = 0 ∨ x = 1 := fun x hx =>
    (gl_mul_sub_one_eq_zero hx).imp (toZMod_eq_zero_iff x).mp (toZMod_eq_one_iff x).mp
  have hgate : ∀ x : Goldilocks, x * ((1 : Goldilocks) - selE w) = Goldilocks.zero →
      selE w = 0 → x = 0 := fun x hx hs0 => by
    have hz := congrArg Goldilocks.toZMod hx
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero,
      (toZMod_eq_zero_iff _).mpr hs0, sub_zero, mul_one] at hz
    exact (toZMod_eq_zero_iff x).mp hz
  constructor
  · intro k
    fin_cases k
    · exact ⟨hbool _ (hctrl _ (by simp)), hgate _ (hctrl _ (by simp))⟩
    · exact ⟨hbool _ (hctrl _ (by simp)), hgate _ (hctrl _ (by simp))⟩
    · exact ⟨hbool _ (hctrl _ (by simp)), hgate _ (hctrl _ (by simp))⟩
  · intro hsE
    refine ⟨?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · rw [hsE] at hf0; exact ext5Fma_refines_mul_add _ _ _ _ hf0
      · rw [hsE] at hf1; exact ext5Fma_refines_mul_add _ _ _ _ hf1
      · rw [hsE] at hf2; exact ext5Fma_refines_mul_add _ _ _ _ hf2
    · have hcm : selE w * ext5ChainMode w * (ext5ChainMode w - 1) = Goldilocks.zero :=
        hctrl _ (by simp)
      have hz := congrArg Goldilocks.toZMod hcm
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
        Goldilocks.toZMod_one, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsE, one_mul] at hz
      rcases mul_eq_zero.mp hz with h0 | h1
      · exact Or.inl ((toZMod_eq_zero_iff _).mp h0)
      · exact Or.inr ((toZMod_eq_one_iff _).mp (sub_eq_zero.mp h1))
    · intro hcm1
      have heqCoords : ∀ (f g : Fin 5 → Goldilocks),
          (∀ r ∈ (List.finRange 5).map fun r => selE w * ext5ChainMode w * (f r - g r),
            r = Goldilocks.zero) →
          ext5OfCoords f = ext5OfCoords g := fun f g hfg => by
        have hc : ∀ i : Fin 5, f i = g i := fun i => by
          have hi : selE w * ext5ChainMode w * (f i - g i) = Goldilocks.zero :=
            hfg _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          have hz := congrArg Goldilocks.toZMod hi
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
            gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsE, (toZMod_eq_one_iff _).mpr hcm1,
            one_mul, one_mul] at hz
          exact toZMod_injective (sub_eq_zero.mp hz)
        simp only [ext5OfCoords, hc 0, hc 1, hc 2, hc 3, hc 4]
      exact ⟨heqCoords _ _ hch01, heqCoords _ _ hch12⟩

/-! ## 4. Inversion Gadget, 14-Mul Split-Karatsuba `quintMul`, and Canonical `< p` Check -/

/-- Inversion FMA gadget soundness (`whir-d2-interface-spec.md` §2.1 item 5):
if `a * b + 0 = 1` in `GoldilocksExt5`, then `a ≠ 0` and `b = a⁻¹`. -/
theorem ext5Inv_gadget_sound (a b : GoldilocksExt5)
    (h : a * b + GoldilocksExt5.zero = GoldilocksExt5.one) :
    a ≠ GoldilocksExt5.zero ∧ b = a⁻¹ := by
  have hm : GoldilocksExt5.toModel a * GoldilocksExt5.toModel b = 1 := by
    have := congrArg GoldilocksExt5.toModel h
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
      ext5_toModel_zero, ext5_toModel_one, add_zero] at this
    exact this
  have hne : GoldilocksExt5.toModel a ≠ 0 := fun ha => by
    rw [ha, zero_mul] at hm
    exact zero_ne_one hm
  constructor
  · intro ha; apply hne; rw [ha]; exact ext5_toModel_zero
  · apply toModel_injective
    rw [GoldilocksExt5.toModel_inv]
    exact eq_inv_of_mul_eq_one_right hm

/-- Pure algebraic equivalence in any commutative ring: 14-mul split-Karatsuba `quintMul`
equals direct `R[Y] / (Y^5 - 3)` multiplication identically. -/
theorem quintMul_ring_eq {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    let p0  := a0 * b0
    let p1  := a1 * b1
    let p01 := (a0 + a1) * (b0 + b1) - p0 - p1
    let q0  := a2 * b2
    let q1  := a3 * b3
    let q2  := a4 * b4
    let q01 := (a2 + a3) * (b2 + b3) - q0 - q1
    let q02 := (a2 + a4) * (b2 + b4) - q0 - q2
    let q12 := (a3 + a4) * (b3 + b4) - q1 - q2
    let s0  := a0 + a2
    let s1  := a1 + a3
    let s2  := a4
    let t0  := b0 + b2
    let t1  := b1 + b3
    let t2  := b4
    let r0  := s0 * t0
    let r1  := s1 * t1
    let r01 := (s0 + s1) * (t0 + t1) - r0 - r1
    let r02 := (s0 + s2) * (t0 + t2) - r0 - q2
    let r12 := (s1 + s2) * (t1 + t2) - r1 - q2
    let m0  := r0 - p0 - q0
    let m1  := r01 - p01 - q01
    let m2  := (r02 + r1) - p1 - (q02 + q1)
    let m3  := r12 - q12
    p0 + 3 * (m3 + q01) = a0 * b0 + 3 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) ∧
    p01 + 3 * (q02 + q1) = a0 * b1 + a1 * b0 + 3 * (a2 * b4 + a3 * b3 + a4 * b2) ∧
    (p1 + m0) + 3 * q12 = a0 * b2 + a1 * b1 + a2 * b0 + 3 * (a3 * b4 + a4 * b3) ∧
    m1 + 3 * q2 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 3 * (a4 * b4) ∧
    m2 + q0 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Executable 14-mul split-Karatsuba `quintMul` over `GoldilocksExt5` equals `quintMulDirect`
for ALL inputs. -/
theorem quintMul_eq_direct (a b : QuintExt5 GoldilocksExt5) :
    quintMul a b = quintMulDirect a b := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := quintMul_ring_eq
    (GoldilocksExt5.toModel a.c0) (GoldilocksExt5.toModel a.c1) (GoldilocksExt5.toModel a.c2)
    (GoldilocksExt5.toModel a.c3) (GoldilocksExt5.toModel a.c4)
    (GoldilocksExt5.toModel b.c0) (GoldilocksExt5.toModel b.c1) (GoldilocksExt5.toModel b.c2)
    (GoldilocksExt5.toModel b.c3) (GoldilocksExt5.toModel b.c4)
  have hc0 : (quintMul a b).c0 = (quintMulDirect a b).c0 := by
    apply toModel_injective
    unfold quintMul quintMulDirect
    dsimp only
    simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_mul, toModel_threeF]
    exact h0
  have hc1 : (quintMul a b).c1 = (quintMulDirect a b).c1 := by
    apply toModel_injective
    unfold quintMul quintMulDirect
    dsimp only
    simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_mul, toModel_threeF]
    exact h1
  have hc2 : (quintMul a b).c2 = (quintMulDirect a b).c2 := by
    apply toModel_injective
    unfold quintMul quintMulDirect
    dsimp only
    simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_mul, toModel_threeF]
    exact h2
  have hc3 : (quintMul a b).c3 = (quintMulDirect a b).c3 := by
    apply toModel_injective
    unfold quintMul quintMulDirect
    dsimp only
    simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_mul, toModel_threeF]
    exact h3
  have hc4 : (quintMul a b).c4 = (quintMulDirect a b).c4 := by
    apply toModel_injective
    unfold quintMul quintMulDirect
    dsimp only
    simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_mul]
    exact h4
  cases hq : quintMul a b
  cases hd : quintMulDirect a b
  rw [hq, hd] at hc0 hc1 hc2 hc3 hc4
  dsimp only at hc0 hc1 hc2 hc3 hc4
  congr

/-- Every one of the 14 FMA slots in `quintMulFmaSlots a b` satisfies `slot.out = slot.a * slot.b + slot.d`. -/
theorem quintMulFmaSlots_valid (a b : QuintExt5 GoldilocksExt5) :
    ∀ i : Fin 14,
      let slot := (quintMulFmaSlots a b)[i.val]'(by simp [quintMulFmaSlots])
      slot.out = slot.a * slot.b + slot.d := by
  intro i
  fin_cases i <;>
  · apply toModel_injective
    simp only [quintMulFmaSlots, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_neg, GoldilocksExt5.toModel_zero]
    ring

private theorem basisElem_eq (i : Fin 5) :
    Cryptix.CertiFRI.Stark.basisElem (EF := GoldilocksExt5) Goldilocks i.val =
      match i.val with
      | 0 => ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      | 1 => ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      | 2 => ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩
      | 3 => ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.one, Goldilocks.zero⟩
      | _ => ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.one⟩ := by
  fin_cases i <;> rfl

private theorem basisElem_toModel (i : Fin 5) :
    GoldilocksExt5.toModel
      (Cryptix.CertiFRI.Stark.basisElem (EF := GoldilocksExt5) Goldilocks i.val) =
      match i.val with
      | 0 => ⟨1, 0, 0, 0, 0⟩
      | 1 => ⟨0, 1, 0, 0, 0⟩
      | 2 => ⟨0, 0, 1, 0, 0⟩
      | 3 => ⟨0, 0, 0, 1, 0⟩
      | _ => ⟨0, 0, 0, 0, 1⟩ := by
  rw [basisElem_eq]
  fin_cases i <;>
    (ext <;> simp only [GoldilocksExt5.toModel, gl_toZMod_zero, gl_toZMod_one])

private theorem toBasis_getD_toZMod (x : GoldilocksExt5) (k : Fin 5) :
    Goldilocks.toZMod ((ExtensionOps.toBasis (F := Goldilocks) x).getD k.val 0) =
      match k.val with
      | 0 => (GoldilocksExt5.toModel x).c0
      | 1 => (GoldilocksExt5.toModel x).c1
      | 2 => (GoldilocksExt5.toModel x).c2
      | 3 => (GoldilocksExt5.toModel x).c3
      | _ => (GoldilocksExt5.toModel x).c4 := by
  fin_cases k <;> rfl

private theorem fp5_three_eq_embed : (3 : Fp5Model) = Fp5Model.embed 3 := by
  have h3 : (3 : Fp5Model) = 1 + 1 + 1 := by ring
  rw [h3]
  ext
  · simp only [Fp5Model.add_c0, Fp5Model.embed]; change (1 + 1 + 1 : GoldilocksField) = 3; ring
  · simp [Fp5Model.embed]
  · simp [Fp5Model.embed]
  · simp [Fp5Model.embed]
  · simp [Fp5Model.embed]

private def fp5X : Fp5Model := ⟨0, 1, 0, 0, 0⟩

private theorem fp5X_pow5 : fp5X ^ 5 = Fp5Model.embed 3 := by
  ext <;> simp [fp5X, pow_succ, Fp5Model.embed]

private theorem basisElem_toModel_pow (i : Fin 5) :
    GoldilocksExt5.toModel
      (Cryptix.CertiFRI.Stark.basisElem (EF := GoldilocksExt5) Goldilocks i.val) =
      fp5X ^ i.val := by
  rw [basisElem_toModel]
  fin_cases i <;> (ext <;> simp [fp5X, pow_succ])

private theorem fp5X_pow_coord (r k : Fin 5) :
    (match k.val with
      | 0 => (fp5X ^ r.val).c0
      | 1 => (fp5X ^ r.val).c1
      | 2 => (fp5X ^ r.val).c2
      | 3 => (fp5X ^ r.val).c3
      | _ => (fp5X ^ r.val).c4) =
    if r.val = k.val then (1 : GoldilocksField) else 0 := by
  have hbasis := (basisElem_toModel_pow r).symm.trans (basisElem_toModel r)
  rw [hbasis]
  fin_cases r <;> fin_cases k <;> simp

private theorem basisTable_getD_toModel (i j k : Fin 5) :
    GoldilocksExt5.toModel
      ((Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks).getD
        ((i.val * 5 + j.val) * 5 + k.val) 0) =
      if i.val + j.val = k.val then 1
      else if i.val + j.val = k.val + 5 then (3 : Fp5Model)
      else 0 := by
  have hlt : (i.val * 5 + j.val) * 5 + k.val < 5 * 5 * 5 := by omega
  have hdiv25 : ((i.val * 5 + j.val) * 5 + k.val) / (5 * 5) = i.val := by omega
  have hdiv5 : ((i.val * 5 + j.val) * 5 + k.val) / 5 % 5 = j.val := by omega
  have hmod5 : ((i.val * 5 + j.val) * 5 + k.val) % 5 = k.val := by omega
  have hsz : (Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks).size = 5 * 5 * 5 := by
    simp [Cryptix.CertiFRI.Stark.basisTable, ExtensionOps.degree]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hlt),
    Option.getD_some]
  unfold Cryptix.CertiFRI.Stark.basisTable
  simp only [ExtensionOps.degree, Array.getElem_ofFn, hdiv25, hdiv5, hmod5]
  change GoldilocksExt5.toModel
    (GoldilocksExt5.embed
      ((ExtensionOps.toBasis (F := Goldilocks)
        (Cryptix.CertiFRI.Stark.basisElem (EF := GoldilocksExt5) Goldilocks i.val *
         Cryptix.CertiFRI.Stark.basisElem (EF := GoldilocksExt5) Goldilocks j.val)).getD k.val 0)) = _
  rw [toModel_embed, toBasis_getD_toZMod, GoldilocksExt5.toModel_mul,
    basisElem_toModel_pow i, basisElem_toModel_pow j, ← pow_add]
  by_cases hsum : i.val + j.val < 5
  · let r : Fin 5 := ⟨i.val + j.val, hsum⟩
    have hr : r.val = i.val + j.val := rfl
    rw [← hr, fp5X_pow_coord r k]
    have hnot5 : ¬ (r.val = k.val + 5) := by omega
    by_cases heq : r.val = k.val
    · simp only [heq, ↓reduceIte]; rfl
    · simp only [heq, hnot5, ↓reduceIte]; rfl
  · have hsub_lt : i.val + j.val - 5 < 5 := by omega
    let r : Fin 5 := ⟨i.val + j.val - 5, hsub_lt⟩
    have hr : r.val = i.val + j.val - 5 := rfl
    have hpow : fp5X ^ (i.val + j.val) = Fp5Model.embed 3 * fp5X ^ r.val := by
      have heq : i.val + j.val = 5 + r.val := by omega
      rw [heq, pow_add, fp5X_pow5]
    rw [hpow]
    have hmul_coord :
        (match k.val with
          | 0 => (Fp5Model.embed 3 * fp5X ^ r.val).c0
          | 1 => (Fp5Model.embed 3 * fp5X ^ r.val).c1
          | 2 => (Fp5Model.embed 3 * fp5X ^ r.val).c2
          | 3 => (Fp5Model.embed 3 * fp5X ^ r.val).c3
          | _ => (Fp5Model.embed 3 * fp5X ^ r.val).c4) =
        (3 : GoldilocksField) *
          (match k.val with
            | 0 => (fp5X ^ r.val).c0
            | 1 => (fp5X ^ r.val).c1
            | 2 => (fp5X ^ r.val).c2
            | 3 => (fp5X ^ r.val).c3
            | _ => (fp5X ^ r.val).c4) := by
      fin_cases k <;> simp [Fp5Model.embed]
    rw [hmul_coord, fp5X_pow_coord r k]
    have hnot : ¬ (i.val + j.val = k.val) := by omega
    by_cases heq : r.val = k.val
    · have heq5 : i.val + j.val = k.val + 5 := by omega
      have hnot5 : ¬ (k.val + 5 = k.val) := by omega
      simp only [heq, heq5, hnot5, ↓reduceIte, mul_one, fp5_three_eq_embed]
    · have hne5 : ¬ (i.val + j.val = k.val + 5) := by omega
      simp only [heq, hnot, hne5, ↓reduceIte, mul_zero]; rfl

private theorem sumRange5_toModel (f : Nat → GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiFRI.Stark.sumRange 5 f) =
      GoldilocksExt5.toModel (f 0) + GoldilocksExt5.toModel (f 1) +
      GoldilocksExt5.toModel (f 2) + GoldilocksExt5.toModel (f 3) +
      GoldilocksExt5.toModel (f 4) := by
  unfold Cryptix.CertiFRI.Stark.sumRange
  change GoldilocksExt5.toModel (((((0 + f 0) + f 1) + f 2) + f 3) + f 4) = _
  simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_zero, zero_add]

private theorem basisTable_val0 (i j k : Fin 5)
    (h1 : i.val + j.val ≠ k.val) (h2 : i.val + j.val ≠ k.val + 5) :
    GoldilocksExt5.toModel
      ((Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks).getD
        ((i.val * 5 + j.val) * 5 + k.val) 0) = 0 := by
  rw [basisTable_getD_toModel]
  simp only [h1, h2, ↓reduceIte]

private theorem basisTable_val1 (i j k : Fin 5) (h1 : i.val + j.val = k.val) :
    GoldilocksExt5.toModel
      ((Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks).getD
        ((i.val * 5 + j.val) * 5 + k.val) 0) = 1 := by
  rw [basisTable_getD_toModel]
  simp only [h1, ↓reduceIte]

private theorem basisTable_val3 (i j k : Fin 5) (h2 : i.val + j.val = k.val + 5) :
    GoldilocksExt5.toModel
      ((Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks).getD
        ((i.val * 5 + j.val) * 5 + k.val) 0) = (3 : Fp5Model) := by
  have h1 : i.val + j.val ≠ k.val := by omega
  rw [basisTable_getD_toModel]
  simp only [h1, ↓reduceIte]
  simp only [h2, ↓reduceIte]

private theorem innerRow_toModel (a b : QuintExt5 GoldilocksExt5) (i k : Fin 5) :
    let arrA : Array GoldilocksExt5 := #[a.c0, a.c1, a.c2, a.c3, a.c4]
    let arrB : Array GoldilocksExt5 := #[b.c0, b.c1, b.c2, b.c3, b.c4]
    let tbl := Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks
    let ai := GoldilocksExt5.toModel (arrA.getD i.val 0)
    GoldilocksExt5.toModel
      (Cryptix.CertiFRI.Stark.sumRange 5 fun j =>
        arrA.getD i.val 0 * arrB.getD j 0 * tbl.getD ((i.val * 5 + j) * 5 + k.val) 0) =
      if i.val ≤ k.val then
        ai * GoldilocksExt5.toModel (arrB.getD (k.val - i.val) 0)
      else
        ai * GoldilocksExt5.toModel (arrB.getD (k.val + 5 - i.val) 0) * (3 : Fp5Model) := by
  dsimp only
  rw [sumRange5_toModel]
  simp only [GoldilocksExt5.toModel_mul]
  have h0 := basisTable_getD_toModel i ⟨0, by decide⟩ k
  have h1 := basisTable_getD_toModel i ⟨1, by decide⟩ k
  have h2 := basisTable_getD_toModel i ⟨2, by decide⟩ k
  have h3 := basisTable_getD_toModel i ⟨3, by decide⟩ k
  have h4 := basisTable_getD_toModel i ⟨4, by decide⟩ k
  dsimp only at h0 h1 h2 h3 h4
  fin_cases i <;> fin_cases k <;>
    (dsimp only at h0 h1 h2 h3 h4 ⊢;
     simp only [h0, h1, h2, h3, h4, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceEqDiff, Nat.reduceLeDiff, le_refl, ↓reduceIte,
       mul_zero, mul_one, add_zero, zero_add])

private theorem coordMul5_coord_toModel (a b : QuintExt5 GoldilocksExt5) (k : Fin 5) :
    let arrA : Array GoldilocksExt5 := #[a.c0, a.c1, a.c2, a.c3, a.c4]
    let arrB : Array GoldilocksExt5 := #[b.c0, b.c1, b.c2, b.c3, b.c4]
    let tbl := Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks
    GoldilocksExt5.toModel
      (Cryptix.CertiFRI.Stark.sumRange 5 fun i =>
        Cryptix.CertiFRI.Stark.sumRange 5 fun j =>
          arrA.getD i 0 * arrB.getD j 0 * tbl.getD ((i * 5 + j) * 5 + k.val) 0) =
    GoldilocksExt5.toModel
      (match k.val with
        | 0 => (quintMulDirect a b).c0
        | 1 => (quintMulDirect a b).c1
        | 2 => (quintMulDirect a b).c2
        | 3 => (quintMulDirect a b).c3
        | _ => (quintMulDirect a b).c4) := by
  dsimp only
  rw [sumRange5_toModel]
  have r0 := innerRow_toModel a b ⟨0, by decide⟩ k
  have r1 := innerRow_toModel a b ⟨1, by decide⟩ k
  have r2 := innerRow_toModel a b ⟨2, by decide⟩ k
  have r3 := innerRow_toModel a b ⟨3, by decide⟩ k
  have r4 := innerRow_toModel a b ⟨4, by decide⟩ k
  dsimp only at r0 r1 r2 r3 r4
  rw [r0, r1, r2, r3, r4]
  clear r0 r1 r2 r3 r4
  fin_cases k
  · dsimp only
    simp only [quintMulDirect, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
      toModel_threeF, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, le_refl, ↓reduceIte,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ring
  · dsimp only
    simp only [quintMulDirect, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
      toModel_threeF, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, le_refl, ↓reduceIte,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ring
  · dsimp only
    simp only [quintMulDirect, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
      toModel_threeF, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, le_refl, ↓reduceIte,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ring
  · dsimp only
    simp only [quintMulDirect, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
      toModel_threeF, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, le_refl, ↓reduceIte,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ring
  · dsimp only
    simp only [quintMulDirect, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
      Nat.reduceSub, Nat.reduceLeDiff, le_refl, ↓reduceIte,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]

/-- **Exact equivalence with `Cryptix.CertiFRI.Stark.coordMul 5 (basisTable Goldilocks)`:**
`quintMul` agrees coordinate-for-coordinate with `multi-stark`'s `coordMul` over
`GoldilocksExt5 = Goldilocks[X] / (X^5 - 3)`. -/
theorem quintMul_eq_coordMul (a b : QuintExt5 GoldilocksExt5) :
    let arrA : Array GoldilocksExt5 := #[a.c0, a.c1, a.c2, a.c3, a.c4]
    let arrB : Array GoldilocksExt5 := #[b.c0, b.c1, b.c2, b.c3, b.c4]
    let prod := Cryptix.CertiFRI.Stark.coordMul 5
      (Cryptix.CertiFRI.Stark.basisTable (EF := GoldilocksExt5) Goldilocks) arrA arrB
    let q := quintMul a b
    prod = #[q.c0, q.c1, q.c2, q.c3, q.c4] := by
  rw [quintMul_eq_direct]
  dsimp only
  apply Array.ext
  · simp [Cryptix.CertiFRI.Stark.coordMul]
  · intro idx hi1 _
    have hidx : idx < 5 := by simpa [Cryptix.CertiFRI.Stark.coordMul] using hi1
    apply toModel_injective
    simp only [Cryptix.CertiFRI.Stark.coordMul] at hi1 ⊢
    rw [Array.getElem_ofFn]
    have h := coordMul5_coord_toModel a b ⟨idx, hidx⟩
    dsimp only at h
    rw [h]
    interval_cases idx <;> rfl

/-- **Canonical Goldilocks `< p` Range Check Equivalence (`whir-d2-interface-spec.md` §2.1 item 6):**
For any 32-bit limbs `lo32 < 2^32` and `hi32 < 2^32`, there exists `invDiff : Goldilocks`
satisfying `lo32 * (1 - ((2^32 - 1) - hi32) * inv_diff) = 0` IF AND ONLY IF
`lo32 + 2^32 * hi32 < Goldilocks.order` (`= 2^64 - 2^32 + 1`). -/
theorem canonGoldilocks_iff_lt_order (lo32 hi32 : Nat)
    (hlo : lo32 < 2 ^ 32) (hhi : hi32 < 2 ^ 32) :
    (∃ invDiff : Goldilocks,
      canonGoldilocksResidual mask32Goldilocks (Goldilocks.ofNat lo32) (Goldilocks.ofNat hi32)
        invDiff = Goldilocks.zero) ↔
    lo32 + 2 ^ 32 * hi32 < Goldilocks.order := by
  have hp_eq : Goldilocks.order = (2 ^ 32 - 1) * 2 ^ 32 + 1 := by
    unfold Goldilocks.order; decide
  have hm32 : Goldilocks.toZMod mask32Goldilocks = ((2 ^ 32 - 1 : Nat) : GoldilocksField) := by
    unfold mask32Goldilocks
    rw [toZMod_ofNat]
    have hnat : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
    rw [hnat]
  constructor
  · rintro ⟨invDiff, hres⟩
    have hz : (lo32 : GoldilocksField) *
        (1 - (((2 ^ 32 - 1 : Nat) : GoldilocksField) - (hi32 : GoldilocksField)) *
          Goldilocks.toZMod invDiff) = 0 := by
      have := congrArg Goldilocks.toZMod hres
      rw [canonGoldilocksResidual, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
        Goldilocks.toZMod_one, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
        toZMod_ofNat, toZMod_ofNat, hm32, gl_toZMod_zero] at this
      exact this
    by_cases htop : hi32 = 2 ^ 32 - 1
    · rw [htop, sub_self, zero_mul, sub_zero, mul_one] at hz
      have hlo_lt_p : lo32 < Goldilocks.order := by omega
      have hlo0 : lo32 = 0 := by
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hlo_lt_p, ZMod.val_zero] at hv
        exact hv
      omega
    · omega
  · intro hlt
    by_cases htop : hi32 = 2 ^ 32 - 1
    · have hlo0 : lo32 = 0 := by omega
      refine ⟨Goldilocks.zero, ?_⟩
      apply toZMod_injective
      rw [canonGoldilocksResidual, Goldilocks.toZMod_mul, toZMod_ofNat, hlo0, Nat.cast_zero,
        zero_mul, gl_toZMod_zero]
    · have hdiff_lt : (2 ^ 32 - 1) - hi32 < Goldilocks.order := by omega
      let diffG : Goldilocks := Goldilocks.ofNat ((2 ^ 32 - 1) - hi32)
      refine ⟨diffG.inv, ?_⟩
      apply toZMod_injective
      have hdiff_eq : Goldilocks.toZMod diffG =
          ((2 ^ 32 - 1 : Nat) : GoldilocksField) - (hi32 : GoldilocksField) := by
        unfold diffG
        rw [toZMod_ofNat, Nat.cast_sub (by omega)]
      have hdiff_ne : Goldilocks.toZMod diffG ≠ 0 := by
        intro h0
        unfold diffG at h0
        rw [toZMod_ofNat] at h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hdiff_lt, ZMod.val_zero] at hv
        omega
      rw [canonGoldilocksResidual, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
        Goldilocks.toZMod_one, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
        toZMod_ofNat, toZMod_ofNat, hm32, ← hdiff_eq, gl_toZMod_inv, gl_toZMod_zero,
        mul_inv_cancel₀ hdiff_ne, sub_self, mul_zero]

private theorem canon_swap_zmod (m lo hi v : GoldilocksField)
    (hz : (v * (m - hi) - 1) * lo = 0) : lo * (1 - (m - hi) * v) = 0 := by
  have h0 : v * (m - hi) * lo = lo := by
    rw [sub_mul, one_mul, sub_eq_zero] at hz
    exact hz
  rw [mul_sub, mul_one, sub_eq_zero, mul_comm lo, mul_comm (m - hi), h0]

private theorem canon_fma_to_residual (m lo hi v : Goldilocks)
    (h : (v * (m - hi) - (1 : Goldilocks)) * lo = Goldilocks.zero) :
    canonGoldilocksResidual m lo hi v = Goldilocks.zero := by
  apply toZMod_injective
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul,
    Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero] at hz
  rw [canonGoldilocksResidual, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
    Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, gl_toZMod_zero]
  exact canon_swap_zmod _ _ _ _ hz

/-- Soundness of the 2-slot FMA realization of the canonical Goldilocks `< p` check. -/
theorem canonGoldilocks_fma_sound (lo32 hi32 : Nat) (invDiff : Goldilocks)
    (hlo : lo32 < 2 ^ 32) (hhi : hi32 < 2 ^ 32)
    (hs1 : (invDiff * (mask32Goldilocks - Goldilocks.ofNat hi32) - (1 : Goldilocks)) *
      Goldilocks.ofNat lo32 = Goldilocks.zero) :
    lo32 + 2 ^ 32 * hi32 < Goldilocks.order :=
  (canonGoldilocks_iff_lt_order lo32 hi32 hlo hhi).mp
    ⟨invDiff, canon_fma_to_residual mask32Goldilocks (Goldilocks.ofNat lo32)
      (Goldilocks.ofNat hi32) invDiff hs1⟩

/-! ## 5. General Binary AND `4`-Ary GKR Rational-LogUp Soundness Bridge -/

section GkrLogUp

variable {K : Type} [Field K]

/-- An `L`-layer binary fractional-addition GKR tree over a field `K`. -/
structure GkrRationalTree (K : Type) [Field K] (L : Nat) where
  num : (l : Fin (L + 1)) → Fin (2 ^ l.val) → K
  den : (l : Fin (L + 1)) → Fin (2 ^ l.val) → K
  layer_num : ∀ (l : Fin L) (i : Fin (2 ^ l.val)),
    let i0 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val, by rw [pow_succ]; omega⟩
    let i1 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩
    num l.castSucc i =
      num l.succ i0 * den l.succ i1 + num l.succ i1 * den l.succ i0
  layer_den : ∀ (l : Fin L) (i : Fin (2 ^ l.val)),
    let i0 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val, by rw [pow_succ]; omega⟩
    let i1 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩
    den l.castSucc i = den l.succ i0 * den l.succ i1

/-- One layer of binary fractional addition. -/
theorem frac_add_eq {n0 n1 d0 d1 : K} (h : d0 * d1 ≠ 0) :
    d0 ≠ 0 ∧ d1 ≠ 0 ∧ (n0 * d1 + n1 * d0) / (d0 * d1) = n0 / d0 + n1 / d1 := by
  have hd0 : d0 ≠ 0 := left_ne_zero_of_mul h
  have hd1 : d1 ≠ 0 := right_ne_zero_of_mul h
  refine ⟨hd0, hd1, ?_⟩
  field_simp

/-- One layer of ternary fractional addition (used by `leafOfThree_rat`). -/
theorem frac_add3_eq {n0 n1 n2 d0 d1 d2 : K} (h : (d0 * d1) * d2 ≠ 0) :
    d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧
    (n0 * (d1 * d2) + n1 * (d0 * d2) + n2 * (d0 * d1)) / ((d0 * d1) * d2) =
      n0 / d0 + n1 / d1 + n2 / d2 := by
  have hd01 : d0 * d1 ≠ 0 := left_ne_zero_of_mul h
  have hd0 : d0 ≠ 0 := left_ne_zero_of_mul hd01
  have hd1 : d1 ≠ 0 := right_ne_zero_of_mul hd01
  have hd2 : d2 ≠ 0 := right_ne_zero_of_mul h
  refine ⟨hd0, hd1, hd2, ?_⟩
  field_simp

/-- One layer of `4`-ary fractional addition (`gate4Ary` soundness). -/
theorem frac_add4_eq {n0 n1 n2 n3 d0 d1 d2 d3 : K} (h : (d0 * d1) * (d2 * d3) ≠ 0) :
    d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧ d3 ≠ 0 ∧
    (((n0 * d1 + n1 * d0) * (d2 * d3) + (n2 * d3 + n3 * d2) * (d0 * d1)) /
      ((d0 * d1) * (d2 * d3))) =
      n0 / d0 + n1 / d1 + n2 / d2 + n3 / d3 := by
  have h01 : d0 * d1 ≠ 0 := left_ne_zero_of_mul h
  have h23 : d2 * d3 ≠ 0 := right_ne_zero_of_mul h
  have hd0 : d0 ≠ 0 := left_ne_zero_of_mul h01
  have hd1 : d1 ≠ 0 := right_ne_zero_of_mul h01
  have hd2 : d2 ≠ 0 := left_ne_zero_of_mul h23
  have hd3 : d3 ≠ 0 := right_ne_zero_of_mul h23
  refine ⟨hd0, hd1, hd2, hd3, ?_⟩
  field_simp
  ring

private theorem div_two_lt_pow {l x : Nat} (hx : x < 2 ^ (l + 1)) : x / 2 < 2 ^ l := by
  rw [pow_succ] at hx; omega

private theorem div_four_lt_pow {l x : Nat} (hx : x < 4 ^ (l + 1)) : x / 4 < 4 ^ l := by
  rw [pow_succ] at hx; omega

private theorem fin_pow2_succ_sum {l : Nat} (f : Fin (2 ^ (l + 1)) → K) :
    ∑ j : Fin (2 ^ (l + 1)), f j =
      ∑ i : Fin (2 ^ l),
        (f ⟨2 * i.val, by rw [pow_succ]; omega⟩ + f ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩) := by
  let e : Fin (2 ^ l) × Bool ≃ Fin (2 ^ (l + 1)) :=
    { toFun := fun p =>
        if p.2 then ⟨2 * p.1.val + 1, by rw [pow_succ]; omega⟩
        else ⟨2 * p.1.val, by rw [pow_succ]; omega⟩
      invFun := fun j => (⟨j.val / 2, div_two_lt_pow j.isLt⟩, decide (j.val % 2 = 1))
      left_inv := fun ⟨i, b⟩ => by
        cases b
        · exact Prod.ext (Fin.ext (by simp)) (by simp)
        · exact Prod.ext (Fin.ext (by simp; omega)) (by simp)
      right_inv := fun j => by
        by_cases h : j.val % 2 = 1
        · ext; simp [h]; omega
        · ext; simp [h]; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

private theorem fin_pow4_succ_sum {l : Nat} (f : Fin (4 ^ (l + 1)) → K) :
    ∑ j : Fin (4 ^ (l + 1)), f j =
      ∑ i : Fin (4 ^ l),
        (f ⟨4 * i.val, by rw [pow_succ]; omega⟩ +
         f ⟨4 * i.val + 1, by rw [pow_succ]; omega⟩ +
         f ⟨4 * i.val + 2, by rw [pow_succ]; omega⟩ +
         f ⟨4 * i.val + 3, by rw [pow_succ]; omega⟩) := by
  let e : Fin (4 ^ l) × Fin 4 ≃ Fin (4 ^ (l + 1)) :=
    { toFun := fun p => ⟨4 * p.1.val + p.2.val, by rw [pow_succ]; omega⟩
      invFun := fun j => (⟨j.val / 4, div_four_lt_pow j.isLt⟩, ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨i, r⟩ => by ext <;> (dsimp; omega)
      right_inv := fun j => by ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  rfl

/-- Exact binary GKR layer induction. -/
theorem gkr_layer_step {L : Nat} (T : GkrRationalTree K L) (l : Fin L)
    (hden : ∀ i : Fin (2 ^ l.val), T.den l.castSucc i ≠ 0) :
    (∀ j : Fin (2 ^ (l.val + 1)), T.den l.succ j ≠ 0) ∧
    (∑ i : Fin (2 ^ l.val), T.num l.castSucc i / T.den l.castSucc i) =
      ∑ j : Fin (2 ^ (l.val + 1)), T.num l.succ j / T.den l.succ j := by
  have hpair : ∀ i : Fin (2 ^ l.val),
      let i0 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val, by rw [pow_succ]; omega⟩
      let i1 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩
      T.den l.succ i0 ≠ 0 ∧ T.den l.succ i1 ≠ 0 ∧
      T.num l.castSucc i / T.den l.castSucc i =
        T.num l.succ i0 / T.den l.succ i0 + T.num l.succ i1 / T.den l.succ i1 := fun i => by
    have hd := hden i
    rw [T.layer_den l i] at hd
    let i0 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val, by rw [pow_succ]; omega⟩
    let i1 : Fin (2 ^ (l.val + 1)) := ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩
    obtain ⟨hd0, hd1, hsum⟩ := frac_add_eq (n0 := T.num l.succ i0) (n1 := T.num l.succ i1) hd
    refine ⟨hd0, hd1, ?_⟩
    rw [T.layer_num l i, T.layer_den l i]
    exact hsum
  constructor
  · intro j
    let i : Fin (2 ^ l.val) := ⟨j.val / 2, div_two_lt_pow j.isLt⟩
    have hp := hpair i
    by_cases hodd : j.val % 2 = 1
    · have hj : j = ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩ := by ext; simp [i]; omega
      rw [hj]; exact hp.2.1
    · have hj : j = ⟨2 * i.val, by rw [pow_succ]; omega⟩ := by ext; simp [i]; omega
      rw [hj]; exact hp.1
  · rw [fin_pow2_succ_sum]
    exact Finset.sum_congr rfl fun i _ => (hpair i).2.2

/-- **Root-to-Leaf Binary GKR Rational Sum Theorem:**
If `T.den 0 0 ≠ 0`, then EVERY leaf denominator is nonzero AND
`T.num 0 0 / T.den 0 0 = ∑ j : Fin (2^L), T.num L j / T.den L j`. -/
theorem gkr_tree_rational_sum {L : Nat} (T : GkrRationalTree K L)
    (hden0 : T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ ≠ 0) :
    (∀ j : Fin (2 ^ L), T.den (Fin.last L) j ≠ 0) ∧
    T.num ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ / T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ =
      ∑ j : Fin (2 ^ L), T.num (Fin.last L) j / T.den (Fin.last L) j := by
  have hind : ∀ (k : Nat) (hk : k ≤ L),
      (∀ i : Fin (2 ^ k), T.den ⟨k, by omega⟩ i ≠ 0) ∧
      T.num ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ / T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ =
        ∑ i : Fin (2 ^ k), T.num ⟨k, by omega⟩ i / T.den ⟨k, by omega⟩ i := by
    intro k
    induction k with
    | zero =>
      intro _
      have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by simp⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; have := i.isLt; simp at this; omega
      constructor
      · intro i
        have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
        rw [hi]; exact hden0
      · rw [huniv, Finset.sum_singleton]
    | succ k ih =>
      intro hk
      obtain ⟨hden_k, hsum_k⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hden_k1, hstep⟩ := gkr_layer_step T ⟨k, hk⟩ hden_k
      exact ⟨hden_k1, hsum_k.trans hstep⟩
  exact hind L le_rfl

/-- An `L4`-layer `4`-ary fractional-addition GKR tree over `K` (`4^L4 = 2^(2*L4)` leaves,
matching `whir-d2-interface-spec.md` §4.3 `gate4Ary`). -/
structure Gkr4AryTree (K : Type) [Field K] (L4 : Nat) where
  num : (l : Fin (L4 + 1)) → Fin (4 ^ l.val) → K
  den : (l : Fin (L4 + 1)) → Fin (4 ^ l.val) → K
  layer_num : ∀ (l : Fin L4) (i : Fin (4 ^ l.val)),
    let i0 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val, by rw [pow_succ]; omega⟩
    let i1 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 1, by rw [pow_succ]; omega⟩
    let i2 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 2, by rw [pow_succ]; omega⟩
    let i3 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 3, by rw [pow_succ]; omega⟩
    num l.castSucc i =
      (num l.succ i0 * den l.succ i1 + num l.succ i1 * den l.succ i0) *
        (den l.succ i2 * den l.succ i3) +
      (num l.succ i2 * den l.succ i3 + num l.succ i3 * den l.succ i2) *
        (den l.succ i0 * den l.succ i1)
  layer_den : ∀ (l : Fin L4) (i : Fin (4 ^ l.val)),
    let i0 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val, by rw [pow_succ]; omega⟩
    let i1 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 1, by rw [pow_succ]; omega⟩
    let i2 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 2, by rw [pow_succ]; omega⟩
    let i3 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 3, by rw [pow_succ]; omega⟩
    den l.castSucc i = (den l.succ i0 * den l.succ i1) * (den l.succ i2 * den l.succ i3)

/-- **Root-to-Leaf `4`-Ary GKR Rational Sum Theorem (`whir-d2-interface-spec.md` §4.3):**
If `T.den 0 0 ≠ 0`, then EVERY leaf denominator is nonzero AND
`T.num 0 0 / T.den 0 0 = ∑ j : Fin (4^L4), T.num L4 j / T.den L4 j`. -/
theorem gkr4_tree_rational_sum {L4 : Nat} (T : Gkr4AryTree K L4)
    (hden0 : T.den ⟨0, Nat.zero_lt_succ L4⟩ ⟨0, by simp⟩ ≠ 0) :
    (∀ j : Fin (4 ^ L4), T.den (Fin.last L4) j ≠ 0) ∧
    T.num ⟨0, Nat.zero_lt_succ L4⟩ ⟨0, by simp⟩ / T.den ⟨0, Nat.zero_lt_succ L4⟩ ⟨0, by simp⟩ =
      ∑ j : Fin (4 ^ L4), T.num (Fin.last L4) j / T.den (Fin.last L4) j := by
  have hstep : ∀ (l : Fin L4),
      (∀ i : Fin (4 ^ l.val), T.den l.castSucc i ≠ 0) →
      (∀ j : Fin (4 ^ (l.val + 1)), T.den l.succ j ≠ 0) ∧
      (∑ i : Fin (4 ^ l.val), T.num l.castSucc i / T.den l.castSucc i) =
        ∑ j : Fin (4 ^ (l.val + 1)), T.num l.succ j / T.den l.succ j := fun l hden => by
    have hq : ∀ i : Fin (4 ^ l.val),
        let i0 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val, by rw [pow_succ]; omega⟩
        let i1 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 1, by rw [pow_succ]; omega⟩
        let i2 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 2, by rw [pow_succ]; omega⟩
        let i3 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 3, by rw [pow_succ]; omega⟩
        T.den l.succ i0 ≠ 0 ∧ T.den l.succ i1 ≠ 0 ∧
        T.den l.succ i2 ≠ 0 ∧ T.den l.succ i3 ≠ 0 ∧
        T.num l.castSucc i / T.den l.castSucc i =
          T.num l.succ i0 / T.den l.succ i0 + T.num l.succ i1 / T.den l.succ i1 +
          T.num l.succ i2 / T.den l.succ i2 + T.num l.succ i3 / T.den l.succ i3 := fun i => by
      have hd := hden i
      rw [T.layer_den l i] at hd
      let i0 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val, by rw [pow_succ]; omega⟩
      let i1 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 1, by rw [pow_succ]; omega⟩
      let i2 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 2, by rw [pow_succ]; omega⟩
      let i3 : Fin (4 ^ (l.val + 1)) := ⟨4 * i.val + 3, by rw [pow_succ]; omega⟩
      obtain ⟨hd0, hd1, hd2, hd3, hsum⟩ :=
        frac_add4_eq (n0 := T.num l.succ i0) (n1 := T.num l.succ i1)
          (n2 := T.num l.succ i2) (n3 := T.num l.succ i3) hd
      refine ⟨hd0, hd1, hd2, hd3, ?_⟩
      rw [T.layer_num l i, T.layer_den l i]
      exact hsum
    constructor
    · intro j
      let i : Fin (4 ^ l.val) := ⟨j.val / 4, div_four_lt_pow j.isLt⟩
      have hp := hq i
      have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · have hj : j = ⟨4 * i.val, by rw [pow_succ]; omega⟩ := by ext; simp [i]; omega
        rw [hj]; exact hp.1
      · have hj : j = ⟨4 * i.val + 1, by rw [pow_succ]; omega⟩ := by ext; simp [i]; omega
        rw [hj]; exact hp.2.1
      · have hj : j = ⟨4 * i.val + 2, by rw [pow_succ]; omega⟩ := by ext; simp [i]; omega
        rw [hj]; exact hp.2.2.1
      · have hj : j = ⟨4 * i.val + 3, by rw [pow_succ]; omega⟩ := by ext; simp [i]; omega
        rw [hj]; exact hp.2.2.2.1
    · rw [fin_pow4_succ_sum]
      exact Finset.sum_congr rfl fun i _ => (hq i).2.2.2.2
  have hind : ∀ (k : Nat) (hk : k ≤ L4),
      (∀ i : Fin (4 ^ k), T.den ⟨k, by omega⟩ i ≠ 0) ∧
      T.num ⟨0, Nat.zero_lt_succ L4⟩ ⟨0, by simp⟩ / T.den ⟨0, Nat.zero_lt_succ L4⟩ ⟨0, by simp⟩ =
        ∑ i : Fin (4 ^ k), T.num ⟨k, by omega⟩ i / T.den ⟨k, by omega⟩ i := by
    intro k
    induction k with
    | zero =>
      intro _
      have huniv : (Finset.univ : Finset (Fin (4 ^ 0))) = {⟨0, by simp⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; have := i.isLt; simp at this; omega
      constructor
      · intro i
        have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
        rw [hi]; exact hden0
      · rw [huniv, Finset.sum_singleton]
    | succ k ih =>
      intro hk
      obtain ⟨hden_k, hsum_k⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hden_k1, hs⟩ := hstep ⟨k, hk⟩ hden_k
      exact ⟨hden_k1, hsum_k.trans hs⟩
  exact hind L4 le_rfl

/-- Executable `gate4Ary` refines the exact `4`-ary fractional-addition polynomial in `Fp5Model`. -/
theorem gate4Ary_refines (n0 n1 n2 n3 d0 d1 d2 d3 lam : GoldilocksExt5) :
    GoldilocksExt5.toModel (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam) =
      let mn0 := n0.toModel; let mn1 := n1.toModel; let mn2 := n2.toModel; let mn3 := n3.toModel
      let md0 := d0.toModel; let md1 := d1.toModel; let md2 := d2.toModel; let md3 := d3.toModel
      ((mn0 * md1 + mn1 * md0) * (md2 * md3) + (mn2 * md3 + mn3 * md2) * (md0 * md1)) +
        lam.toModel * ((md0 * md1) * (md2 * md3)) := by
  rw [gate4Ary]
  simp only [ext5_toModel_add, ext5_toModel_mul]

/-- Leaf-of-1 rational sum semantics. -/
theorem leafOfOne_rat (alpha : GoldilocksExt5) (i0 : BusInteraction GoldilocksExt5)
    (hd : GoldilocksExt5.toModel (leafOfOne alpha i0).2 ≠ 0) :
    GoldilocksExt5.toModel alpha - GoldilocksExt5.toModel i0.fp ≠ 0 ∧
    GoldilocksExt5.toModel (leafOfOne alpha i0).1 / GoldilocksExt5.toModel (leafOfOne alpha i0).2 =
      GoldilocksExt5.toModel i0.mult /
        (GoldilocksExt5.toModel alpha - GoldilocksExt5.toModel i0.fp) := by
  rw [leafOfOne] at hd ⊢
  dsimp only at hd ⊢
  rw [ext5_toModel_sub] at hd ⊢
  exact ⟨hd, rfl⟩

/-- Leaf-of-2 rational sum semantics. -/
theorem leafOfTwo_rat (alpha : GoldilocksExt5) (i0 i1 : BusInteraction GoldilocksExt5)
    (hd : GoldilocksExt5.toModel (leafOfTwo alpha i0 i1).2 ≠ 0) :
    let a := GoldilocksExt5.toModel alpha
    (a - GoldilocksExt5.toModel i0.fp ≠ 0) ∧
    (a - GoldilocksExt5.toModel i1.fp ≠ 0) ∧
    GoldilocksExt5.toModel (leafOfTwo alpha i0 i1).1 /
        GoldilocksExt5.toModel (leafOfTwo alpha i0 i1).2 =
      GoldilocksExt5.toModel i0.mult / (a - GoldilocksExt5.toModel i0.fp) +
      GoldilocksExt5.toModel i1.mult / (a - GoldilocksExt5.toModel i1.fp) := by
  simp only [leafOfTwo, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub] at hd ⊢
  exact frac_add_eq hd

/-- Leaf-of-3 rational sum semantics. -/
theorem leafOfThree_rat (alpha : GoldilocksExt5) (i0 i1 i2 : BusInteraction GoldilocksExt5)
    (hd : GoldilocksExt5.toModel (leafOfThree alpha i0 i1 i2).2 ≠ 0) :
    let a := GoldilocksExt5.toModel alpha
    (a - GoldilocksExt5.toModel i0.fp ≠ 0) ∧
    (a - GoldilocksExt5.toModel i1.fp ≠ 0) ∧
    (a - GoldilocksExt5.toModel i2.fp ≠ 0) ∧
    GoldilocksExt5.toModel (leafOfThree alpha i0 i1 i2).1 /
        GoldilocksExt5.toModel (leafOfThree alpha i0 i1 i2).2 =
      GoldilocksExt5.toModel i0.mult / (a - GoldilocksExt5.toModel i0.fp) +
      GoldilocksExt5.toModel i1.mult / (a - GoldilocksExt5.toModel i1.fp) +
      GoldilocksExt5.toModel i2.mult / (a - GoldilocksExt5.toModel i2.fp) := by
  rw [leafOfThree] at hd ⊢
  dsimp only at hd ⊢
  simp only [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub] at hd ⊢
  exact frac_add3_eq hd

private theorem ring_fp_step {R : Type} [CommRing R] (acc pow v b r : R) :
    acc + pow * v + pow * b * r = acc + pow * (r * b + v) := by ring

/-- Exact correspondence between executable `busFingerprint` and `Model.fpPoly`. -/
theorem busFingerprint_toModel_eq_fpPoly (betaBus : GoldilocksExt5) (tag : Nat)
    (vals : List GoldilocksExt5) :
    GoldilocksExt5.toModel (busFingerprint betaBus tag vals) =
      (fpPoly ((tag : Fp5Model) :: vals.map GoldilocksExt5.toModel)).eval
        (GoldilocksExt5.toModel betaBus) := by
  have hgo : ∀ (vs : List GoldilocksExt5) (acc pow : GoldilocksExt5),
      GoldilocksExt5.toModel (busFingerprintGo betaBus vs acc pow) =
        GoldilocksExt5.toModel acc +
          GoldilocksExt5.toModel pow *
            (vs.map GoldilocksExt5.toModel).foldr
              (fun a r => r * GoldilocksExt5.toModel betaBus + a) 0 := by
    intro vs
    induction vs with
    | nil =>
      intro acc pow
      rw [busFingerprintGo, List.map_nil, List.foldr_nil, mul_zero, add_zero]
    | cons v rest ih =>
      intro acc pow
      rw [busFingerprintGo, ih, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul,
        List.map_cons, List.foldr_cons]
      exact ring_fp_step _ _ _ _ _
  rw [busFingerprint, hgo, toModel_ext5OfNat, eval_fpPoly, List.foldr_cons, add_comm, mul_comm]

/-- LogUp rational sum with sign `(α - fp)` equals `- lookupSum (-α) β`. -/
theorem logupRatSum_eq_neg_lookupSum (α β : Fp5Model)
    (items : List (Fp5Model × List Fp5Model)) :
    (items.map fun it => it.1 / (α - (fpPoly it.2).eval β)).sum =
      - lookupSum (-α) β items := by
  rw [lookupSum]
  induction items with
  | nil => simp
  | cons it rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hden : α - (fpPoly it.2).eval β = -((-α) + (fpPoly it.2).eval β) := by ring
    rw [hden, div_neg]
    ring

/-- **Schwartz-Zippel Bus Balance Soundness over `Fp5Model` (`|Fp5Model| = p^5 ≈ 2^320`):**
If a bus multiset `items` (of length `N` and max tuple length `≤ L`) is NOT `Balanced`, then:
1. Over `α ∈ Fp5Model`, the fraction of challenges making `balPoly items` vanish at `-α` is
   `≤ 2 * N / p^5`.
2. For every other `α`, over `β ∈ Fp5Model`, the fraction of challenges where either a denominator
   `α - fp(β, tuple)` vanishes OR the rational sum `∑ m / (α - fp(β, tuple))` equals `0` is
   `≤ 2 * N * L / p^5`. -/
theorem gkr_logup_schwartz_zippel_sound (items : List (Fp5Model × List Fp5Model)) {L : Nat}
    (hL : ∀ it ∈ items, it.2.length ≤ L)
    (hunbal : ¬ Cryptix.CertiFRI.Stark.Model.Balanced items) :
    FractionLE (fun α : Fp5Model => (balPoly items).eval (C (-α)) = 0)
      ((2 * items.length : ℝ) / (Goldilocks.order : ℝ) ^ 5) ∧
    (∀ α : Fp5Model, (balPoly items).eval (C (-α)) ≠ 0 →
      FractionLE
        (fun β : Fp5Model =>
          (∃ it ∈ items, α - (fpPoly it.2).eval β = 0) ∨
          (items.map fun it => it.1 / (α - (fpPoly it.2).eval β)).sum = 0)
        ((2 * items.length * L : ℝ) / (Goldilocks.order : ℝ) ^ 5)) := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]; push_cast; rfl
  constructor
  · have hP : balPoly items ≠ 0 := balPoly_ne_zero hunbal
    have hneg : FractionLE (fun b : Fp5Model => (balPoly items).eval (C b) = 0)
        ((balPoly items).natDegree / Fintype.card Fp5Model) := fractionLE_eval_C_eq_zero hP
    obtain ⟨S, hScard, hSmem⟩ := hneg
    refine ⟨S.image Neg.neg, ?_, fun α hα => ?_⟩
    · calc ((S.image Neg.neg).card : ℝ)
          ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ ((balPoly items).natDegree : ℝ) / Fintype.card Fp5Model * Fintype.card Fp5Model := hScard
        _ ≤ ((2 * items.length : ℝ) / (Goldilocks.order : ℝ) ^ 5) * Fintype.card Fp5Model := by
            rw [hcard]
            have hdeg : ((balPoly items).natDegree : ℝ) ≤ (2 * items.length : ℝ) := by
              exact_mod_cast natDegree_balPoly_le items
            have hpos : (0 : ℝ) ≤ (Goldilocks.order : ℝ) ^ 5 := by positivity
            gcongr
    · exact Finset.mem_image.mpr ⟨-α, hSmem (-α) hα, neg_neg α⟩
  · intro α hα
    have hfb := fractionLE_eval_eq_zero hα
    refine (hfb.mono_left ?_).mono_right ?_
    · intro β hbad
      by_contra hne
      have hgood := of_eval_balPoly_ne_zero (items := items) (b := -α) (c := β) hne
      rcases hbad with ⟨it, hit, hden0⟩ | hsum0
      · have hpos := hgood.1 it hit
        apply hpos
        have hneg : -α + (fpPoly it.2).eval β = -(α - (fpPoly it.2).eval β) := by abel
        rw [hneg, hden0, neg_zero]
      · rw [logupRatSum_eq_neg_lookupSum, neg_eq_zero] at hsum0
        exact hgood.2 hsum0
    · rw [hcard]
      have hdeg : (((balPoly items).eval (C (-α))).natDegree : ℝ) ≤
          (2 * items.length * L : ℝ) := by
        exact_mod_cast natDegree_eval_balPoly_le items (-α) hL
      have hpos : (0 : ℝ) ≤ (Goldilocks.order : ℝ) ^ 5 := by positivity
      gcongr

/-- Equality of `fpPoly` on equal-length tuples implies exact tuple equality. -/
theorem fpPoly_eq_iff_of_length_eq {u v : List K} (hlen : u.length = v.length) :
    fpPoly u = fpPoly v ↔ u = v := by
  constructor
  · intro h
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons a u' ih =>
      cases v with
      | nil => simp at hlen
      | cons b v' =>
        have h0 : a = b := by
          have := congrArg (fun p => p.eval 0) h
          simpa [fpPoly] using this
        subst h0
        have htail : fpPoly u' * X = fpPoly v' * X := by
          have : fpPoly u' * X + C a = fpPoly v' * X + C a := h
          exact add_right_cancel this
        have hu' : fpPoly u' = fpPoly v' := mul_right_cancel₀ X_ne_zero htail
        congr 1
        exact ih (by simpa using hlen) hu'
  · rintro rfl; rfl

/-- **Balanced-Multiset Table-Inclusion Lemma:**
Suppose `items` is `Balanced` over `Fp5Model`, every entry whose fingerprint equals `fpPoly t`
has multiplicity either `+1` (a query) or belongs to a supply entry with `t ∈ Table`, and there
are `q` positive query entries matching `fpPoly t` with `0 < q < Goldilocks.order`.
Then `t ∈ Table`! -/
theorem balanced_mem_of_positive_query {items : List (Fp5Model × List Fp5Model)}
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced items) {t : List Fp5Model}
    {Table : Set (List Fp5Model)}
    (hsupp : ∀ it ∈ items, fpPoly it.2 = fpPoly t → it.1 = 1 ∨ t ∈ Table)
    (hq_pos : 0 < (items.filter fun it => decide (fpPoly it.2 = fpPoly t)).length)
    (hq_lt : (items.filter fun it => decide (fpPoly it.2 = fpPoly t)).length < Goldilocks.order) :
    t ∈ Table := by
  classical
  by_contra hnot
  set fl := items.filter fun it => decide (fpPoly it.2 = fpPoly t)
  have hall1 : ∀ it ∈ fl, it.1 = 1 := by
    intro it hit
    rw [List.mem_filter, decide_eq_true_eq] at hit
    rcases hsupp it hit.1 hit.2 with h1 | hmem
    · exact h1
    · exact absurd hmem hnot
  have hsum_eq : (fl.map Prod.fst).sum = ((fl.length : Nat) : Fp5Model) := by
    have hmap : fl.map Prod.fst = List.replicate fl.length (1 : Fp5Model) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi : i < fl.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_replicate]
        exact hall1 (fl[i]'hi) (List.getElem_mem hi)
    rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
  have h0 : (fl.map Prod.fst).sum = 0 := by
    have hbal_t := hbal (fpPoly t)
    have hfl_eq : fl = items.filter (fun it =>
        @decide (fpPoly it.2 = fpPoly t) (Classical.propDecidable _)) := by
      refine List.filter_congr fun it _ => ?_
      by_cases heq : fpPoly it.2 = fpPoly t <;> simp [heq]
    have hbal_eq : (items.filter (fun it =>
        @decide (fpPoly it.2 = fpPoly t) (Classical.propDecidable _))).map Prod.fst =
        (items.filter (fun it => decide (fpPoly it.2 = fpPoly t))).map Prod.fst := by
      congr 1
      refine List.filter_congr fun it _ => ?_
      by_cases heq : fpPoly it.2 = fpPoly t <;> simp [heq]
    rw [hfl_eq]
    convert hbal_t using 3
    refine List.filter_congr fun it _ => ?_
    by_cases heq : fpPoly it.2 = fpPoly t <;> simp [heq]
  rw [hsum_eq] at h0
  have hc0 : ((fl.length : Nat) : GoldilocksField) = 0 := by
    have hnat : ((fl.length : Nat) : Fp5Model) = Fp5Model.embed ((fl.length : Nat) : GoldilocksField) := by
      exact (map_natCast Fp5Model.embedHom fl.length).symm
    rw [hnat] at h0
    exact congrArg Fp5Model.c0 h0
  have hval := congrArg ZMod.val hc0
  rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_zero] at hval
  omega

end GkrLogUp

/-- **Helium QC P2-1 `CoreChipAir` v2 Global Selector Partition (`coreGlobalSelector_partition`):**
Whenever all 5 `coreGlobalSelectorResiduals w` vanish over `Goldilocks`:
1. Dead/unauthenticated `s_E` (`W[3][18]`) is identically pinned to `0`,
2. `selT w = selTCore w`, and
3. `(selG w, selBInit w, selBFin w, selTCore w)` is an exact 4-way one-hot partition! -/
theorem coreGlobalSelector_partition (w : MacroRow Goldilocks)
    (h : ∀ r ∈ coreGlobalSelectorResiduals w, r = Goldilocks.zero) :
    let sG := selG w
    let sBI := selBInit w
    let sBF := selBFin w
    let sTC := selTCore w
    selE w = 0 ∧ selT w = sTC ∧
    ((sG = 1 ∧ sBI = 0 ∧ sBF = 0 ∧ sTC = 0) ∨
     (sG = 0 ∧ sBI = 1 ∧ sBF = 0 ∧ sTC = 0) ∨
     (sG = 0 ∧ sBI = 0 ∧ sBF = 1 ∧ sTC = 0) ∨
     (sG = 0 ∧ sBI = 0 ∧ sBF = 0 ∧ sTC = 1)) := by
  have h1 : selG w * (selG w - 1) = Goldilocks.zero := h _ (by simp [coreGlobalSelectorResiduals])
  have h2 : selBInit w * (selBInit w - 1) = Goldilocks.zero := h _ (by simp [coreGlobalSelectorResiduals])
  have hE0 : selE w = Goldilocks.zero := h _ (by simp [coreGlobalSelectorResiduals, selE])
  have h4 : selBFin w * (selBFin w - 1) = Goldilocks.zero := h _ (by simp [coreGlobalSelectorResiduals])
  have h5 : (selG w + selBInit w + selBFin w) *
      (selG w + selBInit w + selBFin w - 1) = Goldilocks.zero :=
    h _ (by simp [coreGlobalSelectorResiduals])
  have hTeq : selT w = selTCore w := by
    apply toZMod_injective
    unfold selT selTCore
    rw [hE0]
    simp only [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero, sub_zero]
  have hG5 : ∀ r ∈ globalSelectorResiduals w, r = Goldilocks.zero := by
    intro r hr
    simp only [globalSelectorResiduals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · apply toZMod_injective
      rw [hE0, Goldilocks.toZMod_mul, gl_toZMod_zero, zero_mul]
    · exact h4
    · apply toZMod_injective
      have hz := congrArg Goldilocks.toZMod h5
      rw [hE0]
      simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_one, gl_toZMod_zero, add_zero] at hz ⊢
      exact hz
  have hp := globalSelector_partition w hG5
  refine ⟨hE0, hTeq, ?_⟩
  rcases hp with ⟨hG, hBI, _, hBF, hT⟩ | ⟨hG, hBI, _, hBF, hT⟩ | ⟨_, _, hE1, _, _⟩ |
    ⟨hG, hBI, _, hBF, hT⟩ | ⟨hG, hBI, _, hBF, hT⟩
  · exact Or.inl ⟨hG, hBI, hBF, hTeq ▸ hT⟩
  · exact Or.inr (Or.inl ⟨hG, hBI, hBF, hTeq ▸ hT⟩)
  · exfalso
    have h01 := congrArg Goldilocks.toZMod (hE0.symm.trans hE1)
    simp [gl_toZMod_zero, Goldilocks.toZMod_one] at h01
  · exact Or.inr (Or.inr (Or.inl ⟨hG, hBI, hBF, hTeq ▸ hT⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hG, hBI, hBF, hTeq ▸ hT⟩))

/-! ## 6. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.globalSelector_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms globalSelector_partition

/--
info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.coreGlobalSelector_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreGlobalSelector_partition

/-- info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.ext5ArithChip_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext5ArithChip_row_sound

/-- info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.ext5Inv_gadget_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext5Inv_gadget_sound

/-- info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.quintMul_eq_coordMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quintMul_eq_coordMul

/--
info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.canonGoldilocks_iff_lt_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonGoldilocks_iff_lt_order

/-- info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.gkr_tree_rational_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gkr_tree_rational_sum

/-- info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.gkr4_tree_rational_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gkr4_tree_rational_sum

/--
info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.gkr_logup_schwartz_zippel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gkr_logup_schwartz_zippel_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Ext5AirSound.balanced_mem_of_positive_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_mem_of_positive_query

end Cryptix.CertiWHIR.Exec.Ext5AirSound
