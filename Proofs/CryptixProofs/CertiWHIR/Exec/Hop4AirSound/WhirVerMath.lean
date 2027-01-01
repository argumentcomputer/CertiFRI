import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow

/-!
# `WhirVerAir` Sub-Selector, `s_DagAuth`, `whirVerDMerkle`, & FSM Math Chip Soundness (`fsmMathA`, `fsmMathB`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ### 5.1 Flat 14-Way `s_T` Sub-Selector & `s_E` `inv_mode` Soundness (`§8.2` & `§8.4`) -/

/-- **Flat 14-Way `WhirVerAir` `s_T` Sub-Selector Soundness:**
Whenever `selT w = 1` and all `whirVerSubSelectorResiduals w` vanish over `Goldilocks`,
EITHER all 14 sub-selectors are `0` and `selWhirVerLut w = 1` (`s_Lut` row),
OR there exists a UNIQUE `k0 : Fin 14` with `selWhirVerSub w k0 = 1`, all `j ≠ k0` zero,
and `selWhirVerLut w = 0`. -/
theorem whirVerSubSelector_sound (w : MacroRow Goldilocks) (hsT : selT w = 1)
    (hres : ∀ r ∈ whirVerSubSelectorResiduals w, r = Goldilocks.zero) :
    ((∀ k : Fin 14, selWhirVerSub w k = 0) ∧ selWhirVerLut w = 1) ∨
    (∃ k0 : Fin 14, selWhirVerSub w k0 = 1 ∧
      (∀ j : Fin 14, j ≠ k0 → selWhirVerSub w j = 0) ∧
      selWhirVerLut w = 0) := by
  have hbool : ∀ k : Fin 14, selWhirVerSub w k = 0 ∨ selWhirVerSub w k = 1 := fun k => by
    have h0 : selT w * selWhirVerSub w k * (selWhirVerSub w k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold whirVerSubSelectorResiduals
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsT (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hsumBool : selWhirVerSubSum w = 0 ∨ selWhirVerSubSum w = 1 := by
    have h0 : selT w * selWhirVerSubSum w * (selWhirVerSubSum w - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold whirVerSubSelectorResiduals
      exact List.mem_append_right _ List.mem_cons_self
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsT (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hsum_eq : ((List.finRange 14).map (selWhirVerSub w)).sum = selWhirVerSubSum w := by
    rw [gl_sum_fin14]; rfl
  rcases hsumBool with h0 | h1
  · left
    refine ⟨gl_bool_sum_zero (by decide) (selWhirVerSub w) hbool (hsum_eq.trans h0), ?_⟩
    unfold selWhirVerLut; rw [h0]
    apply toZMod_injective; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero]
  · right
    obtain ⟨k0, hk0, hrest⟩ := gl_oneHot_unique (by decide) (selWhirVerSub w) hbool (hsum_eq.trans h1)
    refine ⟨k0, hk0, hrest, ?_⟩
    unfold selWhirVerLut; rw [h1]
    apply toZMod_injective; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_self]

/-- **`WhirVerAir` `s_E = 1` (`Ext5ArithChip` + `inv_mode`) Soundness (`§8.4`):**
Whenever `selE w = 1` and all `ext5DagResiduals w` vanish over `Goldilocks`:
1. All 3 banks execute exact `GoldilocksExt5` FMA (`out_k = a_k * b_k + d_k`).
2. `inv_mode = ext5InvMode w ∈ {0, 1}`.
3. When `inv_mode = 1`, Bank 0 forces `d_0 = 0`, `out_0 = 1`, and **`a_0 * b_0 = 1`** (`a_0 ≠ 0`)! -/
theorem ext5DagResiduals_sound (w : MacroRow Goldilocks) (hsE : selE w = 1)
    (hres : ∀ r ∈ ext5DagResiduals w, r = Goldilocks.zero) :
    (∀ k : Fin 3, ext5OfCoords (ext5Out w k) =
      ext5OfCoords (ext5A w k) * ext5OfCoords (ext5B w k) + ext5OfCoords (ext5D w k)) ∧
    (ext5InvMode w = 0 ∨ ext5InvMode w = 1) ∧
    (ext5InvMode w = 1 →
      ext5OfCoords (ext5D w 0) = GoldilocksExt5.zero ∧
      ext5OfCoords (ext5Out w 0) = GoldilocksExt5.one ∧
      ext5OfCoords (ext5A w 0) * ext5OfCoords (ext5B w 0) = GoldilocksExt5.one) := by
  have hfma : ∀ k : Fin 3, ext5OfCoords (ext5Out w k) =
      ext5OfCoords (ext5A w k) * ext5OfCoords (ext5B w k) + ext5OfCoords (ext5D w k) := fun k => by
    apply ext5Fma_refines_mul_add
    intro r hr
    rw [← hsE] at hr
    refine hres r ?_
    unfold ext5DagResiduals
    fin_cases k
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have hinvBool : ext5InvMode w = 0 ∨ ext5InvMode w = 1 := by
    have h0 : selE w * ext5InvMode w * (ext5InvMode w - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold ext5DagResiduals
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsE (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  refine ⟨hfma, hinvBool, fun hinv1 => ?_⟩
  have hPair : ∀ r : Fin 5,
      ext5D w 0 r = Goldilocks.zero ∧
      ext5Out w 0 r = (if r.val == 0 then (1 : Goldilocks) else (0 : Goldilocks)) := fun r => by
    have hD : selE w * ext5InvMode w * ext5D w 0 r = Goldilocks.zero := by
      refine hres _ ?_
      unfold ext5DagResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_self⟩)
    have hO : selE w * ext5InvMode w *
        (ext5Out w 0 r - if r.val == 0 then (1 : Goldilocks) else (0 : Goldilocks)) = Goldilocks.zero := by
      refine hres _ ?_
      unfold ext5DagResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have h1 : selE w * ext5InvMode w = 1 := by
      rw [hsE, hinv1]; apply toZMod_injective; simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one]
    exact ⟨gl_mul_eq_zero_of_one h1 hD, gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 hO)⟩
  have hd0 : ext5OfCoords (ext5D w 0) = GoldilocksExt5.zero := by
    unfold ext5OfCoords GoldilocksExt5.zero
    rw [(hPair 0).1, (hPair 1).1, (hPair 2).1, (hPair 3).1, (hPair 4).1]
  have ho0 : ext5OfCoords (ext5Out w 0) = GoldilocksExt5.one := by
    unfold ext5OfCoords GoldilocksExt5.one
    rw [(hPair 0).2, (hPair 1).2, (hPair 2).2, (hPair 3).2, (hPair 4).2]; rfl
  have hmul1 : ext5OfCoords (ext5A w 0) * ext5OfCoords (ext5B w 0) = GoldilocksExt5.one := by
    have h0 := hfma 0
    rw [ho0, hd0] at h0
    apply toModel_injective
    have hm := congrArg GoldilocksExt5.toModel h0
    rw [GoldilocksExt5.toModel_add, ext5_toModel_zero, add_zero] at hm
    exact hm.symm
  exact ⟨hd0, ho0, hmul1⟩

/-! ### 5.2 `s_DagAuth` Domain Separation & Canonical `< p` Const Soundness (`§8.4`) -/

/-- **`s_DagAuth` Row Soundness (`§8.4`):**
Whenever `selDagAuth w = 1`, all `sDagAuthResiduals w` vanish, all 16 payload bytes `b[0..15]`
and index bytes `ib0, ib1` are valid bytes `< 256` (from `TAG_XOR`), `dag_blk < 2^13`, and
`(is_const = 0 → b[15] < 128)` (from leaf 13 `TAG_XOR(b[15], 128, b[15] + 128)`):
1. `dag_idx = ib0 + 256 * ib1 = 8 * dag_blk + slot` with `slot < 8`.
2. `is_const ∈ {0, 1}` is strictly domain-separated inside the hashed byte `b[15]` (`< 128` vs `255`!):
   - `is_const = 0` → `mult_c = 0 ∧ b[15] < 128` (zero forged consts on op rows!),
   - `is_const = 1` → `b[15] = 255` AND `c_val = lo32(b[0..7]) + 2^32 * hi32(b[0..7]) < Goldilocks.order`
     (canonical `< p`, zero field wraparound!). -/
theorem sDagAuth_row_sound (w : MacroRow Goldilocks) (hsDag : selDagAuth w = 1)
    (hres : ∀ r ∈ sDagAuthResiduals w, r = Goldilocks.zero)
    (ib0 ib1 blk : Nat) (hib0 : ib0 < 256) (hib1 : ib1 < 256) (hblk : blk < 2 ^ 13)
    (hwIb0 : w 0 1 = Goldilocks.ofNat ib0) (hwIb1 : w 0 2 = Goldilocks.ofNat ib1)
    (hwBlk : w 0 4 = Goldilocks.ofNat blk)
    (bv : Fin 16 → Nat) (hbv_lt : ∀ k : Fin 16, bv k < 256)
    (hwB : ∀ k : Fin 16, w 1 ⟨k.val, by omega⟩ = Goldilocks.ofNat (bv k))
    (hb15_op : w 0 9 = 0 → bv 15 < 128) :
    let dagIdx := ib0 + 256 * ib1
    let cLo := bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3
    let cHi := bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7
    let cVal := cLo + 2 ^ 32 * cHi
    w 0 0 = Goldilocks.ofNat dagIdx ∧
    (∃ slot : Nat, slot < 8 ∧ w 0 5 = Goldilocks.ofNat slot ∧ dagIdx = 8 * blk + slot) ∧
    (w 0 9 = 0 ∨ w 0 9 = 1) ∧
    (w 0 9 = 0 → w 0 10 = 0 ∧ bv 15 < 128) ∧
    (w 0 9 = 1 → bv 15 = 255 ∧ cVal < Goldilocks.order) := by
  have hmem : ∀ (i : Nat) (hi : i < 11), ((sDagAuthResiduals w)[i]'(by simp [sDagAuthResiduals]; omega)) = Goldilocks.zero :=
    fun i hi => hres _ (List.getElem_mem (by simp [sDagAuthResiduals]; omega))
  have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 0 (by decide)))
  have h1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 1 (by decide)))
  have h2 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 2 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h3 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 3 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h4 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 4 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h5 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 5 (by decide)))
  have h6 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod (hmem 6 (by decide))
    simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have h7 : ((1 : Goldilocks) - w 0 9) * w 0 10 = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hmem 7 (by decide))
      simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz))
  have h8 : w 0 9 * (w 1 15 - fieldOfNat 255) = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hmem 8 (by decide))
      simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz))
  have h9 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDag (hmem 9 (by decide)))
  have h10 : lo32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) * (w 0 9 - w 0 12) = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDag (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hmem 10 (by decide))
      simpa [sDagAuthResiduals, Goldilocks.toZMod_mul, mul_assoc] using hz))
  have hwIdx : w 0 0 = Goldilocks.ofNat (ib0 + 256 * ib1) := by
    apply toZMod_injective
    rw [h0, hwIb0, hwIb1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hbitNat : ∀ x : Goldilocks, x = 0 ∨ x = 1 → ∃ b : Nat, b < 2 ∧ x = Goldilocks.ofNat b := by
    intro x hx; rcases hx with rfl | rfl
    · exact ⟨0, by decide, toZMod_injective (by rw [Goldilocks.toZMod_zero, toZMod_ofNat, Nat.cast_zero])⟩
    · exact ⟨1, by decide, toZMod_injective (by rw [Goldilocks.toZMod_one, toZMod_ofNat, Nat.cast_one])⟩
  obtain ⟨b0, hb0, hwb0⟩ := hbitNat _ h2
  obtain ⟨b1, hb1, hwb1⟩ := hbitNat _ h3
  obtain ⟨b2, hb2, hwb2⟩ := hbitNat _ h4
  have hwSlot : w 0 5 = Goldilocks.ofNat (b0 + 2 * b1 + 4 * b2) := by
    apply toZMod_injective
    rw [h5, hwb0, hwb1, hwb2]
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
    push_cast; ring
  have hord65 : 65536 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hidxDecomp : ib0 + 256 * ib1 = 8 * blk + (b0 + 2 * b1 + 4 * b2) := by
    apply gl_ofNat_inj_of_lt (by omega) (by omega)
    rw [← hwIdx]
    apply toZMod_injective
    rw [h1, hwBlk, hwSlot]
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
    push_cast; ring
  refine ⟨hwIdx, ⟨b0 + 2 * b1 + 4 * b2, by omega, hwSlot, hidxDecomp⟩, h6, ?_, ?_⟩
  · intro hc0
    refine ⟨?_, hb15_op hc0⟩
    rw [hc0] at h7
    have h1m0 : (1 : Goldilocks) - 0 = 1 :=
      toZMod_injective (by rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero])
    exact gl_mul_eq_zero_of_one h1m0 h7
  · intro hc1
    have hb15_eq : bv 15 = 255 := by
      have h15 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hc1 h8)
      have h255 : (fieldOfNat 255 : Goldilocks) = Goldilocks.ofNat 255 :=
        toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
      have hw15 := hwB 15
      exact gl_ofNat_inj_of_lt (by have := hbv_lt 15; omega) (by omega) (hw15.symm.trans (h15.trans h255))
    refine ⟨hb15_eq, ?_⟩
    -- Prove canonical `< Goldilocks.order = 2^64 - 2^32 + 1`:
    -- Either `cHi < 2^32 - 1` (so `cVal < 2^64 - 2^32 < p`) or `cHi = 2^32 - 1` (so `chk = 0`, forcing `cLo = 0` → `cVal = 2^64 - 2^32 < p`)!
    have hcLo_lt : bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3 < 2 ^ 32 := by
      have := hbv_lt 0; have := hbv_lt 1; have := hbv_lt 2; have := hbv_lt 3; omega
    have hcHi_lt : bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7 < 2 ^ 32 := by
      have := hbv_lt 4; have := hbv_lt 5; have := hbv_lt 6; have := hbv_lt 7; omega
    have hB0 : w 1 ⟨(0 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 0) := hwB 0
    have hB1 : w 1 ⟨(1 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 1) := hwB 1
    have hB2 : w 1 ⟨(2 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 2) := hwB 2
    have hB3 : w 1 ⟨(3 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 3) := hwB 3
    have hB4 : w 1 ⟨(4 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 4) := hwB 4
    have hB5 : w 1 ⟨(5 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 5) := hwB 5
    have hB6 : w 1 ⟨(6 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 6) := hwB 6
    have hB7 : w 1 ⟨(7 : Fin 8).val, by omega⟩ = Goldilocks.ofNat (bv 7) := hwB 7
    have hlo_gl : lo32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) =
        Goldilocks.ofNat (bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3) := by
      unfold lo32; dsimp only; rw [hB0, hB1, hB2, hB3]
      apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
      push_cast; ring
    have hhi_gl : hi32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) =
        Goldilocks.ofNat (bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7) := by
      unfold hi32; dsimp only; rw [hB4, hB5, hB6, hB7]
      apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
      push_cast; ring
    by_cases hmax : bv 4 + 256 * bv 5 + 65536 * bv 6 + 16777216 * bv 7 = 0xFFFFFFFF
    · have hchk0 : w 0 12 = 0 := by
        apply toZMod_injective
        rw [← h9, hhi_gl, hmax, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          toZMod_fieldOfNat, toZMod_ofNat, Goldilocks.toZMod_zero, sub_self, zero_mul]
      have hlo0 : lo32 (fun k : Fin 8 => w 1 ⟨k.val, by omega⟩) = 0 := by
        rw [hc1, hchk0] at h10
        have h1m0 : (1 : Goldilocks) - 0 = 1 :=
          toZMod_injective (by rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero])
        rw [h1m0] at h10
        apply toZMod_injective
        have hz := congrArg Goldilocks.toZMod h10
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero, mul_one] at hz
        exact hz.trans Goldilocks.toZMod_zero.symm
      have hlo_nat0 : bv 0 + 256 * bv 1 + 65536 * bv 2 + 16777216 * bv 3 = 0 := by
        have hp32 : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; omega
        apply gl_ofNat_inj_of_lt (by omega) (by omega)
        rw [← hlo_gl, hlo0]
        apply toZMod_injective; rw [Goldilocks.toZMod_zero, toZMod_ofNat, Nat.cast_zero]
      unfold Goldilocks.order; omega
    · unfold Goldilocks.order; omega

/-! ### 5.3 Exact Algebraic Soundness of ALL 4 `WhirVerAir` FSM Chips (`op = 0..38`) & `whirVerDMerkle` -/

/-- **`WhirVerAir` `d_merkle` (`W[3][12] = 1`) Mode Soundness:**
`m1 ∈ {0, 1}`, `m2 ∈ {0, 1}`, and `m1 * m2 = 0`, so `(m1, m2)` selects a unique mode
`m1 + 2 * m2 ∈ {0 (both internal), 1 (right sib), 2 (left sib)}`! -/
theorem whirVerDMerkleResiduals_sound (w : MacroRow Goldilocks)
    (hsDm : selT w * selWhirVerSub w ⟨10, by decide⟩ = 1)
    (hres : ∀ r ∈ whirVerDMerkleResiduals w, r = Goldilocks.zero) :
    (w 2 3 = 0 ∧ w 2 5 = 0) ∨ (w 2 3 = 1 ∧ w 2 5 = 0) ∨ (w 2 3 = 0 ∧ w 2 5 = 1) := by
  have h0 : selT w * selWhirVerSub w ⟨10, by decide⟩ * w 2 3 * (w 2 3 - 1) = Goldilocks.zero :=
    hres _ (by simp [whirVerDMerkleResiduals])
  have h1 : selT w * selWhirVerSub w ⟨10, by decide⟩ * w 2 5 * (w 2 5 - 1) = Goldilocks.zero :=
    hres _ (by simp [whirVerDMerkleResiduals])
  have h2 : selT w * selWhirVerSub w ⟨10, by decide⟩ * w 2 3 * w 2 5 = Goldilocks.zero :=
    hres _ (by simp [whirVerDMerkleResiduals])
  have hb1 : w 2 3 = 0 ∨ w 2 3 = 1 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDm (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hb2 : w 2 5 = 0 ∨ w 2 5 = 1 := gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDm (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod h1; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  rcases hb1 with h10 | h11 <;> rcases hb2 with h20 | h21
  · exact Or.inl ⟨h10, h20⟩
  · exact Or.inr (Or.inr ⟨h10, h21⟩)
  · exact Or.inr (Or.inl ⟨h11, h20⟩)
  · exfalso
    have hz := congrArg Goldilocks.toZMod h2
    rw [hsDm, h11, h21] at hz
    simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero] at hz

/-- **`s_FsmMathA` (`W[3][2] = 1`, `op = 0..6`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmMathA` row directly to `fsmStep` for `opMLoadE`, `opMLoadY`,
`opMStoreE`, `opMLoadA0`, `opMLinMem`, `opMStoreImm`, and `opMRegLin` (`addr = p0 + p1 * a0`)! -/
theorem fsmMathA_row_sound (w : MacroRow Goldilocks) (hsMa : selFsmMathA w = 1)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hres : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (1 - w 1 2 = 1) →
      (w 1 18 + w 1 19 * w 1 5).toNat < memSize ∧
      mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (tape : FsmTape) :
    ∃ op : Nat, op < 7 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let fo : GoldilocksExt5 := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      ∃ sNext : FsmState,
        fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
        sNext.step = step + 1 ∧ sNext.st = nxt ∧
        w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat nxt ∧
        w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
        (sNext.e = if op = 1 ∨ op = 3 ∨ op = 5 ∨ op = 6 then eCur else fo) ∧
        (sNext.y = if op = 1 then fo else yCur) ∧
        ((op = 2 ∨ op = 5) →
          w 2 16 + w 2 19 = 1 ∧
          sNext.mem = fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then fo else mem a) ∧
        ((op ≠ 2 ∧ op ≠ 5) → w 2 16 + w 2 19 = 0 ∧ sNext.mem = mem) := by
  have _ := hwSt
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 2 19 | _ => w 1 2
  have hohBool : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmMathA w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMa (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hHdr : ∀ (i : Nat) (hi : i < 10),
      let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
      let opVal := oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3 +
        fieldOfNat 4 * oh 4 + fieldOfNat 5 * oh 5 + fieldOfNat 6 * oh 6
      let memEn := (1 : Goldilocks) - oh 6
      let keepA0 := oh 0 + oh 1 + oh 2 + oh 4 + oh 5
      ([ selFsmMathA w * (ohSum - 1),
         selFsmMathA w * (w 1 17 - opVal),
         selFsmMathA w * (w 1 7 - (w 1 0 + 1)),
         selFsmMathA w * (w 1 8 - w 3 1),
         selFsmMathA w * (w 1 10 - w 1 3),
         selFsmMathA w * (w 1 11 - w 1 4),
         selFsmMathA w * (w 1 13 - w 1 6),
         selFsmMathA w * memEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmMathA w * keepA0 * (w 1 12 - w 1 5),
         selFsmMathA w * oh 3 * (w 1 12 - w 0 5) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMathAResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.getElem_mem hi))))
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 7, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 17 = Goldilocks.ofNat kOp.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 1 (by decide)))
    rw [h0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]
    fin_cases kOp <;> decide
  have hstepN : w 1 7 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 2 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstN : w 1 8 = Goldilocks.ofNat nxt :=
    (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 3 (by decide)))).trans hwNxt
  have hidxN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 4 (by decide)))
  have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 5 (by decide)))
  have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hHdr 6 (by decide)))
  have hFmaEq := ext5Fma_refines_mul_add _ _ _ _ hFma
  have hWire : ∀ (k : Fin 5) (i : Nat) (hi : i < 6),
      let faZero := oh 0 + oh 1 + oh 2 + oh 3 + oh 5
      let fdE := oh 2 + oh 4
      let fdFb := oh 0 + oh 1
      let p2K : Goldilocks := if k.val == 0 then w 3 0 else 0
      ([ selFsmMathA w * faZero * w 0 ⟨k.val, by omega⟩,
         selFsmMathA w * oh 4 * (w 0 ⟨k.val, by omega⟩ - p2K),
         selFsmMathA w * fdFb * (w 0 ⟨10 + k.val, by omega⟩ - w 0 ⟨5 + k.val, by omega⟩),
         selFsmMathA w * fdE * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMathA w * oh 3 * w 0 ⟨10 + k.val, by omega⟩,
         selFsmMathA w * oh 5 * (w 0 ⟨10 + k.val, by omega⟩ - p2K) ][i]'hi) = Goldilocks.zero := fun k i hi => by
    refine hres _ ?_
    unfold fsmMathAResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.getElem_mem hi⟩)))
  have haddr_eq : (w 1 18).add ((w 1 19).mul (w 1 5)) = w 1 18 + w 1 19 * w 1 5 := rfl
  refine ⟨kOp.val, kOp.isLt, hwOp, ?_⟩
  have hmem_en_of : kOp.val < 6 → (1 : Goldilocks) - oh 6 = 1 := fun hlt => by
    have h60 : oh 6 = 0 := hkOp0 6 (fun h => by subst h; omega)
    rw [h60]; apply toZMod_injective; rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero]
  have ha0Keep_of : (kOp.val = 0 ∨ kOp.val = 1 ∨ kOp.val = 2 ∨ kOp.val = 4 ∨ kOp.val = 5) →
      w 1 12 = w 1 5 := fun hmem => by
    have hs : selFsmMathA w * (oh 0 + oh 1 + oh 2 + oh 4 + oh 5) = 1 := by
      rw [hsMa, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 4, hoh_ev 5]
      fin_cases kOp <;> simp at hmem ⊢ <;> decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 8 (by decide)))
  have hfaZero_of : (kOp.val = 0 ∨ kOp.val = 1 ∨ kOp.val = 2 ∨ kOp.val = 3 ∨ kOp.val = 5) →
      ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = GoldilocksExt5.zero := fun hmem => by
    have hs : selFsmMathA w * (oh 0 + oh 1 + oh 2 + oh 3 + oh 5) = 1 := by
      rw [hsMa, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 5]
      fin_cases kOp <;> simp at hmem ⊢ <;> decide
    have hc : ∀ k : Fin 5, w 0 ⟨k.val, by omega⟩ = 0 := fun k => gl_mul_eq_zero_of_one hs (hWire k 0 (by decide))
    unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
  have hfdFb_of : kOp.val < 2 →
      ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) := fun hlt => by
    have hs : selFsmMathA w * (oh 0 + oh 1) = 1 := by
      rw [hsMa, hoh_ev 0, hoh_ev 1]; fin_cases kOp <;> simp at hlt ⊢ <;> decide
    have hc : ∀ k : Fin 5, w 0 ⟨10 + k.val, by omega⟩ = w 0 ⟨5 + k.val, by omega⟩ :=
      fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hWire k 2 (by decide)))
    unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
  have hfdE_of : (kOp.val = 2 ∨ kOp.val = 4) →
      ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := fun hc_ => by
    have hs : selFsmMathA w * (oh 2 + oh 4) = 1 := by
      rw [hsMa, hoh_ev 2, hoh_ev 4]; fin_cases kOp <;> simp at hc_ ⊢ <;> decide
    have hc : ∀ k : Fin 5, w 0 ⟨10 + k.val, by omega⟩ = w 2 ⟨k.val, by omega⟩ :=
      fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hWire k 3 (by decide)))
    unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
  have hwr0_of : kOp.val ≠ 2 → kOp.val ≠ 5 → w 2 16 + w 2 19 = 0 := fun h2 h5 => by
    change oh 2 + oh 5 = 0
    rw [hkOp0 2 (fun h => h2 (congrArg Fin.val h).symm), hkOp0 5 (fun h => h5 (congrArg Fin.val h).symm)]
    decide
  fin_cases kOp
  · -- `op = 0`: `OP_M_LOAD_E`
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        mem (w 1 18 + w 1 19 * w 1 5).toNat := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfdFb_of (by decide)] at hf
      rw [hMemEq]; apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := mem (w 1 18 + w 1 19 * w 1 5).toNat, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp only [show ¬(0 = 1 ∨ 0 = 3 ∨ 0 = 5 ∨ 0 = 6) from by decide, ↓reduceIte]; exact hfoEq.symm,
      by simp, fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, beq_self_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 1`: `OP_M_LOAD_Y`
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        mem (w 1 18 + w 1 19 * w 1 5).toNat := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfdFb_of (by decide)] at hf
      rw [hMemEq]; apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := mem (w 1 18 + w 1 19 * w 1 5).toNat, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp, by simp only [↓reduceIte]; exact hfoEq.symm,
      fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, beq_self_eq_true,
      show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 2`: `OP_M_STORE_E`
    have ⟨hAddrLt, _⟩ := hMemOk (hmem_en_of (by decide))
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfdE_of (Or.inl rfl)] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    have hwr1 : w 2 16 + w 2 19 = 1 := by change oh 2 + oh 5 = 1; rw [hoh_ev 2, hoh_ev 5]; decide
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
              mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ else mem a },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp only [show ¬(2 = 1 ∨ 2 = 3 ∨ 2 = 5 ∨ 2 = 6) from by decide, ↓reduceIte]; exact hfoEq.symm,
      by simp, fun _ => ⟨hwr1, by rw [hfoEq]⟩, fun h => absurd rfl h.1⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, beq_self_eq_true,
      show ((2 : Nat) == 0) = false from rfl, show ((2 : Nat) == 1) = false from rfl,
      Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 3`: `OP_M_LOAD_A0`
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hs3 : selFsmMathA w * oh 3 = 1 := by rw [hsMa, hoh_ev 3]; exact gl_mul_one_one
    have ha0N : w 1 12 = (mem (w 1 18 + w 1 19 * w 1 5).toNat).c0 := by
      rw [hMemEq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hHdr 9 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4,
              a0 := (mem (w 1 18 + w 1 19 * w 1 5).toNat).c0, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
      by simp, by simp, fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      beq_self_eq_true, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
      show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 4`: `OP_M_LIN_MEM` (`E' = E + p2 * MEM[addr]`)
    have ⟨hAddrLt, hMemEq⟩ := hMemOk (hmem_en_of (by decide))
    have hs4 : selFsmMathA w * oh 4 = 1 := by rw [hsMa, hoh_ev 4]; exact gl_mul_one_one
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = GoldilocksExt5.embed (w 3 0) := by
      have hc : ∀ k : Fin 5, w 0 ⟨k.val, by omega⟩ = if k.val == 0 then w 3 0 else 0 :=
        fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 1 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only
      rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.add ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
          ((GoldilocksExt5.embed (w 3 0)).mul (mem (w 1 18 + w 1 19 * w 1 5).toNat)) := by
      have hf := hFmaEq; rw [hfa, hfdE_of (Or.inr rfl)] at hf; rw [hMemEq]
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, add_comm] at hm
      simpa [ext5_toModel_add, ext5_toModel_mul, ext5OfCoords] using hm
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp, by simp, fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, beq_self_eq_true, show ((4 : Nat) == 0) = false from rfl,
      show ((4 : Nat) == 1) = false from rfl, show ((4 : Nat) == 2) = false from rfl,
      show ((4 : Nat) == 3) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt, ← hfoEq]
  · -- `op = 5`: `OP_M_STORE_IMM` (`MEM[addr] = [p2, 0..0]`, `E' = E`)
    have ⟨hAddrLt, _⟩ := hMemOk (hmem_en_of (by decide))
    have hs5 : selFsmMathA w * oh 5 = 1 := by rw [hsMa, hoh_ev 5]; exact gl_mul_one_one
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.embed (w 3 0) := by
      have hc : ∀ k : Fin 5, w 0 ⟨10 + k.val, by omega⟩ = if k.val == 0 then w 3 0 else 0 :=
        fun k => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hWire k 5 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only
      rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.embed (w 3 0) := by
      have hf := hFmaEq; rw [hfaZero_of (by decide), hfd] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5OfCoords] using hm
    have hwr1 : w 2 16 + w 2 19 = 1 := by change oh 2 + oh 5 = 1; rw [hoh_ev 2, hoh_ev 5]; decide
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
              mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then GoldilocksExt5.embed (w 3 0) else mem a },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N,
      by simp, by simp, fun _ => ⟨hwr1, by rw [hfoEq]⟩, fun h => absurd rfl h.2⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, beq_self_eq_true, show ((5 : Nat) == 0) = false from rfl,
      show ((5 : Nat) == 1) = false from rfl, show ((5 : Nat) == 2) = false from rfl,
      show ((5 : Nat) == 3) = false from rfl, show ((5 : Nat) == 4) = false from rfl,
      Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
  · -- `op = 6`: `OP_M_REG_LIN`
    have hs6 : selFsmMathA w * oh 6 = 1 := by rw [hsMa, hoh_ev 6]; exact gl_mul_one_one
    let roh : Fin 4 → Goldilocks := fun k =>
      match k.val with | 0 => w 0 1 | 1 => w 0 2 | 2 => w 0 3 | _ => w 1 9
    let regs4 : Fin 4 → Goldilocks := fun k =>
      match k.val with | 0 => w 1 3 | 1 => w 1 4 | 2 => w 1 5 | _ => w 1 6
    have hrohBool : ∀ k : Fin 4, roh k = 0 ∨ roh k = 1 := fun k => by
      have h0 : selFsmMathA w * roh k * (roh k - 1) = Goldilocks.zero := by
        refine hres _ ?_
        unfold fsmMathAResiduals
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMa (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hrohSel : ∀ k : Fin 4, selFsmMathA w * roh k * (w 0 5 - regs4 k) = Goldilocks.zero := fun k => by
      refine hres _ ?_
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hTail : ∀ (i : Nat) (hi : i < 9),
        ([ selFsmMathA w * ((roh 0 + roh 1 + roh 2 + roh 3) - oh 6),
           selFsmMathA w * oh 6 * (w 1 18 - (roh 1 + fieldOfNat 2 * roh 2 + fieldOfNat 3 * roh 3)),
           selFsmMathA w * oh 6 * (w 0 0 - w 1 19),
           selFsmMathA w * oh 6 * (w 0 10 - (w 1 5 + w 3 0)),
           selFsmMathA w * oh 6 * w 0 6,
           selFsmMathA w * oh 6 * w 0 7,
           selFsmMathA w * oh 6 * w 0 8,
           selFsmMathA w * oh 6 * w 0 9,
           selFsmMathA w * oh 6 * (w 1 12 - w 0 15) ][i]'hi) = Goldilocks.zero := fun i hi => by
      refine hres _ ?_
      unfold fsmMathAResiduals
      exact List.mem_append_right _ (List.getElem_mem hi)
    have hrSum : ((List.finRange 4).map roh).sum = 1 := by
      rw [gl_sum_fin4]
      exact (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMa (hTail 0 (by decide)))).trans hkOp1
    obtain ⟨kr, hkr1, hkr0⟩ := gl_oneHot_unique (by decide) roh hrohBool hrSum
    have hroh_ev : ∀ k : Fin 4, roh k = if k = kr then 1 else 0 := fun k => by
      by_cases h : k = kr
      · subst h; simp [hkr1]
      · simp [h, hkr0 k h]
    have hp0_eq : w 1 18 = Goldilocks.ofNat kr.val := by
      have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 1 (by decide)))
      rw [h0, hroh_ev 1, hroh_ev 2, hroh_ev 3]; fin_cases kr <;> decide
    have hp0_nat : (w 1 18).toNat = kr.val := by
      rw [hp0_eq]; exact gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)
    have hfb0 : w 0 5 = regs4 kr := by
      have hs : selFsmMathA w * roh kr = 1 := by rw [hsMa, hkr1]; exact gl_mul_one_one
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hrohSel kr))
    have hfa0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 2 (by decide)))
    have hfd0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 3 (by decide)))
    have hfb1 := gl_mul_eq_zero_of_one hs6 (hTail 4 (by decide))
    have hfb2 := gl_mul_eq_zero_of_one hs6 (hTail 5 (by decide))
    have hfb3 := gl_mul_eq_zero_of_one hs6 (hTail 6 (by decide))
    have hfb4 := gl_mul_eq_zero_of_one hs6 (hTail 7 (by decide))
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hTail 8 (by decide)))
    have hfo0_eq : w 0 15 = ((w 1 5).add (w 3 0)).add ((w 1 19).mul (regs4 kr)) := by
      apply toZMod_injective
      have hmc0 := congrArg Fp5Model.c0 (congrArg GoldilocksExt5.toModel hFmaEq)
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul] at hmc0
      change (w 0 15).toZMod =
        (w 0 0).toZMod * (w 0 5).toZMod +
          3 * ((w 0 1).toZMod * (w 0 9).toZMod + (w 0 2).toZMod * (w 0 8).toZMod +
               (w 0 3).toZMod * (w 0 7).toZMod + (w 0 4).toZMod * (w 0 6).toZMod) +
        (w 0 10).toZMod at hmc0
      rw [hfa0, hfb0, hfd0, hfb1, hfb2, hfb3, hfb4, gl_toZMod_zero, Goldilocks.toZMod_add] at hmc0
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul]
      ring_nf at hmc0 ⊢; exact hmc0
    let stN : FsmState :=
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 12, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem }
    refine ⟨stN, ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, rfl, ha1N,
      by simp [stN], by simp [stN], fun h => absurd h (by decide), fun _ => ⟨hwr0_of (by decide) (by decide), rfl⟩⟩
    have ha0_eq : ((w 1 5).add (w 3 0)).add ((w 1 19).mul (regs4 kr)) = w 1 12 := hfo0_eq.symm.trans ha0N.symm
    have hlt4 : ¬ (kr.val ≥ 4) := by omega
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, beq_self_eq_true, show ((6 : Nat) == 0) = false from rfl,
      show ((6 : Nat) == 1) = false from rfl, show ((6 : Nat) == 2) = false from rfl,
      show ((6 : Nat) == 3) = false from rfl, show ((6 : Nat) == 4) = false from rfl,
      show ((6 : Nat) == 5) = false from rfl, Bool.false_eq_true, hp0_nat, hlt4, stN]
    let mkSt (a : Goldilocks) : Option (Sum Bool FsmState) :=
      some (Sum.inr { stN with a0 := a })
    fin_cases kr <;> exact congrArg mkSt ha0_eq

/-- **`s_FsmMathB` (`W[3][4] = 1`, `op = 7..11`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmMathB` row directly to `fsmStep` for `opMHorner` (self-looping
`j ≠ 0` vs exit `j = 0`), `opMFoldPair`, `opMPwTerm` (`addr = p0 + j`, `j' = j + 1, a0' = 0`),
`opMYSq`, and `opMBrEq` (`a0 = p1` vs `(a0 - p1) * inv = 1`). -/
theorem fsmMathB_row_sound (w : MacroRow Goldilocks) (hsMb : selFsmMathB w = 1)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hres : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24)
    (hst_lt : st < Goldilocks.order) (hnxt_lt : nxt < Goldilocks.order)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1) →
      let isHorner := w 2 14 + w 2 15
      let addr := (w 1 18 + (isHorner + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat
      addr < memSize ∧
      mem addr =
        ⟨isHorner * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
         isHorner * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
         isHorner * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
         isHorner * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
         isHorner * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩)
    (tape : FsmTape) :
    ∃ op : Nat, 7 ≤ op ∧ op < 12 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let fo : GoldilocksExt5 := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      ∃ sNext : FsmState,
        fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
        sNext.step = step + 1 ∧ sNext.st < Goldilocks.order ∧
        w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat sNext.st ∧
        w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
        (sNext.e = if op = 10 ∨ op = 11 then eCur else fo) ∧
        (sNext.y = if op = 10 then fo else yCur) ∧
        sNext.mem = mem := by
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 1 2  | _ => w 1 9
  have hohBool : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmMathB w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmMathBResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMb (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hHdr : ∀ (i : Nat) (hi : i < 20),
      let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
      let isHorner := oh 0 + oh 1
      let isBrEq := oh 5 + oh 6
      let opVal := fieldOfNat opMHorner * isHorner + fieldOfNat opMFoldPair * oh 2 +
        fieldOfNat opMPwTerm * oh 3 + fieldOfNat opMYSq * oh 4 + fieldOfNat opMBrEq * isBrEq
      let memEn := isHorner + oh 2 + oh 3
      ([ selFsmMathB w * (ohSum - 1),
         selFsmMathB w * (w 1 17 - opVal),
         selFsmMathB w * (w 1 7 - (w 1 0 + 1)),
         selFsmMathB w * (w 1 10 - w 1 3),
         selFsmMathB w * ((1 : Goldilocks) - oh 3) * (w 1 12 - w 1 5),
         selFsmMathB w * oh 3 * w 1 12,
         selFsmMathB w * (w 1 13 - w 1 6),
         selFsmMathB w * (w 1 4 * w 2 19 - oh 0),
         selFsmMathB w * oh 1 * w 1 4,
         selFsmMathB w * oh 0 * (w 1 8 - w 1 1),
         selFsmMathB w * oh 5 * (w 1 8 - w 3 0),
         selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) * (w 1 8 - w 3 1),
         selFsmMathB w * oh 0 * (w 1 11 - (w 1 4 - 1)),
         selFsmMathB w * oh 1 * w 1 11,
         selFsmMathB w * oh 3 * (w 1 11 - (w 1 4 + 1)),
         selFsmMathB w * ((1 : Goldilocks) - isHorner - oh 3) * (w 1 11 - w 1 4),
         selFsmMathB w * memEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmMathB w * oh 5 * (w 1 5 - w 1 19),
         selFsmMathB w * oh 6 * (w 0 0 - (w 1 5 - w 1 19)),
         selFsmMathB w * oh 6 * (w 0 15 - 1) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMathBResiduals
    exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 7, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hstepN : w 1 7 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 2 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hidxN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 3 (by decide)))
  have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 6 (by decide)))
  have ha0Keep_of : kOp ≠ 3 → w 1 12 = w 1 5 := fun hne => by
    have hs : selFsmMathB w * ((1 : Goldilocks) - oh 3) = 1 := by
      rw [hsMb, hkOp0 3 (Ne.symm hne)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 4 (by decide)))
  have hjKeep_of : kOp ≠ 0 → kOp ≠ 1 → kOp ≠ 3 → w 1 11 = w 1 4 := fun h0 h1 h3 => by
    have hs : selFsmMathB w * ((1 : Goldilocks) - (oh 0 + oh 1) - oh 3) = 1 := by
      rw [hsMb, hkOp0 0 (Ne.symm h0), hkOp0 1 (Ne.symm h1), hkOp0 3 (Ne.symm h3)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 15 (by decide)))
  have hFmaEq := ext5Fma_refines_mul_add _ _ _ _ hFma
  have hWire : ∀ (k : Fin 5) (i : Nat) (hi : i < 13),
      let isHorner := oh 0 + oh 1
      let oneK : Goldilocks := if k.val == 0 then 1 else 0
      ([ selFsmMathB w * isHorner * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMathB w * isHorner * (w 0 ⟨5 + k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 2 * (w 0 ⟨5 + k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 2 * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMathB w * oh 3 * (w 0 ⟨5 + k.val, by omega⟩ - (w 2 ⟨5 + k.val, by omega⟩ - oneK)),
         selFsmMathB w * oh 3 * (w 0 ⟨10 + k.val, by omega⟩ - oneK),
         selFsmMathB w * oh 4 * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 4 * (w 0 ⟨5 + k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMathB w * oh 4 * w 0 ⟨10 + k.val, by omega⟩,
         selFsmMathB w * oh 5 * w 0 ⟨k.val, by omega⟩,
         selFsmMathB w * oh 5 * w 0 ⟨5 + k.val, by omega⟩,
         selFsmMathB w * oh 5 * w 0 ⟨10 + k.val, by omega⟩,
         selFsmMathB w * oh 6 * w 0 ⟨10 + k.val, by omega⟩ ][i]'hi) = Goldilocks.zero := fun k i hi => by
    refine hres _ ?_
    unfold fsmMathBResiduals
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
    by_cases hk : k.val > 0
    · simp only [hk, ↓reduceIte]; exact List.mem_append_left _ (List.getElem_mem hi)
    · simp only [hk, ↓reduceIte]; exact List.getElem_mem hi
  have hWire6hi : ∀ (k : Fin 5), k.val > 0 →
      selFsmMathB w * oh 6 * w 0 ⟨k.val, by omega⟩ = Goldilocks.zero ∧
      selFsmMathB w * oh 6 * w 0 ⟨5 + k.val, by omega⟩ = Goldilocks.zero := fun k hk => by
    constructor
    · refine hres _ ?_; unfold fsmMathBResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
      simp only [hk, ↓reduceIte]; exact List.mem_append_right _ List.mem_cons_self
    · refine hres _ ?_; unfold fsmMathBResiduals
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
      simp only [hk, ↓reduceIte]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hadd_j : (w 1 18).add (w 1 4) = w 1 18 + w 1 4 := rfl
  have hadd_a0 : (w 1 18).add (w 1 5) = w 1 18 + w 1 5 := rfl
  fin_cases kOp
  · -- `kOp = 0`: `OP_M_HORNER` cont (`j ≠ 0`)
    have hwOp : w 1 17 = Goldilocks.ofNat 7 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish1 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh20 : w 2 16 = 0 := hkOp0 2 (by decide)
    have hoh30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 4 := by
      rw [hish1, hoh20, hoh30]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hMemFd : mem (w 1 18 + w 1 4).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hish1, hoh20, hoh30]
      have h10 : ∀ x a b : Goldilocks, 1 * x + 0 * a + 0 * b = x := fun x a b =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsh1 : selFsmMathB w * (oh 0 + oh 1) = 1 := by rw [hsMb, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 1 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩).add
          (mem (w 1 18 + w 1 4).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hj_ne0 : w 1 4 ≠ Goldilocks.zero := by
      have hj1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 7 (by decide)))
      rw [hoh_ev 0] at hj1
      intro hz; rw [hz] at hj1
      exact gl_one_ne_zero (toZMod_injective (by
        have hm := congrArg Goldilocks.toZMod hj1
        simpa [Goldilocks.toZMod_mul, gl_toZMod_zero, Goldilocks.toZMod_one] using hm.symm))
    have hs0 : selFsmMathB w * oh 0 = 1 := by rw [hsMb, hoh_ev 0]; exact gl_mul_one_one
    have hstN : w 1 8 = Goldilocks.ofNat st :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs0 (hHdr 9 (by decide)))).trans hwSt
    have hjN : w 1 11 = (w 1 4).sub Goldilocks.one :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs0 (hHdr 12 (by decide)))
    refine ⟨7, by decide, by decide, hwOp,
      { step := step + 1, st, idx := w 1 3, j := (w 1 4).sub Goldilocks.one, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hst_lt, hstepN, hstN, hidxN, hjN, ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, beq_self_eq_true,
      show ((7 : Nat) == 0) = false from rfl, show ((7 : Nat) == 1) = false from rfl,
      show ((7 : Nat) == 2) = false from rfl, show ((7 : Nat) == 3) = false from rfl,
      show ((7 : Nat) == 4) = false from rfl, show ((7 : Nat) == 5) = false from rfl,
      show ((7 : Nat) == 6) = false from rfl, Bool.false_eq_true, hadd_j, not_le.mpr hAddrLt,
      beq_false_of_ne hj_ne0, ← hfoEq]
  · -- `kOp = 1`: `OP_M_HORNER` done (`j = 0`)
    have hwOp : w 1 17 = Goldilocks.ofNat 7 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish1 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh20 : w 2 16 = 0 := hkOp0 2 (by decide)
    have hoh30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 4 := by
      rw [hish1, hoh20, hoh30]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hMemFd : mem (w 1 18 + w 1 4).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hish1, hoh20, hoh30]
      have h10 : ∀ x a b : Goldilocks, 1 * x + 0 * a + 0 * b = x := fun x a b =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsh1 : selFsmMathB w * (oh 0 + oh 1) = 1 := by rw [hsMb, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsh1 (hWire k 1 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩).add
          (mem (w 1 18 + w 1 4).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hs1 : selFsmMathB w * oh 1 = 1 := by rw [hsMb, hoh_ev 1]; exact gl_mul_one_one
    have hj0 : w 1 4 = Goldilocks.zero := gl_mul_eq_zero_of_one hs1 (hHdr 8 (by decide))
    have hjN0 : w 1 11 = Goldilocks.zero := gl_mul_eq_zero_of_one hs1 (hHdr 13 (by decide))
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨7, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := Goldilocks.zero, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjN0, ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, beq_self_eq_true,
      show ((7 : Nat) == 0) = false from rfl, show ((7 : Nat) == 1) = false from rfl,
      show ((7 : Nat) == 2) = false from rfl, show ((7 : Nat) == 3) = false from rfl,
      show ((7 : Nat) == 4) = false from rfl, show ((7 : Nat) == 5) = false from rfl,
      show ((7 : Nat) == 6) = false from rfl, Bool.false_eq_true]
    rw [hj0] at hAddrLt hfoEq
    rw [hadd_j]
    simp only [hj0, not_le.mpr hAddrLt, ↓reduceIte, ← hfoEq, beq_self_eq_true]
  · -- `kOp = 2`: `OP_M_FOLD_PAIR`
    have hwOp : w 1 17 = Goldilocks.ofNat 8 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish0 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh21 : w 2 16 = 1 := hkOp1
    have hoh30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 5 := by
      rw [hish0, hoh21, hoh30]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hs2 : selFsmMathB w * oh 2 = 1 := by rw [hsMb, hoh_ev 2]; exact gl_mul_one_one
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hWire k 2 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hWire k 3 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfaEq : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) =
        (mem (w 1 18 + w 1 5).toNat).sub ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      rw [hMemEq, hish0, hoh21, hoh30]
      apply toModel_injective; rw [ext5_toModel_sub]
      ext <;> simp [ext5OfCoords, GoldilocksExt5.toModel, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_zero, Goldilocks.toZMod_one]
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (((mem (w 1 18 + w 1 5).toNat).sub ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩).mul
          ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩).add ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hf := hFmaEq; rw [hfaEq, hfb, hfd] at hf; dsimp only [ext5OfCoords] at hf; exact hf
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨8, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, beq_self_eq_true,
      show ((8 : Nat) == 0) = false from rfl, show ((8 : Nat) == 1) = false from rfl,
      show ((8 : Nat) == 2) = false from rfl, show ((8 : Nat) == 3) = false from rfl,
      show ((8 : Nat) == 4) = false from rfl, show ((8 : Nat) == 5) = false from rfl,
      show ((8 : Nat) == 6) = false from rfl, show ((8 : Nat) == 7) = false from rfl,
      Bool.false_eq_true, hadd_a0, not_le.mpr hAddrLt, ← hfoEq]
  · -- `kOp = 3`: `OP_M_PW_TERM` (`addr = p0 + j`, `j' = j + 1`, `a0' = 0`)
    have hwOp : w 1 17 = Goldilocks.ofNat 9 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hmem_one : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 := by
      change oh 0 + oh 1 + oh 2 + oh 3 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem_one
    have hish0 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hoh20 : w 2 16 = 0 := hkOp0 2 (by decide)
    have hoh31 : w 2 17 = 1 := hkOp1
    have hAddrSimp : w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5 = w 1 18 + w 1 4 := by
      rw [hish0, hoh20, hoh31]; apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; ring
    rw [hAddrSimp] at hAddrLt hMemEq
    have hs3 : selFsmMathB w * oh 3 = 1 := by rw [hsMb, hoh_ev 3]; exact gl_mul_one_one
    have hfaEq : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = mem (w 1 18 + w 1 4).toNat := by
      rw [hMemEq, hish0, hoh20, hoh31]
      apply toModel_injective
      ext <;> simp [ext5OfCoords, GoldilocksExt5.toModel, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_zero, Goldilocks.toZMod_one]
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) =
        GoldilocksExt5.sub ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ GoldilocksExt5.one := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hWire k 4 (by decide)))
      have h0 : w 0 5 = w 2 5 - 1 := hc 0
      have h1 : w 0 6 = w 2 6 - 0 := hc 1
      have h2 : w 0 7 = w 2 7 - 0 := hc 2
      have h3 : w 0 8 = w 2 8 - 0 := hc 3
      have h4 : w 0 9 = w 2 9 - 0 := hc 4
      apply toModel_injective; rw [ext5_toModel_sub, ext5_toModel_one]
      ext <;> simp [ext5OfCoords, GoldilocksExt5.toModel, h0, h1, h2, h3, h4,
        Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.one := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hWire k 5 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.one; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        ((mem (w 1 18 + w 1 4).toNat).mul
          (GoldilocksExt5.sub ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ GoldilocksExt5.one)).add GoldilocksExt5.one := by
      have hf := hFmaEq; rw [hfaEq, hfb, hfd] at hf; dsimp only [ext5OfCoords] at hf; exact hf
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    have hjN : w 1 11 = (w 1 4).add Goldilocks.one :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hHdr 14 (by decide)))
    have ha0N0 : w 1 12 = Goldilocks.zero := gl_mul_eq_zero_of_one hs3 (hHdr 5 (by decide))
    refine ⟨9, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := (w 1 4).add Goldilocks.one, a0 := Goldilocks.zero, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjN, ha0N0, ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, beq_self_eq_true,
      show ((9 : Nat) == 0) = false from rfl, show ((9 : Nat) == 1) = false from rfl,
      show ((9 : Nat) == 2) = false from rfl, show ((9 : Nat) == 3) = false from rfl,
      show ((9 : Nat) == 4) = false from rfl, show ((9 : Nat) == 5) = false from rfl,
      show ((9 : Nat) == 6) = false from rfl, show ((9 : Nat) == 7) = false from rfl,
      show ((9 : Nat) == 8) = false from rfl, Bool.false_eq_true, hadd_j, not_le.mpr hAddrLt, ← hfoEq]
  · -- `kOp = 4`: `OP_M_Y_SQ`
    have hwOp : w 1 17 = Goldilocks.ofNat 10 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hs4 : selFsmMathB w * oh 4 = 1 := by rw [hsMb, hoh_ev 4]; exact gl_mul_one_one
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 6 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 7 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hs4 (hWire k 8 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.mul ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hf := hFmaEq; rw [hfa, hfb, hfd] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5_toModel_mul, ext5OfCoords] using hm
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨10, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, beq_self_eq_true,
      show ((10 : Nat) == 0) = false from rfl, show ((10 : Nat) == 1) = false from rfl,
      show ((10 : Nat) == 2) = false from rfl, show ((10 : Nat) == 3) = false from rfl,
      show ((10 : Nat) == 4) = false from rfl, show ((10 : Nat) == 5) = false from rfl,
      show ((10 : Nat) == 6) = false from rfl, show ((10 : Nat) == 7) = false from rfl,
      show ((10 : Nat) == 8) = false from rfl, show ((10 : Nat) == 9) = false from rfl,
      Bool.false_eq_true, ← hfoEq]
  · -- `kOp = 5`: `OP_M_BR_EQ` taken (`a0 == p1`, `st' = p2`)
    have hwOp : w 1 17 = Goldilocks.ofNat 11 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hs5 : selFsmMathB w * oh 5 = 1 := by rw [hsMb, hoh_ev 5]; exact gl_mul_one_one
    have ha0_eq : w 1 5 = w 1 19 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHdr 17 (by decide)))
    have hstN : w 1 8 = Goldilocks.ofNat (w 3 0).toNat := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHdr 10 (by decide)))
      rw [h]; exact (gl_ofNat_toNat _).symm
    refine ⟨11, by decide, by decide, hwOp,
      { step := step + 1, st := (w 3 0).toNat, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, (w 3 0).canonical, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      beq_self_eq_true, show ((11 : Nat) == 0) = false from rfl, show ((11 : Nat) == 1) = false from rfl,
      show ((11 : Nat) == 2) = false from rfl, show ((11 : Nat) == 3) = false from rfl,
      show ((11 : Nat) == 4) = false from rfl, show ((11 : Nat) == 5) = false from rfl,
      show ((11 : Nat) == 6) = false from rfl, show ((11 : Nat) == 7) = false from rfl,
      show ((11 : Nat) == 8) = false from rfl, show ((11 : Nat) == 9) = false from rfl,
      show ((11 : Nat) == 10) = false from rfl, Bool.false_eq_true, ha0_eq]
  · -- `kOp = 6`: `OP_M_BR_EQ` not taken (`(a0 - p1) * fb[0] = 1`, `st' = nxt`)
    have hwOp : w 1 17 = Goldilocks.ofNat 11 := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMb (hHdr 1 (by decide)))
      rw [h, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hs6 : selFsmMathB w * oh 6 = 1 := by rw [hsMb, hoh_ev 6]; exact gl_mul_one_one
    have hfa0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hHdr 18 (by decide)))
    have hfo0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hHdr 19 (by decide)))
    have hfd0 := gl_mul_eq_zero_of_one hs6 (hWire 0 12 (by decide))
    have hfb1 := (hWire6hi 1 (by decide)).2; have hfb2 := (hWire6hi 2 (by decide)).2
    have hfb3 := (hWire6hi 3 (by decide)).2; have hfb4 := (hWire6hi 4 (by decide)).2
    have hfb1' := gl_mul_eq_zero_of_one hs6 hfb1; have hfb2' := gl_mul_eq_zero_of_one hs6 hfb2
    have hfb3' := gl_mul_eq_zero_of_one hs6 hfb3; have hfb4' := gl_mul_eq_zero_of_one hs6 hfb4
    have ha0_ne : w 1 5 ≠ w 1 19 := by
      intro heq
      have hmc0 := congrArg Fp5Model.c0 (congrArg GoldilocksExt5.toModel hFmaEq)
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul] at hmc0
      change (w 0 15).toZMod =
        (w 0 0).toZMod * (w 0 5).toZMod +
          3 * ((w 0 1).toZMod * (w 0 9).toZMod + (w 0 2).toZMod * (w 0 8).toZMod +
               (w 0 3).toZMod * (w 0 7).toZMod + (w 0 4).toZMod * (w 0 6).toZMod) +
        (w 0 10).toZMod at hmc0
      have hfd0'' : w 0 10 = Goldilocks.zero := hfd0
      have hfb1'' : w 0 6 = Goldilocks.zero := hfb1'
      have hfb2'' : w 0 7 = Goldilocks.zero := hfb2'
      have hfb3'' : w 0 8 = Goldilocks.zero := hfb3'
      have hfb4'' : w 0 9 = Goldilocks.zero := hfb4'
      rw [hfo0, hfa0, heq, hfd0'', hfb1'', hfb2'', hfb3'', hfb4'', Goldilocks.toZMod_sub,
        gl_toZMod_zero, Goldilocks.toZMod_one] at hmc0
      have h10 : (1 : ZMod Goldilocks.order) = 0 := by rw [hmc0]; ring
      exact gl_one_ne_zero (toZMod_injective (by rw [Goldilocks.toZMod_one, gl_toZMod_zero]; exact h10))
    have hstEn : selFsmMathB w * ((1 : Goldilocks) - oh 0 - oh 5) = 1 := by
      rw [hsMb, hoh_ev 0, hoh_ev 5]; decide
    have hstN : w 1 8 = Goldilocks.ofNat nxt :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hstEn (hHdr 11 (by decide)))).trans hwNxt
    refine ⟨11, by decide, by decide, hwOp,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN, hstN, hidxN, hjKeep_of (by decide) (by decide) (by decide),
      ha0Keep_of (by decide), ha1N, by simp, by simp, rfl⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      beq_self_eq_true, show ((11 : Nat) == 0) = false from rfl, show ((11 : Nat) == 1) = false from rfl,
      show ((11 : Nat) == 2) = false from rfl, show ((11 : Nat) == 3) = false from rfl,
      show ((11 : Nat) == 4) = false from rfl, show ((11 : Nat) == 5) = false from rfl,
      show ((11 : Nat) == 6) = false from rfl, show ((11 : Nat) == 7) = false from rfl,
      show ((11 : Nat) == 8) = false from rfl, show ((11 : Nat) == 9) = false from rfl,
      show ((11 : Nat) == 10) = false from rfl, Bool.false_eq_true, beq_false_of_ne ha0_ne]

end Cryptix.CertiWHIR.Exec.Hop4AirSound
