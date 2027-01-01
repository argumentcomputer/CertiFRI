import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow

/-!
# `CoreChipAir` v2 Isolation, `DomH0Lut(32)`, & Auxiliary Chip Soundness (`s_Rom`, `s_Mem`, `d_pack`, `d_chain`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ### 3.2 Unconditional `d_pub` Isolation (`#1241`) & `DomH0Lut(32)` Soundness (`#1242`) -/

/-- **Unconditional `d_pub` Statement Isolation (`#1241`, Helium QC P2-4):**
Every `TAG_PUB_IO` index emitted by `d_pub` (`romIoBaseFixed + k` for `k ∈ 0..4`) is strictly
`≥ 0x10000 = 65536`, completely disjoint from ALL statement `TAG_PUB_IO` indices `0..15`
(`innerVk`, `claim`, `hop3Vk`, and bridged `hop4aVk`) — zero cryptographic assumptions on `claim` required! -/
theorem dPub_never_touches_statement_io (k : Fin 5) (stmtIdx : Nat) (hstmt : stmtIdx < 16) :
    GoldilocksExt5.toModel (ext5OfNat (romIoBaseFixed + k.val)) ≠
    GoldilocksExt5.toModel (ext5OfNat stmtIdx) := by
  intro heq
  rw [toModel_ext5OfNat, toModel_ext5OfNat] at heq
  have hc0 : ((romIoBaseFixed + k.val : Nat) : GoldilocksField) = (stmtIdx : GoldilocksField) := by
    have h1 : ((romIoBaseFixed + k.val : Nat) : Fp5Model) =
        Fp5Model.embed ((romIoBaseFixed + k.val : Nat) : GoldilocksField) :=
      (map_natCast Fp5Model.embedHom _).symm
    have h2 : (stmtIdx : Fp5Model) = Fp5Model.embed (stmtIdx : GoldilocksField) :=
      (map_natCast Fp5Model.embedHom _).symm
    rw [h1, h2] at heq
    exact congrArg Fp5Model.c0 heq
  have hp1 : romIoBaseFixed + k.val < Goldilocks.order := by
    have hk := k.isLt; unfold romIoBaseFixed Goldilocks.order; omega
  have hp2 : stmtIdx < Goldilocks.order := by
    unfold Goldilocks.order; omega
  have hv := congrArg ZMod.val hc0
  rw [ZMod.val_natCast_of_lt hp1, ZMod.val_natCast_of_lt hp2] at hv
  unfold romIoBaseFixed at hv
  omega

/-- **`DomH0Lut(32)` Soundness (`#1242`):**
For EVERY Boolean macro-row index `g : Nat` (including `g % 32 ∈ 26..31`!), `domH0LutTuple`
evaluates to a genuine valid `(domD, lo32(H0[6]), hi32(H0[6]), lo32(H0[7]), hi32(H0[7]))`
tuple with `domD < numBlake2bDomains` (`26`) and `H0 = blake2bDomainH0 domD`!
Zero forged `(0, 0, 0, 0, 0)` tuple can EVER be supplied by `s_Lut`! -/
theorem domH0LutTuple_valid_for_all_32 (g : Nat) (xHi : Array Goldilocks)
    (hx : ∀ i < 5, xHi.getD i 0 = if (g >>> i) % 2 == 1 then (1 : Goldilocks) else 0) :
    let domD := if g % 32 < numBlake2bDomains then g % 32 else 0
    let h0 := blake2bDomainH0 domD
    domD < numBlake2bDomains ∧
    domH0LutTuple xHi =
      (fieldOfNat domD,
       fieldOfNat (h0.w6.toNat % 2 ^ 32),
       fieldOfNat (h0.w6.toNat / 2 ^ 32),
       fieldOfNat (h0.w7.toNat % 2 ^ 32),
       fieldOfNat (h0.w7.toNat / 2 ^ 32)) := by
  have hlt24 : (if g % 32 < numBlake2bDomains then g % 32 else 0) < numBlake2bDomains := by
    split <;> unfold numBlake2bDomains at * <;> omega
  refine ⟨hlt24, ?_⟩
  let g32 : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by decide)⟩
  have hx' : ∀ i < 5, xHi.getD i 0 = if (g32.val >>> i) % 2 == 1 then (1 : Goldilocks) else 0 := by
    intro i hi
    rw [hx i hi]
    have hbit : (g >>> i) % 2 = ((g % 32) >>> i) % 2 := by
      have h1 : ∀ n : Nat, (n >>> i) % 2 = if n.testBit i then 1 else 0 := by
        intro n
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
        have hlt2 : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h0 : (n / 2 ^ i) % 2 = 1
        · simp [h0]
        · have : (n / 2 ^ i) % 2 = 0 := by omega
          simp [this]
      rw [h1 g, h1 (g % 32)]
      have h32 : (32 : Nat) = 2 ^ 5 := by decide
      rw [h32, Nat.testBit_mod_two_pow]
      simp [hi]
    simp only [g32, hbit]
  -- Evaluate the 5-bit equality indicator algebraically (0 recursion!)
  have hbitEq : ∀ a b : Bool,
      (if b then (if a then (1 : Goldilocks) else 0)
       else (1 : Goldilocks) - (if a then (1 : Goldilocks) else 0)) =
      if b == a then (1 : Goldilocks) else 0 := by
    intro a b
    cases a <;> cases b <;> decide
  have hwt : ∀ d : Nat, d < 32 →
      let eqBitF := fun (r : Goldilocks) (bit : Bool) => if bit then r else (1 : Goldilocks) - r
      (eqBitF (xHi.getD 0 0) ((d >>> 0) % 2 == 1) *
       eqBitF (xHi.getD 1 0) ((d >>> 1) % 2 == 1) *
       eqBitF (xHi.getD 2 0) ((d >>> 2) % 2 == 1) *
       eqBitF (xHi.getD 3 0) ((d >>> 3) % 2 == 1) *
       eqBitF (xHi.getD 4 0) ((d >>> 4) % 2 == 1)) =
      if d = g32.val then (1 : Goldilocks) else 0 := by
    intro d hd
    dsimp only
    rw [hx' 0 (by omega), hx' 1 (by omega), hx' 2 (by omega), hx' 3 (by omega), hx' 4 (by omega)]
    rw [hbitEq, hbitEq, hbitEq, hbitEq, hbitEq]
    have hmul01 : ∀ c1 c2 : Bool,
        (if c1 then (1 : Goldilocks) else 0) * (if c2 then (1 : Goldilocks) else 0) =
        if (c1 && c2) then (1 : Goldilocks) else 0 := by
      intro c1 c2; cases c1 <;> cases c2 <;> decide
    rw [hmul01, hmul01, hmul01, hmul01]
    have hiff : (((((d >>> 0) % 2 == 1) == ((g32.val >>> 0) % 2 == 1)) &&
                  (((d >>> 1) % 2 == 1) == ((g32.val >>> 1) % 2 == 1)) &&
                  (((d >>> 2) % 2 == 1) == ((g32.val >>> 2) % 2 == 1)) &&
                  (((d >>> 3) % 2 == 1) == ((g32.val >>> 3) % 2 == 1)) &&
                  (((d >>> 4) % 2 == 1) == ((g32.val >>> 4) % 2 == 1))) = true) ↔
        d = g32.val := by
      have hg32 := g32.isLt
      have hbit_eq : ∀ x y : Nat, ((x % 2 == 1) == (y % 2 == 1)) = true → x % 2 = y % 2 := by
        intro x y h
        have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] at h ⊢
      simp only [Bool.and_eq_true, Nat.shiftRight_eq_div_pow]
      constructor
      · intro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
        have hb0 := hbit_eq _ _ h0
        have hb1 := hbit_eq _ _ h1
        have hb2 := hbit_eq _ _ h2
        have hb3 := hbit_eq _ _ h3
        have hb4 := hbit_eq _ _ h4
        simp only [Nat.pow_zero, Nat.pow_one, Nat.reducePow, Nat.div_one] at hb0 hb1 hb2 hb3 hb4
        omega
      · rintro rfl; simp
    by_cases hdeq : d = g32.val
    · rw [hiff.mpr hdeq]; simp [hdeq]
    · have hfalse : ((((d >>> 0) % 2 == 1) == ((g32.val >>> 0) % 2 == 1)) &&
                     (((d >>> 1) % 2 == 1) == ((g32.val >>> 1) % 2 == 1)) &&
                     (((d >>> 2) % 2 == 1) == ((g32.val >>> 2) % 2 == 1)) &&
                     (((d >>> 3) % 2 == 1) == ((g32.val >>> 3) % 2 == 1)) &&
                     (((d >>> 4) % 2 == 1) == ((g32.val >>> 4) % 2 == 1))) = false := by
        cases hc : ((((d >>> 0) % 2 == 1) == ((g32.val >>> 0) % 2 == 1)) &&
                    (((d >>> 1) % 2 == 1) == ((g32.val >>> 1) % 2 == 1)) &&
                    (((d >>> 2) % 2 == 1) == ((g32.val >>> 2) % 2 == 1)) &&
                    (((d >>> 3) % 2 == 1) == ((g32.val >>> 3) % 2 == 1)) &&
                    (((d >>> 4) % 2 == 1) == ((g32.val >>> 4) % 2 == 1)))
        · rfl
        · exact absurd (hiff.mp hc) hdeq
      simp only [hdeq, hfalse, Bool.false_eq_true, ↓reduceIte]
  -- Fold over `List.range 32`: only `d = g32.val` contributes!
  have hfold : ∀ (l : List Nat) (acc : Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks)
      (f : Nat → Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks),
      (∀ d ∈ l, d < 32) →
      (∀ d ∈ l, d ≠ g32.val → f d = (0, 0, 0, 0, 0)) →
      (l.count g32.val = 1 →
        l.foldl (fun (a0, a1, a2, a3, a4) d =>
          let (e0, e1, e2, e3, e4) := f d
          (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) acc =
        let (e0, e1, e2, e3, e4) := f g32.val
        (acc.1 + e0, acc.2.1 + e1, acc.2.2.1 + e2, acc.2.2.2.1 + e3, acc.2.2.2.2 + e4)) ∧
      (l.count g32.val = 0 →
        l.foldl (fun (a0, a1, a2, a3, a4) d =>
          let (e0, e1, e2, e3, e4) := f d
          (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) acc = acc) := by
    intro l
    induction l with
    | nil =>
      intro acc f _ _
      exact ⟨fun hc => by simp at hc, fun _ => rfl⟩
    | cons d rest ih =>
      intro acc f hlt hzero
      have hrest_lt : ∀ x ∈ rest, x < 32 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hrest_z : ∀ x ∈ rest, x ≠ g32.val → f x = (0, 0, 0, 0, 0) :=
        fun x hx => hzero x (List.mem_cons_of_mem _ hx)
      have hadd0 : ∀ x : Goldilocks, x + 0 = x := fun x =>
        toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, add_zero])
      by_cases hd : d = g32.val
      · constructor
        · intro hc
          have hrc : rest.count g32.val = 0 := by
            simp only [List.count_cons, hd, beq_self_eq_true, ↓reduceIte] at hc; omega
          simp only [List.foldl_cons, hd]
          exact (ih _ f hrest_lt hrest_z).2 hrc
        · intro hc
          simp only [List.count_cons, hd, beq_self_eq_true, ↓reduceIte] at hc; omega
      · have hfd : f d = (0, 0, 0, 0, 0) := hzero d List.mem_cons_self hd
        have hstep_eq :
            (let (e0, e1, e2, e3, e4) := f d
             (acc.1 + e0, acc.2.1 + e1, acc.2.2.1 + e2, acc.2.2.2.1 + e3, acc.2.2.2.2 + e4)) = acc := by
          rw [hfd]; simp [hadd0]
        constructor
        · intro hc
          have hrc : rest.count g32.val = 1 := by
            simp only [List.count_cons, beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte] at hc; omega
          simp only [List.foldl_cons, hstep_eq]
          exact (ih acc f hrest_lt hrest_z).1 hrc
        · intro hc
          have hrc : rest.count g32.val = 0 := by
            simp only [List.count_cons, beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte] at hc; omega
          simp only [List.foldl_cons, hstep_eq]
          exact (ih acc f hrest_lt hrest_z).2 hrc
  rw [domH0LutTuple]
  dsimp only
  have h0add : ∀ x : Goldilocks, (0 : Goldilocks) + x = x := fun x =>
    toZMod_injective (by rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add])
  have h1mul : ∀ x : Goldilocks, (1 : Goldilocks) * x = x := fun x =>
    toZMod_injective (by rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, one_mul])
  have h0mul : ∀ x : Goldilocks, (0 : Goldilocks) * x = 0 := fun x =>
    toZMod_injective (by rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, zero_mul])
  have hcnt : (List.range 32).count g32.val = 1 := by
    rw [List.count_eq_one_of_mem (List.nodup_range)]
    exact List.mem_range.mpr g32.isLt
  let eqBitF := fun (r : Goldilocks) (bit : Bool) => if bit then r else (1 : Goldilocks) - r
  let termFn : Nat → Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks := fun d =>
    let wt :=
      eqBitF (xHi.getD 0 0) ((d >>> 0) % 2 == 1) *
      eqBitF (xHi.getD 1 0) ((d >>> 1) % 2 == 1) *
      eqBitF (xHi.getD 2 0) ((d >>> 2) % 2 == 1) *
      eqBitF (xHi.getD 3 0) ((d >>> 3) % 2 == 1) *
      eqBitF (xHi.getD 4 0) ((d >>> 4) % 2 == 1)
    let domD := if d < numBlake2bDomains then d else 0
    let h0 := blake2bDomainH0 domD
    (wt * fieldOfNat domD,
     wt * fieldOfNat (h0.w6.toNat % 2 ^ 32),
     wt * fieldOfNat (h0.w6.toNat / 2 ^ 32),
     wt * fieldOfNat (h0.w7.toNat % 2 ^ 32),
     wt * fieldOfNat (h0.w7.toNat / 2 ^ 32))
  have hres := (hfold (List.range 32) (0, 0, 0, 0, 0) termFn
    (fun d hd => List.mem_range.mp hd)
    (fun d hd hne => by
      dsimp only [termFn, eqBitF]
      have hw := hwt d (List.mem_range.mp hd)
      simp only [hne, ↓reduceIte] at hw
      rw [hw]; simp [h0mul])).1 hcnt
  change (List.range 32).foldl (fun (a0, a1, a2, a3, a4) d =>
    let (e0, e1, e2, e3, e4) := termFn d
    (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) (0, 0, 0, 0, 0) = _
  rw [hres]
  dsimp only [termFn, eqBitF]
  have hw1 := hwt g32.val g32.isLt
  simp only [↓reduceIte] at hw1
  rw [hw1]
  simp [h0add, h1mul, g32]

/-! ### 3.3 Exact Per-Chip Algebraic Soundness (`s_Rom`, `s_Mem`, `d_pack`, `d_chain`, `s_CPU`) -/

theorem sRomResiduals_length (w : MacroRow Goldilocks) : (sRomResiduals w).length = 8 := by
  simp [sRomResiduals]

theorem dPackResiduals_length (w : MacroRow Goldilocks) :
    (dPackResiduals inv2Base inv256Base w).length = 30 := by
  simp [dPackResiduals, dPackResidualsWith]

theorem dChainResiduals_length (w : MacroRow Goldilocks) : (dChainResiduals w).length = 32 := by
  simp [dChainResiduals, dChainResidualsWith]

/-- Clean exact `s_Rom` algebraic soundness lemma (parameterized by `blk < 8192`, which is
enforced on the bus by `TAG_ROM_BLK_AUTH` + `d_chain(is_rom_blk=1)`!):
1. `pc = pcB0 + 256 * pcB1 < 65536`,
2. `blk = pc / 8` and `slot = pc % 8`,
3. `imm = lo32(ib) + 2^32 * hi32(ib) < Goldilocks.order` (exact canonical `< p`!). -/
theorem sRom_row_sound_of_blk_lt (w : MacroRow Goldilocks) (hsRom : selRom w = 1)
    (hres : ∀ r ∈ sRomResiduals w, r = Goldilocks.zero)
    (pcB0 pcB1 blk : Nat) (ib : Fin 8 → Nat)
    (hpcB0 : pcB0 < 256) (hpcB1 : pcB1 < 256) (hblk_lt : blk < 8192)
    (hib : ∀ j, ib j < 256)
    (hwPcB0 : w 0 1 = Goldilocks.ofNat pcB0) (hwPcB1 : w 0 2 = Goldilocks.ofNat pcB1)
    (hwBlk : w 0 4 = Goldilocks.ofNat blk)
    (hwIb : ∀ j : Fin 8, w 1 ⟨j.val, by omega⟩ = Goldilocks.ofNat (ib j)) :
    let pc := pcB0 + 256 * pcB1
    let immNat := lo32Nat ib + 2 ^ 32 * hi32Nat ib
    pc < 65536 ∧
    w 0 0 = Goldilocks.ofNat pc ∧
    blk = pc / 8 ∧
    w 0 5 = Goldilocks.ofNat (pc % 8) ∧
    immNat < Goldilocks.order := by
  have hmem : ∀ i (hi : i < 8),
      (sRomResiduals w)[i]'(by rw [sRomResiduals_length]; exact hi) = Goldilocks.zero :=
    fun i hi => hres _ (List.getElem_mem (by rw [sRomResiduals_length]; exact hi))
  have hr0 : w 0 0 = w 0 1 + fieldOfNat 256 * w 0 2 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsRom (hmem 0 (by decide)))
  have hr1 : w 0 0 = fieldOfNat 8 * w 0 4 + w 0 5 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsRom (hmem 1 (by decide)))
  have hsb : ∀ c : Fin 3, w 0 ⟨6 + c.val, by omega⟩ = 0 ∨ w 0 ⟨6 + c.val, by omega⟩ = 1 := fun c => by
    have hraw := hmem (2 + c.val) (by omega)
    fin_cases c <;> (
      simp only [sRomResiduals, List.getElem_cons_succ, List.getElem_cons_zero] at hraw
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsRom (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hraw
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
  have hr5 : w 0 5 = w 0 6 + fieldOfNat 2 * w 0 7 + fieldOfNat 4 * w 0 8 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsRom (hmem 5 (by decide)))
  have hr6 : (fieldOfNat 0xFFFFFFFF - hi32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩)) * w 1 8 -
      w 1 9 = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsRom (hmem 6 (by decide))
  have hr7 : lo32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩) * ((1 : Goldilocks) - w 1 9) =
      Goldilocks.zero := by
    have hraw := hmem 7 (by decide)
    simp only [sRomResiduals, List.getElem_cons_succ, List.getElem_cons_zero] at hraw
    exact gl_mul_eq_zero_of_one hsRom (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hraw
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
  have hpc_eq : w 0 0 = Goldilocks.ofNat (pcB0 + 256 * pcB1) := by
    apply toZMod_injective
    rw [hr0, hwPcB0, hwPcB1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hslot_ex : ∃ s : Nat, s < 8 ∧ w 0 5 = Goldilocks.ofNat s := by
    have h0 : w 0 6 = 0 ∨ w 0 6 = 1 := hsb 0
    have h1 : w 0 7 = 0 ∨ w 0 7 = 1 := hsb 1
    have h2 : w 0 8 = 0 ∨ w 0 8 = 1 := hsb 2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨4, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨2, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨6, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨1, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨5, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨3, by decide, by rw [hr5, h0, h1, h2]; decide⟩
    · exact ⟨7, by decide, by rw [hr5, h0, h1, h2]; decide⟩
  obtain ⟨slot, hslot_lt, hslot_eq⟩ := hslot_ex
  have hpc_eq_8 : pcB0 + 256 * pcB1 = 8 * blk + slot := by
    apply gl_ofNat_inj_of_lt
    · unfold Goldilocks.order; omega
    · unfold Goldilocks.order; omega
    · apply toZMod_injective
      have h := congrArg Goldilocks.toZMod (hpc_eq.symm.trans hr1)
      rw [hwBlk, hslot_eq, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
        toZMod_ofNat, toZMod_ofNat, toZMod_ofNat] at h
      rw [toZMod_ofNat, toZMod_ofNat]
      push_cast at h ⊢; exact h
  have hlo_eq : lo32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat ib) := by
    apply toZMod_injective
    rw [toZMod_lo32 _ ib (fun j => by rw [hwIb j, toZMod_ofNat]), toZMod_ofNat]
  have hhi_eq : hi32 (fun j : Fin 8 => w 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat ib) := by
    apply toZMod_injective
    rw [toZMod_hi32 _ ib (fun j => by rw [hwIb j, toZMod_ofNat]), toZMod_ofNat]
  rw [hhi_eq] at hr6
  rw [hlo_eq] at hr7
  have hcanon := gl_canon_u64_lt_order (lo32Nat ib) (hi32Nat ib) (w 1 8) (w 1 9)
    (lo32Nat_lt ib hib) (hi32Nat_lt ib hib) hr6 hr7
  refine ⟨by omega, hpc_eq, by omega, ?_, hcanon⟩
  rw [hslot_eq]; exact congrArg Goldilocks.ofNat (by omega)

/-- **`s_Mem` Algebraic Soundness:**
Whenever `selMem w = 1`, `sMemResiduals w = 0`, and the `5` `TAG_XOR` byte checks hold
(`ab0, ab1, fb0, fb1, fb2 < 256`), then `addr < 65536` and `finalTs < 2^24`! -/
theorem sMem_row_sound (w : MacroRow Goldilocks) (hsMem : selMem w = 1)
    (hres : ∀ r ∈ sMemResiduals w, r = Goldilocks.zero)
    (ab0 ab1 fb0 fb1 fb2 : Nat)
    (hab0 : ab0 < 256) (hab1 : ab1 < 256) (hfb0 : fb0 < 256) (hfb1 : fb1 < 256) (hfb2 : fb2 < 256)
    (hwAb0 : w 0 1 = Goldilocks.ofNat ab0) (hwAb1 : w 0 2 = Goldilocks.ofNat ab1)
    (hwFb0 : w 0 4 = Goldilocks.ofNat fb0) (hwFb1 : w 0 5 = Goldilocks.ofNat fb1)
    (hwFb2 : w 0 6 = Goldilocks.ofNat fb2) :
    ab0 + 256 * ab1 < 65536 ∧
    fb0 + 256 * fb1 + 65536 * fb2 < 2 ^ 24 ∧
    w 0 0 = Goldilocks.ofNat (ab0 + 256 * ab1) ∧
    w 0 3 = Goldilocks.ofNat (fb0 + 256 * fb1 + 65536 * fb2) := by
  have hr0 : w 0 0 = w 0 1 + fieldOfNat 256 * w 0 2 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMem (hres _ (by simp [sMemResiduals, sMemResidualsWith])))
  have hr1 : w 0 3 = w 0 4 + fieldOfNat 256 * w 0 5 + fieldOfNat 65536 * w 0 6 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMem (hres _ (by simp [sMemResiduals, sMemResidualsWith])))
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply toZMod_injective
    rw [hr0, hwAb0, hwAb1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  · apply toZMod_injective
    rw [hr1, hwFb0, hwFb1, hwFb2, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
      toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring

/-- **`d_pack` Algebraic Soundness (All 5 Modes `0..4`, Zero Wraparound):**
Whenever `selDPack w = 1`, `dPackResiduals inv2Base inv256Base w = 0`, all `16` bytes are `< 256`,
and for `mode = 3` `q0 < 128` (from `TAG_XOR(q0, 128, q0 + 128)` via `xor_128_eq_add_implies_lt_128`),
the `d_pack` row implements exact `UInt64` packing / `SPLIT_U64` (`u32`, `byte`, `bit`)! -/
theorem dPack_row_sound (w : MacroRow Goldilocks) (hsDp : selDPack w = 1)
    (hres : ∀ r ∈ dPackResiduals inv2Base inv256Base w, r = Goldilocks.zero)
    (b0 b1 : Fin 8 → Nat) (hb0 : ∀ j, b0 j < 256) (hb1 : ∀ j, b1 j < 256)
    (hw0 : ∀ j : Fin 8, w 0 ⟨j.val, by omega⟩ = Goldilocks.ofNat (b0 j))
    (hw1 : ∀ j : Fin 8, w 0 ⟨8 + j.val, by omega⟩ = Goldilocks.ofNat (b1 j))
    (hq0_lt : w 2 3 = 1 → (w 1 5).toNat < 128) :
    let w0Nat := lo32Nat b0 + 2 ^ 32 * hi32Nat b0
    let w1Nat := lo32Nat b1 + 2 ^ 32 * hi32Nat b1
    (w 1 6 = Goldilocks.ofNat 0 ∧ w0Nat < Goldilocks.order ∧ w1Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = Goldilocks.ofNat w1Nat ∧
       w 2 6 = w 2 5 ∧ w 2 7 = 0 ∧ w 1 10 = 0) ∨
    (w 1 6 = Goldilocks.ofNat 1 ∧ w0Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
       w 2 6 = Goldilocks.ofNat (w0Nat % 2 ^ 32) ∧ w 2 7 = Goldilocks.ofNat (w0Nat / 2 ^ 32)) ∨
    (w 1 6 = Goldilocks.ofNat 2 ∧ w0Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
       w 2 6 = Goldilocks.ofNat (w0Nat % 256) ∧ w 2 7 = Goldilocks.ofNat (w0Nat / 256)) ∨
    (w 1 6 = Goldilocks.ofNat 3 ∧ w0Nat < Goldilocks.order ∧
       w 1 8 = Goldilocks.ofNat w0Nat ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
       w 2 6 = Goldilocks.ofNat (w0Nat % 2) ∧ w 2 7 = Goldilocks.ofNat (w0Nat / 2)) ∨
    (w 1 6 = Goldilocks.ofNat 4 ∧
       w 1 8 = Goldilocks.ofNat (lo32Nat b0) ∧ w 1 9 = Goldilocks.ofNat (hi32Nat b0) ∧
       w 2 6 = Goldilocks.ofNat (lo32Nat b1) ∧ w 2 7 = Goldilocks.ofNat (hi32Nat b1) ∧
       w 1 10 = w 2 5) := by
  have hmem : ∀ i (hi : i < 30),
      (dPackResiduals inv2Base inv256Base w)[i]'(by rw [dPackResiduals_length]; exact hi) = Goldilocks.zero :=
    fun i hi => hres _ (List.getElem_mem (by rw [dPackResiduals_length]; exact hi))
  have hlo0 : lo32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat b0) :=
    toZMod_injective (by rw [toZMod_lo32 _ b0 (fun j => by rw [hw0 j, toZMod_ofNat]), toZMod_ofNat])
  have hhi0 : hi32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat b0) :=
    toZMod_injective (by rw [toZMod_hi32 _ b0 (fun j => by rw [hw0 j, toZMod_ofNat]), toZMod_ofNat])
  have hlo1 : lo32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat b1) :=
    toZMod_injective (by rw [toZMod_lo32 _ b1 (fun j => by rw [hw1 j, toZMod_ofNat]), toZMod_ofNat])
  have hhi1 : hi32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat b1) :=
    toZMod_injective (by rw [toZMod_hi32 _ b1 (fun j => by rw [hw1 j, toZMod_ofNat]), toZMod_ofNat])
  have hw0_eq : lo32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) +
      fieldOfNat (2 ^ 32) * hi32 (fun j : Fin 8 => w 0 ⟨j.val, by omega⟩) =
      Goldilocks.ofNat (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) := by
    apply toZMod_injective
    rw [hlo0, hhi0, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat,
      toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hw1_eq : lo32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) +
      fieldOfNat (2 ^ 32) * hi32 (fun j : Fin 8 => w 0 ⟨8 + j.val, by omega⟩) =
      Goldilocks.ofNat (lo32Nat b1 + 2 ^ 32 * hi32Nat b1) := by
    apply toZMod_injective
    rw [hlo1, hhi1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat,
      toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  -- Unpack `moh[0..4]` Boolean & sum = 1 → unique active mode `k ∈ 0..4`!
  have hmoh_bool : ∀ k : Fin 5, w 2 ⟨k.val, by omega⟩ = 0 ∨ w 2 ⟨k.val, by omega⟩ = 1 := fun k => by
    have hraw := hmem k.val (by omega)
    fin_cases k <;> (
      simp only [dPackResiduals, dPackResidualsWith, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.getElem_cons_zero,
        List.getElem_cons_succ] at hraw
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDp (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hraw
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
  -- Helper to extract tail residual `i` (`i ∈ 0..24`, index `5 + i` in `dPackResiduals`)
  have htail : ∀ (i : Nat) (hi : i < 25),
      (dPackResiduals inv2Base inv256Base w)[5 + i]'(by rw [dPackResiduals_length]; omega) = Goldilocks.zero :=
    fun i hi => hmem (5 + i) (by omega)
  have hsum : w 2 0 + w 2 1 + w 2 2 + w 2 3 + w 2 4 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDp (htail 0 (by decide)))
  have hmode : w 1 6 = w 2 1 + fieldOfNat 2 * w 2 2 + fieldOfNat 3 * w 2 3 + fieldOfNat 4 * w 2 4 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsDp (htail 1 (by decide)))
  -- Split on the 5 one-hot cases of `(w 2 0, w 2 1, w 2 2, w 2 3, w 2 4)`
  have hoh : (w 2 0 = 1 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 0 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 1 ∧ w 2 2 = 0 ∧ w 2 3 = 0 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 1 ∧ w 2 3 = 0 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 1 ∧ w 2 4 = 0) ∨
             (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 0 ∧ w 2 4 = 1) := by
    have h0 : w 2 0 = 0 ∨ w 2 0 = 1 := hmoh_bool 0
    have h1 : w 2 1 = 0 ∨ w 2 1 = 1 := hmoh_bool 1
    have h2 : w 2 2 = 0 ∨ w 2 2 = 1 := hmoh_bool 2
    have h3 : w 2 3 = 0 ∨ w 2 3 = 1 := hmoh_bool 3
    have h4 : w 2 4 = 0 ∨ w 2 4 = 1 := hmoh_bool 4
    have hsumZ := congrArg Goldilocks.toZMod hsum
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_one] at hsumZ
    have hne : ∀ n : Nat, 2 ≤ n → n ≤ 5 → ((n : Nat) : GoldilocksField) ≠ 1 := by
      intro n h2' h5' hEq
      have hv := congrArg ZMod.val hEq
      have hp : 5 < Goldilocks.order := by unfold Goldilocks.order; omega
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hv
      omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    all_goals
      simp only [h0, h1, h2, h3, h4, Goldilocks.toZMod_zero, Goldilocks.toZMod_one, add_zero, zero_add] at hsumZ
      first
        | exact Or.inl ⟨h0, h1, h2, h3, h4⟩
        | exact Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4⟩)))
        | exact absurd hsumZ zero_ne_one
        | (exfalso; exact hne 2 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
        | (exfalso; exact hne 3 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
        | (exfalso; exact hne 4 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
        | (exfalso; exact hne 5 (by decide) (by decide) (by push_cast; linear_combination hsumZ))
  -- Common `chk0, chk1` equations
  have hchk0_raw := gl_mul_eq_zero_of_one hsDp (htail 2 (by decide))
  have hlo0_raw := htail 3 (by decide)
  have hchk1_raw := gl_mul_eq_zero_of_one hsDp (htail 4 (by decide))
  have hlo1_raw := htail 5 (by decide)
  have hbit_raw := htail 6 (by decide)
  have hmod3_b0 := htail 7 (by decide)
  have hcan_in0 := htail 8 (by decide)
  have hm0_in1 := htail 9 (by decide)
  have hm123_in1 := htail 10 (by decide)
  have hcan_ex := htail 11 (by decide)
  have hm0_o0 := htail 12 (by decide)
  have hm0_o1 := htail 13 (by decide)
  have hm1_o0 := htail 14 (by decide)
  have hm1_o1 := htail 15 (by decide)
  have hm2_o0 := htail 16 (by decide)
  have hm2_o1 := htail 17 (by decide)
  have hm3_o0 := htail 18 (by decide)
  have hm3_o1 := htail 19 (by decide)
  have hm4_i0 := htail 20 (by decide)
  have hm4_i1 := htail 21 (by decide)
  have hm4_o0 := htail 22 (by decide)
  have hm4_o1 := htail 23 (by decide)
  have hm4_ex := htail 24 (by decide)
  have hmoh0 : w 2 ⟨(0 : Fin 5).val, by omega⟩ = w 2 0 := rfl
  have hmoh1 : w 2 ⟨(1 : Fin 5).val, by omega⟩ = w 2 1 := rfl
  have hmoh2 : w 2 ⟨(2 : Fin 5).val, by omega⟩ = w 2 2 := rfl
  have hmoh3 : w 2 ⟨(3 : Fin 5).val, by omega⟩ = w 2 3 := rfl
  have hmoh4 : w 2 ⟨(4 : Fin 5).val, by omega⟩ = w 2 4 := rfl
  simp only [dPackResiduals, dPackResidualsWith, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ, hmoh0, hmoh1, hmoh2, hmoh3, hmoh4] at hchk0_raw hlo0_raw hchk1_raw hlo1_raw hbit_raw hmod3_b0 hcan_in0 hm0_in1 hm123_in1 hcan_ex hm0_o0 hm0_o1 hm1_o0 hm1_o1 hm2_o0 hm2_o1 hm3_o0 hm3_o1 hm4_i0 hm4_i1 hm4_o0 hm4_o1 hm4_ex
  have hcanon0_ok : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 →
      lo32Nat b0 + 2 ^ 32 * hi32Nat b0 < Goldilocks.order := fun hc1 => by
    have hchk0 : (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat (hi32Nat b0)) * w 1 0 - w 1 1 =
        Goldilocks.zero := by simpa [hhi0] using hchk0_raw
    have hlo0' : Goldilocks.ofNat (lo32Nat b0) * ((1 : Goldilocks) - w 1 1) = Goldilocks.zero := by
      have hz := congrArg Goldilocks.toZMod hlo0_raw
      rw [hsDp, hlo0, hc1] at hz
      apply toZMod_injective
      simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero, mul_assoc] using hz
    exact gl_canon_u64_lt_order (lo32Nat b0) (hi32Nat b0) (w 1 0) (w 1 1)
      (lo32Nat_lt b0 hb0) (hi32Nat_lt b0 hb0) hchk0 hlo0'
  have hdiv256 : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 256 = b0 0 ∧
      (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 256 =
        b0 1 + 256 * b0 2 + 65536 * b0 3 + 2 ^ 24 * hi32Nat b0 := by
    have h0 := hb0 0; have h1 := hb0 1; have h2 := hb0 2; have h3 := hb0 3
    unfold lo32Nat; omega
  rcases hoh with ⟨m0, m1, m2, m3, m4⟩ | ⟨m0, m1, m2, m3, m4⟩ | ⟨m0, m1, m2, m3, m4⟩ |
                  ⟨m0, m1, m2, m3, m4⟩ | ⟨m0, m1, m2, m3, m4⟩
  · -- Mode 0: `B2_FEED_VAL_PAIR`
    left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hw1_lt : lo32Nat b1 + 2 ^ 32 * hi32Nat b1 < Goldilocks.order := by
      have hchk1 : (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat (hi32Nat b1)) * w 1 2 - w 1 3 =
          Goldilocks.zero := by simpa [hhi1] using hchk1_raw
      have hlo1' : Goldilocks.ofNat (lo32Nat b1) * ((1 : Goldilocks) - w 1 3) = Goldilocks.zero := by
        have hz := congrArg Goldilocks.toZMod hlo1_raw
        rw [hsDp, hlo1, m0] at hz
        apply toZMod_injective
        simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero, mul_assoc] using hz
      exact gl_canon_u64_lt_order (lo32Nat b1) (hi32Nat b1) (w 1 2) (w 1 3)
        (lo32Nat_lt b1 hb1) (hi32Nat_lt b1 hb1) hchk1 hlo1'
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, hw1_lt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · rw [← hw1_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m0]; decide) hm0_in1)
    · exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m0]; decide) hm0_o0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, m0]; decide) hm0_o1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
  · -- Mode 1: `SPLIT_U32`
    right; left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hm123 : w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m1, m2, m3]; decide
    have hlo_lt := lo32Nat_lt b0 hb0
    have hmod_eq : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2 ^ 32 = lo32Nat b0 := by omega
    have hdiv_eq : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 2 ^ 32 = hi32Nat b0 := by omega
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hm123]; decide) hm123_in1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
    · rw [hmod_eq, ← hlo0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m1]; decide) hm1_o0)
    · rw [hdiv_eq, ← hhi0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m1]; decide) hm1_o1)
  · -- Mode 2: `SPLIT_BYTE`
    right; right; left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hm123 : w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m1, m2, m3]; decide
    have ho0 : w 2 6 = Goldilocks.ofNat (b0 0) := by
      rw [← hw0 0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m2]; decide) hm2_o0)
    have ho1_eq : w 2 7 = (Goldilocks.ofNat (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) - Goldilocks.ofNat (b0 0)) * inv256Base := by
      rw [← hw0_eq, ← hw0 0]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m2]; decide) hm2_o1)
    have ho1 : w 2 7 = Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 256) := by
      set x := lo32Nat b0 + 2 ^ 32 * hi32Nat b0
      set q := x / 256
      have hdecomp : x = b0 0 + 256 * q := by
        have := hdiv256.1; omega
      have hinv := congrArg Goldilocks.toZMod gl_inv256_mul_256
      rw [Goldilocks.toZMod_mul, toZMod_ofNat, Goldilocks.toZMod_one] at hinv
      apply toZMod_injective
      rw [ho1_eq, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, hdecomp]
      push_cast
      linear_combination (q : GoldilocksField) * hinv
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, ?_, ?_, ?_, by rw [hdiv256.1]; exact ho0, ho1⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hm123]; decide) hm123_in1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
  · -- Mode 3: `SPLIT_BIT`
    right; right; right; left
    have hcan1 : w 2 0 + w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m0, m1, m2, m3]; decide
    have hm123 : w 2 1 + w 2 2 + w 2 3 = 1 := by rw [m1, m2, m3]; decide
    have hbit_bool : w 1 4 = 0 ∨ w 1 4 = 1 :=
      gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDp (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hbit_raw
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hb0_eq : Goldilocks.ofNat (b0 0) = fieldOfNat 2 * w 1 5 + w 1 4 := by
      rw [← hw0 0]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m3]; decide) hmod3_b0)
    have hq_lt : (w 1 5).toNat < 128 := hq0_lt m3
    have hbit_nat : b0 0 = 2 * (w 1 5).toNat + (w 1 4).toNat ∧ (w 1 4).toNat < 2 := by
      have hb_lt : (w 1 4).toNat < 2 := by
        rcases hbit_bool with h | h <;> rw [h] <;> decide
      have heq_n : b0 0 = 2 * (w 1 5).toNat + (w 1 4).toNat := by
        apply gl_ofNat_inj_of_lt
        · have := hb0 0; unfold Goldilocks.order; omega
        · unfold Goldilocks.order; omega
        · apply toZMod_injective
          have h := congrArg Goldilocks.toZMod hb0_eq
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat] at h
          have hw5 : Goldilocks.toZMod (w 1 5) = ((w 1 5).toNat : GoldilocksField) := by
            rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
          have hw4 : Goldilocks.toZMod (w 1 4) = ((w 1 4).toNat : GoldilocksField) := by
            rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
          rw [hw5, hw4] at h
          rw [toZMod_ofNat, toZMod_ofNat]
          push_cast; exact h
      exact ⟨heq_n, hb_lt⟩
    have hmod2 : (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2 = (w 1 4).toNat := by
      have h1 := hdiv256.1; have h2 := hbit_nat.1; have h3 := hbit_nat.2; omega
    have hbit_ofNat : w 1 4 = Goldilocks.ofNat (w 1 4).toNat := by
      apply toZMod_injective
      rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    have ho0 : w 2 6 = Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2) := by
      rw [hmod2, ← hbit_ofNat]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m3]; decide) hm3_o0)
    have ho1_eq : w 2 7 = (Goldilocks.ofNat (lo32Nat b0 + 2 ^ 32 * hi32Nat b0) - Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) % 2)) * inv2Base := by
      rw [← hw0_eq, hmod2, ← hbit_ofNat]
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, m3]; decide) hm3_o1)
    have ho1 : w 2 7 = Goldilocks.ofNat ((lo32Nat b0 + 2 ^ 32 * hi32Nat b0) / 2) := by
      set x := lo32Nat b0 + 2 ^ 32 * hi32Nat b0
      set r := x % 2
      set q := x / 2
      have hdecomp : x = r + 2 * q := by omega
      have hinv := congrArg Goldilocks.toZMod gl_inv2_mul_two
      rw [Goldilocks.toZMod_mul, toZMod_ofNat, Goldilocks.toZMod_one] at hinv
      apply toZMod_injective
      rw [ho1_eq, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, hdecomp]
      push_cast
      linear_combination (q : GoldilocksField) * hinv
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      hcanon0_ok hcan1, ?_, ?_, ?_, ho0, ho1⟩
    · rw [← hw0_eq]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_in0)
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hm123]; decide) hm123_in1
    · exact gl_mul_eq_zero_of_one (by rw [hsDp, hcan1]; decide) hcan_ex
  · -- Mode 4: `B2_FEED_U32_PAIR`
    right; right; right; right
    have hm4_one : selDPack w * w 2 4 = 1 := by rw [hsDp, m4]; decide
    refine ⟨by rw [hmode, m1, m2, m3, m4]; decide,
      by rw [← hlo0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_i0),
      by rw [← hhi0]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_i1),
      by rw [← hlo1]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_o0),
      by rw [← hhi1]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_o1),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hm4_one hm4_ex)⟩

/-- **`d_chain` ROM-Block Algebraic Soundness (`#1238`):**
Whenever `selDChain w = 1`, `dChainResiduals w = 0`, and `isRomBlk = w 2 6 = 1`, then:
- `hasB2In = 1`, `hasStateMsg = 0`, `domId = 0` (`DOM_WHIR_TX_INIT`),
- `tLo = 128 * (romBlkIdx + 1)`, `f0 = romIsLast ∈ {0, 1}`,
- `isRomFirst = isFirst ∈ {0, 1}`, and `isFirst = 1 → romBlkIdx = 0 ∧ w[0][0..11] = H0[0..5]`! -/
theorem dChain_rom_blk_sound (w : MacroRow Goldilocks) (hsDc : selDChain w = 1)
    (hres : ∀ r ∈ dChainResiduals w, r = Goldilocks.zero) (hRomBlk : w 2 6 = 1) :
    w 2 7 = 1 ∧ w 2 5 = 0 ∧ w 2 8 = 0 ∧
    (w 2 1 = 0 ∨ w 2 1 = 1) ∧
    (w 2 4 = 0 ∨ w 2 4 = 1) ∧
    w 2 14 = w 2 4 ∧
    w 2 0 = fieldOfNat 128 * (w 2 12 + 1) ∧
    w 2 1 = w 2 13 ∧
    (w 2 4 = 1 → w 2 12 = 0 ∧
      ∀ k : Fin 6,
        w 0 ⟨2 * k.val, by omega⟩ = fieldOfNat ((blake2bFixedH0Word k).toNat % 2 ^ 32) ∧
        w 0 ⟨2 * k.val + 1, by omega⟩ = fieldOfNat ((blake2bFixedH0Word k).toNat / 2 ^ 32)) := by
  have hflag : ∀ fl ∈ [w 2 1, w 2 4, w 2 5, w 2 6, w 2 7, w 2 13, w 2 14],
      fl = 0 ∨ fl = 1 := fun fl hfl => by
    have hraw : selDChain w * fl * (fl - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold dChainResiduals dChainResidualsWith
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨fl, hfl, rfl⟩))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDc (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hraw
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hf0 : w 2 1 = 0 ∨ w 2 1 = 1 := hflag _ (by simp)
  have hfirst : w 2 4 = 0 ∨ w 2 4 = 1 := hflag _ (by simp)
  have hst : w 2 5 = 0 ∨ w 2 5 = 1 := hflag _ (by simp)
  have hb2 : w 2 7 = 0 ∨ w 2 7 = 1 := hflag _ (by simp)
  have hrf : w 2 14 = 0 ∨ w 2 14 = 1 := hflag _ (by simp)
  have hlogic : ∀ r ∈
      [ selDChain w * w 2 7 * w 2 5,
        selDChain w * ((1 : Goldilocks) - w 2 7) * w 2 4,
        selDChain w * ((1 : Goldilocks) - w 2 7) * w 2 6,
        selDChain w * w 2 14 * ((1 : Goldilocks) - w 2 6),
        selDChain w * w 2 14 * ((1 : Goldilocks) - w 2 4),
        selDChain w * (w 2 6 - w 2 14) * w 2 4,
        selDChain w * ((1 : Goldilocks) - w 2 6) * w 2 12,
        selDChain w * w 2 4 * w 2 12,
        selDChain w * w 2 6 * (w 2 0 - fieldOfNat 128 * (w 2 12 + 1)),
        selDChain w * w 2 6 * (w 2 1 - w 2 13),
        selDChain w * w 2 6 * w 2 8,
        selDChain w * w 2 4 * (w 2 15 - w 2 8),
        selDChain w * ((1 : Goldilocks) - w 2 4) * (w 2 15 - w 2 3) ], r = Goldilocks.zero := fun r hr => by
    refine hres _ ?_
    unfold dChainResiduals dChainResidualsWith
    exact List.mem_append_left _ (List.mem_append_right _ hr)
  have h7 : selDChain w * w 2 7 * w 2 5 = Goldilocks.zero := hlogic _ (by simp)
  have h9 : selDChain w * ((1 : Goldilocks) - w 2 7) * w 2 6 = Goldilocks.zero := hlogic _ (by simp)
  have h11 : selDChain w * w 2 14 * ((1 : Goldilocks) - w 2 4) = Goldilocks.zero := hlogic _ (by simp)
  have h12 : selDChain w * (w 2 6 - w 2 14) * w 2 4 = Goldilocks.zero := hlogic _ (by simp)
  have h14 : selDChain w * w 2 4 * w 2 12 = Goldilocks.zero := hlogic _ (by simp)
  have h15 : selDChain w * w 2 6 * (w 2 0 - fieldOfNat 128 * (w 2 12 + 1)) = Goldilocks.zero := hlogic _ (by simp)
  have h16 : selDChain w * w 2 6 * (w 2 1 - w 2 13) = Goldilocks.zero := hlogic _ (by simp)
  have h17 : selDChain w * w 2 6 * w 2 8 = Goldilocks.zero := hlogic _ (by simp)
  -- `hasB2In = 1` from `(1 - hasB2In) * isRomBlk = 0`
  have hb2_1 : w 2 7 = 1 := by
    rcases hb2 with h0 | h1
    · exfalso
      have hz := congrArg Goldilocks.toZMod h9
      rw [hsDc, h0, hRomBlk] at hz
      simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
        Goldilocks.toZMod_zero, gl_toZMod_zero] at hz
    · exact h1
  -- `hasStateMsg = 0` from `hasB2In * hasStateMsg = 0`
  have hst_0 : w 2 5 = 0 := by
    have hz := congrArg Goldilocks.toZMod h7
    rw [hsDc, hb2_1] at hz
    exact (toZMod_eq_zero_iff _).mp (by simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, gl_toZMod_zero] using hz)
  -- `isRomFirst = isFirst`
  have hrf_eq : w 2 14 = w 2 4 := by
    rcases hfirst with hf | hf <;> rcases hrf with hr | hr
    · exact hr.trans hf.symm
    · exfalso
      have hz := congrArg Goldilocks.toZMod h11
      rw [hsDc, hr, hf] at hz
      simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
        Goldilocks.toZMod_zero, gl_toZMod_zero] at hz
    · exfalso
      have hz := congrArg Goldilocks.toZMod h12
      rw [hsDc, hRomBlk, hr, hf] at hz
      simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
        Goldilocks.toZMod_zero, gl_toZMod_zero] at hz
    · exact hr.trans hf.symm
  have hrom_one : selDChain w * w 2 6 = 1 := by rw [hsDc, hRomBlk]; decide
  have htlo : w 2 0 = fieldOfNat 128 * (w 2 12 + 1) :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hrom_one h15)
  have hf0_last : w 2 1 = w 2 13 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hrom_one h16)
  have hdom0 : w 2 8 = 0 := gl_mul_eq_zero_of_one hrom_one h17
  refine ⟨hb2_1, hst_0, hdom0, hf0, hfirst, hrf_eq, htlo, hf0_last, ?_⟩
  intro hfi
  have hfi_one : selDChain w * w 2 4 = 1 := by rw [hsDc, hfi]; decide
  refine ⟨gl_mul_eq_zero_of_one hfi_one h14, ?_⟩
  intro k
  have hk_lo : selDChain w * w 2 4 *
      (w 0 ⟨2 * k.val, by omega⟩ - fieldOfNat ((blake2bFixedH0Word k).toNat % 2 ^ 32)) =
      Goldilocks.zero := by
    refine hres _ ?_
    unfold dChainResiduals dChainResidualsWith
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp⟩)
  have hk_hi : selDChain w * w 2 4 *
      (w 0 ⟨2 * k.val + 1, by omega⟩ - fieldOfNat ((blake2bFixedH0Word k).toNat / 2 ^ 32)) =
      Goldilocks.zero := by
    refine hres _ ?_
    unfold dChainResiduals dChainResidualsWith
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp⟩)
  exact ⟨gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hfi_one hk_lo),
         gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hfi_one hk_hi)⟩

/-- Helper: extract exact `step < 2^24` from `cpuSharedResiduals w = 0` + 3 `TAG_XOR` bytes. -/
theorem cpuShared_step_sound (w : MacroRow Goldilocks)
    (hSelCpu : selTCore w * (selTSub w ⟨0, by decide⟩ + selTSub w ⟨1, by decide⟩ + selTSub w ⟨2, by decide⟩) = 1)
    (hres : ∀ r ∈ cpuSharedResiduals w, r = Goldilocks.zero)
    (sb0 sb1 sb2 : Nat) (hsb0 : sb0 < 256) (hsb1 : sb1 < 256) (hsb2 : sb2 < 256)
    (hw0 : w 1 12 = Goldilocks.ofNat sb0) (hw1 : w 1 13 = Goldilocks.ofNat sb1)
    (hw2 : w 1 14 = Goldilocks.ofNat sb2) :
    sb0 + 256 * sb1 + 65536 * sb2 < 2 ^ 24 ∧
    w 1 0 = Goldilocks.ofNat (sb0 + 256 * sb1 + 65536 * sb2) := by
  have h0 : w 1 0 = w 1 12 + fieldOfNat 256 * w 1 13 + fieldOfNat 65536 * w 1 14 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hSelCpu (hres _ (by simp [cpuSharedResiduals])))
  refine ⟨by omega, ?_⟩
  apply toZMod_injective
  rw [h0, hw0, hw1, hw2, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
    toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast; ring

end Cryptix.CertiWHIR.Exec.Hop4AirSound
