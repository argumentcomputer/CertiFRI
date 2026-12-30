import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusBlake2b

/-!
# Boundary 1, Stage 1F-c: `CoreChipAir` v2 & `WhirVerAir` Bus Contexts + Coprocessor RPC Extraction

Instantiates `SharedBlake2bTrace` for BOTH `CoreChipAir` v2 (`Hop 3`) and `WhirVerAir` (`Hop 4`/`4a`/`4b`),
and extracts ALL shared & chip-specific coprocessor RPCs directly from the committed trace `W`:
1. **`CoreAirBusCtx` & `WhirVerAirBusCtx`:** residual-zero + selector one-hot collapse + `Model.Balanced`.
2. **`SharedBlake2bTrace` Instantiations** (`CoreAirBusCtx.toSharedBlake2b`, `WhirVerAirBusCtx.toSharedBlake2b`)
   with zero-circularity `< 2^32` limb extraction (`tagB2Out_limbs_lt32`).
3. **`SharedCoprocTrace` (`d_pack` modes `0..4`, `d_chain` `TAG_PACK_CALL` mode `5` & `TAG_B2_CALL`):**
   - `dPack_tagPackCall_sound`: exact `packTable` write (`mode = 0, 4`) & `SPLIT_U64` (`mode = 1, 2, 3`).
   - `dChain_tagPackCall_mode5_sound`: exact `packTableDigest = b2Table` (`PACK_STATE`).
   - `dChain_tagB2Call_sound`: exact `Blake2b.compress` (`TAG_B2_CALL`).
4. **Merkle Compression Coprocessors:**
   - `CoreAirBusCtx.tagB2MerkleCall_sound`: `d_merkle` (`isV7 ∈ {0, 1}`).
   - `WhirVerAirBusCtx.tagB2MerkleCall_sound`: `whirVerDMerkle` (`mode ∈ {0, 1, 2}`, discharging
     BOTH `WhirVerChRpc.rpc7` and `WhirVerChRpc.rpc9`!).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Polymorphic Residual-Inclusion & Arithmetic Helpers -/

theorem mem_b2BoundaryWithPred_of_b2Boundary {EF : Type} [FieldOps EF]
    (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF)
    {r : EF} (hr : r ∈ b2BoundaryResiduals xHi w) :
    r ∈ b2BoundaryWithPredResiduals xHi w sIn := by
  unfold b2BoundaryResiduals at hr
  unfold b2BoundaryWithPredResiduals
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with ((h0 | h1 | h2) | hc) | hd
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
  · exact Or.inl (Or.inl (Or.inr h2))
  · exact Or.inl (Or.inr hc)
  · exact Or.inr hd

theorem mem_b2BoundaryWithPred_of_b2FinPred {EF : Type} [FieldOps EF]
    (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF)
    {r : EF} (hr : r ∈ b2FinPredResiduals w sIn) :
    r ∈ b2BoundaryWithPredResiduals xHi w sIn := by
  unfold b2BoundaryWithPredResiduals
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hr)))

theorem u64OfHalves_eq_or_shl32 {lo hi : ℕ} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    u64OfHalves lo hi = lo.toUInt64 ||| (hi.toUInt64 <<< 32) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (u64OfHalves lo hi).toNat = (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat
  unfold u64OfHalves
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
  by_cases hk : k < 32
  · have hlt : ¬ (32 ≤ k) := by omega
    simp only [hlt, decide_false, Bool.false_and, Bool.or_false]
    have hmul : lo + 2 ^ 32 * hi = lo + hi * 2 ^ 32 := by ring
    rw [hmul, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
    have hq : 2 ^ 32 / 2 ^ k = 2 ^ (32 - k) := Nat.pow_div (Nat.le_of_lt hk) (by decide)
    have hdiv : (lo + hi * 2 ^ 32) / 2 ^ k = lo / 2 ^ k + hi * 2 ^ (32 - k) := by
      have : hi * 2 ^ 32 = (hi * 2 ^ (32 - k)) * 2 ^ k := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show 32 - k + k = 32 by omega]
      rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have hev : 2 ^ (32 - k) % 2 = 0 := by
      have : 2 ^ (32 - k) = 2 * 2 ^ (32 - k - 1) := by
        conv_lhs => rw [show 32 - k = (32 - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [this]; omega
    rw [hdiv, Nat.add_mod, Nat.mul_mod, hev, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  · have hge : 32 ≤ k := by omega
    have hloF : lo.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge))
    simp only [hge, decide_true, Bool.true_and, hloF, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (lo + 2 ^ 32 * hi) / 2 ^ k = hi / 2 ^ (k - 32) := by
      rw [show 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) by rw [← Nat.pow_add, show 32 + (k - 32) = k by omega],
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv]

theorem digest64_ext_of_laneLimbs {d1 d2 : Digest64}
    (h : ∀ l : Fin 4, digest64LaneLimbs d1 l.val = digest64LaneLimbs d2 l.val) :
    d1 = d2 := by
  have hw : ∀ (a b : UInt64),
      Goldilocks.ofNat (a.toNat % 2 ^ 32) = Goldilocks.ofNat (b.toNat % 2 ^ 32) →
      Goldilocks.ofNat (a.toNat / 2 ^ 32) = Goldilocks.ofNat (b.toNat / 2 ^ 32) →
      a = b := fun a b hlo hhi => by
    have ha64 : a.toNat < 2 ^ 64 := a.toNat_lt
    have hb64 : b.toNat < 2 ^ 64 := b.toNat_lt
    have h1 : a.toNat % 2 ^ 32 = b.toNat % 2 ^ 32 :=
      gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) hlo
    have h2 : a.toNat / 2 ^ 32 = b.toNat / 2 ^ 32 :=
      gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) hhi
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change a.toNat = b.toNat; omega
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  dsimp only [digest64LaneLimbs, digest64Words] at h0 h1 h2 h3
  rcases d1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases d2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [Prod.mk.injEq] at h0 h1 h2 h3
  have e0 := hw a0 b0 h0.1 h0.2.1; have e4 := hw a4 b4 h0.2.2.1 h0.2.2.2
  have e1 := hw a1 b1 h1.1 h1.2.1; have e5 := hw a5 b5 h1.2.2.1 h1.2.2.2
  have e2 := hw a2 b2 h2.1 h2.2.1; have e6 := hw a6 b6 h2.2.2.1 h2.2.2.2
  have e3 := hw a3 b3 h3.1 h3.2.1; have e7 := hw a7 b7 h3.2.2.1 h3.2.2.2
  subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; rfl

theorem digest64_eq_of_words {d1 d2 : Digest64}
    (h : ∀ i : Fin 8, digestWord d1 i = digestWord d2 i) : d1 = d2 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  rcases d1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases d2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  dsimp only [digestWord] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl

private theorem gl_sum_toZMod (xs : List Goldilocks) :
    xs.sum.toZMod = (xs.map Goldilocks.toZMod).sum := by
  induction xs with
  | nil => exact Goldilocks.toZMod_zero
  | cons a tl ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Goldilocks.toZMod_add, ih]

private theorem gl_sum_fin5_eq (f : Fin 5 → Goldilocks) :
    ((List.finRange 5).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
  apply toZMod_injective
  rw [gl_sum_toZMod, show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Goldilocks.toZMod_add]
  ring

private theorem gl_sum_fin7_eq (f : Fin 7 → Goldilocks) :
    ((List.finRange 7).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  apply toZMod_injective
  rw [gl_sum_toZMod, show List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Goldilocks.toZMod_add]
  ring

private theorem gl_sum_fin8_eq (f : Fin 8 → Goldilocks) :
    ((List.finRange 8).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  apply toZMod_injective
  rw [gl_sum_toZMod, show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Goldilocks.toZMod_add]
  ring

theorem gl_ofNat_toNat_u64_of_lt {n : ℕ} (hn : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat.toUInt64 = n.toUInt64 := by
  rw [gl_ofNat_toNat_eq_of_lt hn]

/-- Polymorphic bank-0..2 congruence for `dPackResidualsWith`, `dChainResidualsWith`, and `sMemResidualsWith`
(lets BOTH `CoreChipAir` and `WhirVerAir` reuse `dPack_row_sound`, `dChain_rom_blk_sound`, and `sMem_row_sound`!). -/
def withCoreSel (w : MacroRow Goldilocks) (col : Fin 20) : MacroRow Goldilocks :=
  fun b c => if b = 3 then (if c = col then 1 else 0) else w b c

theorem dPackResidualsWith_congr {EF : Type} [FieldOps EF] {sel1 sel2 inv2 inv256 : EF}
    {w1 w2 : MacroRow EF} (hs : sel1 = sel2)
    (h0 : ∀ c, w1 0 c = w2 0 c) (h1 : ∀ c, w1 1 c = w2 1 c) (h2 : ∀ c, w1 2 c = w2 2 c) :
    dPackResidualsWith sel1 inv2 inv256 w1 = dPackResidualsWith sel2 inv2 inv256 w2 := by
  subst hs; unfold dPackResidualsWith; simp only [h0, h1, h2]

theorem dChainResidualsWith_congr {EF : Type} [FieldOps EF] {sel1 sel2 : EF}
    {w1 w2 : MacroRow EF} (hs : sel1 = sel2)
    (h0 : ∀ c, w1 0 c = w2 0 c) (h2 : ∀ c, w1 2 c = w2 2 c) :
    dChainResidualsWith sel1 w1 = dChainResidualsWith sel2 w2 := by
  subst hs; unfold dChainResidualsWith; simp only [h0, h2]

theorem sMemResidualsWith_congr {EF : Type} [FieldOps EF] {sel1 sel2 : EF}
    {w1 w2 : MacroRow EF} (hs : sel1 = sel2) (h0 : ∀ c, w1 0 c = w2 0 c) :
    sMemResidualsWith sel1 w1 = sMemResidualsWith sel2 w2 := by
  subst hs; unfold sMemResidualsWith; simp only [h0]

private theorem withCoreSel_sel (w : MacroRow Goldilocks) (col : Fin 20) (j : Fin 13)
    (h16 : col ≠ 16) (h17 : col ≠ 17) (h19 : col ≠ 19)
    (hj : (⟨3 + j.val, by omega⟩ : Fin 20) = col) :
    selTCore (withCoreSel w col) * selTSub (withCoreSel w col) j = 1 := by
  dsimp only [selTCore, selTSub, selG, selBInit, selBFin, withCoreSel]
  simp only [↓reduceIte, hj, Ne.symm h16, Ne.symm h17, Ne.symm h19]
  decide

theorem dPackResidualsWith_sound {selDp : Goldilocks} (w : MacroRow Goldilocks)
    (hsDp : selDp = 1)
    (hres : ∀ r ∈ dPackResidualsWith selDp inv2Base inv256Base w, r = Goldilocks.zero)
    (b0 b1 : Fin 8 → ℕ) (hb0 : ∀ j, b0 j < 256) (hb1 : ∀ j, b1 j < 256)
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
  let w' := withCoreSel w 13
  have hs' : selDPack w' = 1 := withCoreSel_sel w 13 ⟨10, by decide⟩ (by decide) (by decide) (by decide) rfl
  have heq : dPackResiduals inv2Base inv256Base w' = dPackResidualsWith selDp inv2Base inv256Base w := by
    unfold dPackResiduals
    exact dPackResidualsWith_congr (hs'.trans hsDp.symm) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact dPack_row_sound w' hs' (fun r hr => hres r (heq ▸ hr)) b0 b1 hb0 hb1 hw0 hw1 hq0_lt

theorem dChainResidualsWith_rom_blk_sound {selDc : Goldilocks} (w : MacroRow Goldilocks)
    (hsDc : selDc = 1) (hres : ∀ r ∈ dChainResidualsWith selDc w, r = Goldilocks.zero)
    (hRomBlk : w 2 6 = 1) :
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
  let w' := withCoreSel w 14
  have hs' : selDChain w' = 1 := withCoreSel_sel w 14 ⟨11, by decide⟩ (by decide) (by decide) (by decide) rfl
  have heq : dChainResiduals w' = dChainResidualsWith selDc w := by
    unfold dChainResiduals
    exact dChainResidualsWith_congr (hs'.trans hsDc.symm) (fun _ => rfl) (fun _ => rfl)
  exact dChain_rom_blk_sound w' hs' (fun r hr => hres r (heq ▸ hr)) hRomBlk

theorem sMemResidualsWith_sound {selM : Goldilocks} (w : MacroRow Goldilocks)
    (hsM : selM = 1) (hres : ∀ r ∈ sMemResidualsWith selM w, r = Goldilocks.zero)
    (ab0 ab1 fb0 fb1 fb2 : ℕ)
    (hab0 : ab0 < 256) (hab1 : ab1 < 256) (hfb0 : fb0 < 256) (hfb1 : fb1 < 256) (hfb2 : fb2 < 256)
    (hwAb0 : w 0 1 = Goldilocks.ofNat ab0) (hwAb1 : w 0 2 = Goldilocks.ofNat ab1)
    (hwFb0 : w 0 4 = Goldilocks.ofNat fb0) (hwFb1 : w 0 5 = Goldilocks.ofNat fb1)
    (hwFb2 : w 0 6 = Goldilocks.ofNat fb2) :
    ab0 + 256 * ab1 < 65536 ∧ fb0 + 256 * fb1 + 65536 * fb2 < 2 ^ 24 ∧
    w 0 0 = Goldilocks.ofNat (ab0 + 256 * ab1) ∧
    w 0 3 = Goldilocks.ofNat (fb0 + 256 * fb1 + 65536 * fb2) := by
  let w' := withCoreSel w 7
  have hs' : selMem w' = 1 := withCoreSel_sel w 7 ⟨4, by decide⟩ (by decide) (by decide) (by decide) rfl
  have heq : sMemResiduals w' = sMemResidualsWith selM w := by
    unfold sMemResiduals
    exact sMemResidualsWith_congr (hs'.trans hsM.symm) (fun _ => rfl)
  exact sMem_row_sound w' hs' (fun r hr => hres r (heq ▸ hr)) ab0 ab1 fb0 fb1 fb2
    hab0 hab1 hfb0 hfb1 hfb2 hwAb0 hwAb1 hwFb0 hwFb1 hwFb2

private theorem blake2bFixedH0Word_eq_fin :
    ∀ (df : Fin numBlake2bDomains) (kf : Fin 6),
      blake2bFixedH0Word kf = digestWord (blake2bDomainH0 df.val) ⟨kf.val, by omega⟩ := by
  decide

theorem blake2bFixedH0Word_eq_domain (d : ℕ) (hd : d < numBlake2bDomains) (k : Fin 6) :
    blake2bFixedH0Word k = digestWord (blake2bDomainH0 d) ⟨k.val, by omega⟩ :=
  blake2bFixedH0Word_eq_fin ⟨d, hd⟩ k

theorem packTableBlock_eq_pair64Block (packTable : ℕ → UInt64 × UInt64) (h : ℕ) :
    packTableBlock packTable h =
    pair64Block (packTableDigest packTable (8 * h)) (packTableDigest packTable (8 * h + 4)) := rfl

/-- Every `pid` appearing on `TAG_U64_PACK` strictly satisfies `pid.toNat < 8 * 2^(m-4) ≤ 2^26`,
preventing ANY Goldilocks wraparound on `pid + 1`, `pid + 2`, `pid + 3`! -/
theorem SharedBlake2bTrace.u64Pack_pid_lt {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {pid w0Lo w0Hi w1Lo w1Hi : Goldilocks}
    (hex : (-(Goldilocks.ofNat 4), tagU64Pack, [pid, w0Lo, w0Hi, w1Lo, w1Hi]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems ∨
      (1, tagU64Pack, [pid, w0Lo, w0Hi, w1Lo, w1Hi]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    pid.toNat < 8 * 2 ^ (m - 4) ∧ pid.toNat < 2 ^ 26 := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
  obtain ⟨hInit, p, hpid, _, _, _, _, hAll, _⟩ := T.u64Pack_exact hex
  obtain ⟨gM0, hsm0, hh0, _, _, _, _⟩ := hAll 0
  obtain ⟨hS, hhS, hS_eq, hgG, _, _, _, _⟩ := T.sM_pins_sG hsm0 0 0 0
  have hltS : macroIdx hS 0 < 2 ^ (m - 2) := by unfold macroIdx; omega
  have hsgNat : selG (traceToNat W (macroIdx hS 0)) = 1 := by
    simpa [traceToNat, hltS] using hgG
  have hGResNat : ∀ r ∈ gCallResiduals inv2_32Base (traceToNat W (macroIdx hS 0))
      (shiftInAt (traceToNat W) hS 0), r = Goldilocks.zero := by
    rw [show traceToNat W (macroIdx hS 0) = W ⟨macroIdx hS 0, hltS⟩ by simp [traceToNat, hltS]]
    have hsh : traceShiftIn W ⟨macroIdx hS 0, hltS⟩ = shiftInAt (traceToNat W) hS 0 := by
      unfold traceShiftIn
      have hd : (⟨macroIdx hS 0, hltS⟩ : Fin (2 ^ (m - 2))).val / 4 = hS := by dsimp [macroIdx]; omega
      have hmo : (⟨macroIdx hS 0, hltS⟩ : Fin (2 ^ (m - 2))).val % 4 = 0 := by dsimp [macroIdx]; omega
      rw [hd, hmo]
    rw [← hsh]; exact (T.hGRes ⟨macroIdx hS 0, hltS⟩ hgG).2
  have hPartNat : ∀ g : ℕ,
      (selG (traceToNat W g) = 0 ∨ selG (traceToNat W g) = 1) ∧
      (selBInit (traceToNat W g) = 0 ∨ selBInit (traceToNat W g) = 1) := fun g => by
    unfold traceToNat; split_ifs with hlt
    · exact ⟨(T.hPart ⟨g, hlt⟩).1, (T.hPart ⟨g, hlt⟩).2.1⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
  have h1le : 1 ≤ hS := (gCall_pred_sound (traceToNat W) hS ⟨0, by decide⟩ hsgNat hGResNat hPartNat).1
  have hhInit : hInit = Goldilocks.ofNat (hS - 1) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod (hh0 ▸ hS_eq)
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
    have hEqS : (hS : GoldilocksField) = ((hS - 1 : ℕ) : GoldilocksField) + 1 := by
      have : hS = (hS - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.cast_add, Nat.cast_one]
    have h1eq : (2 * (3 * (0 : Fin 4).val + (0 : Fin 3).val) + 1 + (0 : Fin 2).val : ℕ) = 1 := rfl
    rw [h1eq, Nat.cast_one, hEqS] at hz
    rw [toZMod_ofNat]; linear_combination hz
  have hpidEq : pid = Goldilocks.ofNat (8 * (hS - 1) + p.val) := by
    rw [← hpid, hhInit]; apply toZMod_injective
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    push_cast; ring
  have hltOrd : 8 * (hS - 1) + p.val < Goldilocks.order := by
    have := p.isLt; unfold Goldilocks.order; omega
  rw [hpidEq, gl_ofNat_toNat_eq_of_lt hltOrd]
  have := p.isLt; omega

/-- Zero-circularity `< 2^32` limb extraction for ANY `(1, tagB2Out, [h, l, lo0, hi0, lo4, hi4])`
client (uses ONLY `hB2OutOnly` + `hBFRes` + `hXorSound`, NOT `hU64PackOnly`!). -/
theorem tagB2Out_limbs_lt32 {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {rowItems : Fin (2 ^ (m - 2)) → List GlBusItem} {pubItems : List GlBusItem}
    (hwt : GlBusWellTyped ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).map GlBusItem.toModel))
    (hlenLt : ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length < Goldilocks.order)
    (hBFRes : ∀ g : Fin (2 ^ (m - 2)), selBFin (W g) = 1 →
      rowItems g = b2FinBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g))
    (hXorSound : ∀ {a b c : Goldilocks},
      (1, tagXor, [a, b, c]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems →
      a.toNat < 256 ∧ b.toNat < 256 ∧ c.toNat < 256 ∧ c.toNat = Nat.xor a.toNat b.toNat)
    (hNoPub : ∀ it ∈ pubItems, it.2.1 ≠ tagB2Out)
    (hB2OutOnly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagB2Out →
      it.1 = 1 ∨ it.1 = 0 ∨ selBFin (W g) = 1)
    {h l lo0 hi0 lo4 hi4 : Goldilocks}
    (hex : (1, tagB2Out, [h, l, lo0, hi0, lo4, hi4]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    lo0.toNat < 2 ^ 32 ∧ hi0.toNat < 2 ^ 32 ∧ lo4.toNat < 2 ^ 32 ∧ hi4.toNat < 2 ^ 32 := by
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, g, hgBF, hmemG⟩ :=
    glBus_exists_server_of_const_client hwt hbal tagB2Out (by decide)
      [h, l, lo0, hi0, lo4, hi4] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), selBFin (W g) = 1 ∧ it ∈ rowItems g)
      (Or.inl (by rw [h1_nat, one_mul]; exact hlenLt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          rcases hB2OutOnly g' it hm htag with h1' | h0' | hBF'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h0')
          · exact Or.inr (Or.inr ⟨g', hBF', hm⟩)
        · exact absurd htag (hNoPub it h2))
  have hitems := hBFRes g hgBF
  rw [hitems] at hmemG
  have hBF_out : it = (-(W g 0 17), tagB2Out,
      [halfRoundOfBits (xHiOfBool (bitsOfNat (m - 2) g.val)) - Goldilocks.ofNat 25,
       laneOfBits (xHiOfBool (bitsOfNat (m - 2) g.val)),
       lo32 (b2FinHOutLo (W g)), hi32 (b2FinHOutLo (W g)),
       lo32 (b2FinHOutHi (W g)), hi32 (b2FinHOutHi (W g))]) := by
    unfold b2FinBusItems at hmemG
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
  rw [hBF_out] at hvals
  dsimp only at hvals
  rcases List.cons.inj hvals with ⟨_, hvals⟩
  rcases List.cons.inj hvals with ⟨_, hvals⟩
  rcases List.cons.inj hvals with ⟨elo0, hvals⟩
  rcases List.cons.inj hvals with ⟨ehi0, hvals⟩
  rcases List.cons.inj hvals with ⟨elo4, hvals⟩
  rcases List.cons.inj hvals with ⟨ehi4, _⟩
  have hLoLt : ∀ j : Fin 8, (b2FinHOutLo (W g) j).toNat < 256 := fun j =>
    (hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      rw [hitems]; unfold b2FinBusItems
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))⟩)).2.2.1
  have hHiLt : ∀ j : Fin 8, (b2FinHOutHi (W g) j).toNat < 256 := fun j =>
    (hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      rw [hitems]; unfold b2FinBusItems
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))⟩)).2.2.1
  have hlo : ∀ (u : Fin 8 → Goldilocks), (∀ j, (u j).toNat < 256) →
      (lo32 u).toNat < 2 ^ 32 ∧ (hi32 u).toNat < 2 ^ 32 := fun u hu => by
    have hl : lo32 u = Goldilocks.ofNat (lo32Nat fun j => (u j).toNat) := toZMod_injective (by
      rw [toZMod_lo32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hh : hi32 u = Goldilocks.ofNat (hi32Nat fun j => (u j).toNat) := toZMod_injective (by
      rw [toZMod_hi32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hlt1 := lo32Nat_lt _ hu; have hlt2 := hi32Nat_lt _ hu
    rw [hl, hh, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
        gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    exact ⟨hlt1, hlt2⟩
  rw [← elo0, ← ehi0, ← elo4, ← ehi4]
  exact ⟨(hlo _ hLoLt).1, (hlo _ hLoLt).2, (hlo _ hHiLt).1, (hlo _ hHiLt).2⟩

/-- Polymorphic residual-list splitter (zero `Goldilocks` kernel unfolding!). -/
private theorem forall_mem_append_split {α : Type*} {P : α → Prop} {l1 l2 : List α}
    (h : ∀ x ∈ l1 ++ l2, P x) : (∀ x ∈ l1, P x) ∧ (∀ x ∈ l2, P x) :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩

/-! ## 2. `CoreAirBusCtx` & `WhirVerAirBusCtx` Contexts + `SharedBlake2bTrace` Instantiations -/

/-- Complete base-field AIR + LogUp-bus context for an extracted `CoreChipAir` v2 trace (`Hop 3`). -/
structure CoreAirBusCtx (m : ℕ) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (pubEntries : Array SignedPubEntry) where
  hm_ge    : 5 ≤ m
  hm_le    : m ≤ 27
  hPubLen  : pubEntries.size ≤ 32
  hPubBF   : ∀ e ∈ pubEntries.toList, signedPubEntryIsBaseField e
  hPubTags : ∀ e ∈ pubEntries.toList,
    e.tag = tagRomChain ∨ e.tag = tagMemInit ∨ e.tag = tagCpuExec ∨ e.tag = tagPubIo
  hRes     : ∀ g : Fin (2 ^ (m - 2)),
    ∀ r ∈ coreChipV2Residuals inv2_32Base inv2Base inv256Base
            (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g),
      r = Goldilocks.zero
  hBal     : Cryptix.CertiFRI.Stark.Model.Balanced
    ((coreTraceBusItems W ++ negSignedPubGlItems pubEntries).map GlBusItem.toModel)

/-- Complete base-field AIR + LogUp-bus context for an extracted `WhirVerAir` trace (`Hop 4`/`4a`/`4b`). -/
structure WhirVerAirBusCtx (m : ℕ) (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (pubEntries : Array SignedPubEntry) where
  hm_ge    : 5 ≤ m
  hm_le    : m ≤ 27
  hPubLen  : pubEntries.size ≤ 32
  hPubBF   : ∀ e ∈ pubEntries.toList, signedPubEntryIsBaseField e
  hPubTags : ∀ e ∈ pubEntries.toList,
    e.tag = tagRomChain ∨ e.tag = tagMemInit ∨ e.tag = tagFsmExec ∨ e.tag = tagPubIo
  hRes     : ∀ g : Fin (2 ^ (m - 2)),
    ∀ r ∈ whirVerAirResiduals inv2_32Base inv2Base inv256Base
            (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g),
      r = Goldilocks.zero
  hBal     : Cryptix.CertiFRI.Stark.Model.Balanced
    ((whirVerTraceBusItems phaseTable W ++ negSignedPubGlItems pubEntries).map GlBusItem.toModel)

private theorem ext5_embed_eq_one_iff (x : Goldilocks) :
    (GoldilocksExt5.embed x).toModel = 1 ↔ x = 1 := by
  rw [ext5_toModel_embed_gl, ← glM_one']
  exact ⟨glM_injective, fun h => h ▸ rfl⟩

private theorem ext5_embed_eq_zero_iff (x : Goldilocks) :
    (GoldilocksExt5.embed x).toModel = 0 ↔ x = 0 := by
  rw [ext5_toModel_embed_gl, ← glM_zero']
  exact ⟨glM_injective, fun h => h ▸ rfl⟩

private theorem ext5_embed_mul_eq_one_iff (a b : Goldilocks) :
    ((GoldilocksExt5.embed a).mul (GoldilocksExt5.embed b)).toModel = 1 ↔ a * b = 1 := by
  rw [ext5_toModel_mul, ext5_toModel_embed_gl, ext5_toModel_embed_gl, ← glM_mul, ← glM_one']
  exact ⟨glM_injective, fun h => h ▸ rfl⟩

private theorem ext5_embed_mul_eq_zero_iff (a b : Goldilocks) :
    ((GoldilocksExt5.embed a).mul (GoldilocksExt5.embed b)).toModel = 0 ↔ a * b = 0 := by
  rw [ext5_toModel_mul, ext5_toModel_embed_gl, ext5_toModel_embed_gl, ← glM_mul, ← glM_zero']
  exact ⟨glM_injective, fun h => h ▸ rfl⟩

/-! ### `CoreAirBusCtx` Residual Slicers & Selector One-Hot Bridge -/

namespace CoreAirBusCtx

variable {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}

theorem hwt (C : CoreAirBusCtx m W pubEntries) :
    GlBusWellTyped (coreTraceBusItems W ++ negSignedPubGlItems pubEntries) :=
  glBusWellTyped_append (coreTraceBusItems_wellTyped W) (negSignedPubGlItems_wellTyped pubEntries C.hPubBF)

theorem pubItems_len (C : CoreAirBusCtx m W pubEntries) :
    (negSignedPubGlItems pubEntries).length ≤ 32 := by
  unfold negSignedPubGlItems
  rw [List.length_map, Array.length_toList]; exact C.hPubLen

theorem pubItems_tag (C : CoreAirBusCtx m W pubEntries) {it : GlBusItem}
    (hit : it ∈ negSignedPubGlItems pubEntries) :
    it.2.1 = tagRomChain ∨ it.2.1 = tagMemInit ∨ it.2.1 = tagCpuExec ∨ it.2.1 = tagPubIo := by
  unfold negSignedPubGlItems at hit
  rcases List.mem_map.mp hit with ⟨e, he, rfl⟩
  exact C.hPubTags e he

theorem bus_length_lt (C : CoreAirBusCtx m W pubEntries) :
    (coreTraceBusItems W ++ negSignedPubGlItems pubEntries).length < Goldilocks.order := by
  have htr := (coreTraceBusItems_bounds W).1
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := C.hm_le; omega)
  have hord : 35 * 2 ^ 25 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hpub := C.pubItems_len
  rw [List.length_append]; omega

private theorem coreChipV2Residuals_split {EF : Type} [FieldOps EF] {inv32 inv2 inv256 : EF}
    {xHi : Array EF} {w : MacroRow EF} {sIn : ShiftIn EF} {P : EF → Prop}
    (h : ∀ r ∈ coreChipV2Residuals inv32 inv2 inv256 xHi w sIn, P r) :
    (∀ r ∈ coreBlake2bAirResiduals inv32 xHi w sIn, P r) ∧
    (∀ r ∈ cpuSharedResiduals w, P r) ∧
    (∀ r ∈ cpuAluResiduals w, P r) ∧
    (∀ r ∈ cpuMemExtResiduals w, P r) ∧
    (∀ r ∈ cpuIoResiduals w, P r) ∧
    (∀ r ∈ sRomResiduals w, P r) ∧
    (∀ r ∈ sMemResiduals w, P r) ∧
    (∀ r ∈ dMerkleResiduals w, P r) ∧
    (∀ r ∈ dPackResiduals inv2 inv256 w, P r) ∧
    (∀ r ∈ dChainResiduals w, P r) := by
  unfold coreChipV2Residuals at h
  have ⟨h, h9⟩ := forall_mem_append_split h
  have ⟨h, h8⟩ := forall_mem_append_split h
  have ⟨h, h7⟩ := forall_mem_append_split h
  have ⟨h, h6⟩ := forall_mem_append_split h
  have ⟨h, h5⟩ := forall_mem_append_split h
  have ⟨h, h4⟩ := forall_mem_append_split h
  have ⟨h, h3⟩ := forall_mem_append_split h
  have ⟨h, h2⟩ := forall_mem_append_split h
  have ⟨h0, h1⟩ := forall_mem_append_split h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem coreBlake2bAirResiduals_split {EF : Type} [FieldOps EF] {inv32 : EF}
    {xHi : Array EF} {w : MacroRow EF} {sIn : ShiftIn EF} {P : EF → Prop}
    (h : ∀ r ∈ coreBlake2bAirResiduals inv32 xHi w sIn, P r) :
    (∀ r ∈ coreGlobalSelectorResiduals w, P r) ∧
    (∀ r ∈ coreSTSubSelectorResiduals w, P r) ∧
    (∀ r ∈ gCallResiduals inv32 w sIn, P r) ∧
    (∀ r ∈ b2BoundaryWithPredResiduals xHi w sIn, P r) ∧
    (∀ r ∈ coreCarry4TableResiduals w, P r) := by
  unfold coreBlake2bAirResiduals at h
  have ⟨h, h4⟩ := forall_mem_append_split h
  have ⟨h, h3⟩ := forall_mem_append_split h
  have ⟨h, h2⟩ := forall_mem_append_split h
  have ⟨h0, h1⟩ := forall_mem_append_split h
  exact ⟨h0, h1, h2, h3, h4⟩

theorem hBlake2bRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ coreBlake2bAirResiduals inv2_32Base (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g),
      r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).1

theorem hGlobRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ coreGlobalSelectorResiduals (W g), r = Goldilocks.zero :=
  (coreBlake2bAirResiduals_split (C.hBlake2bRes g)).1

theorem hSubRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ coreSTSubSelectorResiduals (W g), r = Goldilocks.zero :=
  (coreBlake2bAirResiduals_split (C.hBlake2bRes g)).2.1

theorem hGRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ gCallResiduals inv2_32Base (W g) (traceShiftIn W g), r = Goldilocks.zero :=
  (coreBlake2bAirResiduals_split (C.hBlake2bRes g)).2.2.1

theorem hB2BndRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ b2BoundaryResiduals (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g), r = Goldilocks.zero := fun r hr =>
  (coreBlake2bAirResiduals_split (C.hBlake2bRes g)).2.2.2.1 r (mem_b2BoundaryWithPred_of_b2Boundary _ _ _ hr)

theorem hB2FinPredRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ b2FinPredResiduals (W g) (traceShiftIn W g), r = Goldilocks.zero := fun r hr =>
  (coreBlake2bAirResiduals_split (C.hBlake2bRes g)).2.2.2.1 r (mem_b2BoundaryWithPred_of_b2FinPred _ _ _ hr)

theorem hCarry4Res (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ coreCarry4TableResiduals (W g), r = Goldilocks.zero :=
  (coreBlake2bAirResiduals_split (C.hBlake2bRes g)).2.2.2.2

theorem hCpuSharedRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ cpuSharedResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.1

theorem hCpuAluRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ cpuAluResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.2.1

theorem hCpuMemExtRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ cpuMemExtResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.2.2.1

theorem hCpuIoRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ cpuIoResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.2.2.2.1

theorem hSRomRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ sRomResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.2.2.2.2.1

theorem hSMemRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ sMemResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.2.2.2.2.2.1

theorem hDMerkleRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ dMerkleResiduals (W g), r = Goldilocks.zero := (coreChipV2Residuals_split (C.hRes g)).2.2.2.2.2.2.2.1

theorem hDPackRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ dPackResiduals inv2Base inv256Base (W g), r = Goldilocks.zero :=
  (coreChipV2Residuals_split (C.hRes g)).2.2.2.2.2.2.2.2.1

theorem hDChainRes (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ dChainResiduals (W g), r = Goldilocks.zero :=
  (coreChipV2Residuals_split (C.hRes g)).2.2.2.2.2.2.2.2.2

/-- Exact selector values implied by `coreSelector_oneHot` on every macro-row `g`. -/
theorem mode_iff (C : CoreAirBusCtx m W pubEntries) (g : Fin (2 ^ (m - 2))) :
    let md := coreRowModeOf (W g)
    let w := W g
    (selE w = 0) ∧ (selTCore w = selT w) ∧
    (selG w = 1 ↔ md = .sG) ∧ (selG w = 0 ∨ selG w = 1) ∧
    (selBInit w = 1 ↔ md = .sBInit) ∧ (selBInit w = 0 ∨ selBInit w = 1) ∧
    (selBFin w = 1 ↔ md = .sBFin) ∧ (selBFin w = 0 ∨ selBFin w = 1) ∧
    (selTCore w * selSubLut w = 1 ↔ md = .sLut) ∧
    (selCpuAlu w = 1 ↔ md = .sCpuAlu) ∧
    (selCpuMemExt w = 1 ↔ md = .sCpuMemExt) ∧
    (selCpuIo w = 1 ↔ md = .sCpuIo) ∧
    (selRom w = 1 ↔ md = .sRom) ∧
    (selMem w = 1 ↔ md = .sMem) ∧
    (selDMerkle w = 1 ↔ md = .dMerkle) ∧
    (selDPack w = 1 ↔ md = .dPack) ∧
    (selDChain w = 1 ↔ md = .dChain) ∧
    (selDPub w = 1 ↔ md = .dPub) := by
  have hsE0 : selE (W g) = 0 := C.hGlobRes g _ (by unfold selE coreGlobalSelectorResiduals; simp)
  have hsTC : selTCore (W g) = selT (W g) := by
    unfold selTCore selT; rw [hsE0]
    apply toZMod_injective; simp [Goldilocks.toZMod_sub, Goldilocks.toZMod_zero]
  have hoh := coreSelector_oneHot (W g) (C.hGlobRes g) (C.hSubRes g)
  dsimp only at hoh
  obtain ⟨h1, h0⟩ := hoh
  let wE := mapMacroRow GoldilocksExt5.embed (W g)
  let sels : List GoldilocksExt5 :=
    [ selG wE, selBInit wE, selBFin wE,
      (selTCore wE).mul (selSubLut wE),
      (selTCore wE).mul (selTSub wE ⟨0, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨1, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨2, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨3, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨4, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨5, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨6, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨7, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨8, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨9, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨10, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨11, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨12, by decide⟩) ]
  have hM : ∀ (i : ℕ) (hi : i < 17) (x : Goldilocks) (k : CoreRowMode),
      k.idx = i → (sels[i]'hi).toModel = glM x →
      (x = 1 ↔ coreRowModeOf (W g) = k) ∧ (x = 0 ∨ x = 1) := fun i hi x k hk hx => by
    have hidx : i = (coreRowModeOf (W g)).idx ↔ coreRowModeOf (W g) = k := by
      rw [← hk]; cases coreRowModeOf (W g) <;> cases k <;> decide
    by_cases he : i = (coreRowModeOf (W g)).idx
    · have hm1 : (sels[i]'hi).toModel = 1 := by subst he; exact h1
      have hx1 : x = 1 := glM_injective ((hx.symm.trans hm1).trans glM_one'.symm)
      exact ⟨⟨fun _ => hidx.mp he, fun _ => hx1⟩, Or.inr hx1⟩
    · have hm0 : (sels[i]'hi).toModel = 0 := h0 i hi he
      have hx0 : x = 0 := glM_injective ((hx.symm.trans hm0).trans glM_zero'.symm)
      exact ⟨⟨fun h1' => absurd (hx0.symm.trans h1') (by decide), fun hc => absurd (hidx.mpr hc) he⟩, Or.inl hx0⟩
  have hTC : (selTCore wE).toModel = glM (selTCore (W g)) := by
    change ext5ToModelHom.toFun (selTCore wE) = glToModelHom.toFun (selTCore (W g))
    rw [ext5ToModelHom.map_selTCore, glToModelHom.map_selTCore, mapMacroRow_embed_toModel]
  have hLut : (selSubLut wE).toModel = glM (selSubLut (W g)) := by
    change ext5ToModelHom.toFun (selSubLut wE) = glToModelHom.toFun (selSubLut (W g))
    rw [ext5ToModelHom.map_selSubLut, glToModelHom.map_selSubLut, mapMacroRow_embed_toModel]
  have hProd : ∀ (j : Fin 13),
      ((selTCore wE).mul (selTSub wE j)).toModel = glM (selTCore (W g) * selTSub (W g) j) := fun j => by
    rw [ext5_toModel_mul, hTC, show selTSub wE j = GoldilocksExt5.embed (selTSub (W g) j) from rfl,
        ext5_toModel_embed_gl, ← glM_mul]
  have hProdLut :
      ((selTCore wE).mul (selSubLut wE)).toModel = glM (selTCore (W g) * selSubLut (W g)) := by
    rw [ext5_toModel_mul, hTC, hLut, ← glM_mul]
  have hG  := hM 0 (by decide) (selG (W g)) .sG rfl (ext5_toModel_embed_gl (selG (W g)))
  have hBI := hM 1 (by decide) (selBInit (W g)) .sBInit rfl (ext5_toModel_embed_gl (selBInit (W g)))
  have hBF := hM 2 (by decide) (selBFin (W g)) .sBFin rfl (ext5_toModel_embed_gl (selBFin (W g)))
  have hL  := hM 3 (by decide) (selTCore (W g) * selSubLut (W g)) .sLut rfl hProdLut
  have h0' := hM 4 (by decide) (selCpuAlu (W g)) .sCpuAlu rfl (hProd ⟨0, by decide⟩)
  have h1' := hM 5 (by decide) (selCpuMemExt (W g)) .sCpuMemExt rfl (hProd ⟨1, by decide⟩)
  have h2' := hM 6 (by decide) (selCpuIo (W g)) .sCpuIo rfl (hProd ⟨2, by decide⟩)
  have h3' := hM 7 (by decide) (selRom (W g)) .sRom rfl (hProd ⟨3, by decide⟩)
  have h4' := hM 8 (by decide) (selMem (W g)) .sMem rfl (hProd ⟨4, by decide⟩)
  have h9' := hM 13 (by decide) (selDMerkle (W g)) .dMerkle rfl (hProd ⟨9, by decide⟩)
  have h10' := hM 14 (by decide) (selDPack (W g)) .dPack rfl (hProd ⟨10, by decide⟩)
  have h11' := hM 15 (by decide) (selDChain (W g)) .dChain rfl (hProd ⟨11, by decide⟩)
  have h12' := hM 16 (by decide) (selDPub (W g)) .dPub rfl (hProd ⟨12, by decide⟩)
  exact ⟨hsE0, hsTC, hG.1, hG.2, hBI.1, hBI.2, hBF.1, hBF.2,
    hL.1, h0'.1, h1'.1, h2'.1, h3'.1, h4'.1, h9'.1, h10'.1, h11'.1, h12'.1⟩

theorem hXorSound (C : CoreAirBusCtx m W pubEntries) {a b c : Goldilocks}
    (hex : (1, tagXor, [a, b, c]) ∈ coreTraceBusItems W) :
    a.toNat < 256 ∧ b.toNat < 256 ∧ c.toNat < 256 ∧ c.toNat = Nat.xor a.toNat b.toNat := by
  refine tagXor_sound_of_bus (by have := C.hm_le; omega) (coreRowBusItems W) (negSignedPubGlItems pubEntries)
    C.hwt C.hBal (fun g => (coreRowBusItems_bounds W g).1) C.pubItems_len
    (fun it hit htag => by
      have ht := C.pubItems_tag hit
      rcases ht with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    (fun g it hit htag => ?_) hex
  unfold coreRowBusItems at hit; dsimp only at hit
  cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
  · unfold gCallBusItems at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · unfold b2InitBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · have heqB : eqLane ⟨1, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 0 0)
          ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 1 0) = 0 ∨
          eqLane ⟨1, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 0 0)
          ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 1 0) = 1 := by
        rw [xHiOfBool_bitsOfNat_getD g 0, xHiOfBool_bitsOfNat_getD g 1]
        have h0 := Nat.mod_lt (g.val >>> 0) (by decide : 0 < 2)
        have h1 := Nat.mod_lt (g.val >>> 1) (by decide : 0 < 2)
        have c0 : (g.val >>> 0) % 2 = 0 ∨ (g.val >>> 0) % 2 = 1 := by omega
        have c1 : (g.val >>> 1) % 2 = 0 ∨ (g.val >>> 1) % 2 = 1 := by omega
        rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rw [c0, c1] <;> decide
      rcases heqB with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    all_goals (dsimp only at htag; exact absurd htag (by decide))
  · unfold b2FinBusItems at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · unfold tableBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨j, _, rfl⟩ | (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨j.val, by omega⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨14, by decide⟩, rfl⟩)
    · dsimp only at htag; exact absurd htag (by decide)
    · exact Or.inr (Or.inr ⟨⟨15, by decide⟩, rfl⟩)
    · dsimp only at htag; exact absurd htag (by decide)
  · unfold cpuAluBusItems cpuSharedBusItems at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · unfold cpuMemExtBusItems cpuSharedBusItems at hit
    rcases List.mem_append.mp hit with hsh | hme
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
      rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
      rcases hme with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      all_goals
        have hme1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        have hbo : ∀ k : Fin 8, W g 2 ⟨9 + k.val, by omega⟩ = 0 ∨ W g 2 ⟨9 + k.val, by omega⟩ = 1 := fun k => by
          have hk : selCpuMemExt (W g) * W g 2 ⟨9 + k.val, by omega⟩ * (W g 2 ⟨9 + k.val, by omega⟩ - 1) = Goldilocks.zero :=
            C.hCpuMemExtRes g _ (by
              unfold cpuMemExtResiduals
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))))
          exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hme1 (toZMod_injective (by
            have hz := congrArg Goldilocks.toZMod hk; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
        have hsum : ((List.finRange 8).map fun k : Fin 8 => W g 2 ⟨9 + k.val, by omega⟩).sum = 1 := by
          have hs0 : selCpuMemExt (W g) * ((W g 2 9 + W g 2 10 + W g 2 11 + W g 2 12 +
              W g 2 13 + W g 2 14 + W g 2 15 + W g 2 16) - 1) = Goldilocks.zero :=
            C.hCpuMemExtRes g _ (by
              unfold cpuMemExtResiduals
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ List.mem_cons_self))))
          have hs1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hme1 hs0)
          rw [gl_sum_fin8_eq]
          exact hs1
        obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) (fun k : Fin 8 => W g 2 ⟨9 + k.val, by omega⟩) hbo hsum
        have hev : ∀ k : Fin 8, W g 2 ⟨9 + k.val, by omega⟩ = if k = k0 then 1 else 0 := fun k => by
          by_cases h : k = k0
          · subst h; simp [hk1]
          · simp [h, hk0 k h]
        dsimp only
        change W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
          W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ + (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ +
          W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩) = 1 ∨ _
        rw [hev 0, hev 1, hev 2, hev 3, hev 4]
        fin_cases k0 <;> first | exact Or.inl (by decide) | exact Or.inr (Or.inl (by decide))
  · unfold cpuIoBusItems cpuSharedBusItems at hit
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · unfold sRomBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · unfold sMemBusItems at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
  · unfold dPackBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · dsimp only at htag; exact absurd htag (by decide)
    · have hdp := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hr3 : selDPack (W g) * W g 2 3 * (W g 2 3 - 1) = Goldilocks.zero :=
        C.hDPackRes g _ (by
          unfold dPackResiduals dPackResidualsWith
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨3, by decide⟩, List.mem_finRange _, rfl⟩))
      rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdp (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hr3
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · dsimp only at htag; exact absurd htag (by decide)
  · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

theorem hCarry4Sound (C : CoreAirBusCtx m W pubEntries) {v0 v1 v2 v3 : Goldilocks}
    (hex : (1, tagCarry4, [v0, v1, v2, v3]) ∈ coreTraceBusItems W) :
    ∃ c0 c1 c2 c3 : ℕ, c0 ≤ 2 ∧ c1 ≤ 2 ∧ c2 ≤ 2 ∧ c3 ≤ 2 ∧
      v0 = Goldilocks.ofNat c0 ∧ v1 = Goldilocks.ofNat c1 ∧
      v2 = Goldilocks.ofNat c2 ∧ v3 = Goldilocks.ofNat c3 := by
  refine tagCarry4_sound_of_bus (by have := C.hm_le; omega) (coreRowBusItems W) (negSignedPubGlItems pubEntries)
    C.hwt C.hBal (fun g => (coreRowBusItems_bounds W g).1) C.pubItems_len
    (fun it hit htag => by
      have ht := C.pubItems_tag hit
      rcases ht with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    (fun g it hit htag => ?_) hex
  unfold coreRowBusItems at hit; dsimp only at hit
  cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
  · unfold gCallBusItems at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
  · unfold tableBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨_, _, rfl⟩ | (rfl | rfl | rfl | rfl)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · have hLut1 : selTCore (W g) * selSubLut (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.2.2.1.mpr hmd
      have hbit : ∀ k : Fin 8, W g 1 ⟨k.val, by omega⟩ = 0 ∨ W g 1 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hk : (selTCore (W g) * selSubLut (W g)) * W g 1 ⟨k.val, by omega⟩ * (W g 1 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          C.hCarry4Res g _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hLut1 (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hk; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      have hpair : ∀ r : Fin 4, ∃ c : ℕ, c ≤ 2 ∧
          W g 1 ⟨2 * r.val, by omega⟩ + W g 1 ⟨2 * r.val + 1, by omega⟩ = Goldilocks.ofNat c := fun r => by
        rcases hbit ⟨2 * r.val, by omega⟩ with h0 | h0 <;> rcases hbit ⟨2 * r.val + 1, by omega⟩ with h1 | h1
        · exact ⟨0, by decide, by rw [h0, h1]; decide⟩
        · exact ⟨1, by decide, by rw [h0, h1]; decide⟩
        · exact ⟨1, by decide, by rw [h0, h1]; decide⟩
        · exact ⟨2, by decide, by rw [h0, h1]; decide⟩
      obtain ⟨c0, h0, e0⟩ := hpair 0; obtain ⟨c1, h1, e1⟩ := hpair 1
      obtain ⟨c2, h2, e2⟩ := hpair 2; obtain ⟨c3, h3, e3⟩ := hpair 3
      change W g 1 0 + W g 1 1 = Goldilocks.ofNat c0 at e0
      change W g 1 2 + W g 1 3 = Goldilocks.ofNat c1 at e1
      change W g 1 4 + W g 1 5 = Goldilocks.ofNat c2 at e2
      change W g 1 6 + W g 1 7 = Goldilocks.ofNat c3 at e3
      exact Or.inr (Or.inr ⟨c0, c1, c2, c3, h0, h1, h2, h3, by dsimp only; rw [e0, e1, e2, e3]⟩)
  · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

theorem hV7CircSound (C : CoreAirBusCtx m W pubEntries) {domId h6Lo h6Hi h7Lo h7Hi : Goldilocks}
    (hex : (1, tagV7Circ, [0, domId, h6Lo, h6Hi, h7Lo, h7Hi]) ∈ coreTraceBusItems W) :
    domId.toNat < numBlake2bDomains ∧
    let h0 := blake2bDomainH0 domId.toNat
    h6Lo = Goldilocks.ofNat (h0.w6.toNat % 2 ^ 32) ∧
    h6Hi = Goldilocks.ofNat (h0.w6.toNat / 2 ^ 32) ∧
    h7Lo = Goldilocks.ofNat (h0.w7.toNat % 2 ^ 32) ∧
    h7Hi = Goldilocks.ofNat (h0.w7.toNat / 2 ^ 32) := by
  refine tagV7Circ_sound_of_bus (by have := C.hm_le; omega) (coreRowBusItems W) (negSignedPubGlItems pubEntries)
    C.hwt C.hBal (fun g => (coreRowBusItems_bounds W g).1) C.pubItems_len
    (fun it hit htag => by
      have ht := C.pubItems_tag hit
      rcases ht with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    (fun g it hit htag => ?_) hex
  unfold coreRowBusItems at hit; dsimp only at hit
  cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
  · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
  · unfold tableBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨_, _, rfl⟩ | (rfl | rfl | rfl | rfl)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · exact Or.inr (Or.inr rfl)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
  · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
  · unfold dChainBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals try (dsimp only at htag; exact absurd htag (by decide))
    have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hfl : selDChain (W g) * W g 2 4 * (W g 2 4 - 1) = Goldilocks.zero :=
      C.hDChainRes g _ (by
        unfold dChainResiduals dChainResidualsWith
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨W g 2 4, by simp, rfl⟩)))
    rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdc (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hfl
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h1
  · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

/-- Helper: extract the `dChain` Boolean flags (`f0, isFirst, hasStateMsg, isRomBlk, hasB2In ∈ {0, 1}`). -/
theorem dChain_flags_bool {w : MacroRow Goldilocks} {selDc : Goldilocks}
    (hsDc : selDc = 1) (hres : ∀ r ∈ dChainResidualsWith selDc w, r = Goldilocks.zero) :
    (w 2 1 = 0 ∨ w 2 1 = 1) ∧ (w 2 4 = 0 ∨ w 2 4 = 1) ∧ (w 2 5 = 0 ∨ w 2 5 = 1) ∧
    (w 2 6 = 0 ∨ w 2 6 = 1) ∧ (w 2 7 = 0 ∨ w 2 7 = 1) ∧
    (w 2 13 = 0 ∨ w 2 13 = 1) ∧ (w 2 14 = 0 ∨ w 2 14 = 1) := by
  have hfl : ∀ fl ∈ [w 2 1, w 2 4, w 2 5, w 2 6, w 2 7, w 2 13, w 2 14], fl = 0 ∨ fl = 1 := fun fl hfl => by
    have hr : selDc * fl * (fl - 1) = Goldilocks.zero :=
      hres _ (by unfold dChainResidualsWith; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨fl, hfl, rfl⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsDc (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  exact ⟨hfl _ (by simp), hfl _ (by simp), hfl _ (by simp), hfl _ (by simp),
         hfl _ (by simp), hfl _ (by simp), hfl _ (by simp)⟩

/-- Instantiate `SharedBlake2bTrace` directly from `CoreAirBusCtx`! -/
def toSharedBlake2b (C : CoreAirBusCtx m W pubEntries) :
    SharedBlake2bTrace m W (coreRowBusItems W) (negSignedPubGlItems pubEntries) where
  hm_ge := C.hm_ge
  hm_le := C.hm_le
  hwt := C.hwt
  hbal := C.hBal
  hlenRow := fun g => (coreRowBusItems_bounds W g).1
  hlenPub := C.pubItems_len
  hPart := fun g => by
    have hmi := C.mode_iff g
    refine ⟨hmi.2.2.2.1, hmi.2.2.2.2.2.1, hmi.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩; have a := hmi.2.2.1.mp h1; have b := hmi.2.2.2.2.1.mp h2; rw [a] at b; cases b
    · rintro ⟨h1, h2⟩; have a := hmi.2.2.1.mp h1; have b := hmi.2.2.2.2.2.2.1.mp h2; rw [a] at b; cases b
    · rintro ⟨h1, h2⟩; have a := hmi.2.2.2.2.1.mp h1; have b := hmi.2.2.2.2.2.2.1.mp h2; rw [a] at b; cases b
  hGRes := fun g hsg =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [(C.mode_iff g).2.2.1.mp hsg], C.hGRes g⟩
  hBIRes := fun g hsbi =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [(C.mode_iff g).2.2.2.2.1.mp hsbi], C.hB2BndRes g⟩
  hBFRes := fun g hsbf =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [(C.mode_iff g).2.2.2.2.2.2.1.mp hsbf], C.hB2BndRes g, C.hB2FinPredRes g⟩
  hXorSound := fun hex => C.hXorSound hex
  hCarry4 := fun hex => C.hCarry4Sound hex
  hV7Circ := fun hex => C.hV7CircSound hex
  hNoPubInt := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hB2HCarryOnly := fun g it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact Or.inl ((C.mode_iff g).2.2.2.2.1.mpr hmd)
    · exact Or.inr ((C.mode_iff g).2.2.2.2.2.2.1.mpr hmd)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hB2InOnly := fun g it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · unfold gCallBusItems at hit
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
      all_goals (dsimp only at htag; exact absurd htag (by decide))
    · exact Or.inr (Or.inr ((C.mode_iff g).2.2.2.2.1.mpr hmd))
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · unfold dMerkleBusItems at hit
      generalize digest64Words (blake2bDomainH0 5) = hW at hit
      generalize digest64Words (blake2bDomainH0 11) = hV at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · unfold dChainBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      all_goals
        have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        have hb7 := (dChain_flags_bool hdc (C.hDChainRes g)).2.2.2.2.1
        rcases hb7 with h0 | h1
        · exact Or.inr (Or.inl (by dsimp only; rw [h0]; decide))
        · exact Or.inl (by dsimp only; rw [h1])
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hB2OutOnly := fun g it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact Or.inr (Or.inr ((C.mode_iff g).2.2.2.2.2.2.1.mpr hmd))
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · unfold cpuIoBusItems cpuSharedBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hio := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hb : selCpuIo (W g) * W g 2 6 * (W g 2 6 - 1) = Goldilocks.zero :=
        C.hCpuIoRes g _ (by
          unfold cpuIoResiduals
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨6, by decide⟩, List.mem_finRange _, rfl⟩))
      rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hb; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · unfold dMerkleBusItems at hit
      generalize digest64Words (blake2bDomainH0 5) = hW at hit
      generalize digest64Words (blake2bDomainH0 11) = hV at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · unfold dChainBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hfl := dChain_flags_bool hdc (C.hDChainRes g)
      have h1sub7 : ((1 : Goldilocks) - W g 2 7) * W g 2 4 = Goldilocks.zero :=
        gl_mul_eq_zero_of_one hdc (toZMod_injective (by
          have hr : selDChain (W g) * ((1 : Goldilocks) - W g 2 7) * W g 2 4 = Goldilocks.zero :=
            C.hDChainRes g _ (by unfold dChainResiduals dChainResidualsWith; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
        · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
        · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
      · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
        · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
        · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
      · rcases hfl.2.2.1 with h5 | h5
        · exact Or.inr (Or.inl h5)
        · exact Or.inl h5
      · rcases hfl.2.2.1 with h5 | h5
        · exact Or.inr (Or.inl h5)
        · exact Or.inl h5
    · unfold dPubBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  isSM := fun g q =>
    (q = 0 ∧ coreRowModeOf (W g) = .sM0) ∨ (q = 1 ∧ coreRowModeOf (W g) = .sM1) ∨
    (q = 2 ∧ coreRowModeOf (W g) = .sM2) ∨ (q = 3 ∧ coreRowModeOf (W g) = .sM3)
  hSMDec := fun _ _ => inferInstance
  hSMDisj := fun g q1 q2 h1 h2 => by
    rcases h1 with ⟨rfl, m1⟩ | ⟨rfl, m1⟩ | ⟨rfl, m1⟩ | ⟨rfl, m1⟩ <;>
    rcases h2 with ⟨rfl, m2⟩ | ⟨rfl, m2⟩ | ⟨rfl, m2⟩ | ⟨rfl, m2⟩ <;>
    first | rfl | (rw [m1] at m2; cases m2)
  hSMItems := fun g q hsm => by
    unfold coreRowBusItems; dsimp only
    rcases hsm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> rw [hm] <;> rfl
  hMsgPairOnly := fun g it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact Or.inl ((C.mode_iff g).2.2.1.mpr hmd)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hU64PackOnly := fun g it hit htag => by
    -- Helper: `< 2^32` for any `lo32`/`hi32` of `< 256` bytes, AND `tagB2Out_limbs_lt32`!
    have hB2OutLt : ∀ {h l a0 a1 a2 a3 : Goldilocks},
        (1, tagB2Out, [h, l, a0, a1, a2, a3]) ∈ coreTraceBusItems W →
        a0.toNat < 2 ^ 32 ∧ a1.toNat < 2 ^ 32 ∧ a2.toNat < 2 ^ 32 ∧ a3.toNat < 2 ^ 32 := by
      intro h l a0 a1 a2 a3 hex
      refine tagB2Out_limbs_lt32 C.hwt C.hBal C.bus_length_lt
        (fun g' hbf => by unfold coreRowBusItems; dsimp only; rw [(C.mode_iff g').2.2.2.2.2.2.1.mp hbf])
        (fun hex' => C.hXorSound hex')
        (fun it' hit' => by rcases C.pubItems_tag hit' with h | h | h | h <;> rw [h] <;> decide)
        (fun g' it' hit' htag' => by
          unfold coreRowBusItems at hit'; dsimp only at hit'
          cases hm : coreRowModeOf (W g') <;> rw [hm] at hit'
          · exact absurd htag' (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit')
          · exact Or.inr (Or.inr ((C.mode_iff g').2.2.2.2.2.2.1.mpr hm))
          · exact absurd htag' (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit')
          · unfold cpuIoBusItems cpuSharedBusItems at hit'
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit'
            rcases hit' with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
            all_goals try (dsimp only at htag'; exact absurd htag' (by decide))
            have hio := (C.mode_iff g').2.2.2.2.2.2.2.2.2.2.2.1.mpr hm
            have hb : selCpuIo (W g') * W g' 2 6 * (W g' 2 6 - 1) = Goldilocks.zero :=
              C.hCpuIoRes g' _ (by unfold cpuIoResiduals; exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨6, by decide⟩, List.mem_finRange _, rfl⟩))
            rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
              have hz := congrArg Goldilocks.toZMod hb; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
            · exact Or.inr (Or.inl h0)
            · exact Or.inl h1
          · exact absurd htag' (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · unfold dMerkleBusItems at hit'
            generalize digest64Words (blake2bDomainH0 5) = hW at hit'
            generalize digest64Words (blake2bDomainH0 11) = hV at hit'
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit'
            rcases hit' with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
            all_goals first | (dsimp only at htag'; exact absurd htag' (by decide)) | exact Or.inl rfl
          · exact absurd htag' (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit')
          · unfold dChainBusItems at hit'
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit'
            have hdc := (C.mode_iff g').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hm
            have hfl := dChain_flags_bool hdc (C.hDChainRes g')
            have h1sub7 : ((1 : Goldilocks) - W g' 2 7) * W g' 2 4 = Goldilocks.zero :=
              gl_mul_eq_zero_of_one hdc (toZMod_injective (by
                have hr : selDChain (W g') * ((1 : Goldilocks) - W g' 2 7) * W g' 2 4 = Goldilocks.zero :=
                  C.hDChainRes g' _ (by unfold dChainResiduals dChainResidualsWith; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
            rcases hit' with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
            all_goals try (dsimp only at htag'; exact absurd htag' (by decide))
            · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
              · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
              · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
            · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
              · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
              · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
            · rcases hfl.2.2.1 with h5 | h5
              · exact Or.inr (Or.inl h5)
              · exact Or.inl h5
            · rcases hfl.2.2.1 with h5 | h5
              · exact Or.inr (Or.inl h5)
              · exact Or.inl h5
          · unfold dPubBusItems at hit'
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit'
            rcases hit' with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
            all_goals first | (dsimp only at htag'; exact absurd htag' (by decide)) | exact Or.inl rfl) hex
    have hLoHiLt : ∀ (u : Fin 8 → Goldilocks), (∀ j, (u j).toNat < 256) →
        (lo32 u).toNat < 2 ^ 32 ∧ (hi32 u).toNat < 2 ^ 32 := fun u hu => by
      have hl : lo32 u = Goldilocks.ofNat (lo32Nat fun j => (u j).toNat) := toZMod_injective (by
        rw [toZMod_lo32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
      have hh : hi32 u = Goldilocks.ofNat (hi32Nat fun j => (u j).toNat) := toZMod_injective (by
        rw [toZMod_hi32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
      have h1 := lo32Nat_lt _ hu; have h2 := hi32Nat_lt _ hu
      rw [hl, hh, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
          gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      exact ⟨h1, h2⟩
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit)
    · -- `sRom`: `w0Lo`, `w 0 0` (`pc = w 0 1 + 256 * w 0 2`), `lo32 ib`, `hi32 ib` ALL `< 2^32`!
      unfold sRomBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hxb : ∀ idx : Fin 14,
          (#[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
            W g 1 ⟨(0 : Fin 8).val, by omega⟩, W g 1 ⟨(1 : Fin 8).val, by omega⟩,
            W g 1 ⟨(2 : Fin 8).val, by omega⟩, W g 1 ⟨(3 : Fin 8).val, by omega⟩,
            W g 1 ⟨(4 : Fin 8).val, by omega⟩, W g 1 ⟨(5 : Fin 8).val, by omega⟩,
            W g 1 ⟨(6 : Fin 8).val, by omega⟩, W g 1 ⟨(7 : Fin 8).val, by omega⟩][idx.val]!).toNat < 256 := fun idx => by
        have hm : (1, tagXor, [#[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
            W g 1 ⟨(0 : Fin 8).val, by omega⟩, W g 1 ⟨(1 : Fin 8).val, by omega⟩,
            W g 1 ⟨(2 : Fin 8).val, by omega⟩, W g 1 ⟨(3 : Fin 8).val, by omega⟩,
            W g 1 ⟨(4 : Fin 8).val, by omega⟩, W g 1 ⟨(5 : Fin 8).val, by omega⟩,
            W g 1 ⟨(6 : Fin 8).val, by omega⟩, W g 1 ⟨(7 : Fin 8).val, by omega⟩][idx.val]!, 0,
            #[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
            W g 1 ⟨(0 : Fin 8).val, by omega⟩, W g 1 ⟨(1 : Fin 8).val, by omega⟩,
            W g 1 ⟨(2 : Fin 8).val, by omega⟩, W g 1 ⟨(3 : Fin 8).val, by omega⟩,
            W g 1 ⟨(4 : Fin 8).val, by omega⟩, W g 1 ⟨(5 : Fin 8).val, by omega⟩,
            W g 1 ⟨(6 : Fin 8).val, by omega⟩, W g 1 ⟨(7 : Fin 8).val, by omega⟩][idx.val]!]) ∈ coreRowBusItems W g := by
          unfold coreRowBusItems; dsimp only; rw [hmd]; unfold sRomBusItems
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨idx.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hp : idx.val % 2 = 0
          · left; have h2 : 2 * (idx.val / 2) = idx.val := by omega
            simp only [h2]
          · right; have h2 : 2 * (idx.val / 2) + 1 = idx.val := by omega
            simp only [h2]
        exact (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hm⟩)).1
      have hrom := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hpcEq : W g 0 0 = W g 0 1 + fieldOfNat 256 * W g 0 2 :=
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hrom (C.hSRomRes g _ (by unfold sRomResiduals; exact List.mem_cons_self)))
      have hpcLt : (W g 0 0).toNat < 2 ^ 32 := by
        have h1 : (W g 0 1).toNat < 256 := hxb 0
        have h2 : (W g 0 2).toNat < 256 := hxb 1
        have hEq : W g 0 0 = Goldilocks.ofNat ((W g 0 1).toNat + 256 * (W g 0 2).toNat) := by
          apply toZMod_injective; rw [hpcEq, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
          rw [gl_toNat_eq_toZMod_val, gl_toNat_eq_toZMod_val]; push_cast; simp
        rw [hEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
      have hw0LoLt : (W g 0 9 + Goldilocks.ofNat 256 * W g 0 10 + Goldilocks.ofNat 65536 * W g 0 11 +
          Goldilocks.ofNat 16777216 * W g 0 12).toNat < 2 ^ 32 := by
        have b0 : (W g 0 9).toNat < 256 := hxb 2
        have b1 : (W g 0 10).toNat < 256 := hxb 3
        have b2 : (W g 0 11).toNat < 256 := hxb 4
        have b3 : (W g 0 12).toNat < 256 := hxb 5
        have hEq : W g 0 9 + Goldilocks.ofNat 256 * W g 0 10 + Goldilocks.ofNat 65536 * W g 0 11 +
            Goldilocks.ofNat 16777216 * W g 0 12 =
            Goldilocks.ofNat ((W g 0 9).toNat + 256 * (W g 0 10).toNat + 65536 * (W g 0 11).toNat + 16777216 * (W g 0 12).toNat) := by
          apply toZMod_injective
          simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, gl_toNat_eq_toZMod_val]
          push_cast; simp
        rw [hEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
      have hibLt : ∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256 := fun j => by
        have hj := hxb ⟨6 + j.val, by omega⟩
        fin_cases j <;> exact hj
      have ⟨hilo, hihi⟩ := hLoHiLt (fun j => W g 1 ⟨j.val, by omega⟩) hibLt
      exact Or.inr (Or.inr ⟨rfl, _, _, _, _, _, rfl, hw0LoLt, hpcLt, hilo, hihi⟩)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact Or.inl ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inl ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · -- `dMerkle`: all 16 `w 0 0..15` & `w 1 0..15` come from `pLeft`/`pRight` `TAG_B2_OUT` → `< 2^32`!
      have hL_lt : ∀ k : Fin 4, (W g 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32 ∧
          (W g 0 ⟨8 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
          (W g 0 ⟨4 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
          (W g 0 ⟨12 + k.val, by omega⟩).toNat < 2 ^ 32 := fun k =>
        hB2OutLt (h := W g 2 0) (l := Goldilocks.ofNat k.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold coreRowBusItems; dsimp only; rw [hmd]; unfold dMerkleBusItems
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hp : k.val % 2 = 0
          · left; have h2 : 2 * (k.val / 2) = k.val := by omega
            simp only [h2]
          · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
            simp only [h2]⟩)
      have hR_lt : ∀ k : Fin 4, (W g 1 ⟨k.val, by omega⟩).toNat < 2 ^ 32 ∧
          (W g 1 ⟨8 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
          (W g 1 ⟨4 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
          (W g 1 ⟨12 + k.val, by omega⟩).toNat < 2 ^ 32 := fun k =>
        hB2OutLt (h := W g 2 1) (l := Goldilocks.ofNat k.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold coreRowBusItems; dsimp only; rw [hmd]; unfold dMerkleBusItems
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hp : k.val % 2 = 0
          · left; have h2 : 2 * (k.val / 2) = k.val := by omega
            simp only [h2]
          · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
            simp only [h2]⟩)
      have hW0Lt : ∀ i : Fin 8, (W g 0 ⟨i.val, by omega⟩).toNat < 2 ^ 32 ∧ (W g 0 ⟨8 + i.val, by omega⟩).toNat < 2 ^ 32 := fun i => by
        by_cases h4 : i.val < 4
        · exact ⟨(hL_lt ⟨i.val, h4⟩).1, (hL_lt ⟨i.val, h4⟩).2.1⟩
        · have h := hL_lt ⟨i.val - 4, by omega⟩
          have he : 4 + (i.val - 4) = i.val := by omega
          have he2 : 12 + (i.val - 4) = 8 + i.val := by omega
          simpa [he, he2] using And.intro h.2.2.1 h.2.2.2
      have hW1Lt : ∀ i : Fin 8, (W g 1 ⟨i.val, by omega⟩).toNat < 2 ^ 32 ∧ (W g 1 ⟨8 + i.val, by omega⟩).toNat < 2 ^ 32 := fun i => by
        by_cases h4 : i.val < 4
        · exact ⟨(hR_lt ⟨i.val, h4⟩).1, (hR_lt ⟨i.val, h4⟩).2.1⟩
        · have h := hR_lt ⟨i.val - 4, by omega⟩
          have he : 4 + (i.val - 4) = i.val := by omega
          have he2 : 12 + (i.val - 4) = 8 + i.val := by omega
          simpa [he, he2] using And.intro h.2.2.1 h.2.2.2
      unfold dMerkleBusItems at hit
      generalize digest64Words (blake2bDomainH0 5) = hW at hit
      generalize digest64Words (blake2bDomainH0 11) = hV at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨s, _, rfl | rfl⟩) | ⟨s, _, rfl | rfl⟩) | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · exact Or.inr (Or.inr ⟨rfl, _, _, _, _, _, rfl,
          (hW0Lt ⟨2 * (2 * s.val), by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val), by omega⟩).2,
          (hW0Lt ⟨2 * (2 * s.val) + 1, by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val) + 1, by omega⟩).2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, _, _, _, _, rfl,
          (hW0Lt ⟨2 * (2 * s.val + 1), by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val + 1), by omega⟩).2,
          (hW0Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, _, _, _, _, rfl,
          (hW1Lt ⟨2 * (2 * s.val), by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val), by omega⟩).2,
          (hW1Lt ⟨2 * (2 * s.val) + 1, by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val) + 1, by omega⟩).2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, _, _, _, _, rfl,
          (hW1Lt ⟨2 * (2 * s.val + 1), by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val + 1), by omega⟩).2,
          (hW1Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).2⟩)
    · -- `dPack`: `w 2 0 + w 2 4 ∈ {0, 1}`, and all 16 bytes `< 256` from `dPack` `TAG_XOR`!
      unfold dPackBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hdp := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hbLt : ∀ k : Fin 16, (W g 0 ⟨k.val, by omega⟩).toNat < 256 := fun k =>
        (C.hXorSound (a := W g 0 ⟨k.val, by omega⟩) (b := 0) (c := W g 0 ⟨k.val, by omega⟩) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold coreRowBusItems; dsimp only; rw [hmd]; unfold dPackBusItems
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hp : k.val % 2 = 0
          · left; have h2 : 2 * (k.val / 2) = k.val := by omega
            simp only [h2]
          · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
            simp only [h2]⟩)).1
      have ⟨h0lo, h0hi⟩ := hLoHiLt (fun j => W g 0 ⟨j.val, by omega⟩) (fun j => hbLt ⟨j.val, by omega⟩)
      have ⟨h1lo, h1hi⟩ := hLoHiLt (fun j => W g 0 ⟨8 + j.val, by omega⟩) (fun j => hbLt ⟨8 + j.val, by omega⟩)
      have hmoh : ∀ k : Fin 5, W g 2 ⟨k.val, by omega⟩ = 0 ∨ W g 2 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hr : selDPack (W g) * W g 2 ⟨k.val, by omega⟩ * (W g 2 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          C.hDPackRes g _ (by unfold dPackResiduals dPackResidualsWith; exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdp (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      have hsum : W g 2 0 + W g 2 1 + W g 2 2 + W g 2 3 + W g 2 4 = 1 :=
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hdp (C.hDPackRes g _ (by
          unfold dPackResiduals dPackResidualsWith; exact List.mem_append_right _ List.mem_cons_self)))
      rcases hmoh 0 with m0 | m0 <;> rcases hmoh 4 with m4 | m4
      · change W g 2 0 = _ at m0; change W g 2 4 = _ at m4
        exact Or.inr (Or.inl (by dsimp only; rw [m0, m4]; decide))
      · change W g 2 0 = _ at m0; change W g 2 4 = _ at m4
        exact Or.inr (Or.inr ⟨by dsimp only; rw [m0, m4]; decide, _, _, _, _, _, rfl, h0lo, h0hi, h1lo, h1hi⟩)
      · change W g 2 0 = _ at m0; change W g 2 4 = _ at m4
        exact Or.inr (Or.inr ⟨by dsimp only; rw [m0, m4]; decide, _, _, _, _, _, rfl, h0lo, h0hi, h1lo, h1hi⟩)
      · exfalso
        rcases hmoh 1 with m1 | m1 <;> rcases hmoh 2 with m2 | m2 <;> rcases hmoh 3 with m3 | m3
        all_goals (change W g 2 0 = _ at m0; change W g 2 1 = _ at m1; change W g 2 2 = _ at m2; change W g 2 3 = _ at m3; change W g 2 4 = _ at m4; rw [m0, m1, m2, m3, m4] at hsum; exact absurd hsum (by decide))
    · -- `dChain`: `hasStateMsg = w 2 5 ∈ {0, 1}`; when `= 1`, all 16 `w 1 0..15` come from `pStOut` `TAG_B2_OUT`!
      unfold dChainBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨p, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      rcases (dChain_flags_bool hdc (C.hDChainRes g)).2.2.1 with h5 | h5
      · exact Or.inr (Or.inl (by dsimp only; rw [h5]; decide))
      · have hStLt : ∀ l : Fin 4, (W g 1 ⟨2 * l.val, by omega⟩).toNat < 2 ^ 32 ∧
            (W g 1 ⟨2 * l.val + 1, by omega⟩).toNat < 2 ^ 32 ∧
            (W g 1 ⟨2 * (4 + l.val), by omega⟩).toNat < 2 ^ 32 ∧
            (W g 1 ⟨2 * (4 + l.val) + 1, by omega⟩).toNat < 2 ^ 32 := fun l =>
          hB2OutLt (h := W g 2 9) (l := Goldilocks.ofNat l.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
            unfold coreRowBusItems; dsimp only; rw [hmd]; unfold dChainBusItems
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases hp : l.val % 2 = 0
            · left; have h2 : 2 * (l.val / 2) = l.val := by omega
              simp only [h5, h2]
            · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
              simp only [h5, h2]⟩)
        have hW1 : ∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 2 ^ 32 := fun k => by
          by_cases h8 : k.val < 8
          · have h := hStLt ⟨k.val / 2, by omega⟩
            by_cases hp : k.val % 2 = 0
            · have h1 := h.1; dsimp only at h1
              rwa [show (⟨2 * (k.val / 2), by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
            · have h1 := h.2.1; dsimp only at h1
              rwa [show (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
          · have h := hStLt ⟨(k.val - 8) / 2, by omega⟩
            by_cases hp : k.val % 2 = 0
            · have h1 := h.2.2.1; dsimp only at h1
              rwa [show (⟨2 * (4 + (k.val - 8) / 2), by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
            · have h1 := h.2.2.2; dsimp only at h1
              rwa [show (⟨2 * (4 + (k.val - 8) / 2) + 1, by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
        exact Or.inr (Or.inr ⟨by dsimp only; rw [h5]; decide, _, _, _, _, _, rfl,
          hW1 ⟨4 * p.val, by omega⟩, hW1 ⟨4 * p.val + 1, by omega⟩,
          hW1 ⟨4 * p.val + 2, by omega⟩, hW1 ⟨4 * p.val + 3, by omega⟩⟩)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

end CoreAirBusCtx

/-! ### `WhirVerAirBusCtx` Residual Slicers, Selector One-Hot Bridge & `SharedBlake2bTrace` -/

namespace WhirVerAirBusCtx

variable {m : ℕ} {phaseTable : Array PhaseEntry}
  {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}

theorem hwt (C : WhirVerAirBusCtx m phaseTable W pubEntries) :
    GlBusWellTyped (whirVerTraceBusItems phaseTable W ++ negSignedPubGlItems pubEntries) :=
  glBusWellTyped_append (whirVerTraceBusItems_wellTyped phaseTable W)
    (negSignedPubGlItems_wellTyped pubEntries C.hPubBF)

theorem pubItems_len (C : WhirVerAirBusCtx m phaseTable W pubEntries) :
    (negSignedPubGlItems pubEntries).length ≤ 32 := by
  unfold negSignedPubGlItems
  rw [List.length_map, Array.length_toList]; exact C.hPubLen

theorem pubItems_tag (C : WhirVerAirBusCtx m phaseTable W pubEntries) {it : GlBusItem}
    (hit : it ∈ negSignedPubGlItems pubEntries) :
    it.2.1 = tagRomChain ∨ it.2.1 = tagMemInit ∨ it.2.1 = tagFsmExec ∨ it.2.1 = tagPubIo := by
  unfold negSignedPubGlItems at hit
  rcases List.mem_map.mp hit with ⟨e, he, rfl⟩
  exact C.hPubTags e he

theorem bus_length_lt (C : WhirVerAirBusCtx m phaseTable W pubEntries) :
    (whirVerTraceBusItems phaseTable W ++ negSignedPubGlItems pubEntries).length < Goldilocks.order := by
  have htr := (whirVerTraceBusItems_bounds phaseTable W).1
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := C.hm_le; omega)
  have hord : 35 * 2 ^ 25 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hpub := C.pubItems_len
  rw [List.length_append]; omega

private theorem whirVerAirResiduals_split {EF : Type} [FieldOps EF] {inv32 inv2 inv256 : EF}
    {xHi : Array EF} {w : MacroRow EF} {sIn : ShiftIn EF} {P : EF → Prop}
    (h : ∀ r ∈ whirVerAirResiduals inv32 inv2 inv256 xHi w sIn, P r) :
    (∀ r ∈ globalSelectorResiduals w, P r) ∧
    (∀ r ∈ whirVerSubSelectorResiduals w, P r) ∧
    (∀ r ∈ gCallResiduals inv32 w sIn, P r) ∧
    (∀ r ∈ b2BoundaryWithPredResiduals xHi w sIn, P r) ∧
    (∀ r ∈ ext5DagResiduals w, P r) ∧
    (∀ r ∈ whirVerCarry4TableResiduals w, P r) ∧
    (∀ r ∈ whirVerFsmSharedResiduals w, P r) ∧
    (∀ r ∈ fsmMathAResiduals w, P r) ∧
    (∀ r ∈ fsmMathBResiduals w, P r) ∧
    (∀ r ∈ fsmMerkleResiduals w, P r) ∧
    (∀ r ∈ fsmChResiduals w, P r) ∧
    (∀ r ∈ sDagAuthResiduals w, P r) ∧
    (∀ r ∈ sMemResidualsWith (selT w * selWhirVerSub w ⟨5, by decide⟩) w, P r) ∧
    (∀ r ∈ whirVerDMerkleResiduals w, P r) ∧
    (∀ r ∈ dPackResidualsWith (selT w * selWhirVerSub w ⟨11, by decide⟩) inv2 inv256 w, P r) ∧
    (∀ r ∈ dChainResidualsWith (selT w * selWhirVerSub w ⟨12, by decide⟩) w, P r) := by
  unfold whirVerAirResiduals at h
  have ⟨h, h15⟩ := forall_mem_append_split h
  have ⟨h, h14⟩ := forall_mem_append_split h
  have ⟨h, h13⟩ := forall_mem_append_split h
  have ⟨h, h12⟩ := forall_mem_append_split h
  have ⟨h, h11⟩ := forall_mem_append_split h
  have ⟨h, h10⟩ := forall_mem_append_split h
  have ⟨h, h9⟩ := forall_mem_append_split h
  have ⟨h, h8⟩ := forall_mem_append_split h
  have ⟨h, h7⟩ := forall_mem_append_split h
  have ⟨h, h6⟩ := forall_mem_append_split h
  have ⟨h, h5⟩ := forall_mem_append_split h
  have ⟨h, h4⟩ := forall_mem_append_split h
  have ⟨h, h3⟩ := forall_mem_append_split h
  have ⟨h, h2⟩ := forall_mem_append_split h
  have ⟨h0, h1⟩ := forall_mem_append_split h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem hGlobRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ globalSelectorResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).1

theorem hSubRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ whirVerSubSelectorResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.1

theorem hGRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ gCallResiduals inv2_32Base (W g) (traceShiftIn W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.1

theorem hB2BndRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ b2BoundaryResiduals (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g), r = Goldilocks.zero := fun r hr =>
  (whirVerAirResiduals_split (C.hRes g)).2.2.2.1 r (mem_b2BoundaryWithPred_of_b2Boundary _ _ _ hr)

theorem hB2FinPredRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ b2FinPredResiduals (W g) (traceShiftIn W g), r = Goldilocks.zero := fun r hr =>
  (whirVerAirResiduals_split (C.hRes g)).2.2.2.1 r (mem_b2BoundaryWithPred_of_b2FinPred _ _ _ hr)

theorem hExt5DagRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ ext5DagResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.1

theorem hCarry4Res (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ whirVerCarry4TableResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.1

theorem hFsmSharedRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ whirVerFsmSharedResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.1

theorem hFsmMathARes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ fsmMathAResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.1

theorem hFsmMathBRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ fsmMathBResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.1

theorem hFsmMerkleRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ fsmMerkleResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.1

theorem hFsmChRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ fsmChResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.2.1

theorem hSDagAuthRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ sDagAuthResiduals (W g), r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.2.2.1

theorem hSMemRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ sMemResidualsWith (selT (W g) * selWhirVerSub (W g) ⟨5, by decide⟩) (W g), r = Goldilocks.zero :=
  (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.2.2.2.1

theorem hDMerkleRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ whirVerDMerkleResiduals (W g), r = Goldilocks.zero :=
  (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem hDPackRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ dPackResidualsWith (selT (W g) * selWhirVerSub (W g) ⟨11, by decide⟩) inv2Base inv256Base (W g),
      r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem hDChainRes (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    ∀ r ∈ dChainResidualsWith (selT (W g) * selWhirVerSub (W g) ⟨12, by decide⟩) (W g),
      r = Goldilocks.zero := (whirVerAirResiduals_split (C.hRes g)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Exact selector values implied by `whirVerSelector_oneHot` on every macro-row `g`. -/
theorem mode_iff (C : WhirVerAirBusCtx m phaseTable W pubEntries) (g : Fin (2 ^ (m - 2))) :
    let md := whirVerRowModeOf (W g)
    let w := W g
    (selG w = 1 ↔ md = .sG) ∧ (selG w = 0 ∨ selG w = 1) ∧
    (selBInit w = 1 ↔ md = .sBInit) ∧ (selBInit w = 0 ∨ selBInit w = 1) ∧
    (selBFin w = 1 ↔ md = .sBFin) ∧ (selBFin w = 0 ∨ selBFin w = 1) ∧
    (selE w = 1 ↔ md = .sE) ∧ (selE w = 0 ∨ selE w = 1) ∧
    (selT w * selWhirVerLut w = 1 ↔ md = .sLut) ∧
    (selFsmMathA w = 1 ↔ md = .sFsmMathA) ∧
    (selFsmMerkle w = 1 ↔ md = .sFsmMerkle) ∧
    (selFsmMathB w = 1 ↔ md = .sFsmMathB) ∧
    (selFsmCh w = 1 ↔ md = .sFsmCh) ∧
    (selDagAuth w = 1 ↔ md = .sDagAuth) ∧
    (selT w * selWhirVerSub w ⟨5, by decide⟩ = 1 ↔ md = .sMem) ∧
    (selT w * selWhirVerSub w ⟨10, by decide⟩ = 1 ↔ md = .dMerkle) ∧
    (selT w * selWhirVerSub w ⟨11, by decide⟩ = 1 ↔ md = .dPack) ∧
    (selT w * selWhirVerSub w ⟨12, by decide⟩ = 1 ↔ md = .dChain) ∧
    (selT w * selWhirVerSub w ⟨13, by decide⟩ = 1 ↔ md = .dPub) := by
  have hoh := whirVerSelector_oneHot (W g) (C.hGlobRes g) (C.hSubRes g)
  dsimp only at hoh
  obtain ⟨h1, h0⟩ := hoh
  let wE := mapMacroRow GoldilocksExt5.embed (W g)
  let sels : List GoldilocksExt5 :=
    [ selG wE, selBInit wE, selBFin wE, selE wE,
      (selT wE).mul (selWhirVerLut wE),
      (selT wE).mul (selWhirVerSub wE ⟨0, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨1, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨2, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨3, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨4, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨5, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨6, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨7, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨8, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨9, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨10, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨11, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨12, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨13, by decide⟩) ]
  have hM : ∀ (i : ℕ) (hi : i < 19) (x : Goldilocks) (k : WhirVerRowMode),
      k.idx = i → (sels[i]'hi).toModel = glM x →
      (x = 1 ↔ whirVerRowModeOf (W g) = k) ∧ (x = 0 ∨ x = 1) := fun i hi x k hk hx => by
    have hidx : i = (whirVerRowModeOf (W g)).idx ↔ whirVerRowModeOf (W g) = k := by
      rw [← hk]; cases whirVerRowModeOf (W g) <;> cases k <;> decide
    by_cases he : i = (whirVerRowModeOf (W g)).idx
    · have hm1 : (sels[i]'hi).toModel = 1 := by subst he; exact h1
      have hx1 : x = 1 := glM_injective ((hx.symm.trans hm1).trans glM_one'.symm)
      exact ⟨⟨fun _ => hidx.mp he, fun _ => hx1⟩, Or.inr hx1⟩
    · have hm0 : (sels[i]'hi).toModel = 0 := h0 i hi he
      have hx0 : x = 0 := glM_injective ((hx.symm.trans hm0).trans glM_zero'.symm)
      exact ⟨⟨fun h1' => absurd (hx0.symm.trans h1') (by decide), fun hc => absurd (hidx.mpr hc) he⟩, Or.inl hx0⟩
  have hTM : (selT wE).toModel = glM (selT (W g)) := by
    change ext5ToModelHom.toFun (selT wE) = glToModelHom.toFun (selT (W g))
    rw [ext5ToModelHom.map_selT, glToModelHom.map_selT, mapMacroRow_embed_toModel]
  have hLutM : (selWhirVerLut wE).toModel = glM (selWhirVerLut (W g)) := by
    change ext5ToModelHom.toFun (selWhirVerLut wE) = glToModelHom.toFun (selWhirVerLut (W g))
    rw [ext5ToModelHom.map_selWhirVerLut, glToModelHom.map_selWhirVerLut, mapMacroRow_embed_toModel]
  have hProd : ∀ (j : Fin 14),
      ((selT wE).mul (selWhirVerSub wE j)).toModel = glM (selT (W g) * selWhirVerSub (W g) j) := fun j => by
    rw [ext5_toModel_mul, hTM, show selWhirVerSub wE j = GoldilocksExt5.embed (selWhirVerSub (W g) j) from rfl,
        ext5_toModel_embed_gl, ← glM_mul]
  have hProdLut :
      ((selT wE).mul (selWhirVerLut wE)).toModel = glM (selT (W g) * selWhirVerLut (W g)) := by
    rw [ext5_toModel_mul, hTM, hLutM, ← glM_mul]
  have hG   := hM 0 (by decide) (selG (W g)) .sG rfl (ext5_toModel_embed_gl (selG (W g)))
  have hBI  := hM 1 (by decide) (selBInit (W g)) .sBInit rfl (ext5_toModel_embed_gl (selBInit (W g)))
  have hBF  := hM 2 (by decide) (selBFin (W g)) .sBFin rfl (ext5_toModel_embed_gl (selBFin (W g)))
  have hE   := hM 3 (by decide) (selE (W g)) .sE rfl (ext5_toModel_embed_gl (selE (W g)))
  have hL   := hM 4 (by decide) (selT (W g) * selWhirVerLut (W g)) .sLut rfl hProdLut
  have hMa  := hM 5 (by decide) (selFsmMathA (W g)) .sFsmMathA rfl (hProd ⟨0, by decide⟩)
  have hMk  := hM 6 (by decide) (selFsmMerkle (W g)) .sFsmMerkle rfl (hProd ⟨1, by decide⟩)
  have hMb  := hM 7 (by decide) (selFsmMathB (W g)) .sFsmMathB rfl (hProd ⟨2, by decide⟩)
  have hCh  := hM 8 (by decide) (selFsmCh (W g)) .sFsmCh rfl (hProd ⟨3, by decide⟩)
  have hDag := hM 9 (by decide) (selDagAuth (W g)) .sDagAuth rfl (hProd ⟨4, by decide⟩)
  have hMem := hM 10 (by decide) (selT (W g) * selWhirVerSub (W g) ⟨5, by decide⟩) .sMem rfl (hProd ⟨5, by decide⟩)
  have hDm  := hM 15 (by decide) (selT (W g) * selWhirVerSub (W g) ⟨10, by decide⟩) .dMerkle rfl (hProd ⟨10, by decide⟩)
  have hDp  := hM 16 (by decide) (selT (W g) * selWhirVerSub (W g) ⟨11, by decide⟩) .dPack rfl (hProd ⟨11, by decide⟩)
  have hDc  := hM 17 (by decide) (selT (W g) * selWhirVerSub (W g) ⟨12, by decide⟩) .dChain rfl (hProd ⟨12, by decide⟩)
  have hDu  := hM 18 (by decide) (selT (W g) * selWhirVerSub (W g) ⟨13, by decide⟩) .dPub rfl (hProd ⟨13, by decide⟩)
  exact ⟨hG.1, hG.2, hBI.1, hBI.2, hBF.1, hBF.2, hE.1, hE.2,
    hL.1, hMa.1, hMk.1, hMb.1, hCh.1, hDag.1, hMem.1, hDm.1, hDp.1, hDc.1, hDu.1⟩

/-- Helper: `fsmChOh w k ∈ {0, 1}` AND unique one-hot index on any `s_FsmCh` row. -/
theorem fsmChOh_oneHot (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmCh) :
    (∀ k : Fin 20, fsmChOh (W g) k = 0 ∨ fsmChOh (W g) k = 1) ∧
    ∃ k0 : Fin 20, fsmChOh (W g) k0 = 1 ∧ ∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0 := by
  have hch := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  have hbo : ∀ k : Fin 20, fsmChOh (W g) k = 0 ∨ fsmChOh (W g) k = 1 := fun k => by
    have hr : selFsmCh (W g) * fsmChOh (W g) k * (fsmChOh (W g) k - 1) = Goldilocks.zero :=
      C.hFsmChRes g _ (by
        unfold fsmChResiduals
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hch (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hsumFold : (List.finRange 20).foldl (fun acc k => acc + fsmChOh (W g) k) (0 : Goldilocks) = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hch (C.hFsmChRes g _ (by
      unfold fsmChResiduals; exact List.mem_append_right _ List.mem_cons_self)))
  have hfoldEq : ∀ (xs : List (Fin 20)) (f : Fin 20 → Goldilocks) (acc : Goldilocks),
      (xs.foldl (fun a k => a + f k) acc).toZMod = acc.toZMod + ((xs.map f).sum).toZMod := by
    intro xs f; induction xs with
    | nil => intro acc; simp [Goldilocks.toZMod_zero]
    | cons a tl ih =>
      intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Goldilocks.toZMod_add, Goldilocks.toZMod_add]
      ring
  have hsum : ((List.finRange 20).map (fsmChOh (W g))).sum = 1 := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hsumFold
    rw [hfoldEq, Goldilocks.toZMod_zero, zero_add] at hz
    exact hz
  exact ⟨hbo, gl_oneHot_unique (by decide) (fsmChOh (W g)) hbo hsum⟩

theorem fsmChOh_bool (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmCh) (k : Fin 20) :
    fsmChOh (W g) k = 0 ∨ fsmChOh (W g) k = 1 :=
  (C.fsmChOh_oneHot hmd).1 k

theorem fsmChOh_pair_bool (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmCh) {k1 k2 : Fin 20} (hne : k1 ≠ k2) :
    fsmChOh (W g) k1 + fsmChOh (W g) k2 = 0 ∨ fsmChOh (W g) k1 + fsmChOh (W g) k2 = 1 := by
  obtain ⟨_, k0, hk1, hk0⟩ := C.fsmChOh_oneHot hmd
  by_cases h1 : k1 = k0
  · subst h1; rw [hk1, hk0 k2 hne.symm]; exact Or.inr (by decide)
  · by_cases h2 : k2 = k0
    · subst h2; rw [hk0 k1 h1, hk1]; exact Or.inr (by decide)
    · rw [hk0 k1 h1, hk0 k2 h2]; exact Or.inl (by decide)

theorem fsmMathA_memEn_bool (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmMathA) :
    (1 : Goldilocks) - W g 1 2 = 0 ∨ (1 : Goldilocks) - W g 1 2 = 1 := by
  have hma := (C.mode_iff g).2.2.2.2.2.2.2.2.2.1.mpr hmd
  have hr : selFsmMathA (W g) * W g 1 2 * (W g 1 2 - 1) = Goldilocks.zero :=
    C.hFsmMathARes g _ (by
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨⟨6, by decide⟩, List.mem_finRange _, rfl⟩)))))
  rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hma (toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
  · exact Or.inr (by rw [h0]; decide)
  · exact Or.inl (by rw [h1]; decide)

theorem fsmMathB_memEn_bool (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmMathB) :
    W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 = 0 ∨ W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 = 1 := by
  have hmb := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
  have hbo : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have hr : selFsmMathB (W g) * oh k * (oh k - 1) = Goldilocks.zero :=
      C.hFsmMathBRes g _ (by
        unfold fsmMathBResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hmb (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hs0 : oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmb (C.hFsmMathBRes g _ (by
      unfold fsmMathBResiduals; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7_eq]; exact hs0
  obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) oh hbo hsum
  have hev : ∀ k : Fin 7, oh k = if k = k0 then 1 else 0 := fun k => by
    by_cases h : k = k0
    · subst h; simp [hk1]
    · simp [h, hk0 k h]
  change oh 0 + oh 1 + oh 2 + oh 3 = 0 ∨ oh 0 + oh 1 + oh 2 + oh 3 = 1
  rw [hev 0, hev 1, hev 2, hev 3]
  fin_cases k0 <;> first | exact Or.inl (by decide) | exact Or.inr (by decide)

theorem fsmMerkle_memEn_bool (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmMerkle) :
    (W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18 = 0 ∨ W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18 = 1) ∧
    (W g 2 15 = 0 ∨ W g 2 15 = 1) := by
  have hmk := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
  have hbo : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have hr : selFsmMerkle (W g) * oh k * (oh k - 1) = Goldilocks.zero :=
      C.hFsmMerkleRes g _ (by
        unfold fsmMerkleResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hmk (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hs0 : oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmk (C.hFsmMerkleRes g _ (by
      unfold fsmMerkleResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7_eq]; exact hs0
  obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) oh hbo hsum
  have hev : ∀ k : Fin 7, oh k = if k = k0 then 1 else 0 := fun k => by
    by_cases h : k = k0
    · subst h; simp [hk1]
    · simp [h, hk0 k h]
  refine ⟨?_, hbo 1⟩
  change oh 0 + oh 1 + oh 3 + oh 4 = 0 ∨ oh 0 + oh 1 + oh 3 + oh 4 = 1
  rw [hev 0, hev 1, hev 3, hev 4]
  fin_cases k0 <;> first | exact Or.inl (by decide) | exact Or.inr (by decide)

theorem dMerkle_flags_bool (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .dMerkle) :
    (W g 2 3 = 0 ∨ W g 2 3 = 1) ∧ (W g 2 5 = 0 ∨ W g 2 5 = 1) ∧ W g 2 3 * W g 2 5 = 0 := by
  have hdm := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  have hr0 := C.hDMerkleRes g _ (by unfold whirVerDMerkleResiduals; exact List.mem_cons_self)
  have hr1 := C.hDMerkleRes g _ (by unfold whirVerDMerkleResiduals; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hr2 := C.hDMerkleRes g _ (by unfold whirVerDMerkleResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdm (toZMod_injective (by
            have hz := congrArg Goldilocks.toZMod hr0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))),
          gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdm (toZMod_injective (by
            have hz := congrArg Goldilocks.toZMod hr1; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))),
          gl_mul_eq_zero_of_one hdm (toZMod_injective (by
            have hz := congrArg Goldilocks.toZMod hr2; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))⟩

theorem hXorSound (C : WhirVerAirBusCtx m phaseTable W pubEntries) {a b c : Goldilocks}
    (hex : (1, tagXor, [a, b, c]) ∈ whirVerTraceBusItems phaseTable W) :
    a.toNat < 256 ∧ b.toNat < 256 ∧ c.toNat < 256 ∧ c.toNat = Nat.xor a.toNat b.toNat := by
  refine tagXor_sound_of_bus (by have := C.hm_le; omega) (whirVerRowBusItems phaseTable W) (negSignedPubGlItems pubEntries)
    C.hwt C.hBal (fun g => (whirVerRowBusItems_bounds phaseTable W g).1) C.pubItems_len
    (fun it hit htag => by
      have ht := C.pubItems_tag hit
      rcases ht with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    (fun g it hit htag => ?_) hex
  unfold whirVerRowBusItems at hit; dsimp only at hit
  cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
  · unfold gCallBusItems at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · unfold b2InitBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · have heqB : eqLane ⟨1, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 0 0)
          ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 1 0) = 0 ∨
          eqLane ⟨1, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 0 0)
          ((xHiOfBool (bitsOfNat (m - 2) g.val)).getD 1 0) = 1 := by
        rw [xHiOfBool_bitsOfNat_getD g 0, xHiOfBool_bitsOfNat_getD g 1]
        have h0 := Nat.mod_lt (g.val >>> 0) (by decide : 0 < 2)
        have h1 := Nat.mod_lt (g.val >>> 1) (by decide : 0 < 2)
        have c0 : (g.val >>> 0) % 2 = 0 ∨ (g.val >>> 0) % 2 = 1 := by omega
        have c1 : (g.val >>> 1) % 2 = 0 ∨ (g.val >>> 1) % 2 = 1 := by omega
        rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rw [c0, c1] <;> decide
      rcases heqB with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    all_goals (dsimp only at htag; exact absurd htag (by decide))
  · unfold b2FinBusItems at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
  · unfold whirVerTableBusItems tableBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (⟨j, _, rfl⟩ | (rfl | rfl | rfl | rfl)) | rfl
    · exact Or.inr (Or.inr ⟨⟨j.val, by omega⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨14, by decide⟩, rfl⟩)
    · dsimp only at htag; exact absurd htag (by decide)
    · exact Or.inr (Or.inr ⟨⟨15, by decide⟩, rfl⟩)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
  · unfold fsmMathABusItems fsmHeaderBusItems at hit
    rcases List.mem_append.mp hit with hhd | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhd
      rcases hhd with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      all_goals
        rcases C.fsmMathA_memEn_bool hmd with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
  · unfold fsmMerkleBusItems fsmHeaderBusItems at hit
    rcases List.mem_append.mp hit with hhd | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhd
      rcases hhd with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      all_goals
        rcases (C.fsmMerkle_memEn_bool hmd).1 with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
  · unfold fsmMathBBusItems fsmHeaderBusItems at hit
    rcases List.mem_append.mp hit with hhd | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhd
      rcases hhd with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      all_goals
        rcases C.fsmMathB_memEn_bool hmd with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
  · unfold fsmChBusItems fsmHeaderBusItems at hit
    rcases List.mem_append.mp hit with hhd | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhd
      rcases hhd with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide) with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
      · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide) with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
      · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨2, by decide⟩) (k2 := ⟨10, by decide⟩) (by decide) with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
      · rcases C.fsmChOh_bool hmd ⟨10, by decide⟩ with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
      · rcases C.fsmChOh_bool hmd ⟨10, by decide⟩ with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
  · unfold sDagAuthBusItems at hit
    rcases List.mem_append.mp hit with hx | hrest
    · rcases List.mem_flatMap.mp hx with ⟨_, _, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · dsimp only at htag; exact absurd htag (by decide)
      · dsimp only at htag; exact absurd htag (by decide)
      · dsimp only at htag; exact absurd htag (by decide)
      · dsimp only at htag; exact absurd htag (by decide)
      · dsimp only at htag; exact absurd htag (by decide)
      · dsimp only at htag; exact absurd htag (by decide)
      · have hdag := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        have hb : selDagAuth (W g) * W g 0 9 * (W g 0 9 - 1) = Goldilocks.zero :=
          C.hSDagAuthRes g _ (by
            unfold sDagAuthResiduals
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
        rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdag (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hb; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
        · exact Or.inl (by dsimp only; rw [h0]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
      · dsimp only at htag; exact absurd htag (by decide)
  · unfold sMemBusItems at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
  · unfold dPackBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · dsimp only at htag; exact absurd htag (by decide)
    · have hdp := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hr3 : (selT (W g) * selWhirVerSub (W g) ⟨11, by decide⟩) * W g 2 3 * (W g 2 3 - 1) = Goldilocks.zero :=
        C.hDPackRes g _ (by
          unfold dPackResidualsWith
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨3, by decide⟩, List.mem_finRange _, rfl⟩))
      rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdp (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hr3; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · dsimp only at htag; exact absurd htag (by decide)
  · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

theorem hCarry4Sound (C : WhirVerAirBusCtx m phaseTable W pubEntries) {v0 v1 v2 v3 : Goldilocks}
    (hex : (1, tagCarry4, [v0, v1, v2, v3]) ∈ whirVerTraceBusItems phaseTable W) :
    ∃ c0 c1 c2 c3 : ℕ, c0 ≤ 2 ∧ c1 ≤ 2 ∧ c2 ≤ 2 ∧ c3 ≤ 2 ∧
      v0 = Goldilocks.ofNat c0 ∧ v1 = Goldilocks.ofNat c1 ∧
      v2 = Goldilocks.ofNat c2 ∧ v3 = Goldilocks.ofNat c3 := by
  refine tagCarry4_sound_of_bus (by have := C.hm_le; omega) (whirVerRowBusItems phaseTable W) (negSignedPubGlItems pubEntries)
    C.hwt C.hBal (fun g => (whirVerRowBusItems_bounds phaseTable W g).1) C.pubItems_len
    (fun it hit htag => by
      have ht := C.pubItems_tag hit
      rcases ht with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    (fun g it hit htag => ?_) hex
  unfold whirVerRowBusItems at hit; dsimp only at hit
  cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
  · unfold gCallBusItems at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
  · unfold whirVerTableBusItems tableBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (⟨_, _, rfl⟩ | (rfl | rfl | rfl | rfl)) | rfl
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · have hLut1 : selWhirVerLutFull (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.2.2.1.mpr hmd
      have hbit : ∀ k : Fin 8, W g 1 ⟨k.val, by omega⟩ = 0 ∨ W g 1 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hk : selWhirVerLutFull (W g) * W g 1 ⟨k.val, by omega⟩ * (W g 1 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          C.hCarry4Res g _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hLut1 (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hk; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      have hpair : ∀ r : Fin 4, ∃ c : ℕ, c ≤ 2 ∧
          W g 1 ⟨2 * r.val, by omega⟩ + W g 1 ⟨2 * r.val + 1, by omega⟩ = Goldilocks.ofNat c := fun r => by
        rcases hbit ⟨2 * r.val, by omega⟩ with h0 | h0 <;> rcases hbit ⟨2 * r.val + 1, by omega⟩ with h1 | h1
        · exact ⟨0, by decide, by rw [h0, h1]; decide⟩
        · exact ⟨1, by decide, by rw [h0, h1]; decide⟩
        · exact ⟨1, by decide, by rw [h0, h1]; decide⟩
        · exact ⟨2, by decide, by rw [h0, h1]; decide⟩
      obtain ⟨c0, h0, e0⟩ := hpair 0; obtain ⟨c1, h1, e1⟩ := hpair 1
      obtain ⟨c2, h2, e2⟩ := hpair 2; obtain ⟨c3, h3, e3⟩ := hpair 3
      change W g 1 0 + W g 1 1 = Goldilocks.ofNat c0 at e0
      change W g 1 2 + W g 1 3 = Goldilocks.ofNat c1 at e1
      change W g 1 4 + W g 1 5 = Goldilocks.ofNat c2 at e2
      change W g 1 6 + W g 1 7 = Goldilocks.ofNat c3 at e3
      exact Or.inr (Or.inr ⟨c0, c1, c2, c3, h0, h1, h2, h3, by dsimp only; rw [e0, e1, e2, e3]⟩)
    · dsimp only at htag; exact absurd htag (by decide)
  · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

theorem hV7CircSound (C : WhirVerAirBusCtx m phaseTable W pubEntries) {domId h6Lo h6Hi h7Lo h7Hi : Goldilocks}
    (hex : (1, tagV7Circ, [0, domId, h6Lo, h6Hi, h7Lo, h7Hi]) ∈ whirVerTraceBusItems phaseTable W) :
    domId.toNat < numBlake2bDomains ∧
    let h0 := blake2bDomainH0 domId.toNat
    h6Lo = Goldilocks.ofNat (h0.w6.toNat % 2 ^ 32) ∧
    h6Hi = Goldilocks.ofNat (h0.w6.toNat / 2 ^ 32) ∧
    h7Lo = Goldilocks.ofNat (h0.w7.toNat % 2 ^ 32) ∧
    h7Hi = Goldilocks.ofNat (h0.w7.toNat / 2 ^ 32) := by
  refine tagV7Circ_sound_of_bus (by have := C.hm_le; omega) (whirVerRowBusItems phaseTable W) (negSignedPubGlItems pubEntries)
    C.hwt C.hBal (fun g => (whirVerRowBusItems_bounds phaseTable W g).1) C.pubItems_len
    (fun it hit htag => by
      have ht := C.pubItems_tag hit
      rcases ht with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    (fun g it hit htag => ?_) hex
  unfold whirVerRowBusItems at hit; dsimp only at hit
  cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
  · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
  · unfold whirVerTableBusItems tableBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (⟨_, _, rfl⟩ | (rfl | rfl | rfl | rfl)) | rfl
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · exact Or.inr (Or.inr rfl)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
  · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
  · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
  · unfold dChainBusItems at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals try (dsimp only at htag; exact absurd htag (by decide))
    have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    rcases (CoreAirBusCtx.dChain_flags_bool hdc (C.hDChainRes g)).2.1 with h0 | h1
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h1
  · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

theorem hPhaseCfgSound (C : WhirVerAirBusCtx m phaseTable W pubEntries) {st op p0 p1 p2 nxt : Goldilocks}
    (hex : (1, tagPhaseCfg, [st, op, p0, p1, p2, nxt]) ∈ whirVerTraceBusItems phaseTable W) :
    st.toNat < phaseLutSize ∧ (st, op, p0, p1, p2, nxt) = phaseProgEntryAt st.toNat phaseTable :=
  whirVer_tagPhaseCfg_sound (by have := C.hm_le; omega) phaseTable W (negSignedPubGlItems pubEntries)
    C.hwt C.hBal C.pubItems_len
    (fun it hit htag => by
      rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    hex

/-- Instantiate `SharedBlake2bTrace` directly from `WhirVerAirBusCtx`! -/
def toSharedBlake2b (C : WhirVerAirBusCtx m phaseTable W pubEntries) :
    SharedBlake2bTrace m W (whirVerRowBusItems phaseTable W) (negSignedPubGlItems pubEntries) where
  hm_ge := C.hm_ge
  hm_le := C.hm_le
  hwt := C.hwt
  hbal := C.hBal
  hlenRow := fun g => (whirVerRowBusItems_bounds phaseTable W g).1
  hlenPub := C.pubItems_len
  hPart := fun g => by
    have hmi := C.mode_iff g
    refine ⟨hmi.2.1, hmi.2.2.2.1, hmi.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩; have a := hmi.1.mp h1; have b := hmi.2.2.1.mp h2; rw [a] at b; cases b
    · rintro ⟨h1, h2⟩; have a := hmi.1.mp h1; have b := hmi.2.2.2.2.1.mp h2; rw [a] at b; cases b
    · rintro ⟨h1, h2⟩; have a := hmi.2.2.1.mp h1; have b := hmi.2.2.2.2.1.mp h2; rw [a] at b; cases b
  hGRes := fun g hsg =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [(C.mode_iff g).1.mp hsg], C.hGRes g⟩
  hBIRes := fun g hsbi =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [(C.mode_iff g).2.2.1.mp hsbi], C.hB2BndRes g⟩
  hBFRes := fun g hsbf =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [(C.mode_iff g).2.2.2.2.1.mp hsbf], C.hB2BndRes g, C.hB2FinPredRes g⟩
  hXorSound := fun hex => C.hXorSound hex
  hCarry4 := fun hex => C.hCarry4Sound hex
  hV7Circ := fun hex => C.hV7CircSound hex
  hNoPubInt := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hB2HCarryOnly := fun g it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact Or.inl ((C.mode_iff g).2.2.1.mpr hmd)
    · exact Or.inr ((C.mode_iff g).2.2.2.2.1.mpr hmd)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hB2InOnly := fun g it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · unfold gCallBusItems at hit
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
      all_goals (dsimp only at htag; exact absurd htag (by decide))
    · exact Or.inr (Or.inr ((C.mode_iff g).2.2.1.mpr hmd))
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · unfold whirVerDMerkleBusItems at hit
      generalize digest64Words (blake2bDomainH0 5) = hW at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · unfold dChainBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      all_goals
        have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        rcases (CoreAirBusCtx.dChain_flags_bool hdc (C.hDChainRes g)).2.2.2.2.1 with h0 | h1
        · exact Or.inr (Or.inl (by dsimp only; rw [h0]; decide))
        · exact Or.inl (by dsimp only; rw [h1])
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hB2OutOnly := fun g it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact Or.inr (Or.inr ((C.mode_iff g).2.2.2.2.1.mpr hmd))
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · unfold fsmChBusItems fsmHeaderBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      rcases C.fsmChOh_bool hmd ⟨3, by decide⟩ with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · unfold whirVerDMerkleBusItems at hit
      generalize digest64Words (blake2bDomainH0 5) = hW at hit
      have ⟨hm1, hm2, _⟩ := C.dMerkle_flags_bool hmd
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases hm2 with h0 | h1
        · exact Or.inl (by dsimp only; rw [h0]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
      · rcases hm2 with h0 | h1
        · exact Or.inl (by dsimp only; rw [h0]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
      · rcases hm1 with h0 | h1
        · exact Or.inl (by dsimp only; rw [h0]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
      · rcases hm1 with h0 | h1
        · exact Or.inl (by dsimp only; rw [h0]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · unfold dChainBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hfl := CoreAirBusCtx.dChain_flags_bool hdc (C.hDChainRes g)
      have h1sub7 : ((1 : Goldilocks) - W g 2 7) * W g 2 4 = Goldilocks.zero :=
        gl_mul_eq_zero_of_one hdc (toZMod_injective (by
          have hr : (selT (W g) * selWhirVerSub (W g) ⟨12, by decide⟩) * ((1 : Goldilocks) - W g 2 7) * W g 2 4 = Goldilocks.zero :=
            C.hDChainRes g _ (by unfold dChainResidualsWith; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
        · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
        · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
      · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
        · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
        · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
        · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
      · rcases hfl.2.2.1 with h5 | h5
        · exact Or.inr (Or.inl h5)
        · exact Or.inl h5
      · rcases hfl.2.2.1 with h5 | h5
        · exact Or.inr (Or.inl h5)
        · exact Or.inl h5
    · unfold dPubBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
  isSM := fun g q =>
    (q = 0 ∧ whirVerRowModeOf (W g) = .sM0) ∨ (q = 1 ∧ whirVerRowModeOf (W g) = .sM1) ∨
    (q = 2 ∧ whirVerRowModeOf (W g) = .sM2) ∨ (q = 3 ∧ whirVerRowModeOf (W g) = .sM3)
  hSMDec := fun _ _ => inferInstance
  hSMDisj := fun g q1 q2 h1 h2 => by
    rcases h1 with ⟨rfl, m1⟩ | ⟨rfl, m1⟩ | ⟨rfl, m1⟩ | ⟨rfl, m1⟩ <;>
    rcases h2 with ⟨rfl, m2⟩ | ⟨rfl, m2⟩ | ⟨rfl, m2⟩ | ⟨rfl, m2⟩ <;>
    first | rfl | (rw [m1] at m2; cases m2)
  hSMItems := fun g q hsm => by
    unfold whirVerRowBusItems; dsimp only
    rcases hsm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> rw [hm] <;> rfl
  hMsgPairOnly := fun g it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact Or.inl ((C.mode_iff g).1.mpr hmd)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hU64PackOnly := fun g it hit htag => by
    have hB2OutLt : ∀ {h l a0 a1 a2 a3 : Goldilocks},
        (1, tagB2Out, [h, l, a0, a1, a2, a3]) ∈ whirVerTraceBusItems phaseTable W →
        a0.toNat < 2 ^ 32 ∧ a1.toNat < 2 ^ 32 ∧ a2.toNat < 2 ^ 32 ∧ a3.toNat < 2 ^ 32 := by
      intro h l a0 a1 a2 a3 hex
      refine tagB2Out_limbs_lt32 C.hwt C.hBal C.bus_length_lt
        (fun g' hbf => by unfold whirVerRowBusItems; dsimp only; rw [(C.mode_iff g').2.2.2.2.1.mp hbf])
        (fun hex' => C.hXorSound hex')
        (fun it' hit' => by rcases C.pubItems_tag hit' with h | h | h | h <;> rw [h] <;> decide)
        (fun g' it' hit' htag' => by
          unfold whirVerRowBusItems at hit'; dsimp only at hit'
          cases hm : whirVerRowModeOf (W g') <;> rw [hm] at hit'
          · exact absurd htag' (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit')
          · exact Or.inr (Or.inr ((C.mode_iff g').2.2.2.2.1.mpr hm))
          · exact absurd htag' (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit')
          · unfold fsmChBusItems fsmHeaderBusItems at hit'
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit'
            rcases hit' with (rfl | rfl | rfl | rfl | rfl | rfl) |
              (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
            all_goals try (dsimp only at htag'; exact absurd htag' (by decide))
            rcases C.fsmChOh_bool hm ⟨3, by decide⟩ with h0 | h1
            · exact Or.inr (Or.inl h0)
            · exact Or.inl h1
          · exact absurd htag' (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · exact absurd htag' (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit')
          · unfold whirVerDMerkleBusItems at hit'
            generalize digest64Words (blake2bDomainH0 5) = hW at hit'
            have ⟨hm1, hm2, _⟩ := C.dMerkle_flags_bool hm
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit'
            rcases hit' with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
            all_goals try (dsimp only at htag'; exact absurd htag' (by decide))
            · rcases hm2 with h0 | h1
              · exact Or.inl (by dsimp only; rw [h0]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
            · rcases hm2 with h0 | h1
              · exact Or.inl (by dsimp only; rw [h0]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
            · rcases hm1 with h0 | h1
              · exact Or.inl (by dsimp only; rw [h0]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
            · rcases hm1 with h0 | h1
              · exact Or.inl (by dsimp only; rw [h0]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h1]; decide))
          · exact absurd htag' (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit')
          · unfold dChainBusItems at hit'
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit'
            have hdc := (C.mode_iff g').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hm
            have hfl := CoreAirBusCtx.dChain_flags_bool hdc (C.hDChainRes g')
            have h1sub7 : ((1 : Goldilocks) - W g' 2 7) * W g' 2 4 = Goldilocks.zero :=
              gl_mul_eq_zero_of_one hdc (toZMod_injective (by
                have hr : (selT (W g') * selWhirVerSub (W g') ⟨12, by decide⟩) * ((1 : Goldilocks) - W g' 2 7) * W g' 2 4 = Goldilocks.zero :=
                  C.hDChainRes g' _ (by unfold dChainResidualsWith; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
            rcases hit' with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
            all_goals try (dsimp only at htag'; exact absurd htag' (by decide))
            · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
              · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
              · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
            · rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.1 with h4 | h4
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
              · exfalso; rw [h7, h4] at h1sub7; exact absurd h1sub7 (by decide)
              · exact Or.inl (by dsimp only; rw [h7, h4]; decide)
              · exact Or.inr (Or.inl (by dsimp only; rw [h7, h4]; decide))
            · rcases hfl.2.2.1 with h5 | h5
              · exact Or.inr (Or.inl h5)
              · exact Or.inl h5
            · rcases hfl.2.2.1 with h5 | h5
              · exact Or.inr (Or.inl h5)
              · exact Or.inl h5
          · unfold dPubBusItems at hit'
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit'
            rcases hit' with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
            all_goals first | (dsimp only at htag'; exact absurd htag' (by decide)) | exact Or.inl rfl) hex
    have hLoHiLt : ∀ (u : Fin 8 → Goldilocks), (∀ j, (u j).toNat < 256) →
        (lo32 u).toNat < 2 ^ 32 ∧ (hi32 u).toNat < 2 ^ 32 := fun u hu => by
      have hl : lo32 u = Goldilocks.ofNat (lo32Nat fun j => (u j).toNat) := toZMod_injective (by
        rw [toZMod_lo32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
      have hh : hi32 u = Goldilocks.ofNat (hi32Nat fun j => (u j).toNat) := toZMod_injective (by
        rw [toZMod_hi32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
      have h1 := lo32Nat_lt _ hu; have h2 := hi32Nat_lt _ hu
      rw [hl, hh, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
          gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      exact ⟨h1, h2⟩
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit)
    · -- `sDagAuth`: 16 bytes `< 256` from `sDagAuth` `TAG_XOR`!
      unfold sDagAuthBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hbLt : ∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 256 := fun k =>
        (C.hXorSound (a := W g 1 ⟨k.val, by omega⟩) (b := 0) (c := W g 1 ⟨k.val, by omega⟩) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold sDagAuthBusItems
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hp : k.val % 2 = 0
          · left; have h2 : 2 * (k.val / 2) = k.val := by omega
            simp only [h2]
          · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
            simp only [h2]⟩)).1
      have ⟨h0lo, h0hi⟩ := hLoHiLt (fun j => W g 1 ⟨j.val, by omega⟩) (fun j => hbLt ⟨j.val, by omega⟩)
      have ⟨h1lo, h1hi⟩ := hLoHiLt (fun j => W g 1 ⟨8 + j.val, by omega⟩) (fun j => hbLt ⟨8 + j.val, by omega⟩)
      exact Or.inr (Or.inr ⟨rfl, _, _, _, _, _, rfl, h0lo, h0hi, h1lo, h1hi⟩)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact Or.inl ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inl ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · -- `whirVerDMerkle`: `useL = 1 - dmM2 ∈ {0, 1}`, `useR = 1 - dmM1 ∈ {0, 1}`; active side has `pLeft`/`pRight` `TAG_B2_OUT`!
      have ⟨hm1, hm2, _⟩ := C.dMerkle_flags_bool hmd
      unfold whirVerDMerkleBusItems at hit
      generalize digest64Words (blake2bDomainH0 5) = hW at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨s, _, rfl | rfl⟩) | ⟨s, _, rfl | rfl⟩) | rfl
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases hm2 with h20 | h21
        · have hL_lt : ∀ k : Fin 4, (W g 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 0 ⟨8 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 0 ⟨4 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 0 ⟨12 + k.val, by omega⟩).toNat < 2 ^ 32 := fun k =>
            hB2OutLt (h := W g 2 0) (l := Goldilocks.ofNat k.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
              unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold whirVerDMerkleBusItems
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_cases hp : k.val % 2 = 0
              · left; have h2 : 2 * (k.val / 2) = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 5 = 1 := by rw [h20]; decide
                simp only [hu, h2]
              · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 5 = 1 := by rw [h20]; decide
                simp only [hu, h2]⟩)
          have hW0Lt : ∀ i : Fin 8, (W g 0 ⟨i.val, by omega⟩).toNat < 2 ^ 32 ∧ (W g 0 ⟨8 + i.val, by omega⟩).toNat < 2 ^ 32 := fun i => by
            by_cases h4 : i.val < 4
            · exact ⟨(hL_lt ⟨i.val, h4⟩).1, (hL_lt ⟨i.val, h4⟩).2.1⟩
            · have h := hL_lt ⟨i.val - 4, by omega⟩
              have h1 := h.2.2.1; have h2 := h.2.2.2; dsimp only at h1 h2
              rw [show (⟨4 + (i.val - 4), by omega⟩ : Fin 20) = ⟨i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
              rw [show (⟨12 + (i.val - 4), by omega⟩ : Fin 20) = ⟨8 + i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h2
              exact ⟨h1, h2⟩
          exact Or.inr (Or.inr ⟨by dsimp only; rw [h20]; decide, _, _, _, _, _, rfl,
            (hW0Lt ⟨2 * (2 * s.val), by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val), by omega⟩).2,
            (hW0Lt ⟨2 * (2 * s.val) + 1, by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val) + 1, by omega⟩).2⟩)
        · exact Or.inr (Or.inl (by dsimp only; rw [h21]; decide))
      · rcases hm2 with h20 | h21
        · have hL_lt : ∀ k : Fin 4, (W g 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 0 ⟨8 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 0 ⟨4 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 0 ⟨12 + k.val, by omega⟩).toNat < 2 ^ 32 := fun k =>
            hB2OutLt (h := W g 2 0) (l := Goldilocks.ofNat k.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
              unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold whirVerDMerkleBusItems
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_cases hp : k.val % 2 = 0
              · left; have h2 : 2 * (k.val / 2) = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 5 = 1 := by rw [h20]; decide
                simp only [hu, h2]
              · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 5 = 1 := by rw [h20]; decide
                simp only [hu, h2]⟩)
          have hW0Lt : ∀ i : Fin 8, (W g 0 ⟨i.val, by omega⟩).toNat < 2 ^ 32 ∧ (W g 0 ⟨8 + i.val, by omega⟩).toNat < 2 ^ 32 := fun i => by
            by_cases h4 : i.val < 4
            · exact ⟨(hL_lt ⟨i.val, h4⟩).1, (hL_lt ⟨i.val, h4⟩).2.1⟩
            · have h := hL_lt ⟨i.val - 4, by omega⟩
              have h1 := h.2.2.1; have h2 := h.2.2.2; dsimp only at h1 h2
              rw [show (⟨4 + (i.val - 4), by omega⟩ : Fin 20) = ⟨i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
              rw [show (⟨12 + (i.val - 4), by omega⟩ : Fin 20) = ⟨8 + i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h2
              exact ⟨h1, h2⟩
          exact Or.inr (Or.inr ⟨by dsimp only; rw [h20]; decide, _, _, _, _, _, rfl,
            (hW0Lt ⟨2 * (2 * s.val + 1), by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val + 1), by omega⟩).2,
            (hW0Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).1, (hW0Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).2⟩)
        · exact Or.inr (Or.inl (by dsimp only; rw [h21]; decide))
      · rcases hm1 with h10 | h11
        · have hR_lt : ∀ k : Fin 4, (W g 1 ⟨k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 1 ⟨8 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 1 ⟨4 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 1 ⟨12 + k.val, by omega⟩).toNat < 2 ^ 32 := fun k =>
            hB2OutLt (h := W g 2 1) (l := Goldilocks.ofNat k.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
              unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold whirVerDMerkleBusItems
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_cases hp : k.val % 2 = 0
              · left; have h2 : 2 * (k.val / 2) = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 3 = 1 := by rw [h10]; decide
                simp only [hu, h2]
              · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 3 = 1 := by rw [h10]; decide
                simp only [hu, h2]⟩)
          have hW1Lt : ∀ i : Fin 8, (W g 1 ⟨i.val, by omega⟩).toNat < 2 ^ 32 ∧ (W g 1 ⟨8 + i.val, by omega⟩).toNat < 2 ^ 32 := fun i => by
            by_cases h4 : i.val < 4
            · exact ⟨(hR_lt ⟨i.val, h4⟩).1, (hR_lt ⟨i.val, h4⟩).2.1⟩
            · have h := hR_lt ⟨i.val - 4, by omega⟩
              have h1 := h.2.2.1; have h2 := h.2.2.2; dsimp only at h1 h2
              rw [show (⟨4 + (i.val - 4), by omega⟩ : Fin 20) = ⟨i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
              rw [show (⟨12 + (i.val - 4), by omega⟩ : Fin 20) = ⟨8 + i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h2
              exact ⟨h1, h2⟩
          exact Or.inr (Or.inr ⟨by dsimp only; rw [h10]; decide, _, _, _, _, _, rfl,
            (hW1Lt ⟨2 * (2 * s.val), by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val), by omega⟩).2,
            (hW1Lt ⟨2 * (2 * s.val) + 1, by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val) + 1, by omega⟩).2⟩)
        · exact Or.inr (Or.inl (by dsimp only; rw [h11]; decide))
      · rcases hm1 with h10 | h11
        · have hR_lt : ∀ k : Fin 4, (W g 1 ⟨k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 1 ⟨8 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 1 ⟨4 + k.val, by omega⟩).toNat < 2 ^ 32 ∧
              (W g 1 ⟨12 + k.val, by omega⟩).toNat < 2 ^ 32 := fun k =>
            hB2OutLt (h := W g 2 1) (l := Goldilocks.ofNat k.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
              unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold whirVerDMerkleBusItems
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_cases hp : k.val % 2 = 0
              · left; have h2 : 2 * (k.val / 2) = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 3 = 1 := by rw [h10]; decide
                simp only [hu, h2]
              · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
                have hu : (1 : Goldilocks) - W g 2 3 = 1 := by rw [h10]; decide
                simp only [hu, h2]⟩)
          have hW1Lt : ∀ i : Fin 8, (W g 1 ⟨i.val, by omega⟩).toNat < 2 ^ 32 ∧ (W g 1 ⟨8 + i.val, by omega⟩).toNat < 2 ^ 32 := fun i => by
            by_cases h4 : i.val < 4
            · exact ⟨(hR_lt ⟨i.val, h4⟩).1, (hR_lt ⟨i.val, h4⟩).2.1⟩
            · have h := hR_lt ⟨i.val - 4, by omega⟩
              have h1 := h.2.2.1; have h2 := h.2.2.2; dsimp only at h1 h2
              rw [show (⟨4 + (i.val - 4), by omega⟩ : Fin 20) = ⟨i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
              rw [show (⟨12 + (i.val - 4), by omega⟩ : Fin 20) = ⟨8 + i.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h2
              exact ⟨h1, h2⟩
          exact Or.inr (Or.inr ⟨by dsimp only; rw [h10]; decide, _, _, _, _, _, rfl,
            (hW1Lt ⟨2 * (2 * s.val + 1), by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val + 1), by omega⟩).2,
            (hW1Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).1, (hW1Lt ⟨2 * (2 * s.val + 1) + 1, by omega⟩).2⟩)
        · exact Or.inr (Or.inl (by dsimp only; rw [h11]; decide))
    · -- `dPack`
      unfold dPackBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hdp := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hbLt : ∀ k : Fin 16, (W g 0 ⟨k.val, by omega⟩).toNat < 256 := fun k =>
        (C.hXorSound (a := W g 0 ⟨k.val, by omega⟩) (b := 0) (c := W g 0 ⟨k.val, by omega⟩) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold dPackBusItems
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases hp : k.val % 2 = 0
          · left; have h2 : 2 * (k.val / 2) = k.val := by omega
            simp only [h2]
          · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
            simp only [h2]⟩)).1
      have ⟨h0lo, h0hi⟩ := hLoHiLt (fun j => W g 0 ⟨j.val, by omega⟩) (fun j => hbLt ⟨j.val, by omega⟩)
      have ⟨h1lo, h1hi⟩ := hLoHiLt (fun j => W g 0 ⟨8 + j.val, by omega⟩) (fun j => hbLt ⟨8 + j.val, by omega⟩)
      have hmoh : ∀ k : Fin 5, W g 2 ⟨k.val, by omega⟩ = 0 ∨ W g 2 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hr : (selT (W g) * selWhirVerSub (W g) ⟨11, by decide⟩) * W g 2 ⟨k.val, by omega⟩ * (W g 2 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          C.hDPackRes g _ (by unfold dPackResidualsWith; exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdp (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      have hsum : W g 2 0 + W g 2 1 + W g 2 2 + W g 2 3 + W g 2 4 = 1 :=
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hdp (C.hDPackRes g _ (by
          unfold dPackResidualsWith; exact List.mem_append_right _ List.mem_cons_self)))
      rcases hmoh 0 with m0 | m0 <;> rcases hmoh 4 with m4 | m4
      · change W g 2 0 = _ at m0; change W g 2 4 = _ at m4
        exact Or.inr (Or.inl (by dsimp only; rw [m0, m4]; decide))
      · change W g 2 0 = _ at m0; change W g 2 4 = _ at m4
        exact Or.inr (Or.inr ⟨by dsimp only; rw [m0, m4]; decide, _, _, _, _, _, rfl, h0lo, h0hi, h1lo, h1hi⟩)
      · change W g 2 0 = _ at m0; change W g 2 4 = _ at m4
        exact Or.inr (Or.inr ⟨by dsimp only; rw [m0, m4]; decide, _, _, _, _, _, rfl, h0lo, h0hi, h1lo, h1hi⟩)
      · exfalso
        rcases hmoh 1 with m1 | m1 <;> rcases hmoh 2 with m2 | m2 <;> rcases hmoh 3 with m3 | m3
        all_goals (change W g 2 0 = _ at m0; change W g 2 1 = _ at m1; change W g 2 2 = _ at m2; change W g 2 3 = _ at m3; change W g 2 4 = _ at m4; rw [m0, m1, m2, m3, m4] at hsum; exact absurd hsum (by decide))
    · -- `dChain`
      unfold dChainBusItems at hit
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨p, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      rcases (CoreAirBusCtx.dChain_flags_bool hdc (C.hDChainRes g)).2.2.1 with h5 | h5
      · exact Or.inr (Or.inl (by dsimp only; rw [h5]; decide))
      · have hStLt : ∀ l : Fin 4, (W g 1 ⟨2 * l.val, by omega⟩).toNat < 2 ^ 32 ∧
            (W g 1 ⟨2 * l.val + 1, by omega⟩).toNat < 2 ^ 32 ∧
            (W g 1 ⟨2 * (4 + l.val), by omega⟩).toNat < 2 ^ 32 ∧
            (W g 1 ⟨2 * (4 + l.val) + 1, by omega⟩).toNat < 2 ^ 32 := fun l =>
          hB2OutLt (h := W g 2 9) (l := Goldilocks.ofNat l.val) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
            unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold dChainBusItems
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases hp : l.val % 2 = 0
            · left; have h2 : 2 * (l.val / 2) = l.val := by omega
              simp only [h5, h2]
            · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
              simp only [h5, h2]⟩)
        have hW1 : ∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 2 ^ 32 := fun k => by
          by_cases h8 : k.val < 8
          · have h := hStLt ⟨k.val / 2, by omega⟩
            by_cases hp : k.val % 2 = 0
            · have h1 := h.1; dsimp only at h1
              rwa [show (⟨2 * (k.val / 2), by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
            · have h1 := h.2.1; dsimp only at h1
              rwa [show (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
          · have h := hStLt ⟨(k.val - 8) / 2, by omega⟩
            by_cases hp : k.val % 2 = 0
            · have h1 := h.2.2.1; dsimp only at h1
              rwa [show (⟨2 * (4 + (k.val - 8) / 2), by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
            · have h1 := h.2.2.2; dsimp only at h1
              rwa [show (⟨2 * (4 + (k.val - 8) / 2) + 1, by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ from Fin.ext (by dsimp only; omega)] at h1
        exact Or.inr (Or.inr ⟨by dsimp only; rw [h5]; decide, _, _, _, _, _, rfl,
          hW1 ⟨4 * p.val, by omega⟩, hW1 ⟨4 * p.val + 1, by omega⟩,
          hW1 ⟨4 * p.val + 2, by omega⟩, hW1 ⟨4 * p.val + 3, by omega⟩⟩)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

end WhirVerAirBusCtx

/-! ## 3. `SharedCoprocTrace`: Shared `d_pack` (`mode 0..4`) & `d_chain` (`mode 5` + `TAG_B2_CALL`) Extraction -/

/-- Shared coprocessor extraction bundle instantiated by BOTH `CoreChipAir` v2 and `WhirVerAir`. -/
structure SharedCoprocTrace (m : ℕ) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem) (pubItems : List GlBusItem) where
  b2 : SharedBlake2bTrace m W rowItems pubItems
  isDPack  : Fin (2 ^ (m - 2)) → Prop
  isDChain : Fin (2 ^ (m - 2)) → Prop
  hDPack   : ∀ g, isDPack g →
    rowItems g = dPackBusItems (W g) ∧
    ∀ r ∈ dPackResidualsWith (1 : Goldilocks) inv2Base inv256Base (W g), r = Goldilocks.zero
  hDChain  : ∀ g, isDChain g →
    rowItems g = dChainBusItems (W g) ∧
    ∀ r ∈ dChainResidualsWith (1 : Goldilocks) (W g), r = Goldilocks.zero
  hNoPubCoproc : ∀ it ∈ pubItems, it.2.1 ≠ tagPackCall ∧ it.2.1 ≠ tagB2Call
  hPackCallOnly : ∀ g it, it ∈ rowItems g → it.2.1 = tagPackCall →
    it.1 = 1 ∨ it.1 = 0 ∨ isDPack g ∨ isDChain g
  hB2CallOnly : ∀ g it, it ∈ rowItems g → it.2.1 = tagB2Call →
    it.1 = 1 ∨ it.1 = 0 ∨ isDChain g

namespace SharedCoprocTrace

variable {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
  {rowItems : Fin (2 ^ (m - 2)) → List GlBusItem} {pubItems : List GlBusItem}

/-- **Unified `TAG_PACK_CALL` Soundness (`mode ∈ 0..5`):**
ANY `+1` `TAG_PACK_CALL` client forces exact `packTable` writes (`mode = 0, 4, 5`) or exact
`SPLIT_U64` (`mode = 1, 2, 3`) with zero wraparound! -/
theorem tagPackCall_sound (S : SharedCoprocTrace m W rowItems pubItems)
    {callId mode in0 in1 out0 out1 extra : Goldilocks}
    (hex : (1, tagPackCall, [callId, mode, in0, in1, out0, out1, extra]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    let pt := packTableOfTrace W (fun g => S.b2.isSM g 0)
    let bt := b2TableOfTrace W
    (mode = Goldilocks.ofNat 0 ∧ in1 = in1 ∧ out1 = 0 ∧ extra = 0 ∧
      out0.toNat < 2 ^ 26 ∧ pt out0.toNat = (in0.toNat.toUInt64, in1.toNat.toUInt64)) ∨
    (mode = Goldilocks.ofNat 1 ∧ in1 = 0 ∧ extra = 0 ∧
      out0 = Goldilocks.ofNat (in0.toNat % 2 ^ 32) ∧ out1 = Goldilocks.ofNat (in0.toNat / 2 ^ 32)) ∨
    (mode = Goldilocks.ofNat 2 ∧ in1 = 0 ∧ extra = 0 ∧
      out0 = Goldilocks.ofNat (in0.toNat % 256) ∧ out1 = Goldilocks.ofNat (in0.toNat / 256)) ∨
    (mode = Goldilocks.ofNat 3 ∧ in1 = 0 ∧ extra = 0 ∧
      out0 = Goldilocks.ofNat (in0.toNat % 2) ∧ out1 = Goldilocks.ofNat (in0.toNat / 2)) ∨
    (mode = Goldilocks.ofNat 4 ∧
      in0.toNat < 2 ^ 32 ∧ in1.toNat < 2 ^ 32 ∧ out0.toNat < 2 ^ 32 ∧ out1.toNat < 2 ^ 32 ∧
      extra.toNat < 2 ^ 26 ∧
      pt extra.toNat =
        (in0.toNat.toUInt64 ||| (in1.toNat.toUInt64 <<< 32),
         out0.toNat.toUInt64 ||| (out1.toNat.toUInt64 <<< 32))) ∨
    (mode = Goldilocks.ofNat 5 ∧ out0 = 0 ∧ out1 = 0 ∧ extra = 0 ∧
      in0.toNat < 2 ^ 26 ∧
      let d := bt in1.toNat
      pt in0.toNat = (d.w0, d.w1) ∧ pt (in0.toNat + 1) = (d.w2, d.w3) ∧
      pt (in0.toNat + 2) = (d.w4, d.w5) ∧ pt (in0.toNat + 3) = (d.w6, d.w7)) := by
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, g, hne0, hserv, hmemG⟩ :=
    glBus_exists_server_of_const_client S.b2.hwt S.b2.hbal tagPackCall (by decide)
      [callId, mode, in0, in1, out0, out1, extra] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), it.1 ≠ 0 ∧ (S.isDPack g ∨ S.isDChain g) ∧ it ∈ rowItems g)
      (Or.inl (by rw [h1_nat, one_mul]; exact S.b2.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          by_cases hz : it.1 = 0
          · exact Or.inr (Or.inl hz)
          · rcases S.hPackCallOnly g' it hm htag with h1' | h0' | hdp | hdc
            · exact Or.inl h1'
            · exact Or.inr (Or.inl h0')
            · exact Or.inr (Or.inr ⟨g', hz, Or.inl hdp, hm⟩)
            · exact Or.inr (Or.inr ⟨g', hz, Or.inr hdc, hm⟩)
        · exact absurd htag (S.hNoPubCoproc it h2).1)
  rcases hserv with hdp | hdc
  · -- Server is `d_pack` (`mode ∈ 0..4`)!
    obtain ⟨hitems, hres⟩ := S.hDPack g hdp
    rw [hitems] at hmemG
    have hpcEq : it = (-1, tagPackCall, [W g 1 7, W g 1 6, W g 1 8, W g 1 9, W g 2 6, W g 2 7, W g 1 10]) := by
      unfold dPackBusItems at hmemG
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemG
      rcases hmemG with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl)
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
    rw [hpcEq] at hvals; dsimp only at hvals
    rcases List.cons.inj hvals with ⟨_, hvals⟩
    rcases List.cons.inj hvals with ⟨em, hvals⟩
    rcases List.cons.inj hvals with ⟨ei0, hvals⟩
    rcases List.cons.inj hvals with ⟨ei1, hvals⟩
    rcases List.cons.inj hvals with ⟨eo0, hvals⟩
    rcases List.cons.inj hvals with ⟨eo1, hvals⟩
    rcases List.cons.inj hvals with ⟨eex, _⟩
    have hbLt : ∀ k : Fin 16, (W g 0 ⟨k.val, by omega⟩).toNat < 256 := fun k =>
      (S.b2.hXorSound (a := W g 0 ⟨k.val, by omega⟩) (b := 0) (c := W g 0 ⟨k.val, by omega⟩) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold dPackBusItems
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : k.val % 2 = 0
        · left; have h2 : 2 * (k.val / 2) = k.val := by omega
          simp only [h2]
        · right; have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
          simp only [h2]⟩)).1
    let b0 : Fin 8 → ℕ := fun j => (W g 0 ⟨j.val, by omega⟩).toNat
    let b1 : Fin 8 → ℕ := fun j => (W g 0 ⟨8 + j.val, by omega⟩).toNat
    have hw0 : ∀ j : Fin 8, W g 0 ⟨j.val, by omega⟩ = Goldilocks.ofNat (b0 j) := fun j =>
      (gl_toNat_ofNat_self _).symm
    have hw1 : ∀ j : Fin 8, W g 0 ⟨8 + j.val, by omega⟩ = Goldilocks.ofNat (b1 j) := fun j =>
      (gl_toNat_ofNat_self _).symm
    have hq0 : W g 2 3 = 1 → (W g 1 5).toNat < 128 := fun hm3 => by
      have hm : (1, tagXor, [W g 1 5, Goldilocks.ofNat 128, W g 1 5 + Goldilocks.ofNat 128]) ∈ rowItems g := by
        rw [hitems]; unfold dPackBusItems; rw [← hm3]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact tagXor_lt_128 (S.b2.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hm⟩))
    have hlo0 : lo32 (fun j : Fin 8 => W g 0 ⟨j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat b0) :=
      toZMod_injective (by rw [toZMod_lo32 _ b0 (fun j => by rw [hw0 j, toZMod_ofNat]), toZMod_ofNat])
    have hhi0 : hi32 (fun j : Fin 8 => W g 0 ⟨j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat b0) :=
      toZMod_injective (by rw [toZMod_hi32 _ b0 (fun j => by rw [hw0 j, toZMod_ofNat]), toZMod_ofNat])
    have hlo1 : lo32 (fun j : Fin 8 => W g 0 ⟨8 + j.val, by omega⟩) = Goldilocks.ofNat (lo32Nat b1) :=
      toZMod_injective (by rw [toZMod_lo32 _ b1 (fun j => by rw [hw1 j, toZMod_ofNat]), toZMod_ofNat])
    have hhi1 : hi32 (fun j : Fin 8 => W g 0 ⟨8 + j.val, by omega⟩) = Goldilocks.ofNat (hi32Nat b1) :=
      toZMod_injective (by rw [toZMod_hi32 _ b1 (fun j => by rw [hw1 j, toZMod_ofNat]), toZMod_ofNat])
    have hPackOf : W g 2 0 + W g 2 4 = 1 →
        (W g 2 5).toNat < 2 ^ 26 ∧
        packTableOfTrace W (fun g' => S.b2.isSM g' 0) (W g 2 5).toNat =
          (u64OfHalves (lo32Nat b0) (hi32Nat b0), u64OfHalves (lo32Nat b1) (hi32Nat b1)) := fun h04 => by
      have hmP : (-(Goldilocks.ofNat 4), tagU64Pack,
          [W g 2 5, Goldilocks.ofNat (lo32Nat b0), Goldilocks.ofNat (hi32Nat b0),
           Goldilocks.ofNat (lo32Nat b1), Goldilocks.ofNat (hi32Nat b1)]) ∈ rowItems g := by
        rw [hitems]; unfold dPackBusItems; dsimp only
        rw [hlo0, hhi0, hlo1, hhi1, h04, show -(Goldilocks.ofNat 4) * (1 : Goldilocks) = -(Goldilocks.ofNat 4) by decide]
        exact List.mem_append_right _ List.mem_cons_self
      have hexP : _ ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
        List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmP⟩
      have hpidLt := (S.b2.u64Pack_pid_lt (Or.inl hexP)).2
      have hpe := (S.b2.u64Pack_exact (Or.inl hexP)).choose_spec.choose_spec.2.2.2.2.2.2
      have hlt0 := lo32Nat_lt b0 (fun j => hbLt ⟨j.val, by omega⟩)
      have hlt1 := hi32Nat_lt b0 (fun j => hbLt ⟨j.val, by omega⟩)
      have hlt2 := lo32Nat_lt b1 (fun j => hbLt ⟨8 + j.val, by omega⟩)
      have hlt3 := hi32Nat_lt b1 (fun j => hbLt ⟨8 + j.val, by omega⟩)
      rw [gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
          gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
          gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
          gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hpe
      exact ⟨hpidLt, hpe⟩
    have hmohSum04 : W g 1 6 = Goldilocks.ofNat 0 ∨ W g 1 6 = Goldilocks.ofNat 4 → W g 2 0 + W g 2 4 = 1 := fun h04 => by
      have hbo : ∀ k : Fin 5, W g 2 ⟨k.val, by omega⟩ = 0 ∨ W g 2 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hr : (1 : Goldilocks) * W g 2 ⟨k.val, by omega⟩ * (W g 2 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          hres _ (by unfold dPackResidualsWith; exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one rfl (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      have hs : W g 2 0 + W g 2 1 + W g 2 2 + W g 2 3 + W g 2 4 = 1 :=
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one rfl (hres _ (by unfold dPackResidualsWith; exact List.mem_append_right _ List.mem_cons_self)))
      have hmEq : W g 1 6 = W g 2 1 + fieldOfNat 2 * W g 2 2 + fieldOfNat 3 * W g 2 3 + fieldOfNat 4 * W g 2 4 :=
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one rfl (hres _ (by unfold dPackResidualsWith; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hsum : ((List.finRange 5).map fun k : Fin 5 => W g 2 ⟨k.val, by omega⟩).sum = 1 := by
        rw [gl_sum_fin5_eq]; exact hs
      obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) (fun k : Fin 5 => W g 2 ⟨k.val, by omega⟩) hbo hsum
      have hev : ∀ k : Fin 5, W g 2 ⟨k.val, by omega⟩ = if k = k0 then 1 else 0 := fun k => by
        by_cases h : k = k0
        · subst h; simp [hk1]
        · simp [h, hk0 k h]
      change W g 2 ⟨(0 : Fin 5).val, by omega⟩ + W g 2 ⟨(4 : Fin 5).val, by omega⟩ = 1
      have hm' : W g 1 6 = W g 2 ⟨(1 : Fin 5).val, by omega⟩ + fieldOfNat 2 * W g 2 ⟨(2 : Fin 5).val, by omega⟩ +
          fieldOfNat 3 * W g 2 ⟨(3 : Fin 5).val, by omega⟩ + fieldOfNat 4 * W g 2 ⟨(4 : Fin 5).val, by omega⟩ := hmEq
      rw [hev 1, hev 2, hev 3, hev 4] at hm'; rw [hev 0, hev 4]
      fin_cases k0
      · decide
      · exfalso; rcases h04 with h | h <;> (rw [h] at hm'; exact absurd hm' (by decide))
      · exfalso; rcases h04 with h | h <;> (rw [h] at hm'; exact absurd hm' (by decide))
      · exfalso; rcases h04 with h | h <;> (rw [h] at hm'; exact absurd hm' (by decide))
      · decide
    rcases dPackResidualsWith_sound (W g) rfl hres b0 b1 (fun j => hbLt ⟨j.val, by omega⟩)
        (fun j => hbLt ⟨8 + j.val, by omega⟩) hw0 hw1 hq0 with
      ⟨hm0, hw0Lt, hw1Lt, hi0, hi1, ho0, ho1, hex0⟩ |
      ⟨hm1, hw0Lt, hi0, hi1, hex0, ho0, ho1⟩ |
      ⟨hm2, hw0Lt, hi0, hi1, hex0, ho0, ho1⟩ |
      ⟨hm3, hw0Lt, hi0, hi1, hex0, ho0, ho1⟩ |
      ⟨hm4, hi0, hi1, ho0, ho1, hexP⟩
    · left
      obtain ⟨hpidLt, hpt⟩ := hPackOf (hmohSum04 (Or.inl hm0))
      have hu0 : u64OfHalves (lo32Nat b0) (hi32Nat b0) = in0.toNat.toUInt64 := by
        rw [← ei0, hi0, gl_ofNat_toNat_eq_of_lt hw0Lt]
        have hlt := lo32Nat_lt b0 (fun j => hbLt ⟨j.val, by omega⟩)
        have hltH := hi32Nat_lt b0 (fun j => hbLt ⟨j.val, by omega⟩)
        rw [u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨j.val, by omega⟩)]
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (u64OfBytes b0).toNat = (lo32Nat b0 + 2 ^ 32 * hi32Nat b0).toUInt64.toNat
        rw [u64OfBytes_toNat b0 (fun j => hbLt ⟨j.val, by omega⟩), UInt64.toNat_ofNat']
        have : UInt64.size = 2 ^ 64 := rfl
        rw [Nat.mod_eq_of_lt (by omega)]; unfold wordNat lo32Nat hi32Nat; omega
      have hu1 : u64OfHalves (lo32Nat b1) (hi32Nat b1) = in1.toNat.toUInt64 := by
        rw [← ei1, hi1, gl_ofNat_toNat_eq_of_lt hw1Lt]
        have hlt := lo32Nat_lt b1 (fun j => hbLt ⟨8 + j.val, by omega⟩)
        have hltH := hi32Nat_lt b1 (fun j => hbLt ⟨8 + j.val, by omega⟩)
        rw [u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨8 + j.val, by omega⟩)]
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (u64OfBytes b1).toNat = (lo32Nat b1 + 2 ^ 32 * hi32Nat b1).toUInt64.toNat
        rw [u64OfBytes_toNat b1 (fun j => hbLt ⟨8 + j.val, by omega⟩), UInt64.toNat_ofNat']
        have : UInt64.size = 2 ^ 64 := rfl
        rw [Nat.mod_eq_of_lt (by omega)]; unfold wordNat lo32Nat hi32Nat; omega
      exact ⟨em.symm.trans hm0, rfl, eo1.symm.trans ho1, eex.symm.trans hex0,
        by rw [← eo0, ho0]; exact hpidLt, by rw [← eo0, ho0, hpt, hu0, hu1]⟩
    · right; left
      have hinN : in0.toNat = lo32Nat b0 + 2 ^ 32 * hi32Nat b0 := by
        rw [← ei0, hi0, gl_ofNat_toNat_eq_of_lt hw0Lt]
      exact ⟨em.symm.trans hm1, ei1.symm.trans hi1, eex.symm.trans hex0,
        by rw [hinN]; exact eo0.symm.trans ho0, by rw [hinN]; exact eo1.symm.trans ho1⟩
    · right; right; left
      have hinN : in0.toNat = lo32Nat b0 + 2 ^ 32 * hi32Nat b0 := by
        rw [← ei0, hi0, gl_ofNat_toNat_eq_of_lt hw0Lt]
      exact ⟨em.symm.trans hm2, ei1.symm.trans hi1, eex.symm.trans hex0,
        by rw [hinN]; exact eo0.symm.trans ho0, by rw [hinN]; exact eo1.symm.trans ho1⟩
    · right; right; right; left
      have hinN : in0.toNat = lo32Nat b0 + 2 ^ 32 * hi32Nat b0 := by
        rw [← ei0, hi0, gl_ofNat_toNat_eq_of_lt hw0Lt]
      exact ⟨em.symm.trans hm3, ei1.symm.trans hi1, eex.symm.trans hex0,
        by rw [hinN]; exact eo0.symm.trans ho0, by rw [hinN]; exact eo1.symm.trans ho1⟩
    · right; right; right; right; left
      obtain ⟨hpidLt, hpt⟩ := hPackOf (hmohSum04 (Or.inr hm4))
      have hlt0 := lo32Nat_lt b0 (fun j => hbLt ⟨j.val, by omega⟩)
      have hlt1 := hi32Nat_lt b0 (fun j => hbLt ⟨j.val, by omega⟩)
      have hlt2 := lo32Nat_lt b1 (fun j => hbLt ⟨8 + j.val, by omega⟩)
      have hlt3 := hi32Nat_lt b1 (fun j => hbLt ⟨8 + j.val, by omega⟩)
      have en0 : in0.toNat = lo32Nat b0 := by rw [← ei0, hi0, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      have en1 : in1.toNat = hi32Nat b0 := by rw [← ei1, hi1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      have en2 : out0.toNat = lo32Nat b1 := by rw [← eo0, ho0, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      have en3 : out1.toNat = hi32Nat b1 := by rw [← eo1, ho1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      refine ⟨em.symm.trans hm4, by omega, by omega, by omega, by omega, by rw [← eex, hexP]; exact hpidLt, ?_⟩
      rw [← eex, hexP, hpt, en0, en1, en2, en3]
      exact Prod.ext (u64OfHalves_eq_or_shl32 hlt0 hlt1) (u64OfHalves_eq_or_shl32 hlt2 hlt3)
  · -- Server is `d_chain` (`mode = 5`, `PACK_STATE`)!
    right; right; right; right; right
    obtain ⟨hitems, hres⟩ := S.hDChain g hdc
    rw [hitems] at hmemG
    have hpcEq : it = (-(W g 2 5), tagPackCall, [W g 2 11, Goldilocks.ofNat 5, W g 2 10, W g 2 9, 0, 0, 0]) := by
      unfold dChainBusItems at hmemG
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemG
      rcases hmemG with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
      all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
    rw [hpcEq] at hvals hne0; dsimp only at hvals hne0
    rcases List.cons.inj hvals with ⟨_, hvals⟩
    rcases List.cons.inj hvals with ⟨em, hvals⟩
    rcases List.cons.inj hvals with ⟨ei0, hvals⟩
    rcases List.cons.inj hvals with ⟨ei1, hvals⟩
    rcases List.cons.inj hvals with ⟨eo0, hvals⟩
    rcases List.cons.inj hvals with ⟨eo1, hvals⟩
    rcases List.cons.inj hvals with ⟨eex, _⟩
    have h5bool := (CoreAirBusCtx.dChain_flags_bool rfl hres).2.2.1
    have h5 : W g 2 5 = 1 := by
      rcases h5bool with h0 | h1
      · exfalso; rw [h0] at hne0; exact hne0 (by decide)
      · exact h1
    -- All 4 lanes of `pStOut` pin `W g 1 0..15` to `b2TableOfTrace W (W g 2 9).toNat`!
    have hOut : ∀ l : Fin 4,
        (W g 1 ⟨2 * l.val, by omega⟩, W g 1 ⟨2 * l.val + 1, by omega⟩,
         W g 1 ⟨2 * (4 + l.val), by omega⟩, W g 1 ⟨2 * (4 + l.val) + 1, by omega⟩) =
        digest64LaneLimbs (b2TableOfTrace W (W g 2 9).toNat) l.val := fun l => by
      have hmO : (1, tagB2Out, [W g 2 9, Goldilocks.ofNat l.val,
          W g 1 ⟨2 * l.val, by omega⟩, W g 1 ⟨2 * l.val + 1, by omega⟩,
          W g 1 ⟨2 * (4 + l.val), by omega⟩, W g 1 ⟨2 * (4 + l.val) + 1, by omega⟩]) ∈ rowItems g := by
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [h5, h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [h5, h2]
      have hs := (S.b2.tagB2Out_sound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmO⟩)).2.2.2.2.2.2.2
      rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega)] at hs
      exact hs.symm
    -- All 4 pairs of `pStPack` pin `packTableOfTrace` at `msgPairBase + p`!
    have hPack : ∀ p : Fin 4,
        (W g 2 10 + Goldilocks.ofNat p.val).toNat < 2 ^ 26 ∧
        packTableOfTrace W (fun g' => S.b2.isSM g' 0) (W g 2 10 + Goldilocks.ofNat p.val).toNat =
          (u64OfHalves (W g 1 ⟨4 * p.val, by omega⟩).toNat (W g 1 ⟨4 * p.val + 1, by omega⟩).toNat,
           u64OfHalves (W g 1 ⟨4 * p.val + 2, by omega⟩).toNat (W g 1 ⟨4 * p.val + 3, by omega⟩).toNat) := fun p => by
      have hmP : (-(Goldilocks.ofNat 4), tagU64Pack,
          [W g 2 10 + Goldilocks.ofNat p.val,
           W g 1 ⟨4 * p.val, by omega⟩, W g 1 ⟨4 * p.val + 1, by omega⟩,
           W g 1 ⟨4 * p.val + 2, by omega⟩, W g 1 ⟨4 * p.val + 3, by omega⟩]) ∈ rowItems g := by
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩))
        simp only [List.mem_singleton, h5, show -(Goldilocks.ofNat 4) * (1 : Goldilocks) = -(Goldilocks.ofNat 4) by decide]
      have hexP := List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmP⟩
      exact ⟨(S.b2.u64Pack_pid_lt (Or.inl hexP)).2, (S.b2.u64Pack_exact (Or.inl hexP)).choose_spec.choose_spec.2.2.2.2.2.2⟩
    have hpbLt : (W g 2 10).toNat < 2 ^ 26 := by
      have h0 : (W g 2 10 + Goldilocks.ofNat 0).toNat < 2 ^ 26 := (hPack 0).1
      rwa [show W g 2 10 + Goldilocks.ofNat 0 = W g 2 10 by
        apply toZMod_injective; simp [Goldilocks.toZMod_add, toZMod_ofNat]] at h0
    have haddN : ∀ k : ℕ, k < 4 → (W g 2 10 + Goldilocks.ofNat k).toNat = (W g 2 10).toNat + k := fun k hk => by
      have hEq : W g 2 10 + Goldilocks.ofNat k = Goldilocks.ofNat ((W g 2 10).toNat + k) := by
        apply toZMod_injective
        rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, gl_toNat_eq_toZMod_val]
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    have huEq : ∀ (a : UInt64) (lo hi : Goldilocks),
        lo = Goldilocks.ofNat (a.toNat % 2 ^ 32) → hi = Goldilocks.ofNat (a.toNat / 2 ^ 32) →
        u64OfHalves lo.toNat hi.toNat = a := fun a lo hi hlo hhi => by
      have ha64 : a.toNat < 2 ^ 64 := a.toNat_lt
      rw [hlo, hhi, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
          gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      have hmod := u64Lo32_u64OfHalves (lo := a.toNat % 2 ^ 32) (hi := a.toNat / 2 ^ 32) (by omega) (by omega)
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat = a.toNat
      have hlt64 := (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat_lt
      have h1 : (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat % 2 ^ 32 = a.toNat % 2 ^ 32 := hmod.1
      have h2 : (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat / 2 ^ 32 = a.toNat / 2 ^ 32 := hmod.2
      omega
    have hl0 := hOut 0; have hl1 := hOut 1; have hl2 := hOut 2; have hl3 := hOut 3
    dsimp only [digest64LaneLimbs, digest64Words] at hl0 hl1 hl2 hl3
    simp only [Prod.mk.injEq] at hl0 hl1 hl2 hl3
    have hp0 := (hPack 0).2
    rw [show (W g 2 10 + Goldilocks.ofNat (0 : Fin 4).val).toNat = (W g 2 10).toNat from by
      simpa [Nat.add_zero] using haddN 0 (by decide)] at hp0
    have hp1 := (hPack 1).2
    rw [show (W g 2 10 + Goldilocks.ofNat (1 : Fin 4).val).toNat = (W g 2 10).toNat + 1 from haddN 1 (by decide)] at hp1
    have hp2 := (hPack 2).2
    rw [show (W g 2 10 + Goldilocks.ofNat (2 : Fin 4).val).toNat = (W g 2 10).toNat + 2 from haddN 2 (by decide)] at hp2
    have hp3 := (hPack 3).2
    rw [show (W g 2 10 + Goldilocks.ofNat (3 : Fin 4).val).toNat = (W g 2 10).toNat + 3 from haddN 3 (by decide)] at hp3
    refine ⟨em.symm, eo0.symm, eo1.symm, eex.symm, by rw [← ei0]; exact hpbLt, ?_, ?_, ?_, ?_⟩
    · rw [← ei0, ← ei1, hp0]; exact Prod.ext (huEq _ _ _ hl0.1 hl0.2.1) (huEq _ _ _ hl1.1 hl1.2.1)
    · rw [← ei0, ← ei1, hp1]; exact Prod.ext (huEq _ _ _ hl2.1 hl2.2.1) (huEq _ _ _ hl3.1 hl3.2.1)
    · rw [← ei0, ← ei1, hp2]; exact Prod.ext (huEq _ _ _ hl0.2.2.1 hl0.2.2.2) (huEq _ _ _ hl1.2.2.1 hl1.2.2.2)
    · rw [← ei0, ← ei1, hp3]; exact Prod.ext (huEq _ _ _ hl2.2.2.1 hl2.2.2.2) (huEq _ _ _ hl3.2.2.1 hl3.2.2.2)

/-- **`TAG_B2_CALL` Soundness (`d_chain` RPC compression):**
ANY `+1` `TAG_B2_CALL` client `[callId, hCur, tLo, f0, isFirst, domOrHPrev]` forces:
- `isFirst ∈ {0, 1}`, `tLo.toNat < 2^32`, `f0.toNat < 2`,
- `isFirst = 1 → domOrHPrev.toNat < numBlake2bDomains`, AND
- `b2TableOfTrace W hCur.toNat = Blake2b.compress hIn (packTableBlock packTable hCur.toNat) tLo.toNat.toUInt64 0 (f0 == 1)`! -/
theorem tagB2Call_sound (S : SharedCoprocTrace m W rowItems pubItems)
    {callId hCur tLo f0 isFirst domOrHPrev : Goldilocks}
    (hex : (1, tagB2Call, [callId, hCur, tLo, f0, isFirst, domOrHPrev]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    isFirst.toNat < 2 ∧ tLo.toNat < 2 ^ 32 ∧ f0.toNat < 2 ∧
    (isFirst.toNat = 1 → domOrHPrev.toNat < numBlake2bDomains) ∧
    b2TableOfTrace W hCur.toNat =
      Blake2b.compress
        (if isFirst.toNat = 1 then blake2bDomainH0 domOrHPrev.toNat else b2TableOfTrace W domOrHPrev.toNat)
        (packTableBlock (packTableOfTrace W (fun g => S.b2.isSM g 0)) hCur.toNat)
        tLo.toNat.toUInt64 0 (f0 == Goldilocks.one) := by
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, g, hne0, hdc, hmemG⟩ :=
    glBus_exists_server_of_const_client S.b2.hwt S.b2.hbal tagB2Call (by decide)
      [callId, hCur, tLo, f0, isFirst, domOrHPrev] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), it.1 ≠ 0 ∧ S.isDChain g ∧ it ∈ rowItems g)
      (Or.inl (by rw [h1_nat, one_mul]; exact S.b2.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          by_cases hz : it.1 = 0
          · exact Or.inr (Or.inl hz)
          · rcases S.hB2CallOnly g' it hm htag with h1' | h0' | hdc'
            · exact Or.inl h1'
            · exact Or.inr (Or.inl h0')
            · exact Or.inr (Or.inr ⟨g', hz, hdc', hm⟩)
        · exact absurd htag (S.hNoPubCoproc it h2).2)
  obtain ⟨hitems, hres⟩ := S.hDChain g hdc
  rw [hitems] at hmemG
  have hbcEq : it = (-(W g 2 7 - W g 2 6), tagB2Call,
      [W g 2 11, W g 2 2, W g 2 0, W g 2 1, W g 2 4, W g 2 15]) := by
    unfold dChainBusItems at hmemG
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
  rw [hbcEq] at hvals hne0; dsimp only at hvals hne0
  rcases List.cons.inj hvals with ⟨_, hvals⟩
  rcases List.cons.inj hvals with ⟨ehc, hvals⟩
  rcases List.cons.inj hvals with ⟨etlo, hvals⟩
  rcases List.cons.inj hvals with ⟨ef0, hvals⟩
  rcases List.cons.inj hvals with ⟨efst, hvals⟩
  rcases List.cons.inj hvals with ⟨edom, _⟩
  have hfl := CoreAirBusCtx.dChain_flags_bool rfl hres
  have hlogic : ∀ r ∈
      [ (1 : Goldilocks) * W g 2 7 * W g 2 5,
        (1 : Goldilocks) * ((1 : Goldilocks) - W g 2 7) * W g 2 4,
        (1 : Goldilocks) * ((1 : Goldilocks) - W g 2 7) * W g 2 6,
        (1 : Goldilocks) * W g 2 14 * ((1 : Goldilocks) - W g 2 6),
        (1 : Goldilocks) * W g 2 14 * ((1 : Goldilocks) - W g 2 4),
        (1 : Goldilocks) * (W g 2 6 - W g 2 14) * W g 2 4,
        (1 : Goldilocks) * ((1 : Goldilocks) - W g 2 6) * W g 2 12,
        (1 : Goldilocks) * W g 2 4 * W g 2 12,
        (1 : Goldilocks) * W g 2 6 * (W g 2 0 - fieldOfNat 128 * (W g 2 12 + 1)),
        (1 : Goldilocks) * W g 2 6 * (W g 2 1 - W g 2 13),
        (1 : Goldilocks) * W g 2 6 * W g 2 8,
        (1 : Goldilocks) * W g 2 4 * (W g 2 15 - W g 2 8),
        (1 : Goldilocks) * ((1 : Goldilocks) - W g 2 4) * (W g 2 15 - W g 2 3) ], r = Goldilocks.zero := fun r hr =>
    hres r (by unfold dChainResidualsWith; exact List.mem_append_left _ (List.mem_append_right _ hr))
  -- `-(hasB2In - isRomBlk) ≠ 0` + `(1 - hasB2In) * isRomBlk = 0` forces `hasB2In = 1 ∧ isRomBlk = 0`!
  have h7_6 : W g 2 7 = 1 ∧ W g 2 6 = 0 := by
    have h176 : ((1 : Goldilocks) - W g 2 7) * W g 2 6 = Goldilocks.zero :=
      gl_mul_eq_zero_of_one rfl (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod (hlogic _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
    rcases hfl.2.2.2.2.1 with h7 | h7 <;> rcases hfl.2.2.2.1 with h6 | h6
    · exfalso; rw [h7, h6] at hne0; exact hne0 (by decide)
    · exfalso; rw [h7, h6] at h176; exact absurd h176 (by decide)
    · exact ⟨h7, h6⟩
    · exfalso; rw [h7, h6] at hne0; exact hne0 (by decide)
  have hf0Lt : f0.toNat < 2 := by
    rcases hfl.1 with h | h <;> (rw [← ef0, h]; decide)
  have hf0Bool : f0 = 0 ∨ f0 = 1 := by
    rcases hfl.1 with h | h <;> [exact Or.inl (ef0.symm.trans h); exact Or.inr (ef0.symm.trans h)]
  -- Split on `isFirst ∈ {0, 1}`!
  rcases hfl.2.1 with hfst0 | hfst1
  · -- `isFirst = 0`: `domOrHPrev = hPrev`, `pPrev` has mult `1` → `W g 0 0..15 = b2TableOfTrace W hPrev.toNat`!
    have hfstN : isFirst.toNat = 0 := by rw [← efst, hfst0]; decide
    have hdomEq : domOrHPrev = W g 2 3 := by
      have hr := hlogic _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))
      rw [hfst0] at hr
      have h1 : (1 : Goldilocks) * ((1 : Goldilocks) - 0) = 1 := by decide
      exact edom.symm.trans (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 hr))
    let hIn := b2TableOfTrace W domOrHPrev.toNat
    have hOut : ∀ l : Fin 4,
        (W g 0 ⟨2 * l.val, by omega⟩, W g 0 ⟨2 * l.val + 1, by omega⟩,
         W g 0 ⟨2 * (4 + l.val), by omega⟩, W g 0 ⟨2 * (4 + l.val) + 1, by omega⟩) =
        digest64LaneLimbs hIn l.val := fun l => by
      have hmO : (1, tagB2Out, [W g 2 3, Goldilocks.ofNat l.val,
          W g 0 ⟨2 * l.val, by omega⟩, W g 0 ⟨2 * l.val + 1, by omega⟩,
          W g 0 ⟨2 * (4 + l.val), by omega⟩, W g 0 ⟨2 * (4 + l.val) + 1, by omega⟩]) ∈ rowItems g := by
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hsub : W g 2 7 - W g 2 4 = 1 := by rw [h7_6.1, hfst0]; decide
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [hsub, h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [hsub, h2]
      have hs := (S.b2.tagB2Out_sound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmO⟩)).2.2.2.2.2.2.2
      rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega), ← hdomEq] at hs
      exact hs.symm
    have hInMem : ∀ l : Fin 4,
        ((-1, tagB2In, [hCur, Goldilocks.ofNat l.val, 0,
            Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat % 2 ^ 32),
            Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat / 2 ^ 32), tLo, f0]) ∈
          (List.finRange (2 ^ (m - 2))).flatMap rowItems) ∧
        ((-1, tagB2In, [hCur, Goldilocks.ofNat l.val, 1,
            Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat % 2 ^ 32),
            Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat / 2 ^ 32), tLo, f0]) ∈
          (List.finRange (2 ^ (m - 2))).flatMap rowItems) := fun l => by
      have hl := hOut l
      have hl' : W g 0 ⟨2 * l.val, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat % 2 ^ 32) ∧
          W g 0 ⟨2 * l.val + 1, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat / 2 ^ 32) ∧
          W g 0 ⟨2 * (4 + l.val), by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat % 2 ^ 32) ∧
          W g 0 ⟨2 * (4 + l.val) + 1, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat / 2 ^ 32) := by
        fin_cases l <;> (dsimp only [digest64LaneLimbs, digest64Words, digestWord] at hl ⊢; simp only [Prod.mk.injEq] at hl; exact hl)
      constructor
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        left; rw [h7_6.1, ehc, etlo, ef0, hl'.1, hl'.2.1]
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; rw [h7_6.1, ehc, etlo, ef0, hl'.2.2.1, hl'.2.2.2]
    have ⟨_, htloLt, hcomp⟩ := S.b2.b2In_implies_compress (hIn := hIn) hf0Bool hInMem
    refine ⟨by omega, htloLt, hf0Lt, fun h => by omega, ?_⟩
    simp only [hfstN, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcomp
  · -- `isFirst = 1`: `domOrHPrev = domId`, `l6` `TAG_V7_CIRC` + `h0FixedRes` pin `W g 0 0..15 = blake2bDomainH0 domId`!
    have hfstN : isFirst.toNat = 1 := by rw [← efst, hfst1]; decide
    have hdomEq : domOrHPrev = W g 2 8 := by
      have hr := hlogic _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
      rw [hfst1] at hr
      have h1 : (1 : Goldilocks) * 1 = 1 := by decide
      exact edom.symm.trans (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 hr))
    have hmV7 : (1, tagV7Circ, [0, W g 2 8, W g 0 12, W g 0 13, W g 0 14, W g 0 15]) ∈ rowItems g := by
      rw [hitems]; unfold dChainBusItems; rw [← hfst1]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self)))
    obtain ⟨hdomLt, h6lo, h6hi, h7lo, h7hi⟩ := S.b2.hV7Circ (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmV7⟩)
    have hdomLt' : domOrHPrev.toNat < numBlake2bDomains := by rw [hdomEq]; exact hdomLt
    let hIn := blake2bDomainH0 domOrHPrev.toNat
    have hFixed : ∀ k : Fin 6,
        W g 0 ⟨2 * k.val, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨k.val, by omega⟩).toNat % 2 ^ 32) ∧
        W g 0 ⟨2 * k.val + 1, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨k.val, by omega⟩).toNat / 2 ^ 32) := fun k => by
      have h1 : (1 : Goldilocks) * W g 2 4 = 1 := by rw [hfst1]; decide
      have hlo := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hres _ (by
        unfold dChainResidualsWith; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩))))
      have hhi := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hres _ (by
        unfold dChainResidualsWith; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_of_mem _ List.mem_cons_self⟩))))
      have hfw := blake2bFixedH0Word_eq_domain domOrHPrev.toNat hdomLt' k
      rw [hfw] at hlo hhi
      exact ⟨hlo.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])),
             hhi.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))⟩
    have hInMem : ∀ l : Fin 4,
        ((-1, tagB2In, [hCur, Goldilocks.ofNat l.val, 0,
            Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat % 2 ^ 32),
            Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat / 2 ^ 32), tLo, f0]) ∈
          (List.finRange (2 ^ (m - 2))).flatMap rowItems) ∧
        ((-1, tagB2In, [hCur, Goldilocks.ofNat l.val, 1,
            Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat % 2 ^ 32),
            Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat / 2 ^ 32), tLo, f0]) ∈
          (List.finRange (2 ^ (m - 2))).flatMap rowItems) := fun l => by
      have hloW : W g 0 ⟨2 * l.val, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat % 2 ^ 32) ∧
          W g 0 ⟨2 * l.val + 1, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨l.val, by omega⟩).toNat / 2 ^ 32) :=
        hFixed ⟨l.val, by omega⟩
      have hhiW : W g 0 ⟨2 * (4 + l.val), by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat % 2 ^ 32) ∧
          W g 0 ⟨2 * (4 + l.val) + 1, by omega⟩ = Goldilocks.ofNat ((digestWord hIn ⟨4 + l.val, by omega⟩).toNat / 2 ^ 32) := by
        fin_cases l
        · exact hFixed ⟨4, by decide⟩
        · exact hFixed ⟨5, by decide⟩
        · exact ⟨by simpa [hIn, hdomEq, digestWord] using h6lo, by simpa [hIn, hdomEq, digestWord] using h6hi⟩
        · exact ⟨by simpa [hIn, hdomEq, digestWord] using h7lo, by simpa [hIn, hdomEq, digestWord] using h7hi⟩
      constructor
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        left; rw [h7_6.1, ehc, etlo, ef0, hloW.1, hloW.2]
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; rw [h7_6.1, ehc, etlo, ef0, hhiW.1, hhiW.2]
    have ⟨_, htloLt, hcomp⟩ := S.b2.b2In_implies_compress (hIn := hIn) hf0Bool hInMem
    refine ⟨by omega, htloLt, hf0Lt, fun _ => hdomLt', ?_⟩
    simp only [hfstN, ↓reduceIte]; exact hcomp

end SharedCoprocTrace

/-! ## 4. `CoreChipAir` v2 & `WhirVerAir` Coprocessor + Merkle RPC Instantiations -/

/-- Instantiate `SharedCoprocTrace` from `CoreAirBusCtx`! -/
def CoreAirBusCtx.toSharedCoproc {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries) :
    SharedCoprocTrace m W (coreRowBusItems W) (negSignedPubGlItems pubEntries) where
  b2 := C.toSharedBlake2b
  isDPack := fun g => coreRowModeOf (W g) = .dPack
  isDChain := fun g => coreRowModeOf (W g) = .dChain
  hDPack := fun g hmd =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [hmd],
     by have hdp := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        intro r hr; exact C.hDPackRes g r (by unfold dPackResiduals; rwa [hdp])⟩
  hDChain := fun g hmd =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [hmd],
     by have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        intro r hr; exact C.hDChainRes g r (by unfold dChainResiduals; rwa [hdc])⟩
  hNoPubCoproc := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPackCallOnly := fun g it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · unfold cpuIoBusItems cpuSharedBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      have hio := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hioB : ∀ k : Fin 8, W g 2 ⟨k.val, by omega⟩ = 0 ∨ W g 2 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hk : selCpuIo (W g) * W g 2 ⟨k.val, by omega⟩ * (W g 2 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          C.hCpuIoRes g _ (by unfold cpuIoResiduals; exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hk; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases hioB 3 with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
      · rcases hioB 4 with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
      · rcases hioB 5 with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
      · rcases hioB 7 with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hB2CallOnly := fun g it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · unfold cpuIoBusItems cpuSharedBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      have hio := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hk : selCpuIo (W g) * W g 2 1 * (W g 2 1 - 1) = Goldilocks.zero :=
        C.hCpuIoRes g _ (by unfold cpuIoResiduals; exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨1, by decide⟩, List.mem_finRange _, rfl⟩))
      rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hk; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact Or.inr (Or.inr rfl)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

/-- Instantiate `SharedCoprocTrace` from `WhirVerAirBusCtx`! -/
def WhirVerAirBusCtx.toSharedCoproc {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) :
    SharedCoprocTrace m W (whirVerRowBusItems phaseTable W) (negSignedPubGlItems pubEntries) where
  b2 := C.toSharedBlake2b
  isDPack := fun g => whirVerRowModeOf (W g) = .dPack
  isDChain := fun g => whirVerRowModeOf (W g) = .dChain
  hDPack := fun g hmd =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [hmd],
     by have hdp := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        intro r hr; exact C.hDPackRes g r (by rwa [hdp])⟩
  hDChain := fun g hmd =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [hmd],
     by have hdc := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
        intro r hr; exact C.hDChainRes g r (by rwa [hdc])⟩
  hNoPubCoproc := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPackCallOnly := fun g it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · unfold fsmMerkleBusItems fsmHeaderBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      rcases (C.fsmMerkle_memEn_bool hmd).2 with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · unfold fsmChBusItems fsmHeaderBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      · rcases C.fsmChOh_bool hmd ⟨4, by decide⟩ with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
      · rcases C.fsmChOh_bool hmd ⟨5, by decide⟩ with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
      · rcases C.fsmChOh_bool hmd ⟨6, by decide⟩ with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
      · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨8, by decide⟩) (k2 := ⟨9, by decide⟩) (by decide) with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
      · rcases C.fsmChOh_pair_bool hmd (k1 := ⟨8, by decide⟩) (k2 := ⟨9, by decide⟩) (by decide) with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)
  hB2CallOnly := fun g it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · unfold fsmChBusItems fsmHeaderBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      rcases C.fsmChOh_bool hmd ⟨1, by decide⟩ with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact Or.inr (Or.inr rfl)
    · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit)

/-- Helper: reconstruct one 64-byte half (`4` consecutive `packTable` pairs starting at `8 * hNode + off`)
from `4` `TAG_B2_OUT` lanes and `4` `TAG_U64_PACK` emissions matching `w bank`. -/
private theorem merkle_half_pack_eq {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {rowItems : Fin (2 ^ (m - 2)) → List GlBusItem} {pubItems : List GlBusItem}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {g : Fin (2 ^ (m - 2))} {bank : Fin 4} {hChild hNode : Goldilocks} {off : ℕ}
    (hoff : off = 0 ∨ off = 4) (hhLt : hNode.toNat < 2 ^ (m - 4))
    (hOut : ∀ l : Fin 4, (1, tagB2Out, [hChild, Goldilocks.ofNat l.val,
        W g bank ⟨l.val, by omega⟩, W g bank ⟨8 + l.val, by omega⟩,
        W g bank ⟨4 + l.val, by omega⟩, W g bank ⟨12 + l.val, by omega⟩]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems)
    (hPack : ∀ p : Fin 4, (-(Goldilocks.ofNat 4), tagU64Pack,
        [Goldilocks.ofNat 8 * hNode + Goldilocks.ofNat (off + p.val),
         W g bank ⟨2 * p.val, by omega⟩, W g bank ⟨8 + 2 * p.val, by omega⟩,
         W g bank ⟨2 * p.val + 1, by omega⟩, W g bank ⟨8 + (2 * p.val + 1), by omega⟩]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    packTableDigest (packTableOfTrace W (fun g' => T.isSM g' 0)) (8 * hNode.toNat + off) =
      b2TableOfTrace W hChild.toNat := by
  have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
  have haddN : ∀ k : ℕ, k < 8 → (Goldilocks.ofNat 8 * hNode + Goldilocks.ofNat k).toNat = 8 * hNode.toNat + k := fun k hk => by
    have hEq : Goldilocks.ofNat 8 * hNode + Goldilocks.ofNat k = Goldilocks.ofNat (8 * hNode.toNat + k) := by
      apply toZMod_injective
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat,
          gl_toNat_eq_toZMod_val]
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hLane : ∀ l : Fin 4,
      (W g bank ⟨l.val, by omega⟩, W g bank ⟨8 + l.val, by omega⟩,
       W g bank ⟨4 + l.val, by omega⟩, W g bank ⟨12 + l.val, by omega⟩) =
      digest64LaneLimbs (b2TableOfTrace W hChild.toNat) l.val := fun l => by
    have hs := (T.tagB2Out_sound (hOut l)).2.2.2.2.2.2.2
    rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega)] at hs
    exact hs.symm
  have hPair : ∀ p : Fin 4,
      packTableOfTrace W (fun g' => T.isSM g' 0) (8 * hNode.toNat + off + p.val) =
        (u64OfHalves (W g bank ⟨2 * p.val, by omega⟩).toNat (W g bank ⟨8 + 2 * p.val, by omega⟩).toNat,
         u64OfHalves (W g bank ⟨2 * p.val + 1, by omega⟩).toNat (W g bank ⟨8 + (2 * p.val + 1), by omega⟩).toNat) := fun p => by
    have hpe := (T.u64Pack_exact (Or.inl (hPack p))).choose_spec.choose_spec.2.2.2.2.2.2
    have hlt8 : off + p.val < 8 := by rcases hoff with rfl | rfl <;> omega
    rw [haddN (off + p.val) hlt8, ← Nat.add_assoc] at hpe
    exact hpe
  have huEq : ∀ (a : UInt64) (lo hi : Goldilocks),
      lo = Goldilocks.ofNat (a.toNat % 2 ^ 32) → hi = Goldilocks.ofNat (a.toNat / 2 ^ 32) →
      u64OfHalves lo.toNat hi.toNat = a := fun a lo hi hlo hhi => by
    have ha64 : a.toNat < 2 ^ 64 := a.toNat_lt
    rw [hlo, hhi, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
        gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    have hmod := u64Lo32_u64OfHalves (lo := a.toNat % 2 ^ 32) (hi := a.toNat / 2 ^ 32) (by omega) (by omega)
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat = a.toNat
    have hlt64 := (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat_lt
    have h1 : (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat % 2 ^ 32 = a.toNat % 2 ^ 32 := hmod.1
    have h2 : (u64OfHalves (a.toNat % 2 ^ 32) (a.toNat / 2 ^ 32)).toNat / 2 ^ 32 = a.toNat / 2 ^ 32 := hmod.2
    omega
  have hl0 := hLane 0; have hl1 := hLane 1; have hl2 := hLane 2; have hl3 := hLane 3
  dsimp only [digest64LaneLimbs, digest64Words] at hl0 hl1 hl2 hl3
  simp only [Prod.mk.injEq] at hl0 hl1 hl2 hl3
  have hp0 := hPair 0
  rw [show 8 * hNode.toNat + off + (0 : Fin 4).val = 8 * hNode.toNat + off from Nat.add_zero _] at hp0
  have hp1 : packTableOfTrace W (fun g' => T.isSM g' 0) (8 * hNode.toNat + off + 1) = _ := hPair 1
  have hp2 : packTableOfTrace W (fun g' => T.isSM g' 0) (8 * hNode.toNat + off + 2) = _ := hPair 2
  have hp3 : packTableOfTrace W (fun g' => T.isSM g' 0) (8 * hNode.toNat + off + 3) = _ := hPair 3
  unfold packTableDigest
  rw [hp0, hp1, hp2, hp3]
  dsimp only
  rcases hD : b2TableOfTrace W hChild.toNat with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  rw [hD] at hl0 hl1 hl2 hl3
  dsimp only at hl0 hl1 hl2 hl3
  congr 1
  · exact huEq _ _ _ hl0.1 hl0.2.1
  · exact huEq _ _ _ hl1.1 hl1.2.1
  · exact huEq _ _ _ hl2.1 hl2.2.1
  · exact huEq _ _ _ hl3.1 hl3.2.1
  · exact huEq _ _ _ hl0.2.2.1 hl0.2.2.2
  · exact huEq _ _ _ hl1.2.2.1 hl1.2.2.2
  · exact huEq _ _ _ hl2.2.2.1 hl2.2.2.2
  · exact huEq _ _ _ hl3.2.2.1 hl3.2.2.2

/-- **`CoreChipAir` v2 `TAG_B2_MERKLE_CALL` Soundness (`d_merkle`, `isV7 ∈ {0, 1}`):**
ANY `+1` `TAG_B2_MERKLE_CALL` client forces `isV7.toNat < 2` and
`b2Table hNode = (if isV7 = 0 then whirNode else v7MerkleCompress).compressPair (b2Table hLeft) (b2Table hRight)`! -/
theorem CoreAirBusCtx.tagB2MerkleCall_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    {callId hNode hLeft hRight isV7 : Goldilocks}
    (hex : (1, tagB2MerkleCall, [callId, hNode, hLeft, hRight, isV7]) ∈ coreTraceBusItems W) :
    isV7.toNat < 2 ∧
    b2TableOfTrace W hNode.toNat =
      (if isV7.toNat = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
        (b2TableOfTrace W hLeft.toNat) (b2TableOfTrace W hRight.toNat) := by
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, g, hmd, hmemG⟩ :=
    glBus_exists_server_of_const_client C.hwt C.hBal tagB2MerkleCall (by decide)
      [callId, hNode, hLeft, hRight, isV7] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .dMerkle ∧ it ∈ coreRowBusItems W g)
      (Or.inl (by rw [h1_nat, one_mul]; exact C.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          unfold coreRowBusItems at hm; dsimp only at hm
          cases hm' : coreRowModeOf (W g') <;> rw [hm'] at hm
          · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hm)
          · unfold cpuIoBusItems cpuSharedBusItems at hm
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            have hio := (C.mode_iff g').2.2.2.2.2.2.2.2.2.2.2.1.mpr hm'
            have hk : selCpuIo (W g') * W g' 2 2 * (W g' 2 2 - 1) = Goldilocks.zero :=
              C.hCpuIoRes g' _ (by unfold cpuIoResiduals; exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨2, by decide⟩, List.mem_finRange _, rfl⟩))
            rcases gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
              have hz := congrArg Goldilocks.toZMod hk; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))) with h0 | h1
            · exact Or.inr (Or.inl h0)
            · exact Or.inl h1
          · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact Or.inr (Or.inr ⟨g', hm', by unfold coreRowBusItems; dsimp only; rw [hm']; exact hm⟩)
          · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
        · rcases C.pubItems_tag h2 with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
  have hitems : coreRowBusItems W g = dMerkleBusItems (W g) := by unfold coreRowBusItems; dsimp only; rw [hmd]
  rw [hitems] at hmemG
  have hmcEq : it = (-1, tagB2MerkleCall, [W g 2 4, W g 2 2, W g 2 0, W g 2 1, W g 2 3]) := by
    unfold dMerkleBusItems at hmemG
    generalize digest64Words (blake2bDomainH0 5) = hW at hmemG
    generalize digest64Words (blake2bDomainH0 11) = hV at hmemG
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
  rw [hmcEq] at hvals; dsimp only at hvals
  rcases List.cons.inj hvals with ⟨_, hvals⟩
  rcases List.cons.inj hvals with ⟨ehn, hvals⟩
  rcases List.cons.inj hvals with ⟨ehl, hvals⟩
  rcases List.cons.inj hvals with ⟨ehr, hvals⟩
  rcases List.cons.inj hvals with ⟨ev7, _⟩
  have hdm := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  have hv7Bool : W g 2 3 = 0 ∨ W g 2 3 = 1 := by
    have hr := C.hDMerkleRes g _ (by unfold dMerkleResiduals; exact List.mem_cons_self)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hdm (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  let hT := C.toSharedBlake2b
  let dom : Blake2bDomain := if isV7.toNat = 0 then .whirNode else .v7MerkleCompress
  have hInMem : ∀ l : Fin 4,
      ((-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 0,
          Goldilocks.ofNat ((digestWord dom.initState ⟨l.val, by omega⟩).toNat % 2 ^ 32),
          Goldilocks.ofNat ((digestWord dom.initState ⟨l.val, by omega⟩).toNat / 2 ^ 32),
          Goldilocks.ofNat 128, 1]) ∈ coreTraceBusItems W) ∧
      ((-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 1,
          Goldilocks.ofNat ((digestWord dom.initState ⟨4 + l.val, by omega⟩).toNat % 2 ^ 32),
          Goldilocks.ofNat ((digestWord dom.initState ⟨4 + l.val, by omega⟩).toNat / 2 ^ 32),
          Goldilocks.ofNat 128, 1]) ∈ coreTraceBusItems W) := fun l => by
    have hdom5 : Blake2bDomain.whirNode.initState = blake2bDomainH0 5 := rfl
    have hdom11 : Blake2bDomain.v7MerkleCompress.initState = blake2bDomainH0 11 := rfl
    have hdw : ∀ (d : Digest64) (i : Fin 8), (digest64Words d)[i.val]! = digestWord d i := fun d i => by
      fin_cases i <;> rfl
    rcases hv7Bool with hv0 | hv1
    · have hvN : isV7.toNat = 0 := by rw [← ev7, hv0]; decide
      have hdomEq : dom.initState = blake2bDomainH0 5 := by dsimp [dom]; simp [hvN, hdom5]
      have h10 : (1 : Goldilocks) - W g 2 3 = 1 := by rw [hv0]; decide
      have hlin : ∀ a b : Goldilocks, ((1 : Goldilocks) - W g 2 3) * a + W g 2 3 * b = a := fun a b => by
        rw [h10, hv0]; apply toZMod_injective; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
      constructor
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        left; rw [ehn, hlin, hlin, hdomEq, hdw _ ⟨l.val, by omega⟩]
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; rw [ehn, hlin, hlin, hdomEq, hdw _ ⟨4 + l.val, by omega⟩]
    · have hvN : isV7.toNat = 1 := by rw [← ev7, hv1]; decide
      have hdomEq : dom.initState = blake2bDomainH0 11 := by dsimp [dom]; simp [hvN, hdom11]
      have h10 : (1 : Goldilocks) - W g 2 3 = 0 := by rw [hv1]; decide
      have hlin : ∀ a b : Goldilocks, ((1 : Goldilocks) - W g 2 3) * a + W g 2 3 * b = b := fun a b => by
        rw [h10, hv1]; apply toZMod_injective; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
      constructor
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        left; rw [ehn, hlin, hlin, hdomEq, hdw _ ⟨l.val, by omega⟩]
      · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; rw [ehn, hlin, hlin, hdomEq, hdw _ ⟨4 + l.val, by omega⟩]
  obtain ⟨hh25, _, hcomp⟩ := hT.b2In_implies_compress (hIn := dom.initState) (Or.inr rfl) hInMem
  have hL : packTableDigest (packTableOfTrace W (fun g' => hT.isSM g' 0)) (8 * hNode.toNat + 0) =
      b2TableOfTrace W hLeft.toNat :=
    merkle_half_pack_eq hT (g := g) (bank := 0) (Or.inl rfl) (by omega)
      (fun l => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [ehl, h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [ehl, h2]⟩)
      (fun p => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨p.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : p.val % 2 = 0
        · left; have h2 : 2 * (p.val / 2) = p.val := by omega
          simp only [ehn, Nat.zero_add, h2, Nat.add_assoc]
        · right; have h2 : 2 * (p.val / 2) + 1 = p.val := by omega
          simp only [ehn, Nat.zero_add, h2, Nat.add_assoc]⟩)
  have hR : packTableDigest (packTableOfTrace W (fun g' => hT.isSM g' 0)) (8 * hNode.toNat + 4) =
      b2TableOfTrace W hRight.toNat :=
    merkle_half_pack_eq hT (g := g) (bank := 1) (Or.inr rfl) (by omega)
      (fun l => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [ehr, h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [ehr, h2]⟩)
      (fun p => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold dMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨p.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : p.val % 2 = 0
        · left; have h2 : 2 * (p.val / 2) = p.val := by omega
          simp only [ehn, h2, Nat.add_assoc]
        · right; have h2 : 2 * (p.val / 2) + 1 = p.val := by omega
          simp only [ehn, h2, Nat.add_assoc]⟩)
  rw [Nat.add_zero] at hL
  rw [packTableBlock_eq_pair64Block, hL, hR] at hcomp
  have h128 : (Goldilocks.ofNat 128).toNat.toUInt64 = 128 := by decide
  have h1eq : ((1 : Goldilocks) == 1) = true := by decide
  rw [h128, h1eq] at hcomp
  refine ⟨by rcases hv7Bool with h | h <;> (rw [← ev7, h]; decide), ?_⟩
  unfold Blake2bDomain.compressPair Blake2b.hashPair64WithInit
  exact hcomp

/-- **`WhirVerAir` `TAG_B2_MERKLE_CALL` Soundness (`whirVerDMerkle`, `mode ∈ {0, 1, 2}`):**
Discharges BOTH `WhirVerChRpc.rpc7` (`mode = 0`, internal merge) AND `WhirVerChRpc.rpc9`
(`mode = 1` right sib, `mode = 2` left sib) directly from the committed trace! -/
theorem WhirVerAirBusCtx.tagB2MerkleCall_sound {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries)
    {callId hNode hLeft hRight mode : Goldilocks}
    (hex : (1, tagB2MerkleCall, [callId, hNode, hLeft, hRight, mode]) ∈ whirVerTraceBusItems phaseTable W) :
    let pt := packTableOfTrace W (fun g => C.toSharedBlake2b.isSM g 0)
    let bt := b2TableOfTrace W
    (mode = 0 ∧ bt hNode.toNat = Blake2bDomain.whirNode.compressPair (bt hLeft.toNat) (bt hRight.toNat)) ∨
    (mode = 1 ∧ bt hNode.toNat =
      Blake2bDomain.whirNode.compressPair (bt hLeft.toNat) (packTableDigest pt (8 * hNode.toNat + 4))) ∨
    (mode = Goldilocks.ofNat 2 ∧ bt hNode.toNat =
      Blake2bDomain.whirNode.compressPair (packTableDigest pt (8 * hNode.toNat)) (bt hRight.toNat)) := by
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, g, hmd, hmemG⟩ :=
    glBus_exists_server_of_const_client C.hwt C.hBal tagB2MerkleCall (by decide)
      [callId, hNode, hLeft, hRight, mode] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .dMerkle ∧ it ∈ whirVerRowBusItems phaseTable W g)
      (Or.inl (by rw [h1_nat, one_mul]; exact C.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          unfold whirVerRowBusItems at hm; dsimp only at hm
          cases hm' : whirVerRowModeOf (W g') <;> rw [hm'] at hm
          · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hm)
          · unfold fsmChBusItems fsmHeaderBusItems at hm
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) |
              (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            · rcases C.fsmChOh_bool hm' ⟨7, by decide⟩ with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
            · rcases C.fsmChOh_bool hm' ⟨9, by decide⟩ with h0 | h1; exact Or.inr (Or.inl h0); exact Or.inl h1
          · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact Or.inr (Or.inr ⟨g', hm', by unfold whirVerRowBusItems; dsimp only; rw [hm']; exact hm⟩)
          · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
        · rcases C.pubItems_tag h2 with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
  have hitems : whirVerRowBusItems phaseTable W g = whirVerDMerkleBusItems (W g) := by
    unfold whirVerRowBusItems; dsimp only; rw [hmd]
  rw [hitems] at hmemG
  have hmcEq : it = (-1, tagB2MerkleCall,
      [W g 2 4, W g 2 2, W g 2 0, W g 2 1, W g 2 3 + Goldilocks.ofNat 2 * W g 2 5]) := by
    unfold whirVerDMerkleBusItems at hmemG
    generalize digest64Words (blake2bDomainH0 5) = hW at hmemG
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | rfl
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
  rw [hmcEq] at hvals; dsimp only at hvals
  rcases List.cons.inj hvals with ⟨_, hvals⟩
  rcases List.cons.inj hvals with ⟨ehn, hvals⟩
  rcases List.cons.inj hvals with ⟨ehl, hvals⟩
  rcases List.cons.inj hvals with ⟨ehr, hvals⟩
  rcases List.cons.inj hvals with ⟨emd, _⟩
  have ⟨hm1, hm2, hm12⟩ := C.dMerkle_flags_bool hmd
  let hT := C.toSharedBlake2b
  have hInMem : ∀ l : Fin 4,
      ((-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 0,
          Goldilocks.ofNat ((digestWord Blake2bDomain.whirNode.initState ⟨l.val, by omega⟩).toNat % 2 ^ 32),
          Goldilocks.ofNat ((digestWord Blake2bDomain.whirNode.initState ⟨l.val, by omega⟩).toNat / 2 ^ 32),
          Goldilocks.ofNat 128, 1]) ∈ whirVerTraceBusItems phaseTable W) ∧
      ((-1, tagB2In, [hNode, Goldilocks.ofNat l.val, 1,
          Goldilocks.ofNat ((digestWord Blake2bDomain.whirNode.initState ⟨4 + l.val, by omega⟩).toNat % 2 ^ 32),
          Goldilocks.ofNat ((digestWord Blake2bDomain.whirNode.initState ⟨4 + l.val, by omega⟩).toNat / 2 ^ 32),
          Goldilocks.ofNat 128, 1]) ∈ whirVerTraceBusItems phaseTable W) := fun l => by
    have hdom5 : Blake2bDomain.whirNode.initState = blake2bDomainH0 5 := rfl
    have hdw : ∀ (d : Digest64) (i : Fin 8), (digest64Words d)[i.val]! = digestWord d i := fun d i => by
      fin_cases i <;> rfl
    constructor
    · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
      rw [hitems]; unfold whirVerDMerkleBusItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩))))
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      left; rw [ehn, hdom5, hdw _ ⟨l.val, by omega⟩]
    · refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
      rw [hitems]; unfold whirVerDMerkleBusItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩))))
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      right; rw [ehn, hdom5, hdw _ ⟨4 + l.val, by omega⟩]
  obtain ⟨hh25, _, hcomp⟩ := hT.b2In_implies_compress (hIn := Blake2bDomain.whirNode.initState) (Or.inr rfl) hInMem
  have h128 : (Goldilocks.ofNat 128).toNat.toUInt64 = 128 := by decide
  have h1eq : ((1 : Goldilocks) == 1) = true := by decide
  rw [packTableBlock_eq_pair64Block, h128, h1eq] at hcomp
  have hL_of : W g 2 5 = 0 →
      packTableDigest (packTableOfTrace W (fun g' => hT.isSM g' 0)) (8 * hNode.toNat) =
        b2TableOfTrace W hLeft.toNat := fun h20 => by
    have huL : (1 : Goldilocks) - W g 2 5 = 1 := by rw [h20]; decide
    have hn4 : -(Goldilocks.ofNat 4) * ((1 : Goldilocks) - W g 2 5) = -(Goldilocks.ofNat 4) := by rw [huL]; decide
    simpa [Nat.add_zero] using merkle_half_pack_eq hT (g := g) (bank := 0) (Or.inl rfl) (by omega)
      (fun l => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold whirVerDMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [huL, ehl, h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [huL, ehl, h2]⟩)
      (fun p => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold whirVerDMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨p.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : p.val % 2 = 0
        · left; have h2 : 2 * (p.val / 2) = p.val := by omega
          simp only [hn4, ehn, Nat.zero_add, h2, Nat.add_assoc]
        · right; have h2 : 2 * (p.val / 2) + 1 = p.val := by omega
          simp only [hn4, ehn, Nat.zero_add, h2, Nat.add_assoc]⟩)
  have hR_of : W g 2 3 = 0 →
      packTableDigest (packTableOfTrace W (fun g' => hT.isSM g' 0)) (8 * hNode.toNat + 4) =
        b2TableOfTrace W hRight.toNat := fun h10 => by
    have huR : (1 : Goldilocks) - W g 2 3 = 1 := by rw [h10]; decide
    have hn4 : -(Goldilocks.ofNat 4) * ((1 : Goldilocks) - W g 2 3) = -(Goldilocks.ofNat 4) := by rw [huR]; decide
    exact merkle_half_pack_eq hT (g := g) (bank := 1) (Or.inr rfl) (by omega)
      (fun l => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold whirVerDMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [huR, ehr, h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [huR, ehr, h2]⟩)
      (fun p => List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [hitems]; unfold whirVerDMerkleBusItems
        refine List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨p.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : p.val % 2 = 0
        · left; have h2 : 2 * (p.val / 2) = p.val := by omega
          simp only [hn4, ehn, h2, Nat.add_assoc]
        · right; have h2 : 2 * (p.val / 2) + 1 = p.val := by omega
          simp only [hn4, ehn, h2, Nat.add_assoc]⟩)
  rcases hm1 with h10 | h11 <;> rcases hm2 with h20 | h21
  · left
    rw [hL_of h20, hR_of h10] at hcomp
    exact ⟨by rw [← emd, h10, h20]; decide, by unfold Blake2bDomain.compressPair Blake2b.hashPair64WithInit; exact hcomp⟩
  · right; right
    rw [hR_of h10] at hcomp
    exact ⟨by rw [← emd, h10, h21]; decide, by unfold Blake2bDomain.compressPair Blake2b.hashPair64WithInit; exact hcomp⟩
  · right; left
    rw [hL_of h20] at hcomp
    exact ⟨by rw [← emd, h11, h20]; decide, by unfold Blake2bDomain.compressPair Blake2b.hashPair64WithInit; exact hcomp⟩
  · exfalso; rw [h11, h21] at hm12; exact absurd hm12 (by decide)

/-! ## Axiom Audit Fences -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.SharedCoprocTrace.tagPackCall_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SharedCoprocTrace.tagPackCall_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.SharedCoprocTrace.tagB2Call_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SharedCoprocTrace.tagB2Call_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CoreAirBusCtx.tagB2MerkleCall_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreAirBusCtx.tagB2MerkleCall_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.WhirVerAirBusCtx.tagB2MerkleCall_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WhirVerAirBusCtx.tagB2MerkleCall_sound

end Cryptix.CertiWHIR.Exec.TraceExtract
