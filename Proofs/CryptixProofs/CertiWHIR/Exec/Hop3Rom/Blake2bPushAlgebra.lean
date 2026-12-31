import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bCore

/-!
# Certified BLAKE2b-512 Byte/Word/Val/Digest Push Streamer (`Blake2bPushAlgebra`)

Certifies the core byte/word/field/digest streaming push subroutines of `vm_stdlib.rs`
(exact `469e747` bytecode) under `B2StreamInv`:

1. `sub_b2_push_byte` (`104` instrs, `21966..22070`) → appends `[UInt8.ofNat b]`.
2. `sub_b2_push_u32_word` (`223` instrs, `22070..22293`) → appends `Wire.encU64 (lo + 2^32 * hi)`.
3. `sub_b2_push_val` (`13` instrs, `22293..22306`) → appends `Wire.encFelt a`.
4. `sub_b2_push_digest_limbs` (`87` instrs, `23121..23208`) → appends `d.toBytes.data.toList`.
5. Macros `emitB2PushValImm` / `emitB2PushValAddr` / `emitB2PushByteImm`.

All push subroutines touch ONLY `B2PushFootprint sp` (addresses `< 224`), so they preserve
100% of `Hop3ProdRam` (`a ≥ 224`) automatically!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Reusable `O(1)` Left-Associated `CodeAt` Peel & Footprint -/

/-- `O(1)` right-peel for Lean's left-associated `++` chains (`infixl:65`):
zero `List.append_assoc`, zero `whnf` on `xs`, and produces clean literal `pc + nx` offsets! -/
theorem codeAt_peel_r {prog : Array VmInstr} {pc total nx ny : Nat} {xs ys : List VmInstr}
    (h : CodeAt prog pc (xs ++ ys)) (htot : (xs ++ ys).length = total)
    (hy : ys.length = ny) (hsub : nx + ny = total := by rfl) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append] at htot; omega
  refine ⟨fun i hi => by
      have h1 := h i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at h1,
    fun i hi => by
      have h1 := h (xs.length + i) (by rw [List.length_append]; omega)
      have hle : xs.length ≤ xs.length + i := Nat.le_add_right _ _
      simp only [List.getElem_append_right hle, Nat.add_sub_cancel_left] at h1
      simpa only [hx, Nat.add_assoc] using h1,
    hx⟩

/-- Memory footprint written by `sub_b2_push_byte` at stack depth `sp` (preserves `S8..S13`!). -/
def B2PushByteFootprint (sp a : Nat) : Prop :=
  B2StreamFootprint a ∨ a = Ram.ARG0 ∨ a = Ram.SP ∨
  (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) ∨ a = StdRam.S15

/-- Memory footprint written by `sub_b2_push_u32_word` / `sub_b2_push_val` / `sub_b2_push_u32_le`
at stack depth `sp` (preserves `S8..S11`!). -/
def B2PushWordFootprint (sp a : Nat) : Prop :=
  B2PushByteFootprint sp a ∨ a = StdRam.S12 ∨ a = StdRam.S13

/-- Memory footprint written by ALL BLAKE2b push streamer subroutines (including `sub_b2_push_digest_limbs`)
at stack depth `sp`. Every address is strictly `< 224` (`StdRam.APP_BASE`), hence disjoint
from ALL `Hop3ProdRam` addresses (`≥ 224`)! -/
def B2PushFootprint (sp a : Nat) : Prop :=
  B2PushWordFootprint sp a ∨ a = StdRam.S8 ∨ a = StdRam.S9 ∨ a = StdRam.S10 ∨ a = StdRam.S11

theorem b2PushByteFootprint_sub_word {sp a : Nat} (h : B2PushByteFootprint sp a) :
    B2PushWordFootprint sp a := Or.inl h

theorem b2PushWordFootprint_sub_push {sp a : Nat} (h : B2PushWordFootprint sp a) :
    B2PushFootprint sp a := Or.inl h

theorem b2PushByteFootprint_mono {sp1 sp2 a : Nat} (hle : sp1 ≤ sp2)
    (h : B2PushByteFootprint sp2 a) : B2PushByteFootprint sp1 a := by
  unfold B2PushByteFootprint at h ⊢
  rcases h with h1 | h2 | h3 | ⟨h4a, h4b⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4b⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

theorem b2PushWordFootprint_mono {sp1 sp2 a : Nat} (hle : sp1 ≤ sp2)
    (h : B2PushWordFootprint sp2 a) : B2PushWordFootprint sp1 a := by
  rcases h with h1 | h2 | h3
  · exact Or.inl (b2PushByteFootprint_mono hle h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem b2PushFootprint_mono {sp1 sp2 a : Nat} (hle : sp1 ≤ sp2)
    (h : B2PushFootprint sp2 a) : B2PushFootprint sp1 a := by
  rcases h with h1 | h2
  · exact Or.inl (b2PushWordFootprint_mono hle h1)
  · exact Or.inr h2

theorem b2PushFootprint_lt_appBase {sp a : Nat} (h : B2PushFootprint sp a) :
    a < StdRam.APP_BASE := by
  unfold B2PushFootprint B2PushWordFootprint B2PushByteFootprint B2StreamFootprint at h
  rcases h with
    ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, h16⟩) |
      rfl | rfl | ⟨_, hcs⟩ | rfl) | rfl | rfl) | rfl | rfl | rfl | rfl) <;>
    (dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
      Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
      Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI,
      Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W, Ram.ARG0, Ram.SP, Ram.CALL_STACK_BASE,
      StdRam.S8, StdRam.S9, StdRam.S10, StdRam.S11, StdRam.S12, StdRam.S13, StdRam.S15,
      StdRam.APP_BASE] at *; omega)

theorem not_b2PushFootprint_of_ge {sp a : Nat} (ha : StdRam.APP_BASE ≤ a) :
    ¬ B2PushFootprint sp a :=
  fun h => absurd (b2PushFootprint_lt_appBase h) (by omega)

theorem b2StreamInv_congr_mem {tape : VmTape} {m1 m2 : Nat → GoldilocksExt5}
    {domId : Nat} {bs : List UInt8}
    (hag : MemAgreeOn B2StreamFootprint m1 m2)
    (hInv : B2StreamInv tape m1 domId bs) : B2StreamInv tape m2 domId bs := by
  unfold B2StreamInv at hInv ⊢
  refine ⟨hInv.1, hInv.2.1,
    by rw [hag _ (by simp [B2StreamFootprint]), hInv.2.2.1],
    by rw [hag _ (by simp [B2StreamFootprint]), hInv.2.2.2.1],
    by rw [hag _ (by simp [B2StreamFootprint])]; exact hInv.2.2.2.2.1,
    by rw [hag _ (by simp [B2StreamFootprint]), hInv.2.2.2.2.2.1],
    by rw [hag _ (by simp [B2StreamFootprint]), hInv.2.2.2.2.2.2.1],
    by rw [hag _ (by simp [B2StreamFootprint]), hInv.2.2.2.2.2.2.2.1],
    by rw [hag _ (by simp [B2StreamFootprint]), hInv.2.2.2.2.2.2.2.2.1],
    fun w hw => by
      have hw16 : w < 16 := by
        have hle : bs.length - 128 * b2NumFull bs.length ≤ 128 := by unfold b2NumFull; split <;> omega
        omega
      rw [hag _ (by simp [B2StreamFootprint]; omega)]; exact hInv.2.2.2.2.2.2.2.2.2.1 w hw,
    fun w hw1 hw2 => by rw [hag _ (by simp [B2StreamFootprint]; omega)]; exact hInv.2.2.2.2.2.2.2.2.2.2.1 w hw1 hw2, ?_⟩
  by_cases hw16 : (bs.length - 128 * b2NumFull bs.length) / 8 < 16
  · simp only [hw16, ↓reduceIte] at hInv ⊢
    rw [hag _ (by simp [B2StreamFootprint]), hag _ (by simp [B2StreamFootprint])]
    exact hInv.2.2.2.2.2.2.2.2.2.2.2
  · simp only [hw16, ↓reduceIte] at hInv ⊢
    rw [hag _ (by simp [B2StreamFootprint]), hag _ (by simp [B2StreamFootprint])]
    exact hInv.2.2.2.2.2.2.2.2.2.2.2

theorem b2Stream_not_b2Push_sp {sp : Nat} (hsp : Ram.CALL_STACK_BASE ≤ sp)
    (hspHi : sp < Ram.CALL_STACK_BASE + 32)
    (a : Nat) (ha : a = sp) : ¬ B2StreamFootprint a := by
  subst ha; unfold B2StreamFootprint
  intro h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨h1, h2⟩ <;>
    (dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
      Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
      Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI,
      Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W, Ram.CALL_STACK_BASE] at *; omega)

theorem not_b2StreamFootprint_of_eq {a : Nat}
    (h : a = Ram.ARG0 ∨ a = Ram.SP ∨ a = StdRam.S8 ∨ a = StdRam.S9 ∨ a = StdRam.S10 ∨
         a = StdRam.S11 ∨ a = StdRam.S12 ∨ a = StdRam.S13 ∨ a = StdRam.S15) :
    ¬ B2StreamFootprint a := by
  intro hs; unfold B2StreamFootprint at hs
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | ⟨h1, h2⟩ <;>
    (dsimp only [Ram.ARG0, Ram.SP, StdRam.S8, StdRam.S9, StdRam.S10, StdRam.S11, StdRam.S12, StdRam.S13, StdRam.S15,
      Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
      Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
      Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI,
      Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W] at *; omega)

/-! ## 2. Pure RFC 7693 Lazy-Flush Append Algebra -/

theorem b2NumFull_append_lt {n : Nat} (hlt : n - 128 * b2NumFull n < 128) :
    b2NumFull (n + 1) = b2NumFull n := by
  unfold b2NumFull at hlt ⊢
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hlt ⊢
    omega

theorem b2NumFull_append_full {n : Nat} (hfull : n - 128 * b2NumFull n = 128) :
    b2NumFull (n + 1) = b2NumFull n + 1 ∧ 0 < n ∧ n = 128 * (b2NumFull n + 1) := by
  unfold b2NumFull at hfull ⊢
  by_cases hn : n = 0
  · subst hn; simp at hfull
  · simp only [hn, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hfull ⊢
    omega

theorem bytesBlock_append_prefix (bs extra : List UInt8) (i : Nat)
    (hle : 128 * (i + 1) ≤ bs.length) :
    bytesBlock ⟨(bs ++ extra).toArray⟩ (128 * i) = bytesBlock ⟨bs.toArray⟩ (128 * i) := by
  unfold bytesBlock
  have hbyte : ∀ k < 128,
      byteOrZero ⟨(bs ++ extra).toArray⟩ (128 * i + k) = byteOrZero ⟨bs.toArray⟩ (128 * i + k) := fun k hk => by
    unfold byteOrZero ByteArray.size
    have hlt1 : 128 * i + k < bs.length := by omega
    have hlt2 : 128 * i + k < (bs ++ extra).length := by rw [List.length_append]; omega
    simp only [List.size_toArray, hlt1, hlt2, ↓reduceDIte]
    change (bs ++ extra)[128 * i + k]'hlt2 = bs[128 * i + k]'hlt1
    exact List.getElem_append_left hlt1
  have hw : ∀ w < 16,
      word64 ⟨(bs ++ extra).toArray⟩ (128 * i + 8 * w) =
      word64 ⟨bs.toArray⟩ (128 * i + 8 * w) := fun w hw => by
    unfold word64
    have hb : ∀ j < 8,
        byteOrZero ⟨(bs ++ extra).toArray⟩ (128 * i + 8 * w + j) =
        byteOrZero ⟨bs.toArray⟩ (128 * i + 8 * w + j) := fun j hj => by
      simpa only [Nat.add_assoc] using hbyte (8 * w + j) (by omega)
    have hb0 : byteOrZero ⟨(bs ++ extra).toArray⟩ (128 * i + 8 * w) =
        byteOrZero ⟨bs.toArray⟩ (128 * i + 8 * w) := by simpa only [Nat.add_zero] using hb 0 (by decide)
    rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rw [show 128 * i = 128 * i + 8 * 0 by omega]
  rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide),
    hw 8 (by decide), hw 9 (by decide), hw 10 (by decide), hw 11 (by decide),
    hw 12 (by decide), hw 13 (by decide), hw 14 (by decide), hw 15 (by decide)]

theorem word64_append_eq {bs extra : List UInt8} {off : Nat} (hle : off + 8 ≤ bs.length) :
    word64 ⟨(bs ++ extra).toArray⟩ off = word64 ⟨bs.toArray⟩ off := by
  unfold word64
  have hb : ∀ j < 8, byteOrZero ⟨(bs ++ extra).toArray⟩ (off + j) = byteOrZero ⟨bs.toArray⟩ (off + j) := fun j hj => by
    unfold byteOrZero ByteArray.size
    have h1 : off + j < bs.length := by omega
    have h2 : off + j < (bs ++ extra).length := by rw [List.length_append]; omega
    simp only [List.size_toArray, h1, h2, ↓reduceDIte]
    change (bs ++ extra)[off + j]'h2 = bs[off + j]'h1
    exact List.getElem_append_left h1
  have hb0 : byteOrZero ⟨(bs ++ extra).toArray⟩ off = byteOrZero ⟨bs.toArray⟩ off := by
    simpa only [Nat.add_zero] using hb 0 (by decide)
  rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

theorem word64_zero_of_ge {bs : List UInt8} {off : Nat} (hge : bs.length ≤ off) :
    word64 ⟨bs.toArray⟩ off = 0 := by
  unfold word64
  have hb : ∀ j, byteOrZero ⟨bs.toArray⟩ (off + j) = 0 := fun j => by
    unfold byteOrZero ByteArray.size
    have hge' : ¬ (off + j < bs.length) := by omega
    simp [List.size_toArray, hge']
  have hb0 : byteOrZero ⟨bs.toArray⟩ off = 0 := by simpa only [Nat.add_zero] using hb 0
  rw [hb0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7]; rfl

/-- Pure `Nat` value of `word64` over 8 bytes: `∑_{j=0}^7 b_j * 256^j`. -/
theorem word64_toNat_eq (bs : ByteArray) (off : Nat) :
    (word64 bs off).toNat =
      (byteOrZero bs (off + 0)).toNat * 256 ^ 0 +
      (byteOrZero bs (off + 1)).toNat * 256 ^ 1 +
      (byteOrZero bs (off + 2)).toNat * 256 ^ 2 +
      (byteOrZero bs (off + 3)).toNat * 256 ^ 3 +
      (byteOrZero bs (off + 4)).toNat * 256 ^ 4 +
      (byteOrZero bs (off + 5)).toNat * 256 ^ 5 +
      (byteOrZero bs (off + 6)).toNat * 256 ^ 6 +
      (byteOrZero bs (off + 7)).toNat * 256 ^ 7 := by
  unfold word64
  set b0 := (byteOrZero bs (off + 0)).toNat
  set b1 := (byteOrZero bs (off + 1)).toNat
  set b2 := (byteOrZero bs (off + 2)).toNat
  set b3 := (byteOrZero bs (off + 3)).toNat
  set b4 := (byteOrZero bs (off + 4)).toNat
  set b5 := (byteOrZero bs (off + 5)).toNat
  set b6 := (byteOrZero bs (off + 6)).toNat
  set b7 := (byteOrZero bs (off + 7)).toNat
  have hlt : ∀ j, (byteOrZero bs (off + j)).toNat < 256 := fun j => (byteOrZero bs (off + j)).toBitVec.isLt
  have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6; have h7 := hlt 7
  have hsh : ∀ (x : UInt8) (k : Nat) (hk : k < 8),
      (x.toUInt64 <<< (8 * k).toUInt64).toNat = x.toNat * 256 ^ k := fun x k hk => by
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hx64 : x.toUInt64.toNat = x.toNat := UInt8.toNat_toUInt64 x
    have hmul : x.toNat * 2 ^ (8 * k) < 2 ^ 64 := by
      have hpow : 256 * 2 ^ (8 * k) ≤ 2 ^ 64 := by
        calc 256 * 2 ^ (8 * k) = 2 ^ 8 * 2 ^ (8 * k) := rfl
          _ = 2 ^ (8 + 8 * k) := (Nat.pow_add 2 8 (8 * k)).symm
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hmod : (8 * k).toUInt64.toNat % 64 = 8 * k := by
      have : (8 * k).toUInt64.toNat = 8 * k := by
        change (8 * k) % 2 ^ 64 = 8 * k; omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hpow2 : 2 ^ (8 * k) = 256 ^ k := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    rw [UInt64.toNat_shiftLeft, hmod, hx64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hmul, hpow2]
  have hu0 : (byteOrZero bs off).toUInt64.toNat = b0 := by
    rw [UInt8.toNat_toUInt64]; simp [b0]
  have hu1 := hsh (byteOrZero bs (off + 1)) 1 (by decide)
  have hu2 := hsh (byteOrZero bs (off + 2)) 2 (by decide)
  have hu3 := hsh (byteOrZero bs (off + 3)) 3 (by decide)
  have hu4 := hsh (byteOrZero bs (off + 4)) 4 (by decide)
  have hu5 := hsh (byteOrZero bs (off + 5)) 5 (by decide)
  have hu6 := hsh (byteOrZero bs (off + 6)) 6 (by decide)
  have hu7 := hsh (byteOrZero bs (off + 7)) 7 (by decide)
  simp only [UInt64.toNat_or, hu0, show (8 : UInt64) = (8 * 1).toUInt64 from rfl,
    show (16 : UInt64) = (8 * 2).toUInt64 from rfl,
    show (24 : UInt64) = (8 * 3).toUInt64 from rfl,
    show (32 : UInt64) = (8 * 4).toUInt64 from rfl,
    show (40 : UInt64) = (8 * 5).toUInt64 from rfl,
    show (48 : UInt64) = (8 * 6).toUInt64 from rfl,
    show (56 : UInt64) = (8 * 7).toUInt64 from rfl, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
  have h1' : b0 ||| b1 * 256 ^ 1 = b0 + b1 * 256 ^ 1 := by
    rw [show (256 ^ 1 : Nat) = 2 ^ 8 from rfl, Nat.mul_comm b1]
    exact nat_lor_mul_pow2' 8 b0 b1 (by omega)
  have h2' : (b0 + b1 * 256 ^ 1) ||| b2 * 256 ^ 2 = b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 := by
    rw [show (256 ^ 2 : Nat) = 2 ^ 16 from rfl, Nat.mul_comm b2]
    exact nat_lor_mul_pow2' 16 (b0 + b1 * 256 ^ 1) b2 (by omega)
  have h3' : (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2) ||| b3 * 256 ^ 3 =
      b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 := by
    rw [show (256 ^ 3 : Nat) = 2 ^ 24 from rfl, Nat.mul_comm b3]
    exact nat_lor_mul_pow2' 24 (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2) b3 (by omega)
  have h4' : (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3) ||| b4 * 256 ^ 4 =
      b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 := by
    rw [show (256 ^ 4 : Nat) = 2 ^ 32 from rfl, Nat.mul_comm b4]
    exact nat_lor_mul_pow2' 32 (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3) b4 (by omega)
  have h5' : (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4) ||| b5 * 256 ^ 5 =
      b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5 := by
    rw [show (256 ^ 5 : Nat) = 2 ^ 40 from rfl, Nat.mul_comm b5]
    exact nat_lor_mul_pow2' 40 (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4) b5 (by omega)
  have h6' : (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5) ||| b6 * 256 ^ 6 =
      b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5 + b6 * 256 ^ 6 := by
    rw [show (256 ^ 6 : Nat) = 2 ^ 48 from rfl, Nat.mul_comm b6]
    exact nat_lor_mul_pow2' 48 (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5) b6 (by omega)
  have h7' : (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5 + b6 * 256 ^ 6) ||| b7 * 256 ^ 7 =
      b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5 + b6 * 256 ^ 6 + b7 * 256 ^ 7 := by
    rw [show (256 ^ 7 : Nat) = 2 ^ 56 from rfl, Nat.mul_comm b7]
    exact nat_lor_mul_pow2' 56 (b0 + b1 * 256 ^ 1 + b2 * 256 ^ 2 + b3 * 256 ^ 3 + b4 * 256 ^ 4 + b5 * 256 ^ 5 + b6 * 256 ^ 6) b7 (by omega)
  rw [h1', h2', h3', h4', h5', h6', h7']; simp

/-- Appending 1 byte `b` at exact offset `off + biw` (`biw < 8`) adds `b.toNat * 256 ^ biw` to `word64`! -/
theorem word64_append_one_here (bs : List UInt8) (b : UInt8) (off biw : Nat)
    (hlen : bs.length = off + biw) (hbiw : biw < 8) :
    (word64 ⟨(bs ++ [b]).toArray⟩ off).toNat =
      (word64 ⟨bs.toArray⟩ off).toNat + b.toNat * 256 ^ biw ∧
    (word64 ⟨bs.toArray⟩ off).toNat < 256 ^ biw ∧
    (word64 ⟨(bs ++ [b]).toArray⟩ off).toNat < 256 ^ (biw + 1) := by
  have hb_at : ∀ j < 8,
      byteOrZero ⟨(bs ++ [b]).toArray⟩ (off + j) =
        if j = biw then b else byteOrZero ⟨bs.toArray⟩ (off + j) := fun j hj => by
    unfold byteOrZero ByteArray.size
    by_cases hjb : j = biw
    · subst hjb
      have h1 : off + j < (bs ++ [b]).length := by rw [List.length_append]; simp; omega
      simp only [List.size_toArray, h1, ↓reduceDIte, ↓reduceIte]
      change (bs ++ [b])[off + j]'h1 = b
      rw [List.getElem_append_right (by omega : bs.length ≤ off + j)]
      simp [hlen]
    · simp only [hjb, ↓reduceIte]
      by_cases hlt : j < biw
      · have h1 : off + j < bs.length := by omega
        have h2 : off + j < (bs ++ [b]).length := by rw [List.length_append]; simp; omega
        simp only [List.size_toArray, h1, h2, ↓reduceDIte]
        change (bs ++ [b])[off + j]'h2 = bs[off + j]'h1
        exact List.getElem_append_left h1
      · have h1 : ¬ (off + j < bs.length) := by omega
        have h2 : ¬ (off + j < (bs ++ [b]).length) := by rw [List.length_append]; simp; omega
        simp only [List.size_toArray, h1, h2, ↓reduceDIte]
  have hb_ge : ∀ j, biw ≤ j → byteOrZero ⟨bs.toArray⟩ (off + j) = 0 := fun j hj => by
    unfold byteOrZero ByteArray.size
    have : ¬ (off + j < bs.length) := by omega
    simp [List.size_toArray, this]
  have hltb : ∀ j, (byteOrZero ⟨bs.toArray⟩ (off + j)).toNat < 256 := fun j =>
    (byteOrZero ⟨bs.toArray⟩ (off + j)).toBitVec.isLt
  have hb_lt : b.toNat < 256 := b.toBitVec.isLt
  rw [word64_toNat_eq, word64_toNat_eq]
  rw [hb_at 0 (by decide), hb_at 1 (by decide), hb_at 2 (by decide), hb_at 3 (by decide),
    hb_at 4 (by decide), hb_at 5 (by decide), hb_at 6 (by decide), hb_at 7 (by decide)]
  have h0 := hltb 0; have h1 := hltb 1; have h2 := hltb 2; have h3 := hltb 3
  have h4 := hltb 4; have h5 := hltb 5; have h6 := hltb 6
  have hcases : biw = 0 ∨ biw = 1 ∨ biw = 2 ∨ biw = 3 ∨ biw = 4 ∨ biw = 5 ∨ biw = 6 ∨ biw = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, Nat.reduceEqDiff, hb_ge 0 (by decide), hb_ge 1 (by decide), hb_ge 2 (by decide),
      hb_ge 3 (by decide), hb_ge 4 (by decide), hb_ge 5 (by decide), hb_ge 6 (by decide), hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, Nat.reduceEqDiff, hb_ge 1 (by decide), hb_ge 2 (by decide),
      hb_ge 3 (by decide), hb_ge 4 (by decide), hb_ge 5 (by decide), hb_ge 6 (by decide), hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hb_ge 2 (by decide), hb_ge 3 (by decide),
      hb_ge 4 (by decide), hb_ge 5 (by decide), hb_ge 6 (by decide), hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hb_ge 3 (by decide), hb_ge 4 (by decide),
      hb_ge 5 (by decide), hb_ge 6 (by decide), hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hb_ge 4 (by decide), hb_ge 5 (by decide),
      hb_ge 6 (by decide), hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hb_ge 5 (by decide), hb_ge 6 (by decide),
      hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hb_ge 6 (by decide), hb_ge 7 (by decide), UInt8.toNat_zero]; omega
  · simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hb_ge 7 (by decide), UInt8.toNat_zero]; omega

/-- Exact 4-byte LE encoding as a 4-element byte list. -/
theorem encU32_eq_bytes (v : Nat) :
    Wire.encU32 v =
      [UInt8.ofNat (v % 256), UInt8.ofNat ((v / 256) % 256),
       UInt8.ofNat ((v / 65536) % 256), UInt8.ofNat ((v / 16777216) % 256)] := by
  change [UInt8.ofNat v, UInt8.ofNat (v / 256), UInt8.ofNat (v / 256 / 256), UInt8.ofNat (v / 256 / 256 / 256)] = _
  simp only [List.cons.injEq, and_true, Nat.div_div_eq_div_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp [UInt8.ofNat])

/-- Exact 8-byte LE encoding split into `lo32` + `hi32`. -/
theorem encU64_eq_encU32_pair (v : Nat) :
    Wire.encU64 v = Wire.encU32 (v % 2 ^ 32) ++ Wire.encU32 (v / 2 ^ 32) := by
  rw [encU32_eq_bytes, encU32_eq_bytes]
  change [UInt8.ofNat v, UInt8.ofNat (v / 256), UInt8.ofNat (v / 256 / 256),
    UInt8.ofNat (v / 256 / 256 / 256), UInt8.ofNat (v / 256 / 256 / 256 / 256),
    UInt8.ofNat (v / 256 / 256 / 256 / 256 / 256),
    UInt8.ofNat (v / 256 / 256 / 256 / 256 / 256 / 256),
    UInt8.ofNat (v / 256 / 256 / 256 / 256 / 256 / 256 / 256)] = _
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.div_div_eq_div_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp only [UInt8.ofNat, BitVec.toNat_ofNat, Nat.reducePow]; omega)

theorem encU64_of_lo_hi {lo hi : Nat} (hlo : lo < 2 ^ 32) :
    Wire.encU64 (lo + 2 ^ 32 * hi) = Wire.encU32 lo ++ Wire.encU32 hi := by
  rw [encU64_eq_encU32_pair]
  have h1 : (lo + 2 ^ 32 * hi) % 2 ^ 32 = lo := by omega
  have h2 : (lo + 2 ^ 32 * hi) / 2 ^ 32 = hi := by omega
  rw [h1, h2]

/-- Exact 8-byte LE decomposition of a single `UInt64` word matches `Wire.encU64 w.toNat`. -/
theorem pushWord64_eq_append_encU64 (acc : ByteArray) (w : UInt64) :
    (pushWord64 acc w).data.toList = acc.data.toList ++ Wire.encU64 w.toNat := by
  have hbyte : ∀ k < 8,
      (w >>> (8 * k).toUInt64).toUInt8 = UInt8.ofNat (w.toNat / 256 ^ k) := fun k hk => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hmod : (8 * k).toUInt64.toNat % 64 = 8 * k := by
      have : (8 * k).toUInt64.toNat = 8 * k := by change (8 * k) % 2 ^ 64 = 8 * k; omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hpow : 2 ^ (8 * k) = 256 ^ k := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    change (w >>> (8 * k).toUInt64).toNat % 256 = (w.toNat / 256 ^ k) % 256
    rw [UInt64.toNat_shiftRight, hmod, Nat.shiftRight_eq_div_pow, hpow]
  have h0 : w.toUInt8 = UInt8.ofNat w.toNat := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; rfl
  have hlhs : (pushWord64 acc w).data.toList = acc.data.toList ++
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
       (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
    simp [pushWord64, ByteArray.push, List.append_assoc]
  rw [hlhs]; congr 1
  have hrhs : Wire.encU64 w.toNat =
      [UInt8.ofNat (w.toNat / 256 ^ 0), UInt8.ofNat (w.toNat / 256 ^ 1),
       UInt8.ofNat (w.toNat / 256 ^ 2), UInt8.ofNat (w.toNat / 256 ^ 3),
       UInt8.ofNat (w.toNat / 256 ^ 4), UInt8.ofNat (w.toNat / 256 ^ 5),
       UInt8.ofNat (w.toNat / 256 ^ 6), UInt8.ofNat (w.toNat / 256 ^ 7)] := by
    change [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 256 / 256),
      UInt8.ofNat (w.toNat / 256 / 256 / 256), UInt8.ofNat (w.toNat / 256 / 256 / 256 / 256),
      UInt8.ofNat (w.toNat / 256 / 256 / 256 / 256 / 256),
      UInt8.ofNat (w.toNat / 256 / 256 / 256 / 256 / 256 / 256),
      UInt8.ofNat (w.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256)] = _
    simp only [Nat.div_div_eq_div_mul, Nat.pow_zero, Nat.div_one,
      show (256 ^ 1 : Nat) = 256 from rfl,
      show (256 ^ 2 : Nat) = 256 * 256 from rfl,
      show (256 ^ 3 : Nat) = 256 * 256 * 256 from rfl,
      show (256 ^ 4 : Nat) = 256 * 256 * 256 * 256 from rfl,
      show (256 ^ 5 : Nat) = 256 * 256 * 256 * 256 * 256 from rfl,
      show (256 ^ 6 : Nat) = 256 * 256 * 256 * 256 * 256 * 256 from rfl,
      show (256 ^ 7 : Nat) = 256 * 256 * 256 * 256 * 256 * 256 * 256 from rfl]
  rw [hrhs]
  have h1 := hbyte 1 (by decide); have h2 := hbyte 2 (by decide)
  have h3 := hbyte 3 (by decide); have h4 := hbyte 4 (by decide)
  have h5 := hbyte 5 (by decide); have h6 := hbyte 6 (by decide); have h7 := hbyte 7 (by decide)
  rw [show (8 : UInt64) = (8 * 1).toUInt64 from rfl,
      show (16 : UInt64) = (8 * 2).toUInt64 from rfl,
      show (24 : UInt64) = (8 * 3).toUInt64 from rfl,
      show (32 : UInt64) = (8 * 4).toUInt64 from rfl,
      show (40 : UInt64) = (8 * 5).toUInt64 from rfl,
      show (48 : UInt64) = (8 * 6).toUInt64 from rfl,
      show (56 : UInt64) = (8 * 7).toUInt64 from rfl,
      h0, h1, h2, h3, h4, h5, h6, h7]
  simp

/-- Exact 64-byte decomposition of `Digest64.toBytes` as 8 `Wire.encU64` words! -/
theorem digest64_toBytes_eq_encU64s (d : Digest64) :
    d.toBytes.data.toList =
      Wire.encU64 d.w0.toNat ++ Wire.encU64 d.w1.toNat ++ Wire.encU64 d.w2.toNat ++
      Wire.encU64 d.w3.toNat ++ Wire.encU64 d.w4.toNat ++ Wire.encU64 d.w5.toNat ++
      Wire.encU64 d.w6.toNat ++ Wire.encU64 d.w7.toNat := by
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord64_eq_append_encU64]
  have hemp : (ByteArray.emptyWithCapacity 64).data.toList = [] := by
    simp [ByteArray.emptyWithCapacity]; rfl
  rw [hemp]; simp [List.append_assoc]

/-! ## 3. Exact `469e747` Bytecode Emitters for Push Subroutines -/

/-- Exact `vm_stdlib::sub_b2_push_byte` (`104` instrs, PC `21966..22070`). -/
def emitSubB2PushByte (entryPc flushPc : Nat) : List VmInstr :=
  let noflushPc := entryPc + 41
  let resetMulPc := entryPc + 74
  let commitWordPc := entryPc + 79
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insMoviNat 16, insBne 2 noflushPc ] ++
  emitPushRa ++ emitSetReg 1 0 ++
  [ insLoadMem Ram.ARG0, insStoreMem StdRam.S15,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc ] ++
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S15, insStoreMem Ram.ARG0,
    insLoadMem Ram.SP, insSubi 1, insExt5FromR0, insStoreMem Ram.SP,
    insMovFromR0 1, insLoadMem 0, insMovFromR0 3 ] ++
  emitSetReg 1 0 ++
  -- `noflushPc` (`+41`):
  [ insLoadMem Ram.ARG0, insMovFromR0 2, insLoadMem Ram.BLK_BYTE_MUL, insMulR 2, insMovFromR0 2,
    insLoadMem Ram.BLK_TMP, insMovFromR0 1, insLoadMem Ram.BLK_CUR_LO, insAddR 2,
    insExt5FromR0, insStoreMem Ram.BLK_CUR_LO ] ++
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insLoadMem Ram.BLK_BYTE_IN_WORD, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMovFromR0 2, insMoviNat 4, insBeq 2 resetMulPc, insMoviNat 8, insBeq 2 commitWordPc ] ++
  emitSetReg 2 256 ++
  [ insLoadMem Ram.BLK_BYTE_MUL, insMulR 2, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insRet ] ++
  -- `resetMulPc` (`+74`):
  [ insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP, insRet ] ++
  -- `commitWordPc` (`+79`):
  [ insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem Ram.BLK_CUR_HI,
    insMovToR0 2, insExt5MulXAddR0, insStoreMem StdRam.S14,
    insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
    insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet ]

@[simp] theorem emitSubB2PushByte_length (e f : Nat) : (emitSubB2PushByte e f).length = 104 := by
  unfold emitSubB2PushByte
  simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0),
    emitSetReg_ne0_len (by decide : 2 ≠ 0), emitPushRa_len]
  rfl

/-- Helper gadget (`28` instrs): push 4 packed bytes `[b3, b2, b1, b0, 0]` from `S12` via `sub_b2_push_byte`. -/
def emitPushS12FourBytes (pushBytePc : Nat) : List VmInstr :=
  emitSetReg 1 0 ++ [insLoadMem StdRam.S12, insExt5GetLimb 3, insExt5FromR0, insStoreMem Ram.ARG0, insJal pushBytePc] ++
  emitSetReg 1 0 ++ [insLoadMem StdRam.S12, insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pushBytePc] ++
  emitSetReg 1 0 ++ [insLoadMem StdRam.S12, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pushBytePc] ++
  emitSetReg 1 0 ++ [insLoadMem StdRam.S12, insExt5GetLimb 0, insExt5FromR0, insStoreMem Ram.ARG0, insJal pushBytePc]

@[simp] theorem emitPushS12FourBytes_length (p : Nat) : (emitPushS12FourBytes p).length = 28 := by
  unfold emitPushS12FourBytes; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl

/-- Helper gadget (`46` instrs): unpack limb `limb ∈ {0, 1}` of `S13` into 4 bytes and push via `sub_b2_push_byte`. -/
def emitPuwUnalignedLimb (limb pushBytePc : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S13, insExt5GetLimb limb, insSplitU64 splitModeByte, insExt5FromR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0 ] ++
  emitSetReg 1 0 ++ [insStoreMem StdRam.S12] ++
  emitPushS12FourBytes pushBytePc

@[simp] theorem emitPuwUnalignedLimb_length (l p : Nat) : (emitPuwUnalignedLimb l p).length = 46 := by
  unfold emitPuwUnalignedLimb
  simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0), emitPushS12FourBytes_length]
  rfl

/-- Exact `vm_stdlib::sub_b2_push_u32_word` (`223` instrs, PC `22070..22293`). -/
def emitSubB2PushU32Word (entryPc flushPc pushBytePc : Nat) : List VmInstr :=
  let slowPc := entryPc + 21
  let align4Pc := entryPc + 65
  let a4NoFlushPc := entryPc + 100
  let unalignedPc := entryPc + 121
  let donePc := entryPc + 213
  -- Fast path (`+0..+21`): `biw == 0 && widx < 16`:
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_BYTE_IN_WORD, insBne 1 slowPc,
    insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insMoviNat 16, insBeq 2 slowPc,
    insMovToR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 8, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insLoadMem Ram.ARG0, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet ] ++
  -- `slowPc` (`+21..+65`):
  emitPushRa ++ emitSetReg 1 0 ++
  [ insLoadMem Ram.ARG0, insStoreMem StdRam.S13, insLoadMem Ram.BLK_BYTE_IN_WORD ] ++
  emitBeqImm 4 align4Pc ++
  emitBneImmSkip 0 unalignedPc (entryPc + 49) ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc ] ++
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S13, insStoreMem Ram.BLK_W,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 8, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insJmp donePc ] ++
  -- `align4Pc` (`+65..+121`):
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2,
    insLoadMem StdRam.S13, insExt5GetLimb 0, insExt5FromR0, insMovToR0 2, insExt5MulXAddR0,
    insStoreMem StdRam.S14,
    insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W ] ++
  emitSetReg 1 0 ++ [insLoadMem Ram.BLK_WORD_IDX] ++
  emitBneImmSkip 16 a4NoFlushPc (entryPc + 96) ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc ] ++
  -- `a4NoFlushPc` (`+100..+121`):
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S13, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI,
    insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insJmp donePc ] ++
  -- `unalignedPc` (`+121..+213`):
  emitPuwUnalignedLimb 0 pushBytePc ++
  emitPuwUnalignedLimb 1 pushBytePc ++
  -- `donePc` (`+213..+223`):
  emitPopRaAndRet

@[simp] theorem emitSubB2PushU32Word_length (e f p : Nat) :
    (emitSubB2PushU32Word e f p).length = 223 := by
  unfold emitSubB2PushU32Word emitBeqImm emitBneImmSkip
  simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0),
    emitPushRa_len, emitPopRaAndRet_len, emitPuwUnalignedLimb_length]
  rfl

/-- Exact `vm_stdlib::sub_b2_push_val` (`13` instrs, PC `22293..22306`). -/
def emitSubB2PushVal (pushU32WordPc : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeU32, insMovFromR0 2,
    insMovToR0 1, insExt5FromR0, insMovToR0 2, insExt5MulXAddR0 ] ++
  emitSetReg 1 0 ++ [insStoreMem Ram.ARG0, insJmp pushU32WordPc]

@[simp] theorem emitSubB2PushVal_length (p : Nat) : (emitSubB2PushVal p).length = 13 := by
  unfold emitSubB2PushVal; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl

/-- Exact `vm_stdlib::sub_b2_push_digest_limbs` (`87` instrs, PC `23121..23208`). -/
def emitSubB2PushDigestLimbs (entryPc pushU32WordPc : Nat) : List VmInstr :=
  let loopPc := entryPc + 28
  let donePc := entryPc + 77
  emitPushRa ++ emitLoadAbs Ram.ARG0 ++ emitStoreR0Abs StdRam.S11 ++
  [insMoviNat 0] ++ emitStoreR0Abs StdRam.S10 ++
  -- `loopPc` (`+28`):
  emitLoadAbs StdRam.S10 ++ emitBeqImm 8 donePc ++
  [insScaleR0 2 0, insMovFromR0 2] ++ emitLoadAbs StdRam.S11 ++ [insAddR 2] ++
  emitStoreR0Abs StdRam.S9 ++ [insMovFromR0 1, insLoadMem 1, insExt5FromR0] ++
  emitStoreAbs StdRam.S8 ++ emitLoadAbs StdRam.S9 ++ [insMovFromR0 1, insLoadMem 0, insMovFromR0 2] ++
  emitLoadAbs StdRam.S8 ++ [insMovToR0 2, insExt5MulXAddR0] ++ emitStoreAbs Ram.ARG0 ++
  [insJal pushU32WordPc] ++ emitLoadAbs StdRam.S10 ++ [insAddi 1] ++
  emitStoreR0Abs StdRam.S10 ++ [insJmp loopPc] ++
  -- `donePc` (`+77`):
  emitPopRaAndRet

@[simp] theorem emitSubB2PushDigestLimbs_length (e p : Nat) :
    (emitSubB2PushDigestLimbs e p).length = 87 := by
  unfold emitSubB2PushDigestLimbs emitLoadAbs emitStoreAbs emitStoreR0Abs emitBeqImm
  simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0),
    emitPushRa_len, emitPopRaAndRet_len]
  rfl

/-- Exact `hop3_v7_aggr_air::emit_b2_push_val_imm` (`7` instrs). -/
def emitB2PushValImm (v pushValPc : Nat) : List VmInstr :=
  [insMoviNat v] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pushValPc]

/-- Exact `hop3_v7_aggr_air::emit_b2_push_val_addr` (`9` instrs). -/
def emitB2PushValAddr (addr pushValPc : Nat) : List VmInstr :=
  emitLoadAbs addr ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pushValPc]

/-- Exact `hop3_v7_aggr_air::emit_b2_push_byte_imm` (`7` instrs). -/
def emitB2PushByteImm (b pushBytePc : Nat) : List VmInstr :=
  [insMoviNat b] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pushBytePc]

@[simp] theorem emitB2PushValImm_length (v p : Nat) : (emitB2PushValImm v p).length = 7 := by
  simp [emitB2PushValImm, emitStoreR0Abs, emitStoreAbs, emitSetReg]

@[simp] theorem emitB2PushValAddr_length (a p : Nat) : (emitB2PushValAddr a p).length = 9 := by
  simp [emitB2PushValAddr, emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]

@[simp] theorem emitB2PushByteImm_length (b p : Nat) : (emitB2PushByteImm b p).length = 7 := by
  simp [emitB2PushByteImm, emitStoreR0Abs, emitStoreAbs, emitSetReg]

/-! ## 4. Certified `ExecLeadsP` Proofs for Push Subroutines -/


section PushAlgebraAux
variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Specialized `exec_emitPushRa` fixing the concrete stack pointer `sp` and return address `retPc`. -/
theorem exec_emitPushRa_at {pc sp retPc : Nat}
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hcode : CodeAt prog pc emitPushRa) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 14)
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp))
      (fun st0 st1 =>
        st1.mem = memWrite (memWrite st0.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
          sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc))) := by
  intro fuel st0 hpc ⟨hr3, hSP⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', _, hspHi', hSP', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcode fuel st0 hpc ⟨sp, hSP, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have hEq := congrArg GoldilocksExt5.c0 (hSP'.symm.trans hSP)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at hspHi'; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at hspHi; omega) hEq
  subst hspEq; rw [hr3] at hm1
  exact ⟨f1, st1, hf1, hs1, hpc1, hm1, hrun1⟩

/-- Specialized `exec_emitPopRaAndRet` fixing the concrete stack pointer `sp` and return address `retPc`. -/
theorem exec_emitPopRaAndRet_at {pc sp retPc : Nat}
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hret : retPc < Goldilocks.order)
    (hcode : CodeAt prog pc emitPopRaAndRet) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
        (st.mem sp).c0 = Goldilocks.ofNat retPc)
      (fun st0 st1 =>
        st1.mem = memWrite st0.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp))) := by
  intro fuel st0 hpc ⟨hSP, hRet⟩ hrun0
  have hspOrd : sp + 1 < Goldilocks.order := by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at hspHi; omega
  have hne : sp ≠ Ram.SP := by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', hspOrd', hSP', hm1⟩, hrun1⟩ :=
    exec_emitPopRaAndRet hret hcode fuel st0 hpc ⟨sp, hSP, hspOrd, hRet, hne⟩ hrun0
  have hspEq : sp' = sp := by
    have hEq := congrArg GoldilocksExt5.c0 (hSP'.symm.trans hSP)
    have := gl_ofNat_inj_of_lt hspOrd' hspOrd hEq
    omega
  subst hspEq
  exact ⟨f1, st1, hf1, hs1, hpc1, hm1, hrun1⟩

theorem zero_add_p {a : Nat} (ha : a < 300) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]

theorem ofNat_toNat_p {a : Nat} (ha : a < 300) :
    (Goldilocks.ofNat a).toNat = a :=
  gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)

/-- Pure `B2StreamInv` algebraic update for appending 1 byte to an un-full buffer (`widx < 16`). -/
theorem b2StreamInv_append_byte_in_buf {domId b : Nat} {bs : List UInt8}
    {mem mem' : Nat → GoldilocksExt5}
    (hb : b < 256) (hLen : bs.length + 1 < 2 ^ 32)
    (hInv : B2StreamInv tape mem domId bs)
    (hNotFull : bs.length - 128 * b2NumFull bs.length < 128)
    (hTot' : mem' Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 1)))
    (hIsF' : mem' Ram.BLK_IS_FIRST = mem Ram.BLK_IS_FIRST)
    (hDom' : mem' Ram.BLK_DOM_OR_HPREV = mem Ram.BLK_DOM_OR_HPREV)
    (hWidx' : mem' Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat
      (let rem := bs.length - 128 * b2NumFull bs.length; if rem % 8 = 7 then rem / 8 + 1 else rem / 8)))
    (hBiw' : mem' Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat
      (((bs.length - 128 * b2NumFull bs.length) % 8 + 1) % 8)))
    (hTmp' : mem' Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat
      (if ((bs.length - 128 * b2NumFull bs.length) % 8 + 1) % 8 < 4 then 0 else 1)))
    (hMul' : mem' Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat
      (256 ^ ((((bs.length - 128 * b2NumFull bs.length) % 8 + 1) % 8) % 4))))
    (hLo' : mem' Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat
      (let rem := bs.length - 128 * b2NumFull bs.length
       let biw := rem % 8
       if biw = 7 then 0
       else if biw < 4 then (mem Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ biw
       else (mem Ram.BLK_CUR_LO).c0.toNat)))
    (hHi' : mem' Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat
      (let rem := bs.length - 128 * b2NumFull bs.length
       let biw := rem % 8
       if biw = 7 then 0
       else if biw < 4 then (mem Ram.BLK_CUR_HI).c0.toNat
       else (mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ (biw - 4))))
    (hW' : ∀ w < 16, mem' (Ram.BLK_W + w) =
      (let rem := bs.length - 128 * b2NumFull bs.length
       if rem % 8 = 7 ∧ w = rem / 8 then
         ⟨(mem Ram.BLK_CUR_LO).c0,
          Goldilocks.ofNat ((mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ 3),
          Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
       else mem (Ram.BLK_W + w))) :
    B2StreamInv tape mem' domId (bs ++ [UInt8.ofNat b]) := by
  obtain ⟨hdom, _, hTot, hIsF, hDom, hWidx, hBiw, hTmp, hMul, hWlt, hWge, hCur⟩ := hInv
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  set biw := rem % 8
  have hwidxLt : widx < 16 := by omega
  have hbiwLt : biw < 8 := Nat.mod_lt _ (by decide)
  have hnf' : b2NumFull (bs ++ [UInt8.ofNat b]).length = nf := by
    rw [List.length_append]; exact b2NumFull_append_lt hNotFull
  have hlen' : (bs ++ [UInt8.ofNat b]).length = bs.length + 1 := by simp
  have hrem' : (bs ++ [UInt8.ofNat b]).length - 128 * nf = rem + 1 := by
    have hge : 128 * nf ≤ bs.length := by
      unfold nf b2NumFull; split <;> omega
    rw [hlen']; omega
  have hChainEq : ∀ i < nf,
      bytesBlock ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * i) =
      bytesBlock ⟨bs.toArray⟩ (128 * i) := fun i hi =>
    bytesBlock_append_prefix bs [UInt8.ofNat b] i (by
      have hge : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
      omega)
  have hCur' : mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat % 2 ^ 32)) ∧
      mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat / 2 ^ 32)) := by
    simpa only [hwidxLt, ↓reduceIte] using hCur
  have hLoNat : (mem Ram.BLK_CUR_LO).c0.toNat = (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat % 2 ^ 32 := by
    rw [hCur'.1]; dsimp only [GoldilocksExt5.embed]
    exact gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) gl_two32_lt_order)
  have hHiNat : (mem Ram.BLK_CUR_HI).c0.toNat = (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat / 2 ^ 32 := by
    rw [hCur'.2]; dsimp only [GoldilocksExt5.embed]
    have hlt64 : (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat < 2 ^ 64 :=
      (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toBitVec.isLt
    exact gl_toNat_ofNat_of_lt (Nat.lt_trans (by omega) gl_two32_lt_order)
  have hWordHere := word64_append_one_here bs (UInt8.ofNat b) (128 * nf + 8 * widx) biw
    (by have hge : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
        omega) hbiwLt
  have hbToNat : (UInt8.ofNat b).toNat = b := by
    change b % 256 = b; exact Nat.mod_eq_of_lt hb
  rw [hbToNat] at hWordHere
  have hWbw : blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx = word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx) :=
    blockWord_bytesBlock _ _ _ hwidxLt
  have hWbw' : blockWord (bytesBlock ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf)) widx =
      word64 ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf + 8 * widx) :=
    blockWord_bytesBlock _ _ _ hwidxLt
  have hWpre : ∀ w < widx,
      blockWord (bytesBlock ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf)) w =
      blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) w := fun w hw => by
    rw [blockWord_bytesBlock _ _ _ (by omega), blockWord_bytesBlock _ _ _ (by omega)]
    exact word64_append_eq (by
      have hge : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
      omega)
  have hWpost : ∀ w, widx < w → w < 16 →
      blockWord (bytesBlock ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf)) w = 0 := fun w hgt hlt => by
    rw [blockWord_bytesBlock _ _ _ hlt]
    exact word64_zero_of_ge (by
      have hge : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
      rw [hlen']; omega)
  dsimp only at hWidx' hW' hLo' hHi'
  unfold B2StreamInv; dsimp only
  rw [hnf', hrem', hlen']
  refine ⟨hdom, hLen, hTot', by rw [hIsF', hIsF], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : nf = 0
    · simp only [h0, ↓reduceIte] at hDom ⊢; rw [hDom', hDom]
    · simp only [h0, ↓reduceIte] at hDom ⊢
      rw [hDom', hDom]
      exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf
        (fun i hi => by rw [Nat.zero_add]; exact (hChainEq i hi).symm))
  · rw [hWidx']; congr 2
    by_cases h7 : rem % 8 = 7
    · simp only [h7, ↓reduceIte]; omega
    · simp only [h7, ↓reduceIte]; omega
  · rw [hBiw']; congr 2; omega
  · rw [hTmp']; congr 2
    have hmod : (rem + 1) % 8 = (biw + 1) % 8 := by omega
    rw [hmod]
  · rw [hMul']; congr 2
    have hmod : (rem + 1) % 8 = (biw + 1) % 8 := by omega
    rw [hmod]
  · intro w hw
    rw [hW' w (by omega)]
    by_cases h7 : rem % 8 = 7
    · have hbiw7 : biw = 7 := h7
      have hwle : w ≤ widx := by omega
      by_cases hweq : w = widx
      · rw [hweq]
        have hcond : rem % 8 = 7 ∧ widx = rem / 8 := ⟨h7, rfl⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hWbw', u64AsWordCell, hCur'.1, hHiNat]
        have hloLt : (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32 =
            (word64 ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32 := by
          rw [hWordHere.1, hbiw7]; change _ = (_ + b * (2 ^ 32 * 256 ^ 3)) % 2 ^ 32; omega
        have hhiEq : (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat / 2 ^ 32 + b * 256 ^ 3 =
            (word64 ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf + 8 * widx)).toNat / 2 ^ 32 := by
          rw [hWordHere.1, hbiw7]; change _ = (_ + b * (2 ^ 32 * 256 ^ 3)) / 2 ^ 32; omega
        rw [hWbw, hloLt, hhiEq]; rfl
      · have hcond : ¬ (rem % 8 = 7 ∧ w = rem / 8) := fun ⟨_, hw2⟩ => hweq hw2
        simp only [hcond, ↓reduceIte]
        rw [hWpre w (by omega), hWlt w (by omega)]
    · have hlt' : w < widx := by omega
      have hcond : ¬ (rem % 8 = 7 ∧ w = rem / 8) := fun ⟨h1, _⟩ => h7 h1
      simp only [hcond, ↓reduceIte]
      rw [hWpre w hlt', hWlt w hlt']
  · intro w hw1 hw2
    rw [hW' w hw2]
    have hne : ¬ (rem % 8 = 7 ∧ w = rem / 8) := by intro ⟨h7, hweq⟩; omega
    simp only [hne, ↓reduceIte]
    exact hWge w (by omega) hw2
  · by_cases h7 : rem % 8 = 7
    · have hbiw7 : biw = 7 := h7
      by_cases hw15 : widx = 15
      · have hnotlt : ¬ ((rem + 1) / 8 < 16) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt), hLo', hHi',
          ite_eq_left_of_eq_true _ _ (eq_true h7), ite_eq_left_of_eq_true _ _ (eq_true h7)]; exact ⟨rfl, rfl⟩
      · have hlt16 : (rem + 1) / 8 < 16 := by omega
        have hwNext : (rem + 1) / 8 = widx + 1 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt16), hwNext, hWpost (widx + 1) (by omega) (by omega),
          hLo', hHi', ite_eq_left_of_eq_true _ _ (eq_true h7), ite_eq_left_of_eq_true _ _ (eq_true h7)]
        exact ⟨rfl, rfl⟩
    · have hlt16 : (rem + 1) / 8 < 16 := by omega
      have hwSame : (rem + 1) / 8 = widx := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt16), hwSame, hWbw', hLo', hHi', hLoNat, hHiNat, hWbw,
        ite_eq_right_of_eq_false _ _ (eq_false h7), ite_eq_right_of_eq_false _ _ (eq_false h7)]
      by_cases h4 : rem % 8 < 4
      · have hbiw4 : biw < 4 := h4
        rw [ite_eq_left_of_eq_true _ _ (eq_true h4), ite_eq_left_of_eq_true _ _ (eq_true h4)]
        have hpowLt : 256 ^ (biw + 1) ≤ 2 ^ 32 := by
          have : biw + 1 ≤ 4 := by omega
          calc 256 ^ (biw + 1) ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) this
            _ = 2 ^ 32 := by decide
        have hlt1 : (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat < 2 ^ 32 :=
          Nat.lt_of_lt_of_le hWordHere.2.1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowLt)
        have hlt2 : (word64 ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf + 8 * widx)).toNat < 2 ^ 32 :=
          Nat.lt_of_lt_of_le hWordHere.2.2 hpowLt
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, hWordHere.1]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h4), ite_eq_right_of_eq_false _ _ (eq_false h4)]
        have hpowSplit : 256 ^ biw = 2 ^ 32 * 256 ^ (biw - 4) := by
          have hc : biw = 4 ∨ biw = 5 ∨ biw = 6 := by omega
          rcases hc with h | h | h <;> (rw [h]; decide)
        have hmul : b * (2 ^ 32 * 256 ^ (biw - 4)) = 2 ^ 32 * (b * 256 ^ (biw - 4)) := by ring
        rw [hWordHere.1, hpowSplit, hmul]
        refine ⟨?_, ?_⟩
        · congr 2; omega
        · congr 2; change _ = (_ + 2 ^ 32 * (b * 256 ^ (rem % 8 - 4))) / 2 ^ 32; omega

/-- Pure lemma: appending `Wire.encU32 v` (`v < 2^32`) at offset `off + biw` (`biw ≤ 4`) adds `v * 256^biw` to `word64`! -/
theorem word64_append_u32_here (bs : List UInt8) (v off biw : Nat)
    (hv : v < 2 ^ 32) (hlen : bs.length = off + biw) (hbiw : biw ≤ 4) :
    (word64 ⟨(bs ++ Wire.encU32 v).toArray⟩ off).toNat =
      (word64 ⟨bs.toArray⟩ off).toNat + v * 256 ^ biw ∧
    (word64 ⟨bs.toArray⟩ off).toNat < 256 ^ biw ∧
    (word64 ⟨(bs ++ Wire.encU32 v).toArray⟩ off).toNat < 256 ^ (biw + 4) := by
  rw [encU32_eq_bytes]
  set b0 := UInt8.ofNat (v % 256)
  set b1 := UInt8.ofNat ((v / 256) % 256)
  set b2 := UInt8.ofNat ((v / 65536) % 256)
  set b3 := UInt8.ofNat ((v / 16777216) % 256)
  have h0 := word64_append_one_here bs b0 off biw hlen (by omega)
  have h1 := word64_append_one_here (bs ++ [b0]) b1 off (biw + 1) (by simp; omega) (by omega)
  have h2 := word64_append_one_here ((bs ++ [b0]) ++ [b1]) b2 off (biw + 2) (by simp; omega) (by omega)
  have h3 := word64_append_one_here (((bs ++ [b0]) ++ [b1]) ++ [b2]) b3 off (biw + 3) (by simp; omega) (by omega)
  have heqL : (((bs ++ [b0]) ++ [b1]) ++ [b2]) ++ [b3] = bs ++ [b0, b1, b2, b3] := by simp [List.append_assoc]
  rw [heqL] at h3
  have hb0 : b0.toNat = v % 256 := by change (v % 256) % 256 = _; omega
  have hb1 : b1.toNat = (v / 256) % 256 := by change ((v / 256) % 256) % 256 = _; omega
  have hb2 : b2.toNat = (v / 65536) % 256 := by change ((v / 65536) % 256) % 256 = _; omega
  have hb3 : b3.toNat = (v / 16777216) % 256 := by change ((v / 16777216) % 256) % 256 = _; omega
  refine ⟨?_, h0.2.1, by simpa [Nat.add_assoc] using h3.2.2⟩
  rw [h3.1, h2.1, h1.1, h0.1, hb0, hb1, hb2, hb3]
  have hpow : 256 ^ (biw + 1) = 256 * 256 ^ biw ∧
      256 ^ (biw + 2) = 65536 * 256 ^ biw ∧
      256 ^ (biw + 3) = 16777216 * 256 ^ biw := by
    refine ⟨by rw [Nat.pow_succ, Nat.mul_comm],
      by rw [Nat.pow_add]; ring, by rw [Nat.pow_add]; ring⟩
  rw [hpow.1, hpow.2.1, hpow.2.2]
  have hdecomp : v % 256 + (v / 256) % 256 * 256 + (v / 65536) % 256 * 65536 + (v / 16777216) % 256 * 16777216 = v := by omega
  nlinarith

/-- Pure lemma: appending `Wire.encU64 (lo + 2^32 * hi)` at word-aligned `biw = 0, widx < 16` preserves `B2StreamInv`! -/
theorem b2StreamInv_append_u64_biw0 {domId lo hi : Nat} {bs : List UInt8}
    {mem mem' : Nat → GoldilocksExt5}
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hLen : bs.length + 8 < 2 ^ 32)
    (hInv : B2StreamInv tape mem domId bs)
    (hBiw0 : (bs.length - 128 * b2NumFull bs.length) % 8 = 0)
    (hWidxLt : (bs.length - 128 * b2NumFull bs.length) / 8 < 16)
    (hTot' : mem' Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 8)))
    (hIsF' : mem' Ram.BLK_IS_FIRST = mem Ram.BLK_IS_FIRST)
    (hDom' : mem' Ram.BLK_DOM_OR_HPREV = mem Ram.BLK_DOM_OR_HPREV)
    (hWidx' : mem' Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat ((bs.length - 128 * b2NumFull bs.length) / 8 + 1)))
    (hBiw' : mem' Ram.BLK_BYTE_IN_WORD = mem Ram.BLK_BYTE_IN_WORD)
    (hTmp' : mem' Ram.BLK_TMP = mem Ram.BLK_TMP)
    (hMul' : mem' Ram.BLK_BYTE_MUL = mem Ram.BLK_BYTE_MUL)
    (hLo' : mem' Ram.BLK_CUR_LO = mem Ram.BLK_CUR_LO)
    (hHi' : mem' Ram.BLK_CUR_HI = mem Ram.BLK_CUR_HI)
    (hW' : ∀ w < 16, mem' (Ram.BLK_W + w) =
      if w = (bs.length - 128 * b2NumFull bs.length) / 8 then
        ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      else mem (Ram.BLK_W + w)) :
    B2StreamInv tape mem' domId (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)) := by
  obtain ⟨hdom, _, hTot, hIsF, hDom, hWidx, hBiw, hTmp, hMul, hWlt, hWge, hCur⟩ := hInv
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  have hge0 : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
  have hlen8 : (Wire.encU64 (lo + 2 ^ 32 * hi)).length = 8 := rfl
  have hlen' : (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).length = bs.length + 8 := by rw [List.length_append, hlen8]
  have hnf' : b2NumFull (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).length = nf := by
    rw [hlen']; dsimp only [nf, rem, widx, b2NumFull] at hBiw0 hWidxLt hge0 ⊢
    by_cases h0 : bs.length = 0
    · rw [h0]; rfl
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hBiw0 hWidxLt hge0 ⊢
      omega
  have hrem' : (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).length - 128 * nf = rem + 8 := by rw [hlen']; omega
  have hWnow : blockWord (bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * nf)) widx =
      (lo + 2 ^ 32 * hi).toUInt64 := by
    rw [blockWord_bytesBlock _ _ _ hWidxLt, encU64_of_lo_hi hlo]
    have h0 := word64_append_u32_here bs lo (128 * nf + 8 * widx) 0 hlo (by omega) (by decide)
    have h1 := word64_append_u32_here (bs ++ Wire.encU32 lo) hi (128 * nf + 8 * widx) 4 hhi
      (by rw [List.length_append]; change bs.length + 4 = _; omega) (by decide)
    rw [List.append_assoc] at h1
    have hz : word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx) = 0 := word64_zero_of_ge (by omega)
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (word64 ⟨(bs ++ (Wire.encU32 lo ++ Wire.encU32 hi)).toArray⟩ (128 * nf + 8 * widx)).toNat =
      (lo + 2 ^ 32 * hi) % 2 ^ 64
    rw [h1.1, h0.1, hz, UInt64.toNat_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
      show (256 ^ 4 : Nat) = 2 ^ 32 by decide, Nat.mul_comm hi (2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  have hu64Cell : u64AsWordCell (lo + 2 ^ 32 * hi).toUInt64 =
      ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    unfold u64AsWordCell
    have hto : (lo + 2 ^ 32 * hi).toUInt64.toNat = lo + 2 ^ 32 * hi := by
      change (lo + 2 ^ 32 * hi) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    rw [hto, show (lo + 2 ^ 32 * hi) % 2 ^ 32 = lo by omega, show (lo + 2 ^ 32 * hi) / 2 ^ 32 = hi by omega]
  have hWpre : ∀ w < widx,
      blockWord (bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * nf)) w =
      blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) w := fun w hw => by
    rw [blockWord_bytesBlock _ _ _ (by omega), blockWord_bytesBlock _ _ _ (by omega)]
    exact word64_append_eq (by omega)
  have hWpost : ∀ w, widx < w → w < 16 →
      blockWord (bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * nf)) w = 0 := fun w h1 h2 => by
    rw [blockWord_bytesBlock _ _ _ h2]; exact word64_zero_of_ge (by rw [hlen']; omega)
  unfold B2StreamInv; dsimp only
  rw [hnf', hrem', hlen', show (rem + 8) / 8 = widx + 1 by omega, show (rem + 8) % 8 = 0 by omega]
  refine ⟨hdom, hLen, hTot', by rw [hIsF', hIsF], ?_, hWidx', by rw [hBiw', hBiw, hBiw0],
    by rw [hTmp', hTmp, hBiw0], by rw [hMul', hMul, hBiw0], ?_, ?_, ?_⟩
  · by_cases h0 : nf = 0
    · simp only [h0, ↓reduceIte] at hDom ⊢; rw [hDom', hDom]
    · simp only [h0, ↓reduceIte] at hDom ⊢
      rw [hDom', hDom]
      exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf
        (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs _ i (by omega)).symm))
  · intro w hw
    rw [hW' w (by omega)]
    by_cases hweq : w = widx
    · subst hweq; simp only [↓reduceIte, hWnow, hu64Cell]
    · simp only [hweq, ↓reduceIte]; rw [hWpre w (by omega), hWlt w (by omega)]
  · intro w hw1 hw2
    rw [hW' w hw2]; simp only [show w ≠ widx by omega, ↓reduceIte]
    exact hWge w (by omega) hw2
  · have hCurZ : mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) := by
      simp only [hWidxLt, ↓reduceIte] at hCur
      have hz0 : blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx = 0 := by
        rw [blockWord_bytesBlock _ _ _ hWidxLt]; exact word64_zero_of_ge (by omega)
      rw [hz0] at hCur; exact hCur
    by_cases h16 : widx + 1 < 16
    · simp only [h16, ↓reduceIte, hWpost (widx + 1) (by omega) h16]
      rw [hLo', hHi']; exact hCurZ
    · simp only [h16, ↓reduceIte]; rw [hLo', hHi']; exact hCurZ

/-- Pure lemma: appending `Wire.encU32 v` at `biw = 0, widx < 16` preserves `B2StreamInv`! -/
theorem b2StreamInv_append_u32_biw0 {domId v : Nat} {bs : List UInt8}
    {mem mem' : Nat → GoldilocksExt5}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hInv : B2StreamInv tape mem domId bs)
    (hBiw0 : (bs.length - 128 * b2NumFull bs.length) % 8 = 0)
    (hWidxLt : (bs.length - 128 * b2NumFull bs.length) / 8 < 16)
    (hTot' : mem' Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4)))
    (hIsF' : mem' Ram.BLK_IS_FIRST = mem Ram.BLK_IS_FIRST)
    (hDom' : mem' Ram.BLK_DOM_OR_HPREV = mem Ram.BLK_DOM_OR_HPREV)
    (hWidx' : mem' Ram.BLK_WORD_IDX = mem Ram.BLK_WORD_IDX)
    (hBiw' : mem' Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 4))
    (hTmp' : mem' Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 1))
    (hMul' : mem' Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1))
    (hLo' : mem' Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat v))
    (hHi' : mem' Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hW' : ∀ w < 16, mem' (Ram.BLK_W + w) = mem (Ram.BLK_W + w)) :
    B2StreamInv tape mem' domId (bs ++ Wire.encU32 v) := by
  obtain ⟨hdom, _, hTot, hIsF, hDom, hWidx, _, _, _, hWlt, hWge, _⟩ := hInv
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  have hge0 : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
  have hlen4 : (Wire.encU32 v).length = 4 := rfl
  have hlen' : (bs ++ Wire.encU32 v).length = bs.length + 4 := by rw [List.length_append, hlen4]
  have hnf' : b2NumFull (bs ++ Wire.encU32 v).length = nf := by
    rw [hlen']; dsimp only [nf, rem, widx, b2NumFull] at hBiw0 hWidxLt hge0 ⊢
    by_cases h0 : bs.length = 0
    · rw [h0]; rfl
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hBiw0 hWidxLt hge0 ⊢
      omega
  have hrem' : (bs ++ Wire.encU32 v).length - 128 * nf = rem + 4 := by rw [hlen']; omega
  have hWnow : (blockWord (bytesBlock ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf)) widx).toNat = v := by
    rw [blockWord_bytesBlock _ _ _ hWidxLt]
    have h0 := word64_append_u32_here bs v (128 * nf + 8 * widx) 0 hv (by omega) (by decide)
    have hz : word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx) = 0 := word64_zero_of_ge (by omega)
    rw [h0.1, hz]; simp
  unfold B2StreamInv; dsimp only
  rw [hnf', hrem', hlen', show (rem + 4) / 8 = widx by omega, show (rem + 4) % 8 = 4 by omega]
  refine ⟨hdom, hLen, hTot', by rw [hIsF', hIsF], ?_, by rw [hWidx', hWidx], hBiw', hTmp', hMul',
    fun w hw => by
      rw [hW' w (by omega), hWlt w hw, blockWord_bytesBlock _ _ _ (by omega), blockWord_bytesBlock _ _ _ (by omega)]
      exact congrArg u64AsWordCell (word64_append_eq (by omega)).symm,
    fun w hw1 hw2 => by rw [hW' w hw2]; exact hWge w hw1 hw2, ?_⟩
  · by_cases h0 : nf = 0
    · simp only [h0, ↓reduceIte] at hDom ⊢; rw [hDom', hDom]
    · simp only [h0, ↓reduceIte] at hDom ⊢
      rw [hDom', hDom]
      exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf
        (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs _ i (by omega)).symm))
  · simp only [hWidxLt, ↓reduceIte, hWnow, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv]
    exact ⟨hLo', hHi'⟩

/-- Pure lemma: appending `Wire.encU32 v` at `biw = 4` completes word `widx` as `[cur_lo, v]` (`biw' = 0, widx' = widx + 1`)! -/
theorem b2StreamInv_append_u32_biw4 {domId v : Nat} {bs : List UInt8}
    {mem mem' : Nat → GoldilocksExt5}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hInv : B2StreamInv tape mem domId bs)
    (hBiw4 : (bs.length - 128 * b2NumFull bs.length) % 8 = 4)
    (hTot' : mem' Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4)))
    (hIsF' : mem' Ram.BLK_IS_FIRST = mem Ram.BLK_IS_FIRST)
    (hDom' : mem' Ram.BLK_DOM_OR_HPREV = mem Ram.BLK_DOM_OR_HPREV)
    (hWidx' : mem' Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat ((bs.length - 128 * b2NumFull bs.length) / 8 + 1)))
    (hBiw' : mem' Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hTmp' : mem' Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hMul' : mem' Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1))
    (hLo' : mem' Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hHi' : mem' Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hW' : ∀ w < 16, mem' (Ram.BLK_W + w) =
      if w = (bs.length - 128 * b2NumFull bs.length) / 8 then
        ⟨(mem Ram.BLK_CUR_LO).c0, Goldilocks.ofNat v, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      else mem (Ram.BLK_W + w)) :
    B2StreamInv tape mem' domId (bs ++ Wire.encU32 v) := by
  obtain ⟨hdom, _, hTot, hIsF, hDom, hWidx, _, _, _, hWlt, hWge, hCur⟩ := hInv
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  have hge0 : 128 * nf ≤ bs.length := by unfold nf b2NumFull; split <;> omega
  have hle128 : rem ≤ 128 := by unfold rem nf b2NumFull; split <;> omega
  have hwidxLt : widx < 16 := by omega
  have hlen4 : (Wire.encU32 v).length = 4 := rfl
  have hlen' : (bs ++ Wire.encU32 v).length = bs.length + 4 := by rw [List.length_append, hlen4]
  have hnf' : b2NumFull (bs ++ Wire.encU32 v).length = nf := by
    rw [hlen']; dsimp only [nf, rem, widx, b2NumFull] at hle128 hge0 hBiw4 ⊢
    by_cases h0 : bs.length = 0
    · rw [h0] at hBiw4; simp at hBiw4
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hle128 hge0 hBiw4 ⊢
      omega
  have hrem' : (bs ++ Wire.encU32 v).length - 128 * nf = rem + 4 := by rw [hlen']; omega
  have hCur' : mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat % 2 ^ 32)) ∧
      mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat / 2 ^ 32)) := by
    simpa only [hwidxLt, ↓reduceIte] using hCur
  have hWnow : u64AsWordCell (blockWord (bytesBlock ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf)) widx) =
      ⟨(mem Ram.BLK_CUR_LO).c0, Goldilocks.ofNat v, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [blockWord_bytesBlock _ _ _ hwidxLt]
    have h4 := word64_append_u32_here bs v (128 * nf + 8 * widx) 4 hv (by omega) (by decide)
    have hloLt : (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat < 2 ^ 32 := by
      simpa only [show (256 ^ 4 : Nat) = 2 ^ 32 by decide] using h4.2.1
    unfold u64AsWordCell
    rw [h4.1, show (256 ^ 4 : Nat) = 2 ^ 32 by decide, hCur'.1, blockWord_bytesBlock _ _ _ hwidxLt]
    dsimp only [GoldilocksExt5.embed]
    rw [show ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + v * 2 ^ 32) % 2 ^ 32 =
          (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32 by omega,
        show ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + v * 2 ^ 32) / 2 ^ 32 = v by omega]
  have hWpost : ∀ w, widx < w → w < 16 →
      blockWord (bytesBlock ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf)) w = 0 := fun w h1 h2 => by
    rw [blockWord_bytesBlock _ _ _ h2]; exact word64_zero_of_ge (by rw [hlen']; omega)
  unfold B2StreamInv; dsimp only
  rw [hnf', hrem', hlen', show (rem + 4) / 8 = widx + 1 by omega, show (rem + 4) % 8 = 0 by omega]
  refine ⟨hdom, hLen, hTot', by rw [hIsF', hIsF], ?_, hWidx', hBiw', hTmp', hMul', ?_, ?_, ?_⟩
  · by_cases h0 : nf = 0
    · simp only [h0, ↓reduceIte] at hDom ⊢; rw [hDom', hDom]
    · simp only [h0, ↓reduceIte] at hDom ⊢
      rw [hDom', hDom]
      exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf
        (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs _ i (by omega)).symm))
  · intro w hw
    rw [hW' w (by omega)]
    by_cases hweq : w = widx
    · subst hweq; simp only [↓reduceIte, hWnow]
    · simp only [hweq, ↓reduceIte]
      rw [blockWord_bytesBlock _ _ _ (by omega), word64_append_eq (by omega),
          ← blockWord_bytesBlock _ _ _ (by omega), hWlt w (by omega)]
  · intro w hw1 hw2
    rw [hW' w hw2]; simp only [show w ≠ widx by omega, ↓reduceIte]
    exact hWge w (by omega) hw2
  · by_cases h16 : widx + 1 < 16
    · simp only [h16, ↓reduceIte, hWpost (widx + 1) (by omega) h16]
      exact ⟨hLo', hHi'⟩
    · simp only [h16, ↓reduceIte]; exact ⟨hLo', hHi'⟩

end PushAlgebraAux

end Cryptix.CertiWHIR.Exec.Hop3Rom
