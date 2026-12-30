import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushByte

/-!
# Certified BLAKE2b-512 32-bit LE Push Streamer (`Blake2bPushU32`)

Certifies `vm_stdlib::sub_b2_push_u32_le` (`423` instrs, exact `469e747` PC `22206..22629`)
across ALL 8 byte alignments (`biw = 0..7`) plus the `widx ∈ {15, 16}` unaligned fallback:

- `exec_subB2PushU32Le`: appends `Wire.encU32 v` (`v < 2^32`) to `B2StreamInv`, touching ONLY
  `B2PushWordFootprint sp` (addresses `< 224`), preserving 100% of `Hop3ProdRam`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Pure `B2StreamInv` Update Lemmas for `biw ∈ {1,2,3}` and `biw ∈ {5,6,7}` -/

/-- Pure `B2StreamInv` update for appending `Wire.encU32 v` (`v < 2^32`) at `biw ∈ {1, 2, 3}`:
all 4 bytes stay inside the current 64-bit word `widx`, moving `biw → biw + 4`, `TMP → 1`,
`MUL → 256^biw`, `LO += 256^biw * (v % 256^(4 - biw))`, `HI := v / 256^(4 - biw)`. -/
theorem b2StreamInv_append_u32_biw123 {tape : VmTape} {domId v biw : Nat} {bs : List UInt8}
    {mem mem' : Nat → GoldilocksExt5}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hbiwRange : biw = 1 ∨ biw = 2 ∨ biw = 3)
    (hInv : B2StreamInv tape mem domId bs)
    (hBiw : (bs.length - 128 * b2NumFull bs.length) % 8 = biw)
    (hTot' : mem' Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4)))
    (hIsF' : mem' Ram.BLK_IS_FIRST = mem Ram.BLK_IS_FIRST)
    (hDom' : mem' Ram.BLK_DOM_OR_HPREV = mem Ram.BLK_DOM_OR_HPREV)
    (hWidx' : mem' Ram.BLK_WORD_IDX = mem Ram.BLK_WORD_IDX)
    (hBiw' : mem' Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat (biw + 4)))
    (hTmp' : mem' Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 1))
    (hMul' : mem' Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ biw)))
    (hLo' : mem' Ram.BLK_CUR_LO = GoldilocksExt5.embed
      ((mem Ram.BLK_CUR_LO).c0.add (Goldilocks.ofNat (256 ^ biw * (v % 256 ^ (4 - biw))))))
    (hHi' : mem' Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat (v / 256 ^ (4 - biw))))
    (hW' : ∀ w < 16, mem' (Ram.BLK_W + w) = mem (Ram.BLK_W + w)) :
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
    rw [hlen']; dsimp only [nf, rem, widx, b2NumFull] at hle128 hge0 hBiw ⊢
    by_cases h0 : bs.length = 0
    · rw [h0] at hBiw; simp at hBiw; omega
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hle128 hge0 hBiw ⊢
      omega
  have hrem' : (bs ++ Wire.encU32 v).length - 128 * nf = rem + 4 := by rw [hlen']; omega
  have hCur' : mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat % 2 ^ 32)) ∧
      mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat / 2 ^ 32)) := by
    simpa only [hwidxLt, ↓reduceIte] using hCur
  have hWnow : (blockWord (bytesBlock ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf)) widx).toNat =
      (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + v * 256 ^ biw ∧
      (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat < 256 ^ biw := by
    rw [blockWord_bytesBlock _ _ _ hwidxLt]
    have h4 := word64_append_u32_here bs v (128 * nf + 8 * widx) biw hv (by omega) (by omega)
    exact ⟨h4.1, h4.2.1⟩
  have hSplit :
      ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + v * 256 ^ biw) % 2 ^ 32 =
        (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32 + 256 ^ biw * (v % 256 ^ (4 - biw)) ∧
      ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + v * 256 ^ biw) / 2 ^ 32 =
        v / 256 ^ (4 - biw) := by
    have hlt := hWnow.2
    rcases hbiwRange with rfl | rfl | rfl <;> omega
  have hLoEq : (mem Ram.BLK_CUR_LO).c0.add (Goldilocks.ofNat (256 ^ biw * (v % 256 ^ (4 - biw)))) =
      Goldilocks.ofNat ((blockWord (bytesBlock ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf)) widx).toNat % 2 ^ 32) := by
    rw [hCur'.1, blockWord_bytesBlock _ _ _ hwidxLt]; dsimp only [GoldilocksExt5.embed]
    rw [gl_add_ofNat_eq, hWnow.1, hSplit.1]
  unfold B2StreamInv; dsimp only
  rw [hnf', hrem', hlen', show (rem + 4) / 8 = widx by omega, show (rem + 4) % 8 = biw + 4 by omega]
  refine ⟨hdom, hLen, hTot', by rw [hIsF', hIsF], ?_, by rw [hWidx', hWidx], hBiw',
    by rw [hTmp', show (if biw + 4 < 4 then 0 else 1) = 1 by rcases hbiwRange with rfl | rfl | rfl <;> rfl],
    by rw [hMul', show (biw + 4) % 4 = biw by rcases hbiwRange with rfl | rfl | rfl <;> rfl],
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
  · simp only [hwidxLt, ↓reduceIte]
    exact ⟨by rw [hLo', hLoEq], by rw [hHi', hWnow.1, hSplit.2]⟩

/-- Pure `B2StreamInv` update for appending `Wire.encU32 v` (`v < 2^32`) at `biw ∈ {5, 6, 7}`
with `widx < 15`: finishes word `widx` as `[LO, HI + 256^(biw-4) * (v % 256^(8-biw))]`,
and starts word `widx + 1` with `LO' = v / 256^(8-biw)`, `HI' = 0`, `biw' = biw - 4`, `TMP' = 0`, `MUL' = 256^(biw-4)`. -/
theorem b2StreamInv_append_u32_biw567 {tape : VmTape} {domId v biw : Nat} {bs : List UInt8}
    {mem mem' : Nat → GoldilocksExt5}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hbiwRange : biw = 5 ∨ biw = 6 ∨ biw = 7)
    (hInv : B2StreamInv tape mem domId bs)
    (hBiw : (bs.length - 128 * b2NumFull bs.length) % 8 = biw)
    (hWidxLt15 : (bs.length - 128 * b2NumFull bs.length) / 8 < 15)
    (hTot' : mem' Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4)))
    (hIsF' : mem' Ram.BLK_IS_FIRST = mem Ram.BLK_IS_FIRST)
    (hDom' : mem' Ram.BLK_DOM_OR_HPREV = mem Ram.BLK_DOM_OR_HPREV)
    (hWidx' : mem' Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat ((bs.length - 128 * b2NumFull bs.length) / 8 + 1)))
    (hBiw' : mem' Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat (biw - 4)))
    (hTmp' : mem' Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hMul' : mem' Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (biw - 4))))
    (hLo' : mem' Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat (v / 256 ^ (8 - biw))))
    (hHi' : mem' Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hW' : ∀ w < 16, mem' (Ram.BLK_W + w) =
      if w = (bs.length - 128 * b2NumFull bs.length) / 8 then
        ⟨(mem Ram.BLK_CUR_LO).c0,
         (mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (256 ^ (biw - 4) * (v % 256 ^ (8 - biw)))),
         Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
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
    rw [hlen']; dsimp only [nf, rem, widx, b2NumFull] at hWidxLt15 hge0 hBiw ⊢
    by_cases h0 : bs.length = 0
    · rw [h0] at hBiw; simp at hBiw; omega
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hWidxLt15 hge0 hBiw ⊢
      omega
  have hrem' : (bs ++ Wire.encU32 v).length - 128 * nf = rem + 4 := by rw [hlen']; omega
  have hCur' : mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat % 2 ^ 32)) ∧
      mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf)) widx).toNat / 2 ^ 32)) := by
    simpa only [hwidxLt, ↓reduceIte] using hCur
  -- Compute exact `word64` values at `widx` and `widx + 1` by splitting the 4 bytes of `encU32 v`!
  set b0 := UInt8.ofNat (v % 256)
  set b1 := UInt8.ofNat ((v / 256) % 256)
  set b2 := UInt8.ofNat ((v / 65536) % 256)
  set b3 := UInt8.ofNat ((v / 16777216) % 256)
  have hb0 : b0.toNat = v % 256 := by change (v % 256) % 256 = _; omega
  have hb1 : b1.toNat = (v / 256) % 256 := by change ((v / 256) % 256) % 256 = _; omega
  have hb2 : b2.toNat = (v / 65536) % 256 := by change ((v / 65536) % 256) % 256 = _; omega
  have hb3 : b3.toNat = (v / 16777216) % 256 := by change ((v / 16777216) % 256) % 256 = _; omega
  have henc : Wire.encU32 v = [b0, b1, b2, b3] := encU32_eq_bytes v
  have hWords :
      ((word64 ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32 =
        (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32) ∧
      ((word64 ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf + 8 * widx)).toNat / 2 ^ 32 =
        (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat / 2 ^ 32 + 256 ^ (biw - 4) * (v % 256 ^ (8 - biw))) ∧
      ((word64 ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf + 8 * (widx + 1))).toNat = v / 256 ^ (8 - biw)) := by
    rw [henc]
    rcases hbiwRange with rfl | rfl | rfl
    · -- `biw = 5`: `b0, b1, b2` finish `widx` (bytes 5, 6, 7), `b3` goes to byte 0 of `widx + 1`!
      have h0 := word64_append_one_here bs b0 (128 * nf + 8 * widx) 5 (by omega) (by decide)
      have h1 := word64_append_one_here (bs ++ [b0]) b1 (128 * nf + 8 * widx) 6 (by simp; omega) (by decide)
      have h2 := word64_append_one_here ((bs ++ [b0]) ++ [b1]) b2 (128 * nf + 8 * widx) 7 (by simp; omega) (by decide)
      have h3pre : word64 ⟨(bs ++ [b0, b1, b2, b3]).toArray⟩ (128 * nf + 8 * widx) =
          word64 ⟨(((bs ++ [b0]) ++ [b1]) ++ [b2]).toArray⟩ (128 * nf + 8 * widx) := by
        rw [show bs ++ [b0, b1, b2, b3] = (((bs ++ [b0]) ++ [b1]) ++ [b2]) ++ [b3] by simp [List.append_assoc]]
        exact word64_append_eq (by simp; omega)
      have h3nxt := word64_append_one_here (((bs ++ [b0]) ++ [b1]) ++ [b2]) b3 (128 * nf + 8 * (widx + 1)) 0 (by simp; omega) (by decide)
      have h3z : word64 ⟨(((bs ++ [b0]) ++ [b1]) ++ [b2]).toArray⟩ (128 * nf + 8 * (widx + 1)) = 0 :=
        word64_zero_of_ge (by simp; omega)
      rw [show (((bs ++ [b0]) ++ [b1]) ++ [b2]) ++ [b3] = bs ++ [b0, b1, b2, b3] by simp [List.append_assoc]] at h3nxt
      rw [h3pre, h2.1, h1.1, h0.1, h3nxt.1, h3z, UInt64.toNat_zero, hb0, hb1, hb2, hb3]
      refine ⟨by omega, by omega, by omega⟩
    · -- `biw = 6`: `b0, b1` finish `widx` (bytes 6, 7), `b2, b3` go to bytes 0, 1 of `widx + 1`!
      have h0 := word64_append_one_here bs b0 (128 * nf + 8 * widx) 6 (by omega) (by decide)
      have h1 := word64_append_one_here (bs ++ [b0]) b1 (128 * nf + 8 * widx) 7 (by simp; omega) (by decide)
      have hpre : word64 ⟨(bs ++ [b0, b1, b2, b3]).toArray⟩ (128 * nf + 8 * widx) =
          word64 ⟨((bs ++ [b0]) ++ [b1]).toArray⟩ (128 * nf + 8 * widx) := by
        rw [show bs ++ [b0, b1, b2, b3] = ((bs ++ [b0]) ++ [b1]) ++ [b2, b3] by simp [List.append_assoc]]
        exact word64_append_eq (by simp; omega)
      have h2 := word64_append_one_here ((bs ++ [b0]) ++ [b1]) b2 (128 * nf + 8 * (widx + 1)) 0 (by simp; omega) (by decide)
      have h3 := word64_append_one_here (((bs ++ [b0]) ++ [b1]) ++ [b2]) b3 (128 * nf + 8 * (widx + 1)) 1 (by simp; omega) (by decide)
      have hz : word64 ⟨((bs ++ [b0]) ++ [b1]).toArray⟩ (128 * nf + 8 * (widx + 1)) = 0 :=
        word64_zero_of_ge (by simp; omega)
      rw [show (((bs ++ [b0]) ++ [b1]) ++ [b2]) ++ [b3] = bs ++ [b0, b1, b2, b3] by simp [List.append_assoc]] at h3
      rw [hpre, h1.1, h0.1, h3.1, h2.1, hz, UInt64.toNat_zero, hb0, hb1, hb2, hb3]
      refine ⟨by omega, by omega, by omega⟩
    · -- `biw = 7`: `b0` finishes `widx` (byte 7), `b1, b2, b3` go to bytes 0, 1, 2 of `widx + 1`!
      have h0 := word64_append_one_here bs b0 (128 * nf + 8 * widx) 7 (by omega) (by decide)
      have hpre : word64 ⟨(bs ++ [b0, b1, b2, b3]).toArray⟩ (128 * nf + 8 * widx) =
          word64 ⟨(bs ++ [b0]).toArray⟩ (128 * nf + 8 * widx) := by
        rw [show bs ++ [b0, b1, b2, b3] = (bs ++ [b0]) ++ [b1, b2, b3] by simp [List.append_assoc]]
        exact word64_append_eq (by simp; omega)
      have h1 := word64_append_one_here (bs ++ [b0]) b1 (128 * nf + 8 * (widx + 1)) 0 (by simp; omega) (by decide)
      have h2 := word64_append_one_here ((bs ++ [b0]) ++ [b1]) b2 (128 * nf + 8 * (widx + 1)) 1 (by simp; omega) (by decide)
      have h3 := word64_append_one_here (((bs ++ [b0]) ++ [b1]) ++ [b2]) b3 (128 * nf + 8 * (widx + 1)) 2 (by simp; omega) (by decide)
      have hz : word64 ⟨(bs ++ [b0]).toArray⟩ (128 * nf + 8 * (widx + 1)) = 0 :=
        word64_zero_of_ge (by simp; omega)
      rw [show (((bs ++ [b0]) ++ [b1]) ++ [b2]) ++ [b3] = bs ++ [b0, b1, b2, b3] by simp [List.append_assoc]] at h3
      rw [hpre, h0.1, h3.1, h2.1, h1.1, hz, UInt64.toNat_zero, hb0, hb1, hb2, hb3]
      refine ⟨by omega, by omega, by omega⟩
  have hWnow : u64AsWordCell (blockWord (bytesBlock ⟨(bs ++ Wire.encU32 v).toArray⟩ (128 * nf)) widx) =
      ⟨(mem Ram.BLK_CUR_LO).c0,
       (mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (256 ^ (biw - 4) * (v % 256 ^ (8 - biw)))),
       Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    unfold u64AsWordCell
    rw [blockWord_bytesBlock _ _ _ hwidxLt, hCur'.1, hCur'.2, blockWord_bytesBlock _ _ _ hwidxLt]
    dsimp only [GoldilocksExt5.embed]
    rw [gl_add_ofNat_eq, hWords.1, hWords.2.1]
  have hNxtLt : v / 256 ^ (8 - biw) < 2 ^ 32 := by
    have hpow : 1 ≤ 256 ^ (8 - biw) := Nat.one_le_pow _ _ (by decide)
    exact Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv
  unfold B2StreamInv; dsimp only
  rw [hnf', hrem', hlen', show (rem + 4) / 8 = widx + 1 by omega, show (rem + 4) % 8 = biw - 4 by omega]
  refine ⟨hdom, hLen, hTot', by rw [hIsF', hIsF], ?_, hWidx', hBiw',
    by rw [hTmp', show (if biw - 4 < 4 then 0 else 1) = 0 by rcases hbiwRange with rfl | rfl | rfl <;> rfl],
    by rw [hMul', show (biw - 4) % 4 = biw - 4 by rcases hbiwRange with rfl | rfl | rfl <;> rfl], ?_, ?_, ?_⟩
  · by_cases h0 : nf = 0
    · simp only [h0, ↓reduceIte] at hDom ⊢; rw [hDom', hDom]
    · simp only [h0, ↓reduceIte] at hDom ⊢
      rw [hDom', hDom]
      exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf
        (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs _ i (by omega)).symm))
  · intro w hw
    rw [hW' w (by omega)]
    by_cases hweq : w = widx
    · rw [hweq]; simp only [↓reduceIte, hWnow]
    · simp only [hweq, ↓reduceIte]
      rw [blockWord_bytesBlock _ _ _ (by omega), word64_append_eq (by omega),
          ← blockWord_bytesBlock _ _ _ (by omega), hWlt w (by omega)]
  · intro w hw1 hw2
    rw [hW' w hw2]; simp only [show w ≠ widx by omega, ↓reduceIte]
    exact hWge w (by omega) hw2
  · have hlt16 : widx + 1 < 16 := by omega
    simp only [hlt16, ↓reduceIte, blockWord_bytesBlock _ _ _ hlt16, hWords.2.2,
      Nat.mod_eq_of_lt hNxtLt, Nat.div_eq_of_lt hNxtLt]
    exact ⟨hLo', hHi'⟩

/-! ## 2. Exact `469e747` Bytecode Emitter for `sub_b2_push_u32_le` (`423` instrs) -/

/-- Dispatch header of `sub_b2_push_u32_le` (`28` instrs, `e + 0 .. e + 28`). -/
def emitPu32Dispatch (e : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_BYTE_IN_WORD, insMovFromR0 2, insBeq 1 (e + 28),
    insMoviNat 4, insBeq 2 (e + 174),
    insMoviNat 1, insBeq 2 (e + 47),
    insMoviNat 2, insBeq 2 (e + 100),
    insMoviNat 3, insBeq 2 (e + 145),
    insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 1,
    insMoviNat 15, insBeq 1 (e + 354),
    insMoviNat 16, insBeq 1 (e + 354) ] ++
  emitSetReg 1 0 ++
  [ insMoviNat 5, insBeq 2 (e + 204),
    insMoviNat 6, insBeq 2 (e + 260),
    insMoviNat 7, insBeq 2 (e + 307),
    insJmp (e + 354) ]

/-- `b2_pu32_biw0` (`19` instrs, `e + 28 .. e + 47`). -/
def emitPu32Biw0 (e : Nat) : List VmInstr :=
  [ insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insMoviNat 16, insBeq 2 (e + 354),
    insLoadMem Ram.ARG0, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insRet ]

/-- Shared 31-instr byte-split prefix of `biw1` and `biw5` (`ARG0 → r2 = 256*(b0+256*b1+65536*b2)`, `S14 = [b2,b3,b1,b0,0]`, `r1 = 0`). -/
def emitPu32Split1 : List VmInstr :=
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insExt5FromR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
    insMovToR0 1, insSplitU64 splitModeByte, insMovFromR0 2,
    insMovToR0 1, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0 ] ++
  emitSetReg 1 0 ++
  [ insStoreMem StdRam.S14 ] ++
  emitSetReg 2 256 ++
  [ insExt5GetLimb 0, insMulR 2, insMovFromR0 1,
    insExt5GetLimb 2, insAddR 1, insMulR 2, insMovFromR0 1,
    insExt5GetLimb 3, insAddR 1, insMulR 2, insMovFromR0 2 ] ++
  emitSetReg 1 0

/-- `b2_pu32_biw1` (`53` instrs, `e + 47 .. e + 100`). -/
def emitPu32Biw1 : List VmInstr :=
  emitPu32Split1 ++
  [ insLoadMem Ram.BLK_CUR_LO, insAddR 2, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insLoadMem StdRam.S14, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI,
    insMoviNat 5, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
    insMoviNat 256, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insRet ]

/-- `b2_pu32_biw2` (`45` instrs, `e + 100 .. e + 145`). -/
def emitPu32Biw2 : List VmInstr :=
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insMovFromR0 2,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5FromR0,
    insMovToR0 1, insExt5MulXAddR0 ] ++
  emitSetReg 1 0 ++
  [ insStoreMem StdRam.S14, insExt5GetLimb 1 ] ++
  emitSetReg 1 256 ++
  [ insExt5GetLimb 1, insMulR 1, insAddR 2, insMovFromR0 2,
    insMoviNat 65536, insMulR 2, insMovFromR0 2 ] ++
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_CUR_LO, insAddR 2, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insLoadMem StdRam.S14, insExt5GetLimb 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI,
    insMoviNat 6, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
    insMoviNat 65536, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insRet ]

/-- `b2_pu32_biw3` (`29` instrs, `e + 145 .. e + 174`). -/
def emitPu32Biw3 : List VmInstr :=
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insMovFromR0 2,
    insMovToR0 1, insExt5FromR0 ] ++
  emitSetReg 1 0 ++
  [ insStoreMem Ram.BLK_CUR_HI,
    insMoviNat 16777216, insMulR 2, insMovFromR0 2,
    insLoadMem Ram.BLK_CUR_LO, insAddR 2, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insMoviNat 7, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
    insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insRet ]

/-- `b2_pu32_biw4` (`30` instrs, `e + 174 .. e + 204`). -/
def emitPu32Biw4 : List VmInstr :=
  [ insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2,
    insLoadMem Ram.ARG0, insExt5FromR0, insMovToR0 2, insExt5MulXAddR0, insStoreMem StdRam.S14,
    insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
    insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet ]

/-- `b2_pu32_biw5` (`56` instrs, `e + 204 .. e + 260`). -/
def emitPu32Biw5 (e : Nat) : List VmInstr :=
  emitPu32Split1 ++
  [ insLoadMem Ram.BLK_CUR_HI, insAddR 2, insExt5FromR0, insStoreMem StdRam.S13,
    insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
    insExt5MulXAddR0, insStoreMem StdRam.S13,
    insLoadMem StdRam.S14, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 256, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insJmp (e + 340) ]

/-- `b2_pu32_biw6` (`47` instrs, `e + 260 .. e + 307`). -/
def emitPu32Biw6 (e : Nat) : List VmInstr :=
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insMovFromR0 2,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5FromR0,
    insMovToR0 1, insExt5MulXAddR0 ] ++
  emitSetReg 1 0 ++
  [ insStoreMem StdRam.S14 ] ++
  emitSetReg 1 256 ++
  [ insExt5GetLimb 1, insMulR 1, insAddR 2, insMovFromR0 2,
    insMoviNat 65536, insMulR 2, insMovFromR0 2 ] ++
  emitSetReg 1 0 ++
  [ insLoadMem Ram.BLK_CUR_HI, insAddR 2, insExt5FromR0, insStoreMem StdRam.S13,
    insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
    insExt5MulXAddR0, insStoreMem StdRam.S13,
    insLoadMem StdRam.S14, insExt5GetLimb 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
    insMoviNat 2, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 65536, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
    insJmp (e + 340) ]

/-- `b2_pu32_biw7` (`33` instrs, `e + 307 .. e + 340`, falls through to `commit_hi`). -/
def emitPu32Biw7 : List VmInstr :=
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insMovFromR0 2,
    insMovToR0 1, insExt5FromR0 ] ++
  emitSetReg 1 0 ++
  [ insStoreMem StdRam.S14,
    insMoviNat 16777216, insMulR 2, insMovFromR0 2,
    insLoadMem Ram.BLK_CUR_HI, insAddR 2, insExt5FromR0, insStoreMem StdRam.S13,
    insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
    insExt5MulXAddR0, insStoreMem StdRam.S13,
    insLoadMem StdRam.S14, insStoreMem Ram.BLK_CUR_LO,
    insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
    insMoviNat 3, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL ]

/-- `b2_pu32_commit_hi` (`14` instrs, `e + 340 .. e + 354`). -/
def emitPu32CommitHi : List VmInstr :=
  [ insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
    insLoadMem StdRam.S13, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet ]

/-- `b2_pu32_unaligned` (`69` instrs, `e + 354 .. e + 423`). -/
def emitPu32Unaligned (pushBytePc : Nat) : List VmInstr :=
  emitPushRa ++ emitSetReg 1 0 ++
  [ insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insExt5FromR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
    insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0 ] ++
  emitSetReg 1 0 ++ [ insStoreMem StdRam.S12 ] ++
  emitPushS12FourBytes pushBytePc ++ emitPopRaAndRet

/-- Exact `vm_stdlib::sub_b2_push_u32_le` (`423` instrs, PC `22206..22629`). -/
def emitSubB2PushU32Le (e pushBytePc : Nat) : List VmInstr :=
  emitPu32Dispatch e ++ emitPu32Biw0 e ++ emitPu32Biw1 ++ emitPu32Biw2 ++
  emitPu32Biw3 ++ emitPu32Biw4 ++ emitPu32Biw5 e ++ emitPu32Biw6 e ++
  emitPu32Biw7 ++ emitPu32CommitHi ++ emitPu32Unaligned pushBytePc

@[simp] theorem emitPu32Dispatch_length (e : Nat) : (emitPu32Dispatch e).length = 28 := by
  unfold emitPu32Dispatch; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl
@[simp] theorem emitPu32Biw0_length (e : Nat) : (emitPu32Biw0 e).length = 19 := rfl
@[simp] theorem emitPu32Split1_length : emitPu32Split1.length = 31 := by
  unfold emitPu32Split1
  simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0), emitSetReg_ne0_len (by decide : 2 ≠ 0)]; rfl
@[simp] theorem emitPu32Biw1_length : emitPu32Biw1.length = 53 := by
  unfold emitPu32Biw1; simp only [List.length_append, emitPu32Split1_length]; rfl
@[simp] theorem emitPu32Biw2_length : emitPu32Biw2.length = 45 := by
  unfold emitPu32Biw2; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl
@[simp] theorem emitPu32Biw3_length : emitPu32Biw3.length = 29 := by
  unfold emitPu32Biw3; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl
@[simp] theorem emitPu32Biw4_length : emitPu32Biw4.length = 30 := rfl
@[simp] theorem emitPu32Biw5_length (e : Nat) : (emitPu32Biw5 e).length = 56 := by
  unfold emitPu32Biw5; simp only [List.length_append, emitPu32Split1_length]; rfl
@[simp] theorem emitPu32Biw6_length (e : Nat) : (emitPu32Biw6 e).length = 47 := by
  unfold emitPu32Biw6; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl
@[simp] theorem emitPu32Biw7_length : emitPu32Biw7.length = 33 := by
  unfold emitPu32Biw7; simp only [List.length_append, emitSetReg_ne0_len (by decide : 1 ≠ 0)]; rfl
@[simp] theorem emitPu32CommitHi_length : emitPu32CommitHi.length = 14 := rfl
@[simp] theorem emitPu32Unaligned_length (pb : Nat) : (emitPu32Unaligned pb).length = 69 := by
  unfold emitPu32Unaligned
  simp only [List.length_append, emitPushRa_len, emitPopRaAndRet_len,
    emitSetReg_ne0_len (by decide : 1 ≠ 0), emitPushS12FourBytes_length]; rfl

@[simp] theorem emitSubB2PushU32Le_length (e pb : Nat) : (emitSubB2PushU32Le e pb).length = 423 := by
  unfold emitSubB2PushU32Le
  simp only [List.length_append, emitPu32Dispatch_length, emitPu32Biw0_length, emitPu32Biw1_length,
    emitPu32Biw2_length, emitPu32Biw3_length, emitPu32Biw4_length, emitPu32Biw5_length,
    emitPu32Biw6_length, emitPu32Biw7_length, emitPu32CommitHi_length, emitPu32Unaligned_length]

/-- Exact `hop3_v7_aggr_air::emit_b2_push_u32_imm` (`7` instrs): push a `u32` immediate via `sub_b2_push_u32_le`. -/
def emitB2PushU32Imm (v pushU32Pc : Nat) : List VmInstr :=
  [insMoviNat v] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pushU32Pc]

/-- Exact `hop3_v7_aggr_air::emit_b2_push_u32_addr` (`9` instrs): push `MEM[addr].c0` (`< 2^32`) via `sub_b2_push_u32_le`. -/
def emitB2PushU32Addr (addr pushU32Pc : Nat) : List VmInstr :=
  emitLoadAbs addr ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pushU32Pc]

@[simp] theorem emitB2PushU32Imm_length (v p : Nat) : (emitB2PushU32Imm v p).length = 7 := by
  simp [emitB2PushU32Imm, emitStoreR0Abs, emitStoreAbs, emitSetReg]
@[simp] theorem emitB2PushU32Addr_length (a p : Nat) : (emitB2PushU32Addr a p).length = 9 := by
  simp [emitB2PushU32Addr, emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]

/-! ## 3. Modular Per-Branch Proofs (`biw0..7`, `commit_hi`, `unaligned`) -/

section PushU32Proofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Shared helper for `emitPu32Split1` (`31` instrs): unpacks `ARG0 = v < 2^32` into
`r2 = 256 * (v % 16777216)`, `S14 = [b2, b3, b1, b0, 0]`, `r1 = 0`, preserving `r3` and all RAM except `S14`. -/
private theorem exec_pu32_split1 {pc v retPc : Nat} (hv : v < 2 ^ 32)
    (hcode : CodeAt prog pc emitPu32Split1) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 31)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v))
      (fun st0 st1 =>
        st1.r1 = Goldilocks.ofNat 0 ∧
        st1.r2 = Goldilocks.ofNat (256 * (v % 16777216)) ∧
        st1.r3 = Goldilocks.ofNat retPc ∧
        st1.mem = memWrite st0.mem StdRam.S14
          ⟨Goldilocks.ofNat ((v / 65536) % 256), Goldilocks.ofNat (v / 16777216),
           Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero⟩) := by
  intro fuel st0 hpc ⟨hr1, hr3, hArg⟩ hrun0
  have hlen := emitPu32Split1_length
  unfold emitPu32Split1 at hcode hlen
  have hSR1 : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have hSR2 : (emitSetReg 2 256).length = 2 := by simp [emitSetReg]
  have ⟨p5, hcSR1b, l5⟩ := codeAt_peel_r hcode hlen (nx := 29) (ny := 2) hSR1
  have ⟨p4, hcPoly, l4⟩ := codeAt_peel_r p5 l5 (nx := 18) (ny := 11) rfl
  have ⟨p3, hcSR2, l3⟩ := codeAt_peel_r p4 l4 (nx := 16) (ny := 2) hSR2
  have ⟨p2, hcSt14, l2⟩ := codeAt_peel_r p3 l3 (nx := 15) (ny := 1) rfl
  have ⟨hcSp13, hcSR1a, _⟩ := codeAt_peel_r p2 l2 (nx := 13) (ny := 2) hSR1
  clear hcode hlen p5 l5 p4 l4 p3 l3 p2 l2 hSR1 hSR2
  -- Split `hcSp13` (`13` = `6 + 7`):
  have ⟨hcA, hcB⟩ := codeAt_split (show CodeAt prog pc
      ([insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insExt5FromR0,
        insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0] ++
       [insMovToR0 1, insSplitU64 splitModeByte, insMovFromR0 2,
        insMovToR0 1, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0]) from hcSp13) (n := 6)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcA)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcA))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA)))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcA))))) f4 st4 hpc4 trivial hrun4
  have hst5 : st5.r0 = Goldilocks.ofNat ((v / 256) % 256) ∧ st5.r1 = Goldilocks.ofNat (v / 65536) ∧
      st5.r3 = Goldilocks.ofNat retPc ∧
      st5.e = GoldilocksExt5.embed (Goldilocks.ofNat (v % 256)) ∧ st5.mem = st0.mem := by
    simp [hq5, hq4, hq3, hq2, hq1, VmState.getReg, hr1, hr3, zero_add_p (a := Ram.ARG0) (by decide), hArg, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order),
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order),
      Nat.div_div_eq_div_mul]
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcA))))))
      f5 st5 hpc5 (by show st5.e.c4 = Goldilocks.zero; rw [hst5.2.2.2.1]; rfl) hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_movToR0 1 (by decide) (codeAt_head hcB) f6 st6 (by clear * - hpc6; omega) trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcB)) f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcB))) f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB)))) f9 st9 hpc9 trivial hrun9
  have hst10 : st10.r0 = Goldilocks.ofNat (v / 16777216) ∧ st10.r2 = Goldilocks.ofNat ((v / 65536) % 256) ∧
      st10.r3 = Goldilocks.ofNat retPc ∧
      st10.e = ⟨Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      st10.mem = st0.mem := by
    simp [hq10, hq9, hq8, hq7, hq6, VmState.getReg, VmState.setReg, hst5.1, hst5.2.1, hst5.2.2.1, hst5.2.2.2.1, hst5.2.2.2.2,
      GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order),
      Nat.div_div_eq_div_mul]
  obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB)))))
      f10 st10 hpc10 (by show st10.e.c4 = Goldilocks.zero; rw [hst10.2.2.2.1]) hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB)))))) f11 st11 hpc11 trivial hrun11
  obtain ⟨f13, st13, hf13, hs13, hpc13, hq13, hrun13⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB)))))))
      f12 st12 hpc12 (by show st12.e.c4 = Goldilocks.zero; simp only [hq12, hq11, hst10.2.2.2.1]) hrun12
  set packed : GoldilocksExt5 :=
    ⟨Goldilocks.ofNat ((v / 65536) % 256), Goldilocks.ofNat (v / 16777216),
     Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero⟩
  have hst13 : st13.r3 = Goldilocks.ofNat retPc ∧ st13.e = packed ∧ st13.mem = st0.mem := by
    rw [hq13, hq12, hq11]; simp [VmState.getReg, hst10.1, hst10.2.1, hst10.2.2.1, hst10.2.2.2.1, hst10.2.2.2.2, packed]
  obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1a f13 st13 (by clear * - hpc13; omega) trivial hrun13
  obtain ⟨f15, st15, hf15, hs15, hpc15, ⟨_, hq15⟩, hrun15⟩ := exec_storeMem (codeAt_head hcSt14) f14 st14 hpc14 trivial hrun14
  obtain ⟨f16, st16, hf16, hs16, hpc16, hq16, hrun16⟩ :=
    exec_emitSetReg_ne0 (dst := 2) (val := 256) (by decide) (by decide) hcSR2 f15 st15 hpc15 trivial hrun15
  have hst16 : st16.r2 = Goldilocks.ofNat 256 ∧ st16.r3 = Goldilocks.ofNat retPc ∧ st16.e = packed ∧
      st16.mem = memWrite st0.mem StdRam.S14 packed := by
    rw [hq16, hq15, hq14]
    simp [VmState.setReg, hst13.1, hst13.2.1, hst13.2.2, zero_add_p (a := StdRam.S14) (by decide)]
  -- Horner evaluation of `256 * (b0 + 256 * (b1 + 256 * b2))` (`hcPoly`, `11 = 6 + 5`):
  have ⟨hcP1, hcP2⟩ := codeAt_split (show CodeAt prog (pc + 18)
      ([insExt5GetLimb 0, insMulR 2, insMovFromR0 1, insExt5GetLimb 2, insAddR 1, insMulR 2] ++
       [insMovFromR0 1, insExt5GetLimb 3, insAddR 1, insMulR 2, insMovFromR0 2]) from hcPoly) (n := 6)
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head hcP1) f16 st16 hpc16 trivial hrun16
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail hcP1)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcP1))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_ext5GetLimb 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcP1)))) g3 stg3 hpcg3 trivial hrung3
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_addR 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcP1))))) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcP1)))))) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_movFromR0 1 (by decide) (codeAt_head hcP2) g6 stg6 (by clear * - hpcg6; omega) trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, hqg8, hrung8⟩ := exec_ext5GetLimb 3 (by decide) (codeAt_head (codeAt_tail hcP2)) g7 stg7 hpcg7 trivial hrung7
  obtain ⟨g9, stg9, hg9, hsg9, hpcg9, hqg9, hrung9⟩ := exec_addR 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcP2))) g8 stg8 hpcg8 trivial hrung8
  obtain ⟨g10, stg10, hg10, hsg10, hpcg10, hqg10, hrung10⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcP2)))) g9 stg9 hpcg9 trivial hrung9
  obtain ⟨g11, stg11, hg11, hsg11, hpcg11, hqg11, hrung11⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcP2))))) g10 stg10 hpcg10 trivial hrung10
  obtain ⟨g12, stg12, hg12, hsg12, hpcg12, hqg12, hrung12⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1b g11 stg11 (by clear * - hpcg11; omega) trivial hrung11
  have hHorner :
      ((Goldilocks.ofNat (v % 256)).add
        (((Goldilocks.ofNat ((v / 256) % 256)).add
          ((Goldilocks.ofNat ((v / 65536) % 256)).mul (Goldilocks.ofNat 256))).mul
          (Goldilocks.ofNat 256))).mul (Goldilocks.ofNat 256) =
      Goldilocks.ofNat (256 * (v % 16777216)) := by
    simp only [gl_mul_ofNat_eq, gl_add_ofNat_eq]; congr 1; omega
  refine ⟨g12, stg12,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsg10 hsg11 hsg12; omega,
    by clear * - hpcg12; omega, ?_, hrung12⟩
  simp [hqg12, hqg11, hqg10, hqg9, hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, VmState.setReg, VmState.getReg, ext5GetLimb, hst16.1, hst16.2.1, hst16.2.2.1, hst16.2.2.2, packed, hHorner]

/-- Shared helper for `b2_pu32_commit_hi` (`14` instrs at `pcCommit`): writes `S13` into `BLK_W[widx]`,
increments `BLK_WORD_IDX` by 1, `BLK_TOTAL_BYTES` by 4, and returns to `retPc`! -/
private theorem exec_pu32_commit_hi {pcCommit retPc sp domId v biw : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hbiwRange : biw = 5 ∨ biw = 6 ∨ biw = 7)
    (hBiw : (bs.length - 128 * b2NumFull bs.length) % 8 = biw)
    (hWidxLt15 : (bs.length - 128 * b2NumFull bs.length) / 8 < 15)
    (hcode : CodeAt prog pcCommit emitPu32CommitHi)
    {mem0 : Nat → GoldilocksExt5}
    (hInv0 : B2StreamInv tape mem0 domId bs)
    (_hSP0 : mem0 Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp))
    (_hB2N0 : mem0 Ram.B2_NEXT_H = mem0 Ram.B2_NEXT_H) :
    ExecLeadsP prog pubIo memSize tape pcCommit retPc
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.B2_NEXT_H = mem0 Ram.B2_NEXT_H ∧
        st.mem Ram.BLK_TOTAL_BYTES = mem0 Ram.BLK_TOTAL_BYTES ∧
        st.mem Ram.BLK_IS_FIRST = mem0 Ram.BLK_IS_FIRST ∧
        st.mem Ram.BLK_DOM_OR_HPREV = mem0 Ram.BLK_DOM_OR_HPREV ∧
        st.mem Ram.BLK_WORD_IDX = mem0 Ram.BLK_WORD_IDX ∧
        (∀ w < 16, st.mem (Ram.BLK_W + w) = mem0 (Ram.BLK_W + w)) ∧
        st.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat (biw - 4)) ∧
        st.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (biw - 4))) ∧
        st.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat (v / 256 ^ (8 - biw))) ∧
        st.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem StdRam.S13 =
          ⟨(mem0 Ram.BLK_CUR_LO).c0,
           (mem0 Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (256 ^ (biw - 4) * (v % 256 ^ (8 - biw)))),
           Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) mem0 st.mem)
      (fun _ st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (mem0 Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) mem0 st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hB2N, hTot, hIsF, hDom, hWidx, hWs, hBiwS, hTmpS, hMulS, hLoS, hHiS, hS13, hFr⟩ hrun0
  have ⟨hcA, hcB⟩ := codeAt_split (show CodeAt prog pcCommit
      ([insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX] ++
       [insLoadMem StdRam.S13, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcode) (n := 9)
  have ⟨hcA4, hcA5⟩ := codeAt_split (show CodeAt prog pcCommit
      ([insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES] ++
       [insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX]) from hcA) (n := 4)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcA4) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hcA4)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcA4))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA4)))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_loadMem (codeAt_head hcA5) f4 st4 (by clear * - hpc4; omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcA5)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcA5))) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA5)))) f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨_, hq9⟩, hrun9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcA5))))) f8 st8 hpc8 trivial hrun8
  set widx := (bs.length - 128 * b2NumFull bs.length) / 8
  have hst9 : st9.r1 = Goldilocks.ofNat 0 ∧ st9.r2 = Goldilocks.ofNat widx ∧ st9.r3 = Goldilocks.ofNat retPc ∧
      st9.mem = memWrite (memWrite st0.mem Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))))
        Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))) := by
    simp only [hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.setReg, hr1, hr3, zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
      zero_add_p (a := Ram.BLK_WORD_IDX) (by decide),
      memWrite_ne (show Ram.BLK_WORD_IDX ≠ Ram.BLK_TOTAL_BYTES by decide),
      hTot, hInv0.2.2.1, hWidx, hInv0.2.2.2.2.2.1, widx]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_loadMem (codeAt_head hcB) f9 st9 (by clear * - hpc9; omega) trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcB)) f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcB))) f11 st11 hpc11 trivial hrun11
  obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨_, hq13⟩, hrun13⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB)))) f12 st12 hpc12 trivial hrun12
  have haddrW : ((Goldilocks.ofNat widx).add (Goldilocks.ofNat Ram.BLK_W)).toNat = Ram.BLK_W + widx := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega)]; omega
  set packed : GoldilocksExt5 :=
    ⟨(mem0 Ram.BLK_CUR_LO).c0,
     (mem0 Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (256 ^ (biw - 4) * (v % 256 ^ (8 - biw)))),
     Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hst13 : st13.r3 = Goldilocks.ofNat retPc ∧
      st13.mem = memWrite st9.mem (Ram.BLK_W + widx) packed := by
    simp [hq13, hq12, hq11, hq10, VmState.setReg, VmState.getReg, hst9.1, hst9.2.1, hst9.2.2.1, hst9.2.2.2,
      zero_add_p (a := StdRam.S13) (by decide),
      memWrite_ne (show StdRam.S13 ≠ Ram.BLK_WORD_IDX by decide),
      memWrite_ne (show StdRam.S13 ≠ Ram.BLK_TOTAL_BYTES by decide), hS13, haddrW, packed]
  obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB))))) f13 st13 hpc13 hst13.1 hrun13
  have hm14 : st14.mem = memWrite (memWrite (memWrite st0.mem
      Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))))
      Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))))
      (Ram.BLK_W + widx) packed := by rw [hq14, hst13.2, hst9.2.2.2]
  have hKeep : ∀ a, a ≠ Ram.BLK_W + widx → a ≠ Ram.BLK_WORD_IDX → a ≠ Ram.BLK_TOTAL_BYTES → st14.mem a = st0.mem a :=
    fun a h1 h2 h3 => by rw [hm14, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3]
  refine ⟨f14, st14,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14; omega,
    hpc14, ⟨?_, ?_, ?_, ?_⟩, hrun14⟩
  · rw [hKeep Ram.SP (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide), hSP]
  · rw [hKeep Ram.B2_NEXT_H (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide), hB2N]; omega
  · exact b2StreamInv_append_u32_biw567 hv hLen hbiwRange hInv0 hBiw hWidxLt15
      (by rw [hm14, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), memWrite_ne (by decide), memWrite_same])
      (by rw [hKeep Ram.BLK_IS_FIRST (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by decide) (by decide), hIsF])
      (by rw [hKeep Ram.BLK_DOM_OR_HPREV (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide), hDom])
      (by rw [hm14, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega), memWrite_same])
      (by rw [hKeep Ram.BLK_BYTE_IN_WORD (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by decide) (by decide), hBiwS])
      (by rw [hKeep Ram.BLK_TMP (by unfold Ram.BLK_W Ram.BLK_TMP; omega) (by decide) (by decide), hTmpS])
      (by rw [hKeep Ram.BLK_BYTE_MUL (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega) (by decide) (by decide), hMulS])
      (by rw [hKeep Ram.BLK_CUR_LO (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega) (by decide) (by decide), hLoS])
      (by rw [hKeep Ram.BLK_CUR_HI (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega) (by decide) (by decide), hHiS])
      (fun w hw => by
        split
        · rename_i hweq; rw [hweq, hm14, memWrite_same]
        · rename_i hweq
          rw [hKeep (Ram.BLK_W + w) (by omega) (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega)
            (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), hWs w hw])
  · intro a ha
    have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
    rw [hKeep a (fun h => h1 (by simp [B2StreamFootprint, h]; omega))
      (fun h => h1 (by simp [B2StreamFootprint, h]))
      (fun h => h1 (by simp [B2StreamFootprint, h])), hFr a ha]

/-- Helper for `b2_pu32_unaligned` (`69` instrs at `pcUnal`): unpacks `ARG0 = v < 2^32` into 4 bytes
and calls `sub_b2_push_byte` 4 times, returning cleanly to `retPc`! -/
private theorem exec_pu32_unaligned {pcUnal pushBytePc flushPc zeroPc feed8Pc feed5Pc retPc sp domId v : Nat}
    {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hpcOrd : pcUnal + 69 < Goldilocks.order) (hpbOrd : pushBytePc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hcode : CodeAt prog pcUnal (emitPu32Unaligned pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pcUnal retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg, hhOrd, hInv⟩ hrun0
  have hlen := emitPu32Unaligned_length pushBytePc
  unfold emitPu32Unaligned at hcode hlen
  have hSR1 : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p5, hcPop, l5⟩ := codeAt_peel_r hcode hlen (nx := 59) (ny := 10) emitPopRaAndRet_len
  have ⟨p4, hcPush4, l4⟩ := codeAt_peel_r p5 l5 (nx := 31) (ny := 28) (emitPushS12FourBytes_length _)
  have ⟨p3, hcSt12, l3⟩ := codeAt_peel_r p4 l4 (nx := 30) (ny := 1) rfl
  have ⟨p2, hcSR1b, l2⟩ := codeAt_peel_r p3 l3 (nx := 28) (ny := 2) hSR1
  have ⟨p1, hcSp12, l1⟩ := codeAt_peel_r p2 l2 (nx := 16) (ny := 12) rfl
  have ⟨hcPushRa, hcSR1a, _⟩ := codeAt_peel_r p1 l1 (nx := 14) (ny := 2) hSR1
  clear hcode hlen p5 l5 p4 l4 p3 l3 p2 l2 p1 l1 hSR1
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hrun0'⟩ :=
    exec_emitPushRa_at (pc := pcUnal) (sp := sp) (retPc := retPc) hspLo (by omega) hcPushRa fuel st0 hpc ⟨hr3, hSP⟩ hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1a f0 sta0 hpc0 trivial hrun0'
  have ⟨hcS6a, hcS6b⟩ := codeAt_split (show CodeAt prog (pcUnal + 16)
      ([insLoadMem Ram.ARG0, insSplitU64 splitModeByte, insExt5FromR0,
        insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0] ++
       [insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
        insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0]) from hcSp12) (n := 6)
  obtain ⟨fa1, stb1, hfa1, hsb1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcS6a) f1 sta1 hpc1 trivial hrun1
  obtain ⟨fa2, stb2, hfa2, hsb2, hpca2, hqa2, hruna2⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcS6a)) fa1 stb1 hpca1 trivial hruna1
  obtain ⟨fa3, stb3, hfa3, hsb3, hpca3, hqa3, hruna3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcS6a))) fa2 stb2 hpca2 trivial hruna2
  obtain ⟨fa4, stb4, hfa4, hsb4, hpca4, hqa4, hruna4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcS6a)))) fa3 stb3 hpca3 trivial hruna3
  obtain ⟨fa5, stb5, hfa5, hsb5, hpca5, hqa5, hruna5⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcS6a))))) fa4 stb4 hpca4 trivial hruna4
  have hSta1 : sta1.r1 = Goldilocks.ofNat 0 ∧ sta1.mem = sta0.mem := by
    simp only [hq1, VmState.setReg, and_self]
  have hArg1 : sta1.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) := by
    rw [hSta1.2, hq0,
      memWrite_ne (show Ram.ARG0 ≠ sp by clear * - hspLo hspHi; unfold Ram.ARG0 Ram.CALL_STACK_BASE at *; omega),
      memWrite_ne (by decide), hArg]
  have hstb5 : stb5.r0 = Goldilocks.ofNat ((v / 256) % 256) ∧ stb5.r1 = Goldilocks.ofNat (v / 65536) ∧
      stb5.e = GoldilocksExt5.embed (Goldilocks.ofNat (v % 256)) ∧ stb5.mem = sta1.mem := by
    simp [hqa5, hqa4, hqa3, hqa2, hqa1, VmState.getReg, hSta1.1, zero_add_p (a := Ram.ARG0) (by decide), hArg1, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order),
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order),
      Nat.div_div_eq_div_mul]
  obtain ⟨fa6, stb6, hfa6, hsb6, hpca6, hqa6, hruna6⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcS6a))))))
      fa5 stb5 hpca5 (by show stb5.e.c4 = Goldilocks.zero; rw [hstb5.2.2.1]; rfl) hruna5
  obtain ⟨fa7, stb7, hfa7, hsb7, hpca7, hqa7, hruna7⟩ := exec_movToR0 1 (by decide) (codeAt_head hcS6b) fa6 stb6 (by clear * - hpca6; omega) trivial hruna6
  obtain ⟨fa8, stb8, hfa8, hsb8, hpca8, hqa8, hruna8⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcS6b)) fa7 stb7 hpca7 trivial hruna7
  have hstb8 : stb8.r0 = Goldilocks.ofNat ((v / 65536) % 256) ∧ stb8.r1 = Goldilocks.ofNat (v / 16777216) ∧
      stb8.e = ⟨Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      stb8.mem = sta1.mem := by
    rw [hqa8, hqa7, hqa6]
    simp [VmState.getReg, hstb5.1, hstb5.2.1, hstb5.2.2.1, hstb5.2.2.2, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order),
      Nat.div_div_eq_div_mul]
  obtain ⟨fa9, stb9, hfa9, hsb9, hpca9, hqa9, hruna9⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcS6b))) fa8 stb8 hpca8 (by show stb8.e.c4 = Goldilocks.zero; rw [hstb8.2.2.1]) hruna8
  obtain ⟨fa10, stb10, hfa10, hsb10, hpca10, hqa10, hruna10⟩ :=
    exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcS6b)))) fa9 stb9 hpca9 trivial hruna9
  obtain ⟨fa11, stb11, hfa11, hsb11, hpca11, hqa11, hruna11⟩ :=
    exec_splitU64_byte (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcS6b))))) fa10 stb10 hpca10 trivial hruna10
  have hstb11 : stb11.r0 = Goldilocks.ofNat ((v / 16777216) % 256) ∧
      stb11.e = ⟨Goldilocks.ofNat ((v / 65536) % 256), Goldilocks.ofNat ((v / 256) % 256),
        Goldilocks.ofNat (v % 256), Goldilocks.zero, Goldilocks.zero⟩ ∧
      stb11.mem = sta1.mem := by
    rw [hqa11, hqa10, hqa9]
    simp [VmState.getReg, hstb8.1, hstb8.2.1, hstb8.2.2.1, hstb8.2.2.2,
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order)]
  obtain ⟨fa12, stb12, hfa12, hsb12, hpca12, hqa12, hruna12⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcS6b))))))
      fa11 stb11 hpca11 (by show stb11.e.c4 = Goldilocks.zero; rw [hstb11.2.1]) hruna11
  obtain ⟨fa13, stb13, hfa13, hsb13, hpca13, hqa13, hruna13⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1b fa12 stb12 (by clear * - hpca12; omega) trivial hruna12
  obtain ⟨fa14, stb14, hfa14, hsb14, hpca14, ⟨_, hqa14⟩, hruna14⟩ := exec_storeMem (codeAt_head hcSt12) fa13 stb13 hpca13 trivial hruna13
  have hm14 : stb14.mem = memWrite (memWrite (memWrite st0.mem
      Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
      sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
      StdRam.S12 ⟨Goldilocks.ofNat ((v / 16777216) % 256), Goldilocks.ofNat ((v / 65536) % 256),
        Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero⟩ := by
    rw [hqa14, hqa13, hqa12]; simp [VmState.setReg, hstb11.1, hstb11.2.1, hstb11.2.2, hq1, hq0,
      zero_add_p (a := StdRam.S12) (by decide)]
  have hInv14 : B2StreamInv tape stb14.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by
      rw [hm14,
          memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) ha),
          memWrite_ne (fun h => b2Stream_not_b2Push_sp hspLo (by omega) a h ha),
          memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha)]) hInv
  obtain ⟨fP, stP, hfP, hsP, hpcP, ⟨hSPP, hBP, hInvP, hFrP⟩, hrunP⟩ :=
    exec_emitPushS12FourBytes (pc := pcUnal + 31) (pushBytePc := pushBytePc) (flushPc := flushPc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (sp := sp + 1) (domId := domId) (v := v) (bs := bs)
      (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord (by omega) (by omega) hv hLen hcPush4 hPB hFlush hZero hFeed8 hFeed5
      fa14 stb14 hpca14
      ⟨by rw [hm14, memWrite_ne (by decide), memWrite_ne (show Ram.SP ≠ sp by clear * - hspLo hspHi; dsimp only [Ram.SP, Ram.CALL_STACK_BASE] at *; omega), memWrite_same],
       by rw [hm14, memWrite_same],
       by rw [hm14, memWrite_ne (by decide), memWrite_ne (show Ram.B2_NEXT_H ≠ sp by clear * - hspLo hspHi; dsimp only [Ram.B2_NEXT_H, Ram.CALL_STACK_BASE] at *; omega), memWrite_ne (by decide)]; exact hhOrd,
       hInv14⟩ hruna14
  have hSpNotPB : ¬ B2PushByteFootprint (sp + 1) sp := by
    intro h; rcases h with h | h | h | ⟨h1, _⟩ | h
    · exact b2Stream_not_b2Push_sp hspLo (by omega) sp rfl h
    · unfold Ram.ARG0 Ram.CALL_STACK_BASE at *; omega
    · unfold Ram.SP Ram.CALL_STACK_BASE at *; omega
    · omega
    · unfold StdRam.S15 Ram.CALL_STACK_BASE at *; omega
  have hRetAtSp : (stP.mem sp).c0 = Goldilocks.ofNat retPc := by
    rw [hFrP sp hSpNotPB, hm14, memWrite_ne (show sp ≠ StdRam.S12 by clear * - hspLo hspHi; dsimp only [StdRam.S12, Ram.CALL_STACK_BASE] at *; omega), memWrite_same]; rfl
  obtain ⟨fE, stE, hfE, hsE, hpcE, hqE, hrunE⟩ :=
    exec_emitPopRaAndRet_at (pc := pcUnal + 59) (sp := sp) (retPc := retPc) hspLo (by omega) hret hcPop
      fP stP hpcP ⟨hSPP, hRetAtSp⟩ hrunP
  have hmE : stE.mem = memWrite stP.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) := by rw [hqE]
  refine ⟨fE, stE,
    by clear * - hf0 hf1 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfa10 hfa11 hfa12 hfa13 hfa14 hfP hfE; omega,
    by clear * - hs0 hs1 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsb10 hsb11 hsb12 hsb13 hsb14 hsP hsE; omega,
    hpcE, ⟨by rw [hmE, memWrite_same], ?_, ?_, ?_⟩, hrunE⟩
  · rw [hmE, memWrite_ne (by decide)]
    rw [hm14, memWrite_ne (by decide), memWrite_ne (show Ram.B2_NEXT_H ≠ sp by clear * - hspLo hspHi; dsimp only [Ram.B2_NEXT_H, Ram.CALL_STACK_BASE] at *; omega), memWrite_ne (by decide)] at hBP
    exact hBP
  · exact b2StreamInv_congr_mem (fun a ha => by rw [hmE, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha)]) hInvP
  · intro a ha
    have hnaPB : ¬ B2PushByteFootprint (sp + 1) a := fun h => ha (Or.inl (b2PushByteFootprint_mono (by omega) h))
    rw [hmE, memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inl h))))), hFrP a hnaPB, hm14,
        memWrite_ne (fun h => ha (Or.inr (Or.inl h))),
        memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))),
        memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inl h)))))]

/-- Helper for `b2_pu32_biw0` (`19` instrs at `pc + 28`): handles `biw = 0`, delegating `widx = 16` to `pc + 354` (`unaligned`). -/
private theorem exec_pu32_biw0 {pc pushBytePc flushPc zeroPc feed8Pc feed5Pc retPc sp domId v : Nat}
    {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hpcOrd : pc + 423 < Goldilocks.order) (hpbOrd : pushBytePc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hBiw0 : (bs.length - 128 * b2NumFull bs.length) % 8 = 0)
    (hcBiw0 : CodeAt prog (pc + 28) (emitPu32Biw0 pc))
    (hcUnal : CodeAt prog (pc + 354) (emitPu32Unaligned pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape (pc + 28) retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hhOrd, hInv⟩ hrun0
  have ⟨hc4, hc15⟩ := codeAt_split (show CodeAt prog (pc + 28)
      ([insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insMoviNat 16, insBeq 2 (pc + 354)] ++
       [insLoadMem Ram.ARG0, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hcBiw0) (n := 4)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hc4) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc4)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_moviNat 16 (codeAt_head (codeAt_tail (codeAt_tail hc4))) f2 st2 hpc2 trivial hrun2
  set widx := (bs.length - 128 * b2NumFull bs.length) / 8
  have hst3 : st3.r0 = Goldilocks.ofNat 16 ∧ st3.r1 = Goldilocks.ofNat 0 ∧ st3.r2 = Goldilocks.ofNat widx ∧
      st3.r3 = Goldilocks.ofNat retPc ∧ st3.mem = st0.mem := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg, hr1, hr3, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide),
      hInv.2.2.2.2.2.1, GoldilocksExt5.embed]; rfl
  obtain ⟨f4, st4, hf4, hs4, hrun4, hbr⟩ :=
    exec_beq_split (rs := 2) (target := pc + 354) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4)))) hpc3 hrun3
  rcases hbr with ⟨_, hst4⟩ | ⟨hne16, hst4⟩
  · -- `widx = 16`: jump directly to `b2_pu32_unaligned` (`pc + 354`)!
    obtain ⟨fU, stU, hfU, hsU, hpcU, ⟨hSPU, hBU, hInvU, hFrU⟩, hrunU⟩ :=
      exec_pu32_unaligned hv hLen hret (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi
        hcUnal hPB hFlush hZero hFeed8 hFeed5 f4 st4 (by rw [hst4])
        ⟨by rw [hst4, hst3.2.2.2.1], by rw [hst4, hst3.2.2.2.2, hSP], by rw [hst4, hst3.2.2.2.2, hArg],
         by rw [hst4, hst3.2.2.2.2]; exact hhOrd, by rw [hst4, hst3.2.2.2.2]; exact hInv⟩ hrun4
    refine ⟨fU, stU, by clear * - hf1 hf2 hf3 hf4 hfU; omega, by clear * - hs1 hs2 hs3 hs4 hsU; omega,
      hpcU, ⟨hSPU, by rw [hst4, hst3.2.2.2.2] at hBU; exact hBU, hInvU,
        fun a ha => by rw [hFrU a ha, hst4, hst3.2.2.2.2]⟩, hrunU⟩
  · -- `widx < 16`: fast leaf update (`15` instrs)!
    simp only [VmState.getReg, hst3.1, hst3.2.2.1] at hne16
    have hwLt : widx < 16 := by
      have hle : bs.length - 128 * b2NumFull bs.length ≤ 128 := by unfold b2NumFull; split <;> omega
      by_contra hge
      have h16 : widx = 16 := by omega
      exact hne16 (by rw [h16])
    have ⟨hc7, hc8⟩ := codeAt_split (show CodeAt prog (pc + 28 + 4)
        ([insLoadMem Ram.ARG0, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
          insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insMoviNat 1] ++
         [insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP,
          insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
          insRet]) from hc15) (n := 7)
    obtain ⟨g1, stg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hc7) f4 st4 (by rw [hst4]) trivial hrun4
    obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc7)) g1 stg1 hpcg1 trivial hrung1
    obtain ⟨g3, stg3, hg3, hsg3, hpcg3, ⟨_, hqg3⟩, hrung3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc7))) g2 stg2 hpcg2 trivial hrung2
    obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_moviNat 4 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc7)))) g3 stg3 hpcg3 trivial hrung3
    obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))) g4 stg4 hpcg4 trivial hrung4
    obtain ⟨g6, stg6, hg6, hsg6, hpcg6, ⟨_, hqg6⟩, hrung6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7)))))) g5 stg5 hpcg5 trivial hrung5
    obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))))) g6 stg6 hpcg6 trivial hrung6
    obtain ⟨g8, stg8, hg8, hsg8, hpcg8, hqg8, hrung8⟩ := exec_ext5FromR0 (codeAt_head hc8) g7 stg7 (by clear * - hpcg7; omega) trivial hrung7
    obtain ⟨g9, stg9, hg9, hsg9, hpcg9, ⟨_, hqg9⟩, hrung9⟩ := exec_storeMem (codeAt_head (codeAt_tail hc8)) g8 stg8 hpcg8 trivial hrung8
    obtain ⟨g10, stg10, hg10, hsg10, hpcg10, ⟨_, hqg10⟩, hrung10⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc8))) g9 stg9 hpcg9 trivial hrung9
    obtain ⟨g11, stg11, hg11, hsg11, hpcg11, ⟨_, hqg11⟩, hrung11⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) g10 stg10 hpcg10 trivial hrung10
    obtain ⟨g12, stg12, hg12, hsg12, hpcg12, hqg12, hrung12⟩ := exec_addi 4 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8))))) g11 stg11 hpcg11 trivial hrung11
    obtain ⟨g13, stg13, hg13, hsg13, hpcg13, hqg13, hrung13⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))))) g12 stg12 hpcg12 trivial hrung12
    obtain ⟨g14, stg14, hg14, hsg14, hpcg14, ⟨_, hqg14⟩, hrung14⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8))))))) g13 stg13 hpcg13 trivial hrung13
    have hstg14 : stg14.r3 = Goldilocks.ofNat retPc ∧
        stg14.mem = memWrite (memWrite (memWrite (memWrite (memWrite st0.mem
          Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat v)))
          Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 4)))
          Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
          Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
          Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))) := by
      simp only [hqg14, hqg13, hqg12, hqg11, hqg10, hqg9, hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, hst4,
        hst3.2.1, hst3.2.2.2.1, hst3.2.2.2.2,
        zero_add_p (a := Ram.ARG0) (by decide), zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
        zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide), zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide),
        zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
        memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_TMP by decide),
        memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_MUL by decide),
        memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_IN_WORD by decide),
        memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_CUR_LO by decide),
        hArg, hInv.2.2.1]
      simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
    obtain ⟨g15, stg15, hg15, hsg15, hpcg15, hqg15, hrung15⟩ :=
      exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))))))) g14 stg14 hpcg14 hstg14.1 hrung14
    have hm15 : stg15.mem = stg14.mem := by rw [hqg15]
    have hKeep : ∀ a, a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_TMP → a ≠ Ram.BLK_BYTE_MUL →
        a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_CUR_LO → stg15.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 => by
      rw [hm15, hstg14.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4, memWrite_ne h5]
    have hCur0 := hInv.2.2.2.2.2.2.2.2.2.2.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hwLt)] at hCur0
    have hHi0 : st0.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) := by
      rw [hCur0.2, blockWord_bytesBlock _ _ _ hwLt,
        word64_zero_of_ge (by have : 128 * b2NumFull bs.length ≤ bs.length := by unfold b2NumFull; split <;> omega
                              omega)]; rfl
    refine ⟨g15, stg15,
      by clear * - hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12 hg13 hg14 hg15; omega,
      by clear * - hs1 hs2 hs3 hs4 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsg10 hsg11 hsg12 hsg13 hsg14 hsg15; omega,
      hpcg15, ⟨by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
        by rw [hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
        b2StreamInv_append_u32_biw0 hv hLen hInv hBiw0 hwLt
          (by rw [hm15, hstg14.2, memWrite_same])
          (hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide))
          (hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide))
          (hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide))
          (by rw [hm15, hstg14.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
          (by rw [hm15, hstg14.2, memWrite_ne (by decide), memWrite_same])
          (by rw [hm15, hstg14.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
          (by rw [hm15, hstg14.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
          (by rw [hKeep Ram.BLK_CUR_HI (by decide) (by decide) (by decide) (by decide) (by decide), hHi0])
          (fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
            (by unfold Ram.BLK_W Ram.BLK_TMP; omega) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
            (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)),
        fun a ha => by
          have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
          exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
            (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
            (fun h => h1 (by simp [B2StreamFootprint, h]))⟩, hrung15⟩

/-- Helper for `b2_pu32_biw1` (`53` instrs at `pcBiw1`). -/
private theorem exec_pu32_biw1 {pcBiw1 retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hBiw1 : (bs.length - 128 * b2NumFull bs.length) % 8 = 1)
    (hcode : CodeAt prog pcBiw1 emitPu32Biw1) :
    ExecLeadsP prog pubIo memSize tape pcBiw1 retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have hlen := emitPu32Biw1_length
  unfold emitPu32Biw1 at hcode hlen
  have ⟨hcSp, hcRest, _⟩ := codeAt_peel_r hcode hlen (nx := 31) (ny := 22) rfl
  obtain ⟨f0, sta0, hf0, hs0, hpc0, ⟨hR1, hR2, hR3, hM0⟩, hrun0'⟩ :=
    exec_pu32_split1 hv hcSp fuel st0 hpc ⟨hr1, hr3, hArg⟩ hrun0
  have ⟨hc8, hc14⟩ := codeAt_split (show CodeAt prog (pcBiw1 + 31)
      ([insLoadMem Ram.BLK_CUR_LO, insAddR 2, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insLoadMem StdRam.S14, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI] ++
       [insMoviNat 5, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
        insMoviNat 256, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hcRest) (n := 8)
  have ⟨hc9, hc5⟩ := codeAt_split (show CodeAt prog (pcBiw1 + 31 + 8)
      ([insMoviNat 5, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
        insMoviNat 256, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hc14) (n := 9)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hc8) f0 sta0 hpc0 trivial hrun0'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hc8)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) f3 st3 hpc3 trivial hrun3
  have hc8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_loadMem (codeAt_head hc8b) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail hc8b)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8b))) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨_, hq8⟩, hrun8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8b)))) f7 st7 hpc7 trivial hrun7
  have hst8 : st8.r1 = Goldilocks.ofNat 0 ∧ st8.r3 = Goldilocks.ofNat retPc ∧
      st8.mem = memWrite (memWrite sta0.mem
        Ram.BLK_CUR_LO (GoldilocksExt5.embed ((st0.mem Ram.BLK_CUR_LO).c0.add (Goldilocks.ofNat (256 * (v % 16777216))))))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat (v / 16777216))) := by
    have hLo0 : sta0.mem Ram.BLK_CUR_LO = st0.mem Ram.BLK_CUR_LO := by rw [hM0, memWrite_ne (by decide)]
    have hS14 : (sta0.mem StdRam.S14).c1 = Goldilocks.ofNat (v / 16777216) := by rw [hM0, memWrite_same]
    simp [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.getReg, ext5GetLimb, hR1, hR2, hR3,
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := StdRam.S14) (by decide),
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_CUR_LO by decide), hLo0, hS14]
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_moviNat 5 (codeAt_head hc9) f8 st8 (by clear * - hpc8; omega) trivial hrun8
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc9)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, ⟨_, hqg3⟩, hrung3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc9))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc9)))) g3 stg3 hpcg3 trivial hrung3
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, ⟨_, hqg6⟩, hrung6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_moviNat 256 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))) g6 stg6 hpcg6 trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, hqg8, hrung8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))))) g7 stg7 hpcg7 trivial hrung7
  obtain ⟨g9, stg9, hg9, hsg9, hpcg9, ⟨_, hqg9⟩, hrung9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))))) g8 stg8 hpcg8 trivial hrung8
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, ⟨_, hqk1⟩, hrunk1⟩ := exec_loadMem (codeAt_head hc5) g9 stg9 (by clear * - hpcg9; omega) trivial hrung9
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hc5)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, hqk3, hrunk3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc5))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, ⟨_, hqk4⟩, hrunk4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc5)))) k3 stk3 hpck3 trivial hrunk3
  have hstk4 : stk4.r3 = Goldilocks.ofNat retPc ∧
      stk4.mem = memWrite (memWrite (memWrite (memWrite st8.mem
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 5)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 256)))
        Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))) := by
    have hTot8 : st8.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
      rw [hst8.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hM0, memWrite_ne (by decide), hInv.2.2.1]
    simp only [hqk4, hqk3, hqk2, hqk1, hqg9, hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1,
      hst8.1, hst8.2.1, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide),
      zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_MUL by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_TMP by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_IN_WORD by decide), hTot8]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, hqk5, hrunk5⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc5))))) k4 stk4 hpck4 hstk4.1 hrunk4
  have hm5 : stk5.mem = stk4.mem := by rw [hqk5]
  have hKeep : ∀ a, a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_TMP →
      a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO → a ≠ StdRam.S14 →
      stk5.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    rw [hm5, hstk4.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4,
        hst8.2.2, memWrite_ne h5, memWrite_ne h6, hM0, memWrite_ne h7]
  refine ⟨k5, stk5,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hk1 hk2 hk3 hk4 hk5; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsg9 hsk1 hsk2 hsk3 hsk4 hsk5; omega,
    hpck5, ⟨by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
      by rw [hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
      b2StreamInv_append_u32_biw123 (biw := 1) hv hLen (Or.inl rfl) hInv hBiw1
        (by rw [hm5, hstk4.2, memWrite_same])
        (hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by rw [hm5, hstk4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hm5, hstk4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hm5, hstk4.2, memWrite_ne (by decide), memWrite_same]; rfl)
        (by rw [hm5, hstk4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hst8.2.2, memWrite_ne (by decide), memWrite_same]; rfl)
        (by rw [hm5, hstk4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hst8.2.2, memWrite_same]; rfl)
        (fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
          (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
          (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega)
          (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega) (by unfold Ram.BLK_W StdRam.S14; omega)),
      fun a ha => by
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
        exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h]))⟩, hrunk5⟩

/-- Helper for `b2_pu32_biw2` (`45` instrs at `pcBiw2`). -/
private theorem exec_pu32_biw2 {pcBiw2 retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hBiw2 : (bs.length - 128 * b2NumFull bs.length) % 8 = 2)
    (hcode : CodeAt prog pcBiw2 emitPu32Biw2) :
    ExecLeadsP prog pubIo memSize tape pcBiw2 retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have hlen := emitPu32Biw2_length
  unfold emitPu32Biw2 at hcode hlen
  have hSR : ∀ x, (emitSetReg 1 x).length = 2 := fun _ => emitSetReg_ne0_len (by decide)
  have ⟨p5, hcRest, l5⟩ := codeAt_peel_r hcode hlen (nx := 23) (ny := 22) rfl
  have ⟨p4, hcSR1c, l4⟩ := codeAt_peel_r p5 l5 (nx := 21) (ny := 2) (hSR 0)
  have ⟨p3, hcMul7, l3⟩ := codeAt_peel_r p4 l4 (nx := 14) (ny := 7) rfl
  have ⟨p2, hcSR1b, l2⟩ := codeAt_peel_r p3 l3 (nx := 12) (ny := 2) (hSR 256)
  have ⟨p1, hcSt2, l1⟩ := codeAt_peel_r p2 l2 (nx := 10) (ny := 2) rfl
  have ⟨hcSp8, hcSR1a, _⟩ := codeAt_peel_r p1 l1 (nx := 8) (ny := 2) (hSR 0)
  clear hcode hlen p5 l5 p4 l4 p3 l3 p2 l2 p1 l1 hSR
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcSp8) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcSp8)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSp8))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSp8)))) f3 st3 hpc3 trivial hrun3
  have hcSp8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSp8)))
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_splitU64_byte (codeAt_head hcSp8b) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcSp8b)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSp8b))) f6 st6 hpc6 trivial hrun6
  have hst7 : st7.r0 = Goldilocks.ofNat (v / 65536) ∧ st7.r2 = Goldilocks.ofNat (v % 256) ∧
      st7.r3 = Goldilocks.ofNat retPc ∧ st7.e = GoldilocksExt5.embed (Goldilocks.ofNat ((v / 256) % 256)) ∧ st7.mem = st0.mem := by
    simp [hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.getReg, VmState.setReg, hr1, hr3, zero_add_p (a := Ram.ARG0) (by decide), hArg, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order),
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order),
      Nat.div_div_eq_div_mul]
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSp8b)))) f7 st7 hpc7 (by show st7.e.c4 = Goldilocks.zero; rw [hst7.2.2.2.1]; rfl) hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1a f8 st8 (by clear * - hpc8; omega) trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_storeMem (codeAt_head hcSt2) f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail hcSt2)) f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 256) (by decide) (by decide) hcSR1b f11 st11 (by clear * - hpc11; omega) trivial hrun11
  set packed : GoldilocksExt5 := ⟨Goldilocks.ofNat (v / 65536), Goldilocks.ofNat ((v / 256) % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hst12 : st12.r1 = Goldilocks.ofNat 256 ∧ st12.r2 = Goldilocks.ofNat (v % 256) ∧ st12.r3 = Goldilocks.ofNat retPc ∧
      st12.e = packed ∧ st12.mem = memWrite st0.mem StdRam.S14 packed := by
    simp [hq12, hq11, hq10, hq9, hq8, VmState.setReg, hst7.1, hst7.2.1, hst7.2.2.1, hst7.2.2.2.1, hst7.2.2.2.2,
      GoldilocksExt5.embed, zero_add_p (a := StdRam.S14) (by decide), packed]
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head hcMul7) f12 st12 hpc12 trivial hrun12
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_mulR 1 (by decide) (codeAt_head (codeAt_tail hcMul7)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcMul7))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMul7)))) g3 stg3 hpcg3 trivial hrung3
  have hcMul7b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMul7)))
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_moviNat 65536 (codeAt_head hcMul7b) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail hcMul7b)) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcMul7b))) g6 stg6 hpcg6 trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, hqg8, hrung8⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1c g7 stg7 (by clear * - hpcg7; omega) trivial hrung7
  have hstG8 : stg8.r1 = Goldilocks.ofNat 0 ∧ stg8.r2 = Goldilocks.ofNat (65536 * (v % 65536)) ∧
      stg8.r3 = Goldilocks.ofNat retPc ∧ stg8.mem = memWrite st0.mem StdRam.S14 packed := by
    have hEq65 : (Goldilocks.ofNat 65536).mul (((Goldilocks.ofNat ((v / 256) % 256)).mul (Goldilocks.ofNat 256)).add (Goldilocks.ofNat (v % 256))) =
        Goldilocks.ofNat (65536 * (v % 65536)) := by simp only [gl_mul_ofNat_eq, gl_add_ofNat_eq]; congr 1; omega
    simp [hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, VmState.setReg, VmState.getReg, ext5GetLimb, hst12.1, hst12.2.1, hst12.2.2.1, hst12.2.2.2.1, hst12.2.2.2.2, packed, hEq65]
  have ⟨hc8, hc14⟩ := codeAt_split (show CodeAt prog (pcBiw2 + 23)
      ([insLoadMem Ram.BLK_CUR_LO, insAddR 2, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insLoadMem StdRam.S14, insExt5GetLimb 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI] ++
       [insMoviNat 6, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
        insMoviNat 65536, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hcRest) (n := 8)
  have ⟨hc9, hc5⟩ := codeAt_split (show CodeAt prog (pcBiw2 + 23 + 8)
      ([insMoviNat 6, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
        insMoviNat 65536, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hc14) (n := 9)
  obtain ⟨j1, stj1, hj1, hsj1, hpcj1, ⟨_, hqj1⟩, hrunj1⟩ := exec_loadMem (codeAt_head hc8) g8 stg8 hpcg8 trivial hrung8
  obtain ⟨j2, stj2, hj2, hsj2, hpcj2, hqj2, hrunj2⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hc8)) j1 stj1 hpcj1 trivial hrunj1
  obtain ⟨j3, stj3, hj3, hsj3, hpcj3, hqj3, hrunj3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8))) j2 stj2 hpcj2 trivial hrunj2
  obtain ⟨j4, stj4, hj4, hsj4, hpcj4, ⟨_, hqj4⟩, hrunj4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) j3 stj3 hpcj3 trivial hrunj3
  have hc8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))
  obtain ⟨j5, stj5, hj5, hsj5, hpcj5, ⟨_, hqj5⟩, hrunj5⟩ := exec_loadMem (codeAt_head hc8b) j4 stj4 hpcj4 trivial hrunj4
  obtain ⟨j6, stj6, hj6, hsj6, hpcj6, hqj6, hrunj6⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head (codeAt_tail hc8b)) j5 stj5 hpcj5 trivial hrunj5
  obtain ⟨j7, stj7, hj7, hsj7, hpcj7, hqj7, hrunj7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8b))) j6 stj6 hpcj6 trivial hrunj6
  obtain ⟨j8, stj8, hj8, hsj8, hpcj8, ⟨_, hqj8⟩, hrunj8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8b)))) j7 stj7 hpcj7 trivial hrunj7
  have hstj8 : stj8.r1 = Goldilocks.ofNat 0 ∧ stj8.r3 = Goldilocks.ofNat retPc ∧
      stj8.mem = memWrite (memWrite stg8.mem
        Ram.BLK_CUR_LO (GoldilocksExt5.embed ((st0.mem Ram.BLK_CUR_LO).c0.add (Goldilocks.ofNat (65536 * (v % 65536))))))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat (v / 65536))) := by
    have hLo0 : stg8.mem Ram.BLK_CUR_LO = st0.mem Ram.BLK_CUR_LO := by rw [hstG8.2.2.2, memWrite_ne (by decide)]
    have hS14 : (stg8.mem StdRam.S14).c0 = Goldilocks.ofNat (v / 65536) := by rw [hstG8.2.2.2, memWrite_same]
    simp [hqj8, hqj7, hqj6, hqj5, hqj4, hqj3, hqj2, hqj1, VmState.getReg, ext5GetLimb, hstG8.1, hstG8.2.1, hstG8.2.2.1,
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := StdRam.S14) (by decide),
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_CUR_LO by decide), hLo0, hS14]
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, hqk1, hrunk1⟩ := exec_moviNat 6 (codeAt_head hc9) j8 stj8 (by clear * - hpcj8; omega) trivial hrunj8
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc9)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, ⟨_, hqk3⟩, hrunk3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc9))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, hqk4, hrunk4⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc9)))) k3 stk3 hpck3 trivial hrunk3
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, hqk5, hrunk5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))) k4 stk4 hpck4 trivial hrunk4
  obtain ⟨k6, stk6, hk6, hsk6, hpck6, ⟨_, hqk6⟩, hrunk6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))) k5 stk5 hpck5 trivial hrunk5
  obtain ⟨k7, stk7, hk7, hsk7, hpck7, hqk7, hrunk7⟩ := exec_moviNat 65536 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))) k6 stk6 hpck6 trivial hrunk6
  obtain ⟨k8, stk8, hk8, hsk8, hpck8, hqk8, hrunk8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))))) k7 stk7 hpck7 trivial hrunk7
  obtain ⟨k9, stk9, hk9, hsk9, hpck9, ⟨_, hqk9⟩, hrunk9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))))) k8 stk8 hpck8 trivial hrunk8
  obtain ⟨m1, stm1, hm1, hsm1, hpcm1, ⟨_, hqm1⟩, hrunm1⟩ := exec_loadMem (codeAt_head hc5) k9 stk9 (by clear * - hpck9; omega) trivial hrunk9
  obtain ⟨m2, stm2, hm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hc5)) m1 stm1 hpcm1 trivial hrunm1
  obtain ⟨m3, stm3, hm3, hsm3, hpcm3, hqm3, hrunm3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc5))) m2 stm2 hpcm2 trivial hrunm2
  obtain ⟨m4, stm4, hm4, hsm4, hpcm4, ⟨_, hqm4⟩, hrunm4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc5)))) m3 stm3 hpcm3 trivial hrunm3
  have hstm4 : stm4.r3 = Goldilocks.ofNat retPc ∧
      stm4.mem = memWrite (memWrite (memWrite (memWrite stj8.mem
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 6)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 65536)))
        Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))) := by
    have hTot8 : stj8.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
      rw [hstj8.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hstG8.2.2.2, memWrite_ne (by decide), hInv.2.2.1]
    simp only [hqm4, hqm3, hqm2, hqm1, hqk9, hqk8, hqk7, hqk6, hqk5, hqk4, hqk3, hqk2, hqk1,
      hstj8.1, hstj8.2.1, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide),
      zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_MUL by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_TMP by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_IN_WORD by decide), hTot8]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
  obtain ⟨m5, stm5, hm5, hsm5, hpcm5, hqm5, hrunm5⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc5))))) m4 stm4 hpcm4 hstm4.1 hrunm4
  have hm5Eq : stm5.mem = stm4.mem := by rw [hqm5]
  have hKeep : ∀ a, a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_TMP →
      a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO → a ≠ StdRam.S14 →
      stm5.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    rw [hm5Eq, hstm4.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4,
        hstj8.2.2, memWrite_ne h5, memWrite_ne h6, hstG8.2.2.2, memWrite_ne h7]
  refine ⟨m5, stm5,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hm1 hm2 hm3 hm4 hm5; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsj1 hsj2 hsj3 hsj4 hsj5 hsj6 hsj7 hsj8 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsk8 hsk9 hsm1 hsm2 hsm3 hsm4 hsm5; omega,
    hpcm5, ⟨by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
      by rw [hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
      b2StreamInv_append_u32_biw123 (biw := 2) hv hLen (Or.inr (Or.inl rfl)) hInv hBiw2
        (by rw [hm5Eq, hstm4.2, memWrite_same])
        (hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_same]; rfl)
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hstj8.2.2, memWrite_ne (by decide), memWrite_same]; rfl)
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hstj8.2.2, memWrite_same]; rfl)
        (fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
          (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
          (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega)
          (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega) (by unfold Ram.BLK_W StdRam.S14; omega)),
      fun a ha => by
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
        exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h]))⟩, hrunm5⟩

/-- Helper for `b2_pu32_biw3` (`29` instrs at `pcBiw3`). -/
private theorem exec_pu32_biw3 {pcBiw3 retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hBiw3 : (bs.length - 128 * b2NumFull bs.length) % 8 = 3)
    (hcode : CodeAt prog pcBiw3 emitPu32Biw3) :
    ExecLeadsP prog pubIo memSize tape pcBiw3 retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have hlen := emitPu32Biw3_length
  unfold emitPu32Biw3 at hcode hlen
  have ⟨p1, hcRest, l1⟩ := codeAt_peel_r hcode hlen (nx := 7) (ny := 22) rfl
  have ⟨hcSp5, hcSR1, _⟩ := codeAt_peel_r p1 l1 (nx := 5) (ny := 2) (emitSetReg_ne0_len (by decide))
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcSp5) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcSp5)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSp5))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSp5)))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSp5))))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1 f5 st5 (by clear * - hpc5; omega) trivial hrun5
  have hst6 : st6.r1 = Goldilocks.ofNat 0 ∧ st6.r2 = Goldilocks.ofNat (v % 256) ∧ st6.r3 = Goldilocks.ofNat retPc ∧
      st6.e = GoldilocksExt5.embed (Goldilocks.ofNat (v / 256)) ∧ st6.mem = st0.mem := by
    simp [hq6, hq5, hq4, hq3, hq2, hq1, VmState.setReg, VmState.getReg, hr1, hr3, zero_add_p (a := Ram.ARG0) (by decide), hArg, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order)]
  have ⟨hc8, hc14⟩ := codeAt_split (show CodeAt prog (pcBiw3 + 7)
      ([insStoreMem Ram.BLK_CUR_HI, insMoviNat 16777216, insMulR 2, insMovFromR0 2,
        insLoadMem Ram.BLK_CUR_LO, insAddR 2, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO] ++
       [insMoviNat 7, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
        insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hcRest) (n := 8)
  have ⟨hc9, hc5⟩ := codeAt_split (show CodeAt prog (pcBiw3 + 7 + 8)
      ([insMoviNat 7, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_TMP,
        insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insRet]) from hc14) (n := 9)
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_storeMem (codeAt_head hc8) f6 st6 hpc6 trivial hrun6
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_moviNat 16777216 (codeAt_head (codeAt_tail hc8)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hc8))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) g3 stg3 hpcg3 trivial hrung3
  have hc8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, ⟨_, hqg5⟩, hrung5⟩ := exec_loadMem (codeAt_head hc8b) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hc8b)) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8b))) g6 stg6 hpcg6 trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, ⟨_, hqg8⟩, hrung8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8b)))) g7 stg7 hpcg7 trivial hrung7
  have hstg8 : stg8.r1 = Goldilocks.ofNat 0 ∧ stg8.r3 = Goldilocks.ofNat retPc ∧
      stg8.mem = memWrite (memWrite st0.mem
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat (v / 256))))
        Ram.BLK_CUR_LO (GoldilocksExt5.embed ((st0.mem Ram.BLK_CUR_LO).c0.add (Goldilocks.ofNat (16777216 * (v % 256))))) := by
    simp [hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, VmState.setReg, VmState.getReg, hst6.1, hst6.2.1, hst6.2.2.1, hst6.2.2.2.1, hst6.2.2.2.2,
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide), zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
      memWrite_ne (show Ram.BLK_CUR_LO ≠ Ram.BLK_CUR_HI by decide), gl_mul_ofNat_eq]
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, hqk1, hrunk1⟩ := exec_moviNat 7 (codeAt_head hc9) g8 stg8 (by clear * - hpcg8; omega) trivial hrung8
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc9)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, ⟨_, hqk3⟩, hrunk3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc9))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, hqk4, hrunk4⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc9)))) k3 stk3 hpck3 trivial hrunk3
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, hqk5, hrunk5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))) k4 stk4 hpck4 trivial hrunk4
  obtain ⟨k6, stk6, hk6, hsk6, hpck6, ⟨_, hqk6⟩, hrunk6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))) k5 stk5 hpck5 trivial hrunk5
  obtain ⟨k7, stk7, hk7, hsk7, hpck7, hqk7, hrunk7⟩ := exec_moviNat 16777216 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))) k6 stk6 hpck6 trivial hrunk6
  obtain ⟨k8, stk8, hk8, hsk8, hpck8, hqk8, hrunk8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))))) k7 stk7 hpck7 trivial hrunk7
  obtain ⟨k9, stk9, hk9, hsk9, hpck9, ⟨_, hqk9⟩, hrunk9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))))) k8 stk8 hpck8 trivial hrunk8
  obtain ⟨m1, stm1, hm1, hsm1, hpcm1, ⟨_, hqm1⟩, hrunm1⟩ := exec_loadMem (codeAt_head hc5) k9 stk9 (by clear * - hpck9; omega) trivial hrunk9
  obtain ⟨m2, stm2, hm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hc5)) m1 stm1 hpcm1 trivial hrunm1
  obtain ⟨m3, stm3, hm3, hsm3, hpcm3, hqm3, hrunm3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc5))) m2 stm2 hpcm2 trivial hrunm2
  obtain ⟨m4, stm4, hm4, hsm4, hpcm4, ⟨_, hqm4⟩, hrunm4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc5)))) m3 stm3 hpcm3 trivial hrunm3
  have hstm4 : stm4.r3 = Goldilocks.ofNat retPc ∧
      stm4.mem = memWrite (memWrite (memWrite (memWrite stg8.mem
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 7)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 16777216)))
        Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))) := by
    have hTot8 : stg8.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
      rw [hstg8.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hInv.2.2.1]
    simp only [hqm4, hqm3, hqm2, hqm1, hqk9, hqk8, hqk7, hqk6, hqk5, hqk4, hqk3, hqk2, hqk1,
      hstg8.1, hstg8.2.1, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide),
      zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_MUL by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_TMP by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_IN_WORD by decide), hTot8]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
  obtain ⟨m5, stm5, hm5, hsm5, hpcm5, hqm5, hrunm5⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc5))))) m4 stm4 hpcm4 hstm4.1 hrunm4
  have hm5Eq : stm5.mem = stm4.mem := by rw [hqm5]
  have hKeep : ∀ a, a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_TMP →
      a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_CUR_LO → a ≠ Ram.BLK_CUR_HI →
      stm5.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 => by
    rw [hm5Eq, hstm4.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4,
        hstg8.2.2, memWrite_ne h5, memWrite_ne h6]
  refine ⟨m5, stm5,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hm1 hm2 hm3 hm4 hm5; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsk8 hsk9 hsm1 hsm2 hsm3 hsm4 hsm5; omega,
    hpcm5, ⟨by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
      by rw [hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
      b2StreamInv_append_u32_biw123 (biw := 3) hv hLen (Or.inr (Or.inr rfl)) hInv hBiw3
        (by rw [hm5Eq, hstm4.2, memWrite_same])
        (hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_same]; rfl)
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hstg8.2.2, memWrite_same]; rfl)
        (by rw [hm5Eq, hstm4.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hstg8.2.2, memWrite_ne (by decide), memWrite_same]; rfl)
        (fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
          (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
          (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)
          (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega)),
      fun a ha => by
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
        exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))⟩, hrunm5⟩

/-- Helper for `b2_pu32_biw4` (`30` instrs at `pcBiw4`). -/
private theorem exec_pu32_biw4 {pcBiw4 retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hBiw4 : (bs.length - 128 * b2NumFull bs.length) % 8 = 4)
    (hcode : CodeAt prog pcBiw4 emitPu32Biw4) :
    ExecLeadsP prog pubIo memSize tape pcBiw4 retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have ⟨hc7, hc23⟩ := codeAt_split (show CodeAt prog pcBiw4
      ([insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem Ram.ARG0, insExt5FromR0,
        insMovToR0 2, insExt5MulXAddR0, insStoreMem StdRam.S14] ++
       [insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcode) (n := 7)
  have ⟨hc5, hc18⟩ := codeAt_split (show CodeAt prog (pcBiw4 + 7)
      ([insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX] ++
       [insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hc23) (n := 5)
  have ⟨hc9, hc9b⟩ := codeAt_split (show CodeAt prog (pcBiw4 + 7 + 5)
      ([insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hc18) (n := 9)
  have ⟨hc4, hc5b⟩ := codeAt_split (show CodeAt prog (pcBiw4 + 7 + 5 + 9)
      ([insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES] ++
       [insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hc9b) (n := 4)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hc7) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc7)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hc7))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc7)))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7)))))) f5 st5 hpc5 (by rw [hq5, hq4]; rfl) hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))))) f6 st6 hpc6 trivial hrun6
  set packed : GoldilocksExt5 := ⟨(st0.mem Ram.BLK_CUR_LO).c0, Goldilocks.ofNat v, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hst7 : st7.r1 = Goldilocks.ofNat 0 ∧ st7.r3 = Goldilocks.ofNat retPc ∧ st7.mem = memWrite st0.mem StdRam.S14 packed := by
    simp [hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.setReg, VmState.getReg, hr1, hr3, zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
      zero_add_p (a := Ram.ARG0) (by decide), zero_add_p (a := StdRam.S14) (by decide), hArg, GoldilocksExt5.embed, packed]
  set widx := (bs.length - 128 * b2NumFull bs.length) / 8
  have hwLt : widx < 16 := by
    have hle : bs.length - 128 * b2NumFull bs.length ≤ 128 := by unfold b2NumFull; split <;> omega
    omega
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hc5) f7 st7 (by clear * - hpc7; omega) trivial hrun7
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc5)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hc5))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc5)))) g3 stg3 hpcg3 trivial hrung3
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, ⟨_, hqg5⟩, hrung5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc5))))) g4 stg4 hpcg4 trivial hrung4
  have hstg5 : stg5.r1 = Goldilocks.ofNat 0 ∧ stg5.r2 = Goldilocks.ofNat widx ∧ stg5.r3 = Goldilocks.ofNat retPc ∧
      stg5.mem = memWrite st7.mem Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))) := by
    have hW7 : st7.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx) := by
      rw [hst7.2.2, memWrite_ne (by decide), hInv.2.2.2.2.2.1]
    simp only [hqg5, hqg4, hqg3, hqg2, hqg1, VmState.setReg, hst7.1, hst7.2.1, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide), hW7]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, hqk1, hrunk1⟩ := exec_moviNat 0 (codeAt_head hc9) g5 stg5 (by clear * - hpcg5; omega) trivial hrung5
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc9)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, ⟨_, hqk3⟩, hrunk3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc9))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, ⟨_, hqk4⟩, hrunk4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc9)))) k3 stk3 hpck3 trivial hrunk3
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, ⟨_, hqk5⟩, hrunk5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))) k4 stk4 hpck4 trivial hrunk4
  obtain ⟨k6, stk6, hk6, hsk6, hpck6, ⟨_, hqk6⟩, hrunk6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))) k5 stk5 hpck5 trivial hrunk5
  obtain ⟨k7, stk7, hk7, hsk7, hpck7, hqk7, hrunk7⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))) k6 stk6 hpck6 trivial hrunk6
  obtain ⟨k8, stk8, hk8, hsk8, hpck8, hqk8, hrunk8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9)))))))) k7 stk7 hpck7 trivial hrunk7
  obtain ⟨k9, stk9, hk9, hsk9, hpck9, ⟨_, hqk9⟩, hrunk9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc9))))))))) k8 stk8 hpck8 trivial hrunk8
  have hstk9 : stk9.r1 = Goldilocks.ofNat 0 ∧ stk9.r2 = Goldilocks.ofNat widx ∧ stk9.r3 = Goldilocks.ofNat retPc ∧
      stk9.mem = memWrite (memWrite (memWrite (memWrite (memWrite stg5.mem
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    simp [hqk9, hqk8, hqk7, hqk6, hqk5, hqk4, hqk3, hqk2, hqk1, hstg5.1, hstg5.2.1, hstg5.2.2.1, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide), zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide)]
  obtain ⟨m1, stm1, hm1, hsm1, hpcm1, ⟨_, hqm1⟩, hrunm1⟩ := exec_loadMem (codeAt_head hc4) k9 stk9 (by clear * - hpck9; omega) trivial hrunk9
  obtain ⟨m2, stm2, hm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hc4)) m1 stm1 hpcm1 trivial hrunm1
  obtain ⟨m3, stm3, hm3, hsm3, hpcm3, hqm3, hrunm3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc4))) m2 stm2 hpcm2 trivial hrunm2
  obtain ⟨m4, stm4, hm4, hsm4, hpcm4, ⟨_, hqm4⟩, hrunm4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc4)))) m3 stm3 hpcm3 trivial hrunm3
  obtain ⟨n1, stn1, hn1, hsn1, hpcn1, ⟨_, hqn1⟩, hrunn1⟩ := exec_loadMem (codeAt_head hc5b) m4 stm4 (by clear * - hpcm4; omega) trivial hrunm4
  obtain ⟨n2, stn2, hn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hc5b)) n1 stn1 hpcn1 trivial hrunn1
  obtain ⟨n3, stn3, hn3, hsn3, hpcn3, hqn3, hrunn3⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hc5b))) n2 stn2 hpcn2 trivial hrunn2
  obtain ⟨n4, stn4, hn4, hsn4, hpcn4, ⟨_, hqn4⟩, hrunn4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc5b)))) n3 stn3 hpcn3 trivial hrunn3
  have haddrW : ((Goldilocks.ofNat widx).add (Goldilocks.ofNat Ram.BLK_W)).toNat = Ram.BLK_W + widx := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega)]; omega
  have hstn4 : stn4.r3 = Goldilocks.ofNat retPc ∧
      stn4.mem = memWrite (memWrite stk9.mem
        Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))))
        (Ram.BLK_W + widx) packed := by
    have hTot9 : stk9.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
      rw [hstk9.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
          memWrite_ne (by decide), hstg5.2.2.2, memWrite_ne (by decide), hst7.2.2, memWrite_ne (by decide), hInv.2.2.1]
    have hS14_9 : stk9.mem StdRam.S14 = packed := by
      rw [hstk9.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
          memWrite_ne (by decide), hstg5.2.2.2, memWrite_ne (by decide), hst7.2.2, memWrite_same]
    simp only [hqn4, hqn3, hqn2, hqn1, hqm4, hqm3, hqm2, hqm1, VmState.setReg, VmState.getReg, hstk9.1, hstk9.2.1, hstk9.2.2.1,
      zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide), zero_add_p (a := StdRam.S14) (by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_TOTAL_BYTES by decide), hTot9, hS14_9, haddrW]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, and_self]
  obtain ⟨n5, stn5, hn5, hsn5, hpcn5, hqn5, hrunn5⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc5b))))) n4 stn4 hpcn4 hstn4.1 hrunn4
  have hmn5 : stn5.mem = stn4.mem := by rw [hqn5]
  have hKeep : ∀ a, a ≠ Ram.BLK_W + widx → a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_BYTE_MUL →
      a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO → a ≠ Ram.BLK_TMP → a ≠ Ram.BLK_BYTE_IN_WORD →
      a ≠ Ram.BLK_WORD_IDX → a ≠ StdRam.S14 → stn5.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    rw [hmn5, hstn4.2, memWrite_ne h1, memWrite_ne h2, hstk9.2.2.2, memWrite_ne h3, memWrite_ne h4,
        memWrite_ne h5, memWrite_ne h6, memWrite_ne h7, hstg5.2.2.2, memWrite_ne h8, hst7.2.2, memWrite_ne h9]
  refine ⟨n5, stn5,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hg1 hg2 hg3 hg4 hg5 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hm1 hm2 hm3 hm4 hn1 hn2 hn3 hn4 hn5; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hsg1 hsg2 hsg3 hsg4 hsg5 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsk8 hsk9 hsm1 hsm2 hsm3 hsm4 hsn1 hsn2 hsn3 hsn4 hsn5; omega,
    hpcn5, ⟨by rw [hKeep Ram.SP (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
      by rw [hKeep Ram.B2_NEXT_H (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
      b2StreamInv_append_u32_biw4 hv hLen hInv hBiw4
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), memWrite_same])
        (hKeep Ram.BLK_IS_FIRST (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hKeep Ram.BLK_DOM_OR_HPREV (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega), memWrite_ne (by decide),
            hstk9.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
            memWrite_ne (by decide), memWrite_ne (by decide), hstg5.2.2.2, memWrite_same])
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega), memWrite_ne (by decide),
            hstk9.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TMP; omega), memWrite_ne (by decide),
            hstk9.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega), memWrite_ne (by decide),
            hstk9.2.2.2, memWrite_same])
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega), memWrite_ne (by decide),
            hstk9.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
        (by rw [hmn5, hstn4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega), memWrite_ne (by decide),
            hstk9.2.2.2, memWrite_ne (by decide), memWrite_same])
        (fun w hw => by
          split
          · rename_i hweq; rw [hweq, hmn5, hstn4.2, memWrite_same]
          · rename_i hweq
            exact hKeep (Ram.BLK_W + w) (by omega) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
              (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega)
              (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
              (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega)
              (by unfold Ram.BLK_W StdRam.S14; omega)),
      fun a ha => by
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
        exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h]; omega))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))⟩, hrunn5⟩

/-- Helper for `b2_pu32_biw5` (`56` instrs at `pc + 204` -> jumps to `pc + 340` `commit_hi`). -/
private theorem exec_pu32_biw5 {pc retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hpcOrd : pc + 423 < Goldilocks.order)
    (hBiw5 : (bs.length - 128 * b2NumFull bs.length) % 8 = 5)
    (hWidxLt15 : (bs.length - 128 * b2NumFull bs.length) / 8 < 15)
    (hcBiw5 : CodeAt prog (pc + 204) (emitPu32Biw5 pc))
    (hcCommit : CodeAt prog (pc + 340) emitPu32CommitHi) :
    ExecLeadsP prog pubIo memSize tape (pc + 204) retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have hlen := emitPu32Biw5_length pc
  unfold emitPu32Biw5 at hcBiw5 hlen
  have ⟨hcSp, hcRest, _⟩ := codeAt_peel_r hcBiw5 hlen (nx := 31) (ny := 25) rfl
  obtain ⟨f0, sta0, hf0, hs0, hpc0, ⟨hR1, hR2, hR3, hM0⟩, hrun0'⟩ :=
    exec_pu32_split1 hv hcSp fuel st0 hpc ⟨hr1, hr3, hArg⟩ hrun0
  have ⟨hc10, hc15⟩ := codeAt_split (show CodeAt prog (pc + 204 + 31)
      ([insLoadMem Ram.BLK_CUR_HI, insAddR 2, insExt5FromR0, insStoreMem StdRam.S13,
        insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
        insExt5MulXAddR0, insStoreMem StdRam.S13] ++
       [insLoadMem StdRam.S14, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 256, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insJmp (pc + 340)]) from hcRest) (n := 10)
  have ⟨hc8, hc7⟩ := codeAt_split (show CodeAt prog (pc + 204 + 31 + 10)
      ([insLoadMem StdRam.S14, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP] ++
       [insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 256, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insJmp (pc + 340)]) from hc15) (n := 8)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hc10) f0 sta0 hpc0 trivial hrun0'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hc10)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc10))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc10)))) f3 st3 hpc3 trivial hrun3
  have hc10b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc10)))
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_loadMem (codeAt_head hc10b) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc10b)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hc10b))) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc10b)))) f7 st7 hpc7 trivial hrun7
  set packed : GoldilocksExt5 := ⟨(st0.mem Ram.BLK_CUR_LO).c0, (st0.mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (256 * (v % 16777216))), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hst8e : st8.e.c4 = Goldilocks.zero := by
    simp [hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.setReg, hR1, zero_add_p (a := StdRam.S13) (by decide), memWrite_same, GoldilocksExt5.embed]
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc10b))))) f8 st8 hpc8 hst8e hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc10b)))))) f9 st9 hpc9 trivial hrun9
  have hst10 : st10.r1 = Goldilocks.ofNat 0 ∧ st10.r3 = Goldilocks.ofNat retPc ∧ st10.mem = memWrite sta0.mem StdRam.S13 packed := by
    have hHi0 : sta0.mem Ram.BLK_CUR_HI = st0.mem Ram.BLK_CUR_HI := by rw [hM0, memWrite_ne (by decide)]
    have hLo0 : sta0.mem Ram.BLK_CUR_LO = st0.mem Ram.BLK_CUR_LO := by rw [hM0, memWrite_ne (by decide)]
    simp [hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.setReg, VmState.getReg, hR1, hR2, hR3,
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide), zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
      zero_add_p (a := StdRam.S13) (by decide), memWrite_ne (show Ram.BLK_CUR_LO ≠ StdRam.S13 by decide),
      memWrite_same, hHi0, hLo0, GoldilocksExt5.embed, packed]
    funext a; by_cases ha : a = StdRam.S13 <;> simp [memWrite, ha]
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hc8) f10 st10 (by clear * - hpc10; omega) trivial hrun10
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail hc8)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, ⟨_, hqg4⟩, hrung4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) g3 stg3 hpcg3 trivial hrung3
  have hc8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_moviNat 0 (codeAt_head hc8b) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc8b)) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, ⟨_, hqg7⟩, hrung7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc8b))) g6 stg6 hpcg6 trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, ⟨_, hqg8⟩, hrung8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8b)))) g7 stg7 hpcg7 trivial hrung7
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, hqk1, hrunk1⟩ := exec_moviNat 1 (codeAt_head hc7) g8 stg8 (by clear * - hpcg8; omega) trivial hrung8
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc7)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, ⟨_, hqk3⟩, hrunk3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc7))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, hqk4, hrunk4⟩ := exec_moviNat 256 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc7)))) k3 stk3 hpck3 trivial hrunk3
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, hqk5, hrunk5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))) k4 stk4 hpck4 trivial hrunk4
  obtain ⟨k6, stk6, hk6, hsk6, hpck6, ⟨_, hqk6⟩, hrunk6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7)))))) k5 stk5 hpck5 trivial hrunk5
  obtain ⟨k7, stk7, hk7, hsk7, hpck7, hqk7, hrunk7⟩ :=
    exec_jmp (target := pc + 340) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))))) k6 stk6 hpck6 trivial hrunk6
  have hstk7 : stk7.r1 = Goldilocks.ofNat 0 ∧ stk7.r3 = Goldilocks.ofNat retPc ∧
      stk7.mem = memWrite (memWrite (memWrite (memWrite (memWrite st10.mem
        Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat (v / 16777216))))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 256)) := by
    have hS14 : (st10.mem StdRam.S14).c1 = Goldilocks.ofNat (v / 16777216) := by
      rw [hst10.2.2, memWrite_ne (by decide), hM0, memWrite_same]
    simp [hqk7, hqk6, hqk5, hqk4, hqk3, hqk2, hqk1, hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, ext5GetLimb, hst10.1, hst10.2.1, zero_add_p (a := StdRam.S14) (by decide),
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide), hS14]
  have hKeep : ∀ a, a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_TMP →
      a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO → a ≠ StdRam.S13 → a ≠ StdRam.S14 →
      stk7.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    rw [hstk7.2.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4, memWrite_ne h5,
        hst10.2.2, memWrite_ne h6, hM0, memWrite_ne h7]
  obtain ⟨fC, stC, hfC, hsC, hpcC, hResC, hrunC⟩ :=
    exec_pu32_commit_hi (biw := 5) hv hLen hret (Or.inl rfl) hBiw5 hWidxLt15 hcCommit hInv hSP rfl
      k7 stk7 hpck7
      ⟨hstk7.1, hstk7.2.1,
       by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
       hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_TOTAL_BYTES (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
         (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
         (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)
         (by unfold Ram.BLK_W StdRam.S13; omega) (by unfold Ram.BLK_W StdRam.S14; omega),
       by rw [hstk7.2.2, memWrite_ne (by decide), memWrite_same],
       by rw [hstk7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hstk7.2.2, memWrite_same]; rfl,
       by rw [hstk7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]; rfl,
       by rw [hstk7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hstk7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hst10.2.2, memWrite_same]; rfl,
       fun a ha => by
         have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
         exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
           (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
           (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => ha (Or.inr (Or.inr h)))
           (fun h => h1 (by simp [B2StreamFootprint, h]))⟩ hrunk7
  exact ⟨fC, stC,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hfC; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsC; omega,
    hpcC, hResC, hrunC⟩

/-- Helper for `b2_pu32_biw6` (`47` instrs at `pc + 260` -> jumps to `pc + 340` `commit_hi`). -/
private theorem exec_pu32_biw6 {pc retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hpcOrd : pc + 423 < Goldilocks.order)
    (hBiw6 : (bs.length - 128 * b2NumFull bs.length) % 8 = 6)
    (hWidxLt15 : (bs.length - 128 * b2NumFull bs.length) / 8 < 15)
    (hcBiw6 : CodeAt prog (pc + 260) (emitPu32Biw6 pc))
    (hcCommit : CodeAt prog (pc + 340) emitPu32CommitHi) :
    ExecLeadsP prog pubIo memSize tape (pc + 260) retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have hlen := emitPu32Biw6_length pc
  unfold emitPu32Biw6 at hcBiw6 hlen
  have hSR : ∀ x, (emitSetReg 1 x).length = 2 := fun _ => emitSetReg_ne0_len (by decide)
  have ⟨p5, hcRest, l5⟩ := codeAt_peel_r hcBiw6 hlen (nx := 22) (ny := 25) rfl
  have ⟨p4, hcSR1c, l4⟩ := codeAt_peel_r p5 l5 (nx := 20) (ny := 2) (hSR 0)
  have ⟨p3, hcMul7, l3⟩ := codeAt_peel_r p4 l4 (nx := 13) (ny := 7) rfl
  have ⟨p2, hcSR1b, l2⟩ := codeAt_peel_r p3 l3 (nx := 11) (ny := 2) (hSR 256)
  have ⟨p1, hcSt1, l1⟩ := codeAt_peel_r p2 l2 (nx := 10) (ny := 1) rfl
  have ⟨hcSp8, hcSR1a, _⟩ := codeAt_peel_r p1 l1 (nx := 8) (ny := 2) (hSR 0)
  clear hcBiw6 hlen p5 l5 p4 l4 p3 l3 p2 l2 p1 l1 hSR
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcSp8) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcSp8)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSp8))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSp8)))) f3 st3 hpc3 trivial hrun3
  have hcSp8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSp8)))
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_splitU64_byte (codeAt_head hcSp8b) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcSp8b)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSp8b))) f6 st6 hpc6 trivial hrun6
  have hst7 : st7.r0 = Goldilocks.ofNat (v / 65536) ∧ st7.r2 = Goldilocks.ofNat (v % 256) ∧
      st7.r3 = Goldilocks.ofNat retPc ∧ st7.e = GoldilocksExt5.embed (Goldilocks.ofNat ((v / 256) % 256)) ∧ st7.mem = st0.mem := by
    simp [hq7, hq6, hq5, hq4, hq3, hq2, hq1, VmState.getReg, VmState.setReg, hr1, hr3, zero_add_p (a := Ram.ARG0) (by decide), hArg, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order),
      gl_toNat_ofNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv) gl_two32_lt_order),
      Nat.div_div_eq_div_mul]
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSp8b)))) f7 st7 hpc7 (by show st7.e.c4 = Goldilocks.zero; rw [hst7.2.2.2.1]; rfl) hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1a f8 st8 (by clear * - hpc8; omega) trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_storeMem (codeAt_head hcSt1) f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 256) (by decide) (by decide) hcSR1b f10 st10 hpc10 trivial hrun10
  set p14 : GoldilocksExt5 := ⟨Goldilocks.ofNat (v / 65536), Goldilocks.ofNat ((v / 256) % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hst11 : st11.r1 = Goldilocks.ofNat 256 ∧ st11.r2 = Goldilocks.ofNat (v % 256) ∧ st11.r3 = Goldilocks.ofNat retPc ∧
      st11.e = p14 ∧ st11.mem = memWrite st0.mem StdRam.S14 p14 := by
    simp [hq11, hq10, hq9, hq8, VmState.setReg, hst7.1, hst7.2.1, hst7.2.2.1, hst7.2.2.2.1, hst7.2.2.2.2,
      GoldilocksExt5.embed, zero_add_p (a := StdRam.S14) (by decide), p14]
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head hcMul7) f11 st11 hpc11 trivial hrun11
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_mulR 1 (by decide) (codeAt_head (codeAt_tail hcMul7)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcMul7))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMul7)))) g3 stg3 hpcg3 trivial hrung3
  have hcMul7b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMul7)))
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_moviNat 65536 (codeAt_head hcMul7b) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail hcMul7b)) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcMul7b))) g6 stg6 hpcg6 trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, hqg8, hrung8⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1c g7 stg7 (by clear * - hpcg7; omega) trivial hrung7
  have hstG8 : stg8.r1 = Goldilocks.ofNat 0 ∧ stg8.r2 = Goldilocks.ofNat (65536 * (v % 65536)) ∧
      stg8.r3 = Goldilocks.ofNat retPc ∧ stg8.mem = memWrite st0.mem StdRam.S14 p14 := by
    have hEq65 : (Goldilocks.ofNat 65536).mul (((Goldilocks.ofNat ((v / 256) % 256)).mul (Goldilocks.ofNat 256)).add (Goldilocks.ofNat (v % 256))) =
        Goldilocks.ofNat (65536 * (v % 65536)) := by simp only [gl_mul_ofNat_eq, gl_add_ofNat_eq]; congr 1; omega
    simp [hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, VmState.setReg, VmState.getReg, ext5GetLimb, hst11.1, hst11.2.1, hst11.2.2.1, hst11.2.2.2.1, hst11.2.2.2.2, p14, hEq65]
  have ⟨hc10, hc15⟩ := codeAt_split (show CodeAt prog (pc + 260 + 22)
      ([insLoadMem Ram.BLK_CUR_HI, insAddR 2, insExt5FromR0, insStoreMem StdRam.S13,
        insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
        insExt5MulXAddR0, insStoreMem StdRam.S13] ++
       [insLoadMem StdRam.S14, insExt5GetLimb 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
        insMoviNat 2, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 65536, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insJmp (pc + 340)]) from hcRest) (n := 10)
  have ⟨hc8, hc7⟩ := codeAt_split (show CodeAt prog (pc + 260 + 22 + 10)
      ([insLoadMem StdRam.S14, insExt5GetLimb 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP] ++
       [insMoviNat 2, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 65536, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insJmp (pc + 340)]) from hc15) (n := 8)
  obtain ⟨j1, stj1, hj1, hsj1, hpcj1, ⟨_, hqj1⟩, hrunj1⟩ := exec_loadMem (codeAt_head hc10) g8 stg8 hpcg8 trivial hrung8
  obtain ⟨j2, stj2, hj2, hsj2, hpcj2, hqj2, hrunj2⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hc10)) j1 stj1 hpcj1 trivial hrunj1
  obtain ⟨j3, stj3, hj3, hsj3, hpcj3, hqj3, hrunj3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc10))) j2 stj2 hpcj2 trivial hrunj2
  obtain ⟨j4, stj4, hj4, hsj4, hpcj4, ⟨_, hqj4⟩, hrunj4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc10)))) j3 stj3 hpcj3 trivial hrunj3
  have hc10b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc10)))
  obtain ⟨j5, stj5, hj5, hsj5, hpcj5, ⟨_, hqj5⟩, hrunj5⟩ := exec_loadMem (codeAt_head hc10b) j4 stj4 hpcj4 trivial hrunj4
  obtain ⟨j6, stj6, hj6, hsj6, hpcj6, hqj6, hrunj6⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc10b)) j5 stj5 hpcj5 trivial hrunj5
  obtain ⟨j7, stj7, hj7, hsj7, hpcj7, ⟨_, hqj7⟩, hrunj7⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hc10b))) j6 stj6 hpcj6 trivial hrunj6
  obtain ⟨j8, stj8, hj8, hsj8, hpcj8, hqj8, hrunj8⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc10b)))) j7 stj7 hpcj7 trivial hrunj7
  set packed : GoldilocksExt5 := ⟨(st0.mem Ram.BLK_CUR_LO).c0, (st0.mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (65536 * (v % 65536))), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hstj8e : stj8.e.c4 = Goldilocks.zero := by
    simp [hqj8, hqj7, hqj6, hqj5, hqj4, hqj3, hqj2, hqj1, VmState.setReg, hstG8.1, zero_add_p (a := StdRam.S13) (by decide), memWrite_same, GoldilocksExt5.embed]
  obtain ⟨j9, stj9, hj9, hsj9, hpcj9, hqj9, hrunj9⟩ := exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc10b))))) j8 stj8 hpcj8 hstj8e hrunj8
  obtain ⟨j10, stj10, hj10, hsj10, hpcj10, ⟨_, hqj10⟩, hrunj10⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc10b)))))) j9 stj9 hpcj9 trivial hrunj9
  have hstj10 : stj10.r1 = Goldilocks.ofNat 0 ∧ stj10.r3 = Goldilocks.ofNat retPc ∧ stj10.mem = memWrite stg8.mem StdRam.S13 packed := by
    have hHi0 : stg8.mem Ram.BLK_CUR_HI = st0.mem Ram.BLK_CUR_HI := by rw [hstG8.2.2.2, memWrite_ne (by decide)]
    have hLo0 : stg8.mem Ram.BLK_CUR_LO = st0.mem Ram.BLK_CUR_LO := by rw [hstG8.2.2.2, memWrite_ne (by decide)]
    simp [hqj10, hqj9, hqj8, hqj7, hqj6, hqj5, hqj4, hqj3, hqj2, hqj1, VmState.setReg, VmState.getReg, hstG8.1, hstG8.2.1, hstG8.2.2.1,
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide), zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
      zero_add_p (a := StdRam.S13) (by decide), memWrite_ne (show Ram.BLK_CUR_LO ≠ StdRam.S13 by decide),
      memWrite_same, hHi0, hLo0, GoldilocksExt5.embed, packed]
    funext a; by_cases ha : a = StdRam.S13 <;> simp [memWrite, ha]
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, ⟨_, hqk1⟩, hrunk1⟩ := exec_loadMem (codeAt_head hc8) j10 stj10 (by clear * - hpcj10; omega) trivial hrunj10
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head (codeAt_tail hc8)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, hqk3, hrunk3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, ⟨_, hqk4⟩, hrunk4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) k3 stk3 hpck3 trivial hrunk3
  have hc8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, hqk5, hrunk5⟩ := exec_moviNat 0 (codeAt_head hc8b) k4 stk4 hpck4 trivial hrunk4
  obtain ⟨k6, stk6, hk6, hsk6, hpck6, hqk6, hrunk6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc8b)) k5 stk5 hpck5 trivial hrunk5
  obtain ⟨k7, stk7, hk7, hsk7, hpck7, ⟨_, hqk7⟩, hrunk7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc8b))) k6 stk6 hpck6 trivial hrunk6
  obtain ⟨k8, stk8, hk8, hsk8, hpck8, ⟨_, hqk8⟩, hrunk8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8b)))) k7 stk7 hpck7 trivial hrunk7
  obtain ⟨m1, stm1, hm1, hsm1, hpcm1, hqm1, hrunm1⟩ := exec_moviNat 2 (codeAt_head hc7) k8 stk8 (by clear * - hpck8; omega) trivial hrunk8
  obtain ⟨m2, stm2, hm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc7)) m1 stm1 hpcm1 trivial hrunm1
  obtain ⟨m3, stm3, hm3, hsm3, hpcm3, ⟨_, hqm3⟩, hrunm3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc7))) m2 stm2 hpcm2 trivial hrunm2
  obtain ⟨m4, stm4, hm4, hsm4, hpcm4, hqm4, hrunm4⟩ := exec_moviNat 65536 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc7)))) m3 stm3 hpcm3 trivial hrunm3
  obtain ⟨m5, stm5, hm5, hsm5, hpcm5, hqm5, hrunm5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))) m4 stm4 hpcm4 trivial hrunm4
  obtain ⟨m6, stm6, hm6, hsm6, hpcm6, ⟨_, hqm6⟩, hrunm6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7)))))) m5 stm5 hpcm5 trivial hrunm5
  obtain ⟨m7, stm7, hm7, hsm7, hpcm7, hqm7, hrunm7⟩ :=
    exec_jmp (target := pc + 340) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc7))))))) m6 stm6 hpcm6 trivial hrunm6
  have hstm7 : stm7.r1 = Goldilocks.ofNat 0 ∧ stm7.r3 = Goldilocks.ofNat retPc ∧
      stm7.mem = memWrite (memWrite (memWrite (memWrite (memWrite stj10.mem
        Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat (v / 65536))))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 2)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 65536)) := by
    have hS14 : (stj10.mem StdRam.S14).c0 = Goldilocks.ofNat (v / 65536) := by
      rw [hstj10.2.2, memWrite_ne (by decide), hstG8.2.2.2, memWrite_same]
    simp [hqm7, hqm6, hqm5, hqm4, hqm3, hqm2, hqm1, hqk8, hqk7, hqk6, hqk5, hqk4, hqk3, hqk2, hqk1, ext5GetLimb, hstj10.1, hstj10.2.1, zero_add_p (a := StdRam.S14) (by decide),
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide), hS14]
  have hKeep : ∀ a, a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_TMP →
      a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO → a ≠ StdRam.S13 → a ≠ StdRam.S14 →
      stm7.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    rw [hstm7.2.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4, memWrite_ne h5,
        hstj10.2.2, memWrite_ne h6, hstG8.2.2.2, memWrite_ne h7]
  obtain ⟨fC, stC, hfC, hsC, hpcC, hResC, hrunC⟩ :=
    exec_pu32_commit_hi (biw := 6) hv hLen hret (Or.inr (Or.inl rfl)) hBiw6 hWidxLt15 hcCommit hInv hSP rfl
      m7 stm7 hpcm7
      ⟨hstm7.1, hstm7.2.1,
       by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
       hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_TOTAL_BYTES (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
         (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
         (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)
         (by unfold Ram.BLK_W StdRam.S13; omega) (by unfold Ram.BLK_W StdRam.S14; omega),
       by rw [hstm7.2.2, memWrite_ne (by decide), memWrite_same],
       by rw [hstm7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hstm7.2.2, memWrite_same]; rfl,
       by rw [hstm7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]; rfl,
       by rw [hstm7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hstm7.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hstj10.2.2, memWrite_same]; rfl,
       fun a ha => by
         have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
         exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
           (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
           (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => ha (Or.inr (Or.inr h)))
           (fun h => h1 (by simp [B2StreamFootprint, h]))⟩ hrunm7
  exact ⟨fC, stC,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hfC; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsj1 hsj2 hsj3 hsj4 hsj5 hsj6 hsj7 hsj8 hsj9 hsj10 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsk8 hsm1 hsm2 hsm3 hsm4 hsm5 hsm6 hsm7 hsC; omega,
    hpcC, hResC, hrunC⟩

/-- Helper for `b2_pu32_biw7` (`33` instrs at `pc + 307` -> falls through to `pc + 340` `commit_hi`). -/
private theorem exec_pu32_biw7 {pc retPc sp domId v : Nat} {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hBiw7 : (bs.length - 128 * b2NumFull bs.length) % 8 = 7)
    (hWidxLt15 : (bs.length - 128 * b2NumFull bs.length) / 8 < 15)
    (hcBiw7 : CodeAt prog (pc + 307) emitPu32Biw7)
    (hcCommit : CodeAt prog (pc + 340) emitPu32CommitHi) :
    ExecLeadsP prog pubIo memSize tape (pc + 307) retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hSP, hArg, hInv⟩ hrun0
  have hlen := emitPu32Biw7_length
  unfold emitPu32Biw7 at hcBiw7 hlen
  have ⟨p1, hcRest, l1⟩ := codeAt_peel_r hcBiw7 hlen (nx := 7) (ny := 26) rfl
  have ⟨hcSp5, hcSR1, _⟩ := codeAt_peel_r p1 l1 (nx := 5) (ny := 2) (emitSetReg_ne0_len (by decide))
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcSp5) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcSp5)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcSp5))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcSp5)))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcSp5))))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1 f5 st5 (by clear * - hpc5; omega) trivial hrun5
  have hst6 : st6.r1 = Goldilocks.ofNat 0 ∧ st6.r2 = Goldilocks.ofNat (v % 256) ∧ st6.r3 = Goldilocks.ofNat retPc ∧
      st6.e = GoldilocksExt5.embed (Goldilocks.ofNat (v / 256)) ∧ st6.mem = st0.mem := by
    simp [hq6, hq5, hq4, hq3, hq2, hq1, VmState.setReg, VmState.getReg, hr1, hr3, zero_add_p (a := Ram.ARG0) (by decide), hArg, GoldilocksExt5.embed,
      gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order)]
  have ⟨hc8, hc18⟩ := codeAt_split (show CodeAt prog (pc + 307 + 7)
      ([insStoreMem StdRam.S14, insMoviNat 16777216, insMulR 2, insMovFromR0 2,
        insLoadMem Ram.BLK_CUR_HI, insAddR 2, insExt5FromR0, insStoreMem StdRam.S13] ++
       [insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
        insExt5MulXAddR0, insStoreMem StdRam.S13,
        insLoadMem StdRam.S14, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
        insMoviNat 3, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL]) from hcRest) (n := 8)
  have ⟨hc6, hc12⟩ := codeAt_split (show CodeAt prog (pc + 307 + 7 + 8)
      ([insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem StdRam.S13, insMovToR0 2,
        insExt5MulXAddR0, insStoreMem StdRam.S13] ++
       [insLoadMem StdRam.S14, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
        insMoviNat 3, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL]) from hc18) (n := 6)
  have ⟨hc6b, hc6c⟩ := codeAt_split (show CodeAt prog (pc + 307 + 7 + 8 + 6)
      ([insLoadMem StdRam.S14, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP] ++
       [insMoviNat 3, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 16777216, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL]) from hc12) (n := 6)
  obtain ⟨g1, stg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_storeMem (codeAt_head hc8) f6 st6 hpc6 trivial hrun6
  obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_moviNat 16777216 (codeAt_head (codeAt_tail hc8)) g1 stg1 hpcg1 trivial hrung1
  obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hc8))) g2 stg2 hpcg2 trivial hrung2
  obtain ⟨g4, stg4, hg4, hsg4, hpcg4, hqg4, hrung4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8)))) g3 stg3 hpcg3 trivial hrung3
  have hc8b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc8)))
  obtain ⟨g5, stg5, hg5, hsg5, hpcg5, ⟨_, hqg5⟩, hrung5⟩ := exec_loadMem (codeAt_head hc8b) g4 stg4 hpcg4 trivial hrung4
  obtain ⟨g6, stg6, hg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hc8b)) g5 stg5 hpcg5 trivial hrung5
  obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hc8b))) g6 stg6 hpcg6 trivial hrung6
  obtain ⟨g8, stg8, hg8, hsg8, hpcg8, ⟨_, hqg8⟩, hrung8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc8b)))) g7 stg7 hpcg7 trivial hrung7
  have hstg8 : stg8.r1 = Goldilocks.ofNat 0 ∧ stg8.r3 = Goldilocks.ofNat retPc ∧
      stg8.mem = memWrite (memWrite st0.mem StdRam.S14 (GoldilocksExt5.embed (Goldilocks.ofNat (v / 256))))
        StdRam.S13 (GoldilocksExt5.embed ((st0.mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (16777216 * (v % 256))))) := by
    simp [hqg8, hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, VmState.setReg, VmState.getReg, hst6.1, hst6.2.1, hst6.2.2.1, hst6.2.2.2.1, hst6.2.2.2.2,
      zero_add_p (a := StdRam.S14) (by decide), zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      zero_add_p (a := StdRam.S13) (by decide), memWrite_ne (show Ram.BLK_CUR_HI ≠ StdRam.S14 by decide),
      gl_mul_ofNat_eq]
  obtain ⟨j1, stj1, hj1, hsj1, hpcj1, ⟨_, hqj1⟩, hrunj1⟩ := exec_loadMem (codeAt_head hc6) g8 stg8 (by clear * - hpcg8; omega) trivial hrung8
  obtain ⟨j2, stj2, hj2, hsj2, hpcj2, hqj2, hrunj2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hc6)) j1 stj1 hpcj1 trivial hrunj1
  obtain ⟨j3, stj3, hj3, hsj3, hpcj3, ⟨_, hqj3⟩, hrunj3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hc6))) j2 stj2 hpcj2 trivial hrunj2
  obtain ⟨j4, stj4, hj4, hsj4, hpcj4, hqj4, hrunj4⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc6)))) j3 stj3 hpcj3 trivial hrunj3
  set packed : GoldilocksExt5 := ⟨(st0.mem Ram.BLK_CUR_LO).c0, (st0.mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (16777216 * (v % 256))), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hstj4e : stj4.e.c4 = Goldilocks.zero := by
    simp [hqj4, hqj3, hqj2, hqj1, VmState.setReg, hstg8.1, hstg8.2.2, zero_add_p (a := StdRam.S13) (by decide), memWrite_same, GoldilocksExt5.embed]
  obtain ⟨j5, stj5, hj5, hsj5, hpcj5, hqj5, hrunj5⟩ := exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6))))) j4 stj4 hpcj4 hstj4e hrunj4
  obtain ⟨j6, stj6, hj6, hsj6, hpcj6, ⟨_, hqj6⟩, hrunj6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6)))))) j5 stj5 hpcj5 trivial hrunj5
  have hstj6 : stj6.r1 = Goldilocks.ofNat 0 ∧ stj6.r3 = Goldilocks.ofNat retPc ∧
      stj6.mem = memWrite (memWrite st0.mem StdRam.S14 (GoldilocksExt5.embed (Goldilocks.ofNat (v / 256)))) StdRam.S13 packed := by
    simp [hqj6, hqj5, hqj4, hqj3, hqj2, hqj1, VmState.setReg, VmState.getReg, hstg8.1, hstg8.2.1, hstg8.2.2,
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := StdRam.S13) (by decide),
      memWrite_ne (show Ram.BLK_CUR_LO ≠ StdRam.S13 by decide), memWrite_ne (show Ram.BLK_CUR_LO ≠ StdRam.S14 by decide),
      memWrite_same, GoldilocksExt5.embed, packed]
    funext a; by_cases ha : a = StdRam.S13 <;> simp [memWrite, ha]
  obtain ⟨k1, stk1, hk1, hsk1, hpck1, ⟨_, hqk1⟩, hrunk1⟩ := exec_loadMem (codeAt_head hc6b) j6 stj6 (by clear * - hpcj6; omega) trivial hrunj6
  obtain ⟨k2, stk2, hk2, hsk2, hpck2, ⟨_, hqk2⟩, hrunk2⟩ := exec_storeMem (codeAt_head (codeAt_tail hc6b)) k1 stk1 hpck1 trivial hrunk1
  obtain ⟨k3, stk3, hk3, hsk3, hpck3, hqk3, hrunk3⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail hc6b))) k2 stk2 hpck2 trivial hrunk2
  obtain ⟨k4, stk4, hk4, hsk4, hpck4, hqk4, hrunk4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc6b)))) k3 stk3 hpck3 trivial hrunk3
  obtain ⟨k5, stk5, hk5, hsk5, hpck5, ⟨_, hqk5⟩, hrunk5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6b))))) k4 stk4 hpck4 trivial hrunk4
  obtain ⟨k6, stk6, hk6, hsk6, hpck6, ⟨_, hqk6⟩, hrunk6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6b)))))) k5 stk5 hpck5 trivial hrunk5
  obtain ⟨m1, stm1, hm1, hsm1, hpcm1, hqm1, hrunm1⟩ := exec_moviNat 3 (codeAt_head hc6c) k6 stk6 (by clear * - hpck6; omega) trivial hrunk6
  obtain ⟨m2, stm2, hm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc6c)) m1 stm1 hpcm1 trivial hrunm1
  obtain ⟨m3, stm3, hm3, hsm3, hpcm3, ⟨_, hqm3⟩, hrunm3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hc6c))) m2 stm2 hpcm2 trivial hrunm2
  obtain ⟨m4, stm4, hm4, hsm4, hpcm4, hqm4, hrunm4⟩ := exec_moviNat 16777216 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hc6c)))) m3 stm3 hpcm3 trivial hrunm3
  obtain ⟨m5, stm5, hm5, hsm5, hpcm5, hqm5, hrunm5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6c))))) m4 stm4 hpcm4 trivial hrunm4
  obtain ⟨m6, stm6, hm6, hsm6, hpcm6, ⟨_, hqm6⟩, hrunm6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc6c)))))) m5 stm5 hpcm5 trivial hrunm5
  have hstm6 : stm6.r1 = Goldilocks.ofNat 0 ∧ stm6.r3 = Goldilocks.ofNat retPc ∧
      stm6.mem = memWrite (memWrite (memWrite (memWrite (memWrite stj6.mem
        Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat (v / 256))))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 3)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 16777216)) := by
    have hS14 : stj6.mem StdRam.S14 = GoldilocksExt5.embed (Goldilocks.ofNat (v / 256)) := by
      rw [hstj6.2.2, memWrite_ne (by decide), memWrite_same]
    simp [hqm6, hqm5, hqm4, hqm3, hqm2, hqm1, hqk6, hqk5, hqk4, hqk3, hqk2, hqk1, hstj6.1, hstj6.2.1, zero_add_p (a := StdRam.S14) (by decide),
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      zero_add_p (a := Ram.BLK_TMP) (by decide), zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide), hS14]
  have hKeep : ∀ a, a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_TMP →
      a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO → a ≠ StdRam.S13 → a ≠ StdRam.S14 →
      stm6.mem a = st0.mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    rw [hstm6.2.2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4, memWrite_ne h5,
        hstj6.2.2, memWrite_ne h6, memWrite_ne h7]
  obtain ⟨fC, stC, hfC, hsC, hpcC, hResC, hrunC⟩ :=
    exec_pu32_commit_hi (biw := 7) hv hLen hret (Or.inr (Or.inr rfl)) hBiw7 hWidxLt15 hcCommit hInv hSP rfl
      m6 stm6 (by clear * - hpcm6; omega)
      ⟨hstm6.1, hstm6.2.1,
       by rw [hKeep Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSP],
       hKeep Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_TOTAL_BYTES (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hKeep Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       fun w hw => hKeep (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
         (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_TMP; omega)
         (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)
         (by unfold Ram.BLK_W StdRam.S13; omega) (by unfold Ram.BLK_W StdRam.S14; omega),
       by rw [hstm6.2.2, memWrite_ne (by decide), memWrite_same],
       by rw [hstm6.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hstm6.2.2, memWrite_same]; rfl,
       by rw [hstm6.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]; rfl,
       by rw [hstm6.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hstm6.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hstj6.2.2, memWrite_same]; rfl,
       fun a ha => by
         have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
         exact hKeep a (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
           (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
           (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => ha (Or.inr (Or.inr h)))
           (fun h => h1 (by simp [B2StreamFootprint, h]))⟩ hrunm6
  exact ⟨fC, stC,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hj1 hj2 hj3 hj4 hj5 hj6 hk1 hk2 hk3 hk4 hk5 hk6 hm1 hm2 hm3 hm4 hm5 hm6 hfC; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsg8 hsj1 hsj2 hsj3 hsj4 hsj5 hsj6 hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsm1 hsm2 hsm3 hsm4 hsm5 hsm6 hsC; omega,
    hpcC, hResC, hrunC⟩

/-! ## 4. Main Certified `sub_b2_push_u32_le` & Macro Theorems -/

/-- **Certified `sub_b2_push_u32_le` (`423` instrs, exact `469e747` PC `22206..22629`):**
Appends `Wire.encU32 v` (`v < 2^32`, passed in `ARG0`) to `B2StreamInv` at ANY byte alignment `biw = 0..7`
and ANY buffer occupancy `widx = 0..16`, preserving all RAM outside `B2PushWordFootprint sp` (`< 224`)! -/
theorem exec_subB2PushU32Le {pc pushBytePc flushPc zeroPc feed8Pc feed5Pc retPc sp domId v : Nat}
    {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32) (hret : retPc < Goldilocks.order)
    (hpcOrd : pc + 423 < Goldilocks.order) (hpbOrd : pushBytePc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hcode : CodeAt prog pc (emitSubB2PushU32Le pc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat v) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg, hhOrd, hInv⟩ hrun0
  have hlen := emitSubB2PushU32Le_length pc pushBytePc
  unfold emitSubB2PushU32Le at hcode hlen
  have ⟨p9, hcUnal, l9⟩ := codeAt_peel_r hcode hlen (nx := 354) (ny := 69) (emitPu32Unaligned_length _)
  have ⟨p8, hcComm, l8⟩ := codeAt_peel_r p9 l9 (nx := 340) (ny := 14) emitPu32CommitHi_length
  have ⟨p7, hcBiw7, l7⟩ := codeAt_peel_r p8 l8 (nx := 307) (ny := 33) emitPu32Biw7_length
  have ⟨p6, hcBiw6, l6⟩ := codeAt_peel_r p7 l7 (nx := 260) (ny := 47) (emitPu32Biw6_length _)
  have ⟨p5, hcBiw5, l5⟩ := codeAt_peel_r p6 l6 (nx := 204) (ny := 56) (emitPu32Biw5_length _)
  have ⟨p4, hcBiw4, l4⟩ := codeAt_peel_r p5 l5 (nx := 174) (ny := 30) emitPu32Biw4_length
  have ⟨p3, hcBiw3, l3⟩ := codeAt_peel_r p4 l4 (nx := 145) (ny := 29) emitPu32Biw3_length
  have ⟨p2, hcBiw2, l2⟩ := codeAt_peel_r p3 l3 (nx := 100) (ny := 45) emitPu32Biw2_length
  have ⟨p1, hcBiw1, l1⟩ := codeAt_peel_r p2 l2 (nx := 47) (ny := 53) emitPu32Biw1_length
  have ⟨hcDisp, hcBiw0, lD⟩ := codeAt_peel_r p1 l1 (nx := 28) (ny := 19) (emitPu32Biw0_length _)
  clear hcode hlen p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  unfold emitPu32Dispatch at hcDisp lD
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_ne0_len (by decide)
  have ⟨d2, hcD57, ld2⟩ := codeAt_peel_r hcDisp lD (nx := 21) (ny := 7) rfl
  have ⟨d1, hcDSR2, ld1⟩ := codeAt_peel_r d2 ld2 (nx := 19) (ny := 2) hSR
  have ⟨hcDSR1, hcD17, _⟩ := codeAt_peel_r d1 ld1 (nx := 2) (ny := 17) rfl
  clear hcDisp lD d2 ld2 d1 ld1 hSR
  have ⟨hcD04, hcD13⟩ := codeAt_split (show CodeAt prog (pc + 2)
      ([insLoadMem Ram.BLK_BYTE_IN_WORD, insMovFromR0 2, insBeq 1 (pc + 28),
        insMoviNat 4, insBeq 2 (pc + 174), insMoviNat 1, insBeq 2 (pc + 47),
        insMoviNat 2, insBeq 2 (pc + 100), insMoviNat 3, insBeq 2 (pc + 145)] ++
       [insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 1, insMoviNat 15, insBeq 1 (pc + 354),
        insMoviNat 16, insBeq 1 (pc + 354)]) from hcD17) (n := 11)
  set rem := bs.length - 128 * b2NumFull bs.length
  set widx := rem / 8
  set biw := rem % 8
  have hbiwLt : biw < 8 := Nat.mod_lt _ (by decide)
  have hle128 : rem ≤ 128 := by unfold rem b2NumFull; split <;> omega
  have hwLe16 : widx ≤ 16 := by omega
  obtain ⟨f0, st0', hf0, hs0, hpc0, hq0, hrun0'⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcDSR1 fuel st0 hpc trivial hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcD04) f0 st0' hpc0 trivial hrun0'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcD04)) f1 st1 hpc1 trivial hrun1
  have hst2 : st2.r0 = Goldilocks.ofNat biw ∧ st2.r1 = Goldilocks.ofNat 0 ∧ st2.r2 = Goldilocks.ofNat biw ∧
      st2.r3 = Goldilocks.ofNat retPc ∧ st2.mem = st0.mem := by
    rw [hq2, hq1, hq0]; simp [VmState.setReg, hr3, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      hInv.2.2.2.2.2.2.1, GoldilocksExt5.embed]; rfl
  obtain ⟨f3, st3, hf3, hs3, hrun3, hbr0⟩ :=
    exec_beq_split (rs := 1) (target := pc + 28) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail hcD04))) hpc2 hrun2
  rcases hbr0 with ⟨heq0, hst3⟩ | ⟨hne0, hst3⟩
  · -- `biw = 0`:
    simp only [VmState.getReg, hst2.1, hst2.2.1] at heq0
    have hbiw0 : biw = 0 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) heq0
    obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
      exec_pu32_biw0 hv hLen hret hpcOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hbiw0 hcBiw0 hcUnal hPB hFlush hZero hFeed8 hFeed5
        f3 st3 (by rw [hst3])
        ⟨by rw [hst3, hst2.2.1], by rw [hst3, hst2.2.2.2.1], by rw [hst3, hst2.2.2.2.2, hSP],
         by rw [hst3, hst2.2.2.2.2, hArg], by rw [hst3, hst2.2.2.2.2]; exact hhOrd, by rw [hst3, hst2.2.2.2.2]; exact hInv⟩ hrun3
    exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hfR; omega, by clear * - hs0 hs1 hs2 hs3 hsR; omega,
      hpcR, ⟨hRes.1, by rw [hst3, hst2.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
        fun a ha => by rw [hRes.2.2.2 a ha, hst3, hst2.2.2.2.2]⟩, hrunR⟩
  · -- `biw ≠ 0`: check `4`, `1`, `2`, `3`:
    have hc4 := codeAt_tail (codeAt_tail (codeAt_tail hcD04))
    obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_moviNat 4 (codeAt_head hc4) f3 st3 (by rw [hst3]) trivial hrun3
    obtain ⟨f5, st5, hf5, hs5, hrun5, hbr4⟩ := exec_beq_split (rs := 2) (target := pc + 174) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hc4)) hpc4 hrun4
    rcases hbr4 with ⟨heq4, hst5⟩ | ⟨hne4, hst5⟩
    · simp only [VmState.getReg, hq4, hst3, hst2.2.2.1] at heq4
      have hbiw4 : biw = 4 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq4).symm
      obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
        exec_pu32_biw4 hv hLen hret hbiw4 hcBiw4 f5 st5 (by rw [hst5])
          ⟨by rw [hst5, hq4, hst3, hst2.2.1], by rw [hst5, hq4, hst3, hst2.2.2.2.1],
           by rw [hst5, hq4, hst3, hst2.2.2.2.2, hSP], by rw [hst5, hq4, hst3, hst2.2.2.2.2, hArg],
           by rw [hst5, hq4, hst3, hst2.2.2.2.2]; exact hInv⟩ hrun5
      exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hfR; omega, by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hsR; omega,
        hpcR, ⟨hRes.1, by rw [hst5, hq4, hst3, hst2.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
          fun a ha => by rw [hRes.2.2.2 a ha, hst5, hq4, hst3, hst2.2.2.2.2]⟩, hrunR⟩
    · have hc1 := codeAt_tail (codeAt_tail hc4)
      obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_moviNat 1 (codeAt_head hc1) f5 st5 (by rw [hst5]) trivial hrun5
      obtain ⟨f7, st7, hf7, hs7, hrun7, hbr1⟩ := exec_beq_split (rs := 2) (target := pc + 47) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hc1)) hpc6 hrun6
      rcases hbr1 with ⟨heq1, hst7⟩ | ⟨hne1, hst7⟩
      · simp only [VmState.getReg, hq6, hst5, hq4, hst3, hst2.2.2.1] at heq1
        have hbiw1 : biw = 1 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq1).symm
        obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
          exec_pu32_biw1 hv hLen hret hbiw1 hcBiw1 f7 st7 (by rw [hst7])
            ⟨by rw [hst7, hq6, hst5, hq4, hst3, hst2.2.1], by rw [hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.1],
             by rw [hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2, hSP], by rw [hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2, hArg],
             by rw [hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2]; exact hInv⟩ hrun7
        exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hfR; omega,
          by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hsR; omega,
          hpcR, ⟨hRes.1, by rw [hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
            fun a ha => by rw [hRes.2.2.2 a ha, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2]⟩, hrunR⟩
      · have hc2 := codeAt_tail (codeAt_tail hc1)
        obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_moviNat 2 (codeAt_head hc2) f7 st7 (by rw [hst7]) trivial hrun7
        obtain ⟨f9, st9, hf9, hs9, hrun9, hbr2⟩ := exec_beq_split (rs := 2) (target := pc + 100) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hc2)) hpc8 hrun8
        rcases hbr2 with ⟨heq2, hst9⟩ | ⟨hne2, hst9⟩
        · simp only [VmState.getReg, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.1] at heq2
          have hbiw2 : biw = 2 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq2).symm
          obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
            exec_pu32_biw2 hv hLen hret hbiw2 hcBiw2 f9 st9 (by rw [hst9])
              ⟨by rw [hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.1],
               by rw [hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.1],
               by rw [hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2, hSP],
               by rw [hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2, hArg],
               by rw [hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2]; exact hInv⟩ hrun9
          exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hfR; omega,
            by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hsR; omega,
            hpcR, ⟨hRes.1, by rw [hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
              fun a ha => by rw [hRes.2.2.2 a ha, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2]⟩, hrunR⟩
        · have hc3 := codeAt_tail (codeAt_tail hc2)
          obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ := exec_moviNat 3 (codeAt_head hc3) f9 st9 (by rw [hst9]) trivial hrun9
          obtain ⟨f11, st11, hf11, hs11, hrun11, hbr3⟩ := exec_beq_split (rs := 2) (target := pc + 145) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hc3)) hpc10 hrun10
          rcases hbr3 with ⟨heq3, hst11⟩ | ⟨hne3, hst11⟩
          · simp only [VmState.getReg, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.1] at heq3
            have hbiw3 : biw = 3 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq3).symm
            obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
              exec_pu32_biw3 hv hLen hret hbiw3 hcBiw3 f11 st11 (by rw [hst11])
                ⟨by rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.1],
                 by rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.1],
                 by rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2, hSP],
                 by rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2, hArg],
                 by rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2]; exact hInv⟩ hrun11
            exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hfR; omega,
              by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsR; omega,
              hpcR, ⟨hRes.1, by rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                fun a ha => by rw [hRes.2.2.2 a ha, hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3, hst2.2.2.2.2]⟩, hrunR⟩
          · -- `biw ∈ {5, 6, 7}`: check `widx == 15` / `widx == 16`!
            have hst11Eq : st11.r1 = Goldilocks.ofNat 0 ∧ st11.r2 = Goldilocks.ofNat biw ∧
                st11.r3 = Goldilocks.ofNat retPc ∧ st11.mem = st0.mem := by
              rw [hst11, hq10, hst9, hq8, hst7, hq6, hst5, hq4, hst3]; exact ⟨hst2.2.1, hst2.2.2.1, hst2.2.2.2.1, hst2.2.2.2.2⟩
            obtain ⟨g1, stg1, hg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hcD13) f11 st11 (by rw [hst11]) trivial hrun11
            obtain ⟨g2, stg2, hg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcD13)) g1 stg1 hpcg1 trivial hrung1
            obtain ⟨g3, stg3, hg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_moviNat 15 (codeAt_head (codeAt_tail (codeAt_tail hcD13))) g2 stg2 hpcg2 trivial hrung2
            have hstg3 : stg3.r0 = Goldilocks.ofNat 15 ∧ stg3.r1 = Goldilocks.ofNat widx ∧
                stg3.r2 = Goldilocks.ofNat biw ∧ stg3.r3 = Goldilocks.ofNat retPc ∧ stg3.mem = st0.mem := by
              simp only [hqg3, hqg2, hqg1, VmState.setReg, hst11Eq.1, hst11Eq.2.1, hst11Eq.2.2.1, hst11Eq.2.2.2,
                zero_add_p (a := Ram.BLK_WORD_IDX) (by decide), hInv.2.2.2.2.2.1, widx, rem, GoldilocksExt5.embed, and_self]
            obtain ⟨g4, stg4, hg4, hsg4, hrung4, hbr15⟩ :=
              exec_beq_split (rs := 1) (target := pc + 354) (by decide) (by clear * - hpcOrd; omega)
                (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcD13)))) hpcg3 hrung3
            rcases hbr15 with ⟨_, hstg4⟩ | ⟨hne15, hstg4⟩
            · obtain ⟨fU, stU, hfU, hsU, hpcU, hRes, hrunU⟩ :=
                exec_pu32_unaligned hv hLen hret (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi
                  hcUnal hPB hFlush hZero hFeed8 hFeed5 g4 stg4 (by rw [hstg4])
                  ⟨by rw [hstg4, hstg3.2.2.2.1], by rw [hstg4, hstg3.2.2.2.2, hSP], by rw [hstg4, hstg3.2.2.2.2, hArg],
                   by rw [hstg4, hstg3.2.2.2.2]; exact hhOrd, by rw [hstg4, hstg3.2.2.2.2]; exact hInv⟩ hrung4
              exact ⟨fU, stU, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hfU; omega,
                by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsU; omega,
                hpcU, ⟨hRes.1, by rw [hstg4, hstg3.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                  fun a ha => by rw [hRes.2.2.2 a ha, hstg4, hstg3.2.2.2.2]⟩, hrunU⟩
            · simp only [VmState.getReg, hstg3.1, hstg3.2.1] at hne15
              have hwNe15 : widx ≠ 15 := fun h => hne15 (by rw [h])
              have hc16 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcD13)))
              obtain ⟨g5, stg5, hg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_moviNat 16 (codeAt_head hc16) g4 stg4 (by rw [hstg4]) trivial hrung4
              obtain ⟨g6, stg6, hg6, hsg6, hrung6, hbr16⟩ :=
                exec_beq_split (rs := 1) (target := pc + 354) (by decide) (by clear * - hpcOrd; omega)
                  (codeAt_head (codeAt_tail hc16)) hpcg5 hrung5
              rcases hbr16 with ⟨_, hstg6⟩ | ⟨hne16, hstg6⟩
              · obtain ⟨fU, stU, hfU, hsU, hpcU, hRes, hrunU⟩ :=
                  exec_pu32_unaligned hv hLen hret (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi
                    hcUnal hPB hFlush hZero hFeed8 hFeed5 g6 stg6 (by rw [hstg6])
                    ⟨by rw [hstg6, hqg5, hstg4, hstg3.2.2.2.1], by rw [hstg6, hqg5, hstg4, hstg3.2.2.2.2, hSP],
                     by rw [hstg6, hqg5, hstg4, hstg3.2.2.2.2, hArg], by rw [hstg6, hqg5, hstg4, hstg3.2.2.2.2]; exact hhOrd,
                     by rw [hstg6, hqg5, hstg4, hstg3.2.2.2.2]; exact hInv⟩ hrung6
                exact ⟨fU, stU, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hg5 hg6 hfU; omega,
                  by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsU; omega,
                  hpcU, ⟨hRes.1, by rw [hstg6, hqg5, hstg4, hstg3.2.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                    fun a ha => by rw [hRes.2.2.2 a ha, hstg6, hqg5, hstg4, hstg3.2.2.2.2]⟩, hrunU⟩
              · simp only [VmState.getReg, hqg5, hstg4, hstg3.2.1] at hne16
                have hwNe16 : widx ≠ 16 := fun h => hne16 (by rw [h])
                have hwLt15 : widx < 15 := by omega
                obtain ⟨g7, stg7, hg7, hsg7, hpcg7, hqg7, hrung7⟩ :=
                  exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcDSR2 g6 stg6 (by rw [hstg6]) trivial hrung6
                have hstg7 : stg7.r1 = Goldilocks.ofNat 0 ∧ stg7.r2 = Goldilocks.ofNat biw ∧
                    stg7.r3 = Goldilocks.ofNat retPc ∧ stg7.mem = st0.mem := by
                  simp only [hqg7, hstg6, hqg5, hstg4, hstg3.2.2.1, hstg3.2.2.2.1, hstg3.2.2.2.2, VmState.setReg, and_self]
                obtain ⟨j1, stj1, hj1, hsj1, hpcj1, hqj1, hrunj1⟩ := exec_moviNat 5 (codeAt_head hcD57) g7 stg7 hpcg7 trivial hrung7
                obtain ⟨j2, stj2, hj2, hsj2, hrunj2, hbr5⟩ := exec_beq_split (rs := 2) (target := pc + 204) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hcD57)) hpcj1 hrunj1
                rcases hbr5 with ⟨heq5, hstj2⟩ | ⟨hne5, hstj2⟩
                · simp only [VmState.getReg, hqj1, hstg7.2.1] at heq5
                  have hbiw5 : biw = 5 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq5).symm
                  obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
                    exec_pu32_biw5 hv hLen hret hpcOrd hbiw5 hwLt15 hcBiw5 hcComm j2 stj2 (by rw [hstj2])
                      ⟨by rw [hstj2, hqj1, hstg7.1], by rw [hstj2, hqj1, hstg7.2.2.1],
                       by rw [hstj2, hqj1, hstg7.2.2.2, hSP], by rw [hstj2, hqj1, hstg7.2.2.2, hArg],
                       by rw [hstj2, hqj1, hstg7.2.2.2]; exact hInv⟩ hrunj2
                  exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hj1 hj2 hfR; omega,
                    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsj1 hsj2 hsR; omega,
                    hpcR, ⟨hRes.1, by rw [hstj2, hqj1, hstg7.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                      fun a ha => by rw [hRes.2.2.2 a ha, hstj2, hqj1, hstg7.2.2.2]⟩, hrunR⟩
                · have hc6 := codeAt_tail (codeAt_tail hcD57)
                  obtain ⟨j3, stj3, hj3, hsj3, hpcj3, hqj3, hrunj3⟩ := exec_moviNat 6 (codeAt_head hc6) j2 stj2 (by rw [hstj2]) trivial hrunj2
                  obtain ⟨j4, stj4, hj4, hsj4, hrunj4, hbr6⟩ := exec_beq_split (rs := 2) (target := pc + 260) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hc6)) hpcj3 hrunj3
                  rcases hbr6 with ⟨heq6, hstj4⟩ | ⟨hne6, hstj4⟩
                  · simp only [VmState.getReg, hqj3, hstj2, hqj1, hstg7.2.1] at heq6
                    have hbiw6 : biw = 6 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq6).symm
                    obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
                      exec_pu32_biw6 hv hLen hret hpcOrd hbiw6 hwLt15 hcBiw6 hcComm j4 stj4 (by rw [hstj4])
                        ⟨by rw [hstj4, hqj3, hstj2, hqj1, hstg7.1], by rw [hstj4, hqj3, hstj2, hqj1, hstg7.2.2.1],
                         by rw [hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2, hSP], by rw [hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2, hArg],
                         by rw [hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]; exact hInv⟩ hrunj4
                    exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hj1 hj2 hj3 hj4 hfR; omega,
                      by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsj1 hsj2 hsj3 hsj4 hsR; omega,
                      hpcR, ⟨hRes.1, by rw [hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                        fun a ha => by rw [hRes.2.2.2 a ha, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]⟩, hrunR⟩
                  · have hc7 := codeAt_tail (codeAt_tail hc6)
                    obtain ⟨j5, stj5, hj5, hsj5, hpcj5, hqj5, hrunj5⟩ := exec_moviNat 7 (codeAt_head hc7) j4 stj4 (by rw [hstj4]) trivial hrunj4
                    obtain ⟨j6, stj6, hj6, hsj6, hrunj6, hbr7⟩ := exec_beq_split (rs := 2) (target := pc + 307) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hc7)) hpcj5 hrunj5
                    rcases hbr7 with ⟨heq7, hstj6⟩ | ⟨hne7, hstj6⟩
                    · simp only [VmState.getReg, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.1] at heq7
                      have hbiw7 : biw = 7 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) heq7).symm
                      obtain ⟨fR, stR, hfR, hsR, hpcR, hRes, hrunR⟩ :=
                        exec_pu32_biw7 hv hLen hret hbiw7 hwLt15 hcBiw7 hcComm j6 stj6 (by rw [hstj6])
                          ⟨by rw [hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.1],
                           by rw [hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.1],
                           by rw [hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2, hSP],
                           by rw [hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2, hArg],
                           by rw [hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]; exact hInv⟩ hrunj6
                      exact ⟨fR, stR, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hj1 hj2 hj3 hj4 hj5 hj6 hfR; omega,
                        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsj1 hsj2 hsj3 hsj4 hsj5 hsj6 hsR; omega,
                        hpcR, ⟨hRes.1, by rw [hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                          fun a ha => by rw [hRes.2.2.2 a ha, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]⟩, hrunR⟩
                    · -- Impossible (`biw < 8` and `biw ∉ {0..7}`), still handled cleanly by jumping to `unaligned`!
                      obtain ⟨j7, stj7, hj7, hsj7, hpcj7, hqj7, hrunj7⟩ :=
                        exec_jmp (target := pc + 354) (by clear * - hpcOrd; omega)
                          (codeAt_head (codeAt_tail (codeAt_tail hc7))) j6 stj6 (by rw [hstj6]) trivial hrunj6
                      obtain ⟨fU, stU, hfU, hsU, hpcU, hRes, hrunU⟩ :=
                        exec_pu32_unaligned hv hLen hret (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi
                          hcUnal hPB hFlush hZero hFeed8 hFeed5 j7 stj7 hpcj7
                          ⟨by rw [hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.1],
                           by rw [hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2, hSP],
                           by rw [hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2, hArg],
                           by rw [hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]; exact hhOrd,
                           by rw [hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]; exact hInv⟩ hrunj7
                      exact ⟨fU, stU, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hfU; omega,
                        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsj1 hsj2 hsj3 hsj4 hsj5 hsj6 hsj7 hsU; omega,
                        hpcU, ⟨hRes.1, by rw [hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2] at hRes; exact hRes.2.1, hRes.2.2.1,
                          fun a ha => by rw [hRes.2.2.2 a ha, hqj7, hstj6, hqj5, hstj4, hqj3, hstj2, hqj1, hstg7.2.2.2]⟩, hrunU⟩

/-- **Certified `emitB2PushU32Imm` (`7` instrs):** appends `Wire.encU32 v` (`v < 2^32`) to `B2StreamInv`. -/
theorem exec_emitB2PushU32Imm {pc pushU32Pc pushBytePc flushPc zeroPc feed8Pc feed5Pc sp domId v : Nat}
    {bs : List UInt8}
    (hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hpcOrd : pc + 7 < Goldilocks.order) (hpu32Ord : pushU32Pc + 423 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hcode : CodeAt prog pc (emitB2PushU32Imm v pushU32Pc))
    (hPU32 : CodeAt prog pushU32Pc (emitSubB2PushU32Le pushU32Pc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 7)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hInv⟩ hrun0
  have hlen := emitB2PushU32Imm_length v pushU32Pc
  unfold emitB2PushU32Imm at hcode hlen
  have ⟨p1, hcJal, l1⟩ := codeAt_peel_r hcode hlen (nx := 6) (ny := 1) rfl
  have ⟨hcM, hcSt, _⟩ := codeAt_peel_r p1 l1 (nx := 1) (ny := 5) (by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg])
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_moviNat v (codeAt_head hcM) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_jal (pc := pc + 6) (target := pushU32Pc) (by clear * - hpu32Ord; omega) (codeAt_head hcJal) f1 sta1 hpc1 trivial hruna1
  have hsa2 : sta2.r3 = Goldilocks.ofNat (pc + 7) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat v)) := by
    simp only [hq2, hq1, hq0, and_self]
  have hInv2 : B2StreamInv tape sta2.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by rw [hsa2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f3, sta3, hf3, hs3, hpc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hruna3⟩ :=
    exec_subB2PushU32Le (pc := pushU32Pc) (pushBytePc := pushBytePc) (flushPc := flushPc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := pc + 7)
      (sp := sp) (domId := domId) (v := v) (bs := bs)
      hv hLen (by clear * - hpcOrd; omega) hpu32Ord hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi
      hPU32 hPB hFlush hZero hFeed8 hFeed5 f2 sta2 hpc2
      ⟨hsa2.1, by rw [hsa2.2, memWrite_ne (by decide), hSP], by rw [hsa2.2, memWrite_same],
       by rw [hsa2.2, memWrite_ne (by decide)]; exact hhOrd, hInv2⟩ hruna2
  exact ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
    hpc3, ⟨hSP3, by rw [hsa2.2, memWrite_ne (by decide)] at hB3; exact hB3, hInv3,
      fun a ha => by rw [hFr3 a ha, hsa2.2, memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inl h))))]⟩, hruna3⟩

/-- **Certified `emitB2PushU32Addr` (`9` instrs):** appends `Wire.encU32 (st0.mem addr).c0.toNat` (`< 2^32`) to `B2StreamInv`. -/
theorem exec_emitB2PushU32Addr {pc addr pushU32Pc pushBytePc flushPc zeroPc feed8Pc feed5Pc sp domId v : Nat}
    {bs : List UInt8}
    (hv : v < 2 ^ 32) (haddr : addr < Goldilocks.order) (hLen : bs.length + 4 < 2 ^ 32)
    (hpcOrd : pc + 9 < Goldilocks.order) (hpu32Ord : pushU32Pc + 423 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hcode : CodeAt prog pc (emitB2PushU32Addr addr pushU32Pc))
    (hPU32 : CodeAt prog pushU32Pc (emitSubB2PushU32Le pushU32Pc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st.mem addr).c0 = Goldilocks.ofNat v ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hVal, hhOrd, hInv⟩ hrun0
  have hlen := emitB2PushU32Addr_length addr pushU32Pc
  unfold emitB2PushU32Addr at hcode hlen
  have ⟨p1, hcJal, l1⟩ := codeAt_peel_r hcode hlen (nx := 8) (ny := 1) rfl
  have ⟨hcLd, hcSt, _⟩ := codeAt_peel_r p1 l1 (nx := 3) (ny := 5) (by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg])
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs haddr hcLd fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_jal (pc := pc + 8) (target := pushU32Pc) (by clear * - hpu32Ord; omega) (codeAt_head hcJal) f1 sta1 hpc1 trivial hruna1
  have hsa2 : sta2.r3 = Goldilocks.ofNat (pc + 9) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat v)) := by
    rw [hq2, hq1, hq0]; simp [hVal]
  have hInv2 : B2StreamInv tape sta2.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by rw [hsa2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f3, sta3, hf3, hs3, hpc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hruna3⟩ :=
    exec_subB2PushU32Le (pc := pushU32Pc) (pushBytePc := pushBytePc) (flushPc := flushPc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := pc + 9)
      (sp := sp) (domId := domId) (v := v) (bs := bs)
      hv hLen (by clear * - hpcOrd; omega) hpu32Ord hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi
      hPU32 hPB hFlush hZero hFeed8 hFeed5 f2 sta2 hpc2
      ⟨hsa2.1, by rw [hsa2.2, memWrite_ne (by decide), hSP], by rw [hsa2.2, memWrite_same],
       by rw [hsa2.2, memWrite_ne (by decide)]; exact hhOrd, hInv2⟩ hruna2
  exact ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
    hpc3, ⟨hSP3, by rw [hsa2.2, memWrite_ne (by decide)] at hB3; exact hB3, hInv3,
      fun a ha => by rw [hFr3 a ha, hsa2.2, memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inl h))))]⟩, hruna3⟩

end PushU32Proofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
