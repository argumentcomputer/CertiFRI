import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.Common

/-!
# Round `1..3` / Terminal Forgery Non-Vacuity (`whirForgeTransparent_round1_to_term_nonvacuous`, `P0-1`)

Constructs a concrete collision-free database `emptyDB` (`¬ DbHasCollision whirObs emptyDB`),
`(nvEvalPoint, nvTargetsR1)`, and `19,940`-byte proof `nvProofR1` at locked
`v7JParams .transparent` where executable `verifyTransparentMultiWith (whirOracleOfDb emptyDB)`
accepts, Round `0` exits with `claimAfter0 = 1 ≠ 0` (dropped `1 ↦ 0` in Round `1` step `0`),
no valid committed transparent opening exists, every Round-1 Johnson candidate fails the
obsolete Pass-2 `round1EntryClaim` predicate, and `WhirForgeTransparent` holds.

Strict axiom fence `⊆ [propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Proof `nvProofR1` & Symbolic `TwoCursor` Reads -/

def nvScOneZero : ByteArray := nvExt5Bytes GoldilocksExt5.one ++ nvZeroBytes 40

theorem nvScOneZero_size : nvScOneZero.size = 80 := by
  unfold nvScOneZero; rw [byteArray_size_append_eq, nvExt5Bytes_size, nvZeroBytes_size]

def nvScOneZero3 : ByteArray := (nvScOneZero ++ nvScOneZero) ++ nvScOneZero

theorem nvScOneZero3_size : nvScOneZero3.size = 240 := by
  unfold nvScOneZero3
  rw [byteArray_size_append_eq, byteArray_size_append_eq, nvScOneZero_size]

/-- Concrete 19,940-byte Round-1..Terminal forgery proof on `emptyDB`:
* `[0..4)`: transparent header `[0xF9, 0x04, 0x00, 0x06]`
* `[4..148)`: `144` zero bytes (`root0 = zeroDigest` + 2 zero OOD0 values)
* `[148..388)`: three `(c0 = 1, c2 = 0)` Round-0 sumcheck messages (`claimAfter0 = 1`)
* `[388..13668)`: `13,280` zero bytes (Round-1 step `0` reads `(0, 0)` dropping claim `1 ↦ 0`; rest all `0`)
* `[13668..13988)`: `nvLeaf3Bytes` (`320 B`)
* `[13988..19940)`: `5,952` zero bytes (Rounds `2, 1, 0` back-cursor openings) -/
def nvProofR1 : ByteArray :=
  ((((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3) ++
    nvZeroBytes (13668 - 388)) ++ nvLeaf3Bytes) ++ nvZeroBytes (19940 - 13988)

private theorem nvProofR1_prefix_sizes :
    (transparentHeaderPrefix ++ nvZeroBytes 144).size = 148 ∧
    ((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3).size = 388 ∧
    (((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3) ++
      nvZeroBytes (13668 - 388)).size = 13668 ∧
    ((((transparentHeaderPrefix ++ nvZeroBytes 144) ++ nvScOneZero3) ++
      nvZeroBytes (13668 - 388)) ++ nvLeaf3Bytes).size = 13988 := by
  have h1 : transparentHeaderPrefix.size = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [byteArray_size_append_eq, nvZeroBytes_size, h1]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, nvZeroBytes_size, nvScOneZero3_size, h1]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, byteArray_size_append_eq,
      nvZeroBytes_size, nvScOneZero3_size, nvZeroBytes_size, h1]
  · rw [byteArray_size_append_eq, byteArray_size_append_eq, byteArray_size_append_eq,
      byteArray_size_append_eq, nvZeroBytes_size, nvScOneZero3_size, nvZeroBytes_size,
      nvLeaf3Bytes_size, h1]

theorem nvProofR1_size : nvProofR1.size = 19940 := by
  unfold nvProofR1
  rw [byteArray_size_append_eq, nvProofR1_prefix_sizes.2.2.2, nvZeroBytes_size]

private theorem nvProofR1_byte_zero {i : Nat}
    (hi : (4 ≤ i ∧ i < 148) ∨ (388 ≤ i ∧ i < 13668) ∨ (13988 ≤ i ∧ i < 19940)) :
    nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) = 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  have hdata : nvProofR1.data = p4.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p4 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
      (p4.data ++ (nvZeroBytes (19940 - 13988)).data)[i]'(by rw [← hdata, ← ByteArray.size, nvProofR1_size]; omega) := by
    congr 1
  rw [hidx]
  rcases hi with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rw [Array.getElem_append_left (by change i < p4.size; omega)]
    have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hi4 : p4.data[i]'(by change i < p4.size; omega) =
        (p3.data ++ nvLeaf3Bytes.data)[i]'(by rw [← h4]; change i < p4.size; omega) := by congr 1
    rw [hi4, Array.getElem_append_left (by change i < p3.size; omega)]
    have h3 : p3.data = p2.data ++ (nvZeroBytes (13668 - 388)).data := ByteArray.data_append ..
    have hi3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ (nvZeroBytes (13668 - 388)).data)[i]'(by rw [← h3]; change i < p3.size; omega) := by congr 1
    rw [hi3, Array.getElem_append_left (by change i < p2.size; omega)]
    have h2 : p2.data = p1.data ++ nvScOneZero3.data := ByteArray.data_append ..
    have hi2 : p2.data[i]'(by change i < p2.size; omega) =
        (p1.data ++ nvScOneZero3.data)[i]'(by rw [← h2]; change i < p2.size; omega) := by congr 1
    rw [hi2, Array.getElem_append_left (by change i < p1.size; omega)]
    have h1 : p1.data = transparentHeaderPrefix.data ++ (nvZeroBytes 144).data := ByteArray.data_append ..
    have hi1 : p1.data[i]'(by change i < p1.size; omega) =
        (transparentHeaderPrefix.data ++ (nvZeroBytes 144).data)[i]'(by rw [← h1]; change i < p1.size; omega) := by congr 1
    rw [hi1, Array.getElem_append_right (by change transparentHeaderPrefix.size ≤ i; exact hlo)]
    simp [nvZeroBytes]
  · rw [Array.getElem_append_left (by change i < p4.size; omega)]
    have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hi4 : p4.data[i]'(by change i < p4.size; omega) =
        (p3.data ++ nvLeaf3Bytes.data)[i]'(by rw [← h4]; change i < p4.size; omega) := by congr 1
    rw [hi4, Array.getElem_append_left (by change i < p3.size; omega)]
    have h3 : p3.data = p2.data ++ (nvZeroBytes (13668 - 388)).data := ByteArray.data_append ..
    have hi3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ (nvZeroBytes (13668 - 388)).data)[i]'(by rw [← h3]; change i < p3.size; omega) := by congr 1
    rw [hi3, Array.getElem_append_right (by change p2.size ≤ i; omega)]
    simp [nvZeroBytes]
  · rw [Array.getElem_append_right (by change p4.size ≤ i; omega)]
    simp [nvZeroBytes]

private theorem nvProofR1_get!_scSlice (k : Nat) (hk : k < 3) (j : Nat) (hj : j < 80) :
    nvProofR1.get! (148 + 80 * k + j) = nvScOneZero.get! j := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  have hlt : 148 + 80 * k + j < 19940 := by omega
  rw [show nvProofR1 = p4 ++ nvZeroBytes (19940 - 13988) from rfl,
    byteArray_get!_append p4 _ _ (by rw [hs4, nvZeroBytes_size]; omega),
    ite_eq_left (by omega : 148 + 80 * k + j < p4.size),
    show p4 = p3 ++ nvLeaf3Bytes from rfl,
    byteArray_get!_append p3 _ _ (by rw [hs3, nvLeaf3Bytes_size]; omega),
    ite_eq_left (by omega : 148 + 80 * k + j < p3.size),
    show p3 = p2 ++ nvZeroBytes (13668 - 388) from rfl,
    byteArray_get!_append p2 _ _ (by rw [hs2, nvZeroBytes_size]; omega),
    ite_eq_left (by omega : 148 + 80 * k + j < p2.size),
    show p2 = p1 ++ nvScOneZero3 from rfl,
    byteArray_get!_append p1 _ _ (by rw [hs1, nvScOneZero3_size]; omega),
    ite_eq_right (by omega : ¬ 148 + 80 * k + j < p1.size),
    show 148 + 80 * k + j - p1.size = 80 * k + j by omega]
  unfold nvScOneZero3
  rw [byteArray_get!_append (nvScOneZero ++ nvScOneZero) nvScOneZero _
    (by rw [byteArray_size_append_eq, nvScOneZero_size]; omega)]
  have h2sz : (nvScOneZero ++ nvScOneZero).size = 160 := by
    rw [byteArray_size_append_eq, nvScOneZero_size]
  split_ifs with h160
  · rw [byteArray_get!_append nvScOneZero nvScOneZero _ (by rw [nvScOneZero_size]; omega),
      nvScOneZero_size]
    split_ifs <;> exact congrArg nvScOneZero.get! (by omega)
  · rw [h2sz]; exact congrArg nvScOneZero.get! (by omega)

theorem nvProofR1_extract_zero {lo hi : Nat}
    (hr : (4 ≤ lo ∧ hi ≤ 148) ∨ (388 ≤ lo ∧ hi ≤ 13668) ∨ (13988 ≤ lo ∧ hi ≤ 19940)) :
    nvProofR1.extract lo hi = nvZeroBytes (hi - lo) := by
  refine byteArray_extract_eq_of_getElem (by rw [nvProofR1_size]; omega) (by rw [nvZeroBytes_size]) ?_
  intro i hi1
  rw [nvZeroBytes_size] at hi1
  rw [nvProofR1_byte_zero (by omega)]
  simp [nvZeroBytes]

theorem nvProofR1_extract_leaf3 : nvProofR1.extract 13668 13988 = nvLeaf3Bytes := by
  obtain ⟨_, _, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  refine byteArray_extract_eq_of_getElem (by rw [nvProofR1_size]; decide) (by rw [nvLeaf3Bytes_size]) ?_
  intro i hi2
  have hlt : i < 320 := by rw [nvLeaf3Bytes_size] at hi2; exact hi2
  have hdata : nvProofR1.data = p4.data ++ (nvZeroBytes (19940 - 13988)).data := by
    change (p4 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
  have hidx : nvProofR1.data[13668 + i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
      (p4.data ++ (nvZeroBytes (19940 - 13988)).data)[13668 + i]'(by rw [← hdata, ← ByteArray.size, nvProofR1_size]; omega) := by
    congr 1
  rw [hidx, Array.getElem_append_left (by change 13668 + i < p4.size; omega)]
  have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
  have hi4 : p4.data[13668 + i]'(by change 13668 + i < p4.size; omega) =
      (p3.data ++ nvLeaf3Bytes.data)[13668 + i]'(by rw [← h4]; change 13668 + i < p4.size; omega) := by
    congr 1
  rw [hi4, Array.getElem_append_right (by change p3.size ≤ 13668 + i; omega)]
  have hk : 13668 + i - p3.data.size = i := by change 13668 + i - p3.size = i; omega
  simp only [hk]

theorem nvProofR1_init :
    TwoCursor.init nvProofR1 = some (.transparent, ⟨nvProofR1, 4, 19940⟩) := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := nvProofR1_prefix_sizes
  set p1 := transparentHeaderPrefix ++ nvZeroBytes 144
  set p2 := p1 ++ nvScOneZero3
  set p3 := p2 ++ nvZeroBytes (13668 - 388)
  set p4 := p3 ++ nvLeaf3Bytes
  have hb : ∀ i (hi : i < 4), nvProofR1[i]! = transparentHeaderPrefix[i]! := fun i hi => by
    rw [getElem!_pos nvProofR1 i (by rw [nvProofR1_size]; omega),
      getElem!_pos transparentHeaderPrefix i (by change i < 4; exact hi)]
    change nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
      transparentHeaderPrefix.data[i]'(by change i < 4; exact hi)
    have hdata : nvProofR1.data = p4.data ++ (nvZeroBytes (19940 - 13988)).data := by
      change (p4 ++ nvZeroBytes (19940 - 13988)).data = _; rw [ByteArray.data_append]
    have hidx : nvProofR1.data[i]'(by rw [← ByteArray.size, nvProofR1_size]; omega) =
        (p4.data ++ (nvZeroBytes (19940 - 13988)).data)[i]'(by rw [← hdata, ← ByteArray.size, nvProofR1_size]; omega) := by
      congr 1
    rw [hidx, Array.getElem_append_left (by change i < p4.size; omega)]
    have h4 : p4.data = p3.data ++ nvLeaf3Bytes.data := ByteArray.data_append ..
    have hi4 : p4.data[i]'(by change i < p4.size; omega) =
        (p3.data ++ nvLeaf3Bytes.data)[i]'(by rw [← h4]; change i < p4.size; omega) := by congr 1
    rw [hi4, Array.getElem_append_left (by change i < p3.size; omega)]
    have h3 : p3.data = p2.data ++ (nvZeroBytes (13668 - 388)).data := ByteArray.data_append ..
    have hi3 : p3.data[i]'(by change i < p3.size; omega) =
        (p2.data ++ (nvZeroBytes (13668 - 388)).data)[i]'(by rw [← h3]; change i < p3.size; omega) := by congr 1
    rw [hi3, Array.getElem_append_left (by change i < p2.size; omega)]
    have h2 : p2.data = p1.data ++ nvScOneZero3.data := ByteArray.data_append ..
    have hi2 : p2.data[i]'(by change i < p2.size; omega) =
        (p1.data ++ nvScOneZero3.data)[i]'(by rw [← h2]; change i < p2.size; omega) := by congr 1
    rw [hi2, Array.getElem_append_left (by change i < p1.size; omega)]
    have h1 : p1.data = transparentHeaderPrefix.data ++ (nvZeroBytes 144).data := ByteArray.data_append ..
    have hi1 : p1.data[i]'(by change i < p1.size; omega) =
        (transparentHeaderPrefix.data ++ (nvZeroBytes 144).data)[i]'(by rw [← h1]; change i < p1.size; omega) := by congr 1
    rw [hi1, Array.getElem_append_left (by change i < transparentHeaderPrefix.size; exact hi)]
  unfold TwoCursor.init
  rw [nvProofR1_size, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  rfl

attribute [irreducible] nvProofR1

theorem nvProofR1_readFrontExt5_zero {f b : Nat}
    (hr : (4 ≤ f ∧ f + 40 ≤ 148) ∨ (388 ≤ f ∧ f + 40 ≤ 13668))
    (hle : f + 40 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProofR1 f b).readFrontExt5 =
      some (⟨nvProofR1, f + 40, b⟩, GoldilocksExt5.zero) :=
  readFrontExt5_zero_of_get! hle (by rw [nvProofR1_size]; exact hb) fun j hj => by
    rw [byteArray_get!_eq_data (by rw [nvProofR1_size]; omega)]
    exact nvProofR1_byte_zero (by omega)

theorem nvProofR1_readFrontExt5_scOne (k : Nat) (hk : k < 3) :
    (TwoCursor.mk nvProofR1 (148 + 80 * k) 19940).readFrontExt5 =
      some (⟨nvProofR1, 148 + 80 * k + 40, 19940⟩, GoldilocksExt5.one) := by
  unfold TwoCursor.readFrontExt5
  have hcond : (148 + 80 * k + 40 ≤ 19940 && 19940 ≤ nvProofR1.size) = true := by
    rw [nvProofR1_size]; simp; omega
  rw [hcond, ite_eq_left rfl]
  have hof : GoldilocksExt5.ofBytesAt? nvProofR1 (148 + 80 * k) = some GoldilocksExt5.one :=
    goldilocksExt5_ofBytesAt?_of_slice nvProofR1 (148 + 80 * k) GoldilocksExt5.one
      (by rw [nvProofR1_size]; omega) fun j hj => by
        rw [nvProofR1_get!_scSlice k hk j (by omega)]
        unfold nvScOneZero
        rw [byteArray_get!_append _ _ j (by rw [nvExt5Bytes_size, nvZeroBytes_size]; omega),
          ite_eq_left (by rw [nvExt5Bytes_size]; exact hj)]
  rw [hof]; rfl

theorem nvProofR1_readFrontExt5_scZero (k : Nat) (hk : k < 3) :
    (TwoCursor.mk nvProofR1 (148 + 80 * k + 40) 19940).readFrontExt5 =
      some (⟨nvProofR1, 148 + 80 * (k + 1), 19940⟩, GoldilocksExt5.zero) := by
  have h := readFrontExt5_zero_of_get! (bs := nvProofR1) (f := 148 + 80 * k + 40) (b := 19940)
    (by omega) (by rw [nvProofR1_size]) fun j hj => by
      rw [show 148 + 80 * k + 40 + j = 148 + 80 * k + (40 + j) by omega,
        nvProofR1_get!_scSlice k hk (40 + j) (by omega)]
      unfold nvScOneZero
      rw [byteArray_get!_append _ _ (40 + j) (by rw [nvExt5Bytes_size, nvZeroBytes_size]; omega),
        ite_eq_right (by rw [nvExt5Bytes_size]; omega), nvExt5Bytes_size,
        show 40 + j - 40 = j by omega,
        byteArray_get!_eq_data (by rw [nvZeroBytes_size]; exact hj)]
      simp [nvZeroBytes]
  simpa only [show 148 + 80 * k + 40 + 40 = 148 + 80 * (k + 1) by omega] using h

theorem nvProofR1_readFrontBase {f b : Nat} (hlo : 388 ≤ f) (hfHi : f + 8 ≤ 13668)
    (hle : f + 8 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProofR1 f b).readFrontBase = some (⟨nvProofR1, f + 8, b⟩, Goldilocks.zero) := by
  unfold TwoCursor.readFrontBase TwoCursor.readFrontU64 TwoCursor.getU64LE
  have hcond : (f + 8 ≤ b && b ≤ nvProofR1.size) = true := by
    rw [nvProofR1_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hw : LittleEndian.word64 nvProofR1 f = 0 := by
    unfold LittleEndian.word64
    have hb_zero : ∀ j < 8, LittleEndian.byteOrZero nvProofR1 (f + j) = 0 := fun j hj => by
      unfold LittleEndian.byteOrZero
      rw [dite_eq_left (by rw [nvProofR1_size]; omega)]
      exact nvProofR1_byte_zero (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have h0 := hb_zero 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hb_zero 1 (by omega), hb_zero 2 (by omega), hb_zero 3 (by omega),
      hb_zero 4 (by omega), hb_zero 5 (by omega), hb_zero 6 (by omega), hb_zero 7 (by omega)]
    decide
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  rw [hw, hc0]; rfl

theorem nvProofR1_readFrontDigest64 {f b : Nat}
    (hr : (4 ≤ f ∧ f + 64 ≤ 148) ∨ (388 ≤ f ∧ f + 64 ≤ 13668))
    (hle : f + 64 ≤ b) (hb : b ≤ 19940) :
    (TwoCursor.mk nvProofR1 f b).readFrontDigest64 =
      some (⟨nvProofR1, f + 64, b⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes
  have hcond : (f + 64 ≤ b && b ≤ nvProofR1.size) = true := by
    rw [nvProofR1_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [nvProofR1_extract_zero (by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩))]
  have hsz : f + 64 - f = 64 := by omega
  rw [hsz]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

theorem nvProofR1_readBackBytes_zero {f b n : Nat}
    (hr : (388 ≤ b - n ∧ b ≤ 13668) ∨ (13988 ≤ b - n ∧ b ≤ 19940)) (hle : f + n ≤ b) :
    (TwoCursor.mk nvProofR1 f b).readBackBytes n = some (⟨nvProofR1, f, b - n⟩, nvZeroBytes n) := by
  have hb : b ≤ 19940 := by omega
  simp only [TwoCursor.readBackBytes, nvProofR1_size, hle, hb, decide_true, Bool.and_self, ↓reduceIte]
  rw [nvProofR1_extract_zero (by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩); exact Or.inr (Or.inr ⟨h1, h2⟩))]
  have hsz : b - (b - n) = n := by omega
  rw [hsz]

theorem nvProofR1_readBackLeaf3 {f : Nat} (hf : f + 320 ≤ 13988) :
    (TwoCursor.mk nvProofR1 f 13988).readBackBytes 320 = some (⟨nvProofR1, f, 13668⟩, nvLeaf3Bytes) := by
  simp only [TwoCursor.readBackBytes, nvProofR1_size, hf, show 13988 ≤ 19940 by decide,
    decide_true, Bool.and_self, ↓reduceIte, show 13988 - 320 = 13668 by rfl]
  rw [nvProofR1_extract_leaf3]

theorem nvProofR1_readBackDigest64 {f b : Nat}
    (hr : (388 ≤ b - 64 ∧ b ≤ 13668) ∨ (13988 ≤ b - 64 ∧ b ≤ 19940)) (hle : f + 64 ≤ b) :
    (TwoCursor.mk nvProofR1 f b).readBackDigest64 =
      some (⟨nvProofR1, f, b - 64⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readBackDigest64
  rw [nvProofR1_readBackBytes_zero hr hle]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

/-! ## 2. Compositional Proof of `nvR1_verify_accepts` -/

private theorem nvR1_readAndVerifyPrunedOpening {f b logLeaves qCount payloadBytes : Nat}
    (hq : 0 < qCount) (hl : 0 < logLeaves) (leaf : ByteArray)
    (hread : (TwoCursor.mk nvProofR1 f b).readBackBytes payloadBytes =
      some (⟨nvProofR1, f, b - payloadBytes⟩, leaf))
    (hsibRange : (388 ≤ b - (payloadBytes + 64 * logLeaves) ∧ b - payloadBytes ≤ 13668) ∨
      (13988 ≤ b - (payloadBytes + 64 * logLeaves) ∧ b - payloadBytes ≤ 19940))
    (hle : f + (payloadBytes + 64 * logLeaves) ≤ b) :
    readAndVerifyPrunedOpeningWith emptyH ⟨nvProofR1, f, b⟩ V7Challenger.zeroDigest logLeaves
      (Array.replicate qCount 0) payloadBytes 0 .whirLeaf =
      some (⟨nvProofR1, f, b - (payloadBytes + 64 * logLeaves)⟩, Array.replicate qCount leaf) := by
  unfold readAndVerifyPrunedOpeningWith
  have hemp : (Array.replicate qCount 0).isEmpty = false := by simp [Array.isEmpty]; omega
  have hall : (Array.replicate qCount 0).all (· < 2 ^ logLeaves) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [Array.getElem_replicate]
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true,
    nv_uniqueSortedIndices_zero hq, nv_countMissingSiblings_zero]
  have happ : leaf ++ ByteArray.empty = leaf := by
    apply ByteArray.ext; apply Array.ext <;> simp
  have hlu : lookupBytes [(0, leaf)] 0 = some leaf := rfl
  simp only [List.forIn_cons, List.forIn_nil, Nat.lt_irrefl, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, hread, happ, Option.pure_def,
    range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin (logLeaves + 1) => (TwoCursor.mk nvProofR1 f (b - payloadBytes - 64 * i.val),
      Array.replicate i.val V7Challenger.zeroDigest))]
  · simp only [Fin.last, Option.bind_some]
    rw [← Array.forIn_toList, Array.toList_replicate,
      list_forIn_option_fin (fun i : Fin ((List.replicate qCount 0).length + 1) =>
        (Array.replicate i.val #[#[leaf]], Array.replicate i.val leaf))]
    · simp only [Fin.last, List.length_replicate, Option.bind_some]
      have hvm := prunedMmcs_verifyMultiBatch_allZero (whirMerkleHasherWith emptyH .whirLeaf)
        (logLeaves := logLeaves) hq leaf V7Challenger.zeroDigest (fun _ => V7Challenger.zeroDigest)
        (by simp [whirMerkleHasherWith, emptyH_hashBytes])
        (fun _ _ => emptyH_compressPair .whirNode _ _) rfl
      rw [hvm, ite_eq_left rfl]
      congr 2; congr 1; omega
    · simp
    · intro i
      dsimp only
      have hget : (List.replicate qCount 0)[i.val]'i.isLt = 0 := List.getElem_replicate _
      rw [hget, hlu]
      simp only [Option.bind_some]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext (array_replicate_push i.val #[#[leaf]]) (array_replicate_push i.val leaf))
  · simp
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < logLeaves := i.isLt
    have hrg : (388 ≤ b - payloadBytes - 64 * i.val - 64 ∧ b - payloadBytes - 64 * i.val ≤ 13668) ∨
        (13988 ≤ b - payloadBytes - 64 * i.val - 64 ∧ b - payloadBytes - 64 * i.val ≤ 19940) := by
      rcases hsibRange with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have hrb := nvProofR1_readBackDigest64 (f := f) (b := b - payloadBytes - 64 * i.val) hrg (by omega)
    rw [hrb, Option.bind_some]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (congrArg (TwoCursor.mk nvProofR1 f) (by omega))
        (array_replicate_push i.val V7Challenger.zeroDigest))

private theorem nvR1_hfq_r0 : ∀ (n : Nat) (acc : Array (GoldilocksExt5 × GoldilocksExt5)),
    n ≤ 100 →
    forIn (m := Option) (List.range n) acc (fun i out =>
      (decodeBaseColsLeaf (Array.replicate 100 nvLeaf0Bytes)[i]! 20 8).bind fun cols =>
        (combineBaseColsLeaf (cols.extract 0 20) GoldilocksExt5.zero 8).bind fun combinedVals =>
          (cosetLeafPoint 25 22 (Array.replicate 100 0)[i]!).bind fun xLeaf =>
            (foldCosetLeaf combinedVals xLeaf (Array.replicate 3 GoldilocksExt5.zero)).bind fun __x =>
              pure (ForInStep.yield (out.push (GoldilocksExt5.embed __x.2, __x.1)))) =
    some (acc ++ Array.replicate n (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  intro n; induction n with
  | zero => intro acc _; simp
  | succ n ih =>
    intro acc hn
    rw [List.range_succ, list_forIn_option_append_of_yield _ (fun i out r hr => by
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        rcases Option.bind_eq_some_iff.mp hr with ⟨_, _, hr⟩
        exact ⟨_, Option.some.inj hr.symm⟩),
      ih acc (by omega), Option.bind_some]
    simp only [List.forIn_cons, List.forIn_nil]
    rw [getElem!_pos _ n (by simp; omega), getElem!_pos _ n (by simp; omega),
      Array.getElem_replicate, Array.getElem_replicate]
    have hdec := nv_decodeBaseColsLeaf_zero 20 8
    change decodeBaseColsLeaf nvLeaf0Bytes 20 8 =
      some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)) at hdec
    have hextr : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
        Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
      apply Array.ext; simp; intro k hk1 hk2; simp
    rw [hdec]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hextr, nvR1_combineBaseColsLeaf_zero]; simp only [Option.bind_some]
    rw [nv_cosetLeafPoint_zero 25 22 (by decide) (by decide)]; simp only [Option.bind_some]
    rw [nv_foldCosetLeaf_zero]; simp only [Option.bind_some, Option.pure_def]
    exact congrArg some (array_append_replicate_push acc n (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))

private theorem nvR1_runSumcheck_zero :
    ∀ (k f b : Nat) (ch : V7Challenger),
      388 ≤ f → f + 80 * k ≤ 13668 → f + 80 * k ≤ b → b ≤ 19940 →
      ZeroSqueezeChWith emptyH ch →
      ∃ ch',
        runSumcheckRoundsWith emptyH ⟨nvProofR1, f, b⟩ ch GoldilocksExt5.zero k =
          some (⟨nvProofR1, f + 80 * k, b⟩, ch', GoldilocksExt5.zero,
            Array.replicate k GoldilocksExt5.zero) ∧
        ZeroSqueezeChWith emptyH ch' := by
  have hchain : ∀ (k : Nat) (ch : V7Challenger), ZeroSqueezeChWith emptyH ch →
      ∃ chs : Fin (k + 1) → V7Challenger, chs 0 = ch ∧
        (∀ i : Fin k, sampleChallengeExt5With emptyH
          (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
            (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
          some (chs i.succ, GoldilocksExt5.zero)) ∧
        ZeroSqueezeChWith emptyH (chs (Fin.last k)) := by
    intro k; induction k with
    | zero => intro ch hz; exact ⟨fun _ => ch, rfl, fun i => Fin.elim0 i, hz⟩
    | succ k ih =>
      intro ch hz
      obtain ⟨chs, h0, hsteps, hzL⟩ := ih ch hz
      obtain ⟨chF, hstepF, hzF⟩ := nvR1_scCh_step (chs (Fin.last k)) hzL GoldilocksExt5.zero GoldilocksExt5.zero
      refine ⟨Fin.snoc chs chF, by simpa [Fin.snoc] using h0, fun i => ?_, by simpa [Fin.snoc_last] using hzF⟩
      refine Fin.lastCases (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hstepF) (fun j => ?_) i
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hsteps j
  intro k f b ch hlo hfHi hle hb hz
  obtain ⟨chs, h0, hsteps, hzL⟩ := hchain k ch hz
  refine ⟨chs (Fin.last k), ?_, hzL⟩
  let curs : Fin (k + 1) → TwoCursor := fun i => ⟨nvProofR1, f + 80 * i.val, b⟩
  have hrun := runSumcheckRoundsWith_of_zero_steps k curs chs (fun i => by
    have hi : i.val < k := i.isLt
    refine ⟨⟨nvProofR1, f + 80 * i.val + 40, b⟩, ?_, ?_, hsteps i⟩
    · simpa [curs] using nvProofR1_readFrontExt5_zero (f := f + 80 * i.val) (b := b)
        (Or.inr ⟨by omega, by omega⟩) (by omega) hb
    · have hadd : f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) := by omega
      simpa [curs, hadd] using nvProofR1_readFrontExt5_zero (f := f + 80 * i.val + 40) (b := b)
        (Or.inr ⟨by omega, by omega⟩) (by omega) hb)
  simpa [curs, h0, Fin.last] using hrun

private theorem nvR1_runSumcheck_oneStay (ch : V7Challenger) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      runSumcheckRoundsWith emptyH ⟨nvProofR1, 148, 19940⟩ ch GoldilocksExt5.one 3 =
        some (⟨nvProofR1, 388, 19940⟩, ch', GoldilocksExt5.one, Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith emptyH ch' := by
  have hstep1 :
      sumcheckCheckDeg2 GoldilocksExt5.one GoldilocksExt5.one
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.one GoldilocksExt5.zero)
        GoldilocksExt5.zero = true ∧
      sumcheckEvalDeg2 GoldilocksExt5.one
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.one GoldilocksExt5.zero)
        GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.one := by decide
  obtain ⟨c1, hs1, hz1⟩ := nvR1_scCh_step ch hz GoldilocksExt5.one GoldilocksExt5.zero
  obtain ⟨c2, hs2, hz2⟩ := nvR1_scCh_step c1 hz1 GoldilocksExt5.one GoldilocksExt5.zero
  obtain ⟨c3, hs3, hz3⟩ := nvR1_scCh_step c2 hz2 GoldilocksExt5.one GoldilocksExt5.zero
  let chs : Fin 4 → V7Challenger := ![ch, c1, c2, c3]
  refine ⟨c3, ?_, hz3⟩
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin 4 => (TwoCursor.mk nvProofR1 (148 + 80 * i.val) 19940, chs i,
      GoldilocksExt5.one, Array.replicate i.val GoldilocksExt5.zero))]
  · rfl
  · rfl
  · intro i
    have hi : i.val < 3 := i.isLt
    have hr1 := nvProofR1_readFrontExt5_scOne i.val hi
    have hr2 := nvProofR1_readFrontExt5_scZero i.val hi
    have hsc : sampleChallengeExt5With emptyH
        (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.one GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero) := by
      fin_cases i; exact hs1; exact hs2; exact hs3
    dsimp only
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Option.bind_eq_bind, hr1, Option.bind_some, Option.bind_eq_bind, hr2, Option.bind_some]
    dsimp only
    rw [hstep1.1, Bool.not_true, ite_eq_right Bool.false_ne_true,
      Option.bind_eq_bind, hsc, Option.bind_some, hstep1.2]
    simp only [Option.pure_def]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push i.val GoldilocksExt5.zero))))

private theorem nvR1_runSumcheck_oneDrop (ch : V7Challenger) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      runSumcheckRoundsWith emptyH ⟨nvProofR1, 540, 17252⟩ ch GoldilocksExt5.one 3 =
        some (⟨nvProofR1, 780, 17252⟩, ch', GoldilocksExt5.zero, Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith emptyH ch' := by
  have hdrop :
      sumcheckCheckDeg2 GoldilocksExt5.one GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero = true ∧
      sumcheckEvalDeg2 GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
  obtain ⟨c1, hs1, hz1⟩ := nvR1_scCh_step ch hz GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c2, hs2, hz2⟩ := nvR1_scCh_step c1 hz1 GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c3, hs3, hz3⟩ := nvR1_scCh_step c2 hz2 GoldilocksExt5.zero GoldilocksExt5.zero
  let chs : Fin 4 → V7Challenger := ![ch, c1, c2, c3]
  refine ⟨c3, ?_, hz3⟩
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin 4 => (TwoCursor.mk nvProofR1 (540 + 80 * i.val) 17252, chs i,
      if i.val = 0 then GoldilocksExt5.one else GoldilocksExt5.zero,
      Array.replicate i.val GoldilocksExt5.zero))]
  · rfl
  · rfl
  · intro i
    have hr1 := nvProofR1_readFrontExt5_zero (f := 540 + 80 * i.val) (b := 17252)
      (Or.inr ⟨by omega, by omega⟩) (by omega) (by decide)
    have hr2 : (TwoCursor.mk nvProofR1 (540 + 80 * i.val + 40) 17252).readFrontExt5 =
        some (⟨nvProofR1, 540 + 80 * (i.val + 1), 17252⟩, GoldilocksExt5.zero) := by
      simpa only [show 540 + 80 * i.val + 40 + 40 = 540 + 80 * (i.val + 1) by omega] using
        nvProofR1_readFrontExt5_zero (f := 540 + 80 * i.val + 40) (b := 17252)
          (Or.inr ⟨by omega, by omega⟩) (by omega) (by decide)
    have hsc : sampleChallengeExt5With emptyH
        (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero) := by
      fin_cases i; exact hs1; exact hs2; exact hs3
    dsimp only
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Option.bind_eq_bind, hr1, Option.bind_some, Option.bind_eq_bind, hr2, Option.bind_some]
    dsimp only
    fin_cases i
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [hdrop.1, Bool.not_true, ite_eq_right Bool.false_ne_true,
        Option.bind_eq_bind, hsc, Option.bind_some, hdrop.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 0 GoldilocksExt5.zero))))
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 1 GoldilocksExt5.zero))))
    · simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 2 GoldilocksExt5.zero))))

private theorem nvR1_readOod {f b : Nat} {ch : V7Challenger}
    (hr : (4 ≤ f ∧ f + 80 ≤ 148) ∨ (388 ≤ f ∧ f + 80 ≤ 13668))
    (hle : f + 80 ≤ b) (hb : b ≤ 19940) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      readOodSamplesWith emptyH ⟨nvProofR1, f, b⟩ ch 2 =
        some (⟨nvProofR1, f + 80, b⟩, ch',
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      ch'.absorbDomain = .whirAbsorb ∧ ch'.squeezeDomain = .whirSqueeze ∧
      ch'.pending = digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest := by
  obtain ⟨c1, h1, hz1, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz
  obtain ⟨c2, h2, hz2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz1
  have hobs1 : observeTaggedWith emptyH c2 .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hz2.1, byteArray_empty_append_nv]; rfl
  have hobs2 : observeTaggedWith emptyH
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes]; rfl
  have hr0 := nvProofR1_readFrontExt5_zero (f := f) (b := b) (by omega) (by omega) hb
  have hr1 := nvProofR1_readFrontExt5_zero (f := f + 40) (b := b) (by omega) (by omega) hb
  refine ⟨{ c2 with
      pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
      outWords := #[], outPos := 8 }, ?_, hz2.2.1, hz2.2.2.1, rfl⟩
  unfold readOodSamplesWith
  simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, h1, h2, hr0, hr1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
  exact congrArg some (Prod.ext (congrArg (fun x => TwoCursor.mk nvProofR1 x b) (by omega)) rfl)

private theorem nvR1_postSc_mid {f b qCount logL : Nat} {t1 : V7Challenger}
    (hlo : 388 ≤ f) (hfHi : f + 152 ≤ 13668) (hbLo : 13988 ≤ b - (320 + 64 * logL))
    (hle : f + 152 + (320 + 64 * logL) ≤ b) (hb : b ≤ 19940) (hq : 0 < qCount) (hl : 0 < logL)
    (hl64 : logL < 64) (hzt1 : ZeroSqueezeChWith emptyH t1) :
    ∃ (t3 t4 t5 t6 : V7Challenger),
      ZeroSqueezeChWith emptyH t6 ∧
      (TwoCursor.mk nvProofR1 f b).readFrontDigest64 =
        some (⟨nvProofR1, f + 64, b⟩, V7Challenger.zeroDigest) ∧
      readOodSamplesWith emptyH ⟨nvProofR1, f + 64, b⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
        some (⟨nvProofR1, f + 144, b⟩, t3,
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      checkRoundPowWith emptyH ⟨nvProofR1, f + 144, b⟩ t3 28 = some (⟨nvProofR1, f + 152, b⟩, t4) ∧
      sampleQueryIndicesWith emptyH t4 logL qCount = some (t5, Array.replicate qCount 0) ∧
      readAndVerifyPrunedOpeningWith emptyH ⟨nvProofR1, f + 152, b⟩ V7Challenger.zeroDigest
        logL (Array.replicate qCount 0) 320 0 .whirLeaf =
        some (⟨nvProofR1, f + 152, b - (320 + 64 * logL)⟩, Array.replicate qCount (nvZeroBytes 320)) ∧
      sampleChallengeExt5With emptyH t5 = some (t6, GoldilocksExt5.zero) := by
  have hrd := nvProofR1_readFrontDigest64 (f := f) (b := b) (Or.inr ⟨hlo, by omega⟩) (by omega) hb
  have hobsR : t1.observeDigest64 V7Challenger.zeroDigest =
      { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [hzt1.1, byteArray_empty_append_nv]; rfl
  have hflR := chFlushWith_emptyH
    (c := { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t3, hoods, ht3a, ht3s, ht3p⟩ :=
    nvR1_readOod (f := f + 64) (b := b) (Or.inr ⟨by omega, by omega⟩) (by omega) hb hflR.2
  have hoods' : readOodSamplesWith emptyH ⟨nvProofR1, f + 64, b⟩ (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
      some (⟨nvProofR1, f + 144, b⟩, t3,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
    rw [show f + 64 + 80 = f + 144 by omega] at hoods
    unfold readOodSamplesWith at hoods ⊢
    simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
      List.forIn_cons, List.forIn_nil] at hoods ⊢
    rwa [sampleChallengeExt5With_eq_flush, hobsR]
  have hflP := chFlushWith_emptyH ht3a ht3s (by rw [ht3p, digest64PairBytes_size]; decide)
  let t4 := (chFlushWith emptyH t3).observeDigest64 V7Challenger.zeroDigest
  have hpow : checkRoundPowWith emptyH ⟨nvProofR1, f + 144, b⟩ t3 28 = some (⟨nvProofR1, f + 152, b⟩, t4) :=
    checkRoundPowWith_of_step rfl
      (nvProofR1_readFrontBase (f := f + 144) (b := b) (by omega) (by omega) (by omega) hb)
      (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hflP.1]))
      checkPowDigest_zero
  have hobsQ : t4 =
      { chFlushWith emptyH t3 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [hflP.2.1, byteArray_empty_append_nv]; rfl
  have hflQ := chFlushWith_emptyH
    (c :=
      { chFlushWith emptyH t3 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hflP.2.2.1 hflP.2.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t5, hqs5, hzt5, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hflQ.2 hl64
  rw [← hobsQ, ← sampleQueryIndicesWith_eq_flush emptyH t4 logL qCount hq] at hqs5
  obtain ⟨t6, hsh6, hzt6, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5
  have hopen := nvR1_readAndVerifyPrunedOpening (f := f + 152) (b := b) (logLeaves := logL)
    (qCount := qCount) (payloadBytes := 320) hq hl (nvZeroBytes 320)
    (nvProofR1_readBackBytes_zero (Or.inr ⟨by omega, hb⟩) (by omega))
    (Or.inr ⟨hbLo, by omega⟩) (by omega)
  exact ⟨t3, t4, t5, t6, hzt6, hrd, hoods', hpow, hqs5, hopen, hsh6⟩

/-- **Executable Acceptance on `(emptyDB, nvP, nvEvalPoint, nvTargetsR1, nvProofR1)`:**
Round `0` exits with `claimAfter0 = 1`, Round `1` step `0` drops `1 ↦ 0`, and Rounds `1..3` +
Terminal Sumcheck accept! -/
theorem nvR1_verify_accepts :
    Cryptix.CertiWHIR.verifyTransparentMultiWith emptyH nvP nvEvalPoint nvTargetsR1 nvProofR1 = true := by
  have hch0 : initWhirChallengerMultiWith emptyH nvP nvEvalPoint nvTargetsR1 =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } :=
    initWhirChallengerMultiWith_of_hash (emptyH_hashBytes .whirTranscriptInit _)
      (emptyH_hashBytes .whirAbsorb _) rfl rfl
  have hobs0 : (initWhirChallengerMultiWith emptyH nvP nvEvalPoint nvTargetsR1).observeDigest64
      V7Challenger.zeroDigest =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
    rw [hch0]; unfold V7Challenger.observeDigest64 V7Challenger.observeBytes; simp [digest64Bytes]
  have hfl1 := chFlushWith_emptyH
    (c :=
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 })
    rfl rfl (by rw [digest64Bytes_size]; decide)
  obtain ⟨ch2, hbg0, hzch2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl1.2
  have hbg : sampleChallengeExt5With emptyH
      ((initWhirChallengerMultiWith emptyH nvP nvEvalPoint nvTargetsR1).observeDigest64
        V7Challenger.zeroDigest) = some (ch2, GoldilocksExt5.zero) := by
    rw [hobs0, sampleChallengeExt5With_eq_flush]; exact hbg0
  obtain ⟨ch3, hoods0, hch3a, hch3s, hch3p⟩ :=
    nvR1_readOod (f := 68) (b := 19940) (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide) hzch2
  have hfl2 := chFlushWith_emptyH hch3a hch3s (by rw [hch3p, digest64PairBytes_size]; decide)
  obtain ⟨ch4, hcomb0, hzch4, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl2.2
  have hcomb : sampleChallengeExt5With emptyH ch3 = some (ch4, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush]; exact hcomb0
  -- Batched target = 1, claim0 = 1
  have hbt_fold :
      forIn (m := Option) [0:nvTargetsR1.size] GoldilocksExt5.zero (fun c acc =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero nvTargetsR1.size)[c]!.mul
          nvTargetsR1[c]!)))) = some GoldilocksExt5.one := by
    rw [option_forIn_range_yield_eq_foldl]
    have hsz : nvTargetsR1.size = 20 := by simp [nvTargetsR1]
    rw [hsz, nv_powersExt5_zero]
    have hstep : ∀ k ≤ 19,
        (List.range k).foldl (fun (acc : GoldilocksExt5) i =>
          acc.add ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[1 + i]!.mul
            nvTargetsR1[1 + i]!)) GoldilocksExt5.one = GoldilocksExt5.one := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
        rw [getElem!_pos _ (1 + k) (by simp; omega), Array.getElem_append_right (by simp),
          Array.getElem_replicate, nv_zero_mul]
        decide
    have hsplit : List.range 20 = [0] ++ (List.range 19).map (fun i => 1 + i) := by decide
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    have h0 : GoldilocksExt5.zero.add
        ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[0]!.mul nvTargetsR1[0]!) =
        GoldilocksExt5.one := by decide
    rw [h0, hstep 19 le_rfl]
  have hcl0_fold :
      forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] GoldilocksExt5.one (fun i acc =>
        pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero
          ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul
          (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!.2)))) = some GoldilocksExt5.one := by
    rw [option_forIn_range_yield_eq_foldl]; decide
  -- Round 0 (`claim = 1 -> 1`)
  obtain ⟨t1R0, hsc0, hzt1R0⟩ := nvR1_runSumcheck_oneStay ch4 hzch4
  have hrd0 := nvProofR1_readFrontDigest64 (f := 388) (b := 19940) (Or.inr ⟨by decide, by decide⟩) (by decide) (by decide)
  have hobsR0 : t1R0.observeDigest64 V7Challenger.zeroDigest =
      { t1R0 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold V7Challenger.observeDigest64 V7Challenger.observeBytes; rw [hzt1R0.1, byteArray_empty_append_nv]; rfl
  have hflR0 := chFlushWith_emptyH
    (c := { t1R0 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hzt1R0.2.1 hzt1R0.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t3R0, hoods1_0, ht3R0a, ht3R0s, ht3R0p⟩ :=
    nvR1_readOod (f := 452) (b := 19940) (Or.inr ⟨by decide, by decide⟩) (by decide) (by decide) hflR0.2
  have hoods1 : readOodSamplesWith emptyH ⟨nvProofR1, 452, 19940⟩ (t1R0.observeDigest64 V7Challenger.zeroDigest) 2 =
      some (⟨nvProofR1, 532, 19940⟩, t3R0,
        #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
    unfold readOodSamplesWith at hoods1_0 ⊢
    simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
      List.forIn_cons, List.forIn_nil] at hoods1_0 ⊢
    rwa [sampleChallengeExt5With_eq_flush, hobsR0]
  have hflP0 := chFlushWith_emptyH ht3R0a ht3R0s (by rw [ht3R0p, digest64PairBytes_size]; decide)
  let t4R0 := (chFlushWith emptyH t3R0).observeDigest64 V7Challenger.zeroDigest
  have hpow0 : checkRoundPowWith emptyH ⟨nvProofR1, 532, 19940⟩ t3R0 28 = some (⟨nvProofR1, 540, 19940⟩, t4R0) :=
    checkRoundPowWith_of_step rfl
      (nvProofR1_readFrontBase (f := 532) (b := 19940) (by decide) (by decide) (by decide) (by decide))
      (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hflP0.1]))
      checkPowDigest_zero
  have hobsQ0 : t4R0 =
      { chFlushWith emptyH t3R0 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold t4R0 V7Challenger.observeDigest64 V7Challenger.observeBytes; rw [hflP0.2.1, byteArray_empty_append_nv]; rfl
  have hflQ0 := chFlushWith_emptyH
    (c :=
      { chFlushWith emptyH t3R0 with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hflP0.2.2.1 hflP0.2.2.2.1 (by rw [digest64Bytes_size]; decide)
  obtain ⟨t5R0, hqs0, hzt5R0, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hflQ0.2 (by decide : 22 < 64)
  rw [← hobsQ0, ← sampleQueryIndicesWith_eq_flush emptyH t4R0 22 100 (by decide)] at hqs0
  obtain ⟨t6R0, hsh0, hzt6R0, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5R0
  have hopen0 := nvR1_readAndVerifyPrunedOpening (f := 540) (b := 19940) (logLeaves := 22)
    (qCount := 100) (payloadBytes := 1280) (by decide) (by decide) nvLeaf0Bytes
    (nvProofR1_readBackBytes_zero (Or.inr ⟨by decide, by decide⟩) (by decide))
    (Or.inr ⟨by decide, by decide⟩) (by decide)
  let gl0A : Array GluedClaim := #[] ++ Array.replicate 2 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
  let gl0 : Array GluedClaim := gl0A ++ Array.replicate 100 { foldStart := 3, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
  obtain ⟨hgl0A, hgl0B⟩ := nvR1_glued_const GoldilocksExt5.one 100 3 #[] (by decide)
  -- Round 1 (`claim = 1 -> 0`!)
  obtain ⟨t1R1, hscR1, hzt1R1⟩ := nvR1_runSumcheck_oneDrop t6R0 hzt6R0
  obtain ⟨t3R1, t4R1, t5R1, chR1, hzR1, hrdR1, hoodsR1, hpowR1, hqsR1, hopenR1, hshR1⟩ :=
    nvR1_postSc_mid (f := 780) (b := 17252) (qCount := 70) (logL := 21)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hzt1R1
  let gl1A := gl0 ++ Array.replicate 2 { foldStart := 6, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
  let gl1 := gl1A ++ Array.replicate 70 { foldStart := 6, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
  obtain ⟨hgl1A, hgl1B⟩ := nvR1_glued_const GoldilocksExt5.zero 70 6 gl0 (by decide)
  -- Round 2 (`claim = 0 -> 0`)
  obtain ⟨t1R2, hscR2, hzt1R2⟩ := nvR1_runSumcheck_zero 3 932 15588 chR1
    (by decide) (by decide) (by decide) (by decide) hzR1
  obtain ⟨t3R2, t4R2, t5R2, chR2, hzR2, hrdR2, hoodsR2, hpowR2, hqsR2, hopenR2, hshR2⟩ :=
    nvR1_postSc_mid (f := 1172) (b := 15588) (qCount := 54) (logL := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hzt1R2
  let gl2A := gl1 ++ Array.replicate 2 { foldStart := 9, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
  let gl2 := gl2A ++ Array.replicate 54 { foldStart := 9, scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
  obtain ⟨hgl2A, hgl2B⟩ := nvR1_glued_const GoldilocksExt5.zero 54 9 gl1 (by decide)
  have hgl2 : ∀ g ∈ gl2.toList, g.foldStart ≤ 20 := fun g hg => by
    have hmem : ∀ {a b : Array GluedClaim}, (∀ x ∈ a.toList, x.foldStart ≤ 20) →
        (∀ x ∈ b.toList, x.foldStart ≤ 20) → ∀ x ∈ (a ++ b).toList, x.foldStart ≤ 20 := by
      intro a b ha hb x hx
      rw [Array.toList_append, List.mem_append] at hx
      exact hx.elim (ha x) (hb x)
    have hrep : ∀ (n fs : Nat) (pt : GoldilocksExt5), fs ≤ 20 →
        ∀ x ∈ (Array.replicate n ({ foldStart := fs, scalar := GoldilocksExt5.zero, point := pt } : GluedClaim)).toList,
          x.foldStart ≤ 20 := fun n fs pt hfs x hx => by
      rw [Array.toList_replicate] at hx; rw [List.eq_of_mem_replicate hx]; exact hfs
    exact hmem (hmem (hmem (hmem (hmem (hmem (fun _ hx => by cases hx)
      (hrep 2 3 _ (by decide))) (hrep 100 3 _ (by decide)))
      (hrep 2 6 _ (by decide))) (hrep 70 6 _ (by decide)))
      (hrep 2 9 _ (by decide))) (hrep 54 9 _ (by decide)) g hg
  -- Round 3 (`isFinal = true`, `claim = 0 -> 0`)
  obtain ⟨t1_3, hsc3, hzt1_3⟩ := nvR1_runSumcheck_zero 3 1324 13988 chR2
    (by decide) (by decide) (by decide) (by decide) hzR2
  let resBytes := (List.range 256).foldl
    (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty
  have hobsRes : observeTaggedWith emptyH t1_3 .whirSumcheck resBytes =
      { t1_3 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hzt1_3.1, byteArray_empty_append_nv]; rfl
  have hfl24 := chFlushWith_emptyH
    (c := { t1_3 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    hzt1_3.2.1 hzt1_3.2.2.1 (by rw [digest64Bytes_size]; decide)
  let t4_3 := (chFlushWith emptyH (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes)).observeDigest64
    V7Challenger.zeroDigest
  have hpow3 : checkRoundPowWith emptyH ⟨nvProofR1, 11804, 13988⟩
      (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes) 28 = some (⟨nvProofR1, 11812, 13988⟩, t4_3) :=
    checkRoundPowWith_of_step rfl
      (nvProofR1_readFrontBase (f := 11804) (b := 13988) (by decide) (by decide) (by decide) (by decide))
      (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hobsRes, hfl24.1]))
      checkPowDigest_zero
  have hobsQ3 : t4_3 =
      { chFlushWith emptyH (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes) with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold t4_3 V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [hobsRes, hfl24.2.1, byteArray_empty_append_nv]; rfl
  have hfl25 := chFlushWith_emptyH
    (c :=
      { chFlushWith emptyH (observeTaggedWith emptyH t1_3 .whirSumcheck resBytes) with
        pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
    (by rw [hobsRes]; exact hfl24.2.2.1) (by rw [hobsRes]; exact hfl24.2.2.2.1)
    (by rw [digest64Bytes_size]; decide)
  obtain ⟨t5_3, hqs3, hzt5_3, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hfl25.2 (by decide : 19 < 64)
  rw [← hobsQ3, ← sampleQueryIndicesWith_eq_flush emptyH t4_3 19 44 (by decide)] at hqs3
  have hopen3 := nvR1_readAndVerifyPrunedOpening (f := 11812) (b := 13988) (logLeaves := 19)
    (qCount := 44) (payloadBytes := 320) (by decide) (by decide) nvLeaf3Bytes
    (nvProofR1_readBackLeaf3 (by decide)) (Or.inl ⟨by decide, by decide⟩) (by decide)
  obtain ⟨tFin, hscFin, _⟩ := nvR1_runSumcheck_zero 8 11812 12452 t5_3
    (by decide) (by decide) (by decide) (by decide) hzt5_3
  -- Assemble `verifyTransparentMultiWith` acceptance!
  unfold verifyTransparentMultiWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  have hg : (nvP.mode != .transparent || !nvP.shapeValid ||
      nvEvalPoint.size != nvP.logNumRows || nvTargetsR1.size != nvP.numCols) = false := by
    have hsh : nvP.shapeValid = true := by decide
    have hsz1 : nvEvalPoint.size = 20 := by simp [nvEvalPoint]
    have hsz2 : nvTargetsR1.size = 20 := by simp [nvTargetsR1]
    rw [hsh, hsz1, hsz2]; rfl
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, nvProofR1_init, Option.bind_some,
    show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, Option.bind_eq_bind,
    nvProofR1_readFrontDigest64 (f := 4) (b := 19940) (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide),
    Option.bind_some, Option.bind_eq_bind, hbg, Option.bind_some, Option.bind_eq_bind, hbt_fold,
    Option.bind_some, Option.bind_eq_bind, show nvP.oodSamples = 2 from rfl, hoods0, Option.bind_some,
    Option.bind_eq_bind, hcomb, Option.bind_some, hcl0_fold, Option.bind_some]
  suffices hcore : verifyWhirCoreWith emptyH nvP ⟨nvProofR1, 148, 19940⟩ ch4 nvEvalPoint
      GoldilocksExt5.one V7Challenger.zeroDigest GoldilocksExt5.zero
      #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]
      GoldilocksExt5.zero none = true by
    rw [hcore, Bool.not_true, ite_eq_right Bool.false_ne_true]
  unfold verifyWhirCoreWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩; dsimp only
  rw [range_zero_forIn_eq_list, show nvP.numRounds = 4 from rfl]
  let loopSt : Fin 5 →
      TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 := fun i =>
    match i.val with
    | 0 => (TwoCursor.mk nvProofR1 148 19940, ch4, GoldilocksExt5.one, V7Challenger.zeroDigest, #[], #[], #[])
    | 1 => (TwoCursor.mk nvProofR1 540 17252, t6R0, GoldilocksExt5.one, V7Challenger.zeroDigest,
        Array.replicate 3 GoldilocksExt5.zero, gl0, #[])
    | 2 => (TwoCursor.mk nvProofR1 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[])
    | 3 => (TwoCursor.mk nvProofR1 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
          Array.replicate 3 GoldilocksExt5.zero, gl2, #[])
    | _ => (TwoCursor.mk nvProofR1 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero)
  rw [list_range_forIn_option_fin loopSt]
  · rw [show loopSt (Fin.last 4) =
      (TwoCursor.mk nvProofR1 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
        Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero) from rfl,
      Option.bind_eq_bind, Option.bind_some]
    have hscFin' : runSumcheckRoundsWith emptyH
        (TwoCursor.mk nvProofR1 11812 12452) t5_3 GoldilocksExt5.zero nvP.logFinalPolyLen =
        some (TwoCursor.mk nvProofR1 12452 12452, tFin, GoldilocksExt5.zero,
          Array.replicate 8 GoldilocksExt5.zero) := by
      have h12452 : 11812 + 80 * 8 = 12452 := by omega
      rw [h12452] at hscFin; exact hscFin
    change (runSumcheckRoundsWith emptyH (TwoCursor.mk nvProofR1 11812 12452) t5_3
      GoldilocksExt5.zero nvP.logFinalPolyLen).bind _ = some ()
    rw [hscFin', Option.bind_some]
    have hfinT : (TwoCursor.mk nvProofR1 12452 12452).finish = true := by unfold TwoCursor.finish; simp
    change (if (!(TwoCursor.mk nvProofR1 12452 12452).finish) = true then _ else _) = some ()
    rw [hfinT, Bool.not_true, ite_eq_right Bool.false_ne_true]
    have hfpEq : Array.replicate 12 GoldilocksExt5.zero ++ Array.replicate 8 GoldilocksExt5.zero =
        nvEvalPoint := by
      apply Array.ext; simp [nvEvalPoint]
      intro i hi1 hi2
      by_cases hi : i < 12
      · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate]; simp [nvEvalPoint]
      · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate]; simp [nvEvalPoint]
    rw [hfpEq, show (nvEvalPoint.size != nvEvalPoint.size) = false by simp,
      ite_eq_right Bool.false_ne_true]
    obtain ⟨bw, hbw⟩ : ∃ bw, eqEval nvEvalPoint nvEvalPoint = some bw := by unfold eqEval; simp
    rw [Option.bind_eq_bind, hbw, Option.bind_some]
    obtain ⟨bw', hbw'⟩ : ∃ bw',
        forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] bw (fun i a =>
          let (oodPt, _) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
          let wOod := univariateWeightEval oodPt nvEvalPoint
          pure (ForInStep.yield (a.add ((powersExt5 GoldilocksExt5.zero
            ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
              (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul wOod)))) =
        some bw' := by
      rw [option_forIn_range_yield_eq_foldl]; exact ⟨_, rfl⟩
    rw [Option.bind_eq_bind, hbw', Option.bind_some]
    obtain ⟨tw, htw⟩ := nv_evalGluedWeight_some nvEvalPoint gl2 bw' (by simpa [nvEvalPoint] using hgl2)
    rw [htw, Option.bind_some, nv_mleEval_zero_256, Option.bind_some, nv_mul_zero,
      show (GoldilocksExt5.zero != GoldilocksExt5.zero) = false from rfl,
      ite_eq_right Bool.false_ne_true]
  · rfl
  · rintro ⟨_ | _ | _ | _ | i, hi⟩
    · -- `r = 0`: enters with `claim = 1`, exits with `claim = 1`!
      rw [show (⟨0, hi⟩ : Fin 4).val = 0 from rfl,
        show loopSt (Fin.castSucc ⟨0, hi⟩) =
          (TwoCursor.mk nvProofR1 148 19940, ch4, GoldilocksExt5.one, V7Challenger.zeroDigest, #[], #[], #[]) from rfl,
        show loopSt (Fin.succ ⟨0, hi⟩) =
          (TwoCursor.mk nvProofR1 540 17252, t6R0, GoldilocksExt5.one, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero, gl0, #[]) from rfl]
      rw [show nvP.queries[0]? = some 100 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hsc0, Option.bind_eq_bind, Option.bind_some,
        show ((0 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true,
        hrd0, Option.bind_eq_bind, Option.bind_some,
        show nvP.oodSamples = 2 from rfl, hoods1, Option.bind_eq_bind, Option.bind_some,
        show nvP.queryPowBits = 28 from rfl, hpow0, Option.bind_eq_bind, Option.bind_some,
        show nvP.roundLeaves 0 = 22 from rfl, hqs0, Option.bind_eq_bind, Option.bind_some,
        show ((0 : Nat) == 0) = true from rfl, ite_eq_left rfl,
        show nvP.numCols * 2 ^ 3 * 8 = 1280 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopen0, Option.bind_eq_bind, Option.bind_some,
        Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨0, hi⟩ : Fin 4).val = 0 from rfl,
          show ((0 : Nat) == 0) = true from rfl, show nvP.foldingFactor = 3 from rfl,
          show (2 ^ 3 : Nat) = 8 from rfl, show nvP.numCols = 20 from rfl,
          show nvP.roundDomain 0 = 25 from rfl, show nvP.roundLeaves 0 = 22 from rfl,
          ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rw [nvR1_hfq_r0 100 (Array.mkEmpty 100) le_rfl, Option.bind_some,
        ite_eq_right Bool.false_ne_true, hsh0, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl0A, Option.bind_some,
        show ((GoldilocksExt5.one, gl0A).1, (GoldilocksExt5.one, gl0A).2) = (GoldilocksExt5.one, gl0A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl0B, Option.bind_some]
      rfl
    · -- `r = 1`: enters with `claim = 1`, drops to `claim = 0` at step 0!
      rw [show (⟨1, hi⟩ : Fin 4).val = 1 from rfl,
        show loopSt (Fin.castSucc ⟨1, hi⟩) =
          (TwoCursor.mk nvProofR1 540 17252, t6R0, GoldilocksExt5.one, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero, gl0, #[]) from rfl,
        show loopSt (Fin.succ ⟨1, hi⟩) =
          (TwoCursor.mk nvProofR1 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[]) from rfl]
      rw [show nvP.queries[1]? = some 70 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hscR1, Option.bind_eq_bind, Option.bind_some,
        show ((1 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true,
        hrdR1, Option.bind_eq_bind, Option.bind_some,
        show nvP.oodSamples = 2 from rfl, hoodsR1, Option.bind_eq_bind, Option.bind_some,
        show nvP.queryPowBits = 28 from rfl, hpowR1, Option.bind_eq_bind, Option.bind_some,
        show nvP.roundLeaves 1 = 21 from rfl, hqsR1, Option.bind_eq_bind, Option.bind_some,
        show ((1 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 ^ 3 * 40 : Nat) = 320 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopenR1, Option.bind_eq_bind, Option.bind_some,
        Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨1, hi⟩ : Fin 4).val = 1 from rfl,
          show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
          show nvP.roundDomain 1 = 24 from rfl, show nvP.roundLeaves 1 = 21 from rfl]
      rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8) 70 24 21 70
        (Array.mkEmpty 70) (by decide) (by decide) le_rfl, Option.bind_some,
        ite_eq_right Bool.false_ne_true, hshR1, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate, Array.size_append,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl1A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl1A).1, (GoldilocksExt5.zero, gl1A).2) = (GoldilocksExt5.zero, gl1A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl1B, Option.bind_some]
      rfl
    · -- `r = 2`
      rw [show (⟨2, hi⟩ : Fin 4).val = 2 from rfl,
        show loopSt (Fin.castSucc ⟨2, hi⟩) =
          (TwoCursor.mk nvProofR1 932 15588, chR1, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero, gl1, #[]) from rfl,
        show loopSt (Fin.succ ⟨2, hi⟩) =
          (TwoCursor.mk nvProofR1 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero, gl2, #[]) from rfl]
      rw [show nvP.queries[2]? = some 54 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hscR2, Option.bind_eq_bind, Option.bind_some,
        show ((2 : Nat) + 1 == 4) = false from rfl, ite_eq_right Bool.false_ne_true,
        hrdR2, Option.bind_eq_bind, Option.bind_some,
        show nvP.oodSamples = 2 from rfl, hoodsR2, Option.bind_eq_bind, Option.bind_some,
        show nvP.queryPowBits = 28 from rfl, hpowR2, Option.bind_eq_bind, Option.bind_some,
        show nvP.roundLeaves 2 = 20 from rfl, hqsR2, Option.bind_eq_bind, Option.bind_some,
        show ((2 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 ^ 3 * 40 : Nat) = 320 from rfl,
        show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
        hopenR2, Option.bind_eq_bind, Option.bind_some,
        Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
      conv_lhs =>
        arg 1
        simp only [show (⟨2, hi⟩ : Fin 4).val = 2 from rfl,
          show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
          show nvP.roundDomain 2 = 23 from rfl, show nvP.roundLeaves 2 = 20 from rfl]
      rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8) 54 23 20 54
        (Array.mkEmpty 54) (by decide) (by decide) le_rfl, Option.bind_some,
        ite_eq_right Bool.false_ne_true, hshR2, Option.bind_eq_bind, Option.bind_some]
      simp only [Array.mkEmpty_eq, Array.empty_append, Array.size_replicate, Array.size_append,
        show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
      rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hgl2A, Option.bind_some,
        show ((GoldilocksExt5.zero, gl2A).1, (GoldilocksExt5.zero, gl2A).2) = (GoldilocksExt5.zero, gl2A) from rfl,
        option_forIn_range_yield_eq_foldl, hgl2B, Option.bind_some]
      rfl
    · -- `r = 3` (`isFinal = true`)
      rw [show (⟨3, hi⟩ : Fin 4).val = 3 from rfl,
        show loopSt (Fin.castSucc ⟨3, hi⟩) =
          (TwoCursor.mk nvProofR1 1324 13988, chR2, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            (Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero, gl2, #[]) from rfl,
        show loopSt (Fin.succ ⟨3, hi⟩) =
          (TwoCursor.mk nvProofR1 11812 12452, t5_3, GoldilocksExt5.zero, V7Challenger.zeroDigest,
            Array.replicate 12 GoldilocksExt5.zero, gl2, Array.replicate 256 GoldilocksExt5.zero) from rfl]
      rw [show nvP.queries[3]? = some 44 from rfl, Option.bind_eq_bind, Option.bind_some,
        show nvP.foldingFactor = 3 from rfl, hsc3, Option.bind_eq_bind, Option.bind_some,
        show ((3 : Nat) + 1 == 4) = true from rfl, ite_eq_left rfl,
        show nvP.logFinalPolyLen = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl,
        show (1324 + 80 * 3 : Nat) = 1564 by omega, range_zero_forIn_eq_list, Option.bind_eq_bind]
      rw [list_range_forIn_option_fin
        (fun k : Fin 257 => (TwoCursor.mk nvProofR1 (1564 + 40 * k.val) 13988,
          Array.replicate k.val GoldilocksExt5.zero,
          (List.range k.val).foldl (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty))]
      · rw [Option.bind_some, show (Fin.last 256).val = 256 from rfl,
          show (1564 + 40 * 256 : Nat) = 11804 by omega,
          show nvP.queryPowBits = 28 from rfl, hpow3, Option.bind_eq_bind, Option.bind_some,
          show nvP.roundLeaves 3 = 19 from rfl, hqs3, Option.bind_eq_bind, Option.bind_some,
          show ((3 : Nat) == 0) = false from rfl, ite_eq_right Bool.false_ne_true,
          show (2 ^ 3 * 40 : Nat) = 320 from rfl,
          show nvP.zkSaltBytes = 0 from rfl, show nvP.mode.leafDomain = .whirLeaf from rfl,
          hopen3, Option.bind_eq_bind, Option.bind_some,
          Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
        conv_lhs =>
          arg 1
          simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            show nvP.foldingFactor = 3 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
            show nvP.roundDomain 3 = 22 from rfl, show nvP.roundLeaves 3 = 19 from rfl]
        rw [nv_hfq_ext5 nvLeaf3Bytes nvFinVal nv_decodeExt5Leaf_leaf3 44 22 19 44
          (Array.mkEmpty 44) (by decide) (by decide) le_rfl, Option.bind_some,
          Array.mkEmpty_eq, Array.empty_append, ite_eq_left rfl,
          ← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind]
        rw [list_forIn_option_fin (fun _ : Fin ((List.replicate 44 (GoldilocksExt5.embed nvFoldedPt, nvFinVal)).length + 1) => PUnit.unit)]
        · rw [Option.bind_some]
          have h12 : ((Array.replicate 3 GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero) ++
              Array.replicate 3 GoldilocksExt5.zero) ++ Array.replicate 3 GoldilocksExt5.zero =
              Array.replicate 12 GoldilocksExt5.zero := by apply Array.ext <;> simp
          rw [show (13988 - (320 + 64 * 19) : Nat) = 12452 by omega, h12]; rfl
        · rfl
        · intro k
          simp only [List.getElem_replicate, nvFinVal_eq,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · simp [Array.mkEmpty_eq]
      · intro k
        have hrk := nvProofR1_readFrontExt5_zero (f := 1564 + 40 * k.val) (b := 13988)
          (Or.inr ⟨by omega, by omega⟩) (by omega) (by decide)
        simp only [Fin.val_castSucc, Fin.val_succ, hrk, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq]
        exact ⟨by congr 1, array_replicate_push k.val GoldilocksExt5.zero, trivial⟩
    · omega

/-! ## 3. Non-Opening, Round-1 Johnson Refutation & Headline Witness -/

theorem nvR1_noValidOpening :
    ¬ ExistsValidWhirOpeningTransparent emptyDB nvP v7JRound0 nvEvalPoint nvTargetsR1
        V7Challenger.zeroDigest := by
  have hw0 : ∀ x, dbExtractTransCols emptyDB nvP V7Challenger.zeroDigest 0 x = 0 := fun x =>
    dbExtractBaseCol_eq_zero_of_leaves x fun idx => Or.inl (by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none (emptyDB_preimage_none _)
        (nvP.roundLeaves 0) _ (by decide), Option.bind_none])
  rintro ⟨v, hvDeg, ⟨B, hBsub, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < v7JRound0.cert.d := by
      have hd := hvDeg 0; rw [Polynomial.degree_eq_natDegree hne] at hd; exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, hw0 x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hdle : v7JRound0.cert.d ≤ B.card := by
      have hDlt := v7JRound0_ok.1.D_lt
      have hpos : 0 < 2 ^ v7JRound0.cert.κ := Nat.two_pow_pos _
      unfold WhirMCA.WhirCert.D at hDlt; unfold WhirMCA.WhirCert.d; omega
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable nvP.logNumRows (0 : Fp5Model[X]))
      (arrayToFinExt5 nvP.logNumRows nvEvalPoint) = 0 := by
    unfold Multilinear.mleEval polyTable; simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargetsR1[0]! = (1 : Fp5Model) := by
    have : nvTargetsR1[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

private theorem noRound1Entry_of_word_zero {D : WhirQromX → Option WhirQromY}
    {p : WhirParams} {rc1 : WhirMCA.WhirRoundCert} {root1 : Digest64} {m : ℕ}
    (hrc : rc1.OK)
    (hw0 : ∀ x, dbExtractRoundWord D p 1 root1 x = 0)
    (wt : (Fin m → Bool) → Fp5Model) :
    ¬ ∃ P₁ ∈ dbRound1JohnsonList D p rc1 root1,
      GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable m P₁) := by
  rintro ⟨P₁, hP₁L, hcl⟩
  rw [dbRound1JohnsonList, dbRoundJohnsonList, mem_singleJohnsonList] at hP₁L
  obtain ⟨hdeg, hcard⟩ := hP₁L
  have hP₁0 : P₁ = 0 := by
    by_contra hne
    have hd : P₁.natDegree < rc1.cert.d := by
      rw [Polynomial.degree_eq_natDegree hne] at hdeg; exact_mod_cast hdeg
    have hsub : (cosetDom0 (p.roundDomain 1) (p.roundLeaves 1)).filter
        (fun x => dbExtractRoundWord D p 1 root1 x = P₁.eval x) ⊆
        P₁.roots.toFinset := fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, ← hx.2, hw0 x]
    have hle : rc1.cert.thrLo ≤ P₁.natDegree :=
      hcard.trans ((Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)))
    have hdle : rc1.cert.d ≤ rc1.cert.thrLo := by
      have hDlt := hrc.1.D_lt
      have hpos : 0 < 2 ^ rc1.cert.κ := Nat.two_pow_pos _
      unfold WhirMCA.WhirCert.D at hDlt; unfold WhirMCA.WhirCert.d; omega
    omega
  rw [hP₁0] at hcl
  have hz : whirClaimSum wt (polyTable m (0 : Fp5Model[X])) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [polyTable]
  have hone : GoldilocksExt5.toModel GoldilocksExt5.one = 1 := GoldilocksExt5.toModel_one
  rw [hz, hone] at hcl
  exact one_ne_zero hcl

private theorem dbExtractRoundWord_eq_zero_of_preimage_none {D : WhirQromX → Option WhirQromY}
    {p : WhirParams} {r : ℕ} {root : Digest64}
    (hpre : dbPreimage D root = none) (hpos : 0 < p.roundLeaves r) (x : Fp5Model) :
    dbExtractRoundWord D p r root x = 0 := by
  classical
  unfold dbExtractRoundWord; dsimp only
  split_ifs with hx
  · have hlf : dbExtractMerkleLeaf D p.mode.leafDomain root (p.roundLeaves r) hx.choose.1.val = none := by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none hpre (p.roundLeaves r) _ hpos, Option.bind_none]
    rw [hlf]
  · rfl

theorem nvR1_noRound1Entry (wt : (Fin 17 → Bool) → Fp5Model) :
    ¬ ∃ P₁ ∈ dbRound1JohnsonList emptyDB nvP v7JRound1 V7Challenger.zeroDigest,
      GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable 17 P₁) :=
  noRound1Entry_of_word_zero (D := emptyDB) (p := nvP) (rc1 := v7JRound1)
    (root1 := V7Challenger.zeroDigest) (m := 17) v7JRound1_ok
    (dbExtractRoundWord_eq_zero_of_preimage_none (emptyDB_preimage_none _) (by decide)) wt

/-- **Constructive Round `1..3` / Terminal Forgery Non-Vacuity Theorem (`P0-1`):**
Exhibits concrete collision-free `(evalPointArr, targetsArr, proof, D)` at locked
`v7JParams .transparent` where `WhirForgeTransparent` HOLDS while the obsolete Pass-2
`round1EntryClaim` (`∃ P₁ ∈ dbRound1JohnsonList, claimAfter0 = whirClaimSum wt (polyTable 17 P₁)`)
is provably `False` for EVERY weight `wt`! -/
theorem whirForgeTransparent_round1_to_term_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      (∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D)) ∧
      (∀ wt : (Fin 17 → Bool) → Fp5Model,
        ¬ ∃ P₁ ∈ dbRound1JohnsonList D nvP v7JRound1 V7Challenger.zeroDigest,
          GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable 17 P₁)) :=
  ⟨nvEvalPoint, nvTargetsR1, nvProofR1, emptyDB, emptyDB_noCollision,
    fun _ => ⟨V7Challenger.zeroDigest,
      by unfold proofRoot0
         rw [nvProofR1_size, nvProofR1_readFrontDigest64 (f := 4) (b := 19940)
           (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide)]; rfl,
      by rw [← emptyH_eq]; exact nvR1_verify_accepts, nvR1_noValidOpening⟩,
    nvR1_noRound1Entry⟩

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparent_round1_to_term_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparent_round1_to_term_nonvacuous

end Cryptix.CertiWHIR.Qrom
