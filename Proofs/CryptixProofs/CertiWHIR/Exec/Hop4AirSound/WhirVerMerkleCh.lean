import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow

/-!
# `WhirVerAir` FSM Merkle & Channel Chip Soundness (`fsmMerkle`, `fsmCh`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-- **`s_FsmMerkle` (`W[3][3] = 1`, `op = 12..18`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmMerkle` row directly to `fsmStep`:
- `op = 17` (`OP_FSM_HALT_ACCEPT`): enforces `a0 = 1`, `step' = 0`, `st' = 0xFFFF`, `idx' = j' = a0' = a1' = 0`,
  and `fsmStep ... = some (Sum.inl true)`!
- `op ∈ {12..16, 18}`: advances `step' = step + 1` matching `fsmStep` (`LEAF_R0_EVEN`, `LEAF_R0_ODD`,
  `ASSERT_E0`, `OP_M_MUL_MEM`, `INV`, `RET_A0`, `addr = p0 + p1 * a0`)! -/
theorem fsmMerkle_row_sound (w : MacroRow Goldilocks) (hsMk : selFsmMerkle w = 1)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hres : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24) (hnxt_lt : nxt < Goldilocks.order)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1) →
      let isR0 := w 2 14 + w 2 15
      let addr := (w 1 18 + w 1 19 * w 1 5).toNat
      addr < memSize ∧
      mem addr =
        ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
         isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
         isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
         isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
         isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩)
    (tape : FsmTape)
    (hWit : tape.witScalar step = w 2 19)
    (hInv : tape.invWit step = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hRpc : w 2 15 = 1 → tape.packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64)) :
    ∃ op : Nat, 12 ≤ op ∧ op < 19 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let fo : GoldilocksExt5 := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      (op = 17 ∧ w 1 5 = 1 ∧ w 1 7 = 0 ∧ w 1 8 = Goldilocks.ofNat fsmHaltSentinel ∧
        w 1 10 = 0 ∧ w 1 11 = 0 ∧ w 1 12 = 0 ∧ w 1 13 = 0 ∧
        fsmStep pubIo memSize tape entry sCur = some (Sum.inl true)) ∨
      (op ≠ 17 ∧
        ∃ sNext : FsmState,
          fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
          sNext.step = step + 1 ∧ sNext.st < Goldilocks.order ∧
          w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat sNext.st ∧
          w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
          (sNext.e =
            if op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
            else if op = 15 then fo
            else if op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
            else eCur) ∧
          sNext.y = yCur ∧
          ((op = 12 ∨ op = 13) →
            w 2 14 + w 2 15 = 1 ∧
            sNext.mem = fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then fo else mem a) ∧
          ((op ≠ 12 ∧ op ≠ 13) → w 2 14 + w 2 15 = 0 ∧ sNext.mem = mem)) := by
  have _ := hwSt
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 1 2  | _ => w 1 9
  have hohBool : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmMerkle w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmMerkleResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMk (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hHdr : ∀ (i : Nat) (hi : i < 13),
      let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
      let opVal := fieldOfNat opMrkLeafR0Even * oh 0 + fieldOfNat opMrkLeafR0Odd * oh 1 +
        fieldOfNat opMrkAssertE0 * oh 2 + fieldOfNat opMMulMem * oh 3 +
        fieldOfNat opMrkInv * oh 4 + fieldOfNat opFsmHaltAccept * oh 5 +
        fieldOfNat opFsmRetA0 * oh 6
      let isR0 := oh 0 + oh 1
      let memEn := isR0 + oh 3 + oh 4
      let notHalt := (1 : Goldilocks) - oh 5
      let stNxt := notHalt - oh 6
      let keepA0 := oh 2 + oh 3 + oh 4 + oh 6
      ([ selFsmMerkle w * (ohSum - 1),
         selFsmMerkle w * (w 1 17 - opVal),
         selFsmMerkle w * memEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmMerkle w * notHalt * (w 1 7 - (w 1 0 + 1)),
         selFsmMerkle w * notHalt * (w 1 10 - w 1 3),
         selFsmMerkle w * stNxt * (w 1 8 - w 3 1),
         selFsmMerkle w * oh 6 * (w 1 8 - w 1 5),
         selFsmMerkle w * isR0 * (w 1 11 - (w 1 4 + 1)),
         selFsmMerkle w * (notHalt - isR0) * (w 1 11 - w 1 4),
         selFsmMerkle w * isR0 * (w 1 12 - (w 1 5 + 1)),
         selFsmMerkle w * keepA0 * (w 1 12 - w 1 5),
         selFsmMerkle w * oh 0 * (w 1 13 - w 2 19),
         selFsmMerkle w * (notHalt - oh 0) * (w 1 13 - w 1 6) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMerkleResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi)))
  have hWire : ∀ (k : Fin 5) (i : Nat) (hi : i < 9),
      let isR0 := oh 0 + oh 1
      let zeroFaFb := oh 2 + oh 5 + oh 6
      let zeroFd := oh 3 + oh 4 + oh 5 + oh 6
      let oneK : Goldilocks := if k.val == 0 then 1 else 0
      let auxK : Goldilocks := if k.val == 0 then w 2 19 else 0
      ([ selFsmMerkle w * isR0 * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨5 + k.val, by omega⟩),
         selFsmMerkle w * isR0 * (w 0 ⟨5 + k.val, by omega⟩ - auxK),
         selFsmMerkle w * oh 3 * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMerkle w * oh 2 * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selFsmMerkle w * oh 2 * w 0 ⟨15 + k.val, by omega⟩,
         selFsmMerkle w * oh 4 * (w 0 ⟨15 + k.val, by omega⟩ - oneK),
         selFsmMerkle w * zeroFaFb * w 0 ⟨k.val, by omega⟩,
         selFsmMerkle w * zeroFaFb * w 0 ⟨5 + k.val, by omega⟩,
         selFsmMerkle w * zeroFd * w 0 ⟨10 + k.val, by omega⟩ ][i]'hi) = Goldilocks.zero := fun k i hi => by
    refine hres _ ?_
    unfold fsmMerkleResiduals
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.getElem_mem hi⟩))
  have hHalt : ∀ (i : Nat) (hi : i < 7),
      ([ selFsmMerkle w * oh 5 * (w 1 5 - 1),
         selFsmMerkle w * oh 5 * w 1 7,
         selFsmMerkle w * oh 5 * (w 1 8 - fieldOfNat fsmHaltSentinel),
         selFsmMerkle w * oh 5 * w 1 10,
         selFsmMerkle w * oh 5 * w 1 11,
         selFsmMerkle w * oh 5 * w 1 12,
         selFsmMerkle w * oh 5 * w 1 13 ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmMerkleResiduals
    exact List.mem_append_right _ (List.getElem_mem hi)
  have hsum : ((List.finRange 7).map oh).sum = 1 := by
    rw [gl_sum_fin7]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMk (hHdr 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 7, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 17 = Goldilocks.ofNat (12 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMk (hHdr 1 (by decide)))
    rw [h0, hoh_ev 0, hoh_ev 1, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]
    fin_cases kOp <;> decide
  have hFmaEq := ext5Fma_refines_mul_add _ _ _ _ hFma
  have hstepN_of : kOp.val ≠ 5 → w 1 7 = Goldilocks.ofNat (step + 1) := fun hne => by
    have hs : selFsmMerkle w * ((1 : Goldilocks) - oh 5) = 1 := by
      rw [hsMk, hoh_ev 5]; fin_cases kOp <;> simp at hne ⊢ <;> decide
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 3 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hidxN_of : kOp.val ≠ 5 → w 1 10 = w 1 3 := fun hne => by
    have hs : selFsmMerkle w * ((1 : Goldilocks) - oh 5) = 1 := by
      rw [hsMk, hoh_ev 5]; fin_cases kOp <;> simp at hne ⊢ <;> decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 4 (by decide)))
  have hstN_of : kOp.val < 5 → w 1 8 = Goldilocks.ofNat nxt := fun hlt => by
    have hs : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 6) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 6]; fin_cases kOp <;> simp at hlt ⊢ <;> decide
    exact (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs (hHdr 5 (by decide)))).trans hwNxt
  have haddr_eq : (w 1 18).add ((w 1 19).mul (w 1 5)) = w 1 18 + w 1 19 * w 1 5 := rfl
  refine ⟨12 + kOp.val, by omega, by omega, hwOp, ?_⟩
  fin_cases kOp
  · -- `op = 12`: `OP_MRK_LEAF_R0_EVEN`
    right
    have hisR0 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hmk30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hmk40 : w 2 18 = 0 := hkOp0 4 (by decide)
    have hMemFd : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hisR0, hmk30, hmk40]
      have h10 : ∀ x y : Goldilocks, 1 * x + (0 + 0) * y = x := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsR0 : selFsmMerkle w * (oh 0 + oh 1) = 1 := by rw [hsMk, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = GoldilocksExt5.embed (w 2 19) := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 1 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ (GoldilocksExt5.embed (w 2 19))).add
          (mem (w 1 18 + w 1 19 * w 1 5).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hjN : w 1 11 = (w 1 4).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 7 (by decide)))
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 9 (by decide)))
    have hs0 : selFsmMerkle w * oh 0 = 1 := by rw [hsMk, hoh_ev 0]; exact gl_mul_one_one
    have ha1N : w 1 13 = w 2 19 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs0 (hHdr 11 (by decide)))
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := (w 1 4).add Goldilocks.one,
        a0 := (w 1 5).add Goldilocks.one, a1 := w 2 19,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
        mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else mem a },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun _ => ⟨hisR0, rfl⟩, fun h => absurd rfl h.1⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, beq_self_eq_true, show ((12 : Nat) == 0) = false from rfl,
      show ((12 : Nat) == 1) = false from rfl, show ((12 : Nat) == 2) = false from rfl,
      show ((12 : Nat) == 3) = false from rfl, show ((12 : Nat) == 4) = false from rfl,
      show ((12 : Nat) == 5) = false from rfl, show ((12 : Nat) == 6) = false from rfl,
      show ((12 : Nat) == 7) = false from rfl, show ((12 : Nat) == 8) = false from rfl,
      show ((12 : Nat) == 9) = false from rfl, show ((12 : Nat) == 10) = false from rfl,
      show ((12 : Nat) == 11) = false from rfl, Bool.false_eq_true, hWit, haddr_eq, not_le.mpr hAddrLt]
    rw [← hfoEq]
  · -- `op = 13`: `OP_MRK_LEAF_R0_ODD`
    right
    have hisR0 : w 2 14 + w 2 15 = 1 := by change oh 0 + oh 1 = 1; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hmk30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hmk40 : w 2 18 = 0 := hkOp0 4 (by decide)
    have hMemFd : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
      rw [hMemEq, hisR0, hmk30, hmk40]
      have h10 : ∀ x y : Goldilocks, 1 * x + (0 + 0) * y = x := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h10, h10, h10, h10, h10]
    have hsR0 : selFsmMerkle w * (oh 0 + oh 1) = 1 := by rw [hsMk, hoh_ev 0, hoh_ev 1]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 0 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfb : ext5OfCoords (fun k => w 0 ⟨5 + k.val, by omega⟩) = GoldilocksExt5.embed (w 2 19) := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hWire k 1 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.embed; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        (GoldilocksExt5.mul ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ (GoldilocksExt5.embed (w 2 19))).add
          (mem (w 1 18 + w 1 19 * w 1 5).toNat) := by
      have hf := hFmaEq; rw [hfa, hfb] at hf; dsimp only [ext5OfCoords] at hf; rw [hMemFd]; exact hf
    have hjN : w 1 11 = (w 1 4).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 7 (by decide)))
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsR0 (hHdr 9 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    have hpack := hRpc hkOp1
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := (w 1 4).add Goldilocks.one,
        a0 := (w 1 5).add Goldilocks.one, a1 := w 1 6,
        e := ⟨(w 2 0).add Goldilocks.one, w 2 1, w 2 2, w 2 3, w 2 4⟩,
        y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
        mem := fun a => if a == (w 1 18 + w 1 19 * w 1 5).toNat then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else mem a },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp; rfl, rfl, fun _ => ⟨hisR0, rfl⟩, fun h => absurd rfl h.2⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, beq_self_eq_true, show ((13 : Nat) == 0) = false from rfl,
      show ((13 : Nat) == 1) = false from rfl, show ((13 : Nat) == 2) = false from rfl,
      show ((13 : Nat) == 3) = false from rfl, show ((13 : Nat) == 4) = false from rfl,
      show ((13 : Nat) == 5) = false from rfl, show ((13 : Nat) == 6) = false from rfl,
      show ((13 : Nat) == 7) = false from rfl, show ((13 : Nat) == 8) = false from rfl,
      show ((13 : Nat) == 9) = false from rfl, show ((13 : Nat) == 10) = false from rfl,
      show ((13 : Nat) == 11) = false from rfl, show ((13 : Nat) == 12) = false from rfl,
      Bool.false_eq_true, hWit, haddr_eq, not_le.mpr hAddrLt, hpack, bne_self_eq_false]
    rw [← hfoEq]
  · -- `op = 14`: `OP_MRK_ASSERT_E0`
    right
    have hs2 : selFsmMerkle w * oh 2 = 1 := by rw [hsMk, hoh_ev 2]; exact gl_mul_one_one
    have hsz : selFsmMerkle w * (oh 2 + oh 5 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 5, hoh_ev 6]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hsz (hWire k 6 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hWire k 3 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfo0 : ext5OfCoords (fun k => w 0 ⟨15 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hs2 (hWire k 4 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have heZero : (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
      have hf := hFmaEq; rw [hfa, hfd, hfo0] at hf
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero] using hm.symm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, beq_self_eq_true,
      show ((14 : Nat) == 0) = false from rfl, show ((14 : Nat) == 1) = false from rfl,
      show ((14 : Nat) == 2) = false from rfl, show ((14 : Nat) == 3) = false from rfl,
      show ((14 : Nat) == 4) = false from rfl, show ((14 : Nat) == 5) = false from rfl,
      show ((14 : Nat) == 6) = false from rfl, show ((14 : Nat) == 7) = false from rfl,
      show ((14 : Nat) == 8) = false from rfl, show ((14 : Nat) == 9) = false from rfl,
      show ((14 : Nat) == 10) = false from rfl, show ((14 : Nat) == 11) = false from rfl,
      show ((14 : Nat) == 12) = false from rfl, show ((14 : Nat) == 13) = false from rfl,
      Bool.false_eq_true]
    rw [heZero]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `op = 15`: `OP_M_MUL_MEM` (`E' = E * MEM[p0 + p1 * a0]`)
    right
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmk31 : w 2 17 = 1 := hkOp1
    have hmk40 : w 2 18 = 0 := hkOp0 4 (by decide)
    have hMemFb : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by
      rw [hMemEq, hr00, hmk31, hmk40]
      have h01 : ∀ x y : Goldilocks, 0 * x + (1 + 0) * y = y := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h01, h01, h01, h01, h01]
    have hs3 : selFsmMerkle w * oh 3 = 1 := by rw [hsMk, hoh_ev 3]; exact gl_mul_one_one
    have hsfd : selFsmMerkle w * (oh 3 + oh 4 + oh 5 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hfa : ext5OfCoords (fun k => w 0 ⟨k.val, by omega⟩) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs3 (hWire k 2 (by decide)))
      unfold ext5OfCoords; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hsfd (hWire k 8 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfoEq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
        GoldilocksExt5.mul ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ (mem (w 1 18 + w 1 19 * w 1 5).toNat) := by
      have hf := hFmaEq; rw [hfa, hfd] at hf; rw [hMemFb]
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5_toModel_mul, ext5OfCoords] using hm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, beq_self_eq_true,
      show ((15 : Nat) == 0) = false from rfl, show ((15 : Nat) == 1) = false from rfl,
      show ((15 : Nat) == 2) = false from rfl, show ((15 : Nat) == 3) = false from rfl,
      show ((15 : Nat) == 4) = false from rfl, show ((15 : Nat) == 5) = false from rfl,
      show ((15 : Nat) == 6) = false from rfl, show ((15 : Nat) == 7) = false from rfl,
      show ((15 : Nat) == 8) = false from rfl, show ((15 : Nat) == 9) = false from rfl,
      show ((15 : Nat) == 10) = false from rfl, show ((15 : Nat) == 11) = false from rfl,
      show ((15 : Nat) == 12) = false from rfl, show ((15 : Nat) == 13) = false from rfl,
      show ((15 : Nat) == 14) = false from rfl, Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt, ← hfoEq]
  · -- `op = 16`: `OP_MRK_INV`
    right
    have hmem1 : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 := by
      change oh 0 + oh 1 + oh 3 + oh 4 = 1; rw [hoh_ev 0, hoh_ev 1, hoh_ev 3, hoh_ev 4]; decide
    have ⟨hAddrLt, hMemEq⟩ := hMemOk hmem1
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    have hmk30 : w 2 17 = 0 := hkOp0 3 (by decide)
    have hmk41 : w 2 18 = 1 := hkOp1
    have hMemFb : mem (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by
      rw [hMemEq, hr00, hmk30, hmk41]
      have h01 : ∀ x y : Goldilocks, 0 * x + (0 + 1) * y = y := fun x y =>
        toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
      rw [h01, h01, h01, h01, h01]
    have hs4 : selFsmMerkle w * oh 4 = 1 := by rw [hsMk, hoh_ev 4]; exact gl_mul_one_one
    have hsfd : selFsmMerkle w * (oh 3 + oh 4 + oh 5 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 3, hoh_ev 4, hoh_ev 5, hoh_ev 6]; decide
    have hfd : ext5OfCoords (fun k => w 0 ⟨10 + k.val, by omega⟩) = GoldilocksExt5.zero := by
      have hc := fun k : Fin 5 => gl_mul_eq_zero_of_one hsfd (hWire k 8 (by decide))
      unfold ext5OfCoords GoldilocksExt5.zero; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    have hfo1 : ext5OfCoords (fun k => w 0 ⟨15 + k.val, by omega⟩) = GoldilocksExt5.one := by
      have hc := fun k : Fin 5 => gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hWire k 5 (by decide)))
      unfold ext5OfCoords GoldilocksExt5.one; dsimp only; rw [hc 0, hc 1, hc 2, hc 3, hc 4]; rfl
    have hmul1 : GoldilocksExt5.mul ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ (mem (w 1 18 + w 1 19 * w 1 5).toNat) =
        GoldilocksExt5.one := by
      have hf := hFmaEq; rw [hfd, hfo1] at hf; rw [hMemFb]
      apply toModel_injective
      have hm := congrArg GoldilocksExt5.toModel hf
      simpa [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ext5_toModel_zero, ext5_toModel_mul, ext5OfCoords] using hm.symm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    refine ⟨by decide,
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, hnxt_lt, hstepN_of (by decide), hstN_of (by decide), hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, beq_self_eq_true,
      show ((16 : Nat) == 0) = false from rfl, show ((16 : Nat) == 1) = false from rfl,
      show ((16 : Nat) == 2) = false from rfl, show ((16 : Nat) == 3) = false from rfl,
      show ((16 : Nat) == 4) = false from rfl, show ((16 : Nat) == 5) = false from rfl,
      show ((16 : Nat) == 6) = false from rfl, show ((16 : Nat) == 7) = false from rfl,
      show ((16 : Nat) == 8) = false from rfl, show ((16 : Nat) == 9) = false from rfl,
      show ((16 : Nat) == 10) = false from rfl, show ((16 : Nat) == 11) = false from rfl,
      show ((16 : Nat) == 12) = false from rfl, show ((16 : Nat) == 13) = false from rfl,
      show ((16 : Nat) == 14) = false from rfl, show ((16 : Nat) == 15) = false from rfl,
      Bool.false_eq_true, haddr_eq, not_le.mpr hAddrLt]
    rw [hInv, hmul1]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `op = 17`: `OP_FSM_HALT_ACCEPT`
    left
    have hs5 : selFsmMerkle w * oh 5 = 1 := by rw [hsMk, hoh_ev 5]; exact gl_mul_one_one
    have ha01 : w 1 5 = 1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHalt 0 (by decide)))
    have hst0 := gl_mul_eq_zero_of_one hs5 (hHalt 1 (by decide))
    have hstH : w 1 8 = Goldilocks.ofNat fsmHaltSentinel := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hHalt 2 (by decide)))
      exact h.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))
    have hidx0 := gl_mul_eq_zero_of_one hs5 (hHalt 3 (by decide))
    have hj0 := gl_mul_eq_zero_of_one hs5 (hHalt 4 (by decide))
    have ha00 := gl_mul_eq_zero_of_one hs5 (hHalt 5 (by decide))
    have ha10 := gl_mul_eq_zero_of_one hs5 (hHalt 6 (by decide))
    refine ⟨rfl, ha01, hst0, hstH, hidx0, hj0, ha00, ha10, ?_⟩
    have ha01' : w 1 5 = Goldilocks.one := ha01
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept,
      beq_self_eq_true, show ((17 : Nat) == 0) = false from rfl, show ((17 : Nat) == 1) = false from rfl,
      show ((17 : Nat) == 2) = false from rfl, show ((17 : Nat) == 3) = false from rfl,
      show ((17 : Nat) == 4) = false from rfl, show ((17 : Nat) == 5) = false from rfl,
      show ((17 : Nat) == 6) = false from rfl, show ((17 : Nat) == 7) = false from rfl,
      show ((17 : Nat) == 8) = false from rfl, show ((17 : Nat) == 9) = false from rfl,
      show ((17 : Nat) == 10) = false from rfl, show ((17 : Nat) == 11) = false from rfl,
      show ((17 : Nat) == 12) = false from rfl, show ((17 : Nat) == 13) = false from rfl,
      show ((17 : Nat) == 14) = false from rfl, show ((17 : Nat) == 15) = false from rfl,
      show ((17 : Nat) == 16) = false from rfl, Bool.false_eq_true, ha01']
  · -- `op = 18`: `OP_FSM_RET_A0`
    right
    have hs6 : selFsmMerkle w * oh 6 = 1 := by rw [hsMk, hoh_ev 6]; exact gl_mul_one_one
    have hstN : w 1 8 = Goldilocks.ofNat (w 1 5).toNat :=
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs6 (hHdr 6 (by decide)))).trans (gl_ofNat_toNat _).symm
    have hsj : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - (oh 0 + oh 1)) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0, hoh_ev 1]; decide
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsj (hHdr 8 (by decide)))
    have hsa0 : selFsmMerkle w * (oh 2 + oh 3 + oh 4 + oh 6) = 1 := by
      rw [hsMk, hoh_ev 2, hoh_ev 3, hoh_ev 4, hoh_ev 6]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa0 (hHdr 10 (by decide)))
    have hsa1 : selFsmMerkle w * (((1 : Goldilocks) - oh 5) - oh 0) = 1 := by
      rw [hsMk, hoh_ev 5, hoh_ev 0]; decide
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsa1 (hHdr 12 (by decide)))
    have hr00 : w 2 14 + w 2 15 = 0 := by change oh 0 + oh 1 = 0; rw [hoh_ev 0, hoh_ev 1]; decide
    refine ⟨by decide,
      { step := step + 1, st := (w 1 5).toNat, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, (w 1 5).canonical, hstepN_of (by decide), hstN, hidxN_of (by decide), hjN, ha0N, ha1N,
      by simp, rfl, fun h => absurd h (by decide), fun _ => ⟨hr00, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, opMLoadE, opMLoadY, opMStoreE, opMLoadA0,
      opMLinMem, opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq,
      opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept,
      opFsmRetA0, beq_self_eq_true, show ((18 : Nat) == 0) = false from rfl,
      show ((18 : Nat) == 1) = false from rfl, show ((18 : Nat) == 2) = false from rfl,
      show ((18 : Nat) == 3) = false from rfl, show ((18 : Nat) == 4) = false from rfl,
      show ((18 : Nat) == 5) = false from rfl, show ((18 : Nat) == 6) = false from rfl,
      show ((18 : Nat) == 7) = false from rfl, show ((18 : Nat) == 8) = false from rfl,
      show ((18 : Nat) == 9) = false from rfl, show ((18 : Nat) == 10) = false from rfl,
      show ((18 : Nat) == 11) = false from rfl, show ((18 : Nat) == 12) = false from rfl,
      show ((18 : Nat) == 13) = false from rfl, show ((18 : Nat) == 14) = false from rfl,
      show ((18 : Nat) == 15) = false from rfl, show ((18 : Nat) == 16) = false from rfl,
      show ((18 : Nat) == 17) = false from rfl, Bool.false_eq_true]

/-- **`s_FsmCh` (`W[3][5] = 1`, `op = 19..38`, finalized `#1298`) Row Soundness:**
Refines every vanishing `s_FsmCh` row (all 20 I/O, BLAKE2b, `OP_CH_STORE_A0`, Merkle-merge with
`Y[0]` auto-step `+26` & `idx' = idx + 1`, Mark-Node `active: 1 → 0` with `s_v < 4096`, DAG Push/Pop,
and register-move opcodes) directly to `fsmStep`! -/
theorem fsmCh_row_sound (w : MacroRow Goldilocks) (hsCh : selFsmCh w = 1)
    (hres : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
    (step st nxt : Nat) (hstep_lt : step < 2 ^ 24)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwSt : w 1 1 = Goldilocks.ofNat st)
    (hwNxt : w 3 1 = Goldilocks.ofNat nxt)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5) (tape : FsmTape)
    (hWitS :
      (fsmChOh w ⟨10, by decide⟩ = 1 → tape.witScalar step = w 0 5 + fieldOfNat 256 * w 0 6) ∧
      (fsmChOh w ⟨10, by decide⟩ = 0 → tape.witScalar step = w 1 12))
    (hWitSib : ∀ k : Fin 8, tape.witSib step k = w 0 ⟨k.val, by omega⟩)
    (hRpc :
      (fsmChOh w ⟨0, by decide⟩ = 1 → pubIo (w 1 18 + w 1 4).toNat = some (w 0 0, w 0 1, w 0 2, w 0 3)) ∧
      (fsmChOh w ⟨1, by decide⟩ = 1 →
        (w 1 19).toNat < 2 ∧ (w 3 0).toNat < 2 ∧ (w 1 18 + w 1 6).toNat < 2 ^ 32 ∧
        ((w 3 0).toNat = 1 → (w 2 0).toNat < numBlake2bDomains) ∧
        tape.b2Table (w 1 5).toNat =
          Blake2b.compress
            (if (w 3 0).toNat == 1 then blake2bDomainH0 (w 2 0).toNat else tape.b2Table (w 2 0).toNat)
            (packTableBlock tape.packTable (w 1 5).toNat)
            (w 1 18 + w 1 6).toNat.toUInt64 0 ((w 1 19).toNat == 1)) ∧
      (fsmChOh w ⟨2, by decide⟩ = 1 → (w 1 18).toNat < memSize) ∧
      (fsmChOh w ⟨3, by decide⟩ = 1 →
        (w 1 4).toNat < 4 ∧ digest64LaneLimbs (tape.b2Table (w 1 5).toNat) (w 1 4).toNat = (w 0 0, w 0 1, w 0 2, w 0 3)) ∧
      (fsmChOh w ⟨4, by decide⟩ = 1 →
        tape.packTable (w 1 5).toNat = ((w 1 6).toNat.toUInt64, (w 2 0).toNat.toUInt64)) ∧
      (fsmChOh w ⟨5, by decide⟩ = 1 →
        (w 2 0).toNat < 2 ^ 32 ∧ (w 2 1).toNat < 2 ^ 32 ∧ (w 2 2).toNat < 2 ^ 32 ∧ (w 2 3).toNat < 2 ^ 32 ∧
        tape.packTable (w 1 5).toNat =
          ((w 2 0).toNat.toUInt64 ||| ((w 2 1).toNat.toUInt64 <<< 32),
           (w 2 2).toNat.toUInt64 ||| ((w 2 3).toNat.toUInt64 <<< 32))) ∧
      (fsmChOh w ⟨6, by decide⟩ = 1 →
        ((w 1 18).toNat = splitModeU32 ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2 ^ 32) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2 ^ 32)) ∨
        ((w 1 18).toNat = splitModeByte ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 256) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 256)) ∨
        ((w 1 18).toNat = splitModeBit ∧ w 1 12 = Goldilocks.ofNat ((w 1 5).toNat % 2) ∧ w 1 13 = Goldilocks.ofNat ((w 1 5).toNat / 2))) ∧
      (fsmChOh w ⟨7, by decide⟩ = 1 →
        tape.b2Table (w 2 5).toNat =
          Blake2bDomain.whirNode.compressPair (tape.b2Table (w 2 0).toNat) (tape.b2Table (w 2 1).toNat)) ∧
      (fsmChOh w ⟨8, by decide⟩ = 1 →
        (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
        (let pb := ((Goldilocks.ofNat 8).mul (w 2 5) |>.add (w 1 18)).toNat
         tape.packTable pb =
           ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
            (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
         tape.packTable (pb + 1) =
           ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
            (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32)))) ∧
      (fsmChOh w ⟨9, by decide⟩ = 1 →
        (w 1 19).toNat < 2 ∧
        (∀ k : Fin 8, (w 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
        (let pb := (((Goldilocks.ofNat 8).mul (w 2 5)).add (w 1 18) |>.add (Goldilocks.ofNat 2)).toNat
         tape.packTable pb =
           ((w 0 0).toNat.toUInt64 ||| ((w 0 1).toNat.toUInt64 <<< 32),
            (w 0 2).toNat.toUInt64 ||| ((w 0 3).toNat.toUInt64 <<< 32)) ∧
         tape.packTable (pb + 1) =
           ((w 0 4).toNat.toUInt64 ||| ((w 0 5).toNat.toUInt64 <<< 32),
            (w 0 6).toNat.toUInt64 ||| ((w 0 7).toNat.toUInt64 <<< 32))) ∧
        (let hNode := (w 2 5).toNat
         let child := tape.b2Table (w 2 0).toNat
         let sibOff := if (w 1 19).toNat == 0 then 4 else 0
         let sib := packTableDigest tape.packTable (8 * hNode + sibOff)
         let (leftD, rightD) := if (w 1 19).toNat == 0 then (child, sib) else (sib, child)
         tape.b2Table hNode = Blake2bDomain.whirNode.compressPair leftD rightD)) ∧
      (fsmChOh w ⟨10, by decide⟩ = 1 →
        (w 0 5).toNat < 256 ∧ (w 0 6).toNat < 16 ∧
        (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat < memSize ∧
        mem (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩) ∧
      (fsmChOh w ⟨11, by decide⟩ = 1 →
        tape.dagRegs (w 1 18 + w 1 4).toNat = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩) ∧
      (fsmChOh w ⟨12, by decide⟩ = 1 →
        tape.dagRegs (w 1 18 + w 1 4).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)) :
    ∃ op : Nat, 19 ≤ op ∧ op < 39 ∧ w 1 17 = Goldilocks.ofNat op ∧
      let eCur : GoldilocksExt5 := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩
      let yCur : GoldilocksExt5 := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩
      let sCur : FsmState :=
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6, e := eCur, y := yCur, mem }
      let entry : PhaseEntry := { op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
      ∃ sNext : FsmState,
        fsmStep pubIo memSize tape entry sCur = some (Sum.inr sNext) ∧
        sNext.step = step + 1 ∧ sNext.st = nxt ∧
        w 1 7 = Goldilocks.ofNat (step + 1) ∧ w 1 8 = Goldilocks.ofNat nxt ∧
        w 1 10 = sNext.idx ∧ w 1 11 = sNext.j ∧ w 1 12 = sNext.a0 ∧ w 1 13 = sNext.a1 ∧
        (sNext.e =
          if op = 19 ∨ op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩
          else if op = 26 then ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩
          else if op = 28 then ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩
          else if op = 29 then ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩
          else if op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
          else if op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
          else if op = 37 then ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
          else eCur) ∧
        (sNext.y =
          if op = 26 ∨ op = 28 then ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩
          else yCur) ∧
        (op = 21 → fsmChOh w ⟨2, by decide⟩ = 1 ∧ fsmChOh w ⟨10, by decide⟩ = 0 ∧
          sNext.mem = fun a => if a == (w 1 18).toNat then
            GoldilocksExt5.embed ((w 1 5).add (w 3 0)) else mem a) ∧
        (op = 29 → fsmChOh w ⟨2, by decide⟩ = 0 ∧ fsmChOh w ⟨10, by decide⟩ = 1 ∧
          sNext.mem = fun a => if a == (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat then
            ⟨Goldilocks.zero, w 0 1, w 0 2, w 0 3, w 0 4⟩ else mem a) ∧
        ((op ≠ 21 ∧ op ≠ 29) → fsmChOh w ⟨2, by decide⟩ = 0 ∧ fsmChOh w ⟨10, by decide⟩ = 0 ∧
          sNext.mem = mem) := by
  have _ := hwSt
  let oh := fsmChOh w
  have hohBool : ∀ k : Fin 20, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selFsmCh w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold fsmChResiduals
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsCh (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hTail : ∀ (i : Nat) (hi : i < 23),
      let ohSum := (List.finRange 20).foldl (fun acc k => acc + oh k) (0 : Goldilocks)
      let opVal := (List.finRange 20).foldl (fun acc k => acc + fieldOfNat (opChPubIo + k.val) * oh k) (0 : Goldilocks)
      let chMrg := oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩
      let a0Inc1 := oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩
      let a0FromE0 := oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩
      let keepA0 := (1 : Goldilocks) - oh ⟨2, by decide⟩ - a0Inc1 - oh ⟨6, by decide⟩ - chMrg -
        oh ⟨10, by decide⟩ - a0FromE0 - oh ⟨17, by decide⟩
      let chMemEn := oh ⟨2, by decide⟩ + oh ⟨10, by decide⟩
      ([ selFsmCh w * (ohSum - 1),
         selFsmCh w * (w 1 17 - opVal),
         selFsmCh w * (w 1 7 - (w 1 0 + 1)),
         selFsmCh w * (w 1 8 - w 3 1),
         selFsmCh w * ((1 : Goldilocks) - oh ⟨14, by decide⟩ - chMrg) * (w 1 10 - w 1 3),
         selFsmCh w * oh ⟨14, by decide⟩ * (w 1 10 - w 1 5),
         selFsmCh w * chMrg * (w 1 10 - (w 1 3 + 1)),
         selFsmCh w * ((1 : Goldilocks) - oh ⟨7, by decide⟩ - oh ⟨15, by decide⟩) * (w 1 11 - w 1 4),
         selFsmCh w * oh ⟨7, by decide⟩ * (w 1 11 - (w 1 4 - 1)),
         selFsmCh w * oh ⟨15, by decide⟩ * (w 1 11 - w 1 5),
         selFsmCh w * keepA0 * (w 1 12 - w 1 5),
         selFsmCh w * oh ⟨2, by decide⟩ * (w 1 12 - (w 1 5 + w 3 0)),
         selFsmCh w * a0Inc1 * (w 1 12 - (w 1 5 + 1)),
         selFsmCh w * chMrg * (w 1 12 - w 1 3),
         selFsmCh w * oh ⟨10, by decide⟩ * (w 1 12 - w 0 3),
         selFsmCh w * a0FromE0 * (w 1 12 - w 2 0),
         selFsmCh w * ((1 : Goldilocks) - oh ⟨6, by decide⟩ - oh ⟨10, by decide⟩ - oh ⟨16, by decide⟩) * (w 1 13 - w 1 6),
         selFsmCh w * oh ⟨10, by decide⟩ * (w 1 13 - (w 0 2 + 1)),
         selFsmCh w * oh ⟨16, by decide⟩ * (w 1 13 - w 1 5),
         selFsmCh w * chMemEn * ((w 1 0 - w 2 10) - (w 2 11 + fieldOfNat 256 * w 2 12 + fieldOfNat 65536 * w 2 13)),
         selFsmCh w * oh ⟨2, by decide⟩ * w 0 5,
         selFsmCh w * oh ⟨2, by decide⟩ * w 0 6,
         selFsmCh w * oh ⟨10, by decide⟩ * (w 0 0 - 1) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold fsmChResiduals
    exact List.mem_append_right _ (List.getElem_mem hi)
  have hsum : ((List.finRange 20).map oh).sum = 1 := by
    rw [← gl_foldl_add_zero]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) oh hohBool hsum
  have hoh_ev : ∀ k : Fin 20, oh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 17 = Goldilocks.ofNat (19 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 1 (by decide)))
    rw [h0, gl_foldl_add_zero]
    have hs := gl_sum_eq_single kOp (fun k : Fin 20 => fieldOfNat (opChPubIo + k.val) * oh k) fun j hj => by
      rw [hkOp0 j hj]; apply toZMod_injective; simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]
    rw [hs, hkOp1]
    apply toZMod_injective
    simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, mul_one, toZMod_fieldOfNat, toZMod_ofNat]; rfl
  have hstepN : w 1 7 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 2 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstN : w 1 8 = Goldilocks.ofNat nxt :=
    (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsCh (hTail 3 (by decide)))).trans hwNxt
  have hidxKeep : kOp ≠ ⟨14, by decide⟩ → kOp ≠ ⟨7, by decide⟩ → kOp ≠ ⟨9, by decide⟩ →
      w 1 10 = w 1 3 := fun h14 h7 h9 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨14, by decide⟩ - (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩)) = 1 := by
      rw [hsCh, hkOp0 ⟨14, by decide⟩ (Ne.symm h14), hkOp0 ⟨7, by decide⟩ (Ne.symm h7),
        hkOp0 ⟨9, by decide⟩ (Ne.symm h9)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 4 (by decide)))
  have hjKeep : kOp ≠ ⟨7, by decide⟩ → kOp ≠ ⟨15, by decide⟩ → w 1 11 = w 1 4 := fun h7 h15 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨7, by decide⟩ - oh ⟨15, by decide⟩) = 1 := by
      rw [hsCh, hkOp0 ⟨7, by decide⟩ (Ne.symm h7), hkOp0 ⟨15, by decide⟩ (Ne.symm h15)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 7 (by decide)))
  have ha0Keep : kOp ≠ ⟨2, by decide⟩ → kOp ≠ ⟨4, by decide⟩ → kOp ≠ ⟨5, by decide⟩ →
      kOp ≠ ⟨6, by decide⟩ → kOp ≠ ⟨7, by decide⟩ → kOp ≠ ⟨9, by decide⟩ → kOp ≠ ⟨10, by decide⟩ →
      kOp ≠ ⟨13, by decide⟩ → kOp ≠ ⟨17, by decide⟩ → kOp ≠ ⟨19, by decide⟩ →
      w 1 12 = w 1 5 := fun h2 h4 h5 h6 h7 h9 h10 h13 h17 h19 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨2, by decide⟩ - (oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩) -
        oh ⟨6, by decide⟩ - (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩) - oh ⟨10, by decide⟩ -
        (oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩) - oh ⟨17, by decide⟩) = 1 := by
      rw [hsCh, hkOp0 ⟨2, by decide⟩ (Ne.symm h2), hkOp0 ⟨4, by decide⟩ (Ne.symm h4),
        hkOp0 ⟨5, by decide⟩ (Ne.symm h5), hkOp0 ⟨6, by decide⟩ (Ne.symm h6),
        hkOp0 ⟨7, by decide⟩ (Ne.symm h7), hkOp0 ⟨9, by decide⟩ (Ne.symm h9),
        hkOp0 ⟨10, by decide⟩ (Ne.symm h10), hkOp0 ⟨13, by decide⟩ (Ne.symm h13),
        hkOp0 ⟨17, by decide⟩ (Ne.symm h17), hkOp0 ⟨19, by decide⟩ (Ne.symm h19)]
      decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 10 (by decide)))
  have ha1Keep : kOp ≠ ⟨6, by decide⟩ → kOp ≠ ⟨10, by decide⟩ → kOp ≠ ⟨16, by decide⟩ →
      w 1 13 = w 1 6 := fun h6 h10 h16 => by
    have h1 : selFsmCh w * ((1 : Goldilocks) - oh ⟨6, by decide⟩ - oh ⟨10, by decide⟩ - oh ⟨16, by decide⟩) = 1 := by
      rw [hsCh, hkOp0 ⟨6, by decide⟩ (Ne.symm h6), hkOp0 ⟨10, by decide⟩ (Ne.symm h10),
        hkOp0 ⟨16, by decide⟩ (Ne.symm h16)]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hTail 16 (by decide)))
  have hadd_j : (w 1 18).add (w 1 4) = w 1 18 + w 1 4 := rfl
  have hadd_a1 : (w 1 18).add (w 1 6) = w 1 18 + w 1 6 := rfl
  have hNotLt19 : ∀ (op : Nat), 19 ≤ op →
      (op == opMLoadE) = false ∧ (op == opMLoadY) = false ∧ (op == opMStoreE) = false ∧
      (op == opMLoadA0) = false ∧ (op == opMLinMem) = false ∧ (op == opMStoreImm) = false ∧
      (op == opMRegLin) = false ∧ (op == opMHorner) = false ∧ (op == opMFoldPair) = false ∧
      (op == opMPwTerm) = false ∧ (op == opMYSq) = false ∧ (op == opMBrEq) = false ∧
      (op == opMrkLeafR0Even) = false ∧ (op == opMrkLeafR0Odd) = false ∧ (op == opMrkAssertE0) = false ∧
      (op == opMMulMem) = false ∧ (op == opMrkInv) = false ∧ (op == opFsmHaltAccept) = false ∧
      (op == opFsmRetA0) = false := fun op hop => by
    simp only [beq_eq_false_iff_ne, ne_eq, opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem,
      opMStoreImm, opMRegLin, opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even,
      opMrkLeafR0Odd, opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0]
    omega
  refine ⟨19 + kOp.val, by omega, by omega, hwOp, ?_⟩
  have hnl := hNotLt19 (19 + kOp.val) (by omega)
  have hNoMem : kOp ≠ ⟨2, by decide⟩ → kOp ≠ ⟨10, by decide⟩ →
      fsmChOh w ⟨2, by decide⟩ = 0 ∧ fsmChOh w ⟨10, by decide⟩ = 0 := fun h2 h10 =>
    ⟨hkOp0 ⟨2, by decide⟩ (Ne.symm h2), hkOp0 ⟨10, by decide⟩ (Ne.symm h10)⟩
  fin_cases kOp
  · -- `19`: `OP_CH_PUB_IO`
    have hp := hRpc.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, beq_self_eq_true, hadd_j, hp]
  · -- `20`: `OP_CH_B2_CALL`
    obtain ⟨hf0, hisf, htlo, hdom, hb2⟩ := hRpc.2.1 hkOp1
    have hg1 : (decide ((w 1 19).toNat ≥ 2) || decide ((w 3 0).toNat ≥ 2) || decide ((w 1 18 + w 1 6).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact ⟨⟨hf0, hisf⟩, htlo⟩
    have hg2 : (((w 3 0).toNat == 1) && decide ((w 2 0).toNat ≥ numBlake2bDomains)) = false := by
      by_cases h1 : (w 3 0).toNat = 1
      · simp [h1, not_le.mpr (hdom h1)]
      · simp [beq_false_of_ne h1]
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      beq_self_eq_true, show ((20 : Nat) == 19) = false from rfl, hadd_a1, hg1, hg2]
    rw [hb2]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `21`: `OP_CH_STORE_A0` (`MEM[p0] = [a0 + p2, 0..0]`, `a0' = a0 + p2`)
    have hAddrLt := hRpc.2.2.1 hkOp1
    have hs2 : selFsmCh w * oh ⟨2, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨2, by decide⟩]; exact gl_mul_one_one
    have ha0N : w 1 12 = (w 1 5).add (w 3 0) :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs2 (hTail 11 (by decide)))
    let st21 : FsmState :=
      { step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := (w 1 5).add (w 3 0), a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
        mem := fun a => if a == (w 1 18).toNat then GoldilocksExt5.embed ((w 1 5).add (w 3 0)) else mem a }
    have hStep21 : fsmStep pubIo memSize tape
        { op := 21, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt }
        { step, st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
          e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem } =
        some (Sum.inr st21) := by
      simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hNotLt19 21 (by decide), Bool.false_eq_true,
        opChPubIo, opChB2Call, opChStoreA0, beq_self_eq_true,
        show ((21 : Nat) == 19) = false from rfl,
        show ((21 : Nat) == 20) = false from rfl, not_le.mpr hAddrLt, st21]
    refine ⟨st21, hStep21, rfl, rfl, hstepN, hstN,
      hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ?_, ha1Keep (by decide) (by decide) (by decide),
      by simp only [st21, show ¬(21 = 19 ∨ 21 = 22) from by decide,
          show (21 : Nat) ≠ 26 from by decide, show (21 : Nat) ≠ 28 from by decide,
          show (21 : Nat) ≠ 29 from by decide, show (21 : Nat) ≠ 31 from by decide,
          show (21 : Nat) ≠ 32 from by decide, show (21 : Nat) ≠ 37 from by decide, ↓reduceIte],
      by simp only [st21, show ¬(21 = 26 ∨ 21 = 28) from by decide, ↓reduceIte],
      fun _ => ⟨hkOp1, hkOp0 ⟨10, by decide⟩ (by decide), rfl⟩,
      fun h => absurd h (by decide), fun h => absurd rfl h.1⟩
    dsimp only [st21]; exact ha0N
  · -- `22`: `OP_CH_B2_READ_OUT`
    obtain ⟨hl, hdl⟩ := hRpc.2.2.2.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, Goldilocks.zero⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, beq_self_eq_true, show ((22 : Nat) == 19) = false from rfl,
      show ((22 : Nat) == 20) = false from rfl, show ((22 : Nat) == 21) = false from rfl, not_le.mpr hl, hdl]
  · -- `23`: `OP_CH_PACK_VAL_PAIR`
    have hp := hRpc.2.2.2.2.1 hkOp1
    have hs4 : selFsmCh w * (oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨4, by decide⟩, hoh_ev ⟨5, by decide⟩]; decide
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs4 (hTail 12 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := (w 1 5).add Goldilocks.one, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, beq_self_eq_true,
      show ((23 : Nat) == 19) = false from rfl, show ((23 : Nat) == 20) = false from rfl,
      show ((23 : Nat) == 21) = false from rfl, show ((23 : Nat) == 22) = false from rfl, hp]
  · -- `24`: `OP_CH_PACK_U32_PAIR`
    obtain ⟨hl0, hh0, hl1, hh1, hp⟩ := hRpc.2.2.2.2.2.1 hkOp1
    have hs5 : selFsmCh w * (oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨4, by decide⟩, hoh_ev ⟨5, by decide⟩]; decide
    have ha0N : w 1 12 = (w 1 5).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs5 (hTail 12 (by decide)))
    have hg : (decide ((w 2 0).toNat ≥ 2 ^ 32) || decide ((w 2 1).toNat ≥ 2 ^ 32) ||
        decide ((w 2 2).toNat ≥ 2 ^ 32) || decide ((w 2 3).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact ⟨⟨⟨hl0, hh0⟩, hl1⟩, hh1⟩
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := (w 1 5).add Goldilocks.one, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, beq_self_eq_true,
      show ((24 : Nat) == 19) = false from rfl, show ((24 : Nat) == 20) = false from rfl,
      show ((24 : Nat) == 21) = false from rfl, show ((24 : Nat) == 22) = false from rfl,
      show ((24 : Nat) == 23) = false from rfl, hg, hp]
  · -- `25`: `OP_CH_SPLIT_U64`
    have hsp := hRpc.2.2.2.2.2.2.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 12, a1 := w 1 13,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), rfl, rfl,
      by simp, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, beq_self_eq_true,
      show ((25 : Nat) == 19) = false from rfl, show ((25 : Nat) == 20) = false from rfl,
      show ((25 : Nat) == 21) = false from rfl, show ((25 : Nat) == 22) = false from rfl,
      show ((25 : Nat) == 23) = false from rfl, show ((25 : Nat) == 24) = false from rfl]
    rcases hsp with ⟨hm, ha0, ha1⟩ | ⟨hm, ha0, ha1⟩ | ⟨hm, ha0, ha1⟩
    · simp only [hm, splitModeU32, beq_self_eq_true, ↓reduceIte, ha0, ha1]
    · simp only [hm, splitModeU32, splitModeByte, show ((2 : Nat) == 1) = false from rfl,
        Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ha0, ha1]
    · simp only [hm, splitModeU32, splitModeByte, splitModeBit, show ((3 : Nat) == 1) = false from rfl,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ha0, ha1]
  · -- `26`: `OP_CH_MRK_MERGE_INT` (`idx' = idx + 1`, `j' = j - 1`, `a0' = idx`, `Y'[0] = Y[0] + 26`)
    have hm := hRpc.2.2.2.2.2.2.2.1 hkOp1
    have hsMrg : selFsmCh w * (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨7, by decide⟩, hoh_ev ⟨9, by decide⟩]; decide
    have hs7 : selFsmCh w * oh ⟨7, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨7, by decide⟩]; exact gl_mul_one_one
    have hidxN : w 1 10 = (w 1 3).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 6 (by decide)))
    have hjN : w 1 11 = (w 1 4).sub Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs7 (hTail 8 (by decide)))
    have ha0N : w 1 12 = w 1 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 13 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := (w 1 3).add Goldilocks.one, j := (w 1 4).sub Goldilocks.one,
              a0 := w 1 3, a1 := w 1 6,
              e := ⟨Goldilocks.one, w 2 5, w 2 2, w 2 3, Goldilocks.zero⟩,
              y := ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjN, ha0N, ha1Keep (by decide) (by decide) (by decide),
      by simp, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      beq_self_eq_true, show ((26 : Nat) == 19) = false from rfl, show ((26 : Nat) == 20) = false from rfl,
      show ((26 : Nat) == 21) = false from rfl, show ((26 : Nat) == 22) = false from rfl,
      show ((26 : Nat) == 23) = false from rfl, show ((26 : Nat) == 24) = false from rfl,
      show ((26 : Nat) == 25) = false from rfl]
    rw [hm]; simp only [beq_self_eq_true, ↓reduceIte]
  · -- `27`: `OP_CH_MRK_MERGE_SIB0` (`a0' = a0`, `pb = 8 * Y[0] + p0`)
    obtain ⟨hblt, hp0, hp1⟩ := hRpc.2.2.2.2.2.2.2.2.1 hkOp1
    have hws0 : tape.witSib step 0 = w 0 0 := hWitSib 0
    have hws1 : tape.witSib step 1 = w 0 1 := hWitSib 1
    have hws2 : tape.witSib step 2 = w 0 2 := hWitSib 2
    have hws3 : tape.witSib step 3 = w 0 3 := hWitSib 3
    have hws4 : tape.witSib step 4 = w 0 4 := hWitSib 4
    have hws5 : tape.witSib step 5 = w 0 5 := hWitSib 5
    have hws6 : tape.witSib step 6 = w 0 6 := hWitSib 6
    have hws7 : tape.witSib step 7 = w 0 7 := hWitSib 7
    have hg : (decide ((w 0 0).toNat ≥ 2 ^ 32) || decide ((w 0 1).toNat ≥ 2 ^ 32) ||
        decide ((w 0 2).toNat ≥ 2 ^ 32) || decide ((w 0 3).toNat ≥ 2 ^ 32) ||
        decide ((w 0 4).toNat ≥ 2 ^ 32) || decide ((w 0 5).toNat ≥ 2 ^ 32) ||
        decide ((w 0 6).toNat ≥ 2 ^ 32) || decide ((w 0 7).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      exact ⟨⟨⟨⟨⟨⟨⟨hblt 0, hblt 1⟩, hblt 2⟩, hblt 3⟩, hblt 4⟩, hblt 5⟩, hblt 6⟩, hblt 7⟩
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, beq_self_eq_true, show ((27 : Nat) == 19) = false from rfl,
      show ((27 : Nat) == 20) = false from rfl, show ((27 : Nat) == 21) = false from rfl,
      show ((27 : Nat) == 22) = false from rfl, show ((27 : Nat) == 23) = false from rfl,
      show ((27 : Nat) == 24) = false from rfl, show ((27 : Nat) == 25) = false from rfl,
      show ((27 : Nat) == 26) = false from rfl, hws0, hws1, hws2, hws3, hws4, hws5, hws6, hws7,
      hg, hp0, hp1, Bool.and_self]
  · -- `28`: `OP_CH_MRK_MERGE_SIB1` (`idx' = idx + 1`, `a0' = idx`, `Y'[0] = Y[0] + 26`)
    obtain ⟨hbitLt, hblt, ⟨hp0, hp1⟩, hb2⟩ := hRpc.2.2.2.2.2.2.2.2.2.1 hkOp1
    have hsMrg : selFsmCh w * (oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨7, by decide⟩, hoh_ev ⟨9, by decide⟩]; decide
    have hidxN : w 1 10 = (w 1 3).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 6 (by decide)))
    have ha0N : w 1 12 = w 1 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMrg (hTail 13 (by decide)))
    have hws0 : tape.witSib step 0 = w 0 0 := hWitSib 0
    have hws1 : tape.witSib step 1 = w 0 1 := hWitSib 1
    have hws2 : tape.witSib step 2 = w 0 2 := hWitSib 2
    have hws3 : tape.witSib step 3 = w 0 3 := hWitSib 3
    have hws4 : tape.witSib step 4 = w 0 4 := hWitSib 4
    have hws5 : tape.witSib step 5 = w 0 5 := hWitSib 5
    have hws6 : tape.witSib step 6 = w 0 6 := hWitSib 6
    have hws7 : tape.witSib step 7 = w 0 7 := hWitSib 7
    have hg : (decide ((w 1 19).toNat ≥ 2) ||
        decide ((w 0 0).toNat ≥ 2 ^ 32) || decide ((w 0 1).toNat ≥ 2 ^ 32) ||
        decide ((w 0 2).toNat ≥ 2 ^ 32) || decide ((w 0 3).toNat ≥ 2 ^ 32) ||
        decide ((w 0 4).toNat ≥ 2 ^ 32) || decide ((w 0 5).toNat ≥ 2 ^ 32) ||
        decide ((w 0 6).toNat ≥ 2 ^ 32) || decide ((w 0 7).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hbitLt, hblt 0⟩, hblt 1⟩, hblt 2⟩, hblt 3⟩, hblt 4⟩, hblt 5⟩, hblt 6⟩, hblt 7⟩
    refine ⟨{ step := step + 1, st := nxt, idx := (w 1 3).add Goldilocks.one, j := w 1 4, a0 := w 1 3, a1 := w 1 6,
              e := ⟨Goldilocks.one, w 2 5, w 2 1, ((w 2 2).sub (w 1 19)).mul inv2Base, Goldilocks.zero⟩,
              y := ⟨(w 2 5).add (Goldilocks.ofNat 26), w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, beq_self_eq_true, show ((28 : Nat) == 19) = false from rfl,
      show ((28 : Nat) == 20) = false from rfl, show ((28 : Nat) == 21) = false from rfl,
      show ((28 : Nat) == 22) = false from rfl, show ((28 : Nat) == 23) = false from rfl,
      show ((28 : Nat) == 24) = false from rfl, show ((28 : Nat) == 25) = false from rfl,
      show ((28 : Nat) == 26) = false from rfl, show ((28 : Nat) == 27) = false from rfl,
      hws0, hws1, hws2, hws3, hws4, hws5, hws6, hws7, hg]
    dsimp only at hb2 ⊢
    rw [hp0, hp1, hb2]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · -- `29`: `OP_CH_MRK_MARK_NODE` (`sV = w05 + 256*w06 < 4096`, `a0' = w03`, `a1' = w02 + 1`, `E' = [w01, w02+1, w03, w04, 0]`)
    obtain ⟨hb5, hb6, hAddrLt, hMemEq⟩ := hRpc.2.2.2.2.2.2.2.2.2.2.1 hkOp1
    have hs10 : selFsmCh w * oh ⟨10, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨10, by decide⟩]; exact gl_mul_one_one
    have hact1 : w 0 0 = Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs10 (hTail 22 (by decide)))
    have ha0N : w 1 12 = w 0 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs10 (hTail 14 (by decide)))
    have ha1N : w 1 13 = (w 0 2).add Goldilocks.one := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs10 (hTail 17 (by decide)))
    have hsVLt : (w 0 5 + fieldOfNat 256 * w 0 6).toNat < 4096 := by
      have hord : 4096 < Goldilocks.order := by unfold Goldilocks.order; omega
      have h5z : (w 0 5).toZMod = ((w 0 5).toNat : ZMod Goldilocks.order) := by
        rw [← toZMod_ofNat, gl_ofNat_toNat]
      have h6z : (w 0 6).toZMod = ((w 0 6).toNat : ZMod Goldilocks.order) := by
        rw [← toZMod_ofNat, gl_ofNat_toNat]
      have h1 : w 0 5 + fieldOfNat 256 * w 0 6 = Goldilocks.ofNat ((w 0 5).toNat + 256 * (w 0 6).toNat) := by
        apply toZMod_injective
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat, h5z, h6z]
        push_cast; ring
      rw [h1, gl_toNat_ofNat_of_lt (by omega)]; omega
    have hadd_sv : (w 1 18).add (w 0 5 + fieldOfNat 256 * w 0 6) = w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6) := rfl
    have hg : (decide ((w 0 5 + fieldOfNat 256 * w 0 6).toNat ≥ 4096) ||
        decide ((w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat ≥ memSize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact ⟨hsVLt, hAddrLt⟩
    have hwit10 := hWitS.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 0 3, a1 := (w 0 2).add Goldilocks.one,
              e := ⟨w 0 1, (w 0 2).add Goldilocks.one, w 0 3, w 0 4, Goldilocks.zero⟩,
              y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩,
              mem := fun a => if a == (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat then
                ⟨Goldilocks.zero, w 0 1, w 0 2, w 0 3, w 0 4⟩ else mem a },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0N, ha1N, by simp, by simp, fun h => absurd h (by decide),
      fun _ => ⟨hkOp0 ⟨2, by decide⟩ (by decide), hkOp1, rfl⟩, fun h => absurd rfl h.2⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, beq_self_eq_true,
      show ((29 : Nat) == 19) = false from rfl, show ((29 : Nat) == 20) = false from rfl,
      show ((29 : Nat) == 21) = false from rfl, show ((29 : Nat) == 22) = false from rfl,
      show ((29 : Nat) == 23) = false from rfl, show ((29 : Nat) == 24) = false from rfl,
      show ((29 : Nat) == 25) = false from rfl, show ((29 : Nat) == 26) = false from rfl,
      show ((29 : Nat) == 27) = false from rfl, show ((29 : Nat) == 28) = false from rfl,
      hwit10, hadd_sv, hg, hMemEq, hact1, bne_self_eq_false]
  · -- `30`: `OP_CH_DAG_PUSH`
    have hdp := hRpc.2.2.2.2.2.2.2.2.2.2.2.1 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, beq_self_eq_true,
      show ((30 : Nat) == 19) = false from rfl, show ((30 : Nat) == 20) = false from rfl,
      show ((30 : Nat) == 21) = false from rfl, show ((30 : Nat) == 22) = false from rfl,
      show ((30 : Nat) == 23) = false from rfl, show ((30 : Nat) == 24) = false from rfl,
      show ((30 : Nat) == 25) = false from rfl, show ((30 : Nat) == 26) = false from rfl,
      show ((30 : Nat) == 27) = false from rfl, show ((30 : Nat) == 28) = false from rfl,
      show ((30 : Nat) == 29) = false from rfl, hadd_j, hdp]
  · -- `31`: `OP_CH_DAG_POP`
    have hdp := hRpc.2.2.2.2.2.2.2.2.2.2.2.2 hkOp1
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, beq_self_eq_true,
      show ((31 : Nat) == 19) = false from rfl, show ((31 : Nat) == 20) = false from rfl,
      show ((31 : Nat) == 21) = false from rfl, show ((31 : Nat) == 22) = false from rfl,
      show ((31 : Nat) == 23) = false from rfl, show ((31 : Nat) == 24) = false from rfl,
      show ((31 : Nat) == 25) = false from rfl, show ((31 : Nat) == 26) = false from rfl,
      show ((31 : Nat) == 27) = false from rfl, show ((31 : Nat) == 28) = false from rfl,
      show ((31 : Nat) == 29) = false from rfl, show ((31 : Nat) == 30) = false from rfl, hadd_j, hdp]
  · -- `32`: `OP_CH_E_ROTATE`
    have hs13 : selFsmCh w * (oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨13, by decide⟩, hoh_ev ⟨19, by decide⟩]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs13 (hTail 15 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 2 0, a1 := w 1 6,
              e := ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      beq_self_eq_true, show ((32 : Nat) == 19) = false from rfl, show ((32 : Nat) == 20) = false from rfl,
      show ((32 : Nat) == 21) = false from rfl, show ((32 : Nat) == 22) = false from rfl,
      show ((32 : Nat) == 23) = false from rfl, show ((32 : Nat) == 24) = false from rfl,
      show ((32 : Nat) == 25) = false from rfl, show ((32 : Nat) == 26) = false from rfl,
      show ((32 : Nat) == 27) = false from rfl, show ((32 : Nat) == 28) = false from rfl,
      show ((32 : Nat) == 29) = false from rfl, show ((32 : Nat) == 30) = false from rfl,
      show ((32 : Nat) == 31) = false from rfl]
  · -- `33`: `OP_CH_MOV_IDX`
    have hs14 : selFsmCh w * oh ⟨14, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨14, by decide⟩]; exact gl_mul_one_one
    have hidxN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs14 (hTail 5 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 5, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxN, hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, beq_self_eq_true, show ((33 : Nat) == 19) = false from rfl,
      show ((33 : Nat) == 20) = false from rfl, show ((33 : Nat) == 21) = false from rfl,
      show ((33 : Nat) == 22) = false from rfl, show ((33 : Nat) == 23) = false from rfl,
      show ((33 : Nat) == 24) = false from rfl, show ((33 : Nat) == 25) = false from rfl,
      show ((33 : Nat) == 26) = false from rfl, show ((33 : Nat) == 27) = false from rfl,
      show ((33 : Nat) == 28) = false from rfl, show ((33 : Nat) == 29) = false from rfl,
      show ((33 : Nat) == 30) = false from rfl, show ((33 : Nat) == 31) = false from rfl,
      show ((33 : Nat) == 32) = false from rfl]
  · -- `34`: `OP_CH_MOV_J`
    have hs15 : selFsmCh w * oh ⟨15, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨15, by decide⟩]; exact gl_mul_one_one
    have hjN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs15 (hTail 9 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 5, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjN,
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, beq_self_eq_true, show ((34 : Nat) == 19) = false from rfl,
      show ((34 : Nat) == 20) = false from rfl, show ((34 : Nat) == 21) = false from rfl,
      show ((34 : Nat) == 22) = false from rfl, show ((34 : Nat) == 23) = false from rfl,
      show ((34 : Nat) == 24) = false from rfl, show ((34 : Nat) == 25) = false from rfl,
      show ((34 : Nat) == 26) = false from rfl, show ((34 : Nat) == 27) = false from rfl,
      show ((34 : Nat) == 28) = false from rfl, show ((34 : Nat) == 29) = false from rfl,
      show ((34 : Nat) == 30) = false from rfl, show ((34 : Nat) == 31) = false from rfl,
      show ((34 : Nat) == 32) = false from rfl, show ((34 : Nat) == 33) = false from rfl]
  · -- `35`: `OP_CH_MOV_A1`
    have hs16 : selFsmCh w * oh ⟨16, by decide⟩ = 1 := by rw [hsCh, hoh_ev ⟨16, by decide⟩]; exact gl_mul_one_one
    have ha1N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs16 (hTail 18 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 5,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1N, by simp, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, beq_self_eq_true, show ((35 : Nat) == 19) = false from rfl,
      show ((35 : Nat) == 20) = false from rfl, show ((35 : Nat) == 21) = false from rfl,
      show ((35 : Nat) == 22) = false from rfl, show ((35 : Nat) == 23) = false from rfl,
      show ((35 : Nat) == 24) = false from rfl, show ((35 : Nat) == 25) = false from rfl,
      show ((35 : Nat) == 26) = false from rfl, show ((35 : Nat) == 27) = false from rfl,
      show ((35 : Nat) == 28) = false from rfl, show ((35 : Nat) == 29) = false from rfl,
      show ((35 : Nat) == 30) = false from rfl, show ((35 : Nat) == 31) = false from rfl,
      show ((35 : Nat) == 32) = false from rfl, show ((35 : Nat) == 33) = false from rfl,
      show ((35 : Nat) == 34) = false from rfl]
  · -- `36`: `OP_CH_WIT_A0`
    have hwit0 := hWitS.2 (hkOp0 ⟨10, by decide⟩ (by decide))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 12, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), rfl,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, beq_self_eq_true,
      show ((36 : Nat) == 19) = false from rfl, show ((36 : Nat) == 20) = false from rfl,
      show ((36 : Nat) == 21) = false from rfl, show ((36 : Nat) == 22) = false from rfl,
      show ((36 : Nat) == 23) = false from rfl, show ((36 : Nat) == 24) = false from rfl,
      show ((36 : Nat) == 25) = false from rfl, show ((36 : Nat) == 26) = false from rfl,
      show ((36 : Nat) == 27) = false from rfl, show ((36 : Nat) == 28) = false from rfl,
      show ((36 : Nat) == 29) = false from rfl, show ((36 : Nat) == 30) = false from rfl,
      show ((36 : Nat) == 31) = false from rfl, show ((36 : Nat) == 32) = false from rfl,
      show ((36 : Nat) == 33) = false from rfl, show ((36 : Nat) == 34) = false from rfl,
      show ((36 : Nat) == 35) = false from rfl, hwit0]
  · -- `37`: `OP_CH_SET_E0`
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
              e := ⟨w 1 5, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩,
              y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide),
      ha0Keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, beq_self_eq_true,
      show ((37 : Nat) == 19) = false from rfl, show ((37 : Nat) == 20) = false from rfl,
      show ((37 : Nat) == 21) = false from rfl, show ((37 : Nat) == 22) = false from rfl,
      show ((37 : Nat) == 23) = false from rfl, show ((37 : Nat) == 24) = false from rfl,
      show ((37 : Nat) == 25) = false from rfl, show ((37 : Nat) == 26) = false from rfl,
      show ((37 : Nat) == 27) = false from rfl, show ((37 : Nat) == 28) = false from rfl,
      show ((37 : Nat) == 29) = false from rfl, show ((37 : Nat) == 30) = false from rfl,
      show ((37 : Nat) == 31) = false from rfl, show ((37 : Nat) == 32) = false from rfl,
      show ((37 : Nat) == 33) = false from rfl, show ((37 : Nat) == 34) = false from rfl,
      show ((37 : Nat) == 35) = false from rfl, show ((37 : Nat) == 36) = false from rfl]
  · -- `38`: `OP_CH_GET_E0`
    have hs19 : selFsmCh w * (oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩) = 1 := by
      rw [hsCh, hoh_ev ⟨13, by decide⟩, hoh_ev ⟨19, by decide⟩]; decide
    have ha0N := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hs19 (hTail 15 (by decide)))
    refine ⟨{ step := step + 1, st := nxt, idx := w 1 3, j := w 1 4, a0 := w 2 0, a1 := w 1 6,
              e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem },
      ?_, rfl, rfl, hstepN, hstN, hidxKeep (by decide) (by decide) (by decide), hjKeep (by decide) (by decide), ha0N,
      ha1Keep (by decide) (by decide) (by decide), by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨(hNoMem (by decide) (by decide)).1, (hNoMem (by decide) (by decide)).2, rfl⟩⟩
    simp only [fsmStep, not_le.mpr hstep_lt, ↓reduceIte, hnl, Bool.false_eq_true, opChPubIo, opChB2Call,
      opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, opChGetE0, beq_self_eq_true,
      show ((38 : Nat) == 19) = false from rfl, show ((38 : Nat) == 20) = false from rfl,
      show ((38 : Nat) == 21) = false from rfl, show ((38 : Nat) == 22) = false from rfl,
      show ((38 : Nat) == 23) = false from rfl, show ((38 : Nat) == 24) = false from rfl,
      show ((38 : Nat) == 25) = false from rfl, show ((38 : Nat) == 26) = false from rfl,
      show ((38 : Nat) == 27) = false from rfl, show ((38 : Nat) == 28) = false from rfl,
      show ((38 : Nat) == 29) = false from rfl, show ((38 : Nat) == 30) = false from rfl,
      show ((38 : Nat) == 31) = false from rfl, show ((38 : Nat) == 32) = false from rfl,
      show ((38 : Nat) == 33) = false from rfl, show ((38 : Nat) == 34) = false from rfl,
      show ((38 : Nat) == 35) = false from rfl, show ((38 : Nat) == 36) = false from rfl,
      show ((38 : Nat) == 37) = false from rfl]

end Cryptix.CertiWHIR.Exec.Hop4AirSound
