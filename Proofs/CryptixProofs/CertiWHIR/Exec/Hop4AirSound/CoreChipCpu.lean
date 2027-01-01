import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow

/-!
# `CoreChipAir` v2 CPU Row Soundness (`s_CpuAlu`, `s_CpuMemExt`, `s_CpuIo`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-- **`s_CpuAlu` (`op = 0..9`) Exact Micro-VM Step Soundness:**
Whenever `selCpuAlu w = 1`, `cpuAluResiduals w = 0`, and `step < 2^24`, the transition
`(curState → nextState)` matches `vmStep` for the exact opcode `op ∈ 0..9` (in particular,
`op = 9 HALT_ACCEPT` forces `r0 = 1`, `pcNext = 0xFFFF`, `stepNext = 0`, `rNext = 0`, `eNext = 0`)! -/
theorem sCpuAlu_row_sound (w : MacroRow Goldilocks) (hsAlu : selCpuAlu w = 1)
    (hres : ∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero)
    (step pc : Nat) (hstep_lt : step < 2 ^ 24) (_hpc_lt : pc < pcHaltSentinel)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwPc : w 1 1 = Goldilocks.ofNat pc)
    (a1 a2 : Nat) (ha1_lt : a1 < 256) (ha2_lt : a2 < 256)
    (hwA1 : w 1 17 = Goldilocks.ofNat a1) (hwA2 : w 1 18 = Goldilocks.ofNat a2)
    (hjmp_bool : w 0 16 = 1 → a1 < 2 ∧ a2 < 2)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (packTable : Nat → UInt64 × UInt64) (b2Table : Nat → Digest64) :
    ∃ (op a0 : Nat), op < 10 ∧ a0 < 4 ∧
      w 1 15 = Goldilocks.ofNat op ∧ w 1 16 = Goldilocks.ofNat a0 ∧
      let stCur : VmState :=
        { step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      let ins : VmInstr := { op, a0, a1, a2, imm := w 1 19 }
      let tape : VmTape :=
        { witScalar := fun _ => w 1 7
          witExt5 := fun _ => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩
          packTable, b2Table }
      (op = 9 ∧ w 1 2 = 1 ∧ w 1 6 = fieldOfNat pcHaltSentinel ∧ w 1 11 = 0 ∧
        w 1 7 = 0 ∧ w 1 8 = 0 ∧ w 1 9 = 0 ∧ w 1 10 = 0 ∧
        w 0 5 = 0 ∧ w 0 6 = 0 ∧ w 0 7 = 0 ∧ w 0 8 = 0 ∧ w 0 9 = 0 ∧
        vmStep pubIo memSize tape ins stCur = some (Sum.inl true)) ∨
      (op < 9 ∧ w 1 11 = Goldilocks.ofNat (step + 1) ∧
        ∃ stNext : VmState,
          vmStep pubIo memSize tape ins stCur = some (Sum.inr stNext) ∧
          stNext.step = step + 1 ∧
          w 1 6 = Goldilocks.ofNat stNext.pc ∧
          w 1 7 = stNext.r0 ∧ w 1 8 = stNext.r1 ∧ w 1 9 = stNext.r2 ∧ w 1 10 = stNext.r3 ∧
          stNext.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ ∧
          stNext.mem = mem) := by
  have hmemAlu : ∀ x ∈ cpuAluResiduals w, x = Goldilocks.zero := hres
  let aluOh : Fin 10 → Goldilocks := fun k => w 0 ⟨10 + k.val, by omega⟩
  let oh : Fin 4 → Goldilocks := fun k => w 2 ⟨k.val, by omega⟩
  -- Note `cpuAluResiduals` is left-associative (matching `gadgets.rs:722-814`):
  -- `((((((((((aluOhBools ++ aluOpAux) ++ ohRes) ++ ohAux) ++ keepRRes) ++ keepERes) ++ transPreMov) ++ movRes) ++ transPostMov) ++ haltRRes) ++ haltERes)`
  have haluBool : ∀ k : Fin 10, aluOh k = 0 ∨ aluOh k = 1 := fun k => by
    have h0 : selCpuAlu w * aluOh k * (aluOh k - 1) = Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))))))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsAlu (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hohBool : ∀ k : Fin 4, oh k = 0 ∨ oh k = 1 := fun k => by
    have h0 : selCpuAlu w * oh k * (oh k - 1) = Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp [oh]⟩)))))))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsAlu (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have haux : ∀ i (hi : i < 12),
      let aluOhSum := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 4 +
        aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8 + aluOh 9
      let aluOpVal := aluOh 1 + fieldOfNat 2 * aluOh 2 + fieldOfNat 3 * aluOh 3 +
        fieldOfNat 4 * aluOh 4 + fieldOfNat 5 * aluOh 5 + fieldOfNat 6 * aluOh 6 +
        fieldOfNat 7 * aluOh 7 + fieldOfNat 8 * aluOh 8 + fieldOfNat 9 * aluOh 9
      ([ selCpuAlu w * (aluOhSum - 1),
         selCpuAlu w * (w 1 15 - aluOpVal),
         selCpuAlu w * (oh 0 + oh 1 + oh 2 + oh 3 - 1),
         selCpuAlu w * (w 1 16 - (oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3)),
         selCpuAlu w * w 2 5 * (w 2 5 - 1),
         selCpuAlu w * w 2 5 * (w 1 2 - w 2 4),
         selCpuAlu w * (((1 : Goldilocks) - w 2 5) - (w 1 2 - w 2 4) * w 2 6),
         selCpuAlu w * (w 2 7 - (w 2 5 * w 1 19 + ((1 : Goldilocks) - w 2 5) * (w 1 1 + 1))),
         selCpuAlu w * (w 2 8 - w 1 2 * w 2 4),
         selCpuAlu w * (w 2 9 - (w 1 17 * w 1 2 + w 1 18 * w 2 4 + w 1 19)),
         selCpuAlu w * (w 2 10 - (((1 : Goldilocks) - w 1 18) * w 1 19 + w 1 18 * w 1 5)),
         selCpuAlu w * (w 2 11 - (((1 : Goldilocks) - w 1 17) * w 1 5 + w 1 17 * (w 1 1 + 1))) ][i]'hi) =
        Goldilocks.zero := fun i hi => by
    refine hmemAlu _ ?_; unfold cpuAluResiduals
    let aluOhSum := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 4 +
      aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8 + aluOh 9
    let aluOpVal := aluOh 1 + fieldOfNat 2 * aluOh 2 + fieldOfNat 3 * aluOh 3 +
      fieldOfNat 4 * aluOh 4 + fieldOfNat 5 * aluOh 5 + fieldOfNat 6 * aluOh 6 +
      fieldOfNat 7 * aluOh 7 + fieldOfNat 8 * aluOh 8 + fieldOfNat 9 * aluOh 9
    have hm : _ ∈
        [ selCpuAlu w * (aluOhSum - 1),
          selCpuAlu w * (w 1 15 - aluOpVal) ] ++
        [ selCpuAlu w * (oh 0 + oh 1 + oh 2 + oh 3 - 1),
          selCpuAlu w * (w 1 16 - (oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3)),
          selCpuAlu w * w 2 5 * (w 2 5 - 1),
          selCpuAlu w * w 2 5 * (w 1 2 - w 2 4),
          selCpuAlu w * (((1 : Goldilocks) - w 2 5) - (w 1 2 - w 2 4) * w 2 6),
          selCpuAlu w * (w 2 7 - (w 2 5 * w 1 19 + ((1 : Goldilocks) - w 2 5) * (w 1 1 + 1))),
          selCpuAlu w * (w 2 8 - w 1 2 * w 2 4),
          selCpuAlu w * (w 2 9 - (w 1 17 * w 1 2 + w 1 18 * w 2 4 + w 1 19)),
          selCpuAlu w * (w 2 10 - (((1 : Goldilocks) - w 1 18) * w 1 19 + w 1 18 * w 1 5)),
          selCpuAlu w * (w 2 11 - (((1 : Goldilocks) - w 1 17) * w 1 5 + w 1 17 * (w 1 1 + 1))) ] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hm with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ h1)))))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ h2)))))))
  -- Obtain unique `op : Fin 10` and `a0 : Fin 4`!
  have haluSum : ((List.finRange 10).map aluOh).sum = 1 := by
    rw [gl_sum_fin10]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 0 (by decide)))
  obtain ⟨opF, hop1, hop0⟩ := gl_oneHot_unique (by decide) aluOh haluBool haluSum
  have hohSum : ((List.finRange 4).map oh).sum = 1 := by
    rw [gl_sum_fin4]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 2 (by decide)))
  obtain ⟨a0F, ha01, ha00⟩ := gl_oneHot_unique (by decide) oh hohBool hohSum
  have hop_eval : ∀ k : Fin 10, aluOh k = if k = opF then 1 else 0 := fun k => by
    by_cases h : k = opF
    · subst h; simp [hop1]
    · simp [h, hop0 k h]
  have hoh_eval : ∀ k : Fin 4, oh k = if k = a0F then 1 else 0 := fun k => by
    by_cases h : k = a0F
    · subst h; simp [ha01]
    · simp [h, ha00 k h]
  -- `w 1 15 = ofNat opF.val`, `w 1 16 = ofNat a0F.val`, `vSel = w 2 4 = r[a0F]`
  have hwOp : w 1 15 = Goldilocks.ofNat opF.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 1 (by decide)))
    rw [h0, hop_eval 1, hop_eval 2, hop_eval 3, hop_eval 4, hop_eval 5,
      hop_eval 6, hop_eval 7, hop_eval 8, hop_eval 9]
    fin_cases opF <;> decide
  have hwA0 : w 1 16 = Goldilocks.ofNat a0F.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 3 (by decide)))
    rw [h0, hoh_eval 1, hoh_eval 2, hoh_eval 3]
    fin_cases a0F <;> decide
  have hvSel : w 2 4 = w 1 ⟨2 + a0F.val, by omega⟩ := by
    have h0 : selCpuAlu w * oh a0F * (w 2 4 - w 1 ⟨2 + a0F.val, by omega⟩) = Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a0F, List.mem_finRange a0F, by simp [oh]⟩)))))))))
    have h1 : selCpuAlu w * oh a0F = 1 := by rw [hsAlu, ha01]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 h0)
  have hmovR : ∀ k : Fin 4, w 2 ⟨12 + k.val, by omega⟩ =
      if k = a0F then w 1 2 else w 1 ⟨2 + k.val, by omega⟩ := fun k => by
    have h0 : selCpuAlu w * (w 2 ⟨12 + k.val, by omega⟩ -
        (oh k * w 1 2 + ((1 : Goldilocks) - oh k) * w 1 ⟨2 + k.val, by omega⟩)) =
        Goldilocks.zero := by
      refine hmemAlu _ ?_; unfold cpuAluResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by simp [oh]⟩)))))))))
    have h1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu h0)
    by_cases hk : k = a0F
    · subst hk; simp only [↓reduceIte]; apply toZMod_injective
      rw [h1, ha01]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one]
    · simp only [hk, ↓reduceIte]; apply toZMod_injective
      rw [h1, ha00 k hk]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
  -- Equality flag `eqF = w 2 5 = (if r0 == vSel then 1 else 0)`
  have heqF : w 2 5 = if w 1 2 == w 2 4 then 1 else 0 := by
    have hbool : w 2 5 = 0 ∨ w 2 5 = 1 :=
      gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsAlu (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod (haux 4 (by decide))
        simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hzero := haux 5 (by decide)
    have hinv := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 6 (by decide)))
    by_cases he : w 1 2 = w 2 4
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rcases hbool with hf0 | hf1
      · exfalso
        have hz := congrArg Goldilocks.toZMod hinv
        rw [hf0, he, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, sub_zero, Goldilocks.toZMod_mul,
          Goldilocks.toZMod_sub, sub_self, zero_mul] at hz
        exact one_ne_zero hz
      · exact hf1
    · have hbeq : (w 1 2 == w 2 4) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases hbool with hf0 | hf1
      · exact hf0
      · exfalso
        have h1 : selCpuAlu w * w 2 5 = 1 := by rw [hsAlu, hf1]; decide
        exact he (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 hzero))
  have hwBpc : w 2 7 = if w 1 2 == w 2 4 then w 1 19 else w 1 1 + 1 := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 7 (by decide)))
    rw [heqF] at h0
    by_cases he : w 1 2 == w 2 4
    · simp only [he, ↓reduceIte] at h0 ⊢
      exact toZMod_injective (by rw [h0]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one])
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      exact toZMod_injective (by rw [h0]; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
  have hprod : w 2 8 = w 1 2 * w 2 4 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 8 (by decide)))
  have hlin : w 2 9 = w 1 17 * w 1 2 + w 1 18 * w 2 4 + w 1 19 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 9 (by decide)))
  have hjmpTgt : w 2 10 = ((1 : Goldilocks) - w 1 18) * w 1 19 + w 1 18 * w 1 5 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 10 (by decide)))
  have hr3Jmp : w 2 11 = ((1 : Goldilocks) - w 1 17) * w 1 5 + w 1 17 * (w 1 1 + 1) :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsAlu (haux 11 (by decide)))
  -- Extract transition equations from `cpuAluResiduals` (`keepRRes`, `transPreMov`, `transPostMov`)
  have htrans : ∀ (i : Nat) (hi : i < 16),
      let keepR0 := aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8
      let keepR12 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8
      let keepR3 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8
      let pcInc := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8
      ([ selCpuAlu w * keepR0 * (w 1 7 - w 1 2),
         selCpuAlu w * keepR12 * (w 1 8 - w 1 3),
         selCpuAlu w * keepR12 * (w 1 9 - w 1 4),
         selCpuAlu w * keepR3 * (w 1 10 - w 1 5),
         selCpuAlu w * pcInc * (w 1 6 - (w 1 1 + 1)),
         selCpuAlu w * ((1 : Goldilocks) - aluOh 9) * (w 1 11 - (w 1 0 + 1)),
         selCpuAlu w * aluOh 0 * (w 1 7 - w 2 9),
         selCpuAlu w * aluOh 1 * (w 1 7 - (w 1 2 - w 2 4 + w 1 19)),
         selCpuAlu w * aluOh 2 * (w 1 7 - (w 2 8 + w 1 19)),
         selCpuAlu w * aluOh 4 * (w 1 6 - w 2 7),
         selCpuAlu w * aluOh 5 * (w 1 6 - (w 1 19 + w 1 1 + 1 - w 2 7)),
         selCpuAlu w * aluOh 6 * (w 1 6 - w 2 10),
         selCpuAlu w * aluOh 6 * (w 1 10 - w 2 11),
         selCpuAlu w * aluOh 9 * (w 1 2 - 1),
         selCpuAlu w * aluOh 9 * (w 1 6 - fieldOfNat pcHaltSentinel),
         selCpuAlu w * aluOh 9 * w 1 11 ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hmemAlu _ ?_; unfold cpuAluResiduals
    let keepR0 := aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8
    let keepR12 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8
    let keepR3 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8
    let pcInc := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8
    have hm : _ ∈
        ([ selCpuAlu w * keepR0 * (w 1 7 - w 1 2),
           selCpuAlu w * keepR12 * (w 1 8 - w 1 3),
           selCpuAlu w * keepR12 * (w 1 9 - w 1 4),
           selCpuAlu w * keepR3 * (w 1 10 - w 1 5) ] ++
         [ selCpuAlu w * pcInc * (w 1 6 - (w 1 1 + 1)),
           selCpuAlu w * ((1 : Goldilocks) - aluOh 9) * (w 1 11 - (w 1 0 + 1)),
           selCpuAlu w * aluOh 0 * (w 1 7 - w 2 9),
           selCpuAlu w * aluOh 1 * (w 1 7 - (w 1 2 - w 2 4 + w 1 19)),
           selCpuAlu w * aluOh 2 * (w 1 7 - (w 2 8 + w 1 19)) ]) ++
        [ selCpuAlu w * aluOh 4 * (w 1 6 - w 2 7),
          selCpuAlu w * aluOh 5 * (w 1 6 - (w 1 19 + w 1 1 + 1 - w 2 7)),
          selCpuAlu w * aluOh 6 * (w 1 6 - w 2 10),
          selCpuAlu w * aluOh 6 * (w 1 10 - w 2 11),
          selCpuAlu w * aluOh 9 * (w 1 2 - 1),
          selCpuAlu w * aluOh 9 * (w 1 6 - fieldOfNat pcHaltSentinel),
          selCpuAlu w * aluOh 9 * w 1 11 ] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hm with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ h1))))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ h2))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h3))
  -- Pre-prove all subset-selector `= 1` facts ONCE before `fin_cases opF`!
  have hsel_r0 : opF.val ∈ [4, 5, 6, 8] →
      selCpuAlu w * (aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 4, hop_eval 5, hop_eval 6, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_r12 : opF.val ∈ [0, 1, 2, 4, 5, 6, 7, 8] →
      selCpuAlu w * (aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 0, hop_eval 1, hop_eval 2, hop_eval 4, hop_eval 5, hop_eval 6, hop_eval 7, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_r3 : opF.val ∈ [0, 1, 2, 4, 5, 7, 8] →
      selCpuAlu w * (aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 0, hop_eval 1, hop_eval 2, hop_eval 4, hop_eval 5, hop_eval 7, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_pc : opF.val ∈ [0, 1, 2, 3, 7, 8] →
      selCpuAlu w * (aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8) = 1 := fun hm => by
    rw [hsAlu, hop_eval 0, hop_eval 1, hop_eval 2, hop_eval 3, hop_eval 7, hop_eval 8]
    fin_cases opF <;> simp at hm <;> decide
  have hsel_one : selCpuAlu w * aluOh opF = 1 := by rw [hsAlu, hop1]; decide
  have hExt5_mk : ∀ {a b : GoldilocksExt5},
      a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a.c3 = b.c3 → a.c4 = b.c4 → a = b := by
    intro a b h0 h1 h2 h3 h4; cases a; cases b; congr
  have hkeepE : opF.val ≠ 8 → opF.val ≠ 9 →
      (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) =
      ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := fun hne8 hne9 => by
    have hkE : ∀ k : Fin 5, w 0 ⟨5 + k.val, by omega⟩ = w 0 ⟨k.val, by omega⟩ := fun k => by
      have h0 : selCpuAlu w * ((1 : Goldilocks) - aluOh 8 - aluOh 9) *
          (w 0 ⟨5 + k.val, by omega⟩ - w 0 ⟨k.val, by omega⟩) = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))))
      have h8z : aluOh 8 = 0 := hop0 ⟨8, by decide⟩ (fun h => hne8 (congrArg Fin.val h).symm)
      have h9z : aluOh 9 = 0 := hop0 ⟨9, by decide⟩ (fun h => hne9 (congrArg Fin.val h).symm)
      have h1 : selCpuAlu w * ((1 : Goldilocks) - aluOh 8 - aluOh 9) = 1 := by rw [hsAlu, h8z, h9z]; decide
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 h0)
    exact hExt5_mk (hkE 0).symm (hkE 1).symm (hkE 2).symm (hkE 3).symm (hkE 4).symm
  have hstepInc : opF.val ≠ 9 → w 1 11 = Goldilocks.ofNat (step + 1) := fun hne9 => by
    have h9z : aluOh 9 = 0 := hop0 ⟨9, by decide⟩ (fun h => hne9 (congrArg Fin.val h).symm)
    have h1 : selCpuAlu w * ((1 : Goldilocks) - aluOh 9) = 1 := by rw [hsAlu, h9z]; decide
    have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (htrans 5 (by decide)))
    apply toZMod_injective
    rw [heq, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]
    push_cast; rfl
  have hpcPlus1 : w 1 1 + 1 = Goldilocks.ofNat (pc + 1) := by
    apply toZMod_injective
    rw [hwPc, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hgetReg :
      ({ step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
         e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem } : VmState).getReg a0F.val = w 2 4 := by
    rw [hvSel]; fin_cases a0F <;> rfl
  refine ⟨opF.val, a0F.val, opF.isLt, a0F.isLt, hwOp, hwA0, ?_⟩
  -- Dispatch cleanly on the 10 opcodes `opF : Fin 10` (explicit `stNext` in every branch!)
  fin_cases opF
  · -- `op = 0`: `OP_ADD_LIN`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    have h1_0 : selCpuAlu w * aluOh 0 = 1 := hsel_one
    have hr0' : w 1 7 = ((Goldilocks.ofNat a1).mul (w 1 2)).add (((Goldilocks.ofNat a2).mul (w 2 4)).add (w 1 19)) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_0 (htrans 6 (by decide)))
      apply toZMod_injective
      rw [h, hlin, hwA1, hwA2, gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul,
        Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul]; ring
    let stN : VmState :=
      { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
    refine ⟨by decide, hstepInc (by decide), stN,
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    dsimp only [stN]; unfold vmStep
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hstep_lt))]
    simp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr a0F.isLt)), hgetReg, hr0']
  · -- `op = 1`: `OP_SUB`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    have h1_1 : selCpuAlu w * aluOh 1 = 1 := hsel_one
    have hr0' : w 1 7 = ((w 1 2).sub (w 2 4)).add (w 1 19) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_1 (htrans 7 (by decide)))
      apply toZMod_injective
      rw [h, gl_toZMod_add, gl_toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_sub]
    let stN : VmState :=
      { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
    refine ⟨by decide, hstepInc (by decide), stN,
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    dsimp only [stN]; unfold vmStep
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hstep_lt))]
    simp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr a0F.isLt)), hgetReg, hr0']
  · -- `op = 2`: `OP_MUL`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    have h1_2 : selCpuAlu w * aluOh 2 = 1 := hsel_one
    have hr0' : w 1 7 = ((w 1 2).mul (w 2 4)).add (w 1 19) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_2 (htrans 8 (by decide)))
      rw [hprod] at h
      apply toZMod_injective
      rw [h, gl_toZMod_add, gl_toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_mul]
    let stN : VmState :=
      { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
    refine ⟨by decide, hstepInc (by decide), stN,
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    dsimp only [stN]; unfold vmStep
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hstep_lt))]
    simp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr a0F.isLt)), hgetReg, hr0']
  · -- `op = 3`: `OP_MOV_FROM_R0`
    right
    have h1_pc := hsel_pc (by decide)
    have h1_3 : selCpuAlu w * aluOh 3 = 1 := hsel_one
    have hmov : ∀ k : Fin 4, w 1 ⟨7 + k.val, by omega⟩ = w 2 ⟨12 + k.val, by omega⟩ := fun k => by
      have h0 : selCpuAlu w * aluOh 3 * (w 1 ⟨7 + k.val, by omega⟩ - w 2 ⟨12 + k.val, by omega⟩) = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_3 h0)
    have h0 := (hmov 0).trans (hmovR 0); have h1 := (hmov 1).trans (hmovR 1)
    have h2 := (hmov 2).trans (hmovR 2); have h3 := (hmov 3).trans (hmovR 3)
    let stM : VmState :=
      ({ step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
         e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem } : VmState).setReg a0F.val (w 1 2)
    refine ⟨by decide, hstepInc (by decide), stM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, stM]
    · fin_cases a0F <;> rfl
    · have hp := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1
      fin_cases a0F <;> simpa [stM, VmState.setReg] using hp
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h0
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h1
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h2
    · fin_cases a0F <;> simpa [stM, VmState.setReg] using h3
    · have he := hkeepE (by decide) (by decide)
      fin_cases a0F <;> simpa [stM, VmState.setReg] using he
    · fin_cases a0F <;> rfl
  · -- `op = 4`: `OP_BEQ`
    right
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_4 : selCpuAlu w * aluOh 4 = 1 := hsel_one
    have hpc' : w 1 6 = Goldilocks.ofNat (if w 1 2 == w 2 4 then (w 1 19).toNat else pc + 1) := by
      have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_4 (htrans 9 (by decide)))).trans hwBpc
      by_cases he : w 1 2 == w 2 4
      · simp only [he, ↓reduceIte] at h ⊢
        rw [h]; apply toZMod_injective; rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact h.trans hpcPlus1
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := if w 1 2 == w 2 4 then (w 1 19).toNat else pc + 1,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl, hpc',
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, hgetReg]
  · -- `op = 5`: `OP_BNE`
    right
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_5 : selCpuAlu w * aluOh 5 = 1 := hsel_one
    have hpc' : w 1 6 = Goldilocks.ofNat (if w 1 2 != w 2 4 then (w 1 19).toNat else pc + 1) := by
      have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_5 (htrans 10 (by decide)))
      rw [hwBpc] at h
      by_cases he : w 1 2 == w 2 4
      · have hne : (w 1 2 != w 2 4) = false := by simp [bne, he]
        simp only [he, hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        apply toZMod_injective
        rw [h, ← hpcPlus1, Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
          Goldilocks.toZMod_add]
        ring
      · have hne : (w 1 2 != w 2 4) = true := by simp [bne, he]
        simp only [he, hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        apply toZMod_injective
        rw [h, toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val,
          Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add]
        ring
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := if w 1 2 != w 2 4 then (w 1 19).toNat else pc + 1,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl, hpc',
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, hgetReg]
  · -- `op = 6`: `OP_JMP_JAL_JR`
    right
    obtain ⟨ha1_2, ha2_2⟩ := hjmp_bool hop1
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_6 : selCpuAlu w * aluOh 6 = 1 := hsel_one
    have hpc' : w 1 6 = Goldilocks.ofNat (if a2 == 1 then (w 1 5).toNat else (w 1 19).toNat) := by
      have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_6 (htrans 11 (by decide)))).trans hjmpTgt
      have ha2_c : a2 = 0 ∨ a2 = 1 := by omega
      have h01 : ((0 : Nat) == 1) = false := rfl
      rcases ha2_c with rfl | rfl
      · simp only [h01, Bool.false_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA2, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
        push_cast; ring
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA2, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
        push_cast; ring
    have hr3' : w 1 10 = if a1 == 1 then Goldilocks.ofNat (pc + 1) else w 1 5 := by
      have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_6 (htrans 12 (by decide)))).trans hr3Jmp
      have ha1_c : a1 = 0 ∨ a1 = 1 := by omega
      have h01 : ((0 : Nat) == 1) = false := rfl
      rcases ha1_c with rfl | rfl
      · simp only [h01, Bool.false_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat]
        push_cast; ring
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply toZMod_injective
        rw [h, hwA1, hpcPlus1, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
          Goldilocks.toZMod_one, Goldilocks.toZMod_mul, toZMod_ofNat]
        push_cast; ring
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := if a2 == 1 then (w 1 5).toNat else (w 1 19).toNat,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4,
        r3 := if a1 == 1 then Goldilocks.ofNat (pc + 1) else w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl, hpc',
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      hr3', hkeepE (by decide) (by decide), rfl⟩
    have hg : (decide (a0F.val ≥ 4) || decide (a1 ≥ 2) || decide (a2 ≥ 2)) = false := by
      have := a0F.isLt; simp [not_le.mpr this, not_le.mpr ha1_2, not_le.mpr ha2_2]
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hg, Bool.false_eq_true]
  · -- `op = 7`: `OP_READ_WIT_SCALAR`
    right
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := pc + 1,
        r0 := w 1 7, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem },
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      rfl,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      hkeepE (by decide) (by decide), rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt]
  · -- `op = 8`: `OP_READ_WIT_EXT5`
    right
    have h1_r0 := hsel_r0 (by decide)
    have h1_r12 := hsel_r12 (by decide)
    have h1_r3 := hsel_r3 (by decide)
    have h1_pc := hsel_pc (by decide)
    refine ⟨by decide, hstepInc (by decide),
      { step := step + 1, pc := pc + 1,
        r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩, mem },
      ?_, rfl,
      (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_pc (htrans 4 (by decide)))).trans hpcPlus1,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r0 (htrans 0 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 1 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r12 (htrans 2 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_r3 (htrans 3 (by decide))),
      rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt]
  · -- `op = 9`: `OP_HALT_ACCEPT`
    left
    have h1_9 : selCpuAlu w * aluOh 9 = 1 := hsel_one
    have hr0_1 : w 1 2 = 1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_9 (htrans 13 (by decide)))
    have hpc_h : w 1 6 = fieldOfNat pcHaltSentinel :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_9 (htrans 14 (by decide)))
    have hst_0 : w 1 11 = 0 := gl_mul_eq_zero_of_one h1_9 (htrans 15 (by decide))
    have hrn_0 : ∀ k : Fin 4, w 1 ⟨7 + k.val, by omega⟩ = 0 := fun k => by
      have h0 : selCpuAlu w * aluOh 9 * w 1 ⟨7 + k.val, by omega⟩ = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
      exact gl_mul_eq_zero_of_one h1_9 h0
    have hen_0 : ∀ k : Fin 5, w 0 ⟨5 + k.val, by omega⟩ = 0 := fun k => by
      have h0 : selCpuAlu w * aluOh 9 * w 0 ⟨5 + k.val, by omega⟩ = Goldilocks.zero := by
        refine hmemAlu _ ?_; unfold cpuAluResiduals
        exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      exact gl_mul_eq_zero_of_one h1_9 h0
    refine ⟨rfl, hr0_1, hpc_h, hst_0, hrn_0 0, hrn_0 1, hrn_0 2, hrn_0 3,
      hen_0 0, hen_0 1, hen_0 2, hen_0 3, hen_0 4, ?_⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr a0F.isLt, hr0_1]
    have h1eq : ((1 : Goldilocks) == Goldilocks.one) = true := by decide
    simp [h1eq]

/-- **`s_CpuMemExt` (`op = 10..17`) Exact Micro-VM Step Soundness (Uses `ext5Fma_refines_mul_add`!):**
Whenever `selCpuMemExt w = 1`, `cpuMemExtResiduals w = 0`, `step < 2^24`, and the memory cell
`(addr = (r1 + imm).toNat < memSize)` holds `fb = mem addr` (with `dt < 2^24` when memory-enabled),
the transition refines `vmStep` for the exact opcode `op ∈ 10..17` AND proves `prevTs ≤ step`! -/
theorem sCpuMemExt_row_sound (w : MacroRow Goldilocks) (hsMe : selCpuMemExt w = 1)
    (hres : ∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero)
    (step pc : Nat) (hstep_lt : step < 2 ^ 24) (_hpc_lt : pc < pcHaltSentinel)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwPc : w 1 1 = Goldilocks.ofNat pc)
    (a2 : Nat)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5)
    (hMemOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (w 1 3 + w 1 19).toNat < memSize ∧
      mem (w 1 3 + w 1 19).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hDtOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
        w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧ w 2 8 = Goldilocks.ofNat dt2 ∧
        (w 2 5).toNat ≤ 2 ^ 24)
    (tape : VmTape) :
    ∃ (op a0 a1 : Nat), 10 ≤ op ∧ op < 18 ∧ a0 < 5 ∧ a1 < 2 ∧
      w 1 15 = Goldilocks.ofNat op ∧ w 1 16 = Goldilocks.ofNat a0 ∧ w 1 17 = Goldilocks.ofNat a1 ∧
      (w 2 10 = if op = 11 then 1 else 0) ∧
      (op ≤ 14 → (w 2 5).toNat ≤ step) ∧
      let stCur : VmState :=
        { step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, mem }
      let ins : VmInstr := { op, a0, a1, a2, imm := w 1 19 }
      ∃ stNext : VmState,
        vmStep pubIo memSize tape ins stCur = some (Sum.inr stNext) ∧
        stNext.step = step + 1 ∧
        w 1 11 = Goldilocks.ofNat (step + 1) ∧
        w 1 6 = Goldilocks.ofNat stNext.pc ∧
        w 1 7 = stNext.r0 ∧ w 1 8 = stNext.r1 ∧ w 1 9 = stNext.r2 ∧ w 1 10 = stNext.r3 ∧
        stNext.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ ∧
        (op = 11 → stNext.mem = fun a => if a == (w 1 3 + w 1 19).toNat then stCur.e else mem a) ∧
        (op ≠ 11 → stNext.mem = mem) := by
  -- Note `cpuMemExtResiduals` is left-associative (matching `gadgets.rs:814-897`):
  -- `((((((fmaRes ++ baseRes) ++ meOhBools) ++ meOhAux) ++ limbRes) ++ ctrlPostLimb) ++ bindRes)`
  -- 1. Refine Bank-0 inline `Ext5` FMA via `Ext5AirSound.ext5Fma_refines_mul_add`!
  have hFma : ext5OfCoords (fun k : Fin 5 => w 0 ⟨15 + k.val, by omega⟩) =
      ext5OfCoords (fun k : Fin 5 => w 0 ⟨k.val, by omega⟩) *
      ext5OfCoords (fun k : Fin 5 => w 0 ⟨5 + k.val, by omega⟩) +
      ext5OfCoords (fun k : Fin 5 => w 0 ⟨10 + k.val, by omega⟩) := by
    refine ext5Fma_refines_mul_add _ _ _ _ (fun r hr => ?_)
    exact hres r (by
      unfold cpuMemExtResiduals; rw [hsMe]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))))
  have hFma_eq : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
      ((⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5).mul
        ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩).add
        ⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ := by
    apply toModel_injective
    have hz := congrArg GoldilocksExt5.toModel hFma
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul] at hz
    rw [ext5_toModel_add, ext5_toModel_mul]
    exact hz
  -- 2. Base invariants (`pcNext, stepNext, r1..3, a1 ∈ {0, 1}`)
  have hbase : ∀ (i : Nat) (hi : i < 6),
      ([ selCpuMemExt w * (w 1 6 - (w 1 1 + 1)),
         selCpuMemExt w * (w 1 11 - (w 1 0 + 1)),
         selCpuMemExt w * (w 1 8 - w 1 3),
         selCpuMemExt w * (w 1 9 - w 1 4),
         selCpuMemExt w * (w 1 10 - w 1 5),
         selCpuMemExt w * w 1 17 * (w 1 17 - 1) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_; unfold cpuMemExtResiduals
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))))))
  have hpcNext : w 1 6 = Goldilocks.ofNat (pc + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 0 (by decide)))
    apply toZMod_injective
    rw [h, hwPc, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstepNext : w 1 11 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 1 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hr1' : w 1 8 = w 1 3 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 2 (by decide)))
  have hr2' : w 1 9 = w 1 4 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 3 (by decide)))
  have hr3' : w 1 10 = w 1 5 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hbase 4 (by decide)))
  have ha1_bool : w 1 17 = 0 ∨ w 1 17 = 1 :=
    gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMe (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod (hbase 5 (by decide))
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have ha1_ex : ∃ a1 : Nat, a1 < 2 ∧ w 1 17 = Goldilocks.ofNat a1 := by
    rcases ha1_bool with h0 | h1
    · exact ⟨0, by decide, h0⟩
    · exact ⟨1, by decide, h1⟩
  obtain ⟨a1, ha1_lt, hwA1⟩ := ha1_ex
  -- 3. One-hot `meOh : Fin 8` and `limbOh : Fin 5`
  let meOh : Fin 8 → Goldilocks := fun k => w 2 ⟨9 + k.val, by omega⟩
  let limbOh : Fin 5 → Goldilocks := fun k =>
    match k.val with
    | 0 => w 2 17 | 1 => w 2 18 | 2 => w 2 19 | 3 => w 3 1 | _ => w 3 2
  have hmeBool : ∀ k : Fin 8, meOh k = 0 ∨ meOh k = 1 := fun k => by
    have h0 : selCpuMemExt w * meOh k * (meOh k - 1) = Goldilocks.zero := by
      refine hres _ ?_; unfold cpuMemExtResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMe (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hlimbBool : ∀ k : Fin 5, limbOh k = 0 ∨ limbOh k = 1 := fun k => by
    have h0 : selCpuMemExt w * limbOh k * (limbOh k - 1) = Goldilocks.zero := by
      refine hres _ ?_; unfold cpuMemExtResiduals
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsMe (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hctrl : ∀ (i : Nat) (hi : i < 8),
      let meOhSum := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 + meOh 5 + meOh 6 + meOh 7
      let meOpVal := fieldOfNat 10 + meOh 1 + fieldOfNat 2 * meOh 2 + fieldOfNat 3 * meOh 3 +
        fieldOfNat 4 * meOh 4 + fieldOfNat 5 * meOh 5 + fieldOfNat 6 * meOh 6 + fieldOfNat 7 * meOh 7
      let limbSum := limbOh 0 + limbOh 1 + limbOh 2 + limbOh 3 + limbOh 4
      let limbIdx := limbOh 1 + fieldOfNat 2 * limbOh 2 + fieldOfNat 3 * limbOh 3 + fieldOfNat 4 * limbOh 4
      let cMemEn := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4
      let meKeepR0 := (1 : Goldilocks) - meOh 0 - meOh 7
      ([ selCpuMemExt w * (meOhSum - 1),
         selCpuMemExt w * (w 1 15 - meOpVal),
         selCpuMemExt w * (limbSum - 1),
         selCpuMemExt w * (w 1 16 - limbIdx),
         selCpuMemExt w * cMemEn *
           ((w 1 0 - w 2 5) - (w 2 6 + fieldOfNat 256 * w 2 7 + fieldOfNat 65536 * w 2 8)),
         selCpuMemExt w * meKeepR0 * (w 1 7 - w 1 2),
         selCpuMemExt w * meOh 0 * (w 1 7 - w 0 5),
         selCpuMemExt w * meOh 7 * (w 1 7 - w 3 0) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_; unfold cpuMemExtResiduals
    let meOhSum := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 + meOh 5 + meOh 6 + meOh 7
    let meOpVal := fieldOfNat 10 + meOh 1 + fieldOfNat 2 * meOh 2 + fieldOfNat 3 * meOh 3 +
      fieldOfNat 4 * meOh 4 + fieldOfNat 5 * meOh 5 + fieldOfNat 6 * meOh 6 + fieldOfNat 7 * meOh 7
    let limbSum := limbOh 0 + limbOh 1 + limbOh 2 + limbOh 3 + limbOh 4
    let limbIdx := limbOh 1 + fieldOfNat 2 * limbOh 2 + fieldOfNat 3 * limbOh 3 + fieldOfNat 4 * limbOh 4
    let cMemEn := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4
    let meKeepR0 := (1 : Goldilocks) - meOh 0 - meOh 7
    have hm : _ ∈
        [ selCpuMemExt w * (meOhSum - 1),
          selCpuMemExt w * (w 1 15 - meOpVal) ] ++
        [ selCpuMemExt w * (limbSum - 1),
          selCpuMemExt w * (w 1 16 - limbIdx),
          selCpuMemExt w * cMemEn *
            ((w 1 0 - w 2 5) - (w 2 6 + fieldOfNat 256 * w 2 7 + fieldOfNat 65536 * w 2 8)),
          selCpuMemExt w * meKeepR0 * (w 1 7 - w 1 2),
          selCpuMemExt w * meOh 0 * (w 1 7 - w 0 5),
          selCpuMemExt w * meOh 7 * (w 1 7 - w 3 0) ] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hm with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ h1)))
    · exact List.mem_append_left _ (List.mem_append_right _ h2)
  have hmeSum : ((List.finRange 8).map meOh).sum = 1 := by
    rw [gl_sum_fin8]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) meOh hmeBool hmeSum
  have hlimbSum : ((List.finRange 5).map limbOh).sum = 1 := by
    rw [gl_sum_fin5]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 2 (by decide)))
  obtain ⟨a0F, ha01, ha00⟩ := gl_oneHot_unique (by decide) limbOh hlimbBool hlimbSum
  have hme_eval : ∀ k : Fin 8, meOh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hlimb_eval : ∀ k : Fin 5, limbOh k = if k = a0F then 1 else 0 := fun k => by
    by_cases h : k = a0F
    · subst h; simp [ha01]
    · simp [h, ha00 k h]
  have hwOp : w 1 15 = Goldilocks.ofNat (10 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 1 (by decide)))
    rw [h0, hme_eval 1, hme_eval 2, hme_eval 3, hme_eval 4, hme_eval 5, hme_eval 6, hme_eval 7]
    fin_cases kOp <;> decide
  have hwA0 : w 1 16 = Goldilocks.ofNat a0F.val := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsMe (hctrl 3 (by decide)))
    rw [h0, hlimb_eval 1, hlimb_eval 2, hlimb_eval 3, hlimb_eval 4]
    fin_cases a0F <;> decide
  have heSel : w 3 0 = w 2 ⟨a0F.val, by omega⟩ := by
    have h0 : selCpuMemExt w * limbOh a0F * (w 3 0 - w 2 ⟨a0F.val, by omega⟩) = Goldilocks.zero := by
      refine hres _ ?_; unfold cpuMemExtResiduals
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a0F, List.mem_finRange a0F,
          List.mem_cons_of_mem _ List.mem_cons_self⟩)))
    have h1 : selCpuMemExt w * limbOh a0F = 1 := by rw [hsMe, ha01]; decide
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 h0)
  -- Pre-prove all subset-selector `= 1` facts ONCE before `fin_cases kOp`!
  have hEn_of : kOp.val ≤ 4 → meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 = 1 := fun hle => by
    rw [hme_eval 0, hme_eval 1, hme_eval 2, hme_eval 3, hme_eval 4]
    fin_cases kOp <;> simp at hle ⊢ <;> decide
  have hfaZero_of : kOp.val ∈ [0, 1, 7] → selCpuMemExt w * (meOh 0 + meOh 1 + meOh 7) = 1 := fun hm => by
    rw [hsMe, hme_eval 0, hme_eval 1, hme_eval 7]; fin_cases kOp <;> simp at hm <;> decide
  have hfaE_of : kOp.val ∈ [2, 5, 6] → selCpuMemExt w * (meOh 2 + meOh 5 + meOh 6) = 1 := fun hm => by
    rw [hsMe, hme_eval 2, hme_eval 5, hme_eval 6]; fin_cases kOp <;> simp at hm <;> decide
  have hfdE_of : kOp.val ∈ [1, 3, 4, 7] → selCpuMemExt w * (meOh 1 + meOh 3 + meOh 4 + meOh 7) = 1 := fun hm => by
    rw [hsMe, hme_eval 1, hme_eval 3, hme_eval 4, hme_eval 7]; fin_cases kOp <;> simp at hm <;> decide
  have hfdZero_of : kOp.val ∈ [2, 5] → selCpuMemExt w * (meOh 2 + meOh 5) = 1 := fun hm => by
    rw [hsMe, hme_eval 2, hme_eval 5]; fin_cases kOp <;> simp at hm <;> decide
  have hkeepR0_of : kOp.val ∈ [1, 2, 3, 4, 5, 6] → selCpuMemExt w * ((1 : Goldilocks) - meOh 0 - meOh 7) = 1 := fun hm => by
    rw [hsMe, hme_eval 0, hme_eval 7]; fin_cases kOp <;> simp at hm <;> decide
  have hme_one : selCpuMemExt w * meOh kOp = 1 := by rw [hsMe, hkOp1]; decide
  have hme1_eq : w 2 10 = if 10 + kOp.val = 11 then 1 else 0 := by
    change meOh 1 = _; rw [hme_eval 1]; fin_cases kOp <;> decide
  -- `prevTs ≤ step` whenever `cMemEn = 1` (i.e. `kOp.val ≤ 4`, `op ≤ 14`)!
  have hprevLe : (meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 = 1) → (w 2 5).toNat ≤ step := fun hEn => by
    obtain ⟨dt0, dt1, dt2, hd0, hd1, hd2, hwd0, hwd1, hwd2, hprev_le⟩ := hDtOk hEn
    have h1 : selCpuMemExt w * (meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4) = 1 := by rw [hsMe, hEn]; decide
    have hdt := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hctrl 4 (by decide)))
    have hz : ((step : Nat) : GoldilocksField) =
        ((w 2 5).toNat : GoldilocksField) + ((dt0 + 256 * dt1 + 65536 * dt2 : Nat) : GoldilocksField) := by
      have h := congrArg Goldilocks.toZMod hdt
      rw [hwStep, hwd0, hwd1, hwd2, Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat, toZMod_ofNat,
        toZMod_ofNat, toZMod_ofNat] at h
      have hprev : Goldilocks.toZMod (w 2 5) = ((w 2 5).toNat : GoldilocksField) := by
        rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
      rw [hprev] at h
      push_cast; linear_combination h
    have hnat : step = (w 2 5).toNat + (dt0 + 256 * dt1 + 65536 * dt2) := by
      apply gl_ofNat_inj_of_lt
      · unfold Goldilocks.order; omega
      · unfold Goldilocks.order; omega
      · apply toZMod_injective; rw [toZMod_ofNat, toZMod_ofNat]; push_cast at hz ⊢; exact hz
    omega
  -- Helper to extract any `bindRes` residual for `k : Fin 5` (`bindRes` is the RIGHTMOST segment!)
  have hbind : ∀ (k : Fin 5) (idx : Nat) (hi : idx < 11),
      let faZero := meOh 0 + meOh 1 + meOh 7
      let faE := meOh 2 + meOh 5 + meOh 6
      let fdE := meOh 1 + meOh 3 + meOh 4 + meOh 7
      let fdZero := meOh 2 + meOh 5
      let k0One : Goldilocks := if k.val == 0 then 1 else 0
      let k0Neg : Goldilocks := if k.val == 0 then -(1 : Goldilocks) else 0
      let k0R0 : Goldilocks := if k.val == 0 then w 1 2 else 0
      let k1A1 : Goldilocks := if k.val == 1 then w 1 17 else 0
      ([ selCpuMemExt w * faZero * w 0 ⟨k.val, by omega⟩,
         selCpuMemExt w * faE * (w 0 ⟨k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selCpuMemExt w * meOh 3 * (w 0 ⟨k.val, by omega⟩ - k0One),
         selCpuMemExt w * meOh 4 * (w 0 ⟨k.val, by omega⟩ - k0Neg),
         selCpuMemExt w * meOh 5 * (w 0 ⟨5 + k.val, by omega⟩ - k0R0),
         selCpuMemExt w * meOh 6 * (w 0 ⟨5 + k.val, by omega⟩ - k1A1),
         selCpuMemExt w * meOh 7 * w 0 ⟨5 + k.val, by omega⟩,
         selCpuMemExt w * meOh 0 * (w 0 ⟨10 + k.val, by omega⟩ - w 0 ⟨5 + k.val, by omega⟩),
         selCpuMemExt w * fdE * (w 0 ⟨10 + k.val, by omega⟩ - w 2 ⟨k.val, by omega⟩),
         selCpuMemExt w * fdZero * w 0 ⟨10 + k.val, by omega⟩,
         selCpuMemExt w * meOh 6 * (w 0 ⟨10 + k.val, by omega⟩ - k0R0) ][idx]'hi) =
        Goldilocks.zero := fun k idx hi => by
    refine hres _ ?_; unfold cpuMemExtResiduals
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.getElem_mem hi⟩)
  have hExt5_mk : ∀ {a b : GoldilocksExt5},
      a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a.c3 = b.c3 → a.c4 = b.c4 → a = b := by
    intro a b h0 h1 h2 h3 h4; cases a; cases b; congr
  have hmul_zero : ∀ x : GoldilocksExt5, GoldilocksExt5.zero.mul x = GoldilocksExt5.zero := fun x =>
    toModel_injective (by rw [ext5_toModel_mul, ext5_toModel_zero, zero_mul])
  have hzero_add : ∀ x : GoldilocksExt5, GoldilocksExt5.zero.add x = x := fun x =>
    toModel_injective (by rw [ext5_toModel_add, ext5_toModel_zero, zero_add])
  have hadd_zero : ∀ x : GoldilocksExt5, x.add GoldilocksExt5.zero = x := fun x =>
    toModel_injective (by rw [ext5_toModel_add, ext5_toModel_zero, add_zero])
  have hone_mul : ∀ x : GoldilocksExt5, GoldilocksExt5.one.mul x = x := fun x =>
    toModel_injective (by rw [ext5_toModel_mul, ext5_toModel_one, one_mul])
  have hneg_one_mul : ∀ x y : GoldilocksExt5,
      ((⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ : GoldilocksExt5).mul x).add y = y.sub x := fun x y =>
    toModel_injective (by
      rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub]
      have hneg1 : GoldilocksExt5.toModel ⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ = (-1 : Fp5Model) := by
        have h : (⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ : GoldilocksExt5) = GoldilocksExt5.one.neg := by
          decide
        rw [h, ext5_toModel_neg, ext5_toModel_one]
      rw [hneg1]; exact fp5_neg_one_mul_add _ _)
  refine ⟨10 + kOp.val, a0F.val, a1, by omega, by omega, a0F.isLt, ha1_lt, hwOp, hwA0, hwA1, hme1_eq, ?_, ?_⟩
  · intro hle
    exact hprevLe (hEn_of (by omega))
  · -- Dispatch all 8 opcodes `10..17` cleanly (explicit `stNext` in every branch!)
    have hguard : (decide (a0F.val ≥ 5) || decide (a1 ≥ 2)) = false := by
      simp [not_le.mpr a0F.isLt, not_le.mpr ha1_lt]
    have hadd_eq : (w 1 3).add (w 1 19) = w 1 3 + w 1 19 := rfl
    fin_cases kOp
    · -- `op = 10`: `LOAD_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfa0 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfaZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 0 (by decide)))
      have hfd_fb : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ := by
        have h1 : selCpuMemExt w * meOh 0 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 7 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 7 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) = mem (w 1 3 + w 1 19).toNat := by
        rw [hFma_eq, hfa0, hmul_zero, hzero_add, hfd_fb, hmem]
      have h1_0 : selCpuMemExt w * meOh 0 = 1 := hme_one
      have hr0' : w 1 7 = (mem (w 1 3 + w 1 19).toNat).c0 := by
        rw [hmem]; exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_0 (hctrl 6 (by decide)))
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := (mem (w 1 3 + w 1 19).toNat).c0,
          r1 := w 1 3, r2 := w 1 4, r3 := w 1 5, e := mem (w 1 3 + w 1 19).toNat, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 11`: `STORE_MEM`
      obtain ⟨haddr, _⟩ := hMemOk (hEn_of (by decide))
      have hfa0 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfaZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 0 (by decide)))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        rw [hFma_eq, hfa0, hmul_zero, hzero_add, hfd_e]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩,
          mem := fun a => if a == (w 1 3 + w 1 19).toNat then ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ else mem a }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun _ => rfl, fun h => absurd rfl h⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 12`: `EXT5_MUL_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfa_e : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfaE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 1 (by decide))))
      have hfd0 : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfdZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 9 (by decide)))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (mem (w 1 3 + w 1 19).toNat) := by
        rw [hFma_eq, hfa_e, hfd0, hadd_zero, hmem]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (mem (w 1 3 + w 1 19).toNat), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 13`: `EXT5_ADD_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfa1 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.one := by
        have h1 : selCpuMemExt w * meOh 3 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 2 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 2 (by decide))))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).add (mem (w 1 3 + w 1 19).toNat) := by
        apply toModel_injective
        rw [hFma_eq, hfa1, hone_mul, hfd_e, hmem, ext5_toModel_add, ext5_toModel_add]
        exact fp5_add_comm_ring _ _
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).add (mem (w 1 3 + w 1 19).toNat), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 14`: `EXT5_SUB_MEM`
      obtain ⟨haddr, hmem⟩ := hMemOk (hEn_of (by decide))
      have hfaN : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨-(1 : Goldilocks), 0, 0, 0, 0⟩ := by
        have h1 : selCpuMemExt w * meOh 4 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 3 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 3 (by decide))))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).sub (mem (w 1 3 + w 1 19).toNat) := by
        rw [hFma_eq, hfaN, hfd_e, hneg_one_mul, hmem]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).sub (mem (w 1 3 + w 1 19).toNat), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, hadd_eq,
        not_le.mpr haddr, stN]
    · -- `op = 15`: `EXT5_MUL_R0`
      have hfa_e : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfaE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 1 (by decide))))
      have hfb_r0 : (⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ : GoldilocksExt5) = GoldilocksExt5.embed (w 1 2) := by
        have h1 : selCpuMemExt w * meOh 5 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 4 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 4 (by decide))))
      have hfd0 : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfdZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 9 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 9 (by decide)))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (GoldilocksExt5.embed (w 1 2)) := by
        rw [hFma_eq, hfa_e, hfb_r0, hfd0, hadd_zero]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := (⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul (GoldilocksExt5.embed (w 1 2)), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, stN]
    · -- `op = 16`: `EXT5_MUL_X_ADD_R0`
      have hfa_e : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfaE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 1 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 1 (by decide))))
      have hfb_x : (⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ : GoldilocksExt5) = ⟨0, Goldilocks.ofNat a1, 0, 0, 0⟩ := by
        have h1 : selCpuMemExt w * meOh 6 = 1 := hme_one
        rw [← hwA1]
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 5 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 5 (by decide))))
      have hfd_r0 : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = GoldilocksExt5.embed (w 1 2) := by
        have h1 : selCpuMemExt w * meOh 6 = 1 := hme_one
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 10 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 10 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) =
          ((⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul ⟨0, Goldilocks.ofNat a1, 0, 0, 0⟩).add
            (GoldilocksExt5.embed (w 1 2)) := by
        rw [hFma_eq, hfa_e, hfb_x, hfd_r0]
      have hkeep := hkeepR0_of (by decide)
      let stN : VmState :=
        { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ((⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ : GoldilocksExt5).mul ⟨0, Goldilocks.ofNat a1, 0, 0, 0⟩).add
            (GoldilocksExt5.embed (w 1 2)), mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext,
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep (hctrl 5 (by decide))),
        hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, stN]
      rfl
    · -- `op = 17`: `EXT5_GET_LIMB`
      have hfa0 : (⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ : GoldilocksExt5) = GoldilocksExt5.zero := by
        have h1 := hfaZero_of (by decide)
        exact hExt5_mk (gl_mul_eq_zero_of_one h1 (hbind 0 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 1 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 2 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 3 0 (by decide)))
          (gl_mul_eq_zero_of_one h1 (hbind 4 0 (by decide)))
      have hfd_e : (⟨w 0 10, w 0 11, w 0 12, w 0 13, w 0 14⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        have h1 := hfdE_of (by decide)
        exact hExt5_mk (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 0 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 1 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 2 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 3 8 (by decide))))
          (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1 (hbind 4 8 (by decide))))
      have hfo : (⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ : GoldilocksExt5) = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
        rw [hFma_eq, hfa0, hmul_zero, hzero_add, hfd_e]
      have h1_7 : selCpuMemExt w * meOh 7 = 1 := hme_one
      have hr0' : w 1 7 = ext5GetLimb ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ a0F.val := by
        have h := (gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1_7 (hctrl 7 (by decide)))).trans heSel
        fin_cases a0F <;> exact h
      let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := ext5GetLimb ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ a0F.val,
          r1 := w 1 3, r2 := w 1 4, r3 := w 1 5, e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1', hr2', hr3', hfo.symm, fun h => by simp at h, fun _ => rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hguard, Bool.false_eq_true, stN]

/-- **`s_CpuIo` (`op = 18..25`) Exact Micro-VM Step Soundness:**
Whenever `selCpuIo w = 1`, `cpuIoResiduals w = 0`, `step < 2^24`, and the single RPC bus call
emitted by `ioOh[k] = 1` matches `pubIo` / `d_chain` / `d_merkle` / `d_pack` / `B2Fin`,
the transition refines `vmStep` for the exact opcode `op ∈ 18..25`! -/
theorem sCpuIo_row_sound (w : MacroRow Goldilocks) (hsIo : selCpuIo w = 1)
    (hres : ∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero)
    (step pc a0 a1 a2 : Nat) (hstep_lt : step < 2 ^ 24)
    (hwStep : w 1 0 = Goldilocks.ofNat step) (hwPc : w 1 1 = Goldilocks.ofNat pc)
    (hwA1 : w 1 17 = Goldilocks.ofNat a1)
    (pubIo : PubIoMap) (memSize : Nat) (mem : Nat → GoldilocksExt5) (tape : VmTape)
    (hRpc :
      (w 2 0 = 1 → pubIo (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 1 = 1 → a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
        (a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
        tape.b2Table (w 1 2).toNat =
          Blake2b.compress (if a1 = 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat)
            (packTableBlock tape.packTable (w 1 2).toNat)
            (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
      (w 2 2 = 1 → a1 < 2 ∧
        tape.b2Table (w 1 2).toNat =
          (if a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
            (tape.b2Table (w 1 3).toNat) (tape.b2Table (w 1 4).toNat)) ∧
      (w 2 3 = 1 → tape.packTable (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
      (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
        (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
        tape.packTable (w 0 0).toNat =
          ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
           (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
      (w 2 5 = 1 →
        let d := tape.b2Table (w 1 3).toNat
        tape.packTable (w 1 2).toNat = (d.w0, d.w1) ∧
        tape.packTable ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
        tape.packTable ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
        tape.packTable ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
      (w 2 6 = 1 → a1 < 4 ∧
        digest64LaneLimbs (tape.b2Table (w 1 2).toNat) a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 7 = 1 →
        (a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
        (a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
        (a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2)))) :
    ∃ op : Nat, 18 ≤ op ∧ op < 26 ∧ w 1 15 = Goldilocks.ofNat op ∧
      let stCur : VmState :=
        { step, pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
          e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      let ins : VmInstr := { op, a0, a1, a2, imm := w 1 19 }
      ∃ stNext : VmState,
        vmStep pubIo memSize tape ins stCur = some (Sum.inr stNext) ∧
        stNext.step = step + 1 ∧
        w 1 11 = Goldilocks.ofNat (step + 1) ∧
        w 1 6 = Goldilocks.ofNat stNext.pc ∧
        w 1 7 = stNext.r0 ∧ w 1 8 = stNext.r1 ∧ w 1 9 = stNext.r2 ∧ w 1 10 = stNext.r3 ∧
        stNext.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
        stNext.mem = mem := by
  let ioOh : Fin 8 → Goldilocks := fun k => w 2 ⟨k.val, by omega⟩
  have hioBool : ∀ k : Fin 8, ioOh k = 0 ∨ ioOh k = 1 := fun k => by
    have h0 : selCpuIo w * ioOh k * (ioOh k - 1) = Goldilocks.zero := by
      refine hres _ ?_
      unfold cpuIoResiduals
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsIo (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod h0; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have htail : ∀ (i : Nat) (hi : i < 8),
      let ioSum := ioOh 0 + ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5 + ioOh 6 + ioOh 7
      let ioOpVal := fieldOfNat 18 + ioOh 1 + fieldOfNat 2 * ioOh 2 + fieldOfNat 3 * ioOh 3 +
        fieldOfNat 4 * ioOh 4 + fieldOfNat 5 * ioOh 5 + fieldOfNat 6 * ioOh 6 + fieldOfNat 7 * ioOh 7
      let keepR01 := ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5
      let keepR23 := keepR01 + ioOh 7
      ([ selCpuIo w * (ioSum - 1),
         selCpuIo w * (w 1 15 - ioOpVal),
         selCpuIo w * (w 1 6 - (w 1 1 + 1)),
         selCpuIo w * (w 1 11 - (w 1 0 + 1)),
         selCpuIo w * keepR01 * (w 1 7 - w 1 2),
         selCpuIo w * keepR01 * (w 1 8 - w 1 3),
         selCpuIo w * keepR23 * (w 1 9 - w 1 4),
         selCpuIo w * keepR23 * (w 1 10 - w 1 5) ][i]'hi) = Goldilocks.zero := fun i hi => by
    refine hres _ ?_
    unfold cpuIoResiduals
    exact List.mem_append_right _ (List.getElem_mem hi)
  have hsum : ((List.finRange 8).map ioOh).sum = 1 := by
    rw [gl_sum_fin8]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 0 (by decide)))
  obtain ⟨kOp, hkOp1, hkOp0⟩ := gl_oneHot_unique (by decide) ioOh hioBool hsum
  have hio_eval : ∀ k : Fin 8, ioOh k = if k = kOp then 1 else 0 := fun k => by
    by_cases h : k = kOp
    · subst h; simp [hkOp1]
    · simp [h, hkOp0 k h]
  have hwOp : w 1 15 = Goldilocks.ofNat (18 + kOp.val) := by
    have h0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 1 (by decide)))
    rw [h0, hio_eval 1, hio_eval 2, hio_eval 3, hio_eval 4, hio_eval 5, hio_eval 6, hio_eval 7]
    fin_cases kOp <;> decide
  have hkeep01_of : kOp.val ∈ [1, 2, 3, 4, 5] →
      selCpuIo w * (ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5) = 1 := fun hm => by
    rw [hsIo, hio_eval 1, hio_eval 2, hio_eval 3, hio_eval 4, hio_eval 5]
    fin_cases kOp <;> simp at hm <;> decide
  have hkeep23_of : kOp.val ∈ [1, 2, 3, 4, 5, 7] →
      selCpuIo w * (ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5 + ioOh 7) = 1 := fun hm => by
    rw [hsIo, hio_eval 1, hio_eval 2, hio_eval 3, hio_eval 4, hio_eval 5, hio_eval 7]
    fin_cases kOp <;> simp at hm <;> decide
  have hpcNext : w 1 6 = Goldilocks.ofNat (pc + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 2 (by decide)))
    apply toZMod_injective
    rw [h, hwPc, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  have hstepNext : w 1 11 = Goldilocks.ofNat (step + 1) := by
    have h := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsIo (htail 3 (by decide)))
    apply toZMod_injective
    rw [h, hwStep, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat]; push_cast; rfl
  refine ⟨18 + kOp.val, by omega, by omega, hwOp, ?_⟩
  let stNoReg : VmState :=
    { step := step + 1, pc := pc + 1, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
      e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
  let stAllReg : VmState :=
    { step := step + 1, pc := pc + 1, r0 := w 1 7, r1 := w 1 8, r2 := w 1 9, r3 := w 1 10,
      e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
  have hadd_eq : (w 1 3).add (w 1 19) = w 1 3 + w 1 19 := rfl
  fin_cases kOp
  · -- `op = 18`: `READ_PUB_IO`
    have hp := hRpc.1 hkOp1
    refine ⟨stAllReg, ?_, rfl, hstepNext, hpcNext, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hadd_eq, hp, stAllReg]
  · -- `op = 19`: `B2_COMPRESS_INIT`
    obtain ⟨ha1, htlo, hf0, hdom, hb2⟩ := hRpc.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    have hg1 : (decide (a1 ≥ 2) || decide ((w 1 3).toNat ≥ 2 ^ 32) || decide ((w 1 4).toNat ≥ 2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; omega
    have hg2 : ((a1 == 1) && decide ((w 1 5).toNat ≥ numBlake2bDomains)) = false := by
      by_cases h1 : a1 = 1
      · simp [h1, not_le.mpr (hdom h1)]
      · simp [beq_false_of_ne h1]
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hg1, hg2, Bool.false_eq_true, stNoReg]
    have hbeq : (if a1 == 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat) =
        if a1 = 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat := by
      by_cases h1 : a1 = 1 <;> simp [h1]
    rw [hbeq, hb2, beq_self_eq_true]; simp
  · -- `op = 20`: `B2_MERKLE_NODE`
    obtain ⟨ha1, hb2⟩ := hRpc.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr ha1, stNoReg]
    have hbeq : (if a1 == 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress) =
        if a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress := by
      by_cases h0 : a1 = 0 <;> simp [h0]
    rw [hbeq, hb2, beq_self_eq_true]; simp
  · -- `op = 21`: `B2_FEED_VAL_PAIR`
    have hpk := hRpc.2.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hpk, beq_self_eq_true, stNoReg]
  · -- `op = 22`: `B2_FEED_U32_PAIR`
    obtain ⟨hl0, hh0, hl1, hh1, hpk⟩ := hRpc.2.2.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    have hg : (decide ((w 1 2).toNat ≥ 2 ^ 32) || decide ((w 1 3).toNat ≥ 2 ^ 32) ||
        decide ((w 1 4).toNat ≥ 2 ^ 32) || decide ((w 1 5).toNat ≥ 2 ^ 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; omega
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hg, Bool.false_eq_true, hpk, beq_self_eq_true, stNoReg]
  · -- `op = 23`: `B2_FEED_STATE`
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hRpc.2.2.2.2.2.1 hkOp1
    have hkeep01 := hkeep01_of (by decide)
    have hkeep23 := hkeep23_of (by decide)
    refine ⟨stNoReg, ?_, rfl, hstepNext, hpcNext,
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 4 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep01 (htail 5 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, hp0, hp1, hp2, hp3, beq_self_eq_true,
      Bool.and_self, stNoReg]
  · -- `op = 24`: `B2_READ_OUT_LANE`
    obtain ⟨ha1, hlane⟩ := hRpc.2.2.2.2.2.2.1 hkOp1
    refine ⟨stAllReg, ?_, rfl, hstepNext, hpcNext, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, not_le.mpr ha1, hlane, stAllReg]
  · -- `op = 25`: `SPLIT_U64`
    have hsp := hRpc.2.2.2.2.2.2.2 hkOp1
    have hkeep23 := hkeep23_of (by decide)
    rcases hsp with ⟨rfl, hr0', hr1'⟩ | ⟨rfl, hr0', hr1'⟩ | ⟨rfl, hr0', hr1'⟩
    · let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32), r1 := Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32),
          r2 := w 1 4, r3 := w 1 5, e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1',
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, stN]
    · let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := Goldilocks.ofNat ((w 1 2).toNat % 256), r1 := Goldilocks.ofNat ((w 1 2).toNat / 256),
          r2 := w 1 4, r3 := w 1 5, e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1',
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, stN]
    · let stN : VmState :=
        { step := step + 1, pc := pc + 1,
          r0 := Goldilocks.ofNat ((w 1 2).toNat % 2), r1 := Goldilocks.ofNat ((w 1 2).toNat / 2),
          r2 := w 1 4, r3 := w 1 5, e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem }
      refine ⟨stN, ?_, rfl, hstepNext, hpcNext, hr0', hr1',
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 6 (by decide))),
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hkeep23 (htail 7 (by decide))), rfl, rfl⟩
      simp only [vmStep, not_le.mpr hstep_lt, ↓reduceIte, stN]

end Cryptix.CertiWHIR.Exec.Hop4AirSound
