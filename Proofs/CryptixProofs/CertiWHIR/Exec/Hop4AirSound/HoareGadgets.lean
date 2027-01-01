import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow

/-!
# Generic Micro-VM Hoare-Logic Gadget Library (`ExecLeads`, `CodeAt`, `asm*`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ## 4. Generic Micro-VM Hoare-Logic Gadget Library (`ExecLeads`, `CodeAt`, `asm*`) -/

/-- Forward-execution Hoare triple for accepting Micro-VM runs (`runMicroVmFuel ... = some true`):
whenever execution starting at `st.pc = pc0` with precondition `P st` eventually accepts,
it MUST pass through `pc1` with postcondition `Q st st'` and remaining fuel `fuel'`. -/
def ExecLeads (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (pc0 pc1 : Nat) (P : VmState → Prop) (Q : VmState → VmState → Prop) : Prop :=
  ∀ (fuel : Nat) (st : VmState),
    st.pc = pc0 → P st →
    runMicroVmFuel prog pubIo memSize tape fuel st = some true →
    ∃ (fuel' : Nat) (st' : VmState),
      st'.pc = pc1 ∧ Q st st' ∧
      runMicroVmFuel prog pubIo memSize tape fuel' st' = some true

theorem execLeads_trans {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {pc0 pc1 pc2 : Nat} {P0 P1 : VmState → Prop} {Q0 Q1 Q2 : VmState → VmState → Prop}
    (h1 : ExecLeads prog pubIo memSize tape pc0 pc1 P0 Q0)
    (hP1 : ∀ st0 st1, P0 st0 → Q0 st0 st1 → P1 st1)
    (h2 : ExecLeads prog pubIo memSize tape pc1 pc2 P1 Q1)
    (hQ2 : ∀ st0 st1 st2, P0 st0 → Q0 st0 st1 → Q1 st1 st2 → Q2 st0 st2) :
    ExecLeads prog pubIo memSize tape pc0 pc2 P0 Q2 := by
  intro fuel st0 hpc0 hP0 hrun0
  obtain ⟨f1, st1, hpc1, hQ0, hrun1⟩ := h1 fuel st0 hpc0 hP0 hrun0
  obtain ⟨f2, st2, hpc2, hQ1, hrun2⟩ := h2 f1 st1 hpc1 (hP1 st0 st1 hP0 hQ0) hrun1
  exact ⟨f2, st2, hpc2, hQ2 st0 st1 st2 hP0 hQ0 hQ1, hrun2⟩

/-- Fail-trap lemma: if `prog[failPc] = movi 0` and `prog[failPc + 1] = halt_accept`, then NO
accepting execution (`runMicroVmFuel = some true`) can EVER reach `st.pc = failPc`! -/
theorem failTrap_never_accepts {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {failPc : Nat}
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    {fuel : Nat} {st : VmState} (hpc : st.pc = failPc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) : False := by
  cases fuel with
  | zero => simp [runMicroVmFuel] at hrun
  | succ f =>
    simp only [runMicroVmFuel, hpc, hf0, insMoviNat, insMovi] at hrun
    by_cases hst : st.step ≥ 2 ^ 24
    · simp only [vmStep, hst, ↓reduceIte] at hrun; cases hrun
    · simp only [vmStep, hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4)] at hrun
      cases f with
      | zero => simp [runMicroVmFuel] at hrun
      | succ f2 =>
        simp only [runMicroVmFuel, hpc, hf1] at hrun
        by_cases hst2 : st.step + 1 ≥ 2 ^ 24
        · simp only [vmStep, hst2, ↓reduceIte] at hrun; cases hrun
        · have hzero : ((Goldilocks.ofNat 0).mul st.r0).add
              (((Goldilocks.ofNat 0).mul (st.getReg 0)).add (Goldilocks.ofNat 0)) =
              Goldilocks.zero := by
            apply toZMod_injective
            simp [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, gl_toZMod_zero]
          have hne : (Goldilocks.zero == Goldilocks.one) = false := by decide
          simp only [vmStep, hst2, ↓reduceIte, opHaltAccept, hzero, hne] at hrun
          cases hrun

/-- Single-step extraction from an accepting `runMicroVmFuel` trace. -/
theorem step_of_accept {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {fuel : Nat} {st : VmState} {ins : VmInstr}
    (hget : prog[st.pc]? = some ins)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) :
    st.step < 2 ^ 24 ∧
    (vmStep pubIo memSize tape ins st = some (Sum.inl true) ∨
     ∃ (f' : Nat) (st' : VmState),
       fuel = f' + 1 ∧
       vmStep pubIo memSize tape ins st = some (Sum.inr st') ∧
       runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
  cases fuel with
  | zero => simp [runMicroVmFuel] at hrun
  | succ f' =>
    simp only [runMicroVmFuel, hget] at hrun
    by_cases hst : st.step ≥ 2 ^ 24
    · simp only [vmStep, hst, ↓reduceIte] at hrun; cases hrun
    · refine ⟨Nat.lt_of_not_ge hst, ?_⟩
      cases hvm : vmStep pubIo memSize tape ins st with
      | none => simp [hvm] at hrun
      | some res =>
        cases res with
        | inl b =>
          simp only [hvm, Option.some.injEq] at hrun
          subst hrun; exact Or.inl rfl
        | inr st' =>
          simp only [hvm] at hrun
          exact Or.inr ⟨f', st', rfl, rfl, hrun⟩

/-- Helper: read one instruction from a contiguous list embedded inside `prog` at offset `base`. -/
def CodeAt (prog : Array VmInstr) (base : Nat) (code : List VmInstr) : Prop :=
  ∀ (k : Nat) (hk : k < code.length), prog[base + k]? = some code[k]

theorem codeAt_append_left {prog : Array VmInstr} {base : Nat} {a b : List VmInstr}
    (h : CodeAt prog base (a ++ b)) : CodeAt prog base a := by
  intro k hk
  have h1 := h k (by simp; omega)
  simpa [List.getElem_append_left hk] using h1

theorem codeAt_append_right {prog : Array VmInstr} {base : Nat} {a b : List VmInstr}
    (h : CodeAt prog base (a ++ b)) : CodeAt prog (base + a.length) b := by
  intro k hk
  have h1 := h (a.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  simpa [List.getElem_append_right (Nat.le_add_right a.length k)] using h1

theorem codeAt_padRomTo8 (xs : List VmInstr) : CodeAt (padRomTo8 xs.toArray) 0 xs := by
  intro k hk
  have hsz : k < (padRomTo8 xs.toArray).size := by
    unfold padRomTo8; simp; omega
  rw [Nat.zero_add, Array.getElem?_eq_getElem hsz]
  unfold padRomTo8 at hsz ⊢
  dsimp only at hsz ⊢
  rw [Array.getElem_append_left (by simpa using hk)]
  simp

/-- Helper: `BNE r2 failPc` under `failTrap` forces `st.r0 = st.r2` and advances `pc → pc + 1`! -/
theorem exec_bne_eq_fail {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc failPc : Nat}
    (hins : prog[pc]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc })
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc (pc + 1)
      (fun _ => True)
      (fun st0 st1 => st0.r0 = st0.r2 ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst_lt, hcase⟩ := step_of_accept (hpc ▸ hins) hrun
  rcases hcase with hhalt | ⟨f', st', _, hvm, hrun'⟩
  · simp [vmStep, opBne] at hhalt
  · simp only [vmStep, not_le.mpr hst_lt, ↓reduceIte, opBne,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.getReg, Option.some.injEq, Sum.inr.injEq] at hvm
    by_cases hne : st.r0 != st.r2
    · exfalso
      simp only [hne, ↓reduceIte, gl_toNat_ofNat_of_lt hfail_lt] at hvm
      exact failTrap_never_accepts hf0 hf1 (by rw [← hvm]) hrun'
    · have heq : st.r0 = st.r2 := by simpa [bne_iff_ne] using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hvm
      exact ⟨f', st', by rw [← hvm, hpc], ⟨heq, by rw [← hvm, hpc]⟩, hrun'⟩

/-- Helper: executing `asmAssertExt5Zero failPc` forces `st.e = GoldilocksExt5.zero`! -/
theorem exec_asmAssertExt5Zero {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertExt5Zero failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertExt5Zero failPc).length)
      (fun _ => True)
      (fun st0 st1 => st0.e = GoldilocksExt5.zero ∧ st1.mem = st0.mem ∧ st1.r1 = st0.r1) := by
  intro fuel st0 hpc0 _ hrun0
  have hAs : asmAssertExt5Zero failPc =
      [ insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := rfl
  have hcode' : CodeAt prog pc0
      [ insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := by
    rwa [← hAs]
  have hlenAs : ([ insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] : List VmInstr).length = 12 := rfl
  have hg0 : prog[pc0]? = some (insMoviNat 0) := by simpa using hcode' 0 (by rw [hlenAs]; decide)
  have hg1 : prog[pc0 + 1]? = some (insMovFromR0 2) := hcode' 1 (by rw [hlenAs]; decide)
  -- Step 0: `movi 0` (`r0 := 0`), Step 1: `mov_from_r0 2` (`r2 := 0`)
  obtain ⟨hst0, h0⟩ := step_of_accept (hpc0 ▸ hg0) hrun0
  rcases h0 with h | ⟨f1, st1, _, hvm1, hrun1⟩
  · simp [vmStep, insMoviNat, insMovi, opAddLin] at h
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r0 := 0 } := by
    simp only [vmStep, not_le.mpr hst0, ↓reduceIte, insMoviNat, insMovi, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), Option.some.injEq, Sum.inr.injEq] at hvm1
    have hr0z : ((Goldilocks.ofNat 0).mul st0.r0).add
        (((Goldilocks.ofNat 0).mul (st0.getReg 0)).add (Goldilocks.ofNat 0)) = 0 := by
      apply toZMod_injective
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat,
        Goldilocks.toZMod_zero]; push_cast; ring
    rw [← hvm1, hpc0, hr0z]
  subst hst1
  obtain ⟨hst1, h1⟩ := step_of_accept hg1 hrun1
  rcases h1 with h | ⟨f2, st2, _, hvm2, hrun2⟩
  · simp [vmStep, insMovFromR0, opMovFromR0] at h
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 0, r2 := 0 } := by
    simp only [vmStep, not_le.mpr hst1, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvm2
    rw [← hvm2]
  subst hst2
  -- Helper for each limb `k ∈ 0..4` (`pc0 + 2 + 2*k`: `EXT5_GET_LIMB k`, `BNE 2 failPc`)
  have hlimb : ∀ (k : Nat) (hk : k < 5) (f : Nat) (st : VmState),
      st.pc = pc0 + 2 + 2 * k → st.r2 = 0 → st.e = st0.e → st.mem = st0.mem → st.r1 = st0.r1 →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        ext5GetLimb st0.e k = 0 ∧
        st'.pc = pc0 + 2 + 2 * (k + 1) ∧ st'.r2 = 0 ∧ st'.e = st0.e ∧
        st'.mem = st0.mem ∧ st'.r1 = st0.r1 ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st hpc hr2 he hmem hr1 hrun
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have hgA : prog[pc0 + 2 + 2 * k]? = some { op := opExt5GetLimb, a0 := k } := by
      have h := hcode' (2 + 2 * k) (by rw [hlenAs]; omega)
      rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl | rfl | rfl <;> exact h
    have hgB : prog[pc0 + 2 + 2 * k + 1]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } := by
      have h := hcode' (2 + 2 * k + 1) (by rw [hlenAs]; omega)
      have hass : pc0 + (2 + 2 * k + 1) = pc0 + 2 + 2 * k + 1 := by omega
      rw [← hass]; rcases hk' with rfl | rfl | rfl | rfl | rfl <;> exact h
    obtain ⟨hsts, hs⟩ := step_of_accept (hpc ▸ hgA) hrun
    rcases hs with h | ⟨fa, sta, _, hvma, hruna⟩
    · simp [vmStep, opExt5GetLimb] at h
    have hg0 : (decide (k ≥ 5) || decide (0 ≥ 2)) = false := by simp [not_le.mpr hk]
    simp only [vmStep, not_le.mpr hsts, ↓reduceIte, opExt5GetLimb, hg0, Bool.false_eq_true,
      Option.some.injEq, Sum.inr.injEq] at hvma
    obtain ⟨fb, stb, hpcb, ⟨heq0, hstb⟩, hrunb⟩ :=
      exec_bne_eq_fail hgB hf0 hf1 hfail_lt fa sta (by rw [← hvma, hpc]) trivial hruna
    refine ⟨fb, stb, ?_, by rw [hpcb]; omega, ?_, ?_, ?_, ?_, hrunb⟩
    · rw [← hvma] at heq0; simpa [he, hr2] using heq0
    · rw [hstb, ← hvma]; exact hr2
    · rw [hstb, ← hvma]; exact he
    · rw [hstb, ← hvma]; exact hmem
    · rw [hstb, ← hvma]; exact hr1
  obtain ⟨fa, sta, hc0, hpca, hr2a, hea, hmema, hr1a, hruna⟩ :=
    hlimb 0 (by decide) f2 { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 0, r2 := 0 }
      rfl rfl rfl rfl rfl hrun2
  obtain ⟨fb, stb, hc1, hpcb, hr2b, heb, hmemb, hr1b, hrunb⟩ := hlimb 1 (by decide) fa sta hpca hr2a hea hmema hr1a hruna
  obtain ⟨fc, stc, hc2, hpcc, hr2c, hec, hmemc, hr1c, hrunc⟩ := hlimb 2 (by decide) fb stb hpcb hr2b heb hmemb hr1b hrunb
  obtain ⟨fd, std, hc3, hpcd, hr2d, hed, hmemd, hr1d, hrund⟩ := hlimb 3 (by decide) fc stc hpcc hr2c hec hmemc hr1c hrunc
  obtain ⟨fe, ste, hc4, hpce, _, _, hmeme, hr1e, hrune⟩ := hlimb 4 (by decide) fd std hpcd hr2d hed hmemd hr1d hrund
  have he0 : st0.e = GoldilocksExt5.zero := by
    cases h : st0.e; simp only [h, ext5GetLimb] at hc0 hc1 hc2 hc3 hc4
    subst hc0; subst hc1; subst hc2; subst hc3; subst hc4; rfl
  exact ⟨fe, ste, by simpa [asmAssertExt5Zero] using hpce, ⟨he0, hmeme, hr1e⟩, hrune⟩

/-- Helper: executing `asmAssertExt5One failPc` forces `st.e = GoldilocksExt5.one`! -/
theorem exec_asmAssertExt5One {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 failPc : Nat}
    (hcode : CodeAt prog pc0 (asmAssertExt5One failPc))
    (hf0 : prog[failPc]? = some (insMoviNat 0))
    (hf1 : prog[failPc + 1]? = some { op := opHaltAccept })
    (hfail_lt : failPc < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmAssertExt5One failPc).length)
      (fun _ => True)
      (fun st0 st1 => st0.e = GoldilocksExt5.one ∧ st1.mem = st0.mem ∧ st1.r1 = st0.r1) := by
  intro fuel st0 hpc0 _ hrun0
  have hAs : asmAssertExt5One failPc =
      [ insMoviNat 1, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := rfl
  have hcode' : CodeAt prog pc0
      [ insMoviNat 1, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] := by
    rwa [← hAs]
  have hlenAs : ([ insMoviNat 1, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 0 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        insMoviNat 0, insMovFromR0 2,
        { op := opExt5GetLimb, a0 := 1 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 2 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 3 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
        { op := opExt5GetLimb, a0 := 4 }, { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ] : List VmInstr).length = 14 := rfl
  have hg0 : prog[pc0]? = some (insMoviNat 1) := by simpa using hcode' 0 (by rw [hlenAs]; decide)
  have hg1 : prog[pc0 + 1]? = some (insMovFromR0 2) := hcode' 1 (by rw [hlenAs]; decide)
  have hg2 : prog[pc0 + 2]? = some { op := opExt5GetLimb, a0 := 0 } := hcode' 2 (by rw [hlenAs]; decide)
  have hg3 : prog[pc0 + 3]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } := hcode' 3 (by rw [hlenAs]; decide)
  have hg4 : prog[pc0 + 4]? = some (insMoviNat 0) := hcode' 4 (by rw [hlenAs]; decide)
  have hg5 : prog[pc0 + 5]? = some (insMovFromR0 2) := hcode' 5 (by rw [hlenAs]; decide)
  -- `0: movi 1`, `1: mov_from_r0 2`, `2: get_limb 0`, `3: bne 2 failPc`
  obtain ⟨hst0, h0⟩ := step_of_accept (hpc0 ▸ hg0) hrun0
  rcases h0 with h | ⟨f1, st1, _, hvm1, hrun1⟩
  · simp [vmStep, insMoviNat, insMovi, opAddLin] at h
  have hst1 : st1 = { st0 with step := st0.step + 1, pc := pc0 + 1, r0 := 1 } := by
    simp only [vmStep, not_le.mpr hst0, ↓reduceIte, insMoviNat, insMovi, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), Option.some.injEq, Sum.inr.injEq] at hvm1
    have hr0o : ((Goldilocks.ofNat 0).mul st0.r0).add
        (((Goldilocks.ofNat 0).mul (st0.getReg 0)).add (Goldilocks.ofNat 1)) = 1 := by
      apply toZMod_injective
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat,
        Goldilocks.toZMod_one]; push_cast; ring
    rw [← hvm1, hpc0, hr0o]
  subst hst1
  obtain ⟨hst1, h1⟩ := step_of_accept hg1 hrun1
  rcases h1 with h | ⟨f2, st2, _, hvm2, hrun2⟩
  · simp [vmStep, insMovFromR0, opMovFromR0] at h
  have hst2 : st2 = { st0 with step := st0.step + 2, pc := pc0 + 2, r0 := 1, r2 := 1 } := by
    simp only [vmStep, not_le.mpr hst1, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvm2
    rw [← hvm2]
  subst hst2
  obtain ⟨hst2, h2⟩ := step_of_accept hg2 hrun2
  rcases h2 with h | ⟨f3, st3, _, hvm3, hrun3⟩
  · simp [vmStep, opExt5GetLimb] at h
  have hst3 : st3 = { st0 with step := st0.step + 3, pc := pc0 + 3, r0 := st0.e.c0, r2 := 1 } := by
    have hg00 : (decide (0 ≥ 5) || decide (0 ≥ 2)) = false := rfl
    simp only [vmStep, not_le.mpr hst2, ↓reduceIte, opExt5GetLimb, hg00, Bool.false_eq_true,
      ext5GetLimb, Option.some.injEq, Sum.inr.injEq] at hvm3
    rw [← hvm3]
  subst hst3
  obtain ⟨f4, st4, hpc4, ⟨hc0_eq, hst4⟩, hrun4⟩ :=
    exec_bne_eq_fail hg3 hf0 hf1 hfail_lt f3 _ rfl trivial hrun3
  subst hst4
  -- `4: movi 0`, `5: mov_from_r0 2`
  obtain ⟨hst4, h4⟩ := step_of_accept hg4 hrun4
  rcases h4 with h | ⟨f5, st5, _, hvm5, hrun5⟩
  · simp [vmStep, insMoviNat, insMovi, opAddLin] at h
  have hst5 : st5 = { st0 with step := st0.step + 5, pc := pc0 + 5, r0 := 0, r2 := 1 } := by
    simp only [vmStep, not_le.mpr hst4, ↓reduceIte, insMoviNat, insMovi, opAddLin,
      Nat.not_le.mpr (by decide : 0 < 4), Option.some.injEq, Sum.inr.injEq] at hvm5
    have hr0z : ((Goldilocks.ofNat 0).mul st0.e.c0).add
        (((Goldilocks.ofNat 0).mul
          (({ st0 with step := st0.step + 4, pc := pc0 + 4, r0 := st0.e.c0, r2 := 1 } : VmState).getReg 0)).add
          (Goldilocks.ofNat 0)) = 0 := by
      apply toZMod_injective
      rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat,
        Goldilocks.toZMod_zero]; push_cast; ring
    rw [← hvm5, hr0z]
  subst hst5
  obtain ⟨hst5, h5⟩ := step_of_accept hg5 hrun5
  rcases h5 with h | ⟨f6, st6, _, hvm6, hrun6⟩
  · simp [vmStep, insMovFromR0, opMovFromR0] at h
  have hst6 : st6 = { st0 with step := st0.step + 6, pc := pc0 + 6, r0 := 0, r2 := 0 } := by
    simp only [vmStep, not_le.mpr hst5, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr (by decide : 2 < 4), VmState.setReg, Option.some.injEq, Sum.inr.injEq] at hvm6
    rw [← hvm6]
  subst hst6
  have hlimb : ∀ (k : Nat) (hk : k < 4) (f : Nat) (st : VmState),
      st.pc = pc0 + 6 + 2 * k → st.r2 = 0 → st.e = st0.e → st.mem = st0.mem → st.r1 = st0.r1 →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        ext5GetLimb st0.e (k + 1) = 0 ∧
        st'.pc = pc0 + 6 + 2 * (k + 1) ∧ st'.r2 = 0 ∧ st'.e = st0.e ∧
        st'.mem = st0.mem ∧ st'.r1 = st0.r1 ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st hpc hr2 he hmem hr1 hrun
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have hgA : prog[pc0 + 6 + 2 * k]? = some { op := opExt5GetLimb, a0 := k + 1 } := by
      have h := hcode' (6 + 2 * k) (by rw [hlenAs]; omega)
      rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl | rfl <;> exact h
    have hgB : prog[pc0 + 6 + 2 * k + 1]? = some { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } := by
      have h := hcode' (6 + 2 * k + 1) (by rw [hlenAs]; omega)
      have hass : pc0 + (6 + 2 * k + 1) = pc0 + 6 + 2 * k + 1 := by omega
      rw [← hass]; rcases hk' with rfl | rfl | rfl | rfl <;> exact h
    obtain ⟨hsts, hs⟩ := step_of_accept (hpc ▸ hgA) hrun
    rcases hs with h | ⟨fa, sta, _, hvma, hruna⟩
    · simp [vmStep, opExt5GetLimb] at h
    have hg0 : (decide (k + 1 ≥ 5) || decide (0 ≥ 2)) = false := by simp [not_le.mpr (by omega : k + 1 < 5)]
    simp only [vmStep, not_le.mpr hsts, ↓reduceIte, opExt5GetLimb, hg0, Bool.false_eq_true,
      Option.some.injEq, Sum.inr.injEq] at hvma
    obtain ⟨fb, stb, hpcb, ⟨heq0, hstb⟩, hrunb⟩ :=
      exec_bne_eq_fail hgB hf0 hf1 hfail_lt fa sta (by rw [← hvma, hpc]) trivial hruna
    refine ⟨fb, stb, ?_, by rw [hpcb]; omega, ?_, ?_, ?_, ?_, hrunb⟩
    · rw [← hvma] at heq0; simpa [he, hr2] using heq0
    · rw [hstb, ← hvma]; exact hr2
    · rw [hstb, ← hvma]; exact he
    · rw [hstb, ← hvma]; exact hmem
    · rw [hstb, ← hvma]; exact hr1
  obtain ⟨fa, sta, hc1, hpca, hr2a, hea, hmema, hr1a, hruna⟩ :=
    hlimb 0 (by decide) f6 { st0 with step := st0.step + 6, pc := pc0 + 6, r0 := 0, r2 := 0 }
      rfl rfl rfl rfl rfl hrun6
  obtain ⟨fb, stb, hc2, hpcb, hr2b, heb, hmemb, hr1b, hrunb⟩ := hlimb 1 (by decide) fa sta hpca hr2a hea hmema hr1a hruna
  obtain ⟨fc, stc, hc3, hpcc, hr2c, hec, hmemc, hr1c, hrunc⟩ := hlimb 2 (by decide) fb stb hpcb hr2b heb hmemb hr1b hrunb
  obtain ⟨fd, std, hc4, hpcd, _, _, hmemd, hr1d, hrund⟩ := hlimb 3 (by decide) fc stc hpcc hr2c hec hmemc hr1c hrunc
  have he1 : st0.e = GoldilocksExt5.one := by
    cases h : st0.e; simp only [h, ext5GetLimb] at hc0_eq hc1 hc2 hc3 hc4
    subst hc0_eq; subst hc1; subst hc2; subst hc3; subst hc4; rfl
  exact ⟨fd, std, by simpa [asmAssertExt5One] using hpcd, ⟨he1, hmemd, hr1d⟩, hrund⟩

/-- Helper: `Blake2b.hashWithInit` on any `ByteArray` of length `128 < bs.size ≤ 256` equals
the exact 2-block `Blake2b.compress` chain! -/
theorem blake2b_hashWithInit_two_blocks (h0 : Digest64) (bs : ByteArray)
    (hlo : 128 < bs.size) (hhi : bs.size ≤ 256) :
    Blake2b.hashWithInit h0 bs =
      Blake2b.compress
        (Blake2b.compress h0 (Blake2b.bytesBlock bs 0) 128 0 false)
        (Blake2b.bytesBlock bs 128) bs.size.toUInt64 0 true := by
  unfold Blake2b.hashWithInit Blake2b.hashBlocksFrom
  have hne0 : bs.size ≠ 0 := by omega
  have hfull : (bs.size - 1) / 128 = 1 := by omega
  have hfin : bs.size - 128 * 1 = bs.size - 128 := by omega
  simp only [hne0, ↓reduceIte, hfull, hfin, Blake2b.chainBlocks, Blake2b.addCounter]
  have h0128 : (0 : UInt64) + 128 = 128 := by decide
  have hlt1 : ¬ ((128 : UInt64) < 0) := by decide
  have hadd2 : (128 : UInt64) + (bs.size - 128).toUInt64 = bs.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    have h128 : (128 : UInt64).toNat = 128 := rfl
    rw [h128]; have : UInt64.size = 2 ^ 64 := rfl
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hlt2 : ¬ (bs.size.toUInt64 < 128) := by
    intro hlt
    have h1 : bs.size.toUInt64.toNat < (128 : UInt64).toNat := hlt
    rw [UInt64.toNat_ofNat'] at h1
    have h128 : (128 : UInt64).toNat = 128 := rfl
    have : UInt64.size = 2 ^ 64 := rfl
    rw [h128, Nat.mod_eq_of_lt (by omega)] at h1; omega
  simp only [h0128, hlt1, ↓reduceIte, hadd2, hlt2]

/-- Helper: `asmReadPubQuad ioIdx dst` reads `pubIo ioIdx = some (v0, v1, v2, v3)` and writes
`(v0, v1, v2, v3)` into `mem[dst .. dst+3]` (leaving `mem[a]` unchanged for `a ∉ {500, dst..dst+3}`!). -/
theorem exec_asmReadPubQuad {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 ioIdx dst : Nat}
    (hcode : CodeAt prog pc0 (asmReadPubQuad ioIdx dst))
    (hmemSz : 500 < memSize) (hdst : dst + 3 < memSize) (hdst500 : dst + 3 < 500)
    (hio : ioIdx < Goldilocks.order) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmReadPubQuad ioIdx dst).length)
      (fun _ => True)
      (fun st0 st1 =>
        ∃ v0 v1 v2 v3 : Goldilocks,
          pubIo ioIdx = some (v0, v1, v2, v3) ∧
          st1.r1 = 0 ∧
          (st1.mem dst).c0 = v0 ∧ (st1.mem (dst + 1)).c0 = v1 ∧
          (st1.mem (dst + 2)).c0 = v2 ∧ (st1.mem (dst + 3)).c0 = v3 ∧
          ∀ a, a ≠ 500 → a ≠ dst → a ≠ dst + 1 → a ≠ dst + 2 → a ≠ dst + 3 →
            st1.mem a = st0.mem a) := by
  -- Helper: single non-branching `vmStep` advance
  have hstep1 : ∀ (k : Nat) (hk : k < (asmReadPubQuad ioIdx dst).length) (f : Nat) (st st' : VmState),
      st.pc = pc0 + k →
      (st.step < 2 ^ 24 → vmStep pubIo memSize tape ((asmReadPubQuad ioIdx dst)[k]'hk) st = some (Sum.inr st')) →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ f', runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st st' hpc hvm hrun
    obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hcode k hk) hrun
    rcases hres with hh | ⟨f', s', _, hv, hr⟩
    · rw [hvm hst] at hh; simp at hh
    · rw [hvm hst] at hv; cases Option.some.inj hv; exact ⟨f', hr⟩
  have hmulX : ∀ (e : GoldilocksExt5) (x : Goldilocks), e.c4 = Goldilocks.zero →
      (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 1, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add
        (GoldilocksExt5.embed x) = ⟨x, e.c0, e.c1, e.c2, e.c3⟩ := by
    intro e x he4
    cases e with | mk c0 c1 c2 c3 c4 =>
      dsimp only at he4; subst he4
      have h1 : Goldilocks.ofNat 1 = Goldilocks.one := rfl
      rw [h1]
      unfold GoldilocksExt5.mul GoldilocksExt5.add GoldilocksExt5.embed
      have hmk : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Goldilocks,
          a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → a4 = b4 →
          ({ c0 := a0, c1 := a1, c2 := a2, c3 := a3, c4 := a4 } : GoldilocksExt5) = ⟨b0, b1, b2, b3, b4⟩ :=
        fun _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => by subst h0; subst h1; subst h2; subst h3; subst h4; rfl
      apply hmk <;>
        (apply toZMod_injective; simp only [gl_toZMod_add, gl_toZMod_mul, gl_toZMod_zero, gl_toZMod_one]; ring)
  have hmul0 : ∀ (e : GoldilocksExt5) (x : Goldilocks),
      (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add
        (GoldilocksExt5.embed x) = GoldilocksExt5.embed x := by
    intro e x
    apply toModel_injective
    have h0 : (⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ :
        GoldilocksExt5) = GoldilocksExt5.zero := rfl
    rw [h0, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_zero, mul_zero, zero_add]
  have hmov0 : ∀ (r a : Goldilocks),
      ((Goldilocks.ofNat 0).mul r).add (((Goldilocks.ofNat 0).mul a).add (Goldilocks.ofNat 0)) = 0 := by
    intro r a; apply toZMod_injective
    rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat, Goldilocks.toZMod_zero]
    push_cast; ring
  have hmovTo : ∀ (r v : Goldilocks),
      ((Goldilocks.ofNat 0).mul r).add (((Goldilocks.ofNat 1).mul v).add Goldilocks.zero) = v := by
    intro r v; apply toZMod_injective
    rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat, gl_toZMod_zero]
    push_cast; ring
  have hadd0 : ∀ n : Nat, n < Goldilocks.order → ((0 : Goldilocks).add (Goldilocks.ofNat n)).toNat = n := by
    intro n hn
    have h : (0 : Goldilocks).add (Goldilocks.ofNat n) = Goldilocks.ofNat n :=
      toZMod_injective (by simp [gl_toZMod_add, Goldilocks.toZMod_zero])
    rw [h, gl_toNat_ofNat_of_lt hn]
  have hord500 : 500 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hordDst : dst + 3 < Goldilocks.order := by omega
  have hlenQ : (asmReadPubQuad ioIdx dst).length = 29 := rfl
  have h05 : ¬ (0 ≥ 5) := by decide
  have h02 : ¬ (0 ≥ 2) := by decide
  have h12 : ¬ (1 ≥ 2) := by decide
  intro fuel st0 hpc0 _ hrun0
  -- Steps 0..1: `r1 := 0`
  let st1 : VmState := { st0 with
    step := st0.step + 1, pc := pc0 + 1, r0 := 0 }
  obtain ⟨f1, hrun1⟩ := hstep1 0 (by rw [hlenQ]; decide) fuel st0 st1 hpc0
    (fun hst => by
      simp only [asmReadPubQuad, List.getElem_cons_zero, insMoviNat, insMovi, vmStep,
        not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4),
        st1, hpc0, hmov0]) hrun0
  let st2 : VmState := { st0 with
    step := st0.step + 2, pc := pc0 + 2, r0 := 0, r1 := 0 }
  obtain ⟨f2, hrun2⟩ := hstep1 1 (by rw [hlenQ]; decide) f1 st1 st2 rfl
    (fun hst => by
      dsimp only [st1] at hst
      simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovFromR0,
        vmStep, not_le.mpr hst, ↓reduceIte, opMovFromR0, Nat.not_le.mpr (by decide : 1 < 4),
        VmState.setReg, st1, st2]) hrun1
  -- Step 2: `READ_PUB_IO ioIdx`
  have hg2 : prog[pc0 + 2]? = some { op := opReadPubIo, imm := Goldilocks.ofNat ioIdx } :=
    hcode 2 (by rw [hlenQ]; decide)
  obtain ⟨hst2, hres2⟩ := step_of_accept hg2 hrun2
  rcases hres2 with hh | ⟨f3, st3, _, hvm3, hrun3⟩
  · dsimp only [st2] at hst2
    simp only [vmStep, not_le.mpr hst2, ↓reduceIte, opReadPubIo, st2] at hh
    cases h : pubIo ((0 : Goldilocks).add (Goldilocks.ofNat ioIdx)).toNat <;> simp [h] at hh
  have hio_idx : ((0 : Goldilocks).add (Goldilocks.ofNat ioIdx)).toNat = ioIdx := hadd0 ioIdx hio
  dsimp only [st2] at hst2
  simp only [vmStep, not_le.mpr hst2, ↓reduceIte, opReadPubIo, hio_idx, st2] at hvm3
  cases hpio : pubIo ioIdx with
  | none => rw [hpio] at hvm3; cases hvm3
  | some quad =>
    rcases quad with ⟨v0, v1, v2, v3⟩
    simp only [hpio, Option.some.injEq, Sum.inr.injEq] at hvm3
    subst hvm3
    -- Steps 3..10: pack `[v3, v2, v1, v0, 0]` into `E`, set `r1 := 0`, store to `mem[500]`!
    let st4 : VmState := { st0 with
      step := st0.step + 4, pc := pc0 + 4, r0 := v0, r1 := v1, r2 := v2, r3 := v3,
      e := GoldilocksExt5.embed v0 }
    obtain ⟨f4, hrun4⟩ := hstep1 3 (by rw [hlenQ]; decide) f3 _ st4 rfl
      (fun hst => by
        dsimp only at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h02, decide_false, Bool.false_or,
          Bool.false_eq_true, hmul0, st4]) hrun3
    let st5 : VmState := { st0 with
      step := st0.step + 5, pc := pc0 + 5, r0 := v1, r1 := v1, r2 := v2, r3 := v3,
      e := GoldilocksExt5.embed v0 }
    obtain ⟨f5, hrun5⟩ := hstep1 4 (by rw [hlenQ]; decide) f4 st4 st5 rfl
      (fun hst => by
        dsimp only [st4] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovToR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 1 < 4),
          VmState.getReg, st4, st5, hmovTo]) hrun4
    let st6 : VmState := { st0 with
      step := st0.step + 6, pc := pc0 + 6, r0 := v1, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v1, v0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f6, hrun6⟩ := hstep1 5 (by rw [hlenQ]; decide) f5 st5 st6 rfl
      (fun hst => by
        dsimp only [st5] at hst
        have hmx := hmulX (GoldilocksExt5.embed v0) v1 rfl
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h12, decide_false, Bool.false_or,
          Bool.false_eq_true, st5, st6, hmx]
        rfl) hrun5
    let st7 : VmState := { st0 with
      step := st0.step + 7, pc := pc0 + 7, r0 := v2, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v1, v0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f7, hrun7⟩ := hstep1 6 (by rw [hlenQ]; decide) f6 st6 st7 rfl
      (fun hst => by
        dsimp only [st6] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovToR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 2 < 4),
          VmState.getReg, st6, st7, hmovTo]) hrun6
    let st8 : VmState := { st0 with
      step := st0.step + 8, pc := pc0 + 8, r0 := v2, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v2, v1, v0, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f8, hrun8⟩ := hstep1 7 (by rw [hlenQ]; decide) f7 st7 st8 rfl
      (fun hst => by
        dsimp only [st7] at hst
        have hmx := hmulX ⟨v1, v0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ v2 rfl
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h12, decide_false, Bool.false_or,
          Bool.false_eq_true, st7, st8, hmx]) hrun7
    let st9 : VmState := { st0 with
      step := st0.step + 9, pc := pc0 + 9, r0 := v3, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v2, v1, v0, Goldilocks.zero, Goldilocks.zero⟩ }
    obtain ⟨f9, hrun9⟩ := hstep1 8 (by rw [hlenQ]; decide) f8 st8 st9 rfl
      (fun hst => by
        dsimp only [st8] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovToR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 3 < 4),
          VmState.getReg, st8, st9, hmovTo]) hrun8
    let st10 : VmState := { st0 with
      step := st0.step + 10, pc := pc0 + 10, r0 := v3, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v3, v2, v1, v0, Goldilocks.zero⟩ }
    obtain ⟨f10, hrun10⟩ := hstep1 9 (by rw [hlenQ]; decide) f9 st9 st10 rfl
      (fun hst => by
        dsimp only [st9] at hst
        have hmx := hmulX ⟨v2, v1, v0, Goldilocks.zero, Goldilocks.zero⟩ v3 rfl
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0, h05, h12, decide_false, Bool.false_or,
          Bool.false_eq_true, st9, st10, hmx]) hrun9
    let st11 : VmState := { st0 with
      step := st0.step + 11, pc := pc0 + 11, r0 := 0, r1 := v1, r2 := v2, r3 := v3,
      e := ⟨v3, v2, v1, v0, Goldilocks.zero⟩ }
    obtain ⟨f11, hrun11⟩ := hstep1 10 (by rw [hlenQ]; decide) f10 st10 st11 rfl
      (fun hst => by
        dsimp only [st10] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMoviNat, insMovi,
          vmStep, not_le.mpr hst, ↓reduceIte, opAddLin, Nat.not_le.mpr (by decide : 0 < 4),
          st10, st11, hmov0]) hrun10
    let st12 : VmState := { st0 with
      step := st0.step + 12, pc := pc0 + 12, r0 := 0, r1 := 0, r2 := v2, r3 := v3,
      e := ⟨v3, v2, v1, v0, Goldilocks.zero⟩ }
    obtain ⟨f12, hrun12⟩ := hstep1 11 (by rw [hlenQ]; decide) f11 st11 st12 rfl
      (fun hst => by
        dsimp only [st11] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, insMovFromR0,
          vmStep, not_le.mpr hst, ↓reduceIte, opMovFromR0, Nat.not_le.mpr (by decide : 1 < 4),
          VmState.setReg, st11, st12]) hrun11
    let ePack : GoldilocksExt5 := ⟨v3, v2, v1, v0, Goldilocks.zero⟩
    let mem0 : Nat → GoldilocksExt5 := fun a => if a == 500 then ePack else st0.mem a
    let st13 : VmState := { st0 with
      step := st0.step + 13, pc := pc0 + 13, r0 := 0, r1 := 0, r2 := v2, r3 := v3,
      e := ePack, mem := mem0 }
    obtain ⟨f13, hrun13⟩ := hstep1 12 (by rw [hlenQ]; decide) f12 st12 st13 rfl
      (fun hst => by
        dsimp only [st12] at hst
        simp only [asmReadPubQuad, List.getElem_cons_succ, List.getElem_cons_zero, vmStep,
          not_le.mpr hst, ↓reduceIte, opStoreMem, h05, h02, decide_false, Bool.false_or,
          Bool.false_eq_true, hadd0 500 hord500, not_le.mpr hmemSz, mem0, ePack, st12, st13]) hrun12
    -- Helper to unpack limb `lIdx` of `mem[500]` into `mem[target]` (4 instructions at `baseOff`)
    have hunpack : ∀ (baseOff lIdx target : Nat) (hb : baseOff + 3 < (asmReadPubQuad ioIdx dst).length)
        (hl : lIdx < 5) (ht : target < memSize) (ht500 : target < 500)
        (f : Nat) (st : VmState),
        st.pc = pc0 + baseOff → st.r1 = 0 → st.mem 500 = ePack →
        (asmReadPubQuad ioIdx dst)[baseOff]'(by omega) = { op := opLoadMem, imm := Goldilocks.ofNat 500 } →
        (asmReadPubQuad ioIdx dst)[baseOff + 1]'(by omega) = { op := opExt5GetLimb, a0 := lIdx } →
        (asmReadPubQuad ioIdx dst)[baseOff + 2]'(by omega) = { op := opExt5MulXAddR0, a1 := 0 } →
        (asmReadPubQuad ioIdx dst)[baseOff + 3]'hb = { op := opStoreMem, imm := Goldilocks.ofNat target } →
        runMicroVmFuel prog pubIo memSize tape f st = some true →
        ∃ (f' : Nat) (st' : VmState),
          st'.pc = pc0 + (baseOff + 4) ∧ st'.r1 = 0 ∧
          st'.mem = (fun a => if a == target then GoldilocksExt5.embed (ext5GetLimb ePack lIdx) else st.mem a) ∧
          runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
      intro baseOff lIdx target hb hl ht ht500 f st hpc hr1 hm500 hi0 hi1 hi2 hi3 hrun
      have htg_ord : target < Goldilocks.order := by omega
      let sta : VmState := { st with
        step := st.step + 1, pc := pc0 + baseOff + 1, e := ePack, r0 := ePack.c0 }
      obtain ⟨fa, hruna⟩ := hstep1 baseOff (by omega) f st sta hpc
        (fun hst => by
          rw [hi0]
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opLoadMem,
            h05, h02, decide_false, Bool.false_or, Bool.false_eq_true,
            hr1, hadd0 500 hord500, not_le.mpr hmemSz, hm500, hpc, sta]) hrun
      let stb : VmState := { st with
        step := st.step + 2, pc := pc0 + baseOff + 2, e := ePack, r0 := ext5GetLimb ePack lIdx }
      obtain ⟨fb, hrunb⟩ := hstep1 (baseOff + 1) (by omega) fa sta stb
        (by dsimp only [sta]; omega)
        (fun hst => by
          dsimp only [sta] at hst
          rw [hi1]; have hg : (decide (lIdx ≥ 5) || decide (0 ≥ 2)) = false := by simp [not_le.mpr hl]
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opExt5GetLimb, hg, Bool.false_eq_true, sta, stb]) hruna
      let stc : VmState := { st with
        step := st.step + 3, pc := pc0 + baseOff + 3,
        e := GoldilocksExt5.embed (ext5GetLimb ePack lIdx), r0 := ext5GetLimb ePack lIdx }
      obtain ⟨fc, hrunc⟩ := hstep1 (baseOff + 2) (by omega) fb stb stc
        (by dsimp only [stb]; omega)
        (fun hst => by
          dsimp only [stb] at hst
          rw [hi2]
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opExt5MulXAddR0,
            h05, h02, decide_false, Bool.false_or, Bool.false_eq_true,
            hmul0, stb, stc]) hrunb
      let std : VmState := { st with
        step := st.step + 4, pc := pc0 + (baseOff + 4),
        e := GoldilocksExt5.embed (ext5GetLimb ePack lIdx), r0 := ext5GetLimb ePack lIdx,
        mem := fun a => if a == target then GoldilocksExt5.embed (ext5GetLimb ePack lIdx) else st.mem a }
      obtain ⟨fd, hrund⟩ := hstep1 (baseOff + 3) hb fc stc std
        (by dsimp only [stc]; omega)
        (fun hst => by
          dsimp only [stc] at hst
          rw [hi3]
          have hpc4 : pc0 + baseOff + 3 + 1 = pc0 + (baseOff + 4) := by omega
          simp only [vmStep, not_le.mpr hst, ↓reduceIte, opStoreMem,
            h05, h02, decide_false, Bool.false_or, Bool.false_eq_true,
            hr1, hadd0 target htg_ord, not_le.mpr ht, hpc4, stc, std]) hrunc
      exact ⟨fd, std, rfl, hr1, rfl, hrund⟩
    have hm0_500 : mem0 500 = ePack := by simp [mem0]
    obtain ⟨f17, st17, hpc17, hr1_17, hmem17, hrun17⟩ :=
      hunpack 13 3 dst (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f13 st13 rfl rfl hm0_500 rfl rfl rfl rfl hrun13
    have hm17_500 : st17.mem 500 = ePack := by rw [hmem17]; simp [beq_false_of_ne (by omega : 500 ≠ dst), st13, hm0_500]
    obtain ⟨f21, st21, hpc21, hr1_21, hmem21, hrun21⟩ :=
      hunpack 17 2 (dst + 1) (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f17 st17 hpc17 hr1_17 hm17_500 rfl rfl rfl rfl hrun17
    have hm21_500 : st21.mem 500 = ePack := by rw [hmem21]; simp [beq_false_of_ne (by omega : 500 ≠ dst + 1), hm17_500]
    obtain ⟨f25, st25, hpc25, hr1_25, hmem25, hrun25⟩ :=
      hunpack 21 1 (dst + 2) (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f21 st21 hpc21 hr1_21 hm21_500 rfl rfl rfl rfl hrun21
    have hm25_500 : st25.mem 500 = ePack := by rw [hmem25]; simp [beq_false_of_ne (by omega : 500 ≠ dst + 2), hm21_500]
    obtain ⟨f29, st29, hpc29, hr1_29, hmem29, hrun29⟩ :=
      hunpack 25 0 (dst + 3) (by rw [hlenQ]; decide) (by decide) (by omega) (by omega) f25 st25 hpc25 hr1_25 hm25_500 rfl rfl rfl rfl hrun25
    refine ⟨f29, st29, by simpa [asmReadPubQuad] using hpc29,
      ⟨v0, v1, v2, v3, rfl, hr1_29, ?_, ?_, ?_, ?_, ?_⟩, hrun29⟩
    · rw [hmem29, hmem25, hmem21, hmem17]
      simp [beq_false_of_ne (by omega : dst ≠ dst + 3), beq_false_of_ne (by omega : dst ≠ dst + 2),
        beq_false_of_ne (by omega : dst ≠ dst + 1), GoldilocksExt5.embed, ext5GetLimb, ePack]
    · rw [hmem29, hmem25, hmem21]
      simp [beq_false_of_ne (by omega : dst + 1 ≠ dst + 3), beq_false_of_ne (by omega : dst + 1 ≠ dst + 2),
        GoldilocksExt5.embed, ext5GetLimb, ePack]
    · rw [hmem29, hmem25]
      simp [beq_false_of_ne (by omega : dst + 2 ≠ dst + 3), GoldilocksExt5.embed, ext5GetLimb, ePack]
    · rw [hmem29]
      simp [GoldilocksExt5.embed, ext5GetLimb, ePack]
    · intro a ha500 ha0 ha1 ha2 ha3
      rw [hmem29, hmem25, hmem21, hmem17]
      simp [beq_false_of_ne ha3, beq_false_of_ne ha2, beq_false_of_ne ha1, beq_false_of_ne ha0,
        st13, mem0]
      exact fun h => absurd h ha500

/-- Helper: `asmReadPubDigest ioBase ramBase` reads `4` consecutive `TAG_PUB_IO` slots for a
`Digest64` `d` into RAM `[ramBase .. ramBase + 15]`! -/
theorem exec_asmReadPubDigest {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {pc0 ioBase ramBase : Nat} {d : Digest64}
    (hcode : CodeAt prog pc0 (asmReadPubDigest ioBase ramBase))
    (hmemSz : 500 < memSize) (hram : ramBase + 15 < 500)
    (hio : ioBase + 3 < Goldilocks.order)
    (hpub : ∀ k < 4, pubIo (ioBase + k) = some (digest64PairLimbs d k)) :
    ExecLeads prog pubIo memSize tape pc0 (pc0 + (asmReadPubDigest ioBase ramBase).length)
      (fun _ => True)
      (fun st0 st1 =>
        st1.r1 = 0 ∧
        (∀ w < 8,
          (st1.mem (ramBase + 2 * w)).c0 = Goldilocks.ofNat ((digest64Words d)[w]!.toNat % 2 ^ 32) ∧
          (st1.mem (ramBase + 2 * w + 1)).c0 = Goldilocks.ofNat ((digest64Words d)[w]!.toNat / 2 ^ 32)) ∧
        (∀ a, a ≠ 500 → (a < ramBase ∨ ramBase + 16 ≤ a) → st1.mem a = st0.mem a)) := by
  have hunroll : asmReadPubDigest ioBase ramBase =
      asmReadPubQuad (ioBase + 0) (ramBase + 0) ++
      asmReadPubQuad (ioBase + 1) (ramBase + 4) ++
      asmReadPubQuad (ioBase + 2) (ramBase + 8) ++
      asmReadPubQuad (ioBase + 3) (ramBase + 12) := by
    simp [asmReadPubDigest, List.range_succ]
  rw [hunroll] at hcode ⊢
  have hc0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hcode))
  have hc1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hcode))
  have hc2 := codeAt_append_right (codeAt_append_left hcode)
  have hc3 := codeAt_append_right hcode
  intro fuel st0 hpc0 _ hrun0
  obtain ⟨f1, st1, hpc1, ⟨a0, b0, c0, d0, hp0, _, hm00, hm01, hm02, hm03, hpres0⟩, hrun1⟩ :=
    exec_asmReadPubQuad hc0 hmemSz (by omega) (by omega) (by omega) fuel st0 hpc0 trivial hrun0
  obtain ⟨f2, st2, hpc2, ⟨a1, b1, c1, d1, hp1, _, hm10, hm11, hm12, hm13, hpres1⟩, hrun2⟩ :=
    exec_asmReadPubQuad hc1 hmemSz (by omega) (by omega) (by omega) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hpc3, ⟨a2, b2, c2, d2, hp2, _, hm20, hm21, hm22, hm23, hpres2⟩, hrun3⟩ :=
    exec_asmReadPubQuad hc2 hmemSz (by omega) (by omega) (by omega) f2 st2 (by simpa [List.length_append, Nat.add_assoc] using hpc2) trivial hrun2
  obtain ⟨f4, st4, hpc4, ⟨a3, b3, c3, d3, hp3, hr14, hm30, hm31, hm32, hm33, hpres3⟩, hrun4⟩ :=
    exec_asmReadPubQuad hc3 hmemSz (by omega) (by omega) (by omega) f3 st3 (by simpa [List.length_append, Nat.add_assoc] using hpc3) trivial hrun3
  have heq0 : (a0, b0, c0, d0) = digest64PairLimbs d 0 := Option.some.inj (hp0.symm.trans (hpub 0 (by decide)))
  have heq1 : (a1, b1, c1, d1) = digest64PairLimbs d 1 := Option.some.inj (hp1.symm.trans (hpub 1 (by decide)))
  have heq2 : (a2, b2, c2, d2) = digest64PairLimbs d 2 := Option.some.inj (hp2.symm.trans (hpub 2 (by decide)))
  have heq3 : (a3, b3, c3, d3) = digest64PairLimbs d 3 := Option.some.inj (hp3.symm.trans (hpub 3 (by decide)))
  simp only [digest64PairLimbs, Prod.mk.injEq] at heq0 heq1 heq2 heq3
  refine ⟨f4, st4, by simpa [List.length_append, Nat.add_assoc] using hpc4, ⟨hr14, ?_, ?_⟩, hrun4⟩
  · intro w hw
    have hw_c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq0.1, heq0.2.1, digest64Words] using And.intro hm00 hm01
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq0.2.2.1, heq0.2.2.2, digest64Words] using And.intro hm02 hm03
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq1.1, heq1.2.1, digest64Words] using And.intro hm10 hm11
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq1.2.2.1, heq1.2.2.2, digest64Words] using And.intro hm12 hm13
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq2.1, heq2.2.1, digest64Words] using And.intro hm20 hm21
    · rw [hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpres3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa [heq2.2.2.1, heq2.2.2.2, digest64Words] using And.intro hm22 hm23
    · simpa [heq3.1, heq3.2.1, digest64Words] using And.intro hm30 hm31
    · simpa [heq3.2.2.1, heq3.2.2.2, digest64Words] using And.intro hm32 hm33
  · intro a ha500 haOut
    rw [hpres3 a ha500 (by omega) (by omega) (by omega) (by omega),
        hpres2 a ha500 (by omega) (by omega) (by omega) (by omega),
        hpres1 a ha500 (by omega) (by omega) (by omega) (by omega),
        hpres0 a ha500 (by omega) (by omega) (by omega) (by omega)]

end Cryptix.CertiWHIR.Exec.Hop4AirSound
