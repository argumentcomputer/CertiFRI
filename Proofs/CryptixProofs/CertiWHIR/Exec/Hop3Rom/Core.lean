import CryptixProofs.CertiWHIR.Exec.Hop3AirSound

/-!
# Compositional Micro-VM Hoare Logic & `Hop 3` RAM/Emitter Core (`CoreChipAir` v2)

Foundational Hoare-logic framework extending `Hop4AirSound.ExecLeads` / `CodeAt` for certifying
the `CoreChipAir` v2 `PROG_VERIFY_BATCH_V7` ROM (`Hop 3`, `romLen = 24872`, `memSize = 36662`):

1. **Step- and Fuel-Monotone Hoare Triples (`ExecLeadsS` / `ExecLeadsP`)** + `execLeadsS_while`.
2. **Exact Goldilocks `u32` Wrap-Around Arithmetic (`gl_sub_div_two32_eq_zero_iff`)**.
3. **Single-Instruction `ExecLeadsP` Rules for All 26 Micro-VM Opcodes (`op = 0..25`)**.
4. **Exact `ProgramBuilder`-Parity Emitters, `Hop3ProdRam` (`memSize = 36662`), & Certified Macros**.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Goldilocks Arithmetic & `u32` Wrap-Around Lemmas -/

theorem gl_toNat_lt_order (a : Goldilocks) : a.toNat < Goldilocks.order := by
  rw [gl_toNat_eq_toZMod_val]
  exact ZMod.val_lt _

theorem gl_order_val : Goldilocks.order = 18446744069414584321 := rfl

theorem gl_two32_lt_order : 2 ^ 32 < Goldilocks.order := by
  rw [gl_order_val]; omega

theorem gl_toNat_zero : Goldilocks.zero.toNat = 0 := rfl
theorem gl_toNat_one : Goldilocks.one.toNat = 1 := rfl
theorem gl_ofNat_zero : Goldilocks.ofNat 0 = Goldilocks.zero := rfl
theorem gl_ofNat_one : Goldilocks.ofNat 1 = Goldilocks.one := rfl

theorem gl_add_ofNat_eq (a b : Nat) :
    (Goldilocks.ofNat a).add (Goldilocks.ofNat b) = Goldilocks.ofNat (a + b) := by
  apply toZMod_injective
  rw [gl_toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast; rfl

theorem gl_mul_ofNat_eq (a b : Nat) :
    (Goldilocks.ofNat a).mul (Goldilocks.ofNat b) = Goldilocks.ofNat (a * b) := by
  apply toZMod_injective
  rw [gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast; rfl

theorem gl_add_toNat_of_lt {a b : Goldilocks} (h : a.toNat + b.toNat < Goldilocks.order) :
    (a.add b).toNat = a.toNat + b.toNat := by
  have h1 : a.add b = Goldilocks.ofNat (a.toNat + b.toNat) := by
    rw [← gl_add_ofNat_eq, gl_ofNat_toNat, gl_ofNat_toNat]
  rw [h1, gl_toNat_ofNat_of_lt h]

theorem gl_mul_toNat_of_lt {a b : Goldilocks} (h : a.toNat * b.toNat < Goldilocks.order) :
    (a.mul b).toNat = a.toNat * b.toNat := by
  have h1 : a.mul b = Goldilocks.ofNat (a.toNat * b.toNat) := by
    rw [← gl_mul_ofNat_eq, gl_ofNat_toNat, gl_ofNat_toNat]
  rw [h1, gl_toNat_ofNat_of_lt h]

theorem gl_sub_toNat_of_le {a b : Goldilocks} (h : b.toNat ≤ a.toNat) :
    (a.sub b).toNat = a.toNat - b.toNat := by
  have hlt : a.toNat - b.toNat < Goldilocks.order :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (gl_toNat_lt_order a)
  have heq : a.sub b = Goldilocks.ofNat (a.toNat - b.toNat) := by
    apply toZMod_injective
    rw [gl_toZMod_sub, toZMod_ofNat]
    have hnat : ((a.toNat - b.toNat : Nat) : ZMod Goldilocks.order) + (b.toNat : ZMod Goldilocks.order) =
        (a.toNat : ZMod Goldilocks.order) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel h]
    have ha : (a.toNat : ZMod Goldilocks.order) = Goldilocks.toZMod a := by
      rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    have hb : (b.toNat : ZMod Goldilocks.order) = Goldilocks.toZMod b := by
      rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    rw [ha, hb] at hnat
    exact (eq_sub_of_add_eq hnat).symm
  rw [heq, gl_toNat_ofNat_of_lt hlt]

theorem gl_sub_toNat_of_lt {a b : Goldilocks} (h : a.toNat < b.toNat) :
    (a.sub b).toNat = Goldilocks.order + a.toNat - b.toNat := by
  have hord := gl_toNat_lt_order b
  have hlt : Goldilocks.order + a.toNat - b.toNat < Goldilocks.order := by omega
  have heq : a.sub b = Goldilocks.ofNat (Goldilocks.order + a.toNat - b.toNat) := by
    apply toZMod_injective
    rw [gl_toZMod_sub, toZMod_ofNat]
    have hnat : ((Goldilocks.order + a.toNat - b.toNat : Nat) : ZMod Goldilocks.order) +
        (b.toNat : ZMod Goldilocks.order) =
        ((Goldilocks.order + a.toNat : Nat) : ZMod Goldilocks.order) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.cast_add, ZMod.natCast_self, zero_add] at hnat
    have ha : (a.toNat : ZMod Goldilocks.order) = Goldilocks.toZMod a := by
      rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    have hb : (b.toNat : ZMod Goldilocks.order) = Goldilocks.toZMod b := by
      rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    rw [ha, hb] at hnat
    exact (eq_sub_of_add_eq hnat).symm
  rw [heq, gl_toNat_ofNat_of_lt hlt]

/-- **Core Goldilocks `u32` Comparison Theorem:**
For canonical `u32` Goldilocks elements `a, b` (`< 2^32`), `(a.sub b).toNat / 2^32 = 0` holds
if and only if `b.toNat ≤ a.toNat`. -/
theorem gl_sub_div_two32_eq_zero_iff {a b : Goldilocks}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a.sub b).toNat / 2 ^ 32 = 0 ↔ b.toNat ≤ a.toNat := by
  constructor
  · intro hdiv
    by_contra hlt
    have hlt' : a.toNat < b.toNat := Nat.lt_of_not_ge hlt
    rw [gl_sub_toNat_of_lt hlt', gl_order_val] at hdiv
    omega
  · intro hle
    rw [gl_sub_toNat_of_le hle]
    omega

theorem gl_toNat_div_two32_eq_zero_iff (a : Goldilocks) :
    a.toNat / 2 ^ 32 = 0 ↔ a.toNat < 2 ^ 32 := by
  omega

theorem gl_zero_add (a : Goldilocks) : Goldilocks.zero.add a = a :=
  toZMod_injective (by simp [gl_toZMod_add, gl_toZMod_zero])

theorem gl_add_zero (a : Goldilocks) : a.add Goldilocks.zero = a :=
  toZMod_injective (by simp [gl_toZMod_add, gl_toZMod_zero])

theorem gl_one_mul (a : Goldilocks) : Goldilocks.one.mul a = a :=
  toZMod_injective (by simp [gl_toZMod_mul, gl_toZMod_one])

theorem gl_zero_mul (a : Goldilocks) : Goldilocks.zero.mul a = Goldilocks.zero :=
  toZMod_injective (by simp [gl_toZMod_mul, gl_toZMod_zero])

theorem gl_add_neg_ofNat (a : Goldilocks) (n : Nat) :
    a.add (Goldilocks.ofNat n).neg = a.sub (Goldilocks.ofNat n) := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_neg, gl_toZMod_sub, sub_eq_add_neg]

theorem gl_eq_of_toNat_eq {a b : Goldilocks} (h : a.toNat = b.toNat) : a = b := by
  rw [← gl_ofNat_toNat a, ← gl_ofNat_toNat b, h]

theorem ext5_mul_zeroX_add (e : GoldilocksExt5) (x : Goldilocks) :
    (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add
      (GoldilocksExt5.embed x) = GoldilocksExt5.embed x := by
  apply toModel_injective
  have h0 : (⟨Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ :
      GoldilocksExt5) = GoldilocksExt5.zero := rfl
  rw [h0, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_zero, mul_zero, zero_add]

theorem ext5_mul_oneX_add (e : GoldilocksExt5) (x : Goldilocks) (he4 : e.c4 = Goldilocks.zero) :
    (e.mul ⟨Goldilocks.zero, Goldilocks.ofNat 1, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩).add
      (GoldilocksExt5.embed x) = ⟨x, e.c0, e.c1, e.c2, e.c3⟩ := by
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

theorem ext5_mul_X_of_c4_zero (e : GoldilocksExt5) (he4 : e.c4 = Goldilocks.zero) :
    e.mul ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ =
      ⟨Goldilocks.zero, e.c0, e.c1, e.c2, e.c3⟩ := by
  have h := ext5_mul_oneX_add e Goldilocks.zero he4
  have hz : GoldilocksExt5.embed Goldilocks.zero = GoldilocksExt5.zero := rfl
  rw [hz] at h
  have hadd : ∀ u : GoldilocksExt5, u.add GoldilocksExt5.zero = u := fun u =>
    toModel_injective (by simp [ext5_toModel_add, ext5_toModel_zero])
  rw [hadd] at h
  exact h

/-! ## 2. Fail-Trap & Step/Fuel-Monotone Hoare Triples (`ExecLeadsS` / `ExecLeadsP`) -/

/-- Canonical fail-trap certificate at `failPc` (`movi 0; halt_accept`, `failPc < p`). -/
structure FailTrap (prog : Array VmInstr) (failPc : Nat) : Prop where
  ins0 : prog[failPc]? = some (insMoviNat 0)
  ins1 : prog[failPc + 1]? = some { op := opHaltAccept }
  lt_order : failPc < Goldilocks.order

theorem FailTrap.never_accepts {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {failPc : Nat} (hf : FailTrap prog failPc)
    {fuel : Nat} {st : VmState} (hpc : st.pc = failPc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) : False :=
  failTrap_never_accepts hf.ins0 hf.ins1 hpc hrun

/-- Step- and fuel-monotone Hoare triple for accepting Micro-VM executions. -/
def ExecLeadsS (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (pc0 pc1 : Nat) (P : VmState → Prop) (Q : VmState → VmState → Prop) : Prop :=
  ∀ (fuel : Nat) (st : VmState),
    st.pc = pc0 → P st →
    runMicroVmFuel prog pubIo memSize tape fuel st = some true →
    ∃ (fuel' : Nat) (st' : VmState),
      fuel' ≤ fuel ∧ st.step ≤ st'.step ∧ st'.pc = pc1 ∧ Q st st' ∧
      runMicroVmFuel prog pubIo memSize tape fuel' st' = some true

/-- Strictly-progressing variant (`fuel' < fuel ∧ st.step < st'.step`). -/
def ExecLeadsP (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (pc0 pc1 : Nat) (P : VmState → Prop) (Q : VmState → VmState → Prop) : Prop :=
  ∀ (fuel : Nat) (st : VmState),
    st.pc = pc0 → P st →
    runMicroVmFuel prog pubIo memSize tape fuel st = some true →
    ∃ (fuel' : Nat) (st' : VmState),
      fuel' < fuel ∧ st.step < st'.step ∧ st'.pc = pc1 ∧ Q st st' ∧
      runMicroVmFuel prog pubIo memSize tape fuel' st' = some true

section HoareRules

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

theorem ExecLeadsP.toS {pc0 pc1 : Nat} {P : VmState → Prop} {Q : VmState → VmState → Prop}
    (h : ExecLeadsP prog pubIo memSize tape pc0 pc1 P Q) :
    ExecLeadsS prog pubIo memSize tape pc0 pc1 P Q := by
  intro fuel st hpc hP hrun
  obtain ⟨f', st', hfl, hst, hpc', hQ, hrun'⟩ := h fuel st hpc hP hrun
  exact ⟨f', st', Nat.le_of_lt hfl, Nat.le_of_lt hst, hpc', hQ, hrun'⟩

theorem ExecLeadsS.toExecLeads {pc0 pc1 : Nat} {P : VmState → Prop} {Q : VmState → VmState → Prop}
    (h : ExecLeadsS prog pubIo memSize tape pc0 pc1 P Q) :
    ExecLeads prog pubIo memSize tape pc0 pc1 P Q := by
  intro fuel st hpc hP hrun
  obtain ⟨f', st', _, _, hpc', hQ, hrun'⟩ := h fuel st hpc hP hrun
  exact ⟨f', st', hpc', hQ, hrun'⟩

theorem execLeadsS_refl {pc : Nat} {P : VmState → Prop} :
    ExecLeadsS prog pubIo memSize tape pc pc P (fun st0 st1 => st1 = st0) := by
  intro fuel st hpc _ hrun
  exact ⟨fuel, st, Nat.le_refl _, Nat.le_refl _, hpc, rfl, hrun⟩

theorem execLeadsS_trans {pc0 pc1 pc2 : Nat} {P0 P1 : VmState → Prop}
    {Q0 Q1 Q2 : VmState → VmState → Prop}
    (h1 : ExecLeadsS prog pubIo memSize tape pc0 pc1 P0 Q0)
    (hP1 : ∀ st0 st1, P0 st0 → Q0 st0 st1 → P1 st1)
    (h2 : ExecLeadsS prog pubIo memSize tape pc1 pc2 P1 Q1)
    (hQ2 : ∀ st0 st1 st2, P0 st0 → Q0 st0 st1 → Q1 st1 st2 → Q2 st0 st2) :
    ExecLeadsS prog pubIo memSize tape pc0 pc2 P0 Q2 := by
  intro fuel st0 hpc0 hP0 hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hQ0, hrun1⟩ := h1 fuel st0 hpc0 hP0 hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hQ1, hrun2⟩ :=
    h2 f1 st1 hpc1 (hP1 st0 st1 hP0 hQ0) hrun1
  exact ⟨f2, st2, Nat.le_trans hf2 hf1, Nat.le_trans hs1 hs2, hpc2,
    hQ2 st0 st1 st2 hP0 hQ0 hQ1, hrun2⟩

theorem execLeadsP_trans_S {pc0 pc1 pc2 : Nat} {P0 P1 : VmState → Prop}
    {Q0 Q1 Q2 : VmState → VmState → Prop}
    (h1 : ExecLeadsP prog pubIo memSize tape pc0 pc1 P0 Q0)
    (hP1 : ∀ st0 st1, P0 st0 → Q0 st0 st1 → P1 st1)
    (h2 : ExecLeadsS prog pubIo memSize tape pc1 pc2 P1 Q1)
    (hQ2 : ∀ st0 st1 st2, P0 st0 → Q0 st0 st1 → Q1 st1 st2 → Q2 st0 st2) :
    ExecLeadsP prog pubIo memSize tape pc0 pc2 P0 Q2 := by
  intro fuel st0 hpc0 hP0 hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hQ0, hrun1⟩ := h1 fuel st0 hpc0 hP0 hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hQ1, hrun2⟩ :=
    h2 f1 st1 hpc1 (hP1 st0 st1 hP0 hQ0) hrun1
  exact ⟨f2, st2, Nat.lt_of_le_of_lt hf2 hf1, Nat.lt_of_lt_of_le hs1 hs2, hpc2,
    hQ2 st0 st1 st2 hP0 hQ0 hQ1, hrun2⟩

theorem execLeadsS_trans_P {pc0 pc1 pc2 : Nat} {P0 P1 : VmState → Prop}
    {Q0 Q1 Q2 : VmState → VmState → Prop}
    (h1 : ExecLeadsS prog pubIo memSize tape pc0 pc1 P0 Q0)
    (hP1 : ∀ st0 st1, P0 st0 → Q0 st0 st1 → P1 st1)
    (h2 : ExecLeadsP prog pubIo memSize tape pc1 pc2 P1 Q1)
    (hQ2 : ∀ st0 st1 st2, P0 st0 → Q0 st0 st1 → Q1 st1 st2 → Q2 st0 st2) :
    ExecLeadsP prog pubIo memSize tape pc0 pc2 P0 Q2 := by
  intro fuel st0 hpc0 hP0 hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hQ0, hrun1⟩ := h1 fuel st0 hpc0 hP0 hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hQ1, hrun2⟩ :=
    h2 f1 st1 hpc1 (hP1 st0 st1 hP0 hQ0) hrun1
  exact ⟨f2, st2, Nat.lt_of_lt_of_le hf2 hf1, Nat.lt_of_le_of_lt hs1 hs2, hpc2,
    hQ2 st0 st1 st2 hP0 hQ0 hQ1, hrun2⟩

theorem execLeadsS_conseq {pc0 pc1 : Nat} {P P' : VmState → Prop}
    {Q Q' : VmState → VmState → Prop}
    (h : ExecLeadsS prog pubIo memSize tape pc0 pc1 P Q)
    (hP : ∀ st, P' st → P st)
    (hQ : ∀ st0 st1, P' st0 → Q st0 st1 → Q' st0 st1) :
    ExecLeadsS prog pubIo memSize tape pc0 pc1 P' Q' := by
  intro fuel st0 hpc0 hP' hrun0
  obtain ⟨f1, st1, hf, hs, hpc1, hq, hrun1⟩ := h fuel st0 hpc0 (hP st0 hP') hrun0
  exact ⟨f1, st1, hf, hs, hpc1, hQ st0 st1 hP' hq, hrun1⟩

theorem execLeadsP_conseq {pc0 pc1 : Nat} {P P' : VmState → Prop}
    {Q Q' : VmState → VmState → Prop}
    (h : ExecLeadsP prog pubIo memSize tape pc0 pc1 P Q)
    (hP : ∀ st, P' st → P st)
    (hQ : ∀ st0 st1, P' st0 → Q st0 st1 → Q' st0 st1) :
    ExecLeadsP prog pubIo memSize tape pc0 pc1 P' Q' := by
  intro fuel st0 hpc0 hP' hrun0
  obtain ⟨f1, st1, hf, hs, hpc1, hq, hrun1⟩ := h fuel st0 hpc0 (hP st0 hP') hrun0
  exact ⟨f1, st1, hf, hs, hpc1, hQ st0 st1 hP' hq, hrun1⟩

/-- **General Bounded `while`-Loop Rule (`execLeadsS_while`).** -/
theorem execLeadsS_while {pcLoop pcExit : Nat}
    (Inv : VmState → Prop) (R : VmState → VmState → Prop)
    (hStep : ∀ (fuel : Nat) (st : VmState),
      st.pc = pcLoop → Inv st →
      runMicroVmFuel prog pubIo memSize tape fuel st = some true →
      (∃ (f' : Nat) (st' : VmState),
        f' ≤ fuel ∧ st.step ≤ st'.step ∧ st'.pc = pcExit ∧ R st st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ (f' : Nat) (st' : VmState),
        f' < fuel ∧ st.step < st'.step ∧ st'.pc = pcLoop ∧ Inv st' ∧
        (∀ stEnd, R st' stEnd → R st stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true)) :
    ExecLeadsS prog pubIo memSize tape pcLoop pcExit Inv R := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro st hpc hInv hrun
    rcases hStep fuel st hpc hInv hrun with hExit | hBack
    · exact hExit
    · obtain ⟨f1, st1, hf1, hs1, hpc1, hInv1, hLift, hrun1⟩ := hBack
      obtain ⟨f2, st2, hf2, hs2, hpc2, hR12, hrun2⟩ := ih f1 hf1 st1 hpc1 hInv1 hrun1
      exact ⟨f2, st2, Nat.le_trans hf2 (Nat.le_of_lt hf1),
        Nat.le_trans (Nat.le_of_lt hs1) hs2, hpc2, hLift st2 hR12, hrun2⟩

end HoareRules

/-- `CodeAt` decomposition helpers. -/
theorem codeAt_head {prog : Array VmInstr} {base : Nat} {ins : VmInstr} {rest : List VmInstr}
    (h : CodeAt prog base (ins :: rest)) : prog[base]? = some ins := by
  have h0 := h 0 (by simp)
  simpa only [Nat.add_zero, List.getElem_cons_zero] using h0

theorem codeAt_tail {prog : Array VmInstr} {base : Nat} {ins : VmInstr} {rest : List VmInstr}
    (h : CodeAt prog base (ins :: rest)) : CodeAt prog (base + 1) rest := by
  intro k hk
  have h1 := h (k + 1) (by simp; omega)
  have hass : base + (k + 1) = base + 1 + k := by omega
  rw [hass] at h1
  simpa only [List.getElem_cons_succ] using h1

theorem codeAt_singleton_iff {prog : Array VmInstr} {base : Nat} {ins : VmInstr} :
    CodeAt prog base [ins] ↔ prog[base]? = some ins := by
  constructor
  · intro h; exact codeAt_head h
  · intro h k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa using h

theorem codeAt_nil {prog : Array VmInstr} {base : Nat} : CodeAt prog base [] := by
  intro k hk; simp at hk

theorem codeAt_concat_three {prog : Array VmInstr} {base : Nat} {a b c : List VmInstr}
    (h : CodeAt prog base (a ++ b ++ c)) :
    CodeAt prog base a ∧ CodeAt prog (base + a.length) b ∧
    CodeAt prog (base + a.length + b.length) c := by
  have hab := codeAt_append_left h
  have hc := codeAt_append_right h
  simp only [List.length_append, ← Nat.add_assoc] at hc
  exact ⟨codeAt_append_left hab, codeAt_append_right hab, hc⟩

/-- Memory update function matching `vmStep`'s `OP_STORE_MEM`. -/
@[inline] def memWrite (mem : Nat → GoldilocksExt5) (addr : Nat) (v : GoldilocksExt5) :
    Nat → GoldilocksExt5 :=
  fun a => if a == addr then v else mem a

theorem memWrite_same (mem : Nat → GoldilocksExt5) (addr : Nat) (v : GoldilocksExt5) :
    memWrite mem addr v addr = v := by
  simp [memWrite]

theorem memWrite_ne {mem : Nat → GoldilocksExt5} {addr a : Nat} {v : GoldilocksExt5}
    (h : a ≠ addr) : memWrite mem addr v a = mem a := by
  simp [memWrite, beq_false_of_ne h]

/-- Framing predicate: `mem1` agrees with `mem0` on every address satisfying `S`. -/
def MemAgreeOn (S : Nat → Prop) (mem0 mem1 : Nat → GoldilocksExt5) : Prop :=
  ∀ a, S a → mem1 a = mem0 a

theorem memAgreeOn_refl {S : Nat → Prop} {mem : Nat → GoldilocksExt5} :
    MemAgreeOn S mem mem := fun _ _ => rfl

theorem memAgreeOn_trans {S : Nat → Prop} {m0 m1 m2 : Nat → GoldilocksExt5}
    (h1 : MemAgreeOn S m0 m1) (h2 : MemAgreeOn S m1 m2) : MemAgreeOn S m0 m2 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem memAgreeOn_mono {S T : Nat → Prop} {m0 m1 : Nat → GoldilocksExt5}
    (hST : ∀ a, T a → S a) (h : MemAgreeOn S m0 m1) : MemAgreeOn T m0 m1 :=
  fun a ha => h a (hST a ha)

theorem memAgreeOn_write {S : Nat → Prop} {mem : Nat → GoldilocksExt5} {addr : Nat}
    {v : GoldilocksExt5} (h : ¬ S addr) : MemAgreeOn S mem (memWrite mem addr v) := by
  intro a ha
  exact memWrite_ne (fun heq => h (heq ▸ ha))

/-! ## 3. Single-Instruction `ExecLeadsP` Rules for All 26 Micro-VM Opcodes -/

def insAddi (imm : Nat) : VmInstr := { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := Goldilocks.ofNat imm }
def insSubi (imm : Nat) : VmInstr := { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat imm).neg }
def insAddR (rs : Nat) : VmInstr := { op := opAddLin, a0 := rs, a1 := 1, a2 := 1, imm := Goldilocks.zero }
def insSubR (rs : Nat) : VmInstr := { op := opSub, a0 := rs, a1 := 0, a2 := 0, imm := Goldilocks.zero }
def insMulR (rs : Nat) : VmInstr := { op := opMul, a0 := rs, a1 := 0, a2 := 0, imm := Goldilocks.zero }
def insScaleR0 (factor imm : Nat) : VmInstr := { op := opAddLin, a0 := 0, a1 := factor, a2 := 0, imm := Goldilocks.ofNat imm }
def insBeq (rs target : Nat) : VmInstr := { op := opBeq, a0 := rs, a1 := 0, a2 := 0, imm := Goldilocks.ofNat target }
def insBne (rs target : Nat) : VmInstr := { op := opBne, a0 := rs, a1 := 0, a2 := 0, imm := Goldilocks.ofNat target }
def insJmp (target : Nat) : VmInstr := { op := opJmpJalJr, a0 := 0, a1 := 0, a2 := 0, imm := Goldilocks.ofNat target }
def insJal (target : Nat) : VmInstr := { op := opJmpJalJr, a0 := 0, a1 := 1, a2 := 0, imm := Goldilocks.ofNat target }
def insRet : VmInstr := { op := opJmpJalJr, a0 := 0, a1 := 0, a2 := 1, imm := Goldilocks.zero }
def insReadWitScalar : VmInstr := { op := opReadWitScalar }
def insReadWitExt5 : VmInstr := { op := opReadWitExt5 }
def insHaltAccept : VmInstr := { op := opHaltAccept }
def insLoadMem (off : Nat) : VmInstr := { op := opLoadMem, imm := Goldilocks.ofNat off }
def insStoreMem (off : Nat) : VmInstr := { op := opStoreMem, imm := Goldilocks.ofNat off }
def insExt5MulMem (off : Nat) : VmInstr := { op := opExt5MulMem, imm := Goldilocks.ofNat off }
def insExt5AddMem (off : Nat) : VmInstr := { op := opExt5AddMem, imm := Goldilocks.ofNat off }
def insExt5SubMem (off : Nat) : VmInstr := { op := opExt5SubMem, imm := Goldilocks.ofNat off }
def insExt5MulR0 : VmInstr := { op := opExt5MulR0 }
def insExt5FromR0 : VmInstr := { op := opExt5MulXAddR0, a0 := 0, a1 := 0 }
def insExt5MulXAddR0 : VmInstr := { op := opExt5MulXAddR0, a0 := 0, a1 := 1 }
def insExt5GetLimb (limb : Nat) : VmInstr := { op := opExt5GetLimb, a0 := limb }
def insReadPubIo (off : Nat) : VmInstr := { op := opReadPubIo, imm := Goldilocks.ofNat off }
def insB2CompressInit (isFirst : Bool) : VmInstr :=
  { op := opB2CompressInit, a1 := if isFirst then 1 else 0 }
def insB2MerkleNode (isV7 : Bool) : VmInstr :=
  { op := opB2MerkleNode, a1 := if isV7 then 1 else 0 }
def insB2FeedValPair : VmInstr := { op := opB2FeedValPair }
def insB2FeedU32Pair : VmInstr := { op := opB2FeedU32Pair }
def insB2FeedState : VmInstr := { op := opB2FeedState }
def insB2ReadOutLane (lane : Nat) : VmInstr := { op := opB2ReadOutLane, a1 := lane }
def insSplitU64 (mode : Nat) : VmInstr := { op := opSplitU64, a1 := mode }

private theorem addLin_movi (r0 rs v : Goldilocks) :
    ((Goldilocks.ofNat 0).mul r0).add (((Goldilocks.ofNat 0).mul rs).add v) = v := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, Nat.cast_zero]; ring

private theorem addLin_movToR0 (r0 rs : Goldilocks) :
    ((Goldilocks.ofNat 0).mul r0).add (((Goldilocks.ofNat 1).mul rs).add Goldilocks.zero) = rs := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, gl_toZMod_zero, Nat.cast_zero, Nat.cast_one]; ring

private theorem addLin_addi (r0 rs v : Goldilocks) :
    ((Goldilocks.ofNat 1).mul r0).add (((Goldilocks.ofNat 0).mul rs).add v) = r0.add v := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, Nat.cast_zero, Nat.cast_one]; ring

private theorem addLin_subi (r0 rs : Goldilocks) (imm : Nat) :
    ((Goldilocks.ofNat 1).mul r0).add (((Goldilocks.ofNat 0).mul rs).add (Goldilocks.ofNat imm).neg) =
      r0.sub (Goldilocks.ofNat imm) := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, gl_toZMod_neg, gl_toZMod_sub, toZMod_ofNat,
    Nat.cast_zero, Nat.cast_one]; ring

private theorem addLin_addR (r0 rs : Goldilocks) :
    ((Goldilocks.ofNat 1).mul r0).add (((Goldilocks.ofNat 1).mul rs).add Goldilocks.zero) = r0.add rs := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, gl_toZMod_zero, Nat.cast_one]; ring

private theorem addLin_scale (factor : Nat) (r0 rs v : Goldilocks) :
    ((Goldilocks.ofNat factor).mul r0).add (((Goldilocks.ofNat 0).mul rs).add v) =
      ((Goldilocks.ofNat factor).mul r0).add v := by
  apply toZMod_injective
  simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, Nat.cast_zero]; ring

private theorem not_ge_0_4 : ¬ (0 ≥ 4) := by decide
private theorem not_ge_0_5 : ¬ (0 ≥ 5) := by decide
private theorem not_ge_0_2 : ¬ (0 ≥ 2) := by decide
private theorem not_ge_1_2 : ¬ (1 ≥ 2) := by decide

section SingleInstr

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

theorem execP_single {pc pc' : Nat} {ins : VmInstr}
    {P : VmState → Prop} {f : VmState → VmState}
    (hget : prog[pc]? = some ins)
    (hvm : ∀ st, st.pc = pc → st.step < 2 ^ 24 → P st →
      vmStep pubIo memSize tape ins st = some (Sum.inr (f st)) ∧
      (f st).pc = pc' ∧ (f st).step = st.step + 1) :
    ExecLeadsP prog pubIo memSize tape pc pc' P (fun st0 st1 => st1 = f st0) := by
  intro fuel st hpc hP hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  obtain ⟨hstep, hpc', hinc⟩ := hvm st hpc hst hP
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · rw [hstep] at hh; simp at hh
  · rw [hstep] at hv; cases Option.some.inj hv
    exact ⟨f', f st, by omega, by omega, hpc', rfl, hrun'⟩

theorem exec_movi {pc : Nat} (v : Goldilocks)
    (hget : prog[pc]? = some (insMovi v)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with step := st0.step + 1, pc := pc + 1, r0 := v }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insMovi, opAddLin, not_ge_0_4,
      addLin_movi, hpc, and_self]

theorem exec_moviNat {pc : Nat} (n : Nat)
    (hget : prog[pc]? = some (insMoviNat n)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with step := st0.step + 1, pc := pc + 1, r0 := Goldilocks.ofNat n }) :=
  exec_movi (Goldilocks.ofNat n) hget

theorem exec_movToR0 {pc : Nat} (src : Nat) (hsrc : src < 4)
    (hget : prog[pc]? = some (insMovToR0 src)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with step := st0.step + 1, pc := pc + 1, r0 := st0.getReg src }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insMovToR0, opAddLin,
      Nat.not_le.mpr hsrc, addLin_movToR0, hpc, and_self]

theorem exec_movFromR0 {pc : Nat} (dst : Nat) (hdst : dst < 4)
    (hget : prog[pc]? = some (insMovFromR0 dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = ({ st0 with step := st0.step + 1, pc := pc + 1 }.setReg dst st0.r0)) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insMovFromR0, opMovFromR0,
      Nat.not_le.mpr hdst, hpc]
    cases dst with
    | zero => simp [VmState.setReg]
    | succ d =>
      cases d with
      | zero => simp [VmState.setReg]
      | succ d =>
        cases d with
        | zero => simp [VmState.setReg]
        | succ d => simp [VmState.setReg]

theorem exec_addi {pc : Nat} (imm : Nat)
    (hget : prog[pc]? = some (insAddi imm)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := st0.r0.add (Goldilocks.ofNat imm) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insAddi, opAddLin, not_ge_0_4,
      addLin_addi, hpc, and_self]

theorem exec_subi {pc : Nat} (imm : Nat)
    (hget : prog[pc]? = some (insSubi imm)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := st0.r0.sub (Goldilocks.ofNat imm) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insSubi, opAddLin, not_ge_0_4,
      addLin_subi, hpc, and_self]

theorem exec_addR {pc : Nat} (rs : Nat) (hrs : rs < 4)
    (hget : prog[pc]? = some (insAddR rs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := st0.r0.add (st0.getReg rs) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insAddR, opAddLin,
      Nat.not_le.mpr hrs, addLin_addR, hpc, and_self]

theorem exec_subR {pc : Nat} (rs : Nat) (hrs : rs < 4)
    (hget : prog[pc]? = some (insSubR rs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := st0.r0.sub (st0.getReg rs) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insSubR, opSub,
      Nat.not_le.mpr hrs, gl_add_zero, hpc, and_self]

theorem exec_mulR {pc : Nat} (rs : Nat) (hrs : rs < 4)
    (hget : prog[pc]? = some (insMulR rs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := st0.r0.mul (st0.getReg rs) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insMulR, opMul,
      Nat.not_le.mpr hrs, gl_add_zero, hpc, and_self]

theorem exec_scaleR0 {pc : Nat} (factor imm : Nat)
    (hget : prog[pc]? = some (insScaleR0 factor imm)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1,
        r0 := ((Goldilocks.ofNat factor).mul st0.r0).add (Goldilocks.ofNat imm) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insScaleR0, opAddLin, not_ge_0_4,
      addLin_scale, hpc, and_self]

theorem exec_jmp {pc target : Nat}
    (ht : target < Goldilocks.order)
    (hget : prog[pc]? = some (insJmp target)) :
    ExecLeadsP prog pubIo memSize tape pc target (fun _ => True)
      (fun st0 st1 => st1 = { st0 with step := st0.step + 1, pc := target }) :=
  execP_single hget fun st _ hst _ => by
    have h01 : (0 == 1) = false := rfl
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insJmp, opJmpJalJr, not_ge_0_4, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true, h01, gl_toNat_ofNat_of_lt ht, and_self]

theorem exec_jal {pc target : Nat}
    (ht : target < Goldilocks.order)
    (hget : prog[pc]? = some (insJal target)) :
    ExecLeadsP prog pubIo memSize tape pc target (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := target, r3 := Goldilocks.ofNat (pc + 1) }) :=
  execP_single hget fun st hpc hst _ => by
    have h01 : (0 == 1) = false := rfl
    have h11 : (1 == 1) = true := rfl
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insJal, opJmpJalJr, not_ge_0_4, not_ge_1_2,
      not_ge_0_2, decide_false, Bool.false_or, Bool.false_eq_true, h01, h11,
      gl_toNat_ofNat_of_lt ht, hpc, and_self]

theorem exec_ret {pc retPc : Nat}
    (hret : retPc < Goldilocks.order)
    (hget : prog[pc]? = some insRet) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc)
      (fun st0 st1 => st1 = { st0 with step := st0.step + 1, pc := retPc }) :=
  execP_single hget fun st _ hst hr3 => by
    have h01 : (0 == 1) = false := rfl
    have h11 : (1 == 1) = true := rfl
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insRet, opJmpJalJr, not_ge_0_4, not_ge_0_2,
      not_ge_1_2, decide_false, Bool.false_or, Bool.false_eq_true, h11, h01,
      hr3, gl_toNat_ofNat_of_lt hret, and_self]

theorem exec_beq_split {pc rs target : Nat}
    (hrs : rs < 4) (ht : target < Goldilocks.order)
    (hget : prog[pc]? = some (insBeq rs target))
    {fuel : Nat} {st : VmState} (hpc : st.pc = pc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) :
    ∃ (f' : Nat) (st' : VmState),
      f' < fuel ∧ st.step < st'.step ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
      ((st.r0 = st.getReg rs ∧ st' = { st with step := st.step + 1, pc := target }) ∨
       (st.r0 ≠ st.getReg rs ∧ st' = { st with step := st.step + 1, pc := pc + 1 })) := by
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp [vmStep, insBeq, opBeq, Nat.not_le.mpr hrs] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insBeq, opBeq,
      Nat.not_le.mpr hrs, Option.some.injEq, Sum.inr.injEq] at hv
    by_cases heq : st.r0 == st.getReg rs
    · simp only [heq, ↓reduceIte, gl_toNat_ofNat_of_lt ht] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, hrun', Or.inl ⟨beq_iff_eq.mp heq, rfl⟩⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, hrun',
        Or.inr ⟨by intro h; exact heq (beq_iff_eq.mpr h), rfl⟩⟩

theorem exec_bne_split {pc rs target : Nat}
    (hrs : rs < 4) (ht : target < Goldilocks.order)
    (hget : prog[pc]? = some (insBne rs target))
    {fuel : Nat} {st : VmState} (hpc : st.pc = pc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) :
    ∃ (f' : Nat) (st' : VmState),
      f' < fuel ∧ st.step < st'.step ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
      ((st.r0 ≠ st.getReg rs ∧ st' = { st with step := st.step + 1, pc := target }) ∨
       (st.r0 = st.getReg rs ∧ st' = { st with step := st.step + 1, pc := pc + 1 })) := by
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp [vmStep, insBne, opBne, Nat.not_le.mpr hrs] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insBne, opBne,
      Nat.not_le.mpr hrs, Option.some.injEq, Sum.inr.injEq] at hv
    by_cases hne : st.r0 != st.getReg rs
    · simp only [hne, ↓reduceIte, gl_toNat_ofNat_of_lt ht] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, hrun', Or.inl ⟨bne_iff_ne.mp hne, rfl⟩⟩
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, hrun',
        Or.inr ⟨by simpa [bne_iff_ne] using hne, rfl⟩⟩

theorem exec_bne_fail {pc rs failPc : Nat}
    (hrs : rs < 4) (hf : FailTrap prog failPc)
    (hget : prog[pc]? = some (insBne rs failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st0.r0 = st0.getReg rs ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨f', st', hfl, hst, hrun', hcase⟩ := exec_bne_split hrs hf.lt_order hget hpc hrun
  rcases hcase with ⟨_, hst'⟩ | ⟨heq, hst'⟩
  · exact False.elim (hf.never_accepts (by rw [hst']) hrun')
  · exact ⟨f', st', hfl, hst, by rw [hst'], ⟨heq, hst'⟩, hrun'⟩

theorem exec_beq_fail {pc rs failPc : Nat}
    (hrs : rs < 4) (hf : FailTrap prog failPc)
    (hget : prog[pc]? = some (insBeq rs failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st0.r0 ≠ st0.getReg rs ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨f', st', hfl, hst, hrun', hcase⟩ := exec_beq_split hrs hf.lt_order hget hpc hrun
  rcases hcase with ⟨_, hst'⟩ | ⟨hne, hst'⟩
  · exact False.elim (hf.never_accepts (by rw [hst']) hrun')
  · exact ⟨f', st', hfl, hst, by rw [hst'], ⟨hne, hst'⟩, hrun'⟩

theorem exec_readWitScalar {pc : Nat}
    (hget : prog[pc]? = some insReadWitScalar) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := tape.witScalar st0.step }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insReadWitScalar, opReadWitScalar,
      not_ge_0_4, hpc, and_self]

theorem exec_readWitExt5 {pc : Nat}
    (hget : prog[pc]? = some insReadWitExt5) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, e := tape.witExt5 st0.step }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insReadWitExt5, opReadWitExt5,
      not_ge_0_4, hpc, and_self]

theorem exec_haltAccept {pc fuel : Nat} {st : VmState}
    (hget : prog[pc]? = some insHaltAccept)
    (hpc : st.pc = pc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st = some true) :
    st.r0 = Goldilocks.one := by
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨_, _, _, hv, _⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insHaltAccept, opHaltAccept,
      not_ge_0_4, Option.some.injEq, Sum.inl.injEq, beq_iff_eq] at hh
    exact hh
  · simp [vmStep, insHaltAccept, opHaltAccept] at hv

theorem exec_loadMem {pc off : Nat}
    (hget : prog[pc]? = some (insLoadMem off)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let addr := (st0.r1.add (Goldilocks.ofNat off)).toNat
        addr < memSize ∧
        st1 = { st0 with
          step := st0.step + 1, pc := pc + 1,
          e := st0.mem addr, r0 := (st0.mem addr).c0 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insLoadMem, opLoadMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hh
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize <;> simp [hge] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insLoadMem, opLoadMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hv
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize
    · simp [hge] at hv
    · simp only [hge, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨Nat.lt_of_not_ge hge, rfl⟩, hrun'⟩

theorem exec_storeMem {pc off : Nat}
    (hget : prog[pc]? = some (insStoreMem off)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let addr := (st0.r1.add (Goldilocks.ofNat off)).toNat
        addr < memSize ∧
        st1 = { st0 with
          step := st0.step + 1, pc := pc + 1,
          mem := memWrite st0.mem addr st0.e }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insStoreMem, opStoreMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hh
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize <;> simp [hge] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insStoreMem, opStoreMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hv
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize
    · simp [hge] at hv
    · simp only [hge, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨Nat.lt_of_not_ge hge, rfl⟩, hrun'⟩

theorem exec_ext5MulMem {pc off : Nat}
    (hget : prog[pc]? = some (insExt5MulMem off)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let addr := (st0.r1.add (Goldilocks.ofNat off)).toNat
        addr < memSize ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1, e := st0.e.mul (st0.mem addr) }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5MulMem, opExt5MulMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hh
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize <;> simp [hge] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5MulMem, opExt5MulMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hv
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize
    · simp [hge] at hv
    · simp only [hge, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨Nat.lt_of_not_ge hge, rfl⟩, hrun'⟩

theorem exec_ext5AddMem {pc off : Nat}
    (hget : prog[pc]? = some (insExt5AddMem off)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let addr := (st0.r1.add (Goldilocks.ofNat off)).toNat
        addr < memSize ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1, e := st0.e.add (st0.mem addr) }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5AddMem, opExt5AddMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hh
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize <;> simp [hge] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5AddMem, opExt5AddMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hv
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize
    · simp [hge] at hv
    · simp only [hge, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨Nat.lt_of_not_ge hge, rfl⟩, hrun'⟩

theorem exec_ext5SubMem {pc off : Nat}
    (hget : prog[pc]? = some (insExt5SubMem off)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let addr := (st0.r1.add (Goldilocks.ofNat off)).toNat
        addr < memSize ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1, e := st0.e.sub (st0.mem addr) }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5SubMem, opExt5SubMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hh
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize <;> simp [hge] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5SubMem, opExt5SubMem, not_ge_0_5, not_ge_0_2,
      decide_false, Bool.false_or, Bool.false_eq_true] at hv
    by_cases hge : (st.r1.add (Goldilocks.ofNat off)).toNat ≥ memSize
    · simp [hge] at hv
    · simp only [hge, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨Nat.lt_of_not_ge hge, rfl⟩, hrun'⟩

theorem exec_ext5MulR0 {pc : Nat}
    (hget : prog[pc]? = some insExt5MulR0) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, e := st0.e.mul (GoldilocksExt5.embed st0.r0) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5MulR0, opExt5MulR0,
      not_ge_0_5, not_ge_0_2, decide_false, Bool.false_or, Bool.false_eq_true, hpc, and_self]

theorem exec_ext5FromR0 {pc : Nat}
    (hget : prog[pc]? = some insExt5FromR0) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, e := GoldilocksExt5.embed st0.r0 }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5FromR0, opExt5MulXAddR0,
      not_ge_0_5, not_ge_0_2, decide_false, Bool.false_or, Bool.false_eq_true,
      ext5_mul_zeroX_add, hpc, and_self]

theorem exec_ext5MulXAddR0 {pc : Nat}
    (hget : prog[pc]? = some insExt5MulXAddR0) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun st => st.e.c4 = Goldilocks.zero)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, e := ⟨st0.r0, st0.e.c0, st0.e.c1, st0.e.c2, st0.e.c3⟩ }) :=
  execP_single hget fun st hpc hst he4 => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5MulXAddR0, opExt5MulXAddR0,
      not_ge_0_5, not_ge_1_2, decide_false, Bool.false_or, Bool.false_eq_true,
      ext5_mul_oneX_add _ _ he4, hpc, and_self]

theorem exec_ext5GetLimb {pc : Nat} (limb : Nat) (hl : limb < 5)
    (hget : prog[pc]? = some (insExt5GetLimb limb)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1, r0 := ext5GetLimb st0.e limb }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insExt5GetLimb, opExt5GetLimb,
      Nat.not_le.mpr hl, not_ge_0_2, decide_false, Bool.false_or, Bool.false_eq_true, hpc, and_self]

theorem exec_readPubIo {pc off : Nat}
    (hget : prog[pc]? = some (insReadPubIo off)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        ∃ v0 v1 v2 v3,
          pubIo (st0.r1.add (Goldilocks.ofNat off)).toNat = some (v0, v1, v2, v3) ∧
          st1 = { st0 with
            step := st0.step + 1, pc := pc + 1,
            r0 := v0, r1 := v1, r2 := v2, r3 := v3 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insReadPubIo, opReadPubIo] at hh
    cases h : pubIo (st.r1.add (Goldilocks.ofNat off)).toNat <;> simp [h] at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insReadPubIo, opReadPubIo] at hv
    cases h : pubIo (st.r1.add (Goldilocks.ofNat off)).toNat with
    | none => rw [h] at hv; simp at hv
    | some quad =>
      rcases quad with ⟨v0, v1, v2, v3⟩
      simp only [h, Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨v0, v1, v2, v3, h, rfl⟩, hrun'⟩

theorem exec_b2CompressInit {pc : Nat} (isFirst : Bool)
    (hget : prog[pc]? = some (insB2CompressInit isFirst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        st0.r1.toNat < 2 ^ 32 ∧ st0.r2.toNat < 2 ∧
        (isFirst = true → st0.r3.toNat < numBlake2bDomains) ∧
        tape.b2Table st0.r0.toNat =
          Blake2b.compress
            (if isFirst then blake2bDomainH0 st0.r3.toNat else tape.b2Table st0.r3.toNat)
            (packTableBlock tape.packTable st0.r0.toNat)
            st0.r1.toNat.toUInt64 0 (st0.r2 == Goldilocks.one) ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  cases isFirst with
  | false =>
    rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
    · simp [vmStep, insB2CompressInit, opB2CompressInit] at hh
    · simp [vmStep, insB2CompressInit, opB2CompressInit] at hv
      rcases hv with ⟨_, ⟨hr1, hr2⟩, hEq, hst'⟩
      subst hst'
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, by simp [hpc],
        ⟨hr1, by omega, fun hF => absurd hF (by decide), hEq, by simp [hpc]⟩, hrun'⟩
  | true =>
    rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
    · simp [vmStep, insB2CompressInit, opB2CompressInit] at hh
    · simp [vmStep, insB2CompressInit, opB2CompressInit] at hv
      rcases hv with ⟨_, ⟨hr1, hr2⟩, hdom, hEq, hst'⟩
      subst hst'
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, by simp [hpc],
        ⟨hr1, by omega, fun _ => hdom, hEq, by simp [hpc]⟩, hrun'⟩

theorem exec_b2MerkleNode {pc : Nat} (isV7 : Bool)
    (hget : prog[pc]? = some (insB2MerkleNode isV7)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        tape.b2Table st0.r0.toNat =
          (if isV7 then Blake2bDomain.v7MerkleCompress else Blake2bDomain.whirNode).compressPair
            (tape.b2Table st0.r1.toNat) (tape.b2Table st0.r2.toNat) ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  have h00 : (0 == 0) = true := rfl
  have h10 : (1 == 0) = false := rfl
  cases isV7 with
  | false =>
    rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
    · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2MerkleNode, opB2MerkleNode,
        not_ge_0_2, h00, Bool.false_eq_true] at hh
      by_cases hEq : tape.b2Table st.r0.toNat =
        Blake2bDomain.whirNode.compressPair (tape.b2Table st.r1.toNat) (tape.b2Table st.r2.toNat) <;>
        simp [hEq] at hh
    · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2MerkleNode, opB2MerkleNode,
        not_ge_0_2, h00, Bool.false_eq_true] at hv
      by_cases hEq : tape.b2Table st.r0.toNat =
        Blake2bDomain.whirNode.compressPair (tape.b2Table st.r1.toNat) (tape.b2Table st.r2.toNat)
      · simp only [hEq, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
          Sum.inr.injEq, hpc] at hv
        subst hv
        exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨hEq, rfl⟩, hrun'⟩
      · simp [beq_false_of_ne hEq] at hv
  | true =>
    rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
    · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2MerkleNode, opB2MerkleNode,
        not_ge_1_2, h10, Bool.false_eq_true] at hh
      by_cases hEq : tape.b2Table st.r0.toNat =
        Blake2bDomain.v7MerkleCompress.compressPair (tape.b2Table st.r1.toNat) (tape.b2Table st.r2.toNat) <;>
        simp [hEq] at hh
    · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2MerkleNode, opB2MerkleNode,
        not_ge_1_2, h10, Bool.false_eq_true] at hv
      by_cases hEq : tape.b2Table st.r0.toNat =
        Blake2bDomain.v7MerkleCompress.compressPair (tape.b2Table st.r1.toNat) (tape.b2Table st.r2.toNat)
      · simp only [hEq, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
          Sum.inr.injEq, hpc] at hv
        subst hv
        exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨hEq, rfl⟩, hrun'⟩
      · simp [beq_false_of_ne hEq] at hv

theorem exec_b2FeedValPair {pc : Nat}
    (hget : prog[pc]? = some insB2FeedValPair) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        tape.packTable st0.r0.toNat = (st0.r1.toNat.toUInt64, st0.r2.toNat.toUInt64) ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2FeedValPair, opB2FeedValPair] at hh
    split at hh <;> simp at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2FeedValPair, opB2FeedValPair] at hv
    split at hv
    · rename_i hEq
      simp only [Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl, ⟨beq_iff_eq.mp hEq, rfl⟩, hrun'⟩
    · simp at hv

theorem exec_b2FeedU32Pair {pc : Nat}
    (hget : prog[pc]? = some insB2FeedU32Pair) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        st0.r0.toNat < 2 ^ 32 ∧ st0.r1.toNat < 2 ^ 32 ∧
        st0.r2.toNat < 2 ^ 32 ∧ st0.r3.toNat < 2 ^ 32 ∧
        tape.packTable st0.e.c0.toNat =
          (st0.r0.toNat.toUInt64 ||| (st0.r1.toNat.toUInt64 <<< 32),
           st0.r2.toNat.toUInt64 ||| (st0.r3.toNat.toUInt64 <<< 32)) ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2FeedU32Pair, opB2FeedU32Pair] at hh
    split at hh
    · simp at hh
    · split at hh <;> simp at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2FeedU32Pair, opB2FeedU32Pair] at hv
    split at hv
    · simp at hv
    · rename_i hg
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hg
      split at hv
      · rename_i hEq
        simp only [Option.some.injEq, Sum.inr.injEq, hpc] at hv
        subst hv
        exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl,
          ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2, beq_iff_eq.mp hEq, rfl⟩, hrun'⟩
      · simp at hv

theorem exec_b2FeedState {pc : Nat}
    (hget : prog[pc]? = some insB2FeedState) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let base := st0.r0.toNat
        let d := tape.b2Table st0.r1.toNat
        tape.packTable base = (d.w0, d.w1) ∧
        tape.packTable (base + 1) = (d.w2, d.w3) ∧
        tape.packTable (base + 2) = (d.w4, d.w5) ∧
        tape.packTable (base + 3) = (d.w6, d.w7) ∧
        st1 = { st0 with step := st0.step + 1, pc := pc + 1 }) := by
  intro fuel st hpc _ hrun
  obtain ⟨hst, hres⟩ := step_of_accept (hpc ▸ hget) hrun
  rcases hres with hh | ⟨f', st', hfeq, hv, hrun'⟩
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2FeedState, opB2FeedState] at hh
    split at hh <;> simp at hh
  · simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2FeedState, opB2FeedState] at hv
    split at hv
    · rename_i hEq
      simp only [Option.some.injEq, Sum.inr.injEq, hpc] at hv
      subst hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hEq
      exact ⟨f', _, by omega, Nat.lt_succ_self st.step, rfl,
        ⟨hEq.1.1.1, hEq.1.1.2, hEq.1.2, hEq.2, rfl⟩, hrun'⟩
    · simp at hv

theorem exec_b2ReadOutLane {pc : Nat} (lane : Nat) (hl : lane < 4)
    (hget : prog[pc]? = some (insB2ReadOutLane lane)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 =>
        let l := digest64LaneLimbs (tape.b2Table st0.r0.toNat) lane
        st1 = { st0 with
          step := st0.step + 1, pc := pc + 1,
          r0 := l.1, r1 := l.2.1, r2 := l.2.2.1, r3 := l.2.2.2 }) :=
  execP_single hget fun st hpc hst _ => by
    rcases hL : digest64LaneLimbs (tape.b2Table st.r0.toNat) lane with ⟨v0, v1, v2, v3⟩
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insB2ReadOutLane, opB2ReadOutLane,
      Nat.not_le.mpr hl, hL, hpc, and_self]

theorem exec_splitU64_u32 {pc : Nat}
    (hget : prog[pc]? = some (insSplitU64 splitModeU32)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1,
        r0 := Goldilocks.ofNat (st0.r0.toNat % 2 ^ 32),
        r1 := Goldilocks.ofNat (st0.r0.toNat / 2 ^ 32) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insSplitU64, opSplitU64, splitModeU32, hpc, and_self]

theorem exec_splitU64_byte {pc : Nat}
    (hget : prog[pc]? = some (insSplitU64 splitModeByte)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1,
        r0 := Goldilocks.ofNat (st0.r0.toNat % 256),
        r1 := Goldilocks.ofNat (st0.r0.toNat / 256) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insSplitU64, opSplitU64, splitModeByte, hpc, and_self]

theorem exec_splitU64_bit {pc : Nat}
    (hget : prog[pc]? = some (insSplitU64 splitModeBit)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 1, pc := pc + 1,
        r0 := Goldilocks.ofNat (st0.r0.toNat % 2),
        r1 := Goldilocks.ofNat (st0.r0.toNat / 2) }) :=
  execP_single hget fun st hpc hst _ => by
    simp only [vmStep, not_le.mpr hst, ↓reduceIte, insSplitU64, opSplitU64, splitModeBit, hpc, and_self]

end SingleInstr

/-! ## 4. Exact `Hop 3` RAM Layout (`MEM_SIZE = 36662`) -/

-- Standard Micro-VM RAM slots `[0..128)` matching `micro_vm.rs::ram`.
namespace Ram
def B2_NEXT_H        : Nat := 0
def SCRATCH0         : Nat := 1
def SCRATCH1         : Nat := 2
def SCRATCH2         : Nat := 3
def SCRATCH3         : Nat := 4
def SCRATCH4         : Nat := 5
def SCRATCH5         : Nat := 6
def SCRATCH6         : Nat := 7
def SCRATCH7         : Nat := 8
def SP               : Nat := 9
def CALL_STACK_BASE  : Nat := 10
def CONST_ONE        : Nat := 42
def CONST_ZERO       : Nat := 43
def CONST_INV2       : Nat := 44
def CONST_THREE      : Nat := 45
def BLK_W            : Nat := 46
def BLK_WORD_IDX     : Nat := 62
def BLK_BYTE_IN_WORD : Nat := 63
def BLK_BYTE_MUL     : Nat := 64
def BLK_TOTAL_BYTES  : Nat := 65
def BLK_IS_FIRST     : Nat := 66
def BLK_DOM_OR_HPREV : Nat := 67
def BLK_LAST_H       : Nat := 68
def BLK_CUR_LO       : Nat := 69
def BLK_CUR_HI       : Nat := 70
def BLK_TMP          : Nat := 71
def B2_S0            : Nat := 72
def B2_S1            : Nat := 73
def B2_S2            : Nat := 74
def B2_S3            : Nat := 75
def CH_ABS_DOM       : Nat := 76
def CH_SQZ_DOM       : Nat := 77
def CH_STATE_H       : Nat := 78
def CH_ROUND_ID      : Nat := 79
def CH_SQZ_CTR       : Nat := 80
def CH_OUT_POS       : Nat := 81
def CH_DIRTY         : Nat := 82
def CH_TMP0          : Nat := 83
def CH_TMP1          : Nat := 84
def CH_TMP2          : Nat := 85
def CH_WORDS         : Nat := 86
def CH_PEND_BASE     : Nat := 94
def CH_PEND_LEN      : Nat := 95
def CH_S0            : Nat := 96
def CH_S1            : Nat := 97
def CH_S2            : Nat := 98
def CH_S3            : Nat := 99
def ARG0             : Nat := 100
def ARG1             : Nat := 101
def ARG2             : Nat := 102
def ARG3             : Nat := 103
def ARG4             : Nat := 104
def ARG5             : Nat := 105
def ARG6             : Nat := 106
def ARG7             : Nat := 107
def RET0             : Nat := 108
def RET1             : Nat := 109
def STD_S0           : Nat := 110
def STD_S1           : Nat := 111
def STD_S2           : Nat := 112
def STD_S3           : Nat := 113
def STD_S4           : Nat := 114
def STD_S5           : Nat := 115
def STD_S6           : Nat := 116
def STD_S7           : Nat := 117
def APP_BASE         : Nat := 128
end Ram

-- `vm_stdlib` RAM slots `[128..224)` matching `vm_stdlib.rs::std_ram`.
namespace StdRam
def WCH_PEND_BUF  : Nat := 128
def SC_POLY       : Nat := 192
def S0            : Nat := 200
def S1            : Nat := 201
def S2            : Nat := 202
def S3            : Nat := 203
def S4            : Nat := 204
def S5            : Nat := 205
def S6            : Nat := 206
def S7            : Nat := 207
def S8            : Nat := 208
def S9            : Nat := 209
def S10           : Nat := 210
def S11           : Nat := 211
def S12           : Nat := 212
def S13           : Nat := 213
def S14           : Nat := 214
def S15           : Nat := 215
def CONST_TWO32   : Nat := 216
def CONST_MAX_U32 : Nat := 217
def APP_BASE      : Nat := 224
end StdRam

-- Circuit metadata field offsets (`circ_meta[16 * ci + CM_*]`).
namespace CmOff
def MAIN_W     : Nat := 0
def PREP_W     : Nat := 1
def PREP_H     : Nat := 2
def MAX_DEG    : Nat := 3
def LKP_GSIZE  : Nat := 4
def NODE_OFF   : Nat := 5
def NODE_LEN   : Nat := 6
def LKP_PREF   : Nat := 7
def ZERO_OFF   : Nat := 8
def ZERO_LEN   : Nat := 9
def LKP_OFF    : Nat := 10
def LKP_LEN    : Nat := 11
def PREP_IDX   : Nat := 12
def USER_MAX   : Nat := 13
def PREP_LOG_H : Nat := 14
def QD         : Nat := 15
end CmOff

-- Keep the former names as aliases to the layout checked against the ROM.
namespace CircMeta
abbrev MAIN_W := CmOff.MAIN_W
abbrev PREP_W := CmOff.PREP_W
abbrev PREP_H := CmOff.PREP_H
abbrev MAX_DEG := CmOff.MAX_DEG
abbrev LKP_GSIZE := CmOff.LKP_GSIZE
abbrev NODE_OFF := CmOff.NODE_OFF
abbrev NODE_LEN := CmOff.NODE_LEN
abbrev LKP_PREF := CmOff.LKP_PREF
abbrev ZERO_OFF := CmOff.ZERO_OFF
abbrev ZERO_LEN := CmOff.ZERO_LEN
abbrev LKP_OFF := CmOff.LKP_OFF
abbrev LKP_LEN := CmOff.LKP_LEN
abbrev PREP_IDX := CmOff.PREP_IDX
abbrev USER_MAX := CmOff.USER_MAX
abbrev PREP_LOG_H := CmOff.PREP_LOG_H
abbrev QD := CmOff.QD
end CircMeta

-- Exact production `CDHZ25` `Hop 3` RAM address map (`Hop3RamLayout::new(true)`, `memSize = 36662`).
namespace Hop3ProdRam
def maxCirc      : Nat := 32
def maxNodes     : Nat := 4096
def maxConsts    : Nat := 512
def maxZeros     : Nat := 1024
def maxLookups   : Nat := 512
def maxLkpArgs   : Nat := 2048
def maxClaims    : Nat := 128
def maxClaimVals : Nat := 512
def maxMsgs      : Nat := 64
def maxMsgVals   : Nat := 256
def maxPinned    : Nat := 2048
def maxMats      : Nat := 96
def maxClaimed   : Nat := 4096
def maxWidth     : Nat := 512
def maxOpen      : Nat := 256
def maxFinalPoly : Nat := 256
def maxQueries   : Nat := 200
def maxFriRounds : Nat := 12
def maxDagNodes  : Nat := 4096

def pubInnerVk      : Nat := 224
def v7VkDig         : Nat := 240
def pubClaimDig     : Nat := 256
def prepCommit      : Nat := 272
def s2Commit        : Nat := 288
def qCommit         : Nat := 304
def sibLimbs        : Nat := 320
def batCom          : Nat := 336
def seedBytes       : Nat := 400
def constX          : Nat := 489
def constInv7       : Nat := 490
def constNegInv2    : Nat := 491
def twoAdicRoots    : Nat := 492
def invTwoAdicRoots : Nat := 525
def invPow2         : Nat := 558
def pow2U64         : Nat := 591
def dpT0            : Nat := 624
def dpT1            : Nat := 880
def dpT2            : Nat := 1136
def dpT3            : Nat := 1392
def dpIt0           : Nat := 1648
def dpIt1           : Nat := 1904
def dpIt2           : Nat := 2160
def dpIt3           : Nat := 2416
def pLb             : Nat := 2672
def pLfp            : Nat := 2673
def pMla            : Nat := 2674
def pNq             : Nat := 2675
def pCpow           : Nat := 2676
def pQpow           : Nat := 2677
def pLogFinH        : Nat := 2678
def pFinPolyLen     : Nat := 2679
def nCirc           : Nat := 2680
def hasPrep         : Nat := 2681
def nShards         : Nat := 2682
def nMsgs           : Nat := 2683
def totalClaimVals  : Nat := 2684
/-- Alias for cell `2684`, which stores `total_claims` at `p2_sh_done` (unchanged RAM layout). -/
abbrev totalClaims  : Nat := totalClaimVals
def forkStateH      : Nat := 2685
def forkRoundId     : Nat := 2686
def z0              : Nat := 2687
def beta            : Nat := 2688
def gamma           : Nat := 2689
def alpha           : Nat := 2690
def zeta            : Nat := 2691
def zetaPowN        : Nat := 2692
def totalLogup      : Nat := 2693
def betaC           : Nat := 2694
def gammaC          : Nat := 2699
def publics         : Nat := 2704
def lkpDelta        : Nat := 2724
def lkpWrap         : Nat := 2729
def lkpDiff         : Nat := 2734
def lkpAll          : Nat := 2739
def lkpGc           : Nat := 2744
def lkpOthers       : Nat := 2749
def lkpTmp          : Nat := 2754
def lkpMsgs         : Nat := 2759
def lkpPref         : Nat := 2799
def friRow          : Nat := 2844
def hHist           : Nat := 2860
def distH           : Nat := 2893
def batHasH         : Nat := 2926
def hToR            : Nat := 2959
def batMatStart     : Nat := 2992
def batMatCnt       : Nat := 2996
def batTopLh        : Nat := 3000
def tBase           : Nat := 3004
@[inline] def t (k : Nat) : Nat := tBase + k

def circMeta     : Nat := 3024
def nodeMeta     : Nat := 3536
def constPool    : Nat := 7632
def zeros        : Nat := 8144
def lkpMeta      : Nat := 9168
def lkpArgs      : Nat := 9680
def hdrActive    : Nat := 11728
def hdrS1Com     : Nat := 11984
def hdrNAct      : Nat := 12112
def hdrLogDeg    : Nat := 12120
def hdrShardAcc  : Nat := 12376
def claimsOff    : Nat := 12384
def claimsCnt    : Nat := 12392
def claimArgoff  : Nat := 12400
def claimArglen  : Nat := 12528
def claimVals    : Nat := 12656
def msgArgoff    : Nat := 13168
def msgArglen    : Nat := 13232
def msgMult      : Nat := 13296
def msgVals      : Nat := 13360
def pinnedOff    : Nat := 13616
def pinnedVals   : Nat := 13872
def shardActCi   : Nat := 15920
def ciActPos     : Nat := 15952
def shardInterm  : Nat := 15984
def actS1Mat     : Nat := 16016
def actS2Mat     : Nat := 16048
def actQMat      : Nat := 16080
def actPrepMat   : Nat := 16112
def matK         : Nat := 16144
def matLh        : Nat := 16240
def matW         : Nat := 16336
def matNpts      : Nat := 16432
def matPtOff     : Nat := 16528
def matClOff     : Nat := 16624
def matOidxStart : Nat := 16720
def matPts       : Nat := 16816
def clDot        : Nat := 17104
def claimedVals  : Nat := 17392
def friArities   : Nat := 21488
def friCum       : Nat := 21500
def friBetas     : Nat := 21513
def friCommits   : Nat := 21525
def colW         : Nat := 21717
def openW        : Nat := 22229
def finalPoly    : Nat := 22485
def qIndices     : Nat := 22741
def qRos         : Nat := 22941
def friLeafH     : Nat := 25541
def leafVals     : Nat := 27941
def dotAcc       : Nat := 27957
def nodeH        : Nat := 28470
def nodeContrib  : Nat := 32566
def memSize      : Nat := 36662

/-- Exact match to §8.7 `WhirVerTables.hop3Cdhz25MemSize = 36662` and exact sequential packing! -/
theorem layout_consistent :
    memSize = WhirVerTables.hop3Cdhz25MemSize ∧
    pubInnerVk = StdRam.APP_BASE ∧
    circMeta = tBase + 20 ∧
    nodeMeta = circMeta + maxCirc * 16 ∧
    hdrActive = lkpArgs + maxLkpArgs ∧
    claimVals = claimArglen + maxClaims ∧
    msgVals = msgMult + maxMsgs ∧
    nodeContrib = nodeH + maxDagNodes ∧
    memSize = nodeContrib + maxDagNodes := by
  decide
end Hop3ProdRam

/-! ## 5. Exact `ProgramBuilder`-Parity Emitters & Certified Macro Rules -/

def emitSetReg (dst val : Nat) : List VmInstr :=
  if dst == 0 then [insMoviNat val] else [insMoviNat val, insMovFromR0 dst]

def emitLoadAbs (addr : Nat) : List VmInstr :=
  emitSetReg 1 addr ++ [insLoadMem 0]

def emitStoreAbs (addr : Nat) : List VmInstr :=
  emitSetReg 1 addr ++ [insStoreMem 0]

def emitStoreR0Abs (addr : Nat) : List VmInstr :=
  [insExt5FromR0] ++ emitStoreAbs addr ++ [insExt5GetLimb 0]

def emitExt5MulAbs (addr : Nat) : List VmInstr := emitSetReg 1 addr ++ [insExt5MulMem 0]
def emitExt5AddAbs (addr : Nat) : List VmInstr := emitSetReg 1 addr ++ [insExt5AddMem 0]
def emitExt5SubAbs (addr : Nat) : List VmInstr := emitSetReg 1 addr ++ [insExt5SubMem 0]

def emitBeqImm (val target : Nat) : List VmInstr :=
  [insMovFromR0 2, insMoviNat val, insBeq 2 target, insMovToR0 2]

def emitBneImmFail (val failPc : Nat) : List VmInstr :=
  [insMovFromR0 2, insMoviNat val, insBne 2 failPc]

def emitBneImmSkip (val target skipPc : Nat) : List VmInstr :=
  [insMovFromR0 2, insMoviNat val, insBeq 2 skipPc, insMovToR0 2, insJmp target]

def emitPushRa : List VmInstr :=
  [ insMovToR0 3, insMovFromR0 2, insMoviNat 0, insMovFromR0 1,
    insLoadMem Ram.SP, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem Ram.SP,
    insMovToR0 3, insMovFromR0 1, insMovToR0 2, insExt5FromR0, insStoreMem 0 ]

def emitPopRaAndRet : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    insLoadMem Ram.SP, insSubi 1, insExt5FromR0, insStoreMem Ram.SP,
    insMovFromR0 1, insLoadMem 0, insMovFromR0 3, insRet ]

def emitAllocB2H : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    insLoadMem Ram.B2_NEXT_H, insMovFromR0 2, insAddi 26, insExt5FromR0,
    insStoreMem Ram.B2_NEXT_H, insMovToR0 2 ]

def emitAssertExt5Zero (failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 2,
    insExt5GetLimb 0, insBne 2 failPc,
    insExt5GetLimb 1, insBne 2 failPc,
    insExt5GetLimb 2, insBne 2 failPc,
    insExt5GetLimb 3, insBne 2 failPc,
    insExt5GetLimb 4, insBne 2 failPc ]

def emitPackR0123 (dstCell : Nat) : List VmInstr :=
  [ insExt5FromR0, insMovToR0 1, insExt5MulXAddR0,
    insMovToR0 2, insExt5MulXAddR0, insMovToR0 3, insExt5MulXAddR0 ] ++
  emitStoreAbs dstCell

def emitReadPubQuad (ioSlot dstBase : Nat) : List VmInstr :=
  emitSetReg 1 ioSlot ++ [insReadPubIo 0] ++ emitPackR0123 Ram.SCRATCH0 ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 3] ++ emitStoreR0Abs dstBase) ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (dstBase + 1)) ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (dstBase + 2)) ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 0] ++ emitStoreR0Abs (dstBase + 3))

def emitReadPubDigest64 (ioBase dstBase : Nat) : List VmInstr :=
  emitReadPubQuad (ioBase + 0) (dstBase + 0) ++
  emitReadPubQuad (ioBase + 1) (dstBase + 4) ++
  emitReadPubQuad (ioBase + 2) (dstBase + 8) ++
  emitReadPubQuad (ioBase + 3) (dstBase + 12)

def emitReadB2Lane (hAddr dstBase lane : Nat) : List VmInstr :=
  emitLoadAbs hAddr ++ [insB2ReadOutLane lane] ++ emitPackR0123 Ram.SCRATCH0 ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 3] ++ emitStoreR0Abs (dstBase + 2 * lane)) ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (dstBase + 2 * lane + 1)) ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (dstBase + 2 * (4 + lane))) ++
  (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 0] ++ emitStoreR0Abs (dstBase + 2 * (4 + lane) + 1))

def emitReadB2Digest64 (hAddr dstBase : Nat) : List VmInstr :=
  emitReadB2Lane hAddr dstBase 0 ++
  emitReadB2Lane hAddr dstBase 1 ++
  emitReadB2Lane hAddr dstBase 2 ++
  emitReadB2Lane hAddr dstBase 3

def emitAssertScratchLimbEq (limb expAddr failPc : Nat) : List VmInstr :=
  emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb limb, insMovFromR0 2] ++
  emitLoadAbs expAddr ++ [insBne 2 failPc]

def emitAssertB2LaneEq (hAddr expBase lane failPc : Nat) : List VmInstr :=
  emitLoadAbs hAddr ++ [insB2ReadOutLane lane] ++ emitPackR0123 Ram.SCRATCH0 ++
  emitAssertScratchLimbEq 3 (expBase + 2 * lane) failPc ++
  emitAssertScratchLimbEq 2 (expBase + 2 * lane + 1) failPc ++
  emitAssertScratchLimbEq 1 (expBase + 2 * (4 + lane)) failPc ++
  emitAssertScratchLimbEq 0 (expBase + 2 * (4 + lane) + 1) failPc

def emitAssertB2EqLimbs (hAddr expBase failPc : Nat) : List VmInstr :=
  emitAssertB2LaneEq hAddr expBase 0 failPc ++
  emitAssertB2LaneEq hAddr expBase 1 failPc ++
  emitAssertB2LaneEq hAddr expBase 2 failPc ++
  emitAssertB2LaneEq hAddr expBase 3 failPc

def emitLoadIdx (base idxAddr : Nat) : List VmInstr :=
  emitLoadAbs idxAddr ++ [insAddi base, insMovFromR0 1, insLoadMem 0]

def emitStoreIdxFrom (base idxAddr valAddr : Nat) : List VmInstr :=
  emitLoadAbs idxAddr ++ [insAddi base, insMovFromR0 2] ++
  emitLoadAbs valAddr ++ [insMovToR0 2, insMovFromR0 1, insStoreMem 0]

def emitStoreR0IdxFrom (base idxAddr valAddr : Nat) : List VmInstr :=
  emitLoadAbs idxAddr ++ [insAddi base, insMovFromR0 2] ++
  emitLoadAbs valAddr ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0]

def emitLoadCm (circMetaBase ciAddr field : Nat) : List VmInstr :=
  emitLoadAbs ciAddr ++ [insScaleR0 16 (circMetaBase + field), insMovFromR0 1, insLoadMem 0]

def emitStoreCm (circMetaBase ciAddr field valAddr : Nat) : List VmInstr :=
  emitLoadAbs ciAddr ++ [insScaleR0 16 (circMetaBase + field), insMovFromR0 2] ++
  emitLoadAbs valAddr ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0]

/-! ### Certified `ExecLeadsP` Rules for Core Macros -/

section MacroRules

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

theorem exec_emitSetReg_ne0 {pc dst val : Nat}
    (hdst0 : dst ≠ 0) (hdst4 : dst < 4)
    (hcode : CodeAt prog pc (emitSetReg dst val)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 2) (fun _ => True)
      (fun st0 st1 => st1 = ({ st0 with
        step := st0.step + 2, pc := pc + 2,
        r0 := Goldilocks.ofNat val }.setReg dst (Goldilocks.ofNat val))) := by
  have hcode' : CodeAt prog pc [insMoviNat val, insMovFromR0 dst] := by
    simpa [emitSetReg, beq_false_of_ne hdst0] using hcode
  have h0 := exec_moviNat (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape) val
    (codeAt_head hcode')
  have h1 := exec_movFromR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    dst hdst4 (codeAt_head (codeAt_tail hcode'))
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; subst hq1; rfl

theorem exec_emitLoadAbs {pc addr : Nat}
    (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 3, pc := pc + 3,
        r1 := Goldilocks.ofNat addr, e := st0.mem addr, r0 := (st0.mem addr).c0 }) := by
  have h0 := exec_emitSetReg_ne0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (dst := 1) (val := addr) (by decide) (by decide) (codeAt_append_left hcode)
  have h1 := exec_loadMem (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (off := 0) (by simpa [emitSetReg] using codeAt_head (codeAt_append_right hcode))
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0
    rcases hq1 with ⟨_, hst2⟩
    have ha : ((Goldilocks.ofNat addr).add (Goldilocks.ofNat 0)).toNat = addr := by
      rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt hord]
    simpa [VmState.setReg, ha] using hst2

theorem exec_emitStoreAbs {pc addr : Nat}
    (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitStoreAbs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 3, pc := pc + 3,
        r0 := Goldilocks.ofNat addr, r1 := Goldilocks.ofNat addr,
        mem := memWrite st0.mem addr st0.e }) := by
  have h0 := exec_emitSetReg_ne0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (dst := 1) (val := addr) (by decide) (by decide) (codeAt_append_left hcode)
  have h1 := exec_storeMem (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (off := 0) (by simpa [emitSetReg] using codeAt_head (codeAt_append_right hcode))
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0
    rcases hq1 with ⟨_, hst2⟩
    have ha : ((Goldilocks.ofNat addr).add (Goldilocks.ofNat 0)).toNat = addr := by
      rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt hord]
    simpa [VmState.setReg, ha] using hst2

theorem exec_emitStoreR0Abs {pc addr : Nat}
    (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitStoreR0Abs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 5) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 5, pc := pc + 5,
        r0 := st0.r0, r1 := Goldilocks.ofNat addr,
        e := GoldilocksExt5.embed st0.r0,
        mem := memWrite st0.mem addr (GoldilocksExt5.embed st0.r0) }) := by
  have ⟨hc0, hc1, hc2⟩ := codeAt_concat_three hcode
  have h0 := exec_ext5FromR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (codeAt_head hc0)
  have h1 := exec_emitStoreAbs (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    hord (by simpa using hc1)
  have h2 := exec_ext5GetLimb (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    0 (by decide) (by simpa [emitStoreAbs, emitSetReg] using codeAt_head hc2)
  have h01 : ExecLeadsP prog pubIo memSize tape pc (pc + 4) (fun _ => True)
      (fun st0 st2 => st2 = { st0 with
        step := st0.step + 4, pc := pc + 4,
        r0 := Goldilocks.ofNat addr, r1 := Goldilocks.ofNat addr,
        e := GoldilocksExt5.embed st0.r0,
        mem := memWrite st0.mem addr (GoldilocksExt5.embed st0.r0) }) :=
    execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
      subst hq0; subst hq1; rfl
  exact execLeadsP_trans_S h01 (fun _ _ _ _ => trivial) h2.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; subst hq1; rfl

theorem exec_emitBneImmFail {pc val failPc : Nat}
    (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitBneImmFail val failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3) (fun _ => True)
      (fun st0 st1 =>
        st0.r0 = Goldilocks.ofNat val ∧
        st1 = { st0 with
          step := st0.step + 3, pc := pc + 3,
          r0 := Goldilocks.ofNat val, r2 := st0.r0 }) := by
  have h0 := exec_movFromR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    2 (by decide) (codeAt_head hcode)
  have h1 := exec_moviNat (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    val (codeAt_head (codeAt_tail hcode))
  have h2 := exec_bne_fail (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (rs := 2) (by decide) hf (codeAt_head (codeAt_tail (codeAt_tail hcode)))
  have h01 : ExecLeadsP prog pubIo memSize tape pc (pc + 2) (fun _ => True)
      (fun st0 st2 => st2 = { st0 with
        step := st0.step + 2, pc := pc + 2,
        r0 := Goldilocks.ofNat val, r2 := st0.r0 }) :=
    execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
      subst hq0; subst hq1; rfl
  exact execLeadsP_trans_S h01 (fun _ _ _ _ => trivial) h2.toS fun st0 st1 st2 _ hq0 hq1 => by
    rw [hq0] at hq1
    rcases hq1 with ⟨heq, hst2⟩
    simp only [VmState.getReg] at heq
    exact ⟨heq.symm, hst2⟩

theorem exec_emitBeqImm_split {pc val target : Nat}
    (ht : target < Goldilocks.order)
    (hcode : CodeAt prog pc (emitBeqImm val target))
    {fuel : Nat} {st0 : VmState} (hpc : st0.pc = pc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st0 = some true) :
    ∃ (f' : Nat) (st' : VmState),
      f' < fuel ∧ st0.step < st'.step ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
      ((st0.r0 = Goldilocks.ofNat val ∧
        st' = { st0 with
          step := st0.step + 3, pc := target,
          r0 := Goldilocks.ofNat val, r2 := st0.r0 }) ∨
       (st0.r0 ≠ Goldilocks.ofNat val ∧
        st' = { st0 with
          step := st0.step + 4, pc := pc + 4,
          r0 := st0.r0, r2 := st0.r0 })) := by
  have h0 := exec_movFromR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    2 (by decide) (codeAt_head hcode)
  have h1 := exec_moviNat (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    val (codeAt_head (codeAt_tail hcode))
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq0, hrun1⟩ := h0 fuel st0 hpc trivial hrun
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq1, hrun2⟩ := h1 f1 st1 hpc1 trivial hrun1
  have hst2 : st2 = { st0 with
      step := st0.step + 2, pc := pc + 2,
      r0 := Goldilocks.ofNat val, r2 := st0.r0 } := by
    rw [hq1, hq0]; rfl
  obtain ⟨f3, st3, hf3, hs3, hrun3, hbr⟩ :=
    exec_beq_split (rs := 2) (by decide) ht
      (codeAt_head (codeAt_tail (codeAt_tail hcode))) hpc2 hrun2
  rcases hbr with ⟨heq, hst3⟩ | ⟨hne, hst3⟩
  · rw [hst2] at heq hst3
    simp only [VmState.getReg] at heq
    exact ⟨f3, st3, by omega, by omega, hrun3, Or.inl ⟨heq.symm, hst3⟩⟩
  · have h3 := exec_movToR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcode))))
    obtain ⟨f4, st4, hf4, hs4, _, hq3, hrun4⟩ := h3 f3 st3 (by rw [hst3]) trivial hrun3
    rw [hst2] at hne hst3
    simp only [VmState.getReg] at hne
    refine ⟨f4, st4, by omega, by omega, hrun4, Or.inr ⟨fun h => hne h.symm, ?_⟩⟩
    rw [hq3, hst3]; rfl

theorem exec_emitBeqImm_fail {pc val failPc : Nat}
    (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitBeqImm val failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 4) (fun _ => True)
      (fun st0 st1 =>
        st0.r0 ≠ Goldilocks.ofNat val ∧
        st1 = { st0 with step := st0.step + 4, pc := pc + 4, r2 := st0.r0 }) := by
  intro fuel st0 hpc _ hrun
  obtain ⟨f', st', hfl, hst, hrun', hcase⟩ :=
    exec_emitBeqImm_split hf.lt_order hcode hpc hrun
  rcases hcase with ⟨_, hst'⟩ | ⟨hne, hst'⟩
  · exact False.elim (hf.never_accepts (by rw [hst']) hrun')
  · exact ⟨f', st', hfl, hst, by rw [hst'], ⟨hne, hst'⟩, hrun'⟩

theorem exec_emitBneImmSkip_split {pc val target : Nat}
    (ht : target < Goldilocks.order) (hskip : pc + 5 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitBneImmSkip val target (pc + 5)))
    {fuel : Nat} {st0 : VmState} (hpc : st0.pc = pc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st0 = some true) :
    ∃ (f' : Nat) (st' : VmState),
      f' < fuel ∧ st0.step < st'.step ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
      ((st0.r0 = Goldilocks.ofNat val ∧
        st' = { st0 with
          step := st0.step + 3, pc := pc + 5,
          r0 := Goldilocks.ofNat val, r2 := st0.r0 }) ∨
       (st0.r0 ≠ Goldilocks.ofNat val ∧
        st' = { st0 with
          step := st0.step + 5, pc := target,
          r0 := st0.r0, r2 := st0.r0 })) := by
  have h0 := exec_movFromR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    2 (by decide) (codeAt_head hcode)
  have h1 := exec_moviNat (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    val (codeAt_head (codeAt_tail hcode))
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq0, hrun1⟩ := h0 fuel st0 hpc trivial hrun
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq1, hrun2⟩ := h1 f1 st1 hpc1 trivial hrun1
  have hst2 : st2 = { st0 with
      step := st0.step + 2, pc := pc + 2,
      r0 := Goldilocks.ofNat val, r2 := st0.r0 } := by
    rw [hq1, hq0]; rfl
  obtain ⟨f3, st3, hf3, hs3, hrun3, hbr⟩ :=
    exec_beq_split (rs := 2) (by decide) hskip
      (codeAt_head (codeAt_tail (codeAt_tail hcode))) hpc2 hrun2
  rcases hbr with ⟨heq, hst3⟩ | ⟨hne, hst3⟩
  · rw [hst2] at heq hst3
    simp only [VmState.getReg] at heq
    exact ⟨f3, st3, by omega, by omega, hrun3, Or.inl ⟨heq.symm, hst3⟩⟩
  · have h3 := exec_movToR0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcode))))
    have h4 := exec_jmp (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      ht (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcode)))))
    obtain ⟨f4, st4, hf4, hs4, hpc4, hq3, hrun4⟩ := h3 f3 st3 (by rw [hst3]) trivial hrun3
    obtain ⟨f5, st5, hf5, hs5, _, hq4, hrun5⟩ := h4 f4 st4 hpc4 trivial hrun4
    rw [hst2] at hne hst3
    simp only [VmState.getReg] at hne
    refine ⟨f5, st5, by omega, by omega, hrun5, Or.inr ⟨fun h => hne h.symm, ?_⟩⟩
    rw [hq4, hq3, hst3]; rfl

theorem exec_emitPushRa {pc : Nat}
    (hcode : CodeAt prog pc emitPushRa) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 14)
      (fun st => ∃ sp : Nat, st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Ram.CALL_STACK_BASE ≤ sp ∧ sp + 1 < Ram.CALL_STACK_BASE + 32)
      (fun st0 st1 =>
        ∃ sp : Nat,
          Ram.CALL_STACK_BASE ≤ sp ∧ sp + 1 < Ram.CALL_STACK_BASE + 32 ∧
          st0.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          st1.mem = memWrite (memWrite st0.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
            sp (GoldilocksExt5.embed st0.r3)) := by
  intro fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspOrd : sp + 1 < Goldilocks.order := by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega
  have hspAddr : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.SP)).toNat = Ram.SP := by
    rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
  have hspAdd0 : ((Goldilocks.ofNat sp).add (Goldilocks.ofNat 0)).toNat = sp := by
    rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by omega)]
  have hlen : emitPushRa.length = 14 := rfl
  have hc0 : prog[pc]? = some (insMovToR0 3) := codeAt_head hcode
  have hc1 : prog[pc + 1]? = some (insMovFromR0 2) := hcode 1 (by rw [hlen]; decide)
  have hc2 : prog[pc + 2]? = some (insMoviNat 0) := hcode 2 (by rw [hlen]; decide)
  have hc3 : prog[pc + 3]? = some (insMovFromR0 1) := hcode 3 (by rw [hlen]; decide)
  have hc4 : prog[pc + 4]? = some (insLoadMem Ram.SP) := hcode 4 (by rw [hlen]; decide)
  have hc5 : prog[pc + 5]? = some (insMovFromR0 3) := hcode 5 (by rw [hlen]; decide)
  have hc6 : prog[pc + 6]? = some (insAddi 1) := hcode 6 (by rw [hlen]; decide)
  have hc7 : prog[pc + 7]? = some insExt5FromR0 := hcode 7 (by rw [hlen]; decide)
  have hc8 : prog[pc + 8]? = some (insStoreMem Ram.SP) := hcode 8 (by rw [hlen]; decide)
  have hc9 : prog[pc + 9]? = some (insMovToR0 3) := hcode 9 (by rw [hlen]; decide)
  have hc10 : prog[pc + 10]? = some (insMovFromR0 1) := hcode 10 (by rw [hlen]; decide)
  have hc11 : prog[pc + 11]? = some (insMovToR0 2) := hcode 11 (by rw [hlen]; decide)
  have hc12 : prog[pc + 12]? = some insExt5FromR0 := hcode 12 (by rw [hlen]; decide)
  have hc13 : prog[pc + 13]? = some (insStoreMem 0) := hcode 13 (by rw [hlen]; decide)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_movToR0 3 (by decide) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) hc1 f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_moviNat 0 hc2 f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 1 (by decide) hc3 f3 st3 hpc3 trivial hrun3
  have hs4_eq : st4 = { st0 with
      step := st0.step + 4, pc := pc + 4,
      r0 := Goldilocks.ofNat 0, r1 := Goldilocks.ofNat 0, r2 := st0.r3 } := by
    rw [hq4, hq3, hq2, hq1]; rfl
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_loadMem (off := Ram.SP) hc4 f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movFromR0 3 (by decide) hc5 f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_addi 1 hc6 f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_ext5FromR0 hc7 f7 st7 hpc7 trivial hrun7
  have hs8_eq : st8 = { st0 with
      step := st0.step + 8, pc := pc + 8,
      r0 := Goldilocks.ofNat (sp + 1), r1 := Goldilocks.ofNat 0, r2 := st0.r3,
      r3 := Goldilocks.ofNat sp, e := GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) } := by
    rw [hq8, hq7, hq6, hq5, hs4_eq]
    dsimp only [VmState.setReg]
    rw [hspAddr, hsp]
    simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨_, hq9⟩, hrun9⟩ := exec_storeMem (off := Ram.SP) hc8 f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ := exec_movToR0 3 (by decide) hc9 f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ := exec_movFromR0 1 (by decide) hc10 f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ := exec_movToR0 2 (by decide) hc11 f11 st11 hpc11 trivial hrun11
  obtain ⟨f13, st13, hf13, hs13, hpc13, hq13, hrun13⟩ := exec_ext5FromR0 hc12 f12 st12 hpc12 trivial hrun12
  have hs13_eq : st13 = { st0 with
      step := st0.step + 13, pc := pc + 13,
      r0 := st0.r3, r1 := Goldilocks.ofNat sp, r2 := st0.r3, r3 := Goldilocks.ofNat sp,
      e := GoldilocksExt5.embed st0.r3,
      mem := memWrite st0.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))) } := by
    rw [hq13, hq12, hq11, hq10, hq9, hs8_eq]
    simp [hspAddr, VmState.setReg, VmState.getReg]
  obtain ⟨f14, st14, hf14, hs14, hpc14, ⟨_, hq14⟩, hrun14⟩ := exec_storeMem (off := 0) hc13 f13 st13 hpc13 trivial hrun13
  rw [hq14, hs13_eq] at hrun14
  refine ⟨f14, _, by omega, by dsimp only; omega, rfl, ⟨sp, hspLo, hspHi, hsp, ?_⟩, hrun14⟩
  simp only [hspAdd0]

theorem exec_emitPopRaAndRet {pc retPc : Nat}
    (hret : retPc < Goldilocks.order)
    (hcode : CodeAt prog pc emitPopRaAndRet) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => ∃ sp : Nat,
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
        sp + 1 < Goldilocks.order ∧
        (st.mem sp).c0 = Goldilocks.ofNat retPc ∧ sp ≠ Ram.SP)
      (fun st0 st1 =>
        ∃ sp : Nat,
          sp + 1 < Goldilocks.order ∧
          st0.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
          st1.mem = memWrite st0.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp))) := by
  intro fuel st0 hpc ⟨sp, hsp, hspOrd, hretMem, hspNe⟩ hrun0
  have hspAddr : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat Ram.SP)).toNat = Ram.SP := by
    rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
  have hsub1 : (Goldilocks.ofNat (sp + 1)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat sp := by
    apply toZMod_injective
    rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]; push_cast; ring
  have hspAdd0 : ((Goldilocks.ofNat sp).add (Goldilocks.ofNat 0)).toNat = sp := by
    rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by omega)]
  have hlen : emitPopRaAndRet.length = 10 := rfl
  have hc0 : prog[pc]? = some (insMoviNat 0) := codeAt_head hcode
  have hc1 : prog[pc + 1]? = some (insMovFromR0 1) := hcode 1 (by rw [hlen]; decide)
  have hc2 : prog[pc + 2]? = some (insLoadMem Ram.SP) := hcode 2 (by rw [hlen]; decide)
  have hc3 : prog[pc + 3]? = some (insSubi 1) := hcode 3 (by rw [hlen]; decide)
  have hc4 : prog[pc + 4]? = some insExt5FromR0 := hcode 4 (by rw [hlen]; decide)
  have hc5 : prog[pc + 5]? = some (insStoreMem Ram.SP) := hcode 5 (by rw [hlen]; decide)
  have hc6 : prog[pc + 6]? = some (insMovFromR0 1) := hcode 6 (by rw [hlen]; decide)
  have hc7 : prog[pc + 7]? = some (insLoadMem 0) := hcode 7 (by rw [hlen]; decide)
  have hc8 : prog[pc + 8]? = some (insMovFromR0 3) := hcode 8 (by rw [hlen]; decide)
  have hc9 : prog[pc + 9]? = some insRet := hcode 9 (by rw [hlen]; decide)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_moviNat 0 hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 1 (by decide) hc1 f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (off := Ram.SP) hc2 f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_subi 1 hc3 f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_ext5FromR0 hc4 f4 st4 hpc4 trivial hrun4
  have hs5_eq : st5 = { st0 with
      step := st0.step + 5, pc := pc + 5,
      r0 := Goldilocks.ofNat sp, r1 := Goldilocks.ofNat 0,
      e := GoldilocksExt5.embed (Goldilocks.ofNat sp) } := by
    rw [hq5, hq4, hq3, hq2, hq1]
    simp [VmState.setReg, hspAddr, hsp, GoldilocksExt5.embed, hsub1]
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ := exec_storeMem (off := Ram.SP) hc5 f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_movFromR0 1 (by decide) hc6 f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨_, hq8⟩, hrun8⟩ := exec_loadMem (off := 0) hc7 f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_movFromR0 3 (by decide) hc8 f8 st8 hpc8 trivial hrun8
  have hs9_eq : st9 = { st0 with
      step := st0.step + 9, pc := pc + 9,
      r0 := Goldilocks.ofNat retPc, r1 := Goldilocks.ofNat sp, r3 := Goldilocks.ofNat retPc,
      e := st0.mem sp,
      mem := memWrite st0.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) } := by
    rw [hq9, hq8, hq7, hq6, hs5_eq]
    simp [VmState.setReg, hspAddr, hspAdd0, memWrite_ne hspNe, hretMem]
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
    exec_ret hret hc9 f9 st9 hpc9 (by rw [hs9_eq]) hrun9
  rw [hq10, hs9_eq] at hrun10
  exact ⟨f10, _, by omega, by dsimp only; omega, rfl, ⟨sp, hspOrd, hsp, rfl⟩, hrun10⟩

theorem exec_emitAssertExt5Zero {pc failPc : Nat}
    (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitAssertExt5Zero failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 12)
      (fun _ => True)
      (fun st0 st1 => st0.e = GoldilocksExt5.zero ∧ st1.mem = st0.mem ∧
        st1.r1 = st0.r1 ∧ st1.r3 = st0.r3) := by
  intro fuel st0 hpc _ hrun0
  have hlen : (emitAssertExt5Zero failPc).length = 12 := rfl
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_moviNat 0 (codeAt_head hcode) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_movFromR0 2 (by decide) (hcode 1 (by rw [hlen]; decide)) f1 st1 hpc1 trivial hrun1
  have hs2_eq : st2 = { st0 with
      step := st0.step + 2, pc := pc + 2,
      r0 := Goldilocks.zero, r2 := Goldilocks.zero } := by
    rw [hq2, hq1]; rfl
  have hstepL : ∀ (k : Nat) (hk : k < 5) (f : Nat) (st : VmState),
      st.pc = pc + 2 + 2 * k → st.r2 = Goldilocks.zero → st.e = st0.e →
      st.mem = st0.mem → st.r1 = st0.r1 → st.r3 = st0.r3 →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ (f' : Nat) (st' : VmState),
        f' < f ∧ st.step < st'.step ∧
        ext5GetLimb st0.e k = Goldilocks.zero ∧
        st'.pc = pc + 2 + 2 * (k + 1) ∧ st'.r2 = Goldilocks.zero ∧ st'.e = st0.e ∧
        st'.mem = st0.mem ∧ st'.r1 = st0.r1 ∧ st'.r3 = st0.r3 ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro k hk f st hpcK hr2 he hm hr1 hr3 hrunK
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have hgA : prog[pc + 2 + 2 * k]? = some (insExt5GetLimb k) := by
      have h := hcode (2 + 2 * k) (by rw [hlen]; omega)
      rw [Nat.add_assoc]; rcases hk' with rfl | rfl | rfl | rfl | rfl <;> exact h
    have hgB : prog[pc + 2 + 2 * k + 1]? = some (insBne 2 failPc) := by
      have h := hcode (2 + 2 * k + 1) (by rw [hlen]; omega)
      have hass : pc + (2 + 2 * k + 1) = pc + 2 + 2 * k + 1 := by omega
      rw [← hass]; rcases hk' with rfl | rfl | rfl | rfl | rfl <;> exact h
    obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
      exec_ext5GetLimb k hk hgA f st hpcK trivial hrunK
    obtain ⟨fb, stb, hfb, hsb, hpcb, ⟨heq, hqb⟩, hrunb⟩ :=
      exec_bne_fail (rs := 2) (by decide) hf hgB fa sta hpca trivial hruna
    have hEqL : ext5GetLimb st0.e k = Goldilocks.zero := by
      rw [hqa] at heq; simpa [he, hr2, VmState.getReg] using heq
    have hstB : stb.pc = pc + 2 + 2 * (k + 1) ∧ stb.r2 = Goldilocks.zero ∧ stb.e = st0.e ∧
        stb.mem = st0.mem ∧ stb.r1 = st0.r1 ∧ stb.r3 = st0.r3 := by
      refine ⟨by rw [hpcb]; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> rwa [hqb, hqa]
    exact ⟨fb, stb, by omega, by omega, hEqL,
      hstB.1, hstB.2.1, hstB.2.2.1, hstB.2.2.2.1, hstB.2.2.2.2.1, hstB.2.2.2.2.2, hrunb⟩
  obtain ⟨fa, sta, hfa, hsa, hc0, hpca, hr2a, hea, hma, hr1a, hr3a, hruna⟩ :=
    hstepL 0 (by decide) f2 st2 (by rw [hs2_eq]) (by rw [hs2_eq]) (by rw [hs2_eq])
      (by rw [hs2_eq]) (by rw [hs2_eq]) (by rw [hs2_eq]) hrun2
  obtain ⟨fb, stb, hfb, hsb, hc1, hpcb, hr2b, heb, hmb, hr1b, hr3b, hrunb⟩ :=
    hstepL 1 (by decide) fa sta hpca hr2a hea hma hr1a hr3a hruna
  obtain ⟨fc, stc, hfc, hsc, hc2, hpcc, hr2c, hec, hmc, hr1c, hr3c, hrunc⟩ :=
    hstepL 2 (by decide) fb stb hpcb hr2b heb hmb hr1b hr3b hrunb
  obtain ⟨fd, std, hfd, hsd, hc3, hpcd, hr2d, hed, hmd, hr1d, hr3d, hrund⟩ :=
    hstepL 3 (by decide) fc stc hpcc hr2c hec hmc hr1c hr3c hrunc
  obtain ⟨fe, ste, hfe, hse, hc4, hpce, _, _, hme, hr1e, hr3e, hrune⟩ :=
    hstepL 4 (by decide) fd std hpcd hr2d hed hmd hr1d hr3d hrund
  have he0 : st0.e = GoldilocksExt5.zero := by
    cases h : st0.e; simp only [h, ext5GetLimb] at hc0 hc1 hc2 hc3 hc4
    subst hc0; subst hc1; subst hc2; subst hc3; subst hc4; rfl
  exact ⟨fe, ste, by omega, by omega, hpce, ⟨he0, hme, hr1e, hr3e⟩, hrune⟩

/-! ## 6. Digest64 ↔ 16 `u32` RAM Limbs & `PUB_IO` / `B2_OUT` Macros -/

/-- Memory at `[base .. base + 15]` holds the exact 16 little-endian `u32` limbs of `d : Digest64`. -/
def DigestLimbsAt (mem : Nat → GoldilocksExt5) (base : Nat) (d : Digest64) : Prop :=
  ∀ w < 8,
    (mem (base + 2 * w)).c0 = Goldilocks.ofNat (((digest64Words d).getD w 0).toNat % 2 ^ 32) ∧
    (mem (base + 2 * w + 1)).c0 = Goldilocks.ofNat (((digest64Words d).getD w 0).toNat / 2 ^ 32)

theorem digest64_eq_of_limbs {mem : Nat → GoldilocksExt5} {base : Nat} {d1 d2 : Digest64}
    (h1 : DigestLimbsAt mem base d1) (h2 : DigestLimbsAt mem base d2) : d1 = d2 := by
  have hw : ∀ w < 8, (digest64Words d1).getD w 0 = (digest64Words d2).getD w 0 := by
    intro w hw
    have ⟨lo1, hi1⟩ := h1 w hw
    have ⟨lo2, hi2⟩ := h2 w hw
    have hloEq := gl_ofNat_inj_of_lt
      (Nat.lt_trans (Nat.mod_lt _ (by decide)) gl_two32_lt_order)
      (Nat.lt_trans (Nat.mod_lt _ (by decide)) gl_two32_lt_order)
      (lo1.symm.trans lo2)
    have hhiLt : ∀ u : UInt64, u.toNat / 2 ^ 32 < Goldilocks.order := fun u => by
      have hu : u.toNat < 2 ^ 64 := u.toBitVec.isLt
      rw [gl_order_val]; omega
    have hhiEq := gl_ofNat_inj_of_lt (hhiLt _) (hhiLt _) (hi1.symm.trans hi2)
    apply UInt64.toNat_inj.mp
    have h1d := Nat.div_add_mod ((digest64Words d1).getD w 0).toNat (2 ^ 32)
    have h2d := Nat.div_add_mod ((digest64Words d2).getD w 0).toNat (2 ^ 32)
    omega
  cases d1; cases d2
  have h0 := hw 0 (by decide); have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide); have h3 := hw 3 (by decide)
  have h4 := hw 4 (by decide); have h5 := hw 5 (by decide)
  have h6 := hw 6 (by decide); have h7 := hw 7 (by decide)
  simp only [digest64Words, Array.getD] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl

theorem exec_emitPackR0123 {pc dstCell : Nat}
    (hord : dstCell < Goldilocks.order)
    (hcode : CodeAt prog pc (emitPackR0123 dstCell)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 10) (fun _ => True)
      (fun st0 st1 =>
        let packed : GoldilocksExt5 := ⟨st0.r3, st0.r2, st0.r1, st0.r0, Goldilocks.zero⟩
        st1 = { st0 with
          step := st0.step + 10, pc := pc + 10,
          r0 := Goldilocks.ofNat dstCell, r1 := Goldilocks.ofNat dstCell,
          e := packed, mem := memWrite st0.mem dstCell packed }) := by
  intro fuel st0 hpc _ hrun0
  have hpre := codeAt_append_left hcode
  have hst := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_ext5FromR0 (codeAt_head hpre) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movToR0 1 (by decide) (hpre 1 (by decide)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5MulXAddR0 (hpre 2 (by decide)) f2 st2 hpc2 (by rw [hq2, hq1]; rfl) hrun2
  have hs3_eq : st3 = { st0 with
      step := st0.step + 3, pc := pc + 3, r0 := st0.r1,
      e := ⟨st0.r1, st0.r0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ } := by
    rw [hq3, hq2, hq1]; rfl
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movToR0 2 (by decide) (hpre 3 (by decide)) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_ext5MulXAddR0 (hpre 4 (by decide)) f4 st4 hpc4 (by rw [hq4, hs3_eq]) hrun4
  have hs5_eq : st5 = { st0 with
      step := st0.step + 5, pc := pc + 5, r0 := st0.r2,
      e := ⟨st0.r2, st0.r1, st0.r0, Goldilocks.zero, Goldilocks.zero⟩ } := by
    rw [hq5, hq4, hs3_eq]; rfl
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movToR0 3 (by decide) (hpre 5 (by decide)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_ext5MulXAddR0 (hpre 6 (by decide)) f6 st6 hpc6 (by rw [hq6, hs5_eq]) hrun6
  have hs7_eq : st7 = { st0 with
      step := st0.step + 7, pc := pc + 7, r0 := st0.r3,
      e := ⟨st0.r3, st0.r2, st0.r1, st0.r0, Goldilocks.zero⟩ } := by
    rw [hq7, hq6, hs5_eq]; rfl
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_emitStoreAbs hord (by simpa using hst) f7 st7 (by simpa using hpc7) trivial hrun7
  rw [hq8, hs7_eq] at hrun8
  exact ⟨f8, _, by omega, by dsimp only; omega, rfl, rfl, hrun8⟩

private theorem exec_unpackScratchLimb {pc limb dst : Nat}
    (hl : limb < 5) (hdstOrd : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb limb] ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9) (fun _ => True)
      (fun st0 st1 =>
        let v := ext5GetLimb (st0.mem Ram.SCRATCH0) limb
        st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed v)) := by
  have ⟨hc0, hc1, hc2⟩ := codeAt_concat_three hcode
  have h0 := exec_emitLoadAbs (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (by rw [gl_order_val]; decide) hc0
  have h1 := exec_ext5GetLimb (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    limb hl (by simpa [emitLoadAbs, emitSetReg] using codeAt_head hc1)
  have h2 := exec_emitStoreR0Abs (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    hdstOrd (by simpa [emitLoadAbs, emitSetReg] using hc2)
  have h01 : ExecLeadsP prog pubIo memSize tape pc (pc + 4) (fun _ => True)
      (fun st0 st2 => st2 = { st0 with
        step := st0.step + 4, pc := pc + 4,
        r1 := Goldilocks.ofNat Ram.SCRATCH0, e := st0.mem Ram.SCRATCH0,
        r0 := ext5GetLimb (st0.mem Ram.SCRATCH0) limb }) :=
    execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
      rw [hq1, hq0]
  exact execLeadsP_trans_S h01 (fun _ _ _ _ => trivial) h2.toS fun st0 st1 st2 _ hq0 hq1 => by
    rw [hq1, hq0]

theorem exec_emitReadPubQuad {pc ioSlot dstBase : Nat}
    (hscr : Ram.SCRATCH0 < dstBase)
    (hioOrd : ioSlot < Goldilocks.order) (hdstOrd : dstBase + 4 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitReadPubQuad ioSlot dstBase)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 49) (fun _ => True)
      (fun st0 st1 =>
        ∃ v0 v1 v2 v3,
          pubIo ioSlot = some (v0, v1, v2, v3) ∧
          (st1.mem dstBase).c0 = v0 ∧
          (st1.mem (dstBase + 1)).c0 = v1 ∧
          (st1.mem (dstBase + 2)).c0 = v2 ∧
          (st1.mem (dstBase + 3)).c0 = v3 ∧
          MemAgreeOn (fun a => a ≠ Ram.SCRATCH0 ∧ ¬ (dstBase ≤ a ∧ a < dstBase + 4)) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsplit : emitReadPubQuad ioSlot dstBase =
      (emitSetReg 1 ioSlot ++ [insReadPubIo 0] ++ emitPackR0123 Ram.SCRATCH0) ++
      ((emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 3] ++ emitStoreR0Abs dstBase) ++
       (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (dstBase + 1)) ++
       (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (dstBase + 2)) ++
       (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 0] ++ emitStoreR0Abs (dstBase + 3))) := by
    simp [emitReadPubQuad, List.append_assoc]
  rw [hsplit] at hcode
  have hpre := codeAt_append_left hcode
  have hpost := codeAt_append_right hcode
  have ⟨hcSet, hcRead, hcPack⟩ := codeAt_concat_three hpre
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := ioSlot) (by decide) (by decide) hcSet fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨v0, v1, v2, v3, hpio, hq2⟩, hrun2⟩ :=
    exec_readPubIo (off := 0) (by simpa [emitSetReg] using codeAt_head hcRead) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitPackR0123 (dstCell := Ram.SCRATCH0) (by rw [gl_order_val]; decide)
      (by simpa [emitSetReg, Nat.add_assoc] using hcPack) f2 st2 (by omega) trivial hrun2
  have hpio' : pubIo ioSlot = some (v0, v1, v2, v3) := by
    rw [hq1] at hpio
    have ha : ((Goldilocks.ofNat ioSlot).add (Goldilocks.ofNat 0)).toNat = ioSlot := by
      rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt hioOrd]
    simpa [VmState.setReg, ha] using hpio
  have hm3 : st3.mem = memWrite st0.mem Ram.SCRATCH0 ⟨v3, v2, v1, v0, Goldilocks.zero⟩ := by
    rw [hq3, hq2, hq1]; rfl
  have hcU0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hpost))
  have hcU1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hpost))
  have hcU2 := codeAt_append_right (codeAt_append_left hpost)
  have hcU3 := codeAt_append_right hpost
  obtain ⟨f4, st4, hf4, hs4, hpc4, hm4, hrun4⟩ :=
    exec_unpackScratchLimb (limb := 3) (dst := dstBase) (by decide) (by omega)
      (by simpa [emitSetReg, emitPackR0123, emitStoreAbs] using hcU0) f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hm5, hrun5⟩ :=
    exec_unpackScratchLimb (limb := 2) (dst := dstBase + 1) (by decide) (by omega)
      (by simpa [emitSetReg, emitPackR0123, emitStoreAbs, emitLoadAbs, emitStoreR0Abs] using hcU1) f4 st4 (by omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hm6, hrun6⟩ :=
    exec_unpackScratchLimb (limb := 1) (dst := dstBase + 2) (by decide) (by omega)
      (by simpa [emitSetReg, emitPackR0123, emitStoreAbs, emitLoadAbs, emitStoreR0Abs] using hcU2) f5 st5 (by omega) trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hm7, hrun7⟩ :=
    exec_unpackScratchLimb (limb := 0) (dst := dstBase + 3) (by decide) (by omega)
      (by simpa [emitSetReg, emitPackR0123, emitStoreAbs, emitLoadAbs, emitStoreR0Abs] using hcU3) f6 st6 (by omega) trivial hrun6
  have hscr3 : st3.mem Ram.SCRATCH0 = ⟨v3, v2, v1, v0, Goldilocks.zero⟩ := by rw [hm3, memWrite_same]
  have hscr4 : st4.mem Ram.SCRATCH0 = ⟨v3, v2, v1, v0, Goldilocks.zero⟩ := by rw [hm4, memWrite_ne (by omega), hscr3]
  have hscr5 : st5.mem Ram.SCRATCH0 = ⟨v3, v2, v1, v0, Goldilocks.zero⟩ := by rw [hm5, memWrite_ne (by omega), hscr4]
  have hscr6 : st6.mem Ram.SCRATCH0 = ⟨v3, v2, v1, v0, Goldilocks.zero⟩ := by rw [hm6, memWrite_ne (by omega), hscr5]
  refine ⟨f7, st7, by omega, by omega, by omega, ⟨v0, v1, v2, v3, hpio', ?_, ?_, ?_, ?_, ?_⟩, hrun7⟩
  · rw [hm7, memWrite_ne (by omega), hm6, memWrite_ne (by omega), hm5, memWrite_ne (by omega),
      hm4, memWrite_same, hscr3]; rfl
  · rw [hm7, memWrite_ne (by omega), hm6, memWrite_ne (by omega), hm5, memWrite_same, hscr4]; rfl
  · rw [hm7, memWrite_ne (by omega), hm6, memWrite_same, hscr5]; rfl
  · rw [hm7, memWrite_same, hscr6]; rfl
  · intro a ⟨haScr, haOut⟩
    rw [hm7, memWrite_ne (by omega), hm6, memWrite_ne (by omega),
      hm5, memWrite_ne (by omega), hm4, memWrite_ne (by omega), hm3, memWrite_ne haScr]

theorem exec_emitReadPubDigest64 {pc ioBase dstBase : Nat} {d : Digest64}
    (hscr : Ram.SCRATCH0 < dstBase)
    (hioOrd : ioBase + 3 < Goldilocks.order) (hdstOrd : dstBase + 16 < Goldilocks.order)
    (hpub : ∀ k < 4, pubIo (ioBase + k) = some (digest64PairLimbs d k))
    (hcode : CodeAt prog pc (emitReadPubDigest64 ioBase dstBase)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 196) (fun _ => True)
      (fun st0 st1 =>
        DigestLimbsAt st1.mem dstBase d ∧
        MemAgreeOn (fun a => a ≠ Ram.SCRATCH0 ∧ ¬ (dstBase ≤ a ∧ a < dstBase + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hQlen : ∀ i b, (emitReadPubQuad i b).length = 49 := fun _ _ => rfl
  have hc0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hcode))
  have hc1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hcode))
  have hc2 := codeAt_append_right (codeAt_append_left hcode)
  have hc3 := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨a0, b0, c0, d0, hp0, hm00, hm01, hm02, hm03, hfr0⟩, hrun1⟩ :=
    exec_emitReadPubQuad (pc := pc) (ioSlot := ioBase) (dstBase := dstBase)
      (by omega) (by omega) (by omega) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨a1, b1, c1, d1, hp1, hm10, hm11, hm12, hm13, hfr1⟩, hrun2⟩ :=
    exec_emitReadPubQuad (pc := pc + 49) (ioSlot := ioBase + 1) (dstBase := dstBase + 4)
      (by omega) (by omega) (by omega) (by rw [hQlen] at hc1; exact hc1)
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨a2, b2, c2, d2, hp2, hm20, hm21, hm22, hm23, hfr2⟩, hrun3⟩ :=
    exec_emitReadPubQuad (pc := pc + 98) (ioSlot := ioBase + 2) (dstBase := dstBase + 8)
      (by omega) (by omega) (by omega)
      (by simp only [List.length_append, hQlen] at hc2; exact hc2)
      f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨a3, b3, c3, d3, hp3, hm30, hm31, hm32, hm33, hfr3⟩, hrun4⟩ :=
    exec_emitReadPubQuad (pc := pc + 147) (ioSlot := ioBase + 3) (dstBase := dstBase + 12)
      (by omega) (by omega) (by omega)
      (by simp only [List.length_append, hQlen] at hc3; exact hc3)
      f3 st3 (by omega) trivial hrun3
  have heq0 := Option.some.inj (hp0.symm.trans (hpub 0 (by decide)))
  have heq1 := Option.some.inj (hp1.symm.trans (hpub 1 (by decide)))
  have heq2 := Option.some.inj (hp2.symm.trans (hpub 2 (by decide)))
  have heq3 := Option.some.inj (hp3.symm.trans (hpub 3 (by decide)))
  simp only [digest64PairLimbs, Prod.mk.injEq] at heq0 heq1 heq2 heq3
  refine ⟨f4, st4, by omega, by omega, by omega, ⟨?_, ?_⟩, hrun4⟩
  · intro w hw
    have hw_c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩, hfr1 _ ⟨by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩, hfr1 _ ⟨by omega, by omega⟩]
      exact ⟨hm00.trans heq0.1, hm01.trans heq0.2.1⟩
    · rw [hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩, hfr1 _ ⟨by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩, hfr1 _ ⟨by omega, by omega⟩]
      exact ⟨hm02.trans heq0.2.2.1, hm03.trans heq0.2.2.2⟩
    · rw [hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩]
      exact ⟨hm10.trans heq1.1, hm11.trans heq1.2.1⟩
    · rw [hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega⟩, hfr2 _ ⟨by omega, by omega⟩]
      exact ⟨hm12.trans heq1.2.2.1, hm13.trans heq1.2.2.2⟩
    · rw [hfr3 _ ⟨by omega, by omega⟩, hfr3 _ ⟨by omega, by omega⟩]
      exact ⟨hm20.trans heq2.1, hm21.trans heq2.2.1⟩
    · rw [hfr3 _ ⟨by omega, by omega⟩, hfr3 _ ⟨by omega, by omega⟩]
      exact ⟨hm22.trans heq2.2.2.1, hm23.trans heq2.2.2.2⟩
    · exact ⟨hm30.trans heq3.1, hm31.trans heq3.2.1⟩
    · exact ⟨hm32.trans heq3.2.2.1, hm33.trans heq3.2.2.2⟩
  · intro a ⟨haScr, haOut⟩
    rw [hfr3 a ⟨haScr, by omega⟩, hfr2 a ⟨haScr, by omega⟩,
        hfr1 a ⟨haScr, by omega⟩, hfr0 a ⟨haScr, by omega⟩]

private theorem exec_emitReadB2Lane {pc hAddr dstBase lane : Nat}
    (hl : lane < 4) (hhOrd : hAddr < Goldilocks.order)
    (hscr : Ram.SCRATCH0 < dstBase)
    (hdstOrd : dstBase + 16 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitReadB2Lane hAddr dstBase lane)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 50) (fun _ => True)
      (fun st0 st1 =>
        let d := tape.b2Table (st0.mem hAddr).c0.toNat
        let l := digest64LaneLimbs d lane
        (st1.mem (dstBase + 2 * lane)).c0 = l.1 ∧
        (st1.mem (dstBase + 2 * lane + 1)).c0 = l.2.1 ∧
        (st1.mem (dstBase + 2 * (4 + lane))).c0 = l.2.2.1 ∧
        (st1.mem (dstBase + 2 * (4 + lane) + 1)).c0 = l.2.2.2 ∧
        MemAgreeOn (fun a => a ≠ Ram.SCRATCH0 ∧
          a ≠ dstBase + 2 * lane ∧ a ≠ dstBase + 2 * lane + 1 ∧
          a ≠ dstBase + 2 * (4 + lane) ∧ a ≠ dstBase + 2 * (4 + lane) + 1) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsplit : emitReadB2Lane hAddr dstBase lane =
      (emitLoadAbs hAddr ++ [insB2ReadOutLane lane] ++ emitPackR0123 Ram.SCRATCH0) ++
      ((emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 3] ++ emitStoreR0Abs (dstBase + 2 * lane)) ++
       (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (dstBase + 2 * lane + 1)) ++
       (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (dstBase + 2 * (4 + lane))) ++
       (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb 0] ++ emitStoreR0Abs (dstBase + 2 * (4 + lane) + 1))) := by
    simp [emitReadB2Lane, List.append_assoc]
  rw [hsplit] at hcode
  have hpre := codeAt_append_left hcode
  have hpost := codeAt_append_right hcode
  have ⟨hcLd, hcLane, hcPack⟩ := codeAt_concat_three hpre
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hhOrd hcLd fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_b2ReadOutLane lane hl (by simpa [emitLoadAbs, emitSetReg] using codeAt_head hcLane) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitPackR0123 (dstCell := Ram.SCRATCH0) (by rw [gl_order_val]; decide)
      (by simpa [emitLoadAbs, emitSetReg, Nat.add_assoc] using hcPack) f2 st2 (by omega) trivial hrun2
  have hm3 : st3.mem = memWrite st0.mem Ram.SCRATCH0
      ⟨(digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.2.2,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.2.1,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.1,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).1,
       Goldilocks.zero⟩ := by
    rw [hq3, hq2, hq1]
  have hcU0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hpost))
  have hcU1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hpost))
  have hcU2 := codeAt_append_right (codeAt_append_left hpost)
  have hcU3 := codeAt_append_right hpost
  obtain ⟨f4, st4, hf4, hs4, hpc4, hm4, hrun4⟩ :=
    exec_unpackScratchLimb (limb := 3) (dst := dstBase + 2 * lane) (by decide) (by omega)
      (by simpa [emitLoadAbs, emitSetReg, emitPackR0123, emitStoreAbs] using hcU0) f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hm5, hrun5⟩ :=
    exec_unpackScratchLimb (limb := 2) (dst := dstBase + 2 * lane + 1) (by decide) (by omega)
      (by simpa [emitLoadAbs, emitSetReg, emitPackR0123, emitStoreAbs, emitStoreR0Abs] using hcU1) f4 st4 (by omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hm6, hrun6⟩ :=
    exec_unpackScratchLimb (limb := 1) (dst := dstBase + 2 * (4 + lane)) (by decide) (by omega)
      (by simpa [emitLoadAbs, emitSetReg, emitPackR0123, emitStoreAbs, emitStoreR0Abs] using hcU2) f5 st5 (by omega) trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hm7, hrun7⟩ :=
    exec_unpackScratchLimb (limb := 0) (dst := dstBase + 2 * (4 + lane) + 1) (by decide) (by omega)
      (by simpa [emitLoadAbs, emitSetReg, emitPackR0123, emitStoreAbs, emitStoreR0Abs] using hcU3) f6 st6 (by omega) trivial hrun6
  have hscr3 : st3.mem Ram.SCRATCH0 =
      ⟨(digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.2.2,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.2.1,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.1,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).1,
       Goldilocks.zero⟩ := by rw [hm3, memWrite_same]
  have hscr4 : st4.mem Ram.SCRATCH0 = st3.mem Ram.SCRATCH0 := by rw [hm4, memWrite_ne (by omega)]
  have hscr5 : st5.mem Ram.SCRATCH0 = st3.mem Ram.SCRATCH0 := by rw [hm5, memWrite_ne (by omega), hscr4]
  have hscr6 : st6.mem Ram.SCRATCH0 = st3.mem Ram.SCRATCH0 := by rw [hm6, memWrite_ne (by omega), hscr5]
  refine ⟨f7, st7, by omega, by omega, by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, hrun7⟩
  · rw [hm7, memWrite_ne (by omega), hm6, memWrite_ne (by omega), hm5, memWrite_ne (by omega),
      hm4, memWrite_same, hscr3]; rfl
  · rw [hm7, memWrite_ne (by omega), hm6, memWrite_ne (by omega), hm5, memWrite_same, hscr4, hscr3]; rfl
  · rw [hm7, memWrite_ne (by omega), hm6, memWrite_same, hscr5, hscr3]; rfl
  · rw [hm7, memWrite_same, hscr6, hscr3]; rfl
  · intro a ⟨haS, ha0, ha1, ha2, ha3⟩
    rw [hm7, memWrite_ne ha3, hm6, memWrite_ne ha2, hm5, memWrite_ne ha1,
      hm4, memWrite_ne ha0, hm3, memWrite_ne haS]

theorem exec_emitReadB2Digest64 {pc hAddr dstBase : Nat}
    (hhOrd : hAddr < Goldilocks.order)
    (hscr : Ram.SCRATCH0 < dstBase)
    (hdstOrd : dstBase + 16 < Goldilocks.order)
    (hhDisj : hAddr ≠ Ram.SCRATCH0 ∧ ¬ (dstBase ≤ hAddr ∧ hAddr < dstBase + 16))
    (hcode : CodeAt prog pc (emitReadB2Digest64 hAddr dstBase)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 200) (fun _ => True)
      (fun st0 st1 =>
        DigestLimbsAt st1.mem dstBase (tape.b2Table (st0.mem hAddr).c0.toNat) ∧
        MemAgreeOn (fun a => a ≠ Ram.SCRATCH0 ∧ ¬ (dstBase ≤ a ∧ a < dstBase + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hLlen : ∀ l, (emitReadB2Lane hAddr dstBase l).length = 50 := fun _ => rfl
  have hc0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hcode))
  have hc1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hcode))
  have hc2 := codeAt_append_right (codeAt_append_left hcode)
  have hc3 := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨h0a, h0b, h0c, h0d, hfr0⟩, hrun1⟩ :=
    exec_emitReadB2Lane (lane := 0) (by decide) hhOrd hscr hdstOrd hc0 fuel st0 hpc trivial hrun0
  have hh1 : st1.mem hAddr = st0.mem hAddr :=
    hfr0 hAddr ⟨hhDisj.1, by omega, by omega, by omega, by omega⟩
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨h1a, h1b, h1c, h1d, hfr1⟩, hrun2⟩ :=
    exec_emitReadB2Lane (lane := 1) (by decide) hhOrd hscr hdstOrd
      (by rw [hLlen] at hc1; exact hc1) f1 st1 hpc1 trivial hrun1
  have hh2 : st2.mem hAddr = st0.mem hAddr :=
    (hfr1 hAddr ⟨hhDisj.1, by omega, by omega, by omega, by omega⟩).trans hh1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨h2a, h2b, h2c, h2d, hfr2⟩, hrun3⟩ :=
    exec_emitReadB2Lane (lane := 2) (by decide) hhOrd hscr hdstOrd
      (by simp only [List.length_append, hLlen] at hc2; exact hc2) f2 st2 (by omega) trivial hrun2
  have hh3 : st3.mem hAddr = st0.mem hAddr :=
    (hfr2 hAddr ⟨hhDisj.1, by omega, by omega, by omega, by omega⟩).trans hh2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨h3a, h3b, h3c, h3d, hfr3⟩, hrun4⟩ :=
    exec_emitReadB2Lane (lane := 3) (by decide) hhOrd hscr hdstOrd
      (by simp only [List.length_append, hLlen] at hc3; exact hc3) f3 st3 (by omega) trivial hrun3
  rw [hh1] at h1a h1b h1c h1d
  rw [hh2] at h2a h2b h2c h2d
  rw [hh3] at h3a h3b h3c h3d
  refine ⟨f4, st4, by omega, by omega, by omega, ⟨?_, ?_⟩, hrun4⟩
  · intro w hw
    have hw_c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr1 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr1 _ ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact ⟨h0a, h0b⟩
    · rw [hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact ⟨h1a, h1b⟩
    · rw [hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact ⟨h2a, h2b⟩
    · exact ⟨h3a, h3b⟩
    · rw [hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr1 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr1 _ ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact ⟨h0c, h0d⟩
    · rw [hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr2 _ ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact ⟨h1c, h1d⟩
    · rw [hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩,
          hfr3 _ ⟨by omega, by omega, by omega, by omega, by omega⟩]
      exact ⟨h2c, h2d⟩
    · exact ⟨h3c, h3d⟩
  · intro a ⟨haS, haOut⟩
    rw [hfr3 a ⟨haS, by omega, by omega, by omega, by omega⟩,
        hfr2 a ⟨haS, by omega, by omega, by omega, by omega⟩,
        hfr1 a ⟨haS, by omega, by omega, by omega, by omega⟩,
        hfr0 a ⟨haS, by omega, by omega, by omega, by omega⟩]

private theorem exec_emitAssertScratchLimbEq {pc limb expAddr failPc : Nat}
    (hl : limb < 5) (hexpOrd : expAddr < Goldilocks.order)
    (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitAssertScratchLimbEq limb expAddr failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9) (fun _ => True)
      (fun st0 st1 =>
        (st0.mem expAddr).c0 = ext5GetLimb (st0.mem Ram.SCRATCH0) limb ∧
        st1.mem = st0.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsplit : emitAssertScratchLimbEq limb expAddr failPc =
      (emitLoadAbs Ram.SCRATCH0 ++ [insExt5GetLimb limb, insMovFromR0 2]) ++
      (emitLoadAbs expAddr ++ [insBne 2 failPc]) := by
    simp [emitAssertScratchLimbEq, List.append_assoc]
  rw [hsplit] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs (by rw [gl_order_val]; decide) (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_ext5GetLimb limb hl (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_append_right hA))
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_append_right hA)))
      f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r2 = ext5GetLimb (st0.mem Ram.SCRATCH0) limb ∧ st3.mem = st0.mem := by
    rw [hq3, hq2, hq1]; exact ⟨rfl, rfl⟩
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitLoadAbs hexpOrd (by simpa [emitLoadAbs, emitSetReg] using codeAt_append_left hB)
      f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨heq, hq5⟩, hrun5⟩ :=
    exec_bne_fail (rs := 2) (by decide) hf
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_append_right hB))
      f4 st4 (by omega) trivial hrun4
  have hEq0 : (st0.mem expAddr).c0 = ext5GetLimb (st0.mem Ram.SCRATCH0) limb := by
    rw [hq4] at heq; simpa [VmState.getReg, hs3_eq.1, hs3_eq.2] using heq
  have hm5 : st5.mem = st0.mem := by rw [hq5, hq4, hs3_eq.2]
  exact ⟨f5, st5, by omega, by omega, by omega, ⟨hEq0, hm5⟩, hrun5⟩

private theorem exec_emitAssertB2LaneEq {pc hAddr expBase lane failPc : Nat}
    (hl : lane < 4) (hhOrd : hAddr < Goldilocks.order)
    (hscr : Ram.SCRATCH0 < expBase)
    (hexpOrd : expBase + 16 < Goldilocks.order) (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitAssertB2LaneEq hAddr expBase lane failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 50) (fun _ => True)
      (fun st0 st1 =>
        let l := digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane
        (st0.mem (expBase + 2 * lane)).c0 = l.1 ∧
        (st0.mem (expBase + 2 * lane + 1)).c0 = l.2.1 ∧
        (st0.mem (expBase + 2 * (4 + lane))).c0 = l.2.2.1 ∧
        (st0.mem (expBase + 2 * (4 + lane) + 1)).c0 = l.2.2.2 ∧
        MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hsplit : emitAssertB2LaneEq hAddr expBase lane failPc =
      (emitLoadAbs hAddr ++ [insB2ReadOutLane lane] ++ emitPackR0123 Ram.SCRATCH0) ++
      (emitAssertScratchLimbEq 3 (expBase + 2 * lane) failPc ++
       emitAssertScratchLimbEq 2 (expBase + 2 * lane + 1) failPc ++
       emitAssertScratchLimbEq 1 (expBase + 2 * (4 + lane)) failPc ++
       emitAssertScratchLimbEq 0 (expBase + 2 * (4 + lane) + 1) failPc) := by
    simp [emitAssertB2LaneEq, List.append_assoc]
  rw [hsplit] at hcode
  have hpre := codeAt_append_left hcode
  have hpost := codeAt_append_right hcode
  have ⟨hcLd, hcLane, hcPack⟩ := codeAt_concat_three hpre
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hhOrd hcLd fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_b2ReadOutLane lane hl (by simpa [emitLoadAbs, emitSetReg] using codeAt_head hcLane) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitPackR0123 (dstCell := Ram.SCRATCH0) (by rw [gl_order_val]; decide)
      (by simpa [emitLoadAbs, emitSetReg, Nat.add_assoc] using hcPack) f2 st2 (by omega) trivial hrun2
  have hm3 : st3.mem = memWrite st0.mem Ram.SCRATCH0
      ⟨(digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.2.2,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.2.1,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).2.1,
       (digest64LaneLimbs (tape.b2Table (st0.mem hAddr).c0.toNat) lane).1,
       Goldilocks.zero⟩ := by
    rw [hq3, hq2, hq1]
  have hL3 : (emitLoadAbs hAddr).length = 3 := rfl
  have hP10 : (emitPackR0123 Ram.SCRATCH0).length = 10 := rfl
  have hSlen : ∀ l a, (emitAssertScratchLimbEq l a failPc).length = 9 := fun _ _ => rfl
  have hcA0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hpost))
  have hcA1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hpost))
  have hcA2 := codeAt_append_right (codeAt_append_left hpost)
  have hcA3 := codeAt_append_right hpost
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨he0, hm4⟩, hrun4⟩ :=
    exec_emitAssertScratchLimbEq (pc := pc + 14) (limb := 3) (expAddr := expBase + 2 * lane)
      (by decide) (by omega) hf
      (by simp only [List.length_append, List.length_cons, List.length_nil, hL3, hP10] at hcA0; exact hcA0)
      f3 st3 (by omega) trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨he1, hm5⟩, hrun5⟩ :=
    exec_emitAssertScratchLimbEq (pc := pc + 23) (limb := 2) (expAddr := expBase + 2 * lane + 1)
      (by decide) (by omega) hf
      (by simp only [List.length_append, List.length_cons, List.length_nil, hL3, hP10, hSlen] at hcA1; exact hcA1)
      f4 st4 (by omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨he2, hm6⟩, hrun6⟩ :=
    exec_emitAssertScratchLimbEq (pc := pc + 32) (limb := 1) (expAddr := expBase + 2 * (4 + lane))
      (by decide) (by omega) hf
      (by simp only [List.length_append, List.length_cons, List.length_nil, hL3, hP10, hSlen] at hcA2; exact hcA2)
      f5 st5 (by omega) trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨he3, hm7⟩, hrun7⟩ :=
    exec_emitAssertScratchLimbEq (pc := pc + 41) (limb := 0) (expAddr := expBase + 2 * (4 + lane) + 1)
      (by decide) (by omega) hf
      (by simp only [List.length_append, List.length_cons, List.length_nil, hL3, hP10, hSlen] at hcA3; exact hcA3)
      f6 st6 (by omega) trivial hrun6
  rw [hm4] at he1 hm5; rw [hm5] at he2 hm6; rw [hm6] at he3 hm7
  rw [hm3, memWrite_same, memWrite_ne (by omega)] at he0 he1 he2 he3
  refine ⟨f7, st7, by omega, by omega, by omega, ⟨he0, he1, he2, he3, ?_⟩, hrun7⟩
  intro a ha; rw [hm7, hm3, memWrite_ne ha]

/-- **Exact Digest Authentication Theorem (`exec_emitAssertB2EqLimbs`):**
If `mem[expBase .. +15]` holds the 16 `u32` limbs of `expected : Digest64`, then passing
`emitAssertB2EqLimbs hAddr expBase failPc` forces `tape.b2Table (mem[hAddr].c0.toNat) = expected`! -/
theorem exec_emitAssertB2EqLimbs {pc hAddr expBase failPc : Nat}
    {expected : Digest64}
    (hhOrd : hAddr < Goldilocks.order)
    (hhNeScr : hAddr ≠ Ram.SCRATCH0)
    (hscr : Ram.SCRATCH0 < expBase)
    (hexpOrd : expBase + 16 < Goldilocks.order) (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitAssertB2EqLimbs hAddr expBase failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 200)
      (fun st => DigestLimbsAt st.mem expBase expected)
      (fun st0 st1 =>
        tape.b2Table (st0.mem hAddr).c0.toNat = expected ∧
        MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st1.mem) := by
  intro fuel st0 hpc hExp hrun0
  have hLlen : ∀ l, (emitAssertB2LaneEq hAddr expBase l failPc).length = 50 := fun _ => rfl
  have hc0 := codeAt_append_left (codeAt_append_left (codeAt_append_left hcode))
  have hc1 := codeAt_append_right (codeAt_append_left (codeAt_append_left hcode))
  have hc2 := codeAt_append_right (codeAt_append_left hcode)
  have hc3 := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨h0a, h0b, h0c, h0d, hfr0⟩, hrun1⟩ :=
    exec_emitAssertB2LaneEq (lane := 0) (by decide) hhOrd hscr hexpOrd hf hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨h1a, h1b, h1c, h1d, hfr1⟩, hrun2⟩ :=
    exec_emitAssertB2LaneEq (lane := 1) (by decide) hhOrd hscr hexpOrd hf
      (by rw [hLlen] at hc1; exact hc1) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨h2a, h2b, h2c, h2d, hfr2⟩, hrun3⟩ :=
    exec_emitAssertB2LaneEq (lane := 2) (by decide) hhOrd hscr hexpOrd hf
      (by simp only [List.length_append, hLlen] at hc2; exact hc2) f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨h3a, h3b, h3c, h3d, hfr3⟩, hrun4⟩ :=
    exec_emitAssertB2LaneEq (lane := 3) (by decide) hhOrd hscr hexpOrd hf
      (by simp only [List.length_append, hLlen] at hc3; exact hc3) f3 st3 (by omega) trivial hrun3
  have hm1 : MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st1.mem := hfr0
  have hm2 : MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st2.mem := memAgreeOn_trans hm1 hfr1
  have hm3 : MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st3.mem := memAgreeOn_trans hm2 hfr2
  have hm4 : MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st4.mem := memAgreeOn_trans hm3 hfr3
  have hLimbsActual : DigestLimbsAt st0.mem expBase (tape.b2Table (st0.mem hAddr).c0.toNat) := by
    intro w hw
    have hw_c : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0a, h0b⟩
    · rw [hm1 _ hhNeScr, hm1 _ (by omega)] at h1a
      rw [hm1 _ hhNeScr, hm1 _ (by omega)] at h1b
      exact ⟨h1a, h1b⟩
    · rw [hm2 _ hhNeScr, hm2 _ (by omega)] at h2a
      rw [hm2 _ hhNeScr, hm2 _ (by omega)] at h2b
      exact ⟨h2a, h2b⟩
    · rw [hm3 _ hhNeScr, hm3 _ (by omega)] at h3a
      rw [hm3 _ hhNeScr, hm3 _ (by omega)] at h3b
      exact ⟨h3a, h3b⟩
    · exact ⟨h0c, h0d⟩
    · rw [hm1 _ hhNeScr, hm1 _ (by omega)] at h1c
      rw [hm1 _ hhNeScr, hm1 _ (by omega)] at h1d
      exact ⟨h1c, h1d⟩
    · rw [hm2 _ hhNeScr, hm2 _ (by omega)] at h2c
      rw [hm2 _ hhNeScr, hm2 _ (by omega)] at h2d
      exact ⟨h2c, h2d⟩
    · rw [hm3 _ hhNeScr, hm3 _ (by omega)] at h3c
      rw [hm3 _ hhNeScr, hm3 _ (by omega)] at h3d
      exact ⟨h3c, h3d⟩
  exact ⟨f4, st4, by omega, by omega, by omega,
    ⟨digest64_eq_of_limbs hLimbsActual hExp, hm4⟩, hrun4⟩

theorem exec_emitLoadIdx {pc base idxAddr : Nat}
    (hidxOrd : idxAddr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadIdx base idxAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6)
      (fun st => (st.mem idxAddr).c0.toNat + base < Goldilocks.order)
      (fun st0 st1 =>
        let addr := (st0.mem idxAddr).c0.toNat + base
        addr < memSize ∧
        st1.e = st0.mem addr ∧ st1.r0 = (st0.mem addr).c0 ∧
        st1.mem = st0.mem ∧ st1.r2 = st0.r2 ∧ st1.r3 = st0.r3) := by
  intro fuel st0 hpc hOrd hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs hidxOrd (codeAt_append_left hcode) fuel st0 hpc trivial hrun0
  have htail := codeAt_append_right hcode
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_addi base (by simpa [emitLoadAbs, emitSetReg] using codeAt_head htail) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 1 (by decide) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail htail))
      f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r1 = (st0.mem idxAddr).c0.add (Goldilocks.ofNat base) ∧
      st3.mem = st0.mem ∧ st3.r2 = st0.r2 ∧ st3.r3 = st0.r3 := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hMem4, hq4⟩, hrun4⟩ :=
    exec_loadMem (off := 0)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail htail)))
      f3 st3 hpc3 trivial hrun3
  have haddr : (((st0.mem idxAddr).c0.add (Goldilocks.ofNat base)).add (Goldilocks.ofNat 0)).toNat =
      (st0.mem idxAddr).c0.toNat + base := by
    rw [gl_ofNat_zero, gl_add_zero, gl_add_toNat_of_lt]
    · rw [gl_toNat_ofNat_of_lt (by omega)]
    · rw [gl_toNat_ofNat_of_lt (by omega)]; exact hOrd
  have hst4 : (st0.mem idxAddr).c0.toNat + base < memSize ∧
      st4.e = st0.mem ((st0.mem idxAddr).c0.toNat + base) ∧
      st4.r0 = (st0.mem ((st0.mem idxAddr).c0.toNat + base)).c0 ∧
      st4.mem = st0.mem ∧ st4.r2 = st0.r2 ∧ st4.r3 = st0.r3 := by
    rw [hs3_eq.1, haddr] at hMem4
    rw [hq4, hs3_eq.1, hs3_eq.2.1, hs3_eq.2.2.1, hs3_eq.2.2.2, haddr]
    exact ⟨hMem4, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨f4, st4, by omega, by omega, by omega, hst4, hrun4⟩

theorem exec_emitStoreR0IdxFrom {pc base idxAddr valAddr : Nat}
    (hidxOrd : idxAddr < Goldilocks.order)
    (hvalOrd : valAddr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitStoreR0IdxFrom base idxAddr valAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 12)
      (fun st => (st.mem idxAddr).c0.toNat + base < Goldilocks.order)
      (fun st0 st1 =>
        let addr := (st0.mem idxAddr).c0.toNat + base
        addr < memSize ∧
        st1.mem = memWrite st0.mem addr (GoldilocksExt5.embed (st0.mem valAddr).c0) ∧
        st1.r3 = st0.r3) := by
  intro fuel st0 hpc hOrd hrun0
  have hsp : emitStoreR0IdxFrom base idxAddr valAddr =
      (emitLoadAbs idxAddr ++ [insAddi base, insMovFromR0 2]) ++
      (emitLoadAbs valAddr ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0]) := by
    simp [emitStoreR0IdxFrom, List.append_assoc]
  rw [hsp] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs hidxOrd (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_addi base (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_append_right hA))
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_append_right hA)))
      f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r2 = (st0.mem idxAddr).c0.add (Goldilocks.ofNat base) ∧
      st3.mem = st0.mem ∧ st3.r3 = st0.r3 := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitLoadAbs hvalOrd (by simpa [emitLoadAbs, emitSetReg] using codeAt_append_left hB)
      f3 st3 (by omega) trivial hrun3
  have hBt := codeAt_append_right hB
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_ext5FromR0 (by simpa [emitLoadAbs, emitSetReg] using codeAt_head hBt) f4 st4 (by omega) trivial hrun4
  have hs5_eq : st5.e = GoldilocksExt5.embed (st0.mem valAddr).c0 ∧
      st5.r2 = (st0.mem idxAddr).c0.add (Goldilocks.ofNat base) ∧
      st5.mem = st0.mem ∧ st5.r3 = st0.r3 := by
    rw [hq5, hq4]; exact ⟨by rw [hs3_eq.2.1], hs3_eq.1, hs3_eq.2.1, hs3_eq.2.2⟩
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_movToR0 2 (by decide) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail hBt))
      f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_movFromR0 1 (by decide)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail hBt)))
      f6 st6 hpc6 trivial hrun6
  have hs7_eq : st7.r1 = (st0.mem idxAddr).c0.add (Goldilocks.ofNat base) ∧
      st7.e = GoldilocksExt5.embed (st0.mem valAddr).c0 ∧
      st7.mem = st0.mem ∧ st7.r3 = st0.r3 := by
    rw [hq7, hq6]; exact ⟨hs5_eq.2.1, hs5_eq.1, hs5_eq.2.2.1, hs5_eq.2.2.2⟩
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨hMem8, hq8⟩, hrun8⟩ :=
    exec_storeMem (off := 0)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hBt))))
      f7 st7 hpc7 trivial hrun7
  have haddr : (((st0.mem idxAddr).c0.add (Goldilocks.ofNat base)).add (Goldilocks.ofNat 0)).toNat =
      (st0.mem idxAddr).c0.toNat + base := by
    rw [gl_ofNat_zero, gl_add_zero, gl_add_toNat_of_lt]
    · rw [gl_toNat_ofNat_of_lt (by omega)]
    · rw [gl_toNat_ofNat_of_lt (by omega)]; exact hOrd
  have hst8 : (st0.mem idxAddr).c0.toNat + base < memSize ∧
      st8.mem = memWrite st0.mem ((st0.mem idxAddr).c0.toNat + base)
        (GoldilocksExt5.embed (st0.mem valAddr).c0) ∧ st8.r3 = st0.r3 := by
    rw [hs7_eq.1, haddr] at hMem8
    rw [hq8, hs7_eq.1, hs7_eq.2.1, hs7_eq.2.2.1, hs7_eq.2.2.2, haddr]
    exact ⟨hMem8, rfl, rfl⟩
  exact ⟨f8, st8, by omega, by omega, by omega, hst8, hrun8⟩

theorem exec_emitLoadCm {pc circMetaBase ciAddr field : Nat}
    (hciOrd : ciAddr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadCm circMetaBase ciAddr field)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6)
      (fun st => 16 * (st.mem ciAddr).c0.toNat + (circMetaBase + field) < Goldilocks.order)
      (fun st0 st1 =>
        let addr := 16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field)
        addr < memSize ∧
        st1.e = st0.mem addr ∧ st1.r0 = (st0.mem addr).c0 ∧
        st1.mem = st0.mem ∧ st1.r2 = st0.r2 ∧ st1.r3 = st0.r3) := by
  intro fuel st0 hpc hOrd hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs hciOrd (codeAt_append_left hcode) fuel st0 hpc trivial hrun0
  have ht := codeAt_append_right hcode
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_scaleR0 16 (circMetaBase + field) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head ht)
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 1 (by decide) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail ht))
      f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r1 = ((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).add
      (Goldilocks.ofNat (circMetaBase + field)) ∧
      st3.mem = st0.mem ∧ st3.r2 = st0.r2 ∧ st3.r3 = st0.r3 := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hMem4, hq4⟩, hrun4⟩ :=
    exec_loadMem (off := 0)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail ht)))
      f3 st3 hpc3 trivial hrun3
  have haddr : ((((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).add
      (Goldilocks.ofNat (circMetaBase + field))).add (Goldilocks.ofNat 0)).toNat =
      16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field) := by
    rw [gl_ofNat_zero, gl_add_zero]
    have hm : ((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).toNat = 16 * (st0.mem ciAddr).c0.toNat := by
      rw [gl_mul_toNat_of_lt]
      · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
      · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]; omega
    rw [gl_add_toNat_of_lt]
    · rw [hm, gl_toNat_ofNat_of_lt (by omega)]
    · rw [hm, gl_toNat_ofNat_of_lt (by omega)]; exact hOrd
  have hst4 : 16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field) < memSize ∧
      st4.e = st0.mem (16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field)) ∧
      st4.r0 = (st0.mem (16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field))).c0 ∧
      st4.mem = st0.mem ∧ st4.r2 = st0.r2 ∧ st4.r3 = st0.r3 := by
    rw [hs3_eq.1, haddr] at hMem4
    rw [hq4, hs3_eq.1, hs3_eq.2.1, hs3_eq.2.2.1, hs3_eq.2.2.2, haddr]
    exact ⟨hMem4, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨f4, st4, by omega, by omega, by omega, hst4, hrun4⟩

theorem exec_emitStoreCm {pc circMetaBase ciAddr field valAddr : Nat}
    (hciOrd : ciAddr < Goldilocks.order)
    (hvalOrd : valAddr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitStoreCm circMetaBase ciAddr field valAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 12)
      (fun st => 16 * (st.mem ciAddr).c0.toNat + (circMetaBase + field) < Goldilocks.order)
      (fun st0 st1 =>
        let addr := 16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field)
        addr < memSize ∧
        st1.mem = memWrite st0.mem addr (GoldilocksExt5.embed (st0.mem valAddr).c0) ∧
        st1.r3 = st0.r3) := by
  intro fuel st0 hpc hOrd hrun0
  have hsp : emitStoreCm circMetaBase ciAddr field valAddr =
      (emitLoadAbs ciAddr ++ [insScaleR0 16 (circMetaBase + field), insMovFromR0 2]) ++
      (emitLoadAbs valAddr ++ [insExt5FromR0, insMovToR0 2, insMovFromR0 1, insStoreMem 0]) := by
    simp [emitStoreCm, List.append_assoc]
  rw [hsp] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs hciOrd (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_scaleR0 16 (circMetaBase + field)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_append_right hA))
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_append_right hA)))
      f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r2 = ((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).add
      (Goldilocks.ofNat (circMetaBase + field)) ∧ st3.mem = st0.mem ∧ st3.r3 = st0.r3 := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitLoadAbs hvalOrd (by simpa [emitLoadAbs, emitSetReg] using codeAt_append_left hB)
      f3 st3 (by omega) trivial hrun3
  have hBt := codeAt_append_right hB
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_ext5FromR0 (by simpa [emitLoadAbs, emitSetReg] using codeAt_head hBt) f4 st4 (by omega) trivial hrun4
  have hs5_eq : st5.e = GoldilocksExt5.embed (st0.mem valAddr).c0 ∧
      st5.r2 = ((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).add
        (Goldilocks.ofNat (circMetaBase + field)) ∧
      st5.mem = st0.mem ∧ st5.r3 = st0.r3 := by
    rw [hq5, hq4]; exact ⟨by rw [hs3_eq.2.1], hs3_eq.1, hs3_eq.2.1, hs3_eq.2.2⟩
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_movToR0 2 (by decide) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail hBt))
      f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_movFromR0 1 (by decide)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail hBt)))
      f6 st6 hpc6 trivial hrun6
  have hs7_eq : st7.r1 = ((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).add
        (Goldilocks.ofNat (circMetaBase + field)) ∧
      st7.e = GoldilocksExt5.embed (st0.mem valAddr).c0 ∧
      st7.mem = st0.mem ∧ st7.r3 = st0.r3 := by
    rw [hq7, hq6]; exact ⟨hs5_eq.2.1, hs5_eq.1, hs5_eq.2.2.1, hs5_eq.2.2.2⟩
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨hMem8, hq8⟩, hrun8⟩ :=
    exec_storeMem (off := 0)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hBt))))
      f7 st7 hpc7 trivial hrun7
  have haddr : ((((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).add
      (Goldilocks.ofNat (circMetaBase + field))).add (Goldilocks.ofNat 0)).toNat =
      16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field) := by
    rw [gl_ofNat_zero, gl_add_zero]
    have hm : ((Goldilocks.ofNat 16).mul (st0.mem ciAddr).c0).toNat = 16 * (st0.mem ciAddr).c0.toNat := by
      rw [gl_mul_toNat_of_lt]
      · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
      · rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]; omega
    rw [gl_add_toNat_of_lt]
    · rw [hm, gl_toNat_ofNat_of_lt (by omega)]
    · rw [hm, gl_toNat_ofNat_of_lt (by omega)]; exact hOrd
  have hst8 : 16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field) < memSize ∧
      st8.mem = memWrite st0.mem (16 * (st0.mem ciAddr).c0.toNat + (circMetaBase + field))
        (GoldilocksExt5.embed (st0.mem valAddr).c0) ∧ st8.r3 = st0.r3 := by
    rw [hs7_eq.1, haddr] at hMem8
    rw [hq8, hs7_eq.1, hs7_eq.2.1, hs7_eq.2.2.1, hs7_eq.2.2.2, haddr]
    exact ⟨hMem8, rfl, rfl⟩
  exact ⟨f8, st8, by omega, by omega, by omega, hst8, hrun8⟩

end MacroRules

end Cryptix.CertiWHIR.Exec.Hop3Rom
