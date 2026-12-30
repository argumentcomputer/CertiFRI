import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.ScheduleEmit
import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.MerklePruned

/-!
# Forward-Elimination Step Library & Front-Cursor / Envelope Framing (`StepLib`)

Provides:
1. One-line forward-elimination lemmas (`elim_*`) for every `WhirVerFsm` opcode (`0..38`)
   and compound idioms (`incMem`, `copyReg`, `storeIdxFrom`, `storeIdxE`, `call_ret`, `horner`),
   so downstream subroutine & phase proofs never unfold `fsmStep` or `runWhirVerFsmFuel`.
2. Front-cursor framing (`HasFrontPrefix`), exact roundtrip theorems for
   `TwoCursor.{init, finish, readFrontBytes, readFrontU64, readFrontBase, readFrontExt5, readFrontDigest64}`,
   plus `packAirEnvelope` / `unpackAirEnvelope` / `extractWhirRoot0`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Arithmetic Micro-Helpers for `WhirVerFsm` Addresses & Immediates -/

theorem gl_lt_order_of_le_65536 {a : Nat} (ha : a ≤ 65536) : a < Goldilocks.order := by
  unfold Goldilocks.order; omega

theorem gl_addr_abs {addr : Nat} (ha : addr < Goldilocks.order) (a0 : Goldilocks) :
    ((Goldilocks.ofNat addr).add ((Goldilocks.ofNat 0).mul a0)).toNat = addr := by
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_zero_mul, gl_add_zero]
  exact gl_toNat_ofNat_lt ha

theorem gl_addr_idx {base : Nat} {a0 : Goldilocks} (hsum : base + a0.toNat < Goldilocks.order) :
    ((Goldilocks.ofNat base).add ((Goldilocks.ofNat 1).mul a0)).toNat = base + a0.toNat := by
  rw [show Goldilocks.ofNat 1 = Goldilocks.one from rfl, gl_one_mul]
  conv_lhs => rw [← gl_ofNat_toNat a0, gl_ofNat_add]
  exact gl_toNat_ofNat_lt hsum

theorem gl_addr_add {base : Nat} {x : Goldilocks} (hsum : base + x.toNat < Goldilocks.order) :
    ((Goldilocks.ofNat base).add x).toNat = base + x.toNat := by
  conv_lhs => rw [← gl_ofNat_toNat x, gl_ofNat_add]
  exact gl_toNat_ofNat_lt hsum

theorem gl_add_pNeg1 (a : Goldilocks) :
    a.add (Goldilocks.ofNat pNeg1) = a.sub Goldilocks.one := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_sub, gl_toZMod_one]
  change a.toZMod + glNegOne.toZMod = a.toZMod - 1
  rw [gl_toZMod_negOne]; ring

theorem gl_add_pNeg4 (a : Goldilocks) :
    a.add (Goldilocks.ofNat pNeg4) = a.sub (Goldilocks.ofNat 4) := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat]
  have hp : ((pNeg4 : Nat) : ZMod Goldilocks.order) = (-4 : ZMod Goldilocks.order) := by decide
  rw [hp]; ring

theorem gl_regLin_sub_reg (a b : Goldilocks) :
    (a.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat pNeg1).mul b) = a.sub b := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_sub,
    show (Goldilocks.ofNat 0).toZMod = 0 from gl_toZMod_zero]
  change (a.toZMod + 0) + glNegOne.toZMod * b.toZMod = a.toZMod - b.toZMod
  rw [gl_toZMod_negOne]; ring

theorem gl_regLin_inv2 (a : Goldilocks) :
    (a.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat pInv2M1).mul a) = a.mul inv2Base := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_mul,
    show (Goldilocks.ofNat 0).toZMod = 0 from gl_toZMod_zero, toZMod_ofNat]
  have h1 : (1 : ZMod Goldilocks.order) + (pInv2M1 : ZMod Goldilocks.order) = inv2Base.toZMod := by
    decide
  calc (a.toZMod + 0) + (pInv2M1 : ZMod Goldilocks.order) * a.toZMod
      = a.toZMod * (1 + (pInv2M1 : ZMod Goldilocks.order)) := by ring
    _ = a.toZMod * inv2Base.toZMod := by rw [h1]

theorem ext5_add_embed_pNeg1_mul (a b : GoldilocksExt5) :
    a.add ((GoldilocksExt5.embed (Goldilocks.ofNat pNeg1)).mul b) = a.sub b :=
  ext5_add_negOne_mul a b

theorem ext5_foldPair_eq (a b y : GoldilocksExt5) :
    ((b.sub a).mul y).add a = foldPair y a b := by
  unfold foldPair
  apply toModel_injective
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub,
    ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one]
  ring

theorem ext5_pwTerm_eq (sj y : GoldilocksExt5) :
    (sj.mul (y.sub GoldilocksExt5.one)).add GoldilocksExt5.one =
      (GoldilocksExt5.one.sub sj).add (sj.mul y) := by
  apply toModel_injective
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one,
    ext5_toModel_add, ext5_toModel_sub, ext5_toModel_mul, ext5_toModel_one]
  ring

/-! ## 2. Forward-Elimination Step Lemmas (`op = 0..38`) -/

section StepElim

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

theorem elim_loadE_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLoadE addr 0 0 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := s.mem addr } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op0 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_loadE_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLoadE base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := s.mem (base + s.a0.toNat) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op0 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_loadY_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLoadY addr 0 0 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, y := s.mem addr } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op1 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_loadY_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLoadY base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, y := s.mem (base + s.a0.toNat) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op1 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_storeE_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMStoreE addr 0 0 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, mem := memWrite s.mem addr s.e } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op2 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_storeE_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMStoreE base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          mem := memWrite s.mem (base + s.a0.toNat) s.e } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op2 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_loadA0_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLoadA0 addr 0 0 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := (s.mem addr).c0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op3 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_loadA0_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLoadA0 base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := (s.mem (base + s.a0.toNat)).c0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op3 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_addMem_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLinMem addr 0 1 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := s.e.add (s.mem addr) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op4 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_addr_abs ha, show Goldilocks.ofNat 1 = Goldilocks.one from rfl, ext5_add_one_mul] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_subMem_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLinMem addr 0 pNeg1 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := s.e.sub (s.mem addr) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op4 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_addr_abs ha, ext5_add_embed_pNeg1_mul] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_addMem_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLinMem base 1 1 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := s.e.add (s.mem (base + s.a0.toNat)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op4 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_addr_idx ha] at hc
  simp only [show Goldilocks.ofNat 1 = Goldilocks.one from rfl, ext5_add_one_mul] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_subMem_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMLinMem base 1 pNeg1 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := s.e.sub (s.mem (base + s.a0.toNat)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op4 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_addr_idx ha, ext5_add_embed_pNeg1_mul] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_storeImm_abs {fuel : Nat} {s : FsmState} {addr imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMStoreImm addr 0 imm nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          mem := memWrite s.mem addr (GoldilocksExt5.embed (Goldilocks.ofNat imm)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op5 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_storeImm_idx {fuel : Nat} {s : FsmState} {base imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMStoreImm base 1 imm nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          mem := memWrite s.mem (base + s.a0.toNat)
            (GoldilocksExt5.embed (Goldilocks.ofNat imm)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op5 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

/-- Register selector for `OP_M_REG_LIN`. -/
def fsmRegSel (s : FsmState) (rSel : Nat) : Goldilocks :=
  match rSel with | 0 => s.idx | 1 => s.j | 2 => s.a0 | _ => s.a1

theorem elim_regLin {fuel : Nat} {s : FsmState} {rSel coeff imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin rSel coeff imm nxt))
    (hr : rSel < 4)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := (s.a0.add (Goldilocks.ofNat imm)).add
            ((Goldilocks.ofNat coeff).mul (fsmRegSel s rSel)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op6 _ rfl hst] at hc
  have hrn : (Goldilocks.ofNat rSel).toNat = rSel :=
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    hrn, show ¬(rSel ≥ 4) by omega, ↓reduceIte] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, by rw [← hstep] at hr'; exact hr'⟩

theorem elim_setA0 {fuel : Nat} {s : FsmState} {imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regA0 pNeg1 imm nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := Goldilocks.ofNat imm } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_regLin htbl (by decide) hrun
  simp only [fsmRegSel, regA0, show Goldilocks.ofNat pNeg1 = glNegOne from by decide,
    gl_add_negOne_mul_self] at hr'
  exact ⟨f', hf', hr'⟩

theorem elim_addA0 {fuel : Nat} {s : FsmState} {imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regA0 0 imm nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := s.a0.add (Goldilocks.ofNat imm) } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_regLin htbl (by decide) hrun
  simp only [fsmRegSel, regA0, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
    gl_zero_mul, gl_add_zero] at hr'
  exact ⟨f', hf', hr'⟩

theorem elim_jmp {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regA0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_addA0 htbl hrun
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr'
  exact ⟨f', hf', hr'⟩

theorem elim_horner_once {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMHorner base 0 0 nxt))
    (hj0 : s.j = Goldilocks.zero)
    (ha : base < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt, j := Goldilocks.zero,
          e := (s.e.mul s.y).add (s.mem base) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op7 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, hj0, gl_add_zero,
    gl_toNat_ofNat_lt ha, beq_self_eq_true, ↓reduceIte] at hc
  by_cases hge : base ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

/-- Exact multi-step Horner evaluation helper (`evalHornerMem s.mem base y n acc`),
defined via `Nat.rec` so both the `0` and `k + 1` unfolding equations hold by O(1) `rfl`. -/
def evalHornerMem (mem : Nat → GoldilocksExt5) (base : Nat) (y : GoldilocksExt5)
    (n : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
  Nat.rec (motive := fun _ => GoldilocksExt5 → GoldilocksExt5)
    (fun a => (a.mul y).add (mem base))
    (fun k ih a => ih ((a.mul y).add (mem (base + (k + 1)))))
    n acc

theorem runWhirVerFsmFuel_congr_state {fuel : Nat} {s1 s2 : FsmState}
    (h : s1 = s2) (hr : runWhirVerFsmFuel table pubIo memSize tape fuel s1 = some true) :
    runWhirVerFsmFuel table pubIo memSize tape fuel s2 = some true := h ▸ hr

private theorem fsmState_horner_eq {s s1 : FsmState} {base nxt k : Nat}
    (hs1 : s1 = { s with
      step := s.step + 1, j := Goldilocks.ofNat k,
      e := (s.e.mul s.y).add (s.mem (base + (k + 1))) }) :
    { s1 with
      step := s1.step + (k + 1), st := nxt, j := Goldilocks.zero,
      e := evalHornerMem s1.mem base s1.y k s1.e } =
    { s with
      step := s.step + (k + 1 + 1), st := nxt, j := Goldilocks.zero,
      e := evalHornerMem s.mem base s.y (k + 1) s.e } := by
  subst hs1
  dsimp only [evalHornerMem]
  have h : s.step + 1 + (k + 1) = s.step + (k + 1 + 1) := by omega
  rw [h]

theorem elim_horner_full {base nxt : Nat} (n : Nat) :
    ∀ {fuel : Nat} {s : FsmState},
      s.j = Goldilocks.ofNat n →
      table[s.st]? = some (PhaseEntry.ofNat opMHorner base 0 0 nxt) →
      base + n < Goldilocks.order →
      runWhirVerFsmFuel table pubIo memSize tape fuel s = some true →
      ∃ f', f' < fuel ∧
        runWhirVerFsmFuel table pubIo memSize tape f'
          { s with
            step := s.step + (n + 1), st := nxt, j := Goldilocks.zero,
            e := evalHornerMem s.mem base s.y n s.e } = some true := by
  induction n with
  | zero =>
    intro fuel s hj htbl hord hrun
    obtain ⟨_, f', hf', hr'⟩ := elim_horner_once htbl hj (by omega) hrun
    exact ⟨f', hf', hr'⟩
  | succ k ih =>
    intro fuel s hj htbl hord hrun
    obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
    rw [fsmStep_op7 _ rfl hst] at hc
    have hadd : ((Goldilocks.ofNat base).add (Goldilocks.ofNat (k + 1))).toNat = base + (k + 1) := by
      rw [gl_ofNat_add]; exact gl_toNat_ofNat_lt hord
    have hne0 : (Goldilocks.ofNat (k + 1) == Goldilocks.zero) = false := by
      apply beq_false_of_ne
      intro heq
      have h1 := congrArg Goldilocks.toNat heq
      rw [gl_toNat_ofNat_lt (by omega)] at h1
      change k + 1 = 0 at h1; omega
    simp only [phaseEntry_ofNat_p0, hj, hadd, hne0, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hge : base + (k + 1) ≥ memSize
    · simp [hge] at hc
    · simp only [hge, ↓reduceIte] at hc
      rcases hc with h | ⟨f1, s1, hf1, hstep1, hr1⟩
      · cases h
      · simp only [Option.some.injEq, Sum.inr.injEq] at hstep1
        have hsub : (Goldilocks.ofNat (k + 1)).sub Goldilocks.one = Goldilocks.ofNat k := by
          apply toZMod_injective
          rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, gl_toZMod_one]
          push_cast; ring
        have hs1 : s1 = { s with
            step := s.step + 1, j := Goldilocks.ofNat k,
            e := (s.e.mul s.y).add (s.mem (base + (k + 1))) } := by
          rw [← hstep1, hsub]
        have htbl1 : table[s1.st]? = some (PhaseEntry.ofNat opMHorner base 0 0 nxt) := by
          rw [hs1]; exact htbl
        obtain ⟨f2, hf2, hr2⟩ := ih (by rw [hs1]) htbl1 (by omega) hr1
        exact ⟨f2, by omega, runWhirVerFsmFuel_congr_state (fsmState_horner_eq hs1) hr2⟩

theorem elim_foldPair {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMFoldPair base 0 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := foldPair s.y s.e (s.mem (base + s.a0.toNat)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op8 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, gl_addr_add ha, ext5_foldPair_eq] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_pwTerm {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMPwTerm base 0 0 nxt))
    (ha : base + s.j.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.j.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          j := s.j.add Goldilocks.one, a0 := Goldilocks.zero,
          e := (GoldilocksExt5.one.sub (s.mem (base + s.j.toNat))).add
                 ((s.mem (base + s.j.toNat)).mul s.y) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op9 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, gl_addr_add ha, ext5_pwTerm_eq] at hc
  by_cases hge : base + s.j.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_ySq {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMYSq 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, y := s.y.mul s.y } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op10 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_brEq {fuel : Nat} {s : FsmState} {imm taken notTaken : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMBrEq 0 imm taken notTaken))
    (ht : taken < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    (s.a0 = Goldilocks.ofNat imm ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := taken } = some true) ∨
    (s.a0 ≠ Goldilocks.ofNat imm ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := notTaken } = some true) := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op11 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_toNat_ofNat_lt ht] at hc
  by_cases heq : s.a0 = Goldilocks.ofNat imm
  · have hbeq : (s.a0 == Goldilocks.ofNat imm) = true := beq_iff_eq.mpr heq
    simp only [hbeq, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact Or.inl ⟨heq, f', by omega, hstep ▸ hr'⟩
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact Or.inr ⟨heq, f', by omega, hstep ▸ hr'⟩

theorem elim_assertA0_eq {fuel : Nat} {s : FsmState} {imm nxt failSt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMBrEq 0 imm nxt failSt))
    (hfail : IsFailTrap table failSt)
    (hn : nxt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.a0 = Goldilocks.ofNat imm ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  rcases elim_brEq htbl hn hrun with ⟨heq, f', hf', hr'⟩ | ⟨_, f', _, hr'⟩
  · exact ⟨heq, f', hf', hr'⟩
  · exact absurd hr' (fsmFailTrap_never_accepts hfail rfl)

theorem elim_assertA0_ne {fuel : Nat} {s : FsmState} {imm failSt nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMBrEq 0 imm failSt nxt))
    (hfail : IsFailTrap table failSt)
    (hf : failSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.a0 ≠ Goldilocks.ofNat imm ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  rcases elim_brEq htbl hf hrun with ⟨_, f', _, hr'⟩ | ⟨hne, f', hf', hr'⟩
  · exact absurd hr' (fsmFailTrap_never_accepts hfail rfl)
  · exact ⟨hne, f', hf', hr'⟩

theorem elim_assertE0 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMrkAssertE0 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.e = GoldilocksExt5.zero ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op14 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  by_cases he : s.e = GoldilocksExt5.zero
  · have hbeq : (s.e == GoldilocksExt5.zero) = true := beq_iff_eq.mpr he
    simp only [hbeq, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨he, f', by omega, hstep ▸ hr'⟩
  · simp [beq_false_of_ne he] at hc

theorem elim_mulMem_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMMulMem addr 0 0 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := s.e.mul (s.mem addr) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op15 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_mulMem_idx {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMMulMem base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := s.e.mul (s.mem (base + s.a0.toNat)) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op15 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_inv_abs {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMrkInv addr 0 0 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ s.mem addr ≠ GoldilocksExt5.zero ∧
    ∃ (invV : GoldilocksExt5) (f' : Nat), invV.mul (s.mem addr) = GoldilocksExt5.one ∧
      invV = (s.mem addr)⁻¹ ∧ f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := invV } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op16 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_abs ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    by_cases hmul : (tape.invWit s.step).mul (s.mem addr) = GoldilocksExt5.one
    · simp only [hmul, beq_self_eq_true, ↓reduceIte] at hc
      rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
      · cases h
      · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
        exact ⟨by omega, ext5_mul_inv_eq_one_imp_ne_zero hmul, tape.invWit s.step, f',
          hmul, ext5_mul_inv_eq_one_unique hmul, by omega, hstep ▸ hr'⟩
    · simp [beq_false_of_ne hmul] at hc

theorem elim_haltAccept {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opFsmHaltAccept 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.a0 = Goldilocks.one := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op17 _ rfl hst] at hc
  by_cases ha : s.a0 = Goldilocks.one
  · exact ha
  · simp [beq_false_of_ne ha] at hc

theorem elim_retA0 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opFsmRetA0 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := s.a0.toNat } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op18 _ rfl hst] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_ret {fuel : Nat} {s : FsmState} {raAddr : Nat}
    (h0 : table[s.st]? = some (PhaseEntry.ofNat opMLoadA0 raAddr 0 0 (s.st + 1)))
    (h1 : table[s.st + 1]? = some (PhaseEntry.ofNat opFsmRetA0 0 0 0 (s.st + 2)))
    (ha : raAddr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    raAddr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 2, st := (s.mem raAddr).c0.toNat, a0 := (s.mem raAddr).c0 } = some true := by
  obtain ⟨hlt, f1, hf1, hr1⟩ := elim_loadA0_abs h0 ha hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_retA0 h1 hr1
  exact ⟨hlt, f2, by omega, by simpa [Nat.add_assoc] using hr2⟩

theorem elim_pubIo {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChPubIo base 0 0 nxt))
    (ha : base + s.j.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ b0 b1 b2 b3 f', pubIo (base + s.j.toNat) = some (b0, b1, b2, b3) ∧ f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := ⟨b0, b1, b2, b3, Goldilocks.zero⟩ } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op19 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, gl_addr_add ha] at hc
  cases hio : pubIo (base + s.j.toNat) with
  | none => simp [hio] at hc
  | some q =>
    rcases q with ⟨b0, b1, b2, b3⟩
    simp only [hio] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨b0, b1, b2, b3, f', rfl, by omega, hstep ▸ hr'⟩

private theorem ite_none_ne_inl {α β : Type} {c : Prop} [Decidable c] {y : Option (Sum α β)} {a : α}
    (hy : y ≠ some (Sum.inl a)) :
    (if c then (none : Option (Sum α β)) else y) ≠ some (Sum.inl a) := by
  by_cases h : c <;> simp [h, hy]

private theorem ite_some_inr_ne_inl {α β : Type} {c : Prop} [Decidable c] {x : β} {a : α} :
    (if c then some (Sum.inr x) else (none : Option (Sum α β))) ≠ some (Sum.inl a) := by
  by_cases h : c <;> simp [h]

private theorem ite_none_eq_some_inr {α β : Type} {c : Prop} [Decidable c]
    {y : Option (Sum α β)} {x : β}
    (h : (if c then (none : Option (Sum α β)) else y) = some (Sum.inr x)) :
    ¬c ∧ y = some (Sum.inr x) := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem ite_some_inr_eq_some_inr {α β : Type} {c : Prop} [Decidable c] {x y : β}
    (h : (if c then some (Sum.inr x) else (none : Option (Sum α β))) = some (Sum.inr y)) :
    c ∧ x = y := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at h; exact ⟨hc, h⟩
  · simp [hc] at h

theorem elim_b2Call {fuel : Nat} {s : FsmState} {f0 isFirst nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChB2Call 0 f0 isFirst nxt))
    (hf0 : f0 < 2) (his : isFirst < 2)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.a1.toNat < 2 ^ 32 ∧
    (isFirst = 1 → s.e.c0.toNat < numBlake2bDomains) ∧
    tape.b2Table s.a0.toNat =
      Blake2b.compress
        (if isFirst == 1 then blake2bDomainH0 s.e.c0.toNat else tape.b2Table s.e.c0.toNat)
        (packTableBlock tape.packTable s.a0.toNat)
        s.a1.toNat.toUInt64 0 (f0 == 1) ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op20 _ rfl hst] at hc
  have hf0n : (Goldilocks.ofNat f0).toNat = f0 :=
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  have hisn : (Goldilocks.ofNat isFirst).toNat = isFirst :=
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_zero_add, hf0n, hisn] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h (ite_none_ne_inl (ite_none_ne_inl ite_some_inr_ne_inl))
  · obtain ⟨h1, hstep⟩ := ite_none_eq_some_inr hstep
    obtain ⟨h2, hstep⟩ := ite_none_eq_some_inr hstep
    obtain ⟨h3, hstep⟩ := ite_some_inr_eq_some_inr hstep
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at h2
    exact ⟨by omega, fun hi => by have := h2 hi; omega, beq_iff_eq.mp h3, f', by omega, hstep ▸ hr'⟩

theorem elim_storeA0_abs {fuel : Nat} {s : FsmState} {addr delta nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChStoreA0 addr 0 delta nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt, a0 := s.a0.add (Goldilocks.ofNat delta),
          mem := memWrite s.mem addr
            (GoldilocksExt5.embed (s.a0.add (Goldilocks.ofNat delta))) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op21 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt,
    gl_toNat_ofNat_lt ha] at hc
  by_cases hge : addr ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_b2ReadOut {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChB2ReadOut 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.j.toNat < 4 ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := ⟨(digest64LaneLimbs (tape.b2Table s.a0.toNat) s.j.toNat).1,
                (digest64LaneLimbs (tape.b2Table s.a0.toNat) s.j.toNat).2.1,
                (digest64LaneLimbs (tape.b2Table s.a0.toNat) s.j.toNat).2.2.1,
                (digest64LaneLimbs (tape.b2Table s.a0.toNat) s.j.toNat).2.2.2,
                Goldilocks.zero⟩ } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op22 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  by_cases hge : s.j.toNat ≥ 4
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_packValPair {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChPackValPair 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    tape.packTable s.a0.toNat = (s.a1.toNat.toUInt64, s.e.c0.toNat.toUInt64) ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := s.a0.add Goldilocks.one } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op23 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h ite_some_inr_ne_inl
  · obtain ⟨hp, hstep⟩ := ite_some_inr_eq_some_inr hstep
    exact ⟨beq_iff_eq.mp hp, f', by omega, hstep ▸ hr'⟩

theorem elim_packU32Pair {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChPackU32Pair 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.e.c0.toNat < 2 ^ 32 ∧ s.e.c1.toNat < 2 ^ 32 ∧
    s.e.c2.toNat < 2 ^ 32 ∧ s.e.c3.toNat < 2 ^ 32 ∧
    tape.packTable s.a0.toNat =
      (s.e.c0.toNat.toUInt64 ||| (s.e.c1.toNat.toUInt64 <<< 32),
       s.e.c2.toNat.toUInt64 ||| (s.e.c3.toNat.toUInt64 <<< 32)) ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := s.a0.add Goldilocks.one } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op24 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h (ite_none_ne_inl ite_some_inr_ne_inl)
  · obtain ⟨hlim, hstep⟩ := ite_none_eq_some_inr hstep
    obtain ⟨hp, hstep⟩ := ite_some_inr_eq_some_inr hstep
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlim
    exact ⟨by omega, by omega, by omega, by omega, beq_iff_eq.mp hp, f', by omega, hstep ▸ hr'⟩

theorem elim_splitU32 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChSplitU64 splitModeU32 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := Goldilocks.ofNat (s.a0.toNat % 2 ^ 32),
          a1 := Goldilocks.ofNat (s.a0.toNat / 2 ^ 32) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op25 _ rfl hst] at hc
  have hm : (Goldilocks.ofNat splitModeU32).toNat = splitModeU32 :=
    gl_toNat_ofNat_lt (by unfold splitModeU32 Goldilocks.order; omega)
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, hm, beq_self_eq_true, ↓reduceIte] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_splitByte {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChSplitU64 splitModeByte 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := Goldilocks.ofNat (s.a0.toNat % 256),
          a1 := Goldilocks.ofNat (s.a0.toNat / 256) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op25 _ rfl hst] at hc
  have hm : (Goldilocks.ofNat splitModeByte).toNat = splitModeByte :=
    gl_toNat_ofNat_lt (by unfold splitModeByte Goldilocks.order; omega)
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, hm,
    show (splitModeByte == splitModeU32) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_splitBit {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChSplitU64 splitModeBit 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := Goldilocks.ofNat (s.a0.toNat % 2),
          a1 := Goldilocks.ofNat (s.a0.toNat / 2) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op25 _ rfl hst] at hc
  have hm : (Goldilocks.ofNat splitModeBit).toNat = splitModeBit :=
    gl_toNat_ofNat_lt (by unfold splitModeBit Goldilocks.order; omega)
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, hm,
    show (splitModeBit == splitModeU32) = false from rfl,
    show (splitModeBit == splitModeByte) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_dagPush {fuel : Nat} {s : FsmState} {base p2 nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChDagPush base 0 p2 nxt))
    (ha : base + s.j.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    tape.dagRegs (base + s.j.toNat) = s.e ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op30 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, gl_addr_add ha] at hc
  by_cases hd : tape.dagRegs (base + s.j.toNat) = s.e
  · simp only [hd, beq_self_eq_true, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨hd, f', by omega, hstep ▸ hr'⟩
  · simp [beq_false_of_ne hd] at hc

theorem elim_dagPop {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChDagPop base 0 0 nxt))
    (ha : base + s.j.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          e := tape.dagRegs (base + s.j.toNat) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op31 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt, gl_addr_add ha] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_eRotate {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChERotate 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt, a0 := s.e.c0,
          e := ⟨s.e.c1, s.e.c2, s.e.c3, s.e.c4, s.a0⟩ } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op32 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_movIdx {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMovIdx 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, idx := s.a0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op33 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_movJ {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMovJ 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, j := s.a0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op34 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_movA1 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMovA1 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a1 := s.a0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op35 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_witA0 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChWitA0 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := tape.witScalar s.step } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op36 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_setE0 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChSetE0 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, e := GoldilocksExt5.embed s.a0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op37 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_getE0 {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChGetE0 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt, a0 := s.e.c0 } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op38 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · cases h
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_leafR0Even {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMrkLeafR0Even base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let v := tape.witScalar s.step
    base + s.a0.toNat < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          j := s.j.add Goldilocks.one, a0 := s.a0.add Goldilocks.one, a1 := v,
          mem := memWrite s.mem (base + s.a0.toNat)
            ((s.y.mul (GoldilocksExt5.embed v)).add (s.mem (base + s.a0.toNat))) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op12 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
    · cases h
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
      exact ⟨by omega, f', by omega, hstep ▸ hr'⟩

theorem elim_leafR0Odd {fuel : Nat} {s : FsmState} {base nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMrkLeafR0Odd base 1 0 nxt))
    (ha : base + s.a0.toNat < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let v := tape.witScalar s.step
    base + s.a0.toNat < memSize ∧
    tape.packTable s.e.c0.toNat = (s.a1.toNat.toUInt64, v.toNat.toUInt64) ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          j := s.j.add Goldilocks.one, a0 := s.a0.add Goldilocks.one,
          e := ⟨s.e.c0.add Goldilocks.one, s.e.c1, s.e.c2, s.e.c3, s.e.c4⟩,
          mem := memWrite s.mem (base + s.a0.toNat)
            ((s.y.mul (GoldilocksExt5.embed v)).add (s.mem (base + s.a0.toNat))) } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op13 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, gl_addr_idx ha] at hc
  by_cases hge : base + s.a0.toNat ≥ memSize
  · simp [hge] at hc
  · simp only [hge, ↓reduceIte] at hc
    by_cases hp : tape.packTable s.e.c0.toNat = (s.a1.toNat.toUInt64, (tape.witScalar s.step).toNat.toUInt64)
    · simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hc
      rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
      · cases h
      · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
        exact ⟨by omega, hp, f', by omega, hstep ▸ hr'⟩
    · simp [bne_iff_ne.mpr hp] at hc

theorem elim_markNode {fuel : Nat} {s : FsmState} {nd nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMrkMarkNode nd 0 0 nxt))
    (hnd : nd + 4096 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let sV := tape.witScalar s.step
    let mv := s.mem (nd + sV.toNat)
    sV.toNat < 4096 ∧ nd + sV.toNat < memSize ∧ mv.c0 = Goldilocks.one ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := mv.c3, a1 := mv.c2.add Goldilocks.one,
          e := ⟨mv.c1, mv.c2.add Goldilocks.one, mv.c3, mv.c4, Goldilocks.zero⟩,
          mem := memWrite s.mem (nd + sV.toNat)
            ⟨Goldilocks.zero, mv.c1, mv.c2, mv.c3, mv.c4⟩ } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op29 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h (ite_none_ne_inl (ite_none_ne_inl (by simp)))
  · obtain ⟨h1, hstep⟩ := ite_none_eq_some_inr hstep
    obtain ⟨h2, hstep⟩ := ite_none_eq_some_inr hstep
    simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    have haddr : ((Goldilocks.ofNat nd).add (tape.witScalar s.step)).toNat =
        nd + (tape.witScalar s.step).toNat := gl_addr_add (by omega)
    have hlt_mem : nd + (tape.witScalar s.step).toNat < memSize := by
      have h2' : ¬ ((Goldilocks.ofNat nd).add (tape.witScalar s.step)).toNat ≥ memSize :=
        mt decide_eq_true h1.2
      rw [haddr] at h2'
      omega
    simp only [haddr] at h2 hstep
    simp only [bne_iff_ne, not_not] at h2
    exact ⟨by omega, hlt_mem, h2, f', by omega, hstep ▸ hr'⟩

theorem elim_mergeInt {fuel : Nat} {s : FsmState} {nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMrkMergeInt 0 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    tape.b2Table s.y.c0.toNat =
      Blake2bDomain.whirNode.compressPair (tape.b2Table s.e.c0.toNat) (tape.b2Table s.e.c1.toNat) ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          idx := s.idx.add Goldilocks.one, j := s.j.sub Goldilocks.one, a0 := s.idx,
          e := ⟨Goldilocks.one, s.y.c0, s.e.c2, s.e.c3, Goldilocks.zero⟩,
          y := ⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩ } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op26 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h ite_some_inr_ne_inl
  · obtain ⟨hb, hstep⟩ := ite_some_inr_eq_some_inr hstep
    exact ⟨beq_iff_eq.mp hb, f', by omega, hstep ▸ hr'⟩

theorem elim_mergeSib0 {fuel : Nat} {s : FsmState} {off nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMrkMergeSib0 off 0 0 nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := nxt } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op27 _ rfl hst] at hc
  simp only [phaseEntry_ofNat_nxt] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h (ite_none_ne_inl ite_some_inr_ne_inl)
  · obtain ⟨_, hstep⟩ := ite_none_eq_some_inr hstep
    obtain ⟨_, hstep⟩ := ite_some_inr_eq_some_inr hstep
    exact ⟨f', by omega, hstep ▸ hr'⟩

theorem elim_mergeSib1 {fuel : Nat} {s : FsmState} {off bitU nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opChMrkMergeSib1 off bitU 0 nxt))
    (hbit : bitU < 2)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let sibOff := if bitU == 0 then 4 else 0
    let sib := packTableDigest tape.packTable (8 * s.y.c0.toNat + sibOff)
    let child := tape.b2Table s.e.c0.toNat
    let (leftD, rightD) := if bitU == 0 then (child, sib) else (sib, child)
    tape.b2Table s.y.c0.toNat = Blake2bDomain.whirNode.compressPair leftD rightD ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          idx := s.idx.add Goldilocks.one, a0 := s.idx,
          e := ⟨Goldilocks.one, s.y.c0, s.e.c1,
                (s.e.c2.sub (Goldilocks.ofNat bitU)).mul inv2Base, Goldilocks.zero⟩,
          y := ⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩ } = some true := by
  obtain ⟨hst, hc⟩ := fsmStep_of_accept htbl hrun
  rw [fsmStep_op28 _ rfl hst] at hc
  have hbn : (Goldilocks.ofNat bitU).toNat = bitU :=
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  simp only [phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt, hbn] at hc
  rcases hc with h | ⟨f', s', hf', hstep, hr'⟩
  · exact absurd h (ite_none_ne_inl ite_some_inr_ne_inl)
  · obtain ⟨_, hstep⟩ := ite_none_eq_some_inr hstep
    obtain ⟨hok, hstep⟩ := ite_some_inr_eq_some_inr hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases (show bitU = 0 ∨ bitU = 1 by omega) with rfl | rfl
    · exact ⟨hok.2, f', by omega, hstep ▸ hr'⟩
    · exact ⟨hok.2, f', by omega, hstep ▸ hr'⟩

/-- Compound 2-step `iIncMemTo addr nxt` elimination. -/
theorem elim_incMem {fuel : Nat} {s : FsmState} {addr nxt : Nat}
    (h0 : table[s.st]? = some (PhaseEntry.ofNat opMLoadA0 addr 0 0 (s.st + 1)))
    (h1 : table[s.st + 1]? = some (PhaseEntry.ofNat opChStoreA0 addr 0 1 nxt))
    (ha : addr < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    addr < memSize ∧ ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 2, st := nxt, a0 := (s.mem addr).c0.add Goldilocks.one,
          mem := memWrite s.mem addr
            (GoldilocksExt5.embed ((s.mem addr).c0.add Goldilocks.one)) } = some true := by
  obtain ⟨hlt, f1, hf1, hr1⟩ := elim_loadA0_abs h0 ha hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeA0_abs h1 ha hr1
  exact ⟨hlt, f2, by omega, by
    simpa [Nat.add_assoc, show Goldilocks.ofNat 1 = Goldilocks.one from rfl] using hr2⟩

/-- Compound 2-step `iCopyReg reg` elimination (`reg ∈ {0, 1, 3}`). -/
theorem elim_copyReg {fuel : Nat} {s : FsmState} {reg nxt : Nat}
    (h0 : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regA0 pNeg1 0 (s.st + 1)))
    (h1 : table[s.st + 1]? = some (PhaseEntry.ofNat opMRegLin reg 1 0 nxt))
    (hreg : reg = regIdx ∨ reg = regJ ∨ reg = regA1)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 2, st := nxt, a0 := fsmRegSel s reg } = some true := by
  obtain ⟨f1, hf1, hr1⟩ := elim_setA0 h0 hrun
  have hlt4 : reg < 4 := by rcases hreg with rfl | rfl | rfl <;> decide
  obtain ⟨f2, hf2, hr2⟩ := elim_regLin h1 hlt4 hr1
  refine ⟨f2, by omega, ?_⟩
  rcases hreg with rfl | rfl | rfl <;>
    simpa [fsmRegSel, regIdx, regJ, regA1, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
      show Goldilocks.ofNat 1 = Goldilocks.one from rfl, gl_zero_add, gl_one_mul,
      Nat.add_assoc] using hr2

end StepElim

/-! ## 3. Front-Cursor Framing & `TwoCursor` / `unpackAirEnvelope` Roundtrips -/

/-- `c` holds `pre` starting at `c.front`, with `c.front + pre.size ≤ c.back ≤ c.bytes.size`. -/
def HasFrontPrefix (c : TwoCursor) (pre : ByteArray) : Prop :=
  c.front + pre.size ≤ c.back ∧ c.back ≤ c.bytes.size ∧
  c.bytes.extract c.front (c.front + pre.size) = pre

theorem byteArray_extract_full (bs : ByteArray) : bs.extract 0 bs.size = bs := by
  apply ByteArray.ext; apply Array.ext
  · change (bs.extract 0 bs.size).size = bs.size
    rw [ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hlt : i < bs.size := hi2
    change (bs.extract 0 bs.size)[i]'hi1 = bs[i]'hlt
    rw [ByteArray.getElem_extract]; simp

theorem byteArray_extract_front_split {bs a b : ByteArray} {pos : Nat}
    (hb : pos + (a ++ b).size ≤ bs.size)
    (hext : bs.extract pos (pos + (a ++ b).size) = a ++ b) :
    bs.extract pos (pos + a.size) = a ∧
    bs.extract (pos + a.size) (pos + a.size + b.size) = b := by
  rw [ByteArray.size_append] at hb hext
  obtain ⟨hb', ha'⟩ := byteArray_extract_sub hb (by omega) hext
  exact ⟨by simpa [show pos + (a.size + b.size) - b.size = pos + a.size by omega] using ha',
         by simpa [show pos + (a.size + b.size) - b.size = pos + a.size by omega,
                   show pos + (a.size + b.size) = pos + a.size + b.size by omega] using hb'⟩

theorem readFrontBytes_of_hasFrontPrefix {c : TwoCursor} {pre rest : ByteArray}
    (h : HasFrontPrefix c (pre ++ rest)) :
    c.readFrontBytes pre.size = some ({ c with front := c.front + pre.size }, pre) ∧
    HasFrontPrefix { c with front := c.front + pre.size } rest := by
  rcases h with ⟨hfb, hbc, hext⟩
  have hle : c.front + (pre ++ rest).size ≤ c.bytes.size := by omega
  obtain ⟨ha, hb⟩ := byteArray_extract_front_split hle hext
  rw [ByteArray.size_append] at hfb
  refine ⟨?_, by dsimp only; omega, hbc, hb⟩
  unfold TwoCursor.readFrontBytes
  simp [show c.front + pre.size ≤ c.back by omega, hbc, ha]

theorem pushWord64_size (bs : ByteArray) (w : UInt64) :
    (LittleEndian.pushWord64 bs w).size = bs.size + 8 := by
  unfold LittleEndian.pushWord64
  simp [ByteArray.size_push]

theorem word64_of_hasFrontPrefix {bs tail : ByteArray} {pos : Nat} {w : UInt64}
    (hb : pos + (LittleEndian.pushWord64 ByteArray.empty w ++ tail).size ≤ bs.size)
    (hext : bs.extract pos (pos + (LittleEndian.pushWord64 ByteArray.empty w ++ tail).size) =
      LittleEndian.pushWord64 ByteArray.empty w ++ tail) :
    LittleEndian.word64 bs pos = w := by
  obtain ⟨hw, _⟩ := byteArray_extract_front_split hb hext
  have hszW : (LittleEndian.pushWord64 ByteArray.empty w).size = 8 := by
    rw [pushWord64_size]; rfl
  have hbyte : ∀ k < 8,
      LittleEndian.byteOrZero bs (pos + k) =
      LittleEndian.byteOrZero (LittleEndian.pushWord64 ByteArray.empty w) k := by
    intro k hk
    unfold LittleEndian.byteOrZero
    have hk1 : pos + k < bs.size := by
      rw [ByteArray.size_append, hszW] at hb; omega
    have hk2 : k < (LittleEndian.pushWord64 ByteArray.empty w).size := by omega
    simp only [hk1, hk2, ↓reduceDIte]
    have hlt1 : k < (bs.extract pos (pos + (LittleEndian.pushWord64 ByteArray.empty w).size)).data.size := by
      change k < (bs.extract pos (pos + (LittleEndian.pushWord64 ByteArray.empty w).size)).size
      rw [hw]; exact hk2
    have h1 := congrArg (fun x : ByteArray => x.data[k]?) hw
    rw [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem (show k < (LittleEndian.pushWord64 ByteArray.empty w).data.size from hk2)] at h1
    have h2 : (bs.extract pos (pos + (LittleEndian.pushWord64 ByteArray.empty w).size))[k]'hlt1 =
        (LittleEndian.pushWord64 ByteArray.empty w)[k]'hk2 := Option.some.inj h1
    rw [ByteArray.getElem_extract] at h2
    exact h2
  have hEq : LittleEndian.word64 bs pos =
      LittleEndian.word64 (LittleEndian.pushWord64 ByteArray.empty w ++ ByteArray.empty) 0 := by
    rw [byteArray_append_empty]
    unfold LittleEndian.word64
    have h0 := hbyte 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
  rw [hEq]
  exact word64_pushWord64_at ByteArray.empty w ByteArray.empty

theorem pushBytes_base_eq_pushWord64 (bs : ByteArray) (x : Goldilocks) :
    x.pushBytes bs = LittleEndian.pushWord64 bs x.val := rfl

theorem pushBytes_base_size (bs : ByteArray) (x : Goldilocks) :
    (x.pushBytes bs).size = bs.size + 8 := pushWord64_size bs x.val

theorem readFrontBase_of_hasFrontPrefix {c : TwoCursor} {x : Goldilocks} {rest : ByteArray}
    (h : HasFrontPrefix c (x.pushBytes ByteArray.empty ++ rest)) :
    c.readFrontBase = some ({ c with front := c.front + 8 }, x) ∧
    HasFrontPrefix { c with front := c.front + 8 } rest := by
  have hsz : (x.pushBytes ByteArray.empty).size = 8 := by
    rw [pushBytes_base_size]; rfl
  obtain ⟨hfb, hbc, hext⟩ := h
  have hle : c.front + (x.pushBytes ByteArray.empty ++ rest).size ≤ c.bytes.size := by omega
  have hw := word64_of_hasFrontPrefix hle hext
  obtain ⟨_, hnext⟩ := readFrontBytes_of_hasFrontPrefix ⟨hfb, hbc, hext⟩
  rw [hsz] at hnext
  refine ⟨?_, hnext⟩
  unfold TwoCursor.readFrontBase TwoCursor.readFrontU64 TwoCursor.getU64LE
  rw [ByteArray.size_append, hsz] at hfb
  have h8 : c.front + 8 ≤ c.back := by omega
  simp only [h8, hbc, decide_true, Bool.and_self, ↓reduceIte, bind, Option.bind_some, hw,
    Goldilocks.ofCanonical?, x.canonical, ↓reduceDIte]

private theorem pushWord64_eq_append (a : ByteArray) (w : UInt64) :
    LittleEndian.pushWord64 a w = a ++ LittleEndian.pushWord64 ByteArray.empty w := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append, Array.toList_append]
  unfold LittleEndian.pushWord64
  simp [ByteArray.data_push, List.append_assoc]

theorem pushBytes_ext5_eq_append (bs : ByteArray) (x : GoldilocksExt5) :
    x.pushBytes bs =
      bs ++ x.c0.pushBytes ByteArray.empty ++ x.c1.pushBytes ByteArray.empty ++
        x.c2.pushBytes ByteArray.empty ++ x.c3.pushBytes ByteArray.empty ++
        x.c4.pushBytes ByteArray.empty := by
  unfold GoldilocksExt5.pushBytes
  change LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64
    (LittleEndian.pushWord64 (LittleEndian.pushWord64 bs x.c0.val) x.c1.val) x.c2.val) x.c3.val) x.c4.val = _
  rw [pushWord64_eq_append _ x.c4.val, pushWord64_eq_append _ x.c3.val,
    pushWord64_eq_append _ x.c2.val, pushWord64_eq_append _ x.c1.val,
    pushWord64_eq_append _ x.c0.val]
  rfl

theorem pushBytes_ext5_size (bs : ByteArray) (x : GoldilocksExt5) :
    (x.pushBytes bs).size = bs.size + 40 := by
  rw [pushBytes_ext5_eq_append]
  simp only [ByteArray.size_append, pushBytes_base_size, ByteArray.size_empty]

theorem readFrontExt5_of_hasFrontPrefix {c : TwoCursor} {x : GoldilocksExt5} {rest : ByteArray}
    (h : HasFrontPrefix c (x.pushBytes ByteArray.empty ++ rest)) :
    c.readFrontExt5 = some ({ c with front := c.front + 40 }, x) ∧
    HasFrontPrefix { c with front := c.front + 40 } rest := by
  have hsz : (x.pushBytes ByteArray.empty).size = 40 := by
    rw [pushBytes_ext5_size]; rfl
  obtain ⟨hfb, hbc, hext⟩ := h
  obtain ⟨_, hnext⟩ := readFrontBytes_of_hasFrontPrefix ⟨hfb, hbc, hext⟩
  rw [hsz] at hnext
  have hsplit : x.pushBytes ByteArray.empty =
      x.c0.pushBytes ByteArray.empty ++
      (x.c1.pushBytes ByteArray.empty ++
      (x.c2.pushBytes ByteArray.empty ++
      (x.c3.pushBytes ByteArray.empty ++
      x.c4.pushBytes ByteArray.empty))) := by
    rw [pushBytes_ext5_eq_append]
    simp [ByteArray.append_assoc]
  have h0 : HasFrontPrefix c (x.c0.pushBytes ByteArray.empty ++
      (x.c1.pushBytes ByteArray.empty ++ x.c2.pushBytes ByteArray.empty ++
       x.c3.pushBytes ByteArray.empty ++ x.c4.pushBytes ByteArray.empty ++ rest)) := by
    refine ⟨?_, hbc, ?_⟩
    · rw [hsplit] at hfb; simpa [ByteArray.size_append, ByteArray.append_assoc] using hfb
    · rw [hsplit] at hext; simpa [ByteArray.size_append, ByteArray.append_assoc] using hext
  obtain ⟨_, h1⟩ := readFrontBase_of_hasFrontPrefix h0
  have h1' : HasFrontPrefix { c with front := c.front + 8 }
      (x.c1.pushBytes ByteArray.empty ++
      (x.c2.pushBytes ByteArray.empty ++ x.c3.pushBytes ByteArray.empty ++
       x.c4.pushBytes ByteArray.empty ++ rest)) := by
    simpa [ByteArray.append_assoc] using h1
  obtain ⟨_, h2⟩ := readFrontBase_of_hasFrontPrefix h1'
  have h2' : HasFrontPrefix { c with front := c.front + 16 }
      (x.c2.pushBytes ByteArray.empty ++
      (x.c3.pushBytes ByteArray.empty ++ x.c4.pushBytes ByteArray.empty ++ rest)) := by
    simpa [ByteArray.append_assoc, Nat.add_assoc] using h2
  obtain ⟨_, h3⟩ := readFrontBase_of_hasFrontPrefix h2'
  have h3' : HasFrontPrefix { c with front := c.front + 24 }
      (x.c3.pushBytes ByteArray.empty ++ (x.c4.pushBytes ByteArray.empty ++ rest)) := by
    simpa [ByteArray.append_assoc, Nat.add_assoc] using h3
  obtain ⟨_, h4⟩ := readFrontBase_of_hasFrontPrefix h3'
  have h4' : HasFrontPrefix { c with front := c.front + 32 }
      (x.c4.pushBytes ByteArray.empty ++ rest) := by
    simpa [Nat.add_assoc] using h4
  have hw0 := word64_of_hasFrontPrefix (Nat.le_trans h0.1 h0.2.1) h0.2.2
  have hw1 := word64_of_hasFrontPrefix (Nat.le_trans h1'.1 h1'.2.1) h1'.2.2
  have hw2 := word64_of_hasFrontPrefix (Nat.le_trans h2'.1 h2'.2.1) h2'.2.2
  have hw3 := word64_of_hasFrontPrefix (Nat.le_trans h3'.1 h3'.2.1) h3'.2.2
  have hw4 := word64_of_hasFrontPrefix (Nat.le_trans h4'.1 h4'.2.1) h4'.2.2
  have hwordEq : ∀ (off : Nat), off + 8 ≤ c.bytes.size →
      (let b (k : Nat) : UInt64 := (c.bytes.get! (off + k)).toUInt64
       b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
         (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)) =
      LittleEndian.word64 c.bytes off := by
    intro off hoff
    unfold LittleEndian.word64 LittleEndian.byteOrZero
    have hg : ∀ k (hk : k < 8), c.bytes.get! (off + k) =
        c.bytes[off + k]'(by omega) := fun k hk => by
      have hlt : off + k < c.bytes.size := by omega
      simp [ByteArray.get!, hlt]; rfl
    have hg0 := hg 0 (by omega); simp only [Nat.add_zero] at hg0
    simp only [show off < c.bytes.size by omega, show off + 1 < c.bytes.size by omega,
      show off + 2 < c.bytes.size by omega, show off + 3 < c.bytes.size by omega,
      show off + 4 < c.bytes.size by omega, show off + 5 < c.bytes.size by omega,
      show off + 6 < c.bytes.size by omega, show off + 7 < c.bytes.size by omega,
      ↓reduceDIte, Nat.add_zero, hg0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
      hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
  refine ⟨?_, hnext⟩
  unfold TwoCursor.readFrontExt5 GoldilocksExt5.ofBytesAt?
  rw [ByteArray.size_append, hsz] at hfb
  have h40 : c.front + 40 ≤ c.back := by omega
  have h40s : c.front + 40 ≤ c.bytes.size := by omega
  simp only [h40, hbc, decide_true, Bool.and_self, h40s, ↓reduceIte,
    hwordEq c.front (by omega), hwordEq (c.front + 8) (by omega),
    hwordEq (c.front + 16) (by omega), hwordEq (c.front + 24) (by omega),
    hwordEq (c.front + 32) (by omega),
    hw0, hw1, hw2, hw3, hw4, GoldilocksExt5.ofCanonical?, Goldilocks.ofCanonical?,
    x.c0.canonical, x.c1.canonical, x.c2.canonical, x.c3.canonical, x.c4.canonical,
    ↓reduceDIte, bind, Option.bind_some]

theorem readFrontDigest64_of_hasFrontPrefix {c : TwoCursor} {d : Digest64} {rest : ByteArray}
    (h : HasFrontPrefix c (pushDigest64 ByteArray.empty d ++ rest)) :
    c.readFrontDigest64 = some ({ c with front := c.front + 64 }, d) ∧
    HasFrontPrefix { c with front := c.front + 64 } rest := by
  have hsz : (pushDigest64 ByteArray.empty d).size = 64 := by
    rw [pushDigest64_size]; rfl
  obtain ⟨hread, hnext⟩ := readFrontBytes_of_hasFrontPrefix h
  rw [hsz] at hread hnext
  refine ⟨?_, hnext⟩
  unfold TwoCursor.readFrontDigest64
  simp only [hread, bind, Option.bind_some, digest64_ofBytes?_pushDigest64]

/-- Framing theorem for `TwoCursor.init` on `headerPrefix ++ frontBytes ++ backBytes`. -/
theorem twoCursor_init_transparent (frontBytes backBytes : ByteArray) :
    let bs := WhirMode.transparent.headerPrefix ++ frontBytes ++ backBytes
    let c0 : TwoCursor := { bytes := bs, front := 4, back := bs.size }
    TwoCursor.init bs = some (.transparent, c0) ∧
    HasFrontPrefix c0 frontBytes ∧
    HasBackSuffix c0 backBytes := by
  intro bs c0
  have hszH : WhirMode.transparent.headerPrefix.size = 4 := rfl
  have hszBs : bs.size = 4 + frontBytes.size + backBytes.size := by
    simp [bs, ByteArray.size_append, hszH]
  have hge4 : ¬(bs.size < 4) := by omega
  have hbAt : ∀ k < 4, bs[k]! = (WhirMode.transparent.headerPrefix)[k]! := fun k hk => by
    have hltH : k < WhirMode.transparent.headerPrefix.size := by omega
    have hltBs : k < bs.size := by omega
    rw [getElem!_pos bs k hltBs, getElem!_pos WhirMode.transparent.headerPrefix k hltH]
    change bs.data[k]'hltBs = WhirMode.transparent.headerPrefix.data[k]'hltH
    have hkPF : k < (WhirMode.transparent.headerPrefix ++ frontBytes).data.size := by
      change k < (WhirMode.transparent.headerPrefix ++ frontBytes).size
      rw [ByteArray.size_append, hszH]; omega
    have hkH : k < WhirMode.transparent.headerPrefix.data.size := hltH
    simp only [bs, ByteArray.data_append]
    rw [Array.getElem_append_left (by simpa [ByteArray.data_append] using hkPF),
      Array.getElem_append_left hkH]
  have h0 : bs[0]! = 0xF9 := by rw [hbAt 0 (by omega)]; rfl
  have h1 : bs[1]! = 0x04 := by rw [hbAt 1 (by omega)]; rfl
  have h2 : bs[2]! = 0x00 := by rw [hbAt 2 (by omega)]; rfl
  have h3 : bs[3]! = 0x06 := by rw [hbAt 3 (by omega)]; rfl
  have hinit : TwoCursor.init bs = some (.transparent, c0) := by
    unfold TwoCursor.init
    simp [hge4, h0, h1, h2, h3, c0]
  have hfull : bs.extract 0 (0 + (WhirMode.transparent.headerPrefix ++ (frontBytes ++ backBytes)).size) =
      WhirMode.transparent.headerPrefix ++ (frontBytes ++ backBytes) := by
    have hassoc : bs = WhirMode.transparent.headerPrefix ++ (frontBytes ++ backBytes) := by
      simp [bs, ByteArray.append_assoc]
    rw [Nat.zero_add, ← hassoc]
    exact byteArray_extract_full bs
  have h1s := byteArray_extract_front_split (bs := bs) (a := WhirMode.transparent.headerPrefix)
    (b := frontBytes ++ backBytes) (pos := 0)
    (by simp [ByteArray.size_append, hszH, hszBs]; omega) hfull
  have h2s := byteArray_extract_front_split (bs := bs) (a := frontBytes) (b := backBytes) (pos := 4)
    (by simp [ByteArray.size_append, hszBs]; omega)
    (by simpa [hszH] using h1s.2)
  refine ⟨hinit, ⟨by dsimp only [c0]; omega, le_refl _, h2s.1⟩,
    ⟨by dsimp only [c0]; omega, le_refl _, ?_⟩⟩
  dsimp only [c0]
  have hbackSub : bs.size - backBytes.size = 4 + frontBytes.size := by omega
  have hbackEnd : 4 + frontBytes.size + backBytes.size = bs.size := by omega
  rw [hbackSub, ← hbackEnd]
  exact h2s.2

/-- Construct a length-prefixed transparent envelope `hdr4 || airLen_u32_le || airBody || whirBody`
matching `Hop4Air.unpackAirEnvelope` byte-for-byte. -/
def packAirEnvelope (airSection whirBody : ByteArray) : ByteArray :=
  let n := airSection.size
  let hdr := WhirMode.transparent.headerPrefix
  let lenBytes : ByteArray :=
    ⟨#[(n % 256).toUInt8, ((n / 256) % 256).toUInt8,
       ((n / 65536) % 256).toUInt8, ((n / 16777216) % 256).toUInt8]⟩
  hdr ++ lenBytes ++ airSection.extract 4 airSection.size ++ whirBody.extract 4 whirBody.size

private theorem unpackAirEnvelope_of_parts (lenBytes airBody whirBody : ByteArray)
    (hlenSz : lenBytes.size = 4)
    (hlenVal : (lenBytes[0]'(by omega)).toNat + 256 * (lenBytes[1]'(by omega)).toNat +
      65536 * (lenBytes[2]'(by omega)).toNat + 16777216 * (lenBytes[3]'(by omega)).toNat =
      4 + airBody.size) :
    let env := WhirMode.transparent.headerPrefix ++ lenBytes ++ airBody ++ whirBody
    unpackAirEnvelope env .transparent =
      some (WhirMode.transparent.headerPrefix ++ airBody,
            WhirMode.transparent.headerPrefix ++ whirBody) := by
  intro env
  have hszH : WhirMode.transparent.headerPrefix.size = 4 := rfl
  have hszEnv : env.size = 8 + airBody.size + whirBody.size := by
    simp only [env, ByteArray.size_append, hszH, hlenSz]
  have hEnvEq : env = WhirMode.transparent.headerPrefix ++ (lenBytes ++ (airBody ++ whirBody)) := by
    simp [env, ByteArray.append_assoc]
  have hfull : env.extract 0 (0 + (WhirMode.transparent.headerPrefix ++ (lenBytes ++ (airBody ++ whirBody))).size) =
      WhirMode.transparent.headerPrefix ++ (lenBytes ++ (airBody ++ whirBody)) := by
    rw [Nat.zero_add, ← hEnvEq]; exact byteArray_extract_full env
  have hs1 := byteArray_extract_front_split (bs := env) (a := WhirMode.transparent.headerPrefix)
    (b := lenBytes ++ (airBody ++ whirBody)) (pos := 0)
    (by simp only [ByteArray.size_append, hszH, hlenSz, hszEnv]; omega) hfull
  have hs2 := byteArray_extract_front_split (bs := env) (a := lenBytes) (b := airBody ++ whirBody) (pos := 4)
    (by simp only [ByteArray.size_append, hlenSz, hszEnv]; omega)
    (by simpa [hszH] using hs1.2)
  have hs3 := byteArray_extract_front_split (bs := env) (a := airBody) (b := whirBody) (pos := 8)
    (by simp only [ByteArray.size_append, hszEnv]; omega)
    (by simpa [hlenSz] using hs2.2)
  have hbyte : ∀ k (hk : k < 4), env.get! (4 + k) = lenBytes[k]'(by omega) := fun k hk => by
    have hlt : 4 + k < env.size := by omega
    have hg : env.get! (4 + k) = env[4 + k]'hlt := by simp [ByteArray.get!, hlt]; rfl
    rw [hg]
    have hlt2 : k < (env.extract 4 (4 + lenBytes.size)).data.size := by
      change k < (env.extract 4 (4 + lenBytes.size)).size
      rw [hs2.1, hlenSz]; exact hk
    have hltL : k < lenBytes.data.size := by change k < lenBytes.size; omega
    have h1 := congrArg (fun x : ByteArray => x.data[k]?) hs2.1
    rw [Array.getElem?_eq_getElem hlt2, Array.getElem?_eq_getElem hltL] at h1
    have h2 : (env.extract 4 (4 + lenBytes.size))[k]'hlt2 = lenBytes[k]'hltL :=
      Option.some.inj h1
    rw [ByteArray.getElem_extract] at h2
    exact h2
  have hlenEq :
      (env.get! 4).toNat + 256 * (env.get! 5).toNat +
      65536 * (env.get! 6).toNat + 16777216 * (env.get! 7).toNat = 4 + airBody.size := by
    rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]
    exact hlenVal
  have hhdrEq : env.extract 0 4 = WhirMode.transparent.headerPrefix := by simpa [hszH] using hs1.1
  have hge8 : ¬(env.size < 8) := by omega
  have hge4 : ¬(4 + airBody.size < 4) := by omega
  have hsub4 : 4 + airBody.size - 4 = airBody.size := by omega
  have hszOk : ¬(env.size < 8 + airBody.size) := by omega
  have htail : env.extract (8 + airBody.size) env.size = whirBody := by
    rw [← show 8 + airBody.size + whirBody.size = env.size by omega]; exact hs3.2
  unfold unpackAirEnvelope
  change (if env.size < 8 then failure else _) = _
  simp only [hge8, ↓reduceIte, hhdrEq, bne_self_eq_false, Bool.false_eq_true,
    hlenEq, hge4, hsub4, hszOk, hs3.1, htail]

theorem unpackAirEnvelope_packAirEnvelope (airBody whirBody : ByteArray)
    (hairSz : 4 + airBody.size < 2 ^ 32) :
    let airSection := WhirMode.transparent.headerPrefix ++ airBody
    let whirFull := WhirMode.transparent.headerPrefix ++ whirBody
    unpackAirEnvelope (packAirEnvelope airSection whirFull) .transparent =
      some (airSection, whirFull) := by
  intro airSection whirFull
  have hszH : WhirMode.transparent.headerPrefix.size = 4 := rfl
  have hszAir : airSection.size = 4 + airBody.size := by
    simp [airSection, ByteArray.size_append, hszH]
  have hszWhir : whirFull.size = 4 + whirBody.size := by
    simp [whirFull, ByteArray.size_append, hszH]
  have hextAir : airSection.extract 4 airSection.size = airBody := by
    have hfull : airSection.extract 0 (0 + (WhirMode.transparent.headerPrefix ++ airBody).size) =
        WhirMode.transparent.headerPrefix ++ airBody := by
      rw [Nat.zero_add]; exact byteArray_extract_full airSection
    have h := byteArray_extract_front_split (bs := airSection) (a := WhirMode.transparent.headerPrefix)
      (b := airBody) (pos := 0) (by simp [hszAir, ByteArray.size_append, hszH]) hfull
    simpa [hszH, hszAir] using h.2
  have hextWhir : whirFull.extract 4 whirFull.size = whirBody := by
    have hfull : whirFull.extract 0 (0 + (WhirMode.transparent.headerPrefix ++ whirBody).size) =
        WhirMode.transparent.headerPrefix ++ whirBody := by
      rw [Nat.zero_add]; exact byteArray_extract_full whirFull
    have h := byteArray_extract_front_split (bs := whirFull) (a := WhirMode.transparent.headerPrefix)
      (b := whirBody) (pos := 0) (by simp [hszWhir, ByteArray.size_append, hszH]) hfull
    simpa [hszH, hszWhir] using h.2
  let n := airSection.size
  let lenBytes : ByteArray :=
    ⟨#[(n % 256).toUInt8, ((n / 256) % 256).toUInt8,
       ((n / 65536) % 256).toUInt8, ((n / 16777216) % 256).toUInt8]⟩
  have hpack : packAirEnvelope airSection whirFull =
      WhirMode.transparent.headerPrefix ++ lenBytes ++ airBody ++ whirBody := by
    unfold packAirEnvelope
    rw [hextAir, hextWhir]
  rw [hpack]
  have hszL : lenBytes.size = 4 := rfl
  apply unpackAirEnvelope_of_parts lenBytes airBody whirBody hszL
  have hMod : ∀ m : Nat, ((m % 256).toUInt8).toNat = m % 256 := fun m => by
    change ((m % 256) % 256) = m % 256
    exact Nat.mod_mod m 256
  have hb0 : (lenBytes[0]'(by rw [hszL]; omega)).toNat = n % 256 := hMod n
  have hb1 : (lenBytes[1]'(by rw [hszL]; omega)).toNat = (n / 256) % 256 := hMod (n / 256)
  have hb2 : (lenBytes[2]'(by rw [hszL]; omega)).toNat = (n / 65536) % 256 := hMod (n / 65536)
  have hb3 : (lenBytes[3]'(by rw [hszL]; omega)).toNat = (n / 16777216) % 256 := hMod (n / 16777216)
  rw [hb0, hb1, hb2, hb3]
  have hn : n = 4 + airBody.size := hszAir
  omega

theorem extractWhirRoot0_of_prefix (root0 : Digest64) (frontRest backBytes : ByteArray) :
    let whirBody := WhirMode.transparent.headerPrefix ++
      (pushDigest64 ByteArray.empty root0 ++ frontRest) ++ backBytes
    extractWhirRoot0 whirBody = some root0 := by
  intro whirBody
  obtain ⟨hinit, hfront, _⟩ :=
    twoCursor_init_transparent (pushDigest64 ByteArray.empty root0 ++ frontRest) backBytes
  obtain ⟨hdig, _⟩ := readFrontDigest64_of_hasFrontPrefix hfront
  unfold extractWhirRoot0
  simp only [whirBody, hinit, bind, Option.bind_some, hdig]

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
