import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirSubs
import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.MerklePruned

/-!
# Pruned Merkle DAG Verification Subroutine Specification (`VerifyMdag`)

Proves the complete O(1)-composable forward-elimination specification `sub_verifyMdag_spec`
for `emitSubVerifyMdag sp pcs` (78 instructions):
- Maintains exact active-slot cardinality `s.j = actCnt`, non-aliasing bounds `numNodes ≤ 4096`,
  and an authenticated forest `trees : Nat → Option (Nat × MdagTree)` covering every initial
  leaf `(u, leafIdx u, leafDig u)` (`u < nUnique`) across arbitrary sequences of `k = 1`
  (`sibR`), `k = 2` (`sibL`), and `k = 0` (`both`) witness merge instructions.
- On `k = 3` (`mdag_root`), enforces `actCnt = 1`, pops the unique root tree `tRoot`, proves
  `tRoot.Valid blake2bWhirOracle ll Goldilocks.zero root`, restores `b2NextH` (`B2NextHOk`),
  and guarantees that ALL `4096` slots of `sp.L.nodes` have `c0 = 0` upon return (ready for
  subsequent WHIR rounds).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Active-Slot Counting & Field Arithmetic Helpers -/

private theorem countP_range_congr {n : Nat} {p q : Nat → Bool}
    (h : ∀ v < n, p v = q v) :
    (List.range n).countP p = (List.range n).countP q :=
  List.countP_congr (fun v hv => by simp [h v (List.mem_range.mp hv)])

private theorem countP_range_all_some {α : Type} {f : Nat → Option α} :
    ∀ n, (∀ v < n, (f v).isSome = true) →
      (List.range n).countP (fun v => (f v).isSome) = n
  | 0, _ => rfl
  | n + 1, hall => by
    rw [List.range_succ, List.countP_append, List.countP_singleton,
      hall n (by omega), countP_range_all_some n (fun v hv => hall v (by omega))]
    simp

private theorem countP_range_set_none {α : Type} {f : Nat → Option α} {u : Nat} :
    ∀ {n : Nat}, u < n → (f u).isSome = true →
      (List.range n).countP (fun v => (if v = u then none else f v).isSome) + 1 =
        (List.range n).countP (fun v => (f v).isSome)
  | 0, hu, _ => by omega
  | n + 1, hu, hs => by
    rw [List.range_succ, List.countP_append, List.countP_singleton,
      List.countP_append, List.countP_singleton]
    by_cases heq : u = n
    · subst heq
      have hpre : (List.range u).countP (fun v => (if v = u then none else f v).isSome) =
          (List.range u).countP (fun v => (f v).isSome) :=
        countP_range_congr (fun v hv => by simp [show v ≠ u by omega])
      rw [hpre, hs]; simp
    · have hlt : u < n := by omega
      have ih := countP_range_set_none (f := f) (u := u) (n := n) hlt hs
      have hne : n ≠ u := fun h => heq h.symm
      simp only [hne, ↓reduceIte]
      omega

private theorem countP_range_append_some {α : Type} {f : Nat → Option α} {n : Nat} {x : α} :
    (List.range (n + 1)).countP (fun v => (if v = n then some x else f v).isSome) =
      (List.range n).countP (fun v => (f v).isSome) + 1 := by
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  have hpre : (List.range n).countP (fun v => (if v = n then some x else f v).isSome) =
      (List.range n).countP (fun v => (f v).isSome) :=
    countP_range_congr (fun v hv => by simp [show v ≠ n by omega])
  rw [hpre]; simp

private theorem countP_range_pos_of_mem {α : Type} {f : Nat → Option α} {n u : Nat}
    (hu : u < n) (hs : (f u).isSome = true) :
    0 < (List.range n).countP (fun v => (f v).isSome) := by
  have := countP_range_set_none hu hs; omega

private theorem countP_range_eq_one_unique {α : Type} {f : Nat → Option α} {n u : Nat}
    (hcnt : (List.range n).countP (fun v => (f v).isSome) = 1)
    (hu : u < n) (hs : (f u).isSome = true) :
    ∀ v < n, v ≠ u → f v = none := by
  intro v hv hne
  cases hfv : f v with
  | none => rfl
  | some y =>
    have h1 := countP_range_set_none hu hs
    have h2 := countP_range_pos_of_mem (f := fun w => if w = u then none else f w)
      hv (by simp [hne, hfv])
    omega

private theorem countP_range_le {n : Nat} {p : Nat → Bool} :
    (List.range n).countP p ≤ n := by
  have h := List.countP_le_length (l := List.range n) (p := p)
  simpa [List.length_range] using h

private theorem gl_regLin_pInv2M1 (a : Goldilocks) :
    (a.add Goldilocks.zero).add ((Goldilocks.ofNat pInv2M1).mul a) = a.mul inv2Base := by
  rw [gl_regLin_scale]
  have h : Goldilocks.ofNat (pInv2M1 + 1) = inv2Base := by decide
  rw [h]
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_mul]; ring

private theorem gl_sub_zero_mul_inv2Base (a : Goldilocks) :
    (a.sub (Goldilocks.ofNat 0)).mul inv2Base = a.mul inv2Base := by
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_sub, toZMod_ofNat, gl_toZMod_mul]
  simp

private theorem gl_sub_eq_one_iff (a b : Goldilocks) :
    a.sub b = Goldilocks.one ↔ a = b.add Goldilocks.one := by
  constructor
  · intro h
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod h
    rw [gl_toZMod_sub, gl_toZMod_one] at hz
    rw [gl_toZMod_add, gl_toZMod_one]
    linear_combination hz
  · rintro rfl
    apply toZMod_injective
    rw [gl_toZMod_sub, gl_toZMod_add, gl_toZMod_one]
    ring

private theorem mdag_k0_pack_e (h0 h1 lvl1 idxP : Goldilocks) :
    ((((((GoldilocksExt5.embed idxP).mul extX).add (GoldilocksExt5.embed lvl1)).mul extX).add
      (GoldilocksExt5.embed h1)).mul extX).add (GoldilocksExt5.embed h0) =
    ⟨h0, h1, lvl1, idxP, Goldilocks.zero⟩ := by
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_mul, toModel_embed]
  ext <;> simp [GoldilocksExt5.toModel, extX, Fp5Model.embed, gl_toZMod_zero, gl_toZMod_one]

private theorem gl_lvl_eq_of_assert {lvl ll : Nat} (hlvl : lvl < 2 ^ 25) (hll : ll < 2 ^ 25)
    (h : ((GoldilocksExt5.embed ((Goldilocks.ofNat lvl).add Goldilocks.one)).sub
           (GoldilocksExt5.embed (Goldilocks.ofNat ll))).sub GoldilocksExt5.one =
         GoldilocksExt5.zero) :
    lvl = ll := by
  have hc0 : (((Goldilocks.ofNat lvl).add Goldilocks.one).sub (Goldilocks.ofNat ll)).sub
      Goldilocks.one = Goldilocks.zero := by
    have h0 := congrArg GoldilocksExt5.c0 h
    simpa [GoldilocksExt5.sub, GoldilocksExt5.embed, GoldilocksExt5.one, GoldilocksExt5.zero] using h0
  have heq : Goldilocks.ofNat lvl = Goldilocks.ofNat ll := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hc0
    rw [gl_toZMod_sub, gl_toZMod_sub, gl_toZMod_add, gl_toZMod_one, gl_toZMod_zero] at hz
    linear_combination hz
  have h1 := congrArg Goldilocks.toNat heq
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at h1
  exact h1

private theorem ext5_linMem_pNeg1_eq_zero {a b : GoldilocksExt5}
    (h : a.add ((GoldilocksExt5.embed (Goldilocks.ofNat pNeg1)).mul b) = GoldilocksExt5.zero) :
    a = b := by
  rw [show Goldilocks.ofNat pNeg1 = glNegOne by decide, ext5_add_negOne_mul,
    ext5_sub_eq_zero_iff] at h
  exact h

private theorem nodes_ge_3468 (L : H4MemLayout) : 3468 ≤ L.nodes := by
  unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag
    H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
    H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
    H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued
  omega

/-- RAM addresses preserved untouched by `emitSubVerifyMdag`. -/
def MdagUntouched (L : H4MemLayout) (a : Nat) : Prop :=
  a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.b2NextH ∧
  ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) ∧
  ¬(H4MemLayout.t0 ≤ a ∧ a < H4MemLayout.t7 + 1) ∧
  a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
  a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
  ¬(L.nodes ≤ a ∧ a < L.nodes + 4096)

theorem mdagUntouched_chCoreAddr (L : H4MemLayout) {a : Nat} (ha : ChCoreAddr a) :
    MdagUntouched L a := by
  have hb := chCoreAddr_bounds ha
  have hnd := nodes_ge_3468 L
  unfold MdagUntouched H4MemLayout.raL2 H4MemLayout.tmpSt H4MemLayout.b2NextH
    H4MemLayout.tmpDigW H4MemLayout.t0 H4MemLayout.t7 H4MemLayout.subI0 H4MemLayout.subI2
    H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2
  omega

/-! ## 2. `mdag_root` & `mdag_eq_loop` Helper (`b + 48 .. b + 77`) -/

section VerifyMdagSpec

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

private theorem sub_verifyMdag_root {sp : ScheduleParams} {pcs : SubPc}
    {fuel retSt ll numNodes hNext : Nat} {root : Digest64}
    {trees : Nat → Option (Nat × MdagTree)}
    {initLeaves : List (Nat × Goldilocks × Digest64)} {s0 s : FsmState}
    (hsub : PhaseSlice table pcs.verifyMdag (emitSubVerifyMdag sp pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hst : s.st = pcs.verifyMdag + 48)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true)
    (hstep0 : s0.step < s.step)
    (hnd_lt : sp.L.nodes + 4096 < Goldilocks.order)
    (_hnum : numNodes ≤ 4096)
    (hact : (List.range numNodes).countP (fun u => (trees u).isSome) ≤ 4096)
    (hj : s.j = Goldilocks.ofNat ((List.range numNodes).countP (fun u => (trees u).isSome)))
    (hy : s.y.c0 = Goldilocks.ofNat hNext)
    (hNext_bd : hNext + 26 * (2 ^ 24 - s.step) < 2 ^ 60)
    (hzero_hi : ∀ u, numNodes ≤ u → u < 4096 → (s.mem (sp.L.nodes + u)).c0 = Goldilocks.zero)
    (hslots : ∀ u < numNodes, match trees u with
      | none => (s.mem (sp.L.nodes + u)).c0 = Goldilocks.zero
      | some (lvl, t) =>
        (s.mem (sp.L.nodes + u)).c0 = Goldilocks.one ∧
        (s.mem (sp.L.nodes + u)).c2 = Goldilocks.ofNat lvl ∧
        lvl + (2 ^ 24 - s.step) < 2 ^ 25 ∧
        t.Valid blake2bWhirOracle lvl (s.mem (sp.L.nodes + u)).c3
          (tape.b2Table (s.mem (sp.L.nodes + u)).c1.toNat))
    (hleaves : ∀ l ∈ initLeaves, ∃ u < numNodes, ∃ lvl t, trees u = some (lvl, t) ∧ l ∈ t.leaves)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hone : s.mem H4MemLayout.constOne = GoldilocksExt5.one)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hll : s.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat ll))
    (hll_bd : ll < 2 ^ 25)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.curRootW root)
    (ht7 : (s.mem H4MemLayout.t7).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.verifyMdag + 78 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hkept0 : MemKept s0.mem s.mem (MdagUntouched sp.L)) :
    ∃ (tRoot : MdagTree) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s0.step < s'.step ∧ s'.st = retSt ∧
      tRoot.Valid blake2bWhirOracle ll Goldilocks.zero root ∧
      (∀ l ∈ initLeaves, l ∈ tRoot.leaves) ∧
      (∀ u < 4096, (s'.mem (sp.L.nodes + u)).c0 = Goldilocks.zero) ∧
      B2NextHOk s' ∧
      MemKept s0.mem s'.mem (MdagUntouched sp.L) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hnd3468 : 3468 ≤ sp.L.nodes := nodes_ge_3468 sp.L
  -- `b+48..50`: assert `j = 1`
  obtain ⟨f1, hf1, hr1⟩ := elim_copyReg (by rw [hst]; ps_at hsub, 48) (by rw [hst]; ps_at hsub, 49)
    (Or.inr (Or.inl rfl)) hrun
  rw [fsmRegSel_j] at hr1
  obtain ⟨hactEq1_gl, f2, hf2, hr2⟩ := elim_assertA0_eq (by ps_at hsub, 50) hfail (by omega) hr1
  dsimp only at hactEq1_gl hr2
  have hactEq1 : (List.range numNodes).countP (fun u => (trees u).isSome) = 1 := by
    rw [hj] at hactEq1_gl
    have h := congrArg Goldilocks.toNat hactEq1_gl
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
        gl_toNat_ofNat_lt (by decide)] at h
    exact h
  -- `b+51..55`: `b2NextH := y = embed hNext` via `opMHorner constZero`
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at hsub, 51) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨f4, hf4, hr4⟩ := elim_setA0 (by ps_at hsub, 52) hr3
  dsimp only at hr4
  obtain ⟨f5, hf5, hr5⟩ := elim_movJ (by ps_at hsub, 53) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_horner_once (by ps_at hsub, 54) rfl
    (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  have hy_id : (GoldilocksExt5.one.mul s.y).add GoldilocksExt5.zero = s.y := by
    apply toModel_injective
    simp only [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_one, ext5_toModel_zero]; ring
  rw [hone, hzero, hy_id] at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_abs (by ps_at hsub, 55) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  -- `b+56..57`: pop unique root slot `uRoot` and assert `idxRoot = 0`
  obtain ⟨huR_lt, _, hmvR_c0, f8, hf8, hr8⟩ := elim_markNode (by ps_at hsub, 56) hnd_lt hr7
  dsimp only at huR_lt hmvR_c0 hr8
  set uR : Nat := (tape.witScalar (s.step + 2 + 1 + 1 + 1 + 1 + 1 + 1)).toNat
  have hnd_ne_b2 : sp.L.nodes + uR ≠ H4MemLayout.b2NextH := by unfold H4MemLayout.b2NextH; omega
  rw [mw_ne hnd_ne_b2] at hmvR_c0
  have huR_lt_num : uR < numNodes := by
    by_contra hge
    have hz := hzero_hi uR (by omega) huR_lt
    rw [hz] at hmvR_c0
    exact (by decide : Goldilocks.zero ≠ Goldilocks.one) hmvR_c0
  cases htrR : trees uR with
  | none =>
    have hslot := hslots uR huR_lt_num
    rw [htrR] at hslot
    rw [hslot] at hmvR_c0
    exact absurd hmvR_c0 (by decide)
  | some pR =>
    rcases pR with ⟨lvlR, tR⟩
    have hslotR := hslots uR huR_lt_num
    rw [htrR] at hslotR
    rcases hslotR with ⟨_, hlvlR_mem, hlvlR_bd, htR_val⟩
    have hallNone : ∀ v < numNodes, v ≠ uR → trees v = none :=
      countP_range_eq_one_unique hactEq1 huR_lt_num (by simp [htrR])
    obtain ⟨hidxR0, f9, hf9, hr9⟩ := elim_assertA0_eq (by ps_at hsub, 57) hfail (by omega) hr8
    dsimp only at hidxR0 hr9
    rw [mw_ne hnd_ne_b2] at hidxR0
    have hidxR_zero : (s.mem (sp.L.nodes + uR)).c3 = Goldilocks.zero := hidxR0
    rw [hidxR_zero] at htR_val
    -- `b+58..64`: `t0 := e`, assert `(lvlR + 1) - ll - 1 = 0` → `lvlR = ll`
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at hsub, 58) (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    obtain ⟨f11, hf11, hr11⟩ := elim_copyReg (by ps_at hsub, 59) (by ps_at hsub, 60)
      (Or.inr (Or.inr rfl)) hr10
    rw [fsmRegSel_a1] at hr11; dsimp only at hr11
    obtain ⟨f12, hf12, hr12⟩ := elim_setE0 (by ps_at hsub, 61) hr11
    dsimp only at hr12
    obtain ⟨_, f13, hf13, hr13⟩ := elim_subMem_abs (by ps_at hsub, 62) (gl_lt_order_of_le_65536 (by decide)) hr12
    dsimp only at hr13
    obtain ⟨_, f14, hf14, hr14⟩ := elim_subMem_abs (by ps_at hsub, 63) (gl_lt_order_of_le_65536 (by decide)) hr13
    dsimp only at hr14
    obtain ⟨hassertLvl, f15, hf15, hr15⟩ := elim_assertE0 (by ps_at hsub, 64) hr14
    dsimp only at hassertLvl hr15
    rw [mw_ne hnd_ne_b2, mw_ne (by decide : H4MemLayout.rCurLl ≠ H4MemLayout.t0),
      mw_ne (by unfold H4MemLayout.rCurLl; omega),
      mw_ne (by decide : H4MemLayout.rCurLl ≠ H4MemLayout.b2NextH), hll,
      mw_ne (by decide : H4MemLayout.constOne ≠ H4MemLayout.t0),
      mw_ne (by unfold H4MemLayout.constOne; omega),
      mw_ne (by decide : H4MemLayout.constOne ≠ H4MemLayout.b2NextH), hone,
      hlvlR_mem] at hassertLvl
    have hstep_lt : s.step < 2 ^ 24 := step_lt_2p24_of_accept hrun
    have hlvlEq : lvlR = ll := gl_lvl_eq_of_assert (by omega) hll_bd hassertLvl
    subst hlvlEq
    -- `b+65..69`: unpack `hRoot` (`t0.c0`) into `tmpDigW` via `b2UnpackRaw`
    obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at hsub, 65) (gl_lt_order_of_le_65536 (by decide)) hr15
    dsimp only at hr16
    obtain ⟨_, f17, hf17, hr17⟩ := elim_storeA0_abs (by ps_at hsub, 66) (gl_lt_order_of_le_65536 (by decide)) hr16
    dsimp only at hr17
    obtain ⟨_, f18, hf18, hr18⟩ := elim_storeImm_abs (by ps_at hsub, 67) (gl_lt_order_of_le_65536 (by decide)) hr17
    dsimp only at hr18
    obtain ⟨_, f19, hf19, hr19⟩ := elim_storeImm_abs (by ps_at hsub, 68) (gl_lt_order_of_le_65536 (by decide)) hr18
    dsimp only at hr19
    set hRoot : Nat := (s.mem (sp.L.nodes + uR)).c1.toNat
    have hhRoot_lt : hRoot < Goldilocks.order := Goldilocks.toNat_lt_order _
    obtain ⟨f20, s20, hf20, hstep20, hst20, hdig20, hkept20, hr20⟩ :=
      sub_b2UnpackRaw_spec (hId := hRoot) (dst := H4MemLayout.tmpDigW) hunp rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              mw_ne (by decide), mw_ne (by unfold H4MemLayout.constExtX2; omega),
              mw_ne (by decide), hx2])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_eq]; dsimp only
            rw [mw_ne hnd_ne_b2, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero,
              gl_ofNat_toNat])
        hhRoot_lt (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
        (fun k hk => by unfold H4MemLayout.tmpDigW H4MemLayout.constExtX2 H4MemLayout.raL2
                          H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2
                          H4MemLayout.tmpSt; omega)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsU hr19
    obtain ⟨_, f21, hf21, hr21⟩ := elim_storeImm_abs (by rw [hst20]; ps_at hsub, 69)
      (gl_lt_order_of_le_65536 (by decide)) hr20
    -- `b+70..75`: compare `tmpDigW[0..7] == curRootW[0..7]`
    have heqLoop : ∀ (rem : Nat) (hrem : rem ≤ 8) {f : Nat} {st0 : FsmState},
        st0.st = pcs.verifyMdag + 70 →
        (st0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (8 - rem) →
        MemHasDigestW8 st0.mem H4MemLayout.tmpDigW (tape.b2Table hRoot) →
        MemHasDigestW8 st0.mem H4MemLayout.curRootW root →
        runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
        (∀ i, 8 - rem ≤ i → i < 8 → digestWord (tape.b2Table hRoot) i = digestWord root i) ∧
        ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = pcs.verifyMdag + 76 ∧
          MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.subI0) ∧
          runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
      intro rem
      induction rem with
      | zero =>
        intro _ f st0 hst0 hi0 _ _ hr
        obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 70)
          (gl_lt_order_of_le_65536 (by decide)) hr
        obtain ⟨fb, hfb, hrb⟩ := elim_brEq_taken (by ps_at hsub, 71) (by omega)
          (by dsimp only; exact hi0) hra
        dsimp only at hrb
        let st1 : FsmState := { st0 with step := st0.step + 1 + 1, st := pcs.verifyMdag + 76, a0 := (st0.mem H4MemLayout.subI0).c0 }
        exact ⟨fun i h1 h2 => by omega, fb, st1, by omega, by dsimp only [st1]; omega, rfl, fun _ _ => rfl, hrb⟩
      | succ r ih =>
        intro hrle f st0 hst0 hi0 htmp hcur hr
        set k0 : Nat := 8 - (r + 1)
        obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 70)
          (gl_lt_order_of_le_65536 (by decide)) hr
        obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at hsub, 71) (by omega)
          (by dsimp only; rw [hi0]
              exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hra
        dsimp only at hrb
        have ha0_k0 : (st0.mem H4MemLayout.subI0).c0.toNat = k0 := by
          rw [hi0, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
        obtain ⟨_, fc, hfc, hrc⟩ := elim_loadE_idx (by ps_at hsub, 72)
          (by dsimp only; rw [ha0_k0]; unfold H4MemLayout.tmpDigW Goldilocks.order; omega) hrb
        dsimp only at hrc
        obtain ⟨_, fd, hfd, hrd⟩ := elim_subMem_idx (by ps_at hsub, 73)
          (by dsimp only; rw [ha0_k0]; unfold H4MemLayout.curRootW Goldilocks.order; omega) hrc
        dsimp only at hrd
        obtain ⟨hzeroE, fe, hfe, hre⟩ := elim_assertE0 (by ps_at hsub, 74) hrd
        dsimp only at hzeroE hre
        rw [ha0_k0, htmp k0 (by omega), hcur k0 (by omega)] at hzeroE
        have hwk : digestWord (tape.b2Table hRoot) k0 = digestWord root k0 :=
          ext5OfU64W_inj ((ext5_sub_eq_zero_iff _ _).mp hzeroE)
        obtain ⟨_, ff, hff, hrf⟩ := elim_storeA0_abs (by ps_at hsub, 75)
          (gl_lt_order_of_le_65536 (by decide)) hre
        dsimp only at hrf
        obtain ⟨hrest, fF, sF, hfF, hstepF, hstF, hkeptF, hrF⟩ :=
          ih (by omega) rfl
            (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
                rw [hi0, gl_ofNat_add, show k0 + 1 = 8 - r by omega])
            (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.subI0; omega), htmp i hi])
            (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega), hcur i hi])
            hrf
        refine ⟨fun i h1 h2 => ?_, fF, sF, by omega, by dsimp only at hstepF; omega, hstF,
          fun a ha => by rw [hkeptF a ha]; dsimp only; rw [mw_ne ha], hrF⟩
        by_cases hik : i = k0
        · rw [hik]; exact hwk
        · exact hrest i (by omega) h2
    have hcur20 : MemHasDigestW8 s20.mem H4MemLayout.curRootW root := fun i hi => by
      rw [hkept20 _ ⟨by unfold H4MemLayout.curRootW H4MemLayout.subI2; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subT0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.tmpDigW; omega⟩]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.raL2; omega),
        mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.subT2; omega),
        mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.subT1; omega),
        mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.t0; omega),
        mw_ne (by unfold H4MemLayout.curRootW; omega),
        mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.b2NextH; omega), hroot i hi]
    obtain ⟨hwordsEq, f22, s22, hf22, hstep22, hst22, hkept22, hr22⟩ :=
      heqLoop 8 (le_refl _) rfl (by dsimp only; rw [mw_eq]; rfl)
        (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.subI0; omega), hdig20 i hi])
        (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega), hcur20 i hi])
        hr21
    have hrootEq : tape.b2Table hRoot = root := digest64_ext_words (fun i hi => hwordsEq i (by omega) hi)
    rw [hrootEq] at htR_val
    -- `b+76..77`: `iRet t7`
    obtain ⟨_, f23, hf23, hr23⟩ := elim_ret (by rw [hst22]; ps_at hsub, 76)
      (by rw [hst22]; ps_at hsub, 77) (gl_lt_order_of_le_65536 (by decide)) hr22
    have hkeep22_not_nd : ∀ a, a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 →
        a ≠ H4MemLayout.subT2 → a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.t0 →
        a ≠ H4MemLayout.b2NextH → ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
        a ≠ sp.L.nodes + uR → s22.mem a = s.mem a := by
      intro a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [hkept22 a h1]; dsimp only
      rw [mw_ne h1, hkept20 a ⟨h2, h3, h4, h10⟩]; dsimp only
      rw [mw_ne h7, mw_ne h6, mw_ne h5, mw_ne h8, mw_ne h11, mw_ne h9]
    refine ⟨tR, f23, _, by omega, ?_, ?_, htR_val, ?_, ?_, ?_, ?_, hr23⟩
    · dsimp only at hstep20 hstep22 ⊢; omega
    · dsimp only
      rw [hkeep22_not_nd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by unfold H4MemLayout.t7 H4MemLayout.tmpDigW; omega)
            (by unfold H4MemLayout.t7; omega), ht7, gl_toNat_ofNat_lt hret]
    · intro l hl
      obtain ⟨u, hu, lvl, t, htu, hlt⟩ := hleaves l hl
      have huEq : u = uR := by
        by_contra hne
        have := hallNone u hu hne
        rw [this] at htu; cases htu
      subst huEq; rw [htrR] at htu
      rcases Option.some.inj htu with hpair
      rcases Prod.mk.inj hpair with ⟨_, rfl⟩
      exact hlt
    · intro u hu
      dsimp only
      by_cases huEq : u = uR
      · subst huEq
        rw [hkept22 _ (by unfold H4MemLayout.subI0; omega)]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.subI0; omega),
          hkept20 _ ⟨by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.tmpSt; omega,
            by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.tmpDigW; omega⟩]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL2; omega), mw_ne (by unfold H4MemLayout.subT2; omega),
          mw_ne (by unfold H4MemLayout.subT1; omega), mw_ne (by unfold H4MemLayout.t0; omega), mw_eq]
      · rw [hkeep22_not_nd _ (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega)
              (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.subT0; omega)
              (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega)
              (by unfold H4MemLayout.raL2; omega) (by unfold H4MemLayout.t0; omega)
              (by unfold H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.tmpDigW; omega)
              (by omega)]
        by_cases hlt : u < numNodes
        · have hslot := hslots u hlt
          rw [hallNone u hlt huEq] at hslot; exact hslot
        · exact hzero_hi u (by omega) hu
    · refine ⟨hNext, ?_, by dsimp only at hstep20 hstep22 ⊢; omega⟩
      dsimp only
      rw [hkept22 _ (by decide)]; dsimp only
      rw [mw_ne (by decide), hkept20 _ ⟨by decide, by decide, by decide,
            by unfold H4MemLayout.b2NextH H4MemLayout.tmpDigW; omega⟩]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        mw_ne hnd_ne_b2.symm, mw_eq, hy]
    · intro a ha
      dsimp only
      rw [hkeep22_not_nd a ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.1 ha.2.2.2.2.2.2.2.1
            ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.1
            (fun h => ha.2.2.2.2.1 ⟨by rw [h], by rw [h]; decide⟩)
            ha.2.2.1 ha.2.2.2.1 (fun h => ha.2.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩),
          hkept0 a ha]

/-! ## 3. Main `mdag_loop` Inductive Invariant (`b + 6 .. b + 47`) -/

private theorem sub_verifyMdag_loop {sp : ScheduleParams} {pcs : SubPc}
    {fuel retSt ll numNodes hNext : Nat} {root : Digest64}
    {trees : Nat → Option (Nat × MdagTree)}
    {initLeaves : List (Nat × Goldilocks × Digest64)} {s0 s : FsmState}
    (hsub : PhaseSlice table pcs.verifyMdag (emitSubVerifyMdag sp pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hst : s.st = pcs.verifyMdag + 6)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true)
    (hstep0 : s0.step < s.step)
    (hnd_mem : memSize ≤ sp.L.nodes + 4096)
    (hnd_lt : sp.L.nodes + 4096 < Goldilocks.order)
    (hnum : numNodes ≤ 4096)
    (hidx : s.idx = Goldilocks.ofNat numNodes)
    (hj : s.j = Goldilocks.ofNat ((List.range numNodes).countP (fun u => (trees u).isSome)))
    (hy : s.y.c0 = Goldilocks.ofNat hNext)
    (hNext_bd : hNext + 26 * (2 ^ 24 - s.step) < 2 ^ 60)
    (hzero_hi : ∀ u, numNodes ≤ u → u < 4096 → (s.mem (sp.L.nodes + u)).c0 = Goldilocks.zero)
    (hslots : ∀ u < numNodes, match trees u with
      | none => (s.mem (sp.L.nodes + u)).c0 = Goldilocks.zero
      | some (lvl, t) =>
        (s.mem (sp.L.nodes + u)).c0 = Goldilocks.one ∧
        (s.mem (sp.L.nodes + u)).c2 = Goldilocks.ofNat lvl ∧
        lvl + (2 ^ 24 - s.step) < 2 ^ 25 ∧
        t.Valid blake2bWhirOracle lvl (s.mem (sp.L.nodes + u)).c3
          (tape.b2Table (s.mem (sp.L.nodes + u)).c1.toNat))
    (hleaves : ∀ l ∈ initLeaves, ∃ u < numNodes, ∃ lvl t, trees u = some (lvl, t) ∧ l ∈ t.leaves)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hone : s.mem H4MemLayout.constOne = GoldilocksExt5.one)
    (hx : s.mem H4MemLayout.constExtX = extX)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hll : s.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat ll))
    (hll_bd : ll < 2 ^ 25)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.curRootW root)
    (ht7 : (s.mem H4MemLayout.t7).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.verifyMdag + 78 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hkept0 : MemKept s0.mem s.mem (MdagUntouched sp.L)) :
    ∃ (tRoot : MdagTree) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s0.step < s'.step ∧ s'.st = retSt ∧
      tRoot.Valid blake2bWhirOracle ll Goldilocks.zero root ∧
      (∀ l ∈ initLeaves, l ∈ tRoot.leaves) ∧
      (∀ u < 4096, (s'.mem (sp.L.nodes + u)).c0 = Goldilocks.zero) ∧
      B2NextHOk s' ∧
      MemKept s0.mem s'.mem (MdagUntouched sp.L) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  induction fuel using Nat.strong_induction_on generalizing numNodes hNext trees s with
  | ind fuel ih =>
    have hnd3468 : 3468 ≤ sp.L.nodes := nodes_ge_3468 sp.L
    have hstep_lt : s.step < 2 ^ 24 := step_lt_2p24_of_accept hrun
    have hact_le : (List.range numNodes).countP (fun u => (trees u).isSome) ≤ numNodes := countP_range_le
    obtain ⟨f1, hf1, hr1⟩ := elim_witA0 (by rw [hst]; ps_at hsub, 6) hrun
    set kW : Goldilocks := tape.witScalar s.step
    by_cases hk1 : kW = Goldilocks.ofNat 1
    · -- `k = 1` (`mdag_k1`, `b+11..14`): child is left (`bit = 0`), sibling is right (`sibR`)
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 7) (by omega) (by dsimp only; exact hk1) hr1
      dsimp only at hr2
      obtain ⟨hu_lt, _, hmv_c0, f3, hf3, hr3⟩ := elim_markNode (by ps_at hsub, 11) hnd_lt hr2
      dsimp only at hu_lt hmv_c0 hr3
      set u : Nat := (tape.witScalar (s.step + 1 + 1)).toNat
      have hu_lt_num : u < numNodes := by
        by_contra hge
        have hz := hzero_hi u (by omega) hu_lt
        rw [hz] at hmv_c0
        exact (by decide : Goldilocks.zero ≠ Goldilocks.one) hmv_c0
      cases htru : trees u with
      | none =>
        have hslot := hslots u hu_lt_num
        rw [htru] at hslot; rw [hslot] at hmv_c0; exact absurd hmv_c0 (by decide)
      | some pu =>
        rcases pu with ⟨lvl, t⟩
        have hslot := hslots u hu_lt_num
        rw [htru] at hslot
        rcases hslot with ⟨_, hlvl_mem, hlvl_bd, ht_val⟩
        obtain ⟨f4, hf4, hr4⟩ := elim_mergeSib0 (by ps_at hsub, 12) hr3
        dsimp only at hr4
        obtain ⟨hcomp, f5, hf5, hr5⟩ := elim_mergeSib1 (by ps_at hsub, 13) (by decide) hr4
        dsimp only at hcomp hr5
        rw [hy] at hcomp
        rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hcomp
        have ha0_num : s.idx.toNat = numNodes := by
          rw [hidx, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
        obtain ⟨hnd_num_lt, f6, hf6, hr6⟩ := elim_storeE_idx (by ps_at hsub, 14)
          (by dsimp only; rw [ha0_num]; omega) hr5
        dsimp only at hnd_num_lt hr6
        rw [ha0_num] at hnd_num_lt hr6
        have hnum_lt_4096 : numNodes < 4096 := by omega
        set sibD : Digest64 := packTableDigest tape.packTable (8 * hNext + 4)
        set tNew : MdagTree := .sibR lvl (s.mem (sp.L.nodes + u)).c3
          (tape.b2Table (s.mem (sp.L.nodes + u)).c1.toNat) sibD t
        let trees' : Nat → Option (Nat × MdagTree) := fun v =>
          if v = numNodes then some (lvl + 1, tNew)
          else if v = u then none
          else trees v
        have hcnt' : (List.range (numNodes + 1)).countP (fun v => (trees' v).isSome) =
            (List.range numNodes).countP (fun v => (trees v).isSome) := by
          have h1 := countP_range_append_some (f := fun v => if v = u then none else trees v)
            (n := numNodes) (x := (lvl + 1, tNew))
          have h2 := countP_range_set_none (f := trees) hu_lt_num (by rw [htru]; rfl)
          change (List.range (numNodes + 1)).countP
            (fun v => (if v = numNodes then some (lvl + 1, tNew) else if v = u then none else trees v).isSome) = _
          rw [h1, h2]
        have hhy' : (⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩ : GoldilocksExt5).c0 =
            Goldilocks.ofNat (hNext + 26) := by
          dsimp only; rw [hy, gl_ofNat_add]
        have hkeepM : ∀ a, ¬(sp.L.nodes ≤ a ∧ a < sp.L.nodes + 4096) →
            memWrite (memWrite s.mem (sp.L.nodes + u)
              ⟨Goldilocks.zero, (s.mem (sp.L.nodes + u)).c1, (s.mem (sp.L.nodes + u)).c2,
               (s.mem (sp.L.nodes + u)).c3, (s.mem (sp.L.nodes + u)).c4⟩)
              (sp.L.nodes + numNodes)
              ⟨Goldilocks.one, s.y.c0, (s.mem (sp.L.nodes + u)).c2.add Goldilocks.one,
               ((s.mem (sp.L.nodes + u)).c3.sub (Goldilocks.ofNat 0)).mul inv2Base, Goldilocks.zero⟩ a =
            s.mem a := fun a ha => by
          rw [mw_ne (by intro h; exact ha ⟨by omega, by omega⟩),
            mw_ne (by intro h; exact ha ⟨by omega, by omega⟩)]
        obtain ⟨tR, fF, sF, hfF, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩ :=
          ih f6 (by omega) (numNodes := numNodes + 1) (hNext := hNext + 26) (trees := trees')
            rfl hr6 (by dsimp only; omega) (by omega)
            (by dsimp only; rw [hidx, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add])
            (by dsimp only; rw [hcnt', hj]) hhy' (by dsimp only; omega)
            (fun v hv1 hv2 => by
              dsimp only
              rw [mw_ne (by omega), mw_ne (by omega)]; exact hzero_hi v (by omega) hv2)
            (fun v hv => by
              dsimp only
              by_cases hvn : v = numNodes
              · subst hvn
                simp only [trees', ↓reduceIte]
                rw [mw_eq]; dsimp only
                refine ⟨rfl, ?_, by omega, ?_⟩
                · rw [hlvl_mem, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
                · rw [hy, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), gl_sub_zero_mul_inv2Base]
                  exact ⟨rfl, rfl, hcomp, ht_val⟩
              · by_cases hvu : v = u
                · subst hvu
                  simp only [trees', hvn, ↓reduceIte]
                  rw [mw_ne (by omega), mw_eq]
                · simp only [trees', hvn, hvu, ↓reduceIte]
                  rw [mw_ne (by omega), mw_ne (by omega)]
                  have hs := hslots v (by omega)
                  cases htv : trees v with
                  | none => rw [htv] at hs; exact hs
                  | some pv =>
                    rcases pv with ⟨lv, tv⟩; rw [htv] at hs
                    exact ⟨hs.1, hs.2.1, by omega, hs.2.2.2⟩)
            (fun l hl => by
              obtain ⟨v, hv, lv, tv, htv, hlt⟩ := hleaves l hl
              by_cases hvu : v = u
              · subst hvu; rw [htru] at htv
                rcases Prod.mk.inj (Option.some.inj htv) with ⟨rfl, rfl⟩
                exact ⟨numNodes, by omega, lvl + 1, tNew, by simp [trees'], hlt⟩
              · exact ⟨v, by omega, lv, tv, by simp [trees', show v ≠ numNodes by omega, hvu, htv], hlt⟩)
            (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constZero; omega), hzero])
            (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constOne; omega), hone])
            (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constExtX; omega), hx])
            (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constExtX2; omega), hx2])
            (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.rCurLl; omega), hll])
            (fun i hi => by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.curRootW; omega), hroot i hi])
            (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.t7; omega), ht7])
            (fun a ha => by dsimp only; rw [hkeepM a ha.2.2.2.2.2.2.2.2.2.2, hkept0 a ha])
        exact ⟨tR, fF, sF, by omega, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩
    · obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 7) (by omega)
        (by dsimp only; exact hk1) hr1
      dsimp only at hr2
      by_cases hk2 : kW = Goldilocks.ofNat 2
      · -- `k = 2` (`mdag_k2`, `b+15..18`): child is right (`bit = 1`), sibling is left (`sibL`)
        obtain ⟨f3, hf3, hr3⟩ := elim_brEq_taken (by ps_at hsub, 8) (by omega) (by dsimp only; exact hk2) hr2
        dsimp only at hr3
        obtain ⟨hu_lt, _, hmv_c0, f4, hf4, hr4⟩ := elim_markNode (by ps_at hsub, 15) hnd_lt hr3
        dsimp only at hu_lt hmv_c0 hr4
        set u : Nat := (tape.witScalar (s.step + 1 + 1 + 1)).toNat
        have hu_lt_num : u < numNodes := by
          by_contra hge
          have hz := hzero_hi u (by omega) hu_lt
          rw [hz] at hmv_c0; exact (by decide : Goldilocks.zero ≠ Goldilocks.one) hmv_c0
        cases htru : trees u with
        | none =>
          have hslot := hslots u hu_lt_num
          rw [htru] at hslot; rw [hslot] at hmv_c0; exact absurd hmv_c0 (by decide)
        | some pu =>
          rcases pu with ⟨lvl, t⟩
          have hslot := hslots u hu_lt_num
          rw [htru] at hslot
          rcases hslot with ⟨_, hlvl_mem, hlvl_bd, ht_val⟩
          obtain ⟨f5, hf5, hr5⟩ := elim_mergeSib0 (by ps_at hsub, 16) hr4
          dsimp only at hr5
          obtain ⟨hcomp, f6, hf6, hr6⟩ := elim_mergeSib1 (by ps_at hsub, 17) (by decide) hr5
          dsimp only at hcomp hr6
          rw [hy] at hcomp
          rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hcomp
          have ha0_num : s.idx.toNat = numNodes := by
            rw [hidx, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
          obtain ⟨hnd_num_lt, f7, hf7, hr7⟩ := elim_storeE_idx (by ps_at hsub, 18)
            (by dsimp only; rw [ha0_num]; omega) hr6
          dsimp only at hnd_num_lt hr7
          rw [ha0_num] at hnd_num_lt hr7
          have hnum_lt_4096 : numNodes < 4096 := by omega
          set sibD : Digest64 := packTableDigest tape.packTable (8 * hNext + 0)
          set tNew : MdagTree := .sibL lvl (s.mem (sp.L.nodes + u)).c3
            sibD (tape.b2Table (s.mem (sp.L.nodes + u)).c1.toNat) t
          let trees' : Nat → Option (Nat × MdagTree) := fun v =>
            if v = numNodes then some (lvl + 1, tNew)
            else if v = u then none
            else trees v
          have hcnt' : (List.range (numNodes + 1)).countP (fun v => (trees' v).isSome) =
              (List.range numNodes).countP (fun v => (trees v).isSome) := by
            have h1 := countP_range_append_some (f := fun v => if v = u then none else trees v)
              (n := numNodes) (x := (lvl + 1, tNew))
            have h2 := countP_range_set_none (f := trees) hu_lt_num (by rw [htru]; rfl)
            change (List.range (numNodes + 1)).countP
              (fun v => (if v = numNodes then some (lvl + 1, tNew) else if v = u then none else trees v).isSome) = _
            rw [h1, h2]
          have hhy' : (⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩ : GoldilocksExt5).c0 =
              Goldilocks.ofNat (hNext + 26) := by
            dsimp only; rw [hy, gl_ofNat_add]
          have hkeepM : ∀ a, ¬(sp.L.nodes ≤ a ∧ a < sp.L.nodes + 4096) →
              memWrite (memWrite s.mem (sp.L.nodes + u)
                ⟨Goldilocks.zero, (s.mem (sp.L.nodes + u)).c1, (s.mem (sp.L.nodes + u)).c2,
                 (s.mem (sp.L.nodes + u)).c3, (s.mem (sp.L.nodes + u)).c4⟩)
                (sp.L.nodes + numNodes)
                ⟨Goldilocks.one, s.y.c0, (s.mem (sp.L.nodes + u)).c2.add Goldilocks.one,
                 ((s.mem (sp.L.nodes + u)).c3.sub (Goldilocks.ofNat 1)).mul inv2Base, Goldilocks.zero⟩ a =
              s.mem a := fun a ha => by
            rw [mw_ne (by intro h; exact ha ⟨by omega, by omega⟩),
              mw_ne (by intro h; exact ha ⟨by omega, by omega⟩)]
          obtain ⟨tR, fF, sF, hfF, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩ :=
            ih f7 (by omega) (numNodes := numNodes + 1) (hNext := hNext + 26) (trees := trees')
              rfl hr7 (by dsimp only; omega) (by omega)
              (by dsimp only; rw [hidx, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add])
              (by dsimp only; rw [hcnt', hj]) hhy' (by dsimp only; omega)
              (fun v hv1 hv2 => by
                dsimp only; rw [mw_ne (by omega), mw_ne (by omega)]; exact hzero_hi v (by omega) hv2)
              (fun v hv => by
                dsimp only
                by_cases hvn : v = numNodes
                · subst hvn
                  simp only [trees', ↓reduceIte]
                  rw [mw_eq]; dsimp only
                  refine ⟨rfl, ?_, by omega, ?_⟩
                  · rw [hlvl_mem, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
                  · rw [hy, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
                    exact ⟨rfl, rfl, hcomp, ht_val⟩
                · by_cases hvu : v = u
                  · subst hvu; simp only [trees', hvn, ↓reduceIte]; rw [mw_ne (by omega), mw_eq]
                  · simp only [trees', hvn, hvu, ↓reduceIte]
                    rw [mw_ne (by omega), mw_ne (by omega)]
                    have hs := hslots v (by omega)
                    cases htv : trees v with
                    | none => rw [htv] at hs; exact hs
                    | some pv =>
                      rcases pv with ⟨lv, tv⟩; rw [htv] at hs
                      exact ⟨hs.1, hs.2.1, by omega, hs.2.2.2⟩)
              (fun l hl => by
                obtain ⟨v, hv, lv, tv, htv, hlt⟩ := hleaves l hl
                by_cases hvu : v = u
                · subst hvu; rw [htru] at htv
                  rcases Prod.mk.inj (Option.some.inj htv) with ⟨rfl, rfl⟩
                  exact ⟨numNodes, by omega, lvl + 1, tNew, by simp [trees'], hlt⟩
                · exact ⟨v, by omega, lv, tv, by simp [trees', show v ≠ numNodes by omega, hvu, htv], hlt⟩)
              (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constZero; omega), hzero])
              (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constOne; omega), hone])
              (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constExtX; omega), hx])
              (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.constExtX2; omega), hx2])
              (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.rCurLl; omega), hll])
              (fun i hi => by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.curRootW; omega), hroot i hi])
              (by dsimp only; rw [hkeepM _ (by unfold H4MemLayout.t7; omega), ht7])
              (fun a ha => by dsimp only; rw [hkeepM a ha.2.2.2.2.2.2.2.2.2.2, hkept0 a ha])
          exact ⟨tR, fF, sF, by omega, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩
      · obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at hsub, 8) (by omega)
          (by dsimp only; exact hk2) hr2
        dsimp only at hr3
        by_cases hk0 : kW = Goldilocks.ofNat 0
        · -- `k = 0` (`mdag_k0`, `b+19..47`): merge two active siblings `(u0, u1)` (`both`)
          obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 9) (by omega) (by dsimp only; exact hk0) hr3
          dsimp only at hr4
          obtain ⟨hu0_lt, _, hmv0_c0, f5, hf5, hr5⟩ := elim_markNode (by ps_at hsub, 19) hnd_lt hr4
          dsimp only at hu0_lt hmv0_c0 hr5
          set u0 : Nat := (tape.witScalar (s.step + 1 + 1 + 1 + 1)).toNat
          have hu0_lt_num : u0 < numNodes := by
            by_contra hge
            have hz := hzero_hi u0 (by omega) hu0_lt
            rw [hz] at hmv0_c0; exact (by decide : Goldilocks.zero ≠ Goldilocks.one) hmv0_c0
          cases htr0 : trees u0 with
          | none =>
            have hslot := hslots u0 hu0_lt_num
            rw [htr0] at hslot; rw [hslot] at hmv0_c0; exact absurd hmv0_c0 (by decide)
          | some p0 =>
            rcases p0 with ⟨lvl0, t0⟩
            have hslot0 := hslots u0 hu0_lt_num
            rw [htr0] at hslot0
            rcases hslot0 with ⟨_, hlvl0_mem, hlvl0_bd, ht0_val⟩
            obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at hsub, 20)
              (gl_lt_order_of_le_65536 (by decide)) hr5
            dsimp only at hr6
            obtain ⟨hu1_lt, _, hmv1_c0, f7, hf7, hr7⟩ := elim_markNode (by ps_at hsub, 21) hnd_lt hr6
            dsimp only at hu1_lt hmv1_c0 hr7
            set u1 : Nat := (tape.witScalar (s.step + 1 + 1 + 1 + 1 + 1 + 1)).toNat
            rw [mw_ne (by unfold H4MemLayout.t0; omega)] at hmv1_c0
            have hu1_ne_u0 : u1 ≠ u0 := by
              intro heq; rw [heq, mw_eq] at hmv1_c0
              exact (by decide : Goldilocks.zero ≠ Goldilocks.one) hmv1_c0
            rw [mw_ne (by omega)] at hmv1_c0
            have hu1_lt_num : u1 < numNodes := by
              by_contra hge
              have hz := hzero_hi u1 (by omega) hu1_lt
              rw [hz] at hmv1_c0; exact (by decide : Goldilocks.zero ≠ Goldilocks.one) hmv1_c0
            cases htr1 : trees u1 with
            | none =>
              have hslot := hslots u1 hu1_lt_num
              rw [htr1] at hslot; rw [hslot] at hmv1_c0; exact absurd hmv1_c0 (by decide)
            | some p1 =>
              rcases p1 with ⟨lvl1, t1⟩
              have hslot1 := hslots u1 hu1_lt_num
              rw [htr1] at hslot1
              rcases hslot1 with ⟨_, hlvl1_mem, hlvl1_bd, ht1_val⟩
              -- `b+22..28`: store `t1`, subtract `t0`, assert `lvl1 = lvl0` and `idx1 = idx0 + 1`
              obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at hsub, 22)
                (gl_lt_order_of_le_65536 (by decide)) hr7
              dsimp only at hr8
              rw [mw_ne (by unfold H4MemLayout.t0; omega), mw_ne (by omega)] at hr8
              obtain ⟨_, f9, hf9, hr9⟩ := elim_subMem_abs (by ps_at hsub, 23)
                (gl_lt_order_of_le_65536 (by decide)) hr8
              dsimp only at hr9
              obtain ⟨f10, hf10, hr10⟩ := elim_eRotate (by ps_at hsub, 24) hr9
              dsimp only at hr10
              obtain ⟨f11, hf11, hr11⟩ := elim_eRotate (by ps_at hsub, 25) hr10
              dsimp only at hr11
              obtain ⟨hlvlDiff0, f12, hf12, hr12⟩ := elim_assertA0_eq (by ps_at hsub, 26) hfail (by omega) hr11
              dsimp only at hlvlDiff0 hr12
              rw [mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t1),
                mw_ne (by unfold H4MemLayout.t0; omega), mw_eq] at hlvlDiff0
              dsimp only [GoldilocksExt5.sub] at hlvlDiff0
              rw [hlvl1_mem, hlvl0_mem, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
                gl_sub_eq_zero_iff] at hlvlDiff0
              have hlvlEq : lvl1 = lvl0 := by
                have h := congrArg Goldilocks.toNat hlvlDiff0
                rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, gl_ofNat_add,
                  gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
                  gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at h
                omega
              subst lvl1
              obtain ⟨f13, hf13, hr13⟩ := elim_eRotate (by ps_at hsub, 27) hr12
              dsimp only at hr13
              obtain ⟨hidxDiff1, f14, hf14, hr14⟩ := elim_assertA0_eq (by ps_at hsub, 28) hfail (by omega) hr13
              dsimp only at hidxDiff1 hr14
              rw [mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t1),
                mw_ne (by unfold H4MemLayout.t0; omega), mw_eq] at hidxDiff1
              dsimp only [GoldilocksExt5.sub] at hidxDiff1
              have hidx1_eq : (s.mem (sp.L.nodes + u1)).c3 =
                  (s.mem (sp.L.nodes + u0)).c3.add Goldilocks.one :=
                (gl_sub_eq_one_iff _ _).mp hidxDiff1
              rw [hidx1_eq] at ht1_val
              -- `b+29..45`: extract `(h0, lvl0+1, idx0*inv2, h1)` and pack into `e`
              obtain ⟨_, f15, hf15, hr15⟩ := elim_loadE_abs (by ps_at hsub, 29)
                (gl_lt_order_of_le_65536 (by decide)) hr14
              dsimp only at hr15
              rw [mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t1),
                mw_ne (by unfold H4MemLayout.t0; omega), mw_eq] at hr15
              obtain ⟨f16, hf16, hr16⟩ := elim_eRotate (by ps_at hsub, 30) hr15
              dsimp only at hr16
              obtain ⟨_, f17, hf17, hr17⟩ := elim_storeA0_abs (by ps_at hsub, 31)
                (gl_lt_order_of_le_65536 (by decide)) hr16
              dsimp only at hr17
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr17
              obtain ⟨f18, hf18, hr18⟩ := elim_eRotate (by ps_at hsub, 32) hr17
              dsimp only at hr18
              obtain ⟨_, f19, hf19, hr19⟩ := elim_storeA0_abs (by ps_at hsub, 33)
                (gl_lt_order_of_le_65536 (by decide)) hr18
              dsimp only at hr19
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr19
              obtain ⟨f20, hf20, hr20⟩ := elim_eRotate (by ps_at hsub, 34) hr19
              dsimp only at hr20
              obtain ⟨f21, hf21, hr21⟩ := elim_regLin (by ps_at hsub, 35) (by decide) hr20
              rw [fsmRegSel_a0] at hr21; dsimp only at hr21
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_regLin_pInv2M1] at hr21
              obtain ⟨_, f22, hf22, hr22⟩ := elim_storeA0_abs (by ps_at hsub, 36)
                (gl_lt_order_of_le_65536 (by decide)) hr21
              dsimp only at hr22
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr22
              obtain ⟨_, f23, hf23, hr23⟩ := elim_loadA0_abs (by ps_at hsub, 37)
                (gl_lt_order_of_le_65536 (by decide)) hr22
              dsimp only at hr23
              rw [mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t4),
                mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t3),
                mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t2), mw_eq] at hr23
              dsimp only at hr23
              obtain ⟨_, f24, hf24, hr24⟩ := elim_storeA0_abs (by ps_at hsub, 38)
                (gl_lt_order_of_le_65536 (by decide)) hr23
              dsimp only at hr24
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr24
              obtain ⟨_, f25, hf25, hr25⟩ := elim_loadE_abs (by ps_at hsub, 39)
                (gl_lt_order_of_le_65536 (by decide)) hr24
              dsimp only at hr25
              obtain ⟨_, f26, hf26, hr26⟩ := elim_mulMem_abs (by ps_at hsub, 40)
                (gl_lt_order_of_le_65536 (by decide)) hr25
              dsimp only at hr26
              obtain ⟨_, f27, hf27, hr27⟩ := elim_addMem_abs (by ps_at hsub, 41)
                (gl_lt_order_of_le_65536 (by decide)) hr26
              dsimp only at hr27
              obtain ⟨_, f28, hf28, hr28⟩ := elim_mulMem_abs (by ps_at hsub, 42)
                (gl_lt_order_of_le_65536 (by decide)) hr27
              dsimp only at hr28
              obtain ⟨_, f29, hf29, hr29⟩ := elim_addMem_abs (by ps_at hsub, 43)
                (gl_lt_order_of_le_65536 (by decide)) hr28
              dsimp only at hr29
              obtain ⟨_, f30, hf30, hr30⟩ := elim_mulMem_abs (by ps_at hsub, 44)
                (gl_lt_order_of_le_65536 (by decide)) hr29
              dsimp only at hr30
              obtain ⟨_, f31, hf31, hr31⟩ := elim_addMem_abs (by ps_at hsub, 45)
                (gl_lt_order_of_le_65536 (by decide)) hr30
              dsimp only at hr31
              -- Simplify `e` cleanly using `mdag_k0_pack_e`!
              have hePack : ∀ (m : Nat → GoldilocksExt5),
                  m H4MemLayout.constExtX = extX →
                  m H4MemLayout.t2 = GoldilocksExt5.embed (s.mem (sp.L.nodes + u0)).c1 →
                  m H4MemLayout.t3 = GoldilocksExt5.embed ((s.mem (sp.L.nodes + u0)).c2.add Goldilocks.one) →
                  m H4MemLayout.t4 = GoldilocksExt5.embed ((s.mem (sp.L.nodes + u0)).c3.mul inv2Base) →
                  m H4MemLayout.t5 = GoldilocksExt5.embed (s.mem (sp.L.nodes + u1)).c1 →
                  ((((((m H4MemLayout.t4).mul (m H4MemLayout.constExtX)).add (m H4MemLayout.t3)).mul
                    (m H4MemLayout.constExtX)).add (m H4MemLayout.t5)).mul (m H4MemLayout.constExtX)).add
                    (m H4MemLayout.t2) =
                  ⟨(s.mem (sp.L.nodes + u0)).c1, (s.mem (sp.L.nodes + u1)).c1,
                   (s.mem (sp.L.nodes + u0)).c2.add Goldilocks.one,
                   (s.mem (sp.L.nodes + u0)).c3.mul inv2Base, Goldilocks.zero⟩ := by
                intro m hmx ht2 ht3 ht4 ht5
                rw [hmx, ht2, ht3, ht4, ht5]; exact mdag_k0_pack_e _ _ _ _
              rw [hePack] at hr31
              rotate_left
              · rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
                  mw_ne (by decide), mw_ne (by unfold H4MemLayout.constExtX; omega),
                  mw_ne (by decide), mw_ne (by unfold H4MemLayout.constExtX; omega), hx]
              · rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
              · rw [mw_ne (by decide), mw_ne (by decide), mw_eq]
              · rw [mw_ne (by decide), mw_eq]
              · rw [mw_eq]
              -- `b+46..47`: `opChMrkMergeInt` + store new node at `nd + numNodes`
              obtain ⟨hcomp, f32, hf32, hr32⟩ := elim_mergeInt (by ps_at hsub, 46) hr31
              dsimp only at hcomp hr32
              rw [hy] at hcomp
              rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hcomp
              have ha0_num : s.idx.toNat = numNodes := by
                rw [hidx, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
              obtain ⟨hnd_num_lt, f33, hf33, hr33⟩ := elim_storeE_idx (by ps_at hsub, 47)
                (by dsimp only; rw [ha0_num]; omega) hr32
              dsimp only at hnd_num_lt hr33
              rw [ha0_num] at hnd_num_lt hr33
              have hnum_lt_4096 : numNodes < 4096 := by omega
              set tNew : MdagTree := .both lvl0 (s.mem (sp.L.nodes + u0)).c3
                (tape.b2Table (s.mem (sp.L.nodes + u0)).c1.toNat)
                (tape.b2Table (s.mem (sp.L.nodes + u1)).c1.toNat) t0 t1
              let trees1 : Nat → Option (Nat × MdagTree) := fun v => if v = u0 then none else trees v
              let trees2 : Nat → Option (Nat × MdagTree) := fun v => if v = u1 then none else trees1 v
              let trees' : Nat → Option (Nat × MdagTree) := fun v =>
                if v = numNodes then some (lvl0 + 1, tNew) else trees2 v
              have hcnt1 := countP_range_set_none (f := trees) hu0_lt_num (by rw [htr0]; rfl)
              have hcnt2 := countP_range_set_none (f := trees1) hu1_lt_num (by simp [trees1, hu1_ne_u0, htr1])
              have hcnt3 := countP_range_append_some (f := trees2) (n := numNodes) (x := (lvl0 + 1, tNew))
              have hcnt' : (List.range (numNodes + 1)).countP (fun v => (trees' v).isSome) + 1 =
                  (List.range numNodes).countP (fun v => (trees v).isSome) := by
                change (List.range (numNodes + 1)).countP
                  (fun v => (if v = numNodes then some (lvl0 + 1, tNew) else trees2 v).isSome) + 1 = _
                dsimp only [trees1, trees2] at hcnt2 hcnt3 ⊢
                rw [hcnt3]; omega
              have hj' : s.j.sub Goldilocks.one =
                  Goldilocks.ofNat ((List.range (numNodes + 1)).countP (fun v => (trees' v).isSome)) := by
                rw [hj, ← hcnt']; exact gl_ofNat_succ_sub_one _
              have hhy' : (⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩ : GoldilocksExt5).c0 =
                  Goldilocks.ofNat (hNext + 26) := by
                dsimp only; rw [hy, gl_ofNat_add]
              have hkeepM : ∀ (v1 v2 v3 v4 v5 v6 v7 v8 v9 : GoldilocksExt5) a,
                  ¬(H4MemLayout.t0 ≤ a ∧ a < H4MemLayout.t7) →
                  ¬(sp.L.nodes ≤ a ∧ a < sp.L.nodes + 4096) →
                  (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite
                    s.mem (sp.L.nodes + u0) v1) H4MemLayout.t0 v2) (sp.L.nodes + u1) v3) H4MemLayout.t1 v4)
                    H4MemLayout.t2 v5) H4MemLayout.t3 v6) H4MemLayout.t4 v7) H4MemLayout.t5 v8)
                    (sp.L.nodes + numNodes) v9) a = s.mem a := by
                intro v1 v2 v3 v4 v5 v6 v7 v8 v9 a ht hnd
                rw [mw_ne (by intro h; exact hnd ⟨by omega, by omega⟩),
                  mw_ne (by intro h; exact ht ⟨by rw [h]; decide, by rw [h]; decide⟩),
                  mw_ne (by intro h; exact ht ⟨by rw [h]; decide, by rw [h]; decide⟩),
                  mw_ne (by intro h; exact ht ⟨by rw [h]; decide, by rw [h]; decide⟩),
                  mw_ne (by intro h; exact ht ⟨by rw [h]; decide, by rw [h]; decide⟩),
                  mw_ne (by intro h; exact ht ⟨by rw [h]; decide, by rw [h]; decide⟩),
                  mw_ne (by intro h; exact hnd ⟨by omega, by omega⟩),
                  mw_ne (by intro h; exact ht ⟨by rw [h], by rw [h]; decide⟩),
                  mw_ne (by intro h; exact hnd ⟨by omega, by omega⟩)]
              have hkeepNd : ∀ (v1 v2 v3 v4 v5 v6 v7 v8 v9 : GoldilocksExt5) v,
                  v < 4096 → v ≠ numNodes → v ≠ u1 → v ≠ u0 →
                  (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite
                    s.mem (sp.L.nodes + u0) v1) H4MemLayout.t0 v2) (sp.L.nodes + u1) v3) H4MemLayout.t1 v4)
                    H4MemLayout.t2 v5) H4MemLayout.t3 v6) H4MemLayout.t4 v7) H4MemLayout.t5 v8)
                    (sp.L.nodes + numNodes) v9) (sp.L.nodes + v) = s.mem (sp.L.nodes + v) := by
                intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v _ h1 h2 h3
                rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.t5; omega),
                  mw_ne (by unfold H4MemLayout.t4; omega), mw_ne (by unfold H4MemLayout.t3; omega),
                  mw_ne (by unfold H4MemLayout.t2; omega), mw_ne (by unfold H4MemLayout.t1; omega),
                  mw_ne (by omega), mw_ne (by unfold H4MemLayout.t0; omega), mw_ne (by omega)]
              obtain ⟨tR, fF, sF, hfF, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩ :=
                ih f33 (by omega) (numNodes := numNodes + 1) (hNext := hNext + 26) (trees := trees')
                  rfl hr33 (by dsimp only; omega) (by omega)
                  (by dsimp only; rw [hidx, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add])
                  hj' hhy' (by dsimp only; omega)
                  (fun v hv1 hv2 => by
                    dsimp only; rw [hkeepNd _ _ _ _ _ _ _ _ _ v hv2 (by omega) (by omega) (by omega)]
                    exact hzero_hi v (by omega) hv2)
                  (fun v hv => by
                    dsimp only
                    by_cases hvn : v = numNodes
                    · subst hvn
                      simp only [trees', ↓reduceIte]
                      rw [mw_eq]; dsimp only
                      refine ⟨rfl, ?_, by omega, ?_⟩
                      · rw [hlvl0_mem, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
                      · rw [hy, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
                        exact ⟨rfl, rfl, hcomp, ht0_val, ht1_val⟩
                    · by_cases hvu1 : v = u1
                      · subst hvu1
                        simp only [trees', trees2, hvn, ↓reduceIte]
                        rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.t5; omega),
                          mw_ne (by unfold H4MemLayout.t4; omega), mw_ne (by unfold H4MemLayout.t3; omega),
                          mw_ne (by unfold H4MemLayout.t2; omega), mw_ne (by unfold H4MemLayout.t1; omega), mw_eq]
                      · by_cases hvu0 : v = u0
                        · subst hvu0
                          simp only [trees', trees2, trees1, hvn, hvu1, ↓reduceIte]
                          rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.t5; omega),
                            mw_ne (by unfold H4MemLayout.t4; omega), mw_ne (by unfold H4MemLayout.t3; omega),
                            mw_ne (by unfold H4MemLayout.t2; omega), mw_ne (by unfold H4MemLayout.t1; omega),
                            mw_ne (by omega), mw_ne (by unfold H4MemLayout.t0; omega), mw_eq]
                        · simp only [trees', trees2, trees1, hvn, hvu1, hvu0, ↓reduceIte]
                          rw [hkeepNd _ _ _ _ _ _ _ _ _ v (by omega) hvn hvu1 hvu0]
                          have hs := hslots v (by omega)
                          cases htv : trees v with
                          | none => rw [htv] at hs; exact hs
                          | some pv =>
                            rcases pv with ⟨lv, tv⟩; rw [htv] at hs
                            exact ⟨hs.1, hs.2.1, by omega, hs.2.2.2⟩)
                  (fun l hl => by
                    obtain ⟨v, hv, lv, tv, htv, hlt⟩ := hleaves l hl
                    by_cases hvu0 : v = u0
                    · subst hvu0; rw [htr0] at htv
                      rcases Prod.mk.inj (Option.some.inj htv) with ⟨rfl, rfl⟩
                      exact ⟨numNodes, by omega, lvl0 + 1, tNew, by simp [trees'],
                        by simp [tNew, MdagTree.leaves, hlt]⟩
                    · by_cases hvu1 : v = u1
                      · subst hvu1; rw [htr1] at htv
                        rcases Prod.mk.inj (Option.some.inj htv) with ⟨rfl, rfl⟩
                        exact ⟨numNodes, by omega, lvl0 + 1, tNew, by simp [trees'],
                          by simp [tNew, MdagTree.leaves, hlt]⟩
                      · exact ⟨v, by omega, lv, tv,
                          by simp [trees', trees2, trees1, show v ≠ numNodes by omega, hvu1, hvu0, htv], hlt⟩)
                  (by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.constZero H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.constZero; omega), hzero])
                  (by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.constOne H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.constOne; omega), hone])
                  (by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.constExtX H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.constExtX; omega), hx])
                  (by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.constExtX2 H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.constExtX2; omega), hx2])
                  (by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.rCurLl H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.rCurLl; omega), hll])
                  (fun i hi => by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.curRootW H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.curRootW; omega), hroot i hi])
                  (by dsimp only; rw [hkeepM _ _ _ _ _ _ _ _ _ _ (by unfold H4MemLayout.t0 H4MemLayout.t7; omega)
                        (by unfold H4MemLayout.t7; omega), ht7])
                  (fun a ha => by
                    dsimp only
                    rw [hkeepM _ _ _ _ _ _ _ _ _ a (fun h => ha.2.2.2.2.1 ⟨h.1, by omega⟩) ha.2.2.2.2.2.2.2.2.2.2, hkept0 a ha])
              exact ⟨tR, fF, sF, by omega, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩
        · -- `k = 3` (`mdag_root`, `b+48..77`)
          obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 9) (by omega)
            (by dsimp only; exact hk0) hr3
          dsimp only at hr4
          obtain ⟨_, f5, hf5, hr5⟩ := elim_assertA0_eq (by ps_at hsub, 10) hfail (by omega) hr4
          dsimp only at hr5
          obtain ⟨tR, fF, sF, hfF, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩ :=
            sub_verifyMdag_root hsub hunp hfail rfl hr5 (by dsimp only; omega) hnd_lt hnum
              (by omega) hj hy (by dsimp only; omega) hzero_hi
              (fun u hu => by
                have hs := hslots u hu
                cases htu : trees u with
                | none => rw [htu] at hs; exact hs
                | some pu =>
                  rcases pu with ⟨lu, tu⟩; rw [htu] at hs
                  exact ⟨hs.1, hs.2.1, by dsimp only; omega, hs.2.2.2⟩)
              hleaves hzero hone hx2 hll hll_bd hroot ht7 hret hpcs hpcsU hkept0
          exact ⟨tR, fF, sF, by omega, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩

/-! ## 4. Public `sub_verifyMdag_spec` & Root-Down Extraction -/

/-- Complete specification of `sub_verify_merkle_dag` (`emitSubVerifyMdag sp pcs`):
given `nU ≤ 4096` initial leaf slots in `sp.L.nodes[0..nU-1]` (and `c0 = 0` on `nU..4095`),
produces an authenticated root-anchored `MdagTree` of height `ll` rooted at `root` covering
every initial leaf, clears ALL `4096` node slots back to `c0 = 0`, preserves `B2NextHOk` and
`MdagUntouched sp.L`, and returns via `raL0`. -/
theorem sub_verifyMdag_spec {sp : ScheduleParams} {pcs : SubPc}
    {fuel retSt ll nU : Nat} {root : Digest64}
    {leafIdx : Nat → Goldilocks} {leafDig : Nat → Digest64} {s : FsmState}
    (hsub : PhaseSlice table pcs.verifyMdag (emitSubVerifyMdag sp pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hst : s.st = pcs.verifyMdag)
    (hnd_mem : memSize ≤ sp.L.nodes + 4096)
    (hnd_lt : sp.L.nodes + 4096 < Goldilocks.order)
    (hnU : nU ≤ 4096)
    (hnU_mem : (s.mem H4MemLayout.nUnique).c0 = Goldilocks.ofNat nU)
    (hnext : B2NextHOk s)
    (hzero_hi : ∀ u, nU ≤ u → u < 4096 → (s.mem (sp.L.nodes + u)).c0 = Goldilocks.zero)
    (hinit : ∀ u < nU,
      (s.mem (sp.L.nodes + u)).c0 = Goldilocks.one ∧
      (s.mem (sp.L.nodes + u)).c2 = Goldilocks.zero ∧
      (s.mem (sp.L.nodes + u)).c3 = leafIdx u ∧
      tape.b2Table (s.mem (sp.L.nodes + u)).c1.toNat = leafDig u)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hone : s.mem H4MemLayout.constOne = GoldilocksExt5.one)
    (hx : s.mem H4MemLayout.constExtX = extX)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hll : s.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat ll))
    (hll_bd : ll < 2 ^ 25)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.curRootW root)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.verifyMdag + 78 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (tRoot : MdagTree) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      tRoot.Valid blake2bWhirOracle ll Goldilocks.zero root ∧
      (∀ u < nU, ∃ q < 2 ^ ll,
        (u, leafIdx u, leafDig u) ∈ tRoot.leaves ∧
        leafIdx u = Goldilocks.ofNat q ∧
        tRoot.hasNode 0 0 q ∧
        tRoot.lookupDig blake2bWhirOracle 0 q = leafDig u) ∧
      (∀ u < 4096, (s'.mem (sp.L.nodes + u)).c0 = Goldilocks.zero) ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (MdagUntouched sp.L) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hnd3468 : 3468 ≤ sp.L.nodes := nodes_ge_3468 sp.L
  rcases hnext with ⟨hNext, hhNext, hNext_bd⟩
  -- `b+0..5`: `t7 := raL0`, `idx := nUnique`, `j := nUnique`, `y := b2NextH`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at hsub, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 2)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨f4, hf4, hr4⟩ := elim_movIdx (by ps_at hsub, 3) hr3
  dsimp only at hr4
  obtain ⟨f5, hf5, hr5⟩ := elim_movJ (by ps_at hsub, 4) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_loadY_abs (by ps_at hsub, 5)
    (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  let trees0 : Nat → Option (Nat × MdagTree) := fun u =>
    if u < nU then some (0, .leaf u (leafIdx u) (leafDig u)) else none
  let leaves0 : List (Nat × Goldilocks × Digest64) :=
    (List.range nU).map (fun u => (u, leafIdx u, leafDig u))
  have hcnt0 : (List.range nU).countP (fun u => (trees0 u).isSome) = nU :=
    countP_range_all_some nU (fun v hv => by simp [trees0, hv])
  obtain ⟨tR, fF, sF, hfF, hstepF, hstF, htR_val, hlvF, hclrF, hnextF, hkeptF, hrF⟩ :=
    sub_verifyMdag_loop (numNodes := nU) (hNext := hNext) (trees := trees0) (initLeaves := leaves0)
      (s0 := s) hsub hunp hfail rfl hr6 (by dsimp only; omega) hnd_mem hnd_lt hnU
      (by dsimp only; rw [mw_ne (by decide), hnU_mem])
      (by dsimp only; rw [hcnt0, mw_ne (by decide), hnU_mem])
      (by dsimp only; rw [mw_ne (by decide), hhNext])
      (by dsimp only; omega)
      (fun u hu1 hu2 => by dsimp only; rw [mw_ne (by unfold H4MemLayout.t7; omega)]; exact hzero_hi u hu1 hu2)
      (fun u hu => by
        dsimp only
        simp only [trees0, hu, ↓reduceIte]
        rw [mw_ne (by unfold H4MemLayout.t7; omega)]
        obtain ⟨hc0, hc2, hc3, hdig⟩ := hinit u hu
        exact ⟨hc0, hc2, by omega, ⟨rfl, hc3, hdig⟩⟩)
      (fun l hl => by
        rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
        have hult : u < nU := List.mem_range.mp hu
        exact ⟨u, hult, 0, .leaf u (leafIdx u) (leafDig u), by simp [trees0, hult], by simp [MdagTree.leaves]⟩)
      (by dsimp only; rw [mw_ne (by decide), hzero])
      (by dsimp only; rw [mw_ne (by decide), hone])
      (by dsimp only; rw [mw_ne (by decide), hx])
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (by dsimp only; rw [mw_ne (by decide), hll])
      hll_bd
      (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.t7; omega), hroot i hi])
      (by dsimp only; rw [mw_eq]; exact hra)
      hret hpcs hpcsU
      (fun a ha => by
        dsimp only; rw [mw_ne (fun h => ha.2.2.2.2.1 ⟨by rw [h]; decide, by rw [h]; decide⟩)])
  refine ⟨tR, fF, sF, by omega, hstepF, hstF, htR_val, ?_, hclrF, hnextF, hkeptF, hrF⟩
  intro u hu
  have hmem : (u, leafIdx u, leafDig u) ∈ tR.leaves :=
    hlvF _ (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
  obtain ⟨q, hqEq, _, hqLt, hnode, hdig⟩ := mdagTree_root_down (p := 0) tR htR_val rfl hmem
  exact ⟨q, by simpa using hqLt, hmem, hqEq, hnode, hdig⟩

end VerifyMdagSpec

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
