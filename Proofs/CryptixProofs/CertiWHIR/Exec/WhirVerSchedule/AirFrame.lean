import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.AirPhase01

/-!
# Shared Persistent-Frame Wrappers, Table Projections & Phase 2a (`AirFrame`)

Provides:
1. `CoreFrame sp s`: persistent frame invariant (`StartupConstsMem`, `BitrevTablesMem`,
   `NodesCleared`, `B2NextHOk`) preserved across Phases 2a–3g.
2. `StartupConstsMem` projections for `gkrLTbl`, `gkrStepTbl`, `rQ`, `rLl`, `rTwoLl`, `rRemBits`,
   `rFs`, and `twid2x`.
3. O(1) `call_*` wrappers (`call_readExt5`, `call_readDigW8`, `call_copyW8`, `call_chObsW8`,
   `call_chObsExt5`, `call_chSampExt5`, `call_whirScRnd`, `call_eqEval`) parameterized by
   `ScheduleSlices table sp pcs` and `pcs = SubPc.ofOffset sp.off`, eliminating repetitive PC-bound
   and frame-preservation boilerplate across `AirSection` and `WhirBody`.
4. `gkrLayerSchedule_spec`, `airPubIoBytes`, and `phase2a_spec` (`emitPhase2a`, 39 instructions).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. `CoreFrame` & Remaining `StartupConstsMem` Projections -/

/-- Persistent read-only + Merkle-scratch + BLAKE2b-allocator invariant carried from Phase 1
all the way through Phase 3g. -/
structure CoreFrame (sp : ScheduleParams) (s : FsmState) : Prop where
  hnext : B2NextHOk s
  hsc   : StartupConstsMem s.mem sp.p sp.isBridged
  hbt   : BitrevTablesMem s.mem sp.p.foldingFactor
  hnd   : NodesCleared sp.L s.mem

theorem coreFrame_preserved {sp : ScheduleParams} {s1 s2 : FsmState}
    (hf : CoreFrame sp s1)
    (hnext2 : B2NextHOk s2)
    (hlt : MemKept s1.mem s2.mem (fun a => a < H4MemLayout.raL0))
    (hbt : MemKept s1.mem s2.mem (fun a => H4MemLayout.bitrevT0 ≤ a ∧ a < H4MemLayout.bitrevT3 + 32))
    (hnd : MemKept s1.mem s2.mem (fun a => sp.L.nodes ≤ a ∧ a < sp.L.nodes + 4096)) :
    CoreFrame sp s2 :=
  ⟨hnext2, startupConstsMem_preserved hf.hsc hlt, bitrevTablesMem_preserved hf.hbt hbt,
   nodesCleared_preserved hf.hnd hnd⟩

theorem coreFrame_of_ge_bitrev {sp : ScheduleParams} {s1 s2 : FsmState}
    (hf : CoreFrame sp s1) (hnext2 : B2NextHOk s2)
    (hlt : MemKept s1.mem s2.mem (fun a => a < H4MemLayout.raL0))
    (hhi : MemKept s1.mem s2.mem (fun a => H4MemLayout.bitrevT0 ≤ a)) :
    CoreFrame sp s2 :=
  coreFrame_preserved hf hnext2 hlt (fun a ha => hhi a ha.1)
    (fun a ha => by
      have hnd3468 := nodes_ge_3468 sp.L
      exact hhi a (by unfold H4MemLayout.bitrevT0; omega))

theorem coreFrame_of_step {sp : ScheduleParams} {s1 s2 : FsmState}
    (hf : CoreFrame sp s1) (hstep : s1.step ≤ s2.step)
    (hm : s2.mem = s1.mem) : CoreFrame sp s2 :=
  ⟨b2NextHOk_preserved hf.hnext hstep (by rw [hm]), by rw [hm]; exact hf.hsc,
   by rw [hm]; exact hf.hbt, by rw [hm]; exact hf.hnd⟩

theorem startupConstsMem_twid2x {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) {i : Nat} (hi : i < 15) :
    mem (H4MemLayout.twid2x + i) = GoldilocksExt5.embed (twid2xEntry p.foldingFactor i) := by
  have h1 := startupConstsMem_at h (addr := H4MemLayout.twid2x + i)
    (by unfold H4MemLayout.initConstBase H4MemLayout.twid2x; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.twid2x; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.twid2x + i == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.twid2x H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.twid2x + i == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.twid2x H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.twid2x + i == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.twid2x H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.twid2x + i == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.twid2x H4MemLayout.const2_32; omega
  have hin : H4MemLayout.twid2x ≤ H4MemLayout.twid2x + i ∧
      H4MemLayout.twid2x + i < H4MemLayout.gkrLTbl := by
    unfold H4MemLayout.twid2x H4MemLayout.gkrLTbl; omega
  simp only [hne1, hne2, hne3, hne4, hin.1, hin.2, decide_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]

theorem startupConstsMem_gkrLTbl {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) {i : Nat} (hi : i < 16)
    {spec : GkrLayerSpec} (hspec : (gkrLayerSchedule (p.logNumRows + 2))[i]? = some spec) :
    mem (H4MemLayout.gkrLTbl + i) = GoldilocksExt5.embed (Goldilocks.ofNat spec.bitDepth) := by
  have h1 := startupConstsMem_at h (addr := H4MemLayout.gkrLTbl + i)
    (by unfold H4MemLayout.initConstBase H4MemLayout.gkrLTbl; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.gkrLTbl; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.gkrLTbl + i == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrLTbl H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.gkrLTbl + i == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrLTbl H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.gkrLTbl + i == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrLTbl H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.gkrLTbl + i == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrLTbl H4MemLayout.const2_32; omega
  have hge1 : ¬(H4MemLayout.gkrLTbl + i < H4MemLayout.gkrLTbl) := by omega
  have hin : H4MemLayout.gkrLTbl ≤ H4MemLayout.gkrLTbl + i ∧
      H4MemLayout.gkrLTbl + i < H4MemLayout.gkrStepTbl := by
    unfold H4MemLayout.gkrLTbl H4MemLayout.gkrStepTbl; omega
  simp only [hne1, hne2, hne3, hne4, hge1, hin.1, hin.2, decide_true, decide_false,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, hspec]

theorem startupConstsMem_gkrStepTbl {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) {i : Nat} (hi : i < 16)
    {spec : GkrLayerSpec} (hspec : (gkrLayerSchedule (p.logNumRows + 2))[i]? = some spec) :
    mem (H4MemLayout.gkrStepTbl + i) = GoldilocksExt5.embed (Goldilocks.ofNat spec.arity) := by
  have h1 := startupConstsMem_at h (addr := H4MemLayout.gkrStepTbl + i)
    (by unfold H4MemLayout.initConstBase H4MemLayout.gkrStepTbl; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.gkrStepTbl; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.gkrStepTbl + i == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrStepTbl H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.gkrStepTbl + i == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrStepTbl H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.gkrStepTbl + i == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrStepTbl H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.gkrStepTbl + i == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.gkrStepTbl H4MemLayout.const2_32; omega
  have hge1 : ¬(H4MemLayout.gkrStepTbl + i < H4MemLayout.gkrLTbl) := by
    unfold H4MemLayout.gkrStepTbl H4MemLayout.gkrLTbl; omega
  have hge2 : ¬(H4MemLayout.gkrStepTbl + i < H4MemLayout.gkrStepTbl) := by omega
  have hin : H4MemLayout.gkrStepTbl ≤ H4MemLayout.gkrStepTbl + i ∧
      H4MemLayout.gkrStepTbl + i < H4MemLayout.rQ := by
    unfold H4MemLayout.gkrStepTbl H4MemLayout.rQ; omega
  simp only [hne1, hne2, hne3, hne4, hge1, hge2, hin.1, hin.2, decide_true, decide_false,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, hspec]

theorem startupConstsMem_roundTables {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) {r : Nat} (hr : r < p.numRounds) (hr8 : r < 8) :
    (∀ q, p.queries[r]? = some q → mem (H4MemLayout.rQ + r) = GoldilocksExt5.embed (Goldilocks.ofNat q)) ∧
    mem (H4MemLayout.rLl + r) = GoldilocksExt5.embed (Goldilocks.ofNat (p.roundLeaves r)) ∧
    mem (H4MemLayout.rTwoLl + r) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ (p.roundLeaves r))) ∧
    mem (H4MemLayout.rRemBits + r) = GoldilocksExt5.embed (Goldilocks.ofNat (32 - p.roundLeaves r)) ∧
    mem (H4MemLayout.rFs + r) = GoldilocksExt5.embed (Goldilocks.ofNat ((r + 1) * p.foldingFactor)) := by
  have hproj : ∀ (base : Nat) (hlo : H4MemLayout.initConstBase ≤ base) (hhi : base + r < H4MemLayout.initConstEnd),
      mem (base + r) = GoldilocksExt5.embed (startupConstAt p isBridged (base + r)) := fun base hlo hhi =>
    startupConstsMem_at h (addr := base + r) (by omega) hhi
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj H4MemLayout.rQ (by decide) (by unfold H4MemLayout.rQ H4MemLayout.initConstEnd; omega)]
    apply congrArg GoldilocksExt5.embed; unfold startupConstAt; dsimp only
    have h1 : (H4MemLayout.rQ + r == H4MemLayout.constOne) = false := beq_false_of_ne (by unfold H4MemLayout.rQ H4MemLayout.constOne; omega)
    have h2 : (H4MemLayout.rQ + r == H4MemLayout.constInv2) = false := beq_false_of_ne (by unfold H4MemLayout.rQ H4MemLayout.constInv2; omega)
    have h3 : (H4MemLayout.rQ + r == H4MemLayout.constGen7) = false := beq_false_of_ne (by unfold H4MemLayout.rQ H4MemLayout.constGen7; omega)
    have h4 : (H4MemLayout.rQ + r == H4MemLayout.const2_32) = false := beq_false_of_ne (by unfold H4MemLayout.rQ H4MemLayout.const2_32; omega)
    have hg1 : ¬(H4MemLayout.rQ + r < H4MemLayout.gkrLTbl) := by unfold H4MemLayout.rQ H4MemLayout.gkrLTbl; omega
    have hg2 : ¬(H4MemLayout.rQ + r < H4MemLayout.gkrStepTbl) := by unfold H4MemLayout.rQ H4MemLayout.gkrStepTbl; omega
    have hg3 : ¬(H4MemLayout.rQ + r < H4MemLayout.rQ) := by omega
    have hin : H4MemLayout.rQ ≤ H4MemLayout.rQ + r ∧ H4MemLayout.rQ + r < H4MemLayout.rLl := by
      unfold H4MemLayout.rQ H4MemLayout.rLl; omega
    simp only [h1, h2, h3, h4, hg1, hg2, hg3, hin.1, hin.2, decide_true, decide_false,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, hq]
  · rw [hproj H4MemLayout.rLl (by decide) (by unfold H4MemLayout.rLl H4MemLayout.initConstEnd; omega)]
    apply congrArg GoldilocksExt5.embed; unfold startupConstAt; dsimp only
    have h1 : (H4MemLayout.rLl + r == H4MemLayout.constOne) = false := beq_false_of_ne (by unfold H4MemLayout.rLl H4MemLayout.constOne; omega)
    have h2 : (H4MemLayout.rLl + r == H4MemLayout.constInv2) = false := beq_false_of_ne (by unfold H4MemLayout.rLl H4MemLayout.constInv2; omega)
    have h3 : (H4MemLayout.rLl + r == H4MemLayout.constGen7) = false := beq_false_of_ne (by unfold H4MemLayout.rLl H4MemLayout.constGen7; omega)
    have h4 : (H4MemLayout.rLl + r == H4MemLayout.const2_32) = false := beq_false_of_ne (by unfold H4MemLayout.rLl H4MemLayout.const2_32; omega)
    have hg1 : ¬(H4MemLayout.rLl + r < H4MemLayout.gkrLTbl) := by unfold H4MemLayout.rLl H4MemLayout.gkrLTbl; omega
    have hg2 : ¬(H4MemLayout.rLl + r < H4MemLayout.gkrStepTbl) := by unfold H4MemLayout.rLl H4MemLayout.gkrStepTbl; omega
    have hg3 : ¬(H4MemLayout.rLl + r < H4MemLayout.rQ) := by unfold H4MemLayout.rLl H4MemLayout.rQ; omega
    have hg4 : ¬(H4MemLayout.rLl + r < H4MemLayout.rLl) := by omega
    have hin : H4MemLayout.rLl ≤ H4MemLayout.rLl + r ∧ H4MemLayout.rLl + r < H4MemLayout.rTwoLl := by
      unfold H4MemLayout.rLl H4MemLayout.rTwoLl; omega
    simp only [h1, h2, h3, h4, hg1, hg2, hg3, hg4, hin.1, hin.2, hr, decide_true, decide_false,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
  · rw [hproj H4MemLayout.rTwoLl (by decide) (by unfold H4MemLayout.rTwoLl H4MemLayout.initConstEnd; omega)]
    apply congrArg GoldilocksExt5.embed; unfold startupConstAt; dsimp only
    have h1 : (H4MemLayout.rTwoLl + r == H4MemLayout.constOne) = false := beq_false_of_ne (by unfold H4MemLayout.rTwoLl H4MemLayout.constOne; omega)
    have h2 : (H4MemLayout.rTwoLl + r == H4MemLayout.constInv2) = false := beq_false_of_ne (by unfold H4MemLayout.rTwoLl H4MemLayout.constInv2; omega)
    have h3 : (H4MemLayout.rTwoLl + r == H4MemLayout.constGen7) = false := beq_false_of_ne (by unfold H4MemLayout.rTwoLl H4MemLayout.constGen7; omega)
    have h4 : (H4MemLayout.rTwoLl + r == H4MemLayout.const2_32) = false := beq_false_of_ne (by unfold H4MemLayout.rTwoLl H4MemLayout.const2_32; omega)
    have hg1 : ¬(H4MemLayout.rTwoLl + r < H4MemLayout.gkrLTbl) := by unfold H4MemLayout.rTwoLl H4MemLayout.gkrLTbl; omega
    have hg2 : ¬(H4MemLayout.rTwoLl + r < H4MemLayout.gkrStepTbl) := by unfold H4MemLayout.rTwoLl H4MemLayout.gkrStepTbl; omega
    have hg3 : ¬(H4MemLayout.rTwoLl + r < H4MemLayout.rQ) := by unfold H4MemLayout.rTwoLl H4MemLayout.rQ; omega
    have hg4 : ¬(H4MemLayout.rTwoLl + r < H4MemLayout.rLl) := by unfold H4MemLayout.rTwoLl H4MemLayout.rLl; omega
    have hg5 : ¬(H4MemLayout.rTwoLl + r < H4MemLayout.rTwoLl) := by omega
    have hin : H4MemLayout.rTwoLl ≤ H4MemLayout.rTwoLl + r ∧ H4MemLayout.rTwoLl + r < H4MemLayout.rRemBits := by
      unfold H4MemLayout.rTwoLl H4MemLayout.rRemBits; omega
    simp only [h1, h2, h3, h4, hg1, hg2, hg3, hg4, hg5, hin.1, hin.2, hr, decide_true, decide_false,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
  · rw [hproj H4MemLayout.rRemBits (by decide) (by unfold H4MemLayout.rRemBits H4MemLayout.initConstEnd; omega)]
    apply congrArg GoldilocksExt5.embed; unfold startupConstAt; dsimp only
    have h1 : (H4MemLayout.rRemBits + r == H4MemLayout.constOne) = false := beq_false_of_ne (by unfold H4MemLayout.rRemBits H4MemLayout.constOne; omega)
    have h2 : (H4MemLayout.rRemBits + r == H4MemLayout.constInv2) = false := beq_false_of_ne (by unfold H4MemLayout.rRemBits H4MemLayout.constInv2; omega)
    have h3 : (H4MemLayout.rRemBits + r == H4MemLayout.constGen7) = false := beq_false_of_ne (by unfold H4MemLayout.rRemBits H4MemLayout.constGen7; omega)
    have h4 : (H4MemLayout.rRemBits + r == H4MemLayout.const2_32) = false := beq_false_of_ne (by unfold H4MemLayout.rRemBits H4MemLayout.const2_32; omega)
    have hg1 : ¬(H4MemLayout.rRemBits + r < H4MemLayout.gkrLTbl) := by unfold H4MemLayout.rRemBits H4MemLayout.gkrLTbl; omega
    have hg2 : ¬(H4MemLayout.rRemBits + r < H4MemLayout.gkrStepTbl) := by unfold H4MemLayout.rRemBits H4MemLayout.gkrStepTbl; omega
    have hg3 : ¬(H4MemLayout.rRemBits + r < H4MemLayout.rQ) := by unfold H4MemLayout.rRemBits H4MemLayout.rQ; omega
    have hg4 : ¬(H4MemLayout.rRemBits + r < H4MemLayout.rLl) := by unfold H4MemLayout.rRemBits H4MemLayout.rLl; omega
    have hg5 : ¬(H4MemLayout.rRemBits + r < H4MemLayout.rTwoLl) := by unfold H4MemLayout.rRemBits H4MemLayout.rTwoLl; omega
    have hg6 : ¬(H4MemLayout.rRemBits + r < H4MemLayout.rRemBits) := by omega
    have hin : H4MemLayout.rRemBits ≤ H4MemLayout.rRemBits + r ∧ H4MemLayout.rRemBits + r < H4MemLayout.rFs := by
      unfold H4MemLayout.rRemBits H4MemLayout.rFs; omega
    simp only [h1, h2, h3, h4, hg1, hg2, hg3, hg4, hg5, hg6, hin.1, hin.2, hr, decide_true, decide_false,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
  · rw [hproj H4MemLayout.rFs (by decide) (by unfold H4MemLayout.rFs H4MemLayout.initConstEnd; omega)]
    apply congrArg GoldilocksExt5.embed; unfold startupConstAt; dsimp only
    have h1 : (H4MemLayout.rFs + r == H4MemLayout.constOne) = false := beq_false_of_ne (by unfold H4MemLayout.rFs H4MemLayout.constOne; omega)
    have h2 : (H4MemLayout.rFs + r == H4MemLayout.constInv2) = false := beq_false_of_ne (by unfold H4MemLayout.rFs H4MemLayout.constInv2; omega)
    have h3 : (H4MemLayout.rFs + r == H4MemLayout.constGen7) = false := beq_false_of_ne (by unfold H4MemLayout.rFs H4MemLayout.constGen7; omega)
    have h4 : (H4MemLayout.rFs + r == H4MemLayout.const2_32) = false := beq_false_of_ne (by unfold H4MemLayout.rFs H4MemLayout.const2_32; omega)
    have hg1 : ¬(H4MemLayout.rFs + r < H4MemLayout.gkrLTbl) := by unfold H4MemLayout.rFs H4MemLayout.gkrLTbl; omega
    have hg2 : ¬(H4MemLayout.rFs + r < H4MemLayout.gkrStepTbl) := by unfold H4MemLayout.rFs H4MemLayout.gkrStepTbl; omega
    have hg3 : ¬(H4MemLayout.rFs + r < H4MemLayout.rQ) := by unfold H4MemLayout.rFs H4MemLayout.rQ; omega
    have hg4 : ¬(H4MemLayout.rFs + r < H4MemLayout.rLl) := by unfold H4MemLayout.rFs H4MemLayout.rLl; omega
    have hg5 : ¬(H4MemLayout.rFs + r < H4MemLayout.rTwoLl) := by unfold H4MemLayout.rFs H4MemLayout.rTwoLl; omega
    have hg6 : ¬(H4MemLayout.rFs + r < H4MemLayout.rRemBits) := by unfold H4MemLayout.rFs H4MemLayout.rRemBits; omega
    have hg7 : ¬(H4MemLayout.rFs + r < H4MemLayout.rFs) := by omega
    have hin : H4MemLayout.rFs ≤ H4MemLayout.rFs + r ∧ H4MemLayout.rFs + r < H4MemLayout.omBits29 := by
      unfold H4MemLayout.rFs H4MemLayout.omBits29; omega
    simp only [h1, h2, h3, h4, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hin.1, hin.2, hr, decide_true, decide_false,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ## 2. Canonical `airPubIoBytes`, `gkrLayerSchedule_spec` & Gate Algebra -/

/-- Exact inner public-IO byte vector seeded into the AIR challenger in Phase 2a:
- Direct (`isBridged = false`, verifying `Hop 3`): `hop3PubIoBytes innerVk claim` (`144 B`),
- Bridged (`isBridged = true`, verifying `Hop 4a`): `hop4PubIoBytes innerVk claim hop3Vk` (`208 B`). -/
def airPubIoBytes (isBridged : Bool) (innerVk claim hop3Vk : Digest64) : ByteArray :=
  if isBridged then hop4PubIoBytes innerVk claim hop3Vk
  else hop3PubIoBytes innerVk claim

theorem airSeedPrefixBytesFor_size (sp : ScheduleParams) :
    (airSeedPrefixBytesFor sp.p sp.isBridged).size = sp.seedHdrLen + 16 := by
  unfold airSeedPrefixBytesFor ScheduleParams.seedHdrLen
  cases sp.isBridged
  · simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size_append]
    have h16 : "ix/whir/hop3/v2\x00".toUTF8.size = 16 := by decide
    omega
  · simp only [↓reduceIte, ByteArray.size_append]
    have h16 : "ix/whir/hop4/v2\x00".toUTF8.size = 16 := by decide
    omega

theorem airSeed_concat_eq (p : WhirParams) (isBridged : Bool) (innerVk claim hop3Vk : Digest64) :
    airSeedPrefixBytesFor p isBridged ++
      (if isBridged then innerVk.toBytes ++ claim.toBytes ++ hop3Vk.toBytes
       else innerVk.toBytes ++ claim.toBytes) =
    p.encodeSeedHeader ++ airPubIoBytes isBridged innerVk claim hop3Vk := by
  unfold airSeedPrefixBytesFor airPubIoBytes hop4PubIoBytes hop4PubIoBytesOpt hop3PubIoBytes
  cases isBridged <;> simp [ByteArray.append_assoc]

theorem gkrLayerSchedule4Ary_size : ∀ (k l : Nat) (acc : Array GkrLayerSpec),
    (gkrLayerSchedule4Ary k l acc).size = acc.size + k
  | 0, _, acc => by simp [gkrLayerSchedule4Ary]
  | k + 1, l, acc => by
    unfold gkrLayerSchedule4Ary
    rw [gkrLayerSchedule4Ary_size k (l + 2) _, Array.size_push]; omega

theorem gkrLayerSchedule4Ary_spec : ∀ (k l : Nat) (acc : Array GkrLayerSpec),
    (∀ i (hi : i < acc.size),
      (gkrLayerSchedule4Ary k l acc)[i]'(by rw [gkrLayerSchedule4Ary_size]; omega) = acc[i]'hi) ∧
    (∀ j (hj : j < k),
      (gkrLayerSchedule4Ary k l acc)[acc.size + j]'(by rw [gkrLayerSchedule4Ary_size]; omega) =
        { bitDepth := l + 2 * j, arity := 2, deg := 5 })
  | 0, _, acc => ⟨fun _ _ => rfl, fun _ hj => by omega⟩
  | k + 1, l, acc => by
    unfold gkrLayerSchedule4Ary
    obtain ⟨hold, hnew⟩ := gkrLayerSchedule4Ary_spec k (l + 2) (acc.push { bitDepth := l, arity := 2, deg := 5 })
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have h1 := hold i (by simp; omega)
      rw [h1, Array.getElem_push_lt hi]
    · cases j with
      | zero =>
        have h1 := hold acc.size (by simp)
        simpa [Array.getElem_push_eq] using h1
      | succ j' =>
        have h1 := hnew j' (by omega)
        have h2 : (gkrLayerSchedule4Ary k (l + 2) (acc.push { bitDepth := l, arity := 2, deg := 5 }))[acc.size + (j' + 1)]'(by rw [gkrLayerSchedule4Ary_size, Array.size_push]; omega) =
            { bitDepth := l + 2 + 2 * j', arity := 2, deg := 5 } := by
          convert h1 using 2; simp only [Array.size_push]; omega
        rw [h2]; congr 1; omega

theorem gkrLayerSchedule_size (lGkr : Nat) :
    (gkrLayerSchedule lGkr).size = (lGkr + 1) / 2 := by
  unfold gkrLayerSchedule
  by_cases hodd : lGkr % 2 = 1
  · have hmod : (lGkr % 2 == 1) = true := beq_iff_eq.mpr hodd
    simp only [hmod, ↓reduceIte, gkrLayerSchedule4Ary_size]; simp; omega
  · have hmod : (lGkr % 2 == 1) = false := beq_false_of_ne hodd
    simp only [hmod, Bool.false_eq_true, ↓reduceIte, gkrLayerSchedule4Ary_size]; simp; omega

/-- Complete structural characterization of `gkrLayerSchedule lGkr` for any `lGkr ≥ 2`. -/
theorem gkrLayerSchedule_spec {lGkr : Nat} (hl : 2 ≤ lGkr) :
    (gkrLayerSchedule lGkr).size = (lGkr + 1) / 2 ∧
    0 < (gkrLayerSchedule lGkr).size ∧
    ((gkrLayerSchedule lGkr)[0]'(by rw [gkrLayerSchedule_size]; omega)).bitDepth = 0 ∧
    (∀ i (hi : i < (gkrLayerSchedule lGkr).size),
      (((gkrLayerSchedule lGkr)[i]'hi).arity = 1 ∧ ((gkrLayerSchedule lGkr)[i]'hi).deg = 3 ∧
        ((gkrLayerSchedule lGkr)[i]'hi).bitDepth = 0 ∧ i = 0) ∨
      (((gkrLayerSchedule lGkr)[i]'hi).arity = 2 ∧ ((gkrLayerSchedule lGkr)[i]'hi).deg = 5)) ∧
    (∀ i (hi : i + 1 < (gkrLayerSchedule lGkr).size),
      ((gkrLayerSchedule lGkr)[i + 1]'hi).bitDepth =
        ((gkrLayerSchedule lGkr)[i]'(by omega)).bitDepth + ((gkrLayerSchedule lGkr)[i]'(by omega)).arity) ∧
    ((gkrLayerSchedule lGkr)[(gkrLayerSchedule lGkr).size - 1]'(by rw [gkrLayerSchedule_size]; omega)).bitDepth +
      ((gkrLayerSchedule lGkr)[(gkrLayerSchedule lGkr).size - 1]'(by rw [gkrLayerSchedule_size]; omega)).arity = lGkr := by
  have hsz := gkrLayerSchedule_size lGkr
  by_cases hodd : lGkr % 2 = 1
  · have hmod : (lGkr % 2 == 1) = true := beq_iff_eq.mpr hodd
    have hdef : gkrLayerSchedule lGkr =
        gkrLayerSchedule4Ary (lGkr / 2) 1 #[{ bitDepth := 0, arity := 1, deg := 3 }] := by
      unfold gkrLayerSchedule; simp only [hmod, ↓reduceIte]
    obtain ⟨hold, hnew⟩ := gkrLayerSchedule4Ary_spec (lGkr / 2) 1 #[{ bitDepth := 0, arity := 1, deg := 3 }]
    have h0 : (gkrLayerSchedule lGkr)[0]'(by omega) = { bitDepth := 0, arity := 1, deg := 3 } := by
      simpa [hdef] using hold 0 (by decide)
    have hsucc : ∀ j (hj : j < lGkr / 2),
        (gkrLayerSchedule lGkr)[j + 1]'(by omega) = { bitDepth := 1 + 2 * j, arity := 2, deg := 5 } := by
      intro j hj
      have h1 := hnew j hj
      have h2 : (gkrLayerSchedule4Ary (lGkr / 2) 1 #[{ bitDepth := 0, arity := 1, deg := 3 }])[j + 1]'(by rw [gkrLayerSchedule4Ary_size]; simp; omega) =
          { bitDepth := 1 + 2 * j, arity := 2, deg := 5 } := by
        convert h1 using 2; simp; omega
      simpa [hdef] using h2
    refine ⟨hsz, by omega, by rw [h0], fun i hi => ?_, fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact Or.inl (by rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
      | succ j => exact Or.inr (by rw [hsucc j (by omega)]; exact ⟨rfl, rfl⟩)
    · cases i with
      | zero => rw [h0, hsucc 0 (by omega)]; rfl
      | succ j => rw [hsucc j (by omega), hsucc (j + 1) (by omega)]; dsimp only; omega
    · cases hdiv : lGkr / 2 with
      | zero => omega
      | succ m =>
        have hidx : (gkrLayerSchedule lGkr).size - 1 = m + 1 := by omega
        have hlast := hsucc m (by omega)
        have hlast' : (gkrLayerSchedule lGkr)[(gkrLayerSchedule lGkr).size - 1]'(by omega) =
            { bitDepth := 1 + 2 * m, arity := 2, deg := 5 } := by
          convert hlast using 2
        rw [hlast']; dsimp only; omega
  · have hmod : (lGkr % 2 == 1) = false := beq_false_of_ne hodd
    have hdef : gkrLayerSchedule lGkr = gkrLayerSchedule4Ary (lGkr / 2) 0 #[] := by
      unfold gkrLayerSchedule; simp only [hmod, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hnew⟩ := gkrLayerSchedule4Ary_spec (lGkr / 2) 0 #[]
    have hall : ∀ j (hj : j < (gkrLayerSchedule lGkr).size),
        (gkrLayerSchedule lGkr)[j]'hj = { bitDepth := 2 * j, arity := 2, deg := 5 } := by
      intro j hj
      have h1 := hnew j (by omega)
      simpa [hdef] using h1
    refine ⟨hsz, by omega, by rw [hall 0 (by omega)], fun i hi => Or.inr (by rw [hall i hi]; exact ⟨rfl, rfl⟩),
      fun i hi => by rw [hall i (by omega), hall (i + 1) hi]; dsimp only; omega,
      by rw [hall ((gkrLayerSchedule lGkr).size - 1) (by omega)]; dsimp only; omega⟩

theorem gate2Ary_fsm_eq (n0 n1 d0 d1 lam eqV : GoldilocksExt5) :
    ((((d0.mul d1).mul lam).add ((n1.mul d0).add (n0.mul d1))).mul eqV) =
      eqV.mul (gate2Ary n0 n1 d0 d1 lam) := by
  unfold gate2Ary
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_mul]
  ring

theorem gate4Ary_fsm_eq (n0 n1 n2 n3 d0 d1 d2 d3 lam eqV : GoldilocksExt5) :
    (((((d0.mul d1).mul (d2.mul d3)).mul lam).add
        ((((n3.mul d2).add (n2.mul d3)).mul (d0.mul d1)).add
          (((n1.mul d0).add (n0.mul d1)).mul (d2.mul d3)))).mul eqV) =
      eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam) := by
  unfold gate4Ary
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_mul]
  ring

theorem chUnchanged_hopRoot0W {i : Nat} (hi : i < 8) :
    ChUnchanged (H4MemLayout.hopRoot0W + i) :=
  chUnchanged_432_455 (by unfold H4MemLayout.hopRoot0W; omega) (by unfold H4MemLayout.hopRoot0W; omega)

/-! ## 3. Shared `SubPc.ofOffset` Bounds & O(1) `call_*` Wrappers -/

section FrameWrappers

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

theorem subPc_ofOffset_bounds (sp : ScheduleParams) {pcs : SubPc}
    (hpcs : pcs = SubPc.ofOffset sp.off) :
    pcs.zeroB2From9 = pcs.zeroB2From1 + 8 ∧
    pcs.zeroB2From10 = pcs.zeroB2From1 + 9 ∧
    pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1 ∧
    pcs.failPc < Goldilocks.order ∧
    pcs.copyW8 + 14 < Goldilocks.order ∧
    pcs.b2UnpackRaw + 24 < Goldilocks.order ∧
    pcs.b2PackW16 < Goldilocks.order ∧
    pcs.b2FlushBlk + 23 < Goldilocks.order ∧
    pcs.b2PushU32 + 9 < Goldilocks.order ∧
    pcs.b2PushU32S + 16 < Goldilocks.order ∧
    pcs.b2PushExt5 + 32 < Goldilocks.order ∧
    pcs.b2StrFin + 49 < Goldilocks.order ∧
    pcs.chInitH + 39 < Goldilocks.order ∧
    pcs.chObsW8 + 9 < Goldilocks.order ∧
    pcs.chObsExt5 + 125 < Goldilocks.order ∧
    pcs.chFlushRaw + 54 < Goldilocks.order ∧
    pcs.chRefillRaw + 32 < Goldilocks.order ∧
    pcs.chSampU64 + 20 < Goldilocks.order ∧
    pcs.chSampExt5 + 40 < Goldilocks.order ∧
    pcs.whirScRnd + 40 < Goldilocks.order ∧
    pcs.eqEval + 31 < Goldilocks.order ∧
    pcs.sampReadOod + 26 < Goldilocks.order ∧
    pcs.glueOod + 26 < Goldilocks.order ∧
    pcs.verifyMdag + 78 < Goldilocks.order ∧
    pcs.soteFlush + 28 < Goldilocks.order ∧
    pcs.readDigW8 + 21 < Goldilocks.order := by
  subst hpcs; unfold SubPc.ofOffset ScheduleParams.off
  cases sp.isBridged <;> decide

/-- Clean wrapper for `call raL0 chSampExt5` preserving `CoreFrame`! -/
theorem call_chSampExt5 {sp : ScheduleParams} {pcs : SubPc} {fuel retSt : Nat}
    {chBase : V7Challenger} {pend : ChPend} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst : s.st = pcs.chSampExt5)
    (hf : CoreFrame sp s)
    (hch : ChMemInv chBase pend s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ (ch' : V7Challenger) (x : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (sampleChallengeExt5With blake2bWhirOracle (pend.apply chBase) = some (ch', x) ∨
        ChStuckOnTape tape) ∧
      s'.mem H4MemLayout.ret0 = x ∧
      ChMemInv ch' .empty s' ∧
      CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  obtain ⟨hcan, ch', x, f', s', hf', hstep', hst', hsamp', hret', hch', hnext', hkept', hr'⟩ :=
    sub_chSampExt5_spec hs.hChSampExt5 hs.hChFlushRaw hs.hChRefillRaw hs.hB2PackW16
      hs.hB2UnpackRaw hs.hZeroB2From1 hs.hZeroB2_0To8 hb.1 hb.2.1 hb.2.2.1 hst
      hf.hsc.1 hf.hsc.2.2.1 hf.hnext hch hra hret
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1 hrun
  have hkeptOut : MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
      a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
      a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
      a ≠ H4MemLayout.subT2) := fun a ha =>
    hkept' a ⟨ha.1, ha.2.2.2.1, ha.2.1, ha.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2, ha.2.2.2.2.1⟩
  refine ⟨hcan, ch', x, f', s', hf', hstep', hst', hsamp', hret', hch',
    coreFrame_of_ge_bitrev hf hnext'
      (fun a ha => hkeptOut a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩)
      (fun a ha => hkeptOut a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩),
    hkeptOut, hr'⟩

/-- Clean wrapper for `call raL0 chObsExt5` preserving `CoreFrame`! -/
theorem call_chObsExt5 {sp : ScheduleParams} {pcs : SubPc} {fuel retSt domId src : Nat}
    {xs : Array GoldilocksExt5} {chBase : V7Challenger} {pend : ChPend} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst : s.st = pcs.chObsExt5)
    (hf : CoreFrame sp s)
    (hch : ChMemInv chBase pend s)
    (hdom : domId < numBlake2bDomains)
    (harg0 : s.mem H4MemLayout.arg0 = GoldilocksExt5.embed (Goldilocks.ofNat domId))
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat src)
    (harg2 : s.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat xs.size))
    (hsz : 40 * xs.size < 2 ^ 32)
    (hsrc_lt : src + xs.size < Goldilocks.order)
    (hxs : MemHasExt5Array s.mem src xs)
    (hdisj : ∀ k < xs.size, SoteLoopUntouched (src + k))
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let tagD := (blake2bDomainOfId domId).hashBytes (xs.foldl (fun buf x => x.pushBytes buf) ByteArray.empty)
    ∃ pend' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (match pend with
       | .empty => pend' = .one (digestToRawDig tagD)
       | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
       | .two _ _ => False) ∧
      ChMemInv chBase pend' s' ∧
      CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
    sub_chObsExt5_spec hs.hChObsExt5 hs.hSoteFlush hs.hB2UnpackRaw hs.hChObsW8 hs.hCopyW8
      (scheduleSlices_isFailTrap hs) hst hf.hsc.1 hf.hsc.2.2.1 hf.hnext hch hdom harg0 harg1 harg2
      hsz hsrc_lt hxs hdisj hra hret hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hrun
  refine ⟨pend', f', s', hf', hstep', hst', hpend', hch',
    coreFrame_of_ge_bitrev hf hnext'
      (fun a ha => hkept' a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega⟩)
      (fun a ha => hkept' a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega⟩),
    hkept', hr'⟩

/-- Clean wrapper for `call raL0 whirScRnd` preserving `CoreFrame`! -/
theorem call_whirScRnd {sp : ScheduleParams} {pcs : SubPc} {fuel retSt deg : Nat}
    {chBase : V7Challenger} {pend : ChPend} {claimIn : GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst : s.st = pcs.whirScRnd)
    (hf : CoreFrame sp s)
    (hch : ChMemInv chBase pend s)
    (hdegLo : 2 ≤ deg) (hdegHi : deg ≤ 5)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat deg)
    (hclaim : s.mem H4MemLayout.claim = claimIn)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ (trans : Array GoldilocksExt5) (ch' : V7Challenger) (α nextClaim : GoldilocksExt5)
      (f' : Nat) (s' : FsmState),
      trans.size = deg ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ (cur : TwoCursor) (rest : ByteArray),
        HasFrontPrefix cur (trans.foldl (fun acc x => x.pushBytes acc) ByteArray.empty ++ rest) →
        (recvSumcheckPolyWith blake2bWhirOracle deg claimIn cur (pend.apply chBase) =
            some ({ cur with front := cur.front + 40 * deg }, ch', α, nextClaim) ∧
          HasFrontPrefix { cur with front := cur.front + 40 * deg } rest) ∨
        ChStuckOnTape tape) ∧
      s'.mem H4MemLayout.ret0 = α ∧
      s'.mem H4MemLayout.claim = nextClaim ∧
      ChMemInv ch' .empty s' ∧
      CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  obtain ⟨hcan, trans, ch', α, nextC, f', s', htsz, hf', hstep', hst', hsc, hret', hcl', hch', hnext', hkept', hr'⟩ :=
    sub_whirScRnd_spec hs.hWhirScRnd hs.hReadExt5 hs.hChObsExt5 hs.hSoteFlush hs.hB2UnpackRaw
      hs.hChObsW8 hs.hCopyW8 hs.hChSampExt5 hs.hChFlushRaw hs.hB2PackW16 hs.hZeroB2From1
      hs.hZeroB2_0To8 hs.hChRefillRaw (scheduleSlices_isFailTrap hs) hb.1 hb.2.1 hb.2.2.1 hst
      hf.hsc.1 hf.hsc.2.2.1 hf.hnext hch hdegLo hdegHi harg0 hclaim hra hret
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrun
  refine ⟨hcan, trans, ch', α, nextC, f', s', htsz, hf', hstep', hst', hsc, hret', hcl', hch',
    coreFrame_of_ge_bitrev hf hnext'
      (fun a ha => hkept' a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t5 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t6 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t7 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.scCoeffs at *; omega⟩)
      (fun a ha => hkept' a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t5 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t6 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t7 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.scCoeffs at *; omega⟩),
    hkept', hr'⟩

/-! ## 4. `phase2a_spec` (`emitPhase2a`, 39 instructions) -/

/-- Helper for instructions `0..11` of `emitPhase2a`: seeds the AIR challenger `ch0`. -/
private theorem phase2a_init_ch {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hseed4 : sp.p.encodeSeedHeader.size % 4 = 0)
    (hseedLe : sp.p.encodeSeedHeader.size ≤ 152)
    (hst : s.st = pcs.phase2a)
    (hf : CoreFrame sp s)
    (hpd : PubDigestsMem s.mem innerVk claim hop3Vk hop4aVk?)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let ch0 := initAirChallengerWith blake2bWhirOracle sp.p (airPubIoBytes sp.isBridged innerVk claim hop3Vk)
    ∃ f17 s17, f17 < fuel ∧ s.step < s17.step ∧ s17.st = pcs.phase2a + 12 ∧
      ChMemInv ch0 .empty s17 ∧ CoreFrame sp s17 ∧ MemKept s.mem s17.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f17 s17 = some true := by
  intro ch0
  have hb := subPc_ofOffset_bounds sp hpcs
  have h2aLt : pcs.phase2a + 41 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hsub := hs.hPhase2a
  have hairSz := airSeedPrefixBytesFor_size sp
  have hair4 : (airSeedPrefixBytesFor sp.p sp.isBridged).size % 4 = 0 := by
    unfold ScheduleParams.seedHdrLen at hairSz; omega
  have hairLe : (airSeedPrefixBytesFor sp.p sp.isBridged).size ≤ 168 := by
    unfold ScheduleParams.seedHdrLen at hairSz; omega
  have hairDiv : (airSeedPrefixBytesFor sp.p sp.isBridged).size / 4 = sp.airU32Len := by
    unfold ScheduleParams.airU32Len ScheduleParams.seedHdrLen at *; omega
  -- `0..1`: `b2Dom := 0; call b2StrInit`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨f3, s3, hf3, hstep3, hst3, hinv3, hnext3, hkept3, hr3⟩ :=
    sub_b2StrInit_spec (domId := 0) hs.hB2StrInit rfl
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (b2NextHOk_preserved hf.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr2
  have hkeep3_lt : MemKept s.mem s3.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept3 a (b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega))]; dsimp only
    rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.b2Dom at *; omega)]
  have hkeep3_hi : MemKept s.mem s3.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept3 a (b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega))]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.b2Dom at *; omega)]
  have hkeep3_pub : MemKept s.mem s3.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
    rw [hkept3 a (b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega))]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.b2Dom at *; omega)]
  have hf3' := coreFrame_of_ge_bitrev hf hnext3 hkeep3_lt hkeep3_hi
  have hpd3 := pubDigestsMem_preserved hpd hkeep3_pub
  have hraw3 : ∃ q wCnt, (q = 0 ∨ wCnt > 0) ∧ B2StreamRaw tape 0 ByteArray.empty q wCnt 0 s3 := by
    rcases hinv3 with ⟨q, wCnt, remB, hne, hraw⟩
    have hrem0 : remB = 0 := by have := hraw.2.2.2.2.1; simp at this; omega
    subst hrem0; exact ⟨q, wCnt, by rcases hne with hq | hw | hr <;> [exact Or.inl hq; exact Or.inr hw; omega], hraw⟩
  -- `2..4`: `b2PushU32S airSeedU32 sp.airU32Len`
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by rw [hst3]; ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr3
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨f7, s7, hf7, hstep7, hst7, hraw7, hnext7, hkept7, hr7⟩ :=
    sub_b2PushU32S_spec (src := H4MemLayout.airSeedU32) (bs := airSeedPrefixBytesFor sp.p sp.isBridged)
      hs.hB2PushU32S hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf3'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf3'.hsc.2.2.1])
      (b2NextHOk_preserved hnext3 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (by rcases hraw3 with ⟨q, w, hne, hr⟩
          exact ⟨q, w, hne, b2StreamRaw_mem_congr hr (fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by simp; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hairDiv])
      (by unfold H4MemLayout.airSeedU32 Goldilocks.order; omega)
      (⟨hair4, fun i hi => by
        dsimp only; rw [mw_ne (by unfold H4MemLayout.airSeedU32 H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.airSeedU32 H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.airSeedU32 H4MemLayout.arg0; omega)]
        exact (startupConstsMem_airSeedU32 hf3'.hsc hair4 hairLe).2 i hi⟩)
      (fun k hk => ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.airSeedU32; omega),
        by unfold H4MemLayout.airSeedU32 H4MemLayout.raL1; omega,
        by unfold H4MemLayout.airSeedU32 H4MemLayout.raL2; omega,
        by unfold H4MemLayout.airSeedU32 H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.airSeedU32 H4MemLayout.subI0; omega,
        by unfold H4MemLayout.airSeedU32 H4MemLayout.subT0; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr6
  rw [byteArray_empty_append] at hraw7
  have hkeep7_lt : MemKept s3.mem s7.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept7 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega⟩]
    dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
      mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
  have hkeep7_hi : MemKept s3.mem s7.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept7 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
      by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
  have hkeep7_pub : MemKept s3.mem s7.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
    rw [hkept7 a ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega),
      by unfold H4MemLayout.pubInnerVk H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
      mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]
  have hf7' := coreFrame_of_ge_bitrev hf3' hnext7 hkeep7_lt hkeep7_hi
  have hpd7 := pubDigestsMem_preserved hpd3 hkeep7_pub
  -- `5..7`: `b2PushU32S pubInnerVk (if sp.isBridged then 48 else 32)`
  let pubBs : ByteArray :=
    if sp.isBridged then innerVk.toBytes ++ claim.toBytes ++ hop3Vk.toBytes
    else innerVk.toBytes ++ claim.toBytes
  have hinnerSz : innerVk.toBytes.size = 64 := by rw [← pushDigest64_empty_eq_toBytes, pushDigest64_size]; rfl
  have hclaimSz : claim.toBytes.size = 64 := by rw [← pushDigest64_empty_eq_toBytes, pushDigest64_size]; rfl
  have hhop3Sz : hop3Vk.toBytes.size = 64 := by rw [← pushDigest64_empty_eq_toBytes, pushDigest64_size]; rfl
  have hpubBsSz : pubBs.size = 4 * (if sp.isBridged then 48 else 32) := by
    dsimp only [pubBs]; cases sp.isBridged <;> simp [ByteArray.size_append, hinnerSz, hclaimSz, hhop3Sz]
  have hpubMem : MemHasU32Bytes s7.mem H4MemLayout.pubInnerVk pubBs := by
    have h1 : MemHasU32Bytes s7.mem H4MemLayout.pubInnerVk innerVk.toBytes := by
      rw [← pushDigest64_empty_eq_toBytes]; exact memHasDigestU32_to_u32Bytes hpd7.1
    have h2 : MemHasU32Bytes s7.mem H4MemLayout.pubClaimDig claim.toBytes := by
      rw [← pushDigest64_empty_eq_toBytes]; exact memHasDigestU32_to_u32Bytes hpd7.2.1
    have h3 : MemHasU32Bytes s7.mem H4MemLayout.pubHop3Vk hop3Vk.toBytes := by
      rw [← pushDigest64_empty_eq_toBytes]; exact memHasDigestU32_to_u32Bytes hpd7.2.2.1
    have h12 : MemHasU32Bytes s7.mem H4MemLayout.pubInnerVk (innerVk.toBytes ++ claim.toBytes) := by
      apply memHasU32Bytes_append h1
      simpa [hinnerSz, H4MemLayout.pubInnerVk, H4MemLayout.pubClaimDig] using h2
    dsimp only [pubBs]
    cases sp.isBridged
    · exact h12
    · apply memHasU32Bytes_append h12
      simpa [ByteArray.size_append, hinnerSz, hclaimSz, H4MemLayout.pubInnerVk, H4MemLayout.pubHop3Vk] using h3
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeImm_abs (by rw [hst7]; ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr7
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  have hpubLe : pubBs.size ≤ 192 := by
    rw [hpubBsSz]; cases sp.isBridged <;> decide
  obtain ⟨f11, s11, hf11, hstep11, hst11, hraw11, hnext11, hkept11, hr11⟩ :=
    sub_b2PushU32S_spec (src := H4MemLayout.pubInnerVk) (bs := pubBs)
      hs.hB2PushU32S hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf7'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf7'.hsc.2.2.1])
      (b2NextHOk_preserved hnext7 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (by rcases hraw7 with ⟨q, w, hne, hr⟩
          exact ⟨q, w, hne, b2StreamRaw_mem_congr hr (fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hpubBsSz, Nat.mul_div_right _ (by decide)])
      (by rw [hpubBsSz]; cases sp.isBridged <;> decide)
      (⟨hpubMem.1, fun i hi => by
        dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0; omega)]
        exact hpubMem.2 i hi⟩)
      (fun k hk => by
        have hk48 : k < 48 := by omega
        exact ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk; omega) (by unfold H4MemLayout.pubInnerVk; omega),
          by unfold H4MemLayout.pubInnerVk H4MemLayout.raL1; omega,
          by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2; omega,
          by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
          by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr10
  have hkeep11_lt : MemKept s7.mem s11.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept11 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega⟩]
    dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
      mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
  have hkeep11_hi : MemKept s7.mem s11.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept11 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
      by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
  have hf11' := coreFrame_of_ge_bitrev hf7' hnext11 hkeep11_lt hkeep11_hi
  -- `8`: `call b2StrFin`
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeImm_abs (by rw [hst11]; ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr11
  obtain ⟨hSeed, f13, s13, hf13, hstep13, hst13, hhSeedLt, hb2Seed, hret13, hnext13, hkept13, hr13⟩ :=
    sub_b2StrFin_spec hs.hB2StrFin hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), hf11'.hsc.1])
      (by dsimp only; rw [mw_ne (by decide), hf11'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), hf11'.hsc.2.2.1])
      (b2NextHOk_preserved hnext11 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (by rcases hraw11 with ⟨q, w, hne, hr⟩
          exact ⟨q, w, 0, by rcases hne with hq | hw <;> [exact Or.inl hq; exact Or.inr (Or.inl hw)],
            b2StreamRaw_mem_congr hr (fun a ha => by dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr12
  have hkeep13_lt : MemKept s11.mem s13.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept13 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
    dsimp only; rw [mw_ne (by omega)]
  have hkeep13_hi : MemKept s11.mem s13.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept13 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
      by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]
  have hf13' := coreFrame_of_ge_bitrev hf11' hnext13 hkeep13_lt hkeep13_hi
  -- `9..11`: `loadA0 ret0; storeA0 arg0; call chInitH`
  obtain ⟨_, f14, hf14, hr14⟩ := elim_loadA0_abs (by rw [hst13]; ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr13
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeA0_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr15
  dsimp only at hr16
  obtain ⟨f17, s17, hf17, hstep17, hst17, hch17, hnext17, hkept17, hr17⟩ :=
    sub_chInitH_spec (hSeed := hSeed) hs.hChInitH hs.hB2UnpackRaw hs.hZeroB2_0To8
      hs.hZeroB2From1 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf13'.hsc.2.2.1])
      (b2NextHOk_preserved hnext13 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [hret13]; dsimp only [GoldilocksExt5.embed]
          rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by unfold Goldilocks.order; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1 hr16
  have hch17Eq : chInitWith blake2bWhirOracle (pushDigest64 ByteArray.empty (tape.b2Table hSeed))
      .whirAbsorb .whirSqueeze = ch0 := by
    rw [hb2Seed]; dsimp only [ch0]; unfold initAirChallengerWith
    apply congrArg (fun d => chInitWith blake2bWhirOracle (pushDigest64 ByteArray.empty d) .whirAbsorb .whirSqueeze)
    apply congrArg (blake2bWhirOracle.hashBytes .whirTranscriptInit)
    exact airSeed_concat_eq sp.p sp.isBridged innerVk claim hop3Vk
  rw [hch17Eq] at hch17
  have hkeep17_lt : MemKept s13.mem s17.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept17 a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
      by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega⟩]
    dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
  have hkeep17_hi : MemKept s13.mem s17.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept17 a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
      by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
  exact ⟨f17, s17, by omega,
    by dsimp only at hstep3 hstep7 hstep11 hstep13 hstep17; omega, hst17, hch17,
    coreFrame_of_ge_bitrev hf13' hnext17 hkeep17_lt hkeep17_hi,
    (fun a ha => (hkeep17_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans
      ((hkeep13_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans
        ((hkeep11_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans
          ((hkeep7_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans
            (hkeep3_hi a (by unfold H4MemLayout.bitrevT0; omega)))))), hr17⟩

/-- **Phase 2a (`emitPhase2a`) Specification:**
Initializes the AIR challenger `initAirChallengerWith blake2bWhirOracle sp.p (airPubIoBytes ...)`,
reads & observes `root0` into `hopRoot0W`, samples `(alphaLu, betaBus)` and pushes them to
`tape.dagRegs`, pops `pubRat := tape.dagRegs DagReg.outPubRat`, reads `den0 ≠ 0`, observes `#[den0]`
under `.whirSumcheck`, sets `vNum := pubRat * den0`, `vDen := den0`, `gkrCur := 0`, and lands at
`pcs.phase2b`! -/
theorem phase2a_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hseed4 : sp.p.encodeSeedHeader.size % 4 = 0)
    (hseedLe : sp.p.encodeSeedHeader.size ≤ 152)
    (hst : s.st = pcs.phase2a)
    (hf : CoreFrame sp s)
    (hpd : PubDigestsMem s.mem innerVk claim hop3Vk hop4aVk?)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let ch0 := initAirChallengerWith blake2bWhirOracle sp.p (airPubIoBytes sp.isBridged innerVk claim hop3Vk)
    let pubRat := tape.dagRegs DagReg.outPubRat
    ∃ (root0 : Digest64) (ch2 ch3 : V7Challenger) (alphaLu betaBus den0 : GoldilocksExt5)
      (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b ∧
      den0 ≠ GoldilocksExt5.zero ∧
      tape.dagRegs DagReg.alphaLu = alphaLu ∧
      tape.dagRegs DagReg.betaBus = betaBus ∧
      ((sampleChallengeExt5With blake2bWhirOracle (ch0.observeDigest64 root0) = some (ch2, alphaLu) ∧
        sampleChallengeExt5With blake2bWhirOracle ch2 = some (ch3, betaBus)) ∨
        ChStuckOnTape tape) ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      ChMemInv ch3 (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (den0.pushBytes ByteArray.empty)))) s' ∧
      s'.mem H4MemLayout.vDen = den0 ∧
      s'.mem H4MemLayout.vNum = pubRat.mul den0 ∧
      (s'.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat 0 ∧
      CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro ch0 pubRat
  have hb := subPc_ofOffset_bounds sp hpcs
  have h2aLt : pcs.phase2a + 41 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h2bEq : pcs.phase2a + 40 = pcs.phase2b := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  have hsub := hs.hPhase2a
  obtain ⟨f17, s17, hf17, hstep17, hst17, hch17, hf17', hkp17, hr17⟩ :=
    phase2a_init_ch hs hpcs hseed4 hseedLe hst hf hpd hrun
  have hnext17 := hf17'.hnext
  -- `12..13`: `arg0 := hopRoot0W; call readDigW8`
  obtain ⟨_, f18, hf18, hr18⟩ := elim_storeImm_abs (by rw [hst17]; ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr17
  obtain ⟨_, f19, hf19, hr19⟩ := elim_storeImm_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr18
  dsimp only at hr19
  obtain ⟨wsRoot0, f20, s20, hf20, hstep20, hst20, hroot20, hkept20, hr20⟩ :=
    sub_readDigW8_spec (dst := H4MemLayout.hopRoot0W) hs.hReadDigW8 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf17'.hsc.1])
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k hk => ⟨by unfold H4MemLayout.hopRoot0W H4MemLayout.constZero; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr19
  have hkeep20_lt : MemKept s17.mem s20.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept20 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.hopRoot0W at *; omega⟩]
    dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
  have hkeep20_hi : MemKept s17.mem s20.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept20 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.hopRoot0W at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
  have hf20' := coreFrame_of_ge_bitrev hf17'
    (b2NextHOk_preserved hnext17 (by dsimp only at hstep20; omega)
      (by rw [hkept20 _ ⟨by decide, by unfold H4MemLayout.b2NextH H4MemLayout.hopRoot0W; omega⟩]
          dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
    hkeep20_lt hkeep20_hi
  have hch20 : ChMemInv ch0 .empty s20 :=
    chMemInv_mem_congr_core hch17 (by dsimp only at hstep20; omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha
      rw [hkept20 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.hopRoot0W; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)])
  -- `14..15`: `arg0 := hopRoot0W; call chObsW8`
  obtain ⟨_, f21, hf21, hr21⟩ := elim_storeImm_abs (by rw [hst20]; ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr20
  obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  obtain ⟨pend1, f23, s23, hf23, hstep23, hst23, hpend1, hch23, hkept23, hr23⟩ :=
    sub_chObsW8_spec (src := H4MemLayout.hopRoot0W) (ws := wsRoot0)
      hs.hChObsW8 hs.hCopyW8 (scheduleSlices_isFailTrap hs) rfl
      (chMemInv_mem_congr_core hch20 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k => by
        dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega), hroot20 k])
      (fun k hk => by unfold H4MemLayout.hopRoot0W H4MemLayout.chOutPos H4MemLayout.chOutHalf
                        H4MemLayout.chPendCnt H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.subI0
                        H4MemLayout.raL0 H4MemLayout.chPend0W H4MemLayout.chPend1W; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hr22
  subst hpend1
  have hkeep23_lt : MemKept s20.mem s23.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
    rw [hkept23 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.chOutPos at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.chOutHalf at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.chPendCnt at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.chPend0W at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.chPend1W at *; omega⟩]
    dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
  have hkeep23_hi : MemKept s20.mem s23.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
    rw [hkept23 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.chOutPos at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.chOutHalf at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.chPendCnt at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.chPend0W at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.chPend1W at *; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
  have hf23' := coreFrame_of_ge_bitrev hf20'
    (b2NextHOk_preserved hf20'.hnext (by dsimp only at hstep23; omega)
      (by rw [hkept23 _ ⟨by decide, by decide, by decide, by decide, by decide,
            by unfold H4MemLayout.b2NextH H4MemLayout.chPend0W; omega,
            by unfold H4MemLayout.b2NextH H4MemLayout.chPend1W; omega⟩]
          dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
    hkeep23_lt hkeep23_hi
  have hroot23_raw : MemHasRawW8 s23.mem H4MemLayout.hopRoot0W wsRoot0 := fun k => by
    rw [hkept23 _ ⟨by unfold H4MemLayout.hopRoot0W H4MemLayout.chOutPos; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.chOutHalf; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.chPendCnt; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.chPend0W; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.chPend1W; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega), hroot20 k]
  -- `16..20`: sample `alphaLu` and push to `DagReg.alphaLu`
  obtain ⟨_, f24, hf24, hr24⟩ := elim_storeImm_abs (by rw [hst23]; ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr23
  obtain ⟨hcan25, ch2, alphaLu, f25, s25, hf25, hstep25, hst25, hsamp2, hret25, hch25, hf25', hkept25, hr25⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_preserved hf23' (b2NextHOk_preserved hf23'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)])
        (fun a ha => by have hnd3468 := nodes_ge_3468 sp.L; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (chMemInv_mem_congr_core hch23 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr24
  let root0 : Digest64 := rawDigToDigest wsRoot0
  have hroot23 : MemHasDigestW8 s23.mem H4MemLayout.hopRoot0W root0 :=
    memHasRawW8_upgrade hroot23_raw hcan25
  have hpend1App : (ChPend.one wsRoot0).apply ch0 = ch0.observeDigest64 root0 := rfl
  rw [hpend1App] at hsamp2
  obtain ⟨_, f26, hf26, hr26⟩ := elim_loadE_abs (by rw [hst25]; ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr25
  obtain ⟨f27, hf27, hr27⟩ := elim_setA0 (by ps_at hsub, 18) hr26
  dsimp only at hr27
  obtain ⟨f28, hf28, hr28⟩ := elim_movJ (by ps_at hsub, 19) hr27
  dsimp only at hr28
  have hj0_nat : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  obtain ⟨hdagAlpha, f29, hf29, hr29⟩ := elim_dagPush (by ps_at hsub, 20)
    (by dsimp only; rw [hj0_nat]; decide) hr28
  dsimp only at hdagAlpha hr29
  rw [hj0_nat, Nat.add_zero, hret25] at hdagAlpha
  -- `21..25`: sample `betaBus` and push to `DagReg.betaBus`
  obtain ⟨_, f30, hf30, hr30⟩ := elim_storeImm_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr29
  dsimp only at hr30
  obtain ⟨_, ch3, betaBus, f31, s31, hf31, hstep31, hst31, hsamp3, hret31, hch31, hf31', hkept31, hr31⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_preserved hf25' (b2NextHOk_preserved hf25'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)])
        (fun a ha => by have hnd3468 := nodes_ge_3468 sp.L; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (chMemInv_mem_congr_core hch25 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr30
  obtain ⟨_, f32, hf32, hr32⟩ := elim_loadE_abs (by rw [hst31]; ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr31
  obtain ⟨f33, hf33, hr33⟩ := elim_setA0 (by ps_at hsub, 23) hr32
  dsimp only at hr33
  obtain ⟨f34, hf34, hr34⟩ := elim_movJ (by ps_at hsub, 24) hr33
  dsimp only at hr34
  obtain ⟨hdagBeta, f35, hf35, hr35⟩ := elim_dagPush (by ps_at hsub, 25)
    (by dsimp only; rw [hj0_nat]; decide) hr34
  dsimp only at hdagBeta hr35
  rw [hj0_nat, Nat.add_zero, hret31] at hdagBeta
  -- `26..27`: pop `outPubRat`, store into `pubRat`
  obtain ⟨f36, hf36, hr36⟩ := elim_dagPop (by ps_at hsub, 26)
    (by dsimp only; rw [hj0_nat]; decide) hr35
  dsimp only at hr36
  rw [hj0_nat, Nat.add_zero] at hr36
  obtain ⟨_, f37, hf37, hr37⟩ := elim_storeE_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr36
  dsimp only at hr37
  -- `28..31`: `readExt5` → `vDen`, `opMrkInv vDen` (`den0 ≠ 0`!)
  obtain ⟨_, f38, hf38, hr38⟩ := elim_storeImm_abs (by ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr37
  dsimp only at hr38
  obtain ⟨den0, f39, s39, hf39, hstep39, hst39, hret39, hkept39, hr39⟩ :=
    sub_readExt5_spec hs.hReadExt5 rfl (by dsimp only; rw [mw_eq]; rfl) (by omega) hr38
  obtain ⟨_, f40, hf40, hr40⟩ := elim_loadE_abs (by rw [hst39]; ps_at hsub, 29) (gl_lt_order_of_le_65536 (by decide)) hr39
  obtain ⟨_, f41, hf41, hr41⟩ := elim_storeE_abs (by ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hr40
  dsimp only at hr41
  obtain ⟨_, hdenNe0, _, _, _, f42, hf42, hr42⟩ := elim_inv_abs (by ps_at hsub, 31) (gl_lt_order_of_le_65536 (by decide)) hr41
  dsimp only at hdenNe0 hr42
  rw [hret39] at hdenNe0 hr42
  rw [mw_eq] at hdenNe0
  -- `32..35`: `chObsExt5 8 vDen 1`
  obtain ⟨_, f43, hf43, hr43⟩ := elim_storeImm_abs (by ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hr42
  dsimp only at hr43
  obtain ⟨_, f44, hf44, hr44⟩ := elim_storeImm_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hr43
  dsimp only at hr44
  obtain ⟨_, f45, hf45, hr45⟩ := elim_storeImm_abs (by ps_at hsub, 34) (gl_lt_order_of_le_65536 (by decide)) hr44
  dsimp only at hr45
  obtain ⟨_, f46, hf46, hr46⟩ := elim_storeImm_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hr45
  dsimp only at hr46
  have hkeep39_s31 : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.pubRat → a ≠ H4MemLayout.ret0 →
      s39.mem a = s31.mem a := fun a h1 h2 h3 => by
    rw [hkept39 a h3]; dsimp only; rw [mw_ne h1, mw_ne h2]
  obtain ⟨pend47, f47, s47, hf47, hstep47, hst47, hpend47, hch47, hf47', hkept47, hr47⟩ :=
    call_chObsExt5 (domId := 8) (src := H4MemLayout.vDen) (xs := #[den0]) hs hpcs rfl
      (coreFrame_of_ge_bitrev hf31'
        (b2NextHOk_preserved hf31'.hnext (by dsimp only at hstep39 ⊢; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
                mw_ne (by decide), mw_ne (by decide), hkeep39_s31 _ (by decide) (by decide) (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.vDen at *; omega),
          hkeep39_s31 a (by omega) (by unfold H4MemLayout.raL0 H4MemLayout.pubRat at *; omega)
            (by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.vDen at *; omega),
          hkeep39_s31 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)
            (by unfold H4MemLayout.bitrevT0 H4MemLayout.pubRat at *; omega)
            (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega)]))
      (chMemInv_mem_congr_core hch31 (by dsimp only at hstep39 ⊢; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          mw_ne (by unfold H4MemLayout.vDen; omega),
          hkeep39_s31 a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.pubRat; omega)
            (by unfold H4MemLayout.ret0; omega)]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by simp) (by simp [H4MemLayout.vDen, Goldilocks.order])
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), Nat.add_zero, mw_eq]; rfl)
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.vDen H4MemLayout.b2NextH
          H4MemLayout.b2IsFirst H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt
          H4MemLayout.b2ByteAcc H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2
          H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr46
  subst hpend47
  -- `36..39`: `loadE pubRat; mulMem vDen; storeE vNum; storeImm gkrCur 0`
  obtain ⟨_, f48, hf48, hr48⟩ := elim_loadE_abs (by rw [hst47]; ps_at hsub, 36) (gl_lt_order_of_le_65536 (by decide)) hr47
  obtain ⟨_, f49, hf49, hr49⟩ := elim_mulMem_abs (by ps_at hsub, 37) (gl_lt_order_of_le_65536 (by decide)) hr48
  dsimp only at hr49
  obtain ⟨_, f50, hf50, hr50⟩ := elim_storeE_abs (by ps_at hsub, 38) (gl_lt_order_of_le_65536 (by decide)) hr49
  dsimp only at hr50
  obtain ⟨_, f51, hf51, hr51⟩ := elim_storeImm_abs (by ps_at hsub, 39) (gl_lt_order_of_le_65536 (by decide)) hr50
  dsimp only at hr51
  have hpubRat47 : s47.mem H4MemLayout.pubRat = pubRat := by
    rw [hkept47 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      mw_ne (by decide), hkept39 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
  have hvDen47 : s47.mem H4MemLayout.vDen = den0 := by
    rw [hkept47 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
  have hroot47 : MemHasDigestW8 s47.mem H4MemLayout.hopRoot0W root0 := fun i hi => by
    rw [hkept47 _ ⟨chUnchanged_hopRoot0W hi, by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.vDen; omega),
      hkeep39_s31 _ (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.pubRat; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega),
      hkept31 _ ⟨chUnchanged_hopRoot0W hi, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
      hkept25 _ ⟨chUnchanged_hopRoot0W hi, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega), hroot23 i hi]
  refine ⟨root0, ch2, ch3, alphaLu, betaBus, den0, f51, _, by clear * - hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32 hf33 hf34 hf35 hf36 hf37 hf38 hf39 hf40 hf41 hf42 hf43 hf44 hf45 hf46 hf47 hf48 hf49 hf50 hf51; omega,
    by clear * - hstep17 hstep20 hstep23 hstep25 hstep31 hstep39 hstep47; dsimp only at *; omega,
    by dsimp only; omega, hdenNe0, hdagAlpha, hdagBeta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr51⟩
  · rcases hsamp2 with hs2 | hst2
    · rcases hsamp3 with hs3 | hst3
      · exact Or.inl ⟨hs2, hs3⟩
      · exact Or.inr hst3
    · exact Or.inr hst2
  · intro i hi; dsimp only
    rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.gkrCur; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.vNum; omega), hroot47 i hi]
  · have hfold1 : (#[den0] : Array GoldilocksExt5).foldl (fun buf x => x.pushBytes buf) ByteArray.empty =
        den0.pushBytes ByteArray.empty := rfl
    rw [hfold1] at hch47
    exact chMemInv_mem_congr_core hch47 (by dsimp only; omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha; dsimp only
      rw [mw_ne (by unfold H4MemLayout.gkrCur; omega), mw_ne (by unfold H4MemLayout.vNum; omega)])
  · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hvDen47]
  · dsimp only; rw [mw_ne (by decide), mw_eq, hpubRat47, hvDen47]
  · dsimp only; rw [mw_eq]; rfl
  · exact coreFrame_of_ge_bitrev hf47'
      (b2NextHOk_preserved hf47'.hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.gkrCur at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.vNum at *; omega)])
      (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrCur at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.vNum at *; omega)])
  · intro a ha; dsimp only
    rw [mw_ne (by unfold H4MemLayout.gkrCur; omega), mw_ne (by unfold H4MemLayout.vNum; omega),
      hkept47 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.arg0; omega,
        by unfold H4MemLayout.arg1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
        by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.tmpSt; omega⟩]
    dsimp only
    rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
      mw_ne (by unfold H4MemLayout.vDen; omega),
      hkeep39_s31 a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.pubRat; omega) (by unfold H4MemLayout.ret0; omega),
      hkept31 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.subI0; omega,
        by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega),
      hkept25 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.subI0; omega,
        by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega),
      hkeep23_hi a (by unfold H4MemLayout.bitrevT0; omega),
      hkeep20_hi a (by unfold H4MemLayout.bitrevT0; omega), hkp17 a ha]

end FrameWrappers

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
