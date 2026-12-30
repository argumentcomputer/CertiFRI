import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.VerifyMdag

/-!
# `WhirVerFsm` Phase 0 (Startup & Bitrev Tables) & Phase 1 (Public IO & VK Binding) (`AirPhase01`)

Proves exact forward-elimination Hoare specifications for:
- `phase0_spec` (`emitPhase0`, 41 instructions): initializes `b2NextH := sp.b2StartH`, loads all
  `360` startup constants from `tape.dagRegs[DagReg.constBase + 0..359]` into `mem[1..360]`,
  synthesizes `constExtX = X` and `constExtX2 = X^2`, builds the 4 byte-indexed coset-point
  lookup tables `BITREV_T0..T3`, and preserves `constZero = 0` and `NodesCleared sp.L` (`mem[a] = 0`
  for all `a ≥ 1804`).
- `phase1_spec` (`emitPhase1`, `32 + sp.off` instructions): reads `pubInnerVk`, `pubClaimDig`,
  `pubHop3Vk`, and (when bridged) `pubHop4aVk` from `hop4PubIoMapOpt`, pushes `innerVk`/`claim`
  (and `hop3Vk` when bridged) to `tape.dagRegs` (`DagHasDigestLimbs`), hashes
  `vkPrefixBytesFor sp.p sp.isBridged ++ innerVk.toBytes (++ hop3Vk.toBytes)` under
  `blake2bDomainOfId 0` (`.whirTranscriptInit`), and asserts equality with `pubHop3Vk` (direct)
  or `pubHop4aVk` (bridged) — discharging the `hop3VkDigest64` / `hop4aVkDigest64` VK bindings!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Persistent Memory Invariants (`StartupConstsMem`, `BitrevTablesMem`, `NodesCleared`, `PubDigestsMem`) -/

/-- All read-only startup constants (`constZero = 0`, `constExtX = X`, `constExtX2 = X^2`, and
the `360` DAG-authenticated constants at `mem[1..360]`) hold in RAM. -/
def StartupConstsMem (mem : Nat → GoldilocksExt5) (p : WhirParams) (isBridged : Bool) : Prop :=
  mem H4MemLayout.constZero = GoldilocksExt5.zero ∧
  mem H4MemLayout.constExtX = constExtXVal ∧
  mem H4MemLayout.constExtX2 = constExtX2Val ∧
  ∀ k < H4MemLayout.nStartupConsts,
    mem (H4MemLayout.initConstBase + k) =
      GoldilocksExt5.embed (startupConstAt p isBridged (H4MemLayout.initConstBase + k))

theorem startupConstsMem_preserved {m1 m2 : Nat → GoldilocksExt5} {p : WhirParams}
    {isBridged : Bool} (h : StartupConstsMem m1 p isBridged)
    (hkept : MemKept m1 m2 (fun a => a < H4MemLayout.raL0)) :
    StartupConstsMem m2 p isBridged := by
  refine ⟨by rw [hkept _ (by decide)]; exact h.1,
    by rw [hkept _ (by decide)]; exact h.2.1,
    by rw [hkept _ (by decide)]; exact h.2.2.1, fun k hk => ?_⟩
  rw [hkept _ (by unfold H4MemLayout.initConstBase H4MemLayout.nStartupConsts H4MemLayout.raL0 at *; omega)]
  exact h.2.2.2 k hk

theorem startupConstsMem_at {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) {addr : Nat}
    (hlo : H4MemLayout.initConstBase ≤ addr) (hhi : addr < H4MemLayout.initConstEnd) :
    mem addr = GoldilocksExt5.embed (startupConstAt p isBridged addr) := by
  have h1 := h.2.2.2 (addr - H4MemLayout.initConstBase)
    (by unfold H4MemLayout.initConstBase H4MemLayout.initConstEnd H4MemLayout.nStartupConsts at *; omega)
  rwa [show H4MemLayout.initConstBase + (addr - H4MemLayout.initConstBase) = addr by omega] at h1

theorem startupConstsMem_constOne {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) :
    mem H4MemLayout.constOne = GoldilocksExt5.embed Goldilocks.one := by
  simpa [startupConstAt, H4MemLayout.constOne, Nat.reduceBEq] using
    startupConstsMem_at h (addr := H4MemLayout.constOne) (by decide) (by decide)

theorem startupConstsMem_constInv2 {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) :
    mem H4MemLayout.constInv2 = GoldilocksExt5.embed invTwoBase := by
  simpa [startupConstAt, H4MemLayout.constOne, H4MemLayout.constInv2, Nat.reduceBEq] using
    startupConstsMem_at h (addr := H4MemLayout.constInv2) (by decide) (by decide)

theorem startupConstsMem_constGen7 {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) :
    mem H4MemLayout.constGen7 = GoldilocksExt5.embed Goldilocks.generator := by
  simpa [startupConstAt, H4MemLayout.constOne, H4MemLayout.constInv2, H4MemLayout.constGen7, Nat.reduceBEq] using
    startupConstsMem_at h (addr := H4MemLayout.constGen7) (by decide) (by decide)

theorem startupConstsMem_const2_32 {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) :
    mem H4MemLayout.const2_32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32)) := by
  simpa [startupConstAt, H4MemLayout.constOne, H4MemLayout.constInv2, H4MemLayout.constGen7,
    H4MemLayout.const2_32, Nat.reduceBEq] using
    startupConstsMem_at h (addr := H4MemLayout.const2_32) (by decide) (by decide)

theorem startupConstsMem_omBits29 {mem : Nat → GoldilocksExt5} {p : WhirParams} {isBridged : Bool}
    (h : StartupConstsMem mem p isBridged) {b : Nat} (hb : b < 29) :
    mem (H4MemLayout.omBits29 + b) =
      GoldilocksExt5.embed (powBase (Goldilocks.twoAdicGenerator (29 + p.foldingFactor)) (2 ^ (28 - b))) := by
  have h1 := startupConstsMem_at h (addr := H4MemLayout.omBits29 + b)
    (by unfold H4MemLayout.initConstBase H4MemLayout.omBits29; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.omBits29; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.omBits29 + b == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.omBits29 H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.omBits29 + b == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.omBits29 H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.omBits29 + b == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.omBits29 H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.omBits29 + b == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.omBits29 H4MemLayout.const2_32; omega
  have hge1 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.gkrLTbl) := by
    unfold H4MemLayout.omBits29 H4MemLayout.gkrLTbl; omega
  have hge2 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.gkrStepTbl) := by
    unfold H4MemLayout.omBits29 H4MemLayout.gkrStepTbl; omega
  have hge3 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.rQ) := by
    unfold H4MemLayout.omBits29 H4MemLayout.rQ; omega
  have hge4 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.rLl) := by
    unfold H4MemLayout.omBits29 H4MemLayout.rLl; omega
  have hge5 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.rTwoLl) := by
    unfold H4MemLayout.omBits29 H4MemLayout.rTwoLl; omega
  have hge6 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.rRemBits) := by
    unfold H4MemLayout.omBits29 H4MemLayout.rRemBits; omega
  have hge7 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.rFs) := by
    unfold H4MemLayout.omBits29 H4MemLayout.rFs; omega
  have hge8 : ¬(H4MemLayout.omBits29 + b < H4MemLayout.omBits29) := by omega
  have hin : H4MemLayout.omBits29 ≤ H4MemLayout.omBits29 + b ∧
      H4MemLayout.omBits29 + b < H4MemLayout.vkPrefixBytes := by
    unfold H4MemLayout.omBits29 H4MemLayout.vkPrefixBytes; omega
  simp only [hne1, hne2, hne3, hne4, hge1, hge2, hge3, hge4, hge5, hge6, hge7, hge8,
    hin.1, hin.2, decide_true, decide_false, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]

theorem startupConstsMem_vkPrefixBytes {mem : Nat → GoldilocksExt5} {p : WhirParams}
    {isBridged : Bool} (h : StartupConstsMem mem p isBridged)
    (hlen : (vkPrefixBytesFor p isBridged).size ≤ 160) :
    MemHasByteSlice mem H4MemLayout.vkPrefixBytes (vkPrefixBytesFor p isBridged) := by
  intro i hi
  have h1 := startupConstsMem_at h (addr := H4MemLayout.vkPrefixBytes + i)
    (by unfold H4MemLayout.initConstBase H4MemLayout.vkPrefixBytes; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.vkPrefixBytes; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.vkPrefixBytes + i == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.vkPrefixBytes H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.vkPrefixBytes + i == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.vkPrefixBytes H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.vkPrefixBytes + i == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.vkPrefixBytes H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.vkPrefixBytes + i == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.vkPrefixBytes H4MemLayout.const2_32; omega
  have hge1 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.gkrLTbl) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.gkrLTbl; omega
  have hge2 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.gkrStepTbl) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.gkrStepTbl; omega
  have hge3 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.rQ) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.rQ; omega
  have hge4 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.rLl) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.rLl; omega
  have hge5 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.rTwoLl) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.rTwoLl; omega
  have hge6 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.rRemBits) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.rRemBits; omega
  have hge7 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.rFs) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.rFs; omega
  have hge8 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.omBits29) := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.omBits29; omega
  have hge9 : ¬(H4MemLayout.vkPrefixBytes + i < H4MemLayout.vkPrefixBytes) := by omega
  have hin : H4MemLayout.vkPrefixBytes ≤ H4MemLayout.vkPrefixBytes + i ∧
      H4MemLayout.vkPrefixBytes + i < H4MemLayout.airSeedU32 := by
    unfold H4MemLayout.vkPrefixBytes H4MemLayout.airSeedU32; omega
  simp only [hne1, hne2, hne3, hne4, hge1, hge2, hge3, hge4, hge5, hge6, hge7, hge8, hge9,
    hin.1, hin.2, decide_true, decide_false, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, hi]

theorem startupConstsMem_airSeedU32 {mem : Nat → GoldilocksExt5} {p : WhirParams}
    {isBridged : Bool} (h : StartupConstsMem mem p isBridged)
    (h4 : (airSeedPrefixBytesFor p isBridged).size % 4 = 0)
    (hlen : (airSeedPrefixBytesFor p isBridged).size ≤ 168) :
    MemHasU32Bytes mem H4MemLayout.airSeedU32 (airSeedPrefixBytesFor p isBridged) := by
  refine ⟨h4, fun i hi => ?_⟩
  have hi42 : i < 42 := by omega
  have h1 := startupConstsMem_at h (addr := H4MemLayout.airSeedU32 + i)
    (by unfold H4MemLayout.initConstBase H4MemLayout.airSeedU32; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.airSeedU32; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.airSeedU32 + i == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.airSeedU32 H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.airSeedU32 + i == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.airSeedU32 H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.airSeedU32 + i == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.airSeedU32 H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.airSeedU32 + i == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.airSeedU32 H4MemLayout.const2_32; omega
  have hge1 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.gkrLTbl) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.gkrLTbl; omega
  have hge2 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.gkrStepTbl) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.gkrStepTbl; omega
  have hge3 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.rQ) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.rQ; omega
  have hge4 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.rLl) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.rLl; omega
  have hge5 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.rTwoLl) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.rTwoLl; omega
  have hge6 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.rRemBits) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.rRemBits; omega
  have hge7 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.rFs) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.rFs; omega
  have hge8 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.omBits29) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.omBits29; omega
  have hge9 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.vkPrefixBytes) := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.vkPrefixBytes; omega
  have hge10 : ¬(H4MemLayout.airSeedU32 + i < H4MemLayout.airSeedU32) := by omega
  have hin : H4MemLayout.airSeedU32 ≤ H4MemLayout.airSeedU32 + i ∧
      H4MemLayout.airSeedU32 + i < H4MemLayout.whirSeedU32 := by
    unfold H4MemLayout.airSeedU32 H4MemLayout.whirSeedU32; omega
  have h4i : 4 * i + 4 ≤ (airSeedPrefixBytesFor p isBridged).size := by omega
  simp only [hne1, hne2, hne3, hne4, hge1, hge2, hge3, hge4, hge5, hge6, hge7, hge8, hge9, hge10,
    hin.1, hin.2, decide_true, decide_false, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, h4i]

theorem startupConstsMem_whirSeedU32 {mem : Nat → GoldilocksExt5} {p : WhirParams}
    {isBridged : Bool} (h : StartupConstsMem mem p isBridged)
    (h4 : p.encodeSeedHeader.size % 4 = 0)
    (hlen : p.encodeSeedHeader.size ≤ 152) :
    MemHasU32Bytes mem H4MemLayout.whirSeedU32 p.encodeSeedHeader := by
  refine ⟨h4, fun i hi => ?_⟩
  have hi38 : i < 38 := by omega
  have h1 := startupConstsMem_at h (addr := H4MemLayout.whirSeedU32 + i)
    (by unfold H4MemLayout.initConstBase H4MemLayout.whirSeedU32; omega)
    (by unfold H4MemLayout.initConstEnd H4MemLayout.whirSeedU32; omega)
  rw [h1]; apply congrArg GoldilocksExt5.embed
  unfold startupConstAt; dsimp only
  have hne1 : (H4MemLayout.whirSeedU32 + i == H4MemLayout.constOne) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.whirSeedU32 H4MemLayout.constOne; omega
  have hne2 : (H4MemLayout.whirSeedU32 + i == H4MemLayout.constInv2) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.whirSeedU32 H4MemLayout.constInv2; omega
  have hne3 : (H4MemLayout.whirSeedU32 + i == H4MemLayout.constGen7) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.whirSeedU32 H4MemLayout.constGen7; omega
  have hne4 : (H4MemLayout.whirSeedU32 + i == H4MemLayout.const2_32) = false := by
    apply beq_false_of_ne; unfold H4MemLayout.whirSeedU32 H4MemLayout.const2_32; omega
  have hge1 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.gkrLTbl) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.gkrLTbl; omega
  have hge2 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.gkrStepTbl) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.gkrStepTbl; omega
  have hge3 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.rQ) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.rQ; omega
  have hge4 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.rLl) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.rLl; omega
  have hge5 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.rTwoLl) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.rTwoLl; omega
  have hge6 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.rRemBits) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.rRemBits; omega
  have hge7 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.rFs) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.rFs; omega
  have hge8 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.omBits29) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.omBits29; omega
  have hge9 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.vkPrefixBytes) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.vkPrefixBytes; omega
  have hge10 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.airSeedU32) := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.airSeedU32; omega
  have hge11 : ¬(H4MemLayout.whirSeedU32 + i < H4MemLayout.whirSeedU32) := by omega
  have hin : H4MemLayout.whirSeedU32 ≤ H4MemLayout.whirSeedU32 + i ∧
      H4MemLayout.whirSeedU32 + i < H4MemLayout.initConstEnd := by
    unfold H4MemLayout.whirSeedU32 H4MemLayout.initConstEnd; omega
  have h4i : 4 * i + 4 ≤ p.encodeSeedHeader.size := by omega
  simp only [hne1, hne2, hne3, hne4, hge1, hge2, hge3, hge4, hge5, hge6, hge7, hge8, hge9, hge10,
    hge11, hin.1, hin.2, decide_true, decide_false, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, h4i]

/-- The 4 byte-indexed coset-point lookup tables `BITREV_T0..T3` populated in Phase 0. -/
def BitrevTablesMem (mem : Nat → GoldilocksExt5) (k : Nat) : Prop :=
  let om := fun b => powBase (Goldilocks.twoAdicGenerator (29 + k)) (2 ^ (28 - b))
  (∀ i < 256, mem (H4MemLayout.bitrevT0 + i) =
    GoldilocksExt5.embed (Goldilocks.generator.mul (prodBits om 8 i))) ∧
  (∀ i < 256, mem (H4MemLayout.bitrevT1 + i) =
    GoldilocksExt5.embed (prodBits (fun b => om (8 + b)) 8 i)) ∧
  (∀ i < 256, mem (H4MemLayout.bitrevT2 + i) =
    GoldilocksExt5.embed (prodBits (fun b => om (16 + b)) 8 i)) ∧
  (∀ i < 32, mem (H4MemLayout.bitrevT3 + i) =
    GoldilocksExt5.embed (prodBits (fun b => om (24 + b)) 5 i))

theorem bitrevTablesMem_preserved {m1 m2 : Nat → GoldilocksExt5} {k : Nat}
    (h : BitrevTablesMem m1 k)
    (hkept : MemKept m1 m2 (fun a => H4MemLayout.bitrevT0 ≤ a ∧ a < H4MemLayout.bitrevT3 + 32)) :
    BitrevTablesMem m2 k := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hkept _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT3; omega)]; exact h.1 i hi
  · rw [hkept _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT1 H4MemLayout.bitrevT3; omega)]; exact h.2.1 i hi
  · rw [hkept _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT2 H4MemLayout.bitrevT3; omega)]; exact h.2.2.1 i hi
  · rw [hkept _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT3; omega)]; exact h.2.2.2 i hi

/-- Lower bound `3468 ≤ L.nodes` for every `H4MemLayout`. -/
theorem nodes_ge_3468 (L : H4MemLayout) : 3468 ≤ L.nodes := by
  unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag
    H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual
    H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff
    H4MemLayout.maxGlued H4MemLayout.maxResidual
  omega

/-- All `4096` slots of `L.nodes` have `c0 = 0` (pre- and post-condition of `sub_verifyMdag_spec`). -/
def NodesCleared (L : H4MemLayout) (mem : Nat → GoldilocksExt5) : Prop :=
  ∀ u < 4096, (mem (L.nodes + u)).c0 = Goldilocks.zero

theorem nodesCleared_preserved {L : H4MemLayout} {m1 m2 : Nat → GoldilocksExt5}
    (h : NodesCleared L m1)
    (hkept : MemKept m1 m2 (fun a => L.nodes ≤ a ∧ a < L.nodes + 4096)) :
    NodesCleared L m2 := fun u hu => by
  rw [hkept _ ⟨by omega, by omega⟩]; exact h u hu

/-- All public-IO `Digest64` values unpacked in `u32`-limb form at `pubInnerVk .. pubHop4aVk`. -/
def PubDigestsMem (mem : Nat → GoldilocksExt5)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64) : Prop :=
  MemHasDigestU32 mem H4MemLayout.pubInnerVk innerVk ∧
  MemHasDigestU32 mem H4MemLayout.pubClaimDig claim ∧
  MemHasDigestU32 mem H4MemLayout.pubHop3Vk hop3Vk ∧
  match hop4aVk? with
  | none => True
  | some h4a => MemHasDigestU32 mem H4MemLayout.pubHop4aVk h4a

theorem pubDigestsMem_preserved {m1 m2 : Nat → GoldilocksExt5}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (h : PubDigestsMem m1 innerVk claim hop3Vk hop4aVk?)
    (hkept : MemKept m1 m2 (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16)) :
    PubDigestsMem m2 innerVk claim hop3Vk hop4aVk? := by
  refine ⟨fun i hi => by
      rw [hkept _ (by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop4aVk; omega)]; exact h.1 i hi,
    fun i hi => by
      rw [hkept _ (by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig H4MemLayout.pubHop4aVk; omega)]; exact h.2.1 i hi,
    fun i hi => by
      rw [hkept _ (by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop3Vk H4MemLayout.pubHop4aVk; omega)]; exact h.2.2.1 i hi,
    ?_⟩
  cases hop4aVk? with
  | none => trivial
  | some h4a =>
    intro i hi
    rw [hkept _ (by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop4aVk; omega)]
    exact h.2.2.2 i hi

theorem pushDigest64_empty_eq_toBytes (d : Digest64) :
    pushDigest64 ByteArray.empty d = d.toBytes := by
  rw [pushDigest64_eq_pushWords64]
  unfold Digest64.toBytes pushWords64
  rfl

theorem vkPrefixBytesFor_size (sp : ScheduleParams) :
    (vkPrefixBytesFor sp.p sp.isBridged).size = sp.vkPrefixLen := by
  unfold vkPrefixBytesFor ScheduleParams.vkPrefixLen ScheduleParams.seedHdrLen
  cases sp.isBridged
  · simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size_append]
    have h18 : "ix/whir/hop3vk/v2\x00".toUTF8.size = 18 := by decide
    omega
  · simp only [↓reduceIte, ByteArray.size_append]
    have h19 : "ix/whir/hop4avk/v2\x00".toUTF8.size = 19 := by decide
    omega

theorem hop4PubIoMapOpt_lookup (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64) :
    (∀ k < 4, hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? (0 + k) = some (digest64PairLimbs innerVk k)) ∧
    (∀ k < 4, hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? (4 + k) = some (digest64PairLimbs claim k)) ∧
    (∀ k < 4, hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? (8 + k) = some (digest64PairLimbs hop3Vk k)) ∧
    (∀ h4a, hop4aVk? = some h4a →
      ∀ k < 4, hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? (12 + k) = some (digest64PairLimbs h4a k)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun h4a hh k hk => ?_⟩
  · unfold hop4PubIoMapOpt; simp [hk]
  · unfold hop4PubIoMapOpt
    have h1 : ¬(4 + k < 4) := by omega
    have h2 : 4 + k < 8 := by omega
    simp [h1, h2]
  · unfold hop4PubIoMapOpt
    have h1 : ¬(8 + k < 4) := by omega
    have h2 : ¬(8 + k < 8) := by omega
    have h3 : 8 + k < 12 := by omega
    simp [h1, h2, h3]
  · unfold hop4PubIoMapOpt
    have h1 : ¬(12 + k < 4) := by omega
    have h2 : ¬(12 + k < 8) := by omega
    have h3 : ¬(12 + k < 12) := by omega
    have h4 : 12 + k < 16 := by omega
    simp [h1, h2, h3, h4, hh]

/-! ## 2. `phase0_spec` (`emitPhase0`, 41 instructions) -/

section Phases01

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- **Phase 0 (`emitPhase0`) Specification:**
From `FsmState.init` (`st = 0, step = 0, mem = 0`), produces `B2NextHOk`, `StartupConstsMem`,
`BitrevTablesMem`, and `NodesCleared sp.L` (in fact `mem[a] = 0` for all `a ≥ 1804`) at `pcs.phase1`! -/
theorem phase0_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    (hs : ScheduleSlices table sp pcs)
    (hp0 : pcs.phase0 = 0)
    (hp1 : pcs.phase1 = 41)
    (hb2Start : sp.b2StartH + 26 * 2 ^ 24 < 2 ^ 60)
    (hconsts : ∀ k < H4MemLayout.nStartupConsts,
      tape.dagRegs (DagReg.constBase + k) =
        GoldilocksExt5.embed (startupConstAt sp.p sp.isBridged (H4MemLayout.initConstBase + k)))
    (hpcsB : pcs.buildBitrev + 39 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel FsmState.init = some true) :
    ∃ f' s', f' < fuel ∧ 0 < s'.step ∧ s'.st = pcs.phase1 ∧
      B2NextHOk s' ∧
      StartupConstsMem s'.mem sp.p sp.isBridged ∧
      BitrevTablesMem s'.mem sp.p.foldingFactor ∧
      NodesCleared sp.L s'.mem ∧
      (∀ a, a ≥ 1804 → s'.mem a = GoldilocksExt5.zero) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hS := hs.hPhase0; unfold emitPhase0 at hS
  obtain ⟨hS, ht3⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, ht2⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨ht0, ht1⟩ := phaseSlice_seqEmit_split hS
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at ht1 ht2 ht3
  -- `0..2`: `b2NextH := sp.b2StartH; a0 := 0; j := 0`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by change table[0]? = _; rw [← hp0]; ps_at ht0, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  dsimp only [FsmState.init] at hr1
  obtain ⟨f2, hf2, hr2⟩ := elim_setA0 (by ps_at ht0, 1) hr1
  dsimp only at hr2
  obtain ⟨f3, hf3, hr3⟩ := elim_movJ (by ps_at ht0, 2) hr2
  dsimp only at hr3
  -- `3..7`: `init_c_loop` popping all `360` startup constants into `mem[1..360]`
  have hloop : ∀ (rem : Nat) (hremPos : 0 < rem) (hrem : rem ≤ H4MemLayout.nStartupConsts) {fL : Nat} {sL : FsmState},
      sL.st = pcs.phase0 + 3 →
      0 < sL.step →
      sL.a0 = Goldilocks.ofNat (H4MemLayout.nStartupConsts - rem) →
      sL.j = Goldilocks.ofNat (H4MemLayout.nStartupConsts - rem) →
      (∀ k < H4MemLayout.nStartupConsts - rem,
        sL.mem (H4MemLayout.initConstBase + k) =
          GoldilocksExt5.embed (startupConstAt sp.p sp.isBridged (H4MemLayout.initConstBase + k))) →
      (∀ a, ¬(H4MemLayout.initConstBase ≤ a ∧ a < H4MemLayout.initConstBase + (H4MemLayout.nStartupConsts - rem)) →
        a ≠ H4MemLayout.b2NextH → sL.mem a = GoldilocksExt5.zero) →
      (sL.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat sp.b2StartH →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ f8 s8, f8 < fL ∧ 0 < s8.step ∧ s8.st = pcs.phase0 + 8 ∧
        (∀ k < H4MemLayout.nStartupConsts,
          s8.mem (H4MemLayout.initConstBase + k) =
            GoldilocksExt5.embed (startupConstAt sp.p sp.isBridged (H4MemLayout.initConstBase + k))) ∧
        (∀ a, ¬(H4MemLayout.initConstBase ≤ a ∧ a < H4MemLayout.initConstEnd) →
          a ≠ H4MemLayout.b2NextH → s8.mem a = GoldilocksExt5.zero) ∧
        (s8.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat sp.b2StartH ∧
        runWhirVerFsmFuel table pubIo memSize tape f8 s8 = some true := by
    intro rem
    induction rem with
    | zero =>
      intro hpos _ _ _ _ _ _ _ _ _ _ _
      omega
    | succ r ih =>
      intro _ hrle fL sL hstL hstepL ha0L hjL hmcL hmzL hb2L hrL
      set idx : Nat := H4MemLayout.nStartupConsts - (r + 1)
      have hidx_lt : idx < H4MemLayout.nStartupConsts := by
        dsimp only [idx, H4MemLayout.nStartupConsts] at *; omega
      have hj_nat : sL.j.toNat = idx := by
        rw [hjL, gl_toNat_ofNat_lt (by dsimp only [idx, H4MemLayout.nStartupConsts] at *; unfold Goldilocks.order; omega)]
      have ha0_nat : sL.a0.toNat = idx := by
        rw [ha0L, gl_toNat_ofNat_lt (by dsimp only [idx, H4MemLayout.nStartupConsts] at *; unfold Goldilocks.order; omega)]
      obtain ⟨fa, hfa, hra⟩ := elim_dagPop (by rw [hstL]; ps_at ht0, 3)
        (by rw [hj_nat]; unfold DagReg.constBase H4MemLayout.nStartupConsts Goldilocks.order at *; omega) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_storeE_idx (by ps_at ht0, 4)
        (by dsimp only; rw [ha0_nat]; unfold H4MemLayout.initConstBase H4MemLayout.nStartupConsts Goldilocks.order at *; omega) hra
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_addA0 (by ps_at ht0, 5) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_movJ (by ps_at ht0, 6) hrc
      dsimp only at hrd
      have ha0_nxt : sL.a0.add (Goldilocks.ofNat 1) = Goldilocks.ofNat (idx + 1) := by
        rw [ha0L, gl_ofNat_add]
      have hmem_c : ∀ k < idx + 1,
          memWrite sL.mem (H4MemLayout.initConstBase + sL.a0.toNat) (tape.dagRegs (DagReg.constBase + sL.j.toNat))
            (H4MemLayout.initConstBase + k) =
          GoldilocksExt5.embed (startupConstAt sp.p sp.isBridged (H4MemLayout.initConstBase + k)) := by
        intro k hk
        rw [ha0_nat, hj_nat]
        by_cases hkeq : k = idx
        · rw [hkeq, mw_eq]; exact hconsts idx hidx_lt
        · rw [mw_ne (by omega)]; exact hmcL k (by omega)
      have hmem_z : ∀ a, ¬(H4MemLayout.initConstBase ≤ a ∧ a < H4MemLayout.initConstBase + (idx + 1)) →
          a ≠ H4MemLayout.b2NextH →
          memWrite sL.mem (H4MemLayout.initConstBase + sL.a0.toNat) (tape.dagRegs (DagReg.constBase + sL.j.toNat)) a =
          GoldilocksExt5.zero := by
        intro a ha hb
        rw [ha0_nat, mw_ne (by omega)]; exact hmzL a (by omega) hb
      have hmem_b2 : (memWrite sL.mem (H4MemLayout.initConstBase + sL.a0.toNat)
          (tape.dagRegs (DagReg.constBase + sL.j.toNat)) H4MemLayout.b2NextH).c0 =
          Goldilocks.ofNat sp.b2StartH := by
        rw [ha0_nat, mw_ne (by unfold H4MemLayout.initConstBase H4MemLayout.nStartupConsts H4MemLayout.b2NextH at *; omega)]
        exact hb2L
      cases r with
      | zero =>
        have hidxEnd : idx + 1 = H4MemLayout.nStartupConsts := by rfl
        obtain ⟨fe, hfe, hre⟩ := elim_brEq_taken (by ps_at ht0, 7) (by omega)
          (by dsimp only; rw [ha0_nxt, hidxEnd]) hrd
        refine ⟨fe, _, by omega, by dsimp only; omega, rfl, ?_, ?_, hmem_b2, hre⟩
        · intro k hk; exact hmem_c k (by omega)
        · intro a ha hb
          exact hmem_z a (by unfold H4MemLayout.initConstBase H4MemLayout.initConstEnd H4MemLayout.nStartupConsts at *; omega) hb
      | succ r' =>
        have hidxStep : idx + 1 = H4MemLayout.nStartupConsts - (r' + 1) := by
          dsimp only [idx, H4MemLayout.nStartupConsts] at *; omega
        have hidxNe : idx + 1 ≠ H4MemLayout.nStartupConsts := by
          dsimp only [idx, H4MemLayout.nStartupConsts] at *; omega
        obtain ⟨fe, hfe, hre⟩ := elim_brEq_notTaken (by ps_at ht0, 7) (by omega)
          (by dsimp only; rw [ha0_nxt]
              exact gl_ofNat_ne_of_ne (by unfold H4MemLayout.nStartupConsts Goldilocks.order at *; omega)
                (by decide) hidxNe) hrd
        obtain ⟨f8, s8, hf8, hstep8, hst8, hmc8, hmz8, hb2_8, hr8⟩ :=
          ih (by omega) (by omega) rfl (by dsimp only; omega)
            (by dsimp only; rw [ha0_nxt, hidxStep])
            (by dsimp only; rw [ha0_nxt, hidxStep])
            (fun k hk => hmem_c k (by omega))
            (fun a ha hb => hmem_z a (by omega) hb)
            hmem_b2 hre
        exact ⟨f8, s8, by omega, hstep8, hst8, hmc8, hmz8, hb2_8, hr8⟩
  obtain ⟨f8, s8, hf8, hstep8, hst8, hmc8, hmz8, hb2_8, hr8⟩ :=
    hloop H4MemLayout.nStartupConsts (by decide) (le_refl _) rfl (by dsimp only; omega)
      (by rw [Nat.sub_self]) (by rw [Nat.sub_self]) (fun k hk => by omega)
      (fun a _ hb => by dsimp only; rw [mw_ne hb])
      (by dsimp only; rw [mw_eq]; rfl) hr3
  -- `8..16`: build `constExtX2 = X^2` and `constExtX = X`
  obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_abs (by rw [hst8]; ps_at ht0, 8) (gl_lt_order_of_le_65536 (by decide)) hr8
  obtain ⟨f10, hf10, hr10⟩ := elim_setA0 (by ps_at ht0, 9) hr9
  dsimp only at hr10
  obtain ⟨f11, hf11, hr11⟩ := elim_eRotate (by ps_at ht0, 10) hr10
  dsimp only at hr11
  obtain ⟨f12, hf12, hr12⟩ := elim_setA0 (by ps_at ht0, 11) hr11
  dsimp only at hr12
  obtain ⟨f13, hf13, hr13⟩ := elim_eRotate (by ps_at ht0, 12) hr12
  dsimp only at hr13
  obtain ⟨f14, hf14, hr14⟩ := elim_eRotate (by ps_at ht0, 13) hr13
  dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at ht0, 14) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨f16, hf16, hr16⟩ := elim_eRotate (by ps_at ht0, 15) hr15
  dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_storeE_abs (by ps_at ht0, 16) (gl_lt_order_of_le_65536 (by decide)) hr16
  dsimp only at hr17
  have hz8 : s8.mem H4MemLayout.constZero = GoldilocksExt5.zero := hmz8 _ (by decide) (by decide)
  rw [hz8] at hr17
  dsimp only [GoldilocksExt5.zero] at hr17
  -- Now `s17.mem constExtX2 = constExtX2Val` and `s17.mem constExtX = constExtXVal`!
  -- `17..22`: seed `bitrevT0 := constGen7`, call `buildBitrev bitrevT0 omBits29 8`
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by ps_at ht0, 17) (gl_lt_order_of_le_65536 (by decide)) hr17
  dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_storeE_abs (by ps_at ht0, 18) (gl_lt_order_of_le_65536 (by decide)) hr18
  dsimp only at hr19
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeImm_abs (by ps_at ht0, 19) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_storeImm_abs (by ps_at ht0, 20) (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at ht0, 21) (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_storeImm_abs (by ps_at ht0, 22) (gl_lt_order_of_le_65536 (by decide)) hr22
  dsimp only at hr23
  let m17 := memWrite (memWrite s8.mem H4MemLayout.constExtX2 constExtX2Val) H4MemLayout.constExtX constExtXVal
  have hsc17 : StartupConstsMem m17 sp.p sp.isBridged :=
    ⟨by dsimp only [m17]; rw [mw_ne (by decide), mw_ne (by decide), hz8],
     by dsimp only [m17]; rw [mw_eq],
     by dsimp only [m17]; rw [mw_ne (by decide), mw_eq],
     fun k hk => by
       dsimp only [m17]
       rw [mw_ne (by unfold H4MemLayout.initConstBase H4MemLayout.nStartupConsts H4MemLayout.constExtX at *; omega),
           mw_ne (by unfold H4MemLayout.initConstBase H4MemLayout.nStartupConsts H4MemLayout.constExtX2 at *; omega)]
       exact hmc8 k hk⟩
  let om : Nat → Goldilocks :=
    fun b => powBase (Goldilocks.twoAdicGenerator (29 + sp.p.foldingFactor)) (2 ^ (28 - b))
  have hsc23 : StartupConstsMem
      (memWrite (memWrite (memWrite (memWrite (memWrite m17
        H4MemLayout.bitrevT0 (m17 H4MemLayout.constGen7))
        H4MemLayout.arg0 (GoldilocksExt5.embed (Goldilocks.ofNat H4MemLayout.bitrevT0)))
        H4MemLayout.arg1 (GoldilocksExt5.embed (Goldilocks.ofNat H4MemLayout.omBits29)))
        H4MemLayout.arg2 (GoldilocksExt5.embed (Goldilocks.ofNat 8)))
        H4MemLayout.raL0 (GoldilocksExt5.embed (Goldilocks.ofNat (pcs.phase0 + (22 + 1)))))
      sp.p sp.isBridged :=
    startupConstsMem_preserved hsc17 (fun a ha => by
      rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.arg2 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.arg1 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.arg0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)])
  obtain ⟨fT0, sT0, hfT0, hstepT0, hstT0, hbt0, hkeptT0, hrT0⟩ :=
    sub_buildBitrev_spec (tbl := H4MemLayout.bitrevT0) (omBase := H4MemLayout.omBits29)
      (nbits := 8) (seed := Goldilocks.generator) (om := om) hs.hBuildBitrev rfl
      (by dsimp only; exact hsc23.1)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq])
      (by decide) (by decide) (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
          exact startupConstsMem_constGen7 hsc17)
      (fun b hb => by dsimp only; exact startupConstsMem_omBits29 hsc23 (by omega))
      (fun b hb => ⟨by unfold H4MemLayout.omBits29 H4MemLayout.subI0; omega,
        by unfold H4MemLayout.omBits29 H4MemLayout.subI1; omega⟩)
      (fun k hk => ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.constZero; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1; omega,
        fun b hb => by unfold H4MemLayout.bitrevT0 H4MemLayout.omBits29; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsB hr23
  -- Shared 6-instruction table helper for `bitrevT1`, `bitrevT2`, `bitrevT3`:
  have htblStep : ∀ {bPc tbl omOff nbits f0 : Nat} {s0 : FsmState}
      (hslice : PhaseSlice table bPc (seqEmit bPc
        [ iLoadE H4MemLayout.constOne, iStoreE tbl,
          iStoreImm H4MemLayout.arg0 tbl, iStoreImm H4MemLayout.arg1 (H4MemLayout.omBits29 + omOff),
          iStoreImm H4MemLayout.arg2 nbits, iCall H4MemLayout.raL0 pcs.buildBitrev ])),
      s0.st = bPc →
      bPc + 6 < Goldilocks.order →
      StartupConstsMem s0.mem sp.p sp.isBridged →
      nbits ≤ 8 → omOff + nbits ≤ 29 →
      H4MemLayout.bitrevT0 ≤ tbl → tbl + 2 ^ nbits ≤ 1804 →
      runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true →
      ∃ f1 s1, f1 < f0 ∧ s0.step < s1.step ∧ s1.st = bPc + 6 ∧
        (∀ idx < 2 ^ nbits, s1.mem (tbl + idx) =
          GoldilocksExt5.embed (prodBits (fun b => om (omOff + b)) nbits idx)) ∧
        MemKept s0.mem s1.mem (fun a => a < H4MemLayout.raL0 ∨
          a = H4MemLayout.b2NextH ∨
          (H4MemLayout.bitrevT0 ≤ a ∧ ¬(tbl ≤ a ∧ a < tbl + 2 ^ nbits))) ∧
        runWhirVerFsmFuel table pubIo memSize tape f1 s1 = some true := by
    intro bPc tbl omOff nbits f0 s0 hslice hst0 hbPc hsc0 hnb homOff htblLo htblHi hr0
    obtain ⟨_, fa, hfa, hra⟩ := elim_loadE_abs (by rw [hst0]; ps_at hslice, 0) (gl_lt_order_of_le_65536 (by decide)) hr0
    obtain ⟨_, fb, hfb, hrb⟩ := elim_storeE_abs (by ps_at hslice, 1)
      (gl_lt_order_of_le_65536 (by clear * - htblHi; have : 1 ≤ 2 ^ nbits := Nat.one_le_two_pow; omega)) hra
    dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_storeImm_abs (by ps_at hslice, 2) (gl_lt_order_of_le_65536 (by decide)) hrb
    dsimp only at hrc
    obtain ⟨_, fd, hfd, hrd⟩ := elim_storeImm_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hrc
    dsimp only at hrd
    obtain ⟨_, fe, hfe, hre⟩ := elim_storeImm_abs (by ps_at hslice, 4) (gl_lt_order_of_le_65536 (by decide)) hrd
    dsimp only at hre
    obtain ⟨_, ff, hff, hrf⟩ := elim_storeImm_abs (by ps_at hslice, 5) (gl_lt_order_of_le_65536 (by decide)) hre
    dsimp only at hrf
    have hscF : StartupConstsMem
        (memWrite (memWrite (memWrite (memWrite (memWrite s0.mem
          tbl (s0.mem H4MemLayout.constOne))
          H4MemLayout.arg0 (GoldilocksExt5.embed (Goldilocks.ofNat tbl)))
          H4MemLayout.arg1 (GoldilocksExt5.embed (Goldilocks.ofNat (H4MemLayout.omBits29 + omOff))))
          H4MemLayout.arg2 (GoldilocksExt5.embed (Goldilocks.ofNat nbits)))
          H4MemLayout.raL0 (GoldilocksExt5.embed (Goldilocks.ofNat (bPc + (5 + 1)))))
        sp.p sp.isBridged :=
      startupConstsMem_preserved hsc0 (fun a ha => by
        rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.arg2 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.arg1 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.arg0 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)])
    obtain ⟨f1, s1, hf1, hstep1, hst1, hbt1, hkept1, hr1⟩ :=
      sub_buildBitrev_spec (tbl := tbl) (omBase := H4MemLayout.omBits29 + omOff)
        (nbits := nbits) (seed := Goldilocks.one) (om := fun b => om (omOff + b)) hs.hBuildBitrev rfl
        (by dsimp only; exact hscF.1)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq])
        hnb (by unfold Goldilocks.order; omega) (by unfold H4MemLayout.omBits29 Goldilocks.order; omega)
        (by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega), mw_eq]
            exact startupConstsMem_constOne hsc0)
        (fun b hb => by
          dsimp only
          rw [show H4MemLayout.omBits29 + omOff + b = H4MemLayout.omBits29 + (omOff + b) by omega]
          exact startupConstsMem_omBits29 hscF (by omega))
        (fun b hb => ⟨by unfold H4MemLayout.omBits29 H4MemLayout.subI0; omega,
          by unfold H4MemLayout.omBits29 H4MemLayout.subI1; omega⟩)
        (fun k hk => ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.constZero at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega,
          fun b hb => by unfold H4MemLayout.bitrevT0 H4MemLayout.omBits29 at *; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsB hrf
    refine ⟨f1, s1, by omega, by dsimp only at hstep1; omega, hst1, fun idx hidx => ?_, ?_, hr1⟩
    · rw [hbt1 idx hidx, gl_one_mul]
    · intro a ha
      rcases ha with hlt | hb2 | ⟨hge, hnot⟩
      · rw [hkept1 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
              by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega,
              by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega⟩]
        dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.arg2 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.arg1 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.arg0 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]
      · subst hb2
        rw [hkept1 _ ⟨by decide, by decide, by unfold H4MemLayout.bitrevT0 H4MemLayout.b2NextH at *; omega⟩]
        dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.b2NextH at *; omega)]
      · rw [hkept1 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
              by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega, hnot⟩]
        dsimp only
        rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega),
            mw_ne (by intro heq; subst heq; exact hnot ⟨le_refl _, by have := Nat.two_pow_pos nbits; omega⟩)]
  have hscT0 : StartupConstsMem sT0.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hsc23 (fun a ha => hkeptT0 a
      ⟨by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.bitrevT0 at *; omega⟩)
  obtain ⟨fT1, sT1, hfT1, hstepT1, hstT1, hbt1, hkeptT1, hrT1⟩ :=
    htblStep ht1 (by omega) (by rw [hp0]; decide) hscT0 (by decide) (by decide)
      (by decide) (by decide) hrT0
  have hscT1 : StartupConstsMem sT1.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hscT0 (fun a ha => hkeptT1 a (Or.inl ha))
  obtain ⟨fT2, sT2, hfT2, hstepT2, hstT2, hbt2, hkeptT2, hrT2⟩ :=
    htblStep ht2 (by omega) (by rw [hp0]; decide) hscT1 (by decide) (by decide)
      (by decide) (by decide) hrT1
  have hscT2 : StartupConstsMem sT2.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hscT1 (fun a ha => hkeptT2 a (Or.inl ha))
  obtain ⟨fT3, sT3, hfT3, hstepT3, hstT3, hbt3, hkeptT3, hrT3⟩ :=
    htblStep ht3 (by omega) (by rw [hp0]; decide) hscT2 (by decide) (by decide)
      (by decide) (by decide) hrT2
  have hscT3 : StartupConstsMem sT3.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hscT2 (fun a ha => hkeptT3 a (Or.inl ha))
  have hb2_T3 : (sT3.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat sp.b2StartH := by
    rw [hkeptT3 _ (Or.inr (Or.inl rfl)), hkeptT2 _ (Or.inr (Or.inl rfl)),
      hkeptT1 _ (Or.inr (Or.inl rfl)),
      hkeptT0 _ ⟨by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.bitrevT0; omega⟩]
    dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hb2_8]
  have hge1804 : ∀ a, a ≥ 1804 → sT3.mem a = GoldilocksExt5.zero := by
    intro a ha
    rw [hkeptT3 a (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0; omega, by unfold H4MemLayout.bitrevT3; omega⟩)),
      hkeptT2 a (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0; omega, by unfold H4MemLayout.bitrevT2; omega⟩)),
      hkeptT1 a (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0; omega, by unfold H4MemLayout.bitrevT1; omega⟩)),
      hkeptT0 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI1; omega,
        by unfold H4MemLayout.bitrevT0; omega⟩]
    dsimp only
    rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
      mw_ne (by unfold H4MemLayout.bitrevT0; omega), mw_ne (by unfold H4MemLayout.constExtX; omega),
      mw_ne (by unfold H4MemLayout.constExtX2; omega)]
    exact hmz8 a (by unfold H4MemLayout.initConstBase H4MemLayout.initConstEnd; omega)
      (by unfold H4MemLayout.b2NextH; omega)
  refine ⟨fT3, sT3, by omega, by dsimp only at hstepT0; omega, by omega,
    ⟨sp.b2StartH, hb2_T3, by omega⟩, hscT3,
    ⟨fun i hi => by
        rw [hkeptT3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0; omega,
              by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT3; omega⟩)),
            hkeptT2 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0; omega,
              by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT2; omega⟩)),
            hkeptT1 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0; omega,
              by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT1; omega⟩))]
        exact hbt0 i hi,
     fun i hi => by
        rw [hkeptT3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT1; omega,
              by unfold H4MemLayout.bitrevT1 H4MemLayout.bitrevT3; omega⟩)),
            hkeptT2 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT1; omega,
              by unfold H4MemLayout.bitrevT1 H4MemLayout.bitrevT2; omega⟩))]
        exact hbt1 i hi,
     fun i hi => by
        rw [hkeptT3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.bitrevT2; omega,
              by unfold H4MemLayout.bitrevT2 H4MemLayout.bitrevT3; omega⟩))]
        exact hbt2 i hi,
     hbt3⟩,
    fun u _ => by
      have hnd3468 := nodes_ge_3468 sp.L
      rw [hge1804 (sp.L.nodes + u) (by omega)]; rfl,
    hge1804, hrT3⟩

/-! ## 3. `phase1_spec` (`emitPhase1`, `32 + sp.off` instructions) -/

/-- Helper for a 3-instruction `readPub ioBase dst` block (`storeImm arg0; storeImm arg1; call raL0 readPub16`). -/
private theorem elim_readPubBlock {pcs : SubPc} {bPc ioBase dst fuel : Nat} {d : Digest64} {s : FsmState}
    (hslice : PhaseSlice table bPc (seqEmit bPc
      [ iStoreImm H4MemLayout.arg0 ioBase, iStoreImm H4MemLayout.arg1 dst,
        iCall H4MemLayout.raL0 pcs.readPub16 ]))
    (hread : PhaseSlice table pcs.readPub16 (emitSubReadPub16 pcs))
    (hst : s.st = bPc)
    (hio : ∀ k < 4, pubIo (ioBase + k) = some (digest64PairLimbs d k))
    (hio_lt : ioBase + 4 < Goldilocks.order) (hdst_lt : dst + 16 < Goldilocks.order)
    (hdst_lo : H4MemLayout.pubInnerVk ≤ dst) (hdst_hi : dst + 16 ≤ H4MemLayout.pubHop4aVk + 16)
    (hbPc : bPc + 3 < Goldilocks.order)
    (hpcsR : pcs.readPub16 + 25 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = bPc + 3 ∧
      MemHasDigestU32 s'.mem dst d ∧
      MemKept s.mem s'.mem (fun a => a < H4MemLayout.raL0 ∨ a = H4MemLayout.b2NextH ∨
        (H4MemLayout.pubInnerVk ≤ a ∧ ¬(dst ≤ a ∧ a < dst + 16) ∧
          a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hslice, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hslice, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨f', s', hf', hstep', hst', hdig', hkept', hr'⟩ :=
    sub_readPub16_spec (ioBase := ioBase) (dst := dst) (d := d) hread rfl hio
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      hio_lt hdst_lt
      (fun k hk => ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsR hr3
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', hdig', ?_, hr'⟩
  intro a ha
  rcases ha with hlt | hb2 | ⟨hge, hnot, hi0, hi1, ht0⟩
  · rw [hkept' a ⟨by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.pubInnerVk at *; omega⟩]
    dsimp only
    rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.arg1 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.arg0 H4MemLayout.raL0 at *; omega)]
  · subst hb2
    rw [hkept' _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.pubInnerVk at *; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]
  · rw [hkept' a ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega, hi0, hi1, ht0, hnot⟩]
    dsimp only
    rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]

/-- Helper for the `push_pub_dag_loop` (`7` instructions) pushing `pushCnt ∈ {32, 48}` `u32` limbs
from `pubInnerVk ..` to `tape.dagRegs (DagReg.pubInnerVk + 0..pushCnt-1)`. -/
private theorem elim_pushPubDagLoop {bPush pushCnt fuel : Nat} {s : FsmState}
    (hslice : PhaseSlice table bPush (seqEmit bPush
      [ iSetA0 0, iOp opChMovJ 0 0 0,
        iOp opMLoadE H4MemLayout.pubInnerVk 1 0, iOp opChDagPush DagReg.pubInnerVk 0 1,
        iAddA0 1, iOp opChMovJ 0 0 0,
        iBrEqElse pushCnt (bPush + 7) (bPush + 2) ]))
    (hst : s.st = bPush)
    (hcntPos : 0 < pushCnt) (hcntLe : pushCnt ≤ 48)
    (hbPush : bPush + 8 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    (∀ k < pushCnt, tape.dagRegs (DagReg.pubInnerVk + k) = s.mem (H4MemLayout.pubInnerVk + k)) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = bPush + 7 ∧
      s'.mem = s.mem ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨f1, hf1, hr1⟩ := elim_setA0 (by rw [hst]; ps_at hslice, 0) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movJ (by ps_at hslice, 1) hr1
  dsimp only at hr2
  have hloop : ∀ (rem : Nat) (hremPos : 0 < rem) (hrem : rem ≤ pushCnt) {fL : Nat} {sL : FsmState},
      sL.st = bPush + 2 →
      s.step < sL.step →
      sL.mem = s.mem →
      sL.a0 = Goldilocks.ofNat (pushCnt - rem) →
      sL.j = Goldilocks.ofNat (pushCnt - rem) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      (∀ k, pushCnt - rem ≤ k → k < pushCnt →
        tape.dagRegs (DagReg.pubInnerVk + k) = s.mem (H4MemLayout.pubInnerVk + k)) ∧
      ∃ f' s', f' < fL ∧ s.step < s'.step ∧ s'.st = bPush + 7 ∧ s'.mem = s.mem ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero => intro hpos _ _ _ _ _ _ _ _ _; omega
    | succ r ih =>
      intro _ hrle fL sL hstL hstepL hmL ha0L hjL hrL
      set idx : Nat := pushCnt - (r + 1)
      have ha0_n : sL.a0.toNat = idx := by
        rw [ha0L, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      have hj_n : sL.j.toNat = idx := by
        rw [hjL, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadE_idx (by rw [hstL]; ps_at hslice, 2)
        (by rw [ha0_n]; unfold H4MemLayout.pubInnerVk Goldilocks.order; omega) hrL
      obtain ⟨hdag, fb, hfb, hrb⟩ := elim_dagPush (by ps_at hslice, 3)
        (by dsimp only; rw [hj_n]; unfold DagReg.pubInnerVk Goldilocks.order; omega) hra
      dsimp only at hdag hrb
      rw [hj_n, ha0_n, hmL] at hdag
      obtain ⟨fc, hfc, hrc⟩ := elim_addA0 (by ps_at hslice, 4) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_movJ (by ps_at hslice, 5) hrc
      dsimp only at hrd
      have ha0_nxt : sL.a0.add (Goldilocks.ofNat 1) = Goldilocks.ofNat (idx + 1) := by
        rw [ha0L, gl_ofNat_add]
      cases r with
      | zero =>
        obtain ⟨fe, hfe, hre⟩ := elim_brEq_taken (by ps_at hslice, 6) (by omega)
          (by dsimp only; rw [ha0_nxt]; congr 1; omega) hrd
        refine ⟨fun k hk1 hk2 => ?_, fe, _, by omega, by dsimp only; omega, rfl, (by dsimp only; exact hmL), hre⟩
        have hk : k = idx := by omega
        rwa [hk]
      | succ r' =>
        obtain ⟨fe, hfe, hre⟩ := elim_brEq_notTaken (by ps_at hslice, 6) (by omega)
          (by dsimp only; rw [ha0_nxt]
              exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
                (by unfold Goldilocks.order; omega) (by omega)) hrd
        obtain ⟨hrest, f', s', hf', hstep', hst', hm', hr'⟩ :=
          ih (by omega) (by omega) rfl (by dsimp only; omega) (by dsimp only; exact hmL)
            (by dsimp only; rw [ha0_nxt]; congr 1; omega)
            (by dsimp only; rw [ha0_nxt]; congr 1; omega) hre
        refine ⟨fun k hk1 hk2 => ?_, f', s', by omega, hstep', hst', hm', hr'⟩
        by_cases hkeq : k = idx
        · rwa [hkeq]
        · exact hrest k (by omega) hk2
  obtain ⟨hdags, f', s', hf', hstep', hst', hm', hr'⟩ :=
    hloop pushCnt hcntPos (le_refl _) rfl (by dsimp only; omega) (by exact rfl)
      (by dsimp only; rw [Nat.sub_self]) (by dsimp only; rw [Nat.sub_self]) hr2
  exact ⟨fun k hk => hdags k (by omega) hk, f', s', by omega, hstep', hst', hm', hr'⟩

private theorem phaseSlice_seqEmit_split7 {b : Nat} {f0 f1 f2 f3 f4 f5 f6 : Nat → PhaseEntry}
    {rest : List (Nat → PhaseEntry)}
    (h : PhaseSlice table b (seqEmit b (f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: rest))) :
    PhaseSlice table b (seqEmit b [f0, f1, f2, f3, f4, f5, f6]) ∧
    PhaseSlice table (b + 7) (seqEmit (b + 7) rest) :=
  phaseSlice_seqEmit_split (xs := [f0, f1, f2, f3, f4, f5, f6]) (ys := rest) h

/-- **Phase 1 (`emitPhase1`) Specification:**
Reads `innerVk`, `claim`, `hop3Vk` (and `hop4aVk` if bridged) from `hop4PubIoMapOpt`, pushes them
to `tape.dagRegs` (`DagHasDigestLimbs`), hashes the canonical VK preimage, and verifies exact
equality against `hop3Vk` (direct) or `hop4aVk` (bridged)! -/
theorem phase1_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpub : pubIo = hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?)
    (hdirectNone : sp.isBridged = false → hop4aVk? = none)
    (hbridgedOpt : sp.isBridged = true → ∃ h4a, hop4aVk? = some h4a)
    (hp1 : pcs.phase1 = 41)
    (hp2a : pcs.phase2a = 73 + sp.off)
    (hvkLen : sp.vkPrefixLen ≤ 160)
    (hpcs : pcs.readPub16 + 25 < Goldilocks.order ∧
      pcs.b2StrFin + 49 < Goldilocks.order ∧ pcs.b2PushBSlc + 16 < Goldilocks.order ∧
      pcs.b2PushU32B + 27 < Goldilocks.order ∧ pcs.b2PushByte + 14 < Goldilocks.order ∧
      pcs.b2PushU32 + 9 < Goldilocks.order ∧ pcs.b2FlushBlk + 23 < Goldilocks.order ∧
      pcs.b2PackW16 < Goldilocks.order ∧ pcs.b2Unpack + 7 < Goldilocks.order ∧
      pcs.b2UnpackRaw + 24 < Goldilocks.order ∧ pcs.assertW8Eq + 23 < Goldilocks.order)
    (hst : s.st = pcs.phase1)
    (hnext : B2NextHOk s)
    (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hbt : BitrevTablesMem s.mem sp.p.foldingFactor)
    (hnd : NodesCleared sp.L s.mem)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    DagHasDigestLimbs tape.dagRegs DagReg.pubInnerVk innerVk ∧
    DagHasDigestLimbs tape.dagRegs DagReg.pubClaimDig claim ∧
    (sp.isBridged = true → DagHasDigestLimbs tape.dagRegs DagReg.pubHop3Vk hop3Vk) ∧
    (sp.isBridged = false → hop3Vk = hop3VkDigest64With blake2bWhirOracle sp.p innerVk) ∧
    (∀ preset h4a, sp.isBridged = true → sp.p = hop4M24TransParams preset →
      hop4aVk? = some h4a → h4a = hop4aVkDigest64With blake2bWhirOracle preset innerVk hop3Vk) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2a ∧
      B2NextHOk s' ∧
      StartupConstsMem s'.mem sp.p sp.isBridged ∧
      BitrevTablesMem s'.mem sp.p.foldingFactor ∧
      NodesCleared sp.L s'.mem ∧
      PubDigestsMem s'.mem innerVk claim hop3Vk hop4aVk? ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  subst hpub
  have hio := hop4PubIoMapOpt_lookup innerVk claim hop3Vk hop4aVk?
  have hvkSz := vkPrefixBytesFor_size sp
  -- Shared post-push VK-hash tail helper (handles both direct `acc = vkPre ++ innerVk` and bridged `acc = vkPre ++ innerVk ++ hop3Vk`):
  have hfinTail : ∀ {bFin vkDst fF : Nat} {acc : ByteArray} {dTarget : Digest64} {sF : FsmState}
      (hslice : PhaseSlice table bFin (seqEmit bFin
        [ iCall H4MemLayout.raL0 pcs.b2StrFin,
          iLoadA0 H4MemLayout.ret0, iStoreA0 H4MemLayout.arg0,
          iStoreImm H4MemLayout.arg1 H4MemLayout.tmpDigW, iCall H4MemLayout.raL0 pcs.b2Unpack,
          iStoreImm H4MemLayout.arg0 H4MemLayout.tmpDigW, iStoreImm H4MemLayout.arg1 vkDst,
          iCall H4MemLayout.raL0 pcs.assertW8Eq ])),
      sF.st = bFin →
      bFin + 8 < Goldilocks.order →
      B2NextHOk sF →
      StartupConstsMem sF.mem sp.p sp.isBridged →
      BitrevTablesMem sF.mem sp.p.foldingFactor →
      NodesCleared sp.L sF.mem →
      PubDigestsMem sF.mem innerVk claim hop3Vk hop4aVk? →
      B2StreamInv tape 0 acc sF →
      MemHasDigestU32 sF.mem vkDst dTarget →
      H4MemLayout.pubInnerVk ≤ vkDst → vkDst + 16 ≤ H4MemLayout.pubHop4aVk + 16 →
      runWhirVerFsmFuel table (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) memSize tape fF sF = some true →
      dTarget = blake2bWhirOracle.hashBytes .whirTranscriptInit acc ∧
      ∃ f' s', f' < fF ∧ sF.step < s'.step ∧ s'.st = bFin + 8 ∧
        B2NextHOk s' ∧
        StartupConstsMem s'.mem sp.p sp.isBridged ∧
        BitrevTablesMem s'.mem sp.p.foldingFactor ∧
        NodesCleared sp.L s'.mem ∧
        PubDigestsMem s'.mem innerVk claim hop3Vk hop4aVk? ∧
        MemKept sF.mem s'.mem (fun a => 3468 ≤ a) ∧
        runWhirVerFsmFuel table (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) memSize tape f' s' = some true := by
    intro bFin vkDst fF acc dTarget sF hslice hstF hbFin hnextF hscF hbtF hndF hpdF hinvF hdtF hvkLo hvkHi hrF
    obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hstF]; ps_at hslice, 0) (gl_lt_order_of_le_65536 (by decide)) hrF
    obtain ⟨hId, f2, s2, hf2, hstep2, hst2, hhLt2, hb2_2, hret2, hnext2, hkept2, hr2⟩ :=
      sub_b2StrFin_spec hs.hB2StrFin hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
        (by dsimp only; rw [mw_ne (by decide), hscF.1])
        (by dsimp only; rw [mw_ne (by decide), hscF.2.1])
        (by dsimp only; rw [mw_ne (by decide), hscF.2.2.1])
        (b2NextHOk_preserved hnextF (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (b2StreamInv_mem_congr hinvF (fun a ha => by dsimp only; rw [mw_ne (by intro heq; subst heq; exact ha (b2StrUnchanged_lt_378 (by decide)))]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcs.2.1 hpcs.2.2.2.2.2.2.1 hpcs.2.2.2.2.2.2.2.1 hr1
    have hkeep2_lt : MemKept sF.mem s2.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept2 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by omega)]
    have hkeep2_hi : MemKept sF.mem s2.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept2 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]
    have hkeep2_pub : MemKept sF.mem s2.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept2 a ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega),
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.ret0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega)]
    have hsc2 := startupConstsMem_preserved hscF hkeep2_lt
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by rw [hst2]; ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hr2
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeA0_abs (by ps_at hslice, 2) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hslice, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨f7, s7, hf7, hstep7, hst7, hdig7, hkept7, hr7⟩ :=
      sub_b2Unpack_spec (hId := hId) (dst := H4MemLayout.tmpDigW) hs.hB2Unpack hs.hB2UnpackRaw rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc2.2.2.1])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [hret2]; dsimp only [GoldilocksExt5.embed]
            rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
        (by unfold Goldilocks.order; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
        (fun k hk => ⟨by unfold H4MemLayout.tmpDigW H4MemLayout.constExtX2; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.raL0; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.raL2; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.subI2; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.subT0; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.subT1; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.subT2; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcs.2.2.2.2.2.2.2.2.1 hpcs.2.2.2.2.2.2.2.2.2.1 hr6
    have hkeep7_lt : MemKept s2.mem s7.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept7 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpDigW at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
    have hkeep7_hi : MemKept s2.mem s7.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept7 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpDigW at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
    have hkeep7_pub : MemKept s2.mem s7.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept7 a ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT2 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpDigW at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]
    have hsc7 := startupConstsMem_preserved hsc2 hkeep7_lt
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeImm_abs (by rw [hst7]; ps_at hslice, 5) (gl_lt_order_of_le_65536 (by decide)) hr7
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hslice, 6) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hslice, 7) (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    obtain ⟨heqDig, f11, s11, hf11, hstep11, hst11, hkept11, hr11⟩ :=
      sub_assertW8Eq_spec (aW := H4MemLayout.tmpDigW) (aU := vkDst)
        (d1 := tape.b2Table hId) (d2 := dTarget) hs.hAssertW8Eq rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc7.2.1])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
        (by decide) (by unfold H4MemLayout.pubHop4aVk Goldilocks.order at *; omega)
        (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.arg0; omega), hdig7 i hi])
        (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega),
          hkeep7_pub _ ⟨by omega, by omega⟩, hkeep2_pub _ ⟨by omega, by omega⟩, hdtF i hi])
        (fun k hk => ⟨by unfold H4MemLayout.tmpDigW H4MemLayout.subI0; omega,
          by unfold H4MemLayout.tmpDigW H4MemLayout.subT0; omega⟩)
        (fun k hk => ⟨by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
          by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcs.2.2.2.2.2.2.2.2.2.2 hr10
    have hkeep11_lt : MemKept s7.mem s11.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept11 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
    have hkeep11_hi : MemKept s7.mem s11.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept11 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
    have hkeep11_pub : MemKept s7.mem s11.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept11 a ⟨by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]
    have hdtEq : dTarget = blake2bWhirOracle.hashBytes .whirTranscriptInit acc := by
      rw [← heqDig, hb2_2]; rfl
    refine ⟨hdtEq, f11, s11, by omega, by dsimp only at hstep2 hstep7 hstep11; omega, hst11,
      b2NextHOk_preserved hnext2 (by dsimp only at hstep7 hstep11; omega)
        (by rw [hkept11 _ ⟨by decide, by decide⟩]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              hkept7 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide,
                by unfold H4MemLayout.b2NextH H4MemLayout.tmpDigW; omega⟩]
            dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]),
      startupConstsMem_preserved hsc7 hkeep11_lt,
      bitrevTablesMem_preserved hbtF (fun a ha => (hkeep11_hi a ha.1).trans ((hkeep7_hi a ha.1).trans (hkeep2_hi a ha.1))),
      nodesCleared_preserved hndF (fun a ha => by
        have hnd3468 := nodes_ge_3468 sp.L
        have hge : H4MemLayout.bitrevT0 ≤ a := by unfold H4MemLayout.bitrevT0; omega
        exact (hkeep11_hi a hge).trans ((hkeep7_hi a hge).trans (hkeep2_hi a hge))),
      pubDigestsMem_preserved hpdF (fun a ha => (hkeep11_pub a ha).trans ((hkeep7_pub a ha).trans (hkeep2_pub a ha))),
      (fun a ha => (hkeep11_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans
        ((hkeep7_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans (hkeep2_hi a (by unfold H4MemLayout.bitrevT0; omega)))),
      hr11⟩
  -- Shared stream-prefix helper: `b2StrInit` + `b2PushBSlc vkPrefixBytes` + `b2PushU32B pubInnerVk`:
  have hstreamPrefix : ∀ {bPre fP : Nat} {sP : FsmState}
      (hslice : PhaseSlice table bPre (seqEmit bPre
        [ iStoreImm H4MemLayout.b2Dom 0, iCall H4MemLayout.raL0 pcs.b2StrInit,
          iStoreImm H4MemLayout.arg0 H4MemLayout.vkPrefixBytes,
          iStoreImm H4MemLayout.arg1 sp.vkPrefixLen, iCall H4MemLayout.raL0 pcs.b2PushBSlc,
          iStoreImm H4MemLayout.arg0 H4MemLayout.pubInnerVk, iStoreImm H4MemLayout.arg1 16,
          iCall H4MemLayout.raL0 pcs.b2PushU32B ])),
      sP.st = bPre →
      bPre + 8 < Goldilocks.order →
      B2NextHOk sP →
      StartupConstsMem sP.mem sp.p sp.isBridged →
      BitrevTablesMem sP.mem sp.p.foldingFactor →
      NodesCleared sp.L sP.mem →
      PubDigestsMem sP.mem innerVk claim hop3Vk hop4aVk? →
      runWhirVerFsmFuel table (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) memSize tape fP sP = some true →
      ∃ f' s', f' < fP ∧ sP.step < s'.step ∧ s'.st = bPre + 8 ∧
        B2StreamInv tape 0 (vkPrefixBytesFor sp.p sp.isBridged ++ innerVk.toBytes) s' ∧
        B2NextHOk s' ∧
        StartupConstsMem s'.mem sp.p sp.isBridged ∧
        BitrevTablesMem s'.mem sp.p.foldingFactor ∧
        NodesCleared sp.L s'.mem ∧
        PubDigestsMem s'.mem innerVk claim hop3Vk hop4aVk? ∧
        MemKept sP.mem s'.mem (fun a => 3468 ≤ a) ∧
        runWhirVerFsmFuel table (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) memSize tape f' s' = some true := by
    intro bPre fP sP hslice hstP hbPre hnextP hscP hbtP hndP hpdP hrP
    obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hstP]; ps_at hslice, 0) (gl_lt_order_of_le_65536 (by decide)) hrP
    obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
    dsimp only at hr2
    obtain ⟨f3, s3, hf3, hstep3, hst3, hinv3, hnext3, hkept3, hr3⟩ :=
      sub_b2StrInit_spec (domId := 0) hs.hB2StrInit rfl
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
        (b2NextHOk_preserved hnextP (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr2
    have hkeep3_lt : MemKept sP.mem s3.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept3 a (b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega))]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.b2Dom at *; omega)]
    have hkeep3_hi : MemKept sP.mem s3.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept3 a (b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega))]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.b2Dom at *; omega)]
    have hkeep3_pub : MemKept sP.mem s3.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept3 a (b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega))]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.b2Dom at *; omega)]
    have hsc3 := startupConstsMem_preserved hscP hkeep3_lt
    -- `bPre+2..4`: `b2PushBSlc vkPrefixBytes sp.vkPrefixLen`
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by rw [hst3]; ps_at hslice, 2) (gl_lt_order_of_le_65536 (by decide)) hr3
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hslice, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨f7, s7, hf7, hstep7, hst7, hinv7, hnext7, hkept7, hr7⟩ :=
      sub_b2PushBSlc_spec (src := H4MemLayout.vkPrefixBytes) (bs := vkPrefixBytesFor sp.p sp.isBridged)
        hs.hB2PushBSlc hs.hB2PushByte hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc3.2.1])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc3.2.2.1])
        (b2NextHOk_preserved hnext3 (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (b2StreamInv_mem_congr hinv3 (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))]))
        (by simp; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq, hvkSz])
        (by unfold H4MemLayout.vkPrefixBytes Goldilocks.order; omega)
        (fun i hi => by
          dsimp only; rw [mw_ne (by unfold H4MemLayout.vkPrefixBytes H4MemLayout.raL0; omega),
            mw_ne (by unfold H4MemLayout.vkPrefixBytes H4MemLayout.arg1; omega),
            mw_ne (by unfold H4MemLayout.vkPrefixBytes H4MemLayout.arg0; omega)]
          exact startupConstsMem_vkPrefixBytes hsc3 (by omega) i hi)
        (fun k hk => ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.vkPrefixBytes; omega),
          by unfold H4MemLayout.vkPrefixBytes H4MemLayout.raL1; omega,
          by unfold H4MemLayout.vkPrefixBytes H4MemLayout.raL2; omega,
          by unfold H4MemLayout.vkPrefixBytes H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.vkPrefixBytes H4MemLayout.subI0; omega,
          by unfold H4MemLayout.vkPrefixBytes H4MemLayout.subT0; omega,
          by unfold H4MemLayout.vkPrefixBytes H4MemLayout.subT1; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcs.2.2.1 hpcs.2.2.2.2.1 hpcs.2.2.2.2.2.1
        hpcs.2.2.2.2.2.2.1 hpcs.2.2.2.2.2.2.2.1 hr6
    rw [byteArray_empty_append] at hinv7
    have hkeep7_lt : MemKept s3.mem s7.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
    have hkeep7_hi : MemKept s3.mem s7.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
    have hkeep7_pub : MemKept s3.mem s7.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega),
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT1 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]
    have hsc7 := startupConstsMem_preserved hsc3 hkeep7_lt
    have hpd7 := pubDigestsMem_preserved hpdP (fun a ha => (hkeep7_pub a ha).trans (hkeep3_pub a ha))
    -- `bPre+5..7`: `b2PushU32B pubInnerVk 16`
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeImm_abs (by rw [hst7]; ps_at hslice, 5) (gl_lt_order_of_le_65536 (by decide)) hr7
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hslice, 6) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hslice, 7) (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    have hinnerSz : innerVk.toBytes.size = 64 := by
      rw [← pushDigest64_empty_eq_toBytes, pushDigest64_size]; rfl
    obtain ⟨f11, s11, hf11, hstep11, hst11, hinv11, hnext11, hkept11, hr11⟩ :=
      sub_b2PushU32B_spec (src := H4MemLayout.pubInnerVk) (bs := innerVk.toBytes)
        hs.hB2PushU32B hs.hB2PushByte hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc7.2.1])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc7.2.2.1])
        (b2NextHOk_preserved hnext7 (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (b2StreamInv_mem_congr hinv7 (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))]))
        (by rw [hvkSz, hinnerSz]; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq, hinnerSz])
        (by rw [hinnerSz]; decide)
        (by rw [← pushDigest64_empty_eq_toBytes]
            exact memHasDigestU32_to_u32Bytes (fun i hi => by
              dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0; omega),
                mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1; omega),
                mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0; omega), hpd7.1 i hi]))
        (fun k hk => by
          rw [hinnerSz] at hk
          exact ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk; omega) (by unfold H4MemLayout.pubInnerVk; omega),
            by unfold H4MemLayout.pubInnerVk H4MemLayout.raL1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT2; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcs.2.2.2.1 hpcs.2.2.2.2.1 hpcs.2.2.2.2.2.1
        hpcs.2.2.2.2.2.2.1 hpcs.2.2.2.2.2.2.2.1 hr10
    have hkeep11_lt : MemKept s7.mem s11.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept11 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
    have hkeep11_hi : MemKept s7.mem s11.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept11 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
    have hkeep11_pub : MemKept s7.mem s11.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept11 a ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega),
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]
    refine ⟨f11, s11, by omega, by dsimp only at hstep3 hstep7 hstep11; omega, hst11, hinv11, hnext11,
      startupConstsMem_preserved hsc7 hkeep11_lt,
      bitrevTablesMem_preserved hbtP (fun a ha => (hkeep11_hi a ha.1).trans ((hkeep7_hi a ha.1).trans (hkeep3_hi a ha.1))),
      nodesCleared_preserved hndP (fun a ha => by
        have hnd3468 := nodes_ge_3468 sp.L
        have hge : H4MemLayout.bitrevT0 ≤ a := by unfold H4MemLayout.bitrevT0; omega
        exact (hkeep11_hi a hge).trans ((hkeep7_hi a hge).trans (hkeep3_hi a hge))),
      pubDigestsMem_preserved hpd7 hkeep11_pub,
      (fun a ha => (hkeep11_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans
        ((hkeep7_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans (hkeep3_hi a (by unfold H4MemLayout.bitrevT0; omega)))),
      hr11⟩
  -- Helper converting `∀ k < pushCnt, tape.dagRegs (DagReg.pubInnerVk + k) = mem (pubInnerVk + k)` into `DagHasDigestLimbs`:
  have hdagInner : ∀ {m : Nat → GoldilocksExt5} {cnt : Nat}, 16 ≤ cnt →
      (∀ k < cnt, tape.dagRegs (DagReg.pubInnerVk + k) = m (H4MemLayout.pubInnerVk + k)) →
      MemHasDigestU32 m H4MemLayout.pubInnerVk innerVk →
      DagHasDigestLimbs tape.dagRegs DagReg.pubInnerVk innerVk := fun h16 hd hm i hi => by
    rw [hd i (by omega), hm i hi]
  have hdagClaim : ∀ {m : Nat → GoldilocksExt5} {cnt : Nat}, 32 ≤ cnt →
      (∀ k < cnt, tape.dagRegs (DagReg.pubInnerVk + k) = m (H4MemLayout.pubInnerVk + k)) →
      MemHasDigestU32 m H4MemLayout.pubClaimDig claim →
      DagHasDigestLimbs tape.dagRegs DagReg.pubClaimDig claim := fun h32 hd hm i hi => by
    have h1 := hd (16 + i) (by omega)
    rw [show DagReg.pubInnerVk + (16 + i) = DagReg.pubClaimDig + i by unfold DagReg.pubInnerVk DagReg.pubClaimDig; omega,
      show H4MemLayout.pubInnerVk + (16 + i) = H4MemLayout.pubClaimDig + i by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig; omega] at h1
    rw [h1, hm i hi]
  have hdagHop3 : ∀ {m : Nat → GoldilocksExt5},
      (∀ k < 48, tape.dagRegs (DagReg.pubInnerVk + k) = m (H4MemLayout.pubInnerVk + k)) →
      MemHasDigestU32 m H4MemLayout.pubHop3Vk hop3Vk →
      DagHasDigestLimbs tape.dagRegs DagReg.pubHop3Vk hop3Vk := fun hd hm i hi => by
    have h1 := hd (32 + i) (by omega)
    rw [show DagReg.pubInnerVk + (32 + i) = DagReg.pubHop3Vk + i by unfold DagReg.pubInnerVk DagReg.pubHop3Vk; omega,
      show H4MemLayout.pubInnerVk + (32 + i) = H4MemLayout.pubHop3Vk + i by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop3Vk; omega] at h1
    rw [h1, hm i hi]
  -- Helper combining `elim_readPubBlock` frame preservation across all invariants:
  have hreadPres : ∀ {dst : Nat} {m1 m2 : Nat → GoldilocksExt5},
      H4MemLayout.pubInnerVk ≤ dst → dst + 16 ≤ H4MemLayout.pubHop4aVk + 16 →
      MemKept m1 m2 (fun a => a < H4MemLayout.raL0 ∨ a = H4MemLayout.b2NextH ∨
        (H4MemLayout.pubInnerVk ≤ a ∧ ¬(dst ≤ a ∧ a < dst + 16) ∧
          a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0)) →
      MemKept m1 m2 (fun a => a < H4MemLayout.raL0) ∧
      m2 H4MemLayout.b2NextH = m1 H4MemLayout.b2NextH ∧
      MemKept m1 m2 (fun a => H4MemLayout.bitrevT0 ≤ a) := fun hlo hhi hk =>
    ⟨fun a ha => hk a (Or.inl ha),
     hk _ (Or.inr (Or.inl rfl)),
     fun a ha => hk a (Or.inr (Or.inr ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.pubInnerVk at *; omega,
       by unfold H4MemLayout.bitrevT0 H4MemLayout.pubHop4aVk at *; omega,
       by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
       by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega,
       by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega⟩))⟩
  -- Split on `sp.isBridged = false` (direct, `off = 0`) vs `sp.isBridged = true` (bridged, `off = 6`):
  cases hbr : sp.isBridged
  · have hoff0 : sp.off = 0 := by unfold ScheduleParams.off; rw [hbr]; rfl
    have hS := hs.hPhase1; unfold emitPhase1 at hS
    simp only [hbr, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hS
    obtain ⟨hS, hfinS⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hS, hmidS⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hS, hrd3⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hrd1, hrd2⟩ := phaseSlice_seqEmit_split hS
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at hrd2 hrd3 hmidS hfinS
    obtain ⟨hpushS, hpreS⟩ := phaseSlice_seqEmit_split7 hmidS
    -- Read `pubInnerVk`, `pubClaimDig`, `pubHop3Vk`:
    obtain ⟨f1, s1, hf1, hstep1, hst1, hdig1, hkept1, hr1⟩ :=
      elim_readPubBlock hrd1 hs.hReadPub16 hst hio.1 (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hrun
    obtain ⟨h1lt, h1b2, h1hi⟩ := hreadPres (by decide) (by decide) hkept1
    obtain ⟨f2, s2, hf2, hstep2, hst2, hdig2, hkept2, hr2⟩ :=
      elim_readPubBlock hrd2 hs.hReadPub16 hst1 hio.2.1 (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hr1
    obtain ⟨h2lt, h2b2, h2hi⟩ := hreadPres (by decide) (by decide) hkept2
    obtain ⟨f3, s3, hf3, hstep3, hst3, hdig3, hkept3, hr3⟩ :=
      elim_readPubBlock hrd3 hs.hReadPub16 hst2 hio.2.2.1 (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hr2
    obtain ⟨h3lt, h3b2, h3hi⟩ := hreadPres (by decide) (by decide) hkept3
    have hdig1_3 : MemHasDigestU32 s3.mem H4MemLayout.pubInnerVk innerVk := fun i hi => by
      rw [hkept3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop3Vk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega⟩)),
          hkept2 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega⟩)),
          hdig1 i hi]
    have hdig2_3 : MemHasDigestU32 s3.mem H4MemLayout.pubClaimDig claim := fun i hi => by
      rw [hkept3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.pubHop3Vk; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subT0; omega⟩)),
          hdig2 i hi]
    have hpd3 : PubDigestsMem s3.mem innerVk claim hop3Vk hop4aVk? := by
      refine ⟨hdig1_3, hdig2_3, hdig3, ?_⟩
      rw [hdirectNone hbr]; trivial
    -- Push 32 limbs (`pubInnerVk`, `pubClaimDig`) to `tape.dagRegs`:
    obtain ⟨hdags, f4, s4, hf4, hstep4, hst4, hm4, hr4⟩ :=
      elim_pushPubDagLoop hpushS hst3 (by decide) (by decide) (by rw [hp1]; decide) hr3
    -- Stream `vkPrefixBytesFor sp.p false ++ innerVk.toBytes`:
    have hnext4 : B2NextHOk s4 :=
      b2NextHOk_preserved hnext (by omega) (by rw [hm4, h3b2, h2b2, h1b2])
    have hsc4 : StartupConstsMem s4.mem sp.p sp.isBridged :=
      startupConstsMem_preserved hsc (fun a ha => by rw [hm4, h3lt a ha, h2lt a ha, h1lt a ha])
    have hbt4 : BitrevTablesMem s4.mem sp.p.foldingFactor :=
      bitrevTablesMem_preserved hbt (fun a ha => by rw [hm4, h3hi a ha.1, h2hi a ha.1, h1hi a ha.1])
    have hnd4 : NodesCleared sp.L s4.mem :=
      nodesCleared_preserved hnd (fun a ha => by
        have hnd3468 := nodes_ge_3468 sp.L
        have hge : H4MemLayout.bitrevT0 ≤ a := by unfold H4MemLayout.bitrevT0; omega
        rw [hm4, h3hi a hge, h2hi a hge, h1hi a hge])
    have hpd4 : PubDigestsMem s4.mem innerVk claim hop3Vk hop4aVk? := by rw [hm4]; exact hpd3
    obtain ⟨f5, s5, hf5, hstep5, hst5, hinv5, hnext5, hsc5, hbt5, hnd5, hpd5, hkp5, hr5⟩ :=
      hstreamPrefix hpreS hst4 (by rw [hp1]; decide) hnext4 hsc4 hbt4 hnd4 hpd4 hr4
    obtain ⟨hvkEq, f6, s6, hf6, hstep6, hst6, hnext6, hsc6, hbt6, hnd6, hpd6, hkp6, hr6⟩ :=
      hfinTail hfinS hst5 (by rw [hp1]; decide) hnext5 hsc5 hbt5 hnd5 hpd5 hinv5
        hpd5.2.2.1 (by decide) (by decide) hr5
    have hhop3Eq : hop3Vk = hop3VkDigest64With blake2bWhirOracle sp.p innerVk := by
      rw [hvkEq]; unfold hop3VkDigest64With
      apply congrArg (blake2bWhirOracle.hashBytes .whirTranscriptInit)
      simp only [vkPrefixBytesFor, hbr, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hdagInner (by decide) hdags hdig1_3, hdagClaim (by decide) hdags hdig2_3,
      (fun h => by cases h), fun _ => hhop3Eq, (fun _ _ h => by cases h),
      f6, s6, by omega, by omega, by rw [hst6, hp1, hp2a, hoff0], hnext6,
      (by rwa [hbr] at hsc6), hbt6, hnd6, hpd6,
      (fun a ha => (hkp6 a ha).trans ((hkp5 a ha).trans (by
        rw [hm4, h3hi a (by unfold H4MemLayout.bitrevT0; omega),
          h2hi a (by unfold H4MemLayout.bitrevT0; omega), h1hi a (by unfold H4MemLayout.bitrevT0; omega)]))),
      hr6⟩
  · have hoff6 : sp.off = 6 := by unfold ScheduleParams.off; rw [hbr]; rfl
    obtain ⟨h4a, hh4a⟩ := hbridgedOpt hbr
    have hS := hs.hPhase1; unfold emitPhase1 at hS
    simp only [hbr, ↓reduceIte] at hS
    obtain ⟨hS, hfinS⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hS, hpushH3⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hS, hmidS⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hS, hrd4⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hS, hrd3⟩ := phaseSlice_seqEmit_split hS
    obtain ⟨hrd1, hrd2⟩ := phaseSlice_seqEmit_split hS
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at hrd2 hrd3 hrd4 hmidS hpushH3 hfinS
    obtain ⟨hpushS, hpreS⟩ := phaseSlice_seqEmit_split7 hmidS
    -- Read `pubInnerVk`, `pubClaimDig`, `pubHop3Vk`, `pubHop4aVk`:
    obtain ⟨f1, s1, hf1, hstep1, hst1, hdig1, hkept1, hr1⟩ :=
      elim_readPubBlock hrd1 hs.hReadPub16 hst hio.1 (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hrun
    obtain ⟨h1lt, h1b2, h1hi⟩ := hreadPres (by decide) (by decide) hkept1
    obtain ⟨f2, s2, hf2, hstep2, hst2, hdig2, hkept2, hr2⟩ :=
      elim_readPubBlock hrd2 hs.hReadPub16 hst1 hio.2.1 (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hr1
    obtain ⟨h2lt, h2b2, h2hi⟩ := hreadPres (by decide) (by decide) hkept2
    obtain ⟨f3, s3, hf3, hstep3, hst3, hdig3, hkept3, hr3⟩ :=
      elim_readPubBlock hrd3 hs.hReadPub16 hst2 hio.2.2.1 (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hr2
    obtain ⟨h3lt, h3b2, h3hi⟩ := hreadPres (by decide) (by decide) hkept3
    obtain ⟨f4, s4, hf4, hstep4, hst4, hdig4, hkept4, hr4⟩ :=
      elim_readPubBlock hrd4 hs.hReadPub16 hst3 (hio.2.2.2 h4a hh4a) (by decide) (by decide) (by decide) (by decide)
        (by rw [hp1]; decide) hpcs.1 hr3
    obtain ⟨h4lt, h4b2, h4hi⟩ := hreadPres (by decide) (by decide) hkept4
    have hdig1_4 : MemHasDigestU32 s4.mem H4MemLayout.pubInnerVk innerVk := fun i hi => by
      rw [hkept4 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop4aVk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega⟩)),
          hkept3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop3Vk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega⟩)),
          hkept2 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubInnerVk H4MemLayout.subT0; omega⟩)),
          hdig1 i hi]
    have hdig2_4 : MemHasDigestU32 s4.mem H4MemLayout.pubClaimDig claim := fun i hi => by
      rw [hkept4 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.pubHop4aVk; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subT0; omega⟩)),
          hkept3 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.pubClaimDig; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.pubHop3Vk; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubClaimDig H4MemLayout.subT0; omega⟩)),
          hdig2 i hi]
    have hdig3_4 : MemHasDigestU32 s4.mem H4MemLayout.pubHop3Vk hop3Vk := fun i hi => by
      rw [hkept4 _ (Or.inr (Or.inr ⟨by unfold H4MemLayout.pubInnerVk H4MemLayout.pubHop3Vk; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.pubHop4aVk; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subT0; omega⟩)),
          hdig3 i hi]
    have hpd4 : PubDigestsMem s4.mem innerVk claim hop3Vk hop4aVk? := by
      refine ⟨hdig1_4, hdig2_4, hdig3_4, ?_⟩; rw [hh4a]; exact hdig4
    -- Push 48 limbs (`pubInnerVk`, `pubClaimDig`, `pubHop3Vk`) to `tape.dagRegs`:
    obtain ⟨hdags, f5, s5, hf5, hstep5, hst5, hm5, hr5⟩ :=
      elim_pushPubDagLoop hpushS hst4 (by decide) (by decide) (by rw [hp1]; decide) hr4
    -- Stream `vkPrefixBytesFor sp.p true ++ innerVk.toBytes`:
    have hnext5 : B2NextHOk s5 :=
      b2NextHOk_preserved hnext (by omega) (by rw [hm5, h4b2, h3b2, h2b2, h1b2])
    have hsc5 : StartupConstsMem s5.mem sp.p sp.isBridged :=
      startupConstsMem_preserved hsc (fun a ha => by rw [hm5, h4lt a ha, h3lt a ha, h2lt a ha, h1lt a ha])
    have hbt5 : BitrevTablesMem s5.mem sp.p.foldingFactor :=
      bitrevTablesMem_preserved hbt (fun a ha => by rw [hm5, h4hi a ha.1, h3hi a ha.1, h2hi a ha.1, h1hi a ha.1])
    have hnd5 : NodesCleared sp.L s5.mem :=
      nodesCleared_preserved hnd (fun a ha => by
        have hnd3468 := nodes_ge_3468 sp.L
        have hge : H4MemLayout.bitrevT0 ≤ a := by unfold H4MemLayout.bitrevT0; omega
        rw [hm5, h4hi a hge, h3hi a hge, h2hi a hge, h1hi a hge])
    have hpd5 : PubDigestsMem s5.mem innerVk claim hop3Vk hop4aVk? := by rw [hm5]; exact hpd4
    obtain ⟨f6, s6, hf6, hstep6, hst6, hinv6, hnext6, hsc6, hbt6, hnd6, hpd6, hkp6, hr6⟩ :=
      hstreamPrefix hpreS hst5 (by rw [hp1]; decide) hnext5 hsc5 hbt5 hnd5 hpd5 hr5
    -- Bridged extra: `b2PushU32B pubHop3Vk 16`:
    obtain ⟨_, fa, hfa, hra⟩ := elim_storeImm_abs (by rw [hst6]; ps_at hpushH3, 0) (gl_lt_order_of_le_65536 (by decide)) hr6
    obtain ⟨_, fb, hfb, hrb⟩ := elim_storeImm_abs (by ps_at hpushH3, 1) (gl_lt_order_of_le_65536 (by decide)) hra
    dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_storeImm_abs (by ps_at hpushH3, 2) (gl_lt_order_of_le_65536 (by decide)) hrb
    dsimp only at hrc
    have hinnerSz : innerVk.toBytes.size = 64 := by
      rw [← pushDigest64_empty_eq_toBytes, pushDigest64_size]; rfl
    have hhop3Sz : hop3Vk.toBytes.size = 64 := by
      rw [← pushDigest64_empty_eq_toBytes, pushDigest64_size]; rfl
    obtain ⟨f7, s7, hf7, hstep7, hst7, hinv7, hnext7, hkept7, hr7⟩ :=
      sub_b2PushU32B_spec (src := H4MemLayout.pubHop3Vk) (bs := hop3Vk.toBytes)
        hs.hB2PushU32B hs.hB2PushByte hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc6.2.1])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsc6.2.2.1])
        (b2NextHOk_preserved hnext6 (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (b2StreamInv_mem_congr hinv6 (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))]))
        (by simp only [ByteArray.size_append, hvkSz, hinnerSz, hhop3Sz]; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq, hhop3Sz])
        (by rw [hhop3Sz]; decide)
        (by rw [← pushDigest64_empty_eq_toBytes]
            exact memHasDigestU32_to_u32Bytes (fun i hi => by
              dsimp only; rw [mw_ne (by unfold H4MemLayout.pubHop3Vk H4MemLayout.raL0; omega),
                mw_ne (by unfold H4MemLayout.pubHop3Vk H4MemLayout.arg1; omega),
                mw_ne (by unfold H4MemLayout.pubHop3Vk H4MemLayout.arg0; omega), hpd6.2.2.1 i hi]))
        (fun k hk => by
          rw [hhop3Sz] at hk
          exact ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubHop3Vk; omega) (by unfold H4MemLayout.pubHop3Vk; omega),
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.raL1; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.raL2; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.tmpSt; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subI0; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subI1; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subT0; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subT1; omega,
            by unfold H4MemLayout.pubHop3Vk H4MemLayout.subT2; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by rw [hp1]; decide) hpcs.2.2.2.1 hpcs.2.2.2.2.1
        hpcs.2.2.2.2.2.1 hpcs.2.2.2.2.2.2.1 hpcs.2.2.2.2.2.2.2.1 hrc
    have hkeep7_lt : MemKept s6.mem s7.mem (fun a => a < H4MemLayout.raL0) := fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at ha; omega), by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)]
    have hkeep7_hi : MemKept s6.mem s7.mem (fun a => H4MemLayout.bitrevT0 ≤ a) := fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]
    have hkeep7_pub : MemKept s6.mem s7.mem (fun a => H4MemLayout.pubInnerVk ≤ a ∧ a < H4MemLayout.pubHop4aVk + 16) := fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_488_599 (by unfold H4MemLayout.pubInnerVk at *; omega) (by unfold H4MemLayout.pubHop4aVk at *; omega),
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.pubInnerVk H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subI1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.pubHop4aVk H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.pubInnerVk H4MemLayout.arg0 at *; omega)]
    have hsc7 := startupConstsMem_preserved hsc6 hkeep7_lt
    have hbt7 := bitrevTablesMem_preserved hbt6 (fun a ha => hkeep7_hi a ha.1)
    have hnd7 := nodesCleared_preserved hnd6 (fun a ha => by
      have hnd3468 := nodes_ge_3468 sp.L
      exact hkeep7_hi a (by unfold H4MemLayout.bitrevT0; omega))
    have hpd7 := pubDigestsMem_preserved hpd6 hkeep7_pub
    have hdig4_7 : MemHasDigestU32 s7.mem H4MemLayout.pubHop4aVk h4a := by
      have h := hpd7.2.2.2; rw [hh4a] at h; exact h
    obtain ⟨hvkEq, f8, s8, hf8, hstep8, hst8, hnext8, hsc8, hbt8, hnd8, hpd8, hkp8, hr8⟩ :=
      hfinTail hfinS hst7 (by rw [hp1]; decide) hnext7 hsc7 hbt7 hnd7 hpd7 hinv7
        hdig4_7 (by decide) (by decide) hr7
    refine ⟨hdagInner (by decide) hdags hdig1_4, hdagClaim (by decide) hdags hdig2_4,
      fun _ => hdagHop3 hdags hdig3_4, (fun h => by cases h),
      fun preset h4a' _ hpreset hh4a' => by
        have heq4a : h4a' = h4a := by rw [hh4a] at hh4a'; exact Option.some.inj hh4a'.symm
        subst heq4a; rw [hvkEq]
        unfold hop4aVkDigest64With
        apply congrArg (blake2bWhirOracle.hashBytes .whirTranscriptInit)
        simp only [vkPrefixBytesFor, hbr, hpreset, ↓reduceIte],
      f8, s8, by omega, by dsimp only at hstep7; omega, by rw [hst8, hp1, hp2a, hoff6],
      hnext8, (by rwa [hbr] at hsc8), hbt8, hnd8, hpd8,
      (fun a ha => (hkp8 a ha).trans ((hkeep7_hi a (by unfold H4MemLayout.bitrevT0; omega)).trans ((hkp6 a ha).trans (by
        rw [hm5, h4hi a (by unfold H4MemLayout.bitrevT0; omega), h3hi a (by unfold H4MemLayout.bitrevT0; omega),
          h2hi a (by unfold H4MemLayout.bitrevT0; omega), h1hi a (by unfold H4MemLayout.bitrevT0; omega)])))),
      hr8⟩

end Phases01

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
