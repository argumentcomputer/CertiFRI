import Cryptix.CertiWHIR.Hop4Air
import CryptixProofs.CertiFRI.P3.GoldilocksWord

/-!
# Static `OP_CH_DAG_PUSH` Safety & Disjointness Verifier (`DagPushSafe`)

Kernel-checked, 1-pass Proof-Carrying-Code (PCC) abstract interpreter proving that for any
`WhirVerFsm` phase table `pt` and memory size `memSize` passing `checkDagPushSafe pt memSize cert`,
**every** concrete execution from `FsmState.init` satisfies:
1. Every `OP_CH_DAG_PUSH` (`op = 30`) pushes to a register `r = (p0 + j).toNat ∈ [16, 349)`
   (strictly disjoint from `< 16`, `≥ 349`, and `dagInvSentinel = 65535`).
2. **Global single-assignment injectivity:** no two distinct execution steps `t₁ ≠ t₂` can push
   to the same DAG register (`p0(t₁) + j(t₁) = p0(t₂) + j(t₂) → t₁ = t₂`).

Combined with the simple static DAG output predicate `DagOutputsOutside dag 16 349`, this
unconditionally discharges `WhirVerDagPushOk W dag` on all 9 production `prodWhirVerConfigFor`
configurations (`direct_{s1,s5,s8}` and `bridged_{s1,s5,s8}_{v7J,cdhz25}`), completely
eliminating the unbounded `¬ WhirVerDagPushOk W dag` disjunct from `Hop 4` / `Hop 4a` / `Hop 4b`
soundness with ZERO assumptions on `dag` constants and ZERO edits to `Cryptix/CertiWHIR/**`.
-/

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.WhirVerTables
open Cryptix.CertiWHIR.Hop4Air

/-! ## 1. `DagOutputsOutside`, `Goldilocks` Arithmetic Helpers, and `FsmScalarStep` -/

/-- Pure static predicate asserting that every `.const` and `.ops` output register in `dag`
lies strictly outside `[lo, hi)` (for production `WhirVerAir`, `[16, 349)`). -/
def DagOutputsOutside (dag : Array DagEntry) (lo hi : ℕ) : Prop :=
  ∀ i (hi_i : i < dag.size), match dag[i]'hi_i with
    | .const reg _ => reg < lo ∨ hi ≤ reg
    | .ops g0 g1 => (g0.to_ < lo ∨ hi ≤ g0.to_) ∧ (g1.to_ < lo ∨ hi ≤ g1.to_)

/-- Compact `Goldilocks` field-order constant (`p = 2^64 - 2^32 + 1`). -/
abbrev glP : ℕ := Goldilocks.order

theorem glP_val : glP = 18446744069414584321 := rfl

theorem gl_add_eq (a b : Goldilocks) : a.add b = a + b := rfl
theorem gl_sub_eq (a b : Goldilocks) : a.sub b = a - b := rfl
theorem gl_mul_eq (a b : Goldilocks) : a.mul b = a * b := rfl

theorem gl_toNat_ofNat (n : ℕ) : (Goldilocks.ofNat n).toNat = n % glP := by
  unfold Goldilocks.ofNat glP
  rw [Goldilocks.toNat_ofUInt64]
  have hlt : n % Goldilocks.order < Goldilocks.order :=
    Nat.mod_lt n (show 0 < Goldilocks.order by decide)
  have h1 : n % Goldilocks.order < 2 ^ 64 := by
    have : Goldilocks.order < 2 ^ 64 := by decide
    omega
  change (UInt64.ofNat (n % Goldilocks.order)).toNat % Goldilocks.order = n % Goldilocks.order
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt]

theorem gl_toNat_ofNat_of_lt {n : ℕ} (h : n < glP) : (Goldilocks.ofNat n).toNat = n := by
  rw [gl_toNat_ofNat, Nat.mod_eq_of_lt h]

theorem gl_toNat_add_of_lt {a b : Goldilocks} (h : a.toNat + b.toNat < glP) :
    (a.add b).toNat = a.toNat + b.toNat := by
  rw [gl_add_eq, Goldilocks.toNat_add, Nat.mod_eq_of_lt h]

theorem gl_toNat_mul_of_lt {a b : Goldilocks} (h : a.toNat * b.toNat < glP) :
    (a.mul b).toNat = a.toNat * b.toNat := by
  rw [gl_mul_eq, Goldilocks.toNat_mul, Nat.mod_eq_of_lt h]

theorem gl_toNat_add_pSub {a b : Goldilocks} {k : ℕ}
    (hb : b.toNat = glP - k) (hk : k ≤ a.toNat) (hkP : k ≤ glP) :
    (a.add b).toNat = a.toNat - k := by
  unfold glP at *
  rw [gl_add_eq, Goldilocks.toNat_add, hb]
  have ha := a.toNat_lt_order
  have h1 : a.toNat + (Goldilocks.order - k) = Goldilocks.order + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem gl_toNat_add_pSub1_mul_self (a : Goldilocks) {c : Goldilocks}
    (hc : c.toNat = glP - 1) : (a.add (c.mul a)).toNat = 0 := by
  unfold glP at *
  rw [gl_add_eq, gl_mul_eq, Goldilocks.toNat_add, Goldilocks.toNat_mul, hc]
  have h1 : (a.toNat + ((Goldilocks.order - 1) * a.toNat) % Goldilocks.order) % Goldilocks.order =
      (a.toNat + (Goldilocks.order - 1) * a.toNat) % Goldilocks.order := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : a.toNat + (Goldilocks.order - 1) * a.toNat = Goldilocks.order * a.toNat := by
    have : 1 ≤ Goldilocks.order := by decide
    calc a.toNat + (Goldilocks.order - 1) * a.toNat
        = 1 * a.toNat + (Goldilocks.order - 1) * a.toNat := by rw [Nat.one_mul]
      _ = (1 + (Goldilocks.order - 1)) * a.toNat := (Nat.add_mul 1 (Goldilocks.order - 1) a.toNat).symm
      _ = Goldilocks.order * a.toNat := by rw [Nat.add_sub_of_le this]
  rw [h2, Nat.mul_mod_right]

theorem gl_toNat_add_pSub1_mul_eq_zero_iff (a b : Goldilocks) {c : Goldilocks}
    (hc : c.toNat = glP - 1) : (a.add (c.mul b)).toNat = 0 ↔ a = b := by
  unfold glP at *
  have ha := a.toNat_lt_order
  have hb := b.toNat_lt_order
  have hEq : (a.add (c.mul b)).toNat = (a.toNat + (Goldilocks.order - b.toNat)) % Goldilocks.order := by
    rw [gl_add_eq, gl_mul_eq, Goldilocks.toNat_add, Goldilocks.toNat_mul, hc]
    have hmul : ((Goldilocks.order - 1) * b.toNat) % Goldilocks.order =
        (Goldilocks.order - b.toNat) % Goldilocks.order := by
      by_cases hb0 : b.toNat = 0
      · simp [hb0]
      · have hmul2 : (Goldilocks.order - 1) * b.toNat =
            Goldilocks.order * (b.toNat - 1) + (Goldilocks.order - b.toNat) := by
          have h1 : 1 ≤ Goldilocks.order := by decide
          have h2 : 1 ≤ b.toNat := by omega
          have h3 : b.toNat ≤ Goldilocks.order := by omega
          zify [h1, h2, h3]; ring
        rw [hmul2, Nat.mul_add_mod]
    rw [hmul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hEq]
  constructor
  · intro hz
    apply Goldilocks.toNat_injective
    by_cases hge : b.toNat ≤ a.toNat
    · have h1 : a.toNat + (Goldilocks.order - b.toNat) = Goldilocks.order + (a.toNat - b.toNat) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz
      omega
  · intro hab; subst hab
    have h1 : a.toNat + (Goldilocks.order - a.toNat) = Goldilocks.order := by omega
    rw [h1, Nat.mod_self]

theorem gl_toNat_sub_of_ge {a b : Goldilocks} (h : b.toNat ≤ a.toNat) :
    (a.sub b).toNat = a.toNat - b.toNat := by
  rw [gl_sub_eq, Goldilocks.toNat_sub]
  have ha := a.toNat_lt_order
  have h1 : a.toNat + (Goldilocks.order - b.toNat) = Goldilocks.order + (a.toNat - b.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem ext5_embed_mul_c0 (c : Goldilocks) (x : GoldilocksExt5) :
    ((GoldilocksExt5.embed c).mul x).c0 = c.mul x.c0 := by
  unfold GoldilocksExt5.embed GoldilocksExt5.mul
  dsimp only
  apply Goldilocks.toNat_injective
  have hz : Goldilocks.zero.toNat = 0 := Goldilocks.toNat_zero
  repeat (first | rw [gl_add_eq, Goldilocks.toNat_add] | rw [gl_mul_eq, Goldilocks.toNat_mul])
  simp only [hz, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mul_zero,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (show 0 < glP by decide))]

/-- Scalar projection of `FsmState` (tracks `st`, `idx`, `j`, `a0`, `a1`, `e.c0`, and `fun a => (mem a).c0`). -/
structure FsmSnap where
  st : ℕ
  idx : Goldilocks
  j : Goldilocks
  a0 : Goldilocks
  a1 : Goldilocks
  e0 : Goldilocks
  mem0 : ℕ → Goldilocks

/-- Canonical initial scalar snapshot matching `FsmState.init`. -/
def FsmSnap.init : FsmSnap where
  st := 0
  idx := Goldilocks.zero
  j := Goldilocks.zero
  a0 := Goldilocks.zero
  a1 := Goldilocks.zero
  e0 := Goldilocks.zero
  mem0 := fun _ => Goldilocks.zero

/-- Scalar projection of a full `Hop4Air.FsmState`. -/
def FsmSnap.ofFsmState (s : FsmState) : FsmSnap where
  st := s.st
  idx := s.idx
  j := s.j
  a0 := s.a0
  a1 := s.a1
  e0 := s.e.c0
  mem0 := fun a => (s.mem a).c0

/-- Exact scalar transition relation satisfied by every non-halting (`Sum.inr`) step of
`Hop4Air.fsmStep` across all 39 opcodes (`0..38`). -/
def FsmScalarStep (memSize : ℕ) (entry : PhaseEntry) (s s' : FsmSnap) : Prop :=
  let addrScaled := (entry.p0.add (entry.p1.mul s.a0)).toNat
  match entry.op with
  | 0 => -- opMLoadE
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.mem0 addrScaled ∧ s'.mem0 = s.mem0
  | 1 => -- opMLoadY
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 2 => -- opMStoreE
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧
    s'.mem0 = fun a => if a = addrScaled then s.e0 else s.mem0 a
  | 3 => -- opMLoadA0
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.mem0 addrScaled ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 4 => -- opMLinMem
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0.add (entry.p2.mul (s.mem0 addrScaled)) ∧ s'.mem0 = s.mem0
  | 5 => -- opMStoreImm
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧
    s'.mem0 = fun a => if a = addrScaled then entry.p2 else s.mem0 a
  | 6 => -- opMRegLin
    let rSel := entry.p0.toNat
    rSel < 4 ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = (s.a0.add entry.p2).add (entry.p1.mul (match rSel with | 0 => s.idx | 1 => s.j | 2 => s.a0 | _ => s.a1)) ∧
    s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 7 => -- opMHorner
    (entry.p0.add s.j).toNat < memSize ∧ s'.idx = s.idx ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0 ∧
    ((s.j = Goldilocks.zero ∧ s'.st = entry.nxt ∧ s'.j = Goldilocks.zero) ∨
     (s.j ≠ Goldilocks.zero ∧ s'.st = s.st ∧ s'.j = s.j.sub Goldilocks.one))
  | 8 => -- opMFoldPair
    (entry.p0.add s.a0).toNat < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 9 => -- opMPwTerm
    (entry.p0.add s.j).toNat < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧
    s'.j = s.j.add Goldilocks.one ∧ s'.a0 = Goldilocks.zero ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 10 => -- opMYSq
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 11 => -- opMBrEq
    s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0 ∧
    ((s.a0 = entry.p1 ∧ s'.st = entry.p2.toNat) ∨ (s.a0 ≠ entry.p1 ∧ s'.st = entry.nxt))
  | 12 => -- opMrkLeafR0Even
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧
    s'.j = s.j.add Goldilocks.one ∧ s'.a0 = s.a0.add Goldilocks.one ∧ s'.e0 = s.e0 ∧
    (∀ a, a ≠ addrScaled → s'.mem0 a = s.mem0 a)
  | 13 => -- opMrkLeafR0Odd
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧
    s'.j = s.j.add Goldilocks.one ∧ s'.a0 = s.a0.add Goldilocks.one ∧ s'.a1 = s.a1 ∧
    (∀ a, a ≠ addrScaled → s'.mem0 a = s.mem0 a)
  | 14 => -- opMrkAssertE0
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 15 => -- opMMulMem
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 16 => -- opMrkInv
    addrScaled < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 17 => -- opFsmHaltAccept
    False
  | 18 => -- opFsmRetA0
    s'.st = s.a0.toNat ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 19 => -- opChPubIo
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 20 => -- opChB2Call
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 21 => -- opChStoreA0
    entry.p0.toNat < memSize ∧ s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    s'.a0 = s.a0.add entry.p2 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧
    s'.mem0 = fun a => if a = entry.p0.toNat then s.a0.add entry.p2 else s.mem0 a
  | 22 => -- opChB2ReadOut
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 23 => -- opChPackValPair
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0.add Goldilocks.one ∧
    s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 24 => -- opChPackU32Pair
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0.add Goldilocks.one ∧
    s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 25 => -- opChSplitU64
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0 ∧
    ((entry.p0.toNat = splitModeU32 ∧ s'.a0 = Goldilocks.ofNat (s.a0.toNat % 2 ^ 32) ∧ s'.a1 = Goldilocks.ofNat (s.a0.toNat / 2 ^ 32)) ∨
     (entry.p0.toNat = splitModeByte ∧ s'.a0 = Goldilocks.ofNat (s.a0.toNat % 256) ∧ s'.a1 = Goldilocks.ofNat (s.a0.toNat / 256)) ∨
     (entry.p0.toNat = splitModeBit ∧ s'.a0 = Goldilocks.ofNat (s.a0.toNat % 2) ∧ s'.a1 = Goldilocks.ofNat (s.a0.toNat / 2)))
  | 26 => -- opChMrkMergeInt
    s'.st = entry.nxt ∧ s'.idx = s.idx.add Goldilocks.one ∧ s'.j = s.j.sub Goldilocks.one ∧
    s'.a0 = s.idx ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 27 => -- opChMrkMergeSib0
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 28 => -- opChMrkMergeSib1
    s'.st = entry.nxt ∧ s'.idx = s.idx.add Goldilocks.one ∧ s'.j = s.j ∧
    s'.a0 = s.idx ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 29 => -- opChMrkMarkNode
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧
    ∃ sV : Goldilocks, sV.toNat < 4096 ∧ (entry.p0.add sV).toNat < memSize ∧
      ∀ a, a ≠ (entry.p0.add sV).toNat → s'.mem0 a = s.mem0 a
  | 30 => -- opChDagPush
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 31 => -- opChDagPop
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 32 => -- opChERotate
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.e0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0
  | 33 => -- opChMovIdx
    s'.st = entry.nxt ∧ s'.idx = s.a0 ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 34 => -- opChMovJ
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.a0 ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 35 => -- opChMovA1
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a0 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 36 => -- opChWitA0
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | 37 => -- opChSetE0
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.a0 ∧ s'.mem0 = s.mem0
  | 38 => -- opChGetE0
    s'.st = entry.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.e0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0
  | _ => False

/-- Every non-halting step of `Hop4Air.fsmStep` satisfies `FsmScalarStep`. -/
theorem fsmScalarStep_of_fsmStep {pubIo : PubIoMap} {memSize : ℕ} {tape : FsmTape}
    {entry : PhaseEntry} {s s' : FsmState}
    (h : fsmStep pubIo memSize tape entry s = some (Sum.inr s')) :
    FsmScalarStep memSize entry (FsmSnap.ofFsmState s) (FsmSnap.ofFsmState s') := by
  unfold fsmStep at h
  by_cases hstep : s.step ≥ 2 ^ 24
  · simp only [hstep, ↓reduceIte] at h; cases h
  simp only [hstep, ↓reduceIte] at h
  rcases entry with ⟨op, p0, p1, p2, nxt⟩
  unfold FsmScalarStep FsmSnap.ofFsmState
  dsimp only at h ⊢
  match op with
  | 0 =>
    simp only [opMLoadE, Nat.reduceBEq, ↓reduceIte] at h
    split_ifs at h with ha; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 1 =>
    simp only [opMLoadE, opMLoadY, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 2 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h
    refine ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    funext a; by_cases hEq : a = (p0.add (p1.mul s.a0)).toNat <;> simp [hEq]
  | 3 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 4 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h
    refine ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    show (s.e.add ((GoldilocksExt5.embed p2).mul (s.mem _))).c0 = _
    unfold GoldilocksExt5.add; dsimp only; rw [ext5_embed_mul_c0]
  | 5 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; dsimp only
    refine ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    funext a; by_cases hEq : a = (p0.add (p1.mul s.a0)).toNat
    · rw [beq_iff_eq.mpr hEq]; simp only [hEq, ↓reduceIte]; rfl
    · rw [beq_false_of_ne hEq]; simp only [hEq, Bool.false_eq_true, ↓reduceIte]
  | 6 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hr; cases h; dsimp only
    refine ⟨Nat.lt_of_not_le hr, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    congr 2
  | 7 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hj
    · cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, Or.inl ⟨(Goldilocks.beq_iff _ _).mp hj, rfl, rfl⟩⟩
    · cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, Or.inr ⟨fun hEq => hj ((Goldilocks.beq_iff _ _).mpr hEq), rfl, rfl⟩⟩
  | 8 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 9 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 10 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 11 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hbr
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨(Goldilocks.beq_iff _ _).mp hbr, rfl⟩⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨fun hEq => hbr ((Goldilocks.beq_iff _ _).mpr hEq), rfl⟩⟩
  | 12 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h
    refine ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, fun a hne => ?_⟩; simp [beq_false_of_ne hne]
  | 13 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hpk; cases h
    refine ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, fun a hne => ?_⟩; simp [beq_false_of_ne hne]
  | 14 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with he0; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 15 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 16 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hinv; cases h; exact ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 17 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h
  | 18 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 19 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases hpub : pubIo (p0.add s.j).toNat with
    | none => rw [hpub] at h; cases h
    | some q => rw [hpub] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 20 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | 21 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h; dsimp only
    refine ⟨Nat.lt_of_not_le ha, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    funext a; by_cases hEq : a = p0.toNat
    · rw [beq_iff_eq.mpr hEq]; simp only [hEq, ↓reduceIte, GoldilocksExt5.embed]
    · rw [beq_false_of_ne hEq]; simp only [hEq, Bool.false_eq_true, ↓reduceIte]
  | 22 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 23 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 24 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 25 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hm1 hm2 hm3
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨beq_iff_eq.mp hm1, rfl, rfl⟩⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨beq_iff_eq.mp hm2, rfl, rfl⟩)⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨beq_iff_eq.mp hm3, rfl, rfl⟩)⟩
  | 26 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 27 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 28 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | 29 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha; cases h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at ha
    refine ⟨rfl, rfl, rfl, tape.witScalar s.step, ha.1, ha.2, fun a hne => ?_⟩
    simp [beq_false_of_ne hne]
  | 30 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 31 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 32 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 33 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 34 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 35 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 36 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 37 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 38 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, opChGetE0,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 39 =>
    simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin, opMHorner,
      opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd, opMrkAssertE0,
      opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call, opChStoreA0,
      opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64, opChMrkMergeInt,
      opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush, opChDagPop, opChERotate,
      opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, opChGetE0] at h
    have hne : ∀ k < 39, (n + 39 == k) = false := fun k hk => beq_false_of_ne (by omega)
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
      hne 9 (by decide), hne 10 (by decide), hne 11 (by decide), hne 12 (by decide),
      hne 13 (by decide), hne 14 (by decide), hne 15 (by decide), hne 16 (by decide),
      hne 17 (by decide), hne 18 (by decide), hne 19 (by decide), hne 20 (by decide),
      hne 21 (by decide), hne 22 (by decide), hne 23 (by decide), hne 24 (by decide),
      hne 25 (by decide), hne 26 (by decide), hne 27 (by decide), hne 28 (by decide),
      hne 29 (by decide), hne 30 (by decide), hne 31 (by decide), hne 32 (by decide),
      hne 33 (by decide), hne 34 (by decide), hne 35 (by decide), hne 36 (by decide),
      hne 37 (by decide), hne 38 (by decide), Bool.false_eq_true, ↓reduceIte] at h
    cases h

/-! ## 2. Depth-11 Binary Map (`BinMap`) & Abstract Domain (`ValDom`, `AbsState`) -/

/-- Persistent binary trie for `O(11)` kernel-reducible lookups & updates on indices `< 2048`. -/
inductive BinMap (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : BinMap α)
  deriving Inhabited

namespace BinMap

def getAux {α : Type} : ℕ → BinMap α → ℕ → Option α
  | _, .empty, _ => none
  | 0, .leaf v, _ => some v
  | 0, .node _ _, _ => none
  | _ + 1, .leaf _, _ => none
  | d + 1, .node l r, k =>
    if k % 2 == 0 then getAux d l (k / 2) else getAux d r (k / 2)

def setAux {α : Type} : ℕ → BinMap α → ℕ → α → BinMap α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, k, v =>
    if k % 2 == 0 then .node (setAux d .empty (k / 2) v) .empty
    else .node .empty (setAux d .empty (k / 2) v)
  | d + 1, .leaf _, k, v =>
    if k % 2 == 0 then .node (setAux d .empty (k / 2) v) .empty
    else .node .empty (setAux d .empty (k / 2) v)
  | d + 1, .node l r, k, v =>
    if k % 2 == 0 then .node (setAux d l (k / 2) v) r
    else .node l (setAux d r (k / 2) v)

@[inline] def get {α : Type} (m : BinMap α) (k : ℕ) : Option α := getAux 11 m k
@[inline] def set {α : Type} (m : BinMap α) (k : ℕ) (v : α) : BinMap α := setAux 11 m k v

end BinMap

/-- Maximum tracked interval upper bound (strictly `≪ Goldilocks.order`, eliminating wraparound). -/
abbrev maxBound : ℕ := 100000

/-- The 17 tracked scalar RAM slots. -/
inductive SlotId where
  | s373 | s374 | s375 | s383 | s560 | s561 | s567 | s568 | s569
  | s570 | s571 | s574 | s575 | s576 | s579 | s589 | s595
  deriving DecidableEq, Repr, Inhabited

def SlotId.all : List SlotId :=
  [.s373, .s374, .s375, .s383, .s560, .s561, .s567, .s568, .s569,
   .s570, .s571, .s574, .s575, .s576, .s579, .s589, .s595]

theorem SlotId.mem_all (sl : SlotId) : sl ∈ SlotId.all := by cases sl <;> decide

def SlotId.toNat : SlotId → ℕ
  | .s373 => 373 | .s374 => 374 | .s375 => 375 | .s383 => 383 | .s560 => 560
  | .s561 => 561 | .s567 => 567 | .s568 => 568 | .s569 => 569 | .s570 => 570
  | .s571 => 571 | .s574 => 574 | .s575 => 575 | .s576 => 576 | .s579 => 579
  | .s589 => 589 | .s595 => 595

def SlotId.ofNat? : ℕ → Option SlotId
  | 373 => some .s373 | 374 => some .s374 | 375 => some .s375 | 383 => some .s383
  | 560 => some .s560 | 561 => some .s561 | 567 => some .s567 | 568 => some .s568
  | 569 => some .s569 | 570 => some .s570 | 571 => some .s571 | 574 => some .s574
  | 575 => some .s575 | 576 => some .s576 | 579 => some .s579 | 589 => some .s589
  | 595 => some .s595 | _ => none

theorem SlotId.ofNat?_eq_some {n : ℕ} {sl : SlotId} (h : SlotId.ofNat? n = some sl) :
    sl.toNat = n := by
  unfold SlotId.ofNat? at h; split at h <;> cases h <;> rfl

theorem SlotId.ofNat?_eq_none {n : ℕ} (h : SlotId.ofNat? n = none) (sl : SlotId) :
    sl.toNat ≠ n := by
  intro heq; subst heq; cases sl <;> cases h

theorem SlotId.toNat_inj {a b : SlotId} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Bit index in the 21-bit modification bitmask (`0..16` tracked slots, `17..20` RA slots `370,371,372,377`). -/
def slotBitOfNat? : ℕ → Option ℕ
  | 373 => some 0  | 374 => some 1  | 375 => some 2  | 383 => some 3  | 560 => some 4
  | 561 => some 5  | 567 => some 6  | 568 => some 7  | 569 => some 8  | 570 => some 9
  | 571 => some 10 | 574 => some 11 | 575 => some 12 | 576 => some 13 | 579 => some 14
  | 589 => some 15 | 595 => some 16 | 370 => some 17 | 371 => some 18 | 372 => some 19
  | 377 => some 20 | _ => none

/-- Pure native-arithmetic bit test (`Nat.pow`, `Nat.div`, `Nat.mod` — all C++ kernel primitives,
avoiding `WellFounded.fix` inside `Nat.shiftRight`/`Nat.land`!). -/
@[inline] def hasBit (mask bit : ℕ) : Bool := (mask / 2 ^ bit) % 2 == 1

/-- Check every bit `0..k-1` set in `a` is also set in `b`, using pure `Nat.div 2` / `Nat.mod 2`. -/
def subMaskBits : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b =>
    if a == 0 then true
    else (!(a % 2 == 1) || b % 2 == 1) && subMaskBits k (a / 2) (b / 2)

/-- Bitmask subset test on 21-bit slot masks (`a ⊆ b`), short-circuiting on `a == b || a == 0`. -/
@[inline] def subMask (a b : ℕ) : Bool := a == b || a == 0 || subMaskBits 21 a b

def hasSlotBit (mask addr : ℕ) : Bool :=
  match slotBitOfNat? addr with
  | some b => hasBit mask b
  | none => true

theorem slotBitOfNat?_lt_21 {addr b : ℕ} (h : slotBitOfNat? addr = some b) : b < 21 := by
  unfold slotBitOfNat? at h; split at h <;> cases h <;> decide

theorem slotBitOfNat?_SlotId (sl : SlotId) : ∃ b, slotBitOfNat? sl.toNat = some b := by
  cases sl <;> exact ⟨_, rfl⟩

theorem subMaskBits_hasBit {k a b bit : ℕ} (hbit : bit < k)
    (hs : subMaskBits k a b = true) (ha : (a / 2 ^ bit) % 2 = 1) :
    (b / 2 ^ bit) % 2 = 1 := by
  induction k generalizing a b bit with
  | zero => omega
  | succ k ih =>
    unfold subMaskBits at hs
    by_cases ha0 : a = 0
    · rw [ha0, Nat.zero_div, Nat.zero_mod] at ha; omega
    · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
      cases bit with
      | zero =>
        simp only [Nat.pow_zero, Nat.div_one] at ha ⊢
        rcases hs.1 with hne | hb
        · simp [ha] at hne
        · exact hb
      | succ bit' =>
        have hdiv : ∀ n, n / 2 ^ (bit' + 1) = (n / 2) / 2 ^ bit' := fun n => by
          rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
        rw [hdiv] at ha ⊢
        exact ih (by omega) hs.2 ha

theorem subMask_hasBit {a b bit : ℕ} (hbit : bit < 21)
    (hs : subMask a b = true) (ha : hasBit a bit = true) :
    hasBit b bit = true := by
  unfold subMask hasBit at *
  simp only [Bool.or_eq_true, beq_iff_eq] at hs ha ⊢
  rcases hs with (rfl | rfl) | hbits
  · exact ha
  · rw [Nat.zero_div, Nat.zero_mod] at ha; omega
  · exact subMaskBits_hasBit hbit hbits ha

theorem subMask_hasSlotBit {a b addr : ℕ} (hs : subMask a b = true) (ha : hasSlotBit a addr = true) :
    hasSlotBit b addr = true := by
  unfold hasSlotBit at *
  cases h : slotBitOfNat? addr with
  | none => rfl
  | some bit => rw [h] at ha; exact subMask_hasBit (slotBitOfNat?_lt_21 h) hs ha

theorem subMaskBits_of_forall {k a b : ℕ}
    (h : ∀ bit < k, (a / 2 ^ bit) % 2 = 1 → (b / 2 ^ bit) % 2 = 1) :
    subMaskBits k a b = true := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    unfold subMaskBits
    by_cases ha0 : a = 0
    · simp [ha0]
    · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨?_, ih fun bit hbit ha' => ?_⟩
      · by_cases hm : a % 2 = 1
        · right; have h0 := h 0 (by omega); simp only [Nat.pow_zero, Nat.div_one] at h0; exact h0 hm
        · left; simp [hm]
      · have hdiv : ∀ n, n / 2 ^ (bit + 1) = (n / 2) / 2 ^ bit := fun n => by
          rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
        rw [← hdiv] at ha' ⊢
        exact h (bit + 1) (by omega) ha'

theorem subMask_trans {a b c : ℕ} (h1 : subMask a b = true) (h2 : subMask b c = true) :
    subMask a c = true := by
  unfold subMask
  simp only [Bool.or_eq_true, beq_iff_eq]
  right
  exact subMaskBits_of_forall fun bit hbit ha =>
    beq_iff_eq.mp (subMask_hasBit hbit h2 (subMask_hasBit hbit h1 (beq_iff_eq.mpr ha)))

/-- Abstract value domain: single interval `[lo, hi]`, disjoint mid+high union `[lM, hM] ∪ [lH, hH]`
(with `384 ≤ lM ≤ hM ≤ 559` and `596 ≤ lH ≤ hH ≤ maxBound`), or `top`. -/
inductive ValDom where
  | iv (lo hi : ℕ)
  | mh (lM hM lH hH : ℕ)
  | top
  deriving DecidableEq, Repr, Inhabited

/-- Concrete semantics of `ValDom` on `Goldilocks` values (`toNat ∈ [0, glP)`). -/
def SatVal (v : ValDom) (x : Goldilocks) : Prop :=
  match v with
  | .top => True
  | .iv lo hi => lo ≤ x.toNat ∧ x.toNat ≤ hi ∧ hi ≤ maxBound
  | .mh lM hM lH hH =>
    ((lM ≤ x.toNat ∧ x.toNat ≤ hM) ∨ (lH ≤ x.toNat ∧ x.toNat ≤ hH)) ∧
    384 ≤ lM ∧ hM ≤ 559 ∧ 596 ≤ lH ∧ hH ≤ maxBound

def leVal (a b : ValDom) : Bool :=
  match a, b with
  | _, .top => true
  | .top, _ => false
  | .iv l1 h1, .iv l2 h2 => decide (l2 ≤ l1 ∧ h1 ≤ h2 ∧ h2 ≤ maxBound)
  | .iv l1 h1, .mh lM hM lH hH =>
    decide (384 ≤ lM ∧ hM ≤ 559 ∧ 596 ≤ lH ∧ hH ≤ maxBound ∧
      ((lM ≤ l1 ∧ h1 ≤ hM) ∨ (lH ≤ l1 ∧ h1 ≤ hH)))
  | .mh lM1 hM1 lH1 hH1, .mh lM2 hM2 lH2 hH2 =>
    decide (384 ≤ lM2 ∧ hM2 ≤ 559 ∧ 596 ≤ lH2 ∧ hH2 ≤ maxBound ∧
      lM2 ≤ lM1 ∧ hM1 ≤ hM2 ∧ lH2 ≤ lH1 ∧ hH1 ≤ hH2)
  | .mh _ _ _ _, .iv _ _ => false

def joinVal (a b : ValDom) : ValDom :=
  match a, b with
  | .top, _ | _, .top => .top
  | .iv l1 h1, .iv l2 h2 =>
    if 384 ≤ l1 && h1 ≤ 559 && 596 ≤ l2 && h2 ≤ maxBound then .mh l1 h1 l2 h2
    else if 384 ≤ l2 && h2 ≤ 559 && 596 ≤ l1 && h1 ≤ maxBound then .mh l2 h2 l1 h1
    else if max h1 h2 ≤ maxBound then .iv (min l1 l2) (max h1 h2) else .top
  | .mh lM hM lH hH, .iv l h =>
    if 384 ≤ l && h ≤ 559 then .mh (min lM l) (max hM h) lH hH
    else if 596 ≤ l && h ≤ maxBound then .mh lM hM (min lH l) (max hH h)
    else .top
  | .iv l h, .mh lM hM lH hH =>
    if 384 ≤ l && h ≤ 559 then .mh (min lM l) (max hM h) lH hH
    else if 596 ≤ l && h ≤ maxBound then .mh lM hM (min lH l) (max hH h)
    else .top
  | .mh lM1 hM1 lH1 hH1, .mh lM2 hM2 lH2 hH2 =>
    .mh (min lM1 lM2) (max hM1 hM2) (min lH1 lH2) (max hH1 hH2)

def addVal (a b : ValDom) : ValDom :=
  match a, b with
  | .iv l1 h1, .iv l2 h2 => if h1 + h2 ≤ maxBound then .iv (l1 + l2) (h1 + h2) else .top
  | .mh lM hM lH hH, .iv l h =>
    if 384 ≤ lM && hM + h ≤ 559 && 596 ≤ lH && hH + h ≤ maxBound then
      .mh (lM + l) (hM + h) (lH + l) (hH + h)
    else .top
  | .iv l h, .mh lM hM lH hH =>
    if 384 ≤ lM && hM + h ≤ 559 && 596 ≤ lH && hH + h ≤ maxBound then
      .mh (lM + l) (hM + h) (lH + l) (hH + h)
    else .top
  | _, _ => .top

def mulVal (a : ValDom) (c : ℕ) : ValDom :=
  if c == 0 then .iv 0 0
  else match a with
    | .iv l h => if h * c ≤ maxBound then .iv (l * c) (h * c) else .top
    | _ => .top

/-- Static predicate: every concrete address in `v` is strictly disjoint from all 21 tracked+RA
slots (`{370..375, 377, 383, 560, 561, 567..571, 574..576, 579, 589, 595}`) and `≤ maxBound < glP`. -/
def safeAddrVal (v : ValDom) : Bool :=
  match v with
  | .top => false
  | .mh lM hM lH hH => decide (384 ≤ lM ∧ hM ≤ 559 ∧ 596 ≤ lH ∧ hH ≤ maxBound)
  | .iv l h =>
    decide (h ≤ maxBound ∧
      ((1 ≤ l ∧ h ≤ 369) ∨ (384 ≤ l ∧ h ≤ 559) ∨ (580 ≤ l ∧ h ≤ 588) ∨ 596 ≤ l))

theorem satVal_of_le {a b : ValDom} {x : Goldilocks} (hle : leVal a b = true)
    (ha : SatVal a x) : SatVal b x := by
  cases a <;> cases b <;> simp [leVal, SatVal] at hle ha ⊢ <;> omega

theorem satVal_add {a b : ValDom} {x y : Goldilocks}
    (ha : SatVal a x) (hb : SatVal b y) : SatVal (addVal a b) (x.add y) := by
  cases a <;> cases b <;> simp only [addVal, SatVal] at ha hb ⊢
  · split_ifs with h
    · have hlt : x.toNat + y.toNat < glP := by unfold glP maxBound at *; rw [Goldilocks.order]; omega
      rw [gl_toNat_add_of_lt hlt]; omega
    · trivial
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt : x.toNat + y.toNat < glP := by unfold glP maxBound at *; rw [Goldilocks.order]; omega
      rw [gl_toNat_add_of_lt hlt]
      rcases hb.1 with hb1 | hb2 <;> refine ⟨?_, by omega, by omega, by omega, by omega⟩
      · left; omega
      · right; omega
    · trivial
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt : x.toNat + y.toNat < glP := by unfold glP maxBound at *; rw [Goldilocks.order]; omega
      rw [gl_toNat_add_of_lt hlt]
      rcases ha.1 with ha1 | ha2 <;> refine ⟨?_, by omega, by omega, by omega, by omega⟩
      · left; omega
      · right; omega
    · trivial

theorem satVal_mul {a : ValDom} {x c : Goldilocks}
    (ha : SatVal a x) : SatVal (mulVal a c.toNat) (c.mul x) := by
  unfold mulVal
  by_cases hc0 : c.toNat = 0
  · simp only [hc0, beq_self_eq_true, ↓reduceIte, SatVal]
    have hlt : c.toNat * x.toNat < glP := by rw [hc0, Nat.zero_mul, glP_val]; decide
    rw [gl_toNat_mul_of_lt hlt, hc0, Nat.zero_mul]; decide
  · simp only [beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte]
    cases a with
    | top => trivial
    | mh _ _ _ _ => trivial
    | iv l h =>
      simp only [SatVal] at ha ⊢
      split_ifs with hb
      · have hmul : x.toNat * c.toNat ≤ h * c.toNat := Nat.mul_le_mul_right c.toNat ha.2.1
        have hlt : c.toNat * x.toNat < glP := by
          rw [Nat.mul_comm]; unfold glP maxBound at *; rw [Goldilocks.order]; omega
        rw [gl_toNat_mul_of_lt hlt]
        exact ⟨calc l * c.toNat ≤ x.toNat * c.toNat := Nat.mul_le_mul_right c.toNat ha.1
                  _ = c.toNat * x.toNat := Nat.mul_comm _ _,
               calc c.toNat * x.toNat = x.toNat * c.toNat := Nat.mul_comm _ _
                  _ ≤ h * c.toNat := hmul,
               hb⟩
      · trivial

theorem safeAddrVal_disjoint {v : ValDom} {x : Goldilocks}
    (hsafe : safeAddrVal v = true) (hv : SatVal v x) :
    slotBitOfNat? x.toNat = none := by
  cases v with
  | top => simp [safeAddrVal] at hsafe
  | mh lM hM lH hH =>
    simp only [safeAddrVal, decide_eq_true_eq] at hsafe
    simp only [SatVal] at hv
    have hne : x.toNat ∉ [370, 371, 372, 373, 374, 375, 377, 383, 560, 561, 567, 568, 569, 570, 571, 574, 575, 576, 579, 589, 595] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    unfold slotBitOfNat?; split <;> simp_all
  | iv l h =>
    simp only [safeAddrVal, decide_eq_true_eq] at hsafe
    simp only [SatVal] at hv
    have hne : x.toNat ∉ [370, 371, 372, 373, 374, 375, 377, 383, 560, 561, 567, 568, 569, 570, 571, 574, 575, 576, 579, 589, 595] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    unfold slotBitOfNat?; split <;> simp_all

/-- Relational ordering between `mem[567]` and `mem[568]` (`1721` sumcheck loop). -/
inductive Ord567 where | none | le | lt deriving DecidableEq, Repr, Inhabited

/-- Relational bound on `mem[561]` (`ALL_ALPHAS_LEN`) in main WHIR round loop. -/
inductive Rel561 where | none | r0 | r_i0 | r_i0p1 | r_p3 | f_i0 | f_i0p1 deriving DecidableEq, Repr, Inhabited

/-- Relational bound on `mem[374]` in `sub 1012` (`readPubIo` 4×4 loop). -/
inductive Rel374 where | none | s0 | s_i1 | s_i1p1 | s_p4 deriving DecidableEq, Repr, Inhabited

/-- Relational bound on `mem[569]` in main Merkle leaf loop (`638..712`). -/
inductive Rel569 where | none | l0 | lp16 deriving DecidableEq, Repr, Inhabited

/-- Subroutine entry prologue save phase (`L=1` saves `370 → 569`, `L=4` saves `372 → 377`). -/
inductive SavePhase where | s0 | s1 | s2 | unk deriving DecidableEq, Repr, Inhabited

/-- Subroutine return postcondition tag (1-pass verified at every `opFsmRetA0`). -/
inductive PostTag where | none | m383Zero | m383Le32 | m374LtMem | m560Le deriving DecidableEq, Repr, Inhabited

/-- Push-block loop template kind. -/
inductive PushKind where | single | jLoop | m570Loop deriving DecidableEq, Repr, Inhabited

def leOrd567 : Ord567 → Ord567 → Bool
  | _, .none => true | .lt, .le => true | a, b => a == b

def joinOrd567 : Ord567 → Ord567 → Ord567
  | .lt, .le | .le, .lt => .le | a, b => if a == b then a else .none

def leRel569 : Rel569 → Rel569 → Bool
  | _, .none => true | .l0, .lp16 => true | a, b => a == b

def joinRel569 : Rel569 → Rel569 → Rel569
  | .l0, .lp16 | .lp16, .l0 => .lp16 | a, b => if a == b then a else .none

def leSavePhase : SavePhase → SavePhase → Bool
  | _, .unk => true | a, b => a == b

def joinSavePhase (a b : SavePhase) : SavePhase := if a == b then a else .unk

def leOpt {α : Type} [DecidableEq α] : Option α → Option α → Bool
  | _, none => true | some a, some b => a == b | none, some _ => false

def joinOpt {α : Type} [DecidableEq α] (a b : Option α) : Option α :=
  if a == b then a else none

/-- Complete zero-lookback abstract state at a single `WhirVerFsm` program point. -/
structure AbsState where
  idx : ValDom := .top
  j : ValDom := .top
  a0 : ValDom := .top
  a1 : ValDom := .top
  m373 : ValDom := .top
  m374 : ValDom := .top
  m375 : ValDom := .top
  m383 : ValDom := .top
  m560 : ValDom := .top
  m561 : ValDom := .top
  m567 : ValDom := .top
  m568 : ValDom := .top
  m569 : ValDom := .top
  m570 : ValDom := .top
  m571 : ValDom := .top
  m574 : ValDom := .top
  m575 : ValDom := .top
  m576 : ValDom := .top
  m579 : ValDom := .top
  m589 : ValDom := .top
  m595 : ValDom := .top
  e568 : Bool := false
  diff568 : Bool := false
  a0diff568 : Bool := false
  ev383 : Bool := false
  a0Nz : Bool := false
  nz595 : Bool := false
  a1Div595 : Bool := false
  a0Div595 : Bool := false
  a0IdxM1 : Bool := false
  a0Diff575 : Bool := false
  a1Eq373 : Bool := false
  a0Sum373 : Bool := false
  a0Sum973 : Bool := false
  a0EqJ : Bool := false
  a0EqJP1 : Bool := false
  jEq570 : Bool := false
  a0EqRet : Bool := false
  a0Slot : Option SlotId := none
  ord567 : Ord567 := .none
  rel561 : Rel561 := .none
  rel374 : Rel374 := .none
  rel569 : Rel569 := .none
  a0Le569 : Option ℕ := none
  sp : SavePhase := .s2
  deriving DecidableEq, Repr, Inhabited

def AbsState.topState : AbsState := {}

def AbsState.initMain : AbsState :=
  { idx := .iv 0 0, j := .iv 0 0, a0 := .iv 0 0, a1 := .iv 0 0,
    m373 := .iv 0 0, m374 := .iv 0 0, m375 := .iv 0 0, m383 := .iv 0 0,
    m560 := .iv 0 0, m561 := .iv 0 0, m567 := .iv 0 0, m568 := .iv 0 0,
    m569 := .iv 0 0, m570 := .iv 0 0, m571 := .iv 0 0, m574 := .iv 0 0,
    m575 := .iv 0 0, m576 := .iv 0 0, m579 := .iv 0 0, m589 := .iv 0 0,
    m595 := .iv 0 0, ev383 := true, a0EqJ := true, sp := .s2 }

def AbsState.getSlot (s : AbsState) : SlotId → ValDom
  | .s373 => s.m373 | .s374 => s.m374 | .s375 => s.m375 | .s383 => s.m383 | .s560 => s.m560
  | .s561 => s.m561 | .s567 => s.m567 | .s568 => s.m568 | .s569 => s.m569 | .s570 => s.m570
  | .s571 => s.m571 | .s574 => s.m574 | .s575 => s.m575 | .s576 => s.m576 | .s579 => s.m579
  | .s589 => s.m589 | .s595 => s.m595

def AbsState.setSlot (s : AbsState) (sl : SlotId) (v : ValDom) : AbsState :=
  match sl with
  | .s373 => { s with m373 := v } | .s374 => { s with m374 := v } | .s375 => { s with m375 := v }
  | .s383 => { s with m383 := v } | .s560 => { s with m560 := v } | .s561 => { s with m561 := v }
  | .s567 => { s with m567 := v } | .s568 => { s with m568 := v } | .s569 => { s with m569 := v }
  | .s570 => { s with m570 := v } | .s571 => { s with m571 := v } | .s574 => { s with m574 := v }
  | .s575 => { s with m575 := v } | .s576 => { s with m576 := v } | .s579 => { s with m579 := v }
  | .s589 => { s with m589 := v } | .s595 => { s with m595 := v }

theorem AbsState.getSlot_setSlot (s : AbsState) (sl1 sl2 : SlotId) (v : ValDom) :
    (s.setSlot sl1 v).getSlot sl2 = if sl2 = sl1 then v else s.getSlot sl2 := by
  cases sl1 <;> cases sl2 <;> rfl

def leState (a b : AbsState) : Bool :=
  leVal a.idx b.idx && leVal a.j b.j && leVal a.a0 b.a0 && leVal a.a1 b.a1 &&
  leVal a.m373 b.m373 && leVal a.m374 b.m374 && leVal a.m375 b.m375 && leVal a.m383 b.m383 &&
  leVal a.m560 b.m560 && leVal a.m561 b.m561 && leVal a.m567 b.m567 && leVal a.m568 b.m568 &&
  leVal a.m569 b.m569 && leVal a.m570 b.m570 && leVal a.m571 b.m571 && leVal a.m574 b.m574 &&
  leVal a.m575 b.m575 && leVal a.m576 b.m576 && leVal a.m579 b.m579 && leVal a.m589 b.m589 &&
  leVal a.m595 b.m595 &&
  (!b.e568 || a.e568) && (!b.diff568 || a.diff568) && (!b.a0diff568 || a.a0diff568) &&
  (!b.ev383 || a.ev383) && (!b.a0Nz || a.a0Nz) && (!b.nz595 || a.nz595) &&
  (!b.a1Div595 || a.a1Div595) && (!b.a0Div595 || a.a0Div595) && (!b.a0IdxM1 || a.a0IdxM1) &&
  (!b.a0Diff575 || a.a0Diff575) && (!b.a1Eq373 || a.a1Eq373) && (!b.a0Sum373 || a.a0Sum373) &&
  (!b.a0Sum973 || a.a0Sum973) && (!b.a0EqJ || a.a0EqJ) && (!b.a0EqJP1 || a.a0EqJP1) &&
  (!b.jEq570 || a.jEq570) && (!b.a0EqRet || a.a0EqRet) &&
  leOpt a.a0Slot b.a0Slot && leOrd567 a.ord567 b.ord567 &&
  (b.rel561 == .none || a.rel561 == b.rel561) &&
  (b.rel374 == .none || a.rel374 == b.rel374) &&
  leRel569 a.rel569 b.rel569 && leOpt a.a0Le569 b.a0Le569 && leSavePhase a.sp b.sp

def joinState (a b : AbsState) : AbsState :=
  { idx := joinVal a.idx b.idx, j := joinVal a.j b.j, a0 := joinVal a.a0 b.a0, a1 := joinVal a.a1 b.a1,
    m373 := joinVal a.m373 b.m373, m374 := joinVal a.m374 b.m374, m375 := joinVal a.m375 b.m375,
    m383 := joinVal a.m383 b.m383, m560 := joinVal a.m560 b.m560, m561 := joinVal a.m561 b.m561,
    m567 := joinVal a.m567 b.m567, m568 := joinVal a.m568 b.m568, m569 := joinVal a.m569 b.m569,
    m570 := joinVal a.m570 b.m570, m571 := joinVal a.m571 b.m571, m574 := joinVal a.m574 b.m574,
    m575 := joinVal a.m575 b.m575, m576 := joinVal a.m576 b.m576, m579 := joinVal a.m579 b.m579,
    m589 := joinVal a.m589 b.m589, m595 := joinVal a.m595 b.m595,
    e568 := a.e568 && b.e568, diff568 := a.diff568 && b.diff568, a0diff568 := a.a0diff568 && b.a0diff568,
    ev383 := a.ev383 && b.ev383, a0Nz := a.a0Nz && b.a0Nz, nz595 := a.nz595 && b.nz595,
    a1Div595 := a.a1Div595 && b.a1Div595, a0Div595 := a.a0Div595 && b.a0Div595,
    a0IdxM1 := a.a0IdxM1 && b.a0IdxM1, a0Diff575 := a.a0Diff575 && b.a0Diff575,
    a1Eq373 := a.a1Eq373 && b.a1Eq373, a0Sum373 := a.a0Sum373 && b.a0Sum373,
    a0Sum973 := a.a0Sum973 && b.a0Sum973, a0EqJ := a.a0EqJ && b.a0EqJ,
    a0EqJP1 := a.a0EqJP1 && b.a0EqJP1, jEq570 := a.jEq570 && b.jEq570, a0EqRet := a.a0EqRet && b.a0EqRet,
    a0Slot := joinOpt a.a0Slot b.a0Slot, ord567 := joinOrd567 a.ord567 b.ord567,
    rel561 := if a.rel561 == b.rel561 then a.rel561 else .none,
    rel374 := if a.rel374 == b.rel374 then a.rel374 else .none,
    rel569 := joinRel569 a.rel569 b.rel569, a0Le569 := joinOpt a.a0Le569 b.a0Le569,
    sp := joinSavePhase a.sp b.sp }

/-- Return slot (`569, 370, 371, 377, 372`) for call levels `1..5` (`0` for `L=0`). -/
def retSlotOfLvl : ℕ → ℕ
  | 1 => 569 | 2 => 370 | 3 => 371 | 4 => 377 | 5 => 372 | _ => 0

/-- Entry call slot (`370, 371, 372`) written by caller when invoking levels `1..5`. -/
def entSlotOfLvl : ℕ → ℕ
  | 1 => 370 | 2 => 370 | 3 => 371 | 4 => 372 | 5 => 372 | _ => 0

/-- Concrete semantics of `AbsState` relative to the active call level `lvl` and active return
target `retTarget?` (`none` in `MAIN`, `some retSt` inside a subroutine). -/
def SatAbs (lvl : ℕ) (retTarget? : Option ℕ) (a : AbsState) (s : FsmSnap) : Prop :=
  SatVal a.idx s.idx ∧ SatVal a.j s.j ∧ SatVal a.a0 s.a0 ∧ SatVal a.a1 s.a1 ∧
  (∀ sl : SlotId, SatVal (a.getSlot sl) (s.mem0 sl.toNat)) ∧
  (a.e568 = true → s.e0 = s.mem0 568) ∧
  (a.diff568 = true → (s.e0 = Goldilocks.zero ↔ s.mem0 568 = s.mem0 567)) ∧
  (a.a0diff568 = true → (s.a0 = Goldilocks.zero ↔ s.mem0 568 = s.mem0 567)) ∧
  (a.ev383 = true → (s.mem0 383).toNat % 2 = 0) ∧
  (a.a0Nz = true → s.a0 ≠ Goldilocks.zero) ∧
  (a.nz595 = true → s.mem0 595 ≠ Goldilocks.zero) ∧
  (a.a1Div595 = true → s.a1.toNat = (s.mem0 595).toNat / 256) ∧
  (a.a0Div595 = true → s.a0.toNat = (s.mem0 595).toNat / 256) ∧
  (a.a0IdxM1 = true → s.idx.toNat = s.a0.toNat + 1 ∧ s.a0.toNat < maxBound) ∧
  (a.a0Diff575 = true → (s.a0 = Goldilocks.zero ↔ s.mem0 575 = s.idx)) ∧
  (a.a1Eq373 = true → s.a1 = s.mem0 373) ∧
  (a.a0Sum373 = true → s.a0 = (s.mem0 575).add (s.mem0 373)) ∧
  (a.a0Sum973 = true → s.a0 = ((s.mem0 575).add (s.mem0 373)).add s.idx) ∧
  (a.a0EqJ = true → s.a0 = s.j) ∧
  (a.a0EqJP1 = true → s.a0 = s.j.add Goldilocks.one) ∧
  (a.jEq570 = true → s.j = s.mem0 570) ∧
  (a.a0EqRet = true → ∀ r, retTarget? = some r → s.a0.toNat = r) ∧
  (∀ sl, a.a0Slot = some sl → s.a0 = s.mem0 sl.toNat) ∧
  (a.ord567 = .le → (s.mem0 567).toNat ≤ (s.mem0 568).toNat) ∧
  (a.ord567 = .lt → (s.mem0 567).toNat < (s.mem0 568).toNat) ∧
  (a.rel561 = .r0 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat) ∧
  (a.rel561 = .r_i0 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat + (s.mem0 570).toNat) ∧
  (a.rel561 = .r_i0p1 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat + (s.mem0 570).toNat + 1) ∧
  (a.rel561 = .r_p3 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat + 3) ∧
  (a.rel561 = .f_i0 → (s.mem0 561).toNat ≤ 18 + (s.mem0 570).toNat) ∧
  (a.rel561 = .f_i0p1 → (s.mem0 561).toNat ≤ 18 + (s.mem0 570).toNat + 1) ∧
  (a.rel374 = .s0 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat) ∧
  (a.rel374 = .s_i1 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat + (s.mem0 575).toNat) ∧
  (a.rel374 = .s_i1p1 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat + (s.mem0 575).toNat + 1) ∧
  (a.rel374 = .s_p4 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat + 4) ∧
  (a.rel569 = .l0 → (s.mem0 569).toNat ≤ 16 * (s.mem0 571).toNat) ∧
  (a.rel569 = .lp16 → (s.mem0 569).toNat ≤ 16 * ((s.mem0 571).toNat + 1)) ∧
  (∀ k, a.a0Le569 = some k → s.a0.toNat ≤ 16 * (s.mem0 571).toNat + k ∧ k ≤ 16) ∧
  (lvl > 0 → ∀ r, retTarget? = some r →
    (a.sp = .s0 → (s.mem0 (entSlotOfLvl lvl)).toNat = r) ∧
    (a.sp = .s1 → s.e0.toNat = r) ∧
    (a.sp = .s2 → (s.mem0 (retSlotOfLvl lvl)).toNat = r))

theorem satAbs_initMain : SatAbs 0 none AbsState.initMain FsmSnap.init := by
  have hz : Goldilocks.zero.toNat = 0 := rfl
  unfold SatAbs AbsState.initMain FsmSnap.init
  simp [SatVal, hz]
  intro sl; cases sl <;> simp [AbsState.getSlot]

theorem satAbs_of_le {lvl : ℕ} {ret? : Option ℕ} {a b : AbsState} {s : FsmSnap}
    (hle : leState a b = true) (ha : SatAbs lvl ret? a s) : SatAbs lvl ret? b s := by
  unfold leState at hle
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hle
  rcases hle with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
    h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩,
    hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hb9⟩, hb10⟩, hb11⟩, hb12⟩, hb13⟩, hb14⟩, hb15⟩,
    hb16⟩, hb17⟩, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho7⟩
  rcases ha with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  refine ⟨satVal_of_le h1 s1, satVal_of_le h2 s2, satVal_of_le h3 s3, satVal_of_le h4 s4,
    fun sl => ?_,
    fun h => b1 (hb1.resolve_left (by simp [h])),
    fun h => b2 (hb2.resolve_left (by simp [h])),
    fun h => b3 (hb3.resolve_left (by simp [h])),
    fun h => b4 (hb4.resolve_left (by simp [h])),
    fun h => b5 (hb5.resolve_left (by simp [h])),
    fun h => b6 (hb6.resolve_left (by simp [h])),
    fun h => b7 (hb7.resolve_left (by simp [h])),
    fun h => b8 (hb8.resolve_left (by simp [h])),
    fun h => b9 (hb9.resolve_left (by simp [h])),
    fun h => b10 (hb10.resolve_left (by simp [h])),
    fun h => b11 (hb11.resolve_left (by simp [h])),
    fun h => b12 (hb12.resolve_left (by simp [h])),
    fun h => b13 (hb13.resolve_left (by simp [h])),
    fun h => b14 (hb14.resolve_left (by simp [h])),
    fun h => b15 (hb15.resolve_left (by simp [h])),
    fun h => b16 (hb16.resolve_left (by simp [h])),
    fun h => b17 (hb17.resolve_left (by simp [h])),
    fun sl hs => ?_, fun h => ?_, fun h => ?_,
    fun h => r1 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r2 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r3 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r4 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r5 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r6 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => u1 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => u2 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => u3 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => u4 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => ?_, fun h => ?_, fun k hk => ?_, fun hl r hr => ?_⟩
  · cases sl
    · exact satVal_of_le h5 (ssl .s373)
    · exact satVal_of_le h6 (ssl .s374)
    · exact satVal_of_le h7 (ssl .s375)
    · exact satVal_of_le h8 (ssl .s383)
    · exact satVal_of_le h9 (ssl .s560)
    · exact satVal_of_le h10 (ssl .s561)
    · exact satVal_of_le h11 (ssl .s567)
    · exact satVal_of_le h12 (ssl .s568)
    · exact satVal_of_le h13 (ssl .s569)
    · exact satVal_of_le h14 (ssl .s570)
    · exact satVal_of_le h15 (ssl .s571)
    · exact satVal_of_le h16 (ssl .s574)
    · exact satVal_of_le h17 (ssl .s575)
    · exact satVal_of_le h18 (ssl .s576)
    · exact satVal_of_le h19 (ssl .s579)
    · exact satVal_of_le h20 (ssl .s589)
    · exact satVal_of_le h21 (ssl .s595)
  · cases ha0 : a.a0Slot <;> simp [ha0, hs, leOpt] at ho1; exact o1 sl (by rw [ha0, ho1])
  · cases ha0 : a.ord567 <;> simp [ha0, h, leOrd567] at ho2
    · exact o2a ha0
    · exact Nat.le_of_lt (o2b ha0)
  · cases ha0 : a.ord567 <;> simp [ha0, h, leOrd567] at ho2; exact o2b ha0
  · cases ha0 : a.rel569 <;> simp [ha0, h, leRel569] at ho5; exact p1 ha0
  · cases ha0 : a.rel569 <;> simp [ha0, h, leRel569] at ho5
    · have := p1 ha0; omega
    · exact p2 ha0
  · cases ha0 : a.a0Le569 <;> simp [ha0, hk, leOpt] at ho6; exact p3 k (by rw [ha0, ho6])
  · have hsp' := hsp hl r hr
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases ha0 : a.sp <;> simp [ha0, h, leSavePhase] at ho7; exact hsp'.1 ha0
    · cases ha0 : a.sp <;> simp [ha0, h, leSavePhase] at ho7; exact hsp'.2.1 ha0
    · cases ha0 : a.sp <;> simp [ha0, h, leSavePhase] at ho7; exact hsp'.2.2 ha0

/-! ## 3. Certificate Structure & 1-Pass Kernel Checker (`checkDagPushSafe`) -/

/-- Specification of one `OP_CH_DAG_PUSH` block in the main spine (`L = 0`). -/
structure PushSpec where
  st : ℕ
  kind : PushKind
  p0 : ℕ
  bound : ℕ
  hdr : ℕ
  endSt : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Contiguous subroutine metadata range `[lo, hi]` with level `1..5`, return postcondition tag,
and 21-bit modification bitmask. -/
structure SubRange where
  lo : ℕ
  hi : ℕ
  lvl : ℕ
  postTag : PostTag
  modMask : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Compact PCC certificate for a `WhirVerFsm` phase table. -/
structure DagPushCert where
  subStart : ℕ
  rejectSt : ℕ
  pushes : List PushSpec
  subRanges : List SubRange
  subPres : List (ℕ × AbsState)
  hints : List (ℕ × AbsState)
  deriving Inhabited

def DagPushCert.subInfo (cert : DagPushCert) (u : ℕ) : ℕ × PostTag × ℕ :=
  if u < cert.subStart then (0, .none, 0)
  else go cert.subRanges
where
  go : List SubRange → ℕ × PostTag × ℕ
    | [] => (0, .none, 0)
    | r :: rs => if r.lo ≤ u && u ≤ r.hi then (r.lvl, r.postTag, r.modMask) else go rs

def DagPushCert.levelOf (cert : DagPushCert) (u : ℕ) : ℕ := (cert.subInfo u).1
def DagPushCert.postTagOf (cert : DagPushCert) (u : ℕ) : PostTag := (cert.subInfo u).2.1
def DagPushCert.modMaskOf (cert : DagPushCert) (u : ℕ) : ℕ := (cert.subInfo u).2.2

/-- Returns `(epoch, phase, pushSpec?)` for a main-spine state `u < cert.subStart`. -/
def DagPushCert.epochInfo (cert : DagPushCert) (u : ℕ) : ℕ × ℕ × Option PushSpec :=
  go 0 cert.pushes
where
  go (k : ℕ) : List PushSpec → ℕ × ℕ × Option PushSpec
    | [] => (2 * k, 0, none)
    | pk :: rest =>
      if u < pk.hdr then (2 * k, 0, none)
      else if u ≤ pk.endSt then
        let ph := match pk.kind with
          | .single => 0
          | .jLoop => if u ≤ pk.st || pk.st + 2 < u then 0 else 1
          | .m570Loop => if u ≤ pk.st then 0 else 1
        (2 * k + 1, ph, some pk)
      else go (k + 1) rest

def DagPushCert.epochOf (cert : DagPushCert) (u : ℕ) : ℕ := (cert.epochInfo u).1
def DagPushCert.phaseOf (cert : DagPushCert) (u : ℕ) : ℕ := (cert.epochInfo u).2.1

def DagPushCert.subPreOf? (cert : DagPushCert) (ent : ℕ) : Option AbsState :=
  go cert.subPres
where
  go : List (ℕ × AbsState) → Option AbsState
    | [] => none
    | (k, st) :: rest => if k == ent then some st else go rest

/-- Clear ALL relational flags depending on RAM slot `sl` (including `e568/diff568/a0diff568`
whenever `sl ∈ {567, 568}`). -/
def clearSlotRels (s : AbsState) (sl : SlotId) : AbsState :=
  { s with
    e568 := if sl == .s568 then false else s.e568,
    diff568 := if sl == .s567 || sl == .s568 then false else s.diff568,
    a0diff568 := if sl == .s567 || sl == .s568 then false else s.a0diff568,
    a0Slot := if s.a0Slot == some sl then none else s.a0Slot,
    ord567 := if sl == .s567 || sl == .s568 then .none else s.ord567,
    ev383 := if sl == .s383 then false else s.ev383,
    rel561 := if sl == .s561 || sl == .s589 || sl == .s570 then .none else s.rel561,
    rel374 := if sl == .s374 || sl == .s574 || sl == .s575 then .none else s.rel374,
    rel569 := if sl == .s569 || sl == .s571 then .none else s.rel569,
    a0Le569 := if sl == .s571 then none else s.a0Le569,
    nz595 := if sl == .s595 then false else s.nz595,
    a1Div595 := if sl == .s595 then false else s.a1Div595,
    a0Div595 := if sl == .s595 then false else s.a0Div595,
    a0Diff575 := if sl == .s575 then false else s.a0Diff575,
    a1Eq373 := if sl == .s373 then false else s.a1Eq373,
    a0Sum373 := if sl == .s373 || sl == .s575 then false else s.a0Sum373,
    a0Sum973 := if sl == .s373 || sl == .s575 then false else s.a0Sum973,
    jEq570 := if sl == .s570 then false else s.jEq570 }

/-- Clear relational flags depending on register `a0`. -/
def clearA0Rels (s : AbsState) : AbsState :=
  { s with
    a0Slot := none, a0diff568 := false, a0Nz := false, a0Div595 := false,
    a0IdxM1 := false, a0Diff575 := false, a0Sum373 := false, a0Sum973 := false,
    a0EqJ := false, a0EqJP1 := false, a0Le569 := none, a0EqRet := false }

/-- Havoc every tracked slot whose bit is set in `mask` in a single struct literal (purely sound `.top`;
postconditions like `m560Le` are applied explicitly by `postCallState` after `opFsmRetA0` check). -/
def havocMask (mask : ℕ) (s : AbsState) : AbsState :=
  let b373 := hasBit mask 0;  let b374 := hasBit mask 1;  let b375 := hasBit mask 2
  let b383 := hasBit mask 3;  let b560 := hasBit mask 4;  let b561 := hasBit mask 5
  let b567 := hasBit mask 6;  let b568 := hasBit mask 7;  let b569 := hasBit mask 8
  let b570 := hasBit mask 9;  let b571 := hasBit mask 10; let b574 := hasBit mask 11
  let b575 := hasBit mask 12; let b576 := hasBit mask 13; let b579 := hasBit mask 14
  let b589 := hasBit mask 15; let b595 := hasBit mask 16
  { s with
    m373 := if b373 then .top else s.m373,
    m374 := if b374 then .top else s.m374,
    m375 := if b375 then .top else s.m375,
    m383 := if b383 then .top else s.m383,
    m560 := if b560 then .top else s.m560,
    m561 := if b561 then .top else s.m561,
    m567 := if b567 then .top else s.m567,
    m568 := if b568 then .top else s.m568,
    m569 := if b569 then .top else s.m569,
    m570 := if b570 then .top else s.m570,
    m571 := if b571 then .top else s.m571,
    m574 := if b574 then .top else s.m574,
    m575 := if b575 then .top else s.m575,
    m576 := if b576 then .top else s.m576,
    m579 := if b579 then .top else s.m579,
    m589 := if b589 then .top else s.m589,
    m595 := if b595 then .top else s.m595,
    e568 := if b568 then false else s.e568,
    diff568 := if b567 || b568 then false else s.diff568,
    a0diff568 := if b567 || b568 then false else s.a0diff568,
    ev383 := if b383 then false else s.ev383,
    nz595 := if b595 then false else s.nz595,
    a1Div595 := if b595 then false else s.a1Div595,
    a0Div595 := if b595 then false else s.a0Div595,
    a0Diff575 := if b575 then false else s.a0Diff575,
    a1Eq373 := if b373 then false else s.a1Eq373,
    a0Sum373 := if b373 || b575 then false else s.a0Sum373,
    a0Sum973 := if b373 || b575 then false else s.a0Sum973,
    jEq570 := if b570 then false else s.jEq570,
    a0Slot := match s.a0Slot with | some sl => if hasSlotBit mask sl.toNat then none else some sl | none => none,
    ord567 := if b567 || b568 then .none else s.ord567,
    rel561 := if b561 || b589 || b570 then .none else s.rel561,
    rel374 := if b374 || b574 || b575 then .none else s.rel374,
    rel569 := if b569 || b571 then .none else s.rel569,
    a0Le569 := if b571 then none else s.a0Le569 }

/-- Havoc ALL 17 tracked slots in a single struct literal (used soundly at an unindexed-range `MAIN`
non-push-epoch `opMStoreE`, such as `st = 240`, requiring ZERO assumptions on `dag` constants!). -/
def havocAllSlots (s : AbsState) : AbsState :=
  { s with
    m373 := .top, m374 := .top, m375 := .top, m383 := .top, m560 := .top, m561 := .top,
    m567 := .top, m568 := .top, m569 := .top, m570 := .top, m571 := .top, m574 := .top,
    m575 := .top, m576 := .top, m579 := .top, m589 := .top, m595 := .top,
    e568 := false, diff568 := false, a0diff568 := false, ev383 := false, nz595 := false,
    a1Div595 := false, a0Div595 := false, a0Diff575 := false, a1Eq373 := false,
    a0Sum373 := false, a0Sum973 := false, jEq570 := false, a0Slot := none,
    ord567 := .none, rel561 := .none, rel374 := .none, rel569 := .none, a0Le569 := none }

/-- Abstract edge result: `some [(dst, outState, incIter)]` on pass, `none` on safety failure. -/
abbrev StepResult := Option (List (ℕ × AbsState × Bool))

/-- Apply post-call abstract transformation for a call to `callee` returning to `retSt`. -/
def postCallState (memSize : ℕ) (cptag : PostTag) (cmmask : ℕ) (s : AbsState) : AbsState :=
  let s1 := clearA0Rels { s with
    idx := .top, j := .top, a0 := .top, a1 := .top,
    e568 := false, diff568 := false, a1Div595 := false, a1Eq373 := false, jEq570 := false }
  let s2 := havocMask cmmask s1
  match cptag with
  | .m383Zero => { s2 with m383 := .iv 0 0, ev383 := true }
  | .m383Le32 => { s2 with m383 := .iv 0 32, ev383 := false }
  | .m374LtMem => if 909 ≤ memSize then { s2 with m374 := .iv 908 (memSize - 1) } else s2
  | .m560Le => if 2572 ≤ memSize then { s2 with m560 := .iv 0 (memSize - 2572) } else s2
  | .none => s2

/-- Single-instruction abstract transfer function & local safety check for state `u` and entry `e`. -/
def stepOne (ptSize memSize : ℕ) (cert : DagPushCert) (u : ℕ) (e : PhaseEntry) (s : AbsState) : StepResult :=
  let op := e.op
  let p0 := e.p0.toNat
  let p1 := e.p1.toNat
  let p2 := e.p2.toNat
  let nxt := e.nxt
  let (lvl, ptag, mmask) := cert.subInfo u
  let isSub := lvl > 0
  let retSlot := retSlotOfLvl lvl
  let entSlot := entSlotOfLvl lvl
  let (epU, phU, pkU?) := if isSub then (0, 0, none) else cert.epochInfo u
  let okEdge (dst : ℕ) (incIter : Bool) : Bool :=
    if dst ≥ ptSize || dst == cert.rejectSt then true
    else
      let (dlvl, dptag, dmmask) := cert.subInfo dst
      if dlvl != lvl then false
      else if isSub then
        subMask dmmask mmask && (ptag == .none || dptag == ptag)
      else
        let (epD, phD, _) := cert.epochInfo dst
        if epD < epU then false
        else if epD == epU then
          match pkU? with
          | some pk =>
            match pk.kind with
            | .single => true
            | .jLoop | .m570Loop => incIter || phU ≤ phD
          | none => true
        else true
  let emit1 (dst : ℕ) (sout : AbsState) (incIter : Bool := false) : StepResult :=
    if okEdge dst incIter then
      some (if dst ≥ ptSize || dst == cert.rejectSt then [] else [(dst, sout, incIter)])
    else none
  if op == opFsmHaltAccept then
    if !isSub then some [] else none
  else if op == opFsmRetA0 then
    let okPost := match ptag with
      | .none => true
      | .m383Zero => leVal s.m383 (.iv 0 0) && s.ev383
      | .m383Le32 => leVal s.m383 (.iv 0 32)
      | .m374LtMem => decide (909 ≤ memSize) && leVal s.m374 (.iv 908 (memSize - 1))
      | .m560Le => decide (2572 ≤ memSize) && leVal s.m560 (.iv 0 (memSize - 2572))
    if isSub && s.a0EqRet && okPost then some [] else none
  else if op == opChDagPush then
    match pkU? with
    | none => none
    | some pk =>
      let regV := addVal (.iv p0 p0) s.j
      let okReg := !isSub && p2 == 1 && pk.st == u &&
        leVal regV (.iv pk.p0 (pk.p0 + pk.bound - 1)) &&
        (pk.kind != .m570Loop || s.jEq570)
      let okProg :=
        if nxt ≥ ptSize || nxt == cert.rejectSt then false
        else
          let (epN, phN, _) := cert.epochInfo nxt
          cert.levelOf nxt == 0 &&
          match pk.kind with
          | .single => epU < epN
          | .jLoop | .m570Loop => epN == epU && phU < phN
      if okReg && okProg then
        some [(nxt, { s with e568 := false, diff568 := false }, false)]
      else none
  else if op == opMStoreImm && (p0 == 370 || p0 == 371 || p0 == 372) then
    let callee := nxt
    let retSt := p2
    let (clvl, cptag, cmmask) := cert.subInfo callee
    match cert.subPreOf? callee with
    | none => none
    | some pre =>
      let okCall :=
        p1 == 0 && callee < ptSize && callee != cert.rejectSt && callee != cert.rejectSt + 1 &&
        retSt < ptSize && retSt != cert.rejectSt && retSt != cert.rejectSt + 1 &&
        lvl < clvl && clvl ≤ 5 && p0 == entSlotOfLvl clvl &&
        (!isSub || (s.sp == .s2 && hasSlotBit mmask p0 && subMask cmmask mmask && !hasSlotBit cmmask retSlot)) &&
        (isSub || match pkU? with
          | none => true
          | some pk =>
            pk.kind == .m570Loop && !hasSlotBit cmmask 570 &&
            cert.epochOf retSt == epU && phU ≤ cert.phaseOf retSt) &&
        SlotId.all.all (fun sl => leVal (s.getSlot sl) (pre.getSlot sl)) &&
        (pre.sp == .s0 || pre.sp == .s2) &&
        (pre.sp != .s2 || entSlotOfLvl clvl == retSlotOfLvl clvl) &&
        (pre.idx == .top && pre.j == .top && pre.a0 == .top && pre.a1 == .top &&
         !pre.e568 && !pre.diff568 && !pre.a0diff568 && !pre.ev383 && !pre.a0Nz &&
         !pre.nz595 && !pre.a1Div595 && !pre.a0Div595 && !pre.a0IdxM1 && !pre.a0Diff575 &&
         !pre.a1Eq373 && !pre.a0Sum373 && !pre.a0Sum973 && !pre.a0EqJ && !pre.a0EqJP1 &&
         !pre.jEq570 && !pre.a0EqRet && pre.a0Slot.isNone && pre.ord567 == .none &&
         pre.rel561 == .none && pre.rel374 == .none && pre.rel569 == .none && pre.a0Le569.isNone)
      if okCall then
        let sout := postCallState memSize cptag cmmask s
        emit1 retSt sout false
      else none
  else if isSub && s.sp == .s0 then
    if op == opMLoadE && p0 == entSlot && p1 == 0 then
      emit1 nxt { s with sp := .s1, e568 := false, diff568 := false }
    else none
  else if isSub && s.sp == .s1 then
    if op == opMStoreE && p0 == retSlot && p1 == 0 && hasSlotBit mmask retSlot then
      let s1 := if lvl == 1 then clearSlotRels (s.setSlot .s569 .top) .s569 else s
      emit1 nxt { s1 with sp := .s2, e568 := false, diff568 := false }
    else none
  else
    let okSubWrite :=
      if isSub && ((op == opMStoreE && p1 == 0) || (op == opMStoreImm && p1 == 0) || op == opChStoreA0) then
        p0 != retSlot && hasSlotBit mmask p0
      else true
    if !okSubWrite then none
    else if op == opMLoadE then
      let s1 := { s with e568 := (p0 == 568 && p1 == 0), diff568 := false }
      let s2 :=
        if p1 == 1 && p0 < memSize then
          match s1.a0 with
          | .iv l h =>
            let maxa := memSize - 1 - p0
            if l ≤ maxa then { s1 with a0 := .iv l (min h maxa) } else s1
          | _ => s1
        else s1
      emit1 nxt s2
    else if op == opMLinMem then
      emit1 nxt { s with diff568 := (s.e568 && p0 == 567 && p1 == 0 && p2 == glP - 1), e568 := false }
    else if op == opMFoldPair || op == opMMulMem || op == opMrkInv || op == opChPubIo ||
            op == opChB2ReadOut || op == opChDagPop || op == opChSetE0 then
      emit1 nxt { s with e568 := false, diff568 := false }
    else if op == opMLoadY || op == opMYSq || op == opMrkAssertE0 ||
            op == opChB2Call || op == opChMrkMergeSib0 then
      emit1 nxt s
    else if op == opChGetE0 then
      let s1 := clearA0Rels { s with a0 := .top }
      emit1 nxt { s1 with a0diff568 := s.diff568 }
    else if op == opMLoadA0 then
      let s1 := clearA0Rels s
      if p1 == 0 && isSub && p0 == retSlot && s.sp == .s2 then
        emit1 nxt { s1 with a0 := .top, a0EqRet := true }
      else if p1 == 0 then
        match SlotId.ofNat? p0 with
        | none => emit1 nxt { s1 with a0 := .top }
        | some sl =>
          let baseV := s.getSlot sl
          let (a0V, le569) :=
            match sl with
            | .s561 =>
              match s.rel561, s.m589, s.m570 with
              | .r_i0, .iv _ h89, .iv _ h70 =>
                if 3 * h89 + h70 ≤ maxBound then (.iv 0 (3 * h89 + h70), none) else (baseV, none)
              | .f_i0, _, .iv _ h70 =>
                if 18 + h70 ≤ maxBound then (.iv 0 (18 + h70), none) else (baseV, none)
              | _, _, _ => (baseV, none)
            | .s569 =>
              match s.rel569, s.m571 with
              | .l0, .iv _ h71 =>
                if 16 * h71 ≤ maxBound then (.iv 0 (16 * h71), some 0) else (baseV, some 0)
              | .l0, _ => (baseV, some 0)
              | _, _ => (baseV, none)
            | .s374 =>
              match s.rel374, s.m574, s.m575 with
              | .s_i1, .iv _ h74, .iv _ h75 =>
                let lo := match s.m374 with | .iv l _ => max l 488 | _ => 488
                let hi := 536 + 4 * h74 + h75
                if hi ≤ maxBound then (.iv lo hi, none) else (baseV, none)
              | _, _, _ => (baseV, none)
            | _ => (baseV, none)
          emit1 nxt { s1 with a0 := a0V, a0Slot := some sl, a0Le569 := le569 }
      else emit1 nxt { s1 with a0 := .top }
    else if op == opMStoreImm then
      if p1 != 0 then none
      else match SlotId.ofNat? p0 with
        | none => emit1 nxt s
        | some sl =>
          let ok570 := isSub || sl != .s570 || match pkU? with | some pk => pk.kind != .m570Loop | none => true
          if !ok570 then none
          else
            let vNew := if p2 ≤ maxBound then .iv p2 p2 else .top
            let s1 := clearSlotRels (s.setSlot sl vNew) sl
            let s2 := match sl with
              | .s383 => { s1 with ev383 := (p2 % 2 == 0) }
              | .s567 =>
                match s.m568 with
                | .iv l68 _ => { s1 with ord567 := if p2 ≤ l68 then .le else .none }
                | _ => s1
              | .s589 =>
                match s.m561 with
                | .iv _ h61 => { s1 with rel561 := if p2 == 0 && h61 == 0 then .r0 else .none }
                | _ => s1
              | .s570 =>
                let r' :=
                  if p2 == 0 && s.rel561 == .r0 then .r_i0
                  else if s.rel561 == .r_p3 then .r_p3
                  else if p2 == 0 then
                    match s.m561 with | .iv _ h61 => if h61 ≤ 18 then .f_i0 else .none | _ => .none
                  else .none
                { s1 with rel561 := r' }
              | .s569 =>
                match s.m571 with
                | .iv _ h71 => { s1 with rel569 := if p2 == 0 && h71 == 0 then .l0 else .none }
                | _ => s1
              | .s574 =>
                match s.m374 with
                | .iv l374 h374 =>
                  { s1 with rel374 := if p2 == 0 && 488 ≤ l374 && h374 ≤ 536 then .s0 else .none }
                | _ => s1
              | .s575 =>
                let r' :=
                  if p2 == 0 && s.rel374 == .s0 then .s_i1
                  else if s.rel374 == .s_p4 then .s_p4
                  else .none
                { s1 with rel374 := r' }
              | _ => s1
            emit1 nxt s2
    else if op == opChStoreA0 then
      let vNew :=
        if p2 == glP - 1 then
          match s.a0 with | .iv l h => if 1 ≤ l && h ≤ maxBound then .iv (l - 1) (h - 1) else .top | _ => .top
        else if p2 ≤ maxBound then addVal s.a0 (.iv p2 p2)
        else .top
      let s1 := clearA0Rels { s with a0 := vNew }
      match SlotId.ofNat? p0 with
      | none => emit1 nxt s1
      | some sl =>
        let s2 := clearSlotRels (s1.setSlot sl vNew) sl
        let s2 := { s2 with a0Slot := some sl }
        let ok560 := sl != .s560 || (decide (2572 ≤ memSize) && leVal vNew (.iv 0 (memSize - 2572)))
        let inc570 := sl == .s570 && s.a0Slot == some .s570 && p2 == 1 &&
          match s.m570 with | .iv _ h70 => decide (h70 < maxBound) | _ => false
        let inc570Iter := !isSub && inc570 &&
          match pkU? with | some pk => pk.kind == .m570Loop | none => false
        let ok570 := isSub || sl != .s570 ||
          match pkU? with | some pk => pk.kind != .m570Loop || inc570 | none => true
        if !ok560 || !ok570 then none
        else
          let s3 := match sl with
            | .s383 =>
              { s2 with ev383 := (s.a0Slot == some .s383 && s.ev383 && p2 ≤ maxBound && p2 % 2 == 0 &&
                  match s.m383 with | .iv _ h => decide (h + p2 ≤ maxBound) | _ => false) }
            | .s567 =>
              { s2 with ord567 := if s.a0Slot == some .s567 && p2 == 1 && s.ord567 == .lt &&
                  (match s.m568 with | .iv _ h => decide (h ≤ maxBound) | _ => false) then .le else .none }
            | .s561 =>
              let r' :=
                if s.a0Slot == some .s561 && p2 == 1 && s.rel561 == .r_i0 &&
                   (match s.m589, s.m570 with | .iv _ h89, .iv _ h70 => decide (3 * h89 + h70 + 1 ≤ maxBound) | _, _ => false) then .r_i0p1
                else if s.a0Slot == some .s561 && p2 == 1 && s.rel561 == .f_i0 &&
                   (match s.m570 with | .iv _ h70 => decide (18 + h70 + 1 ≤ maxBound) | _ => false) then .f_i0p1
                else .none
              { s2 with rel561 := r' }
            | .s570 =>
              let r' :=
                if s.a0Slot == some .s570 && p2 == 1 && s.rel561 == .r_i0p1 &&
                   (match s.m570 with | .iv _ h => decide (h < maxBound) | _ => false) then .r_i0
                else if s.a0Slot == some .s570 && p2 == 1 && s.rel561 == .f_i0p1 &&
                   (match s.m570 with | .iv _ h => decide (h < maxBound) | _ => false) then .f_i0
                else if s.rel561 == .r_p3 then .r_p3
                else .none
              { s2 with rel561 := r' }
            | .s589 =>
              let r' :=
                if s.a0Slot == some .s589 && p2 == 1 && s.rel561 == .r_p3 &&
                   (match s.m589 with | .iv _ h => decide (h < maxBound) | _ => false) then .r0
                else .none
              { s2 with rel561 := r' }
            | .s569 =>
              let r' := match s.rel569, s.a0Le569 with
                | .l0, some k => if p2 == 0 && k ≤ 16 then .lp16 else .none
                | _, _ => .none
              { s2 with rel569 := r' }
            | .s571 =>
              let r' :=
                if s.a0Slot == some .s571 && p2 == 1 && (s.rel569 == .lp16 || s.rel569 == .l0) &&
                   (match s.m571 with | .iv _ h => decide (h < maxBound) | _ => false) then .l0
                else .none
              { s2 with rel569 := r' }
            | .s374 =>
              if s.a0Slot == some .s374 && p2 == 1 && s.rel374 == .s_i1 &&
                 (match s.m574, s.m575 with | .iv _ h74, .iv _ h75 => decide (536 + 4 * h74 + h75 + 1 ≤ 559) | _, _ => false) then
                { s2 with rel374 := .s_i1p1, m374 := .iv 488 559 }
              else s2
            | .s575 =>
              let r' :=
                if s.a0Slot == some .s575 && p2 == 1 && s.rel374 == .s_i1p1 &&
                   (match s.m575 with | .iv _ h => decide (h < maxBound) | _ => false) then .s_i1
                else if s.rel374 == .s_p4 then .s_p4
                else .none
              { s2 with rel374 := r' }
            | .s574 =>
              let r' :=
                if s.a0Slot == some .s574 && p2 == 1 && s.rel374 == .s_p4 &&
                   (match s.m574 with | .iv _ h => decide (h < maxBound) | _ => false) then .s0
                else .none
              { s2 with rel374 := r' }
            | .s595 => { s2 with nz595 := (s.a0Nz && p2 == 0) }
            | _ => s2
          emit1 nxt s3 inc570Iter
    else if op == opChSplitU64 then
      let s1 := clearA0Rels { s with a0 := .top, a1 := .top, a1Eq373 := false }
      emit1 nxt { s1 with a1Div595 := (p0 == splitModeByte && s.a0Slot == some .s595 && s.nz595) }
    else if op == opMRegLin then
      let rVal := match p0 with | 0 => s.idx | 1 => s.j | 2 => s.a0 | _ => s.a1
      let a0New :=
        if p0 == 2 && p1 == glP - 1 then
          if p2 ≤ maxBound then .iv p2 p2 else .top
        else if p0 == 2 && p1 == 0 && p2 == glP - 4 then
          match s.a0 with | .iv l h => if 4 ≤ l && h ≤ maxBound then .iv (l - 4) (h - 4) else .top | _ => .top
        else if p0 == 2 && p1 == 1 && p2 == 0 then
          mulVal s.a0 2
        else if p1 ≤ 8 && p2 ≤ maxBound then
          addVal (addVal s.a0 (.iv p2 p2)) (mulVal rVal p1)
        else .top
      let s1 := clearA0Rels { s with a0 := a0New }
      let a0Zero := match s.a0 with | .iv 0 0 => true | _ => false
      let s2 := { s1 with
        a0Div595 := (p0 == 3 && p1 == 1 && p2 == 0 && a0Zero && s.a1Div595),
        a0Diff575 := (p0 == 0 && p1 == glP - 1 && p2 == 0 && s.a0Slot == some .s575),
        a0Sum373 := (p0 == 3 && p1 == 1 && p2 == 0 && s.a0Slot == some .s575 && s.a1Eq373),
        a0Sum973 := (p0 == 0 && p1 == 1 && p2 == 0 && s.a0Sum373),
        a0EqJP1 := (p0 == 2 && p1 == 0 && p2 == 1 && s.a0EqJ) }
      emit1 nxt s2
    else if op == opChMovIdx then
      emit1 nxt { s with idx := s.a0, a0IdxM1 := false, a0Diff575 := false, a0Sum973 := false }
    else if op == opChMovJ then
      let incJ := s.a0EqJP1 && match s.j with | .iv _ hj => decide (hj < maxBound) | _ => false
      let incJIter := !isSub && incJ &&
        match pkU? with | some pk => pk.kind == .jLoop | none => false
      let okJ := isSub || match pkU? with | some pk => pk.kind != .jLoop || incJ | none => true
      if !okJ then none
      else
        emit1 nxt { s with j := s.a0, a0EqJ := true, a0EqJP1 := false, jEq570 := (s.a0Slot == some .s570) } incJIter
    else if op == opChMovA1 then
      emit1 nxt { s with a1 := s.a0, a1Div595 := false, a1Eq373 := (s.a0Slot == some .s373) }
    else if op == opChWitA0 then
      emit1 nxt (clearA0Rels { s with a0 := .top })
    else if op == opChERotate then
      emit1 nxt (clearA0Rels { s with a0 := .top, e568 := false, diff568 := false })
    else if op == opChPackValPair || op == opChPackU32Pair then
      emit1 nxt (clearA0Rels { s with a0 := addVal s.a0 (.iv 1 1) })
    else if op == opChMrkMergeInt || op == opChMrkMergeSib1 then
      let okM := isSub || op != opChMrkMergeInt ||
        match pkU? with | some pk => pk.kind != .jLoop | none => true
      if !okM then none
      else
        let s1 := clearA0Rels { s with
          a0 := s.idx, idx := addVal s.idx (.iv 1 1),
          e568 := false, diff568 := false }
        let s2 := { s1 with
          a0IdxM1 := match s.idx with | .iv _ h => decide (h < maxBound) | _ => false,
          j := if op == opChMrkMergeInt then .top else s.j,
          jEq570 := if op == opChMrkMergeInt then false else s.jEq570 }
        emit1 nxt s2
    else if op == opChMrkMarkNode then
      if !safeAddrVal (.iv p0 (p0 + 4095)) then none
      else
        emit1 nxt (clearA0Rels { s with
          a0 := .top, a1 := .top, a1Div595 := false, a1Eq373 := false,
          e568 := false, diff568 := false })
    else if op == opMrkLeafR0Even || op == opMrkLeafR0Odd then
      let okL := isSub || match pkU? with | some pk => pk.kind != .jLoop | none => true
      if !okL || p1 != 1 || !safeAddrVal (addVal (.iv p0 p0) s.a0) then none
      else
        let s1 := clearA0Rels { s with
          j := addVal s.j (.iv 1 1), jEq570 := false, a0 := addVal s.a0 (.iv 1 1) }
        let s2 := { s1 with
          a0Le569 := match s.a0Le569 with
            | some k =>
              if k < 16 && (match s.m571 with | .iv _ h71 => decide (16 * h71 + k + 1 ≤ maxBound) | _ => false) then
                some (k + 1)
              else none
            | none => none,
          a1 := if op == opMrkLeafR0Even then .top else s.a1,
          a1Div595 := if op == opMrkLeafR0Even then false else s.a1Div595,
          a1Eq373 := if op == opMrkLeafR0Even then false else s.a1Eq373,
          e568 := if op == opMrkLeafR0Odd then false else s.e568,
          diff568 := if op == opMrkLeafR0Odd then false else s.diff568 }
        emit1 nxt s2
    else if op == opMHorner then
      let okH := isSub || match pkU? with | some pk => pk.kind != .jLoop | none => true
      if !okH then none
      else
        let sLoop := { s with
          e568 := false, diff568 := false,
          j := match s.j with | .iv _ hj => if hj ≤ maxBound then .iv 0 hj else .top | _ => .top,
          a0EqJ := false, a0EqJP1 := false, jEq570 := false }
        let sNxt := { s with
          e568 := false, diff568 := false, j := .iv 0 0,
          a0EqJ := false, a0EqJP1 := false, jEq570 := false }
        if okEdge u false && okEdge nxt false then
          let l1 := if u ≥ ptSize || u == cert.rejectSt then [] else [(u, sLoop, false)]
          let l2 := if nxt ≥ ptSize || nxt == cert.rejectSt then [] else [(nxt, sNxt, false)]
          some (l1 ++ l2)
        else none
    else if op == opMPwTerm then
      let okP := isSub || match pkU? with | some pk => pk.kind != .jLoop | none => true
      if !okP then none
      else
        emit1 nxt (clearA0Rels { s with
          j := addVal s.j (.iv 1 1), jEq570 := false, a0 := .iv 0 0,
          e568 := false, diff568 := false })
    else if op == opMBrEq then
      let sT0 := if p1 ≤ maxBound then { s with a0 := .iv p1 p1 } else s
      let (deadT, sT1) :=
        if s.a0Diff575 && p1 == 0 then
          match sT0.m575, sT0.idx with
          | .iv l1 h1, .iv l2 h2 =>
            let lo := max l1 l2; let hi := min h1 h2
            if lo > hi then (true, sT0)
            else if hi ≤ maxBound then (false, { sT0 with m575 := .iv lo hi, idx := .iv lo hi })
            else (false, sT0)
          | _, _ => (false, sT0)
        else (false, sT0)
      let sT2 := if s.a0Div595 && p1 == 0 && s.nz595 then { sT1 with m595 := .iv 1 255 } else sT1
      let sT3 :=
        if s.a0Slot == some .s570 && p1 == 3 && s.rel561 == .r_i0 then { sT2 with rel561 := .r_p3 }
        else if s.a0Slot == some .s589 && p1 ≤ 6 && s.rel561 == .r0 then
          { sT2 with m561 := .iv 0 (3 * p1), rel561 := .none }
        else sT2
      let sT4 := if s.a0Slot == some .s575 && p1 == 4 && s.rel374 == .s_i1 then { sT3 with rel374 := .s_p4 } else sT3
      let sT := if s.a0Slot == some .s571 && p1 ≤ maxBound then { sT4 with m571 := .iv p1 p1 } else sT4
      let sF0 := if p1 == 0 then { s with a0Nz := true } else s
      let sF1 :=
        if s.a0diff568 && p1 == 0 && (s.ord567 == .le || s.ord567 == .lt) then
          match sF0.m568, sF0.m567 with
          | .iv _ h68, .iv l67 h67 =>
            if 1 ≤ h68 && l67 ≤ h68 - 1 && h68 ≤ maxBound then
              { sF0 with ord567 := .lt, m567 := .iv l67 (min h67 (h68 - 1)) }
            else { sF0 with ord567 := .lt }
          | _, _ => { sF0 with ord567 := .lt }
        else sF0
      let sF :=
        match sF1.a0 with
        | .iv la ha =>
          if 1 ≤ p1 && p1 ≤ maxBound && ha == p1 then
            let dec := if s.a0Slot == some .s383 && s.ev383 && 2 ≤ p1 && p1 % 2 == 0 then 2 else 1
            let sFa := if la ≤ p1 - dec then { sF1 with a0 := .iv la (p1 - dec) } else sF1
            let sFb :=
              if s.a0EqJ then
                match sFa.j with
                | .iv lj hj => if hj == p1 && lj ≤ p1 - dec then { sFa with j := .iv lj (p1 - dec) } else sFa
                | _ => sFa
              else sFa
            match s.a0Slot with
            | some sl =>
              match sFb.getSlot sl with
              | .iv ls hs => if hs == p1 && ls ≤ p1 - dec then sFb.setSlot sl (.iv ls (p1 - dec)) else sFb
              | _ => sFb
            | none => sFb
          else sF1
        | _ => sF1
      let okT := deadT || okEdge p2 false
      let okF := okEdge nxt false
      if okT && okF then
        let lT := if deadT || p2 ≥ ptSize || p2 == cert.rejectSt then [] else [(p2, sT, false)]
        let lF := if nxt ≥ ptSize || nxt == cert.rejectSt then [] else [(nxt, sF, false)]
        some (lT ++ lF)
      else none
    else if op == opMStoreE then
      if p1 == 0 then
        match SlotId.ofNat? p0 with
        | none => emit1 nxt s
        | some sl =>
          let ok570 := isSub || sl != .s570 || match pkU? with | some pk => pk.kind != .m570Loop | none => true
          if !ok570 then none
          else emit1 nxt (clearSlotRels (s.setSlot sl .top) sl)
      else if p1 != 1 then none
      else
        let addrV := addVal (.iv p0 p0) s.a0
        let (okWr, s1) :=
          if safeAddrVal addrV then (true, s)
          else if isSub then (false, s)
          else if pkU?.isSome then (false, s)
          else (true, havocAllSlots s)
        if !okWr then none
        else
          let s2 :=
            if p0 < memSize then
              let maxa := memSize - 1 - p0
              let sa := match s1.a0 with
                | .iv l h => if l ≤ maxa && maxa ≤ maxBound then { s1 with a0 := .iv l (min h maxa) } else s1
                | _ => s1
              let sb :=
                if s1.a0Sum973 then
                  match sa.m373, sa.m575, sa.idx with
                  | .iv l373 _, .iv l575 h575, .iv lidx hidx =>
                    if l373 < memSize then
                      let max575 := memSize - 1 - l373
                      let s' := if l575 ≤ max575 && max575 ≤ maxBound then { sa with m575 := .iv l575 (min h575 max575) } else sa
                      if lidx ≤ max575 && max575 ≤ maxBound then { s' with idx := .iv lidx (min hidx max575) } else s'
                    else sa
                  | _, _, _ => sa
                else sa
              let sc := match s1.a0Slot with
                | some sl =>
                  match sb.getSlot sl with
                  | .iv ls hs => if ls ≤ maxa && maxa ≤ maxBound then sb.setSlot sl (.iv ls (min hs maxa)) else sb
                  | _ => sb
                | none => sb
              if s1.a0IdxM1 then
                match sc.idx with
                | .iv li hi => if li ≤ maxa + 1 && maxa + 1 ≤ maxBound then { sc with idx := .iv li (min hi (maxa + 1)) } else sc
                | _ => sc
              else sc
            else s1
          emit1 nxt s2
    else none

/-- Check pairwise disjointness and `[16, 349)` containment of all push blocks, plus `hdr ≤ st ≤ endSt`
and sortedness of `cert.pushes`. -/
def checkPushSpecs (pushes : List PushSpec) : Bool :=
  let rec checkSorted (prevEnd : ℕ) : List PushSpec → Bool
    | [] => true
    | pk :: rest =>
      decide (prevEnd ≤ pk.hdr ∧ pk.hdr ≤ pk.st ∧ pk.st ≤ pk.endSt ∧ 1 ≤ pk.bound ∧
        16 ≤ pk.p0 ∧ pk.p0 + pk.bound ≤ 349) &&
      checkSorted (pk.endSt + 1) rest
  let rec checkDisj : List PushSpec → Bool
    | [] => true
    | pk :: rest =>
      rest.all (fun q => decide (pk.p0 + pk.bound ≤ q.p0 ∨ q.p0 + q.bound ≤ pk.p0)) &&
      checkDisj rest
  checkSorted 0 pushes && checkDisj pushes

/-- Build the pinned-state map (`0 ↦ initMain`, `cert.subPres`, and `cert.hints`). -/
def buildFixedMap (cert : DagPushCert) : BinMap AbsState :=
  let m0 := BinMap.empty.set 0 AbsState.initMain
  let m1 := cert.subPres.foldl (fun acc (k, st) => acc.set k st) m0
  cert.hints.foldl (fun acc (k, st) => acc.set k st) m1

/-- Header checks for `checkDagPushSafe` (independent of `pt` entries except `ptSz`). -/
def checkDagPushSafeHeader (ptSz memSize : ℕ) (cert : DagPushCert) (fixed : BinMap AbsState) : Bool :=
  decide (memSize ≤ 65536 ∧ ptSz < 2048 ∧ 0 < cert.subStart ∧ cert.subStart ≤ ptSz ∧
    cert.rejectSt ≠ 0 ∧ cert.rejectSt + 1 < ptSz) &&
  checkPushSpecs cert.pushes &&
  (match fixed.get 0 with | some s0 => leState AbsState.initMain s0 | none => false) &&
  cert.subPres.all (fun (ent, pre) =>
    match fixed.get ent with | some s => leState pre s | none => false)

/-- Apply all outgoing abstract edges `(dst, sout, _)` to `acc`, returning `none` on any
post-fixpoint violation (zero `Prod`-wrapped `BinMap` thunks in kernel reduction!). -/
def applyOuts (fixed : BinMap AbsState) (u : ℕ) :
    List (ℕ × AbsState × Bool) → BinMap AbsState → Option (BinMap AbsState)
  | [], m => some m
  | (dst, sout, _) :: rest, m =>
    match fixed.get dst with
    | some sd => if leState sout sd then applyOuts fixed u rest m else none
    | none =>
      if u < dst then
        let v' := match m.get dst with
          | none => sout
          | some prev => joinState prev sout
        applyOuts fixed u rest (m.set dst v')
      else none

/-- Single state step of `checkOnePassList` returning `Option (BinMap AbsState)`. -/
def checkOnePassStep (ptSz memSize : ℕ) (cert : DagPushCert) (fixed : BinMap AbsState)
    (u : ℕ) (e : PhaseEntry) (acc : BinMap AbsState) : Option (BinMap AbsState) :=
  if u == cert.rejectSt then
    if e.op == opMRegLin && e.nxt == cert.rejectSt + 1 then some acc else none
  else if u == cert.rejectSt + 1 then
    if e.op == opFsmHaltAccept then some acc else none
  else
    match acc.get u with
    | none => some acc
    | some s =>
      match stepOne ptSz memSize cert u e s with
      | none => none
      | some outs => applyOuts fixed u outs acc

/-- **Strict Single-Pass Combined Builder + Post-Fixpoint Verifier (`checkOnePassList`):**
Scans `pt.toList` ONCE (`u = 0, 1, ...`), returning `some finalInv` iff every reachable state
and outgoing edge satisfies the PCC invariant. Uses direct `Option (BinMap AbsState)` matching
so Lean's call-by-name kernel evaluates every `BinMap` update strictly once! -/
def checkOnePassList (ptSz memSize : ℕ) (cert : DagPushCert) (fixed : BinMap AbsState) :
    ℕ → List PhaseEntry → BinMap AbsState → Option (BinMap AbsState)
  | _, [], acc => some acc
  | u, e :: rest, acc =>
    match checkOnePassStep ptSz memSize cert fixed u e acc with
    | none => none
    | some acc' => checkOnePassList ptSz memSize cert fixed (u + 1) rest acc'

theorem checkOnePassList_append (ptSz memSize : ℕ) (cert : DagPushCert) (fixed : BinMap AbsState)
    (u : ℕ) (l1 l2 : List PhaseEntry) (acc : BinMap AbsState) :
    checkOnePassList ptSz memSize cert fixed u (l1 ++ l2) acc =
      match checkOnePassList ptSz memSize cert fixed u l1 acc with
      | none => none
      | some acc1 => checkOnePassList ptSz memSize cert fixed (u + l1.length) l2 acc1 := by
  induction l1 generalizing u acc with
  | nil => simp [checkOnePassList]
  | cons e rest ih =>
    simp only [List.cons_append, List.length_cons, checkOnePassList]
    cases hStep : checkOnePassStep ptSz memSize cert fixed u e acc with
    | none => rfl
    | some acc' =>
      dsimp only
      rw [ih]
      have hEq : u + 1 + rest.length = u + (rest.length + 1) := by omega
      rw [hEq]

/-- **Top-level Single-Pass PCC Safety Verifier (`checkDagPushSafe`):** -/
def checkDagPushSafe (pt : Array PhaseEntry) (memSize : ℕ) (cert : DagPushCert) : Bool :=
  let fixed := buildFixedMap cert
  checkDagPushSafeHeader pt.size memSize cert fixed &&
  (checkOnePassList pt.size memSize cert fixed 0 pt.toList fixed).isSome

/-- Decidable linear checker matching `phaseTableWellFormed` in `WhirVerCore.lean`. -/
def checkPhaseEntryWf (e : PhaseEntry) : Bool :=
  decide (e.op < 39) && decide (e.nxt < fsmHaltSentinel) &&
  (if e.op == opChSplitU64 then
     e.p0 == Goldilocks.ofNat splitModeU32 ||
     e.p0 == Goldilocks.ofNat splitModeByte ||
     e.p0 == Goldilocks.ofNat splitModeBit
   else true) &&
  (if e.op == opChMrkMergeSib1 then e.p1 == 0 || e.p1 == 1 else true)

/-- Decidable linear checker for `phaseTableWellFormed table`. -/
def checkPhaseTableWellFormed (table : Array PhaseEntry) : Bool :=
  decide (table.size ≤ phaseLutSize) && table.toList.all checkPhaseEntryWf

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.fsmScalarStep_of_fsmStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fsmScalarStep_of_fsmStep

end Cryptix.CertiWHIR.Exec.TraceExtract
