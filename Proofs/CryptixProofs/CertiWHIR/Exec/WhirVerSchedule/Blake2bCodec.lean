import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.StepLib
import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.DagSpec

/-!
# `BLAKE2b-512` Memory-Codec & Pure I/O Subroutine Specs (`Blake2bCodec`)

Proves O(1)-composable forward-elimination Hoare specifications for the 9 basic memory-codec
and I/O subroutines of `WhirVerFsm`, together with `BLAKE2b-512` byte-block / `chainBlocks`
streaming lemmas and the `ps_at` slice-indexing tactic:
- `zeroB2From1` (entry points `+0/+8/+9`), `zeroB2_0To8` (entry points `+0/+1`),
- `readPub16`, `readExt5`, `readDigW8`, `copyW8`,
- `b2UnpackRaw`, `b2Unpack`, `assertW8Eq`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. O(1) `seqEmit` Indexing Helper & `Ext5` Word-Pair Arithmetic -/

theorem seqEmit_getElem {b : Nat} :
    ∀ (fs : List (Nat → PhaseEntry)) (k : Nat) (hk : k < fs.length),
      (seqEmit b fs)[k]'(by rw [seqEmit_length]; exact hk) = fs[k] (b + k)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | f :: _, 0, _ => by simp [seqEmit]
  | _ :: rest, k + 1, hk => by
    have hk' : k < rest.length := by simpa using hk
    have ih := seqEmit_getElem (b := b + 1) rest k hk'
    simpa [seqEmit, Nat.add_assoc, Nat.add_comm 1] using ih

theorem phaseSlice_seq_at {table : Array PhaseEntry} {b : Nat} {fs : List (Nat → PhaseEntry)}
    (h : PhaseSlice table b (seqEmit b fs)) (k : Nat) (hk : k < fs.length)
    {pc : Nat} {e : PhaseEntry} (hpc : b + k = pc) (he : fs[k] (b + k) = e) :
    table[pc]? = some e := by
  have h1 := h k (by rw [seqEmit_length]; exact hk)
  rw [seqEmit_getElem fs k hk, he] at h1
  rwa [hpc] at h1

theorem nat_lt_of_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem phaseEntry_ofNat_eq {op1 op2 p01 p02 p11 p12 p21 p22 n1 n2 : Nat}
    (h1 : op1 = op2) (h2 : p01 = p02) (h3 : p11 = p12) (h4 : p21 = p22) (h5 : n1 = n2) :
    PhaseEntry.ofNat op1 p01 p11 p21 n1 = PhaseEntry.ofNat op2 p02 p12 p22 n2 := by
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl

macro "ps_at" h:term "," k:term : tactic =>
  `(tactic| exact phaseSlice_seq_at $h $k
    (nat_lt_of_ble rfl)
    (by (try dsimp only) <;> omega)
    (by apply phaseEntry_ofNat_eq <;> (try simp only [Nat.add_assoc]) <;> first | rfl | omega))

theorem nat_toUInt64_toNat (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 :=
  BitVec.toNat_ofNat n 64

theorem fsmRegSel_idx (s : FsmState) : fsmRegSel s regIdx = s.idx := rfl
theorem fsmRegSel_j   (s : FsmState) : fsmRegSel s regJ   = s.j   := rfl
theorem fsmRegSel_a0  (s : FsmState) : fsmRegSel s regA0  = s.a0  := rfl
theorem fsmRegSel_a1  (s : FsmState) : fsmRegSel s regA1  = s.a1  := rfl

theorem elim_regLin_idx {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {coeff imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regIdx coeff imm nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := (s.a0.add (Goldilocks.ofNat imm)).add ((Goldilocks.ofNat coeff).mul s.idx) } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_regLin htbl (by decide) hrun
  rw [fsmRegSel_idx] at hr'
  exact ⟨f', hf', hr'⟩

theorem elim_regLin_j {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {coeff imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regJ coeff imm nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := (s.a0.add (Goldilocks.ofNat imm)).add ((Goldilocks.ofNat coeff).mul s.j) } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_regLin htbl (by decide) hrun
  rw [fsmRegSel_j] at hr'
  exact ⟨f', hf', hr'⟩

theorem elim_regLin_a0 {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {coeff imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regA0 coeff imm nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := (s.a0.add (Goldilocks.ofNat imm)).add ((Goldilocks.ofNat coeff).mul s.a0) } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_regLin htbl (by decide) hrun
  rw [fsmRegSel_a0] at hr'
  exact ⟨f', hf', hr'⟩

theorem elim_regLin_a1 {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {coeff imm nxt : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMRegLin regA1 coeff imm nxt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 1, st := nxt,
          a0 := (s.a0.add (Goldilocks.ofNat imm)).add ((Goldilocks.ofNat coeff).mul s.a1) } = some true := by
  obtain ⟨f', hf', hr'⟩ := elim_regLin htbl (by decide) hrun
  rw [fsmRegSel_a1] at hr'
  exact ⟨f', hf', hr'⟩

theorem gl_sub_zero (a : Goldilocks) : a.sub Goldilocks.zero = a := by
  apply toZMod_injective
  rw [gl_toZMod_sub, gl_toZMod_zero, sub_zero]

theorem gl_sub_self (a : Goldilocks) : a.sub a = Goldilocks.zero :=
  (gl_sub_eq_zero_iff a a).mpr rfl

theorem mw_eq {m : Nat → GoldilocksExt5} {addr : Nat} {v : GoldilocksExt5} :
    memWrite m addr v addr = v := by simp [memWrite]

theorem mw_ne {m : Nat → GoldilocksExt5} {addr a : Nat} (hne : a ≠ addr) {v : GoldilocksExt5} :
    memWrite m addr v a = m a := by simp [memWrite, beq_false_of_ne hne]

/-- RAM preservation on addresses satisfying predicate `P`. -/
def MemKept (m0 m1 : Nat → GoldilocksExt5) (P : Nat → Prop) : Prop :=
  ∀ a, P a → m1 a = m0 a

theorem memKept_refl (m : Nat → GoldilocksExt5) (P : Nat → Prop) : MemKept m m P :=
  fun _ _ => rfl

theorem memKept_trans {m0 m1 m2 : Nat → GoldilocksExt5} {P : Nat → Prop}
    (h01 : MemKept m0 m1 P) (h12 : MemKept m1 m2 P) : MemKept m0 m2 P :=
  fun a ha => (h12 a ha).trans (h01 a ha)

theorem memKept_mono {m0 m1 : Nat → GoldilocksExt5} {P Q : Nat → Prop}
    (hsub : ∀ a, Q a → P a) (h : MemKept m0 m1 P) : MemKept m0 m1 Q :=
  fun a ha => h a (hsub a ha)

theorem step_lt_2p24_of_accept {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState}
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.step < 2 ^ 24 := by
  cases fuel with
  | zero => simp [runWhirVerFsmFuel] at hrun
  | succ f' =>
    cases hget : table[s.st]? with
    | none => simp [runWhirVerFsmFuel, hget] at hrun
    | some e => exact (fsmStep_of_accept hget hrun).1

/-- Self-maintaining bound on the `b2NextH` allocator across all `2^24` FSM steps. -/
def B2NextHOk (s : FsmState) : Prop :=
  ∃ h : Nat, (s.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat h ∧
    h + 26 * (2 ^ 24 - s.step) < 2 ^ 60

theorem b2NextHOk_preserved {s s' : FsmState} (hok : B2NextHOk s)
    (hstep : s.step ≤ s'.step) (hmem : s'.mem H4MemLayout.b2NextH = s.mem H4MemLayout.b2NextH) :
    B2NextHOk s' := by
  rcases hok with ⟨h, hh, hbd⟩
  exact ⟨h, by rw [hmem, hh], by omega⟩

theorem b2NextHOk_add26 {s s' : FsmState} (hok : B2NextHOk s)
    (hstep : s.step < s'.step) (hlt : s'.step ≤ 2 ^ 24)
    (hh' : ∀ h, (s.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat h →
      (s'.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat (h + 26)) :
    B2NextHOk s' := by
  rcases hok with ⟨h0, hh0, hbd⟩
  exact ⟨h0 + 26, hh' h0 hh0, by omega⟩

theorem gl_regLin_add (a b : Nat) :
    ((Goldilocks.ofNat a).add (Goldilocks.ofNat 0)).add
      ((Goldilocks.ofNat 1).mul (Goldilocks.ofNat b)) = Goldilocks.ofNat (a + b) := by
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
      show Goldilocks.ofNat 1 = Goldilocks.one from rfl,
      gl_add_zero, gl_one_mul, gl_ofNat_add]

theorem gl_regLin_add_imm (a b c : Nat) :
    ((Goldilocks.ofNat a).add (Goldilocks.ofNat c)).add
      ((Goldilocks.ofNat 1).mul (Goldilocks.ofNat b)) = Goldilocks.ofNat (a + c + b) := by
  rw [show Goldilocks.ofNat 1 = Goldilocks.one from rfl, gl_one_mul, gl_ofNat_add, gl_ofNat_add]

theorem gl_regLin_mul2_add (a b c : Nat) :
    ((Goldilocks.ofNat a).add (Goldilocks.ofNat c)).add
      ((Goldilocks.ofNat 2).mul (Goldilocks.ofNat b)) = Goldilocks.ofNat (a + c + 2 * b) := by
  rw [gl_ofNat_add, gl_ofNat_mul, gl_ofNat_add]

theorem gl_regLin_scale_self (k a : Nat) :
    ((Goldilocks.ofNat a).add (Goldilocks.ofNat 0)).add
      ((Goldilocks.ofNat k).mul (Goldilocks.ofNat a)) = Goldilocks.ofNat ((k + 1) * a) := by
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_mul, gl_ofNat_add]
  congr 1; ring

theorem gl_ofNat_ne_of_ne {a b : Nat} (ha : a < Goldilocks.order) (hb : b < Goldilocks.order)
    (hne : a ≠ b) : Goldilocks.ofNat a ≠ Goldilocks.ofNat b := by
  intro heq
  have h := congrArg Goldilocks.toNat heq
  rw [gl_toNat_ofNat_lt ha, gl_toNat_ofNat_lt hb] at h
  exact hne h

theorem elim_brEq_taken {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {imm taken notTaken : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMBrEq 0 imm taken notTaken))
    (ht : taken < Goldilocks.order)
    (heq : s.a0 = Goldilocks.ofNat imm)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := taken } = some true := by
  rcases elim_brEq htbl ht hrun with ⟨_, f', hf', hr'⟩ | ⟨hne, _, _, _⟩
  · exact ⟨f', hf', hr'⟩
  · exact absurd heq hne

theorem elim_brEq_notTaken {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {imm taken notTaken : Nat}
    (htbl : table[s.st]? = some (PhaseEntry.ofNat opMBrEq 0 imm taken notTaken))
    (ht : taken < Goldilocks.order)
    (hne : s.a0 ≠ Goldilocks.ofNat imm)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with step := s.step + 1, st := notTaken } = some true := by
  rcases elim_brEq htbl ht hrun with ⟨heq, _, _, _⟩ | ⟨_, f', hf', hr'⟩
  · exact absurd heq hne
  · exact ⟨f', hf', hr'⟩

/-- Constant `X = ⟨0, 1, 0, 0, 0⟩` stored at `H4MemLayout.constExtX`. -/
abbrev constExtXVal : GoldilocksExt5 := extX

/-- Constant `X^2 = ⟨0, 0, 1, 0, 0⟩` stored at `H4MemLayout.constExtX2`. -/
abbrev constExtX2Val : GoldilocksExt5 := extX2

/-- Pack two `u32` limbs `(lo, hi)` into a `UInt64` word `lo ||| (hi <<< 32)`. -/
@[inline] def u64OfU32Pair (lo hi : Nat) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

/-- Word-pair `Ext5` encoding `⟨lo32, hi32, 0, 0, 0⟩` of a `UInt64` in RAM (`CH_STATE_W`, `B2_BLK_W`, etc.). -/
@[inline] def ext5OfU64W (w : UInt64) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat (w.toNat % 2 ^ 32), Goldilocks.ofNat (w.toNat / 2 ^ 32),
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Extract the `i`-th 64-bit word (`0..15`) of a `Blake2b.Block`. -/
def blockWord (blk : Blake2b.Block) : Nat → UInt64
  | 0  => blk.m0  | 1  => blk.m1  | 2  => blk.m2  | 3  => blk.m3
  | 4  => blk.m4  | 5  => blk.m5  | 6  => blk.m6  | 7  => blk.m7
  | 8  => blk.m8  | 9  => blk.m9  | 10 => blk.m10 | 11 => blk.m11
  | 12 => blk.m12 | 13 => blk.m13 | 14 => blk.m14 | _  => blk.m15

/-- Extract the `i`-th 64-bit word (`0..7`) of a `Digest64`. -/
def digestWord (d : Digest64) : Nat → UInt64
  | 0 => d.w0 | 1 => d.w1 | 2 => d.w2 | 3 => d.w3
  | 4 => d.w4 | 5 => d.w5 | 6 => d.w6 | _ => d.w7

theorem digest64Words_getD_eq (d : Digest64) {i : Nat} (hi : i < 8) :
    (digest64Words d).getD i 0 = digestWord d i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem digest64_ext_words {d1 d2 : Digest64} (h : ∀ i < 8, digestWord d1 i = digestWord d2 i) :
    d1 = d2 := by
  cases d1; cases d2
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [digestWord] at h0 h1 h2 h3 h4 h5 h6 h7
  congr

theorem blake2b_block_ext_words {b1 b2 : Blake2b.Block}
    (h : ∀ i < 16, blockWord b1 i = blockWord b2 i) : b1 = b2 := by
  cases b1; cases b2
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  have h8 := h 8 (by omega); have h9 := h 9 (by omega)
  have h10 := h 10 (by omega); have h11 := h 11 (by omega)
  have h12 := h 12 (by omega); have h13 := h 13 (by omega)
  have h14 := h 14 (by omega); have h15 := h 15 (by omega)
  simp only [blockWord] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  congr

theorem u64OfU32Pair_toNat {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    (u64OfU32Pair lo hi).toNat = lo + 2 ^ 32 * hi := by
  unfold u64OfU32Pair
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, nat_toUInt64_toNat,
    nat_toUInt64_toNat]
  have hlo' : lo % 2 ^ 64 = lo := Nat.mod_eq_of_lt (by omega)
  have hhi' : hi % 2 ^ 64 = hi := Nat.mod_eq_of_lt (by omega)
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hlo', hhi', h32]
  have hsh : (hi <<< 32) % 2 ^ 64 = hi * 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsh]
  have hadd : lo + 2 ^ 32 * hi = lo + hi * 2 ^ 32 := by omega
  rw [hadd]
  by_cases hk : k < 32
  · have h1 : (hi * 2 ^ 32).testBit k = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hsub : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
        rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]
      have hq : hi * 2 ^ 32 / 2 ^ k = hi * 2 ^ (32 - k) := by
        rw [hsub, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      rw [hq, show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      simp
    have h2 : (lo + hi * 2 ^ 32).testBit k = lo.testBit k := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hsub : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
        rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]
      have hq : (lo + hi * 2 ^ 32) / 2 ^ k = lo / 2 ^ k + hi * 2 ^ (32 - k) := by
        rw [hsub, Nat.mul_left_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      rw [hq, show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      simp
    rw [h1, h2, Bool.or_false]
  · have h1 : lo.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (lo + hi * 2 ^ 32).testBit k = (hi * 2 ^ 32).testBit k := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hsub : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by
        rw [← Nat.pow_add, show 32 + (k - 32) = k by omega]
      rw [hsub, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hlo, Nat.zero_add,
        Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 32)]
    rw [h1, h2, Bool.false_or]

theorem u64_reassemble_u32 (w : UInt64) :
    u64OfU32Pair (w.toNat % 2 ^ 32) (w.toNat / 2 ^ 32) = w := by
  apply UInt64.toNat_inj.mp
  have hlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  rw [u64OfU32Pair_toNat (Nat.mod_lt _ (by decide)) (by omega)]
  omega

theorem ext5OfU64W_inj {w1 w2 : UInt64} (h : ext5OfU64W w1 = ext5OfU64W w2) : w1 = w2 := by
  have hc0 := congrArg (fun x : GoldilocksExt5 => x.c0.toNat) h
  have hc1 := congrArg (fun x : GoldilocksExt5 => x.c1.toNat) h
  have hw1 : w1.toNat < 2 ^ 64 := w1.toBitVec.isLt
  have hw2 : w2.toNat < 2 ^ 64 := w2.toBitVec.isLt
  simp only [ext5OfU64W] at hc0 hc1
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hc0 hc1
  apply UInt64.toNat_inj.mp
  omega

theorem ext5_embed_mul_X (v : Goldilocks) :
    (GoldilocksExt5.embed v).mul constExtXVal =
      ⟨Goldilocks.zero, v, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ :=
  ext5_mul_extX v

theorem ext5_u32Pair_mul_X2 (a b : Goldilocks) :
    (⟨a, b, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ : GoldilocksExt5).mul constExtX2Val =
      ⟨Goldilocks.zero, Goldilocks.zero, a, b, Goldilocks.zero⟩ :=
  ext5_mul_extX2 a b

theorem ext5_pack_pair_add (a0 b0 a1 b1 : Goldilocks) :
    (⟨Goldilocks.zero, Goldilocks.zero, a1, b1, Goldilocks.zero⟩ : GoldilocksExt5).add
      ⟨a0, b0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ =
    ⟨a0, b0, a1, b1, Goldilocks.zero⟩ := by
  simp [GoldilocksExt5.add, gl_zero_add, gl_add_zero]

theorem ext5_sub_hi_pair (a0 b0 a1 b1 : Goldilocks) :
    (⟨a0, b0, a1, b1, Goldilocks.zero⟩ : GoldilocksExt5).sub
      ⟨Goldilocks.zero, Goldilocks.zero, a1, b1, Goldilocks.zero⟩ =
    ⟨a0, b0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
  simp [GoldilocksExt5.sub, gl_sub_zero, gl_sub_self]

theorem ext5_embed_add_mul_X (lo hi : Goldilocks) :
    (GoldilocksExt5.embed lo).add ((GoldilocksExt5.embed hi).mul constExtXVal) =
      ⟨lo, hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
  rw [ext5_embed_mul_X]
  simp [GoldilocksExt5.embed, GoldilocksExt5.add, gl_add_zero, gl_zero_add]

theorem ext5_embed_add_embed (a b : Goldilocks) :
    (GoldilocksExt5.embed a).add (GoldilocksExt5.embed b) = GoldilocksExt5.embed (a.add b) := by
  simp [GoldilocksExt5.embed, GoldilocksExt5.add, gl_add_zero]

theorem ext5_embed_mul_embed (a b : Goldilocks) :
    (GoldilocksExt5.embed a).mul (GoldilocksExt5.embed b) = GoldilocksExt5.embed (a.mul b) := by
  apply toModel_injective
  rw [ext5_toModel_mul, toModel_embed, toModel_embed, toModel_embed]
  ext <;> simp [Fp5Model.embed, gl_toZMod_mul]

/-! ## 2. Memory-Region Predicates & `CoreConsts` -/

/-- Core scalar/extension constants loaded by Phase 0 into `mem[0..4]` and `mem[368..369]`. -/
def CoreConsts (mem : Nat → GoldilocksExt5) : Prop :=
  mem H4MemLayout.constZero = GoldilocksExt5.zero ∧
  mem H4MemLayout.constOne = GoldilocksExt5.one ∧
  mem H4MemLayout.constInv2 = inv2Ext5 ∧
  mem H4MemLayout.constGen7 = GoldilocksExt5.embed (Goldilocks.ofNat 7) ∧
  mem H4MemLayout.const2_32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32)) ∧
  mem H4MemLayout.constExtX = constExtXVal ∧
  mem H4MemLayout.constExtX2 = constExtX2Val

theorem coreConsts_preserved {m1 m2 : Nat → GoldilocksExt5}
    (hc : CoreConsts m1) (hp : MemKept m1 m2 (· < 370)) : CoreConsts m2 := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp _ (by decide)]; exact h0
  · rw [hp _ (by decide)]; exact h1
  · rw [hp _ (by decide)]; exact h2
  · rw [hp _ (by decide)]; exact h3
  · rw [hp _ (by decide)]; exact h4
  · rw [hp _ (by decide)]; exact h5
  · rw [hp _ (by decide)]; exact h6

/-- `mem[addr + 0..7]` holds the 8 `ext5OfU64W` words of `d : Digest64`. -/
def MemHasDigestW8 (mem : Nat → GoldilocksExt5) (addr : Nat) (d : Digest64) : Prop :=
  ∀ i < 8, mem (addr + i) = ext5OfU64W (digestWord d i)

/-- `mem[addr + 0..7]` holds 8 raw `(lo, hi, 0, 0, 0)` pairs (before `< 2^32` range checking). -/
def MemHasRawW8 (mem : Nat → GoldilocksExt5) (addr : Nat) (ws : Fin 8 → Goldilocks × Goldilocks) : Prop :=
  ∀ i : Fin 8, mem (addr + i.val) =
    ⟨(ws i).1, (ws i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- `mem[addr + 0..15]` holds the 16 canonical `u32` limbs of `d : Digest64`. -/
def MemHasDigestU32 (mem : Nat → GoldilocksExt5) (addr : Nat) (d : Digest64) : Prop :=
  ∀ i < 16, mem (addr + i) = GoldilocksExt5.embed (digest64U32Limb d i)

/-- `mem[addr + 0..15]` holds the 16 `ext5OfU64W` words of `blk : Blake2b.Block`. -/
def MemHasBlockW16 (mem : Nat → GoldilocksExt5) (addr : Nat) (blk : Blake2b.Block) : Prop :=
  ∀ i < 16, mem (addr + i) = ext5OfU64W (blockWord blk i)

/-- `mem[addr + 0..bs.size-1]` holds the bytes of `bs : ByteArray`. -/
def MemHasByteSlice (mem : Nat → GoldilocksExt5) (addr : Nat) (bs : ByteArray) : Prop :=
  ∀ i < bs.size, mem (addr + i) = GoldilocksExt5.embed (Goldilocks.ofNat (bs.get! i).toNat)

/-- `mem[addr + 0..n-1]` holds `n` canonical `< 2^32` `u32` words matching `readU32LEAt bs (off + i)`. -/
def MemHasU32Bytes (mem : Nat → GoldilocksExt5) (addr : Nat) (bs : ByteArray) : Prop :=
  bs.size % 4 = 0 ∧
  ∀ i < bs.size / 4, mem (addr + i) = GoldilocksExt5.embed (Goldilocks.ofNat (readU32LEAt bs i))

/-- `mem[addr + 0..xs.size-1]` holds the `GoldilocksExt5` array `xs`. -/
def MemHasExt5Array (mem : Nat → GoldilocksExt5) (addr : Nat) (xs : Array GoldilocksExt5) : Prop :=
  ∀ (i : Nat) (hi : i < xs.size), mem (addr + i) = xs[i]'hi

theorem memHasDigestW8_preserved {m1 m2 : Nat → GoldilocksExt5} {addr : Nat} {d : Digest64}
    (h : MemHasDigestW8 m1 addr d) (hp : ∀ i < 8, m2 (addr + i) = m1 (addr + i)) :
    MemHasDigestW8 m2 addr d := fun i hi => by rw [hp i hi]; exact h i hi

theorem memHasDigestU32_preserved {m1 m2 : Nat → GoldilocksExt5} {addr : Nat} {d : Digest64}
    (h : MemHasDigestU32 m1 addr d) (hp : ∀ i < 16, m2 (addr + i) = m1 (addr + i)) :
    MemHasDigestU32 m2 addr d := fun i hi => by rw [hp i hi]; exact h i hi

/-! ## 3. Byte-Stream & `Blake2b.hashWithInit` Incremental Streaming Lemmas -/

/-- Little-endian 4-byte `ByteArray` for a `u32` value `w`. -/
def u32LEBytes (w : Nat) : ByteArray :=
  ⟨#[(w % 256).toUInt8, ((w / 256) % 256).toUInt8,
     ((w / 65536) % 256).toUInt8, ((w / 16777216) % 256).toUInt8]⟩

theorem u32LEBytes_size (w : Nat) : (u32LEBytes w).size = 4 := rfl

/-- Little-endian value of the `len` bytes (`len ≤ 4`) of `bs` starting at `off`. -/
def u32PrefixAt (bs : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | 1 => (LittleEndian.byteOrZero bs off).toNat
  | 2 => (LittleEndian.byteOrZero bs off).toNat +
         256 * (LittleEndian.byteOrZero bs (off + 1)).toNat
  | 3 => (LittleEndian.byteOrZero bs off).toNat +
         256 * (LittleEndian.byteOrZero bs (off + 1)).toNat +
         65536 * (LittleEndian.byteOrZero bs (off + 2)).toNat
  | _ => (LittleEndian.byteOrZero bs off).toNat +
         256 * (LittleEndian.byteOrZero bs (off + 1)).toNat +
         65536 * (LittleEndian.byteOrZero bs (off + 2)).toNat +
         16777216 * (LittleEndian.byteOrZero bs (off + 3)).toNat

theorem u32PrefixAt_lt (bs : ByteArray) (off : Nat) :
    ∀ r ≤ 4, u32PrefixAt bs off r < 256 ^ r
  | 0, _ => by simp [u32PrefixAt]
  | 1, _ => by
    simp only [u32PrefixAt, Nat.pow_one]
    exact (LittleEndian.byteOrZero bs off).toNat_lt
  | 2, _ => by
    simp only [u32PrefixAt]
    have h0 := (LittleEndian.byteOrZero bs off).toNat_lt
    have h1 := (LittleEndian.byteOrZero bs (off + 1)).toNat_lt
    omega
  | 3, _ => by
    simp only [u32PrefixAt]
    have h0 := (LittleEndian.byteOrZero bs off).toNat_lt
    have h1 := (LittleEndian.byteOrZero bs (off + 1)).toNat_lt
    have h2 := (LittleEndian.byteOrZero bs (off + 2)).toNat_lt
    omega
  | 4, _ => by
    simp only [u32PrefixAt]
    have h0 := (LittleEndian.byteOrZero bs off).toNat_lt
    have h1 := (LittleEndian.byteOrZero bs (off + 1)).toNat_lt
    have h2 := (LittleEndian.byteOrZero bs (off + 2)).toNat_lt
    have h3 := (LittleEndian.byteOrZero bs (off + 3)).toNat_lt
    omega

theorem byteOrZero_append_left {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    LittleEndian.byteOrZero (a ++ b) i = LittleEndian.byteOrZero a i := by
  unfold LittleEndian.byteOrZero
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [hi, hi', ↓reduceDIte]
  change (a ++ b).data[i]'hi' = a.data[i]'hi
  simp [ByteArray.data_append, Array.getElem_append_left hi]

theorem byteOrZero_append_right {a b : ByteArray} {i : Nat} (hi : a.size ≤ i) :
    LittleEndian.byteOrZero (a ++ b) i = LittleEndian.byteOrZero b (i - a.size) := by
  unfold LittleEndian.byteOrZero
  by_cases hlt : i < (a ++ b).size
  · have hlt' : i - a.size < b.size := by rw [ByteArray.size_append] at hlt; omega
    simp only [hlt, hlt', ↓reduceDIte]
    change (a ++ b).data[i]'hlt = b.data[i - a.size]'hlt'
    simp [ByteArray.data_append, Array.getElem_append_right hi]
  · have hlt' : ¬(i < a.size + b.size) := by rw [← ByteArray.size_append]; exact hlt
    have hge' : ¬(i - a.size < b.size) := by omega
    simp [hlt', hge']

theorem byteOrZero_push_lt {a : ByteArray} {x : UInt8} {i : Nat} (hi : i < a.size) :
    LittleEndian.byteOrZero (a.push x) i = LittleEndian.byteOrZero a i := by
  unfold LittleEndian.byteOrZero
  have hi' : i < (a.push x).size := by rw [ByteArray.size_push]; omega
  simp only [hi, hi', ↓reduceDIte]
  change (a.push x).data[i]'hi' = a.data[i]'hi
  simp [ByteArray.data_push, Array.getElem_push_lt hi]

theorem byteOrZero_push_eq (a : ByteArray) (x : UInt8) :
    LittleEndian.byteOrZero (a.push x) a.size = x := by
  unfold LittleEndian.byteOrZero
  have hi' : a.size < (a.push x).size := by rw [ByteArray.size_push]; omega
  simp only [hi', ↓reduceDIte]
  change (a.push x).data[a.size]'hi' = x
  simp only [ByteArray.data_push]
  exact Array.getElem_push_eq

theorem byteOrZero_ge {a : ByteArray} {i : Nat} (hi : a.size ≤ i) :
    LittleEndian.byteOrZero a i = 0 := by
  unfold LittleEndian.byteOrZero
  simp [show ¬(i < a.size) by omega]

theorem byteOrZero_lt_eq_get! {a : ByteArray} {i : Nat} (hi : i < a.size) :
    LittleEndian.byteOrZero a i = a.get! i := by
  unfold LittleEndian.byteOrZero
  simp [hi, ByteArray.get!]; rfl

theorem u32PrefixAt_push_prefix {a : ByteArray} {x : UInt8} {off r : Nat}
    (hr : r ≤ 4) (hbound : off + r ≤ a.size) :
    u32PrefixAt (a.push x) off r = u32PrefixAt a off r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp only [u32PrefixAt]; rw [byteOrZero_push_lt (by omega)]
  · simp only [u32PrefixAt]; rw [byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega)]
  · simp only [u32PrefixAt]
    rw [byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega)]
  · simp only [u32PrefixAt]
    rw [byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega),
      byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega)]

theorem u32PrefixAt_push_step {a : ByteArray} {x : UInt8} {off r : Nat}
    (hr : r < 4) (hsz : off + r = a.size) :
    u32PrefixAt (a.push x) off (r + 1) = u32PrefixAt a off r + 256 ^ r * x.toNat := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [u32PrefixAt]
    rw [show off = a.size by omega, byteOrZero_push_eq]; simp
  · simp only [u32PrefixAt]
    rw [byteOrZero_push_lt (by omega), show off + 1 = a.size by omega, byteOrZero_push_eq]; simp
  · simp only [u32PrefixAt]
    rw [byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega),
      show off + 2 = a.size by omega, byteOrZero_push_eq]; rfl
  · simp only [u32PrefixAt]
    rw [byteOrZero_push_lt (by omega), byteOrZero_push_lt (by omega),
      byteOrZero_push_lt (by omega), show off + 3 = a.size by omega, byteOrZero_push_eq]; rfl

theorem u32PrefixAt_append_left {a b : ByteArray} {off r : Nat}
    (hr : r ≤ 4) (hbound : off + r ≤ a.size) :
    u32PrefixAt (a ++ b) off r = u32PrefixAt a off r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp only [u32PrefixAt]; rw [byteOrZero_append_left (by omega)]
  · simp only [u32PrefixAt]; rw [byteOrZero_append_left (by omega), byteOrZero_append_left (by omega)]
  · simp only [u32PrefixAt]
    rw [byteOrZero_append_left (by omega), byteOrZero_append_left (by omega),
      byteOrZero_append_left (by omega)]
  · simp only [u32PrefixAt]
    rw [byteOrZero_append_left (by omega), byteOrZero_append_left (by omega),
      byteOrZero_append_left (by omega), byteOrZero_append_left (by omega)]

theorem u32PrefixAt_4_u32LEBytes {a : ByteArray} {w : Nat} (hw : w < 2 ^ 32) :
    u32PrefixAt (a ++ u32LEBytes w) a.size 4 = w := by
  unfold u32PrefixAt
  rw [byteOrZero_append_right (le_refl _), byteOrZero_append_right (by omega),
    byteOrZero_append_right (by omega), byteOrZero_append_right (by omega)]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  have hMod : ∀ m : Nat, ((m % 256).toUInt8).toNat = m % 256 := fun m => by
    change (m % 256) % 256 = m % 256; exact Nat.mod_mod _ _
  have h0 : (LittleEndian.byteOrZero (u32LEBytes w) 0).toNat = w % 256 := hMod w
  have h1 : (LittleEndian.byteOrZero (u32LEBytes w) 1).toNat = (w / 256) % 256 := hMod (w / 256)
  have h2 : (LittleEndian.byteOrZero (u32LEBytes w) 2).toNat = (w / 65536) % 256 := hMod (w / 65536)
  have h3 : (LittleEndian.byteOrZero (u32LEBytes w) 3).toNat = (w / 16777216) % 256 := hMod (w / 16777216)
  rw [h0, h1, h2, h3]; omega

theorem readU32LEAt_eq_u32PrefixAt {bs : ByteArray} {i : Nat} (hi : 4 * i + 4 ≤ bs.size) :
    readU32LEAt bs i = u32PrefixAt bs (4 * i) 4 := by
  unfold readU32LEAt u32PrefixAt
  simp only [hi, ↓reduceIte, byteOrZero_lt_eq_get! (show 4 * i < bs.size by omega),
    byteOrZero_lt_eq_get! (show 4 * i + 1 < bs.size by omega),
    byteOrZero_lt_eq_get! (show 4 * i + 2 < bs.size by omega),
    byteOrZero_lt_eq_get! (show 4 * i + 3 < bs.size by omega)]

theorem testBit_add_mul_256 {a b m : Nat} (hm : m < 8) :
    (a + 256 * b).testBit m = a.testBit m := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h256 : 256 = 2 ^ m * 2 ^ (8 - m) := by
    rw [← Nat.pow_add, show m + (8 - m) = 8 by omega]
  have hq : (a + 256 * b) / 2 ^ m = a / 2 ^ m + 2 ^ (8 - m) * b := by
    rw [h256, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]
  rw [hq, show 8 - m = (7 - m) + 1 by omega, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
  simp

theorem word64_eq_u64OfU32Pair (bs : ByteArray) (off : Nat) :
    LittleEndian.word64 bs off =
      u64OfU32Pair (u32PrefixAt bs off 4) (u32PrefixAt bs (off + 4) 4) := by
  have hlo : u32PrefixAt bs off 4 < 2 ^ 32 := u32PrefixAt_lt bs off 4 (le_refl _)
  have hhi : u32PrefixAt bs (off + 4) 4 < 2 ^ 32 := u32PrefixAt_lt bs (off + 4) 4 (le_refl _)
  apply UInt64.toNat_inj.mp
  rw [u64OfU32Pair_toNat hlo hhi]
  have hbyte : ∀ (k : Nat), k < 8 → ∀ (x : UInt8),
      (x.toUInt64 <<< (8 * k).toUInt64).toNat = x.toNat * 2 ^ (8 * k) := by
    intro k hk x
    simp only [UInt64.toNat_shiftLeft, nat_toUInt64_toNat, UInt8.toNat_toUInt64]
    have h1 : (8 * k) % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have h2 : (8 * k) % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, Nat.shiftLeft_eq]
    have hlt : x.toNat < 256 := x.toNat_lt
    have hle : 2 ^ (8 * k) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : x.toNat * 2 ^ (8 * k) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _))
        (Nat.le_trans (Nat.mul_le_mul_left 256 hle) (by decide))
    exact Nat.mod_eq_of_lt hmul
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases hbit : bit < 64
  · unfold LittleEndian.word64
    dsimp only [u32PrefixAt]
    have hb : ∀ (j : Nat), j < 8 →
        ((LittleEndian.byteOrZero bs (off + j)).toUInt64 <<< (8 * j).toUInt64).toNat.testBit bit =
        if bit / 8 = j then (LittleEndian.byteOrZero bs (off + j)).toNat.testBit (bit % 8) else false := by
      intro j hj
      rw [hbyte j hj _]
      by_cases hje : bit / 8 = j
      · simp only [hje, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hsub : 2 ^ bit = 2 ^ (8 * j) * 2 ^ (bit % 8) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hsub, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
          ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
      · simp only [hje, ↓reduceIte]
        by_cases hlt : bit < 8 * j
        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hsub : 2 ^ (8 * j) = 2 ^ bit * 2 ^ (8 * j - bit) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hq : (LittleEndian.byteOrZero bs (off + j)).toNat * 2 ^ (8 * j) / 2 ^ bit =
              (LittleEndian.byteOrZero bs (off + j)).toNat * 2 ^ (8 * j - bit) := by
            rw [hsub, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          rw [hq, show 8 * j - bit = (8 * j - bit - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
          simp
        · apply Nat.testBit_lt_two_pow
          have hx : (LittleEndian.byteOrZero bs (off + j)).toNat < 256 := (LittleEndian.byteOrZero bs _).toNat_lt
          have hge : 8 * j + 8 ≤ bit := by omega
          have hpow : 256 * 2 ^ (8 * j) ≤ 2 ^ bit := by
            rw [show 256 * 2 ^ (8 * j) = 2 ^ (8 * j + 8) by rw [Nat.pow_add]; omega]
            exact Nat.pow_le_pow_right (by omega) hge
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)) hpow
    simp only [UInt64.toNat_or, Nat.testBit_or]
    have hb0 : ((LittleEndian.byteOrZero bs off).toUInt64).toNat.testBit bit =
        if bit / 8 = 0 then (LittleEndian.byteOrZero bs off).toNat.testBit (bit % 8) else false := by
      simpa using hb 0 (by omega)
    have hb1 := hb 1 (by omega); have hb2 := hb 2 (by omega); have hb3 := hb 3 (by omega)
    have hb4 := hb 4 (by omega); have hb5 := hb 5 (by omega); have hb6 := hb 6 (by omega)
    have hb7 := hb 7 (by omega)
    change ((LittleEndian.byteOrZero bs (off + 1)).toUInt64 <<< 8).toNat.testBit bit = _ at hb1
    change ((LittleEndian.byteOrZero bs (off + 2)).toUInt64 <<< 16).toNat.testBit bit = _ at hb2
    change ((LittleEndian.byteOrZero bs (off + 3)).toUInt64 <<< 24).toNat.testBit bit = _ at hb3
    change ((LittleEndian.byteOrZero bs (off + 4)).toUInt64 <<< 32).toNat.testBit bit = _ at hb4
    change ((LittleEndian.byteOrZero bs (off + 5)).toUInt64 <<< 40).toNat.testBit bit = _ at hb5
    change ((LittleEndian.byteOrZero bs (off + 6)).toUInt64 <<< 48).toNat.testBit bit = _ at hb6
    change ((LittleEndian.byteOrZero bs (off + 7)).toUInt64 <<< 56).toNat.testBit bit = _ at hb7
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    have h0 := (LittleEndian.byteOrZero bs off).toNat_lt
    have h1 := (LittleEndian.byteOrZero bs (off + 1)).toNat_lt
    have h2 := (LittleEndian.byteOrZero bs (off + 2)).toNat_lt
    have h3 := (LittleEndian.byteOrZero bs (off + 3)).toNat_lt
    have h4 := (LittleEndian.byteOrZero bs (off + 4)).toNat_lt
    have h5 := (LittleEndian.byteOrZero bs (off + 5)).toNat_lt
    have h6 := (LittleEndian.byteOrZero bs (off + 6)).toNat_lt
    have h7 := (LittleEndian.byteOrZero bs (off + 7)).toNat_lt
    have hm : bit % 8 < 8 := Nat.mod_lt bit (by omega)
    have hdiv : bit / 8 = 0 ∨ bit / 8 = 1 ∨ bit / 8 = 2 ∨ bit / 8 = 3 ∨
                bit / 8 = 4 ∨ bit / 8 = 5 ∨ bit / 8 = 6 ∨ bit / 8 = 7 := by omega
    have hdivBit : ∀ (v : Nat) (k : Nat), bit / 8 = k →
        v.testBit bit = (v / 2 ^ (8 * k)).testBit (bit % 8) := fun v k hk => by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * k + bit % 8 = bit by omega]
    set b0 := (LittleEndian.byteOrZero bs off).toNat
    set b1 := (LittleEndian.byteOrZero bs (off + 1)).toNat
    set b2 := (LittleEndian.byteOrZero bs (off + 2)).toNat
    set b3 := (LittleEndian.byteOrZero bs (off + 3)).toNat
    set b4 := (LittleEndian.byteOrZero bs (off + 4)).toNat
    set b5 := (LittleEndian.byteOrZero bs (off + 5)).toNat
    set b6 := (LittleEndian.byteOrZero bs (off + 6)).toNat
    set b7 := (LittleEndian.byteOrZero bs (off + 7)).toNat
    set sum := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)
    rcases hdiv with hd | hd | hd | hd | hd | hd | hd | hd
    · conv_lhs => simp [hd]
      rw [hdivBit sum 0 hd]
      rw [show sum / 2 ^ (8 * 0) = b0 + 256 * (b1 + 256 * b2 + 65536 * b3 + 16777216 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 1 hd]
      rw [show sum / 2 ^ (8 * 1) = b1 + 256 * (b2 + 256 * b3 + 65536 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 2 hd]
      rw [show sum / 2 ^ (8 * 2) = b2 + 256 * (b3 + 256 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 3 hd]
      rw [show sum / 2 ^ (8 * 3) = b3 + 256 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 4 hd]
      rw [show sum / 2 ^ (8 * 4) = b4 + 256 * (b5 + 256 * b6 + 65536 * b7) by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 5 hd]
      rw [show sum / 2 ^ (8 * 5) = b5 + 256 * (b6 + 256 * b7) by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 6 hd]
      rw [show sum / 2 ^ (8 * 6) = b6 + 256 * b7 by
        dsimp only [sum]; omega, testBit_add_mul_256 hm]
    · conv_lhs => simp [hd]
      rw [hdivBit sum 7 hd]
      rw [show sum / 2 ^ (8 * 7) = b7 by dsimp only [sum]; omega]
  · have hlhs : (LittleEndian.word64 bs off).toNat < 2 ^ 64 := (LittleEndian.word64 bs off).toBitVec.isLt
    have hrhs : u32PrefixAt bs off 4 + 2 ^ 32 * u32PrefixAt bs (off + 4) 4 < 2 ^ 64 := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlhs (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrhs (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Zero-padded `u32PrefixAt`: when `off + r = bs.size` (`r < 4`), `u32PrefixAt bs off 4 = u32PrefixAt bs off r`. -/
theorem u32PrefixAt_pad4 {bs : ByteArray} {off r : Nat} (hr : r < 4) (hsz : off + r = bs.size) :
    u32PrefixAt bs off 4 = u32PrefixAt bs off r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [u32PrefixAt]
    rw [byteOrZero_ge (i := off) (by omega), byteOrZero_ge (i := off + 1) (by omega),
      byteOrZero_ge (i := off + 2) (by omega), byteOrZero_ge (i := off + 3) (by omega)]; rfl
  · simp only [u32PrefixAt]
    rw [byteOrZero_ge (i := off + 1) (by omega), byteOrZero_ge (i := off + 2) (by omega),
      byteOrZero_ge (i := off + 3) (by omega)]; simp
  · simp only [u32PrefixAt]
    rw [byteOrZero_ge (i := off + 2) (by omega), byteOrZero_ge (i := off + 3) (by omega)]; simp
  · simp only [u32PrefixAt]
    rw [byteOrZero_ge (i := off + 3) (by omega)]; simp

theorem u32PrefixAt_past_end {bs : ByteArray} {off : Nat} (hge : bs.size ≤ off) :
    u32PrefixAt bs off 4 = 0 := by
  simp only [u32PrefixAt]
  rw [byteOrZero_ge (i := off) (by omega), byteOrZero_ge (i := off + 1) (by omega),
    byteOrZero_ge (i := off + 2) (by omega), byteOrZero_ge (i := off + 3) (by omega)]; rfl

theorem bytesBlock_congr {a b : ByteArray} {off : Nat}
    (h : ∀ k < 128, LittleEndian.byteOrZero a (off + k) = LittleEndian.byteOrZero b (off + k)) :
    Blake2b.bytesBlock a off = Blake2b.bytesBlock b off := by
  have hw : ∀ j < 16, LittleEndian.word64 a (off + 8 * j) = LittleEndian.word64 b (off + 8 * j) := by
    intro j hj
    unfold LittleEndian.word64
    have h0 := h (8 * j) (by omega); have h1 := h (8 * j + 1) (by omega)
    have h2 := h (8 * j + 2) (by omega); have h3 := h (8 * j + 3) (by omega)
    have h4 := h (8 * j + 4) (by omega); have h5 := h (8 * j + 5) (by omega)
    have h6 := h (8 * j + 6) (by omega); have h7 := h (8 * j + 7) (by omega)
    simp only [← Nat.add_assoc] at h1 h2 h3 h4 h5 h6 h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold Blake2b.bytesBlock
  have hw0 : LittleEndian.word64 a off = LittleEndian.word64 b off := hw 0 (by omega)
  rw [hw0, hw 1 (by omega), hw 2 (by omega), hw 3 (by omega),
    hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega),
    hw 8 (by omega), hw 9 (by omega), hw 10 (by omega), hw 11 (by omega),
    hw 12 (by omega), hw 13 (by omega), hw 14 (by omega), hw 15 (by omega)]

theorem chainBlocks_step_append (h : Digest64) (blockAt : Nat → Blake2b.Block)
    (tLo tHi : UInt64) (startIdx : Nat) :
    ∀ n, Blake2b.chainBlocks h blockAt tLo tHi startIdx (n + 1) =
      let (hPre, tLoPre, tHiPre) := Blake2b.chainBlocks h blockAt tLo tHi startIdx n
      let (tLo', tHi') := Blake2b.addCounter tLoPre tHiPre 128
      (Blake2b.compress hPre (blockAt (startIdx + n)) tLo' tHi' false, tLo', tHi')
  | 0 => by simp [Blake2b.chainBlocks]
  | n + 1 => by
    conv_lhs => unfold Blake2b.chainBlocks
    dsimp only
    rw [chainBlocks_step_append _ blockAt _ _ (startIdx + 1) n]
    conv_rhs => unfold Blake2b.chainBlocks
    dsimp only
    rw [show startIdx + 1 + n = startIdx + (n + 1) by omega]

theorem chainBlocks_counter_small (h : Digest64) (blockAt : Nat → Blake2b.Block) :
    ∀ n, 128 * n < 2 ^ 32 →
      (Blake2b.chainBlocks h blockAt 0 0 0 n).2 = ((128 * n).toUInt64, 0)
  | 0, _ => rfl
  | n + 1, hlt => by
    rw [chainBlocks_step_append]
    have ih := chainBlocks_counter_small h blockAt n (by omega)
    rcases hcb : Blake2b.chainBlocks h blockAt 0 0 0 n with ⟨hPre, tLoPre, tHiPre⟩
    rw [hcb] at ih
    simp only [Prod.mk.injEq] at ih
    rcases ih with ⟨rfl, rfl⟩
    dsimp only [Blake2b.addCounter]
    have hadd : (128 * n).toUInt64 + 128 = (128 * (n + 1)).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, nat_toUInt64_toNat, nat_toUInt64_toNat]
      have h128 : (128 : UInt64).toNat = 128 := rfl
      rw [h128, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hnotlt : ¬((128 * (n + 1)).toUInt64 < (128 * n).toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, nat_toUInt64_toNat, nat_toUInt64_toNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hadd, show (if (128 * (n + 1)).toUInt64 < (128 * n).toUInt64 then (0 : UInt64) + 1 else 0) = 0 from by
      simp only [hnotlt, ↓reduceIte]]

theorem chainBlocks_congr (h : Digest64) {f g : Nat → Blake2b.Block}
    (tLo tHi : UInt64) (startIdx : Nat) :
    ∀ n, (∀ i < n, f (startIdx + i) = g (startIdx + i)) →
      Blake2b.chainBlocks h f tLo tHi startIdx n = Blake2b.chainBlocks h g tLo tHi startIdx n
  | 0, _ => rfl
  | n + 1, hfg => by
    simp only [Blake2b.chainBlocks]
    rw [show f startIdx = g startIdx from by simpa using hfg 0 (by omega)]
    exact chainBlocks_congr _ _ _ (startIdx + 1) n (fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hfg (i + 1) (by omega))

theorem hashWithInit_of_chain {h0 : Digest64} {acc : ByteArray} {q : Nat} {finalBlk : Blake2b.Block}
    (hsz : acc.size < 2 ^ 32)
    (hq : acc.size = 0 → q = 0)
    (hqpos : acc.size > 0 → q = (acc.size - 1) / 128)
    (hblk : acc.size = 0 → finalBlk = Blake2b.Block.zero)
    (hblkPos : acc.size > 0 → finalBlk = Blake2b.bytesBlock acc (128 * q)) :
    Blake2b.compress
      (if q = 0 then h0
       else (Blake2b.chainBlocks h0 (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q).1)
      finalBlk acc.size.toUInt64 0 true =
    Blake2b.hashWithInit h0 acc := by
  unfold Blake2b.hashWithInit Blake2b.hashBlocksFrom
  by_cases h0z : acc.size = 0
  · have hq0 := hq h0z
    simp [h0z, hq0, hblk h0z]
  · have hpos : acc.size > 0 := Nat.pos_of_ne_zero h0z
    have hqeq := hqpos hpos
    simp only [h0z, ↓reduceIte, ← hqeq]
    have hcbCnt := chainBlocks_counter_small h0 (fun i => Blake2b.bytesBlock acc (128 * i)) q (by omega)
    rcases hcb : Blake2b.chainBlocks h0 (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q with
      ⟨hPre, tLoPre, tHiPre⟩
    rw [hcb] at hcbCnt
    simp only [Prod.mk.injEq] at hcbCnt
    rcases hcbCnt with ⟨rfl, rfl⟩
    dsimp only [Blake2b.addCounter]
    have hadd : (128 * q).toUInt64 + (acc.size - 128 * q).toUInt64 = acc.size.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, nat_toUInt64_toNat, nat_toUInt64_toNat, nat_toUInt64_toNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hnotlt : ¬(acc.size.toUInt64 < (128 * q).toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, nat_toUInt64_toNat, nat_toUInt64_toNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hadd, show (if acc.size.toUInt64 < (128 * q).toUInt64 then (0 : UInt64) + 1 else 0) = 0 from by
      simp only [hnotlt, ↓reduceIte], hblkPos hpos]
    by_cases hq0 : q = 0
    · subst hq0; simp [Blake2b.chainBlocks] at hcb; rcases hcb with ⟨rfl, _⟩; rfl
    · simp [hq0]

/-! ## 4. Memory-Zeroing & Basic I/O Subroutines -/

section BasicSubs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- `zeroB2From1` entered at offset `off` (`0 ≤ off ≤ 15`): zeroes `b2BlkW + 1 + off .. b2BlkW + 15`
and returns to `raL2`. Covers `zeroB2From1` (`off=0`), `zeroB2From9` (`off=8`), `zeroB2From10` (`off=9`). -/
theorem sub_zeroB2From1_at {pcs : SubPc} {fuel retSt off : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hoff : off ≤ 15)
    (hst : s.st = pcs.zeroB2From1 + off)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ k, 1 + off ≤ k → k ≤ 15 → s'.mem (H4MemLayout.b2BlkW + k) = GoldilocksExt5.zero) ∧
      MemKept s.mem s'.mem (fun a => ¬(H4MemLayout.b2BlkW + 1 + off ≤ a ∧ a ≤ H4MemLayout.b2BlkW + 15)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hstep_go : ∀ (rem : Nat) (hrem : rem ≤ 15) {f : Nat} {st0 : FsmState},
      st0.st = pcs.zeroB2From1 + (15 - rem) →
      (st0.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∀ k, 1 + (15 - rem) ≤ k → k ≤ 15 → s'.mem (H4MemLayout.b2BlkW + k) = GoldilocksExt5.zero) ∧
        MemKept st0.mem s'.mem (fun a => ¬(H4MemLayout.b2BlkW + 1 + (15 - rem) ≤ a ∧ a ≤ H4MemLayout.b2BlkW + 15)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 hra0 hr0
      obtain ⟨_, f1, hf1, hr1⟩ := elim_ret
        (by rw [hst0]; ps_at hsub, 15) (by rw [hst0]; ps_at hsub, 16)
        (gl_lt_order_of_le_65536 (by decide)) hr0
      refine ⟨f1, _, hf1, ?_, ?_, fun k hk1 hk2 => by omega, ?_, hr1⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hra0 hr0
      set k0 : Nat := 15 - (r + 1)
      have hinst : table[st0.st]? =
          some (PhaseEntry.ofNat opMStoreImm (H4MemLayout.b2BlkW + 1 + k0) 0 0 (pcs.zeroB2From1 + (k0 + 1))) := by
        rw [hst0]
        have hk : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 7 ∨
                  k0 = 8 ∨ k0 = 9 ∨ k0 = 10 ∨ k0 = 11 ∨ k0 = 12 ∨ k0 = 13 ∨ k0 = 14 := by omega
        rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · rw [h]; ps_at hsub, 0
        · rw [h]; ps_at hsub, 1
        · rw [h]; ps_at hsub, 2
        · rw [h]; ps_at hsub, 3
        · rw [h]; ps_at hsub, 4
        · rw [h]; ps_at hsub, 5
        · rw [h]; ps_at hsub, 6
        · rw [h]; ps_at hsub, 7
        · rw [h]; ps_at hsub, 8
        · rw [h]; ps_at hsub, 9
        · rw [h]; ps_at hsub, 10
        · rw [h]; ps_at hsub, 11
        · rw [h]; ps_at hsub, 12
        · rw [h]; ps_at hsub, 13
        · rw [h]; ps_at hsub, 14
      obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs hinst
        (gl_lt_order_of_le_65536 (by unfold H4MemLayout.b2BlkW; omega)) hr0
      have hra1 : (memWrite st0.mem (H4MemLayout.b2BlkW + 1 + k0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.raL2).c0 =
          Goldilocks.ofNat retSt := by
        rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega)]; exact hra0
      obtain ⟨f2, s2, hf2, hstep2, hst2, hzero2, hpres2, hr2⟩ :=
        ih (by omega) (by dsimp only; omega) hra1 hr1
      refine ⟨f2, s2, by omega, by dsimp only at hstep2; omega, hst2, ?_, ?_, hr2⟩
      · intro k hk1 hk2
        by_cases hkeq : k = 1 + k0
        · rw [hkeq, hpres2 _ (by omega)]
          dsimp only
          rw [show H4MemLayout.b2BlkW + (1 + k0) = H4MemLayout.b2BlkW + 1 + k0 by omega, mw_eq]
          rfl
        · exact hzero2 k (by omega) hk2
      · intro a ha
        rw [hpres2 a (by omega)]
        dsimp only
        rw [mw_ne (by omega)]
  have h1 := hstep_go (15 - off) (by omega) (by rw [Nat.sub_sub_self hoff]; exact hst) hra hrun
  simpa [Nat.sub_sub_self hoff] using h1

/-- `zeroB2_0To8` entered at offset `off` (`0 ≤ off ≤ 9`): zeroes `b2BlkW + off .. b2BlkW + 8`
and returns to `raL2`. Covers `zeroB2_0To8` (`off=0`) and `zeroB2_1To8` (`off=1`). -/
theorem sub_zeroB2_0To8_at {pcs : SubPc} {fuel retSt off : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hoff : off ≤ 9)
    (hst : s.st = pcs.zeroB2_0To8 + off)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ k, off ≤ k → k ≤ 8 → s'.mem (H4MemLayout.b2BlkW + k) = GoldilocksExt5.zero) ∧
      MemKept s.mem s'.mem (fun a => ¬(H4MemLayout.b2BlkW + off ≤ a ∧ a ≤ H4MemLayout.b2BlkW + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hstep_go : ∀ (rem : Nat) (hrem : rem ≤ 9) {f : Nat} {st0 : FsmState},
      st0.st = pcs.zeroB2_0To8 + (9 - rem) →
      (st0.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∀ k, 9 - rem ≤ k → k ≤ 8 → s'.mem (H4MemLayout.b2BlkW + k) = GoldilocksExt5.zero) ∧
        MemKept st0.mem s'.mem (fun a => ¬(H4MemLayout.b2BlkW + (9 - rem) ≤ a ∧ a ≤ H4MemLayout.b2BlkW + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 hra0 hr0
      obtain ⟨_, f1, hf1, hr1⟩ := elim_ret
        (by rw [hst0]; ps_at hsub, 9) (by rw [hst0]; ps_at hsub, 10)
        (gl_lt_order_of_le_65536 (by decide)) hr0
      refine ⟨f1, _, hf1, ?_, ?_, fun k hk1 hk2 => by omega, ?_, hr1⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hra0 hr0
      set k0 : Nat := 9 - (r + 1)
      have hinst : table[st0.st]? =
          some (PhaseEntry.ofNat opMStoreImm (H4MemLayout.b2BlkW + k0) 0 0 (pcs.zeroB2_0To8 + (k0 + 1))) := by
        rw [hst0]
        have hk : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 7 ∨ k0 = 8 := by omega
        rcases hk with h | h | h | h | h | h | h | h | h
        · rw [h]; ps_at hsub, 0
        · rw [h]; ps_at hsub, 1
        · rw [h]; ps_at hsub, 2
        · rw [h]; ps_at hsub, 3
        · rw [h]; ps_at hsub, 4
        · rw [h]; ps_at hsub, 5
        · rw [h]; ps_at hsub, 6
        · rw [h]; ps_at hsub, 7
        · rw [h]; ps_at hsub, 8
      obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs hinst
        (gl_lt_order_of_le_65536 (by unfold H4MemLayout.b2BlkW; omega)) hr0
      have hra1 : (memWrite st0.mem (H4MemLayout.b2BlkW + k0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.raL2).c0 =
          Goldilocks.ofNat retSt := by
        rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega)]; exact hra0
      obtain ⟨f2, s2, hf2, hstep2, hst2, hzero2, hpres2, hr2⟩ :=
        ih (by omega) (by dsimp only; omega) hra1 hr1
      refine ⟨f2, s2, by omega, by dsimp only at hstep2; omega, hst2, ?_, ?_, hr2⟩
      · intro k hk1 hk2
        by_cases hkeq : k = k0
        · rw [hkeq, hpres2 _ (by omega)]; dsimp only; rw [mw_eq]; rfl
        · exact hzero2 k (by omega) hk2
      · intro a ha
        rw [hpres2 a (by omega)]; dsimp only; rw [mw_ne (by omega)]
  have h1 := hstep_go (9 - off) (by omega) (by rw [Nat.sub_sub_self hoff]; exact hst) hra hrun
  simpa [Nat.sub_sub_self hoff] using h1

/-- `sub_read_ext5`: reads 5 canonical `Goldilocks` witness scalars into `ret0 : GoldilocksExt5`
and returns to `raL0`. Preserves all memory outside `{ret0}`. -/
theorem sub_readExt5_spec {pcs : SubPc} {fuel retSt : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.readExt5 (emitSubReadExt5 pcs))
    (hst : s.st = pcs.readExt5)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (v : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      s'.mem H4MemLayout.ret0 = v ∧
      MemKept s.mem s'.mem (· ≠ H4MemLayout.ret0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_witA0 (by ps_at hsub, 1) hr1
  dsimp only at hr2
  obtain ⟨f3, hf3, hr3⟩ := elim_eRotate (by ps_at hsub, 2) hr2
  dsimp only at hr3
  obtain ⟨f4, hf4, hr4⟩ := elim_witA0 (by ps_at hsub, 3) hr3
  dsimp only at hr4
  obtain ⟨f5, hf5, hr5⟩ := elim_eRotate (by ps_at hsub, 4) hr4
  dsimp only at hr5
  obtain ⟨f6, hf6, hr6⟩ := elim_witA0 (by ps_at hsub, 5) hr5
  dsimp only at hr6
  obtain ⟨f7, hf7, hr7⟩ := elim_eRotate (by ps_at hsub, 6) hr6
  dsimp only at hr7
  obtain ⟨f8, hf8, hr8⟩ := elim_witA0 (by ps_at hsub, 7) hr7
  dsimp only at hr8
  obtain ⟨f9, hf9, hr9⟩ := elim_eRotate (by ps_at hsub, 8) hr8
  dsimp only at hr9
  obtain ⟨f10, hf10, hr10⟩ := elim_witA0 (by ps_at hsub, 9) hr9
  dsimp only at hr10
  obtain ⟨f11, hf11, hr11⟩ := elim_eRotate (by ps_at hsub, 10) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeE_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_ret
    (by ps_at hsub, 12)
    (by ps_at hsub, 13)
    (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  refine ⟨⟨tape.witScalar (s.step + 1), tape.witScalar (s.step + 1 + 1 + 1),
    tape.witScalar (s.step + 1 + 1 + 1 + 1 + 1),
    tape.witScalar (s.step + 1 + 1 + 1 + 1 + 1 + 1 + 1),
    tape.witScalar (s.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)⟩,
    f13, _, by omega, ?_, ?_, ?_, ?_, hr13⟩
  · dsimp only; omega
  · dsimp only; rw [mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · dsimp only; rw [mw_eq]
  · intro a ha; dsimp only; rw [mw_ne ha]

/-- `sub_copy_w8`: copies `mem[src + 0..7]` to `mem[dst + 0..7]` (assuming `src, dst + 8 < Goldilocks.order`,
`dst` disjoint from `{raL0, arg0, arg1, subI0}`, `src` disjoint from `{subI0}`, and `src, dst` disjoint). -/
theorem sub_copyW8_spec {pcs : SubPc} {fuel retSt src dst : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hst : s.st = pcs.copyW8)
    (hsrc : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (hdst : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst)
    (hsrc_lt : src + 8 < Goldilocks.order) (hdst_lt : dst + 8 < Goldilocks.order)
    (hdisj_ctl : ∀ k < 8, dst + k ≠ H4MemLayout.raL0 ∧ dst + k ≠ H4MemLayout.arg0 ∧
      dst + k ≠ H4MemLayout.arg1 ∧ dst + k ≠ H4MemLayout.subI0)
    (hdisj_src : ∀ k < 8, src + k ≠ H4MemLayout.subI0)
    (hdisj_sd : ∀ i < 8, ∀ j < 8, dst + j ≠ src + i)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.copyW8 + 14 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ i < 8, s'.mem (dst + i) = s.mem (src + i)) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ ¬(dst ≤ a ∧ a < dst + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs
    (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 8) {f : Nat} {st0 : FsmState},
      st0.st = pcs.copyW8 + 1 →
      (st0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (8 - rem) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src →
      (st0.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∀ i, 8 - rem ≤ i → i < 8 → s'.mem (dst + i) = st0.mem (src + i)) ∧
        MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ ¬(dst + (8 - rem) ≤ a ∧ a < dst + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 hi0 _ _ hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken
        (by ps_at hsub, 2)
        (by omega) hi0 hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_ret
        (by ps_at hsub, 12)
        (by ps_at hsub, 13)
        (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      refine ⟨f3, _, by omega, ?_, ?_, fun i h1 h2 => by omega, ?_, hr3⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hi0 hsrc0 hdst0 hra0 hr
      set idx : Nat := 8 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken
        (by ps_at hsub, 2)
        (by omega)
        (by dsimp only; rw [hi0]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
              (by unfold Goldilocks.order; omega) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_movIdx (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 4)
        (gl_lt_order_of_le_65536 (by decide)) hr3
      dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin (by ps_at hsub, 5) (by decide) hr4
      dsimp only at hr5
      have ha5n : 0 + (((st0.mem H4MemLayout.arg0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI0).c0)).toNat = src + idx := by
        rw [hsrc0, hi0, gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_idx (by ps_at hsub, 6)
        (by rw [fsmRegSel_idx]; dsimp only; rw [ha5n]; omega) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 7)
        (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_regLin (by ps_at hsub, 8) (by decide) hr7
      dsimp only at hr8
      have ha8n : 0 + (((st0.mem H4MemLayout.arg1).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI0).c0)).toNat = dst + idx := by
        rw [hdst0, hi0, gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_idx (by ps_at hsub, 9)
        (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_incMem
        (by ps_at hsub, 10)
        (by ps_at hsub, 11)
        (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      have hctl := hdisj_ctl idx (by omega)
      obtain ⟨fFin, sFin, hfFin, hstepFin, hstFin, hcopyFin, hpresFin, hrFin⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; exact hctl.2.2.2.symm),
                hi0, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                show idx + 1 = 8 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; exact hctl.2.1.symm), hsrc0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; exact hctl.2.2.1.symm), hdst0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; exact hctl.1.symm), hra0])
          hr10
      refine ⟨fFin, sFin, by omega, by dsimp only at hstepFin; omega, hstFin, ?_, ?_, hrFin⟩
      · intro i hi1 hi2
        by_cases hieq : i = idx
        · rw [hieq, hpresFin (dst + idx) ⟨hctl.2.2.2, by omega⟩]
          dsimp only
          rw [mw_ne hctl.2.2.2, fsmRegSel_idx]
          dsimp only
          rw [show dst + idx = 0 + (((st0.mem H4MemLayout.arg1).c0.add (Goldilocks.ofNat 0)).add
            ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI0).c0)).toNat from ha8n.symm, mw_eq]
          rw [fsmRegSel_idx]; dsimp only; rw [ha5n]
        · rw [hcopyFin i (by omega) hi2]
          dsimp only
          rw [mw_ne (hdisj_src i hi2), mw_ne (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; exact (hdisj_sd i hi2 idx (by omega)).symm)]
      · intro a ha
        rw [hpresFin a ⟨ha.1, by omega⟩]
        dsimp only
        rw [mw_ne ha.1, mw_ne (by rw [fsmRegSel_idx]; dsimp only; rw [ha8n]; omega)]
  have hi0_0 : (memWrite s.mem H4MemLayout.subI0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.subI0).c0 =
      Goldilocks.ofNat (8 - 8) := by rw [mw_eq]; rfl
  have hsrc0 : (memWrite s.mem H4MemLayout.subI0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.arg0).c0 =
      Goldilocks.ofNat src := by rw [mw_ne (by decide), hsrc]
  have hdst0 : (memWrite s.mem H4MemLayout.subI0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.arg1).c0 =
      Goldilocks.ofNat dst := by rw [mw_ne (by decide), hdst]
  have hra0 : (memWrite s.mem H4MemLayout.subI0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.raL0).c0 =
      Goldilocks.ofNat retSt := by rw [mw_ne (by decide), hra]
  let s0 : FsmState := { s with
    step := s.step + 1, st := pcs.copyW8 + 0 + 1,
    mem := memWrite s.mem H4MemLayout.subI0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) }
  obtain ⟨f', s', hf', hstep', hst', hcopy', hpres', hr'⟩ :=
    hloop 8 (le_refl _) (st0 := s0) rfl hi0_0 hsrc0 hdst0 hra0 hr0
  refine ⟨f', s', by omega, by dsimp only [s0] at hstep'; omega, hst', ?_, ?_, hr'⟩
  · intro i hi
    rw [hcopy' i (by omega) hi]; dsimp only [s0]; rw [mw_ne (hdisj_src i hi)]
  · intro a ha
    rw [hpres' a ⟨ha.1, by omega⟩]; dsimp only [s0]; rw [mw_ne ha.1]

private theorem sub_readPub16_inner {pcs : SubPc}
    (hsub : PhaseSlice table pcs.readPub16 (emitSubReadPub16 pcs))
    (rem : Nat) (hrem : rem ≤ 4) {f dst0 : Nat} {st0 : FsmState} {v : GoldilocksExt5}
    (hst0 : st0.st = pcs.readPub16 + 10)
    (hi1 : (st0.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat (4 - rem))
    (harg1' : (st0.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat (dst0 + (4 - rem)))
    (ht0 : st0.mem H4MemLayout.subT0 = v)
    (hd0 : dst0 + 4 < Goldilocks.order)
    (hpcs : pcs.readPub16 + 25 < Goldilocks.order)
    (hdisj0 : ∀ k < 4, dst0 + k ≠ H4MemLayout.arg1 ∧ dst0 + k ≠ H4MemLayout.subI1 ∧ dst0 + k ≠ H4MemLayout.subT0)
    (hr : runWhirVerFsmFuel table pubIo memSize tape f st0 = some true) :
    ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = pcs.readPub16 + 21 ∧
      (s'.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat (dst0 + 4) ∧
      (∀ u, 4 - rem ≤ u → u < 4 →
        s'.mem (dst0 + u) = GoldilocksExt5.embed (match u - (4 - rem) with
          | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | _ => v.c3)) ∧
      MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.subI1 ∧
        a ≠ H4MemLayout.subT0 ∧ ¬(dst0 + (4 - rem) ≤ a ∧ a < dst0 + 4)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  induction rem generalizing f st0 v with
  | zero =>
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
      (by rw [hst0]; ps_at hsub, 10)
      (gl_lt_order_of_le_65536 (by decide)) hr
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken
      (by ps_at hsub, 11)
      (by omega) hi1 hr1
    dsimp only at hr2
    refine ⟨f2, _, by omega, ?_, ?_, ?_, fun u h1 h2 => by omega, ?_, hr2⟩
    · dsimp only; omega
    · rfl
    · exact harg1'
    · intro _ _; rfl
  | succ r ih =>
    set u0 : Nat := 4 - (r + 1)
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
      (by rw [hst0]; ps_at hsub, 10)
      (gl_lt_order_of_le_65536 (by decide)) hr
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken
      (by ps_at hsub, 11)
      (by omega)
      (by dsimp only; rw [hi1]
          exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
            (by unfold Goldilocks.order; omega) (by omega)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at hsub, 12)
      (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_eRotate (by ps_at hsub, 13) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by ps_at hsub, 14)
      (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨f6, hf6, hr6⟩ := elim_setE0 (by ps_at hsub, 15) hr5
    dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 16)
      (gl_lt_order_of_le_65536 (by decide)) hr6
    dsimp only at hr7
    have hd_eq : ∀ w, 0 + (memWrite st0.mem H4MemLayout.subT0 w H4MemLayout.arg1).c0.toNat = dst0 + u0 := fun w => by
      rw [mw_ne (by decide), harg1', Nat.zero_add, gl_toNat_ofNat_lt (by omega)]
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_idx (by ps_at hsub, 17)
      (by dsimp only; rw [hd_eq]; omega) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at hsub, 18)
      (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_incMem
      (by ps_at hsub, 19)
      (by ps_at hsub, 20)
      (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    have hd_ne := hdisj0 u0 (by omega)
    set v' : GoldilocksExt5 := ⟨v.c1, v.c2, v.c3, v.c4, (st0.mem H4MemLayout.subI1).c0⟩
    obtain ⟨fFin, sFin, hfFin, hstepFin, hstFin, harg1Fin, hmemFin, hpresFin, hrFin⟩ :=
      ih (by omega) (v := v') rfl
        (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_ne (by decide), mw_ne (by rw [hd_eq]; exact hd_ne.2.1.symm),
              mw_ne (by decide), hi1, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
              show u0 + 1 = 4 - r by omega])
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_ne (by decide), harg1', gl_ofNat_add, show dst0 + u0 + 1 = dst0 + (4 - r) by omega])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
              mw_ne (by rw [hd_eq]; exact hd_ne.2.2.symm), mw_eq, ht0])
        hr10
    refine ⟨fFin, sFin, by omega, by dsimp only at hstepFin; omega, hstFin, harg1Fin, ?_, ?_, hrFin⟩
    · intro u hu1 hu2
      by_cases hueq : u = u0
      · rw [hueq, show u0 - u0 = 0 by omega, hpresFin (dst0 + u0) ⟨hd_ne.1, hd_ne.2.1, hd_ne.2.2, by omega⟩]
        dsimp only
        rw [mw_ne hd_ne.2.1, mw_ne hd_ne.1,
          show dst0 + u0 = 0 + (memWrite st0.mem H4MemLayout.subT0 _ H4MemLayout.arg1).c0.toNat from (hd_eq _).symm,
          mw_eq, ht0]; rfl
      · have hrec := hmemFin u (by omega) hu2
        rw [hrec]
        have hcases : u - (4 - r) = 0 ∨ u - (4 - r) = 1 ∨ u - (4 - r) = 2 := by omega
        rcases hcases with hc | hc | hc <;>
          · rw [hc, show u - u0 = (u - (4 - r)) + 1 by omega, hc]; rfl
    · intro a ha
      rw [hpresFin a ⟨ha.1, ha.2.1, ha.2.2.1, by omega⟩]
      dsimp only
      rw [mw_ne ha.2.1, mw_ne ha.1, mw_ne (by rw [hd_eq]; omega),
        mw_ne ha.2.2.1]

/-- `sub_read_pub_digest16`: reads `pubIo (ioBase + 0..3)` into `dst + 0..15` (`16` `u32` limbs). -/
theorem sub_readPub16_spec {pcs : SubPc} {fuel retSt ioBase dst : Nat} {d : Digest64} {s : FsmState}
    (hsub : PhaseSlice table pcs.readPub16 (emitSubReadPub16 pcs))
    (hst : s.st = pcs.readPub16)
    (hio : ∀ k < 4, pubIo (ioBase + k) = some (digest64PairLimbs d k))
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat ioBase)
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst)
    (hio_lt : ioBase + 4 < Goldilocks.order) (hdst_lt : dst + 16 < Goldilocks.order)
    (hdisj : ∀ k < 16, dst + k ≠ H4MemLayout.raL0 ∧ dst + k ≠ H4MemLayout.arg0 ∧
      dst + k ≠ H4MemLayout.arg1 ∧ dst + k ≠ H4MemLayout.subI0 ∧
      dst + k ≠ H4MemLayout.subI1 ∧ dst + k ≠ H4MemLayout.subT0)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.readPub16 + 25 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      MemHasDigestU32 s'.mem dst d ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0 ∧ ¬(dst ≤ a ∧ a < dst + 16)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Outer 4-slot loop (`subI0 = 0..4`):
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs
    (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have houter : ∀ (rem : Nat) (hrem : rem ≤ 4) {f : Nat} {st0 : FsmState},
      st0.st = pcs.readPub16 + 1 →
      (st0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (4 - rem) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat ioBase →
      (st0.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat (dst + 4 * (4 - rem)) →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∀ i, 4 * (4 - rem) ≤ i → i < 16 → s'.mem (dst + i) = GoldilocksExt5.embed (digest64U32Limb d i)) ∧
        MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0 ∧ ¬(dst + 4 * (4 - rem) ≤ a ∧ a < dst + 16)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 hi0 _ _ hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken
        (by ps_at hsub, 2)
        (by omega) hi0 hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_ret
        (by ps_at hsub, 23)
        (by ps_at hsub, 24)
        (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      refine ⟨f3, _, by omega, ?_, ?_, fun i h1 h2 => by omega, ?_, hr3⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hi0 harg0' harg1' hra0 hr
      set k0 : Nat := 4 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken
        (by ps_at hsub, 2)
        (by omega)
        (by dsimp only; rw [hi0]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
              (by unfold Goldilocks.order; omega) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_movA1 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 4)
        (gl_lt_order_of_le_65536 (by decide)) hr3
      dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin_a1 (by ps_at hsub, 5) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_movJ (by ps_at hsub, 6) hr5
      dsimp only at hr6
      have hj_eq : 0 + (((st0.mem H4MemLayout.arg0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI0).c0)).toNat = ioBase + k0 := by
        rw [harg0', hi0, gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]
      obtain ⟨b0, b1, b2, b3, f7, hpio, hf7, hr7⟩ := elim_pubIo
        (by ps_at hsub, 7)
        (by dsimp only; rw [hj_eq]; omega) hr6
      dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at hsub, 8)
        (gl_lt_order_of_le_65536 (by decide)) hr7
      dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hsub, 9)
        (gl_lt_order_of_le_65536 (by decide)) hr8
      dsimp only at hr9
      dsimp only at hpio
      rw [hj_eq, hio k0 (by omega)] at hpio
      have hpair : (b0, b1, b2, b3) = digest64PairLimbs d k0 := Option.some.inj hpio.symm
      obtain ⟨f10, s10, hf10, hstep10, hst10, harg1_10, hmem10, hpres10, hr10⟩ :=
        sub_readPub16_inner hsub 4 (le_refl _) (dst0 := dst + 4 * k0) (v := ⟨b0, b1, b2, b3, Goldilocks.zero⟩) rfl
          (by dsimp only; rw [mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1', Nat.add_zero])
          (by dsimp only; rw [mw_ne (by decide), mw_eq])
          (by omega) hpcs
          (fun u hu => by
            have h := hdisj (4 * k0 + u) (by omega)
            rw [Nat.add_assoc]; exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
          hr9
      obtain ⟨_, f11, hf11, hr11⟩ := elim_incMem
        (by rw [hst10]; ps_at hsub, 21)
        (by rw [hst10]; ps_at hsub, 22)
        (gl_lt_order_of_le_65536 (by decide)) hr10
      have hsubI0_10 : (s10.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat k0 := by
        rw [hpres10 H4MemLayout.subI0 ⟨by decide, by decide, by decide, fun h => by
          have := (hdisj (H4MemLayout.subI0 - dst) (by omega)).2.2.2.1; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0]
      obtain ⟨fFin, sFin, hfFin, hstepFin, hstFin, hmemFin, hpresFin, hrFin⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hsubI0_10, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                show k0 + 1 = 4 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), hpres10 H4MemLayout.arg0 ⟨by decide, by decide, by decide, fun h => by
                have := (hdisj (H4MemLayout.arg0 - dst) (by omega)).2.1; omega⟩]
              dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0'])
          (by dsimp only; rw [mw_ne (by decide), harg1_10, show dst + 4 * k0 + 4 = dst + 4 * (4 - r) by omega])
          (by dsimp only; rw [mw_ne (by decide), hpres10 H4MemLayout.raL0 ⟨by decide, by decide, by decide, fun h => by
                have := (hdisj (H4MemLayout.raL0 - dst) (by omega)).1; omega⟩]
              dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hra0])
          hr11
      refine ⟨fFin, sFin, by omega, by dsimp only at hstep10 hstepFin; omega, hstFin, ?_, ?_, hrFin⟩
      · intro i hi1 hi2
        by_cases hlt : i < 4 * (4 - r)
        · have hu : i - 4 * k0 < 4 := by omega
          have hd_i := hdisj i hi2
          rw [hpresFin (dst + i) ⟨hd_i.2.2.1, hd_i.2.2.2.1, hd_i.2.2.2.2.1, hd_i.2.2.2.2.2, by omega⟩]
          dsimp only
          rw [mw_ne hd_i.2.2.2.1]
          have hm := hmem10 (i - 4 * k0) (by omega) hu
          rw [show dst + 4 * k0 + (i - 4 * k0) = dst + i by omega] at hm
          rw [hm]; apply congrArg GoldilocksExt5.embed
          have hpairLimbs : (b0, b1, b2, b3) =
              (digest64U32Limb d (4 * k0), digest64U32Limb d (4 * k0 + 1),
               digest64U32Limb d (4 * k0 + 2), digest64U32Limb d (4 * k0 + 3)) := by
            rw [hpair]; unfold digest64PairLimbs digest64U32Limb
            have h0 : 4 * k0 / 2 = 2 * k0 := by omega
            have h1 : (4 * k0 + 1) / 2 = 2 * k0 := by omega
            have h2 : (4 * k0 + 2) / 2 = 2 * k0 + 1 := by omega
            have h3 : (4 * k0 + 3) / 2 = 2 * k0 + 1 := by omega
            have hm0 : 4 * k0 % 2 = 0 := by omega
            have hm1 : (4 * k0 + 1) % 2 = 1 := by omega
            have hm2 : (4 * k0 + 2) % 2 = 0 := by omega
            have hm3 : (4 * k0 + 3) % 2 = 1 := by omega
            simp only [h0, h1, h2, h3, hm0, hm1, hm2, hm3, beq_self_eq_true, ↓reduceIte,
              show (1 == 0) = false from rfl, Bool.false_eq_true]
          simp only [Prod.mk.injEq] at hpairLimbs
          rcases (show i - 4 * k0 = 0 ∨ i - 4 * k0 = 1 ∨ i - 4 * k0 = 2 ∨ i - 4 * k0 = 3 by omega) with
            h | h | h | h
          · rw [h, show i = 4 * k0 by omega]; exact hpairLimbs.1
          · rw [h, show i = 4 * k0 + 1 by omega]; exact hpairLimbs.2.1
          · rw [h, show i = 4 * k0 + 2 by omega]; exact hpairLimbs.2.2.1
          · rw [h, show i = 4 * k0 + 3 by omega]; exact hpairLimbs.2.2.2
        · exact hmemFin i (by omega) hi2
      · intro a ha
        rw [hpresFin a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by omega⟩]
        dsimp only
        rw [mw_ne ha.2.1, hpres10 a ⟨ha.1, ha.2.2.1, ha.2.2.2.1, by omega⟩]
        dsimp only
        rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.1]
  let s0 : FsmState := { s with
    step := s.step + 1, st := pcs.readPub16 + 0 + 1,
    mem := memWrite s.mem H4MemLayout.subI0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) }
  have harg0_0 : (s0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat ioBase := by
    dsimp only [s0]; rw [mw_ne (by decide), harg0]
  have harg1_0 : (s0.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat (dst + 4 * 0) := by
    dsimp only [s0]; rw [mw_ne (by decide), harg1, Nat.mul_zero, Nat.add_zero]
  have hra_0 : (s0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt := by
    dsimp only [s0]; rw [mw_ne (by decide), hra]
  obtain ⟨f', s', hf', hstep', hst', hmem', hpres', hr'⟩ :=
    houter 4 (le_refl _) (st0 := s0) rfl (by dsimp only [s0]; rw [mw_eq]; rfl) harg0_0 harg1_0 hra_0 hr0
  refine ⟨f', s', by omega, by dsimp only [s0] at hstep'; omega, hst', fun i hi => hmem' i (by omega) hi, ?_, hr'⟩
  intro a ha
  rw [hpres' a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by omega⟩]; dsimp only [s0]; rw [mw_ne ha.2.1]

/-- `sub_read_dig_w8`: reads 8 raw `(lo, hi)` pairs into `dst + 0..7` (`MemHasRawW8`). -/
theorem sub_readDigW8_spec {pcs : SubPc} {fuel retSt dst : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.readDigW8 (emitSubReadDigW8 pcs))
    (hst : s.st = pcs.readDigW8)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hdst : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat dst)
    (hdst_lt : dst + 8 < Goldilocks.order)
    (hdisj : ∀ k < 8, dst + k ≠ H4MemLayout.constZero ∧ dst + k ≠ H4MemLayout.raL0 ∧
      dst + k ≠ H4MemLayout.arg0 ∧ dst + k ≠ H4MemLayout.subI0)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.readDigW8 + 21 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (ws : Fin 8 → Goldilocks × Goldilocks) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      MemHasRawW8 s'.mem dst ws ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ ¬(dst ≤ a ∧ a < dst + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs
    (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 8) {f : Nat} {st0 : FsmState},
      st0.st = pcs.readDigW8 + 1 →
      st0.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      (st0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (8 - rem) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat dst →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ (ws : Fin 8 → Goldilocks × Goldilocks) (f' : Nat) (s' : FsmState),
        f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∀ i : Fin 8, 8 - rem ≤ i.val →
          s'.mem (dst + i.val) = ⟨(ws i).1, (ws i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩) ∧
        MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ ¬(dst + (8 - rem) ≤ a ∧ a < dst + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ hi0 _ hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken
        (by ps_at hsub, 2)
        (by omega) hi0 hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_ret
        (by ps_at hsub, 19)
        (by ps_at hsub, 20)
        (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      refine ⟨fun _ => (Goldilocks.zero, Goldilocks.zero), f3, _, by omega, ?_, ?_,
        fun i hi => by omega, ?_, hr3⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hz0 hi0 hdst0 hra0 hr
      set idx : Nat := 8 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken
        (by ps_at hsub, 2)
        (by omega)
        (by dsimp only; rw [hi0]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
              (by unfold Goldilocks.order; omega) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at hsub, 3)
        (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_witA0 (by ps_at hsub, 4) hr3
      dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_eRotate (by ps_at hsub, 5) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_witA0 (by ps_at hsub, 6) hr5
      dsimp only at hr6
      obtain ⟨f7, hf7, hr7⟩ := elim_eRotate (by ps_at hsub, 7) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_setA0 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_eRotate (by ps_at hsub, 9) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_eRotate (by ps_at hsub, 10) hr9
      dsimp only at hr10
      obtain ⟨f11, hf11, hr11⟩ := elim_eRotate (by ps_at hsub, 11) hr10
      dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at hsub, 12)
        (gl_lt_order_of_le_65536 (by decide)) hr11
      dsimp only at hr12
      obtain ⟨f13, hf13, hr13⟩ := elim_movA1 (by ps_at hsub, 13) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_loadA0_abs (by ps_at hsub, 14)
        (gl_lt_order_of_le_65536 (by decide)) hr13
      dsimp only at hr14
      obtain ⟨f15, hf15, hr15⟩ := elim_regLin (by ps_at hsub, 15) (by decide) hr14
      dsimp only at hr15
      have haddr : 0 + (((st0.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.arg0).c0)).toNat = dst + idx := by
        rw [hi0, hdst0, gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f16, hf16, hr16⟩ := elim_storeE_idx (by ps_at hsub, 16)
        (by rw [fsmRegSel_a1]; dsimp only; rw [haddr]; omega) hr15
      dsimp only at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_incMem
        (by ps_at hsub, 17)
        (by ps_at hsub, 18)
        (gl_lt_order_of_le_65536 (by decide)) hr16
      dsimp only at hr17
      have hd_ne := hdisj idx (by omega)
      set wlo : Goldilocks := tape.witScalar (st0.step + 3)
      set whi : Goldilocks := tape.witScalar (st0.step + 5)
      obtain ⟨ws', fFin, sFin, hfFin, hstepFin, hstFin, hmemFin, hpresFin, hrFin⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [fsmRegSel_a1]; dsimp only; rw [haddr]; exact hd_ne.1.symm), hz0])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by rw [fsmRegSel_a1]; dsimp only; rw [haddr]; exact hd_ne.2.2.2.symm), hi0,
                show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                show idx + 1 = 8 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [fsmRegSel_a1]; dsimp only; rw [haddr]; exact hd_ne.2.2.1.symm), hdst0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [fsmRegSel_a1]; dsimp only; rw [haddr]; exact hd_ne.2.1.symm), hra0])
          hr17
      refine ⟨fun i => if i.val = idx then (wlo, whi) else ws' i, fFin, sFin, by omega, by dsimp only at hstepFin; omega, hstFin, ?_, ?_, hrFin⟩
      · intro i hi
        by_cases hieq : i.val = idx
        · simp only [hieq, ↓reduceIte]
          rw [hpresFin (dst + idx) ⟨hd_ne.2.2.2, by omega⟩]
          dsimp only
          rw [mw_ne hd_ne.2.2.2, fsmRegSel_a1]
          dsimp only
          have hweq : dst + idx = 0 + (((st0.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
            ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.arg0).c0)).toNat := haddr.symm
          rw [show dst + idx = _ from hweq, mw_eq, hz0]; rfl
        · simp only [hieq, ↓reduceIte]
          exact hmemFin i (by omega)
      · intro a ha
        rw [hpresFin a ⟨ha.1, by omega⟩]
        dsimp only
        rw [mw_ne ha.1, mw_ne (by rw [fsmRegSel_a1]; dsimp only; rw [haddr]; omega)]
  obtain ⟨ws, f', s', hf', hstep', hst', hmem', hpres', hr'⟩ :=
    hloop 8 (le_refl _) rfl (by dsimp only; rw [mw_ne (by decide), hzero]) (by dsimp only; rw [mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), hdst]) (by dsimp only; rw [mw_ne (by decide), hra]) hr0
  refine ⟨ws, f', s', by omega, by dsimp only at hstep'; omega, hst', fun i => hmem' i (by omega), ?_, hr'⟩
  intro a ha
  rw [hpres' a ⟨ha.1, by omega⟩]; dsimp only; rw [mw_ne ha.1]

/-- `sub_b2_unpack_raw`: unpacks `tape.b2Table hId` into `MemHasDigestW8 s'.mem dst (tape.b2Table hId)`. -/
theorem sub_b2UnpackRaw_spec {pcs : SubPc} {fuel retSt hId dst : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hst : s.st = pcs.b2UnpackRaw)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hh : (s.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat hId)
    (hh_lt : hId < Goldilocks.order)
    (hdst : (s.mem H4MemLayout.subT2).c0 = Goldilocks.ofNat dst)
    (hdst_lt : dst + 8 < Goldilocks.order)
    (hdisj : ∀ k < 8, dst + k ≠ H4MemLayout.constExtX2 ∧ dst + k ≠ H4MemLayout.raL2 ∧
      dst + k ≠ H4MemLayout.subI2 ∧ dst + k ≠ H4MemLayout.tmpSt ∧
      dst + k ≠ H4MemLayout.subT0 ∧ dst + k ≠ H4MemLayout.subT1 ∧ dst + k ≠ H4MemLayout.subT2)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      MemHasDigestW8 s'.mem dst (tape.b2Table hId) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.tmpSt ∧
        a ≠ H4MemLayout.subT0 ∧ ¬(dst ≤ a ∧ a < dst + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs
    (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 4) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2UnpackRaw + 1 →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      (st0.mem H4MemLayout.subI2).c0 = Goldilocks.ofNat (4 - rem) →
      (st0.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat hId →
      (st0.mem H4MemLayout.subT2).c0 = Goldilocks.ofNat dst →
      (st0.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∀ l, 4 - rem ≤ l → l < 4 →
          s'.mem (dst + l) = ext5OfU64W (digestWord (tape.b2Table hId) l) ∧
          s'.mem (dst + (l + 4)) = ext5OfU64W (digestWord (tape.b2Table hId) (l + 4))) ∧
        MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.tmpSt ∧
          a ≠ H4MemLayout.subT0 ∧ ¬(dst + (4 - rem) ≤ a ∧ a < dst + 4) ∧
          ¬(dst + 4 + (4 - rem) ≤ a ∧ a < dst + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ hi2 _ _ hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken
        (by ps_at hsub, 2)
        (by omega) hi2 hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_ret
        (by ps_at hsub, 22)
        (by ps_at hsub, 23)
        (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      refine ⟨f3, _, by omega, ?_, ?_, fun l h1 h2 => by omega, ?_, hr3⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hx2_0 hi2 hh0 hdst0 hra0 hr
      set l0 : Nat := 4 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken
        (by ps_at hsub, 2)
        (by omega)
        (by dsimp only; rw [hi2]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
              (by unfold Goldilocks.order; omega) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_movJ (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 4)
        (gl_lt_order_of_le_65536 (by decide)) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_b2ReadOut (by ps_at hsub, 5) hr4
      dsimp only at hr5
      obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at hsub, 6)
        (gl_lt_order_of_le_65536 (by decide)) hr5
      dsimp only at hr6
      obtain ⟨f7, hf7, hr7⟩ := elim_setA0 (by ps_at hsub, 7) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_eRotate (by ps_at hsub, 8) hr7
      dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_setA0 (by ps_at hsub, 9) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_eRotate (by ps_at hsub, 10) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_loadA0_abs (by ps_at hsub, 11)
        (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      obtain ⟨f12, hf12, hr12⟩ := elim_regLin_j (by ps_at hsub, 12) hr11
      dsimp only at hr12
      have haHi : ∀ v, ((memWrite st0.mem H4MemLayout.tmpSt v H4MemLayout.subT2).c0.add (Goldilocks.ofNat 4)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI2).c0) = Goldilocks.ofNat (dst + 4 + l0) := fun v => by
        rw [mw_ne (by decide), hdst0, hi2, gl_regLin_add_imm]
      have haHi_n : ∀ v, 0 + (((memWrite st0.mem H4MemLayout.tmpSt v H4MemLayout.subT2).c0.add (Goldilocks.ofNat 4)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI2).c0)).toNat = dst + 4 + l0 := fun v => by
        rw [haHi, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_idx (by ps_at hsub, 13)
        (by rw [haHi_n]; omega) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_mulMem_abs (by ps_at hsub, 14)
        (gl_lt_order_of_le_65536 (by decide)) hr13
      dsimp only at hr14
      obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at hsub, 15)
        (gl_lt_order_of_le_65536 (by decide)) hr14
      dsimp only at hr15
      obtain ⟨_, f16, hf16, hr16⟩ := elim_loadE_abs (by ps_at hsub, 16)
        (gl_lt_order_of_le_65536 (by decide)) hr15
      dsimp only at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_subMem_abs (by ps_at hsub, 17)
        (gl_lt_order_of_le_65536 (by decide)) hr16
      dsimp only at hr17
      obtain ⟨f18, hf18, hr18⟩ := elim_addA0 (by ps_at hsub, 18) hr17
      dsimp only at hr18
      have haLo : (Goldilocks.ofNat (dst + 4 + l0)).add (Goldilocks.ofNat pNeg4) =
          Goldilocks.ofNat (dst + l0) := by
        rw [gl_add_pNeg4]
        apply toZMod_injective
        rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
        push_cast; ring
      have haLo_n : ∀ v, 0 + ((((memWrite st0.mem H4MemLayout.tmpSt v H4MemLayout.subT2).c0.add (Goldilocks.ofNat 4)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI2).c0)).add (Goldilocks.ofNat pNeg4)).toNat = dst + l0 := fun v => by
        rw [haHi, haLo, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f19, hf19, hr19⟩ := elim_storeE_idx (by ps_at hsub, 19)
        (by rw [haLo_n]; omega) hr18
      dsimp only at hr19
      obtain ⟨_, f20, hf20, hr20⟩ := elim_incMem
        (by ps_at hsub, 20)
        (by ps_at hsub, 21)
        (gl_lt_order_of_le_65536 (by decide)) hr19
      dsimp only at hr20
      have hdLo := hdisj l0 (by omega)
      have hdHi := hdisj (l0 + 4) (by omega)
      have hdHi' : dst + 4 + l0 = dst + (l0 + 4) := by omega
      have hLane : digest64LaneLimbs (tape.b2Table (st0.mem H4MemLayout.subT1).c0.toNat) (st0.mem H4MemLayout.subI2).c0.toNat =
          (Goldilocks.ofNat ((digestWord (tape.b2Table hId) l0).toNat % 2 ^ 32),
           Goldilocks.ofNat ((digestWord (tape.b2Table hId) l0).toNat / 2 ^ 32),
           Goldilocks.ofNat ((digestWord (tape.b2Table hId) (l0 + 4)).toNat % 2 ^ 32),
           Goldilocks.ofNat ((digestWord (tape.b2Table hId) (l0 + 4)).toNat / 2 ^ 32)) := by
        rw [hh0, hi2, gl_toNat_ofNat_lt hh_lt, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
        unfold digest64LaneLimbs; dsimp only
        rw [digest64Words_getD_eq _ (by omega), show 4 + l0 = l0 + 4 by omega,
          digest64Words_getD_eq _ (by omega)]
      have hValHi : (⟨(digest64LaneLimbs (tape.b2Table (st0.mem H4MemLayout.subT1).c0.toNat) (st0.mem H4MemLayout.subI2).c0.toNat).2.2.1,
            (digest64LaneLimbs (tape.b2Table (st0.mem H4MemLayout.subT1).c0.toNat) (st0.mem H4MemLayout.subI2).c0.toNat).2.2.2,
            Goldilocks.zero, Goldilocks.ofNat 0, Goldilocks.ofNat 0⟩ : GoldilocksExt5) =
            ext5OfU64W (digestWord (tape.b2Table hId) (l0 + 4)) := by
        rw [hLane]; rfl
      -- Simplify invariant preservation across the 5 writes in this iteration:
      obtain ⟨fFin, sFin, hfFin, hstepFin, hstFin, hmemFin, hpresFin, hrFin⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [haLo_n]; exact hdLo.1.symm),
                  mw_ne (by decide), mw_ne (by rw [haHi_n, hdHi']; exact hdHi.1.symm),
                  mw_ne (by decide), hx2_0])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by rw [haLo_n]; exact hdLo.2.2.1.symm),
                  mw_ne (by decide), mw_ne (by rw [haHi_n, hdHi']; exact hdHi.2.2.1.symm),
                  mw_ne (by decide), hi2, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                  show l0 + 1 = 4 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [haLo_n]; exact hdLo.2.2.2.2.2.1.symm),
                  mw_ne (by decide), mw_ne (by rw [haHi_n, hdHi']; exact hdHi.2.2.2.2.2.1.symm),
                  mw_ne (by decide), hh0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [haLo_n]; exact hdLo.2.2.2.2.2.2.symm),
                  mw_ne (by decide), mw_ne (by rw [haHi_n, hdHi']; exact hdHi.2.2.2.2.2.2.symm),
                  mw_ne (by decide), hdst0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [haLo_n]; exact hdLo.2.1.symm),
                  mw_ne (by decide), mw_ne (by rw [haHi_n, hdHi']; exact hdHi.2.1.symm),
                  mw_ne (by decide), hra0])
          hr20
      refine ⟨fFin, sFin, by omega, by dsimp only at hstepFin; omega, hstFin, ?_, ?_, hrFin⟩
      · intro l hl1 hl2
        by_cases hleq : l = l0
        · rw [hleq]
          constructor
          · rw [hpresFin (dst + l0) ⟨hdLo.2.2.1, hdLo.2.2.2.1, hdLo.2.2.2.2.1, by omega, by omega⟩]
            dsimp only
            rw [mw_ne hdLo.2.2.1,
              show dst + l0 = 0 + ((((memWrite st0.mem H4MemLayout.tmpSt _ H4MemLayout.subT2).c0.add (Goldilocks.ofNat 4)).add
                ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI2).c0)).add (Goldilocks.ofNat pNeg4)).toNat from (haLo_n _).symm,
              mw_eq]
            rw [mw_ne (by decide), mw_ne (by rw [haHi_n, hdHi']; exact hdHi.2.2.2.1.symm),
              mw_eq, mw_eq]
            rw [mw_ne (by rw [haHi_n, hdHi']; exact hdHi.1.symm),
              mw_ne (by decide), hx2_0, hValHi, hLane]
            dsimp only [ext5OfU64W]
            rw [ext5_u32Pair_mul_X2, ext5_sub_hi_pair]
          · rw [hpresFin (dst + (l0 + 4)) ⟨hdHi.2.2.1, hdHi.2.2.2.1, hdHi.2.2.2.2.1, by omega, by omega⟩]
            dsimp only
            rw [mw_ne hdHi.2.2.1, mw_ne (by rw [haLo_n]; omega),
              mw_ne hdHi.2.2.2.2.1, haHi_n, hdHi', mw_eq]
            exact hValHi
        · exact hmemFin l (by omega) hl2
      · intro a ha
        rw [hpresFin a ⟨ha.1, ha.2.1, ha.2.2.1, by omega, by omega⟩]
        dsimp only
        rw [mw_ne ha.1, mw_ne (by rw [haLo_n]; omega),
          mw_ne ha.2.2.1, mw_ne (by rw [haHi_n]; omega),
          mw_ne ha.2.1]
  obtain ⟨f', s', hf', hstep', hst', hmem', hpres', hr'⟩ :=
    hloop 4 (le_refl _) rfl (by dsimp only; rw [mw_ne (by decide), hx2]) (by dsimp only; rw [mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), hh]) (by dsimp only; rw [mw_ne (by decide), hdst])
      (by dsimp only; rw [mw_ne (by decide), hra]) hr0
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', ?_, ?_, hr'⟩
  · intro i hi
    by_cases h4 : i < 4
    · exact (hmem' i (by omega) h4).1
    · have h := (hmem' (i - 4) (by omega) (by omega)).2
      rw [show i - 4 + 4 = i by omega] at h; exact h
  · intro a ha
    rw [hpres' a ⟨ha.1, ha.2.1, ha.2.2.1, by omega, by omega⟩]; dsimp only; rw [mw_ne ha.1]

/-- `sub_b2_unpack`: wrapper around `sub_b2_unpack_raw` taking `(arg0 = hId, arg1 = dst)` and returning via `raL0`. -/
theorem sub_b2Unpack_spec {pcs : SubPc} {fuel retSt hId dst : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2Unpack (emitSubB2Unpack pcs))
    (hraw : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hst : s.st = pcs.b2Unpack)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hh : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat hId)
    (hh_lt : hId < Goldilocks.order)
    (hdst : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst)
    (hdst_lt : dst + 8 < Goldilocks.order)
    (hdisj : ∀ k < 8, dst + k ≠ H4MemLayout.constExtX2 ∧ dst + k ≠ H4MemLayout.raL0 ∧
      dst + k ≠ H4MemLayout.raL2 ∧ dst + k ≠ H4MemLayout.subI2 ∧ dst + k ≠ H4MemLayout.tmpSt ∧
      dst + k ≠ H4MemLayout.subT0 ∧ dst + k ≠ H4MemLayout.subT1 ∧ dst + k ≠ H4MemLayout.subT2)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.b2Unpack + 7 < Goldilocks.order)
    (hpcsRaw : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      MemHasDigestW8 s'.mem dst (tape.b2Table hId) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ ¬(dst ≤ a ∧ a < dst + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
    (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeA0_abs (by ps_at hsub, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 2)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeA0_abs (by ps_at hsub, 3)
    (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs
    (by ps_at hsub, 4)
    (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨f6, s6, hf6, hstep6, hst6, hdig6, hpres6, hr6⟩ :=
    sub_b2UnpackRaw_spec hraw rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [hh, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      hh_lt
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [mw_ne (by decide), hdst, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      hdst_lt
      (fun k hk => by
        have h := hdisj k hk
        exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
      (by dsimp only; rw [mw_eq]; rfl)
      (by omega) hpcsRaw hr5
  obtain ⟨_, f7, hf7, hr7⟩ := elim_ret
    (by rw [hst6]; ps_at hsub, 5)
    (by rw [hst6]; ps_at hsub, 6)
    (gl_lt_order_of_le_65536 (by decide)) hr6
  refine ⟨f7, _, by omega, ?_, ?_, ?_, ?_, hr7⟩
  · dsimp only at hstep6 ⊢; omega
  · dsimp only
    rw [hpres6 H4MemLayout.raL0 ⟨by decide, by decide, by decide, fun h => by
      have := (hdisj (H4MemLayout.raL0 - dst) (by omega)).2.1; omega⟩]
    dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · exact hdig6
  · intro a ha
    dsimp only
    rw [hpres6 a ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.2⟩]
    dsimp only
    rw [mw_ne ha.1, mw_ne ha.2.2.2.2.2.1, mw_ne ha.2.2.2.2.1]

/-- `sub_assert_w8_eq_u32_16`: asserts that `MemHasDigestW8 s.mem aW d1` equals `MemHasDigestU32 s.mem aU d2`,
forcing `d1 = d2`! -/
theorem sub_assertW8Eq_spec {pcs : SubPc} {fuel retSt aW aU : Nat} {d1 d2 : Digest64} {s : FsmState}
    (hsub : PhaseSlice table pcs.assertW8Eq (emitSubAssertW8Eq pcs))
    (hst : s.st = pcs.assertW8Eq)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (haW : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat aW)
    (haU : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat aU)
    (haW_lt : aW + 8 < Goldilocks.order) (haU_lt : aU + 16 < Goldilocks.order)
    (hd1 : MemHasDigestW8 s.mem aW d1) (hd2 : MemHasDigestU32 s.mem aU d2)
    (hdisjW : ∀ k < 8, aW + k ≠ H4MemLayout.subI0 ∧ aW + k ≠ H4MemLayout.subT0)
    (hdisjU : ∀ k < 16, aU + k ≠ H4MemLayout.subI0 ∧ aU + k ≠ H4MemLayout.subT0)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.assertW8Eq + 23 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    d1 = d2 ∧ ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subT0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs
    (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 8) {f : Nat} {st0 : FsmState},
      st0.st = pcs.assertW8Eq + 1 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      (st0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (8 - rem) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat aW →
      (st0.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat aU →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      MemHasDigestW8 st0.mem aW d1 → MemHasDigestU32 st0.mem aU d2 →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      (∀ i, 8 - rem ≤ i → i < 8 → digestWord d1 i = digestWord d2 i) ∧
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subT0) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ hi0 _ _ hra0 _ _ hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken
        (by ps_at hsub, 2)
        (by omega) hi0 hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_ret
        (by ps_at hsub, 21)
        (by ps_at hsub, 22)
        (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      refine ⟨fun i h1 h2 => by omega, f3, _, by omega, ?_, ?_, ?_, hr3⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hx0 hi0 haW0 haU0 hra0 hd1_0 hd2_0 hr
      set idx : Nat := 8 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs
        (by rw [hst0]; ps_at hsub, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken
        (by ps_at hsub, 2)
        (by omega)
        (by dsimp only; rw [hi0]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
              (by unfold Goldilocks.order; omega) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_movIdx (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 4)
        (gl_lt_order_of_le_65536 (by decide)) hr3
      dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin_idx (by ps_at hsub, 5) hr4
      dsimp only at hr5
      have haU_hi : 0 + (((st0.mem H4MemLayout.arg1).c0.add (Goldilocks.ofNat 1)).add
          ((Goldilocks.ofNat 2).mul (st0.mem H4MemLayout.subI0).c0)).toNat = aU + (2 * idx + 1) := by
        rw [haU0, hi0, gl_regLin_mul2_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_idx (by ps_at hsub, 6)
        (by rw [haU_hi]; omega) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_mulMem_abs (by ps_at hsub, 7)
        (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at hsub, 8)
        (gl_lt_order_of_le_65536 (by decide)) hr7
      dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hsub, 9)
        (gl_lt_order_of_le_65536 (by decide)) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_regLin_idx (by ps_at hsub, 10) hr9
      dsimp only at hr10
      have haU_lo : ∀ v, 0 + (((memWrite st0.mem H4MemLayout.subT0 v H4MemLayout.arg1).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 2).mul (st0.mem H4MemLayout.subI0).c0)).toNat = aU + (2 * idx) := fun v => by
        rw [mw_ne (by decide), haU0, hi0, gl_regLin_mul2_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_idx (by ps_at hsub, 11)
        (by rw [haU_lo]; omega) hr10
      dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_addMem_abs (by ps_at hsub, 12)
        (gl_lt_order_of_le_65536 (by decide)) hr11
      dsimp only at hr12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_abs (by ps_at hsub, 13)
        (gl_lt_order_of_le_65536 (by decide)) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_loadA0_abs (by ps_at hsub, 14)
        (gl_lt_order_of_le_65536 (by decide)) hr13
      dsimp only at hr14
      obtain ⟨f15, hf15, hr15⟩ := elim_regLin_idx (by ps_at hsub, 15) hr14
      dsimp only at hr15
      have haW_i : ∀ v1 v2, 0 + (((memWrite (memWrite st0.mem H4MemLayout.subT0 v1) H4MemLayout.subT0 v2 H4MemLayout.arg0).c0.add
          (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.subI0).c0)).toNat = aW + idx := fun v1 v2 => by
        rw [mw_ne (by decide), mw_ne (by decide), haW0, hi0, gl_regLin_add, Nat.zero_add,
          gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f16, hf16, hr16⟩ := elim_loadE_idx (by ps_at hsub, 16)
        (by rw [haW_i]; omega) hr15
      dsimp only at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_subMem_abs (by ps_at hsub, 17)
        (gl_lt_order_of_le_65536 (by decide)) hr16
      dsimp only at hr17
      obtain ⟨he0, f18, hf18, hr18⟩ := elim_assertE0 (by ps_at hsub, 18) hr17
      dsimp only at hr18
      obtain ⟨_, f19, hf19, hr19⟩ := elim_incMem
        (by ps_at hsub, 19)
        (by ps_at hsub, 20)
        (gl_lt_order_of_le_65536 (by decide)) hr18
      dsimp only at hr19
      -- Extract `digestWord d1 idx = digestWord d2 idx` from `he0`:
      rw [haW_i, mw_ne (hdisjW idx (by omega)).2, mw_ne (hdisjW idx (by omega)).2,
        hd1_0 idx (by omega), mw_eq, haU_lo, mw_ne (hdisjU (2 * idx) (by omega)).2,
        hd2_0 (2 * idx) (by omega), mw_eq, haU_hi, hd2_0 (2 * idx + 1) (by omega), hx0] at he0
      have hlimb0 : digest64U32Limb d2 (2 * idx) = Goldilocks.ofNat ((digestWord d2 idx).toNat % 2 ^ 32) := by
        unfold digest64U32Limb; dsimp only
        rw [show 2 * idx / 2 = idx by omega, show 2 * idx % 2 = 0 by omega, digest64Words_getD_eq _ (by omega)]; rfl
      have hlimb1 : digest64U32Limb d2 (2 * idx + 1) = Goldilocks.ofNat ((digestWord d2 idx).toNat / 2 ^ 32) := by
        unfold digest64U32Limb; dsimp only
        rw [show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega, digest64Words_getD_eq _ (by omega)]; rfl
      rw [hlimb0, hlimb1, ext5_embed_add_mul_X] at he0
      have hwordEq : digestWord d1 idx = digestWord d2 idx :=
        ext5OfU64W_inj ((ext5_sub_eq_zero_iff _ _).mp he0)
      obtain ⟨hrest, fFin, sFin, hfFin, hstepFin, hstFin, hpresFin, hrFin⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), mw_ne (by decide), hi0,
                show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                show idx + 1 = 8 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), haW0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), haU0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hra0])
          (memHasDigestW8_preserved hd1_0 fun k hk => by
            dsimp only; rw [mw_ne (hdisjW k hk).1, mw_ne (hdisjW k hk).2, mw_ne (hdisjW k hk).2])
          (memHasDigestU32_preserved hd2_0 fun k hk => by
            dsimp only; rw [mw_ne (hdisjU k hk).1, mw_ne (hdisjU k hk).2, mw_ne (hdisjU k hk).2])
          hr19
      refine ⟨fun i hi1 hi2 => if hieq : i = idx then hieq ▸ hwordEq else hrest i (by omega) hi2,
        fFin, sFin, by omega, by dsimp only at hstepFin; omega, hstFin, ?_, hrFin⟩
      intro a ha
      rw [hpresFin a ha]; dsimp only; rw [mw_ne ha.1, mw_ne ha.2, mw_ne ha.2]
  obtain ⟨hwords, f', s', hf', hstep', hst', hpres', hr'⟩ :=
    hloop 8 (le_refl _) rfl (by dsimp only; rw [mw_ne (by decide), hx]) (by dsimp only; rw [mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), haW]) (by dsimp only; rw [mw_ne (by decide), haU])
      (by dsimp only; rw [mw_ne (by decide), hra])
      (memHasDigestW8_preserved hd1 fun k hk => by dsimp only; exact mw_ne (hdisjW k hk).1)
      (memHasDigestU32_preserved hd2 fun k hk => by dsimp only; exact mw_ne (hdisjU k hk).1)
      hr0
  refine ⟨digest64_ext_words fun i hi => hwords i (by omega) hi, f', s', by omega, by dsimp only at hstep'; omega, hst', ?_, hr'⟩
  intro a ha
  rw [hpres' a ha]; dsimp only; rw [mw_ne ha.1]

end BasicSubs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
