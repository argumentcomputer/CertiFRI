import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextWord

/-! # Hop 3 `sub_ch_sample_bits` (`24753..24868`) & Unified `V7ChInv` Challenger Step

Certifies `sub_ch_sample_bits` (`vm_stdlib.rs:2280-2376`, exact PCs `24753..24868`,
`115` instructions) against `V7Challenger.sampleBits` / `v7BatchChallenger.sampleBits`,
and provides the unified clean/dirty `V7ChInv` invariant and `SampleBits.WordStep` /
`Sample.WordStep` implementations across arbitrary rounds and squeeze states.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)

open private Sample.exec_read Sample.read Sample.pushed Sample.push_sp Sample.push_same
  Sample.push_preserved Sample.exec_push_call Sample.finish Sample.blockWord Sample.readTo
  Sample.alloc Sample.zeros Sample.compress Sample.advanceCounter
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample
open private Refill.exec_word Refill.exec_readTo Refill.exec_alloc Refill.exec_zeros
  Refill.exec_compress Refill.exec_counter Refill.encode_pair Refill.digest_eq
  Refill.as_word Refill.data_cells Refill.block Refill.outside Refill.pairs Refill.dataAt
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Squeeze
open private Initialize.exec_copy Initialize.exec_set Initialize.exec_zero Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private BatchWord.counter_nat BatchWord.counter_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Word
open private NextWord.flush_message
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextWord

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret bits : Nat} {c next : V7Challenger}

/-! ## 1. Exact Production Instruction Sequence (`24753..24868`, 115 instrs) -/

namespace SampleBits

abbrev Mem := Nat → GoldilocksExt5
abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

/-- `24753..24775`: prologue and `bits == 0` fast return. -/
def prefix0 : List VmInstr :=
  emitPushRa ++ (emitSetReg 1 0 ++
    [insLoadMem Ram.ARG0, insBne 1 24775,
     insMoviNat 0, insExt5FromR0, insStoreMem Ram.RET0, insJmp 24858])

/-- `24775..24790` (`ch_sbits_nonzero`): save `bits` in `STD_S5`, draw word, `bits == 32` fast path. -/
def nonzero : List VmInstr :=
  [insStoreMem Ram.STD_S5, insJal 24586] ++ (emitSetReg 1 0 ++
    [insLoadMem Ram.RET0, insExt5GetLimb 0, insExt5FromR0, insStoreMem StdRam.S1,
     insLoadMem Ram.STD_S5, insMovFromR0 2, insMoviNat 32, insBne 2 24790,
     insLoadMem StdRam.S1, insStoreMem Ram.RET0, insJmp 24858])

/-- `24790..24796` (`ch_sbits_init`): `RET0 := 0` (`acc`), `S2 := 1` (`pow2`). -/
def initLoop : List VmInstr :=
  [insMoviNat 0, insExt5FromR0, insStoreMem Ram.RET0,
   insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S2]

/-- `24796..24803`: byte-loop guard (`rem_bits >= 8`). -/
def bloopGuard : List VmInstr :=
  emitSetReg 1 0 ++
    [insLoadMem Ram.STD_S5, insSubi 8, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 24831]

/-- `24803..24831`: byte-loop body (`rem -= 8`, extract byte, accumulate `pow2 * byte`). -/
def bloopBody : List VmInstr :=
  emitSetReg 1 0 ++
    ([insLoadMem Ram.STD_S5, insSubi 8, insExt5FromR0, insStoreMem Ram.STD_S5,
      insLoadMem StdRam.S1, insSplitU64 splitModeByte, insMovFromR0 2, insMovToR0 1,
      insExt5FromR0] ++
    (emitSetReg 1 0 ++
      ([insStoreMem StdRam.S1, insLoadMem StdRam.S2, insMulR 2, insMovFromR0 2,
        insLoadMem Ram.RET0, insAddR 2, insExt5FromR0, insStoreMem Ram.RET0] ++
      (emitSetReg 2 256 ++
        [insLoadMem StdRam.S2, insMulR 2, insExt5FromR0, insStoreMem StdRam.S2,
         insJmp 24796]))))

/-- `24796..24831` (`ch_sbits_bloop`). -/
def bloop : List VmInstr := bloopGuard ++ bloopBody

/-- `24831..24835`: bit-tail guard (`rem_bits == 0`). -/
def loopGuard : List VmInstr :=
  emitSetReg 1 0 ++ [insLoadMem Ram.STD_S5, insBeq 1 24858]

/-- `24835..24858`: bit-tail body (`rem -= 1`, extract bit, accumulate `pow2 * bit`). -/
def loopBody : List VmInstr :=
  [insSubi 1, insExt5FromR0, insStoreMem Ram.STD_S5,
   insLoadMem StdRam.S1, insSplitU64 splitModeBit, insMovFromR0 2, insMovToR0 1,
   insExt5FromR0] ++
  (emitSetReg 1 0 ++
    [insStoreMem StdRam.S1, insLoadMem StdRam.S2, insMulR 2, insMovFromR0 2,
     insLoadMem Ram.RET0, insAddR 2, insExt5FromR0, insStoreMem Ram.RET0,
     insLoadMem StdRam.S2, insScaleR0 2 0, insExt5FromR0, insStoreMem StdRam.S2,
     insJmp 24831])

/-- `24831..24858` (`ch_sbits_loop`). -/
def loop : List VmInstr := loopGuard ++ loopBody

/-- Complete `sub_ch_sample_bits` ROM sequence at `24753..24868` (`115` instructions). -/
def code : List VmInstr :=
  prefix0 ++ (nonzero ++ (initLoop ++ (bloop ++ (loop ++ emitPopRaAndRet))))

theorem code_lengths :
    prefix0.length = 22 ∧ nonzero.length = 15 ∧ initLoop.length = 6 ∧
    bloopGuard.length = 7 ∧ bloopBody.length = 28 ∧ bloop.length = 35 ∧
    loopGuard.length = 4 ∧ loopBody.length = 23 ∧ loop.length = 27 ∧
    code.length = 115 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Pure Bit-Masking & Challenger Arithmetic Lemmas -/

theorem nat_and_two_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi]

theorem u64_sampleBits_toNat (w : UInt64) {k : Nat} (h1 : 1 ≤ k) (h32 : k ≤ 32) :
    (w &&& ((1 <<< k.toUInt64) - 1)).toNat = w.toNat % 2 ^ k := by
  have hkPow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h32
  have hkPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hkU : k.toUInt64.toNat = k := by
    simp [Nat.toUInt64]; omega
  have hsh : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, hkU]
    have hmod64 : k % 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [hmod64, Nat.shiftLeft_eq]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    rw [h1n, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : ((1 : UInt64) <<< k.toUInt64 - 1).toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hsh]; rfl
    · exact UInt64.le_iff_toNat_le.mpr (by rw [hsh]; exact hkPos)
  rw [UInt64.toNat_and, hsub, nat_and_two_pow_sub_one]

theorem mod_two32_mod_pow2 (x : Nat) {k : Nat} (h32 : k ≤ 32) :
    (x % 2 ^ 32) % 2 ^ k = x % 2 ^ k :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 h32)

theorem mod_pow2_step (x shift step : Nat) :
    x % 2 ^ (shift + step) = x % 2 ^ shift + 2 ^ shift * ((x / 2 ^ shift) % 2 ^ step) := by
  rw [Nat.pow_add, Nat.mod_mul, Nat.add_comm]

theorem div_pow2_step (x shift step : Nat) :
    (x / 2 ^ shift) / 2 ^ step = x / 2 ^ (shift + step) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem v7Challenger_sampleBits_spec (ch : V7Challenger) {k : Nat} (h1 : 1 ≤ k) (h32 : k ≤ 32) :
    (ch.sampleBits k).1 = ch.sampleU64.1 ∧
    (ch.sampleBits k).2.toNat = ch.sampleU64.2.toNat % 2 ^ k ∧
    (ch.sampleBits k).2.toNat < 2 ^ k := by
  unfold V7Challenger.sampleBits
  have hne : (k == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, u64_sampleBits_toNat _ h1 h32, ?_⟩
  rw [u64_sampleBits_toNat _ h1 h32]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

/-- Clean exhaustion disjunct for `v7BatchChallenger.sampleBits`, matching `Phase3Ext`. -/
theorem v7SampleBits_cases (s : V7BatchChState) {k : Nat} (h1 : 1 ≤ k) (h32 : k ≤ 32) :
    (s.ok = false ∧ v7BatchChallenger.sampleBits s k = (0, s)) ∨
    (s.ok = true ∧ ∃ next res,
      s.inner.sampleBits k = (next, res) ∧
      res.toNat < 2 ^ k ∧
      v7BatchChallenger.sampleBits s k = (res.toNat, ⟨next, true⟩)) := by
  cases hok : s.ok with
  | false =>
    left
    exact ⟨rfl, by simp [v7BatchChallenger, hok]⟩
  | true =>
    right
    exact ⟨rfl, (s.inner.sampleBits k).1, (s.inner.sampleBits k).2, rfl,
      (v7Challenger_sampleBits_spec s.inner h1 h32).2.2,
      by simp [v7BatchChallenger, hok]⟩

/-! ## 3. Abstract `WordStep` with `Ram.STD_S5` Preservation & `sub_ch_sample_bits` Proof -/

/-- Cells preserved by `sub_ch_sample_u64` needed by both `sub_ch_sample_ext5` and `sub_ch_sample_bits`:
`Sample.frame sp` plus `Ram.STD_S5` (where `sub_ch_sample_bits` keeps `rem_bits` across the word draw). -/
def wordFrame (sp a : Nat) : Prop := Sample.frame sp a ∨ a = Ram.STD_S5

/-- Raw-word sampler interface extending `Sample.WordStep` with `Ram.STD_S5` preservation. -/
def WordStep (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (Inv : (Nat → GoldilocksExt5) → V7Challenger → Prop) : Prop :=
  ∀ {sp ret : Nat} {c next : V7Challenger} {w : UInt64}, 10 ≤ sp → sp + 7 < 42 →
    ret < Goldilocks.order → c.squeezeCtr.toNat + 1 < Goldilocks.order →
    c.sampleU64 = (next, w) →
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Inv s.mem c ∧
        8 * (handle s.mem + 52) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell w ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat + 1 ∧ handle u.mem ≤ handle s.mem + 52 ∧
        MemAgreeOn (wordFrame sp) s.mem u.mem)

theorem WordStep.toSampleWordStep {Inv : Mem → V7Challenger → Prop}
    (h : WordStep prog pubIo memSize tape Inv) :
    Sample.WordStep prog pubIo memSize tape Inv := by
  intro sp ret c next w lo hi retOrd cap draw fuel s hp pre run
  obtain ⟨f, u, hf, hu, pu, ⟨su, val, inv, ctr, cost, keep⟩, ru⟩ :=
    h lo hi retOrd cap draw fuel s hp pre run
  exact ⟨f, u, hf, hu, pu, ⟨su, val, inv, ctr, cost, fun a ha => keep a (.inl ha)⟩, ru⟩

private theorem extFrame_mem_wordFrame {sp a : Nat} (ha : Sample.extFrame sp a) :
    wordFrame (sp + 1) a := by
  unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
  left
  unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE
  omega

private theorem gl_sub_ofNat_of_le {a b : Nat} (hle : b ≤ a) (ha : a < Goldilocks.order) :
    (Goldilocks.ofNat a).sub (Goldilocks.ofNat b) = Goldilocks.ofNat (a - b) := by
  apply gl_eq_of_toNat_eq
  rw [gl_sub_toNat_of_le]
  · rw [gl_toNat_ofNat_of_lt ha, gl_toNat_ofNat_of_lt (by omega), gl_toNat_ofNat_of_lt (by omega)]
  · rw [gl_toNat_ofNat_of_lt ha, gl_toNat_ofNat_of_lt (by omega)]; exact hle

private theorem exec_setReg1_zero {pc : Nat} (hcode : CodeAt prog pc (emitSetReg 1 0)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 2) (fun _ => True)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.r2 = s.r2 ∧ u.r3 = s.r3 ∧
        u.e = s.e ∧ u.mem = s.mem) := by
  intro fuel s hp _ run
  obtain ⟨f, u, hf, hu, pu, eu, ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) hcode fuel s hp trivial run
  exact ⟨f, u, hf, hu, pu, by rw [eu]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ru⟩

private theorem exec_setReg2_imm {pc v : Nat} (hcode : CodeAt prog pc (emitSetReg 2 v)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 2) (fun _ => True)
      (fun s u => u.r1 = s.r1 ∧ u.r2 = Goldilocks.ofNat v ∧ u.r3 = s.r3 ∧
        u.e = s.e ∧ u.mem = s.mem) := by
  intro fuel s hp _ run
  obtain ⟨f, u, hf, hu, pu, eu, ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) hcode fuel s hp trivial run
  exact ⟨f, u, hf, hu, pu, by rw [eu]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ru⟩

private theorem get_zero_keep {pc a : Nat} (small : a < Goldilocks.order)
    (hget : prog[pc]? = some (insLoadMem a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1)
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.e = s.mem a ∧ u.r0 = (s.mem a).c0 ∧ u.r2 = s.r2) := by
  intro f s hp zero run
  obtain ⟨g, u, hg, hu, pu, ⟨_, eu⟩, ru⟩ := exec_loadMem hget f s hp trivial run
  have addr : (s.r1.add (Goldilocks.ofNat a)).toNat = a := by
    rw [zero, gl_add_ofNat_eq, Nat.zero_add, gl_toNat_ofNat_of_lt small]
  rw [addr] at eu
  exact ⟨g, u, hg, hu, pu, by rw [eu]; exact ⟨rfl, zero, rfl, rfl, rfl⟩, ru⟩

private theorem put_zero_keep {pc a : Nat} (small : a < Goldilocks.order)
    (hget : prog[pc]? = some (insStoreMem a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1)
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.mem = memWrite s.mem a s.e ∧ u.r1 = Goldilocks.ofNat 0 ∧ u.r2 = s.r2) := by
  intro f s hp zero run
  obtain ⟨g, u, hg, hu, pu, ⟨_, eu⟩, ru⟩ := exec_storeMem hget f s hp trivial run
  have addr : (s.r1.add (Goldilocks.ofNat a)).toNat = a := by
    rw [zero, gl_add_ofNat_eq, Nat.zero_add, gl_toNat_ofNat_of_lt small]
  rw [addr] at eu
  exact ⟨g, u, hg, hu, pu, by rw [eu]; exact ⟨rfl, zero, rfl⟩, ru⟩

private theorem exec_bloop_step {lo32 shift rem : Nat}
    (hcode : CodeAt prog 24796 bloop)
    (hlo : lo32 < 2 ^ 32) (hsh : shift + rem < 32)
    (hrem8 : 8 ≤ rem) :
    ExecLeadsP prog pubIo memSize tape 24796 24796
      (fun s =>
        s.mem Ram.STD_S5 = cell rem ∧
        s.mem StdRam.S1 = cell (lo32 / 2 ^ shift) ∧
        s.mem Ram.RET0 = cell (lo32 % 2 ^ shift) ∧
        s.mem StdRam.S2 = cell (2 ^ shift))
      (fun s u =>
        u.mem Ram.STD_S5 = cell (rem - 8) ∧
        u.mem StdRam.S1 = cell (lo32 / 2 ^ (shift + 8)) ∧
        u.mem Ram.RET0 = cell (lo32 % 2 ^ (shift + 8)) ∧
        u.mem StdRam.S2 = cell (2 ^ (shift + 8)) ∧
        MemAgreeOn (fun a => a ≠ Ram.STD_S5 ∧ a ≠ StdRam.S1 ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S2)
          s.mem u.mem) := by
  obtain ⟨cGuard, cBody⟩ := codeAt_split hcode (n := 7) rfl
  obtain ⟨cgSet, cgOps⟩ := codeAt_split cGuard (n := 2) rfl
  obtain ⟨cbSet1, cbRest1⟩ := codeAt_split cBody (n := 2) rfl
  obtain ⟨cbA, cbRest2⟩ := codeAt_split cbRest1 (n := 9) rfl
  obtain ⟨cbSet2, cbRest3⟩ := codeAt_split cbRest2 (n := 2) rfl
  obtain ⟨cbB, cbRest4⟩ := codeAt_split cbRest3 (n := 8) rfl
  obtain ⟨cbSet3, cbC⟩ := codeAt_split cbRest4 (n := 2) rfl
  have hcurLt : lo32 / 2 ^ shift < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlo
  have hremOrd : rem < Goldilocks.order := by rw [gl_order_val]; omega
  intro fuel s hp ⟨hS5, hS1, hRet, hS2⟩ run
  -- Guard `24796..24803`: `rem >= 8`, falls through to `24803`.
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨z1, _, _, _, m1⟩, r1⟩ := exec_setReg1_zero cgSet fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨m2, _, _, v2, _⟩, r2⟩ :=
    get_zero_keep (by decide) (codeAt_head cgOps) f1 s1 p1 z1 r1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, r3⟩ := exec_subi 8 (cgOps 1 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4, s4, hf4, hs4, p4, e4, r4⟩ := exec_splitU64_u32 (cgOps 2 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5, s5, hf5, hs5, p5, e5, r5⟩ := exec_moviNat 0 (cgOps 3 (by decide)) f4 s4 p4 trivial r4
  have hs5_eq : s5.r1 = Goldilocks.ofNat 0 ∧ s5.r0 = Goldilocks.ofNat 0 ∧ s5.mem = s.mem := by
    have hsub : s3.r0 = Goldilocks.ofNat (rem - 8) := by
      rw [e3]; dsimp only; rw [v2, m1, hS5]; exact gl_sub_ofNat_of_le hrem8 hremOrd
    have hdiv0 : (Goldilocks.ofNat (rem - 8)).toNat / 2 ^ 32 = 0 := by
      rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]; omega
    rw [e5]; dsimp only; rw [e4]; dsimp only; rw [hsub, hdiv0]
    exact ⟨rfl, rfl, by rw [e3, m2, m1]⟩
  obtain ⟨f6, s6, hf6, hs6, r6, br6⟩ :=
    exec_bne_split (rs := 1) (target := 24831) (by decide) (by decide) (cgOps 4 (by decide)) p5 r5
  rcases br6 with ⟨hne, _⟩ | ⟨_, e6⟩
  · exact False.elim (hne (by rw [hs5_eq.2.1, VmState.getReg, hs5_eq.1]))
  -- Body `24803..24831`
  obtain ⟨f7, s7, hf7, hs7, p7, ⟨z7, _, _, _, m7⟩, r7⟩ := exec_setReg1_zero cbSet1 f6 s6 (by rw [e6]) trivial r6
  have hm7 : s7.mem = s.mem := by rw [m7, e6, hs5_eq.2.2]
  obtain ⟨f8, s8, hf8, hs8, p8, ⟨m8, z8, _, v8, _⟩, r8⟩ :=
    get_zero_keep (by decide) (codeAt_head cbA) f7 s7 p7 z7 r7
  obtain ⟨f9, s9, hf9, hs9, p9, e9, r9⟩ := exec_subi 8 (cbA 1 (by decide)) f8 s8 p8 trivial r8
  obtain ⟨f10, s10, hf10, hs10, p10, e10, r10⟩ := exec_ext5FromR0 (cbA 2 (by decide)) f9 s9 p9 trivial r9
  obtain ⟨f11, s11, hf11, hs11, p11, ⟨m11, z11, _⟩, r11⟩ :=
    put_zero_keep (by decide) (cbA 3 (by decide)) f10 s10 p10 (by rw [e10, e9]; exact z8) r10
  have hm11 : s11.mem = memWrite s.mem Ram.STD_S5 (cell (rem - 8)) := by
    rw [m11, e10]; dsimp only; rw [e9]; dsimp only; rw [v8, m8, hm7, hS5]
    exact congrArg (memWrite s.mem Ram.STD_S5 ∘ GoldilocksExt5.embed) (gl_sub_ofNat_of_le hrem8 hremOrd)
  obtain ⟨f12, s12, hf12, hs12, p12, ⟨m12, _, _, v12, _⟩, r12⟩ :=
    get_zero_keep (by decide) (cbA 4 (by decide)) f11 s11 p11 z11 r11
  obtain ⟨f13, s13, hf13, hs13, p13, e13, r13⟩ := exec_splitU64_byte (cbA 5 (by decide)) f12 s12 p12 trivial r12
  obtain ⟨f14, s14, hf14, hs14, p14, e14, r14⟩ := exec_movFromR0 2 (by decide) (cbA 6 (by decide)) f13 s13 p13 trivial r13
  obtain ⟨f15, s15, hf15, hs15, p15, e15, r15⟩ := exec_movToR0 1 (by decide) (cbA 7 (by decide)) f14 s14 p14 trivial r14
  obtain ⟨f16, s16, hf16, hs16, p16, e16, r16⟩ := exec_ext5FromR0 (cbA 8 (by decide)) f15 s15 p15 trivial r15
  have hcurNat : s12.r0.toNat = lo32 / 2 ^ shift := by
    rw [v12, hm11, memWrite_ne (by decide), hS1]
    exact gl_toNat_ofNat_of_lt (Nat.lt_trans hcurLt gl_two32_lt_order)
  have hs16_eq : s16.mem = s11.mem ∧
      s16.r2 = Goldilocks.ofNat ((lo32 / 2 ^ shift) % 256) ∧
      s16.e = cell (lo32 / 2 ^ (shift + 8)) := by
    have hdiv : (lo32 / 2 ^ shift) / 256 = lo32 / 2 ^ (shift + 8) := div_pow2_step lo32 shift 8
    rw [e16, e15, e14, e13]
    simp only [VmState.setReg, VmState.getReg, hcurNat, hdiv, m12, cell, and_self]
  obtain ⟨f17, s17, hf17, hs17, p17, ⟨z17, r2_17, _, e17, m17⟩, r17⟩ :=
    exec_setReg1_zero cbSet2 f16 s16 p16 trivial r16
  obtain ⟨f18, s18, hf18, hs18, p18, ⟨m18, z18, r2_18⟩, r18⟩ :=
    put_zero_keep (by decide) (codeAt_head cbB) f17 s17 p17 z17 r17
  have hm18 : s18.mem = memWrite s11.mem StdRam.S1 (cell (lo32 / 2 ^ (shift + 8))) ∧
      s18.r2 = Goldilocks.ofNat ((lo32 / 2 ^ shift) % 256) :=
    ⟨by rw [m18, m17, e17, hs16_eq.1, hs16_eq.2.2], by rw [r2_18, r2_17, hs16_eq.2.1]⟩
  obtain ⟨f19, s19, hf19, hs19, p19, ⟨m19, z19, _, v19, r2_19⟩, r19⟩ :=
    get_zero_keep (by decide) (cbB 1 (by decide)) f18 s18 p18 z18 r18
  obtain ⟨f20, s20, hf20, hs20, p20, e20, r20⟩ := exec_mulR 2 (by decide) (cbB 2 (by decide)) f19 s19 p19 trivial r19
  obtain ⟨f21, s21, hf21, hs21, p21, e21, r21⟩ := exec_movFromR0 2 (by decide) (cbB 3 (by decide)) f20 s20 p20 trivial r20
  obtain ⟨f22, s22, hf22, hs22, p22, ⟨m22, z22, _, v22, r2_22⟩, r22⟩ :=
    get_zero_keep (by decide) (cbB 4 (by decide)) f21 s21 p21 (by rw [e21, e20]; exact z19) r21
  obtain ⟨f23, s23, hf23, hs23, p23, e23, r23⟩ := exec_addR 2 (by decide) (cbB 5 (by decide)) f22 s22 p22 trivial r22
  obtain ⟨f24, s24, hf24, hs24, p24, e24, r24⟩ := exec_ext5FromR0 (cbB 6 (by decide)) f23 s23 p23 trivial r23
  obtain ⟨f25, s25, hf25, hs25, p25, ⟨m25, z25, _⟩, r25⟩ :=
    put_zero_keep (by decide) (cbB 7 (by decide)) f24 s24 p24 (by rw [e24, e23]; exact z22) r24
  have hprod : s21.r2 = Goldilocks.ofNat (2 ^ shift * ((lo32 / 2 ^ shift) % 256)) := by
    have hv19 : s19.r0 = Goldilocks.ofNat (2 ^ shift) := by
      rw [v19, hm18.1, memWrite_ne (by decide), hm11, memWrite_ne (by decide), hS2]; rfl
    rw [e21]; simp only [VmState.setReg]; rw [e20]; simp only [VmState.getReg]
    rw [r2_19, hm18.2, hv19, gl_mul_ofNat_eq]
  have hm25 : s25.mem = memWrite s18.mem Ram.RET0 (cell (lo32 % 2 ^ (shift + 8))) := by
    have hstep := mod_pow2_step lo32 shift 8
    have hr22 : s22.r0 = Goldilocks.ofNat (lo32 % 2 ^ shift) := by
      rw [v22, e21]; simp only [VmState.setReg]; rw [e20]; dsimp only
      rw [m19, hm18.1, memWrite_ne (by decide), hm11, memWrite_ne (by decide), hRet]; rfl
    have hm22_eq : s22.mem = s18.mem := by rw [m22, e21]; simp only [VmState.setReg]; rw [e20, m19]
    rw [m25, e24]; dsimp only; rw [e23]; simp only [VmState.getReg]
    rw [r2_22, hprod, hr22, gl_add_ofNat_eq, hm22_eq]
    exact congrArg (fun x => memWrite s18.mem Ram.RET0 (cell x))
      (by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← hstep])
  obtain ⟨f26, s26, hf26, hs26, p26, ⟨z26, r2_26, _, _, m26⟩, r26⟩ :=
    exec_setReg2_imm cbSet3 f25 s25 p25 trivial r25
  obtain ⟨f27, s27, hf27, hs27, p27, ⟨m27, z27, _, v27, r2_27⟩, r27⟩ :=
    get_zero_keep (by decide) (codeAt_head cbC) f26 s26 p26 (z26.trans z25) r26
  obtain ⟨f28, s28, hf28, hs28, p28, e28, r28⟩ := exec_mulR 2 (by decide) (cbC 1 (by decide)) f27 s27 p27 trivial r27
  obtain ⟨f29, s29, hf29, hs29, p29, e29, r29⟩ := exec_ext5FromR0 (cbC 2 (by decide)) f28 s28 p28 trivial r28
  obtain ⟨f30, s30, hf30, hs30, p30, ⟨m30, _, _⟩, r30⟩ :=
    put_zero_keep (by decide) (cbC 3 (by decide)) f29 s29 p29 (by rw [e29, e28]; exact z27) r29
  obtain ⟨f31, s31, hf31, hs31, p31, e31, r31⟩ :=
    exec_jmp (target := 24796) (by decide) (cbC 4 (by decide)) f30 s30 p30 trivial r30
  have hm31 : s31.mem = memWrite (memWrite (memWrite (memWrite s.mem
      Ram.STD_S5 (cell (rem - 8))) StdRam.S1 (cell (lo32 / 2 ^ (shift + 8))))
      Ram.RET0 (cell (lo32 % 2 ^ (shift + 8)))) StdRam.S2 (cell (2 ^ (shift + 8))) := by
    have hs27_v : s27.r0 = Goldilocks.ofNat (2 ^ shift) := by
      rw [v27, m26, hm25, memWrite_ne (by decide), hm18.1, memWrite_ne (by decide),
        hm11, memWrite_ne (by decide), hS2]; rfl
    have hs27_r2 : s27.r2 = Goldilocks.ofNat 256 := r2_27.trans r2_26
    rw [e31]; dsimp only; rw [m30, e29]; dsimp only; rw [e28]; simp only [VmState.getReg]
    rw [hs27_v, hs27_r2, gl_mul_ofNat_eq, m27, m26, hm25, hm18.1, hm11, Nat.pow_add]
  refine ⟨f31, s31, by omega, by omega, p31, ?_, r31⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm31, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · rw [hm31, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · rw [hm31, memWrite_ne (by decide), memWrite_same]
  · rw [hm31, memWrite_same]
  · intro a ⟨h1, h2, h3, h4⟩
    rw [hm31, memWrite_ne h4, memWrite_ne h3, memWrite_ne h2, memWrite_ne h1]

private theorem exec_bloop {lo32 shift rem : Nat}
    (hcode : CodeAt prog 24796 bloop)
    (hlo : lo32 < 2 ^ 32) (hsh : shift + rem < 32) :
    ExecLeadsP prog pubIo memSize tape 24796 24831
      (fun s =>
        s.mem Ram.STD_S5 = cell rem ∧
        s.mem StdRam.S1 = cell (lo32 / 2 ^ shift) ∧
        s.mem Ram.RET0 = cell (lo32 % 2 ^ shift) ∧
        s.mem StdRam.S2 = cell (2 ^ shift))
      (fun s u =>
        ∃ q : Nat, rem = 8 * q + rem % 8 ∧
        u.mem Ram.STD_S5 = cell (rem % 8) ∧
        u.mem StdRam.S1 = cell (lo32 / 2 ^ (shift + 8 * q)) ∧
        u.mem Ram.RET0 = cell (lo32 % 2 ^ (shift + 8 * q)) ∧
        u.mem StdRam.S2 = cell (2 ^ (shift + 8 * q)) ∧
        MemAgreeOn (fun a => a ≠ Ram.STD_S5 ∧ a ≠ StdRam.S1 ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S2)
          s.mem u.mem) := by
  induction rem using Nat.strong_induction_on generalizing shift with
  | ind rem ih =>
    by_cases hlt : rem < 8
    · obtain ⟨cGuard, _⟩ := codeAt_split hcode (n := 7) rfl
      obtain ⟨cgSet, cgOps⟩ := codeAt_split cGuard (n := 2) rfl
      intro fuel s hp ⟨hS5, hS1, hRet, hS2⟩ run
      obtain ⟨f1, s1, hf1, hs1, p1, ⟨z1, _, _, _, m1⟩, r1⟩ := exec_setReg1_zero cgSet fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, p2, ⟨m2, _, _, v2, _⟩, r2⟩ :=
        get_zero_keep (by decide) (codeAt_head cgOps) f1 s1 p1 z1 r1
      obtain ⟨f3, s3, hf3, hs3, p3, e3, r3⟩ := exec_subi 8 (cgOps 1 (by decide)) f2 s2 p2 trivial r2
      obtain ⟨f4, s4, hf4, hs4, p4, e4, r4⟩ := exec_splitU64_u32 (cgOps 2 (by decide)) f3 s3 p3 trivial r3
      obtain ⟨f5, s5, hf5, hs5, p5, e5, r5⟩ := exec_moviNat 0 (cgOps 3 (by decide)) f4 s4 p4 trivial r4
      have hdivNe : ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 8)).toNat / 2 ^ 32 ≠ 0 := by
        intro h0
        have hremNat : (Goldilocks.ofNat rem).toNat = rem :=
          gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
        have hle := (gl_sub_div_two32_eq_zero_iff
          (a := Goldilocks.ofNat rem) (b := Goldilocks.ofNat 8)
          (by rw [hremNat]; omega) (by decide)).mp h0
        rw [hremNat] at hle
        have h8 : (Goldilocks.ofNat 8).toNat = 8 := rfl
        rw [h8] at hle
        omega
      have hs5_ne : s5.r0 ≠ s5.getReg 1 := by
        rw [e5]; dsimp only [VmState.getReg]; rw [e4]; dsimp only; rw [e3]; dsimp only
        rw [v2, m1, hS5]
        intro heq
        have hltD : ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 8)).toNat / 2 ^ 32 < Goldilocks.order := by
          have := gl_toNat_lt_order ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 8))
          rw [gl_order_val] at *; omega
        exact hdivNe (gl_ofNat_inj_of_lt (by decide) hltD heq).symm
      obtain ⟨f6, s6, hf6, hs6, r6, br6⟩ :=
        exec_bne_split (rs := 1) (target := 24831) (by decide) (by decide) (cgOps 4 (by decide)) p5 r5
      rcases br6 with ⟨_, e6⟩ | ⟨heq, _⟩
      · have hm6 : s6.mem = s.mem := by rw [e6, e5, e4, e3, m2, m1]
        have hmod : rem % 8 = rem := Nat.mod_eq_of_lt hlt
        refine ⟨f6, s6, by omega, by omega, by rw [e6],
          ⟨0, by omega, by rw [hm6, hmod, hS5], by rw [hm6]; simpa using hS1,
            by rw [hm6]; simpa using hRet, by rw [hm6]; simpa using hS2,
            by rw [hm6]; exact memAgreeOn_refl⟩, r6⟩
      · exact False.elim (hs5_ne heq)
    · have hge8 : 8 ≤ rem := by omega
      intro fuel s hp pre run
      obtain ⟨f1, s1, hf1, hs1, p1, ⟨a1, b1, c1, d1, fr1⟩, r1⟩ :=
        exec_bloop_step hcode hlo hsh hge8 fuel s hp pre run
      obtain ⟨f2, s2, hf2, hs2, p2, ⟨q, hq, a2, b2, c2, d2, fr2⟩, r2⟩ :=
        ih (rem - 8) (by omega) (shift := shift + 8) (by omega) f1 s1 p1 ⟨a1, b1, c1, d1⟩ r1
      have hmodEq : (rem - 8) % 8 = rem % 8 := by omega
      have hshEq : shift + 8 + 8 * q = shift + 8 * (q + 1) := by omega
      rw [hmodEq] at a2
      rw [hshEq] at b2 c2 d2
      exact ⟨f2, s2, by omega, by omega, p2,
        ⟨q + 1, by omega, a2, b2, c2, d2, memAgreeOn_trans fr1 fr2⟩, r2⟩

private theorem exec_bit_step {lo32 shift rem : Nat}
    (hcode : CodeAt prog 24831 loop)
    (hlo : lo32 < 2 ^ 32) (hsh : shift + (rem + 1) < 32) :
    ExecLeadsP prog pubIo memSize tape 24831 24831
      (fun s =>
        s.mem Ram.STD_S5 = cell (rem + 1) ∧
        s.mem StdRam.S1 = cell (lo32 / 2 ^ shift) ∧
        s.mem Ram.RET0 = cell (lo32 % 2 ^ shift) ∧
        s.mem StdRam.S2 = cell (2 ^ shift))
      (fun s u =>
        u.mem Ram.STD_S5 = cell rem ∧
        u.mem StdRam.S1 = cell (lo32 / 2 ^ (shift + 1)) ∧
        u.mem Ram.RET0 = cell (lo32 % 2 ^ (shift + 1)) ∧
        u.mem StdRam.S2 = cell (2 ^ (shift + 1)) ∧
        MemAgreeOn (fun a => a ≠ Ram.STD_S5 ∧ a ≠ StdRam.S1 ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S2)
          s.mem u.mem) := by
  obtain ⟨cGuard, cBody⟩ := codeAt_split hcode (n := 4) rfl
  obtain ⟨cgSet, cgOps⟩ := codeAt_split cGuard (n := 2) rfl
  obtain ⟨cbA, cbRest1⟩ := codeAt_split cBody (n := 8) rfl
  obtain ⟨cbSet, cbB⟩ := codeAt_split cbRest1 (n := 2) rfl
  have hcurLt : lo32 / 2 ^ shift < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlo
  intro fuel s hp ⟨hS5, hS1, hRet, hS2⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨z1, _, _, _, m1⟩, r1⟩ := exec_setReg1_zero cgSet fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨m2, z2, _, v2, _⟩, r2⟩ :=
    get_zero_keep (by decide) (codeAt_head cgOps) f1 s1 p1 z1 r1
  obtain ⟨f3, s3, hf3, hs3, r3, br3⟩ :=
    exec_beq_split (rs := 1) (target := 24858) (by decide) (by decide) (cgOps 1 (by decide)) p2 r2
  rcases br3 with ⟨heq0, _⟩ | ⟨_, e3⟩
  · rw [v2, m1, hS5, VmState.getReg, z2] at heq0
    have h0 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by decide) heq0
    omega
  have hs3_eq : s3.r0 = Goldilocks.ofNat (rem + 1) ∧ s3.r1 = Goldilocks.ofNat 0 ∧ s3.mem = s.mem := by
    rw [e3]; exact ⟨by rw [v2, m1, hS5]; rfl, z2, by rw [m2, m1]⟩
  obtain ⟨f4, s4, hf4, hs4, p4, e4, r4⟩ := exec_subi 1 (codeAt_head cbA) f3 s3 (by rw [e3]) trivial r3
  obtain ⟨f5, s5, hf5, hs5, p5, e5, r5⟩ := exec_ext5FromR0 (cbA 1 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6, s6, hf6, hs6, p6, ⟨m6, z6, _⟩, r6⟩ :=
    put_zero_keep (by decide) (cbA 2 (by decide)) f5 s5 p5 (by rw [e5, e4]; exact hs3_eq.2.1) r5
  have hm6 : s6.mem = memWrite s.mem Ram.STD_S5 (cell rem) := by
    rw [m6, e5]; dsimp only; rw [e4]; dsimp only; rw [hs3_eq.1, hs3_eq.2.2]
    have hsub := gl_sub_ofNat_of_le (a := rem + 1) (b := 1) (by omega) (by rw [gl_order_val]; omega)
    simpa [cell] using congrArg (memWrite s.mem Ram.STD_S5 ∘ GoldilocksExt5.embed) hsub
  obtain ⟨f7, s7, hf7, hs7, p7, ⟨m7, _, _, v7, _⟩, r7⟩ :=
    get_zero_keep (by decide) (cbA 3 (by decide)) f6 s6 p6 z6 r6
  obtain ⟨f8, s8, hf8, hs8, p8, e8, r8⟩ := exec_splitU64_bit (cbA 4 (by decide)) f7 s7 p7 trivial r7
  obtain ⟨f9, s9, hf9, hs9, p9, e9, r9⟩ := exec_movFromR0 2 (by decide) (cbA 5 (by decide)) f8 s8 p8 trivial r8
  obtain ⟨f10, s10, hf10, hs10, p10, e10, r10⟩ := exec_movToR0 1 (by decide) (cbA 6 (by decide)) f9 s9 p9 trivial r9
  obtain ⟨f11, s11, hf11, hs11, p11, e11, r11⟩ := exec_ext5FromR0 (cbA 7 (by decide)) f10 s10 p10 trivial r10
  have hcurNat : s7.r0.toNat = lo32 / 2 ^ shift := by
    rw [v7, hm6, memWrite_ne (by decide), hS1]
    exact gl_toNat_ofNat_of_lt (Nat.lt_trans hcurLt gl_two32_lt_order)
  have hs11_eq : s11.mem = s6.mem ∧
      s11.r2 = Goldilocks.ofNat ((lo32 / 2 ^ shift) % 2) ∧
      s11.e = cell (lo32 / 2 ^ (shift + 1)) := by
    have hdiv : (lo32 / 2 ^ shift) / 2 = lo32 / 2 ^ (shift + 1) := div_pow2_step lo32 shift 1
    rw [e11, e10, e9, e8]
    simp only [VmState.setReg, VmState.getReg, hcurNat, hdiv, m7, cell, and_self]
  obtain ⟨f12, s12, hf12, hs12, p12, ⟨z12, r2_12, _, e12, m12⟩, r12⟩ :=
    exec_setReg1_zero cbSet f11 s11 p11 trivial r11
  obtain ⟨f13, s13, hf13, hs13, p13, ⟨m13, z13, r2_13⟩, r13⟩ :=
    put_zero_keep (by decide) (codeAt_head cbB) f12 s12 p12 z12 r12
  have hm13 : s13.mem = memWrite s6.mem StdRam.S1 (cell (lo32 / 2 ^ (shift + 1))) ∧
      s13.r2 = Goldilocks.ofNat ((lo32 / 2 ^ shift) % 2) :=
    ⟨by rw [m13, m12, e12, hs11_eq.1, hs11_eq.2.2], by rw [r2_13, r2_12, hs11_eq.2.1]⟩
  obtain ⟨f14, s14, hf14, hs14, p14, ⟨m14, z14, _, v14, r2_14⟩, r14⟩ :=
    get_zero_keep (by decide) (cbB 1 (by decide)) f13 s13 p13 z13 r13
  obtain ⟨f15, s15, hf15, hs15, p15, e15, r15⟩ := exec_mulR 2 (by decide) (cbB 2 (by decide)) f14 s14 p14 trivial r14
  obtain ⟨f16, s16, hf16, hs16, p16, e16, r16⟩ := exec_movFromR0 2 (by decide) (cbB 3 (by decide)) f15 s15 p15 trivial r15
  obtain ⟨f17, s17, hf17, hs17, p17, ⟨m17, z17, _, v17, r2_17⟩, r17⟩ :=
    get_zero_keep (by decide) (cbB 4 (by decide)) f16 s16 p16 (by rw [e16, e15]; exact z14) r16
  obtain ⟨f18, s18, hf18, hs18, p18, e18, r18⟩ := exec_addR 2 (by decide) (cbB 5 (by decide)) f17 s17 p17 trivial r17
  obtain ⟨f19, s19, hf19, hs19, p19, e19, r19⟩ := exec_ext5FromR0 (cbB 6 (by decide)) f18 s18 p18 trivial r18
  obtain ⟨f20, s20, hf20, hs20, p20, ⟨m20, z20, _⟩, r20⟩ :=
    put_zero_keep (by decide) (cbB 7 (by decide)) f19 s19 p19 (by rw [e19, e18]; exact z17) r19
  have hprod : s16.r2 = Goldilocks.ofNat (2 ^ shift * ((lo32 / 2 ^ shift) % 2)) := by
    have hv14 : s14.r0 = Goldilocks.ofNat (2 ^ shift) := by
      rw [v14, hm13.1, memWrite_ne (by decide), hm6, memWrite_ne (by decide), hS2]; rfl
    rw [e16]; simp only [VmState.setReg]; rw [e15]; simp only [VmState.getReg]
    rw [r2_14, hm13.2, hv14, gl_mul_ofNat_eq]
  have hm20 : s20.mem = memWrite s13.mem Ram.RET0 (cell (lo32 % 2 ^ (shift + 1))) := by
    have hstep := mod_pow2_step lo32 shift 1
    have hr17 : s17.r0 = Goldilocks.ofNat (lo32 % 2 ^ shift) := by
      rw [v17, e16]; simp only [VmState.setReg]; rw [e15]; dsimp only
      rw [m14, hm13.1, memWrite_ne (by decide), hm6, memWrite_ne (by decide), hRet]; rfl
    have hm17_eq : s17.mem = s13.mem := by rw [m17, e16]; simp only [VmState.setReg]; rw [e15, m14]
    rw [m20, e19]; dsimp only; rw [e18]; simp only [VmState.getReg]
    rw [r2_17, hprod, hr17, gl_add_ofNat_eq, hm17_eq]
    exact congrArg (fun x => memWrite s13.mem Ram.RET0 (cell x))
      (by simpa only [Nat.pow_one] using hstep.symm)
  obtain ⟨f21, s21, hf21, hs21, p21, ⟨m21, z21, _, v21, _⟩, r21⟩ :=
    get_zero_keep (by decide) (cbB 8 (by decide)) f20 s20 p20 z20 r20
  obtain ⟨f22, s22, hf22, hs22, p22, e22, r22⟩ := exec_scaleR0 2 0 (cbB 9 (by decide)) f21 s21 p21 trivial r21
  obtain ⟨f23, s23, hf23, hs23, p23, e23, r23⟩ := exec_ext5FromR0 (cbB 10 (by decide)) f22 s22 p22 trivial r22
  obtain ⟨f24, s24, hf24, hs24, p24, ⟨m24, _, _⟩, r24⟩ :=
    put_zero_keep (by decide) (cbB 11 (by decide)) f23 s23 p23 (by rw [e23, e22]; exact z21) r23
  obtain ⟨f25, s25, hf25, hs25, p25, e25, r25⟩ :=
    exec_jmp (target := 24831) (by decide) (cbB 12 (by decide)) f24 s24 p24 trivial r24
  have hm25 : s25.mem = memWrite (memWrite (memWrite (memWrite s.mem
      Ram.STD_S5 (cell rem)) StdRam.S1 (cell (lo32 / 2 ^ (shift + 1))))
      Ram.RET0 (cell (lo32 % 2 ^ (shift + 1)))) StdRam.S2 (cell (2 ^ (shift + 1))) := by
    have hs21_v : s21.r0 = Goldilocks.ofNat (2 ^ shift) := by
      rw [v21, hm20, memWrite_ne (by decide), hm13.1, memWrite_ne (by decide),
        hm6, memWrite_ne (by decide), hS2]; rfl
    rw [e25]; dsimp only; rw [m24, e23]; dsimp only; rw [e22]; dsimp only
    rw [hs21_v, gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.add_zero, m21, hm20, hm13.1, hm6]
    rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨f25, s25, by omega, by omega, p25, ?_, r25⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm25, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · rw [hm25, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · rw [hm25, memWrite_ne (by decide), memWrite_same]
  · rw [hm25, memWrite_same]
  · intro a ⟨h1, h2, h3, h4⟩
    rw [hm25, memWrite_ne h4, memWrite_ne h3, memWrite_ne h2, memWrite_ne h1]

private theorem exec_bit_loop {lo32 shift rem : Nat}
    (hcode : CodeAt prog 24831 loop)
    (hlo : lo32 < 2 ^ 32) (hsh : shift + rem < 32) :
    ExecLeadsP prog pubIo memSize tape 24831 24858
      (fun s =>
        s.mem Ram.STD_S5 = cell rem ∧
        s.mem StdRam.S1 = cell (lo32 / 2 ^ shift) ∧
        s.mem Ram.RET0 = cell (lo32 % 2 ^ shift) ∧
        s.mem StdRam.S2 = cell (2 ^ shift))
      (fun s u =>
        u.mem Ram.RET0 = cell (lo32 % 2 ^ (shift + rem)) ∧
        MemAgreeOn (fun a => a ≠ Ram.STD_S5 ∧ a ≠ StdRam.S1 ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S2)
          s.mem u.mem) := by
  induction rem generalizing shift with
  | zero =>
    obtain ⟨cGuard, _⟩ := codeAt_split hcode (n := 4) rfl
    obtain ⟨cgSet, cgOps⟩ := codeAt_split cGuard (n := 2) rfl
    intro fuel s hp ⟨hS5, _, hRet, _⟩ run
    obtain ⟨f1, s1, hf1, hs1, p1, ⟨z1, _, _, _, m1⟩, r1⟩ := exec_setReg1_zero cgSet fuel s hp trivial run
    obtain ⟨f2, s2, hf2, hs2, p2, ⟨m2, z2, _, v2, _⟩, r2⟩ :=
      get_zero_keep (by decide) (codeAt_head cgOps) f1 s1 p1 z1 r1
    obtain ⟨f3, s3, hf3, hs3, r3, br3⟩ :=
      exec_beq_split (rs := 1) (target := 24858) (by decide) (by decide) (cgOps 1 (by decide)) p2 r2
    rcases br3 with ⟨_, e3⟩ | ⟨hne, _⟩
    · have hm3 : s3.mem = s.mem := by rw [e3, m2, m1]
      exact ⟨f3, s3, by omega, by omega, by rw [e3],
        ⟨by rw [hm3, Nat.add_zero, hRet], by rw [hm3]; exact memAgreeOn_refl⟩, r3⟩
    · exact False.elim (hne (by rw [v2, m1, hS5, VmState.getReg, z2]; rfl))
  | succ rem ih =>
    intro fuel s hp pre run
    obtain ⟨f1, s1, hf1, hs1, p1, ⟨a1, b1, c1, d1, fr1⟩, r1⟩ :=
      exec_bit_step hcode hlo hsh fuel s hp pre run
    obtain ⟨f2, s2, hf2, hs2, p2, ⟨ret2, fr2⟩, r2⟩ :=
      ih (shift := shift + 1) (by omega) f1 s1 p1 ⟨a1, b1, c1, d1⟩ r1
    rw [show shift + 1 + rem = shift + (rem + 1) by omega] at ret2
    exact ⟨f2, s2, by omega, by omega, p2, ⟨ret2, memAgreeOn_trans fr1 fr2⟩, r2⟩

/-- `sub_ch_sample_bits` when `bits = 0`: returns `0` without calling `sub_ch_sample_u64`
or modifying the challenger state. -/
theorem exec_sampleBits_zero {Inv : Mem → V7Challenger → Prop}
    (stable : Sample.WordStable Inv)
    (lo : 10 ≤ sp) (hi : sp + 1 < 42) (retOrd : ret < Goldilocks.order)
    (hcode : CodeAt prog 24753 code) :
    ExecLeadsP prog pubIo memSize tape 24753 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        s.mem Ram.ARG0 = cell 0 ∧ Inv s.mem c)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = cell 0 ∧ Inv u.mem c ∧
        handle u.mem = handle s.mem ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  obtain ⟨cPref, cRest1⟩ := codeAt_split hcode (n := 22) rfl
  obtain ⟨_, cRest2⟩ := codeAt_split cRest1 (n := 15) rfl
  obtain ⟨_, cRest3⟩ := codeAt_split cRest2 (n := 6) rfl
  obtain ⟨_, cRest4⟩ := codeAt_split cRest3 (n := 35) rfl
  obtain ⟨_, cPop⟩ := codeAt_split cRest4 (n := 27) rfl
  obtain ⟨cPush, cCheck⟩ := codeAt_split cPref (n := 14) rfl
  obtain ⟨cSet, cOps⟩ := codeAt_split cCheck (n := 2) rfl
  intro fuel s hp ⟨ra, ss, arg0, inv⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, m1, r1⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi cPush fuel s hp ⟨ra, ss⟩ run
  change s1.mem = Sample.pushed s.mem sp ret at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨z2, _, _, _, m2⟩, r2⟩ := exec_setReg1_zero cSet f1 s1 p1 trivial r1
  obtain ⟨f3, s3, hf3, hs3, p3, ⟨m3, z3, _, v3, _⟩, r3⟩ :=
    get_zero_keep (by decide) (codeAt_head cOps) f2 s2 p2 z2 r2
  obtain ⟨f4, s4, hf4, hs4, r4, br4⟩ :=
    exec_bne_split (rs := 1) (target := 24775) (by decide) (by decide) (cOps 1 (by decide)) p3 r3
  rcases br4 with ⟨hne, _⟩ | ⟨_, e4⟩
  · exact False.elim (hne (by
      rw [v3, m2, m1, Sample.push_preserved lo (by omega) (.inr (by decide)), arg0,
        VmState.getReg, z3]; rfl))
  obtain ⟨f5, s5, hf5, hs5, p5, e5, r5⟩ := exec_moviNat 0 (cOps 2 (by decide)) f4 s4 (by rw [e4]) trivial r4
  obtain ⟨f6, s6, hf6, hs6, p6, e6, r6⟩ := exec_ext5FromR0 (cOps 3 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7, s7, hf7, hs7, p7, ⟨m7, _, _⟩, r7⟩ :=
    put_zero_keep (by decide) (cOps 4 (by decide)) f6 s6 p6 (by rw [e6, e5, e4]; exact z3) r6
  obtain ⟨f8, s8, hf8, hs8, p8, e8, r8⟩ :=
    exec_jmp (target := 24858) (by decide) (cOps 5 (by decide)) f7 s7 p7 trivial r7
  have hm8 : s8.mem = memWrite (Sample.pushed s.mem sp ret) Ram.RET0 (cell 0) := by
    rw [e8, m7, e6, e5, e4, m3, m2, m1]
  obtain ⟨f9, s9, hf9, hs9, p9, m9, r9⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hi retOrd cPop f8 s8 p8
      ⟨by rw [hm8, memWrite_ne (by decide)]; exact Sample.push_sp lo,
       by rw [hm8, memWrite_ne (by unfold Ram.RET0; omega), Sample.pushed, memWrite_same]; rfl⟩ r8
  have hm9 : s9.mem = memWrite (memWrite (Sample.pushed s.mem sp ret) Ram.RET0 (cell 0)) Ram.SP (cell sp) := by
    rw [m9, hm8]
  refine ⟨f9, s9, by omega, by omega, p9, ⟨?_, ?_, ?_, ?_, ?_⟩, r9⟩
  · unfold stack; rw [hm9, memWrite_same]
  · rw [hm9, memWrite_ne (by decide), memWrite_same]
  · apply stable inv
    intro a ha
    rw [hm9, memWrite_ne (by unfold Ram.SP; omega), memWrite_ne (by unfold Ram.RET0; omega),
      Sample.push_preserved lo (by omega) (.inr (by omega))]
  · unfold handle
    rw [hm9, memWrite_ne (by decide), memWrite_ne (by decide),
      Sample.push_preserved lo (by omega) (.inl (by decide))]
  · intro a ha
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [hm9, memWrite_ne (by unfold Ram.SP; omega), memWrite_ne (by unfold Ram.RET0; omega),
      Sample.push_same (by omega) (by unfold Ram.SP; omega)]

/-- **Certified `sub_ch_sample_bits` (`24753..24868`) for `1 ≤ bits ≤ 32`:**
Draws one raw word via `WordStep`, extracts the exact low `bits` bits matching
`V7Challenger.sampleBits`, and preserves `Sample.extFrame sp`. -/
theorem exec_sampleBits {Inv : Mem → V7Challenger → Prop} {res : UInt64}
    (stable : Sample.WordStable Inv)
    (word : WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp + 8 < 42) (retOrd : ret < Goldilocks.order)
    (h1 : 1 ≤ bits) (h32 : bits ≤ 32)
    (hcode : CodeAt prog 24753 code)
    (cap : c.squeezeCtr.toNat + 1 < Goldilocks.order)
    (hsamp : c.sampleBits bits = (next, res)) :
    ExecLeadsP prog pubIo memSize tape 24753 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        s.mem Ram.ARG0 = cell bits ∧ Inv s.mem c ∧
        8 * (handle s.mem + 52) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = cell res.toNat ∧
        res.toNat < 2 ^ bits ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat + 1 ∧
        handle u.mem ≤ handle s.mem + 52 ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  obtain ⟨cPref, cRest1⟩ := codeAt_split hcode (n := 22) rfl
  obtain ⟨cNz, cRest2⟩ := codeAt_split cRest1 (n := 15) rfl
  obtain ⟨cInit, cRest3⟩ := codeAt_split cRest2 (n := 6) rfl
  obtain ⟨cBloop, cRest4⟩ := codeAt_split cRest3 (n := 35) rfl
  obtain ⟨cLoop, cPop⟩ := codeAt_split cRest4 (n := 27) rfl
  obtain ⟨cPush, cCheck⟩ := codeAt_split cPref (n := 14) rfl
  obtain ⟨cSet0, cOps0⟩ := codeAt_split cCheck (n := 2) rfl
  obtain ⟨cNzCall, cNzRest⟩ := codeAt_split cNz (n := 2) rfl
  obtain ⟨cSet1, cNzOps⟩ := codeAt_split cNzRest (n := 2) rfl
  obtain ⟨hNextEq, hResNat, hResLt⟩ := v7Challenger_sampleBits_spec c h1 h32
  rw [hsamp] at hNextEq hResNat hResLt
  dsimp only at hNextEq hResNat hResLt
  set w := c.sampleU64.2
  have hDraw : c.sampleU64 = (next, w) := Prod.ext hNextEq.symm rfl
  have hsp1 : sp + 1 < Ram.CALL_STACK_BASE + 32 := by unfold Ram.CALL_STACK_BASE; omega
  intro fuel s hp ⟨ra, ss, arg0, inv, budget⟩ run
  -- `24753..24775`: push RA, load `ARG0`, branch nonzero to `24775`.
  obtain ⟨f1, s1, hf1, hs1, p1, m1, r1⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hsp1 cPush fuel s hp ⟨ra, ss⟩ run
  change s1.mem = Sample.pushed s.mem sp ret at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨z2, _, _, _, m2⟩, r2⟩ := exec_setReg1_zero cSet0 f1 s1 p1 trivial r1
  obtain ⟨f3, s3, hf3, hs3, p3, ⟨m3, z3, ev3, v3, _⟩, r3⟩ :=
    get_zero_keep (by decide) (codeAt_head cOps0) f2 s2 p2 z2 r2
  obtain ⟨f4, s4, hf4, hs4, r4, br4⟩ :=
    exec_bne_split (rs := 1) (target := 24775) (by decide) (by decide) (cOps0 1 (by decide)) p3 r3
  rcases br4 with ⟨_, e4⟩ | ⟨heq0, _⟩
  · -- `24775..24777`: store `STD_S5 := cell bits`, `jal 24586`.
    have hs4_eq : s4.r1 = Goldilocks.ofNat 0 ∧ s4.e = cell bits ∧ s4.mem = Sample.pushed s.mem sp ret := by
      rw [e4]
      exact ⟨z3, by rw [ev3, m2, m1, Sample.push_preserved lo (by omega) (.inr (by decide)), arg0],
        by rw [m3, m2, m1]⟩
    obtain ⟨f5, s5, hf5, hs5, p5, ⟨m5, _, _⟩, r5⟩ :=
      put_zero_keep (by decide) (codeAt_head cNzCall) f4 s4 (by rw [e4]) hs4_eq.1 r4
    obtain ⟨f6, s6, hf6, hs6, p6, e6, r6⟩ :=
      exec_jal (target := 24586) (by decide) (cNzCall 1 (by decide)) f5 s5 p5 trivial r5
    have hm6 : s6.mem = memWrite (Sample.pushed s.mem sp ret) Ram.STD_S5 (cell bits) := by
      rw [e6, m5, hs4_eq.2.1, hs4_eq.2.2]
    have hInv6 : Inv s6.mem c := stable inv (fun a ha => by
      rw [hm6, memWrite_ne (by unfold Ram.STD_S5; omega),
        Sample.push_preserved lo (by omega) (.inr (by omega))])
    have hH6 : handle s6.mem = handle s.mem := by
      unfold handle
      rw [hm6, memWrite_ne (by decide), Sample.push_preserved lo (by omega) (.inl (by decide))]
    have hSp6 : stack s6.mem (sp + 1) := by
      unfold stack; rw [hm6, memWrite_ne (by decide)]; exact Sample.push_sp lo
    -- `24586 → 24777`: `sub_ch_sample_u64` via `WordStep`.
    obtain ⟨f7, s7, hf7, hs7, p7, ⟨sp7, ret7, inv7, ctr7, cost7, keep7⟩, r7⟩ :=
      word (sp := sp + 1) (ret := 24777) (by omega) hi (by decide) cap hDraw
        f6 s6 p6 ⟨by rw [e6], hSp6, hInv6, by rw [hH6]; exact budget⟩ r6
    rw [hH6] at cost7
    have hS5_7 : s7.mem Ram.STD_S5 = cell bits := by
      rw [keep7 _ (.inr rfl), hm6, memWrite_same]
    have hSlot7 : s7.mem sp = cell ret := by
      rw [keep7 _ (.inl (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)), hm6,
        memWrite_ne (by unfold Ram.STD_S5; omega), Sample.pushed, memWrite_same]
    have hExt7 : MemAgreeOn (Sample.extFrame sp) s.mem s7.mem := fun a ha => by
      rw [keep7 a (extFrame_mem_wordFrame ha), hm6]
      unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
      rw [memWrite_ne (by unfold Ram.STD_S5; omega),
        Sample.push_same (by omega) (by unfold Ram.SP; omega)]
    -- `24777..24787`: `S1 := cell (w.toNat % 2^32)`, test `bits != 32`.
    obtain ⟨f8, s8, hf8, hs8, p8, ⟨z8, _, _, _, m8⟩, r8⟩ := exec_setReg1_zero cSet1 f7 s7 p7 trivial r7
    obtain ⟨f9, s9, hf9, hs9, p9, ⟨m9, z9, ev9, _, _⟩, r9⟩ :=
      get_zero_keep (by decide) (codeAt_head cNzOps) f8 s8 p8 z8 r8
    obtain ⟨f10, s10, hf10, hs10, p10, e10, r10⟩ := exec_ext5GetLimb 0 (by decide) (cNzOps 1 (by decide)) f9 s9 p9 trivial r9
    obtain ⟨f11, s11, hf11, hs11, p11, e11, r11⟩ := exec_ext5FromR0 (cNzOps 2 (by decide)) f10 s10 p10 trivial r10
    obtain ⟨f12, s12, hf12, hs12, p12, ⟨m12, z12, _⟩, r12⟩ :=
      put_zero_keep (by decide) (cNzOps 3 (by decide)) f11 s11 p11 (by rw [e11, e10]; exact z9) r11
    have hm12 : s12.mem = memWrite s7.mem StdRam.S1 (cell (w.toNat % 2 ^ 32)) := by
      rw [m12, e11]; dsimp only; rw [e10]; dsimp only; rw [ev9, m9, m8, ret7]; rfl
    obtain ⟨f13, s13, hf13, hs13, p13, ⟨m13, z13, _, v13, _⟩, r13⟩ :=
      get_zero_keep (by decide) (cNzOps 4 (by decide)) f12 s12 p12 z12 r12
    obtain ⟨f14, s14, hf14, hs14, p14, e14, r14⟩ := exec_movFromR0 2 (by decide) (cNzOps 5 (by decide)) f13 s13 p13 trivial r13
    obtain ⟨f15, s15, hf15, hs15, p15, e15, r15⟩ := exec_moviNat 32 (cNzOps 6 (by decide)) f14 s14 p14 trivial r14
    have hs15_eq : s15.r0 = Goldilocks.ofNat 32 ∧ s15.r2 = Goldilocks.ofNat bits ∧
        s15.r1 = Goldilocks.ofNat 0 ∧ s15.mem = s12.mem := by
      have hv13 : s13.r0 = Goldilocks.ofNat bits := by
        rw [v13, hm12, memWrite_ne (by decide), hS5_7]; rfl
      rw [e15]; dsimp only; rw [e14]; dsimp only [VmState.setReg]
      exact ⟨rfl, hv13, z13, m13⟩
    obtain ⟨f16, s16, hf16, hs16, r16, br16⟩ :=
      exec_bne_split (rs := 2) (target := 24790) (by decide) (by decide) (cNzOps 7 (by decide)) p15 r15
    -- Common finish from `24858` (`ch_sbits_done`):
    have hFinish : ∀ (fD : Nat) (sD : VmState),
        fD < fuel → s.step < sD.step → sD.pc = 24858 →
        sD.mem Ram.RET0 = cell res.toNat →
        MemAgreeOn (fun a => a ≠ Ram.STD_S5 ∧ a ≠ StdRam.S1 ∧ a ≠ StdRam.S2 ∧ a ≠ Ram.RET0)
          s7.mem sD.mem →
        runMicroVmFuel prog pubIo memSize tape fD sD = some true →
        ∃ f' u, f' < fuel ∧ s.step < u.step ∧ u.pc = ret ∧
          (stack u.mem sp ∧ u.mem Ram.RET0 = cell res.toNat ∧ res.toNat < 2 ^ bits ∧
           Inv u.mem next ∧ next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat + 1 ∧
           handle u.mem ≤ handle s.mem + 52 ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) ∧
          runMicroVmFuel prog pubIo memSize tape f' u = some true := by
      intro fD sD hfD hsD pD retD frD rD
      obtain ⟨fE, sE, hfE, hsE, pE, mE, rE⟩ :=
        exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hsp1 retOrd cPop fD sD pD
          ⟨by rw [frD _ (by decide), sp7],
           by rw [frD _ (by unfold Ram.STD_S5 StdRam.S1 StdRam.S2 Ram.RET0; omega), hSlot7]; rfl⟩ rD
      refine ⟨fE, sE, by omega, by omega, pE, ⟨?_, ?_, hResLt, ?_, ctr7, ?_, ?_⟩, rE⟩
      · unfold stack; rw [mE, memWrite_same]
      · rw [mE, memWrite_ne (by decide), retD]
      · apply stable inv7
        intro a ha
        rw [mE, memWrite_ne (by unfold Ram.SP; omega),
          frD a (by unfold Ram.STD_S5 StdRam.S1 StdRam.S2 Ram.RET0; omega)]
      · unfold handle
        rw [mE, memWrite_ne (by decide), frD _ (by decide)]
        exact cost7
      · intro a ha
        unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
        rw [mE, memWrite_ne (by unfold Ram.SP; omega),
          frD a (by unfold Ram.STD_S5 StdRam.S1 StdRam.S2 Ram.RET0; omega), hExt7 a ha]
    rcases br16 with ⟨hne32, e16⟩ | ⟨heq32, e16⟩
    · -- Case `bits < 32`: jump to `24790`, init loop, byte loop, bit loop, `24858`!
      have hlt32 : bits < 32 := by
        have hne : bits ≠ 32 := fun heq => hne32 (by rw [hs15_eq.1, VmState.getReg, hs15_eq.2.1, heq])
        omega
      obtain ⟨f17, s17, hf17, hs17, p17, e17, r17⟩ := exec_moviNat 0 (codeAt_head cInit) f16 s16 (by rw [e16]) trivial r16
      obtain ⟨f18, s18, hf18, hs18, p18, e18, r18⟩ := exec_ext5FromR0 (cInit 1 (by decide)) f17 s17 p17 trivial r17
      obtain ⟨f19, s19, hf19, hs19, p19, ⟨m19, z19, _⟩, r19⟩ :=
        put_zero_keep (by decide) (cInit 2 (by decide)) f18 s18 p18 (by rw [e18, e17, e16]; exact hs15_eq.2.2.1) r18
      obtain ⟨f20, s20, hf20, hs20, p20, e20, r20⟩ := exec_moviNat 1 (cInit 3 (by decide)) f19 s19 p19 trivial r19
      obtain ⟨f21, s21, hf21, hs21, p21, e21, r21⟩ := exec_ext5FromR0 (cInit 4 (by decide)) f20 s20 p20 trivial r20
      obtain ⟨f22, s22, hf22, hs22, p22, ⟨m22, _, _⟩, r22⟩ :=
        put_zero_keep (by decide) (cInit 5 (by decide)) f21 s21 p21 (by rw [e21, e20]; exact z19) r21
      have hm22 : s22.mem = memWrite (memWrite s12.mem Ram.RET0 (cell 0)) StdRam.S2 (cell 1) := by
        rw [m22, e21, e20, m19, e18, e17, e16, hs15_eq.2.2.2]
      set lo32 := w.toNat % 2 ^ 32
      have hloLt : lo32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      obtain ⟨f23, s23, hf23, hs23, p23, ⟨q, hq, a23, b23, c23, d23, fr23⟩, r23⟩ :=
        exec_bloop (lo32 := lo32) (shift := 0) (rem := bits) cBloop hloLt (by omega) f22 s22 p22
          ⟨by rw [hm22, memWrite_ne (by decide), memWrite_ne (by decide), hm12, memWrite_ne (by decide), hS5_7],
           by rw [hm22, memWrite_ne (by decide), memWrite_ne (by decide), hm12, memWrite_same]; simp [lo32, Nat.div_one],
           by rw [hm22, memWrite_ne (by decide), memWrite_same]; simp [Nat.mod_one],
           by rw [hm22, memWrite_same]; simp⟩ r22
      obtain ⟨f24, s24, hf24, hs24, p24, ⟨ret24, fr24⟩, r24⟩ :=
        exec_bit_loop (lo32 := lo32) (shift := 0 + 8 * q) (rem := bits % 8) cLoop hloLt (by omega)
          f23 s23 p23 ⟨a23, b23, c23, d23⟩ r23
      have hRetEq : s24.mem Ram.RET0 = cell res.toNat := by
        rw [ret24, show 0 + 8 * q + bits % 8 = bits by omega,
          mod_two32_mod_pow2 w.toNat h32, ← hResNat]
      refine hFinish f24 s24 (by omega) (by omega) p24 hRetEq ?_ r24
      intro a ⟨h1a, h2a, h3a, h4a⟩
      rw [fr24 a ⟨h1a, h2a, h4a, h3a⟩, fr23 a ⟨h1a, h2a, h4a, h3a⟩,
        hm22, memWrite_ne h3a, memWrite_ne h4a, hm12, memWrite_ne h2a]
    · -- Case `bits = 32`: copy `S1` to `RET0` and jump to `24858`!
      rw [hs15_eq.1, VmState.getReg, hs15_eq.2.1] at heq32
      have hb32 : bits = 32 := (gl_ofNat_inj_of_lt (by decide) (by rw [gl_order_val]; omega) heq32).symm
      obtain ⟨f17, s17, hf17, hs17, p17, ⟨m17, z17, ev17, _, _⟩, r17⟩ :=
        get_zero_keep (by decide) (cNzOps 8 (by decide)) f16 s16 (by rw [e16]) (by rw [e16]; exact hs15_eq.2.2.1) r16
      obtain ⟨f18, s18, hf18, hs18, p18, ⟨m18, _, _⟩, r18⟩ :=
        put_zero_keep (by decide) (cNzOps 9 (by decide)) f17 s17 p17 z17 r17
      obtain ⟨f19, s19, hf19, hs19, p19, e19, r19⟩ :=
        exec_jmp (target := 24858) (by decide) (cNzOps 10 (by decide)) f18 s18 p18 trivial r18
      have hm19 : s19.mem = memWrite s12.mem Ram.RET0 (cell (w.toNat % 2 ^ 32)) := by
        rw [e19, m18, ev17, m17, e16, hs15_eq.2.2.2, hm12, memWrite_same]
      have hRetEq : s19.mem Ram.RET0 = cell res.toNat := by
        rw [hm19, memWrite_same, hResNat, hb32]
      refine hFinish f19 s19 (by omega) (by omega) p19 hRetEq ?_ r19
      intro a ⟨_, h2a, _, h4a⟩
      rw [hm19, memWrite_ne h4a, hm12, memWrite_ne h2a]
  · rw [v3, m2, m1, Sample.push_preserved lo (by omega) (.inr (by decide)), arg0,
      VmState.getReg, z3] at heq0
    have h0 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by decide) heq0
    omega

end SampleBits

/-- Production ROM check extending `ProductionRom.checkSample` with `sub_ch_sample_bits` at `24753`. -/
def ProductionRom.checkSampleBits (prog : Array VmInstr) : Bool :=
  ProductionRom.checkSample prog && checkAt prog 24753 SampleBits.code

/-! ## 4. Unified `V7ChInv` (Clean & Dirty States at Arbitrary Round) + `WordStep` with `STD_S5` -/

/-- Unified RAM invariant for a `V7Challenger` in `Hop 3` (clean or dirty, any round).
Depends strictly on RAM addresses `46..99`, so it is `Sample.WordStable`. -/
structure V7ChInv (tape : VmTape) (m : Nat → GoldilocksExt5) (c : V7Challenger) : Prop where
  absorbDom : c.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDom : c.squeezeDomain = .v7TranscriptSqueezeBatch
  memAbsDom : m Ram.CH_ABS_DOM = SampleBits.cell 14
  memSqzDom : m Ram.CH_SQZ_DOM = SampleBits.cell 15
  memPendLen : m Ram.CH_PEND_LEN = SampleBits.cell 0
  memState : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = c.state
  mode :
    (c.pending = ByteArray.empty ∧
     c.round.toNat < Goldilocks.order ∧
     c.squeezeCtr.toNat < Goldilocks.order ∧
     c.outPos ≤ 8 ∧ c.outWords.size ≤ 8 ∧
     m Ram.CH_DIRTY = SampleBits.cell 0 ∧
     m Ram.CH_ROUND_ID = SampleBits.cell c.round.toNat ∧
     m Ram.CH_SQZ_CTR = SampleBits.cell c.squeezeCtr.toNat ∧
     m Ram.CH_OUT_POS = SampleBits.cell c.outPos ∧
     (c.outPos < 8 → c.outWords.size = 8 ∧
       ∀ i < 8, m (Ram.CH_WORDS + i) = u64AsWordCell (c.outWords.getD i 0)))
    ∨
    (0 < c.pending.size ∧
     c.round.toNat + 1 < Goldilocks.order ∧
     c.outPos = 8 ∧ c.outWords = #[] ∧
     m Ram.CH_DIRTY = SampleBits.cell 1 ∧
     m Ram.CH_ROUND_ID = SampleBits.cell (c.round.toNat + 1) ∧
     m Ram.CH_SQZ_CTR = SampleBits.cell 0 ∧
     m Ram.CH_OUT_POS = SampleBits.cell 8 ∧
     B2StreamInv tape m 14 (NextRestart.header (c.round.toNat + 1) c ++ c.pending.data.toList))

namespace V7Ch

open SampleBits (Mem cell handle stack wordFrame)

theorem wordStable : Sample.WordStable (V7ChInv tape) := by
  intro m u ch inv keep
  refine ⟨inv.absorbDom, inv.squeezeDom,
    (keep _ (by decide)).trans inv.memAbsDom,
    (keep _ (by decide)).trans inv.memSqzDom,
    (keep _ (by decide)).trans inv.memPendLen,
    by rw [keep _ (by decide), inv.memState], ?_⟩
  rcases inv.mode with
    ⟨emp, rlt, clt, ple, wle, dirty, rnd, ctr, pos, words⟩ |
    ⟨ppos, rlt, pos8, wemp, dirty, rnd, ctr, pos, stream⟩
  · left
    refine ⟨emp, rlt, clt, ple, wle,
      (keep _ (by decide)).trans dirty,
      (keep _ (by decide)).trans rnd,
      (keep _ (by decide)).trans ctr,
      (keep _ (by decide)).trans pos, fun hlt => ?_⟩
    obtain ⟨wsz, hw⟩ := words hlt
    exact ⟨wsz, fun i hi => (keep _ (by unfold Ram.CH_WORDS; omega)).trans (hw i hi)⟩
  · right
    refine ⟨ppos, rlt, pos8, wemp,
      (keep _ (by decide)).trans dirty,
      (keep _ (by decide)).trans rnd,
      (keep _ (by decide)).trans ctr,
      (keep _ (by decide)).trans pos, ?_⟩
    apply b2StreamInv_congr_blk _ stream
    intro a ha
    dsimp only [Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_WORD_IDX,
      Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL, Ram.BLK_TMP,
      Ram.BLK_W] at ha
    exact keep a (by omega)

theorem of_afterDraw {m : Mem} {r : Nat} (rlt : r < Goldilocks.order)
    (ctrLt : c.squeezeCtr.toNat < Goldilocks.order)
    (h : NextRestart.AfterDraw tape m c r) : V7ChInv tape m c := by
  have hrNat : c.round.toNat = r := by rw [h.round_eq]; exact BatchWord.counter_nat rlt
  refine ⟨h.absorbDomain, h.squeezeDomain, h.absorb, h.squeeze, h.pending, h.state, .inl ?_⟩
  refine ⟨h.empty, by omega, ctrLt, h.pos_le, by rw [h.full], h.dirty, by rw [hrNat]; exact h.round,
    h.ctr, h.index, fun _ => ⟨h.full, h.words⟩⟩

theorem of_collecting {m : Mem} {r : Nat} {seen : List UInt8}
    (hne : seen ≠ []) (rlt : c.round.toNat + 1 < Goldilocks.order)
    (hrEq : c.round.toNat + 1 = r)
    (h : NextRestart.Collecting tape m c r seen) :
    V7ChInv tape m (c.observeBytes ⟨seen.toArray⟩) := by
  have hpend : (c.observeBytes ⟨seen.toArray⟩).pending = ⟨seen.toArray⟩ := by
    simp [V7Challenger.observeBytes, h.empty]
  have hppos : 0 < (c.observeBytes ⟨seen.toArray⟩).pending.size := by
    rw [hpend]; change 0 < seen.toArray.size
    rw [List.size_toArray]; exact List.length_pos_of_ne_nil hne
  have hrObs : (c.observeBytes ⟨seen.toArray⟩).round = c.round := rfl
  refine ⟨h.absorbDomain, h.squeezeDomain, h.absorb, h.squeeze, h.pending, h.state, .inr ?_⟩
  refine ⟨hppos, by rw [hrObs]; exact rlt, rfl, rfl, h.dirty, by rw [hrObs, hrEq]; exact h.round,
    h.ctr, h.index, ?_⟩
  rw [hpend, hrObs, hrEq]
  simpa [V7Challenger.observeBytes, NextRestart.header] using h.stream

private def refillFrameS5 (sp a : Nat) : Prop :=
  wordFrame sp a ∨ (Ram.CH_ABS_DOM ≤ a ∧ a ≤ Ram.CH_ROUND_ID) ∨
    a = Ram.CH_DIRTY ∨ a = Ram.CH_PEND_LEN

private abbrev persistentS5 (sp a : Nat) := refillFrameS5 sp a ∨ a = Ram.CH_SQZ_CTR

private theorem locS5 {a : Nat} (ha : persistentS5 sp a) :
    (10 ≤ a ∧ (a < sp ∨ a = 42)) ∨ (76 ≤ a ∧ a ≤ 82) ∨ a = 95 ∨ 110 ≤ a := by
  unfold persistentS5 refillFrameS5 wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0
    Ram.STD_S5 StdRam.APP_BASE Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN
    Ram.CH_SQZ_CTR at ha
  omega

private theorem safeReadS5 {a dst : Nat} (lo : 10 ≤ sp) (hi : sp < 42)
    (dest : dst = Ram.BLK_W + 1 ∨ dst = Ram.CH_WORDS)
    (ha : persistentS5 sp a ∨ a = Ram.B2_NEXT_H) : Refill.outside sp dst a := by
  unfold Refill.outside Ram.SP Ram.B2_S2 Ram.B2_S3 Ram.SCRATCH0 Ram.SCRATCH1 Ram.ARG0 Ram.ARG1
  unfold Ram.BLK_W Ram.CH_WORDS at dest
  rcases ha with h | rfl
  · have := locS5 h; omega
  · unfold Ram.B2_NEXT_H; omega

private theorem streamSafeS5 {a : Nat} (hi : sp ≤ 42)
    (ha : wordFrame sp a ∨ (76 ≤ a ∧ a ≤ 99)) :
    a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧ ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) := by
  unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at ha
  unfold Ram.SP B2StreamFootprint Ram.CALL_STACK_BASE
  dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
    Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
    Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL,
    Ram.BLK_TMP, Ram.BLK_W]
  omega

private theorem wordFrame_mono {a : Nat} (h : wordFrame sp a) : wordFrame (sp + 1) a := by
  unfold wordFrame Sample.frame at *
  omega

private theorem push_wordFrame {m : Mem} (hi : sp < 42) :
    MemAgreeOn (wordFrame sp) m (Sample.pushed m sp ret) := by
  intro a ha
  unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at ha
  exact Sample.push_same (by omega) (by unfold Ram.SP; omega)

private theorem exec_flush_s5 {bs : List UInt8}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42) (retOrd : ret < Goldilocks.order)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog 24411 Sample.flush) :
    ExecLeadsP prog pubIo memSize tape 24411 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        s.mem Ram.CH_DIRTY = cell 1 ∧ B2StreamInv tape s.mem 14 bs ∧
        8 * handle s.mem + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem + 26 ∧
        tape.b2Table (u.mem Ram.CH_STATE_H).c0.toNat = Blake2b.hashWithInit (blake2bDomainH0 14) ⟨bs.toArray⟩ ∧
        u.mem Ram.CH_DIRTY = cell 0 ∧ u.mem Ram.CH_SQZ_CTR = cell 0 ∧ u.mem Ram.CH_OUT_POS = cell 8 ∧
        MemAgreeOn (fun a => wordFrame sp a ∨ a = Ram.CH_ABS_DOM ∨ a = Ram.CH_SQZ_DOM ∨
          a = Ram.CH_ROUND_ID ∨ a = Ram.CH_PEND_LEN) s.mem u.mem) := by
  unfold Sample.flush at code
  obtain ⟨push, c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test, c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨body, pop⟩ := codeAt_split c2 (n := 26) rfl
  unfold Sample.finish at body
  obtain ⟨cj, cb1⟩ := codeAt_split body (n := 1) rfl
  obtain ⟨cc, cb2⟩ := codeAt_split cb1 (n := 8) rfl
  obtain ⟨cd, cb3⟩ := codeAt_split cb2 (n := 6) rfl
  obtain ⟨cs, co⟩ := codeAt_split cb3 (n := 5) rfl
  have hsp1 : sp + 1 < Ram.CALL_STACK_BASE + 32 := by unfold Ram.CALL_STACK_BASE; omega
  have hsp5 : sp + 1 + 4 < Ram.CALL_STACK_BASE + 32 := by unfold Ram.CALL_STACK_BASE; omega
  intro fuel s hp ⟨ra, ss, dirty1, stream, budget⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, m1, r1⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hsp1 push fuel s hp ⟨ra, ss⟩ run
  change s1.mem = Sample.pushed s.mem sp ret at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨m2, _⟩, r2⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (n := 1) (v := 0) (dst := 24458)
      (by decide) (by decide) (by decide) (by decide) test f1 s1 p1
      (by dsimp only; rw [m1, Sample.push_preserved lo (by omega) (.inr (by decide)), dirty1]) r1
  rw [m1] at m2
  obtain ⟨f3, s3, hf3, hs3, p3, e3, r3⟩ :=
    exec_jal (target := b2.finPc) (by decide) (codeAt_head cj) f2 s2 p2 trivial r2
  have hm3 : s3.mem = Sample.pushed s.mem sp ret := by rw [e3, m2]
  have stream3 : B2StreamInv tape s3.mem 14 bs := by
    rw [hm3]
    apply b2StreamInv_congr_blk _ stream
    intro a ha
    dsimp only [Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_WORD_IDX,
      Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL, Ram.BLK_TMP,
      Ram.BLK_W] at ha
    exact Sample.push_preserved lo (by omega) (.inr (by omega))
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨dig, sp4, cost4, kept4⟩, r4⟩ :=
    exec_subB2Finalize (retPc := 24433) (domId := 14) (sp := sp + 1) (bs := bs)
      (by decide) sub.finOrd sub.flushOrd sub.feed5Ord sub.feed8Ord sub.zeroOrd
      (by unfold Ram.CALL_STACK_BASE; omega) hsp5
      sub.cFeed5 sub.cFeed8 sub.cZero sub.cFlush sub.cFin f3 s3 p3
      ⟨by rw [e3], by rw [hm3]; exact Sample.push_sp lo,
       by rw [hm3, Sample.push_preserved lo (by omega) (.inl (by decide))]; exact budget, stream3⟩ r3
  rw [hm3] at sp4 cost4 kept4
  obtain ⟨f5, s5, hf5, hs5, p5, m5, r5⟩ := Initialize.exec_copy (by decide) (by decide) cc f4 s4 p4 trivial r4
  obtain ⟨f6, s6, hf6, hs6, p6, ⟨m6, z6⟩, r6⟩ := Initialize.exec_set (a := Ram.CH_DIRTY) (v := 0) (by decide) cd f5 s5 p5 trivial r5
  obtain ⟨f7, s7, hf7, hs7, p7, ⟨m7, _⟩, r7⟩ := Initialize.exec_zero (by decide) cs f6 s6 p6 z6 r6
  obtain ⟨f8, s8, hf8, hs8, p8, ⟨m8, _⟩, r8⟩ := Initialize.exec_set (a := Ram.CH_OUT_POS) (v := 8) (by decide) co f7 s7 p7 trivial r7
  have same8 (a : Nat) (ha : a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.CH_SQZ_CTR ∧ a ≠ Ram.CH_DIRTY ∧ a ≠ Ram.CH_STATE_H) :
      s8.mem a = s4.mem a := by
    rw [m8, m7, m6, m5, memWrite_ne ha.1, memWrite_ne ha.2.1, memWrite_ne ha.2.2.1, memWrite_ne ha.2.2.2]
  have slot4 : s4.mem sp = cell ret := by
    rw [kept4 sp (streamSafeS5 (by omega) (.inl (.inl (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)))),
      Sample.pushed, memWrite_same]
  obtain ⟨f9, s9, hf9, hs9, p9, m9, r9⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hsp1 retOrd pop f8 s8 p8
      ⟨by rw [same8 _ (by decide), sp4]; exact Sample.push_sp lo,
       by rw [same8 _ (by unfold Ram.CH_OUT_POS Ram.CH_SQZ_CTR Ram.CH_DIRTY Ram.CH_STATE_H; omega), slot4]; rfl⟩ r8
  refine ⟨f9, s9, by omega, by omega, p9, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, r9⟩
  · unfold stack; rw [m9, memWrite_same]
  · unfold handle
    rw [m9, memWrite_ne (by decide), same8 _ (by decide), cost4,
      Sample.push_preserved lo (by omega) (.inl (by decide))]
  · rw [m9, memWrite_ne (by decide), m8, m7, m6, m5]; exact dig
  · rw [m9, memWrite_ne (by decide), m8, m7, m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · rw [m9, memWrite_ne (by decide), m8, m7, memWrite_ne (by decide), memWrite_same]
  · rw [m9, memWrite_ne (by decide), m8, memWrite_same]
  · intro a ha
    have ha' : a ≠ Ram.SP ∧ a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.CH_SQZ_CTR ∧ a ≠ Ram.CH_DIRTY ∧ a ≠ Ram.CH_STATE_H := by
      rcases ha with hw | rfl | rfl | rfl | rfl
      · unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at hw
        unfold Ram.SP Ram.CH_OUT_POS Ram.CH_SQZ_CTR Ram.CH_DIRTY Ram.CH_STATE_H; omega
      all_goals decide
    rw [m9, memWrite_ne ha'.1, same8 a ha'.2]
    rcases ha with hw | rfl | rfl | rfl | rfl
    · rw [kept4 a (streamSafeS5 (by omega) (.inl (wordFrame_mono hw))), push_wordFrame (by omega) a hw]
    all_goals
      rw [kept4 _ (streamSafeS5 (by omega) (.inr (by decide))),
        Sample.push_preserved lo (by omega) (.inr (by decide))]

private theorem exec_idle_s5 (lo : 10 ≤ sp) (hi : sp + 1 < 42)
    (code : CodeAt prog 24411 Sample.flush) :
    ExecLeadsP prog pubIo memSize tape 24411 24483
      (fun s => s.r3 = Goldilocks.ofNat 24483 ∧ stack s.mem sp ∧ s.mem Ram.CH_DIRTY = cell 0)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (fun a => (46 ≤ a ∧ a ≤ 99) ∨ wordFrame sp a) s.mem u.mem) := by
  unfold Sample.flush at code
  obtain ⟨push, c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test, c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨_, pop⟩ := codeAt_split c2 (n := 26) rfl
  intro fuel s hp ⟨ra, ss, clean⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, m1, r1⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := 24483) lo hi push fuel s hp ⟨ra, ss⟩ run
  change s1.mem = Sample.pushed s.mem sp 24483 at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨m2, _⟩, r2⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (n := 0) (v := 0) (dst := 24458)
      (by decide) (by decide) (by decide) (by decide) test f1 s1 p1
      (by dsimp only; rw [m1, Sample.push_preserved lo (by omega) (.inr (by decide)), clean]) r1
  rw [m1] at m2
  obtain ⟨f3, s3, hf3, hs3, p3, m3, r3⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := 24483) lo hi (by decide) pop f2 s2 p2
      ⟨by rw [m2]; exact Sample.push_sp lo, by rw [m2, Sample.pushed, memWrite_same]; rfl⟩ r2
  rw [m2] at m3
  refine ⟨f3, s3, by omega, by omega, p3, ⟨?_, ?_, ?_⟩, r3⟩
  · unfold stack; rw [m3, memWrite_same]
  · unfold handle; rw [m3, memWrite_ne (by decide), Sample.push_preserved lo (by omega) (.inl (by decide))]
  · intro a ha
    rcases ha with ⟨l, h⟩ | hw
    · rw [m3, memWrite_ne (by unfold Ram.SP; omega), Sample.push_preserved lo (by omega) (.inr (by omega))]
    · have neSp : a ≠ Ram.SP := by
        unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at hw
        unfold Ram.SP; omega
      rw [m3, memWrite_ne neSp, push_wordFrame (by omega) a hw]

private theorem exec_blockBody_s5 {round ctr : Nat} {d : Digest64}
    (lo : 10 ≤ sp) (hi : sp + 2 < 42)
    (retOrd : ret < Goldilocks.order) (r : round < Goldilocks.order) (cOrd : ctr < Goldilocks.order)
    (reader : CodeAt prog 21561 Sample.readState)
    (feed : CodeAt prog b2.feed5Pc emitSubB2Feed5Pairs)
    (code : CodeAt prog 24483 Sample.blockBody) :
    ExecLeadsP prog pubIo memSize tape 24483 ret
      (fun s => stack s.mem (sp + 1) ∧ s.mem sp = cell ret ∧
        s.mem Ram.CH_ROUND_ID = cell round ∧ s.mem Ram.CH_SQZ_CTR = cell ctr ∧
        s.mem Ram.CH_SQZ_DOM = cell 15 ∧ tape.b2Table (s.mem Ram.CH_STATE_H).c0.toNat = d ∧
        8 * handle s.mem + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem + 26 ∧
        u.mem Ram.CH_SQZ_CTR = cell (ctr + 1) ∧ u.mem Ram.CH_OUT_POS = cell 0 ∧
        (∀ i < 8, u.mem (Ram.CH_WORDS + i) =
          u64AsWordCell ((digest64Words (Sample.counterDigest round ctr d)).getD i 0)) ∧
        MemAgreeOn (refillFrameS5 sp) s.mem u.mem) := by
  have h : CodeAt prog 24483
      ((Sample.blockWord Ram.CH_ROUND_ID 0 ++ (Sample.readTo Ram.CH_STATE_H (Ram.BLK_W + 1) ++
        Sample.blockWord Ram.CH_SQZ_CTR 9)) ++
       ((Sample.alloc ++ (Sample.zeros ++ Sample.compress)) ++
        (Sample.readTo Ram.CH_TMP0 Ram.CH_WORDS ++ (Sample.advanceCounter ++ emitPopRaAndRet)))) := by
    simpa only [Sample.blockBody, List.append_assoc] using code
  obtain ⟨cPrep, c1⟩ := codeAt_split h (n := 32) rfl
  obtain ⟨cMix, c2⟩ := codeAt_split c1 (n := 44) rfl
  obtain ⟨cRdOut, c3⟩ := codeAt_split c2 (n := 8) rfl
  obtain ⟨cCtr, cPop⟩ := codeAt_split c3 (n := 9) rfl
  obtain ⟨cw0, cp1⟩ := codeAt_split cPrep (n := 12) rfl
  obtain ⟨cRdSt, cw9⟩ := codeAt_split cp1 (n := 8) rfl
  obtain ⟨cAlloc, cm1⟩ := codeAt_split cMix (n := 20) rfl
  obtain ⟨cZeros, cComp⟩ := codeAt_split cm1 (n := 13) rfl
  have hsp1 : sp + 1 < Ram.CALL_STACK_BASE + 32 := by unfold Ram.CALL_STACK_BASE; omega
  have hsp2 : sp + 1 + 1 < Ram.CALL_STACK_BASE + 32 := by unfold Ram.CALL_STACK_BASE; omega
  intro fuel s hp ⟨ss, save, rnd, num, dom, dig, budget⟩ run
  -- Prepare `BLK_W[0..10]`
  obtain ⟨f1, s1, hf1, hs1, p1, m1, r1⟩ := Refill.exec_word (by decide) (by decide) cw0 fuel s hp trivial run
  rw [rnd, Refill.as_word r] at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨sp2, ws2, keep2⟩, r2⟩ :=
    Refill.exec_readTo (d := d) (sp := sp + 1) (by omega) hi (by decide) (by decide) (.inl rfl) reader cRdSt
      f1 s1 p1 ⟨by change s1.mem Ram.SP = cell (sp + 1); rw [m1, memWrite_ne (by decide)]; exact ss,
        by rw [m1, memWrite_ne (by decide), dig]⟩ r1
  obtain ⟨f3, s3, hf3, hs3, p3, m3, r3⟩ := Refill.exec_word (by decide) (by decide) cw9 f2 s2 p2 trivial r2
  have hCtr2 : s2.mem Ram.CH_SQZ_CTR = cell ctr := by
    rw [keep2 _ (safeReadS5 (by omega) (by omega) (.inl rfl) (.inl (.inr rfl))), m1, memWrite_ne (by decide), num]
  rw [hCtr2, Refill.as_word cOrd] at m3
  have keepPrep : MemAgreeOn (persistentS5 (sp + 1)) s.mem s3.mem := fun a ha => by
    have := locS5 ha
    rw [m3, memWrite_ne (by unfold Ram.BLK_W; omega),
      keep2 _ (safeReadS5 (by omega) (by omega) (.inl rfl) (.inl ha)),
      m1, memWrite_ne (by unfold Ram.BLK_W; omega)]
  have hH3 : handle s3.mem = handle s.mem := by
    unfold handle
    rw [m3, memWrite_ne (by decide), keep2 _ (safeReadS5 (by omega) (by omega) (.inl rfl) (.inr rfl)),
      m1, memWrite_ne (by decide)]
  have hData3 : Refill.dataAt s3.mem (Refill.block round ctr d) := Refill.data_cells
    (by rw [m3, memWrite_ne (by decide),
          keep2 _ (by unfold Refill.outside Ram.BLK_W Ram.SP Ram.B2_S2 Ram.B2_S3 Ram.SCRATCH0 Ram.SCRATCH1 Ram.ARG0 Ram.ARG1; omega),
          m1, Nat.add_zero, memWrite_same])
    (fun i hi' => by rw [m3, memWrite_ne (by omega), ws2 i hi'])
    (by rw [m3, memWrite_same])
  -- Alloc + feed 5 pairs + zeros + compress
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨ra4, m4⟩, r4⟩ := Refill.exec_alloc cAlloc f3 s3 p3 trivial r3
  have hIdx4 : (s4.mem Ram.B2_S1).c0.toNat = 8 * handle s3.mem := by
    rw [m4, memWrite_same]
    change (Goldilocks.ofNat (8 * handle s3.mem)).toNat = 8 * handle s3.mem
    exact gl_toNat_ofNat_of_lt (by rw [hH3]; omega)
  have sp4 : stack s4.mem (sp + 1) := by
    unfold stack
    rw [m4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
      m3, memWrite_ne (by decide)]; exact sp2
  obtain ⟨f5, s5, hf5, hs5, p5, ⟨fed5, sp5, keep5⟩, r5⟩ :=
    exec_subB2Feed5Pairs (retPc := 24535) (sp := sp + 1) (by decide)
      (by unfold Ram.CALL_STACK_BASE; omega) hsp2 feed f4 s4 p4
      ⟨ra4, by rw [hIdx4, hH3]; exact budget, sp4⟩ r4
  have safe5 (a : Nat) (ha : a = Ram.B2_NEXT_H ∨ a = Ram.B2_S1 ∨ a = Ram.CH_TMP0 ∨ persistentS5 (sp + 1) a) :
      s5.mem a = s4.mem a := by
    apply keep5
    unfold Ram.SP Ram.SCRATCH0 Ram.CALL_STACK_BASE
    rcases ha with rfl | rfl | rfl | ha
    · unfold Ram.B2_NEXT_H; omega
    · unfold Ram.B2_S1; omega
    · unfold Ram.CH_TMP0; omega
    · have := locS5 ha; omega
  have keepFeed : MemAgreeOn (persistentS5 (sp + 1)) s3.mem s5.mem := fun a ha => by
    have := locS5 ha
    rw [safe5 a (.inr (.inr (.inr ha))), m4, memWrite_ne (by unfold Ram.B2_S1; omega),
      memWrite_ne (by unfold Ram.CH_TMP0; omega), memWrite_ne (by unfold Ram.B2_NEXT_H; omega)]
  have hH5 : handle s5.mem = handle s.mem + 26 := by
    unfold handle
    rw [safe5 Ram.B2_NEXT_H (.inl rfl), m4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
    change (Goldilocks.ofNat (handle s3.mem + 26)).toNat = handle s.mem + 26
    rw [hH3]
    exact gl_toNat_ofNat_of_lt (by rw [gl_order_val] at budget ⊢; unfold handle at *; omega)
  have hTmp5 : s5.mem Ram.CH_TMP0 = cell (handle s.mem) := by
    rw [safe5 Ram.CH_TMP0 (.inr (.inr (.inl rfl))), m4, memWrite_ne (by decide), memWrite_same]
    change cell (handle s3.mem) = cell (handle s.mem)
    rw [hH3]
  have hS1_5 : s5.mem Ram.B2_S1 = cell (8 * handle s.mem) := by
    rw [safe5 Ram.B2_S1 (.inr (.inl rfl)), m4, memWrite_same]
    change cell (8 * handle s3.mem) = cell (8 * handle s.mem)
    rw [hH3]
  obtain ⟨f6, s6, hf6, hs6, p6, ⟨m6, z5, z6, z7⟩, r6⟩ :=
    Refill.exec_zeros (h := handle s.mem) budget cZeros f5 s5 p5 hS1_5 r5
  have hOrd : handle s.mem < Goldilocks.order := by omega
  obtain ⟨f7, s7, hf7, hs7, p7, ⟨m7, dig7⟩, r7⟩ :=
    Refill.exec_compress (h := handle s.mem) hOrd cComp f6 s6 p6
      ⟨by rw [m6, hTmp5], by rw [m6, keepFeed _ (.inl (.inr (.inl (by decide)))),
        keepPrep _ (.inl (.inr (.inl (by decide)))), dom]⟩ r6
  have hPack : packTableBlock tape.packTable (handle s.mem) = Refill.block round ctr d := by
    apply packTableBlock_eq_of_pairs
    intro p hp
    by_cases hp5 : p < 5
    · have hfp := fed5 p hp5
      dsimp only at hfp
      rw [hIdx4, hH3, Nat.add_assoc Ram.BLK_W (2 * p) 1] at hfp
      have hc : ∀ i < 10, s4.mem (Ram.BLK_W + i) = u64AsWordCell (blockWord (Refill.block round ctr d) i) := fun i hi' => by
        rw [m4, memWrite_ne (by unfold Ram.BLK_W Ram.B2_S1; omega),
          memWrite_ne (by unfold Ram.BLK_W Ram.CH_TMP0; omega),
          memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega), hData3 i hi']
      rw [hc (2 * p) (by omega), hc (2 * p + 1) (by omega), Refill.encode_pair, Refill.encode_pair] at hfp
      exact hfp
    · have h567 : p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases h567 with rfl | rfl | rfl
      · exact z5
      · exact z6
      · exact z7
  rw [hPack, Refill.digest_eq] at dig7
  -- Read output words into `CH_WORDS[0..8]`, advance counter, pop RA and return
  have hTab7 : tape.b2Table (s7.mem Ram.CH_TMP0).c0.toNat = Sample.counterDigest round ctr d := by
    rw [m7, m6, hTmp5]
    change tape.b2Table (Goldilocks.ofNat (handle s.mem)).toNat = _
    rw [gl_toNat_ofNat_of_lt hOrd]
    exact dig7
  obtain ⟨f8, s8, hf8, hs8, p8, ⟨sp8, ws8, keep8⟩, r8⟩ :=
    Refill.exec_readTo (d := Sample.counterDigest round ctr d) (sp := sp + 1)
      (by omega) hi (by decide) (by decide) (.inr rfl) reader cRdOut f7 s7 p7
      ⟨by change s7.mem Ram.SP = cell (sp + 1); rw [m7, m6]; exact sp5.trans sp4, hTab7⟩ r7
  have keepAll : MemAgreeOn (persistentS5 (sp + 1)) s.mem s8.mem := fun a ha => by
    rw [keep8 _ (safeReadS5 (by omega) (by omega) (.inr rfl) (.inl ha)), m7, m6,
      keepFeed a ha, keepPrep a ha]
  obtain ⟨f9, s9, hf9, hs9, p9, m9, r9⟩ :=
    Refill.exec_counter (ctr := ctr) cCtr f8 s8 p8 (by dsimp only; rw [keepAll _ (.inr rfl), num]) r8
  have low9 (a : Nat) (ha : a < 42) : s9.mem a = s8.mem a := by
    rw [m9, memWrite_ne (by unfold Ram.CH_OUT_POS; omega), memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega)]
  have slot9 : s9.mem sp = cell ret := by
    rw [low9 _ (by omega), keepAll _ (.inl (.inl (.inl (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)))), save]
  obtain ⟨f10, s10, hf10, hs10, p10, m10, r10⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hsp1 retOrd cPop f9 s9 p9
      ⟨by rw [low9 _ (by decide)]; exact sp8, by rw [slot9]; rfl⟩ r9
  refine ⟨f10, s10, by omega, by omega, p10, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, r10⟩
  · unfold stack; rw [m10, memWrite_same]
  · unfold handle
    rw [m10, memWrite_ne (by decide), low9 _ (by decide),
      keep8 _ (safeReadS5 (by omega) (by omega) (.inr rfl) (.inr rfl)), m7, m6]
    exact hH5
  · rw [m10, memWrite_ne (by decide), m9, memWrite_ne (by decide), memWrite_same]
  · rw [m10, memWrite_ne (by decide), m9, memWrite_same]
  · intro i hi'
    rw [m10, memWrite_ne (by unfold Ram.CH_WORDS Ram.SP; omega),
      m9, memWrite_ne (by unfold Ram.CH_WORDS Ram.CH_OUT_POS; omega),
      memWrite_ne (by unfold Ram.CH_WORDS Ram.CH_SQZ_CTR; omega), ws8 i hi']
  · intro a ha
    have ha' : persistentS5 (sp + 1) a := by
      left
      unfold refillFrameS5 wordFrame Sample.frame at ha ⊢
      omega
    have ne3 : a ≠ Ram.SP ∧ a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.CH_SQZ_CTR := by
      unfold refillFrameS5 wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5
        StdRam.APP_BASE Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN at ha
      unfold Ram.SP Ram.CH_OUT_POS Ram.CH_SQZ_CTR; omega
    rw [m10, memWrite_ne ne3.1, m9, memWrite_ne ne3.2.1, memWrite_ne ne3.2.2, keepAll a ha']

private theorem dom14_hashBytes (bs : ByteArray) :
    Blake2bDomain.v7TranscriptAbsorbBatch.hashBytes bs =
      Blake2b.hashWithInit (blake2bDomainH0 14) bs := rfl

private theorem sqz_counterDigest (r ctr : Nat) (d : Digest64) :
    Blake2bDomain.v7TranscriptSqueezeBatch.hashBytes
      (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r.toUInt64) d) ctr.toUInt64) =
      Sample.counterDigest r ctr d := rfl

private theorem u64_add_one_eq {u : UInt64} (h : u.toNat + 1 < Goldilocks.order) :
    u + 1 = (u.toNat + 1).toUInt64 := by
  have hu : u = u.toNat.toUInt64 := UInt64.ofNat_toNat.symm
  conv_lhs => rw [hu]
  exact BatchWord.counter_inc h

private theorem flush_eq_clean {ch : V7Challenger}
    (abs : ch.absorbDomain = .v7TranscriptAbsorbBatch)
    (sqz : ch.squeezeDomain = .v7TranscriptSqueezeBatch)
    (ppos : 0 < ch.pending.size) (rlt : ch.round.toNat + 1 < Goldilocks.order) :
    ch.flushIfPending = {
      absorbDomain := .v7TranscriptAbsorbBatch
      squeezeDomain := .v7TranscriptSqueezeBatch
      state := Blake2b.hashWithInit (blake2bDomainH0 14)
        ⟨(NextRestart.header (ch.round.toNat + 1) ch ++ ch.pending.data.toList).toArray⟩
      round := (ch.round.toNat + 1).toUInt64
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 } := by
  have hne : ¬ (ch.pending.size == 0) = true := by
    rw [beq_false_of_ne (by omega)]; decide
  rw [V7Challenger.flushIfPending, ite_eq_right hne]
  have hrInc : ch.round + 1 = (ch.round.toNat + 1).toUInt64 := u64_add_one_eq rlt
  have hmsg := NextWord.flush_message (r := ch.round.toNat + 1) ch ch.pending.data.toList rlt
  have hpendEq : (⟨ch.pending.data.toList.toArray⟩ : ByteArray) = ch.pending := by
    cases ch.pending with | mk arr => simp
  rw [hpendEq] at hmsg
  dsimp only
  rw [abs, sqz, hrInc, dom14_hashBytes, ← hmsg]

private theorem digest64Words_size (d : Digest64) : (digest64Words d).size = 8 := by
  simp [digest64Words]

private theorem u64_toNat_toUInt64 (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat

private theorem sampleU64_cleanEmpty_eq (ch : V7Challenger)
    (sqzD : ch.squeezeDomain = .v7TranscriptSqueezeBatch)
    (emp : ch.pending = ByteArray.empty) (hpos8 : ch.outPos = 8)
    (wle : ch.outWords.size ≤ 8) (cap : ch.squeezeCtr.toNat + 1 < Goldilocks.order) :
    ch.sampleU64 =
      ({ ch with
          squeezeCtr := (ch.squeezeCtr.toNat + 1).toUInt64
          outWords := digest64Words (Sample.counterDigest ch.round.toNat ch.squeezeCtr.toNat ch.state)
          outPos := 1 },
       (digest64Words (Sample.counterDigest ch.round.toNat ch.squeezeCtr.toNat ch.state)).getD 0 0) := by
  have hFl : ch.flushIfPending = ch := by simp [V7Challenger.flushIfPending, emp]
  have hnout : ¬ ch.outPos < ch.outWords.size := by omega
  rw [V7Challenger.sampleU64, hFl, dite_eq_right hnout, V7Challenger.squeezeBlock, hFl]
  dsimp only
  have hCtr : ch.squeezeCtr + 1 = (ch.squeezeCtr.toNat + 1).toUInt64 := u64_add_one_eq cap
  have hDig : ch.squeezeDomain.hashBytes
      (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr) =
      Sample.counterDigest ch.round.toNat ch.squeezeCtr.toNat ch.state := by
    rw [sqzD]
    conv_lhs => rw [← u64_toNat_toUInt64 ch.round, ← u64_toNat_toUInt64 ch.squeezeCtr]
    exact sqz_counterDigest ch.round.toNat ch.squeezeCtr.toNat ch.state
  rw [hCtr, hDig]

private theorem sampleU64_eq_of_flush_clean (ch : V7Challenger) (d : Digest64) (r : Nat)
    (hFl : ch.flushIfPending = {
      absorbDomain := .v7TranscriptAbsorbBatch
      squeezeDomain := .v7TranscriptSqueezeBatch
      state := d
      round := r.toUInt64
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 }) :
    ch.sampleU64 =
      ({ absorbDomain := .v7TranscriptAbsorbBatch
         squeezeDomain := .v7TranscriptSqueezeBatch
         state := d
         round := r.toUInt64
         pending := ByteArray.empty
         squeezeCtr := 1
         outWords := digest64Words (Sample.counterDigest r 0 d)
         outPos := 1 },
       (digest64Words (Sample.counterDigest r 0 d)).getD 0 0) := by
  rw [V7Challenger.sampleU64, hFl]
  let c0 : V7Challenger :=
    { absorbDomain := .v7TranscriptAbsorbBatch
      squeezeDomain := .v7TranscriptSqueezeBatch
      state := d
      round := r.toUInt64
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 }
  change (let (c', words) := c0.squeezeBlock; ({ c' with outPos := 1 }, words.getD 0 0)) = _
  rw [V7Challenger.squeezeBlock]
  rfl

private structure SampleCode (prog : Array VmInstr) : Prop where
  sub : Hop3B2SubsCode prog b2
  reader : CodeAt prog 21561 Sample.readState
  flush : CodeAt prog 24411 Sample.flush
  squeeze : CodeAt prog 24468 Sample.squeeze
  raw : CodeAt prog 24586 Sample.sampleU64

private theorem wordStep_buffered {ch next : V7Challenger} {w : UInt64}
    (sc : SampleCode prog) (lo : 10 ≤ sp) (hi : sp + 7 < 42) (retOrd : ret < Goldilocks.order)
    (draw : ch.sampleU64 = (next, w))
    (emp : ch.pending = ByteArray.empty) (rlt : ch.round.toNat < Goldilocks.order)
    (clt : ch.squeezeCtr.toNat < Goldilocks.order) (hlt : ch.outPos < 8)
    (wsz : ch.outWords.size = 8) :
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        ch.absorbDomain = .v7TranscriptAbsorbBatch ∧ ch.squeezeDomain = .v7TranscriptSqueezeBatch ∧
        s.mem Ram.CH_ABS_DOM = cell 14 ∧ s.mem Ram.CH_SQZ_DOM = cell 15 ∧
        s.mem Ram.CH_PEND_LEN = cell 0 ∧ tape.b2Table (s.mem Ram.CH_STATE_H).c0.toNat = ch.state ∧
        s.mem Ram.CH_DIRTY = cell 0 ∧ s.mem Ram.CH_ROUND_ID = cell ch.round.toNat ∧
        s.mem Ram.CH_SQZ_CTR = cell ch.squeezeCtr.toNat ∧ s.mem Ram.CH_OUT_POS = cell ch.outPos ∧
        ∀ i < 8, s.mem (Ram.CH_WORDS + i) = u64AsWordCell (ch.outWords.getD i 0))
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell w ∧ V7ChInv tape u.mem next ∧
        next.squeezeCtr.toNat ≤ ch.squeezeCtr.toNat + 1 ∧ handle u.mem ≤ handle s.mem + 52 ∧
        MemAgreeOn (wordFrame sp) s.mem u.mem) := by
  have hFl : ch.flushIfPending = ch := by simp [V7Challenger.flushIfPending, emp]
  have hin : ch.outPos < ch.outWords.size := by rw [wsz]; exact hlt
  have hdraw' : next = { ch with outPos := ch.outPos + 1 } ∧ w = ch.outWords.getD ch.outPos 0 := by
    rw [V7Challenger.sampleU64, hFl, dite_eq_left hin] at draw
    obtain ⟨h1, h2⟩ := Prod.mk.inj draw
    exact ⟨h1.symm, by simp [← h2, Array.getD, hin]⟩
  obtain ⟨rfl, rfl⟩ := hdraw'
  intro fuel s hp ⟨ra, ss, absD, sqzD, mAbs, mSqz, mPend, mSt, dirty0, rndM, ctrM, posM, hw⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨m1, r01⟩, r1⟩ :=
    Sample.exec_word_prefix (ret := ret) (pos := ch.outPos) lo (by omega) hlt.le sc.raw
      fuel s hp ⟨ra, ss, posM⟩ run
  rw [ite_eq_right (Nat.ne_of_lt hlt)] at p1 r01
  change s1.mem = Sample.pushed s.mem sp ret at m1
  obtain ⟨f2, s2, hf2, hs2, p2, m2, r2⟩ :=
    Sample.exec_takeWord (w := ch.outWords.getD ch.outPos 0) lo (by omega) retOrd hlt sc.raw
      f1 s1 p1 ⟨r01,
        by rw [m1, Sample.push_preserved lo (by omega) (.inr (by unfold Ram.CH_WORDS; omega)), hw _ hlt],
        by rw [m1]; exact Sample.push_sp lo,
        by rw [m1, Sample.pushed, memWrite_same]⟩ r1
  have same (a : Nat) (h1 : a ≠ Ram.SP) (h2 : a ≠ Ram.CH_OUT_POS) (h3 : a ≠ Ram.RET0) :
      s2.mem a = Sample.pushed s.mem sp ret a := by
    rw [m2, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3, m1]
  refine ⟨f2, s2, by omega, by omega, p2, ⟨?_, ?_, ?_, Nat.le_succ _, ?_, ?_⟩, r2⟩
  · unfold stack; rw [m2, memWrite_same]
  · rw [m2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · refine ⟨absD, sqzD,
      by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), mAbs],
      by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), mSqz],
      by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), mPend],
      by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), mSt],
      .inl ⟨emp, rlt, clt, by dsimp only; omega, by dsimp only; exact Nat.le_of_eq wsz,
        by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), dirty0],
        by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), rndM],
        by rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inr (by decide)), ctrM],
        by rw [m2, memWrite_ne (by decide), memWrite_same],
        fun _ => ⟨wsz, fun i hi' => by
          rw [same _ (by unfold Ram.CH_WORDS Ram.SP; omega)
            (by unfold Ram.CH_WORDS Ram.CH_OUT_POS; omega)
            (by unfold Ram.CH_WORDS Ram.RET0; omega),
            Sample.push_preserved lo (by omega) (.inr (by unfold Ram.CH_WORDS; omega)), hw i hi']⟩⟩⟩
  · unfold handle
    rw [same _ (by decide) (by decide) (by decide), Sample.push_preserved lo (by omega) (.inl (by decide))]
    omega
  · intro a ha
    have ne3 : a ≠ Ram.SP ∧ a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.RET0 := by
      unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at ha
      unfold Ram.SP Ram.CH_OUT_POS Ram.RET0; omega
    rw [same a ne3.1 ne3.2.1 ne3.2.2, push_wordFrame (by omega) a ha]

private theorem wordStep_cleanEmpty {ch next : V7Challenger} {w : UInt64}
    (sc : SampleCode prog) (lo : 10 ≤ sp) (hi : sp + 7 < 42) (retOrd : ret < Goldilocks.order)
    (cap : ch.squeezeCtr.toNat + 1 < Goldilocks.order) (draw : ch.sampleU64 = (next, w))
    (emp : ch.pending = ByteArray.empty) (rlt : ch.round.toNat < Goldilocks.order)
    (clt : ch.squeezeCtr.toNat < Goldilocks.order) (hpos8 : ch.outPos = 8)
    (wle : ch.outWords.size ≤ 8) (sqzD : ch.squeezeDomain = .v7TranscriptSqueezeBatch) :
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        ch.absorbDomain = .v7TranscriptAbsorbBatch ∧
        s.mem Ram.CH_ABS_DOM = cell 14 ∧ s.mem Ram.CH_SQZ_DOM = cell 15 ∧
        s.mem Ram.CH_PEND_LEN = cell 0 ∧ tape.b2Table (s.mem Ram.CH_STATE_H).c0.toNat = ch.state ∧
        s.mem Ram.CH_DIRTY = cell 0 ∧ s.mem Ram.CH_ROUND_ID = cell ch.round.toNat ∧
        s.mem Ram.CH_SQZ_CTR = cell ch.squeezeCtr.toNat ∧ s.mem Ram.CH_OUT_POS = cell 8 ∧
        8 * (handle s.mem + 52) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell w ∧ V7ChInv tape u.mem next ∧
        next.squeezeCtr.toNat ≤ ch.squeezeCtr.toNat + 1 ∧ handle u.mem ≤ handle s.mem + 52 ∧
        MemAgreeOn (wordFrame sp) s.mem u.mem) := by
  have hdraw_eq := sampleU64_cleanEmpty_eq ch sqzD emp hpos8 wle cap
  rw [hdraw_eq] at draw
  obtain ⟨h1, h2⟩ := Prod.mk.inj draw
  subst h1; subst h2
  have hCtrInc : ((ch.squeezeCtr.toNat + 1).toUInt64).toNat = ch.squeezeCtr.toNat + 1 :=
    BatchWord.counter_nat cap
  intro fuel s hp ⟨ra, ss, absD, mAbs, mSqz, mPend, mSt, dirty0, rndM, ctrM, posM, budget⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨m1, ra1⟩, r1⟩ :=
    Sample.exec_word_prefix (ret := ret) (pos := 8) lo (by omega) (by decide) sc.raw
      fuel s hp ⟨ra, ss, posM⟩ run
  rw [ite_eq_left rfl] at p1 ra1
  change s1.mem = Sample.pushed s.mem sp ret at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨ra2, m2⟩, r2⟩ :=
    Sample.exec_push_call (sp := sp + 1) (ret := 24609) (by omega) (by omega) (by decide)
      (codeAt_append_left sc.squeeze) f1 s1 p1 ⟨ra1, by rw [m1]; exact Sample.push_sp lo⟩ r1
  have hH2 : handle s2.mem = handle s.mem := by
    unfold handle
    rw [m2, Sample.push_preserved (by omega) (by omega) (.inl (by decide)),
      m1, Sample.push_preserved lo (by omega) (.inl (by decide))]
  obtain ⟨f3, s3, hf3, hs3, p3, ⟨sp3, hH3, keep3⟩, r3⟩ :=
    exec_idle_s5 (sp := sp + 2) (by omega) (by omega) sc.flush f2 s2 p2
      ⟨ra2, by rw [m2]; exact Sample.push_sp (by omega),
       by rw [m2, Sample.push_preserved (by omega) (by omega) (.inr (by decide)),
            m1, Sample.push_preserved lo (by omega) (.inr (by decide)), dirty0]⟩ r2
  have hslot3 : s3.mem (sp + 1) = cell 24609 := by
    rw [keep3 _ (.inr (.inl (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega, .inl (Nat.lt_succ_self _)⟩))),
      m2, Sample.pushed, memWrite_same]
  have hch3 (a : Nat) (h1 : 46 ≤ a) (h2 : a ≤ 99) : s3.mem a = s.mem a := by
    rw [keep3 a (.inl ⟨h1, h2⟩), m2, Sample.push_preserved (by omega) (by omega) (.inr (by omega)),
      m1, Sample.push_preserved lo (by omega) (.inr (by omega))]
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨sp4, hH4, ctr4, pos4, ws4, keep4⟩, r4⟩ :=
    exec_blockBody_s5 (sp := sp + 1) (ret := 24609) (round := ch.round.toNat)
      (ctr := ch.squeezeCtr.toNat) (d := ch.state) (by omega) (by omega) (by decide) rlt clt
      sc.reader sc.sub.cFeed5 (codeAt_append_right sc.squeeze) f3 s3 p3
      ⟨sp3, hslot3, by rw [hch3 _ (by decide) (by decide), rndM],
       by rw [hch3 _ (by decide) (by decide), ctrM],
       by rw [hch3 _ (by decide) (by decide), mSqz],
       by rw [hch3 _ (by decide) (by decide), mSt],
       by rw [hH3, hH2]; omega⟩ r3
  have loadPos : CodeAt prog 24609 (Sample.read Ram.CH_OUT_POS) :=
    codeAt_append_left (codeAt_append_right (codeAt_append_right (codeAt_append_right sc.raw)))
  obtain ⟨f5, s5, hf5, hs5, p5, ⟨m5, r05, _⟩, r5⟩ :=
    Sample.exec_read (by decide) loadPos f4 s4 p4 trivial r4
  have hslot5 : s5.mem sp = cell ret := by
    rw [m5, keep4 _ (.inl (.inl (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩))),
      keep3 _ (.inr (.inl (.inl ⟨lo, .inl (by omega)⟩))), m2,
      Sample.push_same (by omega) (by unfold Ram.SP; omega), m1, Sample.pushed, memWrite_same]
  obtain ⟨f6, s6, hf6, hs6, p6, m6, r6⟩ :=
    Sample.exec_takeWord (w := (digest64Words (Sample.counterDigest ch.round.toNat ch.squeezeCtr.toNat ch.state)).getD 0 0)
      (pos := 0) lo (by omega) retOrd (by decide) sc.raw
      f5 s5 p5 ⟨by rw [r05, pos4]; rfl, by rw [m5]; exact ws4 0 (by decide), by rw [m5]; exact sp4, hslot5⟩ r5
  have keepRefill (a : Nat) (ha : (76 ≤ a ∧ a ≤ 79) ∨ a = 82 ∨ a = 95) : s6.mem a = s.mem a := by
    rw [m6, memWrite_ne (by unfold Ram.SP; omega), memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      memWrite_ne (by unfold Ram.RET0; omega), m5]
    have hr : refillFrameS5 (sp + 1) a := by
      unfold refillFrameS5 Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN; omega
    rw [keep4 a hr, hch3 a (by omega) (by omega)]
  refine ⟨f6, s6, by omega, by omega, p6, ⟨?_, ?_, ?_, by dsimp only; rw [hCtrInc], ?_, ?_⟩, r6⟩
  · unfold stack; rw [m6, memWrite_same]
  · rw [m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · refine ⟨absD, sqzD,
      (keepRefill _ (by decide)).trans mAbs,
      (keepRefill _ (by decide)).trans mSqz,
      (keepRefill _ (by decide)).trans mPend,
      by rw [keepRefill _ (by decide), mSt],
      .inl ⟨emp, rlt, by dsimp only; rw [hCtrInc]; exact cap, by dsimp only; decide,
        by dsimp only; rw [digest64Words_size],
        (keepRefill _ (by decide)).trans dirty0,
        (keepRefill _ (by decide)).trans rndM,
        by dsimp only; rw [m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
          m5, hCtrInc, ctr4],
        by rw [m6, memWrite_ne (by decide), memWrite_same],
        fun _ => ⟨digest64Words_size _, fun i hi' => by
          rw [m6, memWrite_ne (by unfold Ram.CH_WORDS Ram.SP; omega),
            memWrite_ne (by unfold Ram.CH_WORDS Ram.CH_OUT_POS; omega),
            memWrite_ne (by unfold Ram.CH_WORDS Ram.RET0; omega), m5, ws4 i hi']⟩⟩⟩
  · unfold handle
    rw [m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), m5]
    unfold handle at hH4 hH3 hH2; omega
  · intro a ha
    have ne3 : a ≠ Ram.SP ∧ a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.RET0 := by
      unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at ha
      unfold Ram.SP Ram.CH_OUT_POS Ram.RET0; omega
    rw [m6, memWrite_ne ne3.1, memWrite_ne ne3.2.1, memWrite_ne ne3.2.2, m5,
      keep4 a (.inl (wordFrame_mono ha)), keep3 a (.inr (wordFrame_mono (wordFrame_mono ha))),
      m2, push_wordFrame (by omega) a (wordFrame_mono ha), m1, push_wordFrame (by omega) a ha]

private theorem wordStep_dirty {ch next : V7Challenger} {w : UInt64}
    (sc : SampleCode prog) (lo : 10 ≤ sp) (hi : sp + 7 < 42) (retOrd : ret < Goldilocks.order)
    (draw : ch.sampleU64 = (next, w))
    (absD : ch.absorbDomain = .v7TranscriptAbsorbBatch)
    (sqzD : ch.squeezeDomain = .v7TranscriptSqueezeBatch)
    (ppos : 0 < ch.pending.size) (rlt : ch.round.toNat + 1 < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        s.mem Ram.CH_ABS_DOM = cell 14 ∧ s.mem Ram.CH_SQZ_DOM = cell 15 ∧
        s.mem Ram.CH_PEND_LEN = cell 0 ∧ s.mem Ram.CH_DIRTY = cell 1 ∧
        s.mem Ram.CH_ROUND_ID = cell (ch.round.toNat + 1) ∧ s.mem Ram.CH_OUT_POS = cell 8 ∧
        B2StreamInv tape s.mem 14 (NextRestart.header (ch.round.toNat + 1) ch ++ ch.pending.data.toList) ∧
        8 * (handle s.mem + 52) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell w ∧ V7ChInv tape u.mem next ∧
        next.squeezeCtr.toNat ≤ ch.squeezeCtr.toNat + 1 ∧ handle u.mem ≤ handle s.mem + 52 ∧
        MemAgreeOn (wordFrame sp) s.mem u.mem) := by
  have hFl := flush_eq_clean absD sqzD ppos rlt
  have hrNat' : ((ch.round.toNat + 1).toUInt64).toNat = ch.round.toNat + 1 := BatchWord.counter_nat rlt
  have hdraw_eq := sampleU64_eq_of_flush_clean ch _ (ch.round.toNat + 1) hFl
  rw [hdraw_eq] at draw
  obtain ⟨h1, h2⟩ := Prod.mk.inj draw
  subst h1; subst h2
  set dAbs := Blake2b.hashWithInit (blake2bDomainH0 14)
    ⟨(NextRestart.header (ch.round.toNat + 1) ch ++ ch.pending.data.toList).toArray⟩
  set dSq := Sample.counterDigest (ch.round.toNat + 1) 0 dAbs
  intro fuel s hp ⟨ra, ss, mAbs, mSqz, mPend, dirty1, rndM, posM, streamM, budget⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨m1, ra1⟩, r1⟩ :=
    Sample.exec_word_prefix (ret := ret) (pos := 8) lo (by omega) (by decide) sc.raw
      fuel s hp ⟨ra, ss, posM⟩ run
  rw [ite_eq_left rfl] at p1 ra1
  change s1.mem = Sample.pushed s.mem sp ret at m1
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨ra2, m2⟩, r2⟩ :=
    Sample.exec_push_call (sp := sp + 1) (ret := 24609) (by omega) (by omega) (by decide)
      (codeAt_append_left sc.squeeze) f1 s1 p1 ⟨ra1, by rw [m1]; exact Sample.push_sp lo⟩ r1
  have hH2 : handle s2.mem = handle s.mem := by
    unfold handle
    rw [m2, Sample.push_preserved (by omega) (by omega) (.inl (by decide)),
      m1, Sample.push_preserved lo (by omega) (.inl (by decide))]
  have stream2 : B2StreamInv tape s2.mem 14
      (NextRestart.header (ch.round.toNat + 1) ch ++ ch.pending.data.toList) := by
    apply b2StreamInv_congr_blk _ streamM
    intro a ha
    dsimp only [Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_WORD_IDX,
      Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL, Ram.BLK_TMP,
      Ram.BLK_W] at ha
    rw [m2, Sample.push_preserved (by omega) (by omega) (.inr (by omega)),
      m1, Sample.push_preserved lo (by omega) (.inr (by omega))]
  obtain ⟨f3, s3, hf3, hs3, p3, ⟨sp3, hH3, dig3, dirty3, ctr3, _, keep3⟩, r3⟩ :=
    exec_flush_s5 (sp := sp + 2) (ret := 24483)
      (bs := NextRestart.header (ch.round.toNat + 1) ch ++ ch.pending.data.toList)
      (by omega) (by omega) (by decide) sc.sub sc.flush f2 s2 p2
      ⟨ra2, by rw [m2]; exact Sample.push_sp (by omega),
       by rw [m2, Sample.push_preserved (by omega) (by omega) (.inr (by decide)),
            m1, Sample.push_preserved lo (by omega) (.inr (by decide)), dirty1],
       stream2, by rw [hH2]; omega⟩ r2
  have hslot3 : s3.mem (sp + 1) = cell 24609 := by
    rw [keep3 _ (.inl (.inl (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega, .inl (Nat.lt_succ_self _)⟩))),
      m2, Sample.pushed, memWrite_same]
  have hRnd3 : s3.mem Ram.CH_ROUND_ID = cell (ch.round.toNat + 1) := by
    rw [keep3 _ (.inr (.inr (.inr (.inl rfl)))),
      m2, Sample.push_preserved (by omega) (by omega) (.inr (by decide)),
      m1, Sample.push_preserved lo (by omega) (.inr (by decide)), rndM]
  have hSqz3 : s3.mem Ram.CH_SQZ_DOM = cell 15 := by
    rw [keep3 _ (.inr (.inr (.inl rfl))),
      m2, Sample.push_preserved (by omega) (by omega) (.inr (by decide)),
      m1, Sample.push_preserved lo (by omega) (.inr (by decide)), mSqz]
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨sp4, hH4, ctr4, pos4, ws4, keep4⟩, r4⟩ :=
    exec_blockBody_s5 (sp := sp + 1) (ret := 24609) (round := ch.round.toNat + 1)
      (ctr := 0) (d := dAbs) (by omega) (by omega) (by decide) rlt (by decide)
      sc.reader sc.sub.cFeed5 (codeAt_append_right sc.squeeze) f3 s3 p3
      ⟨sp3, hslot3, hRnd3, ctr3, hSqz3, dig3, by unfold handle at hH3 hH2 budget ⊢; omega⟩ r3
  have loadPos : CodeAt prog 24609 (Sample.read Ram.CH_OUT_POS) :=
    codeAt_append_left (codeAt_append_right (codeAt_append_right (codeAt_append_right sc.raw)))
  obtain ⟨f5, s5, hf5, hs5, p5, ⟨m5, r05, _⟩, r5⟩ :=
    Sample.exec_read (by decide) loadPos f4 s4 p4 trivial r4
  have hslot5 : s5.mem sp = cell ret := by
    rw [m5, keep4 _ (.inl (.inl (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩))),
      keep3 _ (.inl (.inl (.inl ⟨lo, .inl (by omega)⟩))), m2,
      Sample.push_same (by omega) (by unfold Ram.SP; omega), m1, Sample.pushed, memWrite_same]
  obtain ⟨f6, s6, hf6, hs6, p6, m6, r6⟩ :=
    Sample.exec_takeWord (w := (digest64Words dSq).getD 0 0) (pos := 0) lo (by omega) retOrd (by decide) sc.raw
      f5 s5 p5 ⟨by rw [r05, pos4]; rfl, by rw [m5]; exact ws4 0 (by decide), by rw [m5]; exact sp4, hslot5⟩ r5
  have keepS3 (a : Nat) (ha : (76 ≤ a ∧ a ≤ 79) ∨ a = 82 ∨ a = 95) : s6.mem a = s3.mem a := by
    rw [m6, memWrite_ne (by unfold Ram.SP; omega), memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      memWrite_ne (by unfold Ram.RET0; omega), m5]
    exact keep4 a (by unfold refillFrameS5 Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN; omega)
  refine ⟨f6, s6, by omega, by omega, p6, ⟨?_, ?_, ?_, by change 1 ≤ _ + 1; omega, ?_, ?_⟩, r6⟩
  · unfold stack; rw [m6, memWrite_same]
  · rw [m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  · refine ⟨rfl, rfl,
      by rw [keepS3 _ (by decide), keep3 _ (.inr (.inl rfl)),
        m2, Sample.push_preserved (by omega) (by omega) (.inr (by decide)),
        m1, Sample.push_preserved lo (by omega) (.inr (by decide)), mAbs],
      by rw [keepS3 _ (by decide), hSqz3],
      by rw [keepS3 _ (by decide), keep3 _ (.inr (.inr (.inr (.inr rfl)))),
        m2, Sample.push_preserved (by omega) (by omega) (.inr (by decide)),
        m1, Sample.push_preserved lo (by omega) (.inr (by decide)), mPend],
      by rw [keepS3 _ (by decide), dig3],
      .inl ⟨rfl, by rw [hrNat']; exact rlt, by dsimp only; decide, by dsimp only; decide,
        by dsimp only; rw [digest64Words_size],
        by rw [keepS3 _ (by decide), dirty3],
        by rw [keepS3 _ (by decide), hrNat', hRnd3],
        by rw [m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), m5, ctr4]; rfl,
        by rw [m6, memWrite_ne (by decide), memWrite_same],
        fun _ => ⟨digest64Words_size _, fun i hi' => by
          rw [m6, memWrite_ne (by unfold Ram.CH_WORDS Ram.SP; omega),
            memWrite_ne (by unfold Ram.CH_WORDS Ram.CH_OUT_POS; omega),
            memWrite_ne (by unfold Ram.CH_WORDS Ram.RET0; omega), m5, ws4 i hi']⟩⟩⟩
  · unfold handle
    rw [m6, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), m5]
    unfold handle at hH4 hH3 hH2; omega
  · intro a ha
    have ne3 : a ≠ Ram.SP ∧ a ≠ Ram.CH_OUT_POS ∧ a ≠ Ram.RET0 := by
      unfold wordFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 Ram.STD_S5 StdRam.APP_BASE at ha
      unfold Ram.SP Ram.CH_OUT_POS Ram.RET0; omega
    rw [m6, memWrite_ne ne3.1, memWrite_ne ne3.2.1, memWrite_ne ne3.2.2, m5,
      keep4 a (.inl (wordFrame_mono ha)), keep3 a (.inl (wordFrame_mono (wordFrame_mono ha))),
      m2, push_wordFrame (by omega) a (wordFrame_mono ha), m1, push_wordFrame (by omega) a ha]

/-- Concrete `SampleBits.WordStep` for the unified `V7ChInv` invariant directly from
`ProductionRom.checkSample prog = true`, covering clean buffered, clean empty, and dirty states. -/
theorem wordStepS5 (ok : ProductionRom.checkSample prog = true) :
    SampleBits.WordStep prog pubIo hop3Cdhz25ProdConfig.memSize tape (V7ChInv tape) := by
  simp only [ProductionRom.checkSample, ProductionRom.checkMessages, ProductionRom.checkObserve,
    Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨baseOk, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, reader⟩, flushCode⟩, sqCode⟩, rawCode⟩, _⟩, _⟩ := ok
  obtain ⟨_, _, _, _, _, sub, _⟩ := ProductionRom.checked baseOk
  let sc : SampleCode prog := ⟨sub, reader, flushCode, sqCode, rawCode⟩
  intro sp ret ch next w lo hi retOrd cap draw fuel s hp ⟨ra, ss, inv, budget⟩ run
  rcases inv.mode with
    ⟨emp, rlt, clt, ple, wle, dirty0, rndM, ctrM, posM, wordsM⟩ |
    ⟨ppos, rlt, pos8, wemp, dirty1, rndM, ctrM, posM, streamM⟩
  · by_cases hlt : ch.outPos < 8
    · obtain ⟨wsz, hw⟩ := wordsM hlt
      exact wordStep_buffered sc lo hi retOrd draw emp rlt clt hlt wsz fuel s hp
        ⟨ra, ss, inv.absorbDom, inv.squeezeDom, inv.memAbsDom, inv.memSqzDom, inv.memPendLen,
         inv.memState, dirty0, rndM, ctrM, posM, hw⟩ run
    · have hpos8 : ch.outPos = 8 := by omega
      exact wordStep_cleanEmpty sc lo hi retOrd cap draw emp rlt clt hpos8 wle inv.squeezeDom
        fuel s hp ⟨ra, ss, inv.absorbDom, inv.memAbsDom, inv.memSqzDom, inv.memPendLen,
          inv.memState, dirty0, rndM, ctrM, by rw [← hpos8]; exact posM, budget⟩ run
  · exact wordStep_dirty sc lo hi retOrd draw inv.absorbDom inv.squeezeDom ppos rlt
      fuel s hp ⟨ra, ss, inv.memAbsDom, inv.memSqzDom, inv.memPendLen, dirty1, rndM, posM,
        streamM, budget⟩ run

/-- Concrete `Sample.WordStep` for `V7ChInv`, ready for `Sample.exec_ext` on clean or dirty states. -/
theorem wordStep (ok : ProductionRom.checkSample prog = true) :
    Sample.WordStep prog pubIo hop3Cdhz25ProdConfig.memSize tape (V7ChInv tape) :=
  SampleBits.WordStep.toSampleWordStep (wordStepS5 ok)

/-- Certified `sub_ch_sample_bits` on the concrete checked production ROM for any `V7ChInv` state
(`1 ≤ bits ≤ 32`). -/
theorem exec_sampleBits {res : UInt64}
    (ok : ProductionRom.checkSampleBits prog = true)
    (lo : 10 ≤ sp) (hi : sp + 8 < 42) (retOrd : ret < Goldilocks.order)
    (h1 : 1 ≤ bits) (h32 : bits ≤ 32)
    (cap : c.squeezeCtr.toNat + 1 < Goldilocks.order)
    (hsamp : c.sampleBits bits = (next, res)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 24753 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧
        s.mem Ram.ARG0 = cell bits ∧ V7ChInv tape s.mem c ∧
        8 * (handle s.mem + 52) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = cell res.toNat ∧
        res.toNat < 2 ^ bits ∧ V7ChInv tape u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat + 1 ∧
        handle u.mem ≤ handle s.mem + 52 ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  obtain ⟨okS, hbits⟩ := Bool.and_eq_true_iff.mp ok
  exact SampleBits.exec_sampleBits wordStable (wordStepS5 okS) lo hi retOrd h1 h32
    (checkAt_iff.mp hbits) cap hsamp

/-- Certified `sub_ch_sample_ext5` on the concrete checked production ROM for any `V7ChInv` state
(clean or dirty, arbitrary round). -/
theorem exec_sampleExt {x : GoldilocksExt5}
    (ok : ProductionRom.checkSample prog = true)
    (lo : 10 ≤ sp) (hi : sp + 9 < 42) (retOrd : ret < Goldilocks.order)
    (cap : c.squeezeCtr.toNat + 320 < Goldilocks.order)
    (hsamp : c.sampleExt5Aux 64 = (next, some x)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 24678 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ V7ChInv tape s.mem c ∧
        8 * (handle s.mem + 16640) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = x ∧ V7ChInv tape u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat + 320 ∧
        handle u.mem ≤ handle s.mem + 16640 ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  have ok' := ok
  simp only [ProductionRom.checkSample, Bool.and_eq_true, checkAt_iff] at ok'
  obtain ⟨⟨_, baseCode⟩, extCode⟩ := ok'
  exact Sample.exec_ext (n := 64) wordStable (wordStep ok) lo hi retOrd baseCode extCode cap hsamp

end V7Ch

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SampleBits.code_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SampleBits.code_lengths

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SampleBits.exec_sampleBits_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SampleBits.exec_sampleBits_zero

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SampleBits.exec_sampleBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SampleBits.exec_sampleBits

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SampleBits.v7SampleBits_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SampleBits.v7SampleBits_cases

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.V7Ch.wordStepS5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V7Ch.wordStepS5

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.V7Ch.exec_sampleBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V7Ch.exec_sampleBits

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.V7Ch.exec_sampleExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V7Ch.exec_sampleExt

end Cryptix.CertiWHIR.Exec.Hop3Rom
