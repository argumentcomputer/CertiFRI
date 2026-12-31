import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag

/-! # Pinned Hop 3 ROM through Phase 3 initialization

Check an untrusted array of instructions against the committed production
configuration and the exact code consumed by the Phase 2 and seed proofs.
Instruction positions are fixed for the pinned program. The checker compares
full instructions, including operands and immediate values. Its result
refers to this same array without any assumption of digest injectivity.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.TraceExtract (progWellFormed)

/-- The first instruction of Phase 2 is 41 slots before `p2_sh_loop`. -/
def start : Nat := 4841
def initPc : Nat := 24041

def b2 : Hop3B2SubPcs where
  feed5Pc := 21313
  feed8Pc := 21461
  zeroPc := 21787
  initPc := 21820
  flushPc := 21855
  pushBytePc := 21966
  pushU32WPc := 22070
  pushValPc := 22293
  pushU32Pc := 22306
  pushDigPc := 23121
  finPc := 23208
  ltBoolPc := 17823
  failPc := 24868

def addresses : Hop3Phase2SubPcs where
  failPc := b2.failPc
  assertU32LtPc := 20926
  log2Pow2Pc := 17844
  readDig16Pc := 17748
  b2 := b2

def checkAt (prog : Array VmInstr) (pc : Nat) (code : List VmInstr) : Bool :=
  let expected := code.toArray
  (List.range expected.size).all fun i => decide (prog[pc + i]? = expected[i]?)

theorem checkAt_iff {prog : Array VmInstr} {pc : Nat} {code : List VmInstr} :
    checkAt prog pc code = true ↔ CodeAt prog pc code := by
  simp only [checkAt, List.all_eq_true, List.mem_range, List.size_toArray,
    List.getElem?_toArray, decide_eq_true_eq]
  constructor
  · intro ok i hi
    simpa [hi] using ok i hi
  · intro placed i hi
    simpa [hi] using placed i hi

def checkCalls (prog : Array VmInstr) : Bool :=
  checkAt prog b2.feed5Pc emitSubB2Feed5Pairs &&
  checkAt prog b2.feed8Pc (emitSubB2Feed8Pairs b2.feed5Pc) &&
  checkAt prog b2.zeroPc emitSubB2ZeroBlk &&
  checkAt prog b2.initPc (emitSubB2Init b2.zeroPc) &&
  checkAt prog b2.flushPc (emitSubB2FlushBlock b2.flushPc b2.feed8Pc b2.zeroPc) &&
  checkAt prog b2.pushBytePc (emitSubB2PushByte b2.pushBytePc b2.flushPc) &&
  checkAt prog b2.pushU32WPc (emitSubB2PushU32Word b2.pushU32WPc b2.flushPc b2.pushBytePc) &&
  checkAt prog b2.pushValPc (emitSubB2PushVal b2.pushU32WPc) &&
  checkAt prog b2.pushU32Pc (emitSubB2PushU32Le b2.pushU32Pc b2.pushBytePc) &&
  checkAt prog b2.pushDigPc (emitSubB2PushDigestLimbs b2.pushDigPc b2.pushU32WPc) &&
  checkAt prog b2.finPc (emitSubB2Finalize b2.finPc b2.flushPc) &&
  checkAt prog b2.ltBoolPc (emitSubH3U32LtBool b2.ltBoolPc) &&
  checkAt prog initPc (emitSubChInitFromBytes initPc b2)

def mainCode : List VmInstr :=
  emitPhase2Claims start addresses ++ emitPhase3Seed initPc

def checkBlocks (prog : Array VmInstr) : Bool :=
  checkAt prog addresses.failPc [insMoviNat 0, { op := opHaltAccept }] &&
  checkAt prog addresses.assertU32LtPc (emitSubAssertU32Lt addresses.failPc) &&
  checkAt prog addresses.log2Pow2Pc
    (emitSubH3Log2Pow2 addresses.log2Pow2Pc addresses.failPc) &&
  checkAt prog addresses.readDig16Pc
    (emitSubH3ReadDigest16 addresses.readDig16Pc addresses.failPc) &&
  checkAt prog start mainCode

/-- Check the field and byte representation in addition to the pinned
length and digest. Encoding alone reduces instruction operands modulo 256. -/
def check (prog : Array VmInstr) : Bool :=
  decide (prog.size = hop3Cdhz25ProdConfig.romLen) &&
  prog.all (fun x => decide (x.op < 256 ∧ x.a0 < 256 ∧ x.a1 < 256 ∧ x.a2 < 256)) &&
  checkBlocks prog && checkCalls prog &&
  decide (progRomDigest64 prog = hop3Cdhz25ProdConfig.progRomDigest64)

theorem failTrap {prog : Array VmInstr} (ok : checkBlocks prog = true) :
    FailTrap prog addresses.failPc := by
  simp only [checkBlocks, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨⟨trap, _⟩, _⟩, _⟩, _⟩ := ok
  refine ⟨?_, ?_, by decide⟩
  · simpa using trap 0 (by decide)
  · exact trap 1 (by decide)

theorem blocks {prog : Array VmInstr} (ok : checkBlocks prog = true)
    (sub : Hop3B2SubsCode prog b2) :
    Hop3Phase2SubsCode prog addresses ∧ CodeAt prog start mainCode := by
  simp only [checkBlocks, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨⟨trap, lt⟩, lg⟩, rd⟩, main⟩ := ok
  refine ⟨⟨⟨?_, ?_, by decide⟩, by decide, by decide, by decide,
    lt, lg, rd, sub⟩, main⟩
  · simpa using trap 0 (by decide)
  · exact trap 1 (by decide)

theorem calls {prog : Array VmInstr} (ok : checkCalls prog = true)
    (trap : FailTrap prog addresses.failPc) :
    Hop3B2SubsCode prog b2 ∧ CodeAt prog initPc (emitSubChInitFromBytes initPc b2) := by
  simp only [checkCalls, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨feed5, feed8⟩, zero⟩, init⟩, flush⟩, pushByte⟩, pushU32W⟩, pushVal⟩, pushU32⟩, pushDig⟩, fin⟩, ltBool⟩, body⟩ := ok
  exact ⟨⟨trap, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    feed5, feed8, zero, init, flush, pushByte, pushU32W, pushVal, pushU32, pushDig, fin, ltBool⟩, body⟩

theorem checked {prog : Array VmInstr} (ok : check prog = true) :
    prog.size = hop3Cdhz25ProdConfig.romLen ∧
    progRomDigest64 prog = hop3Cdhz25ProdConfig.progRomDigest64 ∧
    progWellFormed prog ∧ Hop3Phase2SubsCode prog addresses ∧ CodeAt prog start mainCode ∧
    Hop3B2SubsCode prog b2 ∧ CodeAt prog initPc (emitSubChInitFromBytes initPc b2) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨size, form⟩, code⟩, sub⟩, dig⟩ := ok
  obtain ⟨streaming, body⟩ := calls sub (failTrap code)
  obtain ⟨phase, here⟩ := blocks code streaming
  refine ⟨size, dig, ⟨?_, ?_, ?_, ?_⟩, phase, here, streaming, body⟩
  · rw [size]; decide
  · rw [size]; decide
  · rw [size]; decide
  · intro i hi
    exact of_decide_eq_true ((Array.all_eq_true.mp form) i hi)

/-- On the checked program the phase and subroutine code premises, address
bounds and production memory size follow from the validator. -/
theorem through_seed {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {sp : Nat}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (ok : check prog = true)
    (spLo : Ram.CALL_STACK_BASE ≤ sp) (spHi : sp + 5 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape start initPc
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 133354) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧ DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st out =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MemInv out.mem sys pre ∧ Hop3Phase1MemInv out.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          out.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3SeedArgs out.mem sys.fri ∧
          out.r3 = Goldilocks.ofNat (start + 1720) ∧ out.r3.toNat = start + 1720 ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) st.mem out.mem) := by
  obtain ⟨_, _, _, subs, code, _⟩ := checked ok
  exact exec_emitPhase2ThroughSeed (pc := start) (initPc := initPc)
    (by decide) (by decide) (by decide) spLo spHi subs code

private theorem init_room {x y : Nat} (gap : y ≤ x + 133354)
    (room : 8 * (x + 137540) + 8 < Goldilocks.order) :
    8 * (y + 4186) + 8 < Goldilocks.order := by
  have le : y + 4186 ≤ x + 137540 := calc
    _ ≤ x + 133354 + 4186 := Nat.add_le_add_right gap _
    _ = _ := Nat.add_assoc x 133354 4186
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 le) 8) room

private theorem total_used {x y z : Nat} (first : y ≤ x + 133354) (last : z ≤ y + 4212) :
    z ≤ x + 137566 := calc
  _ ≤ x + 133354 + 4212 := last.trans (Nat.add_le_add_right first _)
  _ = _ := Nat.add_assoc x 133354 4212

theorem keep_claims {m n : Nat → GoldilocksExt5} {hs : Array (ShardHeader Goldilocks Digest64)}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m n)
    (stored : Hop3Phase2ClaimsAt m hs) : Hop3Phase2ClaimsAt n hs := by
  apply stored.congr
  intro a ha
  apply keep
  have high := ha.1
  unfold Hop3ProdRam.claimsOff at high
  unfold phase3SeedFrame StdRam.APP_BASE Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes Hop3ProdRam.constX
  omega

/-- Both the initializer and observation calls preserve each decoded message cell. -/
theorem keep_messages {m n : Nat → GoldilocksExt5} {msgs : Array (BatchMessage Goldilocks)}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m n)
    (stored : Hop3Phase2MessagesAt m msgs) : Hop3Phase2MessagesAt n msgs := by
  apply stored.congr
  intro a ha
  apply keep
  have high := ha.1
  unfold Hop3ProdRam.msgArgoff at high
  unfold phase3SeedFrame StdRam.APP_BASE Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes Hop3ProdRam.constX
  omega

/-- On an accepting run at the start of Phase 2 the checked production
program authenticates the claims and initializes the challenger before
the first observation. The single counter premise covers the 133354-handle
increase during framed Phase 2 and the initializer's 4186-handle input bound.
No intermediate state, code placement or initializer result is assumed. -/
theorem through_init_with_tables {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {sp : Nat}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (ok : check prog = true)
    (spLo : Ram.CALL_STACK_BASE ≤ sp) (spHi : sp + 6 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape start (start + 1720)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧ DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st out =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2ClaimsAt out.mem pre.headers ∧
          Hop3Phase2MessagesAt out.mem pre.messages ∧
          Hop3Phase2MemInv out.mem sys pre ∧ Hop3Phase1MemInv out.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          out.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Initialized tape out.mem sys.fri ∧
          (out.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 137566 ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) st.mem out.mem) := by
  intro fuel st hpc initial run
  obtain ⟨stack0, room, input, publicIo⟩ := initial
  obtain ⟨_, _, _, subs, here, streaming, body⟩ := checked ok
  unfold mainCode at here
  obtain ⟨f, mid, hf, hm, pm, ⟨cost, pre, rows, tables, p2, p1, active, claim, stack, keep⟩, rm⟩ :=
    exec_emitPhase2Claims_with_tables (pc := start) (memSize := hop3Cdhz25ProdConfig.memSize)
      (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      (by decide) (by decide) spLo (Nat.lt_of_succ_lt spHi) subs (codeAt_append_left here)
      fuel st hpc
      ⟨stack0,
       Nat.lt_of_le_of_lt
         (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (by decide) _)) 8)
         room,
       input, publicIo⟩ run
  have seed := codeAt_append_right here
  rw [emitPhase2Claims_length] at seed
  obtain ⟨g, jump, hg, hj, pj, ⟨_, ret, _, _, args, frame⟩, rj⟩ :=
    exec_emitPhase3Seed (pc := start + 1113) (initPc := initPc) (fri := sys.fri)
      (by decide) (by decide) seed f mid pm p1.fri_ok rm
  have atJump : (jump.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 133354 := by
    rw [frame Ram.B2_NEXT_H (by unfold phase3SeedFrame; decide)]
    exact cost
  have stackJ := (frame Ram.SP (by unfold phase3SeedFrame; decide)).trans stack
  obtain ⟨last, out, hl, ho, po, ⟨init, restored, used, saved⟩, ro⟩ :=
    exec_subChInitFromBytes (ret := start + 1720) (pc := initPc) (fri := sys.fri)
      streaming spLo spHi (by decide) (by decide) body g jump pj
      ⟨ret, stackJ, args, init_room atJump room⟩ rj
  have preserved : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a)
      mid.mem out.mem := fun a ha => (saved a ha.1).trans (frame a ha.2)
  refine ⟨last, out, hl.trans (hg.trans hf), (hm.trans hj).trans ho, po,
    ⟨pre, keep_claims preserved rows, keep_messages preserved tables,
      phase3_frame_phase2 preserved p2, phase3_frame_phase1 preserved p1,
      active, claim, restored, init, total_used atJump used, ?_⟩, ro⟩
  intro a ha
  obtain ⟨lo, hi, ns, nm, nc, temp, stable⟩ := ha
  exact (preserved a ⟨lo, stable⟩).trans (keep a ⟨lo, hi, ns, nm, nc, temp⟩)

/-- The earlier postcondition follows by projecting away the claim index tables. -/
theorem through_init_with_messages {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {sp : Nat}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (ok : check prog = true)
    (spLo : Ram.CALL_STACK_BASE ≤ sp) (spHi : sp + 6 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape start (start + 1720)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧ DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st out =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt out.mem pre.messages ∧
          Hop3Phase2MemInv out.mem sys pre ∧ Hop3Phase1MemInv out.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          out.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Initialized tape out.mem sys.fri ∧
          (out.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 137566 ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) st.mem out.mem) := by
  intro fuel s hp init run
  obtain ⟨f, t, hf, ht, pt, ⟨pre, _, post⟩, rt⟩ :=
    through_init_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig) ok spLo spHi fuel s hp init run
  exact ⟨f, t, hf, ht, pt, ⟨pre, post⟩, rt⟩

/-- Project away the message table when only the authenticated claims are needed. -/
theorem through_init {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {sp : Nat}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (ok : check prog = true)
    (spLo : Ram.CALL_STACK_BASE ≤ sp) (spHi : sp + 6 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape start (start + 1720)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧ DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st out =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MemInv out.mem sys pre ∧ Hop3Phase1MemInv out.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          out.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Initialized tape out.mem sys.fri ∧
          (out.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 137566 ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) st.mem out.mem) := by
  intro fuel s hp init run
  obtain ⟨f, t, hf, ht, pt, ⟨pre, _, post⟩, rt⟩ :=
    through_init_with_messages (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig) ok spLo spHi fuel s hp init run
  exact ⟨f, t, hf, ht, pt, ⟨pre, post⟩, rt⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkAt_iff

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blocks

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calls

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms through_seed

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.keep_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_claims

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.keep_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms through_init_with_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init_with_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms through_init_with_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms through_init

end Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom
