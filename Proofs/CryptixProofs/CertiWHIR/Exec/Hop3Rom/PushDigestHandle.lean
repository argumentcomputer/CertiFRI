import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkHashFinal

/-! # Streaming a digest by handle

In `whir-prover/src/vm_stdlib.rs:1227–1266` the first four lanes supply
words 0–3 to the word streamer and save words 4–7 in S4–S7. The second
pass sends the saved words. This proof tracks the saved cells across each
call and relates all eight words to the original tape entry.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pcs : Hop3B2SubPcs} {pc sp ret domId : Nat} {bs : List UInt8} {d : Digest64}

namespace DigestHandle

private def preludeCode :=
  emitPushRa ++ (emitLoadAbs Ram.ARG0 ++ emitStoreR0Abs StdRam.S11)

private def unpack (i dst : Nat) :=
  emitLoadAbs StdRam.S10 ++
    ([insExt5GetLimb i, insMovFromR0 2, insExt5GetLimb (i+1), insMovFromR0 3,
      insMovToR0 2, insExt5FromR0, insMovToR0 3, insExt5MulXAddR0] ++ emitStoreAbs dst)

private def readLane (i : Nat) :=
  emitLoadAbs StdRam.S11 ++ ([insB2ReadOutLane i] ++ emitPackR0123 StdRam.S10)

private def stage (i : Nat) :=
  if i < 4 then
    readLane i ++ (unpack 0 (StdRam.S4 + i) ++ unpack 2 Ram.ARG0)
  else emitLoadAbs (StdRam.S4 + (i-4)) ++ emitStoreAbs Ram.ARG0

private def words (target : Nat) : Nat → List VmInstr
  | 0 => []
  | i+1 => words target i ++ (stage i ++ [insJal target])

end DigestHandle

/-- The 232 instructions of `sub_b2_push_digest_h`, parameterized by the word call target. -/
def emitSubB2PushDigestH (pushU32WPc : Nat) : List VmInstr :=
  DigestHandle.preludeCode ++ (DigestHandle.words pushU32WPc 8 ++ emitPopRaAndRet)

theorem emitSubB2PushDigestH_length (pushU32WPc : Nat) :
    (emitSubB2PushDigestH pushU32WPc).length = 232 := by rfl

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.emitSubB2PushDigestH_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emitSubB2PushDigestH_length

namespace DigestHandle

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev word (d : Digest64) (i : Nat) := (digest64Words d).getD i 0

private def packed (d : Digest64) (i : Nat) : GoldilocksExt5 :=
  let l := digest64LaneLimbs d i
  ⟨l.2.2.2, l.2.2.1, l.2.1, l.1, Goldilocks.zero⟩

private def pair (v : GoldilocksExt5) (i : Nat) : GoldilocksExt5 :=
  ⟨ext5GetLimb v (i+1), ext5GetLimb v i, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

private theorem exec_unpack {i dst : Nat} (lim : i+1 < 5) (dest : dst < Goldilocks.order)
    (code : CodeAt prog pc (unpack i dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+14) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem dst (pair (s.mem StdRam.S10) i)) := by
  unfold unpack at code
  obtain ⟨ld, tail⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨moves, store⟩ := codeAt_split tail (n := 8) rfl
  intro f s hp _ run
  obtain ⟨f1, t1, hf1, ht1, p1, e1, r1⟩ :=
    exec_emitLoadAbs (by rw [gl_order_val]; decide) ld f s hp trivial run
  obtain ⟨f2, t2, hf2, ht2, p2, e2, r2⟩ :=
    exec_ext5GetLimb i (by omega) (codeAt_head moves) f1 t1 p1 trivial r1
  obtain ⟨f3, t3, hf3, ht3, p3, e3, r3⟩ :=
    exec_movFromR0 2 (by decide) (moves 1 (by simp)) f2 t2 p2 trivial r2
  obtain ⟨f4, t4, hf4, ht4, p4, e4, r4⟩ :=
    exec_ext5GetLimb (i+1) lim (moves 2 (by simp)) f3 t3 p3 trivial r3
  obtain ⟨f5, t5, hf5, ht5, p5, e5, r5⟩ :=
    exec_movFromR0 3 (by decide) (moves 3 (by simp)) f4 t4 p4 trivial r4
  obtain ⟨f6, t6, hf6, ht6, p6, e6, r6⟩ :=
    exec_movToR0 2 (by decide) (moves 4 (by simp)) f5 t5 p5 trivial r5
  obtain ⟨f7, t7, hf7, ht7, p7, e7, r7⟩ :=
    exec_ext5FromR0 (moves 5 (by simp)) f6 t6 p6 trivial r6
  obtain ⟨f8, t8, hf8, ht8, p8, e8, r8⟩ :=
    exec_movToR0 3 (by decide) (moves 6 (by simp)) f7 t7 p7 trivial r7
  obtain ⟨f9, t9, hf9, ht9, p9, e9, r9⟩ :=
    exec_ext5MulXAddR0 (moves 7 (by simp)) f8 t8 p8 (by rw [e8, e7]; rfl) r8
  obtain ⟨g, u, hg, hu, pu, eu, ru⟩ :=
    exec_emitStoreAbs dest store f9 t9 p9 trivial r9
  exact ⟨g, u, by omega, by omega, pu, by rw [eu, e9, e8, e7, e6, e5, e4, e3, e2, e1]; rfl, ru⟩

private theorem exec_read {i : Nat} (lim : i < 4) (code : CodeAt prog pc (readLane i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+14)
      (fun s => tape.b2Table (s.mem StdRam.S11).c0.toNat = d)
      (fun s u => u.mem = memWrite s.mem StdRam.S10 (packed d i)) := by
  unfold readLane at code
  obtain ⟨ld, tail⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨lane, pack⟩ := codeAt_split tail (n := 1) rfl
  intro f s hp src run
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ :=
    exec_emitLoadAbs (by rw [gl_order_val]; decide) ld f s hp trivial run
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_b2ReadOutLane i lim (codeAt_head lane) g t pt trivial rt
  obtain ⟨k, v, hk, hv, pv, ev, rv⟩ :=
    exec_emitPackR0123 (by rw [gl_order_val]; decide) pack j u pu trivial ru
  subst d
  exact ⟨k, v, by omega, by omega, pv, by rw [ev, eu, et]; rfl, rv⟩

private def cache (d : Digest64) (i : Nat) (m : Mem) : Prop :=
  ∀ k, k < 4 → k < i → m (StdRam.S4+k) = u64AsWordCell (word d (4+k))

private def outside (a : Nat) : Prop :=
  a ≠ Ram.ARG0 ∧ (a < StdRam.S4 ∨ StdRam.S10 < a)

private theorem exec_stage {i : Nat} (lim : i < 8) (code : CodeAt prog pc (stage i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+(stage i).length)
      (fun s => tape.b2Table (s.mem StdRam.S11).c0.toNat = d ∧ cache d i s.mem)
      (fun s u => u.mem Ram.ARG0 = u64AsWordCell (word d i) ∧
        cache d (i+1) u.mem ∧ MemAgreeOn outside s.mem u.mem) := by
  intro f s hp ⟨src, saved⟩ run
  by_cases h : i < 4
  · rw [stage, ite_eq_left h] at code ⊢
    obtain ⟨read, tail⟩ := codeAt_split code (n := 14) rfl
    obtain ⟨high, low⟩ := codeAt_split tail (n := 14) rfl
    obtain ⟨g, t, hg, ht, pt, mt, rt⟩ :=
      exec_read (d := d) h read f s hp src run
    obtain ⟨j, u, hj, hu, pu, mu, ru⟩ :=
      exec_unpack (by decide) (by rw [gl_order_val]; unfold StdRam.S4; omega) high g t pt trivial rt
    obtain ⟨k, v, hk, hv, pv, mv, rv⟩ :=
      exec_unpack (by decide) (by rw [gl_order_val]; decide) low j u pu trivial ru
    have sep : StdRam.S10 ≠ StdRam.S4+i := by unfold StdRam.S10 StdRam.S4; omega
    have top : t.mem StdRam.S10 = packed d i := by rw [mt, memWrite_same]
    have highPair : pair (packed d i) 0 = u64AsWordCell (word d (4+i)) := rfl
    have lowPair : pair (packed d i) 2 = u64AsWordCell (word d i) := rfl
    have same : u.mem StdRam.S10 = packed d i := by rw [mu, memWrite_ne sep, top]
    rw [same, lowPair] at mv
    rw [top, highPair] at mu
    refine ⟨k, v, by omega, by omega, pv, ⟨by rw [mv, memWrite_same], ?_, ?_⟩, rv⟩
    · intro l hl lt
      rw [mv, memWrite_ne (by unfold StdRam.S4 Ram.ARG0; omega), mu]
      by_cases eq : l = i
      · subst l; rw [memWrite_same]
      · rw [memWrite_ne (by omega), mt,
          memWrite_ne (by unfold StdRam.S4 StdRam.S10; omega), saved l hl (by omega)]
    · intro a ha
      unfold outside StdRam.S4 StdRam.S10 at ha
      rw [mv, memWrite_ne ha.1, mu, memWrite_ne (by unfold StdRam.S4; omega), mt,
        memWrite_ne (by unfold StdRam.S10; omega)]
  · rw [stage, ite_eq_right h] at code ⊢
    obtain ⟨g, t, hg, ht, pt, et, rt⟩ :=
      exec_emitLoadAbs (by rw [gl_order_val]; unfold StdRam.S4; omega)
        (codeAt_append_left code) f s hp trivial run
    obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
      exec_emitStoreAbs (by rw [gl_order_val]; decide) (codeAt_append_right code) g t pt trivial rt
    have source := saved (i-4) (by omega) (by omega)
    rw [show 4+(i-4) = i by omega] at source
    have mu : u.mem = memWrite s.mem Ram.ARG0 (u64AsWordCell (word d i)) := by
      rw [← source, eu, et]
    refine ⟨j, u, by omega, by omega, pu, ⟨by rw [mu, memWrite_same], ?_, ?_⟩, ru⟩
    · intro k hk _
      rw [mu, memWrite_ne (by unfold StdRam.S4 Ram.ARG0; omega), saved k hk (by omega)]
    · intro a ha
      rw [mu, memWrite_ne ha.1]

private def fixed (sp a : Nat) : Prop :=
  (10 ≤ a ∧ (a < sp ∨ a = 42) ∧ a ≤ 42) ∨ (76 ≤ a ∧ a ≤ 99) ∨ StdRam.APP_BASE ≤ a

private theorem outside_fixed {a : Nat} (h : fixed sp a) : outside a := by
  unfold fixed StdRam.APP_BASE at h
  unfold outside Ram.ARG0 StdRam.S4 StdRam.S10
  omega

private theorem untouched {a : Nat} (ha : fixed sp a ∨ (204 ≤ a ∧ a ≤ 211)) :
    ¬ B2PushWordFootprint sp a := by
  unfold fixed StdRam.APP_BASE at ha
  intro hw
  unfold B2PushWordFootprint B2PushByteFootprint B2StreamFootprint at hw
  dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
    Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
    Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL,
    Ram.BLK_TMP, Ram.BLK_W, Ram.ARG0, Ram.SP, Ram.CALL_STACK_BASE, StdRam.S15,
    StdRam.S12, StdRam.S13] at hw
  omega

private theorem retain {m m' : Mem} (h : B2StreamInv tape m domId bs)
    (frame : ∀ a, 46 ≤ a → a ≤ 71 → m' a = m a) : B2StreamInv tape m' domId bs := by
  apply b2StreamInv_congr_blk _ h
  intro a ha
  dsimp only [Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_WORD_IDX,
    Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W] at ha
  exact frame _ (by omega) (by omega)

private def pref (d : Digest64) : Nat → List UInt8
  | 0 => []
  | i+1 => pref d i ++ Wire.encU64 (word d i).toNat

private theorem pref_length (i : Nat) : (pref d i).length = 8*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pref, List.length_append, ih, show (Wire.encU64 (word d i).toNat).length = 8 from rfl]
    omega

private theorem pref_full : pref d 8 = d.toBytes.data.toList := by
  rw [digest64_toBytes_eq_encU64s]
  rfl

private def ready (tape : VmTape) (sp domId : Nat) (d : Digest64) (i : Nat)
    (bs : List UInt8) (m : Mem) : Prop :=
  m Ram.SP = cell sp ∧ tape.b2Table (m StdRam.S11).c0.toNat = d ∧
  cache d i m ∧ B2StreamInv tape m domId bs


private theorem exec_step {i : Nat} (lim : i < 8)
    (sub : Hop3B2SubsCode prog pcs) (lo : Ram.CALL_STACK_BASE ≤ sp)
    (hi : sp+5 < Ram.CALL_STACK_BASE+32) (len : bs.length+8 < 2^32)
    (ord : pc+(stage i).length+1 < Goldilocks.order)
    (code : CodeAt prog pc (stage i ++ [insJal pcs.pushU32WPc])) :
    ExecLeadsP prog pubIo memSize tape pc (pc+(stage i).length+1)
      (fun s => ready tape sp domId d i bs s.mem ∧ 8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => ready tape sp domId d (i+1) (bs ++ Wire.encU64 (word d i).toNat) u.mem ∧
        handle u.mem ≤ handle s.mem + 208 ∧ MemAgreeOn (fixed sp) s.mem u.mem) := by
  intro f s hp ⟨⟨stack, src, saved, stream⟩, budget⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨arg, saved', same⟩, rt⟩ :=
    exec_stage (d := d) lim (codeAt_append_left code) f s hp ⟨src, saved⟩ run
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_jal (target := pcs.pushU32WPc) (by have := sub.pushUWOrd; omega)
      (codeAt_head (codeAt_append_right code)) g t pt trivial rt
  have mu : u.mem = t.mem := by rw [eu]
  have streamU : B2StreamInv tape u.mem domId bs := by
    rw [mu]
    apply retain stream
    intro a lower upper
    apply same
    unfold outside StdRam.S4 StdRam.S10 Ram.ARG0
    omega
  have handleU : handle u.mem = handle s.mem := by
    unfold handle
    rw [mu, same _ (by unfold outside; decide)]
  let w := word d i
  have high : w.toNat / 2^32 < 2^32 := by
    change w.toBitVec.toNat / 2^32 < 2^32
    have := w.toBitVec.isLt
    omega
  obtain ⟨k, v, hk, hv, pv, ⟨stack', cost, streamed, keep⟩, rv⟩ :=
    exec_subB2PushU32Word (sp := sp) (domId := domId) (bs := bs)
      (lo := w.toNat % 2^32) (hi := w.toNat / 2^32)
      ord sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd sub.feed8Ord sub.feed5Ord
      lo hi (Nat.mod_lt _ (by decide)) high len sub.cPushUW sub.cPushB sub.cFlush
      sub.cZero sub.cFeed8 sub.cFeed5 j u pu
      ⟨by rw [eu], by rw [mu, same _ (by unfold outside; decide), stack], by rw [mu]; exact arg,
        by rw [← handleU] at budget; exact budget, streamU⟩ ru
  rw [Nat.mod_add_div] at streamed
  refine ⟨k, v, by omega, by omega, pv, ⟨⟨stack', ?_, ?_, streamed⟩, ?_, ?_⟩, rv⟩
  · rw [keep _ (untouched (.inr (by decide))), mu, same _ (by unfold outside; decide), src]
  · intro l hl lt
    rw [keep _ (untouched (.inr (by unfold StdRam.S4; omega))), mu, saved' l hl lt]
  · rw [← handleU]
    exact cost
  · intro a ha
    rw [keep _ (untouched (.inl ha)), mu, same _ (outside_fixed ha)]


private theorem exec_words (sub : Hop3B2SubsCode prog pcs) (lo : Ram.CALL_STACK_BASE ≤ sp)
    (hi : sp+5 < Ram.CALL_STACK_BASE+32) (n : Nat) (bound : n ≤ 8)
    (len : bs.length+8*n < 2^32)
    (ord : pc+(words pcs.pushU32WPc n).length < Goldilocks.order)
    (code : CodeAt prog pc (words pcs.pushU32WPc n)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(words pcs.pushU32WPc n).length)
      (fun s => ready tape sp domId d 0 bs s.mem ∧
        8 * (handle s.mem + 208*n) + 8 < Goldilocks.order)
      (fun s u => ready tape sp domId d n (bs ++ pref d n) u.mem ∧
        handle u.mem ≤ handle s.mem + 208*n ∧ MemAgreeOn (fixed sp) s.mem u.mem) := by
  induction n with
  | zero =>
    intro f s hp h run
    exact ⟨f, s, le_rfl, le_rfl, hp, ⟨by rw [pref, List.append_nil]; exact h.1,
      le_rfl, memAgreeOn_refl⟩, run⟩
  | succ i ih =>
    rw [words, List.length_append, List.length_append, List.length_singleton] at ord ⊢
    rw [words] at code
    intro f s hp ⟨start, budget⟩ run
    obtain ⟨g, t, hg, ht, pt, ⟨prev, spent, keep⟩, rt⟩ :=
      ih (by omega) (by omega) (by omega) (codeAt_append_left code)
        f s hp ⟨start, by omega⟩ run
    obtain ⟨j, u, hj, hu, pu, ⟨next, cost, keep'⟩, ru⟩ :=
      exec_step (d := d) (domId := domId) (bs := bs ++ pref d i)
        (by omega) sub lo hi (by rw [List.length_append, pref_length]; omega)
        (by omega) (codeAt_append_right code) g t pt ⟨prev, by omega⟩ rt
    refine ⟨j, u, by omega, by omega, by omega, ⟨?_, by omega, memAgreeOn_trans keep keep'⟩, ru⟩
    rw [pref, ← List.append_assoc]
    exact next


private theorem exec_prelude (lo : Ram.CALL_STACK_BASE ≤ sp)
    (hi : sp+6 < Ram.CALL_STACK_BASE+32) (code : CodeAt prog pc preludeCode) :
    ExecLeadsP prog pubIo memSize tape pc (pc+22)
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        tape.b2Table (s.mem Ram.ARG0).c0.toNat = d ∧ B2StreamInv tape s.mem domId bs)
      (fun s u => ready tape (sp+1) domId d 0 bs u.mem ∧
        (u.mem sp).c0 = Goldilocks.ofNat ret ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (fixed sp) s.mem u.mem) := by
  unfold preludeCode at code
  obtain ⟨save, tail⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨ld, store⟩ := codeAt_split tail (n := 3) rfl
  intro f s hp ⟨ra, stack, src, stream⟩ run
  obtain ⟨g, t, hg, ht, pt, mt, rt⟩ :=
    exec_emitPushRa_at (retPc := ret) lo (by omega) save f s hp ⟨ra, stack⟩ run
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_emitLoadAbs (by rw [gl_order_val]; decide) ld g t pt trivial rt
  obtain ⟨k, v, hk, hv, pv, ev, rv⟩ :=
    exec_emitStoreR0Abs (by rw [gl_order_val]; decide) store j u pu trivial ru
  have mv : v.mem = memWrite t.mem StdRam.S11 (GoldilocksExt5.embed (t.mem Ram.ARG0).c0) := by
    rw [ev, eu]
  unfold Ram.CALL_STACK_BASE at lo hi
  refine ⟨k, v, by omega, by omega, pv, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rv⟩
  · rw [mv, memWrite_ne (by decide), mt, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  · rw [mv, memWrite_same, mt, memWrite_ne (by unfold Ram.ARG0; omega), memWrite_ne (by decide)]
    exact src
  · intro l _ lt
    omega
  · apply retain stream
    intro a lower upper
    rw [mv, memWrite_ne (by unfold StdRam.S11; omega), mt, memWrite_ne (by omega),
      memWrite_ne (by unfold Ram.SP; omega)]
  · rw [mv, memWrite_ne (by unfold StdRam.S11; omega), mt, memWrite_same]
    rfl
  · unfold handle
    rw [mv, memWrite_ne (by decide), mt, memWrite_ne (by unfold Ram.B2_NEXT_H; omega),
      memWrite_ne (by decide)]
  · intro a ha
    unfold fixed StdRam.APP_BASE at ha
    rw [mv, memWrite_ne (by unfold StdRam.S11; omega), mt, memWrite_ne (by omega),
      memWrite_ne (by unfold Ram.SP; omega)]

end DigestHandle

open DigestHandle


/-- Stream the 64 bytes of the tape digest selected by ARG0 and return to the caller.
The outer stack, the constant at address 42, all challenger cells and the application region survive the call. -/
theorem exec_subB2PushDigestH
    (sub : Hop3B2SubsCode prog pcs) (lo : Ram.CALL_STACK_BASE ≤ sp)
    (hi : sp+6 < Ram.CALL_STACK_BASE+32) (ord : pc+232 < Goldilocks.order)
    (retOrd : ret < Goldilocks.order) (len : bs.length+64 < 2^32)
    (code : CodeAt prog pc (emitSubB2PushDigestH pcs.pushU32WPc)) :
    ExecLeadsP prog pubIo memSize tape pc ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        tape.b2Table (s.mem Ram.ARG0).c0.toNat = d ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 1664) + 8 < Goldilocks.order ∧
        B2StreamInv tape s.mem domId bs)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 1664 ∧
        B2StreamInv tape u.mem domId (bs ++ d.toBytes.data.toList) ∧
        MemAgreeOn (fun a => (Ram.CALL_STACK_BASE ≤ a ∧ (a < sp ∨ a = 42)) ∨
          (76 ≤ a ∧ a ≤ 99) ∨ StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  unfold emitSubB2PushDigestH at code
  obtain ⟨entry, tail⟩ := codeAt_split code (n := 22) rfl
  obtain ⟨body, pop⟩ := codeAt_split tail (n := 200) rfl
  intro f s hp ⟨ra, stack, src, budget, stream⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨start, save, init, frame⟩, rt⟩ :=
    exec_prelude (ret := ret) (d := d) (domId := domId) (bs := bs)
      lo hi entry f s hp ⟨ra, stack, src, stream⟩ run
  have bodyOrd : pc+22+(words pcs.pushU32WPc 8).length < Goldilocks.order := by
    change pc+22+200 < Goldilocks.order
    omega
  obtain ⟨j, u, hj, hu, pu, ⟨⟨stackU, _, _, done⟩, cost, keep⟩, ru⟩ :=
    exec_words (sp := sp+1) (domId := domId) (d := d) (bs := bs)
      sub (by omega) hi 8 (by decide) len bodyOrd body g t pt
      ⟨start, by rw [init]; exact budget⟩ rt
  have atSlot : fixed (sp+1) sp :=
    .inl ⟨lo, by omega, by unfold Ram.CALL_STACK_BASE at hi; omega⟩
  obtain ⟨k, v, hk, hv, pv, mv, rv⟩ :=
    exec_emitPopRaAndRet_at lo (by omega) retOrd pop j u pu
      ⟨stackU, by rw [keep _ atSlot, save]⟩ ru
  rw [pref_full] at done
  rw [init] at cost
  refine ⟨k, v, by omega, by omega, pv, ⟨?_, ?_, ?_, ?_⟩, rv⟩
  · rw [mv, memWrite_same]
  · rw [mv, memWrite_ne (by decide)]
    exact cost
  · apply retain done
    intro a lower _
    rw [mv, memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    unfold Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    unfold Ram.CALL_STACK_BASE at hi
    rw [mv, memWrite_ne (by unfold Ram.SP; omega),
      keep _ (by unfold fixed StdRam.APP_BASE; omega),
      frame _ (by unfold fixed StdRam.APP_BASE; omega)]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2PushDigestH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2PushDigestH

end Cryptix.CertiWHIR.Exec.Hop3Rom
