import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlice
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtLong
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextRestart

/-! # Generalized extension-slice observer (`sub_h3_v7ch_obs_ext5_slice`, PCs `19040..19736`)

Generalizes the Phase 3 pinned-slice proof (`ExtSlice.exec_slice`, which was specialized to
round `r = 2` and `len ≤ 2048` from `Sample.AfterDraw`) to:
- arbitrary `NextRestart.Ready` / `NextRestart.AfterDraw` round `r` with `r + 1 < Goldilocks.order`
  and slice length `xs.length ≤ 4096` (including `p4_mats_done` for `claimed_vals` and `FINAL_POLY`);
- arbitrary already-dirty `NextRestart.Collecting tape m c r seen` state (both word-aligned
  `seen.length % 8 = 0` with `xs.length ≤ 4096` and general unaligned `seen`), including `xs = []`.

Uses the exact checked production ROM block `ExtSlice.main` at `19040..19736` (`696` instructions)
and preserves `SP` and all RAM outside challenger/scratch (`Sample.extFrame sp`).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2)
open private ExtBulk.guard_eq from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtBulk
open private ExtSlice.exec_zero from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlice
open private ReadState.get_zero ReadState.put_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState
open private unchanged from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private Messages.pending_all Messages.bytesFor
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Payload

namespace ExtSliceGen

abbrev Mem := Nat → GoldilocksExt5
abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret base rem r k : Nat} {seen bs : List UInt8} {c : V7Challenger}
  {x : GoldilocksExt5} {xs : List GoldilocksExt5}

private theorem room_of_le {a b : Nat} (le : a ≤ b)
    (room : 8 * b + 8 < Goldilocks.order) : 8 * a + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) room

private def pending (n : Nat) : Nat := n - 128 * b2NumFull n

private theorem pending_props {n : Nat} (pos : 0 < n) :
    1 ≤ pending n ∧ pending n ≤ 128 ∧ pending n % 8 = n % 8 ∧
      (pending n = 128 ↔ n % 128 = 0) := by
  unfold pending b2NumFull
  rw [ite_eq_right (Nat.ne_of_gt pos)]
  omega

private theorem pending_word_props {n : Nat} (pos : 0 < n) (aligned : n % 8 = 0) :
    pending n % 8 = 0 ∧ 0 < pending n / 8 ∧ pending n / 8 ≤ 16 ∧
      (pending n / 8 = 16 ↔ n % 128 = 0) := by
  have ⟨h1, h2, h3, h4⟩ := pending_props pos
  omega

/-- Number of scalar extension observations (`0..15`) required from a word-aligned byte length `n`
until `(n + 40 * k) % 128 = 0`. -/
def alignSteps (n : Nat) : Nat := (3 * (n / 8)) % 16

theorem alignSteps_lt (n : Nat) : alignSteps n < 16 := Nat.mod_lt _ (by decide)

theorem alignSteps_hit {n : Nat} (aligned : n % 8 = 0) :
    (n + 40 * alignSteps n) % 128 = 0 := by
  unfold alignSteps
  have h1 : (n / 8 + 5 * ((3 * (n / 8)) % 16)) % 16 = 0 := by omega
  omega

theorem alignSteps_ne_before {n j : Nat} (aligned : n % 8 = 0) (lt : j < alignSteps n) :
    (n + 40 * j) % 128 ≠ 0 := by
  unfold alignSteps at lt
  intro h0
  have h1 : (n / 8 + 5 * j) % 16 = 0 := by omega
  have h2 : (3 * (n / 8) + 15 * j) % 16 = 0 := by omega
  omega

private theorem keep_ready_step {m u : Mem} (state : NextRestart.Ready tape m c r)
    (same : MemAgreeOn ExtDispatch.stepFrame m u) : NextRestart.Ready tape u c r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, state.empty, state.absorbDomain, state.squeezeDomain,
    state.round_eq⟩
  all_goals rw [same _ (by unfold ExtDispatch.stepFrame; decide)]
  · exact state.absorb
  · exact state.squeeze
  · exact state.state
  · exact state.round
  · exact state.dirty
  · exact state.pending

private theorem keep_collecting_live {m u : Mem} {more : List UInt8}
    (state : NextRestart.Collecting tape m c r seen) (same : MemAgreeOn ExtDispatch.live m u)
    (stream : B2StreamInv tape u 14 (NextRestart.header r c ++ more)) :
    NextRestart.Collecting tape u c r more := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, state.empty, state.absorbDomain, state.squeezeDomain,
    state.round_eq, stream⟩
  all_goals rw [same _ (by unfold ExtDispatch.live; decide)]
  · exact state.absorb
  · exact state.squeeze
  · exact state.state
  · exact state.round
  · exact state.ctr
  · exact state.dirty
  · exact state.pending
  · exact state.index

private theorem keep_collecting_step {m u : Mem} (state : NextRestart.Collecting tape m c r seen)
    (same : MemAgreeOn ExtDispatch.stepFrame m u) : NextRestart.Collecting tape u c r seen :=
  keep_collecting_live state
    (fun a ha => same a (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))
    (ExtDispatch.keep_stream state.stream same)

/-! ## 1. Entry, Exit, and Branch Primitives -/

private theorem exec_done_collecting (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 1 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19726 ret
      (fun s => s.mem Ram.SP = cell (sp + 1) ∧ s.mem sp = cell ret ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem ∧
        NextRestart.Collecting tape u.mem c r seen ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨stack, slot, state⟩ run
  obtain ⟨g, u, hg, hu, pu, mu, ru⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hi retOrd rom.done
      f s hp ⟨stack, by rw [slot]; rfl⟩ run
  refine ⟨g, u, hg, hu, pu, ⟨?_, ?_, ?_, ?_⟩, ru⟩
  · rw [mu, memWrite_same]
  · unfold handle; rw [mu, memWrite_ne (by decide)]
  · apply NextRestart.congr state
    intro a low _
    rw [mu, memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [mu, memWrite_ne (by unfold Ram.SP; omega)]

private theorem exec_done_ready (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 1 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19726 ret
      (fun s => s.mem Ram.SP = cell (sp + 1) ∧ s.mem sp = cell ret ∧
        NextRestart.Ready tape s.mem c r)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem ∧
        NextRestart.Ready tape u.mem c r ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨stack, slot, state⟩ run
  obtain ⟨g, u, hg, hu, pu, mu, ru⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hi retOrd rom.done
      f s hp ⟨stack, by rw [slot]; rfl⟩ run
  refine ⟨g, u, hg, hu, pu, ⟨?_, ?_, ?_, ?_⟩, ru⟩
  · rw [mu, memWrite_same]
  · unfold handle; rw [mu, memWrite_ne (by decide)]
  · apply NextRestart.Ready.keep state
    intro a low _
    rw [mu, memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [mu, memWrite_ne (by unfold Ram.SP; omega)]

private theorem exec_enter_raw (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 1 < 42) :
    ExecLeadsP prog pubIo memSize tape 19040 19060
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell rem)
      (fun s u => u.mem Ram.SP = cell (sp + 1) ∧ u.mem sp = cell ret ∧
        u.mem Ram.CH_TMP0 = cell base ∧ u.mem Ram.CH_TMP1 = cell rem ∧
        handle u.mem = handle s.mem ∧
        (∀ a, 46 ≤ a → a ≤ 95 → ExtDispatch.stepFrame a → u.mem a = s.mem a) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  obtain ⟨push, rest⟩ := codeAt_split rom.entry (n := 14) rfl
  obtain ⟨clear, copy⟩ := codeAt_split rest (n := 2) rfl
  intro f s hp ⟨ra, stack, arg0, arg1⟩ run
  obtain ⟨g, t, hg, ht, pt, mt, rt⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push f s hp ⟨ra, stack⟩ run
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear g t pt trivial rt
  obtain ⟨k', v, hk, hv, pv, ⟨mv, zv, ep, _, _⟩, rv⟩ :=
    ReadState.get_zero (a := Ram.ARG0) (by decide) (codeAt_head copy)
      j u pu (by rw [eu]; rfl) ru
  obtain ⟨l, w, hl, hw, pw, ⟨mw, zw⟩, rw'⟩ :=
    ReadState.put_zero (a := Ram.CH_TMP0) (by decide) (copy 1 (by decide)) k' v pv zv rv
  obtain ⟨i, y, hi', hy, py, ⟨my, zy, en, _, _⟩, ry⟩ :=
    ReadState.get_zero (a := Ram.ARG1) (by decide) (copy 2 (by decide)) l w pw zw rw'
  obtain ⟨a, z, ha, hz, pz, ⟨mz, _⟩, rz⟩ :=
    ReadState.put_zero (a := Ram.CH_TMP1) (by decide) (copy 3 (by decide)) i y py zy ry
  have mu : u.mem = t.mem := by rw [eu]; rfl
  have high (addr : Nat) (haddr : 42 ≤ addr) : t.mem addr = s.mem addr := by
    rw [mt, memWrite_ne (by omega), memWrite_ne (by unfold Ram.SP; omega)]
  have first : w.mem = memWrite t.mem Ram.CH_TMP0 (cell base) := by
    rw [mw, ep, mv, mu, high _ (by decide), arg0]
  have both : z.mem = memWrite (memWrite t.mem Ram.CH_TMP0 (cell base)) Ram.CH_TMP1 (cell rem) := by
    rw [mz, en, my, first, memWrite_ne (by decide), high _ (by decide), arg1]
  have same : MemAgreeOn ExtDispatch.stepFrame t.mem z.mem := by
    intro b hb
    rw [both, memWrite_ne hb.2.1, memWrite_ne hb.1]
  refine ⟨a, z, by omega, by omega, pz, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rz⟩
  · rw [same _ (by unfold ExtDispatch.stepFrame; decide), mt,
      memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  · rw [same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega),
      mt, memWrite_same]
  · rw [both, memWrite_ne (by decide), memWrite_same]
  · rw [both, memWrite_same]
  · unfold handle
    rw [same _ (by unfold ExtDispatch.stepFrame; decide), mt,
      memWrite_ne (by unfold Ram.B2_NEXT_H; omega), memWrite_ne (by decide)]
  · intro addr loA hiA hsf
    rw [same _ hsf, high _ (by omega)]
  · intro b hb
    unfold Sample.extFrame StdRam.APP_BASE Ram.CALL_STACK_BASE at hb
    rw [same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega),
      mt, memWrite_ne (by omega), memWrite_ne (by unfold Ram.SP; omega)]

private theorem exec_byte_zero (rom : ExtSlice.Checked prog) :
    ExecLeadsP prog pubIo memSize tape 19066 19068
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.BLK_BYTE_IN_WORD = cell 0)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨zero, off⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨mem, zt, _, val, _⟩, rt⟩ :=
    ReadState.get_zero (a := Ram.BLK_BYTE_IN_WORD) (by decide) (codeAt_head rom.offset)
      f s hp zero run
  obtain ⟨j, u, hj, hu, ru, branch⟩ := exec_bne_split (rs := 1) (target := 19073)
    (by decide) (by decide) (rom.offset 1 (by decide)) pt rt
  rcases branch with ⟨ne, _⟩ | ⟨_, eu⟩
  · apply False.elim; apply ne
    change t.r0 = t.r1; rw [zt, val, off]; rfl
  · exact ⟨j, u, hj.trans hg, ht.trans hu, by rw [eu], by rw [eu]; exact ⟨mem, zt⟩, ru⟩

private theorem exec_byte_nz {b : Nat} (rom : ExtSlice.Checked prog)
    (pos : 0 < b) (lt : b < 8) :
    ExecLeadsP prog pubIo memSize tape 19066 19073
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.BLK_BYTE_IN_WORD = cell b)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨zero, off⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨mem, zt, _, val, _⟩, rt⟩ :=
    ReadState.get_zero (a := Ram.BLK_BYTE_IN_WORD) (by decide) (codeAt_head rom.offset)
      f s hp zero run
  obtain ⟨j, u, hj, hu, ru, branch⟩ := exec_bne_split (rs := 1) (target := 19073)
    (by decide) (by decide) (rom.offset 1 (by decide)) pt rt
  rcases branch with ⟨_, eu⟩ | ⟨eq, _⟩
  · exact ⟨j, u, hj.trans hg, ht.trans hu, by rw [eu], by rw [eu]; exact ⟨mem, zt⟩, ru⟩
  · apply False.elim
    change t.r0 = t.r1 at eq
    rw [zt, val, off] at eq
    have h0 : b = 0 := gl_ofNat_inj_of_lt (lt.trans (by decide)) (by decide) eq
    omega

private theorem exec_full {w : Nat} (rom : ExtSlice.Checked prog) (le : w ≤ 16) :
    ExecLeadsP prog pubIo memSize tape 19070 (if w = 16 then 19090 else 19073)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r0 = Goldilocks.ofNat w)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨zero, num⟩ run
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head rom.full) f s hp trivial run
  obtain ⟨j, v, hj, hv, pv, ev, rv⟩ :=
    exec_moviNat 16 (rom.full 1 (by decide)) g t pt trivial rt
  have eq : v.r0 = v.getReg 2 ↔ w = 16 := by
    rw [ev, et]
    change Goldilocks.ofNat 16 = s.r0 ↔ _
    rw [num]
    exact ⟨fun h => gl_ofNat_inj_of_lt (le.trans_lt (by decide)) (by decide) h.symm,
      fun h => by rw [h]⟩
  obtain ⟨l, u, hl, hu, ru, branch⟩ := exec_beq_split (rs := 2) (target := 19090)
    (by decide) (by decide) (rom.full 2 (by decide)) pv rv
  refine ⟨l, u, by omega, by omega, ?_, ?_, ru⟩
  · rcases branch with ⟨yes, eu⟩ | ⟨no, eu⟩
    · rw [ite_eq_left (eq.mp yes), eu]
    · rw [ite_eq_right (mt eq.mpr no), eu]
  · rcases branch with ⟨_, eu⟩ | ⟨_, eu⟩ <;> rw [eu, ev, et] <;> exact ⟨rfl, zero⟩

/-! ## 2. Generalized Tail and Bulk Suffix (`19090..19726`) -/

private theorem tail_step {n : Nat} {v : GoldilocksExt5}
    (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (small : n + 1 < 2 ^ 32) (len : (NextRestart.header r c ++ seen).length + 40 < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19706 19706
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell (n + 1) ∧ s.mem base = v ∧
        8 * (handle s.mem + 1040) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base + 1) ∧
        u.mem Ram.CH_TMP1 = cell n ∧ handle u.mem ≤ handle s.mem + 1040 ∧
        NextRestart.Collecting tape u.mem c r (seen ++ ExtSlow.bytes v) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss, ptr, num, input, room, state⟩ run
  obtain ⟨f, t, hf, ht, pt, ⟨mt, zero, count⟩, rt⟩ :=
    ExtSlice.exec_test small rom.tail fuel s hp num run
  rw [ite_eq_right (Nat.succ_ne_zero n)] at pt
  obtain ⟨g, u, hg, hu, pu, ⟨ra, cur, rem', arg, keep, _⟩, ru⟩ :=
    ExtDispatch.exec_step (Nat.succ_pos n) small low ord rom.dispatch.tailStep
      f t pt ⟨zero, count, by rw [mt, ptr]⟩ rt
  rw [mt] at arg keep
  have cost0 : handle u.mem = handle s.mem := by
    unfold handle; rw [keep _ (by unfold ExtDispatch.stepFrame; decide)]
  obtain ⟨j, w, hj, hw, pw, ⟨sw, cost, stream, same⟩, rw'⟩ :=
    ExtDispatch.exec_dirty (dom := 14) (ret := 19725) (v := v) rom.dispatch
      lo hi (by decide) len g u pu
      ⟨ra, (keep _ (by unfold ExtDispatch.stepFrame; decide)).trans ss, arg.trans input,
        (keep _ (by unfold ExtDispatch.stepFrame; decide)).trans state.dirty,
        by change 8 * (handle u.mem + 1040) + 8 < _; rw [cost0]; exact room,
        ExtDispatch.keep_stream state.stream keep⟩ ru
  obtain ⟨k', x', hk, hx, px, ex, rx⟩ :=
    exec_jmp (target := 19706) (by decide) rom.tailBack j w pw trivial rw'
  change handle w.mem ≤ handle u.mem + 1040 at cost
  rw [cost0] at cost
  refine ⟨k', x', by omega, by omega, px, ?_, rx⟩
  rw [ex]
  refine ⟨sw, (same _ (.inr (.inl (by decide)))).trans cur,
    (same _ (.inr (.inl (by decide)))).trans rem', cost, ?_, ?_⟩
  · apply keep_collecting_live state
    · intro a ha
      unfold ExtDispatch.live Ram.CH_PEND_LEN at ha
      exact (same a (.inr (.inl (by omega)))).trans
        (keep a (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))
    · rw [← List.append_assoc]; exact stream
  · intro a ha
    have preserved : ExtSlow.frame sp a := by
      rcases ha with stack | app
      · exact .inl stack
      · exact .inr (.inr (.inr app))
    apply (same a preserved).trans
    apply keep
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0
    omega

/-- Generalized ordinary tail loop (`19706..19726`) for arbitrary `NextRestart.Collecting`
round `r` and pending bytes `seen`. -/
theorem exec_tail (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (bound : xs.length ≤ 16)
    (len : (NextRestart.header r c ++ seen).length + 40 * xs.length < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19706 19726
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell xs.length ∧ ExtSlice.Cells s.mem base xs ∧
        8 * (handle s.mem + 1040 * xs.length) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base + xs.length) ∧
        u.mem Ram.CH_TMP1 = cell 0 ∧ handle u.mem ≤ handle s.mem + 1040 * xs.length ∧
        NextRestart.Collecting tape u.mem c r (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  induction xs generalizing base seen with
  | nil =>
    intro fuel s hp ⟨ss, ptr, num, _, _, state⟩ run
    obtain ⟨f, t, hf, ht, pt, ⟨mt, _, _⟩, rt⟩ :=
      ExtSlice.exec_test (rem := 0) (by decide) rom.tail fuel s hp num run
    refine ⟨f, t, hf, ht, pt, ?_, rt⟩
    dsimp only
    rw [mt, List.flatMap_nil, List.append_nil]
    exact ⟨ss, ptr, num, le_rfl, state, memAgreeOn_refl⟩
  | cons v xs ih =>
    intro fuel s hp ⟨ss, ptr, num, data, room, state⟩ run
    rw [List.length_cons] at span bound len room
    obtain ⟨f, t, hf, ht, pt, ⟨st, cur, rem', cost, next, keep⟩, rt⟩ :=
      tail_step (v := v) (n := xs.length) (seen := seen) (c := c) (r := r)
        rom lo hi low (by omega) (by omega) (by omega)
        fuel s hp ⟨ss, ptr, num, data.head, room_of_le (by omega) room, state⟩ run
    obtain ⟨g, u, hg, hu, pu, ⟨su, last, zero, spent, final, frame⟩, ru⟩ :=
      ih (base := base + 1) (seen := seen ++ ExtSlow.bytes v) (by omega) (by omega) (by omega)
        (by rw [← List.append_assoc, List.length_append, ExtSlow.bytes_length]; omega)
        f t pt ⟨st, cur, rem', data.tail low keep, room_of_le (by omega) room, next⟩ rt
    refine ⟨g, u, hg.trans hf, ht.trans hu, pu,
      ⟨su, ?_, zero, ?_, ?_, memAgreeOn_trans keep frame⟩, ru⟩
    · rw [List.length_cons, show base + (xs.length + 1) = base + 1 + xs.length by omega]
      exact last
    · rw [List.length_cons]; omega
    · rw [List.flatMap_cons, ← List.append_assoc]; exact final

private theorem bulk_choice (rom : ExtSlice.Checked prog) (small : rem < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19090 (if rem < 17 then 19706 else 19095)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP1 = cell rem)
      (fun s u => u.mem = s.mem ∧ (17 ≤ rem → u.r1 = Goldilocks.ofNat 0)) := by
  obtain ⟨code, _⟩ := codeAt_split rom.bulkGuard (n := 5) rfl
  intro f s hp ⟨zero, num⟩ run
  obtain ⟨g, u, hg, hu, pu, ⟨mu, _, _, val, _⟩, ru⟩ :=
    ReadState.get_zero (a := Ram.CH_TMP1) (by decide) (codeAt_head code) f s hp zero run
  obtain ⟨j, v, hj, hv, pv, ev, rv⟩ := exec_subi 17 (code 1 (by decide)) g u pu trivial ru
  obtain ⟨k', w, hk, hw, pw, ew, rw'⟩ := exec_splitU64_u32 (code 2 (by decide)) j v pv trivial rv
  obtain ⟨l, t, hl, ht, pt, et, rt⟩ := exec_moviNat 0 (code 3 (by decide)) k' w pw trivial rw'
  have branch : t.r0 = t.getReg 1 ↔ 17 ≤ rem := by
    rw [et, ew, ev]
    simp only [VmState.getReg, val, num, cell, GoldilocksExt5.embed, ExtBulk.guard_eq small]
  have mt : t.mem = s.mem := by rw [et, ew, ev]; exact mu
  obtain ⟨r', y, hr, hy, ry, choice⟩ :=
    exec_bne_split (rs := 1) (target := 19706) (by decide) (by decide) (code 4 (by decide)) pt rt
  rcases choice with ⟨ne, ey⟩ | ⟨eq, ey⟩
  · have lt := Nat.lt_of_not_ge (fun more => ne (branch.mpr more))
    rw [ite_eq_left lt]
    exact ⟨r', y, by omega, by omega, by rw [ey], ⟨by rw [ey]; exact mt, by omega⟩, ry⟩
  · rw [ite_eq_right (Nat.not_lt.mpr (branch.mp eq))]
    refine ⟨r', y, by omega, by omega, by rw [ey], ⟨by rw [ey]; exact mt, ?_⟩, ry⟩
    intro _
    have read : t.r1 = t.r0 := eq.symm
    rw [ey]; exact read.trans (by rw [et])

private theorem start_bulk (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 6 < 42) :
    ExecLeadsP prog pubIo memSize tape 19095 19101
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.BLK_WORD_IDX = cell 16 ∧ 8 * handle s.mem + 8 < Goldilocks.order ∧
        B2StreamInv tape s.mem 14 bs)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem + 26 ∧
        ExtBulk.Aligned tape u.mem 14 bs ∧ MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  obtain ⟨_, body⟩ := codeAt_split rom.bulkGuard (n := 5) rfl
  obtain ⟨idx, send⟩ := codeAt_split body (n := 2) rfl
  intro f s hp ⟨zero, stack, index, room, stream⟩ run
  obtain ⟨g, u, hg, hu, pu, ⟨mu, zu, _⟩, ru⟩ :=
    ExtSlice.exec_zero (pc := 19095) (n := 16) (a := Ram.BLK_WORD_IDX) (dst := 19101)
      (by decide) (by decide) (by decide) idx f s hp ⟨zero, index⟩ run
  obtain ⟨j, v, hj, hv, pv, ev, rv⟩ := exec_moviNat 0 (codeAt_head send) g u pu trivial ru
  obtain ⟨k', w, hk, hw, pw, ew, rw'⟩ := exec_ext5FromR0 (send 1 (by decide)) j v pv trivial rv
  obtain ⟨l, t, hl, ht, pt, ⟨mt, _⟩, rt⟩ :=
    ReadState.put_zero (a := Ram.B2_S0) (by decide) (send 2 (by decide)) k' w pw
      (by rw [ew, ev]; exact zu) rw'
  obtain ⟨r', y, hr, hy, py, ey, ry⟩ :=
    exec_jal (target := b2.flushPc) (by decide) (send 3 (by decide)) l t pt trivial rt
  have my : y.mem = memWrite s.mem Ram.B2_S0 (cell 0) := by
    rw [ey]; change t.mem = _; rw [mt, ew, ev]
    exact congrArg (fun m => memWrite m Ram.B2_S0 (cell 0)) mu
  have same (a : Nat) (ne : a ≠ Ram.B2_S0) : y.mem a = s.mem a := by
    rw [my, memWrite_ne ne]
  have id : handle y.mem = handle s.mem := by unfold handle; rw [same _ (by decide)]
  obtain ⟨b, z, hb, hz, pz, ⟨sz, cost, state, app⟩, rz⟩ :=
    ExtBulk.exec_flush (dom := 14) (bs := bs) rom.dispatch.sub lo (by omega) r' y py
      ⟨by rw [ey], (same _ (by decide)).trans stack, by rw [my, memWrite_same],
        (same _ (by decide)).trans index, by change 8 * handle y.mem + 8 < _; rw [id]; exact room,
        unchanged stream (fun a _ _ => same a (by unfold Ram.B2_S0; omega))⟩ ry
  refine ⟨b, z, by omega, by omega, pz, ⟨sz, ?_, state, ?_⟩, rz⟩
  · rw [← id]; exact cost
  · intro a ha
    have ne : a ≠ Ram.B2_S0 := by
      unfold ExtSlow.frame StdRam.APP_BASE Ram.CALL_STACK_BASE at ha
      unfold Ram.B2_S0; omega
    exact (app _ ha).trans (same _ ne)

private def survives (sp a : Nat) : Prop := Sample.extFrame sp a ∨ ExtDispatch.live a

private theorem slow_keeps {a : Nat} (h : survives sp a) : ExtSlow.frame sp a := by
  unfold survives Sample.extFrame ExtDispatch.live Ram.CH_PEND_LEN at h
  unfold ExtSlow.frame; omega

private theorem bulk_keeps {a : Nat} (hi : sp + 6 < 42) (h : survives sp a) : ExtBulk.frame a := by
  unfold survives Sample.extFrame ExtDispatch.live Ram.CALL_STACK_BASE Ram.CH_PEND_LEN
    StdRam.APP_BASE at h
  unfold ExtBulk.frame Ram.CH_TMP0 Ram.CH_TMP1 Ram.BLK_TOTAL_BYTES Ram.B2_NEXT_H
    Ram.BLK_LAST_H Ram.BLK_DOM_OR_HPREV
  omega

private theorem step_keeps {a : Nat} (hi : sp + 6 < 42) (h : survives sp a) :
    ExtDispatch.stepFrame a := by
  unfold survives Sample.extFrame ExtDispatch.live Ram.CALL_STACK_BASE Ram.CH_PEND_LEN
    StdRam.APP_BASE at h
  unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0
  omega

private theorem resume_stream (rom : ExtSlice.Checked prog) (hi : sp + 6 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (small : rem + 1 < 2 ^ 32) (len : bs.length + 40 < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19706 19706
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell (rem + 1) ∧ s.mem base = x ∧ s.mem Ram.CH_DIRTY = cell 1 ∧
        ExtBulk.Aligned tape s.mem 14 bs)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base + 1) ∧
        u.mem Ram.CH_TMP1 = cell rem ∧ handle u.mem = handle s.mem ∧
        B2StreamInv tape u.mem 14 (bs ++ ExtSlow.bytes x) ∧
        MemAgreeOn (survives sp) s.mem u.mem) := by
  intro f s hp ⟨stack, ptr, num, input, dirty, state⟩ run
  obtain ⟨g, u, hg, hu, pu, ⟨mu, zero, count⟩, ru⟩ := ExtSlice.exec_test small rom.tail f s hp num run
  rw [ite_eq_right (Nat.succ_ne_zero rem)] at pu
  obtain ⟨j, v, hj, hv, pv, ⟨ra, cur, left, arg, step, _⟩, rv⟩ :=
    ExtDispatch.exec_step (Nat.succ_pos rem) small low ord rom.dispatch.tailStep
      g u pu ⟨zero, count, by rw [mu, ptr]⟩ ru
  rw [mu] at arg step
  have aligned : ExtBulk.Aligned tape v.mem 14 bs := by
    apply state.keep
    intro a _ high
    exact step _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)
  obtain ⟨k', w, hk, hw, pw, ⟨sw, cost, stream, app⟩, rw'⟩ :=
    ExtDispatch.exec_aligned (ret := 19725) (dom := 14) (v := x) rom.dispatch hi
      (by decide) len j v pv
      ⟨ra, (step _ (by unfold ExtDispatch.stepFrame; decide)).trans stack,
        arg.trans input, (step _ (by unfold ExtDispatch.stepFrame; decide)).trans dirty, aligned⟩ rv
  obtain ⟨l, t, hl, ht, pt, et, rt⟩ :=
    exec_jmp (target := 19706) (by decide) rom.tailBack k' w pw trivial rw'
  have cost' : handle w.mem = handle s.mem := by
    unfold handle
    rw [cost, step _ (by unfold ExtDispatch.stepFrame; decide)]
  refine ⟨l, t, by omega, by omega, pt, ?_, rt⟩
  rw [et]
  exact ⟨sw, (app _ (.inr (.inl (by decide)))).trans cur,
    (app _ (.inr (.inl (by decide)))).trans left, cost', stream,
    fun a ha => (app _ (slow_keeps ha)).trans (step _ (step_keeps hi ha))⟩

/-- Generalized bulk guard, flush, 16-element direct feeds, and stream resumption (`19090..19706`),
valid for any `NextRestart.Collecting` state at a 128-byte boundary (`BLK_WORD_IDX = 16`) and
`xs.length ≤ 4096` (at most `255` chunks × `130` + `26` flush = `33176` handles). -/
theorem exec_long (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (bound : xs.length ≤ 4096)
    (len : (NextRestart.header r c ++ seen).length + 40 * xs.length < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19090 19706
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell xs.length ∧
        ExtSlice.Cells s.mem base xs ∧ s.mem Ram.BLK_WORD_IDX = cell 16 ∧
        8 * (handle s.mem + 33176) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => ∃ used tail : List GoldilocksExt5,
        xs = used ++ tail ∧ tail.length ≤ 16 ∧
        u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base + used.length) ∧
        u.mem Ram.CH_TMP1 = cell tail.length ∧ ExtSlice.Cells u.mem (base + used.length) tail ∧
        handle u.mem ≤ handle s.mem + 33176 ∧
        NextRestart.Collecting tape u.mem c r (seen ++ used.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨zero, stack, ptr, num, data, index, room, state⟩ run
  have small : xs.length < 2 ^ 32 := by omega
  obtain ⟨g, u, hg, hu, pu, ⟨mu, zu⟩, ru⟩ := bulk_choice rom small f s hp ⟨zero, num⟩ run
  by_cases short : xs.length < 17
  · rw [ite_eq_left short] at pu
    refine ⟨g, u, hg, hu, pu, ⟨[], xs, rfl, by omega, ?_⟩, ru⟩
    rw [mu, List.flatMap_nil, List.append_nil]
    exact ⟨stack, ptr, num, data, by omega, state, memAgreeOn_refl⟩
  rw [ite_eq_right short] at pu
  have more : 17 ≤ xs.length := Nat.le_of_not_gt short
  obtain ⟨j, v, hj, hv, pv, ⟨sv, cost, aligned, keep⟩, rv⟩ :=
    start_bulk (bs := NextRestart.header r c ++ seen) rom lo hi g u pu
      ⟨zu more, mu ▸ stack, mu ▸ index, by rw [mu]; omega, mu ▸ state.stream⟩ ru
  rw [mu] at cost keep
  have preserved : MemAgreeOn (Sample.extFrame sp) s.mem v.mem :=
    fun a ha => keep a (slow_keeps (.inl ha))
  obtain ⟨k', w, hk, hw, pw, ⟨used, tail, parts, done, pos, limit, cur, left, read, spent, next, same⟩, rw'⟩ :=
    ExtBulk.exec_bulk (dom := 14) (bs := NextRestart.header r c ++ seen) (by omega) small low span
      len rom.bulk j v pv
      ⟨(keep _ (.inr (.inl (by decide)))).trans ptr,
        (keep _ (.inr (.inl (by decide)))).trans num, data.keep low preserved,
        by change 8 * (handle v.mem + 130 * ((xs.length - 1) / 16)) + 8 < _; omega, aligned⟩ rv
  change handle w.mem = handle v.mem + 130 * ((xs.length - 1) / 16) at spent
  have before : MemAgreeOn (survives sp) s.mem w.mem :=
    fun a ha => (same a (bulk_keeps hi ha)).trans (keep a (slow_keeps ha))
  have sw := (same _ (by unfold ExtBulk.frame; decide)).trans sv
  have dirty := (before _ (.inr (by unfold ExtDispatch.live; decide))).trans state.dirty
  cases tail with
  | nil => simp at pos
  | cons x' rest =>
    have count : xs.length = used.length + (rest.length + 1) := by
      rw [parts, List.length_append, List.length_cons]
    have low' : StdRam.APP_BASE ≤ base + used.length := by omega
    have read' : ExtSlice.Cells w.mem (base + used.length) (x' :: rest) := read
    rw [List.length_cons] at limit
    obtain ⟨l, t, hl, ht, pt, ⟨st, cur', left', charge, stream, saved⟩, rt⟩ :=
      resume_stream (x := x') (rem := rest.length)
        (bs := (NextRestart.header r c ++ seen) ++ used.flatMap ExtSlow.bytes)
        rom hi low' (by omega) (by omega)
        (by rw [List.length_append, ExtSlice.payload_length]; omega)
        k' w pw ⟨sw, cur, left, read'.head, dirty, next⟩ rw'
    have after := memAgreeOn_trans before saved
    refine ⟨l, t, by omega, by omega, pt,
      ⟨used ++ [x'], rest, ?_, by omega, st, ?_, left', ?_, by omega, ?_,
        fun a ha => after a (.inl ha)⟩, rt⟩
    · rw [List.append_assoc]; exact parts
    · rw [List.length_append, ← Nat.add_assoc]; exact cur'
    · rw [List.length_append, ← Nat.add_assoc]
      exact read'.tail low' (sp := sp) (fun a ha => saved a (.inl ha))
    · apply keep_collecting_live state (fun a ha => after a (.inr ha))
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc] at stream ⊢
      exact stream

/-- Generalized suffix (`19090..19726`) combining bulk streaming and the final scalar tail,
for any `NextRestart.Collecting` at a 128-byte boundary and `xs.length ≤ 4096` (`≤ 49816` handles). -/
theorem exec_suffix (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (bound : xs.length ≤ 4096)
    (len : (NextRestart.header r c ++ seen).length + 40 * xs.length < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19090 19726
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell xs.length ∧
        ExtSlice.Cells s.mem base xs ∧ s.mem Ram.BLK_WORD_IDX = cell 16 ∧
        8 * (handle s.mem + 49816) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem + 49816 ∧
        NextRestart.Collecting tape u.mem c r (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨zero, stack, ptr, num, data, index, room, state⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨used, tail, eq, small, st, cur, left, rest, cost, mid, keep⟩, rt⟩ :=
    exec_long (c := c) (r := r) rom lo hi low span bound len f s hp
      ⟨zero, stack, ptr, num, data, index, room_of_le (Nat.add_le_add_left (by decide) _) room, state⟩ run
  have total := congrArg List.length eq
  rw [List.length_append] at total
  have lenT : (NextRestart.header r c ++ (seen ++ used.flatMap ExtSlow.bytes)).length +
      40 * tail.length < 2 ^ 32 := by
    rw [List.length_append, List.length_append, ExtSlice.payload_length] at *
    omega
  obtain ⟨k', u, hk, hu, pu, ⟨su, _, _, spent, final, agree⟩, ru⟩ :=
    exec_tail (xs := tail) (base := base + used.length) (r := r) rom lo hi (by omega) (by omega)
      small lenT g t pt ⟨st, cur, left, rest, room_of_le (by omega) room, mid⟩ rt
  refine ⟨k', u, hk.trans hg, ht.trans hu, pu, ⟨su, by omega, ?_, memAgreeOn_trans keep agree⟩, ru⟩
  rw [eq, List.flatMap_append, ← List.append_assoc]
  exact final

/-! ## 3. Generalized Alignment Loop from `NextRestart.Collecting` (Word-Aligned) -/

private theorem collecting_route_aligned (rom : ExtSlice.Checked prog)
    (aligned : seen.length % 8 = 0) (pos : 0 < rem) (small : rem < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19060
      (if (72 + seen.length) % 128 = 0 then 19090 else 19073)
      (fun s => s.mem Ram.CH_TMP1 = cell rem ∧ NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧
        ((72 + seen.length) % 128 = 0 → u.mem Ram.BLK_WORD_IDX = cell 16)) := by
  intro f s hp ⟨num, state⟩ run
  have hLen : (NextRestart.header r c ++ seen).length = 72 + seen.length := by
    rw [List.length_append, NextRestart.header_length]
  have hPos : 0 < 72 + seen.length := by omega
  have hAl : (72 + seen.length) % 8 = 0 := by omega
  obtain ⟨hMod0, hWPos, hWLe, hW16⟩ := pending_word_props hPos hAl
  have idx : s.mem Ram.BLK_WORD_IDX = cell (pending (72 + seen.length) / 8) := by
    have := state.stream.2.2.2.2.2.1; rw [hLen] at this; exact this
  have off : s.mem Ram.BLK_BYTE_IN_WORD = cell 0 := by
    have := state.stream.2.2.2.2.2.2.1; rw [hLen] at this; change _ = cell (pending _ % 8) at this
    rwa [hMod0] at this
  obtain ⟨g, t, hg, ht, pt, ⟨mem, zt, _⟩, rt⟩ := ExtSlice.exec_test small rom.align f s hp num run
  rw [ite_eq_right (Nat.ne_of_gt pos)] at pt
  obtain ⟨j, u, hj, hu, pu, ⟨mu, zu, _⟩, ru⟩ :=
    ExtSlice.exec_zero (a := Ram.CH_DIRTY) (n := 1) (dst := 19073)
      (by decide) (by decide) (by decide) rom.dirty g t pt ⟨zt, by rw [mem, state.dirty]⟩ rt
  obtain ⟨l, y, hl, hy, py, ⟨my, zy⟩, ry⟩ :=
    exec_byte_zero rom j u pu ⟨zu, by rw [mu, mem, off]⟩ ru
  obtain ⟨i, z, hi, hz, pz, ⟨mz, zz, value⟩, rz⟩ :=
    ExtSlice.exec_zero (a := Ram.BLK_WORD_IDX) (n := pending (72 + seen.length) / 8) (dst := 19090)
      (by decide) (hWLe.trans_lt (by decide)) (by decide) rom.index
      l y py ⟨zy, by rw [my, mu, mem, idx]⟩ ry
  rw [ite_eq_right (Nat.ne_of_gt hWPos)] at pz
  obtain ⟨n, q, hn, hq, pq, ⟨mq, zq⟩, rq⟩ :=
    exec_full rom hWLe i z pz ⟨zz, value⟩ rz
  rw [if_congr hW16 rfl rfl] at pq
  have hm : q.mem = s.mem := mq.trans (mz.trans (my.trans (mu.trans mem)))
  exact ⟨n, q, by omega, by omega, pq, ⟨hm, zq, fun h128 => by rw [hm, idx, hW16.mpr h128]⟩, rq⟩

private theorem collecting_step_from_19073 (rom : ExtSlice.Checked prog)
    (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (pos : 0 < rem) (small : rem < 2 ^ 32)
    (len : (NextRestart.header r c ++ seen).length + 40 < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19073 19060
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell rem ∧ s.mem base = x ∧
        8 * (handle s.mem + 1040) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base + 1) ∧
        u.mem Ram.CH_TMP1 = cell (rem - 1) ∧ handle u.mem ≤ handle s.mem + 1040 ∧
        NextRestart.Collecting tape u.mem c r (seen ++ ExtSlow.bytes x) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨zt, stack, ptr, num, value, budget, state⟩ run
  obtain ⟨j, u, hj, hu, pu, ⟨mu, zu, _, read, _⟩, ru⟩ :=
    ReadState.get_zero (a := Ram.CH_TMP1) (by decide) rom.load f s hp zt run
  obtain ⟨l, w, hl, hw, pw, ⟨ra, cur, left, arg, same, _⟩, rw'⟩ :=
    ExtDispatch.exec_step pos small low ord rom.dispatch.alignStep j u pu
      ⟨zu, by rw [read, num]; rfl, by rw [mu, ptr]⟩ ru
  rw [mu] at arg same
  have sw := (same Ram.SP (by unfold ExtDispatch.stepFrame; decide)).trans stack
  have cost : handle w.mem = handle s.mem := by
    unfold handle; rw [same _ (by unfold ExtDispatch.stepFrame; decide)]
  obtain ⟨i, y, hi', hy, py, ⟨sy, spent, stream, kept⟩, ry⟩ :=
    ExtDispatch.exec_dirty (v := x) (dom := 14) (ret := 19089) rom.dispatch lo hi
      (by decide) len l w pw
      ⟨ra, sw, arg.trans value, (same _ (by unfold ExtDispatch.stepFrame; decide)).trans state.dirty,
        by change 8 * (handle w.mem + 1040) + 8 < _; rw [cost]; exact budget,
        ExtDispatch.keep_stream state.stream same⟩ rw'
  obtain ⟨a, z, ha, hz, pz, ez, rz⟩ := exec_jmp (target := 19060) (by decide) rom.back i y py trivial ry
  have mz : z.mem = y.mem := by rw [ez]
  change handle y.mem ≤ handle w.mem + 1040 at spent
  rw [cost] at spent
  refine ⟨a, z, by omega, by omega, pz, ?_, rz⟩
  dsimp only
  rw [mz]
  refine ⟨sy, (kept _ (.inr (.inl (by decide)))).trans cur,
    (kept _ (.inr (.inl (by decide)))).trans left, spent, ?_, ?_⟩
  · apply keep_collecting_live state
    · intro addr haddr
      unfold ExtDispatch.live Ram.CH_PEND_LEN at haddr
      exact (kept addr (.inr (.inl (by omega)))).trans
        (same addr (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))
    · rw [← List.append_assoc]; exact stream
  · intro addr h
    have pres : ExtSlow.frame sp addr := by
      rcases h with st' | app
      · exact .inl st'
      · exact .inr (.inr (.inr app))
    exact (kept addr pres).trans (same addr (by
      unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at h
      unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))

private theorem collecting_prefix_aligned (rom : ExtSlice.Checked prog)
    (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (ys zs : List GoldilocksExt5)
    (aligned : seen.length % 8 = 0)
    (before : ∀ j < ys.length, (72 + seen.length + 40 * j) % 128 ≠ 0)
    (hit : 0 < zs.length → (72 + seen.length + 40 * ys.length) % 128 = 0)
    (bound : ys.length + zs.length ≤ 4096)
    (low : StdRam.APP_BASE ≤ base) (span : base + (ys.length + zs.length) < Goldilocks.order)
    (len : (NextRestart.header r c ++ seen).length + 40 * (ys.length + zs.length) < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19060 (if zs.length = 0 then 19726 else 19090)
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell (ys.length + zs.length) ∧ ExtSlice.Cells s.mem base (ys ++ zs) ∧
        8 * (handle s.mem + 1040 * ys.length) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem Ram.SP = cell sp ∧
        u.mem Ram.CH_TMP0 = cell (base + ys.length) ∧ u.mem Ram.CH_TMP1 = cell zs.length ∧
        ExtSlice.Cells u.mem (base + ys.length) zs ∧
        (0 < zs.length → u.mem Ram.BLK_WORD_IDX = cell 16) ∧
        handle u.mem ≤ handle s.mem + 1040 * ys.length ∧
        NextRestart.Collecting tape u.mem c r (seen ++ ys.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  induction ys generalizing base seen with
  | nil =>
    intro f s hp ⟨stack, ptr, num, data, _, state⟩ run
    rw [List.length_nil, Nat.zero_add] at num
    by_cases empty : zs.length = 0
    · obtain ⟨g, t, hg, ht, pt, ⟨mt, zt, _⟩, rt⟩ :=
        ExtSlice.exec_test (by omega) rom.align f s hp num run
      rw [ite_eq_left empty] at pt ⊢
      refine ⟨g, t, hg, ht, pt, ?_, rt⟩
      dsimp only; rw [mt, List.flatMap_nil, List.append_nil]
      exact ⟨zt, stack, ptr, num, data, by omega, le_rfl, state, memAgreeOn_refl⟩
    · have pos : 0 < zs.length := Nat.pos_of_ne_zero empty
      have h128 : (72 + seen.length) % 128 = 0 := by simpa using hit pos
      obtain ⟨g, t, hg, ht, pt, ⟨mt, zt, idx⟩, rt⟩ :=
        collecting_route_aligned (c := c) (r := r) rom aligned pos (by omega)
          f s hp ⟨num, state⟩ run
      rw [ite_eq_left h128] at pt
      rw [ite_eq_right empty]
      rw [mt] at idx
      refine ⟨g, t, hg, ht, pt, ?_, rt⟩
      dsimp only; rw [mt, List.flatMap_nil, List.append_nil]
      exact ⟨zt, stack, ptr, num, data, fun _ => idx h128, le_rfl, state, memAgreeOn_refl⟩
  | cons v ys ih =>
    rw [List.length_cons] at bound span len
    intro f s hp ⟨stack, ptr, num, data, room, state⟩ run
    rw [List.length_cons] at num room
    have hNe : (72 + seen.length) % 128 ≠ 0 := by
      simpa using before 0 (Nat.succ_pos _)
    obtain ⟨g, t, hg, ht, pt, ⟨mt, zt, _⟩, rt⟩ :=
      collecting_route_aligned (c := c) (r := r) rom aligned (by omega) (by omega)
        f s hp ⟨num, state⟩ run
    rw [ite_eq_right hNe] at pt
    have len1 : (NextRestart.header r c ++ seen).length + 40 < 2 ^ 32 := by omega
    obtain ⟨j, u, hj, hu, pu, ⟨su, cur, left, cost, dirty, keep⟩, ru⟩ :=
      collecting_step_from_19073 (base := base) (c := c) (r := r) (seen := seen)
        (rem := ys.length + 1 + zs.length) (x := v) rom lo hi low (by omega) (by omega) (by omega)
        len1 g t pt
        (by dsimp only; rw [mt]; exact ⟨zt, stack, ptr, num, data.head, room_of_le (by omega) room, state⟩) rt
    rw [mt] at cost keep
    rw [show ys.length + 1 + zs.length - 1 = ys.length + zs.length by omega] at left
    have hSeen' : (seen ++ ExtSlow.bytes v).length = seen.length + 40 := by
      rw [List.length_append, ExtSlow.bytes_length]
    obtain ⟨k', w, hk, hw, pw, ⟨zw, sw, endPtr, endNum, rest, idx, spent, done, app⟩, rw'⟩ :=
      ih (base := base + 1) (seen := seen ++ ExtSlow.bytes v)
        (by omega)
        (fun j' hj' => by
          rw [hSeen', show 72 + (seen.length + 40) + 40 * j' = 72 + seen.length + 40 * (j' + 1) by omega]
          exact before (j' + 1) (by simp; omega))
        (fun hz => by
          rw [hSeen', show 72 + (seen.length + 40) + 40 * ys.length =
            72 + seen.length + 40 * (ys.length + 1) by omega]
          exact hit hz)
        (by omega) (by omega) (by omega)
        (by rw [List.length_append, hSeen']; rw [List.length_append] at len; omega)
        j u pu ⟨su, cur, left, data.tail low keep, room_of_le (by omega) room, dirty⟩ ru
    refine ⟨k', w, by omega, by omega, pw, ?_, rw'⟩
    dsimp only
    rw [List.length_cons, show base + (ys.length + 1) = base + 1 + ys.length by omega,
      List.flatMap_cons, ← List.append_assoc]
    exact ⟨zw, sw, endPtr, endNum, rest, idx, by omega, done, memAgreeOn_trans keep app⟩

/-- Complete execution of `sub_h3_v7ch_obs_ext5_slice` (`19040..ret`) starting from any word-aligned
`NextRestart.Collecting` state (`seen.length % 8 = 0`), for ANY slice of length `≤ 4096`
(including empty slices). Consumes at most `65416` BLAKE2b handles. -/
theorem exec_slice_collecting (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (bound : xs.length ≤ 4096) (retOrd : ret < Goldilocks.order)
    (aligned : seen.length % 8 = 0)
    (len : (NextRestart.header r c ++ seen).length + 40 * xs.length < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        ExtSlice.Cells s.mem base xs ∧ 8 * (handle s.mem + 65416) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem + 65416 ∧
        NextRestart.Collecting tape u.mem c r (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  let k0 := alignSteps (72 + seen.length)
  have hk0Lt : k0 < 16 := alignSteps_lt _
  let ys := xs.take k0
  let zs := xs.drop k0
  have split : ys ++ zs = xs := List.take_append_drop k0 xs
  have total : ys.length + zs.length = xs.length := by rw [← List.length_append, split]
  have ysLe : ys.length ≤ k0 := by simp [ys]
  have zsLen : zs.length = xs.length - k0 := List.length_drop
  intro f s hp ⟨ra, stack, arg0, arg1, data, room, state⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨st, slot, ptr, num, init, midKeep, app0⟩, rt⟩ :=
    exec_enter_raw (ret := ret) (base := base) (rem := xs.length) rom lo (by omega)
      f s hp ⟨ra, stack, arg0, arg1⟩ run
  have stateT : NextRestart.Collecting tape t.mem c r seen :=
    keep_collecting_live state
      (fun a ha => midKeep a (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; omega)
        (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; omega)
        (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))
      (unchanged state.stream (fun a loA hiA => midKeep a loA (by omega)
        (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)))
  obtain ⟨j, u, hj, hu, pu, ⟨zu, su, cur, left, cells, idx, spent, mid, keep1⟩, ru⟩ :=
    collecting_prefix_aligned (sp := sp + 1) (base := base) (seen := seen) (c := c) (r := r)
      rom (by omega) (by omega) ys zs aligned
      (fun j' hj' => alignSteps_ne_before (by omega) (hj'.trans_le ysLe))
      (fun hz => by
        have hEq : ys.length = k0 := by simp only [ys, List.length_take]; omega
        rw [hEq]; exact alignSteps_hit (by omega))
      (by omega) low (by omega) (by omega) g t pt
      ⟨st, ptr, by rw [total, num], by rw [split]; exact data.keep low app0,
        by rw [init]; exact room_of_le (by omega) room, stateT⟩ rt
  have savedSlot : u.mem sp = cell ret :=
    (keep1 sp (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)).trans slot
  have frame01 : MemAgreeOn (Sample.extFrame sp) s.mem u.mem :=
    memAgreeOn_trans app0 (memAgreeOn_mono (fun a ha => by
      unfold Sample.extFrame at ha ⊢; omega) keep1)
  rw [init] at spent
  by_cases empty : zs.length = 0
  · rw [ite_eq_left empty] at pu
    have hys : ys = xs := by
      have : zs = [] := List.length_eq_zero_iff.mp empty
      simpa [this] using split
    rw [hys] at mid
    obtain ⟨k', w, hk, hw, pw, ⟨sw, cost, final, app2⟩, rw'⟩ :=
      exec_done_collecting (c := c) (r := r) rom lo (by omega) retOrd j u pu ⟨su, savedSlot, mid⟩ ru
    exact ⟨k', w, by omega, by omega, pw,
      ⟨sw, by omega, final, memAgreeOn_trans frame01 app2⟩, rw'⟩
  · rw [ite_eq_right empty] at pu
    have posZ : 0 < zs.length := Nat.pos_of_ne_zero empty
    have lenSuf : (NextRestart.header r c ++ (seen ++ ys.flatMap ExtSlow.bytes)).length +
        40 * zs.length < 2 ^ 32 := by
      rw [List.length_append, List.length_append, ExtSlice.payload_length] at *
      omega
    obtain ⟨k', w, hk, hw, pw, ⟨sw, cost, stream, app2⟩, rw'⟩ :=
      exec_suffix (xs := zs) (sp := sp + 1) (base := base + ys.length) (r := r)
        rom (by omega) (by omega) (by omega) (by omega) (by omega) lenSuf j u pu
        ⟨zu, su, cur, left, cells, idx posZ, room_of_le (by omega) room, mid⟩ ru
    rw [List.append_assoc, ← List.flatMap_append, split] at stream
    have savedSlot' : w.mem sp = cell ret :=
      (app2 sp (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)).trans savedSlot
    obtain ⟨l, z, hl, hz, pz, ⟨sz, doneCost, final, app3⟩, rz⟩ :=
      exec_done_collecting (c := c) (r := r) rom lo (by omega) retOrd k' w pw ⟨sw, savedSlot', stream⟩ rw'
    have frame12 : MemAgreeOn (Sample.extFrame sp) u.mem w.mem :=
      memAgreeOn_mono (fun a ha => by unfold Sample.extFrame at ha ⊢; omega) app2
    exact ⟨l, z, by omega, by omega, pz,
      ⟨sz, by omega, final, memAgreeOn_trans (memAgreeOn_trans frame01 frame12) app3⟩, rz⟩

/-! ## 4. Generalized Unaligned `NextRestart.Collecting` (`seen.length % 8 ≠ 0`) -/

private theorem collecting_loop_unaligned (rom : ExtSlice.Checked prog)
    (lo : 10 ≤ sp) (hi : sp + 6 < 42)
    (unaligned : seen.length % 8 ≠ 0)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (small : xs.length < 2 ^ 32)
    (len : (NextRestart.header r c ++ seen).length + 40 * xs.length < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19060 19726
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell xs.length ∧ ExtSlice.Cells s.mem base xs ∧
        8 * (handle s.mem + 1040 * xs.length) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem + 1040 * xs.length ∧
        NextRestart.Collecting tape u.mem c r (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  induction xs generalizing base seen with
  | nil =>
    intro f s hp ⟨stack, _, num, _, _, state⟩ run
    obtain ⟨g, t, hg, ht, pt, ⟨mt, _, _⟩, rt⟩ :=
      ExtSlice.exec_test (rem := 0) (by decide) rom.align f s hp num run
    refine ⟨g, t, hg, ht, pt, ?_, rt⟩
    dsimp only; rw [mt, List.flatMap_nil, List.append_nil]
    exact ⟨stack, le_rfl, state, memAgreeOn_refl⟩
  | cons v xs ih =>
    rw [List.length_cons] at span small len
    intro f s hp ⟨stack, ptr, num, data, room, state⟩ run
    rw [List.length_cons] at num room
    have hLen : (NextRestart.header r c ++ seen).length = 72 + seen.length := by
      rw [List.length_append, NextRestart.header_length]
    have ⟨_, _, hMod, _⟩ := pending_props (n := 72 + seen.length) (by omega)
    have hOff : s.mem Ram.BLK_BYTE_IN_WORD = cell (seen.length % 8) := by
      have := state.stream.2.2.2.2.2.2.1
      rw [hLen] at this
      change _ = cell (pending (72 + seen.length) % 8) at this
      rw [hMod, show (72 + seen.length) % 8 = seen.length % 8 by omega] at this
      exact this
    obtain ⟨g, t, hg, ht, pt, ⟨mt, zt, _⟩, rt⟩ :=
      ExtSlice.exec_test small rom.align f s hp num run
    rw [ite_eq_right (Nat.succ_ne_zero _)] at pt
    obtain ⟨j, u, hj, hu, pu, ⟨mu, zu, _⟩, ru⟩ :=
      ExtSlice.exec_zero (a := Ram.CH_DIRTY) (n := 1) (dst := 19073)
        (by decide) (by decide) (by decide) rom.dirty g t pt ⟨zt, by rw [mt, state.dirty]⟩ rt
    obtain ⟨l, y, hl, hy, py, ⟨my, zy⟩, ry⟩ :=
      exec_byte_nz (b := seen.length % 8) rom (Nat.pos_of_ne_zero unaligned) (Nat.mod_lt _ (by decide))
        j u pu ⟨zu, by rw [mu, mt, hOff]⟩ ru
    have hm : y.mem = s.mem := my.trans (mu.trans mt)
    obtain ⟨i, w, hi', hw, pw, ⟨sw, cur, left, cost, dirty, keep⟩, rw'⟩ :=
      collecting_step_from_19073 (base := base) (c := c) (r := r) (seen := seen)
        (rem := xs.length + 1) (x := v)
        rom lo hi low (by omega) (Nat.succ_pos _) small (by omega) l y py
        (by dsimp only; rw [hm]; exact ⟨zy, stack, ptr, num, data.head, room_of_le (by omega) room, state⟩) ry
    rw [hm] at cost keep
    rw [show xs.length + 1 - 1 = xs.length by omega] at left
    obtain ⟨a, z, ha, hz, pz, ⟨sz, spent, final, app⟩, rz⟩ :=
      ih (base := base + 1) (seen := seen ++ ExtSlow.bytes v)
        (by rw [List.length_append, ExtSlow.bytes_length]; omega)
        (by omega) (by omega) (by omega)
        (by rw [List.length_append, List.length_append, ExtSlow.bytes_length] at *; omega)
        i w pw ⟨sw, cur, left, data.tail low keep, room_of_le (by omega) room, dirty⟩ rw'
    refine ⟨a, z, by omega, by omega, pz, ⟨sz, by rw [List.length_cons]; omega, ?_, memAgreeOn_trans keep app⟩, rz⟩
    rw [List.flatMap_cons, ← List.append_assoc]; exact final

/-- Complete execution of `sub_h3_v7ch_obs_ext5_slice` (`19040..ret`) starting from an unaligned
`NextRestart.Collecting` state (`seen.length % 8 ≠ 0`). -/
theorem exec_slice_collecting_unaligned (rom : ExtSlice.Checked prog)
    (lo : 10 ≤ sp) (hi : sp + 9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (small : xs.length < 2 ^ 32) (retOrd : ret < Goldilocks.order)
    (unaligned : seen.length % 8 ≠ 0)
    (len : (NextRestart.header r c ++ seen).length + 40 * xs.length < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        ExtSlice.Cells s.mem base xs ∧
        8 * (handle s.mem + 1040 * xs.length) + 8 < Goldilocks.order ∧
        NextRestart.Collecting tape s.mem c r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem + 1040 * xs.length ∧
        NextRestart.Collecting tape u.mem c r (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ra, stack, arg0, arg1, data, room, state⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨st, slot, ptr, num, init, midKeep, app0⟩, rt⟩ :=
    exec_enter_raw (ret := ret) (base := base) (rem := xs.length) rom lo (by omega)
      f s hp ⟨ra, stack, arg0, arg1⟩ run
  have stateT : NextRestart.Collecting tape t.mem c r seen :=
    keep_collecting_live state
      (fun a ha => midKeep a (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; omega)
        (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; omega)
        (by unfold ExtDispatch.live Ram.CH_PEND_LEN at ha; unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))
      (unchanged state.stream (fun a loA hiA => midKeep a loA (by omega)
        (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)))
  obtain ⟨j, u, hj, hu, pu, ⟨su, spent, final, keep1⟩, ru⟩ :=
    collecting_loop_unaligned (sp := sp + 1) (base := base) (seen := seen) (c := c) (r := r)
      rom (by omega) (by omega) unaligned low span small len g t pt
      ⟨st, ptr, num, data.keep low app0, by rw [init]; exact room, stateT⟩ rt
  have savedSlot : u.mem sp = cell ret :=
    (keep1 sp (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)).trans slot
  obtain ⟨k', w, hk, hw, pw, ⟨sw, doneCost, out, app2⟩, rw'⟩ :=
    exec_done_collecting (c := c) (r := r) rom lo (by omega) retOrd j u pu ⟨su, savedSlot, final⟩ ru
  have frame01 : MemAgreeOn (Sample.extFrame sp) s.mem u.mem :=
    memAgreeOn_trans app0 (memAgreeOn_mono (fun a ha => by
      unfold Sample.extFrame at ha ⊢; omega) keep1)
  exact ⟨k', w, by omega, by omega, pw,
    ⟨sw, by omega, out, memAgreeOn_trans frame01 app2⟩, rw'⟩

/-! ## 5. Generalized Clean Restart from `NextRestart.Ready` / `NextRestart.AfterDraw` -/

private theorem exec_first_ready (rom : ExtSlice.Checked prog)
    (smallR : r + 1 < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (pos : 0 < rem) (small : rem < 2 ^ 32) :
    ExecLeadsP prog pubIo memSize tape 19060 19060
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell rem ∧ s.mem base = x ∧
        8 * (handle s.mem + 2912) + 8 < Goldilocks.order ∧
        NextRestart.Ready tape s.mem c r)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base + 1) ∧
        u.mem Ram.CH_TMP1 = cell (rem - 1) ∧ handle u.mem ≤ handle s.mem + 2912 ∧
        NextRestart.Collecting tape u.mem c (r + 1) (ExtSlow.bytes x) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨stack, ptr, num, value, budget, state⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨mt, zt, _⟩, rt⟩ := ExtSlice.exec_test small rom.align f s hp num run
  rw [ite_eq_right (Nat.ne_of_gt pos)] at pt
  obtain ⟨j, u, hj, hu, pu, ⟨mu, zu, _⟩, ru⟩ :=
    ExtSlice.exec_zero (a := Ram.CH_DIRTY) (n := 0) (dst := 19073)
      (by decide) (by decide) (by decide) rom.dirty g t pt ⟨zt, by rw [mt, state.dirty]⟩ rt
  obtain ⟨l, v, hl, hv, pv, ⟨mv, zv, _, read, _⟩, rv⟩ :=
    ReadState.get_zero (a := Ram.CH_TMP1) (by decide) rom.load j u pu zu ru
  have hm : v.mem = s.mem := mv.trans (mu.trans mt)
  obtain ⟨i, w, hi', hw, pw, ⟨ra, cur, left, arg, same, _⟩, rw'⟩ :=
    ExtDispatch.exec_step pos small low ord rom.dispatch.alignStep l v pv
      ⟨zv, by rw [read, mu, mt, num]; rfl, by rw [hm, ptr]⟩ rv
  rw [hm] at arg same
  have sw := (same Ram.SP (by unfold ExtDispatch.stepFrame; decide)).trans stack
  have cost : handle w.mem = handle s.mem := by
    unfold handle; rw [same _ (by unfold ExtDispatch.stepFrame; decide)]
  obtain ⟨a, y, ha, hy, py, ⟨sy, spent, next, kept⟩, ry⟩ :=
    NextRestart.exec_ready (v := x) (c := c) (r := r) (ret := 19089)
      rom.dispatch smallR lo hi (by decide) i w pw
      ⟨ra, sw, arg.trans value, keep_ready_step state same,
        by change 8 * (handle w.mem + 2912) + 8 < _; rw [cost]; exact budget⟩ rw'
  obtain ⟨b, z, hb, hz, pz, ez, rz⟩ := exec_jmp (target := 19060) (by decide) rom.back a y py trivial ry
  have mz : z.mem = y.mem := by rw [ez]
  change handle y.mem ≤ handle w.mem + 2912 at spent
  rw [cost] at spent
  refine ⟨b, z, by omega, by omega, pz, ?_, rz⟩
  dsimp only; rw [mz]
  refine ⟨sy, (kept _ (.inr (.inl rfl))).trans cur,
    (kept _ (.inr (.inr (.inl rfl)))).trans left, spent, next, ?_⟩
  intro addr h
  unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at h
  rw [kept _ (by unfold Restart.frame StdRam.APP_BASE; omega),
    same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)]

/-- Complete execution of `sub_h3_v7ch_obs_ext5_slice` (`19040..ret`) starting from any clean
`NextRestart.Ready tape s.mem c r` state (`r + 1 < Goldilocks.order`), for any nonempty slice
of length `0 < xs.length ≤ 4096`. Consumes at most `63128` BLAKE2b handles (`13312 + 49816`). -/
theorem exec_slice_ready (rom : ExtSlice.Checked prog)
    (smallR : r + 1 < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp + 9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (pos : 0 < xs.length) (bound : xs.length ≤ 4096) (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        ExtSlice.Cells s.mem base xs ∧ 8 * (handle s.mem + 63128) + 8 < Goldilocks.order ∧
        NextRestart.Ready tape s.mem c r)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem + 63128 ∧
        NextRestart.Collecting tape u.mem c (r + 1) (xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  cases xs with
  | nil => simp at pos
  | cons x0 rest =>
    rw [List.length_cons] at span bound
    let ys := rest.take 10
    let zs := rest.drop 10
    have split : ys ++ zs = rest := List.take_append_drop 10 rest
    have total : ys.length + zs.length = rest.length := by rw [← List.length_append, split]
    have ysLe : ys.length ≤ 10 := by simp [ys]
    have zsLen : zs.length = rest.length - 10 := List.length_drop
    intro f s hp ⟨ra, stack, arg0, arg1, data, room, state⟩ run
    obtain ⟨g, t, hg, ht, pt, ⟨st, slot, ptr, num, init, midKeep, app0⟩, rt⟩ :=
      exec_enter_raw (ret := ret) (base := base) (rem := rest.length + 1) rom lo (by omega)
        f s hp ⟨ra, stack, arg0, arg1⟩ run
    have readyT : NextRestart.Ready tape t.mem c r := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, state.empty, state.absorbDomain, state.squeezeDomain,
        state.round_eq⟩
      all_goals rw [midKeep _ (by decide) (by decide) (by unfold ExtDispatch.stepFrame; decide)]
      · exact state.absorb
      · exact state.squeeze
      · exact state.state
      · exact state.round
      · exact state.dirty
      · exact state.pending
    have dataT : ExtSlice.Cells t.mem base (x0 :: rest) := data.keep low app0
    obtain ⟨j, u, hj, hu, pu, ⟨su, cur1, left1, cost1, col1, keep1⟩, ru⟩ :=
      exec_first_ready (sp := sp + 1) (base := base) (rem := rest.length + 1) (x := x0)
        (c := c) (r := r) rom smallR (by omega) hi low (by omega) (Nat.succ_pos _) (by omega)
        g t pt ⟨st, ptr, num, dataT.head, by rw [init]; exact room_of_le (by omega) room, readyT⟩ rt
    rw [show rest.length + 1 - 1 = rest.length by omega] at left1
    rw [init] at cost1
    have hSeen1 : (ExtSlow.bytes x0).length = 40 := ExtSlow.bytes_length x0
    obtain ⟨k', v, hk, hv, pv, ⟨zv, sv, cur2, left2, cells2, idx2, cost2, col2, keep2⟩, rv⟩ :=
      collecting_prefix_aligned (sp := sp + 1) (base := base + 1) (seen := ExtSlow.bytes x0)
        (c := c) (r := r + 1) rom (by omega) (by omega) ys zs
        (by rw [hSeen1])
        (fun j' hj' => by
          rw [hSeen1]
          have : j' < 10 := hj'.trans_le ysLe
          omega)
        (fun hz => by
          rw [hSeen1]
          have hEq : ys.length = 10 := by simp only [ys, List.length_take]; omega
          rw [hEq])
        (by omega) (by omega) (by omega)
        (by rw [List.length_append, NextRestart.header_length, hSeen1]; omega)
        j u pu ⟨su, cur1, by rw [total, left1], by rw [split]; exact dataT.tail low keep1,
          room_of_le (by omega) room, col1⟩ ru
    have frame02 : MemAgreeOn (Sample.extFrame sp) s.mem v.mem :=
      memAgreeOn_trans app0 (memAgreeOn_mono (fun a ha => by
        unfold Sample.extFrame at ha ⊢; omega) (memAgreeOn_trans keep1 keep2))
    have savedSlot : v.mem sp = cell ret :=
      ((memAgreeOn_trans keep1 keep2) sp (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)).trans slot
    by_cases empty : zs.length = 0
    · rw [ite_eq_left empty] at pv
      have hys : ys = rest := by
        have : zs = [] := List.length_eq_zero_iff.mp empty
        simpa [this] using split
      rw [hys] at col2
      obtain ⟨l, w, hl, hw, pw, ⟨sw, doneCost, final, app3⟩, rw'⟩ :=
        exec_done_collecting (c := c) (r := r + 1) rom lo (by omega) retOrd
          k' v pv ⟨sv, savedSlot, col2⟩ rv
      refine ⟨l, w, by omega, by omega, pw, ⟨sw, by omega, ?_, memAgreeOn_trans frame02 app3⟩, rw'⟩
      rw [List.flatMap_cons]; exact final
    · rw [ite_eq_right empty] at pv
      have posZ : 0 < zs.length := Nat.pos_of_ne_zero empty
      have lenSuf : (NextRestart.header (r + 1) c ++ (ExtSlow.bytes x0 ++ ys.flatMap ExtSlow.bytes)).length +
          40 * zs.length < 2 ^ 32 := by
        rw [List.length_append, List.length_append, NextRestart.header_length, hSeen1,
          ExtSlice.payload_length]
        omega
      obtain ⟨l, w, hl, hw, pw, ⟨sw, cost3, stream3, app3⟩, rw'⟩ :=
        exec_suffix (xs := zs) (sp := sp + 1) (base := base + 1 + ys.length) (r := r + 1)
          rom (by omega) (by omega) (by omega) (by omega) (by omega) lenSuf k' v pv
          ⟨zv, sv, cur2, left2, cells2, idx2 posZ, room_of_le (by omega) room, col2⟩ rv
      rw [List.append_assoc, ← List.flatMap_append, split, ← List.flatMap_cons] at stream3
      have savedSlot' : w.mem sp = cell ret :=
        (app3 sp (.inl ⟨lo, .inl (Nat.lt_succ_self _)⟩)).trans savedSlot
      obtain ⟨n, z, hn, hz, pz, ⟨sz, doneCost, final, app4⟩, rz⟩ :=
        exec_done_collecting (c := c) (r := r + 1) rom lo (by omega) retOrd
          l w pw ⟨sw, savedSlot', stream3⟩ rw'
      have frame23 : MemAgreeOn (Sample.extFrame sp) v.mem w.mem :=
        memAgreeOn_mono (fun a ha => by unfold Sample.extFrame at ha ⊢; omega) app3
      exact ⟨n, z, by omega, by omega, pz,
        ⟨sz, by omega, final, memAgreeOn_trans (memAgreeOn_trans frame02 frame23) app4⟩, rz⟩

/-- Complete execution of `sub_h3_v7ch_obs_ext5_slice` (`19040..ret`) starting from any
`NextRestart.AfterDraw tape s.mem c r` state (`r + 1 < Goldilocks.order`), for any nonempty slice
of length `0 < xs.length ≤ 4096`. Consumes at most `63128` BLAKE2b handles. -/
theorem exec_slice_afterDraw (rom : ExtSlice.Checked prog)
    (smallR : r + 1 < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp + 9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (pos : 0 < xs.length) (bound : xs.length ≤ 4096) (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        ExtSlice.Cells s.mem base xs ∧ 8 * (handle s.mem + 63128) + 8 < Goldilocks.order ∧
        NextRestart.AfterDraw tape s.mem c r)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem + 63128 ∧
        NextRestart.Collecting tape u.mem c (r + 1) (xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ra, stack, arg0, arg1, data, room, draw⟩ run
  exact exec_slice_ready (c := c) (r := r) rom smallR lo hi low span pos bound retOrd
    f s hp ⟨ra, stack, arg0, arg1, data, room,
      ⟨draw.absorb, draw.squeeze, draw.state, draw.round, draw.dirty, draw.pending,
        draw.empty, draw.absorbDomain, draw.squeezeDomain, draw.round_eq⟩⟩ run

/-- Empty slice (`xs = []`) from `NextRestart.Ready` returns immediately without starting a round. -/
theorem exec_slice_ready_nil (rom : ExtSlice.Checked prog) (lo : 10 ≤ sp) (hi : sp + 1 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell 0 ∧
        NextRestart.Ready tape s.mem c r)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem ∧
        NextRestart.Ready tape u.mem c r ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ra, stack, arg0, arg1, state⟩ run
  obtain ⟨g, t, hg, ht, pt, ⟨st, slot, _, num, init, midKeep, app0⟩, rt⟩ :=
    exec_enter_raw (ret := ret) (base := base) (rem := 0) rom lo hi f s hp ⟨ra, stack, arg0, arg1⟩ run
  obtain ⟨j, u, hj, hu, pu, ⟨mu, _, _⟩, ru⟩ :=
    ExtSlice.exec_test (rem := 0) (by decide) rom.align g t pt num rt
  have readyU : NextRestart.Ready tape u.mem c r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, state.empty, state.absorbDomain, state.squeezeDomain,
      state.round_eq⟩
    all_goals rw [congrFun mu _, midKeep _ (by decide) (by decide) (by unfold ExtDispatch.stepFrame; decide)]
    · exact state.absorb
    · exact state.squeeze
    · exact state.state
    · exact state.round
    · exact state.dirty
    · exact state.pending
  obtain ⟨k', w, hk, hw, pw, ⟨sw, doneCost, out, app2⟩, rw'⟩ :=
    exec_done_ready (c := c) (r := r) rom lo hi retOrd j u pu
      ⟨by rw [mu]; exact st, by rw [mu]; exact slot, readyU⟩ ru
  refine ⟨k', w, by omega, by omega, pw, ⟨sw, ?_, out, ?_⟩, rw'⟩
  · rw [doneCost, show handle u.mem = handle t.mem by unfold handle; rw [mu], init]
  · exact fun a ha => (app2 a ha).trans ((congrFun mu a).trans (app0 a ha))

/-! ## 6. Challenger Transcript Bridges -/

theorem pending_observeAll_exts (c : V7Challenger) (xs : List GoldilocksExt5) :
    (v7BatchChallenger.observeAll ⟨c, true⟩ (xs.map .ext)).inner.pending.data.toList =
      c.pending.data.toList ++ xs.flatMap ExtSlow.bytes := by
  rw [Messages.pending_all _ rfl]
  change c.pending.data.toList ++ (xs.map _).flatMap Messages.bytesFor = _
  congr 1
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    exact congrArg (· ++ vs.flatMap ExtSlow.bytes) (Pins.ext_bytes v)

theorem pending_observeAll_exts_empty (c : V7Challenger) (xs : List GoldilocksExt5)
    (empty : c.pending = ByteArray.empty) :
    (v7BatchChallenger.observeAll ⟨c, true⟩ (xs.map .ext)).inner.pending.data.toList =
      xs.flatMap ExtSlow.bytes := by
  rw [pending_observeAll_exts, empty]
  rfl

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_tail

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_long

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_suffix

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_slice_collecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slice_collecting

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_slice_collecting_unaligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slice_collecting_unaligned

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_slice_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slice_ready

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_slice_afterDraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slice_afterDraw

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.exec_slice_ready_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slice_ready_nil

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSliceGen.pending_observeAll_exts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pending_observeAll_exts

end ExtSliceGen
end Cryptix.CertiWHIR.Exec.Hop3Rom
