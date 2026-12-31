import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase2Claims

/-! # Hop 3 Phase 3 challenger seed

The block at `whir-prover/src/hop3_v7_aggr_air.rs:3384–3419` writes
the 33-byte prefix, clears 56 cells, patches six low bytes from Phase 1
and calls `sub_ch_init_from_bytes`. The postcondition is at subroutine
entry. Execution of the subroutine and subsequent observations are separate.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

namespace Seed

private abbrev Mem := Nat → GoldilocksExt5

private inductive Source where
  | imm (n : Nat)
  | load (addr : Nat)
  deriving DecidableEq

private abbrev Store := Nat × Source

private def code (w : Store) : List VmInstr :=
  (match w.2 with
   | .imm n => [insMoviNat n]
   | .load a => emitLoadAbs a) ++ emitStoreR0Abs w.1

private def fixed : List UInt8 :=
  "multi-stark/v7".toUTF8.data.toList ++
    [1, 5, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 1]

private def stores : List Store :=
  (fixed.zipIdx.map fun (b, i) => (Hop3ProdRam.seedBytes + i, .imm b.toNat)) ++
  ((List.range 56).map fun i => (Hop3ProdRam.seedBytes + 33 + i, .imm 0)) ++
  ([Hop3ProdRam.pLb, Hop3ProdRam.pLfp, Hop3ProdRam.pMla,
    Hop3ProdRam.pNq, Hop3ProdRam.pCpow, Hop3ProdRam.pQpow].zipIdx.map fun (a, k) =>
      let slot := if k = 0 then 0 else k + 1
      (Hop3ProdRam.seedBytes + 33 + 8 * slot, .load a)) ++
  [(Ram.ARG0, .imm 14), (Ram.ARG1, .imm 15), (Ram.ARG2, .imm Hop3ProdRam.seedBytes),
   (Ram.ARG3, .imm 89)]

private def safe (w : Store) : Bool :=
  decide ((Ram.ARG0 ≤ w.1 ∧ w.1 ≤ Ram.ARG3) ∨
          (Hop3ProdRam.seedBytes ≤ w.1 ∧ w.1 < Hop3ProdRam.constX)) &&
  match w.2 with
  | .imm _ => true
  | .load a => decide (Hop3ProdRam.constX ≤ a ∧ a < Goldilocks.order)

private theorem safe_stores : stores.all safe = true := by decide

private theorem code_length : (stores.flatMap code).length = 606 := by decide

private def value (m : Mem) : Source → GoldilocksExt5
  | .imm n => GoldilocksExt5.embed (Goldilocks.ofNat n)
  | .load a => GoldilocksExt5.embed (m a).c0

/- A later patch supersedes the zero written during initialization. -/
private def sourceAt (a : Nat) : List Store → Option Source
  | [] => none
  | w :: rest =>
    match sourceAt a rest with
    | some x => some x
    | none => if a = w.1 then some w.2 else none

private def written (input initial : Mem) (ws : List Store) (a : Nat) : GoldilocksExt5 :=
  match sourceAt a ws with
  | none => initial a
  | some src => value input src

private theorem outside {ws : List Store} (ok : ws.all safe = true) (a : Nat)
    (args : ¬ (Ram.ARG0 ≤ a ∧ a ≤ Ram.ARG3))
    (seed : ¬ (Hop3ProdRam.seedBytes ≤ a ∧ a < Hop3ProdRam.constX)) :
    sourceAt a ws = none := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.1).1
    have ne : a ≠ w.1 := by
      intro eq
      subst a
      exact h.elim args seed
    simp only [sourceAt, ih ok.2, ne, ↓reduceIte]

private theorem exec_store {pc : Nat} {w : Store} (ok : safe w = true)
    (here : CodeAt prog pc (code w)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + (code w).length) (fun _ => True)
      (fun st st' => st'.step = st.step + (code w).length ∧ st'.r2 = st.r2 ∧
        st'.mem = memWrite st.mem w.1 (value st.mem w.2)) := by
  have dst : w.1 < Goldilocks.order := by
    have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    unfold Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes Hop3ProdRam.constX at h
    rw [gl_order_val]
    omega
  intro fuel st hpc _ run
  rcases w with ⟨addr, src⟩
  cases src with
  | imm n =>
    change CodeAt prog pc ([insMoviNat n] ++ emitStoreR0Abs addr) at here
    obtain ⟨f, u, hf, hu, pu, eu, ru⟩ := exec_moviNat n (codeAt_head here) fuel st hpc trivial run
    obtain ⟨g, v, hg, hv, pv, ev, rv⟩ := exec_emitStoreR0Abs dst
      (codeAt_append_right here) f u pu trivial ru
    exact ⟨g, v, hg.trans hf, hu.trans hv, pv, by rw [ev, eu]; exact ⟨rfl, rfl, rfl⟩, rv⟩
  | load a =>
    change CodeAt prog pc (emitLoadAbs a ++ emitStoreR0Abs addr) at here
    have src : Hop3ProdRam.constX ≤ a ∧ a < Goldilocks.order :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨f, u, hf, hu, pu, eu, ru⟩ := exec_emitLoadAbs src.2
      (codeAt_append_left here) fuel st hpc trivial run
    obtain ⟨g, v, hg, hv, pv, ev, rv⟩ := exec_emitStoreR0Abs dst
      (codeAt_append_right here) f u pu trivial ru
    exact ⟨g, v, hg.trans hf, hu.trans hv, pv, by rw [ev, eu]; exact ⟨rfl, rfl, rfl⟩, rv⟩

private theorem exec_stores {pc : Nat} {ws : List Store} (input : Mem)
    (ok : ws.all safe = true) (here : CodeAt prog pc (ws.flatMap code)) :
    ExecLeadsS prog pubIo memSize tape pc (pc + (ws.flatMap code).length)
      (fun st => ∀ a, Hop3ProdRam.constX ≤ a → st.mem a = input a)
      (fun st st' => st'.step = st.step + (ws.flatMap code).length ∧ st'.r2 = st.r2 ∧
        st'.mem = written input st.mem ws) := by
  induction ws generalizing pc with
  | nil =>
    intro fuel st hpc _ run
    exact ⟨fuel, st, le_rfl, le_rfl, hpc, ⟨rfl, rfl, rfl⟩, run⟩
  | cons w rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [List.flatMap_cons] at here
    rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]
    intro fuel st hpc src run
    obtain ⟨f, u, hf, hu, pu, ⟨su, r2u, mu⟩, ru⟩ :=
      exec_store ok.1 (codeAt_append_left here) fuel st hpc trivial run
    have agree : ∀ a, Hop3ProdRam.constX ≤ a → u.mem a = input a := by
      intro a ha
      have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.1).1
      rw [mu, memWrite_ne, src _ ha]
      unfold Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes Hop3ProdRam.constX at h
      unfold Hop3ProdRam.constX at ha
      omega
    obtain ⟨g, v, hg, hv, pv, ⟨sv, r2v, mv⟩, rv⟩ :=
      ih ok.2 (codeAt_append_right here) f u pu agree ru
    refine ⟨g, v, hg.trans hf.le, hu.le.trans hv, pv,
      ⟨by rw [sv, su, Nat.add_assoc], r2v.trans r2u, ?_⟩, rv⟩
    have val : value st.mem w.2 = value input w.2 := by
      cases h : w.2 with
      | imm => rfl
      | load a =>
        have hsafe := ok.1
        simp only [safe, h, Bool.and_eq_true, decide_eq_true_eq] at hsafe
        rw [value, value, src a hsafe.2.1]
    rw [mv, mu, val]
    funext a
    unfold written
    cases h : sourceAt a rest with
    | some x => simp only [sourceAt, h]
    | none =>
      by_cases eq : a = w.1
      · subst a
        simp only [sourceAt, h, ↓reduceIte, memWrite_same]
      · simp only [sourceAt, h, eq, ↓reduceIte, memWrite_ne eq]

private def word (s : Source) := s :: List.replicate 7 (Source.imm 0)

private def image : List Source :=
  fixed.map (fun b => .imm b.toNat) ++ word (.load Hop3ProdRam.pLb) ++ word (.imm 0) ++
    word (.load Hop3ProdRam.pLfp) ++ word (.load Hop3ProdRam.pMla) ++
    word (.load Hop3ProdRam.pNq) ++ word (.load Hop3ProdRam.pCpow) ++
    word (.load Hop3ProdRam.pQpow)

private def addresses := (List.range 89).map fun i => Hop3ProdRam.seedBytes + i

private theorem layout : addresses.map (fun a => sourceAt a stores) = image.map some := by
  decide +kernel

private theorem read_image {xs : List Nat} {ys : List Source} (mem : Mem)
    (h : xs.map (fun a => sourceAt a stores) = ys.map some) :
    xs.map (written mem mem stores) = ys.map (value mem) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, List.map_cons, ih h.2]
      simp only [written, h.1]

private def byte (b : UInt8) := GoldilocksExt5.embed (Goldilocks.ofNat b.toNat)

private theorem word_bytes {mem : Mem} {s : Source} {n : Nat}
    (val : value mem s = GoldilocksExt5.embed (Goldilocks.ofNat n)) (hn : n < 256) :
    (word s).map (value mem) = (Wire.encU64 n).map byte := by
  rw [word, List.map_cons, val, Wire.encU64, Wire.encLE, Nat.div_eq_of_lt hn, List.map_cons]
  have low : byte (UInt8.ofNat n) = GoldilocksExt5.embed (Goldilocks.ofNat n) := by
    unfold byte
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
  rw [low]
  rfl

private theorem seed_bytes (fri : FriParams) :
    (v7BatchSeedBytes 0 fri).data.toList =
      fixed ++ Wire.encU64 fri.logBlowup ++ Wire.encU64 0 ++ Wire.encU64 fri.logFinalPolyLen ++
      Wire.encU64 fri.maxLogArity ++ Wire.encU64 fri.numQueries ++ Wire.encU64 fri.commitPowBits ++
      Wire.encU64 fri.queryPowBits := by
  rw [v7BatchSeedBytes, ByteArray.data_append, Array.toList_append, List.toList_toArray]
  simp only [← List.append_assoc]
  rfl

private theorem read_seed {mem : Mem} {fri : FriParams} (h : Hop3FriRamInv mem fri) :
    addresses.map (written mem mem stores) = (v7BatchSeedBytes 0 fri).data.toList.map byte := by
  obtain ⟨lb, lfp, mla, nq, cp, qp, _, _, _, bl, bf, _, _, _, bm, _, bn, bc, bq, _⟩ := h
  have load : ∀ a n, mem a = GoldilocksExt5.embed (Goldilocks.ofNat n) → n < 256 →
      (word (.load a)).map (value mem) = (Wire.encU64 n).map byte :=
    fun a n hv hn => word_bytes (by rw [value, hv]; rfl) hn
  unfold Hop3ProdRam.maxQueries at bn
  rw [read_image mem layout, image, seed_bytes]
  simp only [List.map_append]
  rw [load _ _ lb (by omega), load _ _ lfp (by omega), load _ _ mla (by omega),
      load _ _ nq (by omega), load _ _ cp (by omega), load _ _ qp (by omega)]
  rfl

end Seed

/-- The seed setup and the jump to the challenger initializer. -/
def emitPhase3Seed (initPc : Nat) : List VmInstr :=
  Seed.stores.flatMap Seed.code ++ [insJal initPc]

theorem emitPhase3Seed_length (initPc : Nat) : (emitPhase3Seed initPc).length = 607 := by
  rw [emitPhase3Seed, List.length_append, Seed.code_length]
  rfl

/-- The only RAM regions written by the block are ARG0 through ARG3
and the seed buffer immediately before the startup constants. -/
def phase3SeedFrame (a : Nat) : Prop :=
  ¬ (Ram.ARG0 ≤ a ∧ a ≤ Ram.ARG3) ∧
  ¬ (Hop3ProdRam.seedBytes ≤ a ∧ a < Hop3ProdRam.constX)

/-- Inputs at the entry of `sub_ch_init_from_bytes`. Each seed cell
contains the entire embedded byte, with all higher limbs zero. -/
structure Hop3Phase3SeedArgs (mem : Nat → GoldilocksExt5) (fri : FriParams) : Prop where
  absorb : mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat 14)
  squeeze : mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat 15)
  base : mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat Hop3ProdRam.seedBytes)
  len : mem Ram.ARG3 = GoldilocksExt5.embed (Goldilocks.ofNat 89)
  domains :
    blake2bDomainOfId (mem Ram.ARG0).c0.toNat = .v7TranscriptAbsorbBatch ∧
    blake2bDomainOfId (mem Ram.ARG1).c0.toNat = .v7TranscriptSqueezeBatch
  size : (v7BatchSeedBytes 0 fri).data.toList.length = 89
  bytes : ∀ i (hi : i < (v7BatchSeedBytes 0 fri).data.toList.length),
    mem (Hop3ProdRam.seedBytes + i) = GoldilocksExt5.embed
      (Goldilocks.ofNat ((v7BatchSeedBytes 0 fri).data.toList[i]'hi).toNat)

private theorem seedArgs {mem : Nat → GoldilocksExt5} {fri : FriParams}
    (h : Hop3FriRamInv mem fri) :
    Hop3Phase3SeedArgs (Seed.written mem mem Seed.stores) fri := by
  have bytes := Seed.read_seed h
  have size : (v7BatchSeedBytes 0 fri).data.toList.length = 89 := by
    have eq := congrArg List.length bytes.symm
    simpa only [Seed.addresses, List.length_map, List.length_range] using eq
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, size, ?_⟩
  intro i hi
  have lt : i < 89 := size ▸ hi
  have li : i < (Seed.addresses.map (Seed.written mem mem Seed.stores)).length := by
    simpa only [Seed.addresses, List.length_map, List.length_range] using lt
  have eq := congrArg (fun xs : List GoldilocksExt5 => xs[i]?) bytes
  rw [List.getElem?_eq_getElem li, List.getElem?_eq_getElem
    (by simpa only [List.length_map] using hi)] at eq
  simpa only [Seed.addresses, List.getElem_map, List.getElem_range, Option.some.injEq, Seed.byte]
    using eq

/-- Every accepting execution of this code segment reaches the initializer
with exactly the seed used by `verifyBatchV7Core`. The only input RAM
obligation is the Phase 1 FRI invariant retained by Phase 2. -/
theorem exec_emitPhase3Seed {pc initPc : Nat} {fri : FriParams}
    (retOrd : pc + 607 < Goldilocks.order) (targetOrd : initPc < Goldilocks.order)
    (here : CodeAt prog pc (emitPhase3Seed initPc)) :
    ExecLeadsP prog pubIo memSize tape pc initPc (fun st => Hop3FriRamInv st.mem fri)
      (fun st st' => st'.step = st.step + 607 ∧ st'.r3 = Goldilocks.ofNat (pc + 607) ∧
        st'.r3.toNat = pc + 607 ∧ st'.r2 = st.r2 ∧
        Hop3Phase3SeedArgs st'.mem fri ∧ MemAgreeOn phase3SeedFrame st.mem st'.mem) := by
  intro fuel st hpc friOk run
  unfold emitPhase3Seed at here
  obtain ⟨f, mid, hf, hm, pm, ⟨steps, reg, writes⟩, rm⟩ :=
    Seed.exec_stores st.mem Seed.safe_stores (codeAt_append_left here)
      fuel st hpc (fun _ _ => rfl) run
  have call := codeAt_head (codeAt_append_right here)
  rw [Seed.code_length] at call pm steps
  obtain ⟨g, out, hg, ho, po, ex, ro⟩ := exec_jal targetOrd call f mid pm trivial rm
  refine ⟨g, out, hg.trans_le hf, hm.trans_lt ho, po, ?_, ro⟩
  rw [ex]
  refine ⟨by dsimp only; rw [steps], rfl, gl_toNat_ofNat_of_lt retOrd, reg, ?_, ?_⟩
  · change Hop3Phase3SeedArgs mid.mem fri
    rw [writes]
    exact seedArgs friOk
  · intro a ha
    change mid.mem a = st.mem a
    rw [writes, Seed.written, Seed.outside Seed.safe_stores a ha.1 ha.2]

private theorem frame_from {m m' : Nat → GoldilocksExt5}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m m')
    (base : Nat) (hb : Hop3ProdRam.constX ≤ base)
    (off : Nat) : m' (base + off) = m (base + off) := by
  apply keep
  unfold StdRam.APP_BASE phase3SeedFrame Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes Hop3ProdRam.constX
  unfold Hop3ProdRam.constX at hb
  omega

private theorem frame_array {m m' : Nat → GoldilocksExt5}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m m')
    (base : Nat) (hb : Hop3ProdRam.constX ≤ base)
    (i j : Nat) : m' (base + i + j) = m (base + i + j) :=
  frame_from keep _ (hb.trans (Nat.le_add_right _ i)) j

private theorem frame_circuit {m m' : Nat → GoldilocksExt5} {fri : FriParams} {ci : Nat}
    {c : Circuit Goldilocks} {prep : Option Nat} {pref user : Nat}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m m')
    (inv : Hop3CircuitRamInv m fri ci c prep pref user) :
    Hop3CircuitRamInv m' fri ci c prep pref user := by
  have cm := frame_array keep Hop3ProdRam.circMeta (by decide)
  have nodes := frame_array keep Hop3ProdRam.nodeMeta (by decide)
  have zeros := frame_array keep Hop3ProdRam.zeros (by decide)
  have lkps := frame_array keep Hop3ProdRam.lkpMeta (by decide)
  have pool := frame_from keep Hop3ProdRam.constPool (by decide)
  have args := frame_array keep Hop3ProdRam.lkpArgs (by decide)
  have nd : ∀ cell n deg, NodeCellOk m' cell n deg ↔ NodeCellOk m cell n deg := by
    intro cell n deg
    cases n <;> simp only [NodeCellOk, pool]
  have lk : ∀ cell l, LookupCellOk m' cell l ↔ LookupCellOk m cell l := by
    intro cell l
    simp only [LookupCellOk, args]
  cases inv
  constructor <;> try assumption
  all_goals
    simp only [circNodeOff, circZeroOff, circLkpOff, cm, nodes, zeros, lkps, nd, lk]
    assumption

/-- Phase 1 metadata survives changes to the seed and scratch RAM. -/
theorem phase3_frame_phase1 {m m' : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m m')
    (inv : Hop3Phase1MemInv m sys vkMeta) :
    Hop3Phase1MemInv m' sys vkMeta := by
  have high : ∀ a, Hop3ProdRam.constX ≤ a → m' a = m a := fun a ha => frame_from keep a ha 0
  refine ⟨?_, inv.maxLogDeg_eq, inv.ncirc_pos, inv.ncirc_le, inv.prepIdx_size, inv.lkpPref_size,
    inv.userMax_size, (high _ (by decide)).trans inv.mem_nCirc,
    fun ci hi => frame_circuit keep (inv.circuits_ok ci hi), ?_⟩
  · unfold Hop3FriRamInv
    rw [high Hop3ProdRam.pLb (by decide), high Hop3ProdRam.pLfp (by decide),
      high Hop3ProdRam.pMla (by decide), high Hop3ProdRam.pNq (by decide),
      high Hop3ProdRam.pCpow (by decide), high Hop3ProdRam.pQpow (by decide),
      high Hop3ProdRam.pLogFinH (by decide), high Hop3ProdRam.pFinPolyLen (by decide)]
    exact inv.fri_ok
  · have prep := inv.prepCommit_ok
    cases h : sys.preprocessedCommit with
    | none =>
      rw [h] at prep
      exact ⟨(high _ (by decide)).trans prep.1, prep.2⟩
    | some dig =>
      rw [h] at prep
      refine ⟨(high _ (by decide)).trans prep.1, fun w hw => ?_, prep.2.2⟩
      have low (j : Nat) (hj : j < 16) :
          m' (Hop3ProdRam.prepCommit + j) = m (Hop3ProdRam.prepCommit + j) := by
        apply keep
        unfold StdRam.APP_BASE phase3SeedFrame Ram.ARG0 Ram.ARG3 Hop3ProdRam.prepCommit
          Hop3ProdRam.seedBytes Hop3ProdRam.constX
        omega
      rw [low _ (by omega), Nat.add_assoc Hop3ProdRam.prepCommit, low _ (by omega)]
      exact prep.2.1 w hw

/-- The decoded preamble survives changes to the seed and scratch RAM. -/
theorem phase3_frame_phase2 {m m' : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
    (keep : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) m m')
    (inv : Hop3Phase2MemInv m sys pre) :
    Hop3Phase2MemInv m' sys pre := by
  have high : ∀ a, Hop3ProdRam.constX ≤ a → m' a = m a := fun a ha => frame_from keep a ha 0
  refine ⟨inv.shards_pos, inv.shards_le, inv.fixedActive_ok, (high _ (by decide)).trans inv.mem_nShards,
    (high _ (by decide)).trans inv.mem_nMsgs, inv.msgs_le, inv.totalClaims_le, inv.totalClaimVals_le,
    (high _ (by decide)).trans inv.mem_totalClaims, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [frame_from keep Hop3ProdRam.claimArgoff (by decide)]
    exact inv.claimArgoff_ok i hi
  · intro i hi
    rw [frame_from keep Hop3ProdRam.claimArglen (by decide)]
    exact inv.claimArglen_ok i hi
  · intro s hs
    have commit := frame_array keep Hop3ProdRam.hdrS1Com (by decide)
    have count := frame_from keep Hop3ProdRam.hdrNAct (by decide)
    have active := frame_array keep Hop3ProdRam.hdrActive (by decide)
    have logDeg := frame_array keep Hop3ProdRam.hdrLogDeg (by decide)
    simpa only [DigestLimbsAt, Nat.add_assoc (Hop3ProdRam.hdrS1Com + 16 * s),
      commit, count, active, logDeg] using inv.shards_ok s hs
  · intro j hj
    rw [frame_from keep Hop3ProdRam.claimVals (by decide)]
    exact inv.claimVals_ok j hj

/-- Phase 2 and the first block of Phase 3 on contiguous code. The decoded
system, authenticated claims, shard preamble and stack pointer all survive
the seed writes. The saved return PC is the next observation instruction. -/
theorem exec_emitPhase2ThroughSeed {pc sp initPc : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (retOrd : pc + 1720 < Goldilocks.order) (targetOrd : initPc < Goldilocks.order)
    (memOrd : memSize + 40000 < Goldilocks.order)
    (spLo : Ram.CALL_STACK_BASE ≤ sp) (spHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (subs : Hop3Phase2SubsCode prog pcs)
    (here : CodeAt prog pc (emitPhase2Claims pc pcs ++ emitPhase3Seed initPc)) :
    ExecLeadsP prog pubIo memSize tape pc initPc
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
          out.r3 = Goldilocks.ofNat (pc + 1720) ∧ out.r3.toNat = pc + 1720 ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) st.mem out.mem) := by
  intro fuel st hpc start run
  obtain ⟨f, mid, hf, hm, pm, ⟨pre, p2, p1, active, claim, stack, keep⟩, rm⟩ :=
    exec_emitPhase2Claims (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      (by omega) memOrd spLo spHi subs (codeAt_append_left here) fuel st hpc start run
  have seed := codeAt_append_right here
  rw [emitPhase2Claims_length] at seed
  obtain ⟨g, out, hg, ho, po, ⟨_, ret, addr, _, args, frame⟩, ro⟩ :=
    exec_emitPhase3Seed (fri := sys.fri) retOrd targetOrd seed f mid pm p1.fri_ok rm
  have app : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ phase3SeedFrame a) mid.mem out.mem :=
    fun a ha => frame a ha.2
  refine ⟨g, out, hg.trans hf, hm.trans ho, po,
    ⟨pre, phase3_frame_phase2 app p2, phase3_frame_phase1 app p1, active, claim,
      (frame Ram.SP (by unfold phase3SeedFrame; decide)).trans stack, args, ret, addr, ?_⟩, ro⟩
  intro a ha
  obtain ⟨lo, hi, ns, nm, nc, temp, stable⟩ := ha
  exact (frame a stable).trans (keep a ⟨lo, hi, ns, nm, nc, temp⟩)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.emitPhase3Seed_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emitPhase3Seed_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase3Seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase3Seed

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.phase3_frame_phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase3_frame_phase1

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.phase3_frame_phase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase3_frame_phase2

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase2ThroughSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase2ThroughSeed

end Cryptix.CertiWHIR.Exec.Hop3Rom
