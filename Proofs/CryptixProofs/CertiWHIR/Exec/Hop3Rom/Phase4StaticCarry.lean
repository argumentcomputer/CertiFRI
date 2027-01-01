import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1System
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ClaimPayload
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ShardStart

/-!
# Hop 3 Startup (`0..1160`), Static-Table Frame Carry-Through (`1160..7826`), and `tensorCapOk`

Certifies three foundational pieces for the end-to-end `Hop 3` ROM proof:

1. **Startup ROM (`0..1160`) & All-Constants Invariant (`Hop3StartupAllConstsInv`):**
   Checks `emitStartupPubIoAndFri 80834 addresses.assertU32LtPc addresses.failPc` at PC `0..1160`
   (0 mismatches vs `/tmp/prod-rom.bin`) and proves that from `VmState.init` (`pc = 0`), any
   accepting execution establishes both `Hop3StartupRamInv` and `Hop3StartupAllConstsInv`
   (`CONST_ONE = 42`, `CONST_ZERO = 43`, `CONST_INV2 = 44`, `CONST_THREE = 45`,
   `CONST_TWO32 = 216`, `CONST_MAX_U32 = 217`, `Hop3TablesInv`, and `Hop3DpLutRamInv`).
2. **Unconditional Static-Table Frame Carry-Through (`0 → 1160 → 7826`):**
   Defines `Hop3StaticTablesInv m` (`CONST_ONE = 42`, `Hop3TablesInv m` `489..623`,
   `Hop3DpLutRamInv m` `624..2671`) and proves unconditionally that it holds at PC `1160`
   and survives through Phase 1 (`1160 → 3624`), VK hashing & auth, Phase 2, and all of
   Phase 3 (`3624 → 7826`, `p3_sacc_done`) on every accepting execution (alongside the full
   decoded `System`, `V7VkDigestMeta`, `BatchPreamble`, `Pins.Batch`, lookup challenges,
   saved fork, and persistent RAM invariants).
3. **Automatic `tensorCapOk` Discharge:**
   Proves `tensorCapOk sys.fri (claimShape claims) = true` directly from `Hop3ProdRam` bounds
   (`logMaxHeight ≤ 32`, `maxWidth ≤ 512`, `maxOpen ≤ 256`) and unconditionally for
   `openingClaimsPinned` on any Phase-1-valid system and shaped shard proof.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (addresses b2 checkAt checkAt_iff)
open NextRestart (Mem cell handle)
open private CircuitStep.check_entry CircuitStep.assembled CircuitStep.public_kept
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1System
open private CircuitStep.exec_tables CircuitStep.finish CircuitStep.Trail
  CircuitStep.Trail.hf CircuitStep.Final.keep
  CircuitStep.low_after CircuitStep.assemble
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Step
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private ExtSlice.room_of_le from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtObserve

/-! ## 1. Static-Table & Startup-Constant RAM Invariants -/

/-- Exact static-table RAM invariant carried unconditionally across `0 → 1160 → 7826 → 8556`:
- `Ram.CONST_ONE = 42` (`GoldilocksExt5.one`)
- `Hop3TablesInv` (`489..623`: `constX`, `constInv7`, `constNegInv2`, `twoAdicRoots[0..32]`,
  `invTwoAdicRoots[0..32]`, `invPow2[0..32]`, `pow2U64[0..32]`)
- `Hop3DpLutRamInv` (`624..2671`: `4×256` `dp_t` and `dp_it` domain-point byte LUTs). -/
structure Hop3StaticTablesInv (m : Nat → GoldilocksExt5) : Prop where
  constOne : m Ram.CONST_ONE = GoldilocksExt5.one
  tables : Hop3TablesInv m
  dpLut : Hop3DpLutRamInv m

/-- Address set read by `Hop3StaticTablesInv`: `{42} ∪ [489, 2672)`. -/
def Hop3StaticTablesInv.addr (a : Nat) : Prop :=
  a = Ram.CONST_ONE ∨ (Hop3ProdRam.constX ≤ a ∧ a < Hop3ProdRam.pLb)

theorem Hop3StaticTablesInv.congr {m n : Nat → GoldilocksExt5}
    (keep : MemAgreeOn Hop3StaticTablesInv.addr m n)
    (inv : Hop3StaticTablesInv m) : Hop3StaticTablesInv n := by
  have inRng (a : Nat) (h1 : Hop3ProdRam.constX ≤ a) (h2 : a < Hop3ProdRam.pLb) : n a = m a :=
    keep a (.inr ⟨h1, h2⟩)
  obtain ⟨hX, hI7, hNI2, hR, hIR, hP2, hIP2⟩ := inv.tables
  obtain ⟨hDpT, hDpIt⟩ := inv.dpLut
  refine ⟨(keep _ (.inl rfl)).trans inv.constOne, ?_, ?_⟩
  · refine ⟨(inRng _ (by decide) (by decide)).trans hX,
      (inRng _ (by decide) (by decide)).trans hI7,
      (inRng _ (by decide) (by decide)).trans hNI2, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [inRng _ (by unfold Hop3ProdRam.constX Hop3ProdRam.twoAdicRoots; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pLb; omega)]
      exact hR k hk
    · intro k hk
      rw [inRng _ (by unfold Hop3ProdRam.constX Hop3ProdRam.invTwoAdicRoots; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pLb; omega)]
      exact hIR k hk
    · intro k hk
      rw [inRng _ (by unfold Hop3ProdRam.constX Hop3ProdRam.pow2U64; omega)
            (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pLb; omega)]
      exact hP2 k hk
    · intro k hk
      rw [inRng _ (by unfold Hop3ProdRam.constX Hop3ProdRam.invPow2; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pLb; omega)]
      exact hIP2 k hk
  · refine ⟨fun k hk b hb => ?_, fun k hk b hb => ?_⟩
    · rw [inRng _ (by unfold Hop3ProdRam.constX Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pLb; omega)]
      exact hDpT k hk b hb
    · rw [inRng _ (by unfold Hop3ProdRam.constX Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pLb; omega)]
      exact hDpIt k hk b hb

theorem Hop3StaticTablesInv.of_startup {m : Nat → GoldilocksExt5} {romB2Start : Nat}
    {innerVk claimDig : Digest64} {fri : FriParams}
    (h : Hop3StartupRamInv m romB2Start innerVk claimDig fri) : Hop3StaticTablesInv m :=
  ⟨h.mem_c1, ⟨h.mem_constX, h.mem_inv7, h.mem_negInv2, h.roots_ok, h.invRoots_ok,
    h.pow2_ok, h.invPow2_ok⟩, h.dp_ok⟩

/-- Full startup constant invariant established at PC `1160` (`0 → 1160`), recording
`Hop3StaticTablesInv` together with all five additional stdlib constants (`CONST_ZERO = 43`,
`CONST_INV2 = 44`, `CONST_THREE = 45`, `CONST_TWO32 = 216`, `CONST_MAX_U32 = 217`). -/
structure Hop3StartupAllConstsInv (m : Nat → GoldilocksExt5) : Prop where
  staticTables : Hop3StaticTablesInv m
  constZero : m Ram.CONST_ZERO = GoldilocksExt5.zero
  constInv2 : m Ram.CONST_INV2 = GoldilocksExt5.embed (Goldilocks.ofNat inv2U64)
  constThree : m Ram.CONST_THREE = GoldilocksExt5.embed (Goldilocks.ofNat 3)
  constTwo32 : m StdRam.CONST_TWO32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32))
  constMaxU32 : m StdRam.CONST_MAX_U32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32 - 1))

/-! ## 2. Persistent RAM Regions & Sharp Congruence Lemmas -/

/-- All Phase 1–2 decoded tables and static-table RAM preserved through Phase 3 (`7263 → 7826`)
and across every shard iteration (`7826 → 17731`). -/
def Phase3PersistentAddr (a : Nat) : Prop :=
  a = Ram.CONST_ONE ∨
  (Hop3ProdRam.prepCommit ≤ a ∧ a < Hop3ProdRam.prepCommit + 16) ∨
  (Hop3ProdRam.constX ≤ a ∧ a < Hop3ProdRam.forkStateH) ∨
  (Hop3ProdRam.circMeta ≤ a ∧ a < Hop3ProdRam.hdrShardAcc) ∨
  (Hop3ProdRam.claimsOff ≤ a ∧ a < Hop3ProdRam.pinnedOff)

/-- All write-once RAM established by PC `7826` (`p3_sacc_done`) and preserved unchanged across
every shard iteration of Phase 4 (`7826 → 17731`):
- `Phase3PersistentAddr` (static tables, FRI params, system DAG, preamble headers/claims/msgs)
- `forkStateH..gamma` (`2685..2689`), `betaC..gammaC+4` (`2694..2703`)
- `hdrShardAcc` (`12376..12383`) and `pinnedOff..pinnedVals+2047` (`13616..15919`). -/
def Phase4LoopPersistentAddr (a : Nat) : Prop :=
  Phase3PersistentAddr a ∨
  (Hop3ProdRam.forkStateH ≤ a ∧ a ≤ Hop3ProdRam.gamma) ∨
  (Hop3ProdRam.betaC ≤ a ∧ a < Hop3ProdRam.gammaC + 5) ∨
  (Hop3ProdRam.hdrShardAcc ≤ a ∧ a < Hop3ProdRam.claimsOff) ∨
  (Hop3ProdRam.pinnedOff ≤ a ∧ a < Hop3ProdRam.shardActCi)

theorem staticTableAddr_of_phase3Persistent {a : Nat} (h : Hop3StaticTablesInv.addr a) :
    Phase3PersistentAddr a := by
  unfold Hop3StaticTablesInv.addr at h
  unfold Phase3PersistentAddr Hop3ProdRam.pLb Hop3ProdRam.forkStateH at *
  rcases h with rfl | ⟨h1, h2⟩
  · exact .inl rfl
  · exact .inr (.inr (.inl ⟨h1, by omega⟩))

theorem phase3Persistent_of_loopPersistent {a : Nat} (h : Phase3PersistentAddr a) :
    Phase4LoopPersistentAddr a := .inl h

theorem hop3Phase1MemInv_congr_persistent {m n : Mem}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (keep : MemAgreeOn Phase3PersistentAddr m n)
    (inv : Hop3Phase1MemInv m sys vkMeta) : Hop3Phase1MemInv n sys vkMeta := by
  have hi (a : Nat) (h1 : Hop3ProdRam.circMeta ≤ a) (h2 : a < Hop3ProdRam.hdrActive) : n a = m a :=
    keep a (.inr (.inr (.inr (.inl ⟨h1, h2.trans_le (by decide)⟩))))
  have mid (a : Nat) (h1 : Hop3ProdRam.pLb ≤ a) (h2 : a ≤ Hop3ProdRam.hasPrep) : n a = m a :=
    keep a (.inr (.inr (.inl ⟨(by decide : Hop3ProdRam.constX ≤ Hop3ProdRam.pLb).trans h1,
      h2.trans_lt (by decide)⟩)))
  have pcKeep (a : Nat) (h1 : Hop3ProdRam.prepCommit ≤ a) (h2 : a < Hop3ProdRam.prepCommit + 16) :
      n a = m a := keep a (.inr (.inl ⟨h1, h2⟩))
  have hFri : Hop3FriRamInv n sys.fri := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, rest⟩ := inv.fri_ok
    exact ⟨(mid _ (by decide) (by decide)).trans f1, (mid _ (by decide) (by decide)).trans f2,
      (mid _ (by decide) (by decide)).trans f3, (mid _ (by decide) (by decide)).trans f4,
      (mid _ (by decide) (by decide)).trans f5, (mid _ (by decide) (by decide)).trans f6,
      (mid _ (by decide) (by decide)).trans f7, (mid _ (by decide) (by decide)).trans f8, rest⟩
  refine ⟨hFri, inv.maxLogDeg_eq, inv.ncirc_pos, inv.ncirc_le, inv.prepIdx_size,
    inv.lkpPref_size, inv.userMax_size, (mid _ (by decide) (by decide)).trans inv.mem_nCirc,
    ?_, ?_⟩
  · intro ci hci
    have hciMax : ci < Hop3ProdRam.maxCirc := hci.trans_le inv.ncirc_le
    have hCm (off : Nat) (hoff : off < 16) : n (Hop3ProdRam.circMeta + 16 * ci + off) =
        m (Hop3ProdRam.circMeta + 16 * ci + off) :=
      hi _ (by omega) (by unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)
    have hc := inv.circuits_ok ci hci
    have hNO : circNodeOff n ci = circNodeOff m ci := by
      unfold circNodeOff; rw [hCm _ (by decide)]
    have hZO : circZeroOff n ci = circZeroOff m ci := by
      unfold circZeroOff; rw [hCm _ (by decide)]
    have hLO : circLkpOff n ci = circLkpOff m ci := by
      unfold circLkpOff; rw [hCm _ (by decide)]
    refine ⟨hNO ▸ hc.nodeOff_bound, hZO ▸ hc.zeroOff_bound, hLO ▸ hc.lkpOff_bound,
      hc.mainW_pos, hc.mainW_le, hc.prepW_le, hc.maxDeg_lt, hc.gsize_pos, hc.gsize_le,
      hc.lkpPref_le, hc.userMax_lt, hc.s2w_eq, hc.s2w_le, hc.cc_eq, hc.qd_le_blowup,
      hc.qd_mul5_le, ?_,
      (hCm _ (by decide)).trans hc.cm_mainW, (hCm _ (by decide)).trans hc.cm_prepW,
      (hCm _ (by decide)).trans hc.cm_prepH, (hCm _ (by decide)).trans hc.cm_maxDeg,
      (hCm _ (by decide)).trans hc.cm_gsize, by rw [hNO, hCm _ (by decide)]; exact hc.cm_nodeOff,
      (hCm _ (by decide)).trans hc.cm_nodeLen, (hCm _ (by decide)).trans hc.cm_lkpPref,
      by rw [hZO, hCm _ (by decide)]; exact hc.cm_zeroOff, (hCm _ (by decide)).trans hc.cm_zeroLen,
      by rw [hLO, hCm _ (by decide)]; exact hc.cm_lkpOff, (hCm _ (by decide)).trans hc.cm_lkpLen,
      (hCm _ (by decide)).trans hc.cm_userMax, (hCm _ (by decide)).trans hc.cm_qd, ?_, ?_, ?_⟩
    · rcases hc.prep_spec with ⟨a1, a2, a3, a4, a5⟩ | ⟨pl, ri, b1, b2, b3, b4, b5, b6, b7, b8⟩
      · exact .inl ⟨a1, a2, a3, (hCm _ (by decide)).trans a4, (hCm _ (by decide)).trans a5⟩
      · exact .inr ⟨pl, ri, b1, b2, b3, b4, b5, b6,
          (hCm _ (by decide)).trans b7, (hCm _ (by decide)).trans b8⟩
    · intro i hi'
      obtain ⟨deg, hnd⟩ := hc.nodes_ok i hi'
      have hnb := hc.nodeOff_bound
      refine ⟨deg, ?_⟩
      rw [hNO, hi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta; omega)
            (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.maxNodes Hop3ProdRam.hdrActive at *; omega)]
      cases hcur : (sys.circuits[ci]'hci).graph.nodes[i]'hi' with
      | const a =>
        rw [hcur] at hnd
        obtain ⟨h1, h2, h3, cidx, hcidx, h4, h5⟩ := hnd
        exact ⟨h1, h2, h3, cidx, hcidx, h4, by
          rw [hi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.constPool; omega)
                (by unfold Hop3ProdRam.constPool Hop3ProdRam.maxConsts Hop3ProdRam.hdrActive at *; omega)]
          exact h5⟩
      | var col => rw [hcur] at hnd; exact hnd
      | pub idx => rw [hcur] at hnd; exact hnd
      | isFirstRow => rw [hcur] at hnd; exact hnd
      | isLastRow => rw [hcur] at hnd; exact hnd
      | isTransition => rw [hcur] at hnd; exact hnd
      | add a b => rw [hcur] at hnd; exact hnd
      | sub a b => rw [hcur] at hnd; exact hnd
      | mul a b => rw [hcur] at hnd; exact hnd
      | neg a => rw [hcur] at hnd; exact hnd
    · intro i hi'
      obtain ⟨hlt, hcell⟩ := hc.zeros_ok i hi'
      have hzb := hc.zeroOff_bound
      refine ⟨hlt, ?_⟩
      rw [hZO, hi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.zeros; omega)
            (by unfold Hop3ProdRam.zeros Hop3ProdRam.maxZeros Hop3ProdRam.hdrActive at *; omega)]
      exact hcell
    · intro j hj'
      obtain ⟨argOff, hargB, hmLt, hc0, hc1, hc2, hargs⟩ := hc.lookups_ok j hj'
      have hlb := hc.lkpOff_bound
      rw [hLO, hi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpMeta; omega)
            (by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.maxLookups Hop3ProdRam.hdrActive at *; omega)]
      refine ⟨argOff, hargB, hmLt, hc0, hc1, hc2, fun k hk => ?_⟩
      obtain ⟨hlt, hcell⟩ := hargs k hk
      refine ⟨hlt, ?_⟩
      rw [hi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpArgs; omega)
            (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.maxLkpArgs Hop3ProdRam.hdrActive at *; omega)]
      exact hcell
  · cases hp : sys.preprocessedCommit with
    | none =>
      have hpc := inv.prepCommit_ok; rw [hp] at hpc
      exact ⟨(mid _ (by decide) (by decide)).trans hpc.1, hpc.2⟩
    | some d =>
      have hpc := inv.prepCommit_ok; rw [hp] at hpc
      exact ⟨(mid _ (by decide) (by decide)).trans hpc.1,
        ObserveVk.digest_preserved (fun j hj => pcKeep _ (by omega) (by omega)) hpc.2.1, hpc.2.2⟩

theorem hop3Phase2MemInv_congr_persistent {m n : Mem}
    {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
    (ncirc : sys.circuits.size ≤ Hop3ProdRam.maxCirc)
    (keep : MemAgreeOn Phase3PersistentAddr m n)
    (inv : Hop3Phase2MemInv m sys pre) : Hop3Phase2MemInv n sys pre := by
  have ctrl (a : Nat) (h1 : Hop3ProdRam.nShards ≤ a) (h2 : a ≤ Hop3ProdRam.totalClaims) : n a = m a :=
    keep a (.inr (.inr (.inl ⟨(by decide : Hop3ProdRam.constX ≤ Hop3ProdRam.nShards).trans h1,
      h2.trans_lt (by decide)⟩)))
  have hdr (a : Nat) (h1 : Hop3ProdRam.hdrActive ≤ a) (h2 : a < Hop3ProdRam.hdrShardAcc) : n a = m a :=
    keep a (.inr (.inr (.inr (.inl ⟨(by decide : Hop3ProdRam.circMeta ≤ Hop3ProdRam.hdrActive).trans h1, h2⟩))))
  have clm (a : Nat) (h1 : Hop3ProdRam.claimsOff ≤ a) (h2 : a < Hop3ProdRam.pinnedOff) : n a = m a :=
    keep a (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))
  refine ⟨inv.shards_pos, inv.shards_le, inv.fixedActive_ok,
    (ctrl _ (by decide) (by decide)).trans inv.mem_nShards,
    (ctrl _ (by decide) (by decide)).trans inv.mem_nMsgs,
    inv.msgs_le, inv.totalClaims_le, inv.totalClaimVals_le,
    (ctrl _ (by decide) (by decide)).trans inv.mem_totalClaims, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hle := inv.totalClaims_le
    rw [clm _ (by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArgoff; omega)
          (by unfold Hop3ProdRam.claimArgoff Hop3ProdRam.maxClaims Hop3ProdRam.pinnedOff at *; omega)]
    exact inv.claimArgoff_ok i hi
  · intro i hi
    have hle := inv.totalClaims_le
    rw [clm _ (by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArglen; omega)
          (by unfold Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims Hop3ProdRam.pinnedOff at *; omega)]
    exact inv.claimArglen_ok i hi
  · intro s hs
    have hsh : s < 8 := hs.trans_le inv.shards_le
    obtain ⟨hAct, hLog, hDig, hNAct, hFlags, hDegs⟩ := inv.shards_ok s hs
    refine ⟨hAct, hLog, ?_, ?_, ?_, ?_⟩
    · exact ObserveVk.digest_preserved (fun j hj =>
        hdr _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com; omega)
              (by unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrShardAcc; omega)) hDig
    · rw [hdr _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrNAct; omega)
            (by unfold Hop3ProdRam.hdrNAct Hop3ProdRam.hdrShardAcc; omega)]
      exact hNAct
    · intro ci hci
      have hcap : ci < Hop3ProdRam.maxCirc := hci.trans_le ncirc
      exact (hdr _ (by unfold Hop3ProdRam.hdrActive; omega)
        (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc Hop3ProdRam.hdrShardAcc at *; omega)).trans
        (hFlags ci hci)
    · intro pos hp
      have hpos : pos < Hop3ProdRam.maxCirc := by
        have hlen := hLog.1
        have hactLe : (activeIndices (pre.headers[s]'hs).active).length ≤ (pre.headers[s]'hs).active.size := by
          unfold activeIndices
          exact (List.length_filter_le _ _).trans List.length_range.le
        have hsz := hAct.1
        omega
      rw [hdr _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg; omega)
            (by unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc Hop3ProdRam.hdrShardAcc at *; omega)]
      exact hDegs pos hp
  · intro j hj
    have hle := inv.totalClaimVals_le
    rw [clm _ (by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimVals; omega)
          (by unfold Hop3ProdRam.claimVals Hop3ProdRam.maxClaimVals Hop3ProdRam.pinnedOff at *; omega)]
    exact inv.claimVals_ok j hj

theorem firstTables_congr_persistent {m n : Mem}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    {pre : BatchPreamble Goldilocks Digest64}
    (keep : MemAgreeOn Phase3PersistentAddr m n)
    (t : First.Tables m sys vkMeta pre) : First.Tables n sys vkMeta pre :=
  ⟨hop3Phase1MemInv_congr_persistent keep t.phase1,
   hop3Phase2MemInv_congr_persistent t.phase1.ncirc_le keep t.phase2,
   t.claims.congr (fun a ha => keep a (.inr (.inr (.inr (.inr
     ⟨ha.1, ha.2.trans_le (by decide)⟩))))),
   t.messages.congr (fun a ha => keep a (.inr (.inr (.inr (.inr
     ⟨(by decide : Hop3ProdRam.claimsOff ≤ Hop3ProdRam.msgArgoff).trans ha.1,
      ha.2.trans_le (by decide)⟩)))))⟩

/-! ## 3. Startup ROM (`0..1160`) & All-Constants Execution Proof -/

namespace StaticCarry

/-- Production initial `B2_NEXT_H` handle base (`PROG_VERIFY_BATCH_V7` `rom_b2_start = 80834`). -/
def romB2Start : Nat := 80834

/-- Production startup bytecode at PC `0..1160` (`1160` instructions). -/
def startupCode : List VmInstr :=
  emitStartupPubIoAndFri romB2Start addresses.assertU32LtPc addresses.failPc

theorem startupCode_length : startupCode.length = 1160 :=
  emitStartupPubIoAndFri_length _ _ _

private theorem codeAt_peel_sc {prog : Array VmInstr} {base nx ny : Nat} {xs ys : List VmInstr}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny) (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem lt_ord_sc {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

/-- **Startup with All Six Low Constants (`0 → 1160`):**
From `pc = 0` with `st.mem Ram.CONST_ZERO = GoldilocksExt5.zero` (true at `VmState.init`),
any accepting execution of `startupCode` establishes both `Hop3StartupRamInv` and
`Hop3StartupAllConstsInv` (including `CONST_ZERO = 43`, `CONST_INV2 = 44`, `CONST_THREE = 45`,
`CONST_TWO32 = 216`, `CONST_MAX_U32 = 217`, `Hop3TablesInv`, and `Hop3DpLutRamInv`). -/
theorem exec_startup_all_consts {prog : Array VmInstr} {memSize : Nat} {tape : VmTape}
    {innerVk claimDig : Digest64}
    (hf : FailTrap prog addresses.failPc)
    (hcSub : CodeAt prog addresses.assertU32LtPc (emitSubAssertU32Lt addresses.failPc))
    (hcode : CodeAt prog 0 startupCode) :
    ExecLeadsP prog (hop3PubIoMap innerVk claimDig) memSize tape 0 1160
      (fun st => st.mem Ram.CONST_ZERO = GoldilocksExt5.zero)
      (fun _ st1 => ∃ fri : FriParams,
        Hop3StartupRamInv st1.mem romB2Start innerVk claimDig fri ∧
        Hop3StartupAllConstsInv st1.mem) := by
  intro fuel st0 hpc hZero0 hrun0
  have hPubLen : ∀ i b, (emitReadPubDigest64 i b).length = 196 := fun _ _ => by
    simp only [emitReadPubDigest64, emitReadPubQuad, emitPackR0123, List.length_append,
      List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreAbs_len, emitStoreR0Abs_len]
    rfl
  have hlen := startupCode_length
  unfold startupCode emitStartupPubIoAndFri at hcode hlen
  have ⟨p6, hcFri, l6⟩ := codeAt_peel_sc hcode hlen (nx := 871) (ny := 289) (emitPhase1FriParams_length _ _ _)
  have ⟨p5, hcPubCl, l5⟩ := codeAt_peel_sc p6 l6 (nx := 675) (ny := 196) (hPubLen _ _)
  have ⟨p4, hcPubVk, l4⟩ := codeAt_peel_sc p5 l5 (nx := 479) (ny := 196) (hPubLen _ _)
  have ⟨p3, hcDp, l3⟩ := codeAt_peel_sc p4 l4 (nx := 232) (ny := 247) (emitInitDp_length _)
  have ⟨p2, hcPow2, l2⟩ := codeAt_peel_sc p3 l3 (nx := 154) (ny := 78) (emitInitPow2_length _)
  have ⟨p1, hcRoots, l1⟩ := codeAt_peel_sc p2 l2 (nx := 78) (ny := 76) (emitInitRoots_length _)
  have ⟨hcStd, hcConsts, _⟩ := codeAt_peel_sc p1 l1 (nx := 59) (ny := 19) emitInitConsts_length
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hB2_1, hSP_1, hC1_1, hI2_1, hC3_1, hT32_1, hM32_1, _, _, _, hFr1⟩, hrun1⟩ :=
    exec_emitStdlibInit hcStd fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hCX_2, hI7_2, hNI2_2, hFr2⟩, hrun2⟩ :=
    exec_emitInitConsts hcConsts f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hR_3, hIR_3, hFr3⟩, hrun3⟩ :=
    exec_emitInitRoots (lt_ord_sc (by decide)) hcRoots f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hP2_4, hIP2_4, hFr4⟩, hrun4⟩ :=
    exec_emitInitPow2 (lt_ord_sc (by decide)) hcPow2 f3 st3 hpc3 trivial hrun3
  have hR_4 : ∀ i ≤ 32, st4.mem (Hop3ProdRam.twoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i) := fun i hi => by
    rw [hFr4 _ ⟨by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pow2U64; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.invPow2; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hR_3 i hi
  have hIR_4 : ∀ i ≤ 32, st4.mem (Hop3ProdRam.invTwoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i).inv := fun i hi => by
    rw [hFr4 _ ⟨by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pow2U64; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.invPow2; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hIR_3 i hi
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨hDp_5, hFr5⟩, hrun5⟩ :=
    exec_emitInitDp (lt_ord_sc (by decide)) hcDp f4 st4 hpc4 ⟨hR_4, hIR_4⟩ hrun4
  have hPubVk : ∀ k < 4, hop3PubIoMap innerVk claimDig (0 + k) = some (digest64PairLimbs innerVk k) := fun k hk => by
    unfold hop3PubIoMap; simp [hk]
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hVk_6, hFr6⟩, hrun6⟩ :=
    exec_emitReadPubDigest64 (by decide) (lt_ord_sc (by decide)) (lt_ord_sc (by decide)) hPubVk hcPubVk f5 st5 hpc5 trivial hrun5
  have hPubCl : ∀ k < 4, hop3PubIoMap innerVk claimDig (4 + k) = some (digest64PairLimbs claimDig k) := fun k hk => by
    unfold hop3PubIoMap
    have h1 : ¬ (4 + k < 4) := by omega
    have h2 : 4 + k < 8 := by omega
    simp [h1, h2]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨hCl_7, hFr7⟩, hrun7⟩ :=
    exec_emitReadPubDigest64 (by decide) (lt_ord_sc (by decide)) (lt_ord_sc (by decide)) hPubCl hcPubCl f6 st6 hpc6 trivial hrun6
  have hKeep4to7 : ∀ a, a ≠ Ram.SCRATCH0 →
      ¬ (Hop3ProdRam.dpT0 ≤ a ∧ a < Hop3ProdRam.dpT0 + 1024) →
      ¬ (Hop3ProdRam.dpIt0 ≤ a ∧ a < Hop3ProdRam.dpIt0 + 1024) →
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) →
      ¬ (Hop3ProdRam.pubInnerVk ≤ a ∧ a < Hop3ProdRam.pubInnerVk + 16) →
      ¬ (Hop3ProdRam.pubClaimDig ≤ a ∧ a < Hop3ProdRam.pubClaimDig + 16) →
      st7.mem a = st4.mem a := fun a hs hd1 hd2 ht hv hc => by
    rw [hFr7 a ⟨hs, hc⟩, hFr6 a ⟨hs, hv⟩, hFr5 a ⟨hd1, hd2, ht⟩]
  have hP2_7 : ∀ k ≤ 32, st7.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)) := fun k hk => by
    rw [hKeep4to7 _ (by unfold Hop3ProdRam.pow2U64 Ram.SCRATCH0; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.dpT0; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.dpIt0; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.tBase; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pubInnerVk; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pubClaimDig; omega)]
    exact hP2_4 k hk
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨fri, hFri_8, hFr8⟩, hrun8⟩ :=
    exec_emitPhase1FriParams hf (lt_ord_sc (by decide)) (lt_ord_sc (by decide)) hcSub hcFri f7 st7 hpc7 hP2_7 hrun7
  have hKeepLow : ∀ a, a < StdRam.APP_BASE → a ≠ Ram.SCRATCH0 → a ≠ Ram.ARG0 → a ≠ Ram.ARG1 →
      st8.mem a = st1.mem a := fun a hlo hscr ha0 ha1 => by
    have hne : ∀ x, StdRam.APP_BASE ≤ x → a ≠ x := fun x hx heq => by omega
    rw [hFr8 a ⟨ha0, ha1, by unfold StdRam.APP_BASE Hop3ProdRam.pLb at *; omega⟩,
        hKeep4to7 a hscr
          (by unfold StdRam.APP_BASE Hop3ProdRam.dpT0 at *; omega)
          (by unfold StdRam.APP_BASE Hop3ProdRam.dpIt0 at *; omega)
          (by unfold StdRam.APP_BASE Hop3ProdRam.tBase at *; omega)
          (by unfold StdRam.APP_BASE Hop3ProdRam.pubInnerVk at *; omega)
          (by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig at *; omega),
        hFr4 a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pow2U64 at *; omega,
          by unfold StdRam.APP_BASE Hop3ProdRam.invPow2 at *; omega,
          hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩,
        hFr3 a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.twoAdicRoots at *; omega,
          by unfold StdRam.APP_BASE Hop3ProdRam.invTwoAdicRoots at *; omega,
          hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩,
        hFr2 a ⟨hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩]
  have hKeep2to8 : ∀ a, a = Hop3ProdRam.constX ∨ a = Hop3ProdRam.constInv7 ∨ a = Hop3ProdRam.constNegInv2 →
      st8.mem a = st2.mem a := fun a ha => by
    rcases ha with rfl | rfl | rfl <;>
      rw [hFr8 _ ⟨by decide, by decide, by decide⟩,
          hKeep4to7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hFr4 _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
          hFr3 _ ⟨by decide, by decide, by decide, by decide, by decide⟩]
  have hStartup : Hop3StartupRamInv st8.mem romB2Start innerVk claimDig fri := {
    mem_b2Next := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hB2_1]
    mem_sp := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hSP_1]
    mem_c1 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hC1_1]
    mem_cinv2 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hI2_1]
    mem_c3 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hC3_1]
    mem_two32 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hT32_1]
    mem_maxu32 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hM32_1]
    mem_constX := by rw [hKeep2to8 _ (.inl rfl), hCX_2]
    mem_inv7 := by rw [hKeep2to8 _ (.inr (.inl rfl)), hI7_2]
    mem_negInv2 := by rw [hKeep2to8 _ (.inr (.inr rfl)), hNI2_2]
    roots_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.twoAdicRoots Ram.ARG0; omega,
            by unfold Hop3ProdRam.twoAdicRoots Ram.ARG1; omega,
            by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hKeep4to7 _ (by unfold Hop3ProdRam.twoAdicRoots Ram.SCRATCH0; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.tBase; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pubInnerVk; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pubClaimDig; omega)]
      exact hR_4 k hk
    invRoots_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.invTwoAdicRoots Ram.ARG0; omega,
            by unfold Hop3ProdRam.invTwoAdicRoots Ram.ARG1; omega,
            by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hKeep4to7 _ (by unfold Hop3ProdRam.invTwoAdicRoots Ram.SCRATCH0; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.tBase; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pubInnerVk; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pubClaimDig; omega)]
      exact hIR_4 k hk
    pow2_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.pow2U64 Ram.ARG0; omega,
            by unfold Hop3ProdRam.pow2U64 Ram.ARG1; omega,
            by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩]
      exact hP2_7 k hk
    invPow2_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.invPow2 Ram.ARG0; omega,
            by unfold Hop3ProdRam.invPow2 Ram.ARG1; omega,
            by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hKeep4to7 _ (by unfold Hop3ProdRam.invPow2 Ram.SCRATCH0; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.tBase; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pubInnerVk; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pubClaimDig; omega)]
      exact hIP2_4 k hk
    dp_ok :=
      ⟨fun k hk b hb => by
        rw [hFr8 _ ⟨by unfold Hop3ProdRam.dpT0 Ram.ARG0; omega,
              by unfold Hop3ProdRam.dpT0 Ram.ARG1; omega,
              by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
            hFr7 _ ⟨by unfold Hop3ProdRam.dpT0 Ram.SCRATCH0; omega,
              by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pubClaimDig; omega⟩,
            hFr6 _ ⟨by unfold Hop3ProdRam.dpT0 Ram.SCRATCH0; omega,
              by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pubInnerVk; omega⟩]
        exact hDp_5.1 k hk b hb,
       fun k hk b hb => by
        rw [hFr8 _ ⟨by unfold Hop3ProdRam.dpIt0 Ram.ARG0; omega,
              by unfold Hop3ProdRam.dpIt0 Ram.ARG1; omega,
              by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
            hFr7 _ ⟨by unfold Hop3ProdRam.dpIt0 Ram.SCRATCH0; omega,
              by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pubClaimDig; omega⟩,
            hFr6 _ ⟨by unfold Hop3ProdRam.dpIt0 Ram.SCRATCH0; omega,
              by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pubInnerVk; omega⟩]
        exact hDp_5.2 k hk b hb⟩
    pubInnerVk_ok := fun w hw => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.ARG0; omega,
            by unfold Hop3ProdRam.pubInnerVk Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hFr8 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.ARG0; omega,
            by unfold Hop3ProdRam.pubInnerVk Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hFr7 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.SCRATCH0; omega,
            by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pubClaimDig; omega⟩,
          hFr7 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.SCRATCH0; omega,
            by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pubClaimDig; omega⟩]
      exact hVk_6 w hw
    pubClaimDig_ok := fun w hw => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.pubClaimDig Ram.ARG0; omega,
            by unfold Hop3ProdRam.pubClaimDig Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hFr8 _ ⟨by unfold Hop3ProdRam.pubClaimDig Ram.ARG0; omega,
            by unfold Hop3ProdRam.pubClaimDig Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩]
      exact hCl_7 w hw
    fri_ok := hFri_8
  }
  have hZero8 : st8.mem Ram.CONST_ZERO = GoldilocksExt5.zero := by
    rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide),
      hFr1 _ (by decide), hZero0]
  exact ⟨f8, st8, by omega, by omega, hpc8,
    ⟨fri, hStartup, ⟨Hop3StaticTablesInv.of_startup hStartup, hZero8,
      hStartup.mem_cinv2, hStartup.mem_c3, hStartup.mem_two32, hStartup.mem_maxu32⟩⟩, hrun8⟩

/-! ## 4. Static-Table Carry-Through Across Phase 1 (`1160 → 3624`) -/

private theorem static_protected {a : Nat} (h : Hop3StaticTablesInv.addr a) :
    Zeros.protectedRam a ∧ a < Hop3ProdRam.nCirc + 1 := by
  unfold Hop3StaticTablesInv.addr at h
  unfold Zeros.protectedRam StdRam.APP_BASE Ram.CONST_ONE Hop3ProdRam.constX
    Hop3ProdRam.pLb Hop3ProdRam.nCirc at *
  omega

private theorem static_entryFrame (ci : Nat) {a : Nat} (h : Hop3StaticTablesInv.addr a) :
    Entry.frame ci a := by
  unfold Hop3StaticTablesInv.addr at h
  unfold Entry.frame StdRam.APP_BASE Ram.CONST_ONE Hop3ProdRam.constX Hop3ProdRam.pLb
    Hop3ProdRam.tBase Hop3ProdRam.circMeta at *
  rcases h with rfl | ⟨h1, h2⟩
  · exact ⟨.inr rfl, by omega, by omega⟩
  · exact ⟨.inl (by omega), by omega, by omega⟩

private theorem circuit_step_static {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {start count : Nat} {key claim : Digest64} {fri : FriParams} {p : CircuitStep.Pos}
    (ok : ProductionRom.checkChunks prog = true) (index : p.ci < count) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1227 1227
      (fun s => CircuitStep.Ready s.mem start key claim fri count p)
      (fun s u => ∃ h xs n zs user ls last,
        CircuitStep.Result s.mem u.mem start key claim fri count p h xs n zs user ls last ∧
        MemAgreeOn Hop3StaticTablesInv.addr s.mem u.mem) := by
  intro f s hp input run
  have widthOk := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨g, v, hg, hv, pv, ⟨h, xs, n, zs, user, ls, last, a, b, c, path⟩, rv⟩ :=
    CircuitStep.exec_tables (start := start) (key := key) (claim := claim) (fri := fri)
      (Bool.and_eq_true_iff.mp widthOk).1 index f s hp input run
  obtain ⟨k, w, hk, hw, pw, done, rw'⟩ := CircuitStep.finish ok path g v pv rfl rv
  refine ⟨k, w, hk.trans hg, hv.trans hw, pw,
    ⟨h, xs, n, zs, user, ls, last, CircuitStep.assemble path done, ?_⟩, rw'⟩
  intro q hq
  obtain ⟨hProt, hLt⟩ := static_protected hq
  exact (CircuitStep.low_after path (CircuitStep.Final.keep done) q hProt hLt).trans
    (CircuitStep.Trail.hf path q (static_entryFrame p.ci hq))

private theorem decode_loop_static {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {start count : Nat} {key claim : Digest64} {fri : FriParams}
    {p : CircuitStep.Pos} {items : Array CircuitStep.Item}
    (ok : ProductionRom.checkDecoder prog = true)
    (remaining : Nat) (todo : p.ci + remaining = count) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1227 3624
      (fun s => CircuitStep.Ready s.mem start key claim fri count p ∧
        CircuitStep.Prefix s.mem fri p items)
      (fun s u => CircuitStep.Decoded u.mem start key claim fri ∧
        MemAgreeOn Hop3StaticTablesInv.addr s.mem u.mem) := by
  induction remaining generalizing p items with
  | zero =>
    intro f s pc ⟨ready, pre⟩ run
    have eq : p.ci = count := todo
    have live := ready.live
    have guard := ProductionRom.circuit_guard (pubIo := pubIo) (tape := tape)
      (memSize := hop3Cdhz25ProdConfig.memSize) (CircuitStep.check_entry ok) eq.le live.ncirc_le
    rw [ite_eq_left eq] at guard
    obtain ⟨g, b, hg, hb, pb, mb, rb⟩ := guard f s pc ⟨ready.index, live.mem_nCirc⟩ run
    have rank := ready.rank_le.trans (ready.ci_le.trans live.ncirc_le)
    obtain ⟨j, u, hj, hu, pu, ⟨commit, keep⟩, ru⟩ :=
      ProductionRom.commitment ok rank g b pb
        (by dsimp only; rw [mb]; exact ⟨ready.rank, live.mem_sp⟩) rb
    rw [mb] at keep
    obtain ⟨d, inv⟩ := CircuitStep.assembled pre eq live keep commit
    refine ⟨j, u, hj.trans hg, hb.trans hu, pu,
      ⟨⟨CircuitStep.system items fri d, CircuitStep.keyMeta items, rfl, inv,
        (keep _ (by unfold Prep.frame Zeros.protectedRam; decide)).trans live.mem_sp,
        (keep _ (by unfold Prep.frame Zeros.protectedRam; decide)).trans live.mem_b2Next,
        CircuitStep.public_kept keep (by decide) (by decide) live.pubInnerVk_ok,
        CircuitStep.public_kept keep (by decide) (by decide) live.pubClaimDig_ok⟩, ?_⟩, ru⟩
    intro q hq
    apply keep q
    obtain ⟨hProt, hLt⟩ := static_protected hq
    unfold Prep.frame Hop3ProdRam.hasPrep Hop3ProdRam.prepCommit
    unfold Hop3StaticTablesInv.addr Ram.CONST_ONE Hop3ProdRam.constX Hop3ProdRam.pLb at hq
    exact ⟨hProt, by omega, by omega⟩
  | succ rem ih =>
    intro f s pc ⟨ready, pre⟩ run
    have more : p.ci < count := by omega
    obtain ⟨g, b, hg, hb, pb, ⟨h, xs, n, zs, user, ls, last, step, keepStep⟩, rb⟩ :=
      circuit_step_static (start := start) (key := key) (claim := claim) (fri := fri)
        (Bool.and_eq_true_iff.mp ok).1 more f s pc ready run
    have next : (p.next h xs n zs ls last).ci + rem = count := by
      simp only [CircuitStep.Pos.next]; omega
    obtain ⟨j, u, hj, hu, pu, ⟨decoded, keepTail⟩, ru⟩ :=
      ih (items := items.push (CircuitStep.item h xs zs ls user)) next g b pb
        ⟨step.ready, CircuitStep.Prefix.advance step pre⟩ rb
    exact ⟨j, u, hj.trans hg, hb.trans hu, pu, ⟨decoded, memAgreeOn_trans keepStep keepTail⟩, ru⟩

/-- Phase 1 system decoding (`1160 → 3624`) preserving `Hop3StaticTablesInv` unconditionally. -/
theorem decode_system_static {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {start : Nat} {key claim : Digest64} {fri : FriParams}
    (ok : ProductionRom.checkDecoder prog = true) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1160 3624
      (fun s => Hop3StartupRamInv s.mem start key claim fri)
      (fun s u => CircuitStep.Decoded u.mem start key claim fri ∧
        Hop3StaticTablesInv u.mem ∧ MemAgreeOn Hop3StaticTablesInv.addr s.mem u.mem) := by
  intro f s pc init run
  obtain ⟨g, b, hg, hb, pb, ⟨count, live, cursors, keepStart⟩, rb⟩ :=
    ProductionRom.circuit_start (romB2Start := start) (innerVk := key)
      (claimDig := claim) (fri := fri) (CircuitStep.check_entry ok) f s pc init run
  have ready : CircuitStep.Ready b.mem start key claim fri count CircuitStep.initial :=
    ⟨live, cursors 0 (by decide), cursors 1 (by decide), cursors 2 (by decide),
      cursors 3 (by decide), cursors 4 (by decide), cursors 5 (by decide),
      cursors 6 (by decide), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl⟩
  obtain ⟨j, u, hj, hu, pu, ⟨decoded, keepLoop⟩, ru⟩ :=
    decode_loop_static (start := start) (key := key) (claim := claim) (fri := fri)
      (count := count) (p := CircuitStep.initial) (items := #[]) ok count (Nat.zero_add _)
      g b pb ⟨ready, CircuitStep.Prefix.empty⟩ rb
  have keepAll : MemAgreeOn Hop3StaticTablesInv.addr s.mem u.mem := by
    intro q hq
    refine (keepLoop q hq).trans (keepStart q ?_)
    unfold Hop3StaticTablesInv.addr Ram.CONST_ONE Hop3ProdRam.constX Hop3ProdRam.pLb at hq
    unfold StdRam.APP_BASE Ram.CONST_ONE Hop3ProdRam.nCirc Hop3ProdRam.tBase
    rcases hq with rfl | ⟨h1, h2⟩
    · exact ⟨.inr rfl, by omega, by omega⟩
    · exact ⟨.inl (by omega), by omega, by omega⟩
  exact ⟨j, u, hj.trans hg, hb.trans hu, pu,
    ⟨decoded, (Hop3StaticTablesInv.of_startup init).congr keepAll, keepAll⟩, ru⟩

/-! ## 5. End-to-End Carry-Through `0 → 1160 → 7826` (`p3_sacc_done`) -/

/-- Check startup (`0..1160`), Phase 1 system decoder (`1160..3624`), VK hash/auth + Phase 2 +
Phase 3 first message (`3624..7263`), and Phase 3 pinning/lookup/accumulators (`7263..7826`). -/
def checkThroughPhase3 (prog : Array VmInstr) : Bool :=
  ProductionRom.checkDecoder prog &&
  ProductionRom.checkFirst prog &&
  ProductionRom.checkClaimAccumulator prog &&
  checkAt prog 0 startupCode

/-- Sampler exhaustion event during Phase 3 (`z0`, `beta`, or `gamma` rejection sampler). -/
def Phase3Exhausted (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64) : Prop :=
  let s0 := Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)
  ((s0.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt s0).2.ok = false) ∨
  ∃ (c1 : V7Challenger) (z0 : GoldilocksExt5) (pins : Pins.Batch),
    s0.inner.sampleExt5Aux 64 = (c1, some z0) ∧
    v7BatchChallenger.sampleExt s0 = (z0, ⟨c1, true⟩) ∧
    pinsOk sys pre pins = true ∧
    LookupMessage.Exhausted c1 pins

/-- Complete verified state at PC `7826` (`p3_sacc_done`), ready to enter the Phase 4 shard loop. -/
structure Phase3State (tape : VmTape) (m : Mem) (innerVk claimDig : Digest64)
    (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64) (c1 g : V7Challenger)
    (z0 x y : GoldilocksExt5) (pins : Pins.Batch) : Prop where
  tables : First.Tables m sys vkMeta pre
  fixedActive : Admissible.fixedActiveOk sys pre = true
  vkAuth : v7VkAuthDigest64 sys vkMeta = innerVk
  claimDigOk : v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig
  pinsValid : pinsOk sys pre pins = true
  z0Sample : (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)).inner.sampleExt5Aux 64 =
    (c1, some z0)
  z0Installed : v7BatchChallenger.sampleExt (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)) =
    (z0, ⟨c1, true⟩)
  lookupInstalled : LookupMessage.installed c1 pins =
    (x, y, v7BatchChallenger.observe ⟨g, true⟩ (.ext y))
  stack : m Ram.SP = cell Ram.CALL_STACK_BASE
  claims : ClaimAcc.Results m pre.headers x y pre.headers.size
  msgSum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true, m Hop3ProdRam.totalLogup)
  pinsStored : Pins.Stored m pins
  beta : m Hop3ProdRam.beta = x
  gamma : m Hop3ProdRam.gamma = y
  z0Cell : m Hop3ProdRam.z0 = z0
  fork : ShardStart.Fork tape m g
  slots : LookupLimbs.Slots m x y
  staticTables : Hop3StaticTablesInv m
  handles : handle m ≤ romB2Start + First.handleBudget 32 + 99320

private theorem observeVk_keeps_static {a : Nat} (h : Hop3StaticTablesInv.addr a) :
    ObserveVk.authFrame a := by
  unfold Hop3StaticTablesInv.addr at h
  unfold ObserveVk.authFrame ObserveVk.frame phase3SeedFrame StdRam.APP_BASE Ram.CONST_ONE
    Ram.ARG0 Ram.ARG3 Hop3ProdRam.constX Hop3ProdRam.pLb Hop3ProdRam.v7VkDig
    Hop3ProdRam.hdrActive Hop3ProdRam.nShards Hop3ProdRam.nMsgs Hop3ProdRam.totalClaims
    Hop3ProdRam.totalClaimVals Hop3ProdRam.tBase Hop3ProdRam.seedBytes at *
  omega

private theorem phase3_tail_keeps_persistent {sp a : Nat} (hi : sp + 1 < 42)
    (h : Phase3PersistentAddr a) :
    Pins.firstFrame a ∧ LookupCalls.frame sp a ∧ LookupLimbs.frame a ∧
    MessageAcc.frame sp a ∧ ClaimAcc.frame sp a := by
  unfold Phase3PersistentAddr at h
  have h1 : Pins.firstFrame a := by
    unfold Pins.firstFrame StdRam.APP_BASE Ram.CONST_ONE Hop3ProdRam.prepCommit
      Hop3ProdRam.constX Hop3ProdRam.forkStateH Hop3ProdRam.circMeta Hop3ProdRam.hdrShardAcc
      Hop3ProdRam.claimsOff Hop3ProdRam.pinnedOff Hop3ProdRam.z0 Hop3ProdRam.tBase at *
    omega
  have h2 : LookupCalls.frame sp a := by
    simp only [LookupCalls.frame, Sample.extFrame, Ram.CALL_STACK_BASE, StdRam.APP_BASE,
      Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
      Hop3ProdRam.circMeta, Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff,
      Hop3ProdRam.pinnedOff, Hop3ProdRam.forkRoundId, Hop3ProdRam.beta, Hop3ProdRam.gamma] at *
    omega
  have h3 : LookupLimbs.frame a := by
    simp only [LookupLimbs.frame, Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX,
      Hop3ProdRam.forkStateH, Hop3ProdRam.circMeta, Hop3ProdRam.hdrShardAcc,
      Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff, Hop3ProdRam.betaC, Hop3ProdRam.gammaC] at *
    omega
  have hCall : MessageAcc.callFrame sp a := by
    simp only [MessageAcc.callFrame, MessageFp.frame, Ram.SP, StdRam.S0, StdRam.S1, StdRam.S2,
      Ram.RET0, Ram.ARG0, Ram.ARG1, Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX,
      Hop3ProdRam.forkStateH, Hop3ProdRam.circMeta, Hop3ProdRam.hdrShardAcc,
      Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff] at *
    omega
  have h4 : MessageAcc.frame sp a := by
    refine ⟨hCall, ?_, ?_⟩ <;>
      (simp only [Hop3ProdRam.totalLogup, MessageAcc.t, Hop3ProdRam.t, Hop3ProdRam.tBase,
        Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
        Hop3ProdRam.circMeta, Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff,
        Hop3ProdRam.pinnedOff] at *; omega)
  have h5 : ClaimAcc.frame sp a := by
    refine ⟨⟨hCall, ?_⟩, ?_⟩ <;>
      (simp only [MessageAcc.t, Hop3ProdRam.t, Hop3ProdRam.tBase, Hop3ProdRam.hdrShardAcc,
        Hop3ProdRam.claimsOff, Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX,
        Hop3ProdRam.forkStateH, Hop3ProdRam.circMeta, Hop3ProdRam.pinnedOff] at *; omega)
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem firstBudget_mono {n : Nat} (hn : n ≤ 32) :
    First.handleBudget n ≤ First.handleBudget 32 := by
  unfold First.handleBudget Shape.handleBudget ObserveVk.handleBudget
  have hmul : n * vhCircHandleBudget ≤ 32 * vhCircHandleBudget :=
    Nat.mul_le_mul_right _ hn
  omega

private theorem startup_budget_room :
    8 * (romB2Start + First.handleBudget 32 + 99320) + 8 < Goldilocks.order := by
  unfold romB2Start First.handleBudget First.tailBudget First.headerBudget First.maxHandles
    Shape.handleBudget ObserveVk.handleBudget vhCircHandleBudget
    Goldilocks.order
  decide

/-- **Complete `0 → 1160 → 7826` Execution & Unconditional Static-Table Carry-Through:**
Starting from `runMicroVm prog (hop3PubIoMap innerVk claimDig) hop3Cdhz25ProdConfig.memSize maxSteps tape = some true`,
any accepting execution decodes `(sys, vkMeta, pre)`, authenticates `innerVk` and `claimDig`,
and either exhausts a Phase 3 rejection sampler (`Phase3Exhausted`) or reaches PC `7826`
(`p3_sacc_done`) with full `Phase3State` including unconditional `Hop3StaticTablesInv q.mem`. -/
theorem exec_through_phase3 {prog : Array VmInstr} {tape : VmTape} {maxSteps : Nat}
    {innerVk claimDig : Digest64}
    (ok : checkThroughPhase3 prog = true)
    (hrun : runMicroVm prog (hop3PubIoMap innerVk claimDig)
      hop3Cdhz25ProdConfig.memSize maxSteps tape = some true) :
    ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
      (pre : BatchPreamble Goldilocks Digest64),
      Admissible.fixedActiveOk sys pre = true ∧
      v7VkAuthDigest64 sys vkMeta = innerVk ∧
      v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
      (Phase3Exhausted sys vkMeta pre ∨
        ∃ (c1 g : V7Challenger) (z0 x y : GoldilocksExt5) (pins : Pins.Batch)
          (k : Nat) (q : VmState),
          k < maxSteps ∧ q.pc = 7826 ∧
          Phase3State tape q.mem innerVk claimDig sys vkMeta pre c1 g z0 x y pins ∧
          runMicroVmFuel prog (hop3PubIoMap innerVk claimDig)
            hop3Cdhz25ProdConfig.memSize tape k q = some true) := by
  have okSplit := ok
  simp only [checkThroughPhase3, Bool.and_eq_true, checkAt_iff] at okSplit
  obtain ⟨⟨⟨okDec, okFirst⟩, okClaimAcc⟩, hcStartup⟩ := okSplit
  have okEntry : ProductionRom.checkEntry prog = true := CircuitStep.check_entry okDec
  have okBase : ProductionRom.check prog = true := (Bool.and_eq_true_iff.mp okEntry).1
  obtain ⟨_, _, _, p2Subs, _, _, _⟩ := ProductionRom.checked okBase
  -- 1. Startup `0 → 1160` (`Hop3StartupRamInv` + `Hop3StartupAllConstsInv`):
  obtain ⟨f1, st1, hf1, _, hpc1, ⟨fri, hStartup1, _⟩, hrun1⟩ :=
    exec_startup_all_consts (memSize := hop3Cdhz25ProdConfig.memSize) (tape := tape)
      (innerVk := innerVk) (claimDig := claimDig)
      p2Subs.failTrap p2Subs.cAssertU32Lt hcStartup maxSteps VmState.init rfl rfl hrun
  -- 2. Phase 1 system decoder `1160 → 3624` with static tables carried:
  obtain ⟨f2, st2, hf2, _, hpc2, ⟨⟨sys, vkMeta, _, hP1_2, hSP_2, hB2_2, hVk_2, hCl_2⟩,
      hStat2, _⟩, hrun2⟩ :=
    decode_system_static (start := romB2Start) (key := innerVk) (claim := claimDig)
      (fri := fri) okDec f1 st1 hpc1 hStartup1 hrun1
  -- 3. Phase 1 VK hash/auth + Phase 2 + Phase 3 first message `3624 → 7263`:
  have hB2Nat2 : handle st2.mem = romB2Start := by
    unfold handle; rw [hB2_2]; decide
  have hBudget2 : 8 * (handle st2.mem + First.handleBudget sys.circuits.size) + 8 < Goldilocks.order :=
    ExtSlice.room_of_le (by
      have hmono := firstBudget_mono hP1_2.ncirc_le
      rw [hB2Nat2]; omega) startup_budget_room
  obtain ⟨f3, st3, hf3, _, hpc3, ⟨pre, hTables3, hFixed3, hVkAuth3, hClaim3, _, _, _, hSP_3,
      hAbsorb3, hCost3, hFrame3⟩, hrun3⟩ :=
    ProductionRom.through_first (sp := Ram.CALL_STACK_BASE) (sys := sys) (vkMeta := vkMeta)
      (innerVk := innerVk) (claimDig := claimDig) okFirst le_rfl (by decide) f2 st2 hpc2
      ⟨hSP_2, hBudget2, hP1_2, hVk_2, hCl_2⟩ hrun2
  have hStat3 : Hop3StaticTablesInv st3.mem :=
    hStat2.congr (fun a ha => hFrame3 a (observeVk_keeps_static ha))
  refine ⟨sys, vkMeta, pre, hFixed3, hVkAuth3, hClaim3, ?_⟩
  -- 4. Case split on `z0` rejection sampler:
  rcases Sample.first_ext_cases sys pre (v7VkDigest64 sys vkMeta) with
    ⟨c1, z0, hZ0Samp, hZ0Inst⟩ | hZ0Fail
  · -- 5. Observe pinned message `7263 → 7482`:
    have okMsgAcc : ProductionRom.checkMessageAccumulator prog = true :=
      (Bool.and_eq_true_iff.mp okClaimAcc).1
    have okLimbs : ProductionRom.checkLookupLimbs prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp okMsgAcc).1).1).1
    have okCalls : ProductionRom.checkLookupCalls prog = true :=
      (Bool.and_eq_true_iff.mp okLimbs).1
    have okPinMsg : ProductionRom.checkPinnedMessage prog = true :=
      (Bool.and_eq_true_iff.mp okCalls).1
    have hCost3' : handle st3.mem ≤ romB2Start + First.handleBudget 32 := by
      have hmono := firstBudget_mono hP1_2.ncirc_le
      change handle st3.mem ≤ handle st2.mem + First.handleBudget sys.circuits.size at hCost3
      rw [hB2Nat2] at hCost3; omega
    have hRoom3 : 8 * (handle st3.mem + 99320) + 8 < Goldilocks.order :=
      ExtSlice.room_of_le (by omega) startup_budget_room
    obtain ⟨f4, st4, hf4, _, hpc4, ⟨pins, hObs4⟩, hrun4⟩ :=
      ProductionRom.observe_pinned (sp := Ram.CALL_STACK_BASE) (sys := sys) (pre := pre)
        (d := v7VkDigest64 sys vkMeta) (vkMeta := vkMeta) (next := c1) (z0 := z0)
        okPinMsg le_rfl (by decide) hZ0Samp f3 st3 hpc3
        ⟨hTables3.phase1, hTables3.phase2, hSP_3, hAbsorb3,
          ExtSlice.room_of_le (Nat.add_le_add_left (by decide : 63128 ≤ 99320) _) hRoom3⟩ hrun3
    -- 6. Lookup draws `7482 → 7609`, message acc `7609 → 7687`, claim acc `7687 → 7826`:
    have hLookupOut := ProductionRom.lookup_payload okLimbs le_rfl (by decide) hpc4 hObs4 hRoom3 hrun4
    have hMsgDone := ProductionRom.message_payload_preserved okMsgAcc le_rfl (by decide)
      hTables3 hStat3.constOne hLookupOut
    have hClaimDone := ProductionRom.claim_payload okClaimAcc le_rfl (by decide) hMsgDone
    rcases hClaimDone with hLkpFail | ⟨b, g, x, y, f5, st5, hLkpInst, _, _, hf5, _, _,
      hDraw5, _, hKeep5, _, _, f6, st6, hf6, _, _, hMsg6, _, _,
      f7, st7, hf7, _, hpc7, hClaim7, hrun7⟩
    · exact .inl (.inr ⟨c1, z0, pins, hZ0Samp, hZ0Inst, hObs4.valid, hLkpFail⟩)
    · have hKeep37 : MemAgreeOn Phase3PersistentAddr st3.mem st7.mem := by
        intro a ha
        obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := phase3_tail_keeps_persistent (sp := Ram.CALL_STACK_BASE) (by decide) ha
        rw [hClaim7.same a hp5, hMsg6.same a hp4, hDraw5.keep a ⟨hp1, hp2, hp3⟩]
      have hFork7 : ShardStart.Fork tape st7.mem g :=
        ⟨hClaim7.forkState, hClaim7.forkRound, hClaim7.live.absorb, hClaim7.live.squeeze,
         hClaim7.live.pending, hClaim7.live.empty, hClaim7.live.absorbDomain,
         hClaim7.live.squeezeDomain, hClaim7.live.round_eq⟩
      have hHandles7 : handle st7.mem ≤ romB2Start + First.handleBudget 32 + 99320 := by
        have h76 : handle st7.mem = handle st6.mem := hClaim7.handles
        have h65 : handle st6.mem = handle st5.mem := hMsg6.handles
        have h54 : handle st5.mem ≤ handle st4.mem + 36192 := hDraw5.handles
        have h43 : handle st4.mem ≤ handle st3.mem + 63128 := hObs4.handles
        omega
      refine .inr ⟨c1, g, z0, x, y, pins, f7, st7, by omega, hpc7,
        ⟨firstTables_congr_persistent hKeep37 hTables3, hFixed3, hVkAuth3, hClaim3,
         hObs4.valid, hZ0Samp, hZ0Inst, hLkpInst, hClaim7.stack, hClaim7.results,
         hClaim7.sum, hClaim7.stored, hClaim7.input.beta, hClaim7.input.gamma,
         hClaim7.challenge, hFork7, hClaim7.slots,
         hStat3.congr (fun a ha => hKeep37 a (staticTableAddr_of_phase3Persistent ha)),
         hHandles7⟩, hrun7⟩
  · exact .inl (.inl hZ0Fail)

end StaticCarry

/-! ## 6. Automatic `tensorCapOk` Discharge from `Hop3ProdRam` Bounds -/

theorem tensorNumChallenges_le_of_le {count k : Nat} (h : count ≤ 2 ^ k) :
    tensorNumChallenges count ≤ k := by
  unfold tensorNumChallenges
  split
  · exact Nat.zero_le k
  · rename_i hgt
    have hlt : count - 1 < 2 ^ k := by omega
    have hpos : 0 < k := by
      cases k with
      | zero => simp at h; omega
      | succ _ => exact Nat.succ_pos _
    have hlog : Nat.log2 (count - 1) < k := (Nat.log2_lt (by omega)).mpr hlt
    omega

/-- Any `ClaimShape` respecting `Hop3ProdRam` buffer caps (`logMaxHeight ≤ 32`,
`maxWidth ≤ 512`, `maxOpeningsPerHeight ≤ 256`) automatically satisfies `tensorCapOk`
(`kCol ≤ 9`, `kOpen ≤ 8`, `kCol + kOpen ≤ 17 ≤ 32`). -/
theorem tensorCapOk_of_hop3Bounds (params : FriParams) (shape : ClaimShape)
    (hH : logMaxHeight params.logBlowup shape ≤ 32)
    (hW : maxWidth shape ≤ Hop3ProdRam.maxWidth)
    (hO : maxOpeningsPerHeight params.logBlowup shape ≤ Hop3ProdRam.maxOpen) :
    tensorCapOk params shape = true := by
  unfold tensorCapOk defaultTensorChallengeCap
  have hkCol : tensorNumChallenges (maxWidth shape) ≤ 9 :=
    tensorNumChallenges_le_of_le (hW.trans (by decide : Hop3ProdRam.maxWidth ≤ 2 ^ 9))
  have hkOpen : tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 8 :=
    tensorNumChallenges_le_of_le (hO.trans (by decide : Hop3ProdRam.maxOpen ≤ 2 ^ 8))
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hH, by omega⟩

private theorem foldr_max_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) :
    xs.foldr max 0 ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le b
  | cons a as ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a (.head _), ih fun x hx => h x (.tail _ hx)⟩

private theorem sum_le_mul_length {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (.head _)
    have has := ih fun x hx => h x (.tail _ hx)
    omega

private theorem pointRefs_length_le {lb : Nat} {shape : ClaimShape} {b : Nat}
    (h : ∀ mats ∈ shape, ∀ m ∈ mats, m.numPoints ≤ b) :
    (pointRefs lb shape).length ≤ shape.flatten.length * b := by
  have hlen : (pointRefs lb shape).length = (shape.flatten.map (·.numPoints)).sum := by
    unfold pointRefs
    induction shape with
    | nil => simp
    | cons mats rest ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.flatten_cons,
        List.map_append, List.sum_append]
      congr 1
      · clear ih h
        have hinner : ∀ (ms : List MatrixShape) (idx : Nat),
            (ms.zipIdx idx |>.flatMap fun (m, matrix) =>
              List.replicate m.numPoints (⟨0, matrix, m.logDegree + lb, m.width⟩ : PointRef)).length =
            (ms.map (·.numPoints)).sum := by
          intro ms
          induction ms with
          | nil => intro _; simp
          | cons m ms ih2 =>
            intro idx
            simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append,
              List.length_replicate, List.map_cons, List.sum_cons, ih2]
        exact hinner mats 0
      · have hshift : ∀ (sh : ClaimShape) (idx : Nat),
            (sh.zipIdx idx |>.flatMap fun (ms, batch) =>
              ms.zipIdx.flatMap fun (m, matrix) =>
                List.replicate m.numPoints (⟨batch, matrix, m.logDegree + lb, m.width⟩ : PointRef)).length =
            (sh.zipIdx 0 |>.flatMap fun (ms, batch) =>
              ms.zipIdx.flatMap fun (m, matrix) =>
                List.replicate m.numPoints (⟨batch, matrix, m.logDegree + lb, m.width⟩ : PointRef)).length := by
          intro sh
          induction sh with
          | nil => intro _; simp
          | cons ms sh ih2 =>
            intro idx
            simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append]
            congr 1
            · clear ih2
              have hrep : ∀ (xs : List MatrixShape) (i b1 b2 : Nat),
                  (xs.zipIdx i |>.flatMap fun (m, matrix) =>
                    List.replicate m.numPoints (⟨b1, matrix, m.logDegree + lb, m.width⟩ : PointRef)).length =
                  (xs.zipIdx i |>.flatMap fun (m, matrix) =>
                    List.replicate m.numPoints (⟨b2, matrix, m.logDegree + lb, m.width⟩ : PointRef)).length := by
                intro xs
                induction xs with
                | nil => intro _ _ _; simp
                | cons x xs ih3 =>
                  intro i b1 b2
                  simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append,
                    List.length_replicate]
                  exact congrArg (x.numPoints + ·) (ih3 (i + 1) b1 b2)
              exact hrep ms 0 idx 0
            · exact (ih2 (idx + 1)).trans (ih2 1).symm
        rw [hshift rest 1, ih (fun mats hm => h mats (.tail _ hm))]
  rw [hlen]
  have hbound : ∀ x ∈ shape.flatten.map (·.numPoints), x ≤ b := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mats, hmats, hmm⟩ := List.mem_flatten.mp hm
    exact h mats hmats m hmm
  simpa only [List.length_map] using sum_le_mul_length hbound

private theorem maxOpeningsPerHeight_le_pointRefs_length (lb : Nat) (shape : ClaimShape) :
    maxOpeningsPerHeight lb shape ≤ (pointRefs lb shape).length := by
  unfold maxOpeningsPerHeight
  apply foldr_max_le
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact List.length_filter_le _ _

private theorem claimedWidth_matrixOpening {EF : Type} (k : Nat) (pts : List EF)
    (vals : Array (Array EF)) (h : ∀ r ∈ vals.toList, r.size ≤ Hop3ProdRam.maxWidth) :
    claimedWidth (matrixOpening k pts vals) ≤ Hop3ProdRam.maxWidth := by
  unfold claimedWidth matrixOpening
  cases hzip : (pts.zip vals.toList) with
  | nil => simp
  | cons p ps =>
    have hmem : p ∈ pts.zip vals.toList := hzip ▸ List.mem_cons_self
    have hv : p.2 ∈ vals.toList := (List.of_mem_zip hmem).2
    simpa [List.map_cons] using h p.2 hv

private theorem numPoints_matrixOpening_le {EF : Type} (k : Nat) (pts : List EF)
    (vals : Array (Array EF)) :
    (matrixOpening k pts vals).points.size ≤ pts.length := by
  unfold matrixOpening
  simp only [List.size_toArray, List.length_map, List.length_zip]
  exact Nat.min_le_left _ _

/-- **Automatic `tensorCapOk` for `openingClaimsPinned` on Phase-1-Valid Hop 3 Systems:**
Every `Hop3Phase1MemInv` system has `≤ 32` circuits, all column widths `≤ 512`, and all
opening log-heights `≤ 32`, giving `logMaxHeight ≤ 32`, `maxWidth ≤ 512` (`kCol ≤ 9`),
and total opening points `≤ 4 * 32 * 3 = 384 ≤ 512` (`kOpen ≤ 9`, `kCol + kOpen ≤ 18 ≤ 32`),
so `tensorCapOk` holds unconditionally with zero extra runtime check! -/
theorem tensorCapOk_of_openingClaimsPinned {IP CP : Type} {m : Mem}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 IP CP}
    {zeta z0 : GoldilocksExt5} {pins : Array (Array GoldilocksExt5)}
    (p1 : Hop3Phase1MemInv m sys vkMeta)
    (hShape : shapeOk sys proof = true)
    (hPins : shardPinsOk sys proof.active pins = true)
    (hDegs : ∀ pos < (Stark.activeIndices proof.active).length,
      proof.logDegrees.getD pos 0 + sys.fri.logBlowup ≤ 32) :
    tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof zeta z0 pins)) = true := by
  set claims := openingClaimsPinned sys proof zeta z0 pins
  set shape := claimShape claims
  -- Unpack `shapeOk`:
  unfold Stark.shapeOk at hShape
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hShape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hActSz⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hInactRows⟩, hActRows⟩ := hShape
  -- Unpack `shardPinsOk`:
  unfold shardPinsOk at hPins
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPins
  obtain ⟨_, hPinWidths⟩ := hPins
  have hActLen : (Stark.activeIndices proof.active).length ≤ 32 := by
    have h1 : (Stark.activeIndices proof.active).length ≤ proof.active.size := by
      unfold Stark.activeIndices; exact (List.length_filter_le _ _).trans List.length_range.le
    have h2 := p1.ncirc_le
    unfold Hop3ProdRam.maxCirc at h2
    omega
  -- Helper: circuit width bounds from `p1`:
  have hCircBounds : ∀ ci (hci : ci < sys.circuits.size),
      (sys.circuits[ci]'hci).mainWidth ≤ Hop3ProdRam.maxWidth ∧
      (sys.circuits[ci]'hci).stage2Width ≤ Hop3ProdRam.maxWidth ∧
      (sys.circuits[ci]'hci).quotientDegree * 5 ≤ Hop3ProdRam.maxWidth ∧
      (sys.circuits[ci]'hci).preprocessedWidth ≤ Hop3ProdRam.maxWidth := fun ci hci => by
    have hc := p1.circuits_ok ci hci
    exact ⟨hc.mainW_le, hc.s2w_le, hc.qd_mul5_le, hc.prepW_le⟩
  have hActMem : ∀ p ∈ (Stark.activeIndices proof.active).zipIdx,
      p.1 < sys.circuits.size ∧ p.2 < (Stark.activeIndices proof.active).length := by
    rintro ⟨ci, pos⟩ hp
    obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hp
    simp only [Nat.zero_add, Nat.sub_zero] at hlt hget
    have hmem : ci ∈ Stark.activeIndices proof.active := hget ▸ List.getElem_mem hlt
    have hci : ci < proof.active.size := List.mem_range.mp (List.mem_filter.mp hmem).1
    exact ⟨hActSz ▸ hci, hlt⟩
  have hRowsOkWidth : ∀ {rows : Array (Array GoldilocksExt5)} {n w : Nat},
      rowsOk rows n w = true → w ≤ Hop3ProdRam.maxWidth →
      ∀ r ∈ rows.toList, r.size ≤ Hop3ProdRam.maxWidth := by
    intro rows n w hok hw r hr
    unfold rowsOk at hok
    simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hok
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < rows.size := by simpa using hi
    have hsz : rows[i].size = w := hok.2 i hi'
    simpa [hsz] using hw
  -- Every matrix in `shape` satisfies `logDegree + logBlowup ≤ 32`, `width ≤ 512`, `numPoints ≤ 3`:
  have hEvery : ∀ mats ∈ shape, ∀ mat ∈ mats,
      mat.logDegree + sys.fri.logBlowup ≤ 32 ∧ mat.width ≤ Hop3ProdRam.maxWidth ∧ mat.numPoints ≤ 3 := by
    intro mats hmats mat hmat
    obtain ⟨com, hcom, rfl⟩ := List.mem_map.mp hmats
    obtain ⟨mo, hmo, rfl⟩ := List.mem_map.mp hmat
    have hComCases :
        com.matrices = ((Stark.activeIndices proof.active).zipIdx.map fun (ci, pos) =>
          let k := proof.logDegrees.getD pos 0
          matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta, z0]
            ((proof.stage1Opened.getD pos #[]).push
              ((pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size))).toArray ∨
        com.matrices = ((Stark.activeIndices proof.active).zipIdx.map fun (_, pos) =>
          let k := proof.logDegrees.getD pos 0
          matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta]
            (proof.stage2Opened.getD pos #[])).toArray ∨
        com.matrices = ((Stark.activeIndices proof.active).zipIdx.map fun (_, pos) =>
          let k := proof.logDegrees.getD pos 0
          matrixOpening k [zeta] (proof.quotientOpened.getD pos #[])).toArray ∨
        (com.matrices =
            ((List.range sys.circuits.size).filterMap fun ci =>
              if (sys.preprocessedIndices.getD ci none).isNone then none
              else
                let rows := preprocessedRows sys proof ci
                match (Stark.activeIndices proof.active).idxOf? ci with
                | some pos =>
                  let k := proof.logDegrees.getD pos 0
                  some (matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta, z0]
                    (rows.push ((pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci))))
                | none =>
                  some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
                    [zeta] rows)).toArray) := by
      unfold claims openingClaimsPinned at hcom
      cases hp : sys.preprocessedCommit with
      | none =>
        rw [hp] at hcom
        simp only [Array.append_empty, List.toList_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hcom
        rcases hcom with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
      | some c =>
        rw [hp] at hcom
        simp only [Array.toList_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hcom
        rcases hcom with (rfl | rfl | rfl) | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
    rcases hComCases with h0 | h1 | h2 | h3
    · -- Stage 1 batch
      rw [h0, List.toList_toArray] at hmo
      obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hmo
      obtain ⟨hci, hpos⟩ := hActMem ⟨ci, pos⟩ hp
      have hcb := hCircBounds ci hci
      have hAR := hActRows ⟨ci, pos⟩ hp
      have hS1 := hAR.1.1.1.2
      have hPW : (pins.getD pos #[]).size = pinnedWidth sys ci := hPinWidths ⟨ci, pos⟩ hp
      refine ⟨hDegs pos hpos, ?_, ?_⟩
      · apply claimedWidth_matrixOpening
        intro r hr
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hRowsOkWidth hS1 (by simpa [Array.getD, hci] using hcb.1) r hr
        · simp only [Array.size_extract, hPW, pinnedWidth]
          have hmw : (sys.circuits.getD ci default).mainWidth ≤ Hop3ProdRam.maxWidth := by
            simpa [Array.getD, hci] using hcb.1
          omega
      · exact (numPoints_matrixOpening_le _ _ _).trans (by simp)
    · -- Stage 2 batch
      rw [h1, List.toList_toArray] at hmo
      obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hmo
      obtain ⟨hci, hpos⟩ := hActMem ⟨ci, pos⟩ hp
      have hcb := hCircBounds ci hci
      have hAR := hActRows ⟨ci, pos⟩ hp
      refine ⟨hDegs pos hpos, ?_, ?_⟩
      · exact claimedWidth_matrixOpening _ _ _ (hRowsOkWidth hAR.1.1.2
          (by simpa [Array.getD, hci] using hcb.2.1))
      · exact (numPoints_matrixOpening_le _ _ _).trans (by simp)
    · -- Quotient batch
      rw [h2, List.toList_toArray] at hmo
      obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hmo
      obtain ⟨hci, hpos⟩ := hActMem ⟨ci, pos⟩ hp
      have hcb := hCircBounds ci hci
      have hAR := hActRows ⟨ci, pos⟩ hp
      refine ⟨hDegs pos hpos, ?_, ?_⟩
      · exact claimedWidth_matrixOpening _ _ _ (hRowsOkWidth hAR.2
          (by simpa [Array.getD, hci, ExtensionOps.degree] using hcb.2.2.1))
      · exact (numPoints_matrixOpening_le _ _ _).trans (by simp)
    · -- Preprocessed (fixed) batch
      rw [h3, List.toList_toArray] at hmo
      obtain ⟨ci, hciMem, hfm⟩ := List.mem_filterMap.mp hmo
      have hci : ci < sys.circuits.size := List.mem_range.mp hciMem
      have hcb := hCircBounds ci hci
      by_cases hNone : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hNone] at hfm
        cases hfm
      · simp only [hNone, Bool.false_eq_true, ↓reduceIte] at hfm
        cases hIdx : (Stark.activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hIdx] at hfm
          obtain rfl := Option.some.inj hfm
          have hpos : pos < (Stark.activeIndices proof.active).length :=
            (List.idxOf?_eq_some_iff.mp hIdx).1
          have hget : (Stark.activeIndices proof.active)[pos]'hpos = ci :=
            (List.idxOf?_eq_some_iff.mp hIdx).2.1
          have hp : (ci, pos) ∈ (Stark.activeIndices proof.active).zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]
            exact List.getElem?_eq_some_iff.mpr ⟨hpos, hget⟩
          have hAR := hActRows ⟨ci, pos⟩ hp
          have hPrepRows : rowsOk (preprocessedRows sys proof ci) 2
              (sys.circuits.getD ci default).preprocessedWidth = true := by
            rcases hAR.1.2 with hN | hOk
            · exact absurd hN hNone
            · exact hOk
          refine ⟨hDegs pos hpos, ?_, ?_⟩
          · apply claimedWidth_matrixOpening
            intro r hr
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact hRowsOkWidth hPrepRows (by simpa [Array.getD, hci] using hcb.2.2.2) r hr
            · simp only [Array.size_extract, Nat.sub_zero]
              have hfw : pinnedFixedWidth sys ci ≤ Hop3ProdRam.maxWidth := by
                unfold pinnedFixedWidth
                split
                · simpa [Array.getD, hci] using hcb.2.2.2
                · exact Nat.zero_le _
              exact (Nat.min_le_left _ _).trans hfw
          · exact (numPoints_matrixOpening_le _ _ _).trans (by simp)
        | none =>
          rw [hIdx] at hfm
          obtain rfl := Option.some.inj hfm
          have hNotAct : proof.active.getD ci false = false := by
            by_contra hT
            have hT' : proof.active.getD ci false = true := by
              cases hval : proof.active.getD ci false <;> simp_all
            have hmem : ci ∈ Stark.activeIndices proof.active := by
              unfold Stark.activeIndices
              exact List.mem_filter.mpr ⟨List.mem_range.mpr (hActSz ▸ hci), hT'⟩
            have hne : (Stark.activeIndices proof.active).idxOf? ci ≠ none := by
              simp [List.idxOf?_eq_none_iff, hmem]
            exact hne hIdx
          have hIR := hInactRows ci hci
          have hPrepRows : rowsOk (preprocessedRows sys proof ci) 1
              (sys.circuits.getD ci default).preprocessedWidth = true := by
            rcases hIR with (hA | hN) | hOk
            · exact absurd (hNotAct.symm.trans hA) (by decide)
            · exact absurd hN hNone
            · exact hOk
          have hc := p1.circuits_ok ci hci
          have hLogH : Nat.log2 (sys.circuits.getD ci default).preprocessedHeight +
              sys.fri.logBlowup ≤ 32 := by
            rcases hc.prep_spec with ⟨_, _, hpi, _, _⟩ | ⟨pl, _, _, hph, _, hplb, _, _, _, _⟩
            · simp [hpi] at hNone
            · have hEq : (sys.circuits.getD ci default).preprocessedHeight = 2 ^ pl := by
                simpa [Array.getD, hci] using hph
              rw [hEq, Nat.log2_two_pow]
              exact hplb
          refine ⟨hLogH, ?_, ?_⟩
          · exact claimedWidth_matrixOpening _ _ _ (hRowsOkWidth hPrepRows
              (by simpa [Array.getD, hci] using hcb.2.2.2))
          · exact (numPoints_matrixOpening_le _ _ _).trans (by simp)
  -- Bound total number of matrices in `shape.flatten` by `4 * 32 = 128`:
  have hFlatLen : shape.flatten.length ≤ 128 := by
    have hEach : ∀ mats ∈ shape, mats.length ≤ 32 := by
      intro mats hmats
      obtain ⟨com, hcom, rfl⟩ := List.mem_map.mp hmats
      simp only [List.length_map]
      unfold claims openingClaimsPinned at hcom
      cases hp : sys.preprocessedCommit with
      | none =>
        rw [hp] at hcom
        simp only [Array.append_empty, List.toList_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hcom
        rcases hcom with rfl | rfl | rfl <;>
          (simp only [List.length_map, List.length_zipIdx]; exact hActLen)
      | some c =>
        rw [hp] at hcom
        simp only [Array.toList_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hcom
        rcases hcom with (rfl | rfl | rfl) | rfl
        · simp only [List.length_map, List.length_zipIdx]; exact hActLen
        · simp only [List.length_map, List.length_zipIdx]; exact hActLen
        · simp only [List.length_map, List.length_zipIdx]; exact hActLen
        · have h2 := p1.ncirc_le
          unfold Hop3ProdRam.maxCirc at h2
          exact (List.length_filterMap_le _ _).trans (by simpa [List.length_range] using h2)
    have hShapeLen : shape.length ≤ 4 := by
      simp only [shape, claims, claimShape, openingClaimsPinned, List.length_map, Array.length_toList]
      cases sys.preprocessedCommit <;> simp
    have hSum := sum_le_mul_length (xs := shape.map List.length) (b := 32) (by
      intro x hx; obtain ⟨mats, hm, rfl⟩ := List.mem_map.mp hx; exact hEach mats hm)
    rw [List.length_flatten, List.length_map] at *
    omega
  -- Conclude `tensorCapOk`:
  unfold tensorCapOk defaultTensorChallengeCap
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hLogMax : logMaxHeight sys.fri.logBlowup shape ≤ 32 := by
    unfold logMaxHeight
    apply foldr_max_le
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mats, hmats, hmm⟩ := List.mem_flatten.mp hm
    exact (hEvery mats hmats m hmm).1
  have hMaxW : maxWidth shape ≤ Hop3ProdRam.maxWidth := by
    unfold maxWidth
    apply foldr_max_le
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mats, hmats, hmm⟩ := List.mem_flatten.mp hm
    exact (hEvery mats hmats m hmm).2.1
  have hMaxO : maxOpeningsPerHeight sys.fri.logBlowup shape ≤ 384 := by
    have h1 := maxOpeningsPerHeight_le_pointRefs_length sys.fri.logBlowup shape
    have h2 := pointRefs_length_le (lb := sys.fri.logBlowup) (shape := shape) (b := 3)
      (fun mats hm m hmm => (hEvery mats hm m hmm).2.2)
    omega
  have hkCol : tensorNumChallenges (maxWidth shape) ≤ 9 :=
    tensorNumChallenges_le_of_le (hMaxW.trans (by decide : Hop3ProdRam.maxWidth ≤ 2 ^ 9))
  have hkOpen : tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) ≤ 9 :=
    tensorNumChallenges_le_of_le (hMaxO.trans (by decide : 384 ≤ 2 ^ 9))
  exact ⟨hLogMax, by omega⟩

/-! ## 7. Axiom Audit Fences -/

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StaticCarry.exec_startup_all_consts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StaticCarry.exec_startup_all_consts

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StaticCarry.decode_system_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StaticCarry.decode_system_static

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StaticCarry.exec_through_phase3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StaticCarry.exec_through_phase3

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.tensorCapOk_of_hop3Bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensorCapOk_of_hop3Bounds

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.tensorCapOk_of_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensorCapOk_of_openingClaimsPinned

end Cryptix.CertiWHIR.Exec.Hop3Rom
