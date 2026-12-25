import CryptixProofs.CertiFRI.Qrom.CompactSingleQrom
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZkSingle
import CryptixProofs.CertiFRI.Exec.Stark.HidingUnpruneShard
import CryptixProofs.CertiFRI.P3.CompactZkTransfer
import CryptixProofs.CertiFRI.P3.ByteFaithfulZkSingle
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyed

/-!
# Concrete Standard-QRO Soundness for 1-Shard Outer Compact Verifiers (Hiding / `v6-zk`)

Provides the concrete-bridge unconditional standard-QRO soundness engine for CertiFRI's hiding
(`v6-zk`) 1-shard multi-arity single-proof verifier (`Stark.verifyTensorMultiArityZk` with salted
pruned openings) and its compact byte-codec wrapper (`verifyCompactZkSpongeAccepts`, matching
`Profile.verifyCompactZkBytes` byte-for-byte with keyed BLAKE3 replaced by the concrete finite
ideal-sponge + Merkle QRO).

## Architecture

1. **Concrete finite ideal-sponge + Merkle QRO (`SingleZkSpongeQuery`, `singleZkSpongeOracle`):**
   Reuses `concreteSpongeBridge`, `concreteEncQuery`, `concreteSpongeOracle`, `PinnedSpongeAns`,
   `pinnedOpY`, `pinnedY0` over explicit computable hiding bounds `(starkSpongeMaxSteps B 32,
   singleZkSpongeChunkMax sys prm B 3 32, singleZkSpongeRowMax sys prm 3 3 sw)` depending ONLY on
   `(sys, prm, sw, B)` and independent of `sys.preprocessedCommit`.
2. **Automatic `CompInDomain` discharge (`compInDomain_shardCompMultiSingleZk_of_accepts`):**
   Every covered hiding single-proof attempt `a` accepted by
   `verifyTensorMultiArityPrunedSpongeAcceptsZk` automatically satisfies `CompInDomain` for
   `shardCompTensorMultiPrunedSpongeZk` (and `fixedTreeZk` satisfies `CompInDomain` for
   `merkleRootComp`).
3. **Lightweight `RunFactsZk` transfer (zero `checkAfterChallengesTensorMultiArityZk` congruence):**
   Calls `unpruneFactsZk_of_check` once on `fH` and transfers `RunFactsZk` directly to `fD` via
   `Outcome.run_eq` on `deriveSpongeA` and `verifyWithTensorZk` (`run_verifyWithTensorZk`), then
   invokes `shard_goodTensorMultiSpongeJ_of_derive_verifyZk` + `inShardBallZk_fixed_eq_fixedInterp`.
4. **Pre-adversary honest classical hiding keygen (`stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond`):**
   Classical keygen runs `d_H := singleFixedRootZkH s₀ sys T prm sw σ B.toBounds H`
   (`≤ NT := fixedRootQueriesZk starkModel sys T` hash queries) BEFORE the `Q`-query quantum
   adversary `advU d_H` begins, yielding `OneShardStatementHoldsFieldFixedZk starkModel sys T
   (attempt d_H a).preamble` (full fixed-column agreement with `T` + lookup balance in the field;
   plus plain-constraint corollary `OneShardStatementHoldsFieldPlainFixedZk`).
5. **Compact hiding byte-codec wrapper (`verifyCompactZkSpongeAccepts`):**
   Mirrors `Profile.verifyCompactZkBytes` (`Cryptix/CertiFRI/P3/CompactZk.lean:101`) byte-for-byte
   (`decodeZkKey`, `ZkKey.toSystem`, `decodeClaims`, `decodeCompactV6Zk`, `zkSingleWireOk`,
   `P.singleChecksZk`, `P.statementAdmitted`) while replacing keyed BLAKE3 with the concrete
   ideal-sponge + Merkle QRO, automatically discharging `SingleCoveredZk P.bounds.toBounds` for
   ANY `P.bounds.claims` (including `claims = 1` and Track C8's `claims = 4`).
-/

namespace Cryptix.CertiFRI.Qrom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Exec.Transcript (answer)

/-! ## 1. Concrete Finite Query Domain & `CompInDomain` for Hiding 1-Shard Single Proofs -/

section SingleZkSpongeDomain

attribute [local irreducible] levelClaims

variable {F EF D_dig K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-- Upper bound on the width of any per-circuit matrix in `hidingShape` (with extension degree `d`). -/
def maxWidthBoundZk (sys : System F D_dig) (d : ℕ) : ℕ :=
  (sys.circuits.toList.map fun c =>
    max (max c.mainWidth c.stage2Width)
      (max (c.zkSlices * d) c.preprocessedWidth)).foldr max 0

/-- Upper bound on the length of every `RawMsg` in `nextMsgTensorMultiZk` for a covered hiding
single proof. -/
def singleZkSpongeChunkMax (sys : System F D_dig) (prm : HidingParams) (B : Bounds)
    (d twoAdicity : ℕ) : ℕ :=
  max (singleFirstMsgMax sys B)
    (max (3 + sys.circuits.size)
      (max (7 * sys.circuits.size * maxWidthBoundZk sys d + sys.circuits.size * d +
              prm.randomizerWidth)
        (twoAdicity + sys.fri.finalPolyLen + 4)))

/-- Upper bound on the total leaf row width hashed by `shardCompTensorMultiPrunedSpongeZk` and
`merkleRootComp spongeIface (fixedTreeZk ...)`, independent of `sys.preprocessedCommit`. -/
def singleZkSpongeRowMax (sys : System F D_dig) (prm : HidingParams) (d lw sw : ℕ) : ℕ :=
  max (sys.circuits.size * (maxWidthBoundZk sys d + d) + prm.randomizerWidth +
        (sys.circuits.size + 1) * sw)
      (2 ^ max 1 sys.fri.maxLogArity * lw + sw)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem length_saltGroups_le (dims : List Dimensions) :
    (saltGroups dims).length ≤ dims.length := by
  unfold saltGroups
  have hnd : ((List.range (Merkle.maxLogHeight dims + 1)).reverse.filter
      (Merkle.hasHeight dims)).Nodup :=
    (List.nodup_reverse.mpr List.nodup_range).filter _
  have hsub : ((List.range (Merkle.maxLogHeight dims + 1)).reverse.filter
      (Merkle.hasHeight dims)).toFinset ⊆ (dims.map (·.logHeight)).toFinset := by
    intro h hh
    have hf := (List.mem_filter.mp (List.mem_toFinset.mp hh)).2
    simp only [Merkle.hasHeight, List.any_eq_true, decide_eq_true_eq] at hf
    obtain ⟨d, hd, hdh⟩ := hf
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, hdh⟩)
  calc
    ((List.range (Merkle.maxLogHeight dims + 1)).reverse.filter (Merkle.hasHeight dims)).length
      = ((List.range (Merkle.maxLogHeight dims + 1)).reverse.filter
          (Merkle.hasHeight dims)).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (dims.map (·.logHeight)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (dims.map (·.logHeight)).length := List.toFinset_card_le _
    _ = dims.length := List.length_map _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem dimsZk_widths_sum_le (sw : ℕ) (dims : Array Dimensions) :
    ((dimsZk sw dims).toList.map (·.width)).sum ≤
      (dims.toList.map (·.width)).sum + dims.size * sw := by
  unfold dimsZk saltDims
  rw [Array.toList_append, List.map_append, List.sum_append]
  have hsalt : (((saltGroups dims.toList).map fun h =>
      ({ width := sw, logHeight := h } : Dimensions)).toArray.toList.map (·.width)).sum =
      (saltGroups dims.toList).length * sw := by
    rw [List.toList_toArray, List.map_map]
    have hconst : ∀ l : List ℕ, (l.map fun _ => sw).sum = l.length * sw := by
      intro l; induction l with
      | nil => simp
      | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    exact hconst (saltGroups dims.toList)
  rw [hsalt]
  have hlen : (saltGroups dims.toList).length ≤ dims.size := by
    simpa [Array.length_toList] using length_saltGroups_le dims.toList
  exact Nat.add_le_add_left (Nat.mul_le_mul_right sw hlen) _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_maxWidthBoundZk_le (sys : System F D_dig) (d : ℕ) {ci : ℕ}
    (hci : ci < sys.circuits.size) :
    let c := sys.circuits.getD ci default
    c.mainWidth ≤ maxWidthBoundZk sys d ∧
    c.stage2Width ≤ maxWidthBoundZk sys d ∧
    c.zkSlices * d ≤ maxWidthBoundZk sys d ∧
    c.preprocessedWidth ≤ maxWidthBoundZk sys d := by
  have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_max_left ..
      · exact (ih hrest).trans (Nat.le_max_right ..)
  dsimp only
  have hget : sys.circuits.getD ci default = sys.circuits[ci] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci]
  rw [hget]
  have hmem : sys.circuits[ci] ∈ sys.circuits.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hci)
  have hle :
      max (max sys.circuits[ci].mainWidth sys.circuits[ci].stage2Width)
        (max (sys.circuits[ci].zkSlices * d) sys.circuits[ci].preprocessedWidth) ≤
      maxWidthBoundZk sys d :=
    hfold _ _ (List.mem_map.mpr ⟨sys.circuits[ci], hmem, rfl⟩)
  omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem length_activeIndices_le_zk (active : Array Bool) :
    (activeIndices active).length ≤ active.size := by
  unfold activeIndices
  exact (List.length_filter_le ..).trans (by simp)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_activeIndices_lt_zk {active : Array Bool} {ci : ℕ}
    (h : ci ∈ activeIndices active) : ci < active.size := by
  unfold activeIndices at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hidingShape_bounds (sys : System F D_dig) (d : ℕ) (prm : HidingParams)
    (active : Array Bool) (logDegrees : Array ℕ) (hact : active.size = sys.circuits.size) :
    let sh := hidingShape sys d prm active logDegrees
    (∀ b : Fin sh.length,
      ((batchDims sys.fri.logBlowup (sh.getD b.val [])).toList.map (·.width)).sum ≤
        sys.circuits.size * (maxWidthBoundZk sys d + d) + prm.randomizerWidth ∧
      (batchDims sys.fri.logBlowup (sh.getD b.val [])).size ≤ sys.circuits.size + 1) ∧
    (sh.flatten.map fun ms => ms.numPoints * ms.width).sum ≤
      7 * sys.circuits.size * maxWidthBoundZk sys d + sys.circuits.size * d + prm.randomizerWidth := by
  have hsum_le : ∀ (l : List MatrixShape) (C : ℕ),
      (∀ m ∈ l, m.width ≤ C) → (l.map (·.width)).sum ≤ l.length * C := by
    intro l C hl
    induction l with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl m List.mem_cons_self
      have h2 := ih fun m' hm' => hl m' (List.mem_cons_of_mem m hm')
      omega
  have hpts_le : ∀ (l : List MatrixShape) (P C : ℕ),
      (∀ m ∈ l, m.numPoints ≤ P ∧ m.width ≤ C) →
      (l.map fun m => m.numPoints * m.width).sum ≤ l.length * (P * C) := by
    intro l P C hl
    induction l with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl m List.mem_cons_self
      have h2 := ih fun m' hm' => hl m' (List.mem_cons_of_mem m hm')
      have hmul : m.numPoints * m.width ≤ P * C := Nat.mul_le_mul h1.1 h1.2
      omega
  have hact_le : (activeIndices active).length ≤ sys.circuits.size :=
    (length_activeIndices_le_zk active).trans hact.le
  have hts_len : ∀ (w : ℕ → ℕ) (np : ℕ),
      (zkTraceShapes (activeIndices active) logDegrees w np).length ≤ sys.circuits.size := by
    intro w np
    unfold zkTraceShapes
    rw [List.length_map, List.length_zipIdx]
    exact hact_le
  have hts_mem : ∀ (w : ℕ → ℕ) (np : ℕ),
      (∀ ci < sys.circuits.size, w ci ≤ maxWidthBoundZk sys d) →
      ∀ m ∈ zkTraceShapes (activeIndices active) logDegrees w np,
        m.numPoints ≤ np ∧ m.width ≤ maxWidthBoundZk sys d := by
    intro w np hw m hm
    unfold zkTraceShapes at hm
    obtain ⟨⟨ci, pos⟩, hmem, rfl⟩ := List.mem_map.mp hm
    have hci : ci < sys.circuits.size := by
      rw [← hact]
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
      exact mem_activeIndices_lt_zk (by simpa [hget] using List.getElem_mem hlt)
    exact ⟨le_rfl, hw ci hci⟩
  have hfs_len : (zkFixedShapes sys (activeIndices active) logDegrees).length ≤ sys.circuits.size := by
    unfold zkFixedShapes
    exact (List.length_filterMap_le ..).trans (by simp)
  have hfs_mem : ∀ m ∈ zkFixedShapes sys (activeIndices active) logDegrees,
      m.numPoints ≤ 2 ∧ m.width ≤ maxWidthBoundZk sys d := by
    intro m hm
    unfold zkFixedShapes at hm
    obtain ⟨ci, hci_mem, hci_eq⟩ := List.mem_filterMap.mp hm
    have hci_lt : ci < sys.circuits.size := List.mem_range.mp hci_mem
    split at hci_eq
    · cases hci_eq
    · have hwci : (sys.circuits[ci]'hci_lt).preprocessedWidth ≤ maxWidthBoundZk sys d := by
        have := (mem_maxWidthBoundZk_le sys d hci_lt).2.2.2
        simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci_lt] using this
      split at hci_eq <;> cases hci_eq
      · exact ⟨by simp, hwci⟩
      · exact ⟨by simp, hwci⟩
  have h0_w : ∀ m ∈ zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).mainWidth) 2,
      m.numPoints ≤ 2 ∧ m.width ≤ maxWidthBoundZk sys d :=
    hts_mem _ 2 fun ci hci => (mem_maxWidthBoundZk_le sys d hci).1
  have h1_w : ∀ m ∈ zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).stage2Width) 2,
      m.numPoints ≤ 2 ∧ m.width ≤ maxWidthBoundZk sys d :=
    hts_mem _ 2 fun ci hci => (mem_maxWidthBoundZk_le sys d hci).2.1
  have h2_w : ∀ m ∈ zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).zkSlices * d) 1,
      m.numPoints ≤ 1 ∧ m.width ≤ maxWidthBoundZk sys d :=
    hts_mem _ 1 fun ci hci => (mem_maxWidthBoundZk_le sys d hci).2.2.1
  have hbd_sum : ∀ l : List MatrixShape,
      ((batchDims sys.fri.logBlowup l).toList.map (·.width)).sum = (l.map (·.width)).sum := by
    intro l; unfold batchDims; rw [List.toList_toArray, List.map_map]; rfl
  have hbd_sz : ∀ l : List MatrixShape, (batchDims sys.fri.logBlowup l).size = l.length := by
    intro l; unfold batchDims; simp
  have hb0 : ((batchDims sys.fri.logBlowup (zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).mainWidth) 2)).toList.map (·.width)).sum ≤
      sys.circuits.size * (maxWidthBoundZk sys d + d) + prm.randomizerWidth ∧
      (batchDims sys.fri.logBlowup (zkTraceShapes (activeIndices active) logDegrees
        (fun ci => (sys.circuits.getD ci default).mainWidth) 2)).size ≤ sys.circuits.size + 1 := by
    rw [hbd_sum, hbd_sz]
    have h1 := (hsum_le _ _ fun m hm => (h0_w m hm).2).trans (Nat.mul_le_mul_right _ (hts_len _ _))
    exact ⟨by nlinarith, (hts_len _ _).trans (Nat.le_succ _)⟩
  have hb1 : ((batchDims sys.fri.logBlowup (zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).stage2Width) 2 ++
        if usesAccMask (activeIndices active).length then
          [⟨logDegrees.foldl min (logDegrees.getD 0 0) + 1,
            ((activeIndices active).length - 1) * d, 1⟩]
        else [])).toList.map (·.width)).sum ≤
      sys.circuits.size * (maxWidthBoundZk sys d + d) + prm.randomizerWidth ∧
      (batchDims sys.fri.logBlowup (zkTraceShapes (activeIndices active) logDegrees
        (fun ci => (sys.circuits.getD ci default).stage2Width) 2 ++
        if usesAccMask (activeIndices active).length then
          [⟨logDegrees.foldl min (logDegrees.getD 0 0) + 1,
            ((activeIndices active).length - 1) * d, 1⟩]
        else [])).size ≤ sys.circuits.size + 1 := by
    rw [hbd_sum, hbd_sz, List.map_append, List.sum_append, List.length_append]
    have h1 := (hsum_le _ _ fun m hm => (h1_w m hm).2).trans (Nat.mul_le_mul_right _ (hts_len _ _))
    have hlen := hts_len (fun ci => (sys.circuits.getD ci default).stage2Width) 2
    have hm_w : ((activeIndices active).length - 1) * d ≤ sys.circuits.size * d :=
      Nat.mul_le_mul_right d (by omega)
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]
      exact ⟨by nlinarith, by omega⟩
    · simp only [List.map_nil, List.sum_nil, List.length_nil]
      exact ⟨by nlinarith, by omega⟩
  have hb2 : ((batchDims sys.fri.logBlowup (zkTraceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).zkSlices * d) 1 ++
        [⟨logDegrees.foldl max 0 + 1, prm.randomizerWidth, 1⟩])).toList.map (·.width)).sum ≤
      sys.circuits.size * (maxWidthBoundZk sys d + d) + prm.randomizerWidth ∧
      (batchDims sys.fri.logBlowup (zkTraceShapes (activeIndices active) logDegrees
        (fun ci => (sys.circuits.getD ci default).zkSlices * d) 1 ++
        [⟨logDegrees.foldl max 0 + 1, prm.randomizerWidth, 1⟩])).size ≤ sys.circuits.size + 1 := by
    rw [hbd_sum, hbd_sz, List.map_append, List.sum_append, List.length_append]
    have h1 := (hsum_le _ _ fun m hm => (h2_w m hm).2).trans (Nat.mul_le_mul_right _ (hts_len _ _))
    have hlen := hts_len (fun ci => (sys.circuits.getD ci default).zkSlices * d) 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    exact ⟨by nlinarith, by omega⟩
  have hb3 : ((batchDims sys.fri.logBlowup (zkFixedShapes sys (activeIndices active) logDegrees)).toList.map
      (·.width)).sum ≤ sys.circuits.size * (maxWidthBoundZk sys d + d) + prm.randomizerWidth ∧
      (batchDims sys.fri.logBlowup (zkFixedShapes sys (activeIndices active) logDegrees)).size ≤
        sys.circuits.size + 1 := by
    rw [hbd_sum, hbd_sz]
    have h1 := (hsum_le _ _ fun m hm => (hfs_mem m hm).2).trans (Nat.mul_le_mul_right _ hfs_len)
    exact ⟨by nlinarith, hfs_len.trans (Nat.le_succ _)⟩
  dsimp only
  constructor
  · intro ⟨b, hb⟩
    unfold hidingShape at hb ⊢
    revert hb
    cases sys.preprocessedCommit with
    | none =>
      intro hb
      simp only [List.append_nil, List.length_cons, List.length_nil] at hb ⊢
      rcases b with _ | _ | _ | b'
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · omega
    | some _ =>
      intro hb
      simp only [List.length_append, List.length_cons, List.length_nil] at hb
      rcases b with _ | _ | _ | _ | b'
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · simpa using hb3
      · omega
  · have hp0 := (hpts_le _ 2 _ h0_w).trans (Nat.mul_le_mul_right _ (hts_len _ _))
    have hp1 := (hpts_le _ 2 _ h1_w).trans (Nat.mul_le_mul_right _ (hts_len _ _))
    have hp2 := (hpts_le _ 1 _ h2_w).trans (Nat.mul_le_mul_right _ (hts_len _ _))
    have hp3 := (hpts_le _ 2 _ hfs_mem).trans (Nat.mul_le_mul_right _ hfs_len)
    have hmask : ((if usesAccMask (activeIndices active).length then
        [({ logDegree := logDegrees.foldl min (logDegrees.getD 0 0) + 1,
            width := ((activeIndices active).length - 1) * d, numPoints := 1 } : MatrixShape)]
      else []).map fun ms => ms.numPoints * ms.width).sum ≤ sys.circuits.size * d := by
      split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
        exact Nat.mul_le_mul_right d (by omega)
      · simp
    unfold hidingShape
    cases sys.preprocessedCommit with
    | none =>
      simp only [List.append_nil, List.flatten_cons, List.flatten_nil, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      nlinarith
    | some _ =>
      simp only [List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      nlinarith

omit [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem claimValues_openingClaimsZk_indep {InputProof CommitProof : Type}
    (sys : System F D_dig) (proof : Proof F EF D_dig InputProof CommitProof) (ζ₁ ζ₂ : EF) :
    claimValues (openingClaimsZk sys proof ζ₁) = claimValues (openingClaimsZk sys proof ζ₂) := by
  have hmo : ∀ (k : ℕ) (pts₁ pts₂ : List EF) (rows : Array (Array EF)),
      pts₁.length = pts₂.length →
      (matrixOpening k pts₁ rows).points.toList.flatMap (·.values.toList) =
        (matrixOpening k pts₂ rows).points.toList.flatMap (·.values.toList) := by
    intro k pts₁ pts₂ rows hlen
    unfold matrixOpening
    simp only [List.flatMap_map]
    have hzip : ∀ (l₁ l₂ : List EF) (rs : List (Array EF)),
        l₁.length = l₂.length →
        (l₁.zip rs).flatMap (fun pr => pr.2.toList) = (l₂.zip rs).flatMap (fun pr => pr.2.toList) := by
      intro l₁; induction l₁ with
      | nil => intro l₂ rs hl; cases l₂ with | nil => rfl | cons _ _ => simp at hl
      | cons a l₁ ih =>
        intro l₂ rs hl; cases l₂ with
        | nil => simp at hl
        | cons b l₂ =>
          cases rs with
          | nil => rfl
          | cons r rs => simp only [List.zip_cons_cons, List.flatMap_cons]; rw [ih l₂ rs (Nat.succ.inj hl)]
    exact hzip pts₁ pts₂ rows.toList hlen
  have hfm : ∀ {α β γ : Type _} (l : List α) (f₁ f₂ : α → Option β) (g : β → List γ),
      (∀ a ∈ l, (f₁ a).map g = (f₂ a).map g) →
      (l.filterMap f₁).flatMap g = (l.filterMap f₂).flatMap g := by
    intro α β γ l f₁ f₂ g h
    induction l with
    | nil => rfl
    | cons a rest ih =>
      have ha := h a List.mem_cons_self
      have hrest := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      simp only [List.filterMap_cons]
      cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp [h1, h2] at ha ⊢
      · exact hrest
      · rw [ha, hrest]
  unfold claimValues openingClaimsZk
  congr 1
  simp only [Array.toList_append, List.flatMap_append]
  congr 1
  · simp only [List.flatMap_cons, List.flatMap_nil]
    congr 1
    · simp only [List.flatMap_map]
      refine List.flatMap_congr fun p _ => hmo _ _ _ _ rfl
    · congr 1
      · simp only [Array.toList_append, List.flatMap_append]
        congr 1
        · simp only [List.flatMap_map]
          refine List.flatMap_congr fun p _ => hmo _ _ _ _ rfl
        · split_ifs
          · simp only [List.flatMap_cons, List.flatMap_nil]; exact congrArg (· ++ []) (hmo _ _ _ _ rfl)
          · rfl
      · congr 1
        simp only [Array.toList_append, List.flatMap_append]
        congr 1
        · simp only [List.flatMap_map]
          refine List.flatMap_congr fun p _ => hmo _ _ _ _ rfl
        · simp only [List.flatMap_cons, List.flatMap_nil]
          exact congrArg (· ++ []) (hmo _ _ _ _ rfl)
  · cases sys.preprocessedCommit with
    | none => rfl
    | some _ =>
      simp only [List.flatMap_cons, List.flatMap_nil]
      congr 1
      refine hfm _ _ _ _ fun ci _ => ?_
      split_ifs
      · rfl
      · cases (activeIndices proof.active).idxOf? ci
        · simp only [Option.map_some]; exact congrArg some (hmo _ _ _ _ rfl)
        · simp only [Option.map_some]; exact congrArg some (hmo _ _ _ _ rfl)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem claimValues_size_eq_of_widthsUniform_zk {claims : Array (CommitmentOpening EF D_dig)}
    (hwu : widthsUniform claims = true) :
    (claimValues claims).size =
      ((claimShape claims).flatten.map fun ms => ms.numPoints * ms.width).sum := by
  simp only [widthsUniform, Array.all_eq_true] at hwu
  unfold claimValues claimShape
  rw [List.size_toArray, List.length_flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
  have hlist : ∀ (cs : List (CommitmentOpening EF D_dig)),
      (∀ c ∈ cs, ∀ m ∈ c.matrices.toList, ∀ p ∈ m.points.toList, p.values.size = claimedWidth m) →
      (cs.map fun c => (c.matrices.toList.flatMap fun m =>
        m.points.toList.flatMap (·.values.toList)).length).sum =
      (cs.map fun c => (c.matrices.toList.map fun m => m.points.size * claimedWidth m).sum).sum := by
    intro cs hcs
    congr 1
    refine List.map_congr_left fun c hc => ?_
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [List.length_flatMap]
    have hpts : ∀ (ps : List (PointOpening EF)),
        (∀ p ∈ ps, p.values.size = claimedWidth m) →
        (ps.map fun p => p.values.size).sum = ps.length * claimedWidth m := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [hps p List.mem_cons_self, ih fun q hq => hps q (List.mem_cons_of_mem p hq)]
        omega
    simpa [Array.length_toList] using hpts m.points.toList (hcs c hc m hm)
  exact hlist claims.toList fun c hc m hm p hp => by
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    have hic' : ic < claims.size := by simpa using hic
    obtain ⟨im, him, rfl⟩ := List.mem_iff_getElem.mp hm
    have him' : im < claims[ic].matrices.size := by simpa using him
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp
    have hip' : ip < claims[ic].matrices[im].points.size := by simpa using hip
    exact beq_iff_eq.mp (hwu ic hic' im him' ip hip')

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem length_firstMessage_le_zk {IP CP : Type} (sys : System F D_dig) (B : Bounds)
    (proof : Proof F EF D_dig IP CP) (claims : Array (Array F))
    (hact : proof.active.size = sys.circuits.size)
    (hld : proof.logDegrees.size ≤ sys.circuits.size)
    (hclsz : claims.size ≤ B.claims)
    (hcllen : ∀ c ∈ claims, c.size ≤ B.len) :
    (Stark.firstMessage sys proof claims).length ≤ singleFirstMsgMax sys B := by
  have hfm_le : ∀ {α β : Type _} (l : List α) (g : α → List β) (C : ℕ),
      (∀ a ∈ l, (g a).length ≤ C) → (l.flatMap g).length ≤ l.length * C := by
    intro α β l g C h; induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := h a List.mem_cons_self
      have := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      omega
  unfold Stark.firstMessage singleFirstMsgMax
  have hshape_len : (shapeMessage (EF := EF) sys).length = 1 + 7 * sys.circuits.size := by
    unfold shapeMessage
    simp only [List.length_cons, List.length_nil, List.length_flatMap]
    have h7 : ∀ l : List (Circuit F),
        (l.map fun _ => ((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1).sum = 7 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have h7' := h7 sys.circuits.toList
    rw [Array.length_toList] at h7'
    omega
  have hfix_len : (fixedMessage (EF := EF) sys).length ≤ 1 := by
    unfold fixedMessage; cases sys.preprocessedCommit <;> simp
  have hclm : (claimsMessage (EF := EF) (D := D_dig) claims).length ≤ 1 + B.claims * (1 + B.len) := by
    unfold claimsMessage
    simp only [List.length_cons]
    have hfm := hfm_le claims.toList
      (fun c => observeNat c.size :: c.toList.map (Observation.base (EF := EF) (D := D_dig)))
      (1 + B.len) fun c hc => by
        have := hcllen c (Array.mem_toList_iff.mp hc)
        simp only [List.length_cons, List.length_map, Array.length_toList]; omega
    have hmul : claims.toList.length * (1 + B.len) ≤ B.claims * (1 + B.len) :=
      Nat.mul_le_mul_right _ (by simpa using hclsz)
    omega
  simp only [List.length_append, activeMessage, List.length_map, List.length_cons,
    List.length_nil, Array.length_toList]
  omega

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem nextMsgTensorMultiZk_length_le
    (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams) (B : Bounds)
    {IP CP : Type} (pproof : Proof F EF D_dig IP CP)
    (m0 : RawMsg F EF D_dig)
    (hm0 : m0.length ≤ singleFirstMsgMax sys B)
    (hacc_sz : pproof.intermediateAccumulators.size ≤ sys.circuits.size)
    (hfp_sz : pproof.openingProof.finalPoly.size = sys.fri.finalPolyLen)
    (har_le : (scheduleOfShape sys.fri
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)).length ≤
        TwoAdicOps.twoAdicity (F := F))
    (hcv_le : ∀ ζ', (claimValues (openingClaimsZk sys pproof ζ')).size ≤
      7 * sys.circuits.size * maxWidthBoundZk sys M.extData.d +
        sys.circuits.size * M.extData.d + prm.randomizerWidth)
    (j : ℕ) (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) j) :
    (nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
      M sys prm pproof m0 [] j t).length ≤
      singleZkSpongeChunkMax sys prm B M.extData.d (TwoAdicOps.twoAdicity (F := F)) := by
  rcases j with _ | _ | _ | _ | _ | j'
  · exact hm0.trans (by unfold singleZkSpongeChunkMax; omega)
  · simp only [nextMsgTensorMultiZk, List.length_cons, List.length_nil]
    unfold singleZkSpongeChunkMax; omega
  · simp only [nextMsgTensorMultiZk, secondMessage, List.nil_append,
      List.length_cons, List.length_map, Array.length_toList]
    unfold singleZkSpongeChunkMax; omega
  · simp only [nextMsgTensorMultiZk, List.length_cons, List.length_nil]
    unfold singleZkSpongeChunkMax; omega
  · simp only [nextMsgTensorMultiZk, List.length_map, Array.length_toList]
    exact (hcv_le _).trans (by unfold singleZkSpongeChunkMax; omega)
  · simp only [nextMsgTensorMultiZk, messagesMulti,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hjr : j' + 1 ≤ (scheduleOfShape sys.fri
        (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)).length
    · simp only [hjr, ↓reduceIte, List.length_cons]
      by_cases hcp : sys.fri.commitPowBits = 0
      · simp only [hcp, ↓reduceIte, List.length_nil]; unfold singleZkSpongeChunkMax; omega
      · simp only [hcp, ↓reduceIte, List.length_cons, List.length_nil]; unfold singleZkSpongeChunkMax; omega
    · simp only [hjr, ↓reduceIte, List.length_append, finalMessageMulti,
        List.length_map, Array.length_toList]
      by_cases hqp : sys.fri.queryPowBits = 0
      · simp only [hqp, ↓reduceIte, List.length_nil]; unfold singleZkSpongeChunkMax; omega
      · simp only [hqp, ↓reduceIte, List.length_cons, List.length_nil]; unfold singleZkSpongeChunkMax; omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_verifyWithTensorZk {rowMax : ℕ}
    (P : Compiled.MultiParams K) (sw W M_o : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M_o × Fin W)
    (pf : MultiProofZk K D_dig P.batches P.queries) (msg : ℕ → Compiled.Msg K D_dig P.batches)
    (r : TensorChal K W M_o) (β : ℕ → K) (index : Fin P.queries → ℕ)
    (g : ∀ x, HashOnlyAnswer K D_dig x)
    (hdims : ∀ b : Fin P.batches, ((dimsZk sw (P.dims b)).toList.map (·.width)).sum ≤ rowMax)
    (hcom : ∀ i < P.rounds, ((dimsZk sw (P.commitDims i)).toList.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_o coord pf msg r β index) g := by
  unfold verifyWithTensorZk
  rw [hashCompInRowBound_bind]
  refine ⟨hashCompInRowBound_allM fun c hc => ?_, ?_⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact hashCompInRowBound_verifyOpeningsM (hdims b)
  · split_ifs
    · refine hashCompInRowBound_allM fun c hc => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact hashCompInRowBound_verifyOpeningsM (hcom i (List.mem_range.mp hi))
    · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem widthsMatch_of_verifyOpenings_ofFn {H : MerkleHasher K D_dig} {root : D_dig}
    {dims : Array Dimensions} {n : ℕ} {idx : Fin n → ℕ}
    {rows : Fin n → Array (Array K)} {paths : Fin n → List D_dig}
    (h : Merkle.verifyOpenings H root dims (Array.ofFn idx) (Array.ofFn rows) (Array.ofFn paths) = true) :
    ∀ r ∈ (Array.ofFn rows).toList, Merkle.widthsMatch dims.toList r.toList = true := by
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Array.size_ofFn] at h
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  have hk' : k < n := by simpa using hk
  have hqk := h.2 k hk'
  simp only [Array.getElem?_ofFn, hk', ↓reduceDIte] at hqk
  simpa [Array.getElem_ofFn] using (Merkle.verifyOpening_eq_true hqk).1

omit [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- **Automatic `CompInDomain` discharge for `fixedTreeZk`**: every hash query of
`merkleRootComp spongeIface (fixedTreeZk M sys T σ)` fits within `singleZkSpongeRowMax`. -/
theorem compInDomain_merkleRootComp_fixedTreeZk
    {stepMax chunkMax rowMax : ℕ}
    (M : StarkModel F EF K) (sys : System F D_dig) (T : FixedTrace F)
    {sw : ℕ} (σ : ℕ → ℕ → Vector K sw)
    (hrow : sys.circuits.size * maxWidthBoundZk sys M.extData.d + sys.circuits.size * sw ≤ rowMax)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q) :
    CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
      (merkleRootComp spongeIface (fixedTreeZk M sys T σ)) f := by
  apply compInDomain_merkleRootComp
  intro h idx
  have hlen_mats : (fixedMatsZk M sys T).length ≤ sys.circuits.size := by
    unfold fixedMatsZk
    exact (List.length_filterMap_le ..).trans (by simp)
  have hsum_mats : ((Merkle.dimsOf (fixedMatsZk M sys T)).toList.map (·.width)).sum ≤
      sys.circuits.size * maxWidthBoundZk sys M.extData.d := by
    have hmem : ∀ mat ∈ fixedMatsZk M sys T, mat.width ≤ maxWidthBoundZk sys M.extData.d := by
      intro mat hmat
      unfold fixedMatsZk at hmat
      obtain ⟨ci, hci_mem, hci_eq⟩ := List.mem_filterMap.mp hmat
      have hci_lt : ci < sys.circuits.size := List.mem_range.mp hci_mem
      split at hci_eq
      · cases hci_eq
      · cases hci_eq
        have h := (mem_maxWidthBoundZk_le sys M.extData.d hci_lt).2.2.2
        simpa [fixedMatrixZk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci_lt] using h
    have haux : ∀ (l : List (Merkle.Matrix K)),
        (∀ m ∈ l, m.width ≤ maxWidthBoundZk sys M.extData.d) →
        (l.map (·.width)).sum ≤ l.length * maxWidthBoundZk sys M.extData.d := by
      intro l hl
      induction l with
      | nil => simp
      | cons m rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hl m List.mem_cons_self
        have h2 := ih fun m' hm' => hl m' (List.mem_cons_of_mem m hm')
        omega
    have heq_m : ((Merkle.dimsOf (fixedMatsZk M sys T)).toList.map (·.width)).sum =
        ((fixedMatsZk M sys T).map (·.width)).sum := by
      unfold Merkle.dimsOf; rw [List.toList_toArray, List.map_map]; rfl
    rw [heq_m]
    exact (haux _ hmem).trans (Nat.mul_le_mul_right _ hlen_mats)
  have hsum_tree : ((fixedTreeZk M sys T σ).map (·.width)).sum ≤ rowMax := by
    have heq : ((fixedTreeZk M sys T σ).map (·.width)).sum =
        ((Merkle.dimsOf (fixedTreeZk M sys T σ)).toList.map (·.width)).sum := by
      unfold Merkle.dimsOf; rw [List.toList_toArray, List.map_map]; rfl
    rw [heq, dimsOf_fixedTreeZk]
    have hle := dimsZk_widths_sum_le sw (Merkle.dimsOf (fixedMatsZk M sys T))
    have hsz : (Merkle.dimsOf (fixedMatsZk M sys T)).size ≤ sys.circuits.size := by
      simpa [Merkle.dimsOf] using hlen_mats
    have hmul : (Merkle.dimsOf (fixedMatsZk M sys T)).size * sw ≤ sys.circuits.size * sw :=
      Nat.mul_le_mul_right sw hsz
    omega
  have hgroup := length_groupAt_le_sum_rows (fixedTreeZk M sys T σ) h idx
  have hsum_rows : ((fixedTreeZk M sys T σ).map fun m => (m.row idx).size).sum ≤
      ((fixedTreeZk M sys T σ).map (·.width)).sum := by
    have hrow_eq : ∀ m ∈ fixedTreeZk M sys T σ, (m.row idx).size = m.width := by
      intro m hm
      rw [fixedTreeZk, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨ci, rfl⟩ := mem_fixedMatsZk hm
        simp [fixedMatrixZk]
      · unfold saltMatsZk at hm
        obtain ⟨h', _, rfl⟩ := List.mem_map.mp hm
        simp
    have haux : ∀ (l : List (Merkle.Matrix K)),
        (∀ m ∈ l, (m.row idx).size = m.width) →
        (l.map fun m => (m.row idx).size).sum = (l.map (·.width)).sum := by
      intro l hl; congr 1; exact List.map_congr_left hl
    exact (haux _ hrow_eq).le
  exact hgroup.trans (hsum_rows.trans hsum_tree)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D_dig]
  [DecidableEq F] [DecidableEq EF] in
/-- Abstract `HashCompInRowBound` for `restorePathsZkM`, polymorphic in `P : Compiled.MultiParams K`
so neither `modelParamsMulti` nor `tensorCoordMulti` is ever unfolded. -/
private theorem hashCompInRowBound_restorePathsZkM
    (P : Compiled.MultiParams K) (sw W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (H : MerkleHasher K D_dig)
    (pf0 pf1 : MultiProofZk K D_dig P.batches P.queries)
    (msg0 : Compiled.Msg K D_dig P.batches) (msg1 : ℕ → Compiled.Msg K D_dig P.batches)
    (rT rT' : TensorChal K W Mo) (βM βM' : ℕ → K) (idxM idxM' : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D_dig)
    (g : ∀ q, MerkleAnswer Empty (fun _ => PUnit) K D_dig q) (rowMax : ℕ)
    (hir : pf0.inputRows = pf1.inputRows) (his : pf0.inputSalts = pf1.inputSalts)
    (hsib : pf0.siblings = pf1.siblings) (hcs : pf0.commitSalts = pf1.commitSalts)
    (hm0 : msg0 = msg1 0) (hr : rT = rT') (hβ : βM = βM') (hidx : idxM = idxM')
    (hmod : modelChecksTensorMultiZk P sw W Mo coord H pf1 msg1 rT' βM' idxM' = true)
    (hdims : ∀ b : Fin P.batches, ((dimsZk sw (P.dims b)).toList.map (·.width)).sum ≤ rowMax)
    (hcom : ∀ i < P.rounds, ((dimsZk sw (P.commitDims i)).toList.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (restorePathsZkM P sw W Mo coord pf0 msg0 rT βM idxM inPr comPr) g := by
  subst hm0 hr hβ hidx
  unfold modelChecksTensorMultiZk at hmod
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, List.mem_range,
    forall_const] at hmod
  obtain ⟨⟨⟨hmod_in, _⟩, _⟩, hmod_com⟩ := hmod
  unfold restorePathsZkM
  rw [hashCompInRowBound_bind]
  refine ⟨hashCompInRowBound_mapM_oc fun b _ => ?_, ?_⟩
  · apply hashCompInRowBound_restorePathsM
    · rw [hir, his]
      exact widthsMatch_of_verifyOpenings_ofFn (hmod_in b)
    · exact hdims b
  · rw [hashCompInRowBound_bind]
    refine ⟨hashCompInRowBound_mapM_oc fun i hi => ?_, ?_⟩
    · apply hashCompInRowBound_restorePathsM
      · have hcr : ∀ k : Fin P.queries, ∀ j,
            P.commitRowTensor W Mo coord pf0.toMultiProof (msg1 0) rT βM (idxM k) k j =
            P.commitRowTensor W Mo coord pf1.toMultiProof (msg1 0) rT βM (idxM k) k j := by
          intro k
          have hop : P.opened pf0.toMultiProof k = P.opened pf1.toMultiProof k := by
            funext j c; unfold Compiled.MultiParams.opened; rw [show pf0.toMultiProof.inputRows =
              pf1.toMultiProof.inputRows from hir]
          have hfold : ∀ j,
              P.foldedTensor W Mo coord pf0.toMultiProof (msg1 0) rT βM (idxM k) k j =
              P.foldedTensor W Mo coord pf1.toMultiProof (msg1 0) rT βM (idxM k) k j := by
            intro j; induction j with
            | zero => rw [P.foldedTensor_zero, P.foldedTensor_zero, hop]
            | succ j ih =>
              rw [P.foldedTensor_succ, P.foldedTensor_succ, hop]
              have hc : P.commitRowTensor W Mo coord pf0.toMultiProof (msg1 0) rT βM (idxM k) k j =
                  P.commitRowTensor W Mo coord pf1.toMultiProof (msg1 0) rT βM (idxM k) k j := by
                unfold Compiled.MultiParams.commitRowTensor
                rw [ih, show pf0.toMultiProof.siblings = pf1.toMultiProof.siblings from hsib]
              rw [hc]
          intro j; unfold Compiled.MultiParams.commitRowTensor
          rw [hfold j, show pf0.toMultiProof.siblings = pf1.toMultiProof.siblings from hsib]
        have hrows : (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mo coord pf0.toMultiProof (msg1 0) rT βM (idxM k) k i)] ++
              pf0.commitSalts i k) =
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mo coord pf1.toMultiProof (msg1 0) rT βM (idxM k) k i)] ++
              pf1.commitSalts i k) := by
          apply congrArg Array.ofFn; funext k; rw [hcr k i, hcs]
        rw [hrows]
        exact widthsMatch_of_verifyOpenings_ofFn (hmod_com i (List.mem_range.mp hi))
      · exact hcom i (List.mem_range.mp hi)
    · split <;> trivial

/-- **Automatic `CompInDomain` discharge for hiding 1-shard single proofs**: every covered hiding
attempt `a` accepted by `verifyTensorMultiArityPrunedSpongeAcceptsZk` issues every query of
`shardCompTensorMultiPrunedSpongeZk` inside `BoundedSpongeQuery`. -/
theorem compInDomain_shardCompMultiSingleZk_of_accepts
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    {sw : ℕ} (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    (B : Bounds)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (a : SAttemptPrunedZk F EF D_dig S)
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a = true)
    (hcov : SingleCoveredZk B a) :
    CompInDomain
      (concreteEncQuery F EF D_dig K
        (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (singleZkSpongeChunkMax sys prm B M.extData.d (TwoAdicOps.twoAdicity (F := F)))
        (singleZkSpongeRowMax sys prm M.extData.d M.leafWidth sw))
      (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B a.proof
        (firstMessage sys a.proof a.claims) []) f := by
  set stepMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  set rowMax := singleZkSpongeRowMax sys prm M.extData.d M.leafWidth sw
  set fFS := spongeToFS s₀ f
  set m0 := firstMessage sys a.proof a.claims
  set shape := hidingShape sys M.extData.d prm a.proof.active a.proof.logDegrees
  obtain ⟨hshape, _, _, hcheck⟩ := single_checks_of_acceptsZk M sys prm ι (f := fFS) hacc
  have hfacts := shapeZkFacts_of_shapeOkZk hshape
  have hact_sz : a.proof.active.size = sys.circuits.size := hfacts.active_size
  have hld_sz : a.proof.logDegrees.size ≤ sys.circuits.size :=
    hfacts.logDegrees_size ▸ (length_activeIndices_le_zk _).trans hact_sz.le
  have hacc_sz : a.proof.intermediateAccumulators.size ≤ sys.circuits.size :=
    hfacts.accs_size ▸ (length_activeIndices_le_zk _).trans hact_sz.le
  have hm0 : m0.length ≤ singleFirstMsgMax sys B :=
    length_firstMessage_le_zk sys B a.proof a.claims hact_sz hld_sz hcov.claims hcov.claim_len
  obtain ⟨hdims_sz, hcv_sum⟩ := hidingShape_bounds sys M.extData.d prm a.proof.active
    a.proof.logDegrees hact_sz
  set next := nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
    M sys prm a.proof m0 []
  set ms := fun j => next j (fsTranscriptA fFS next j)
  have a0 : UAtTensor ms ((uChallengerTensor fFS M.toFieldModel).observeAll UStateTensor.init m0)
      0 m0 false 0 0 := UAtTensor.init.observeAll fFS M.toFieldModel m0
  have hβ0 := (UAtTensor.sampleExt_zero fFS M.toFieldModel a0).1
  obtain ⟨_, hγ, hs⟩ := lookupChallenges_ufreeTensor M fFS m0 (ms := ms) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hrf⟩ :=
    unpruneFactsZk_of_check s₀ M sys prm ι hcap f a.proof m0 [] _ _ _ _ hshape hγ hs hcheck
  set arities := scheduleOfShape sys.fri shape
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ stepMax :=
    deriveSpongeQueries_mono _ (by omega)
  -- Extract `widthsUniform` and `Fri.shapeOkMultiArity` from `hcheck` for `hfp_sz`, `ha_le`, `hcv_le`.
  set lc := lookupChallenges (uChallengerTensor fFS M.toFieldModel)
    ((uChallengerTensor fFS M.toFieldModel).observeAll UStateTensor.init m0)
  set mc := mainChallenges (uChallengerTensor fFS M.toFieldModel) lc.2.2 a.proof
  set claims := openingClaimsZk sys a.proof mc.zeta
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaimsZk prm sys a.proof hshape mc.zeta, ← M.degree_eq]
  have hcheck' := hcheck
  simp only [checkAfterChallengesTensorMultiArityZk, Bool.and_eq_true,
    verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at hcheck'
  obtain ⟨⟨⟨_, _⟩, ⟨hwu, hfs_c, _⟩⟩, _⟩ := hcheck'
  have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) a.proof.openingProof = true := by
    dsimp only [hidingMmcs, prunedMmcs] at hfs_c
    rwa [hsh] at hfs_c
  have hfs' := hfs
  simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hfs'
  have hschedV : scheduleValid sys.fri shape arities = true := hfs'.1.1.1.1.1.1.1.1.1.1.2
  have ha_le : ∀ x ∈ arities, x ≤ sys.fri.maxLogArity :=
    fun x hx => ((scheduleValid_iff.mp hschedV).1 x hx).2
  have hfp_sz : a.proof.openingProof.finalPoly.size = sys.fri.finalPolyLen := hfs'.1.1.2
  have hcv_le : ∀ ζ', (claimValues (openingClaimsZk sys a.proof ζ')).size ≤
      7 * sys.circuits.size * maxWidthBoundZk sys M.extData.d +
        sys.circuits.size * M.extData.d + prm.randomizerWidth := by
    intro ζ'
    rw [claimValues_openingClaimsZk_indep sys a.proof ζ' mc.zeta]
    dsimp only [hidingMmcs, prunedMmcs] at hwu
    have hwu_sz := claimValues_size_eq_of_widthsUniform_zk hwu
    rw [hsh] at hwu_sz
    exact hwu_sz.le.trans hcv_sum
  have hdims_zk : ∀ b : Fin P.batches, ((dimsZk sw (P.dims b)).toList.map (·.width)).sum ≤ rowMax := by
    intro b
    have h1 := dimsZk_widths_sum_le sw (P.dims b)
    have h2 := hdims_sz b
    have hmul : (P.dims b).size * sw ≤ (sys.circuits.size + 1) * sw :=
      Nat.mul_le_mul_right sw h2.2
    have hle : ((P.dims b).toList.map (·.width)).sum + (P.dims b).size * sw ≤
        sys.circuits.size * (maxWidthBoundZk sys M.extData.d + M.extData.d) +
          prm.randomizerWidth + (sys.circuits.size + 1) * sw := by
      have h2a : ((P.dims b).toList.map (·.width)).sum ≤
          sys.circuits.size * (maxWidthBoundZk sys M.extData.d + M.extData.d) +
            prm.randomizerWidth := h2.1
      omega
    exact h1.trans (hle.trans (Nat.le_max_left _ _))
  have hcom_zk : ∀ i < P.rounds, ((dimsZk sw (P.commitDims i)).toList.map (·.width)).sum ≤ rowMax := by
    intro i hi
    have h1 := dimsZk_widths_sum_le sw (P.commitDims i)
    have hsz : (P.commitDims i).size = 1 := rfl
    have hsum : ((P.commitDims i).toList.map (·.width)).sum = 2 ^ P.logArity i * M.leafWidth := by
      simp [Compiled.MultiParams.commitDims, P, modelParamsMulti]
    have hi' : i < arities.length := hi
    have hla : P.logArity i ≤ sys.fri.maxLogArity := by
      have hget : P.logArity i = arities[i]'hi' := by
        simp only [Compiled.MultiParams.logArity, P, modelParamsMulti, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi', Option.getD_some]
      rw [hget]
      exact ha_le _ (List.getElem_mem hi')
    have hpow : 2 ^ P.logArity i ≤ 2 ^ max 1 sys.fri.maxLogArity :=
      Nat.pow_le_pow_right (by decide) (hla.trans (Nat.le_max_right 1 sys.fri.maxLogArity))
    have hle : 2 ^ P.logArity i * M.leafWidth + 1 * sw ≤
        2 ^ max 1 sys.fri.maxLogArity * M.leafWidth + sw := by
      have := Nat.mul_le_mul_right M.leafWidth hpow
      omega
    rw [hsum, hsz] at h1
    exact h1.trans (hle.trans (Nat.le_max_right _ _))
  have hbind_eq : ∀ {X α β : Type}
      {enc : ∀ q, Option X}
      {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
      {k : α → OracleComp (STAnsSponge F EF D_dig K fslots slots width) β}
      {g : ∀ q, STAnsSponge F EF D_dig K fslots slots width q},
      CompInDomain enc c g → (∀ v, c.run g = v → CompInDomain enc (k v) g) →
      CompInDomain enc (c.bind k) g := fun hc hk => compInDomain_bind.mpr ⟨hc, hk _ rfl⟩
  unfold shardCompTensorMultiPrunedSpongeZk
  rw [dite_eq_left htwo]
  dsimp only
  apply hbind_eq
  · exact compInDomain_deriveSpongeA s₀ _ _ f _ hr_le fun j _ t =>
      nextMsgTensorMultiZk_length_le M sys prm B a.proof m0 hm0 hacc_sz hfp_sz hP_rounds hcv_le j t
  · rintro (_ | ⟨sc, t⟩) hresD
    · trivial
    -- Unpack what `deriveSpongeA` returns when run on `f`.
    have hexists_out : ∀ {Q : Type} {Y : Q → Type} [DecidableEq Q] {α : Type}
        (c : OracleComp Y α) (g : ∀ q, Y q) {l₀ : Log Y},
        (∀ q v, l₀.dlookup q = some v → g q = v) →
        ∃ l, Outcome c l₀ (c.run g) l ∧ ∀ q v, l.dlookup q = some v → g q = v := by
      intro Q Y _ α c g
      induction c with
      | pure a => intro l₀ hl₀; exact ⟨l₀, ⟨rfl, rfl⟩, hl₀⟩
      | queryBind q k ih =>
        intro l₀ hl₀
        cases hq : l₀.dlookup q with
        | some v =>
          have hv : g q = v := hl₀ q v hq
          obtain ⟨l, hout, hl⟩ := ih v hl₀
          refine ⟨l, ?_, hl⟩
          simp only [OracleComp.run, Outcome, hq, hv]
          exact hout
        | none =>
          have hl1 : ∀ q' v', (l₀ ++ [Sigma.mk q (g q)]).dlookup q' = some v' → g q' = v' := by
            intro q' v' h'
            rw [List.dlookup_append] at h'
            cases h1 : l₀.dlookup q' with
            | some w =>
              rw [h1] at h'; simp only [Option.some_or, Option.some.injEq] at h'
              subst h'; exact hl₀ q' w h1
            | none =>
              rw [h1, Option.none_or] at h'
              by_cases heq : q = q'
              · subst heq
                simp only [List.dlookup, ↓reduceDIte, Option.some.injEq] at h'
                exact h'
              · simp only [List.dlookup, heq, ↓reduceDIte] at h'
                cases h'
          obtain ⟨l, hout, hl⟩ := ih (g q) hl1
          refine ⟨l, ?_, hl⟩
          simp only [OracleComp.run, Outcome, hq]
          exact ⟨g q, hout⟩
    obtain ⟨l_d, hder_out, hl_d_f⟩ := hexists_out
      (deriveSpongeA s₀ next (starkSpongeDigCap B) (4 + (P.rounds + 2))) f (l₀ := [])
      (fun _ _ h => by simp at h)
    rw [hresD] at hder_out
    have htl : t = fsTranscriptA fFS next (4 + (P.rounds + 2)) :=
      (outcome_deriveSpongeA (l_fin := l_d) (r := stepMax) f hder_out hl_d_f hr_le).2.2.1
    -- Extract `widthsMatch` for input batches and commit rounds from `hrf.model`!
    have hlen_ch : ∀ {n : ℕ}
        (tr : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) n),
        (chalsOf tr).length = n := by
      intro n tr; induction tr with
      | nil => rfl
      | snoc _ _ _ ih => show (chalsOf _ ++ [_]).length = _; rw [List.length_append, ih, List.length_singleton]
    have hch_at : ∀ n (k : ℕ), k < n →
        tAnsAt (chalsOf (fsTranscript fFS ms n)) k = answer fFS ms k := by
      intro n; induction n with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ n ih =>
        intro k hk
        show ((chalsOf (fsTranscript fFS ms n) ++ [answer fFS ms n])[k]?).getD _ = answer fFS ms k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]; exact ih k hlt
        · subst hEq
          have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS ms k))
            (a := answer fFS ms k)
          rw [hlen_ch] at heq; rw [heq]; rfl
    have hans : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
      rw [htl, fsTranscriptA_eq_fsTranscript fFS next _]
      exact hch_at _ j hj
    have hζt : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFS ms 3).field := by
      show rep M (tAnsAt (chalsOf t) 3).field = _
      rw [hans 3 (by omega)]; rfl
    have hrT : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
        tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
          (answer fFS ms 4) := by rw [hans 4 (by omega)]
    have hβT : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
        (fun i => if i < arities.length then (answer fFS ms (5 + i)).field else 0) := by
      funext i; by_cases hi : i < arities.length
      · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
        show (tAnsAt (chalsOf t) (5 + i)).field = _
        rw [hans (5 + i) (by have : i < P.rounds := hi; omega)]
      · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
    have hidxT : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
        (fun k : Fin sys.fri.numQueries => (answer fFS ms (5 + arities.length)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
          (logMaxHeight sys.fri.logBlowup shape)) := by
      funext k; rw [hans (5 + P.rounds) (by omega)]; rfl
    rw [← htl] at hrf
    dsimp only
    apply hbind_eq
    · refine compInDomain_mapHashToSponge ?_
      unfold restoreShardPathsMultiHashMZk
      refine hashCompInRowBound_restorePathsZkM P sw (maxWidth shape)
        (maxOpeningsPerHeight sys.fri.logBlowup shape) (tensorCoordMulti sys.fri shape arities)
        (hasherOf fFS) _ _ _ _ _ _ _ _ _ _ _ _ (Cryptix.CertiFRI.Sponge.projHashFun f) rowMax
        (by
          funext b k
          simp only [modelProofMultiZk, queryRows, Proof.withPathsZk, Array.getD_eq_getD_getElem?,
            Array.getElem?_map, Array.getElem?_mapIdx]
          cases a.proof.openingProof.inputOpenings[b.val]? <;> rfl)
        (by
          funext b k
          simp only [modelProofMultiZk, Proof.withPathsZk, Array.getElem?_mapIdx]
          cases a.proof.openingProof.inputOpenings[b.val]? <;> rfl)
        (by
          funext j k
          simp only [modelProofMultiZk, siblingsMulti, Proof.withPathsZk, Array.getElem?_mapIdx]
          cases a.proof.openingProof.commitPhaseOpenings[j]? <;> rfl)
        (by
          funext j k
          simp only [modelProofMultiZk, Proof.withPathsZk, Array.getElem?_mapIdx]
          cases a.proof.openingProof.commitPhaseOpenings[j]? <;> rfl)
        (by rw [hζt]; rfl) hrT hβT hidxT hrf.model hdims_zk hcom_zk
    · -- `verifyWithTensorZk`
      rintro (_ | ⟨inP, comP⟩) _
      · trivial
      · exact compInDomain_mapHashToSponge
          (hashCompInRowBound_verifyWithTensorZk P sw _ _ _ _ _ _ _ _ _ hdims_zk hcom_zk)

end SingleZkSpongeDomain

/-! ## 2. Lightweight `RunFactsZk` Transfer & Witness Extraction -/

section SingleZkWitnessAndRbr

attribute [local irreducible] levelClaims

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D_dig]
  [DecidableEq F] [DecidableEq EF] in
/-- Abstract `modelChecksTensorMultiZk` transfer across equal `verifyWithTensorZk` runs without
unfolding `P` or `tensorCoordMulti`. -/
private theorem modelChecksZk_transfer
    {P : Compiled.MultiParams K} {sw W M_open : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin M_open × Fin W}
    (s₀ : D_dig) {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {pf₁ pfH pfD : MultiProofZk K D_dig P.batches P.queries}
    {msg₁ msgH msgD : ℕ → Compiled.Msg K D_dig P.batches}
    {r₁ rH rD : TensorChal K W M_open} {β₁ βH βD : ℕ → K} {idx₁ idxH idxD : Fin P.queries → ℕ}
    (hverEq : (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_open coord
      pf₁ msg₁ r₁ β₁ idx₁).run (Cryptix.CertiFRI.Sponge.projHashFun fH) =
      (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_open coord
      pf₁ msg₁ r₁ β₁ idx₁).run (Cryptix.CertiFRI.Sponge.projHashFun fD))
    (hpfH : pf₁ = pfH) (hpfD : pf₁ = pfD)
    (hmsgH : msg₁ = msgH) (hmsgD : msg₁ = msgD)
    (hrH : r₁ = rH) (hrD : r₁ = rD)
    (hβH : β₁ = βH) (hβD : β₁ = βD)
    (hidxH : idx₁ = idxH) (hidxD : idx₁ = idxD)
    (hmodH : modelChecksTensorMultiZk P sw W M_open coord (hasherOf (spongeToFS s₀ fH))
      pfH msgH rH βH idxH = true) :
    modelChecksTensorMultiZk P sw W M_open coord (hasherOf (spongeToFS s₀ fD))
      pfD msgD rD βD idxD = true := by
  subst hpfH hpfD hmsgH hmsgD hrH hrD hβH hβD hidxH hidxD
  rw [run_verifyWithTensorZk, run_verifyWithTensorZk,
    ← hasherOf_spongeToFS s₀ fH, ← hasherOf_spongeToFS s₀ fD] at hverEq
  exact hverEq.symm.trans hmodH

omit [DecidableEq F] [DecidableEq EF] in
/-- Lightweight `RunFactsZk` transfer across two sponge oracles `fH`/`fD` with identical
derived transcript `t` and identical `verifyWithTensorZk` run outcome. -/
private theorem runFactsZk_transfer
    {sw : ℕ} {S : Type}
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (HidingMultiProof S (PrunedPaths D_dig))
      (HidingMultiProof S (PrunedPaths D_dig)))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msH msD : ℕ → RawMsg F EF D_dig) (βH γH accH βD γD accD : EF)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)) :
    let fFSH := spongeToFS s₀ fH
    let fFSD := spongeToFS s₀ fD
    let proof := pproof.withPathsZk inPaths comPaths
    let shape := hidingShape sys M.extData.d prm pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (P.rounds + 2))),
      (∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSH msH j) →
      (∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSD msD j) →
      βH = βD → γH = γD → accH = accD →
      (let ζ := rep M (tFieldAt (chalsOf t) 3)
       let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
         (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
       let c := verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw
         (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
         (tensorCoordMulti sys.fri shape arities)
         (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof idxM)
         (fun j => viewMulti M.toFieldModel sys.fri shape arities
           (messagesMulti sys.fri arities
             ((openingClaimsZk sys proof ζ).map (·.commitment))
             (claimPoints (openingClaimsZk sys proof ζ))
             (claimValues (openingClaimsZk sys proof ζ))
             proof.openingProof j))
         (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
           (tAnsAt (chalsOf t) 4))
         (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) idxM
       c.run (Cryptix.CertiFRI.Sponge.projHashFun fH) = c.run (Cryptix.CertiFRI.Sponge.projHashFun fD)) →
      RunFactsZk M sys prm hcap sw fFSH proof msH βH γH accH htwo
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) →
      RunFactsZk M sys prm hcap sw fFSD proof msD βD γD accD htwo
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) := by
  intro fFSH fFSD proof shape arities P t hansH hansD hβ hγ hacc hverEq hrfH
  subst hβ hγ hacc
  have hans_eq : ∀ j < 4 + (P.rounds + 2), answer fFSH msH j = answer fFSD msD j := fun j hj =>
    (hansH j hj).symm.trans (hansD j hj)
  have hζH : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFSH msH 3).field := by
    show rep M (tAnsAt (chalsOf t) 3).field = _; rw [hansH 3 (by omega)]; rfl
  have hζD : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFSD msD 3).field := by
    show rep M (tAnsAt (chalsOf t) 3).field = _; rw [hansD 3 (by omega)]; rfl
  have hidxH : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
      (fun k : Fin P.queries => (answer fFSH msH (5 + arities.length)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) := by
    funext k; rw [hansH (5 + P.rounds) (by omega)]; rfl
  have hidxD : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
      (fun k : Fin P.queries => (answer fFSD msD (5 + arities.length)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) := by
    funext k; rw [hansD (5 + P.rounds) (by omega)]; rfl
  have hβH : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
      (fun i => if i < arities.length then (answer fFSH msH (5 + i)).field else 0) := by
    funext i; by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hansH (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hβD : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
      (fun i => if i < arities.length then (answer fFSD msD (5 + i)).field else 0) := by
    funext i; by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hansD (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hrH : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
      tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFSH msH 4) := by rw [hansH 4 (by omega)]
  have hrD : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
      tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFSD msD 4) := by rw [hansD 4 (by omega)]
  have hmsgH : (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j)) =
      (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)))
          (claimValues (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)))
          proof.openingProof j)) := by funext j; rw [hζH]
  have hmsgD : (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j)) =
      (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)))
          (claimValues (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)))
          proof.openingProof j)) := by funext j; rw [hζD]
  have hmodelD := modelChecksZk_transfer s₀ hverEq rfl rfl hmsgH hmsgD hrH hrD
    hβH hβD hidxH hidxD hrfH.model
  exact
    { final := hrfH.final
      cap := hrfH.cap
      zeta := by rw [← hans_eq 3 (by omega)]; exact hrfH.zeta
      cons := by rw [← hans_eq 2 (by omega), ← hans_eq 3 (by omega)]; exact hrfH.cons
      powC := fun hne i hi => by
        rw [← hans_eq (5 + i) (by have : i < P.rounds := hi; omega)]
        exact hrfH.powC hne i hi
      powQ := fun hne => by
        change (answer fFSD msD (5 + arities.length)).bits 0 sys.fri.queryPowBits = 0
        rw [← hans_eq (5 + arities.length) (by show 5 + P.rounds < 4 + (P.rounds + 2); omega)]
        exact hrfH.powQ hne
      rows := fun b t' => ⟨_, rfl⟩
      model := hmodelD }

/-- Helper: extract `SingleShardSoundJZk` from `unpruneFactsZk_of_check` + `RunFactsZk` transfer
+ `shard_goodTensorMultiSpongeJ_of_derive_verifyZk` inside a good log `l'`. -/
private theorem singleZk_witness_of_goodLog_and_outcome [Fintype K]
    {sw : ℕ} {S : Type}
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1LZkU M sys prm hcap sw (singleVariant sys B) θ B
        (JEventsZk.hidingZk M sys prm θ))
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPrunedZk F EF D_dig S)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι fH a = true)
    (hcov : SingleCoveredZk B a) :
    shapeOkZk prm sys a.proof = true ∧
      SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
        (M.baseRows (unsaltCom sw (spongeCommittedRow l')))
        a.preamble (singleHeaderZk a) a.proof
        (singleLookupZk M sys (spongeToFS s₀ fD) a).1
        (singleLookupZk M sys (spongeToFS s₀ fD) a).2 := by
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  obtain ⟨hshape, hzero, hclaimsH, hcheckH⟩ :=
    single_checks_of_acceptsZk M sys prm ι (f := fFSH) haccH
  set next := nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
    M sys prm a.proof m0 []
  set msH := fun j => next j (fsTranscriptA fFSH next j)
  set msD := fun j => next j (fsTranscriptA fFSD next j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨hβH, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hrfH⟩ :=
    unpruneFactsZk_of_check s₀ M sys prm ι hcap fH a.proof m0 [] _ _ _ _
      hshape hγH hsH hcheckH
  set shape := hidingShape sys M.extData.d prm a.proof.active a.proof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities
    (M.wellFormed sys.fri shape htwo_p) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap)
  unfold shardCompTensorMultiPrunedSpongeZk at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hcov.shards a.proof a.claims
  have hmid : ∀ o ∈ ([] : RawMsg F EF D_dig), ∃ x : F, o = .base x :=
    fun _ ho => absurd ho List.not_mem_nil
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMultiZk_le M sys prm B _ m0 [] hm0_dig hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l_r, hrestOut, hver_v⟩ := hrest1
    have hfl_d_H : ∀ x y, l_d.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_d_D : ∀ x y, l_d.dlookup x = some y → fD x = y := fun x y hxy =>
      hlD_fD x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_r_H : ∀ x y, l_r.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy hver_v.prefix)
    have hrounds_le : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have htl₁ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fH hder_v hfl_d_H hr_le).2.2.1
    have htl₂ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fD hder_v hfl_d_D hr_le).2.2.1
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl_r_H
      rw [htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hlen_ch : ∀ {n : ℕ}
        (tr : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) n),
        (chalsOf tr).length = n := by
      intro n tr; induction tr with
      | nil => rfl
      | snoc _ _ _ ih => show (chalsOf _ ++ [_]).length = _; rw [List.length_append, ih, List.length_singleton]
    have hch_at : ∀ (fFS : ∀ x, STAns F EF D_dig K fslots slots width x)
        (n k : ℕ), k < n →
        tAnsAt (chalsOf (fsTranscript fFS (fun j => next j (fsTranscriptA fFS next j)) n)) k =
          answer fFS (fun j => next j (fsTranscriptA fFS next j)) k := by
      intro fFS n
      let ms := fun j => next j (fsTranscriptA fFS next j)
      change ∀ k < n, tAnsAt (chalsOf (fsTranscript fFS ms n)) k = answer fFS ms k
      induction n with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ n ih =>
        intro k hk
        show ((chalsOf (fsTranscript fFS ms n) ++ [answer fFS ms n])[k]?).getD _ = answer fFS ms k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]; exact ih k hlt
        · subst hEq
          have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS ms k))
            (a := answer fFS ms k)
          rw [hlen_ch] at heq; rw [heq]; rfl
    have hansH : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSH msH j := fun j hj => by
      rw [htl₁, fsTranscriptA_eq_fsTranscript fFSH next _]; exact hch_at fFSH _ j hj
    have hansD : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSD msD j := fun j hj => by
      rw [htl₂, fsTranscriptA_eq_fsTranscript fFSD next _]; exact hch_at fFSD _ j hj
    have hans_eq : ∀ j < 4 + (P.rounds + 2), answer fFSH msH j = answer fFSD msD j := fun j hj =>
      (hansH j hj).symm.trans (hansD j hj)
    have a0D : UAtTensor msD ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSD M.toFieldModel m0
    have hβ0D := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0D).1
    obtain ⟨hβD, hγD, _⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := msD) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0D.symm)
    have hβ_eq : (singleLookupZk M sys fFSH a).1 =
        (singleLookupZk M sys fFSD a).1 := by
      show (lookupChallenges _ _).1 = (lookupChallenges _ _).1
      rw [hβH, hβD, hans_eq 0 (by omega)]
    have hγ_eq : (singleLookupZk M sys fFSH a).2 =
        (singleLookupZk M sys fFSD a).2 := by
      show (lookupChallenges _ _).2.1 = (lookupChallenges _ _).2.1
      rw [hγH, hγD, hans_eq 1 (by omega)]
    have hclaimsD : (claimsAccumulator (singleLookupZk M sys fFSD a).1
        (singleLookupZk M sys fFSD a).2 a.claims).1 = true := by
      rw [← hβ_eq, ← hγ_eq]; exact hclaimsH
    set proof := a.proof.withPathsZk inPaths comPaths
    have hverEq := (hver_v.run_eq hlH).trans (hver_v.run_eq hlD_fD).symm
    rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge, Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at hverEq
    have hnextEq : nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
        M sys prm proof m0 [] = next := by
      funext j tr; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
    have hacc_eq : (claimsAccumulator (singleLookupZk M sys fFSH a).1
        (singleLookupZk M sys fFSH a).2 a.claims).2 =
      (claimsAccumulator (singleLookupZk M sys fFSD a).1
        (singleLookupZk M sys fFSD a).2 a.claims).2 := by
      rw [hβ_eq, hγ_eq]
    have hrfD_pf : RunFactsZk M sys prm hcap sw fFSD proof
        (fun j => nextMsgTensorMultiZk M sys prm proof m0 [] j
          (fsTranscriptA fFSD (nextMsgTensorMultiZk M sys prm proof m0 []) j))
        (singleLookupZk M sys fFSD a).1 (singleLookupZk M sys fFSD a).2
        (claimsAccumulator (singleLookupZk M sys fFSD a).1
          (singleLookupZk M sys fFSD a).2 a.claims).2 htwo_p
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) := by
      rw [← htl₁] at hrfH
      rw [hnextEq]
      exact runFactsZk_transfer s₀ M sys prm ι hcap a.proof inPaths comPaths msH msD
        (singleLookupZk M sys fFSH a).1 (singleLookupZk M sys fFSH a).2
        (claimsAccumulator (singleLookupZk M sys fFSH a).1
          (singleLookupZk M sys fFSH a).2 a.claims).2
        (singleLookupZk M sys fFSD a).1 (singleLookupZk M sys fFSD a).2
        (claimsAccumulator (singleLookupZk M sys fFSD a).1
          (singleLookupZk M sys fFSD a).2 a.claims).2
        htwo_p t hansH hansD hβ_eq hγ_eq hacc_eq hverEq hrfH
    have hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMultiZk M sys prm proof m0 [])
        (starkSpongeDigCap B) (4 + (arities.length + 2))) l' (some (sc, t)) l' := by
      rw [hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver := outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr : HeaderOk sys B (singleHeaderZk a) :=
      headerOk_of_shapeOkZk sys prm B hshape (hdr := singleHeaderZk a) rfl rfl hcov.claims
        hcov.claim_len
    have hpre : PreOk sys B a.preamble :=
      ⟨hcov.shards, fun h hh => by
          rw [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)]; exact hhdr,
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdec : (singleVariant (EF := EF) sys B).dec0 m0 = some a.preamble := by
      dsimp only [m0]
      rw [firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
    have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys) (prm := prm)
      hfixed hθ0 hθ1 hgap hL hθρ
    have hR := residualOn_hidingZk (M := M) (sys := sys) (prm := prm) hplain
      h2 (by omega) θ
    have hshapeP : shapeOkZk prm sys proof = true := hshape
    obtain ⟨hno, hT⟩ := shard_goodTensorMultiSpongeJ_of_derive_verifyZk s₀ M sys prm
      hcap sw (singleVariant sys B) B
      (goodOfDoomedZk_sdoomedTensorMultiJ1LZk hE) (failCongrZk_of_goodOn hE) hheightOk
      (fun _ _ h => h) sdoomedTensorMultiJ1LZk_nil hgood hfD proof m0 [] hmid htwo_p
      hder (List.prefix_refl l') _ hver (List.prefix_refl l') hdec hpre
      (hdr := singleHeaderZk a) rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshapeP _ _ _ (by rw [hnextEq]; exact hβD) (by rw [hnextEq]; exact hγD) rfl hrfD_pf
    set β := (singleLookupZk M sys fFSD a).1
    set γ := (singleLookupZk M sys fFSD a).2
    set com := M.baseRows (unsaltCom sw (spongeCommittedRow l'))
    obtain ⟨msgs, chals, hP, hlen2, hraw0, hcom0, hβc, hγc⟩ := hT
    have hdecU : (singleVariant (EF := EF) sys B).dec0 (rawAt (unsaltMsgs sw msgs) 0) =
        some a.preamble := by rw [rawAt_unsaltMsgs, hraw0]; exact hdec
    have hbal := ((hP a.preamble hdecU hpre).1 (singleHeaderZk a) rfl).2
      (by rw [length_unsaltMsgs]; exact hlen2)
    rw [hβc, hγc] at hbal
    have hc1 : com (singleHeaderZk a).stage1Commit =
        M.baseRows (comAt (unsaltMsgs sw msgs) 0) (singleHeaderZk a).stage1Commit := by
      refine baseRows_congrZk M ?_
      rw [comAt_unsaltMsgs, hcom0]
      refine unsaltCom_congr (ite_eq_left ?_).symm
      rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self
    have hc3 : ∀ root, sys.preprocessedCommit = some root →
        com root = M.baseRows (comAt (unsaltMsgs sw msgs) 0) root := by
      intro root hroot
      refine baseRows_congrZk M ?_
      rw [comAt_unsaltMsgs, hcom0]
      refine unsaltCom_congr (ite_eq_left ?_).symm
      rw [hdigs, hroot]; exact List.mem_append_left _ List.mem_cons_self
    have hCF : ¬ (JEventsZk.hidingZk M sys prm θ).CF
        (viewOfProofZk M (singleHeaderZk a) a.proof β γ) com := fun h =>
      hno ((hE.congrC (viewOfProofZk M (singleHeaderZk a) a.proof β γ)
        ⟨singleHeaderZk a, proof.stage2Commit, proof.quotientCommit, _, _, _, _, _, _⟩
        com com trivial rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl).mp h)
    obtain ⟨V, hV, hok, hres_fn⟩ := hR (singleHeaderZk a) a.proof β γ com trivial hshape
      rfl rfl rfl hclaimsD hCF
    refine ⟨hshape, V, hV, hok, ?_⟩
    by_contra hnb
    have hU : InShardBallZk M sys prm
        (M.baseRows (comAt (unsaltMsgs sw msgs) 0))
        (singleHeaderZk a).active (singleHeaderZk a).logDegrees (singleHeaderZk a).stage1Commit
        default default θ w01 (projShard01 sys V) :=
      (inShardBallZk01_congr hc1 hc3).mp
        (inShardBallZk_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hV)
    obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal (projShard01 sys V) hU hnb)
    have hres' := hres_fn fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit)
    have hmsgs : (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true := rfl
    have hm : M.ext.toModel (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
        lookupSum (M.ext.toModel β) (M.ext.toModel γ)
          (a.preamble.messages.toList.map fun m =>
            (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
      (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
    have hsumZero : M.ext.toModel (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator β γ
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
    refine hsum ?_
    rw [allTupleItems, lookupSum_append, ← hres', ← hm, add_comm]
    exact hsumZero

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedZkFamS_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (hcap : 0 < sys.fri.maxLogArity)
    (sw : ℕ) (θ : ℝ) (B : Bounds)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedZkFamS (fslots := fslots) (slots := slots)
        (width := width) M sys prm hcap sw θ B)))
      (fun _ => εmax) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
      (width := width) (EF := EF) M sys prm hcap sw θ B) h0
      fun d msgs _ hlen hd m => by
        have h := (fractionLE_sdoomedTensorMultiJ1LZk (M := M)
          (sys := sys.withFixedCommit d) (prm := prm) (hcap := hcap)
          (V := singleVariant (sys.withFixedCommit d) B) (θ := θ) (B := B) hheightOk htwo
          (JEventsZk.goodOn_hidingZk (M := M) (sys := sys.withFixedCommit d) (prm := prm)
            hfixed hθ0 hθ1 hgap hL hθρ)
          hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen)
          (m.1, unsaltCom sw m.2) hd).mono_right (hε (unsaltMsgs sw msgs).length)
        unfold sdoomedZkFamS sdoomedTensorMultiJ1LZkU
        simpa only [unsaltMsgs_append] using h)
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

end SingleZkWitnessAndRbr

/-! ## 3. Concrete-Bridge Pre-Adversary Honest Classical Hiding Keygen Standard-QRO Theorem -/

section ConcreteSingleZkStdQro

/-- Concrete finite ideal-sponge query domain for hiding 1-shard single proofs over `(Goldilocks,
GoldilocksExt3, Digest, Fp3Model)` — independent of `sys.preprocessedCommit`. -/
abbrev SingleZkSpongeQuery (sys : System Goldilocks Digest) (prm : HidingParams) (sw : ℕ)
    (B : Bounds) : Type :=
  BoundedSpongeQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    (starkSpongeMaxSteps B 32)
    (singleZkSpongeChunkMax sys prm B 3 32)
    (singleZkSpongeRowMax sys prm 3 3 sw)

/-- Concrete ideal-sponge oracle induced by `H : SingleZkSpongeQuery sys prm sw B → PinnedSpongeAns ...`. -/
noncomputable abbrev singleZkSpongeOracle {fslots slots width : ℕ}
    (sys : System Goldilocks Digest) (prm : HidingParams) (sw : ℕ) (B : Bounds)
    (H : SingleZkSpongeQuery sys prm sw B → PinnedSpongeAns fslots slots width) :
    ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
  concreteSpongeOracle Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    (starkSpongeMaxSteps B 32) (singleZkSpongeChunkMax sys prm B 3 32)
    (singleZkSpongeRowMax sys prm 3 3 sw) H

/-- Pre-adversary honest classical hiding fixed-trace commitment root under `singleZkSpongeOracle`:
the Merkle root of `fixedTreeZk starkModel sys T σ` hashed with `singleZkSpongeOracle ... H`
(the ideal-sponge + Merkle QRO counterpart of `KeygenZk.fixedRootZk sys T`). -/
noncomputable def singleFixedRootZkH {fslots slots width : ℕ}
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (prm : HidingParams)
    {sw : ℕ} (σ : ℕ → ℕ → Vector Fp3Model sw) (B : Bounds)
    (H : SingleZkSpongeQuery sys prm sw B → PinnedSpongeAns fslots slots width) : Digest :=
  Merkle.root (funHasher spongeIface (singleZkSpongeOracle sys prm sw B H))
    (fixedTreeZk starkModel sys T σ)

set_option maxRecDepth 4000 in
/-- **Unconditional Pre-Adversary Honest Classical Hiding Keygen Standard-QRO Soundness for
1-Shard Hiding (`v6-zk`) Single Proofs (`stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond`)**:
models honest classical keygen running `d_H := singleFixedRootZkH sys T prm σ B.toBounds H`
(`≤ NT := fixedRootQueriesZk starkModel sys T` classical hash queries) BEFORE the `Q`-query
quantum adversary `advU d_H` begins, yielding **`OneShardStatementHoldsFieldFixedZk starkModel
sys T (attempt d_H a).preamble`** (full fixed-column agreement with `T` + lookup balance in the
field)! Zero abstract bridge, zero `CompInDomain`, zero `hAcc`. -/
theorem stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond
    {fslots slots width sw : ℕ} {S W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (prm : HidingParams) (ι : S → Vector Fp3Model sw) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk starkModel (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel sys B.toBounds L (zetaBoundZkMasked sys) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {advU : Digest → ℕ →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S)
    [∀ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootZkH sys T prm σ B.toBounds H
        verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
        SingleCoveredZk B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SingleZkSpongeQuery sys prm sw B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T prm σ B.toBounds H
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
          SingleCoveredZk B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T prm σ B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  let stepMax := starkSpongeMaxSteps B.toBounds 32
  let chunkMax := singleZkSpongeChunkMax sys prm B.toBounds 3 32
  let rowMax := singleZkSpongeRowMax sys prm 3 3 sw
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedTreeZk starkModel sys T σ)
  let keygenComp : OracleComp (fun _ : SingleZkSpongeQuery sys prm sw B.toBounds =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery rootCompSponge
  have hNT_qb : keygenComp.QueryBound NT :=
    queryBound_compileComp bridge encQuery
      (queryBound_merkleRootComp_fixedZk starkModel sys T spongeIface
        (fixedTreeZk starkModel sys T σ) (maxLogHeight_fixedTreeZk starkModel sys T σ))
  have hkg_run : ∀ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
      keygenComp.run H = singleFixedRootZkH sys T prm σ B.toBounds H := fun H => by
    dsimp only [keygenComp, rootCompSponge, singleFixedRootZkH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq]
  let verCompSponge : Digest →
      (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun d a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSpongeZk s₀ starkModel (sys.withFixedCommit d) prm ι hcap B.toBounds
          (attempt d a).proof
          (firstMessage (sys.withFixedCommit d) (attempt d a).proof (attempt d a).claims) []
  let verComp : Digest →
      (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SingleZkSpongeQuery sys prm sw B.toBounds =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun d a => bridge.compileComp encQuery (verCompSponge d a)
  have hVerQb : ∀ d a, (verComp d a).QueryBound (Nv + NT) := fun d a => by
    have h1 : rootCompSponge.QueryBound NT :=
      queryBound_merkleRootComp_fixedZk starkModel sys T spongeIface
        (fixedTreeZk starkModel sys T σ) (maxLogHeight_fixedTreeZk starkModel sys T σ)
    have h2 : (shardCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit d) prm ι hcap B.toBounds (attempt d a).proof
        (firstMessage (sys.withFixedCommit d) (attempt d a).proof (attempt d a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ starkModel (sys.withFixedCommit d) prm ι hcap
        B.toBounds _ _ _).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SingleZkSpongeQuery sys prm sw B.toBounds) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SingleZkSpongeQuery sys prm sw B.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0; norm_num at hψ0
  let x0 : SingleZkSpongeQuery sys prm sw B.toBounds := Classical.arbitrary _
  have hkeyed := keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
    (width := width) (EF := GoldilocksExt3) starkModel sys prm hcap sw θ B.toBounds
  let doomedFam := sdoomedZkFamS (fslots := fslots) (slots := slots) (width := width)
    starkModel sys prm hcap sw θ B.toBounds
  let BadDB : (SingleZkSpongeQuery sys prm sw B.toBounds → Option (PinnedSpongeAns fslots slots width)) →
      Prop := DbHasSpongeBad bridge s₀ stepMax (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepMax (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedZkFamS_poly starkModel sys prm hcap sw θ B.toBounds hfixed hheightOk htwo hθ0 hθ1
      hgap hL hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_co))
        (SingleZkSpongeQuery sys prm sw B.toBounds) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT + Q + (Nv + NT) = Q + Nv + 2 * NT := by omega
    rw [← hq_eq]; exact hco
  have hImp : ∀ (d : Digest)
      (a : SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width)
      (D : SingleZkSpongeQuery sys prm sw B.toBounds → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SingleZkSpongeQuery sys prm sw B.toBounds))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      d = keygenComp.run H →
      (verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
        SingleCoveredZk B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp d a)) →
      (∀ (k : Fin (Nv + NT)) (x : SingleZkSpongeQuery sys prm sw B.toBounds), trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SingleZkSpongeQuery sys prm sw B.toBounds), trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro d a H D trX trY hd_eq ⟨haccH, hcov, hnot⟩ hTrNext hTrH hRec
    by_contra hnotBad
    set sys' := sys.withFixedCommit d
    set sa := attempt d a
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp d a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hlX_H, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb d a) H (trYFun pinnedY0 trY) hStep
    have hlX_D : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hrow_tree : sys.circuits.size * maxWidthBoundZk sys starkModel.extData.d +
        sys.circuits.size * sw ≤ rowMax := by
      have hle : sys.circuits.size * maxWidthBoundZk sys 3 + sys.circuits.size * sw ≤
          sys.circuits.size * (maxWidthBoundZk sys 3 + 3) + prm.randomizerWidth +
            (sys.circuits.size + 1) * sw := by nlinarith
      exact hle.trans (Nat.le_max_left _ _)
    have hdom_root : CompInDomain encQuery rootCompSponge
        (singleZkSpongeOracle sys prm sw B.toBounds H) :=
      compInDomain_merkleRootComp_fixedTreeZk starkModel sys T σ hrow_tree _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSpongeZk s₀ starkModel sys' prm ι hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (singleZkSpongeOracle sys prm sw B.toBounds H) :=
      compInDomain_shardCompMultiSingleZk_of_accepts s₀ starkModel sys' prm ι hcap B.toBounds
        (singleZkSpongeOracle sys prm sw B.toBounds H) sa haccH hcov
    have hdom : CompInDomain encQuery (verCompSponge d a)
        (singleZkSpongeOracle sys prm sw B.toBounds H) := by
      dsimp only [verCompSponge]
      rw [compInDomain_bind]
      exact ⟨hdom_root, hdom_sh⟩
    obtain ⟨l_ver, hout_ver, hlH_all, hlD_all⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hlX_H hlX_D hdom
    obtain ⟨r_out, l_root, hroot_ver, hsh_ver⟩ := outcome_bind.mp hout_ver
    have hr_eq_d : r_out = d := by
      have hr1 := hroot_ver.run_eq fun q v hqv => hlH_all q v (dlookup_of_prefix hqv hsh_ver.prefix)
      rw [run_merkleRootComp_eq] at hr1
      rw [hd_eq, hkg_run H, singleFixedRootZkH]
      exact hr1.symm
    obtain ⟨l', _, hlu, _, hgood⟩ :=
      goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam) s₀ stepMax D hnotBad
    have hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v := fun q v hqv => by
      rw [hlu q]; exact hlD_all q v hqv
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD (singleZkSpongeOracle sys prm sw B.toBounds H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v h => by
      simp [f_D, ← hlu q, h]
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver fun q v hqv => hlD q v (dlookup_of_prefix hqv hsh_ver.prefix)
    have hknown : TreeKnown l' d (fixedTreeZk starkModel sys' T σ) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepMax l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sys' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hshape, V, hball, hok, hbal⟩ :=
      singleZk_witness_of_goodLog_and_outcome s₀ starkModel sys' prm ι hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hN' (Fp3Model.natCast_inj_le hNp) hθ0 hθ1 hgap
        hL hgood_d hfD sa hsh_ver hlH_all hlD haccH hcov
    have hok' : HeaderOk sys' B.toBounds (singleHeaderZk sa) :=
      headerOk_of_shapeOkZk sys' prm B.toBounds hshape (hdr := singleHeaderZk sa) rfl rfl
        hcov.claims hcov.claim_len
    have htwoH : logMaxHeight sys'.fri.logBlowup
        (hidingShape sys' starkModel.extData.d prm (singleHeaderZk sa).active
          (singleHeaderZk sa).logDegrees) ≤ 32 :=
      (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok'
        starkModel.extData.d prm).trans htwo
    have hheights := heights_of_shapeOkZk hshape (hdr := singleHeaderZk sa) rfl rfl
    refine hnot ⟨singleHeaderZk sa, rfl, V,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).β,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).γ,
      starkModel.ext.toModel (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).acc0,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).accs.map starkModel.ext.toModel,
      hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown
        hl_nocol hheights htwoH hθ hball i hfix j hj,
      fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal⟩
  have hmain := stdQro_preKeygen_compressedOracle_bound keygenComp default NT hNT_qb verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun d a H =>
      verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
        (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
      SingleCoveredZk B.toBounds (attempt d a) ∧
      ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
    BadDB hImp hBad
  have hEqSum :
      (∑ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T prm σ B.toBounds H
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
          SingleCoveredZk B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T prm σ B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel
            (sys.withFixedCommit (keygenComp.run H)) prm ι
            (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt (keygenComp.run H) a) = true ∧
          SingleCoveredZk B.toBounds (attempt (keygenComp.run H) a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt (keygenComp.run H) a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [hkg_run H]
  rw [hEqSum]
  exact hmain

end ConcreteSingleZkStdQro

/-! ## 4. Compact Hiding Byte-Codec Ideal-Sponge Verifier (`verifyCompactZkSpongeAccepts`) -/

section CompactZkByteLayer

/-- **Ideal-sponge + Merkle QRO counterpart of `Profile.verifyCompactZkBytes`**
(`Cryptix/CertiFRI/P3/CompactZk.lean:101`): runs the EXACT same pure deterministic hiding profile/key/compact-byte
decoding, `zkSingleWireOk`, `P.singleChecksZk`, and `P.statementAdmitted` checks, replacing only
keyed BLAKE3 with the concrete incremental sponge + Merkle oracle `f`
(`verifyTensorMultiArityPrunedSpongeAcceptsZk` with `TranscriptSimZk.saltEmbed`). -/
noncomputable def verifyCompactZkSpongeAccepts {fslots slots width : ℕ}
    (P : Profile) (s₀ : Digest)
    (f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  if !P.zk || P.stage1Pinning then false
  else
    match decodeZkKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeCompactV6Zk key.compactShape compactBytes with
          | some claims, some p =>
            zkSingleWireOk p &&
              P.singleChecksZk sys claims p &&
              verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
                Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed f ⟨claims, p⟩ &&
              P.statementAdmitted sys claims #[]
          | _, _ => false

/-- Unpacking acceptance of `verifyCompactZkSpongeAccepts` when `decodeZkKey vkBytes = some key`
and `key.toSystem = some sys`: automatically discharges `SingleCoveredZk P.bounds.toBounds` from
`P.singleChecksZk`, matches `CompactZkTransfer.compactZkSingleOf key.compactShape claimsBytes
compactBytes`, and gives `verifyTensorMultiArityPrunedSpongeAcceptsZk = true` +
`P.statementAdmitted = true`! -/
theorem verifyCompactZkSpongeAccepts_spec {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {key : ZkKey} {sys : System Goldilocks Digest}
    (hdec : decodeZkKey vkBytes = some key) (hks : key.toSystem = some sys)
    (hacc : verifyCompactZkSpongeAccepts P s₀ f vkBytes claimsBytes compactBytes = true) :
    P.zk = true ∧ P.stage1Pinning = false ∧ sys.fri = P.fri ∧
      verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys key.hidingParams
        Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed f
        (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf key.compactShape claimsBytes compactBytes) = true ∧
      SingleCoveredZk P.bounds.toBounds
        (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf key.compactShape claimsBytes compactBytes) ∧
      P.statementAdmitted sys
        (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf key.compactShape claimsBytes compactBytes).claims
        #[] = true := by
  unfold verifyCompactZkSpongeAccepts at hacc
  cases hzk : P.zk <;> cases hpin : P.stage1Pinning <;>
    simp only [hzk, hpin, Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte] at hacc
  rw [hdec] at hacc
  dsimp only at hacc
  rw [hks] at hacc
  dsimp only at hacc
  by_cases hfri : sys.fri = P.fri
  · simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte] at hacc
    cases hc : decodeClaims claimsBytes with
    | none => simp [hc] at hacc
    | some claims =>
      cases hp : decodeCompactV6Zk key.compactShape compactBytes with
      | none => simp [hc, hp] at hacc
      | some p =>
        simp only [hc, hp, Bool.and_eq_true] at hacc
        obtain ⟨⟨⟨hw, hsc⟩, hver⟩, hstmt⟩ := hacc
        have hcomp : Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf key.compactShape claimsBytes
            compactBytes = ⟨claims, p⟩ := by
          simp [Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf, hc, hp, hw]
        rw [hcomp]
        have hpre : Admissible.preambleCoveredOk P.bounds (zkSinglePreamble p claims) = true := by
          simp only [Profile.singleChecksZk, Bool.and_eq_true] at hsc
          exact hsc.1
        obtain ⟨hs, hcl, -, -⟩ := Admissible.preambleCoveredOk_spec hpre
        have hh : (⟨p.active, p.stage1Commit, p.logDegrees, claims⟩ :
            ShardHeader Goldilocks Digest) ∈ (zkSinglePreamble p claims).headers :=
          Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl)
        exact ⟨rfl, rfl, hfri, hver, ⟨hs, (hcl _ hh).1, (hcl _ hh).2⟩, hstmt⟩
  · simp only [hfri, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at hacc

/-- `ZkKey.compactShape` does not depend on the digest value inside `ZkKey.key.preprocessedCommit`,
so `(KeygenZk.zkKeyWith k d).compactShape = (KeygenZk.zkKeyWith k default).compactShape`. -/
theorem compactShape_zkKeyWith (k : ZkKey) (d : Digest) :
    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).compactShape =
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape := rfl

end CompactZkByteLayer

end Cryptix.CertiFRI.Qrom
