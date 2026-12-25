import CryptixProofs.CertiFRI.Exec.Stark.CompletenessUnpinnedShard
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessProb

/-!
# Completeness of the batch verifier without pinning

`verifyBatchTensorOf_honest`: the batch verifier without pinning, with binary folding
(`verifyBatchTensor`) or variable-arity folding (`verifyBatchTensorMultiArity`),
`Cryptix/CertiFRI/Stark/Verifier.lean`, accepts the batch proof of the honest prover (`honestBatch`,
`Exec/Stark/HonestProverUnpinned.lean`) when every shard satisfies the hypotheses of
`shardOkTensorOf_honest` for the challenges of the run, no message of the batch has a vanishing
lookup denominator, and the lookup sums balance.

`verifyBatchTensorOf_complete`: for a key generated from the fixed traces `T` and a batch witness
whose zeros hold on its rows and whose lookup messages are balanced (the statement of
`verifyBatchPinned_complete`, `Exec/Stark/CompletenessBatch.lean`), the verifier accepts the
batch proof of the honest prover with the honest polynomials (`honestShardPolys`), unless a
failure event happens at the challenges of the run: a vanishing lookup denominator at `β`, `γ`
(`BatchDenominatorsOk`), or a bad out-of-domain point of some shard (`ShardPointsGoodU`).

`fractionLE_not_challengesGoodU`: over challenge tuples drawn uniformly at random
(`CompletenessChallenges`, whose pinning point is unused here), the fraction for which a failure
event happens is at most `(|items| + Σ_h pointBadCount lb ks_h) / |K|`.

The prover is a mathematical function: no prover program is certified.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- The batch verifier without pinning: `verifyBatchTensorMultiArity` if `multiArity`,
`verifyBatchTensor` otherwise. -/
def verifyBatchTensorOf [BEq D] [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  if multiArity then verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys batch
  else verifyBatchTensor inputMmcs friMmcs chal init sys batch

/-- `verifyBatchTensorOf` is the batch check with `shardOkTensorOf` for its shards. -/
theorem verifyBatchTensorOf_eq [BEq D] [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyBatchTensorOf multiArity inputMmcs friMmcs chal init sys batch =
      (batch.preamble.headers.size != 0
        && batch.preamble.headers.size == batch.proofs.size
        &&
          let lc := lookupChallenges chal
            (chal.observeAll init (batchFirstMessage sys batch.preamble))
          let messages := messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
          messages.1
            && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all
                (fun (hp, shard) =>
                  shardOkTensorOf multiArity inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 shard
                    hp.1 hp.2)
            && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0) := by
  cases multiArity <;> rfl

section Main

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

omit [DecidableEq K] in
/-- The value in the model of a sum of residuals folded from `a`. -/
private theorem toModel_foldl_residualU {IP CP : Type} (l : List (Proof F EF D IP CP)) (a : EF) :
    M.ext.toModel (l.foldl (fun total proof => total + Stark.residual proof) a) =
      M.ext.toModel a + (l.map fun proof => M.ext.toModel (Stark.residual proof)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih, M.ext.map_add, List.map_cons, List.sum_cons, add_assoc]

/-- **Completeness of the batch verifier without pinning.** The batch verifier without pinning
(binary or variable-arity folding) accepts the batch proof of the honest prover when the batch
has a shard, every shard satisfies the hypotheses of `shardOkTensorOf_honest` for the challenges
of the run, no message of the batch has a vanishing lookup denominator, and the lookup sum of the
batch's messages and the sums leaving the last circuit of every shard add up to zero. -/
theorem verifyBatchTensorOf_honest [BEq D] [LawfulBEq D] [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) (bw.shardAt h) = true)
    (hmsg : (messagesAccumulator (honestLookupU M sys commitIn chal bw P init).1
      (honestLookupU M sys commitIn chal bw P init).2.1
      (bw.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hclaims : ∀ h < bw.shards.size,
      (claimsAccumulator (honestLookupU M sys commitIn chal bw P init).1
        (honestLookupU M sys commitIn chal bw P init).2.1 (bw.shardAt h).claims).1 = true)
    (hP : ∀ h < bw.shards.size, (P h).Honest M sys T (bw.shardAt h)
      (M.ext.toModel (honestLookupU M sys commitIn chal bw P init).1)
      (M.ext.toModel (honestLookupU M sys commitIn chal bw P init).2.1)
      (M.ext.toModel (claimsAccumulator (honestLookupU M sys commitIn chal bw P init).1
        (honestLookupU M sys commitIn chal bw P init).2.1 (bw.shardAt h).claims).2))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU M sys (bw.shardAt h)
      (M.ext.toModel (honestZetaU M sys T commitIn chal prover.prove bw P init h)))
    (hbal : M.ext.toModel (messagesAccumulator (honestLookupU M sys commitIn chal bw P init).1
        (honestLookupU M sys commitIn chal bw P init).2.1
        (bw.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      ∑ h ∈ Finset.range bw.shards.size,
        (P h).accOut (M.ext.toModel (honestLookupU M sys commitIn chal bw P init).1)
          (M.ext.toModel (honestLookupU M sys commitIn chal bw P init).2.1)
          (M.ext.toModel (claimsAccumulator (honestLookupU M sys commitIn chal bw P init).1
            (honestLookupU M sys commitIn chal bw P init).2.1 (bw.shardAt h).claims).2)
          ((activeIndices (bw.shardAt h).active).length - 1) = 0)
    (hopen : ∀ h < bw.shards.size, ShardPreU M sys T commitIn chal prover (bw.shardAt h) (P h)
      (honestLookupU M sys commitIn chal bw P init).2.2 (honestLookupU M sys commitIn chal bw P init).1
      (honestLookupU M sys commitIn chal bw P init).2.1 h :=
      by intros; trivial) :
    verifyBatchTensorOf multiArity inputMmcs friMmcs chal init sys
      (honestBatch M sys T commitIn chal prover.prove bw P init) = true := by
  have hpre : (honestBatch M sys T commitIn chal prover.prove bw P init).preamble =
      honestPreamble M sys commitIn bw P := rfl
  have hproofs : (honestBatch M sys T commitIn chal prover.prove bw P init).proofs =
      Array.ofFn (n := bw.shards.size) fun h =>
        honestShardU M sys T commitIn chal prover.prove bw P init h.val := rfl
  have hsizes : (honestPreamble M sys commitIn bw P).headers.size = bw.shards.size :=
    Array.size_ofFn
  have hhdr : ∀ h (hh : h < bw.shards.size), (honestPreamble M sys commitIn bw P).headers[h]? =
      some (honestHeader M sys commitIn (bw.shardAt h) (P h)) := by
    intro h hh
    simp only [honestPreamble, Array.getElem?_ofFn, hh, dite_true]
  have hprfGet : ∀ h (hh : h < bw.shards.size),
      (Array.ofFn (n := bw.shards.size) fun h =>
        honestShardU M sys T commitIn chal prover.prove bw P init h.val)[h]? =
      some (honestShardU M sys T commitIn chal prover.prove bw P init h) := by
    intro h hh
    simp only [Array.getElem?_ofFn, hh, dite_true]
  have hres : ∀ h < bw.shards.size,
      M.ext.toModel (residual (honestShardU M sys T commitIn chal prover.prove bw P init h)) =
        (P h).accOut (M.ext.toModel (honestLookupU M sys commitIn chal bw P init).1)
          (M.ext.toModel (honestLookupU M sys commitIn chal bw P init).2.1)
          (M.ext.toModel (claimsAccumulator (honestLookupU M sys commitIn chal bw P init).1
            (honestLookupU M sys commitIn chal bw P init).2.1 (bw.shardAt h).claims).2)
          ((activeIndices (bw.shardAt h).active).length - 1) := by
    intro h hh
    have hne : (activeIndices (bw.shardAt h).active) ≠ [] := by
      have := hw h hh
      simp only [shardWitnessOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
        at this
      exact this.1.1.2
    obtain ⟨n, hn⟩ : ∃ n, (activeIndices (bw.shardAt h).active).length = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hne)).symm⟩
    simp only [Stark.residual, honestShardU, honestShardProofUnpinned, shardSkeleton,
      Array.back?_eq_getElem?, List.size_toArray, List.length_map, List.length_zipIdx, hn,
      Nat.add_sub_cancel, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem (show n < (activeIndices (bw.shardAt h).active).length by omega),
      Option.map_some, Option.getD_some, Nat.zero_add]
    exact Function.surjInv_eq M.surj _
  rw [verifyBatchTensorOf_eq]
  dsimp only
  rw [hpre, hproofs]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨by rw [hsizes]; exact hS, by rw [hsizes, Array.size_ofFn]⟩, ⟨hmsg, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨⟨hdr, proof⟩, h⟩ := x
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList] at hx
    obtain ⟨h1, h2⟩ := hx
    have hlt : h < bw.shards.size := by
      have := (Array.getElem?_eq_some_iff.mp h1).1
      rwa [hsizes] at this
    rw [hhdr h hlt, Option.some.injEq] at h1
    rw [hprfGet h hlt, Option.some.injEq] at h2
    subst h1 h2
    exact shardOkTensorOf_honest M sys T multiArity inputMmcs friMmcs chal commitIn prover
      hfixed hrank hT hcommit (bw.shardAt h) (P h) (hw h hlt) (hpcs h hlt) _ _ _ h
      (hclaims h hlt) (hP h hlt) (hgood h hlt) (hopen h hlt)
  · refine (M.ext.beq_iff _ _).mpr ?_
    rw [← Array.foldl_toList, toModel_foldl_residualU, M.ext.map_zero, Array.toList_ofFn,
      List.map_ofFn, List.sum_ofFn, ← hbal, Finset.sum_range]
    congr 1
    exact Finset.sum_congr rfl fun h _ => hres h.val h.isLt

/-- **Completeness of the batch verifier without pinning for a satisfying witness.**

Under the hypotheses of `verifyBatchPinned_complete` (`Exec/Stark/CompletenessBatch.lean`), with
the shape check `pcsShapeOkU` of the unpinned claims in place of `pcsShapeOk`, the batch verifier
without pinning (binary folding, or variable-arity folding if `multiArity`) accepts the batch
proof of the honest prover with the honest polynomials, unless a failure event happens at the
challenges of the run: a vanishing lookup denominator at `β`, `γ` (`BatchDenominatorsOk`), or a
bad out-of-domain point of some shard (`ShardPointsGoodU`). -/
theorem verifyBatchTensorOf_complete [BEq D] [LawfulBEq D] [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hindep : M.extData.IndepOver (baseField M))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
    (bw : BatchWitness F) (init : σ) (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold M sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems M sys T bw))
    (hden : BatchDenominatorsOk M sys T bw
      (M.ext.toModel (honestLookupU M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1)
      (M.ext.toModel (honestLookupU M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU M sys (bw.shardAt h)
      (M.ext.toModel (honestZetaU M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init h)))
    (hopen : ∀ h < bw.shards.size, ShardPreU M sys T commitIn chal prover (bw.shardAt h)
      (honestShardPolys M sys T (bw.shardAt h))
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.2
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1 h :=
      by intros; trivial) :
    verifyBatchTensorOf multiArity inputMmcs friMmcs chal init sys
      (honestBatch M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init) = true := by
  set P : ℕ → ShardPolys K := fun h => honestShardPolys M sys T (bw.shardAt h) with hP
  set lk := honestLookupU M sys commitIn chal bw P init with hlk
  have hci : ∀ h < bw.shards.size, ∀ ci ∈ activeIndices (bw.shardAt h).active,
      ci < sys.circuits.size := by
    intro h hh ci hmem
    have := lt_of_mem_activeIndices hmem
    have hsz := hw h hh
    simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq] at hsz
    rw [← hsz.1.1.1]
    exact this
  have hcircAt : ∀ h < bw.shards.size, ∀ p < (activeIndices (bw.shardAt h).active).length,
      circAt sys (bw.shardAt h) p ∈ sys.circuits.toList := by
    intro h hh p hp
    refine getD_mem_circuits sys (hci h hh _ ?_)
    rw [circuitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  have hmemMsg : ∀ it ∈ honestMsgItems M bw.messages, it ∈ honestBatchItems M sys T bw :=
    fun it hit => List.mem_append_left _ hit
  have hmemShard : ∀ h < bw.shards.size, ∀ it ∈ honestShardItems M sys T (bw.shardAt h),
      it ∈ honestBatchItems M sys T bw := fun h hh it hit =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh, hit⟩)
  have hmemClaim : ∀ h < bw.shards.size, ∀ it ∈ honestClaimItems M (bw.shardAt h).claims,
      it ∈ honestBatchItems M sys T bw := fun h hh it hit =>
    hmemShard h hh it (List.mem_append_left _ hit)
  have hmemRow : ∀ h < bw.shards.size, ∀ p < (activeIndices (bw.shardAt h).active).length,
      ∀ it ∈ honestRowItems M sys T (bw.shardAt h) p, it ∈ honestBatchItems M sys T bw :=
    fun h hh p hp it hit => hmemShard h hh it
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, hit⟩))
  have hmsgAcc := messagesAccumulator_of_ne M lk.1 lk.2.1
    (bw.messages.toList.map fun m => (m.args, m.multiplicity)) (fun msg hmsg => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmsg
      exact hden _ (hmemMsg _ (List.mem_map.mpr ⟨m, hm, rfl⟩)))
  have hclAcc : ∀ h < bw.shards.size, _ := fun h hh => messagesAccumulator_of_ne M lk.1 lk.2.1
    ((bw.shardAt h).claims.toList.map fun claim => (claim, (1 : F))) (fun msg hmsg => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmsg
      exact hden _ (hmemClaim h hh _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  refine verifyBatchTensorOf_honest M sys T multiArity inputMmcs friMmcs chal commitIn prover
    hfixed hrank hT hcommit bw P init hS hw hpcs hmsgAcc.1 (fun h hh => (hclAcc h hh).1)
    (fun h hh => honestShardPolys_honest M sys T (bw.shardAt h) hindep hT (hw h hh) htwo
      (fun p hp => hplain _ (getD_mem_circuits sys
        (hci h hh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))))
      (fun p hp => hwidth _ (getD_mem_circuits sys
        (hci h hh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))))
      (hfit h hh) (hzeros h hh) _ _ _ ?_) hgood ?_ hopen
  · intro p hp r hr l hl
    obtain ⟨ci, pos⟩ := p
    dsimp only at hp hr hl ⊢
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    have hpos : pos < (activeIndices (bw.shardAt h).active).length :=
      (List.getElem?_eq_some_iff.mp hget).1
    have hcircAt' : circAt sys (bw.shardAt h) pos = sys.circuits.getD ci default := by
      rw [circAt, circuitAt_of_mem hp]
    have hitem : ((rowBuf M.base.toModel (sys.circuits.getD ci default)
          (2 ^ (bw.shardAt h).logDegrees.getD pos 0)
          (M.gen ((bw.shardAt h).logDegrees.getD pos 0))
          (baseCols M sys T (bw.shardAt h) pos) r).getD l.multiplicity 0,
        l.args.toList.map fun a => (rowBuf M.base.toModel (sys.circuits.getD ci default)
          (2 ^ (bw.shardAt h).logDegrees.getD pos 0)
          (M.gen ((bw.shardAt h).logDegrees.getD pos 0))
          (baseCols M sys T (bw.shardAt h) pos) r).getD a 0) ∈
        honestRowItems M sys T (bw.shardAt h) pos := by
      rw [honestRowItems, circuitItems, hcircAt']
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩
    rw [messageVal_eq_eval]
    exact hden _ (hmemRow h hh pos hpos _ hitem)
  · have hm : ((bw.messages.toList.map fun m => (m.args, m.multiplicity)).map fun msg =>
        (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) =
          honestMsgItems M bw.messages := by
      rw [List.map_map]; rfl
    have hterm : ∀ h ∈ Finset.range bw.shards.size,
        (P h).accOut (M.ext.toModel lk.1) (M.ext.toModel lk.2.1)
          (M.ext.toModel (claimsAccumulator lk.1 lk.2.1 (bw.shardAt h).claims).2)
          ((activeIndices (bw.shardAt h).active).length - 1) =
        lookupSum (M.ext.toModel lk.1) (M.ext.toModel lk.2.1)
          (honestShardItems M sys T (bw.shardAt h)) := by
      intro h hh
      have hh' := Finset.mem_range.mp hh
      have hpos : 0 < (activeIndices (bw.shardAt h).active).length := by
        have hsz := hw h hh'
        simp only [shardWitnessOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
          at hsz
        exact List.length_pos_of_ne_nil hsz.1.1.2
      show accChain M sys T (bw.shardAt h) _ _ _
          ((activeIndices (bw.shardAt h).active).length - 1 + 1) = _
      rw [Nat.sub_add_cancel hpos, accChain_eq M sys T _ _ _ _ _
        (fun p hp => (hplain _ (hcircAt h hh' p hp)).1),
        show claimsAccumulator lk.1 lk.2.1 (bw.shardAt h).claims = messagesAccumulator lk.1 lk.2.1
          ((bw.shardAt h).claims.toList.map fun claim => (claim, (1 : F))) from rfl,
        (hclAcc h hh').2, honestShardItems, lookupSum_append]
      congr 2
      rw [List.map_map]; rfl
    rw [hmsgAcc.2, hm, Finset.sum_congr rfl hterm, ← lookupSum_flatMap_range', ← lookupSum_append]
    exact lookupSum_eq_zero_of_balanced hbal _ _

/-- `verifyBatchTensorOf_complete` for the binary-folding verifier `verifyBatchTensor`. -/
theorem verifyBatchTensor_complete [BEq D] [LawfulBEq D] [Inhabited D]
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck false inputMmcs friMmcs chal))
    (hindep : M.extData.IndepOver (baseField M))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
    (bw : BatchWitness F) (init : σ) (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold M sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems M sys T bw))
    (hden : BatchDenominatorsOk M sys T bw
      (M.ext.toModel (honestLookupU M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1)
      (M.ext.toModel (honestLookupU M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU M sys (bw.shardAt h)
      (M.ext.toModel (honestZetaU M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init h)))
    (hopen : ∀ h < bw.shards.size, ShardPreU M sys T commitIn chal prover (bw.shardAt h)
      (honestShardPolys M sys T (bw.shardAt h))
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.2
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1 h :=
      by intros; trivial) :
    verifyBatchTensor inputMmcs friMmcs chal init sys
      (honestBatch M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init) = true :=
  verifyBatchTensorOf_complete M sys T false inputMmcs friMmcs chal commitIn prover hindep hfixed
    hrank hT hcommit htwo hplain hwidth bw init hS hw hpcs hfit hzeros hbal hden hgood hopen

/-- `verifyBatchTensorOf_complete` for the variable-arity verifier
`verifyBatchTensorMultiArity`. -/
theorem verifyBatchTensorMultiArity_complete [BEq D] [LawfulBEq D] [Inhabited D]
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck true inputMmcs friMmcs chal))
    (hindep : M.extData.IndepOver (baseField M))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
    (bw : BatchWitness F) (init : σ) (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold M sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems M sys T bw))
    (hden : BatchDenominatorsOk M sys T bw
      (M.ext.toModel (honestLookupU M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1)
      (M.ext.toModel (honestLookupU M sys commitIn chal bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU M sys (bw.shardAt h)
      (M.ext.toModel (honestZetaU M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init h)))
    (hopen : ∀ h < bw.shards.size, ShardPreU M sys T commitIn chal prover (bw.shardAt h)
      (honestShardPolys M sys T (bw.shardAt h))
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.2
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).1
      (honestLookupU M sys commitIn chal bw (fun h => honestShardPolys M sys T (bw.shardAt h)) init).2.1 h :=
      by intros; trivial) :
    verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys
      (honestBatch M sys T commitIn chal prover.prove bw
        (fun h => honestShardPolys M sys T (bw.shardAt h)) init) = true :=
  verifyBatchTensorOf_complete M sys T true inputMmcs friMmcs chal commitIn prover hindep hfixed
    hrank hT hcommit htwo hplain hwidth bw init hS hw hpcs hfit hzeros hbal hden hgood hopen

end Main

/-! ## The failure events and their probability -/

section Prob

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The log heights the out-of-domain point of a shard must avoid without pinning: those of the
trace domains of its active circuits and those of its committed matrices. -/
def shardKsU (w : ShardWitness F) (d : ℕ) : List ℕ :=
  (List.range (activeIndices w.active).length).map (w.logDegrees.getD · 0) ++
    (starkShape sys d w.active w.logDegrees).flatten.map (·.logDegree)

/-- **The challenges are good for the verifier without pinning**: no lookup denominator of the
batch vanishes at `β`, `γ`, and the out-of-domain point of every shard is good. The pinning point
of the tuple is not read. -/
def ChallengesGoodU (bw : BatchWitness F) (c : CompletenessChallenges K bw.shards.size) : Prop :=
  BatchDenominatorsOk M sys T bw c.beta c.gamma ∧
    ∀ h : Fin bw.shards.size, ShardPointsGoodU M sys (bw.shardAt h) (c.zeta h)

/-- **A point outside the bad set is a good out-of-domain point of a shard.** -/
theorem shardPointsGoodU_of_not_bad (w : ShardWitness F) {ζ : K}
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d w.active w.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (hζ : ¬ PointBad M.shift (genOr M) sys.fri.logBlowup (shardKsU sys w M.extData.d) ζ) :
    ShardPointsGoodU M sys w ζ := by
  have hle : ∀ m ∈ (starkShape sys M.extData.d w.active w.logDegrees).flatten,
      m.logDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    fun m hm => (le_logMaxHeight hm).trans htwo
  have hmemK : ∀ m ∈ (starkShape sys M.extData.d w.active w.logDegrees).flatten,
      m.logDegree ∈ shardKsU sys w M.extData.d :=
    fun m hm => List.mem_append_right _ (List.mem_map_of_mem hm)
  have hgen : ∀ m ∈ (starkShape sys M.extData.d w.active w.logDegrees).flatten,
      genOr M m.logDegree = M.gen m.logDegree := fun m hm => by
    unfold genOr
    simp only [show m.logDegree ≤ TwoAdicOps.twoAdicity (F := F) by have := hle m hm; omega,
      ↓reduceIte]
  unfold PointBad at hζ
  push Not at hζ
  refine ⟨hζ.1, fun pos hpos => ?_, fun m hm => ⟨?_, ?_⟩⟩
  · exact (hζ.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hpos)))).1
  · exact fun hx => (hζ.2 _ (hmemK m hm)).2.1 (pow_of_mem_coset M (hle m hm) hx)
  · intro hx
    have h := (hζ.2 _ (hmemK m hm)).2.2
    rw [hgen m hm] at h
    exact h (pow_of_mem_coset M (hle m hm) hx)

/-- **A tuple outside the bad set is good for the verifier without pinning.** The bad set has no
condition on the pinning point. -/
theorem challengesGoodU_of_not_bad (bw : BatchWitness F)
    (htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d (bw.shardAt h).active (bw.shardAt h).logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (c : CompletenessChallenges K bw.shards.size)
    (hc : ¬ ChallengesBad (fun _ => False) ((honestBatchItems M sys T bw).map Prod.snd)
      (fun h => PointBad M.shift (genOr M) sys.fri.logBlowup
        (shardKsU sys (bw.shardAt h) M.extData.d)) c) :
    ChallengesGoodU M sys T bw c := by
  refine ⟨fun it hit hzero => hc (Or.inr (Or.inl ?_)), fun h =>
    shardPointsGoodU_of_not_bad M sys (bw.shardAt h) (htwo h h.isLt)
      fun hb => hc (Or.inr (Or.inr ⟨h, hb⟩))⟩
  rw [lookupBad_iff_fpPoly]
  exact ⟨it.2, List.mem_map_of_mem hit, hzero⟩

/-- **The probability of the failure events without pinning.** Over uniformly random challenge
tuples, the fraction that are not good for the verifier without pinning is at most
`(|items| + Σ_h pointBadCount lb ks_h) / |K|`. -/
theorem fractionLE_not_challengesGoodU [Fintype K] (bw : BatchWitness F)
    (htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d (bw.shardAt h).active (bw.shardAt h).logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (fun c : CompletenessChallenges K bw.shards.size => ¬ ChallengesGoodU M sys T bw c)
      ((((honestBatchItems M sys T bw).map Prod.snd).length
          + ∑ h : Fin bw.shards.size,
              pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) M.extData.d) : ℕ) /
        Fintype.card K) := by
  have hb := fractionLE_challengesBad (S := bw.shards.size)
    (items := (honestBatchItems M sys T bw).map Prod.snd)
    (zetaBad := fun h : Fin bw.shards.size => PointBad M.shift (genOr M) sys.fri.logBlowup
      (shardKsU sys (bw.shardAt h) M.extData.d))
    FractionLE.false fun h => fractionLE_pointBad M.shift_ne (genOr_ne_zero M)
  refine (hb.mono_left fun c hc => ?_).mono_right (le_of_eq ?_)
  · by_contra hbad
    exact hc (challengesGoodU_of_not_bad M sys T bw htwo c hbad)
  · push_cast
    simp only [zero_add, add_div, Finset.sum_div]

end Prob

end Cryptix.CertiFRI.Exec.Stark
