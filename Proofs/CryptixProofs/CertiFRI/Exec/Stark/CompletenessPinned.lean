import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard

/-!
# Completeness of the pinned batch verifier

`verifyBatchPinned_honest`: the pinned batch verifier (`verifyBatchPinned`,
`Cryptix/CertiFRI/Stark/Pinned.lean`) accepts the batch proof of the honest prover
(`honestPinnedBatch`, `Exec/Stark/HonestProver.lean`) when every shard satisfies the hypotheses of
`shardOkPinned_honest` (`Exec/Stark/CompletenessShard.lean`) for the challenges of the run, no
message of the batch has a vanishing lookup denominator, and the lookup sums balance: the sum of
the batch's messages and the sums leaving the last circuit of every shard add up to zero.

The challenges of the honest run are named here (`honestZ0`, `honestLookup`): `z₀` after the
preamble, `β` and `γ` after the values at `z₀`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]


section Main

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

omit [DecidableEq K] in
/-- The value in the model of a sum of residuals folded from `a`. -/
private theorem toModel_foldl_residual {IP CP : Type} (l : List (Proof F EF D IP CP)) (a : EF) :
    M.ext.toModel (l.foldl (fun total proof => total + Stark.residual proof) a) =
      M.ext.toModel a + (l.map fun proof => M.ext.toModel (Stark.residual proof)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih, M.ext.map_add, List.map_cons, List.sum_cons, add_assoc]

/-- **Completeness of the pinned batch verifier.** The pinned batch verifier accepts the batch
proof of the honest prover when the batch has a shard, every shard satisfies the hypotheses of
`shardOkPinned_honest` for the challenges of the run, no message of the batch has a vanishing
lookup denominator, and the lookup sum of the batch's messages and the sums leaving the last
circuit of every shard add up to zero. -/
theorem verifyBatchPinned_honest [BEq D] [LawfulBEq D] [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hinj : Function.Injective M.ext.toModel)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := F) (EF := EF)) (bw.shardAt h) = true)
    (hmsg : (messagesAccumulator (honestLookup M sys T commitIn chal bw P init).1
      (honestLookup M sys T commitIn chal bw P init).2.1
      (bw.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hclaims : ∀ h < bw.shards.size,
      (claimsAccumulator (honestLookup M sys T commitIn chal bw P init).1
        (honestLookup M sys T commitIn chal bw P init).2.1 (bw.shardAt h).claims).1 = true)
    (hP : ∀ h < bw.shards.size, (P h).Honest M sys T (bw.shardAt h)
      (M.ext.toModel (honestLookup M sys T commitIn chal bw P init).1)
      (M.ext.toModel (honestLookup M sys T commitIn chal bw P init).2.1)
      (M.ext.toModel (claimsAccumulator (honestLookup M sys T commitIn chal bw P init).1
        (honestLookup M sys T commitIn chal bw P init).2.1 (bw.shardAt h).claims).2))
    (hgood : ∀ h < bw.shards.size, ShardPointsGood M sys (bw.shardAt h)
      (M.ext.toModel (honestZeta M sys T commitIn chal prover.prove bw P init h))
      (M.ext.toModel (honestZ0 M sys commitIn chal bw P init).1))
    (hbal : M.ext.toModel (messagesAccumulator (honestLookup M sys T commitIn chal bw P init).1
        (honestLookup M sys T commitIn chal bw P init).2.1
        (bw.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      ∑ h ∈ Finset.range bw.shards.size,
        (P h).accOut (M.ext.toModel (honestLookup M sys T commitIn chal bw P init).1)
          (M.ext.toModel (honestLookup M sys T commitIn chal bw P init).2.1)
          (M.ext.toModel (claimsAccumulator (honestLookup M sys T commitIn chal bw P init).1
            (honestLookup M sys T commitIn chal bw P init).2.1 (bw.shardAt h).claims).2)
          ((activeIndices (bw.shardAt h).active).length - 1) = 0)
    (hopen : ∀ h < bw.shards.size, ShardPre M sys T commitIn chal prover (bw.shardAt h) (P h)
      (honestLookup M sys T commitIn chal bw P init).2.2 (honestLookup M sys T commitIn chal bw P init).1
      (honestLookup M sys T commitIn chal bw P init).2.1 (honestZ0 M sys commitIn chal bw P init).1 h :=
      by intros; trivial) :
    verifyBatchPinned multiArity inputMmcs friMmcs chal init sys
      (honestPinnedBatch M sys T commitIn chal prover.prove bw P init) = true := by
  have hpre : (honestPinnedBatch M sys T commitIn chal prover.prove bw P init).batch.preamble =
      honestPreamble M sys commitIn bw P := rfl
  have hpin : (honestPinnedBatch M sys T commitIn chal prover.prove bw P init).pinned =
      honestPinned M sys T commitIn chal bw P init := rfl
  have hproofs : (honestPinnedBatch M sys T commitIn chal prover.prove bw P init).batch.proofs =
      Array.ofFn (n := bw.shards.size) fun h =>
        honestShard M sys T commitIn chal prover.prove bw P init h.val := rfl
  have hsizes : (honestPreamble M sys commitIn bw P).headers.size = bw.shards.size :=
    Array.size_ofFn
  have hhdr : ∀ h (hh : h < bw.shards.size), (honestPreamble M sys commitIn bw P).headers[h]? =
      some (honestHeader M sys commitIn (bw.shardAt h) (P h)) := by
    intro h hh
    simp only [honestPreamble, Array.getElem?_ofFn, hh, dite_true]
  have hpinGet : ∀ h (hh : h < bw.shards.size), (honestPinned M sys T commitIn chal bw P init)[h]? =
      some (honestPins M sys T (bw.shardAt h) (P h)
        (M.ext.toModel (honestZ0 M sys commitIn chal bw P init).1)) := by
    intro h hh
    simp only [honestPinned, Array.getElem?_ofFn, hh, dite_true]
  have hprfGet : ∀ h (hh : h < bw.shards.size),
      (Array.ofFn (n := bw.shards.size) fun h =>
        honestShard M sys T commitIn chal prover.prove bw P init h.val)[h]? =
      some (honestShard M sys T commitIn chal prover.prove bw P init h) := by
    intro h hh
    simp only [Array.getElem?_ofFn, hh, dite_true]
  -- residuals
  have hres : ∀ h < bw.shards.size,
      M.ext.toModel (residual (honestShard M sys T commitIn chal prover.prove bw P init h)) =
        (P h).accOut (M.ext.toModel (honestLookup M sys T commitIn chal bw P init).1)
          (M.ext.toModel (honestLookup M sys T commitIn chal bw P init).2.1)
          (M.ext.toModel (claimsAccumulator (honestLookup M sys T commitIn chal bw P init).1
            (honestLookup M sys T commitIn chal bw P init).2.1 (bw.shardAt h).claims).2)
          ((activeIndices (bw.shardAt h).active).length - 1) := by
    intro h hh
    have hne : (activeIndices (bw.shardAt h).active) ≠ [] := by
      have := hw h hh
      simp only [shardWitnessOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
      exact this.1.1.2
    obtain ⟨n, hn⟩ : ∃ n, (activeIndices (bw.shardAt h).active).length = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hne)).symm⟩
    simp only [Stark.residual, honestShard, honestShardProof, shardSkeleton, Array.back?_eq_getElem?,
      List.size_toArray, List.length_map, List.length_zipIdx, hn, Nat.add_sub_cancel,
      List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem (show n < (activeIndices (bw.shardAt h).active).length by omega),
      Option.map_some, Option.getD_some, Nat.zero_add]
    exact Function.surjInv_eq M.surj _
  unfold verifyBatchPinned
  dsimp only
  rw [hpre, hpin, hproofs]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨by rw [hsizes]; exact hS, by rw [hsizes, Array.size_ofFn]⟩, ?_⟩, ⟨hmsg, ?_⟩, ?_⟩
  · -- the layout of the values at `z₀`
    simp only [pinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨by rw [honestPinned, Array.size_ofFn, hsizes], fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList] at hi
    obtain ⟨h1, h2⟩ := hi
    have hlt : i < bw.shards.size := by
      have := (Array.getElem?_eq_some_iff.mp h1).1
      rwa [hsizes] at this
    rw [hhdr i hlt, Option.some.injEq] at h1
    rw [hpinGet i hlt, Option.some.injEq] at h2
    rw [← h1, ← h2]
    simp only [shardPinsOk, honestHeader, honestPins, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, List.size_toArray, List.length_map, List.length_zipIdx, true_and]
    rintro ⟨ci, pos⟩ hp
    rw [List.mem_zipIdx_iff_getElem?] at hp
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_zipIdx, hp]
    simp [openRow, pinnedWidth]
  · -- every shard
    intro x hx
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
    have hpg : (honestPinned M sys T commitIn chal bw P init).getD h #[] =
        honestPins M sys T (bw.shardAt h) (P h)
          (M.ext.toModel (honestZ0 M sys commitIn chal bw P init).1) := by
      rw [Array.getD_eq_getD_getElem?, hpinGet h hlt, Option.getD_some]
    rw [hpg]
    exact shardOkPinned_honest M sys T multiArity inputMmcs friMmcs chal commitIn prover hinj
      hfixed hrank hT hcommit (bw.shardAt h) (P h) (hw h hlt) (hpcs h hlt) _ _ _ _ h
      (hclaims h hlt) (hP h hlt) (hgood h hlt) (hopen h hlt)
  · refine (M.ext.beq_iff _ _).mpr ?_
    rw [← Array.foldl_toList, toModel_foldl_residual, M.ext.map_zero, Array.toList_ofFn,
      List.map_ofFn, List.sum_ofFn, ← hbal, Finset.sum_range]
    congr 1
    exact Finset.sum_congr rfl fun h _ => hres h.val h.isLt

end Main

end Cryptix.CertiFRI.Exec.Stark
