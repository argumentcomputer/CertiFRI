import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookupsBatch

/-!
# Constraints and balance under stage-1 pinning: the round events of the verifier

For the pinned batch verifier (`Cryptix/CertiFRI/Stark/Pinned.lean`, `verifyBatchPinned`), this file
proves the deterministic core of soundness in the Johnson regime, for any number of circuits and
shards: if the verifier accepts and none of the bad events of its rounds happened, then there is
one tuple per pair (shard, active circuit), each in its circuit's Johnson ball, satisfying every
constraint of its circuit, whose stage-1 columns take the pinned values at `z₀`, and whose lookup
messages over the whole batch are balanced.

The bad events are those of the rounds of the pinned transcript, each with a proved bound on the
fraction of challenges that cause it:

* `z₀`, `β`, `γ`: the pinned lookup state `PinnedDoomed` (`Exec/Stark/JohnsonPinning.lean`:
  `fractionLE_pinnedDoomed_zero`, `_one_bounds`, `_two_bounds`, with errors
  `B.shards * circuits * C(L, 2) * 2 ^ maxLogDegree / |K|`, `2 * itemBound / |K|` and
  `2 * itemBound * lenBound / |K|`, no factor `L` on the lookup challenges);
* `α`, `ζ` of each shard: the constraint events restricted to the tuples that take the pinned
  values at `z₀` (`ConstraintFailJW`, `AlphaFailJW`, `ZetaFailJW` with `PinOk`:
  `fractionLE_alphaFailJW`, `fractionLE_zetaFailJW`, `fractionLE_offCosets`, with the errors of
  the unpinned Johnson theorem, factor `L`). The values pinned at `z₀` are fixed before `β`,
  so before `α`;
* the opening proof of each shard: the pinned opening claims do not fail
  (`PinnedClaimsFail`), which is what a sound PCS gives for an accepted opening proof.

The composition of these round bounds into a probability over the sponge oracle, for the binary
arity, is in `Exec/Stark/SoundnessPinnedSponge.lean`, through the state function of
`Exec/Stark/StatePinned.lean`.

## Contents

* `PinnedClaimsFail`: the pinned opening claims of a shard fail.
* `not_constraintFailJPinned`: for one shard, the round events and the pinned link
  (`claimsFail_of_zetaFailJPinned`) give, for every active circuit, a Johnson-ball tuple that takes
  the pinned values at `z₀` and satisfies every constraint.
* `exists_balanced_of_pinnedChecks`: the batch glue, through `balanced_of_pinned_johnson`.
* `exists_balanced_of_verifyBatchPinned`: **the statement for the executable pinned batch
  verifier, binary or variable arity**.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## One shard -/

section Shard

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (com : Compiled.Committed K D)

/-- **The pinned opening claims of a shard fail** under the committed rows `com`, at the
out-of-domain point `ζ` and the pinning point `z0` with the shard's pinned values `pins`. -/
def PinnedClaimsFail [Inhabited D] {IP CP : Type} (proof : Proof F EF D IP CP) (ζ z0 : EF)
    (pins : Array (Array EF)) : Prop :=
  ∃ htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F),
    PcsRbr.ClaimsFail
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
            (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
            (claimValues (openingClaimsPinned sys proof ζ z0 pins))))
        com)

variable {M sys θ com}

/-- **One shard under pinning.** Let a proof pass the shape check and the executable constraint
checks for `β, γ, acc0, α, ζ`, with `ζ` usable, `z0` accepted by `pinningPointOk`, pinned values
of the layout of its bitmap, a first domain in the field and no column shorter than the final
height. If the `α` round and the `ζ` round of the pinned constraint events did not go wrong and
the pinned opening claims do not fail, then every active circuit has a tuple of its Johnson ball
that takes the pinned values at `z0` and satisfies every constraint. -/
theorem not_constraintFailJPinned [Inhabited D] {IP CP : Type} (hfixed : sys.FixedOk)
    (proof : Proof F EF D IP CP) (hshape : shapeOk sys proof = true) (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) (β γ acc0 α ζ z0 : EF)
    (hcheck : constraintsOk sys proof β γ acc0 α ζ = true) (hzeta : zetaOk proof ζ = true)
    (hz0 : pinningPointOk sys.fri.logBlowup proof z0 = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShapePinned sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hα : ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com
        proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) →
      AlphaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com
        proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α))
    (hζ : AlphaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com
        proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α) →
      ZetaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com
        proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α)
        (M.ext.toModel ζ) ∧
      OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hpcs : ¬ PinnedClaimsFail M sys θ com proof ζ z0 pins) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com
        proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) := fun hC => by
  obtain ⟨hZ, hoff⟩ := hζ (hα hC)
  exact hpcs ⟨htwo, claimsFail_of_zetaFailJPinned hfixed proof hshape pins hpins β γ acc0 α ζ z0
    hcheck hzeta hz0 htwo hfinal hθρ hθ1 hoff hZ⟩

end Shard

/-! ## The batch -/

section Batch

variable [Inhabited D]

/-- The pinned values of a batch in the model, indexed as `SelPinned` reads them: shard, pair
`(ci, pos)`, coordinate. -/
noncomputable def batchPinVals (M : StarkModel F EF K) (pinned : Array (Array (Array EF)))
    (h : ℕ) (p : ℕ × ℕ) (i : ℕ) : K :=
  pinVals M (pinned.getD h #[]) p.2 i

/-- `exists_balanced_of_pinnedChecks`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem exists_balanced_of_pinnedChecksWith {qlog : Circuit F → ℕ}
    {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    (h2 : (2 : K) ≠ 0) (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    {com : Compiled.Committed K D} {IP CP : Type} {pre : BatchPreamble F D}
    {proofs : Array (Proof F EF D IP CP)} (pinned : Array (Array (Array EF)))
    (hsz : pre.headers.size = proofs.size) {z0 β γ : EF}
    (hshard : ∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D IP CP),
      pre.headers[i]? = some hdr → proofs[i]? = some proof →
      Stark.shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
        (claimsAccumulator β γ hdr.claims).1 = true ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pinned.getD i #[])))
          θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel))
    (hd : PinnedDoomed M sys com θ pre (batchPinVals M pinned)
      [M.ext.toModel z0, M.ext.toModel β, M.ext.toModel γ])
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hzero : (proofs.foldl (fun total proof => total + Stark.residual proof)
      (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true) :
    ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs pre,
        InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
            (quotOf proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
          ¬ CircCFail M sys q.2.1.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
            (lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M q.2.1.claims))
            (accsOf M proofs q.1) q.2.2
            (colsOfTuple (sys.circuits.getD q.2.2.1 default)
              (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
        SelPinned sys pre (M.ext.toModel z0) (batchPinVals M pinned)
          (fun h p => projTuple1 _ (w h p)) ∧
        Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) := by
  set β' := M.ext.toModel β
  set γ' := M.ext.toModel γ
  set z' := M.ext.toModel z0
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, proofs[i]? = some proof :=
    fun i hdr hh => ⟨proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hacc0 : ∀ hdr : ShardHeader F D, (claimsAccumulator β γ hdr.claims).1 = true →
      M.ext.toModel (claimsAccumulator β γ hdr.claims).2 =
        lookupSum β' γ' (claimItems M hdr.claims) := by
    intro hdr hcl
    have hcm := (messagesAccumulator_model M β γ (hdr.claims.toList.map fun claim => (claim, 1))
      hcl).2
    rw [List.map_map] at hcm
    refine hcm.trans (congrArg _ (List.map_congr_left fun c _ => ?_))
    simp [M.base.map_one]
  -- Every pair has a tuple of its Johnson ball, pinned at `z0`, satisfying its constraints.
  have hex : ∀ q ∈ shardPairs pre, ∃ v : Fin (w12 (sys.circuits.getD q.2.2.1 default)) → K[X],
      (InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
          (quotOf proofs q.1) θ q.2.2 v ∧
        ¬ CircCFail M sys q.2.1.logDegrees β' γ' (lookupSum β' γ' (claimItems M q.2.1.claims))
          (accsOf M proofs q.1) q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default)
            (qwOf M (sys.circuits.getD q.2.2.1 default)) v)) ∧
        PinOk sys z' (pinVals M (pinned.getD q.1 #[])) q.2.2 (tupleAt v) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, hstage1, hlogs, hcl, -, hfail⟩ := hshard _ _ _ hh hproof
    have hs2 : stage2Of proofs q.1 = proof.stage2Commit := by simp [stage2Of, hproof]
    have hqu : quotOf proofs q.1 = proof.quotientCommit := by simp [quotOf, hproof]
    have hac : accsOf M proofs q.1 = proof.intermediateAccumulators.map M.ext.toModel := by
      simp [accsOf, hproof]
    rw [hs2, hqu, hac, hactive, hstage1, hlogs, ← hacc0 _ hcl]
    rw [hactive] at hp
    by_contra hno
    refine hfail ⟨q.2.2, hp, fun v hv hpin => ?_⟩
    by_contra hv'
    exact hno ⟨v, ⟨hv, hv'⟩, hpin⟩
  classical
  let w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] := fun h p =>
    (pre.headers[h]?).elim 0 fun hdr =>
      if hq : (h, hdr, p) ∈ shardPairs pre then Classical.choose (hex _ hq) else 0
  have hw : ∀ q ∈ shardPairs pre,
      (InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
          (quotOf proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
        ¬ CircCFail M sys q.2.1.logDegrees β' γ' (lookupSum β' γ' (claimItems M q.2.1.claims))
          (accsOf M proofs q.1) q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default)
            (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
        PinOk sys z' (pinVals M (pinned.getD q.1 #[])) q.2.2 (tupleAt (w q.1 q.2.2)) := by
    rintro ⟨h, hdr, p⟩ hq
    have hh : pre.headers[h]? = some hdr := (mem_shardPairs_iff.mp hq).1
    have hwq : w h p = Classical.choose (hex _ hq) := by
      simp only [w, hh, Option.elim, dite_eq_left hq]
    rw [hwq]
    exact Classical.choose_spec (hex _ hq)
  have hpin : SelPinned sys pre z' (batchPinVals M pinned) (fun h p => projTuple1 _ (w h p)) := by
    intro q hq i
    have h := (hw q hq).2 i.val i.isLt
    have hlt : i.val < w12 (sys.circuits.getD q.2.2.1 default) :=
      lt_of_lt_of_le i.isLt (w1_le_w12 _)
    simp only [tupleAt, hlt, dite_true] at h
    exact h
  refine ⟨w, fun q hq => (hw q hq).1, hpin, ?_⟩
  -- The verifier's final check, in the model.
  have hm := (messagesAccumulator_model M β γ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hz := ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
  rw [← Array.foldl_toList, toModel_foldl_residual, hm] at hz
  have hres : (pre.headers.toList.zipIdx.map fun e =>
      (accsOf M proofs e.2).back?.getD (lookupSum β' γ' (claimItems M e.1.claims))) =
      proofs.toList.map fun proof => M.ext.toModel (Stark.residual proof) := by
    refine List.ext_getElem (by simp [hsz]) fun i h1 h2 => ?_
    have hi : i < pre.headers.size := by simpa using h1
    have hip : i < proofs.size := by simpa using h2
    obtain ⟨hshape, -⟩ := hshard i pre.headers[i] proofs[i] (Array.getElem?_eq_getElem hi)
      (Array.getElem?_eq_getElem hip)
    obtain ⟨-, hpos, hsize⟩ := sizes_of_shapeOkWith (qlog := qlog) hshape
    simp only [List.getElem_map, List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add]
    rw [toModel_residual (M := M) (by omega) (lookupSum β' γ' (claimItems M pre.headers[i].claims))]
    simp [accsOf, Array.getElem?_eq_getElem hip]
  refine balanced_of_pinned_johnson h2 w (stage2Of proofs) (quotOf proofs) (accsOf M proofs)
    (fun q hq => (hw q hq).1.1) (fun q hq => (hw q hq).1.2) (fun q hq => ?_) (fun q hq => ?_)
    (fun e he => ?_) hpin hd (by rw [hres]; exact hz)
  · obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨hshape, hactive, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    exact hplain _ (getD_mem_circuitsJ (sizes_of_shapeOkWith (qlog := qlog) hshape).1.le hp)
  · obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs, -, htwo, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact le_trans (Nat.le_add_right _ _)
      ((height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo)
  · have hh : pre.headers[e.2]? = some e.1 := by
      rw [← Array.getElem?_toList]; exact List.mem_zipIdx_iff_getElem?.mp he
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨hshape, hactive, -⟩ := hshard _ _ _ hh hproof
    rw [hactive, ← (sizes_of_shapeOkWith (qlog := qlog) hshape).2.2]
    simp [accsOf, hproof]

/-- **One witness for constraints, pinning and balance, from the checks of a pinned batch.**
Take a system whose circuits have plain lookups, characteristic not two, and a batch whose every
proof passes the shape check, agrees with its header, has trace domains in the field and passes the
check of its public claims, and whose every active circuit has a tuple of its Johnson ball that
takes the shard's pinned values at `z0` and satisfies every constraint (`¬ ConstraintFailJW` with
`PinOk`). If the pinned lookup state survived `z0`, `β`, `γ` and the verifier's checks on the
batch messages and the residuals pass, then there is one tuple per pair, in its Johnson ball,
satisfying every constraint of its circuit and taking the pinned values at `z0`, such that the
messages of the whole batch read off these tuples are balanced. -/
theorem exists_balanced_of_pinnedChecks {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    (h2 : (2 : K) ≠ 0) (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    {com : Compiled.Committed K D} {IP CP : Type} {pre : BatchPreamble F D}
    {proofs : Array (Proof F EF D IP CP)} (pinned : Array (Array (Array EF)))
    (hsz : pre.headers.size = proofs.size) {z0 β γ : EF}
    (hshard : ∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D IP CP),
      pre.headers[i]? = some hdr → proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
        (claimsAccumulator β γ hdr.claims).1 = true ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pinned.getD i #[])))
          θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel))
    (hd : PinnedDoomed M sys com θ pre (batchPinVals M pinned)
      [M.ext.toModel z0, M.ext.toModel β, M.ext.toModel γ])
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hzero : (proofs.foldl (fun total proof => total + Stark.residual proof)
      (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true) :
    ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs pre,
        InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
            (quotOf proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
          ¬ CircCFail M sys q.2.1.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
            (lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M q.2.1.claims))
            (accsOf M proofs q.1) q.2.2
            (colsOfTuple (sys.circuits.getD q.2.2.1 default)
              (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
        SelPinned sys pre (M.ext.toModel z0) (batchPinVals M pinned)
          (fun h p => projTuple1 _ (w h p)) ∧
        Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) :=
  exists_balanced_of_pinnedChecksWith (qlog := Stark.quotientLog) (h2 := h2) (hplain := hplain)
    (pinned := pinned) (hsz := hsz) (hshard := hshard) (hd := hd) (hmsgs := hmsgs) (hzero := hzero)
    ..

end Batch

/-! ## The executable pinned batch verifier -/

section Verifier

variable [Inhabited D]

omit [TwoAdicOps F] [Field K] [DecidableEq K] in
/-- An accepted opening proof, of either arity, has a first domain in the field and no column
shorter than the final height: the shape checks of `Fri.verifyFromTensor` and of its
variable-arity counterpart. -/
theorem two_final_of_verifyClaims [TwoAdicOps F] {σ : Type} (multiArity : Bool)
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (s : σ)
    (params : FriParams) (claims : Array (CommitmentOpening EF D))
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (h : (if multiArity then
        verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s params claims proof
      else verifyClaimsFromTensor inputMmcs friMmcs chal s params claims proof) = true) :
    logMaxHeight params.logBlowup (claimShape claims) ≤ TwoAdicOps.twoAdicity (F := F) ∧
      ∀ m ∈ (claimShape claims).flatten,
        params.logFinalHeight ≤ m.logDegree + params.logBlowup := by
  cases multiArity
  · simp only [Bool.false_eq_true, ↓reduceIte, verifyClaimsFromTensor, verifyFromTensor,
      Bool.and_eq_true] at h
    have hs := h.2.1
    simp only [Fri.shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    exact ⟨hs.1.1.1.1.1.1.1.1.1.1.2, fun m hm => (hs.1.1.1.1.1.1.1.1.1.1.1.2 m hm).2⟩
  · simp only [↓reduceIte, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
      verifyFromTensorWithSchedule, Bool.and_eq_true] at h
    have hs := h.2.1
    simp only [shapeOkMultiArity, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.2, fun m hm => (hs.1.1.1.1.1.1.1.1.1.1.1.1.2 m hm).2⟩

variable [DecidableEq D]

/-- **Constraints, pinning and lookup balance in the Johnson regime for the executable pinned
batch verifier, given the round events** (binary arity if `multiArity` is false, variable arity
otherwise; any challenger). Let the system's circuits have plain lookups, the characteristic be
not two, `FixedOk` hold and `2 ^ (-logBlowup) < θ ≤ 1`. Suppose `verifyBatchPinned` accepts `pb`,
with `z0`, `β`, `γ` the challenges it draws (`hz0`, `hlc`), and

* the pinned lookup state survived `z0`, `β`, `γ` (`PinnedDoomed`, with the pinned values the
  verifier absorbed);
* for every shard, with `α`, `ζ` the challenges of its fork: if every pinned Johnson-ball tuple of
  some circuit failed a constraint, then for `α` every such tuple of some circuit has a non-zero
  folded constraint; if so, then for `ζ` every such tuple (with quotient) of some circuit fails the
  check at `ζ`, and `ζ` is off the cosets of the shard; and the pinned opening claims of the
  shard do not fail.

Then there is one tuple per pair (shard, active circuit), each in its circuit's Johnson ball under
the committed rows `com`, satisfying every constraint of its circuit, whose stage-1 projection
takes at `z0` the values the verifier absorbed before `β` (`SelPinned`), such that the lookup
messages of the whole batch (public claims, messages read off these tuples, batch messages) are
balanced. -/
theorem exists_balanced_of_verifyBatchPinned {σ : Type} {M : StarkModel F EF K}
    {sys : System F D} {θ : ℝ}
    (h2 : (2 : K) ≠ 0) (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {com : Compiled.Committed K D} (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (hacc : verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb = true)
    {z0 β γ : EF} {s₁ s : σ}
    (hz0 : chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble)) =
      (z0, s₁))
    (hlc : lookupChallenges chal (chal.observeAll s₁ (pinnedMessage pb.pinned)) = (β, γ, s))
    (hd : PinnedDoomed M sys com θ pb.batch.preamble (batchPinVals M pb.pinned)
      [M.ext.toModel z0, M.ext.toModel β, M.ext.toModel γ])
    (hrounds : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof),
      pb.batch.preamble.headers[i]? = some hdr → pb.batch.proofs[i]? = some proof →
      (ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pb.pinned.getD i #[])))
          θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) →
        AlphaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pb.pinned.getD i #[])))
          θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat i)) proof).alpha)) ∧
      (AlphaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pb.pinned.getD i #[])))
          θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat i)) proof).alpha) →
        ZetaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pb.pinned.getD i #[])))
          θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat i)) proof).alpha)
          (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat i)) proof).zeta) ∧
        OffCosets M sys proof.active proof.logDegrees
          (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat i)) proof).zeta)) ∧
      ¬ PinnedClaimsFail M sys θ com proof
        (mainChallenges chal (chal.observe s (observeNat i)) proof).zeta z0
        (pb.pinned.getD i #[])) :
    ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs pb.batch.preamble,
        InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit
            (stage2Of pb.batch.proofs q.1) (quotOf pb.batch.proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
          ¬ CircCFail M sys q.2.1.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
            (lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M q.2.1.claims))
            (accsOf M pb.batch.proofs q.1) q.2.2
            (colsOfTuple (sys.circuits.getD q.2.2.1 default)
              (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
        SelPinned sys pb.batch.preamble (M.ext.toModel z0) (batchPinVals M pb.pinned)
          (fun h p => projTuple1 _ (w h p)) ∧
        Balanced (batchItemsJ M sys pb.batch.preamble fun h p => projTuple1 _ (w h p)) := by
  have hacc' := hacc
  simp only [verifyBatchPinned, hz0, hlc, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hacc'
  obtain ⟨⟨⟨-, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pb.batch.preamble.headers.size = pb.batch.proofs.size := beq_iff_eq.mp hszb
  simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hpinsOk
  obtain ⟨hpsz, hpall⟩ := hpinsOk
  refine exists_balanced_of_pinnedChecks (θ := θ) h2 hplain pb.pinned hsz
    (fun i hdr proof hhdr hproof => ?_) hd hmsgs hzero
  -- The checks of shard `i`.
  have hmem : ((hdr, proof), i) ∈
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have hsh := hall _ hmem
  simp only [shardOkPinned, checkAfterChallengesPinned, Bool.and_eq_true, beq_iff_eq] at hsh
  obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, ⟨⟨⟨⟨hzeta, hpp⟩, -⟩, hver⟩, hcheck⟩⟩ := hsh
  -- The pinned values of shard `i` have the layout of its bitmap.
  have hpins : shardPinsOk sys proof.active (pb.pinned.getD i #[]) = true := by
    have hi : i < pb.batch.preamble.headers.size := (Array.getElem?_eq_some_iff.mp hhdr).1
    have hpi : pb.pinned[i]? = some (pb.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    have hz : (hdr, pb.pinned.getD i #[]) ∈
        pb.batch.preamble.headers.toList.zip pb.pinned.toList := by
      refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
      rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
      exact ⟨hhdr, hpi⟩
    rw [← hactive]
    exact hpall _ hz
  -- The shape of the pinned claims, from the opening proof's shape check.
  obtain ⟨htwoC, hfinalC⟩ := two_final_of_verifyClaims multiArity inputMmcs friMmcs chal _ sys.fri
    _ _ hver
  rw [claimShape_openingClaimsPinned sys proof hshape hfixed _ _ _ hpins,
    ← M.degree_eq] at htwoC hfinalC
  have htwoS : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) := by
    rw [← logMaxHeight_starkShapePinned]; exact htwoC
  obtain ⟨hα, hζ, hpcs⟩ := hrounds i hdr proof hhdr hproof
  exact ⟨hshape, hactive, hstage1, hlogs, hcl, htwoS,
    not_constraintFailJPinned hfixed proof hshape _ hpins β γ _ _ _ z0 hcheck hzeta hpp htwoC
      hfinalC hθρ hθ1 hα hζ hpcs⟩

end Verifier

end Cryptix.CertiFRI.Exec.Stark
