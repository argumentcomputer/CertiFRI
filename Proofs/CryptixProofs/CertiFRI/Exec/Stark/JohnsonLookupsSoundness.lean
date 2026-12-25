import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookups

/-!
# Constraints and lookup balance in the Johnson regime, with one witness

For a system with one circuit and a batch of one shard, verified by the pruned
tensor STARK verifier (`Stark.verifyBatchTensorMultiArity` or
`Stark.verifyBatchTensor`, with `prunedMmcs`) against an incremental sponge
(`c = 3 / 2`): the probability that the verifier accepts an attempt within the
size bounds for which no tuple `w` of the Johnson ball of the circuit both
satisfies every constraint and has balanced lookup messages is at most
`N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above every round error
`roundErrJB`.

The event names one witness for both properties
(`BatchViolatesBalancedTensorPrunedSpongeJ`): stating separately that some tuple
satisfies the constraints and that some tuple is balanced would let different
tuples witness each.

## Contents

* `not_lookupFailJ_of_shardTranscript`: if the logical transcript of a shard is
  in a state that implies the lookup rounds (`ShardTranscript`), neither lookup
  event happened at its first two challenges, for the stage-1 ball under the
  committed rows of the log.
* `exists_balanced_of_batchChecks`: the deterministic glue. From the
  constraint half of the Johnson state, the two lookup events and the
  verifier's sum checks of a batch of one proof for one circuit, one tuple of
  the Johnson ball satisfies every constraint and has balanced messages
  (`balanced_of_johnson`).
* `verifyBatchTensorMultiArityPrunedSpongeJBL_good`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL`: the deterministic
  statement and the probability bound for the multi-arity verifier, through
  `verifyBatchTensorMultiArityPrunedSpongeJ_good` at the state function
  `sdoomedTensorMultiJBL`.
* `verifyBatchTensorPrunedSpongeJBL_good`,
  `soundness_verifyBatchTensorPrunedSpongeJBL`: the same for the binary-arity
  verifier and `sdoomedTensorJBL`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## From a good log and an accepted batch to one witness -/

section Glue

omit [Field K] [DecidableEq K] [FieldOps F] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- For one lookup sum, the sum leaving the last circuit is the one leaving the
first. -/
theorem toModel_back_getD_of_size_one {K' : Type} [Field K'] (r : Refines EF K')
    {arr : Array EF} (h : arr.size = 1) :
    r.toModel (arr.back?.getD 0) = accOut (arr.map r.toModel) 0 := by
  rcases arr with ⟨_ | ⟨x, _ | ⟨y, l⟩⟩⟩
  · simp at h
  · simp [accOut]
  · simp at h

omit [Inhabited D] in
/-- **The lookup rounds at the transcript of a shard.** If the logical transcript
of a shard is in a state `P` that implies the lookup rounds, the first message
decodes to a preamble within the bounds whose first header is `hdr`, and the
commitments to the main traces of `hdr` and to the fixed traces are digests of
the first message, then neither lookup event happened at the first two
challenges for the stage-1 ball of the first active circuit of `hdr`, under the
committed rows of the log. -/
theorem not_lookupFailJ_of_shardTranscript {M : StarkModel F EF K} {sys : System F D}
    {V : Variant F EF D} {θ : ℝ} {B : Bounds}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → LookupDoomedJ M sys V θ B msgs chals)
    {m0 : RawMsg F EF D} {l : Log (STAnsSponge F EF D K fslots slots width)} {β γ : K}
    (ht : ShardTranscript P m0 l β γ) {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre)
    (hpre : PreOk sys B pre) {hdr : ShardHeader F D} (h0 : pre.headers[0]? = some hdr)
    {p : ℕ × ℕ} (hp : (activeIndices hdr.active).zipIdx[0]? = some p)
    (htwo : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hdig : hdr.stage1Commit ∈ digestsIn m0)
    (hfix : ∀ root, sys.preprocessedCommit = some root → root ∈ digestsIn m0) :
    ¬ LookupBetaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p β ∧
      ¬ LookupGammaFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr p β γ := by
  obtain ⟨msgs, chals, hPm, hlen, hraw, hcom, hb, hg⟩ := ht
  obtain ⟨h1, h2⟩ := hP msgs chals hPm pre (by rw [hraw]; exact hdec) hpre hdr h0 p hp htwo
  have e1 : M.baseRows (comAt msgs 0) hdr.stage1Commit =
      M.baseRows (spongeCommittedRow l) hdr.stage1Commit :=
    baseRows_congr M (by rw [hcom]; exact ite_eq_left hdig)
  have e3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comAt msgs 0) root = M.baseRows (spongeCommittedRow l) root :=
    fun root hroot => baseRows_congr M (by rw [hcom]; exact ite_eq_left (hfix root hroot))
  rw [hb] at h1
  rw [hb, hg] at h2
  exact ⟨fun h => h1 (by omega) ((lookupBetaFailJ_congr e1 e3).mpr h),
    fun h => h2 (by omega) ((lookupGammaFailJ_congr e1 e3).mpr h)⟩

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **One witness from the checks of a batch of one proof.** Take a system of one
circuit with plain lookups, characteristic not two, and a batch of one proof
`proof` with header `hdr` that passes the shape check, agrees with its header
and has trace domains in the field. Suppose no constraint fails for every tuple
of the Johnson ball under `com`, neither lookup event happened at `β` and `γ`,
and the verifier's checks on the public claims, the batch messages and the
residuals pass. Then one tuple of the Johnson ball satisfies every constraint of
the circuit and has balanced lookup messages. -/
theorem exists_balanced_of_batchChecks {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    (h2 : (2 : K) ≠ 0) (hone : sys.circuits.size = 1)
    (hplain : (sys.circuits.getD 0 default).LookupsPlain) {com : Compiled.Committed K D}
    {InputProof CommitProof : Type} {pre : BatchPreamble F D}
    {proofs : Array (Proof F EF D InputProof CommitProof)} {hdr : ShardHeader F D}
    {proof : Proof F EF D InputProof CommitProof} (hproof : proofs[0]? = some proof)
    (hsize : proofs.size ≤ 1) (hshape : Stark.shapeOk sys proof = true)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
      ≤ TwoAdicOps.twoAdicity (F := F))
    {β γ : EF}
    (hfail : ¬ ConstraintFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hβ : ¬ LookupBetaFailJ M sys θ com pre hdr (0, 0) (M.ext.toModel β))
    (hγ : ¬ LookupGammaFailJ M sys θ com pre hdr (0, 0) (M.ext.toModel β) (M.ext.toModel γ))
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hzero : (proofs.foldl (fun total proof => total + Stark.residual proof)
      (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true) :
    ∃ w : Fin (w12 (sys.circuits.getD 0 default)) → K[X],
      InBall M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit θ (0, 0) w ∧
        ¬ CircCFail M sys proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) (0, 0)
          (colsOfTuple (sys.circuits.getD 0 default) (qwOf M (sys.circuits.getD 0 default)) w) ∧
        Balanced (itemsJ M sys pre hdr (0, 0) (projTuple1 (sys.circuits.getD 0 default) w)) := by
  have hact : activeIndices proof.active = [0] := activeIndices_eq_of_shapeOk hone hshape
  have htwo0 : hdr.logDegrees.getD 0 0 ≤ TwoAdicOps.twoAdicity (F := F) := by
    rw [hlogs]
    have hmem : ((0 : ℕ), (0 : ℕ)) ∈ (activeIndices proof.active).zipIdx := by
      rw [hact]; exact List.mem_singleton_self _
    exact le_trans (Nat.le_add_right _ _)
      ((height_le_logMaxHeight_of_mem (d := M.extData.d) hmem).trans htwo)
  -- The lookup sum entering the circuit is that of the public claims.
  have hacc0 : M.ext.toModel (claimsAccumulator β γ hdr.claims).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M hdr.claims) := by
    have hcm := (messagesAccumulator_model M β γ (hdr.claims.toList.map fun claim => (claim, 1))
      hclaims).2
    rw [List.map_map] at hcm
    refine hcm.trans (congrArg _ (List.map_congr_left fun c _ => ?_))
    simp [M.base.map_one]
  -- The lookup sum leaving the circuit cancels that of the batch messages.
  have hm := (messagesAccumulator_model M β γ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hlist : proofs.toList = [proof] := by
    have hsz1 : proofs.toList.length = 1 := by
      have := (Array.getElem?_eq_some_iff.mp hproof).1
      rw [Array.length_toList]
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsz1
    have hp0 : proofs.toList[0]? = some proof := by rw [Array.getElem?_toList]; exact hproof
    rw [hx] at hp0 ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0
    rw [hp0]
  rw [← Array.foldl_toList, hlist] at hzero
  simp only [List.foldl] at hzero
  have hz := ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
  rw [M.ext.map_add, hm, Stark.residual,
    toModel_back_getD_of_size_one M.ext (by rw [(sizes_of_shapeOk hshape).2.2, hact]; rfl)] at hz
  have hbal := balanced_of_johnson h2 (hdr := hdr) (pre := pre)
    (by rw [hactive]; exact hact) hplain htwo0
    (by rw [hactive, hstage1, hlogs]; exact hfail) hβ hγ hacc0 hz
  rw [hactive, hstage1, hlogs] at hbal
  exact hbal

end Glue

/-! ## One witness for constraints and balance, multi-arity -/

section JohnsonLookupMultiSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

/-- **The joint violation event (pruned batch).** Some shard of the batch has an
active circuit `p` for which no tuple `w` of its Johnson ball under the
committed rows of the log both satisfies every constraint of the circuit and
has balanced lookup messages. The messages of `w` are those of its `pre` and
`main` columns, with the public claims of the shard and the messages of the
batch (`itemsJ`). -/
def BatchViolatesBalancedTensorPrunedSpongeJ (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Prop :=
  ∃ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    a.preamble.headers[i]? = some hdr ∧ a.proofs[i]? = some proof ∧
    ∃ p ∈ (activeIndices proof.active).zipIdx,
      ¬ ∃ w : Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
        InBall M sys (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
            proof.stage1Commit proof.stage2Commit proof.quotientCommit θ p w ∧
          ¬ CircCFail M sys proof.logDegrees
            (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
            (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
            (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
              (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
            (proof.intermediateAccumulators.map M.ext.toModel) p
            (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w) ∧
          Balanced (itemsJ M sys a.preamble hdr p (projTuple1 (sys.circuits.getD p.1 default) w))


/-- **One witness for constraints and balance, deterministic (pruned
multi-arity batch).** For a system of one circuit with plain lookups, bounds of
one shard and characteristic not two: in a good log for the Johnson state
function with the lookup rounds, an accepted batch within the bounds has, for
its circuit, a tuple of the Johnson ball that satisfies every constraint and
has balanced lookup messages. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJBL_good
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hshards : B.shards = 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJBL M sys (batchVariant sys B N) θ B hcap) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f a := by
  rintro ⟨i, hdr, proof, hhdr, hproof, p, hp, hno⟩
  have hacc' := hacc
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  obtain rfl : i = 0 := by omega
  obtain ⟨hfail, htwo, ht⟩ := verifyBatchTensorMultiArityPrunedSpongeJ_good s₀ M sys hcap θ B
    hfixed hheightOk hN hcast hlb hθρ hθ1 (fun _ _ h => h.2) (sdoomedTensorMultiJBL_nil hcap)
    hgood hf a hout hacc hcov hhdr hproof
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hact : activeIndices proof.active = [0] := activeIndices_eq_of_shapeOk hone hshape
  obtain rfl : p = (0, 0) := by
    rw [hact] at hp
    simpa using hp
  have hpmem : ((0 : ℕ), (0 : ℕ)) ∈ (activeIndices proof.active).zipIdx := by
    rw [hact]; exact List.mem_singleton_self _
  obtain ⟨hβl, hγl⟩ := not_lookupFailJ_of_shardTranscript (fun _ _ h => h.1) ht
    (batchVariant_dec0 (EF := EF) M.base hN hcast hpre) hpre hhdr (by rw [hactive, hact]; rfl)
    (by rw [hlogs]; exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hpmem).trans htwo)
    (by
      rw [hdigs]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hhdr), rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
  -- The verifier's sum checks.
  simp only [batchTensorMultiArityPrunedSpongeAccepts, batchTensorMultiArityPrunedAccepts,
    Stark.verifyBatchTensorMultiArity, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨-, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
  have hcl : (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true := by
    have hmem : ((hdr, proof), 0) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem
    simp only [Stark.shardOkTensorMultiArity, Bool.and_eq_true] at h
    exact h.2.1
  exact hno (exists_balanced_of_batchChecks h2 hone hplain hproof
    (by have := hcov.shards; omega) hshape hactive hstage1 hlogs htwo hfail hβl hγl hcl hmsgs
    hzero)

/-- **Constraints and lookup balance with one witness, in the Johnson regime:
incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensorMultiArity` for one circuit and one shard** (beyond the
unique-decoding radius, `2 ^ (-lb) < θ ^ 2`), under any multi-arity tensor-PCS
`RbrSound` bound `εpcs`. The probability that the verifier accepts an attempt
within the bounds for which no tuple of the Johnson ball of the circuit both
satisfies every constraint and has balanced lookup messages is at most
`N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above every round error
`roundErrJB` and `N` the number of queries. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL [Fintype K] [Fintype D]
    [Nonempty D] (hone : sys.circuits.size = 1)
    (hplain : (sys.circuits.getD 0 default).LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hshards : B.shards = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJB M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJBL_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ hcap (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorMultiArityPrunedSpongeJBL_good s₀ M sys hcap θ B hone hplain h2 hshards
    hfixed hheightOk hN hcast hlb hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

end JohnsonLookupMultiSponge

/-! ## One witness for constraints and balance, binary arity -/

section JohnsonLookupSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **One witness for constraints and balance, deterministic (pruned
binary-arity batch).** For a system of one circuit with plain lookups, bounds of
one shard and characteristic not two: in a good log for the Johnson state
function with the lookup rounds, an accepted batch within the bounds has, for
its circuit, a tuple of the Johnson ball that satisfies every constraint and
has balanced lookup messages. -/
theorem verifyBatchTensorPrunedSpongeJBL_good
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hshards : B.shards = 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJBL M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f a := by
  rintro ⟨i, hdr, proof, hhdr, hproof, p, hp, hno⟩
  have hacc' := hacc
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  obtain rfl : i = 0 := by omega
  obtain ⟨hfail, htwo, ht⟩ := verifyBatchTensorPrunedSpongeJ_good s₀ M sys θ B
    hfixed hheightOk hN hcast hlb hθρ hθ1 (fun _ _ h => h.2) sdoomedTensorJBL_nil
    hgood hf a hout hacc hcov hhdr hproof
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hact : activeIndices proof.active = [0] := activeIndices_eq_of_shapeOk hone hshape
  obtain rfl : p = (0, 0) := by
    rw [hact] at hp
    simpa using hp
  have hpmem : ((0 : ℕ), (0 : ℕ)) ∈ (activeIndices proof.active).zipIdx := by
    rw [hact]; exact List.mem_singleton_self _
  obtain ⟨hβl, hγl⟩ := not_lookupFailJ_of_shardTranscript (fun _ _ h => h.1) ht
    (batchVariant_dec0 (EF := EF) M.base hN hcast hpre) hpre hhdr (by rw [hactive, hact]; rfl)
    (by rw [hlogs]; exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hpmem).trans htwo)
    (by
      rw [hdigs]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hhdr), rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
  -- The verifier's sum checks.
  simp only [batchTensorPrunedSpongeAccepts, batchTensorPrunedAccepts,
    Stark.verifyBatchTensor, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨-, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
  have hcl : (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true := by
    have hmem : ((hdr, proof), 0) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem
    simp only [Stark.shardOkTensor, Bool.and_eq_true] at h
    exact h.2.1
  exact hno (exists_balanced_of_batchChecks h2 hone hplain hproof
    (by have := hcov.shards; omega) hshape hactive hstage1 hlogs htwo hfail hβl hγl hcl hmsgs
    hzero)

/-- **Constraints and lookup balance with one witness, in the Johnson regime:
incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensor` for one circuit and one shard** (beyond the
unique-decoding radius, `2 ^ (-lb) < θ ^ 2`), under any tensor-PCS
`RbrSound` bound `εpcs`. The probability that the verifier accepts an attempt
within the bounds for which no tuple of the Johnson ball of the circuit both
satisfies every constraint and has balanced lookup messages is at most
`N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above every round error
`roundErrJB` and `N` the number of queries. -/
theorem soundness_verifyBatchTensorPrunedSpongeJBL [Fintype K] [Fintype D]
    [Nonempty D] (hone : sys.circuits.size = 1)
    (hplain : (sys.circuits.getD 0 default).LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hshards : B.shards = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJB M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesBalancedTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJBL_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorPrunedSpongeJBL_good s₀ M sys θ B hone hplain h2 hshards
    hfixed hheightOk hN hcast hlb hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

end JohnsonLookupSponge

end Cryptix.CertiFRI.Exec.Stark
